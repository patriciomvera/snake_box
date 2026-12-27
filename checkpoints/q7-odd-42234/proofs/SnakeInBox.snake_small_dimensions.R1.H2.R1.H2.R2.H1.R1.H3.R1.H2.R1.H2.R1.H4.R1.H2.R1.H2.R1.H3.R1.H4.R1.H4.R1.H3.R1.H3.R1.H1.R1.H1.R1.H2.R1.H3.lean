import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2477955 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 3227927) (lf 548899) (lf 548899)) (node (lf 101716705222823) (lf 131956831289446) (lf 101716705222823) (lf 101716705222823)) (lf 8412670172895966150788) (lf 128108608413863)) (node (node (lf 927837191354318982) (lf 14630469639) (lf 927837191354318982) (lf 927837191354318982)) (lf 3557187619) (lf 5436448837) (lf 68726792478821)) (node (node (lf 3246879176145877762056) (lf 126454038577176) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 136902151184567) (lf 1761367) (lf 7584210993)) (node (node (lf 11476983971) (lf 109964048269376) (lf 11476983971) (lf 11476983971)) (lf 69823216705583) (lf 53332555767837) (lf 2072795))) (node (node (node (lf 565253) (lf 10201636888) (lf 565253) (lf 565253)) (lf 102815948431523) (lf 127008023060679) (lf 66527500754985)) (node (node (lf 29138736029715) (lf 17046683655) (lf 29138736029715) (lf 29138736029715)) (lf 103366442524836) (lf 7449731143) (lf 130307900350637)) (node (node (lf 32437539397651) (lf 126455112319016) (lf 32437539397651) (lf 32437539397651)) (lf 9150449853405433495704) (lf 122060220711062) (lf 1085498367650955440)) (node (node (lf 99517413531813) (lf 125357748158536) (lf 99517413531813) (lf 99517413531813)) (lf 7084410014100092207262) (lf 52232909938767) (lf 16980353213))) (node (node (node (lf 79791760605864921497911300) (lf 15301910628) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1433647) (lf 3837319128084159971336) (lf 136905372803303)) (node (node (lf 117110136316053) (lf 14228267092) (lf 117110136316053) (lf 117110136316053)) (lf 104465954168998) (lf 114912858317001) (lf 62129856929895)) (node (node (lf 10805813397) (lf 128654940913716) (lf 10805813397) (lf 10805813397)) (lf 35738221977629) (lf 48933972287513) (lf 8121131061)) (node (node (lf 56628540203047) (lf 139652204838996) (lf 56628540203047) (lf 56628540203047)) (lf 869299194305118384) (lf 6510321697) (lf 8523817025))) (node (node (node (lf 1679517) (lf 11274616839) (lf 1679517) (lf 1679517)) (lf 1450033) (lf 8560262142083443769480) (lf 9150666052579048063176)) (node (node (lf 118207768879251) (lf 16644186232) (lf 118207768879251) (lf 118207768879251)) (lf 35737953542185) (lf 1744981) (lf 132507192058031)) (node (node (lf 14966841503) (lf 136351656640566) (lf 14966841503) (lf 14966841503)) (lf 139101174472861) (lf 1117012018962530504) (lf 7986667575)) (node (node (lf 1384489) (lf 138553095848026) (lf 1384489) (lf 1384489)) (lf 55530505183301) (lf 4280131071041755185188) (lf 3187075)))) (node (node (node (node (lf 1597573) (lf 3309873) (lf 1597573) (lf 1597573)) (node (lf 128104984289445) (lf 131957099724906) (lf 128104984289445) (lf 128104984289445)) (lf 56629748359235) (lf 127558852591782)) (node (node (lf 663569) (lf 15301640199) (lf 663569) (lf 663569)) (lf 3959840787) (lf 14027432139) (lf 68726792478765)) (node (node (lf 119307280507029) (lf 138548666662936) (lf 119307280507029) (lf 119307280507029)) (lf 106115288703145) (lf 4353854988144777773078) (lf 132507192107217)) (node (node (lf 55528088969251) (lf 12885688384) (lf 55528088969251) (lf 55528088969251)) (lf 106115691405471) (lf 121510733455517) (lf 2089147))) (node (node (node (lf 1613957) (lf 12483338298) (lf 1613957) (lf 1613957)) (lf 1417261) (lf 127008023109831) (lf 62129454227497)) (node (node (lf 29139004497941) (lf 11274616849) (lf 29139004497941) (lf 29139004497941)) (lf 846777897163456660) (lf 16040730831) (lf 132507057823949)) (node (node (lf 87421711769747) (lf 138549740404776) (lf 87421711769747) (lf 87421711769747)) (lf 279256166205636650) (lf 66526426882133) (lf 958547)) (node (node (lf 6641602578041397330052) (lf 136352864600136) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 9371806279240076607646) (lf 69825364451359) (lf 8523604031))) (node (node (node (lf 7379454313395251101828) (lf 15704563818) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7449468967) (lf 128106595147973) (lf 136904835915945)) (node (node (lf 7822230220957683957892) (lf 14630920282) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 104465886920854) (lf 941365585509941392) (lf 69826438324327)) (node (node (lf 14832345237) (lf 139650057355316) (lf 14832345237) (lf 14832345237)) (lf 106115557187757) (lf 66526963769369) (lf 7852564565)) (node (node (lf 127004935774371) (lf 126458199326806) (lf 127004935774371) (lf 127004935774371)) (lf 869298094524989600) (lf 7181475939) (lf 8389599345))) (node (node (node (lf 385041) (lf 12214255623) (lf 385041) (lf 385041)) (lf 106114751783081) (lf 58829979639883) (lf 9150666052579047833768)) (node (node (lf 100615985488019) (lf 17046839422) (lf 100615985488019) (lf 100615985488019)) (lf 66524279119913) (lf 4280059004650550607892) (lf 131407411994831)) (node (node (lf 53328528777241) (lf 109963645616186) (lf 53328528777241) (lf 53328528777241)) (lf 9298023808194401632412) (lf 1117012018828214424) (lf 8121147449)) (node (node (lf 57727112241189) (lf 15704342624) (lf 57727112241189) (lf 57727112241189)) (lf 117111478853827) (lf 129757943210180) (lf 3350935)))) (node (node (node (node (lf 1335443) (lf 3318163) (lf 1335443) (lf 1335443)) (node (lf 8560081976655523119240) (lf 136355548954736) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 56630687883331) (lf 62129454243941)) (node (node (lf 1712273) (lf 15704342535) (lf 1712273) (lf 1712273)) (lf 4279914871868140961828) (lf 14027432133) (lf 68726792429645)) (node (node (lf 119307817394325) (lf 102265856147496) (lf 119307817394325) (lf 119307817394325)) (lf 136901614280873) (lf 122610110881991) (lf 132507057856721)) (node (node (lf 55528894308389) (lf 131954281152576) (lf 55528894308389) (lf 55528894308389)) (lf 140200686117047) (lf 995415378645057692) (lf 1144052859522465978))) (node (node (node (lf 581639) (lf 14227767301) (lf 581639) (lf 581639)) (lf 11611234469) (lf 8486466157489772093574) (lf 66528037642313)) (node (node (lf 86321931657363) (lf 12214255633) (lf 86321931657363) (lf 86321931657363)) (lf 4353710855362368126998) (lf 14966972615) (lf 139104127590605)) (node (node (lf 981871590655615122) (lf 105565196386356) (lf 981871590655615122) (lf 981871590655615122)) (lf 855787295844155546) (lf 53332287348761) (lf 974899)) (node (node (lf 8412526040113757855876) (lf 119860995244116) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 106115691421881) (lf 140202699579599) (lf 17114587327))) (node (node (node (lf 9887797121271134814212) (lf 16644087928) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 16040468655) (lf 119311039013061) (lf 132506789388457)) (node (node (lf 30238650343447) (lf 15302008932) (lf 30238650343447) (lf 30238650343447)) (lf 31339772813337) (lf 6107603027) (lf 69826438324271)) (node (node (lf 10805829783) (lf 116560447045686) (lf 10805829783) (lf 10805829783)) (lf 103916399665309) (lf 119311441764505) (lf 8121147495)) (node (node (lf 100617059360931) (lf 138552827412566) (lf 100617059360931) (lf 100617059360931)) (lf 13624713411) (lf 6913024067) (lf 8389533761))) (node (node (node (lf 1433745) (lf 12885426183) (lf 1433745) (lf 1433745)) (lf 132503030833321) (lf 129206509478091) (lf 495455339820105802)) (node (node (lf 6715326495144419672198) (lf 102264782405656) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 66524816023577) (lf 121510599237781) (lf 9372026984762366017742)) (node (node (lf 106113677893785) (lf 12483035194) (lf 106113677893785) (lf 106113677893785)) (lf 35738356244535) (lf 999920078253801626) (lf 16712007896)) (node (node (lf 3837174995301750325284) (lf 17046683744) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 125908377182403) (lf 1062977070777794724) (lf 3195149)))) (node (node (node (node (lf 1089541) (lf 3211649) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 139654620758136) (lf 1400875) (lf 1400875)) (lf 118210990497987) (lf 66528037642343)) (node (node (lf 10403094675) (lf 16643981319) (lf 10403094675) (lf 10403094675)) (lf 4279914871868140847124) (lf 15906480325) (lf 132507057873101)) (node (node (lf 6789122479188201341064) (lf 117659019165736) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136902151184537) (lf 122060287959238) (lf 1085498367919587536)) (node (node (lf 125905424130211) (lf 116561655005256) (lf 125905424130211) (lf 125905424130211)) (lf 105015911309471) (lf 53332690034775) (lf 8389500989))) (node (node (node (lf 1630343) (lf 14630821978) (lf 1630343) (lf 1630343)) (lf 12684992677) (lf 57729259987013) (lf 132506789404901)) (node (node (lf 117108525670547) (lf 12886089792) (lf 117108525670547) (lf 117108525670547)) (lf 105015777091751) (lf 1712209) (lf 8855504637150434525356)) (node (node (lf 10805813403) (lf 119858847760436) (lf 10805813403) (lf 10805813403)) (lf 33539064504365) (lf 53332287332425) (lf 531488534281470002)) (node (node (lf 30239724216359) (lf 128657088397396) (lf 30239724216359) (lf 30239724216359)) (lf 106115691389089) (lf 1144036915530088606) (lf 8523849825))) (node (node (node (lf 1286277) (lf 17046741118) (lf 1286277) (lf 1286277)) (lf 12819226791) (lf 128107668971721) (lf 136905372803273)) (node (node (lf 47832447049751) (lf 15704662122) (lf 47832447049751) (lf 47832447049751)) (lf 66524816023607) (lf 5839151171) (lf 140203907735787)) (node (node (lf 12819095707) (lf 125356540198966) (lf 12819095707) (lf 12819095707)) (lf 106115557138605) (lf 136903762026697) (lf 8523800663)) (node (node (lf 6715398561535624495238) (lf 126458467762266) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 46734143692867) (lf 4280131071041755430948) (lf 8120967233))) (node (node (node (lf 1695879) (lf 14227767303) (lf 1695879) (lf 1695879)) (lf 8855234388183685070992) (lf 1053955576194228418) (lf 1071986469458493610)) (node (node (lf 1253401) (lf 117657945423896) (lf 1253401) (lf 1253401)) (lf 101717107974297) (lf 120960776315028) (lf 9372022478413690945710)) (node (node (lf 2617548835) (lf 131953878499386) (lf 2617548835) (lf 2617548835)) (lf 69823350956087) (lf 68725718605909) (lf 136904768684216)) (node (node (lf 3837174995301750308872) (lf 136354743648356) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 125908377247941) (lf 4353900032388126785574) (lf 3162383))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3211559) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 128104984289447) (lf 136354877866086) (lf 128104984289447) (lf 128104984289447)) (lf 8412670172896167501956) (lf 131407143297191)) (node (node (lf 139273) (lf 14630838362) (lf 139273) (lf 139273)) (lf 3557187603) (lf 7315529805) (lf 59930565189709)) (node (node (lf 88520954929301) (lf 128653061865496) (lf 88520954929301) (lf 88520954929301)) (lf 101717107875993) (lf 47834326425623) (lf 62129856716849)) (node (node (lf 93469629776035) (lf 116561118134336) (lf 93469629776035) (lf 93469629776035)) (lf 69823216705567) (lf 68725718556749) (lf 2072763))) (node (node (node (lf 1122437) (lf 11275378728) (lf 1122437) (lf 1122437)) (lf 1053937981860438178) (lf 118211393151171) (lf 57731273269289)) (node (node (lf 46730922074131) (lf 17046757502) (lf 46730922074131) (lf 46730922074131)) (lf 103366442524820) (lf 14027448523) (lf 139104127639757)) (node (node (lf 50031738724379) (lf 128654135607336) (lf 50031738724379) (lf 50031738724379)) (lf 9150449853405299277976) (lf 1777753) (lf 1085497268139327664)) (node (node (lf 125905692598437) (lf 126457259802696) (lf 125905692598437) (lf 125905692598437)) (lf 9371810785588751548590) (lf 69825364451415) (lf 139104060407996))) (node (node (node (lf 110512261243017) (lf 15435874309) (lf 110512261243017) (lf 110512261243017)) (lf 3288719399) (lf 3837319128084159954952) (lf 132506789404873)) (node (node (lf 117110136348821) (lf 14362001425) (lf 117110136348821) (lf 117110136348821)) (lf 104465954168982) (lf 132505178595533) (lf 69826572574827)) (node (node (lf 12684894365) (lf 131953475846196) (lf 12684894365) (lf 12684894365)) (lf 68723839311925) (lf 66526426865689) (lf 8389566565)) (node (node (lf 88859811120685952352403462) (lf 119861129461846) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 869299194305118368) (lf 6510223393) (lf 8523751521))) (node (node (node (lf 1679533) (lf 11275395112) (lf 1679533) (lf 1679533)) (lf 62126769446953) (lf 8560262142083443753096) (lf 9150666052579048063144)) (node (node (lf 100615985504407) (lf 16912449553) (lf 100615985504407) (lf 100615985504407)) (lf 35737953542169) (lf 48933972254741) (lf 140203907735759)) (node (node (lf 8191210140627843104918) (lf 138550679928886) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100905971885) (lf 977398781112287384) (lf 2039929)) (node (node (lf 26940786663461) (lf 139652607492186) (lf 26940786663461) (lf 26940786663461)) (lf 55531042054213) (lf 130307766132933) (lf 3195139)))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 1204359) (lf 1204359)) (node (lf 128105521160357) (lf 136355146301546) (lf 128105521160357) (lf 128105521160357)) (lf 47834058006599) (lf 1071984270166769830)) (node (node (lf 1187977) (lf 15301927012) (lf 1187977) (lf 1187977)) (lf 1482805) (lf 13758980293) (lf 68727060930661)) (node (node (lf 119307817394327) (lf 139648178307096) (lf 119307817394327) (lf 119307817394327)) (lf 106115288703129) (lf 4353827965996922093590) (lf 132507192107185)) (node (node (lf 55528894275619) (lf 125357211287616) (lf 55528894275619) (lf 55528894275619)) (lf 140200686117051) (lf 139103053717709) (lf 1925339))) (node (node (node (lf 73735) (lf 12885991488) (lf 73735) (lf 73735)) (lf 3288703013) (lf 7896134315035445444742) (lf 66527500738633)) (node (node (lf 46731190542357) (lf 11275477032) (lf 46731190542357) (lf 46731190542357)) (lf 1499191) (lf 13893198023) (lf 132507057823917)) (node (node (lf 102814874558611) (lf 139649252048936) (lf 102814874558611) (lf 102814874558611)) (lf 279256166205636634) (lf 48934106603545) (lf 958515)) (node (node (lf 8412490009117514285188) (lf 138551887888456) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1581121) (lf 69825364418639) (lf 572022031244836926))) (node (node (node (lf 237585) (lf 16107044869) (lf 237585) (lf 237585)) (lf 11879702699) (lf 119311039013063) (lf 128108608430249)) (node (node (lf 7822230220957885309060) (lf 786449) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1515577) (lf 1080978823360118928) (lf 61030076833871)) (node (node (lf 14832607389) (lf 102266795671606) (lf 14832607389) (lf 14832607389)) (lf 106115557187741) (lf 66526426767385) (lf 7852564533)) (node (node (lf 100617059377319) (lf 128657222615126) (lf 100617059377319) (lf 100617059377319)) (lf 1597507) (lf 6778806339) (lf 8389599329))) (node (node (node (lf 647185) (lf 12214919222) (lf 647185) (lf 647185)) (lf 132503030849705) (lf 58829979607107) (lf 9150666052578913616040)) (node (node (lf 118208171532435) (lf 92369177608216) (lf 118208171532435) (lf 118208171532435)) (lf 66524279119897) (lf 4280040988602572242964) (lf 131407411994799)) (node (node (lf 53330676293657) (lf 116560715481146) (lf 53330676293657) (lf 53330676293657)) (lf 9298010295745849426076) (lf 1794139) (lf 8121131065)) (node (node (lf 57728185999399) (lf 16107044960) (lf 57728185999399) (lf 57728185999399)) (lf 125907571876035) (lf 129757943210148) (lf 3211529)))) (node (node (node (node (lf 1597587) (lf 3252619) (lf 1597587) (lf 1597587)) (node (lf 8560118005452542083208) (lf 138554572243056) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 56630687948871) (lf 66527500755045)) (node (node (lf 1543675923) (lf 15704580202) (lf 1543675923) (lf 1543675923)) (lf 4279914871868140961812) (lf 14832771277) (lf 68726792429613)) (node (node (lf 101715094446217) (lf 105564391079976) (lf 101715094446217) (lf 101715094446217)) (lf 136901614280857) (lf 122610110881943) (lf 132507057856689)) (node (node (lf 55528894341157) (lf 136352327729216) (lf 55528894341157) (lf 55528894341157)) (lf 140200686117039) (lf 1135028616763703452) (lf 2072701))) (node (node (node (lf 1122439) (lf 14228168788) (lf 1122439) (lf 1122439)) (lf 11879686309) (lf 8486466157489704943750) (lf 66528037642281)) (node (node (lf 99516071190675) (lf 12215001142) (lf 99516071190675) (lf 99516071190675)) (lf 4353683833214512447510) (lf 16040714439) (lf 139104127590573)) (node (node (lf 981886983952629915) (lf 109963242962996) (lf 981886983952629915) (lf 981886983952629915)) (lf 1548349) (lf 66526426882121) (lf 811091)) (node (node (lf 1368103) (lf 14227865684) (lf 1368103) (lf 1368103)) (lf 106115691421873) (lf 140202699579551) (lf 140203706269886))) (node (node (node (lf 1286289) (lf 16912449541) (lf 1286289) (lf 1286289)) (lf 11745452199) (lf 128107132035269) (lf 136904835899593)) (node (node (lf 47830836387863) (lf 15435874321) (lf 47830836387863) (lf 47830836387863)) (lf 66524279136309) (lf 5704933443) (lf 69826438291535)) (node (node (lf 12819112095) (lf 117659958689846) (lf 12819112095) (lf 12819112095)) (lf 139100906021045) (lf 136903762043081) (lf 8121147479)) (node (node (lf 127005338427555) (lf 139652339056726) (lf 127005338427555) (lf 127005338427555)) (lf 13624729795) (lf 6913024035) (lf 8389402689))) (node (node (node (lf 1695889) (lf 12886007872) (lf 1695889) (lf 1695889)) (lf 132504104607917) (lf 120410282221763) (lf 495454789460115498)) (node (node (lf 7895918115861830975622) (lf 105563317338136) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 66524279021593) (lf 119311307415701) (lf 9372026984762366017710)) (node (node (lf 725166411895472272) (lf 125356808634426) (lf 725166411895472272) (lf 725166411895472272)) (lf 35738356244527) (lf 1810525) (lf 16712007864)) (node (node (lf 3837138962656239321096) (lf 126459138850916) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 117111747322053) (lf 1892455) (lf 3244301)))) (node (node (node (node (lf 73733) (lf 1089543) (lf 73733) (lf 73733)) (node (lf 58827831877675) (lf 139654889193596) (lf 58827831877675) (lf 58827831877675)) (lf 127007083520195) (lf 62129454243913)) (node (node (lf 10403111059) (lf 16644104312) (lf 10403111059) (lf 10403111059)) (lf 103916265447573) (lf 15906611405) (lf 132507057873069)) (node (node (lf 7969822186296669536392) (lf 119858042454056) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136901614182553) (lf 122060287959190) (lf 1085498367919587504)) (node (node (lf 99517413499043) (lf 117661166649416) (lf 99517413499043) (lf 99517413499043)) (lf 140200551866551) (lf 69825498701915) (lf 563013732344234044))) (node (node (node (lf 1122313) (lf 786437) (lf 1122313) (lf 1122313)) (lf 15906218149) (lf 57729259970569) (lf 136904835916005)) (node (node (lf 117110136283283) (lf 13422362641) (lf 117110136283283) (lf 117110136283283)) (lf 105015777091735) (lf 53331750412361) (lf 9298240007368015970476)) (node (node (lf 10537361557) (lf 12080382004) (lf 10537361557) (lf 10537361557)) (lf 33539064504349) (lf 66526963769429) (lf 8389599349)) (node (node (lf 56628003282983) (lf 131955623329876) (lf 56628003282983) (lf 56628003282983)) (lf 106115691323553) (lf 1144036915530023070) (lf 8523849793))) (node (node (node (lf 1417349) (lf 1187975) (lf 1417349) (lf 1417349)) (lf 16040452263) (lf 7969930299079227113608) (lf 136905372803241)) (node (node (lf 84023517546408279781031942) (lf 16107044881) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 31339772715033) (lf 5839151123) (lf 132507192090831)) (node (node (lf 14966579355) (lf 126456051843126) (lf 14966579355) (lf 14966579355)) (lf 106115557138589) (lf 119311307448473) (lf 8523800631)) (node (node (lf 8486285992611741450374) (lf 128657491050586) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 55530236715075) (lf 3984965149814424109092) (lf 7584096321))) (node (node (node (lf 1433759) (lf 14228185172) (lf 1433759) (lf 1433759)) (lf 8855301943827497320592) (lf 1053962173398221003) (lf 1941613)) (node (node (lf 3246879176145877778452) (lf 119856968712216) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 136901614297269) (lf 118761551593620) (lf 1974385)) (node (node (lf 3422871587) (lf 136351925076026) (lf 3422871587) (lf 3422871587)) (lf 34638576148527) (lf 51133398294557) (lf 136904768684216)) (node (node (lf 97318121824421) (lf 138553766936676) (lf 97318121824421) (lf 97318121824421)) (lf 7822338331541218279556) (lf 4353927054535982366758) (lf 3211535))))) (node (node (node (node (node (lf 1204357) (lf 3178801) (lf 1204357) (lf 1204357)) (node (lf 128105521160359) (lf 138553901154406) (lf 128105521160359) (lf 128105521160359)) (lf 1630279) (lf 130857454854342)) (node (node (lf 270353) (lf 786439) (lf 270353) (lf 270353)) (lf 3959873587) (lf 6241755205) (lf 59930565189677)) (node (node (lf 84122774184073) (lf 131951596797976) (lf 84122774184073) (lf 84122774184073)) (lf 136901614297257) (lf 4353854988144777773126) (lf 4169459615997977296944)) (node (node (lf 1351717) (lf 117660629778496) (lf 1351717) (lf 1351717)) (lf 69823216672799) (lf 121510733455565) (lf 2089195))) (node (node (node (lf 1220741) (lf 12080685108) (lf 1220741) (lf 1220741)) (lf 1053944579064430763) (lf 127007486173379) (lf 66528037642341)) (node (node (lf 46731190509587) (lf 10200743953) (lf 46731190509587) (lf 46731190509587)) (lf 101167217803412) (lf 14027448519) (lf 139104127639725)) (node (node (lf 50031738740763) (lf 131952670539816) (lf 50031738740763) (lf 50031738740763)) (lf 1531963) (lf 53332287348821) (lf 974965)) (node (node (lf 125906229469349) (lf 128656283091016) (lf 125906229469349) (lf 125906229469349)) (lf 9371810785588751548574) (lf 52232909938719) (lf 2089087))) (node (node (node (lf 6198790635083801870468) (lf 15436128358) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7449485359) (lf 114912455614661) (lf 132506789404841)) (node (node (lf 6641530511650192507012) (lf 14362484822) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 101167352037526) (lf 132505178595529) (lf 69826572574823)) (node (node (lf 14832378013) (lf 136351522422836) (lf 14832378013) (lf 14832378013)) (lf 68723570810909) (lf 66526963769417) (lf 8389566549)) (node (node (lf 96218610196643) (lf 14362083414) (lf 96218610196643) (lf 96218610196643)) (lf 869299194305052832) (lf 3579091739248066953248) (lf 8523751489))) (node (node (node (lf 918828892453732484) (lf 12080021511) (lf 918828892453732484) (lf 918828892453732484)) (lf 91882494649641645491191824) (lf 1663051) (lf 8855486620552901755048)) (node (node (lf 118208171548823) (lf 16912621692) (lf 118208171548823) (lf 118208171548823)) (lf 66524816023605) (lf 4280059004650550607940) (lf 140203907735727)) (node (node (lf 1318945) (lf 139650191573046) (lf 1318945) (lf 1318945)) (lf 139100905971869) (lf 1117012018962530456) (lf 8121147497)) (node (node (lf 31338833174565) (lf 15301640288) (lf 31338833174565) (lf 31338833174565)) (lf 55531042086981) (lf 128108474179749) (lf 3219847)))) (node (node (node (node (lf 1335431) (lf 3227975) (lf 1335431) (lf 1335431)) (node (lf 6789194545579406164104) (lf 138554169589866) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 56630151028807) (lf 130857387475110)) (node (node (lf 1319057) (lf 15435874311) (lf 1319057) (lf 1319057)) (lf 64324987297813) (lf 14832738507) (lf 62129722662989)) (node (node (lf 88520954912905) (lf 98967321215016) (lf 88520954912905) (lf 88520954912905)) (lf 136902151184565) (lf 4353854988144777674774) (lf 132507192074449)) (node (node (lf 29140078370853) (lf 126456722931776) (lf 29140078370853) (lf 29140078370853)) (lf 106115691372719) (lf 139103053717661) (lf 1925307))) (node (node (node (lf 188423) (lf 13422362629) (lf 188423) (lf 188423)) (lf 7315234853) (lf 8486430125394151096454) (lf 66527500738601)) (node (node (lf 46732801155093) (lf 12080021521) (lf 46732801155093) (lf 46732801155093)) (lf 2287648496959042666518) (lf 14966972619) (lf 139104396091597)) (node (node (lf 120407060603027) (lf 100067638165556) (lf 120407060603027) (lf 120407060603027)) (lf 270248416591036442) (lf 53332287348809) (lf 974947)) (node (node (lf 8412526037914533249156) (lf 139651399532616) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 4362477601) (lf 122610245099727) (lf 17114718431))) (node (node (node (lf 368657) (lf 16107217008) (lf 368657) (lf 368657)) (lf 11879702695) (lf 128107668906183) (lf 136905372803301)) (node (node (lf 1237015) (lf 1187936) (lf 1237015) (lf 1237015)) (lf 35737953558581) (lf 1080978823360086160) (lf 61030076833839)) (node (node (lf 4228112407) (lf 105565330604086) (lf 4228112407) (lf 4228112407)) (lf 139101174472891) (lf 119311441764553) (lf 7852433461)) (node (node (lf 127005338443943) (lf 131955757547606) (lf 127005338443943) (lf 127005338443943)) (lf 3615931174303144902723) (lf 6778806307) (lf 8389599297))) (node (node (node (lf 9961593105864873607174) (lf 12482723847) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 132504104607919) (lf 113813212455107) (lf 1925227)) (node (node (lf 118209782145171) (lf 98966247473176) (lf 118209782145171) (lf 118209782145171)) (lf 35737953443865) (lf 4280059004650550493204) (lf 140203773452495)) (node (node (lf 106113677910173) (lf 117660227125306) (lf 106113677910173) (lf 106113677910173)) (lf 9298023808193998979228) (lf 14967087323) (lf 4464643554372395663416)) (node (node (lf 26940786647049) (lf 16643981408) (lf 26940786647049) (lf 26940786647049)) (lf 117111747289283) (lf 127558718357668) (lf 3227913)))) (node (node (node (node (lf 1597603) (lf 3187075) (lf 1597603) (lf 1597603)) (node (lf 8560118009301034123400) (lf 139654083887216) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 98530627489893313900199942) (lf 57731273498697)) (node (node (lf 3025491222364862709779) (lf 16107044871) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 4279896855820162596884) (lf 15906513101) (lf 132507057873125)) (node (node (lf 119307280490633) (lf 109962437656616) (lf 119307280490633) (lf 119307280490633)) (lf 106115288604825) (lf 119311441649815) (lf 132507057660081)) (node (node (lf 95119098552483) (lf 138551351017536) (lf 95119098552483) (lf 95119098552483)) (lf 140200686117023) (lf 1135028616763637916) (lf 8389566573))) (node (node (node (lf 1237127) (lf 14362386518) (lf 1237127) (lf 1237127)) (lf 12685025453) (lf 1646665) (lf 62129453998121)) (node (node (lf 117108257235091) (lf 12483436602) (lf 117108257235091) (lf 117108257235091)) (lf 4353710855362368028694) (lf 16040845519) (lf 9298240007368016167116)) (node (node (lf 1286173) (lf 116560312827956) (lf 1286173) (lf 1286173)) (lf 35738222026805) (lf 48934106505241) (lf 811059)) (node (node (lf 30239321546787) (lf 125358553464916) (lf 30239321546787) (lf 30239321546787)) (lf 106115691421857) (lf 1144036915530088654) (lf 8523849849))) (node (node (node (lf 1417361) (lf 16912523388) (lf 1417361) (lf 1417361)) (lf 12819226795) (lf 128107668906181) (lf 136904835899561)) (node (node (lf 47832447000599) (lf 15436226662) (lf 47832447000599) (lf 47832447000599)) (lf 35737953558569) (lf 5704933395) (lf 69826438291503)) (node (node (lf 14966595743) (lf 119858981978166) (lf 14966595743) (lf 14966595743)) (lf 139100906021037) (lf 119311441666201) (lf 8121147447)) (node (node (lf 127005875298467) (lf 14630518874) (lf 127005875298467) (lf 127005875298467)) (lf 111063963566275) (lf 1876069) (lf 8121098337))) (node (node (node (lf 1302663) (lf 13422362631) (lf 1302663) (lf 1302663)) (lf 132504104607913) (lf 129206509461699) (lf 16040960235)) (node (node (lf 7896026205551489900678) (lf 109961363914776) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 106115288719541) (lf 121510330671253) (lf 8855513644349823500462)) (node (node (lf 864779649745649808) (lf 126456320278586) (lf 864779649745649808) (lf 864779649745649808)) (lf 35738356244511) (lf 53332555817045) (lf 16711876792)) (node (node (lf 3837174991453258285064) (lf 128658162139236) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 125907840344261) (lf 4353927054535982596166) (lf 3293453)))) (node (node (node (node (lf 172037) (lf 1089553) (lf 172037) (lf 172037)) (lf 58827831894059) (lf 118211393167559) (lf 62129454243881)) (node (node (lf 84672462880915) (lf 16912449543) (lf 84672462880915) (lf 84672462880915)) (lf 101716973625493) (lf 8707854109071898132676) (lf 139104127639781)) (node (node (lf 7969822190145161576584) (lf 11275075624) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 7084382990303170461848) (lf 118761685827734) (lf 8892402629997261095088)) (node (node (lf 125905692565667) (lf 119860189937736) (lf 125905692565667) (lf 125905692565667)) (lf 140200551833775) (lf 69825498701911) (lf 16980484317))) (node (node (node (lf 40134926082057) (lf 1089632) (lf 40134926082057) (lf 40134926082057)) (lf 15906349229) (lf 3837319128084159971396) (lf 128108608659657)) (node (node (lf 99516339658901) (lf 13422960712) (lf 99516339658901) (lf 99516339658901)) (lf 101717107859607) (lf 62128917192777) (lf 9298226494919463764140)) (node (node (lf 12684861595) (lf 125356405981236) (lf 12684861595) (lf 12684861595)) (lf 68723570860085) (lf 53332287332377) (lf 8121131109)) (node (node (lf 56628540153895) (lf 136353669906516) (lf 56628540153895) (lf 56628540153895)) (lf 106115557171377) (lf 1144036915261587614) (lf 8523817073))) (node (node (node (lf 1679493) (lf 10200743943) (lf 1679493) (lf 1679493)) (lf 16040583343) (lf 8560226109437932765320) (lf 132506789159081)) (node (node (lf 87421443301523) (lf 16107315312) (lf 87421443301523) (lf 87421443301523)) (lf 66524279136297) (lf 6107586627) (lf 140203907735783)) (node (node (lf 12819095703) (lf 128655075131446) (lf 12819095703) (lf 12819095703)) (lf 139101174472885) (lf 136903762026649) (lf 7986798679)) (node (node (lf 8486322024707362447494) (lf 131956025983066) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 55531042021443) (lf 4280113054993776934948) (lf 14167657960940944228416))) (node (node (node (lf 1695903) (lf 14362001415) (lf 1695903) (lf 1695903)) (lf 3691421747) (lf 1053962173398212802) (lf 62129722712165)) (node (node (lf 3246879172297385738248) (lf 10201333784) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 106115288719529) (lf 120960574849172) (lf 62129856946257)) (node (node (lf 11208532131) (lf 138550948364346) (lf 11208532131) (lf 11208532131)) (lf 34638576148511) (lf 53332555767885) (lf 2089213)) (node (node (lf 101716168335525) (lf 139653278580836) (lf 101716168335525) (lf 101716168335525)) (lf 8412634141899923931268) (lf 131407277777095) (lf 3244303))))) (node (node (node (node (node (lf 1335429) (lf 3211569) (lf 1335429) (lf 1335429)) (node (lf 101716705222821) (lf 139653412798566) (lf 101716705222821) (lf 101716705222821)) (lf 47833655337027) (lf 130857454854310)) (node (node (lf 401425) (lf 1106016) (lf 401425) (lf 401425)) (lf 3959840803) (lf 7315497029) (lf 68726792478797)) (node (node (lf 101715094462613) (lf 136349643374616) (lf 101715094462613) (lf 101715094462613)) (lf 136901614297241) (lf 3468384250458863616022) (lf 132507192107241)) (node (node (lf 29139809902627) (lf 119859653066816) (lf 29139809902627) (lf 29139809902627)) (lf 106115691405495) (lf 139103053766869) (lf 2089179))) (node (node (node (lf 1351813) (lf 12214902838) (lf 1351813) (lf 1351813)) (lf 1053944579064422562) (lf 127008023044291) (lf 62129454227529)) (node (node (lf 46732801122323) (lf 10201735192) (lf 46732801122323) (lf 46732801122323)) (lf 103366241058964) (lf 14966989007) (lf 139104396091621)) (node (node (lf 50031738707987) (lf 136350717116456) (lf 50031738707987) (lf 50031738707987)) (lf 34638710399019) (lf 48934106603593) (lf 958563)) (node (node (lf 125906229502117) (lf 131954818023496) (lf 125906229502117) (lf 125906229502117)) (lf 9371810785588751483038) (lf 69825364451407) (lf 8523735135))) (node (node (node (lf 7379382255801213173892) (lf 15704342533) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 4228243495) (lf 119310502125765) (lf 136904835915977)) (node (node (lf 7822122132367603810436) (lf 14630469649) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 855785096552431766) (lf 132505178579145) (lf 62129856897103)) (node (node (lf 12684861589) (lf 138550545711156) (lf 12684861589) (lf 12684861589)) (lf 106115557187765) (lf 53332287234073) (lf 8389566517)) (node (node (lf 100616656707747) (lf 125358687682646) (lf 100616656707747) (lf 100616656707747)) (lf 869299194036617376) (lf 6913040483) (lf 8523620417))) (node (node (node (lf 253969) (lf 12080701492) (lf 253969) (lf 253969)) (lf 106114751783085) (lf 58829979623499) (lf 9150634525732254580904)) (node (node (lf 118209782161559) (lf 17046683665) (lf 118209782161559) (lf 118209782161559)) (lf 31339638497305) (lf 3394597273064513765396) (lf 140203773485287)) (node (node (lf 53328528793625) (lf 105565599039546) (lf 53328528793625) (lf 53328528793625)) (lf 7084401006900703232156) (lf 1117012018962432152) (lf 8121147481)) (node (node (lf 22542605918217) (lf 15435874400) (lf 22542605918217) (lf 22542605918217)) (lf 112713432342723) (lf 130307497435301) (lf 3227907)))) (node (node (node (node (lf 1597575) (lf 3342673) (lf 1597575) (lf 1597575)) (node (lf 8560118009301034123428) (lf 139653681234026) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 56630687899719) (lf 1908841)) (node (node (lf 1450129) (lf 15436144742) (lf 1450129) (lf 1450129)) (lf 2213861519564692815892) (lf 15906480331) (lf 62129722662957)) (node (node (lf 101715631349909) (lf 100066832859176) (lf 101715631349909) (lf 101715631349909)) (lf 101716973658265) (lf 4353854987594686316566) (lf 132507192074417)) (node (node (lf 55528357437477) (lf 128655746220096) (lf 55528357437477) (lf 55528357437477)) (lf 106115691372703) (lf 1135028616763703500) (lf 1794235))) (node (node (node (lf 319495) (lf 13422862408) (lf 319495) (lf 319495)) (lf 11879686315) (lf 8486466154191170060422) (lf 57731139051561)) (node (node (lf 46732801187861) (lf 12080783412) (lf 46732801187861) (lf 46732801187861)) (lf 4353710855362368127014) (lf 16040714443) (lf 139104396091565)) (node (node (lf 837756402579759250) (lf 102266661453876) (lf 837756402579759250) (lf 837756402579759250)) (lf 279255615845777434) (lf 66526963769431) (lf 974931)) (node (node (lf 8412526040113556504708) (lf 117661971955796) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 2398355985748246003744) (lf 122610245099679) (lf 17114718399))) (node (node (node (lf 630801) (lf 16643981317) (lf 630801) (lf 630801)) (lf 12819243183) (lf 128106595147913) (lf 132506789388489)) (node (node (lf 30238247673875) (lf 15301640209) (lf 30238247673875) (lf 30238247673875)) (lf 31339772813353) (lf 5839167571) (lf 69826438324303)) (node (node (lf 10805829787) (lf 109963377180726) (lf 10805829787) (lf 10805829787)) (lf 103916399665325) (lf 136903762043093) (lf 8523817079)) (node (node (lf 127005875314855) (lf 136353804124246) (lf 127005875314855) (lf 127005875314855)) (lf 13356277955) (lf 7181492323) (lf 8389533793))) (node (node (node (lf 1302673) (lf 12483354682) (lf 1302673) (lf 1302673)) (lf 106114751766697) (lf 120410416455883) (lf 61030211084331)) (node (node (lf 118209782210711) (lf 100065759117336) (lf 118209782210711) (lf 118209782210711)) (lf 66524816023593) (lf 121510599237829) (lf 140203773452463)) (node (node (lf 106113677910169) (lf 119859250413626) (lf 106113677910169) (lf 106113677910169)) (lf 1564735) (lf 14967070875) (lf 136904835801273)) (node (node (lf 2066251531580122365960) (lf 16912449632) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 125907840311491) (lf 129757741613220) (lf 3178765)))) (node (node (node (node (lf 873787397950718084) (lf 3219847) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8560118009301034107016) (lf 138555109113976) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 113812943986883) (lf 57731273498665)) (node (node (lf 10134659219) (lf 16107233392) (lf 10134659219) (lf 10134659219)) (lf 4279914870218672078868) (lf 14832738501) (lf 139104396091627)) (node (node (lf 119309428007061) (lf 116559507521576) (lf 119309428007061) (lf 119309428007061)) (lf 136902151184553) (lf 122609976533143) (lf 132506789224625)) (node (node (lf 99517145063587) (lf 139650862661696) (lf 99517145063587) (lf 99517145063587)) (lf 105015911309487) (lf 1826911) (lf 8389501021))) (node (node (node (lf 1368199) (lf 14630469637) (lf 1368199) (lf 1368199)) (lf 15906250925) (lf 44535120453701) (lf 66527500509225)) (node (node (lf 99516339626131) (lf 12885426193) (lf 99516339626131) (lf 99516339626131)) (lf 4353710854812276670486) (lf 8781650092566125297862) (lf 9298240007368016167084)) (node (node (lf 3394471143134332141588) (lf 117659824472116) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 68723839311931) (lf 66526426882073) (lf 679987)) (node (node (lf 56627600613411) (lf 126458065109076) (lf 56627600613411) (lf 56627600613411)) (lf 106115691389105) (lf 1004422578034032798) (lf 8523849841))) (node (node (node (lf 1679505) (lf 17046683653) (lf 1679505) (lf 1679505)) (lf 16040452267) (lf 119310502109321) (lf 128108474212521)) (node (node (lf 47832446984211) (lf 15704342545) (lf 47832446984211) (lf 47832446984211)) (lf 35737953558553) (lf 6107619411) (lf 132507192090855)) (node (node (lf 10671579287) (lf 12214599734) (lf 10671579287) (lf 10671579287)) (lf 139100906021021) (lf 136903762043033) (lf 8523800679)) (node (node (lf 127005875364007) (lf 125358956118106) (lf 127005875364007) (lf 127005875364007)) (lf 1613893) (lf 4280131071041755430980) (lf 8121098305))) (node (node (node (lf 1433735) (lf 13422878792) (lf 1433735) (lf 1433735)) (lf 7084346957107568115856) (lf 981897982156300482) (lf 131407546245291)) (node (node (lf 7896026205551422750854) (lf 116558433779736) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 101717107974313) (lf 120960776315076) (lf 9372026984762365821102)) (node (node (lf 1335331) (lf 128655343566906) (lf 1335331) (lf 1335331)) (lf 69823350956091) (lf 68725987057755) (lf 136904768684216)) (node (node (lf 3837174995301750325256) (lf 131956697071716) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 125908377215173) (lf 4353927054535982596134) (lf 3326221)))) (node (node (node (node (lf 303109) (lf 1187973) (lf 303109) (lf 303109)) (lf 96218878664867) (lf 127007486189767) (lf 66527500755017)) (node (node (lf 1220629) (lf 16912539772) (lf 1220629) (lf 1220629)) (lf 103915996881045) (lf 5436465223) (lf 130307900350669)) (node (node (lf 7969822190145161560200) (lf 125355600674856) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 9150418326558640242840) (lf 999917878962077846) (lf 1085498367919390896)) (node (node (lf 125906229436579) (lf 13422559304) (lf 125906229436579) (lf 125906229436579)) (lf 140200551833759) (lf 53332690001951) (lf 16980484285))) (node (node (node (lf 79791760533807327459983364) (lf 15301640197) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8707709976289488486564) (lf 3837319124235667931144) (lf 128108608659625)) (node (node (lf 117108525703317) (lf 14227767313) (lf 117108525703317) (lf 117108525703317)) (lf 105015642742935) (lf 101553901350691461298487312) (lf 1957999)) (node (node (lf 14832345243) (lf 126455917625396) (lf 14832345243) (lf 14832345243)) (lf 35738221977645) (lf 66526426865737) (lf 8121131093)) (node (node (lf 56628540137507) (lf 138552693194836) (lf 56628540137507) (lf 56628540137507)) (lf 7121298999747529801888) (lf 6510338141) (lf 8523817057))) (node (node (node (lf 1417373) (lf 10201653272) (lf 1417373) (lf 1417373)) (lf 8781505959783715651750) (lf 8560262138234951729288) (lf 136904835670185)) (node (node (lf 100615582834835) (lf 16643981329) (lf 100615582834835) (lf 100615582834835)) (lf 66524279136281) (lf 6107586579) (lf 132507192058063)) (node (node (lf 14966579351) (lf 131953610063926) (lf 14966579351) (lf 14966579351)) (lf 139101174472877) (lf 136903761928345) (lf 7986798647)) (node (node (lf 8486322024707295297670) (lf 136354072559706) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 46734412161093) (lf 4280131069392286416932) (lf 3162371))) (node (node (node (lf 1695919) (lf 14362402902) (lf 1695919) (lf 1695919)) (lf 3959857203) (lf 1679437) (lf 68727060930667)) (node (node (lf 3246879176145877778440) (lf 125354526933016) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 106115288719513) (lf 990910679573102740) (lf 62129856946225)) (node (node (lf 11476967587) (lf 139650460008506) (lf 11476967587) (lf 11476967587)) (lf 69823216705591) (lf 68725987057749) (lf 2072811)) (node (node (lf 92919941079177) (lf 128658296356966) (lf 92919941079177) (lf 92919941079177)) (lf 8412670170696942895236) (lf 131407277777063) (lf 3326223))))))
set_option maxRecDepth 524288 in
private def p2477955 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22ac46a821716fa0c14474875b11652e3e307808f011618a431388ab117a085c2a98305171e23125b0c52316c22e8645c8b778fb223325b0c18511b2023c0468b77174222ac5d2874f0eaa23a445982fd16c12e9639e85c9011e02340458ba505960c2417e876d115e22cc30786130c4a09f410888d511ba06cc5be82af11d22e9e1b7837f078a0d3445a4ba5811e0234045820d042e06cc307876d07920d7445782d305ca22cc47481cf11aa2e8e36485f697431cf4047808d032218b4457835d17421db416583c897430d74047808d0eaa22cc5cfc2f507912dde0c288d90b921754047808d00ae015447286bd16ee22ac0c88b9f115e1d3c3aa88e911660e4417a83c696ef023c0458b770ea21d5446a88b3039e0bf41064b778e7a2ddc048808f01161db416587c9041a085c46e81b30c8a1c7c46a86bf0bed2e7e39e808f011a18b43b682cb05ba1ed45b14b9d87c2175a5cdc3db080e10fa5ccc1bd0bf12e5e3df8b958efa23a25c9c09f05492e46320877296cf0244047867b0cfa2d9a5c7c76111652e363ac875d11d223545c5c64116f92e26048808f00e601c4391871f0efa190437c4b8782d622e240bc5530a9e22f41f188c09007000c40187e3902e1f8a3fdc7fb00d92e16202850a970703541594b698622085a172c08f011a0b941698b6911712e060548292956f02b455b4b7f8ea21db25bec091011e29c25bdc4d116f315d427247ef8fde01425bbc091011e183c3128b6696eb06445334b738b920244047867b0cfa237439186dd0c1e17d446a4b71899e2dbe05684e88fc318ac5ae47df8fc21f7a5b6c36f06660f125b5c40f0a092da65b088b296cf1c8c46e4b658c1e023c4688b3d0c4a23725b1c8b311d22d861c883c696bf02b41494b5d87c6175a5adc7310e4a02b40c882e705292d6634085d696af0f44245840096ab05f415e82a496a70bf45a8c1cf04292a6e1b08a9a969f125424885e8969b1b840e9860696970bf41604b4993f21bec3138a1f084226a2588c42916212d1e24b83fa968b005421386050c121b840ec4b43933e2d062a989c4965f2cbc5a089150c5226825a0c6350c4e247a59fc6e10e412cf602a805701221af43914b3b935a18bc4fe4b2f965e27da59cc8dd0f8623a259bc2e7166b00f40804b3393a6153c4e04b3184fa09fc4a5878912c92cbe4d3862f12492cb659689a30c5e2482596c6150c2e2452595c77d0f0228642cd89de965305440ae83c4964f1f3c3e18a17164b1df450c4b2387261b943d94b218dc613143904b1f86ba0a8a58ec41f0c092c6e36e86049633154428e4b178c86181a58ac27507812c4e0e2821296231b7c3024b0f83661832586c4050c192c2e36e8606961306cc1574b07908e1a0441f4b0586261dca581c1b305892c062ab877695ff0de41574afd881e17e257dc3130ee92a2e30786410c9a2a2a57cc1a50ca217aa57bc40f0be92bd61848aba95470c2455147ff868e0a823f4c06d0fd21ffa534c74714d12a2e4218a8b107d2bce165877495e30f3c2164aef85f61dda576c16b02012bae35480649517008400f8a8a95d30fdc2f44ae78d5a1c8a563c6ad158d2b961c88aa695c71b14570c5c70be92b7e20785e18b8e17e22edc5db0e4e178256ec38705852b6e0e7860695b3098c0fc4ad789661c8256ac4210c092a660e78a9895a709640404ad18c821dc2567c4050be92b362d386cf0f552b2e17d877495930c343ba4ac78d5e0192562c6590ee12b0e1f984f695830a1415744ed8cbe2a4a273c4e70e5213b255fc46d07a92af61ae82f507852aee13a83c695730fe40324ab7899e13aa55ac2fb05851ace359806495671924558c3170ee52abe0bf8222955b153c3bb4aab8a9e1dd2554c5530ee12a9e17a82c2954b16bc2904aa384ea0f22550c6bf0c0d2a7e3a08294953b0c5c13a821495370d7c0324a9985ee0b1254bc4050a392a5625e8442803b007c00e829495270c443bb4a918e7a1db2547c73d0bb92a3620685f49517171c2ee4a8986021dca14cc74d05290a3e147872b05312a1e392873105292a162a78a8386021dd2540c42114e529fe1fb846294fb18ec3b84a7b8ab21dc253cc30d0ee529de2108608901b204c4064a758e7e1db22d0c75d09ae1684209850494e7153428e4a718dba1c82537c35d079129b617d82c494d71d043b64a6984fe0cf41484a678e920f8c2ee4a658b8e1762531c3f909e60a9c1ad8a6186b2019252fc4d10e7129762a7851a94b717b42f584990d56019252cc5ed0bd612641fd4a558966295252bc1c90c92182252ac25d010119ce2e4867294a71b044f34a51837a17da527c4e9149b23f4056893a949706fc0e08a319462000a524c09f09d1291e06a82b0948b06f41574a4381aa1422520c5ef0bd219540d447fb8ff61fc602887e58fca1fc251fc6c10bed1f7e3ef8002947b000c02887df102a1fba51dc6a50d46019251cc741052128de2108518946b0f8c4cf4a338eba17d2518c06d0fc6205c3fd4a2f8ff601b2516c2850e7128ae073851c9453073c3044a27818213ea512c2e51299288e51189c50a8a266a511c52f0a66267a510c2d9129a0b9449642d985a60b644984a1f943e27e450186111421287e50f89f30c3227da50fc6130c4a280250eca1d143e26bc29789b2943f14ec29489c4943b26f44e7852513d9) (q (ReplayFast.packedGroup 6 0x2fbe0738b1897db1d2c0c88a6497d706442ee4be98aae2bea5f3c091011e19043904be58122022c21086470aa611825f1c5530eed2f86056829497bf183c329865f11a222ac2e38a5097bb15041f184e697b709f439c4bd98e922f5e0c882908bb706442ed4bd58b8e1ce25e9c75d16d52f465e585ec979f133c5b24bcd837a22aa5e5c3d709c92f263ed88dc978f1d745e2c4cf16d52f0e52188b29783064414a4a438ec2290a131c26303ed2dc63a6852516e12efe2958bba977b027c5d94bbb8e9a2dc25b2c3e309c910e646c8b6503ce10e25dcc6810bb12d960f388d90b92176433e88dd0cb22d9445e4bb7899e139221cc5c908712e3e047808b060a2d425b3c77d11c907a60f485230ab223044668bb30afe15d44728781119107a645e88cd03d2183c3138b8e85cb1f1c45c41e991b2079c2e481e917422d9c46e41e9917a0b9426b81e8974317245c642e591b2079c2e482e516ca23745c6c67d0bb12dce06a88b296cb079c46c85c916ca2d9e2ec88d90122023c03980710cf62d9c32086f90e3d2d965b18b8d03ce2364048808f0ee6190446a840f14ca19ec38f86bf16e52d8e0f388d90b921dbc21ccb670bb10ebe18088b285cb236429181e7119a172430786270c2a237446a8b8d16fa23a42ce8b670bbe10e428241ed8a46027c1d788a705ca23043a48b630aae157c0f688c496c7233447088d903ce0ebc45382e5118217245b188c50aaa22f43158a6696c7238446c83af114e0b944608749022e1724047808d0ea6133c3df87d911d222e41e3838b072222d451688b288770f5c27542e5822e148c2ae85510182156c47088c5119a22bc45e87530c5629ac3df82e511d10ebe0f385d5075e2d8c21d8b6511c22e844664bb586221dca5d9c4cf09d12e86472808f011a1f4c3e788b911ba0f243b78b3c96cb23943a185d511b217245b285d888771df421d4b89899e1ce221dc0f9013e148c039806f10b6015c47488cd0f02232423d859b17122304279843b0e4a1ca439e874b11c222bc2ac854f017622f446280f310b6207c2828509080a103c06a83d511aa22cc00b81d514d910ee04f8b6317421e0421d88c8976307543064b8783aa182221dc08f0122236429181e7119a2e2446085c900e601c42ec85df0c1e1c8437c860f119a148c5d788e10ab21dcc45e82cb0c5e10ec455810115662e1a5d7cb971199205e02b8053102d2eb62b984e897430ebc04f85d50a46015c02a86b90f461e042b984f1119223043a484d109d12e263a484d10aea13a25b1c3af0cf6236434088e500ae014c3d18781102f13c42c843af91b20ebc47088170d0223945b183af11c20ccc04f81e71711205e1d788e10666027c0f38817171322bc175828e902f1cf446c85c9053e0a6c40b85d896c70d745d04817811e022c307862d042e22aa3f0c73d0fc10ebe19988d9075e205c33d867d1712237240bc8cd06660ebc40b874b115e0d7445c877d16c5205e07c81e711b2172440b8b618c1e176240bc053103e205c0f388d90b922d842ec4ba58d9217d25b0cb61171f18bc30a88dd115623545598b7d11722d8e3e388e896c3183c029881f0c4e205e45e855901960a6c3b943af91b2239446686810e861e6c3dc857711d207a63c388c883cf23645b088e116c62e940f381e883db0ebc45e41e98b9206145c788ab032222bc45c852303d2027c40b88c503da229c2ae855f118222f43a483af899e0f8c27541ed917222ac0f4809f102e23140c2852305da2ecc06680d5054222cc19982c306de2ec4176810103da0eba40bc5230aa6155c46688bd114e05ac01e835385da04020f4c1850549079e5d288b916c62d84470852305961dbc5d688af06220bec18988ab1166229c1a988b506e20a1415882af01aa06cc0f481e7037a231446a8553102e22f421f84050c110d4e5b088e116c62e9445c8bad115e0c4c45382fb11661dbc16581850baa023c5d788c501aa2ecc04f82a706a6239459e8baa9767148c07d8bb182d623325d7cb6111c22d8c5d288b9175a22bc18988a7062222ac3b782cb030a1754291808f0aa6205c46688bd02d618bc01e8443020212f404f88dd054e0d4c59e4bad8ede0b2c0c2808f011606444558305042222cc0d9827d055e0dc41bc88b50f1223a25d2cb6111c22e9418b830d115606444574ba596c223845d2860f0ee52e965b088e10ee623640c285c916c223845b18b8f1156064445785d5011e023402b805507920f1c1ae88e50d7a2e943208bab972623725d2c8ab16c623642e48091011e01cc03888d51726237438f86bf0df217dc1c881bd11652e4e3e788cc971f023c045820d042e06cc307865b0c92237451f88d496c72d84470818511b2023c046808b171e2e4c45c8b63115e06444558317042e19241e388d50eae1d7c474839111652d8e39285c9061a2d8c462881705420d745ac88e496c7023c04687610eb22d8a5c9cb93174a23725d4c2fb05412e963ed88cc97272d8447081850a462e3446285530aae233445e88a702d62e9432d876f1156064401e82ed115e2e4c0804ba596c223845c688c50aae229c466816b0aa622f40c28523174a22cc5d488ab032200f417688af02020bec5c94ba9811e022c1828216974b1d7c3ad88d516fa23a25c7cb6111c20614047808b0c1e2e3c46e8b8d118a154c45e862f0c2a) (ReplayFast.packedGroup 6 0x6a601381a899ab023466a4c77891631da65bccb9196d2d5e0148b569a4314dc5214d1f80860472689c4c108b533a6214860c8ef31de41c589c119d20c5c66d89bc99d3344c3bc838b138233a44d94d1d881e168c26b8c6499d31efc67489bc9a370c5c6744d1982e20f2268bc4b5094e1c8268ac71b09521c8a689c779071634464e08d0f937634363e189b296132c243034d0b948623da684ccdb1381341e3e589b29a0b1ee44d947798ef2183c55889bd0f1227043da8783137d340e1e7860899d707fc22e4cdf8086047a66cc1b319e12fde18b8ce6900f068c2f547f982720f0a3bcc77912a2201c4cc8ceb137a1d5466f8cd905960c5418488f7126a152c535469b89ae26ba34cc6990d360192036c7f900d920462078bf68feb014440887f49a03168c67fc4d70a0933f62bb89b099e309f43b080d519e133ae18b8ceb0f1227043c18cfb8f6e26fa672c6550eed336e3df89b299af171c4da48078ef2254466b82cb062e26f418a88f70612201c49a47e38fc6000a403c7410eaa26cc2a4876c8fcb01443f2880699af1de44a88cdb0ec2339447b8cf9137a335c29b82df0ed933e632f877299ef181c4db4ce599ca09d44dd8cf5137a1f544d94ce587820d344df89b319ca33d632f8cec99e7010c08c4cf185a20aca677c185052133b62af8776837f1d7c0df85d30bed33963e589bc99b7336c4de878919b22702671c3d70bb9336e5f189ae99ab053c09c81728ef30bf446082c1039e26dc66d89bd19ca33543078ce70ef226d430a8611133226ec2af827519c5335617e8cdb137a339c66a8ceb937633a632d877299cf19543b94cd585fa0b040d981cf136e1e2466a89c099cb0bf456e815105fa336c4de82c1078e080c3b94ce3878e0f040a1817299ab33544da4be38cbe2f8a670c65f0ef1336e66d8cdf8f12270266ec4d71361336e17e8cd98f7a1ed44dd89bf04ea0d341e04cd78e7a1d044da8935034a1ffa575c3f50bd11ade3558aea8d6b1ad403186b699ab171c3ab86c50bed334e0e782c099a333443ad876113a533464a9875912c9333e4a5876112d9333650387591391332e0ea82c89993018402f86b8998f1ca43928cc4874b05740b08a5c87470e9403d83a2998b035429a850a998716342c5806486cf0184031836699830c1c3ba4cbf8a4a2eda65ec2a50542051c0634cbb871e038c1614cb98f0e1e3c4bf4cb793c61e244b74cb58ebe32ce2e7873894b3296401485ec996312542644caf8b8e2d72656c5cf0bed32ae1428371055d32a632d8bb4994f06140fa4ca5833217aa651c57519431d242724c9f850a32763af8a44993713446144ad3806e2b4a64cc75f0e7109ae13586e50e41325e012802909f5325629c84d116c9324e2a98ac4992319342f84c8f859e2f62646c27f04fa252a645c74d0e9626d2644c5cf14bd321e2a784f8990b124c38f4c8391aa183c32d8bed115532060ae852098ff135c39c4c7d8b8e17244ff4c7b8ec228b240ac1910bb11fe640a87f898f309fc39c4c7787a211e263ac9df0ab22672639c40f18e316646324c6f807a027c07e4c6d804a00a427e4c6b8dba2372634c27f0521319e066850a98cb1d742824c63837a17ea21ec6110879318653788ae98bf193453c4c5d84fa291a62dc659102d316630885d698af1f3c46e4a7f8ab229fa62ac7cf11c9314e29684cf185131463a48b5c989f2e4c4724c4d8f722392625cbcb0bd10b961728781189510f61f1843c98970b9447288cd0f721e1c4744c498b8e185c5f54c478a9a28da622c7cb11c9310e13f8c3f866a2f625f3c5c717bf1a2c5ae4ba7862a0efa40bc0910116216c039846108c60fa421942e585ca238446687bf11d21df461f42e5987e0b945ca43af8ebe2f7a172c8cd05ca205c61f88cd0f86237456888d50eae2f9c464859b0f56023c046836f174e0ebc1e34be78122023c35f871f17ce1a5c46a86c911b12e9e047808d174d310626b8bd495c718443ab8ae2987f014c02b8594987b30744574c3b8c76181a53fc65314fd30e626b85990a5e141253fc091011629fa61bc52d081e30d625e843c985f30bc4704c338c9a1c8a618c1a50c7e17b2614c74916c929be047808d061a29ba613c27f0525308e2e485d88ffb1ff40364bc3878a2ebe1b787aa96d718e42f44b6387221eca40bc52311920234045805300ae23342c88595102e30a45b181190aa2156c2ae82cb118a22f4470875316d623a46118a6b0fb222bc18588b896d715746134b63919a229c5d788e10ab2153c45e88c509ae16643be8b3916c623a43ac852316d623525b1c59909ae148c048808f17ce190436b87730e461a9c4688bc30c822e3c17d88ab115e18bc3a58b62985f1efc4664c2d89ae1422614c77d11d2166c06685231852231426b87590a1130ae35f871e9853153c4748c278f7e2382612c7d511b9308e307861f0c6223545be88dc98431d8460fc4d70b32142260ec08d01160c4c2ae8c029837135c5214c19811e02341c88c1786020f1a60ac33d0f35304e46c86d90e3d30464708c0f8f962332606c3330f35302e0c881f498131ee44664c07807a07d2602c06f10b6041c04b80f09807030408f4c01870e22d25ffc30702392ff632488aa97f71f544704bf98d822fde2e785f4952f033454b4bf584fa0a425f9c7db11712fc646e87d51199))) (q (ReplayFast.packedGroup 6 0x2962715c7ed036e006c0fa4e2987f617ba6dac55f1b69389e26789d29c4b265c1b8896497832f044fe4e238aae3302710c0e71c3938062ce8e009c3f386c0ea85210b5a37e270ec5550842147270dc1d5085237e270cc083010e07e270bc2ff078109263998a66848b091412481f09c2b272c6f589029c27154c6ca4e1193ee1b0c4fa4e0f931e1b0c4c84e0d8b92272a705c319060223ba704c1b31745381e41a8deb10410ce619c818d18d138162af8d949c0719343b94e01899e14226ffc27f067637f605782929bf705541e24df9801e002c01b4df7807a07da6fac6951be137ce01e84429be318e42f54def8dae18122c0c989112e255a2bec5810afa1fc26f6c57509a237a26f5c5571b0d37a629e8b6e9bcf137c0014de58a9e1dc26f1c8d3111a1fea6f0c6371341377e2a38ddd807a376e0b580fe9bb315446ebc0e70a3537560dd81b71461374e2a884f69ba317b42f4823b0351373e5a784c89b9b0bfc6e5c0e7058537260de8ba29b8f259444b89969b8b2604180894e9b870a4c19987a29b8300540be8a589b7f133c2824dbd9b7a26cc293899e9b7b149429689989b77173c63d4db98c9a17aa6dbc37f148936d632987709b670c643bd4db1859e29126d7c37f056136b6259842a9b571dfc4d24da98c7618126d3c6a70bd136961f883d49b471294264438187060e043fd4da18aba33026cfc0cd058536762ae8d869b371dfc5074d99897a11026cbc5591b2b191c3b84d938b921ce26c8c55f0ee9363e4f289c70b32275a464c8c9001e002c00687f69b1b27f43ac89c69b170c1c3b94d89836607da6c3c3190ee936163be89d09b0724e42cc89369b0326cc4d88599135d35fe6bf82dd05d224b26bfc90d05a6243a451c335114535f66be8d7f13aa168c4e24d7f8b3616744e14d7d93e2274c2cc89e296572cac4f64d7b93da15dc4ef4d798b6216cc0074d77894e12c42304d7581860d6c1514d7381aa14326b8c95d0d0225626b7c91d0a8a24526b6c9fd0c5a24aa6b5c15502e535a635b806507f217ba6b3c25704b6060a0e9c1d30c193596321860498db12c425683d480bb017402c859518d9358e01c80350a3935863e789049abf129c2664d5d8a6a290a5d1c5cf0eae2e8a6adc37706fe25326abcd571ab3283c34089fc9aaf283c6aa89fc83db07b44684b5998fa2d626aac5c90bad350e6a18a090d0227da6a9c4bd1aa300f42204d4f93fa24ac50389650b8e1d7c5cc45b9804e009415245b58b7201f42da4d4d82be03ca6a5cd4b1a9a15142a588fc9a9b267c2a488f49a9727b44838547135135261f9845a9a770fa422d4d379a7634da529ca5313d1351e314863313f1012604580489a8b351448782d711d5351617682d511dd350e33f868b13e9350647d80d512a934ee69d89c50a6e23f269fc4fb029213da69ec0ed058534ee297854911f134e6433852f10ed349e0088d269a6f27b44e78531120d34d649d89370a5e2512699c061025d34c601c80370c19140e28182b2912705fc4494d2f91da0c1c4964d2d832229a2695c611124134a64ac830711fd349e05d8d25854a0a8c11c81aa995f0ff427b4be78ab22f5e3238776914709fc1708bd6913f156444dc6530eed225e3af888e912708c40d4488f850a0dc416a8a44911714c452148878e923492441c749195d21fe3a28be690f7149c5e34017909a005a43bc83510fd21ce419887a90df20ac439486b904e21aa42ac855111d219e41e888690c72144445485f90b2220a424c84910ed216e417886e908b209443348399042217a40fc84510c5204e420885a9017208c40948019052202a3fbc8391001020640f87f68067008c019404980460122022c0230089011e01180468037020c00d40418106010200dc02b003501060158040801f003c040400d801a0202005c00b0101005e44b801690ff21fc00b487b90f6005a439c873002d21ae4358016911f227c00b4887910e005a445c89b002d220e451801690ef224c00b486f90ee005a433c867002d217e42f801690c7223c00b485b9116005a409c863002d202e43780169003220c00b47f790b6005a03bc077002d01d603a8016807300e400b4037806e005a019c033002d01e603c8016806b00d400b405190160142001c81300051fce40988008fdb204c3f640518fee01423f3c7f300a1000e3f380029a4b172452f4a638052298a657c615195d2d160078b44949700bc5254be78c362f9a662c7611989316e2ac8c5a967b023c59e4cf5863633d25f6c2ff1975105630b8bec84cb021c13240db805a036a0e1c02f038500fe01884148037006c01f44bf811212fa020c01b0081348e18687fe996302446584af180722bc25a3c029168d2e3e3248b8e964f1f5459344cd81221332219c039086510ae01c842a885f00e42174431807210c2216c03908590ffe01483fe809300cc02444c981221322265c0910995031601280c4818f009406340c9804a032213cc08f04f109de0478276808b00cc02240478066011a0b9c08d02e5295601c8a5481e300d407840f3806a03ca07ac03501e9077601b81dc83b300dc0ec40f7806a03da1fdc02907f5032e01280ca84f7023c13d41b1804e06c20bac08d02e9077e01b81de83b700dc0ed4401805210021fec02907f9100e0148402835f009c0d741ab804e06aa0d6c0270359) (q (ReplayFast.packedGroup 6 0x2094327881f105e1d4479a8f2310de3dbc53588449923324478d8009000e001400b883d0f863d0278dc009000e00146488f1b002d324641180290012001c00280271c8e324441586a71eb13dd612c81da9ee7150475040259046009401382fb05493dc60048007000a34e42918823192e20cc2a1882105fe38fa7b7c823004a009c17a82a4904b0b2c17488249edb208c17e86511e4d20a6353882882f705ec0bc82909ed718e42f6449f893e12fa7b4c3d914793d9e4158f65907a3d8e3e38f409ec313442bc84e89ebf0cfc0c682909ebb154427d4f578c8a181a6fecf5710550d063a683411bf916ae2d5840b0a093d6e0a880f69de719243bb4823904620ac002800700123bcc7acc8551eaf1f4c41e4ef39de63d063be88589de720f477988239046001400380091e821e0c42a4f55815a0a627a9c53d10792db60b2826116d93d460de8cf09e9f194c5544f4d8b3a3bda7a5c6590ef53d2632d8f269e8f07643064eef8d9e01b2629c029004e183c2f643858eb60e1406882b0905300a401386510be1209e01480250b0e13f2411c823104e20a2203c407146120a60048007000a218c41e87bf10b1209e002800700123d0442a882310b2209c79b8845107a3bbc62982d1105221dc6f688731e87153c64b4ded8e9a37b2629c82310b220f477788211c0e0c647a185230abe157441788330aea314a777c005000e00247a088550f021fda629c773099e16746298eee905320a47a2c37f050a3ba27a1c0250046001418c8deb023e046c0b780f69e83208c799c8590f7220f277cc2a507620a9a411c8270012001c002877d10463be44314efb89ae348277cc005000e002442a87cb1079208e0028007001221547998789108a20a43c3827d1046001400480071e66211442a833d107a01744198f3910420c643b98efb1df1208e411883c9dfb1df442a482385960b4c167885110463bf43b94f3f81b2142279ec7550ed93cee3148ece9e7302b47624f33804a009c7994f37804a009c1ae82a69e6b151441e48258b722092799c30d05493cc63ea883c9e5f1cfc5d94f2d8aaa146a795c1cb071a0b1a794c7410e71308e31687410322308a793c023004e3c82792c82b1e471f6441e4f2184ea085a78fc4d718f53c7616d8c9e9e37215440ec7cf1079206e302868d8c121b840ec45cd89a2328200cc191103a206c00c868d0b9a299a78cc213042e093413d429983220a6278bc33305253c560de875f0bed3c4e0048007000a190432d881f1892202a788c5571e1f0c6c3ba4f0d80fa10b271fc025004638fa2e6c5cb0b9a28f277dc64d1df62102785c0ad0e9a0a4a772c40f0b9e3b92784c4cf1e0f14ac5214f058b46290a781c11f023605440ba4e7188be39c42314f0189ae2f4a77fc6150b8e28ce2078a329aa7103c6a94efd8012001c002865b1df13bee0048007000a196c5ec880a87bb0f941ee8a3c9df31f3c00b4ef78a4a133c5214ef5907a3bce3e3882a9de31f0c00b4eef8012001c00288410c762f4c40f4eed8fb6005a775c2d71dd31d845234ee7823205540ba4ee58d8228ca350c19318451a7e350869f00c93b8e06082a29dc31d742854edb8eba3b6a76fc40f19893b761b1836500c93b6e2078ed98c4617e276bc3cf08653b5627d89c09da706942f54ed18e860d0c17081911d993b3e3a58ba09d9b176439a82909d970bec17c8d369d932334006800b10cd3b1e17d82c09d8b1d3419e82929d87055c07842478562091c1594ec1839e0c141094ab989f213ec0a58ab894c335d45304ebf8086117a51fc5cf147d3af61f98e829d77003400780349d731b5c3034eb78a3a12c45784eb589662bc2759c19107c63932758c3f916d53abe0448083088622ea756c62f0bb13aae1eb8e849d53025c0624ea784e61c7a752c6a713ad3a8e312891e9d4302b407e4e9f846a09e25afc2e316bd3a7622483cf07f93a5629a8e94974306445d04e9b8c762a2274cc02b005e302c44446b38d621aca5d2c5cf17490146028880e8d1b0f9434685da9d2f02b42754e95881e17d439985049d2719043bb4e9183ee07d411582648ba7174c0db85f69d1f0f4424583fc9d1b18f45744e8b8ca63a261fb85ec9d0f13442724e79880e39e2742c09f09f93a0e2a684f69d03154427c489b8abe226a73fc5eb0bde194c1fd4e7d85ce2d7a73dc3f709f539e626c850488f32974643809708f139de2a78e758c761dda739c11b023a05040ba4bd78abe2f5a5ffc0e70aae2ffa51bc553146d39c625284ca9cdf12f46f94e6d8a8e00f425e8635088111e62a78c8709ee397406283cf0ae201843c584ab08f139ae34a85e89cd318e435385ea9ccf282c2e489f89ccb03341584e6383662c32730c15b0139397e0e882c09cbb04ec04c80c49cb700c40158d9910e9396631e8ad49caf10142204b8184fe0cec5c04daf850a36ba72ac4890991394e457800b001e00344224e518a5e274a67ec57f19f9393e0a2811e9c9b171c30b85dc9c9700344054e49801a218a532c68b14c9391e3268a889c8b1b245014e438a9e157447c4e4187ee17c271fc0e7023538f61fb84f6830f31a419c8187147938ee1f884f69c7334b44f24e378b92250271ac9410d86250a719c3e3087d38c63218ad49c5f1b244f4457d93d61b0c4f444d58afa37a4269c4d309aa1f8a716cda9084e) (ReplayFast.packedGroup 6 0x3b5c231424b870e0bd402f8f330276050419883bf0f1a092c55782a09e670bd41514f3184ea1c6a793c65b1e4b0c143b94efd8cfa19c2281c7610e6e140a77ac94b12fe37244bb4ef1858a3dd41614edd8026031a71fc2a50542051c71f4ec185420d3e1a7835100c93aee15282a10bd617b40a384991c7f08f40324e1f8c922a4a70dc31106260112703c25d075201f437b4e018a6a2f4a5aec67d16b937f62a784f69bf3126c0a580649bcf13746f3414f8ae21e3c0a78139025d35a629f8a6a9ac71e8c698c4fd0bce0a9a661c645039a181a5cec7430d222e7265ecc91078605b40324c9184e60f02435c8b3001a002c007886a98e709d43914bd595c626543e08a1a95c71ed43e689969073229c006800f001620e2563c27d0ec21d2c5ea4ab984fa0b341574a9b82ba03ca530c1470189296e36089409483243449f892d1262225c4974a3d9392327c4b64a3b811e022c108876f041900160028a6090cf001476e4859800a3aea359c0050d651a7e002869e90a3001455c484d800a386a420c0051bf120f60028e1e906b00146b44077800a01da03ac00500e900d6002803480f3001403c4037800a00da419c0051ac500e60028038905f0014698482b800a330a35bc0050d6d1a6600286989047001465e4821800a2b1a3f5c005153513560028a5a832700145204065800a0192020c00514750066056816b0032064c08084d50fd601021dcc40f15c509ee24c83fc848b135c639418b8c363b9202ec23504f500a6122801700520c34431877d00b900a6014824506ba001400b8077054208cc13c820910ce1dcc5934029800a00dc01a818b058a0014014807500ee1cd2140c35d07720a02014c245002e0d741e0830d005120760a083c48e6b1df43c183a8867f05140b94245848a062e18688630efa062c42f4245800a02041ae8075006e00d403b833f04ea09cc39a877d0f461e0c42f8cc3048a219c15183c30292031c0888ac90f7e218a39ac6a70b7306ac150433f86ba1e0c12283c08503050415142458efa0b141d4418b8f7e219a02ec7bd10bd00a6014886280b30a8c1538311035500a63de87c91dfa217a012c1bb048a17da011c18f031228f200cc18b05020a52004c2fd058d001e06a80fa800b001400380091046006401288590046218c79887c1109a21bc01482fd1e4d00a600380050012016401288590046218c3e0886f1e6e2114014884100ba207c309873d067e202c1748b7e8047009442c8019104600240038005004621bc54486591de220f202ec02510b20064411805d10a2191c5448ef4804b1df402c40239eca016200cc0591ece0014004800700b220bc00c833f005221044118f37108a008c16583011042218a011c0050012001c012887300463b042dc4023800e001400480591e6e211401288731072008c43182eb1055008e00c8501067e208c00380230ee61cd441e881d1e4a0b0c42686411ee920ae0048005000e00a442080591e6e211400c882f067e20863a9862b14d500964178009000e001401285b990c6017641e8e0700b10096014884107c61d244118009000e0014012884500ba20846c5883d1e4a20d202ec007000a00240128845005221041f18019099e1d2419f8e9680b30024003800510aa01646fe405b815a0a3a02cc005000e002442a8f33107a208c1c88005000e002442a80190a020cfc3e587cf10a221341808f4905820b0c3c38a8900ba1964320881d192220ca00cc82300b601640048007000a21dc41e801910aa1f2c3e987b910a221bc42c8301072216e47008e3f02e60f0c3c4836a803320f400c8f63105500660028009000e20f400c88631c0f1efc7a04019800e00140048f37108a21dc7a9884d10463d0c180883319262a247038f49105e0064173880a9ea720f4792c009000e00143e787c31e82215271fc823071e03bc1614c978cb61dea19fc8230012001c0028523067e208464b88631ea621dc71f82ff1e493d4e0048007000a325c43185011a71325e19f88210a463304411433f867e3d4c419433f8a46325a14cc64515b50a3e317829883270cfc0c9828e9edb03341644f6b8e96228a7acc0ef05910d161a280a9051d3c9e32e8f269e4709341e34f1389ae3c8a40ec82300b6001c00280f3057e01ec0a881db078e190413c47359046001416082c50d1f0e3c07940238012001c002881c8033001c00280090b7221143078023101600a442083e30e96183c0048007000a3c4c14c85db002e02bc053868f0031008e014884107c6001c00280090b7221143a580231e92207c00b85c710fe175c42a867d0efe212214cc19105321cd45334f3582a20f1a2e5c3db0b961772581c0cd16053c8e2d185089e3705ac07d48359e262132413c57f197d20760118f49103e005c7a18835000e0014004883d1e361564417840f103a215441387f718e3135c6384f1b9506208a760cda11045324640f8c91105d380641185571c7d324641182c3019a039c41a84cf081e3b82629c15102e5009e3ac8e008047208c01180270c923b02414c4cf0a15209617f80e715b900a60148009000e00140138c9110c620a442a87c9109a3dac0048007000a3244431882910aa1f2442687cd10de3db4405882518a63dc439d8b7f103d20a60048007000a32444318029004e3cc442688290d4e202c2f88df118a6)))) (q (q (ReplayFast.packedGroup 6 0x191c048808b00e2015c304845d080200545fe81d8967329c4457808d117a191c5da42f1811a22f45f288c505e22dd45c788b316722e0a5bac08d117a1f8402a88e917be1b9c0f4809f14e222bc2ea8b7517f607545fec2fb1a492dd65ef808d117a2f944628647119a1f84460853d0baa0244045807100ae22cc59c80d516ea180c0ec845d17e700542004bdf8fc2230404688bd17ca2314267864714e222bc466853d0c0a2f7c3238bf185f61dca5efc8b3167203545f84bc981aa2c32538cbc914e12e863218c2496fb024404580570c0a2b5420d85650802118a538c7e1118202b404688bd00aa23a446688d903d2238453888ab0c962df461241e991821d242ea80910116015c5f28647118a07a47c9846294e31f844608749011a22f43168ba08fc3023445e82e500e201bc03987e111c21cf45e488d914e22fec0ea81cf115618b45ef8e53174306442e4805511d202440478ba10bb2237433d86dd0c861c725efc05511d21754037805316ee020469380bb057a1e243c3813301392dde1f481ec94e31f8447088b300aa23a458b808d117a2ce446685490e7a024404787d50eda23743078a70961b09f415947e1811a365c45e408d919a1f8446e808d17e507b627b81ed09f929be3a18bde947700f4131408d961a23843f088dd147629bc55988ab00aa23a4047808d00e201bc0398785078e23641868ecf1ca529be02a88e90fc22374466838b116a315402a88e9161a238460c88b3162e01c4037807314de2acc7298c4d11552c364668c250fc301544748b8b11c21b7446685470122023c390864511560bcc047809100aa23a436e871f0cf62e2c470873d14762ddc2ec85d70fc20f5c58688c096ef01544748b8b11c21cf4396876c961b0b9402a88e909ee1e140f34a3b80aa23a4315862711c22e2c46e42f180aa23a40d98a3b117a0bc4307862718d6181a178c2f111662c5c4668a3b117a151c0d98b0d0c0e2ddc32088e10e7a3cf25bbcb7711b92f2602a878511d12dde4668a3b117a12f40d98b0d0c1a1014303854708821f5401e8bfd11c12c3602a88e90dba23742e1c8cd0f9e2d9a178c8cd00aa23a417888e1183222e42e186dd1791170e51d88bd05e223845c788ab007a18bc46685470366183430384050c822f32178c05511d22ddc45c8391147622f4617803d05e218ac466854703660b2406680ff0faa170c46e84410dba2c32626c05511d234b45b34c2f915606cc02a88e916ee22e4600c39116950bc616582f305e222ac45c839119a528ee0d98a3b11662fee466805511d20ebc46e8bfb00aa23a41d788dd119a30645f94a3b9476015447481b3075e237446680d5118a2f945fd4bf1880a108428588c4970b23345f28647118a18242988b84962f0b5c16d82df117222ac55988e094772ce40d988cd162e230429e8b75147623825bac8c117ca191c4628609099e2e1259cc7610eaa23145f288e0962f28ec6cb88e0947701544748bf1075f1b7458b4055985e3e2c45c80550e861d2c63088e480ab0ebc5ba88c105ca3e2c45c85d500a6015c02a8cae88730f5c6f9405596ea23042a788c5119a01541d788bd1f1622e43d28ab3115618bc21c8a3b16712f366cc88dc9477024404786410dae1c8202ac3af117a2dd446082e51f1622e42ea808f011a01c4037805500a601cc02b88d50b8e185462d88c51ece157421c88a7179a004400983fd09fa02ec72981af0f1a1dfc51d836b06020f225e6cbcd119a29bc6264bcd8aba316c03780f311aa1d5c46288a70f4a01cc2de82e5011e0234038805500a6015c72980c509fa0ff400a83d1035e28ec1808add078e04bc60085710e72135c4644a3b91aa01c445981df19e228ec5e64f67875e17547c588b916ea2304172805300ae32be65784f91e87367456480c4995f004c6574c5b85ca014c02b8c870a9e37f46f58ac907fa301600980c4902f2a0c6f580f0875f2dd446082e51f1622e42ac8f4311aa316c46e86c5150622cc1d78de5190e37f43ba8c05089229ca1d7c8d50ab20ebc40b4c5b9926316a7a1cb75118215647c588b9119a02440458be517ce191c4628301063211842ce87591166229c20285311ae52dd64668c4d16ea23547c588b900e201bc0398a6f1566394c4558f430c821dcc0c8874905960c0418c88b3114e09f45f04b7596ea3d0e3d28f6496eb01cc038806f1f1622e460488e514de394c7b385c70eae1e94047808d1e860f1c1e4834d07521dcc793860f0cb222ac5ba88bc9e870c0418b88b311563d0c30b8f8e9ecf024404786bf0d8a237438f87210cf619647b34f9388c20f3c2004f918aba3a4a7c7c5c70bed009e29280269f1b05f40d54f8b8f8e23327c4c75b0b8e185c5284c3d8e921d2c61e88c09f0f085c10a817d035d291e3ad8a468b07168c5e943df8e8a160c1ef84e49f0b1d145db4f838c761dca7c0c2d704fa3dea7bfc2fd19a53df60cf82a695b300f41768ad89ef70de45234a298c7e28a27bcc2a5012e208a102c2c9040a0b0a7bbce8308653dc61f188bc9edf06dc0014f67910622f25acc74316b12d763a4862716b9304e048808f0cf61a046094f65967223327b1c7511ea7187c3b64f498fa623327a1c08f011606cc0de88ab062e196c10a4c0184fa09fc60088b29e8310146f74f37823e047404b80f69daf030427c4aaf88c2) (q (ReplayFast.packedGroup 6 0x14c1a7400580a63b8c15280050472052c1b44f3d847a08ec1544f398a3214842aa80f09c97014c0078e4a97c3014c162860917c2181a797cf2f0f921f2c4f54f2f93da1f3c5084f2b8a363c6e04b80f08977103425d844097d7185c2e3874b17d53bf612d81d89db3004453682fb012e3492766c52d17a53b163ed896697ab2f5450b4ec380a60fdc71e85e90bda34fc24d823b00c9325e18b877488ef06f476c43d3862e325a090c4ab07a611da052c6490c0d02563f887e3014a048404a4a778c9629da758c0ed05913a560cc8d669cfb004c0794e558c72181a716c41d0a3137fe36489409bd319745e64de385be24b26eac7b5128d35ce13983c89a07168c3d54cfd81d601d2661c4a31ca932be26785250a09320e0e4821298d718bc2eb4c6383ae181a630c37f0f55317625888cc98b71b245704c5990f624ca62bc6c91f1131562938bd2989f290c4964c4d925e0a144964c4592e606444884c3d859a0b844874c358fa624c2619c05300162162617c5c718b1296e4a18a5b127d309667e89b30af2275260ec4a30912132a60cc5250c22103c1f18c349827039428d4c11815a0b8c78d4c0f94862422604c1b31f1d2ff667a890897f7014c006800f001621525fac43317cb117c230849108012f860ae8a5497bf15d45ae4bcf8086085a5e6c04304292eae12d884180a621025d2cb5b12092e563458414970b0b9c7aa4b6985ae2e525acc63b170929be3368b5894cb0b445b446f38c222992350c6850d411bc63ab8ba48277014c09d80648b271bc403f86f28b1f163c03085928047189c537401f803e008a5d0c27f1d892e5e0178dd4972b1d647bd4b9384fe3ce25c7c74b1d992e2e3ae8e94970b39647164b7d9086378a5bbc5c91df92bfe3ad8afe96d31d8462e45ab8eb216aa532c74314c92d9e1708f5e96c31aa475846a18e961a825aec74d1bd12c763a68e7c95a71d846b94ab98b922d72550c6e1198529fe2948f2e94af1d147b048e98eb23c4a472c74d1bfd238617e8f2a91bb026c76148d988be1294231481f80a60034005800f103d21be029800d0016003c43748d5963a2346029800b001e003441748cd80a62b4a420c00d108123164df8a1b004e2742460c1a90bdd22f6183889a9173194c3b948b587ee13f2459c2f507220b023f0c37f158107b6008819f1045024607f8b0303e9023e3a38343059a2fd2037cd0307f501561bc81bd1571014e029806f0fc201544688091011e30cc0f6406f80de3d92029c05511a21f84048808f0efa1e1447288d900a619ec33f8c3311b922be0de85cf1db51f8646688e118222e5c47242e5960a158a0f6c8dd03da1f0c46641e98b3a1432046c0e705f20b12040c011018901be02a88d10cf61a9c03740738e9a2f82038c8231ef20044778406f91ca014e60788e10102014c45a88cd0f1222ca029c07300e201bc729805311821d14466857f1829020602a88d1119a1f3c3e988dd18be22e2029c05511a2303c470808d00e601c403780811ca61d1c32a805311aa07a46f287870f121e1446288c9116a23643ae84d704fe32ca045c6551155020602a88d10caa023c045808083cf0c3c1524053811a015446888cd03ce22bc00983f10fc20b946fe8052915f07a40f3808d00aa234431f88cd00e622f421588af0c0922f6046805511a218fc6f28c10915f1b7462b4081834a2da2029c05511a201cc172805309fa0fc4040842b14ad014e02a88d100a622bc2ae84f318620312457c05511a218fc0298e7515260c6c06248ab8aba170e18d877683cf015446888cd14fe1f82046c8cd0fc2023445581e711aa01544688a7f117a18d42e141e780aa2344310862311c229fc45e408d919a1f84455808d03ce22bc46a45038a06290a457c8cd115e22ce3dc88e8915f2e2c5d545c38b862372453c1b31541170e5c581e9981223a20f3c54f118a233402a88d114fe22f40f388a70a8e00f42078bcd00aa234453f88bd0a9e2314207875d0122023c3268f491172391c39088b30d7e318a046c055011a23420f3c05511a21574046cb9311ba015e326877080ab079c5b0805511d201c40378073011a015c72981e91716320c45741e983d223720f6c5c311d1015e04688e516c207b402b88a7119a307457d88c10a46155c2af857f118a2f3c45e41e780aa23a40f38b6696eb14bc60f4b73813e0aa25b0c8e1119a02346224b3d838e0b0258bc011019129c6187855b0182337a0f6c057114e1cf461e88e083cf0154474868b1826237202bc05711aa171c0f488dd011a079c472874300aa23a46098b61115d079e02a88e90f0a079c172808d11ca2364340874314e207a446e805711aa171c2ea8091011601cc0f688bd16ee22bc3078b170bad07b604688e511b21a042ea874314e2015c46a85c70c2a175c1eb81ec967316647004b1787ae3ddc22d4a71811a23043a481e911ba015c46a85c700aa23a44728c11182622bc30786591ee2175a457c05511d21754048808f0e421b6459e47e18f9623820f4cc4f011b01545ca4057919a023445e805711c22e840f442f1802205f441141e980ae23843f0808d117a015447480f90baa23345be86dd1849015e02b8b7505e22e3c58b88b280af023445e87e100aa23a45ef86e703d2027c4608be5118a133c53888af0baa1cc459c80570c062fec5b98b8480af) (ReplayFast.packedGroup 6 0x2e32801c4b502c2097400650018c1e18dc5c3842113593ffe07685209ffb09bc11246eb8e9e21643a989d30ea2281c37587631ffa14840ae8fed1fdd3ff642c874f0ea6274c3a88a070dd610a47fdc9f10fb2265c7fcc38f119a0bd41c68ff798660b127f9c00d1af13fc60ea885e9fdb0afc7fa860c98df0b0430682f51fea3fc2375c74f10b21d44503875313a63fb463746e98dd61ba46194fed9fda1d8c7f985211fde3fd636f86e118653fce214860305920b0461982f50dc23fc64cb87d7142931be3a7885900761d4c4e98751140e31bc16082f51fc931be4858fed01b6075c42681d5057a3bb449582f30ec631bc7f7ca15164e27c2637c5190a461814066892b121638c431c89ad18de34927f6c0ef1fd32a9c7f2c9970fb227c27d3c7210e3208dc13b48598ea221641cf8fa701de16cc57282c91fca26347f587b29fcb3f947f44feb8b6603bc30185209fd31f5c3e68fe78efa284a7f2c8591f4e16cc1cf87510efa1f343d986dd14093f2e35b871c9f4f1d4c6c28859073e1d4c3a889c90f9a2614553815f1f4a1f244e64fa58dba1eca776c2f719a535e62138429001600e2674c1d5001a1bb4674485990b21d446bc8ae51f9535e642c8ae50ea635e47d34877801e002c00688769af321645728fa5073a35e47f18a550dda1b747e88ec9001621bc0068eec9af321647d28ae5073a16c46bc8ec90fb221ba7f1c521085223427d2c8590ea21d4c1648fe103ae210437687b30b623e9206dc1d7109a1482049c09301b521663a888591fc3279c3e5877d14093f7e23684b709220f527eec35b02e53f6e3ec898c9fb30524063449f887e127c22148599f923f3c42c860d0852145c619839d0f6521667e78fc901da0afc0eb88590b621eca7ebc823018e017c0d54fcd8c0e075c46a4fc98ea63e967d289c49dcf08cc13c41ff894a10aa01dc75305f23f240ff8fcd0076038c0738fd310b23b9c03c81d505820e444c287cd1b093f560cf82a49dcf00ec07181ff05f23f247e68fd310b2039c2128ee7013e03043a989af0ec61cbc392877d0f0e27446128a1d09d13f4e0eb839d05813b9e7e68fc90076038c7e7860d039e3b9a7e7c6ed0dde30ca773cfcd002a00ec07380e303fe0be4302860d03ae216477382a5054634947dd85e5157d3e963e58d849dcf1d4c7d2898480773f340ff8fc91dce0be457282c505863ef40eb81d5073e00dc46684250dda18147e8803b1f9e3b8c1528d2504721df42f28369029613f27e7c7631f9d3e963a98fa480771d4c0608fc91f9a0be416281d703fe075401b82c3073e23342128fd115ca2614376803b1fa635943eb89cc9fa71d8c2b0403b9f923f3417c8fbd058a06cc0eb82c3073e07fc0ea8037119a10947e8875315ca261401d80bd02ea047271fc1a71c7e17ba01dc75312320bbc37684250c0a183c01d80491aca098c4e64fd19af214827e6c7510ea627247e482f91b960e447e5c98d0fb2279a0ffcfc905f2004406f80b315ca0b14161839f1f9a3bc404e8fcb03fe0a927e6cfcd1f913f3e69283570092158408d4fcd85f2037c16282c3073e23340e78ae5016602747e58fcd083e01227e6c0b301be027457282f9058a0b0c1cf88cd0dda073c0088fcb0092181431e8d249f97046409c81749f933b9c17c87510e9e1d4c4e98a071b96023407381d7039e07547e380370166388404e804902b2046441e83a702e204ca7e3c74f0ea2281c0eb875313a6039c3978725084e2c6428e85211382148c0b089f1119a20f46368fc713c53b9e17c87510e9e1d4c39787250f12274c5038dcb011a039c0eb81d50732233441e884d13c62c644e08ee710be1474290852318da27c47e3c3d716f13b9e04682f91b960e640eb884d070e073c07380b31c42148404e804902563b9a7e2c4cf0eb21ce27e1c24d04f129d631b8a749ddf1b447774fc18c8a31ca7dfc0bd05453ef60e782c49f770d6c1ac80649f732c1457d855f0cc93ede2a785189f6b197c2ac83050eed3ece2ac8ac49f631f4c4e24faf8c8e1dca7d6c1990bd936b63038dad0c113eae4e88fa98f7227121a5c34b13a13e9e4c28fa58fb227127d1c2f51ae93e860ea81c70cd10d2e3e589c486930d2c1a4806486af18f446a435586ae0d540324f9f88ce1fea7cec38705813e6e3a1874712793e667cc891f0c4227ca7ccc6130c5a24827cbc9fb0c5a24a265ec9ed0aea277a029c053197937e60298df89c37014c70d4e3f80a638fa760c0531d813aee0298eba90cf014c433485980a62162359c0530d651a7e029869e90a3014c428484d80a6213241ec053107920d60298834801b014c006400b80a6002a007c053001d35e60298d789057014c41546b780a61ada34cc0530d31208602988208fd7014c3f54a6380a6298a26ac05309a901160298044808f014c0234a5580a62952032c05300c9010602980409f2b190c36f841f0c153e4e02988410016003c00680390c153e2e36e83af0c0a107c4664f7b8b8e184c2eb458980a616242c280649eef050c7714005818200127b8c77d0f02278a0e1c7510eaa070a5dcc5c917713d9e11c81ae9c93014c0078e489ecb1d1c05082929ec312c425a8bb090c7014c43185b30b62002a431c0530b6616c40068d7910c53d7e029882b0d753d5602981a51da617b424c8e3e9e93255c0de89e6869f))) (q (q (ReplayFast.packedGroup 6 0xf527dfc0651f763efa641c19719053f4624b8fba9f9f03c47e780111f931814306863f03b13f1e07585209eaf06841544f1781823d723aac63f0c0d1d3e4b187cb12ad00263aa800912ae00243aa874f12ca1df43e589629dab09640ec4e2d8b6616c44204ce98e5a1c9440a47518c7a3b0a004c7511f9200223a8c75100121bae3b28767073a0e7c3d78fe319d20afc37547678f661d9c1648feb01b51d962d985b10f621eb446881d705921d9428b81d29b87002c0eb8eb098df15347614bc18a9a38b23a8c7511fc200225d6ca7714092e3627d8d3f01891bae3758765073a1ebc6bc860c950f09a41064a778f96279a42fc00f08463f4242cc1cf14ed213607182c690071b747ab47d7815a259c5d089948ed3109c01c476781de3f3a3b2c6eb05923ac47e780fb00691d4e2a1853f11e91bae1cf8f588dd32eac304466b8c1a1b7c370800c875b03bc1c782c8838710a41c7838d1fe503ee213860c80131d3c1d6874f00121ba201dc2fd1f7900263a781c3138203ec04f87670e5e1c945d6874f01f6027c3b4803b12921cc4392800912561f5c6e140098e9e070c4e08751140e1d4c00489d283871d3c7f280fb013e1da43b2803b0e9e25243a88a070ea6274c4f887d50f96285450d813312561bac17f81c30cd61f5c3d18a6107623ac23ebc7310e4a1a9c5e0466b829213c4062801101da3ac428e838f071a35e20e1c6eb05fe04cc49587810efe027c4a481b303aa070c15e866b017220843eb87a309e220ac28d82731ad60f123ebc7310e4a3c5a335c90b150226b401e8949018a217c03084270cd614841ea8c6d08f51bae099892b013e252437581c31b9634f453080c502820f0a0e1c1d70e621c941c7884103862c42375c2c5058203bc1c68fed085230ca099c1cf05fa04ca0e1c639178103ee3a78751140e03ec0e1892a8dd3286c3e589f083873f9417e81cf13e21f5450a81338c8a2f847bf4009801204cc42f80ed1f7a0bf47f241338e9e27043a88a07039e1d4c4e98a77026627f431f813983322962099c74f0ea2281c3a989d3039e29dc4d6876700762524397872507c604e4073813282731d3c3a88a070ece00ec4a4872f0e4a3ef418181339d2e242a004c74f0ea2281c0e7875313a600542138a770c1a18244d6863f0c8a27f450a87d7132e04cc2908ed5001104ce07786e91572283a07dc7690ece1d9401d874f12921d44503875313a6078409980cd01ce03bc076890b008a070c0d982bf057a075c0ea8841109a217c07d89fd0dd627040568803027120f63e48a1490071cbc392843a827307843a7803b12921d445038dd10c7a04e44d646eb87e2374431c83ad8dd6285207dc19103ea07c401e8261135a200c4e080ad01f605941d683c7132d200e623854d094e34ea0e1c74f0ea6274c09980e7121603b43a88a0701de1da43b38765114200ec4a48857107a28547fa860d0c0e38c42028429084e18e44d68c3310be27f401e824102ee064454380a103ea10fc0e183db100520f63a786eb8faa27c209cc0ad0ed21d9c01e80fc82671d3c7f2874f0ea2281c3a989d302660754665838f071a00342148b8d0a4104ce3a781330272242c01d89490ea2281c3a989d30e5e217c21385210a3a1bac16481b303ae27c43ea8a15107a2a0432189c11622003c2d78bdf13c520f63a789f10f96286c3a989d30ea2281c213890b0ed21d943b189ad0ad200f43bf87810cd631b41ea84fd091a11ea335c3f10cd51bae3a9874f13a61d44503842712161da43b2803b12921d8c1c7838d1daa003c302860d18da12b40d984550ad226b46d2803d0cd7302c4fe41398e9e1d445038fe505fe0b0c1628fc71fe104ce0f0874f0ea2281c3a989d3013a04cc7f282ff02720b12099c0110e9e1d44503875313a63f940998eb102b20e346bc8fff1daa1832099c74f0ea6274c3a88a0703c23f9409c82b90266148428d80db0842180c30081290ec627c42b487d50f96285450d88210e3609cc1de882b0f4504ce0eb815b107a002c42689f119aa12d43ea87cb142a286c3358783026519ae09f813d0f4619ac1e2413983ae0b0c56e8159119a20f406d884d096a04cc02f813f027a04e44f883c90f963f0c50d87a30cd71c4c302403b8ea21d3c3a9885913a6281c375803b08523fec28b8fe880771d3c42c875313a619ac800803b10be03b47f4403b90b21d3c3a88a070cd6400477686eb007640140af8c6f186612b425a8c6d0c1a181415e90071a4a27c43ec87cb132e286c55e814102e5401e6d285e51ef131be50381d718dd40163a788591fd240063a7803b10b21d4c4e986eb02c2400446682bf0ea2281c0e782b90cd63b5428e86050e9e27c43a88a070ec640143ea8a14a00b18e432185691a4e349442f84f318d940063a788590dd619ac76a87510c1a281a76ac161096a09746b3c00b001e217a335c6eb0e9e1d4442c8a070ea6274c0ea866b15323bb428b8b8da0061832335c74f0ea2216450381d50dd61d4c4e98763125640045c689ad0cd610a4288851705920b140b0800d04aa060c0c2819f053a27f439687250bba299c1eb8ed48cd707545c3860d096a400c665815f18663fd46b3819f0cd52e363a788590ea6274c3a88a0720020754375872d0e4a10845c3860d0c7a190c25a89fd142a400c665815f18661ba46b38a0f030a) (ReplayFast.packedGroup 6 0x2c00b4d338a72271263bc7b9212626ca512c1bd147d11563c7845485b30b644b082cd13250b6616c8a2496af1efc4f54593a07615be32c907888ab1e048378f6118ee2d5c3c3845502b215bc8268d33096e412c32c86470b2534ce007800b1a66100222ac78720de2d5c2b8816107520e9c846902308aa2a0a811d06f0f0e2d5c2b88161074e0ea4097908d0b2e3d841eb83ff0806003c03185ad096a408c83c402393fa270450789ad143628542e48022a0470c0480b860f0cb6190438f81ab18fa0ecc15090231a0b425468289bea12b424c4be89d1128e09fc7e250938f72267c848c9e7211f21ec4e2508d8f0e40ea845c7490e7e27e2841c00921062862844c00914061d5c50c5087942642164948f3b128d420e3ac89cea103284c83fc99520ef1f6c4f7506f84b2097463b87870f02183463e906f20ed41f64e0907b935a281c43d89d2a0f340ac50d8a130f8627ba83bc3d70c1e40b283ac7810f0e4172838c7310eae26dc49089f3127e2e1448047b58f6a28643db8a10a0df09741278f610e3d41361ff8403002634ca7b0c4530922100a1b4c06100c60da263bc449079e0ffa097c78f025d20f650d8a130f8a2652237d06312ca1d7c503412f88de082c0068255119a04bc2f281828f6b1ed441e429d853a316e39d874712891986288842a853b285c3a08946841705840ac904d0ae104be3c5878704aa09647b08011025e11540c1820b0cbe13e43ba829d0362017c7a180c5060e0e8a15dc2bb0ee9082e097845320dd04be838846f18ee1e1c127825d00f63d8400a801107fa0184248812f0ae2316c330871f0cca082c3ba854f0b7941ce3a585dc8cc3093c12e871f0cc141c612e90710892074a838c46f18ee097403d8f61002a00441fe806100c6124462d812f0ae2074c215851109f241bc32481b1053a1dd2833cd4320ce27ea837c781201a41b6127825d0e3d41ae004875b12c13d863c78f60a0d31edc8125067941a19f450950658b92177282ecd5714353d862378f610bca316c826c78b18ed40be39d874513793d86237902f08a6112422a801507ae10045ab8f6118b6018c3c58787001a09743c0904d0746417432f8ac90361418e3ab875b12b5417600681d318fa405c0c2860f0bba27ec4fe87b513f13ffe7ff89c0a09b09740e98781049e0e3482681b10cbe2b8a826c19715961c7c3315017a02e27ec3a489bea05f00541ff83fb0bca122c62dcc5b1ec305840ac857098b700344668255030511be3c7878708de115403e807f209911e682d80c303360192237c07d0f1e01fc3c383a9074e11bc62d85e507f2416c3c08f6108f216b43c5902e88f31e2c03e807f07523d8423c902fa07240ba7fec4af0e3d19a651189a9139e14b44f6447980fa01fc1d48f61074e376402390390cd211e47db46698cd23e8417e81831ffa083281cc64d20753d8603f807d00221e2c0ea81831ec2089402f812f0ae212ac2578bb098b701f43c7807f0f0e0ea41d3846f002a004430783fd00c2122c248812f0ae21e2c3c085ad096a3d8481d8c5b07ae183c81f865b0e3e1dd41d984f30546410c81c4afd999a274c5038afd1359410e7cd8d572086414e3dc89e4a09f24ec3dc89489cff1a042ed446f802a413c2f2905308de39fc1fd864f20b9418608d811d02820322828c00920a2273a82ac9bb099e27327a4cf491239414e827878f00fe01f43c383a920a6412c32690550b5a1e2c3c086530c9a40be815902ea0bf3804478505d8f02403282dcfbb20b30bd4150505792da133c4b5505580fa0054008878b0ae2164c097806107f6112422984b6a0a7179403f80150f1618f40ea83fb0306018c112505180121d74501504f8f1e01fc03e801507fe11543c3904d87520e9c541904b8f0e1e0481d504998fa41143a185dca08f283c50d8a6f13f9410e63e8f9b208541164fa89c713e6268420786f0a087177453789410322248a811ca1b1f36355a666d023199a274a820c73b0e7a27ea81fc3b70e3d2f561858ee297731d0c5dc4ae395c62f52722ce45141540f64fa86c913e540ee81d9033a066285c3df89eea07727c450c87cb143540ce3da87b913d9316e62d902f935640cc5094c5ba05228545008a0913ee27348178ccd18b540e64fd8a0512522fac4a35037943627442ce89eea03f407c4e35035942a27342ce89eaa0672744506818b140940c64e68a0118ca40be500840f134d33363ab8ccc98fb31f44fa85cf13e540b68158a13141a27ec4df867d1fc140ae8148a150f7227aa814c7b7204f1f3c4f85025942a1eec4c8482793a627c441389c0a0471d746665021939e16744f64e5193e2394450c501f8b3a279280ec2a1054e0c3c063501b8fa240663e78988a02f1d0c3a289b4a02b405480b88f70a6226ca80bc5250a5623f280ac9c5135e14f447c5013a0261d843af89c8a027254c3ae895aa023257c807c7cf12ad40367978a13142e1f544f7500b801225843b089cea01312441fd4a4b94960aba58dc6411635401e030806306d5401660f89e2a003193c5744fff8a7627c27fdc37b06fa28ba7f9c1a506120aa27a9c00905d63d4a7f8c1bb0d9a17da6b3c00d1acd3fb61c683c69fd709d432282149fd30f041e282ff02e53f863a485d696ff1cf45bf4ae395c6264c3dd8a18976f2edc27284d1138512261f3845d0912)) (q (ReplayFast.packedGroup 6 0x32d613e8cb4a1ff43fc494516394261b0c50d47f98ff226ea8afcdc912c545761a38bd4a093262c340898e822f0a9c08b82a098af26dc48b89b918ae2542451c9510e8a258a1ffc78107fd16062c0897087ff1e1c82583ff0c8241e21ffd04b07fe45743c3812f07ae183c8b386590cb643cc7478061092e4124803915f0aba1dbc45191710785457e27c809f0f16228c5418d9d22be458c821d04322d1412632c90f300c6196c1eb860f22e60c343ba84f30aba153c15281851f1a3b1c3c59047209225f44948963220627444849161850a45828b9c3d70f16183c8649046a2e335ac66a8570a2df13cc3ba4f89940a27ec509892912c61b147c4516d83ae0b0283ac78b13fa286c3a19074a2d70dfc7745169a20632e21ffd04b22ba0ffc32c91678f0e41e28aec78122b945962a38df2a2bf39748af8570a2c7274c49589ad12922594485803d059e035429a80fca2c30b6c523515f8b5e16b478d842d0a39371e4bf8a071b8e24aa8aed04b0f0e42a28adc33d163945666968942a2af27cc490898d1ed624fa8aac973188a25d43798978a2a726447b58942a2a324944c8888f12bd453e48f898b112e25628a6c64d1b79452e2678525194145267b58946a28f1f444c44dbda1264202699cdbd133634cc4d745818b0224723fcca130afe27aa1d3c3a70ff224ba8a2c0e31865450e5028a0d0d9244028a0cdc912c144fe5078a07125625940de85cf15f944f64208c33058d44ee28d9139896210b289bc2a5077a0a9a04dc09b00693896712897ea26b25f44b8857f12d544ce0af9132a043408450c513382ae15c2713ce27138144c617b82a095ef279c57b899ea25f27245218900a25b290c4814ab79366271449d8ab711f91fe61a189668db31b643d9413d827a1fe2895c40f08ed44a64b68953130a0dc451e5127936e26bc4d98ecd1331447e4f48a3f13cd20760a3881ca05f40bc8578a1691a3447c4a8482f850a25820e9c8d103a620ba892c74b0525448e04b8034a2431cf44da511f86e2260a88ec2d305d623ba88dc9d1137e251c55b8908a23306540c1511783420a8288ac2250305444e4fe873d143144464fc874b1289443e4b383791295443628e80971065442e7c4886aa21327445028bd3135531366468c4c83a30b0c160803503a230ca883c37f12a144164f689070a7a26f2881c97d06fe258a7adc11f1a4e3d6c08d51019356281457b89d0a1ff06444a350fd8dca09b438f50fb802206aa87cc371131530d661a893a825f1e3c09750f7a1ee1b1436189fea1ef28043648a08a1eb0c3415150ef9f6e43bc28e50f38c9a19641fe50f18dc612da877c5ad1865383670689c6a1db43ac4f78a170fb22652875d0e913261f4c4f650e98f961f344c450e790ee299441c50e58f962fea871d0df21c227ac3e28988a1c31f0c3e38990a1bf27c450a90dd8fb6265a86dc92b12922c7448550d99292435e5ae890aa1ab2714869c7cf139943464df84cf13a104be3c38781025e41e2867c2a705420be4063412f8f021e1c09750cd815a139a865c14902960a9a860c07d218140e617b82a4825f40e409750c392da03544784ff39f763fca816c9bb13661f6c4c14593850a32d22b7c2f9054904be3c5812e874f0cf419b893087473eec151412f8f0e04bc8168587218615bc8618593025e125c81684ef0f0e161c2c483fd002a41e4113865b0c823dd41d182730eea2b241d8902287470e9c1d1815d14da228e45190c9a18a27bc863c7c7132943163dd87b91311228e4fe88a31435430e097902d0f0e42762c3903a8b2704bc24b8e9d205a13bc3c385870b1201fc12e8259049e114c2c983e90c1a40ec84e8ea720f142761d1871f213a19922c9c12f205a125c3c385870b260ff2860c07f075142fe4be90bd92c626545028897125142ee3068c7ca11b27bc29789d0a08341044fc8743142d40b63c083d7025e125c20187870c1e423432c864718fa40b2097c78b025d42e61a782a6a16f193481550b58e821cf449e4a258ebe2892097c781025d409e50d9027142942ce85989bf0e9a251a859c7470e8a24d277ac9751dea2442835c00920d62862097c787025e42a484647b58f6a286c50b87bd142538d671a8948a163122c1e883fa947b254c51e8918a0d327ac4f389e912ae289448e50259f760a9a7c2c5250afe3e1241ec83d204a41a43e88996a15f1cfc39d89bea15b02dc04e50ab9ef20b1280cd019132142a63269078a147286c3ab8a04a14301fc1d0412f8f1e04ba84fc929213306f476d412f8f021e1c0979078a12b3e6c8514c45988a24ba81fc0971de137fe6ff893e9973258c4a389d114ca242222ac96505a62522105c2f51a4904be3c3820b025e42541d4412f99721e1c22a820b025e0dbc1eb860f2132165c84f84f3214216f425a84a7207e40ec32d8641199a1c7c1d982a32086283450d8a05214f1b243d550a585ce34b2851c9fb0e96251a850c54f2075427e541903aa133082c81d86590cb619047478f75150615c42799098a13b0c143ba4cb984161e1c84a83a691473e6c65c89971292228c495420b80fa082a84ac787212a41e284dc3cf08554266643855d0ede0b1404d80f2a12b093c12e807f2129425e50686c914094256229871ea127406c837c9910fa627aa229c45309221322811c1ad047d3d1e3248f469ec3) (ReplayFast.packedGroup 6 0x2b022dcc7871a0a29bc3c3904b0c9a31f432c860f0b72286c50690a3212e440450d8fb7080a1bc22dcca6f0f0e412c3268c7d0cb619643078d5715ee24ac4d68d590b72274c8c88afd23660c04693868e95fb103c6a7468f9b422bf40d98a6d0d1e3b1a2dcc97f1256153c8af8acb08de16e28afcd59236624aa2dccac9159616e44cb4af7a3fa1b24307904b0cb219345378c7d22be1d5c3dc8af6a2bf3edc20286f123f929be3c38a6f1a0b279c50387b9140929be3c391910f0e412c3268c7d0cb619643078a6f12fa28344df89ab13de14e4682903720a72f1c4e84d059252286c8af89fb135626fc1808deb23f6251c13f8d0494df412c326878714de355e82989fc94df412c3c3865923f2183c3c391f507c6355c53791fd8f7227a28fdd1a900e13c761bf8f1c9aaf412c32690170f0e183c6ab4c77a3ea31dc8fcc9ad203f1ee44cf4c779a6631dc4fe89c7203e2f1a63bd01707c6209c63b89cb13d247de2ce887a98ef405c3408c76a3eb26cc3dc89c0a3e7004c0785107a20e25aa8f8c9d30d92272a8f7c9a50d9226b281ed03d13f947b64dc86c9138147ae3e98980a3d308cc11c83c4a3cf002439c51e58f9627a28f1c97d0f9625c28f0c2cf1289477e60a8944901f035440751dd87260e5472451dba0a22e244e751d9930624c403988f2a3af454450051d593963ba44815039834a40e28e9c9c90d822732850c07d2141474625984af07aa01e237ac07d00f61bd21d1c3090745473e1c9839517f5473613783bea39726fc4e88bbf128d47264b582c9158225428e3ca2d12c1234e4698e4b11754716006800f1025470e4d091c193e626d45e389c6a37f25d44b6896920ae2f4a1d0c07d00fe1b8c1d087b2a37b0c541e347e980be1fa212fc39304bd46ee07080348a8715242a189b29e7b09641e045899e7a16228dcc9ef0a9224227e8c7b713d52a1e78b91af1fa22f520e2c1c5150d46de0a08143054533ee67d89baa36b27343db89d0a36710544a451b18f460f240b88820a35f156c76b51ad882a24aa6fdc1611bf52bde57b89c4a3571abc1af87a2a35306145334ec9801e3b228d3c011018d469618481a1041946861b7837706fe264c8d08960a34725c413f893aa3431fac17e8b14a33f15144f34e4b8112020c461840f088129be1f18a6e96e706145b946d58016392a0c4c18903f1074617a841d08323fe469e81d0837706ec36a8f8ea33b00c401785f894a3247c5288958a33703341625199883200e23a9c75311ee152c4cc51979ff20b0a71fc0631c7d465605d84fca2f3037c01a45d18ba217d2407c2db05651fa6061917889031fa44078480a20702845cb44bf92c6440c5224481887e110424084be8bc7244416e894a827b178c09e5183a306286212fc6e504da097a8c9c9ab081e27428c6c6e30f6545fe261871ea2f3162427e514386163efa724c00b1c9129d629f8a74a27f0034007800b10ee14cc42d513d89ee13f40608566a26701b44028264a0bb463429d917e825f04bc24b813d2096190482e858722cd44861868d24827b1e0409e4e5d98fa177209ec787209604bc24b813d1cba41e26adcd5b1c4943be5f6913ca08f24644e489cb12a606f465650438012280c3af89608593245c0de8950827b1e1c82282c9025e161c277813d092e0f5c307864d0cb63a747db878b0f1e46445418d9d1592410c82342c98f0e0b2284ec9a50a8a27a283ac039006a147a82ec63b0c8e100a826c9e90fb6263a822c78120f13976326865908052d5e509874313ed2a9633e8414902f32844fa48118eba20422dcc88f12c915b664589350e9224f21ffc969122a268c4a7888f13010f463de8b56859342740974235a11644844de413d8ada04be09783ff20961e2c3c0881722ce0f443c380150f1e15c41e7864d0cb2196c320813d209a01ec89981db154a0b24307864d0cb2196c3209017227e31f48bc814f92fa27444b189bf050a3f1209ec64d07a21e1c00a85710026053c1eb860f07da04f48649074827b196c3268d9d0b72397427c876f027a0f0c1e3823500c9205e3c3881720f131de63e8c769e8716b42d7800e9cff27943e789f69a0b26fc49489fb170a242263bc5d72089205e3c0878f2096190432d86590c9a0ffc3c583cf002a004c09783d70c1e1e1c73f90170806417403181ab232231f42cb860f102e0c344118ac90aae31dc6669142902f01848c88c7d0c1e401c6828a83102d341680b85970ede0f0c6b585571a09205e8c887750632410c2d788169cff1e1c8c883cf002a004c1f6865b0c9a16e43c390ef0cb619341eb860f1e86283c50d89fd125639fc4a450ef95060c046d0854f1a9a0b0a2dccfbb061a32442dc4f438c82196c32683d70c1e3d0c2ae854f20853d0e320865b0c9a0f5c30784f90eea0c647a1826d208616bc8775191a192286c4f887d3132d205e40b851c9e8720747a1518f936a3f144e3518d933215144d9518b948623f28c4c951170623da87cd0f912e51f063e08a19230f264c7f2c7c713d91f067f287c10f7e26228c2c9350322245a8c1c96106f2264a8c0c191177145fe29f899ea2fb129c25a871e87ff1e3c1ff517b93d627344dd895f1dee24128bcc7b913d23d245d189e6a2ef41144fe4f6f9ede1f9a8bac2cf170545ce25884b50c1945c61108182a2d309f44af8f3b121d))))) (q (q (q (ReplayFast.packedGroup 6 0x4b240a78c770f0e171c62f8d5698ef053c49f85cf0f1625020a7c14f13ce1e04945414fa60a1e043c3814f20f12bf63298a7895ef33ec4e0414f8f0e34140a7897f15fa2bdc32c8a8912952bde4bf896d12d625c429290570b2e2bf49708a4311e1053e3c387811a0a165c96f814f1c8e2a24541860f0cb2148c3c58c7720a626aa0a7c7870f023eac3c0878718be405c0a78c5f25be1d142678787199a29e432d865915ee28b48fb414f829e286a984d18b12ad4c1e3e18948a60b1e044a38787209d44b6896895ca6071f6c4bc53018fa625f297fca4311e533e61888cf8a5fb23fc5218958a56323144f75205932a481449451bfa37e280c95891bf12f626f413f874d23b54bee18b8ce0a5f3196c2e152f78cbe1dc297ac99716be242a977c98b16be23fa8dfd1bf0f024bbc979c9e7251728143c3928aa5e349fc50252ef8b9e1e1c3c0878b141a47f68fe8a0ea5db283450492e38f9e27a2933d26712f94abe3908cb199621c6a91fd23f140146fe95792c9237e1e1c97189d325d72714974c7c313994b8e3c391bf25c64b9e4bc897125cb1f0c4bf52e3a5c6133c3a68787199a31e2971c787237e344296ec7c313814b564b887cf12f9434e4e290d313a14ade4d989bb0f9e26fa8dfd2d50f02165c95b896d20ae25ac4b891350a4a2d7447892e1237d4ade145878121664b7c3c38fab04fe4adc96e52e186323d2e2af8f4aa5bf1e044df878723e94b767e28a1a9f573eac4e952db91fa4b667848956a5af242c5218964a59b002c00792cca5ab1e1c66652d38fb62732968c9791d8b3b144b8485b8016003c006885aa59f0c6c67352cd801a21ca792c65f1e494b2e3be897ca5931e1c963c7812321493e92789d2a58b23f43e3890aa5870cd45af52c1866a09fc5af8f6b11d549ee32d927aa57f196493c4495892a132a95ec7d312e14aee3c99190a57323f43e988f2a56f09fc3a38b88a56b1f4c4c252b384de068c5e752b18b9e1e2c50552af9a0a412a573c4c715cd00663a68018a47b004491e41bb8eae06ea512c61d144929d60048a749ea71d047a9520d8df64832125c3510495292e3ae82b101b2035c52544838c5e120a00cc2e30031134e3b08b88812b134c04a4f2980123ca26b4c0091ad129263958a48956f405455b511ba166446a899c08722653e063b08f8096bf1d345af41bb8c2e06ea7f8c5cf1fe13d4e2a58f52a55b1d7c23b4c118a7a30427b2c2831ec93e2e3218f8aa34b09bc8d2520d8be64832955c6af1d4d30e60048c3896ff184c5bf4f5f89363d7a954c52d04893dee39e8f7a9b5f1d6c6d752a7801229aa3b6c0090ed9356e1928d5aa5030eac94042d985160b62952c2f5163d198625886609bf308f46fc4bcf862a2f3a951c77d0f81070636681c1195944be897895aa5334a644f552a1891e1ae294fc1091de14a7654490e2a53727dc4a18905170a249291dd23b13f94a664dd89cd120a257c81a8ef6a4f3157c3b852538e463454264524f930a1f1c4e250db927624c43e389489a0b1e04929927906021e1c18c8317061a12fe165846f1a0a313486d84bf1435436e626904f23ea436c19e924ea1b7413c86d87b911fa2c7448e52978fa627c294ad2950c46186c4925295934e187448a5293a522069410b821304d2077a948c19f1d754a3e24b85e8a51b06f458650479392273448c861d208d4a2e3dc8a06a51325c489a9057250f2d74497524fa49e25c2942c3190ee54a0e0d283111d753c2e1688f0aa50349b416b88eca4ff49944f35267a4ce25c293ec19f14b149ee18d8772a4f31e1c8c852778626226a93aceeb11f949ce18d889aa4e349a44d9526f927e24044d1892100b70b9c02d4eeb86e23baa936c2cd05a223ca775c2851dd549ae4da89351a5a245a934c7d31305499e3e98966a4cb1f4c4c64fd193de3f444f85263921649862bf8b5ca4bf08e4032525d9a5a247292dc6171771292639b8a48a4b300540d74a4994920a8a25fc4bf1251495e4b189291e3a242292acf1d11e547de4b2894f23ee254a928c49b24a1494e8fd8772a4a3124c391524f8f7225fa926c9b32483490449d524b867a413a924c319248f158c3b852458c46247a57bc9e5133e171c57b524393161f6c4f25241938a2efc47e51d7a3ae25e291fc9e70fb626328fdc78123f548f60768ef0a47725244958b85121548e64fe87c313c948de2af8cc0a46b24ac79d8a0e9a1b34344e052339506438a918c9710f8e259a917c9fd245b262c915c7c713c948a64d68e271851489e4cf87c7130148964e0922393661f1c4c152218f86279a90fca010f9e279a823d013208d487616782e711dd367e6cf8ee0a4370dbc77452198f9e271290bca6511f948564fe868b2359484e4a492119382274c5df890aa41f2b246de520da1ee1b04507520b8ab22b2a904c07b071e481e0ed8ec6a40b225c4b14f61801a3d82633cc671de1480e8918d24a4030f8c4d651ff9b92257a8fdc5b922cd47e64d987cf1375471600591c4a36725e43e78970a3531e9483c4f6f8f72279a2dcc78b0b71120e207803d05ce10540fa8339170211042418f6e9eb70304189855d1eb545861bf9160a2b709fc8ad515f989a1ce25b9c3e314ce2dcc275512ba3520a82880c17d006d2bf64b6896b12d247dc4b84af7923a2714895895694df171c533468f85b6) (q (ReplayFast.packedGroup 6 0x255c1b889888c4b1894318540788323ce230cc9e70c3227aa79fc4d5034601922cfc59f1e7d501631d84ae847b0f041e383491f7608f40a1836aa80721ec500540193ce187c4cf53dba7b6268c31589f2a7ff1d844af53fd8b9231ea731c761055e398c6df53fb85f63f4a8e3d00b238d4fe62028dbea7ab4f544b853cf8c964f3a9fbd09b1ba13b964d789bb13323b944db508f93ce26cc847899ea67b4cf44d953f5a7a61e6a9f9c9e50f9627ea087c3c5021e0f029f8c33f07894fbe119871c9d7f156c75f53ed83ae0eba9dcc6b7200144764fd8e4d125128869dc898c85b30b6451089449f5b195c7d64de3a23a378c4764d058c7a341268fc3151a3d3486394873b13a224246908962a7d7284c4a1833d12f12b3e56783d4a7d328342e489faa7cf106c1ea53e59356274456f89faa7c7271477f89e4a7c31ca45e9519fa33e268a9efc2710342085a9eec19d0bd54f6e309861f13414f6613692ae8c6318c44d053d78c4e27e29eac95719562622872d0e51d912e9e0b78ba6a7a7282c4fc8681142d4f46315862d12294f3e0e6860aa79b41bc50953cb8c921dca811c22720454f2617088eaa78f173c956417582ea05040a284f8a78b171c9564a278b8e42622c4c0b509f504be2ae8ed701820c4c2c4855d0626289c0978776a787255c93a8970a7831d0c4e353bf8ab213b29dec55d1e1d4eee3e989e5123a25c47b5893aa77324044e489751dd6256a9dbc98d130a2604489909912994ed63e9894ca5ef156497b53b38ca629ea9d8c7cf1d914ebe84c840f0e6633126a9c5310c3a354a9d6c9ff1e7624fa9d5c39106020b0a7c9c6411f254ea621584aea74f29646e881a900c60fea9d2c1cf060a2f846694fd79fae34929d1c3e31aa94e864b6896b20ae252c78388f09f271b747c9536da6da24f29cfc31317ad4e768db8174a737124c26553998dda109430252dba5b627129cbcf0911f94c6e98d8772a72b2d340065393932a0de44b15391896212d4302538f942a27f431389aca71b09441268606a71727f455c89aca713094c12b8606a70f27dc482892500b6269a9b9d373137546268c489aea6db26d49b692eea70b269c36189a49c2338444fe53838c061c729c0c9bf13de14944e8537f86322f5a9bec4af119a2954303537b806e00e43045087a10e27ea9bcc99f26ef1f0c4d3536d927a09f44ac46e9938226b49b6894883a71ba40e9537593d64dc649d937113d14dce36189b88afb15f44f85371923a3cec4f244af8c122eac30244ab895e12ac302536f8c0e12cc3044bcd8cbe0c6c5e6536d93fa24ac02d890aa3df47bc4d1535b8a4e32828d6d1ad13f93d0e7a18908a48b4d6c50d4b2d965a268492289f2a5e74bcc49a5229938248a44fe536b847606ba966c0151ba12f1e966887710b62f1c40f536985460194993c141079149be3328770a4af49bc4f94ff79a0a17a424780649e1709f47854f438f6e2412682c5ed047617a2537c1a7054d211618d8ce48b5f1e1c0a745ad86024ca464284bf90823fda0a7c14f097e324c82244bf8f16053c3c792c7208a1e0468d8deb097e16b492b91f50b5e281c4fe8d59265516be3dc897113ce255c47e8f1d123916b69639045097e053c6f58d1b0f1e34142d785ad06022a0c544923d190a144c3078f4310b6003496686d5103e471499d8a6f108912fe0a792c7208a37ac68d87810f1e391c3268c5f097e1dca92bca051436495c4be4c8584da0e3499348d79c8e41e2423c49b19091fee423889111ae1fea41fc83f1112233c3fd5367807200d42905365928e258c13e894712c624249b1c2d100e54ca607383072652372a9b0c1cb04294816902897ca69b28144fd85c726994d7e32d9340a6bb21bc76487c71acd315e62b89b4a6b728144a38995125201544b153598e461c641288276a6af26dc4dc891712a2266436485cf0c463c529aac27d17094d4e4df8909128e27ec494805b135529be0c88a6ea6a31a044a0534f81de30ca9a6c61514cd4d2e9a589990a7a23d29a5c5390a8e23da9a4c6b70bd14d1e230845f0922132a580c31316014d164b889b3131223f4961893aa687197c9a0c31b16014cfe32a83111f554cf64f289eb133e2ae44f4533b94da233455a523b92fe27044a4827f24754a5694a8a01124218d44d153399b922542065c14901954cde1828ce6a46b48d44fe53359e762522999c30517c5006629e8018a46b252491a8a14a66325644ae867d12bd4cbe4c689131b92263a996c55325ed4cae44189ac880712642015329919a0b12993c3c707824c960a18172a647196453c53218c2e3c5298fc7c312bd4c7656e80cd11894c6e18c8562a6331ee44b2530f936e26ec98789b8a62f0c6444d5315a4e226fa985d30b140d4c4e2638722a6231aa4575530f944a245a35dc06100be1aea986c05f034e1352985ca15141e2594512892a9d831954941434f869e3b0415181a7017a01922e8c31319d910463ae84110ba120464cf881113d14c163268e6aa5e7245c1708951059209f457f45c38cbe170a0a7c7630f1e053a96fc86f0f8e3b22945c98323ef1f1c4e051bf90de1f4c764505385aa2bfa0a7c14f2095203e0de880e9f5706949488d57842e084c12681de98ef471c4bd414f8f024bcc96491bf029e1e042e78c770f16283263bcc7719f71e048b34c77a37e) (ReplayFast.packedGroup 6 0x2f32087c0df021e068418a8b1f02220d7418a82a1082f08241e441df957e003a0d0c10f08320d742de80df0ab6157c18a8043034209bc134806528aa02cc08884330052105c593839507850686087835d062a010c10a81a1254a3cf40e241a18b7a2f3c0d08065032e0c540218215021e0d7406f80b302224404a2681df082d11361ae84510896307415183d5016600a220cc35d0b7a037c2ad831504ea19743c08821236231cc2498590882f0f9c007841728b909ae4de89cf197a2eca087c0df0abe0374087844d0896403413a903b15ca09ac0e241df83f610640ef410f81be29c408885bd0b6e043c03f855f28ae516c0e28bcf053e2e7a538c5bd0b6e043c03f80df0abe037418a8cf328ae516c0e28aa7076a0a8a2dec0dd062a02f40b88cf28b6f0374021831502de046403d80df0abe515ca2d8bcf038a0a7c20cc38f174d071618a804328260852087c0df0abe0c54021810f0166002c7ab826928ae08545d5900d098e1c7424c845c821f037c2af945700860c540e280df0abe403401bc31500864f7c0328315008609d42638de908ba0f9c01b40df81ba0c54021811b14e2347c059816f01be16dc2de81c50832043c5fa810f0b7a037468f816f00860c5408d80c10c9650bc0e6800f17c92fd679b8aaf08be4d1c24893df00c9043e06f8f3701ba347c0218315023602cc2de816f038a00e420d800f11c209a46ab8215053e233408744198a3e106483a4bcd834209bc5e745bd99ea037c06e8043062a046c0599457201a0c540218275098a08545e7846102fa105c01b45b781be010c2db8f371aed16de06e8d1f02de010c18a811b0166038c0e2919901ba347c0b785b6838b065c0e2800c8b6f1474071c5b70f0e16f206fc043062a037408d80b3018229c4219802906ba347c0b780df082e003c13480e31bd2096458a40e381ba010c18a811b0166030453884330052347c0b78417001e09a40718393119a2f34593c3d11422129e59389ec81c7037468f8043062a046c05980c114e210cc014816f082e003c134835d021d037e021831501ba046c05980c114e210cc014835d01be01940d091a504de416c5e7864b03be096408740df87ce117c22d865d183a0f5206ed45301be2a1c07080e701ca29c480e8433006a106479c945301ba038c32f904b01be2a1c538901d01c210cc01a84190efa039407380430b7601fc25381df08b646941f38064962716c428c4a71862a02f40b88cde81bf038ca298315008629c406f8b1317ea02f4081901d06ba10cc86791230342082403283bf07ce3fe420b8d12a03b038c79bc65f28ad2fd653880e30cbe1974952900c9627514c06084fb0746125c8d74a7181c6197c32e9453062a010c5388f3702062c7c8064a7181c6197c32e831502de057480684b386ba0f0a254c4d1099e270a219c19706ba4072071c0dd28a60c54021843300fa0394071816f252629c4254801517e912a62199453062a05bc66f804301ba038c6ab815d053e0f0a219c0dd28a60c5402184a919be512c2768433186610746bb84170966512400880df163e077c10a83bb0f6640ea219d4532896037418a804304d22f3c10a8197039610cc07084190a2e4d9a254c0dd28a60c5402180c1016602f40818b13224612a422f8417083230cc07b826926c12c4e00a819725222c4c0069449083a2f92254d12307ce3eec032826f289d0376a2983150086192c0e680dd1866107ca258461016612a456d8ad501ed037632583150086320ca2980dd02ba05bc03a8cdf083602f4230845f09223eec8e68064839b07341348214a8bf107ca2ec4c108b9516e13a900ca8b327744f58c1f1399514e18a81090546514c18a810b0abe0d74a2b900d04ea2c846f48af5072a2332a2bc65d2019515618a8b1ea8a704242af831528a32c7c81d544fa89a08541df82bf03bd513603f807b04d2085446683bea8970c540218cdf08c2117c0b884911eaf3eec7ab80648867077c03f807b086546d68da89d2a89300d407b8197038e084a219c433002603daa23c4050bc1122620d848899a7334c0e78be0a88b4e3438e5443a882030c02f80612322219c4158d62a8830c346ba4f7781860c4c2ae8f77023d50f6399909884a350fc2f4807f04a250f438c543f8bd23454391943d88a2373aa1dd2a913a550e626889e2a86f4b0c77985aea5870c1418b94370f1e265c188894912ca09f44e0831b12164b0c4bf543786220c6c4f1943593e225244858ded13814bd697a89c0a86735f452154318af22efa7f7c27d1e510f461e88feea85f18fc2575201938248044fe540ba81626f2a16c94d11e60a14a0d4f61801e3d82a15c63f1da52126007800b001a2122a14c61f254d4d969b289bea84f18843b651bd82de46f2a12c34b139d4ffe9ff89cca8472d7447954218a463654699541f899e364a935d26b12d550763248bb4a8373ba44c25275938a255c93a8988a8331aac38e54178c7218122a1c54311ee14ec47e54158392200a796c0e51e5916062c089e6a8272f3ca08c17d03bd503e4af82d3128550360599038846308c411150f9834a0c3c1504755839e1d52414c031005a20a443e4ea3a1f225626a3cd471d46249a9ebc625142227dc31589a68c4b18949eb89a8a81726a41f189f8946b26cc51a89e4a80f004ca03540992d614ec4b8463192e2))) (q (ReplayFast.packedGroup 6 0x148c89f8d391b2a207c97b86d5001e003400593b3102630cc01c8a7310ee359c3628ec90a6220e491b910aa9173b2429888769ce7148c007800d001600cc6198e72a27f0034007800b10e644fc43b85251d9152262718294a90f324c42d513f801e148c005800d106534e6724800d001e002c01c8c331a72216c89f853f0a9621cc58c88389a733924006800f001600e46198ec91a7214ec5398872a90b183c3b8548386222e42a27d44f13dd520627d8497190d51fe4b18d1b121227444f791910f0e33cc4f05411a822085aa3ec9c10afe286a743d3671d0e2782a35d2af28d63e9a658cb3f271a1b84658547b8a2e057c257418f831e1762553c30d1d8e2a9c0ea9246a8f315d464d45cd9722377417d85cca73b0c4c5ff8dcb02a64e729bdc64927494d3e6d48efd9dfa18227face1d1c6203947fa4e959452109c0e7863f26de1d54758937b19963a549a74f0792ca274c4e08f07121550ee4f1943b13e14f161828ce48ce311a436586709f23157418c8deb25c23e443bd83d313a626b4503864d1256103c9e289fca8ef231c3c388e6a8eb16742cc89650f0e2552a39cc8709f60fe42ca54718f862592a37c4d71c0151b624b859496b336a42138e590c762d640be81fd274d51ae264806304ed51a602f8594a8cf1f1c4c554658eb214329e1d3c31311518e4e289d10aee270a6eecddd28b70bec5c852479a4a025c7eb4ddd995237728e6d037148537762b9864114f2491ca2d91cd0f0e2e443b88fb305960c4c6f294611bba255c47e89d5133e271426b8cc5080a2c6a6eec5230f0e1d8c2bb8ddca8c324244f7896313c2517e67989d0a39b15cc923945b23994a2e4aa88fb130e0b5c945545d879e206aa2dc0eb0c8229e45c88ad10ab201641b1829b0f3e219c9ac849109f901663d186af10421ab406184fd00b2514e00a83fca517148c6eecc75138623ec4c3891b1a823772923c64114f2491ca2991cd0f024a2c2ba89e328ab1f1c4c35247a48e514e3c3877d14e1491e07589e51366255c8e689f10f021e0c3bf875b13aa25c44f491f7850a221a2e6d247239a2b442a9852301d61e043208b0114f247dc2e689b313ca27543a484d1289147de4c58983130e326c4c045cda3ee1f1c4fe89e324021732a27c9950f8e286aa24c9b3146a16f427252478c8229e49238783232150161f18f84a48f190453c9405248e4e7c80a91cd0f022e446be82cb283650bc4e28a4312ad50bea0d8d7d202a356ca179448a897271c3a489aea89325b4521894aa85f4054a168d7d249e290c3e38964a837242c47e94138f8e23ca8e6c641239949d693a8970a80b4b1c25444cf938a133c4d952478c822c149234827904e286a923c641248d209e80b9201104d443e2d18dbe9c4f389c3c384a8a15b0f8c5db4e25a83623ca66ec42b03fe01fc85644a999ba12a44d74d5b9c4a356c88753df9ae2258a15acac121860ad26accd5914354e0e4eb89e10d02276a9b3c9ab07c627ea9b0c0c702921e8a949c9af11ee337452151a587c618bc7f040eba34a505c36e864101d6067c6f886a7239b29e48c851a58c8203ac0cf85ed1d822d3400a8a790ee2111c52c8de503fe10ac856c6df1f4d33762548cdc9f970fac20d8c310d1903ae075864114f22fc45da868d079e106c21285e90d4e373c59f8fa70dba46426d3cd5b158103ae3208ec101d62fc43b8868d215a15642238da71f9542b60ff842b167e07649b74fcb8c823b045f8868d0ee22c140758a790ac6112c59f81d9075e464259fd38d167d1a3634694169f8f01fc13b4e61a82e1b7ca0240eb8c824dec5888e6101d612bc0058bab08424e3495746038eb60de415a435186a20cc2075c64116223b049868a7900f603ac13b86031f8e39646e78fca9cc319049bd86070c121b846bc80eb1f8e1adc7304fc7825242b2730c64108422c44760930d14f2373c9ac460381d6180c0ec8fc702c22ad2600c0eb1cc2146a0e5c1cb180146664ab859b12a93cf628e851902be3cf289ccf571e35445e4ab91018f8e25327f5c54f1fd5433e88b80649d6f153c75b501d8a9e4bdc6f28775277a19543248311060a3fae79b8feb1d6f3adc52e4feb8a9e3cf47abc07d02be2bc47db4f3d9e3603c427c80131e73162c1fe4f3789f62e3404b80131a27297489c851c99e703543b08531183d16262ae8588997b15743ba4c8385962e4260ec0ad17eb15042754be5a552278a5e6c1a700c92e9e12892530f461dcc1198207077a09da5b9c17d1b592bae353900095b703341594abf936a275c2ba89e494e330944f089ef0aea26fa2ded34b133e150447e45b7927a275c6f689e4889b0b4c3158d688867379c3fe44198e922dca1f3c56b0a46157c2ae89a713760f8c3a48575176d07364b6894b125e33c447841a182be038a087cadb14520e3c52a40df88360fac22e40dd80ca1acc575403780860c540e682751fd62f3c420816f006e08e41e44037808600a413a83151fd62f3c0e4803702de01948de83c902ba051c08c403780c2018c26381af07ea1adc9c1845c80530c5402180dd0b7a043c32581cd19060684032802904ea3fac5e780df108205bc08c80b3006e106c88040df898e517c36f84990e3900a606f855f201a16f40d08065021e0c54021864b1906037c20c844d28aa02cc014841b07ce11720d0c10f0c96) (q (ReplayFast.packedGroup 6 0x317c4d68c2913f91b8637086df0015322e2d189e09017107c6b244d3991612a43d28c8d202a35f4405924f244a34e488b8d67131a171c2694d678f4a3c249624d398f4a35f42548b91059650bc96c941a987f2794314891c97f7275c314891a978f16c42d98421279e002a59cc96d050a254a56fc2f91b952aee95190ec953b13dc27c83f301860192070cb110a32146c07080e5272a1da2539c6dd1c6129563538af8945305f40ec48c98c6e1db2002ced71e2e125c002488f8c561db243bc9970f0e261a439c7551d2a073c5148a5502ba0b12437c5b30b62002a435c02d005e2c3443444b3861612ca42dc315157521560568a5680df17ac2f481fd09de125c0374849934e241467a892490830e7c0054813851615b419a829110264b048c24839930e246c7b589d690670a2c4c5819123b1207e2d1887a90274bbc4da480ba5fa271a400c49909ed1fde1f188f48e030bec15144bf9aee4d1a147c9a10cfa2692117c62d2301074e31f8608806718ac9534017845e0842005cec90016392400b87bf1acd005e0058e490efa4392007c4d116b9003616f876c8017003c006800b0066005c14781d31acd0b1e0f887011f1d0a3e006800b001e00cc00b877d27622fea0e9c7c31d9100e61808391058d00ce147803900663ecc42d403983a621ac43b800d001e002c019885b1d9221cc25f855f007220e225fc033158a216a147c033290d00e67a68d670f0e2a7446440338072359c01992de80731e1c464800b001a003c01c828f10ee135c0e9886b14e612fc8e2864d0ee2157476488390dab166452144bf8f0e23247c9881f001600340078039051e21dc20784d703a621ac2e384bf10164ef46628838897f3e4c40f800b001a003c01c828f10ee103c0e992ad10d500e6006800f001621cc01c86410b5e232425f8813103e074c435875f0cb61b54019886f0fee21543c1888f10011fde268883280731fdc01c88c9001e003400584bf102621cc1f1874909a229cc6548e530ee60c6c74b883880730034007800b0072210430485ae8fef003c006800b097e204c439803310de074c43586d505aa21243fb87870b5e1e3c2e688011ca6313461f4849801e003400584bf102621cc3a483e314e6134469c48338e920f8c539857909c912fe006800f001610d401981d310d600e4730864d103e12fc729928310664c1442485cf0daa188c21a946b0d7e3c52419c00d001e002c43980391cc216bc4648033097e394c326928310662fec2bc874509a229cc5e548338c9a1a9c2f483fb0922018c9ac44bf801a003c00580391cc216bc464864d10e600cc14584bf0ae615e442a86a70f061e8c1b383fb0bd112fe006800f001621cc01c8e610b5e2324268864d14e612fc42a86a70e9a312a25fd1bf00670034007800b097e1e1c464883314f2394c01988771bca1df44398bfb09a215e46f58f61107100ce25f87871192074c435800d001e002c019885b1f664b84764887310722a762cc8ef6806712fc41981d310d63e4c40f8841001e0034005803310361b549d79285107120ce420800f001a002c019881b0daa074c43584bf1f26207c0de875f0c1e1964326885b102620cc56f8876906712fc007800d00161934409865910b61e1c4648a730efa0a3c5fd8873202e13442bc8b64897f2104007800d001600cc40d86d503a621ac25f8e53061a2e4441986590c9a216c4098a9d10ee2fa41478fd6953b207c30781bd1ace1d6c56f48339082003c006800b0066206c25f8a791ca5206e32d8a9c897f359c539800d001e002c01c84bf10361e3c4648833167221dc2d18e73238a39845e34e7390b60034007800b10e613443a68a7307c634e65bc8ec8986719046f74b399066216c006800f0016206c43986d5051600cc6198b391026016c41c83190aae418259cc00d001e39ca419c4bf10361e3c464800d001e002c43992e11d9216ec41c8575177e21dc2a990749037367441c800b001a003c14788770daa074c43580391ea2207c320881a897f074c4358d67001a003c005880106fe12fc1478d9d21cd12fe006800f001621cc40081d310d61b54167827d007212fc730864110261dcc0c8831900e620e225fc1d310d6359c1bf86d5059e09f43ad948a83a7074c18084be83a7002c006800f03a60a3c43b8d3910723b249ae87871f263ecc464881f10b6135c59c428f8a9e20ca0e9c00d001e002c43984bf060a30cc4208a6d1ca634e441c80ad10de0b8c0e9887719260034007800b10e61b54619884114da394c42d828f238a39ce32693a683a70034007800b1a7220e4619884114da394c01c8e730c82074a739c00d001e002c4398e73015a1d345398bb29ec32d747644e738b5e2324006800f001621cc2ba8ec89a730c1c25f4b958b3221ea539ce73221620e45398f610016003400785231a7220cc43b92e1172a216a739c00b001a003c2918d39227e20cc43b910b107229cc7b08039006639cc189831b1ca61b54764852d10b6196422f83d707ee204c5398f611a72148c5f58ad1103d522e522881e9ce7442c7398838a217002c006800f0a4620cca454a7394e6216c291800f001a002c4198877172b14b47644a739a7244fc291800f001a002c9d992f71b2a204c36a881f14e62fec8858d390a462b245ca510b94e62fec3e8886e972b2e547294a738efa) (ReplayFast.packedGroup 6 0x1df48594039937a26dc580936300723b944e091030aa6157c6888a890ca64a863be9016a2072b243b886530ad93b969668d0e947f03344744039937a26dc58092cd13764a849b189b3272a266448b861d137220c445f87250ee61dd4332852317f228fc772840d081206cc1648deb07be23dc49a803d02ce033401c92dc82cf0b9c07f80fd02ce440a9cac917254226e41808a2512a14d8e4de92cd20594d7648b89510592414a99ccacb00ae15b2966d2cd1602245c4db92a113721dd43b8860f0c9a405c2b6877d05f64ce44e052cd936616bc4d8935d268e1df44e0859b1602245c9668999136e188c95089b9174606cc9b153698e260f229b1d2a123da270439287ab06de48947638e470ad94d764d98b01122e26dc96689990c464a844dc89511b9227043be90b3137e405c62f9268a68f42cc80b931b8c9a2fc2966cb01136e157c2a986591a222fc454492fd2165344647b92cd122d2c06580856d19522c0480b877d1a212c0699b8b0117ee40b2580cb012166346c97ec77d24492c0632a83111f562c0418886551f5625442d78be3135e010c47b89b119e626ca580c655008e2c044d789990b5e26c44db92a913654bbe1888ce4a5bf2f3415052d98c6a061456c52cd8592254416d872b0e4a4622962c2db180d36e634a8db8a5870f0c13cc3c9049e09e2950c77f25414b063938a32a54326fc3c291f495af10ac0ff8ad6a50712c40af800a909b0c0c426521385d60b4450c8f2712c948460d98b0ca4134dbc3048dad21364b32903c7490bb938ae30b87e71c560f728e2c9f10f02278c28084e1238a26b48ec91f7a552281a8ecc63b263629f28e2c78113c615d428084e10ca64c5c53c9212a37f1ee448e51b18f7625fa8cac59b0f5544fe26b84d113a237944df513180b626ca88cc5bd19264052885c0bf029613e2882c55d0626030408d50e788524e447db50e58aba36ca83ace2720e9433e37d90e2a0eb3c1c3c08d7c9f5b15d44f14f939f264bdc4e04f9389c24b0c3c084e117c63e4c4a489f113c615d467a92109f27197c1888be313a64f2c67a8f250ef6242c4b285230ab2389c2d794329ed32f8c0234f6196ba24126bbcd7713c53d464d38c9513ed2abe9cd8aae9e9b26144a68ef711e53c866f689e28b6f16dc47f4e978fb6260274ac5cf13d1394e3ed89ba9c93261c4ea8e078fb627726bbcded12153206a2a89d4963f1f0c4a14a99827e019205cc0b900e91ed613e93628ea7171c30b85d88d730bec778807b02ba481a055c63503c218ec055876f0aae153c47e803d0d7226241768ad904c606140388f488d73155c47e863b13ce078437d83df12ae3d243af82db223e07d40c28d2312e22b041bf84758f0a27c21efc5570ede153c0f6863b0b5e48f403892091de201d40d385e50a2a0f54236847507220f7a23acec71f860f1a236d1b702e50f7e1c38ff9071a11d42368ee70f22219c9b440ab8c7618d437d8ac901562b2c4ab40ab93ce0784155875f0b021e3483440a38e8a13442a08a5709ca0f7c05580a31ed11ad63c581210cf11a961ca8393001506561fb8fac802f065400b91188d471474a3d85188a8717ac2f481a707f20192257c90b0d86240a24cc5432209105e31e826884d708ec0d54269a72212ba11ac99f0b3626b2052c9fd13ca166c4eb403b8392060a006c00d014a00ec35186a5228502961ae830904ea20845518145236101063b4860d014a233201dc309001a0d743be803b039e2a6477692a52262040c20b8be0807701dc6bb803b0c7e08d4184800d00520d7458f82a1013e02cc11d819700ea1ae495084990f020f543b48d3307a209aa01dc03b06ba0c24150403b86ba0c243c18268801b0d7403b83090d6a2c7c15080b7012e0104410803b0efa1e0c00682698ea61ed41e0826903f61bde303936f0ded1ed60a990c126f91d4e1e483c303f6381c30346b586ba0c24151835d00ee031c0a0877f0d6a2a8c31f8cc88d6b0d74184877f05463d540638cc9236e2a8a006c7811aee41ac0d282350c1e192c35a800d13fa1ef44fb400d8ea600343b6890b05be259235ac9f912c2282c4ef89bd23ee25ea33bc9550aea255a247c95f05be24121d1c5210a3610842b440a582c2320203bc30900f21264247849b232a02941ae82a1032e01d49f383d509ee1da403b8a79227901de184835d1dc601da006c7bd0e7a257c0068904814b01e424c849b232a30c418483a30392065c0c18d410d6a19dc05287b49a83191413a820e8747350403c84991862123c184807527ce0e8c060829f008e35dc72486451e4135de3248a789a8301e424c849b091e0c2415182a11dc602ec0cb807527ce0f546a084f70ed201de324856680eb01d403b4d4186120a840cb82a301763b8c03c84991862126c24793e707aa13dc20287690a4635dc35a87851ca64e943c58d7d19a2409c8698cff1a825192739c7cf1435394e03c849918620c24771848f27ce126c27b82a301760a840cb83d50ed235dc724c6b50f6b1e143da4d7786122e442b34079861235d47dd90ce80ef01e403b800a87470c2415183a31bf2126427e4d678a7e1db269cc65b0aba3c9c02394110429053e6f58a070a02242c0a789c1166637947d983d3159219347f5892b12923cdc4fe909507ae31220a7c9f109c214f40a789e309a215d46f689491926)))) (q (q (ReplayFast.packedGroup 6 0x25244768939126e3c144964f19a87e1dc277ec25b049a1c6a346d43f0d1a17aa51bc5530c8e108451b84b50d451fde492891d0f861f3c3fb4c8580f63212727c64f26212af61618abd02a211b26c1c26d07260f1a6b9c9230d02247a633c35f1ae52e9e1368fec953724743e587bf0fef24a43be892a8e7f1fdc47b42799d8e2a6c536406f9dfa181201cc279205e1df413c80390e7e27b403787c3143109e613c806f00721d2491c92a104f309e4859877d174d313e3e1893a974f00e43a6827912764c1c03748a3926e360c2ce8787129109e613c806f0df636f457e88a295b30c440d2942b042e08dc62748a380721d1413c88a3132a41dc03748a394f209e401c8745135601bc37d863b0caa28144948ba718ce393c56c830d0eea0f7c4518d0d944a1e145064ad980721d1413c8655125218ec502860f132a00e43a2890905da00f40378ad904c606140d981bd1a1a228a727c06f0df641e2633c03904f21d144d58ba71212150432a89290c76281439487270e4a274484c840f11460bec0f68c66974f00e43a282790c7628144d58be913a2149c20780390e8a16bc4f08a0518e227ba13cc279174d36de05e8e4e974f29e45d34c4f834a3c6225fc4bf0a312e9e03786fb159f1df48714a55802a49f2055c0ab123909e613c86550c76183c03787270efa1dfc52a8a07125625949068f1494ab01bc37d87250f8641a213cc2790caa01bc37d877d15960f7c871452b853e4d8213cc2790a561e9403786fb21c60bec1ae8a89254a2a0c5fb82a10c76194c0cf929f0ac509e603786fb14aa0c4c567811786ba29e432a87750546045c08881a704f212ca567c52b0f4a433c0374a5594aa405429587a50e521e046be93090f8601ba52ac52b00de291e3e189c48ba3474c82345698efa274a295c52b0c762fc4295863b0e521e04582877d1afa3c1a295c06f0df614ac3bf877d26164b3c83a452b8b5e2fc4329877d012f35f483e406f80de025c4f544519596475a04bc0390e8a01bc50980970f0227742cd856c812f01bc01c874514261d344a1873f14221d244fb8729012e241429e852b0c1e18ec3298655140224942b484510efa1dfc50a903114121dd41ef91fe88a300e4037874508a2284a2b6c77d142915a632a863b14021e0c4bc8725061a0bec8a8452b807201bc39f8a110ee600e4037873f14221d14509874d12860c34228c77d21c2285213bc95f1486273204bc0390e9a01bc4a1873f14220c4c3a489f717d2226c4e689a7160a18eca01406f80721d2439f806f13f2405c2b689e5012e1964649944b04ee174447f42778e921cfc4fc8bf112b21e0467989d6812f00e43a4856d202e1cfc4fc878113ca025c65482770efa155c4fe946714f20c341ae83670f460a8c15081491fb21644008806303550d9e1ae88210e264c9c151427780721d2439f89f9202e15b404b89e5134214e43c085631b1e0c4c5c891c0812f00e43a490170ada1cfc4fc933915a227cc3c1897319522b248a7406f80de025a128ccf31211025e12888a300721d144f7809721661cfc50b80eb0b5e278495f8c9304c3517c484425180721d14859873f2636285a048c2ed0121025e01c8745135642cc39f8a1701d628143268727268e228c5828909008e4cfc494803d0c46426416d89d118be513c0de81f71e2a098435f92af0b621e241d0406f80721cfc3a686a7012e2514326806f0bd61dc43b9927b287e094418c827680df00e439f874d128a1e040378c9306ce3c9c49680390e9a23b449b852b0e5224ec6c18a4286cf1a9c01c873f0e9a2514476864d0bd201bc01c874d0e7e251464989370a561e0432686a71276360c2f5864d0d4e1dc42288723192624dc394823326b22a24627406f80721d3439f89450f02193435385690bd617a43b8877306ce125c5a3806f002a06a440fc05f0b210d9e40f864d0ee21a9c2f587830f460d9c5d3481f8c9a1dcc3b886a70bd22a2455891d9287e2d141de8b470f4515a63a6893f0e7e251432686a70efa1e0c2f587710ee625244978569103e2434103943e903f1cfc3a689450c9a1dc435385eb03c250fc346c25104ef08cc13b45698ee60b2c39587251512346c4968db71219025e35380390e7e1df43bf878114aa42bc4938a191416277c346860f0c72193c50189a90d92207c4e78abb06ba1e8c5238569159e3f640088096959f4a948a040979fb2004c04b913b2219291e30787270e4a0c2c15082a3034e067c2f280b3228601d42468ace8d1b1a9c2f5819f0bd24c3401c873f0f0642bc4bd877d14322954493872b0e4a2aec1ae87a3092e450c032890702924a94151896105960dfc3468a4514051a364b0868d28ba2d1c5238421139d42be52a86a718be19343b8930d287e094413b500984ee1c72580c0bd05f20a8a05bc0b700e90fee2229008807326cc01c90af0efa1efc4e04039937a00e458089bb07f642cc075901687f726f401c8b01137619045688b912206346c53c8a890ada1a9c2f485eb287e094413983bd145206a43d18609002a125c22383faa20700e458089bb137a2e445688641220615b4353943f04a217ac119820704ed440e4de8039160226ec3be85cc96031bec580902ca15737443b9831d1c0a4d3c9d3842521353b960d992089a23290c4a84d0d85f642aa580cd0d137a00e4950863b14f2) (q (ReplayFast.packedGroup 6 0x3cf628c851d1e7a057c78d84fa9deb26144a989191392225c4b645ab8f020cd432c86410cb60ef42d58db11c1a24dc715c30d15920d74151805989e20162706cd9d066a196432083bd0a9e2b247f54db18e66135c4ce891b12aa42644ec45ab9b3a1df43bf8781066a196432083bd05163fac2cf85ab1053254c26b89548b571e0419a86590c82196c30785ab123227246e489ca8b57135c4ce891b1c1a23ea2cfc9d309ae278a1f2c3350c821df402a86590cb6183c1de83e50efe1e0c63e8d9d1dea167c4d689d3140e3b344f8459f84fa20cc1bf82d122d628f21f2c3bd066a190432c877d0f06167c32d860f07c9167e203907b06fe433a203d10713810f96237827d07ca245c6d889b687cb34cc237827d11a6423c1f28829059e291451e82af0562210c4d18a070b3e16ac28281b9036a035c20343e5922a24645e9892080ab0cd4320865b077a1df423783e5127a247c4ac898b13e601544fe43e5866a19043be83e5131a281c19a86411b4f1f1c4f343e5866a196c320877d08de436c1f28913129a06f41678da70f06259a1f2c77d21b60cd432d8e2b0f060f92823c4d1202f0f8c29c8ca09c570cd432d8c3d0c821df42378e2b0f06371a715c27d06f2291419a865b16cf1f1c48e43e5929a24b44878f6b12950d065f583e503222d9c1a08295014e38aa634cc69138d3c1e8af89a09c4b41d44da4e0da75e27626c6c9531466253a5b8c96d09ae433a19ac3bd0efa1e0c3b9877105960cd42a7855d16e22ac47938ca91b1a445c6ad8c4d1c4a493c62687c711fa45ac4b84b718f021df43b883350a9e35f42ae85230ee61d8c5b882fb061a383492784d72612135c96b910109ae290ca094e0da51627525b8c7810efa1dc419a854f1afa15742918773077a2dc41808f071c1a3f164e3895911fe306c4eb4f07927224dc4968c1b11d938361de877f0ee2148c19a854f0aba1e043be8d7d0ee62dc41808e0d0e963c1a706c7331c1a17248964f07877a1dc419a854f0aba1e043be877316e20c046c68cd10f0631342ac82cb0efe3c1c4a98c7f12a91a8635091329e0f3c1c4b6897112de33cc4784f0799a235f41bf8f0711f2266c48c862f007a064451e81f51e3b229c3d54f07989a33448b588fb1206135c6c94d8d8efe1e0c3be8f71129227f44e98a0f12fe25943a58cf789ae4ff25b8c771066a153c3be83bd1b1a2dc47838cf713f93c1e9168e0b8e96436a6c6c7830efa363467b875918d133de3c1877d247225225b8c77f0f061e043be923b19462dc49164ca3a49e135c6404b71a02e48c463c90da866b1dc429187730efe1e0c3be83bd00720cd418983190aae157c183922f244a315c6268b71249d315e3be8f7113e215d49144b71a02e3f1219ac77305961dfc3c187810efa0ef419a82fb19520c342e68b0918ae2702584c5cd09a6356c584897f12ca24ac64f8a069613445c91884d1050a411a269c9e3123623ec4b789551e3a276219ac77109a6148c3b9877f0f061e043be83bd066a47fc5b8873716be2c244eb891b11f62e144d84b0985961cdc39784d1136626d42cd90750602382c88387ab0e6e1cbc35f91ed161226da5b8c2cb1e0e0c046268e0b20ee42cc5b89107136625ac2cd87ab15821afc8f681b319ed2dc68598b7111fe23f439f8ca296e300e45b889e51bda24f25b8d10326aa24ec5b88932a20724745b88914a167275c48d893911f64d544d84f078b6e41d4783899d123624e447d90a7170941d649a898322a2245a783cf07123a267c47e805b12753c1e18e82ab007247045b8c57516c90cd601c87710a462ac47938c4d16e216dc19a88f711f623f439f8b7a866b445c19a907524492d7e49c84d112690cd686d833524f6262219ac75b189a3c1c19a8b5f205d3c1e3e3897096e325244bf8997066a440a419c8f9120623d448088138d9228ca269c7710ee60b2c3c187810efa154c2548d7d09a60bec1868d5b1e0e42cc3e3927489a71dc42a985230ee61dfc3c187810efa0ef42698813286a3dc2269c7710aa6148c5588f2709a5204e6be84a900720b2c4098301189a334439c84a91c1a44b42e489e5136a256477b88fe902720cc3d28b711026436a5b8c92f12d625b44b8896f11e215d45b848339262244c4b3827f106549f603e807b0df149ee4c18ded130d48ee4a489fd247325fc4cb8f6b125547fe1de877d247547063e38dc4a2bf24cc4b489151ed6260280bc5c9202d204e13f8812a2a33dac4b55141922209fc486513b925e25ac6f688f098d324dc48c896d1ed626125c7c74b032231a45c79131922218bc4b4409d813a01d25afce3726da17244c7890316be26e2881d2f51291433e497896d12e62b1c4ba50b3a85a259a7eccc7d22bd38de71b893c9aef27c46bb89c089a712a46be8fd909a63c1a443c9e913aa221c4d950af927624744cf913111f916de2db89b4a14f09fc4b5805b11e141f64bf827f129103a60748034a0ef1d6c3744e0b925a25644878e0b170a254283ac4d1190141a6a1c89c0a08f11bc63e902f80721ce280bc98f0f8e27a27f6c37f214d3c664e485a313b10ef632687710a463c6432686a70bd608cc2f483d70f021df48578773040e06a4346801506020c641de87a30ae613bc01c8b470aa635f42548fed09ca344668889ae9fdb00e427288f69e331a9c3268f189fb3) (ReplayFast.packedGroup 6 0x1df44854095837a301a02ac035066a1964320865b077a247c4d089f3136a256447f8feb275e271a01ac0550efa0cd4320803508de138401c8059077a1e0c3bf8fd880ab0cd402a84e100720164186835d06ce1e8c15185731592027c29184e8806b01542708781066a196c1de8a830602136401a809506ba4a9415091b7022243ec06340958efe015454185230efa01643c083350cb2190432d83bd014a05e404a40a5866a19041de877f18fa1e0c02a8a830a460c043be84e1007201643c086590cb6183c2808e2323fe12dc83881b305820dbc0528abf0b6a1ce204ac035066a19041de80551506148c180877d09c21e0432c8ccd1afa158c62b810b175e0b0a01ac3350c820ef43bf8c7d0f060154541852306021df4270803900b21e0432c865b0c1e2e9c3cf842f0fd60d7401a8deb0b6e33346be8c57098602540d98179045a14ac23f893d12e609fc8c7452b8bee268a23fc4e1007216ac295422d933e279c51989c482f335f427091ef16ca14ac2ba908e812b0b0416283b318561c4a01ac78109c2015426c83350cb60ef4217835d03621fac23f87830efe0c045d382250c8231f454185230efa0eac01c80590cb2183c37d87930ec6158c3748501247a41c425b81b3005e0b041628183075a0dbc06685130a2a00d400580a507963f7c55f86bf23a216d43d583d70bae3abc54585dd0b7e1f746228179045a025440c44b7a4ae1384374907118fa12dc55f85b50bee2e8c6ff8e15170a248a2dac4e12282468c2ba8822896f31f45b285f6885f0cd402a83010f3e2e9c54184e10f021964320865b0f460f0c1e4838f0e2e1c3c0058beb02921644246842f0ac648f4063442f80aa0c04541877d0f020cd432c86410cb637ac08485b51de212dc00a842e97d7015418083c306de0cd43cf87a30ae61dfc3c18a830a461df427080590f02196432d8641077a4a940528deb199a35f462b8b650f55029663e84e100721ba483880a516cb138401c91ef16ca40f23cfc79f26d12c2616182c1161235325afc0f304b62c2600881da814b1eac05287392282468c2cd8823933a429c49c471382161c422dbccbb0015092649f89f3131a24844ba82e1188501563be83350cb2015491389ac80ab1e0402a8c8113c50156270805504920f8c01c83350c82196c30783bd0b6e1c4c17d8071030a1dfc72e47138f06356c2db83350c82196c38989971256281c4bf89651a8a327a389c5b70f060cd4320865b0e26244c4a6898d24aa259a389c0550f061e0427085b7066a196c1de8d450efe2c222dbc05504921e0419a864117d235f484884d389c200e42d54249877a262c4fe83bd245501562708781077a01542698e230b6e01542698e230f020cd4320865b0e26092448d893900b623ea389c93f1242016c4804249866a016432d84e100aa134c71183e3007209244868c1d11d509262708039049224ec2d5c5751929134e2708781066a1964320865b0c1e0ef429584d3129227f44958a07240206442e392068a57138401c89d712362764759893889a71e0c19a864100b2196c1de8c690b4648bc62a893f131a24847b5897484930f8c5f540598f020cd4320865b0e6e0164254877d20d216ac41182490a5613444aa81bd09a637ac829898689a714ac2688249066a1e043be86410cb61e0c269452b84920cd4320878100b2208c1de87070efa196c38989830a5606148c28a61861a0d741504713a0d21cdc9ae452b80b20cd432d86410f02208c12482c912a2196438985ab0952183c6f592c50a55092619a86410f02016432c8713077a1c1c32d84a90efa183c7118a6118922d7c17d8071030a09249124c498f02016419a86590e260ef4383865b0b561ccc307819114ce1e0402c8a610efa488c8344a618f0201642548e230a560cd432d85ab0cb21c4c3208823077a1c1c39b87290c1e2a0c1808523247a120c5af82e7003a064453088bf136226cc26e82e7007a07d425d81b32336059a530c7371709208e4ec84d1136d1c4e4ce84d113311c1e4eb84d1136916ae48d84d1122d14ae47b84d111f51366031805f0b2246aa241d2a506ce14ac4114059866a19641de85ab18922a0c24192a506ba0162241c78118921df42d58a830a9e148c3bf83011b421e0c39783350cb2190432d860f077a120c4e489cb23e213641c782c1036632b226ccc490b560c046d083350c82196c38384d90fd629848d584fd0f460194389932694c320ac19f8c6689b31ab42c587a309fa2984008903e89071ca426b84d909b6275c4ce891b106e24e447d8881118e25bc4ec819109051c1e2d58c491b420c04642800b0f021df4541854f0b6a35f42cf872f066a196432083bd09de3a3c38387a306c21fac0b983ed092210bc25b86bf0e1e1c465d783c68e0f1c4435687071d3a12da624cca3066a190432c85ab1b42153c5658f371d6e03341eb877505961df432d83bd189226b44cb892b1216377c4f84c498e52436c88087c71316244c624898ca20324744f28c4913cd328e3c0877d1946167a522c9c91746272a2d5c3350cb2196c02483bd0b562914867d07b21673d6c02a507b97d20152522c3350cb219041de860f0cb61e0c2d587811b623bd43bf877d0a9e1dd41658f3d080a29144ad89650de22572522ca4520ef26346d38a06948b356c39b872f1b8e291483ac6f11245))) (q (q (ReplayFast.packedGroup 6 0x2e1650a8759139a1d5c50080091422153c3ad895f170a03b428e8a5d09621ddc182892516b6269c1838905007a0c044c882cb174a370c60089eb013e151c5764ba582c24df25c2ca150eb227340048a110a9e1d6c4af87571402439c351876903aa181c5c28a5d2006332a5c2ca150eb6257c3ac89cd001228442a78777060e0c144928b5b134e241401e830113220b2c06689eb0a8e376a5b3c3fd00c606c25adcb5b16ce28525adcb5b14021d744e6800914221d7c4af855313d62a0c4c887d31fcd2e067b5897896b700245088b5b0ab22e025adc0091422191c3c389bb16b64ffc5c0855f13d62fc41de4b81801236545084b5b801228442a98771265a194c49289f7137600245088b81139a4ffc3ae8a010c8e2fc44a18b5b120a0c1c6764b81801228442a98e1314021d7c3ba895f05f60c1c5d2894296cf002450887570eb2280470989cc96cb26ec5c0890516ce19245b24b81a68626ec67d89dd0aea155c42280391ea12d9e5b3877296cb16bc5b24b67942a0c5c8704b659bda2772567c0c11e052afe4f38e2f13e12a2e32d831707a609d42ac8d3900fe4aba51bd3c113a1289e55992c8835f4dac0d7806324a50f861f088ef125a0b8c4a6437992620de44a4483992ae51d44a948338c921dc2418c55d105b0c6c7794823946e2b523f2c7e51a364b2240cc60704021c823f2c5af0f0e1e04559883c8fbb4a2447847d787920f040a9833e8f3f37ac378473fa46a1f0c9b847179382283c9c58a148e2724ec4f28c8f12ad1bc601a90e28dd30c6c9e5456d806a24945048dc90ad916fe0668b0c8b6b1f4456889ea8273195409c405b923a016c4f245aba69600e45ae84e50e7e23fa295c90512862e4c4bc44b79e86242a241c48311e64f24476448389060b9c1718912890724c4176890c849309244db442f885e242223fc98328462622237c98311e61f5c498442f93de2d744df440792ae32d44f443ff9f5a27021f2c9870fb627521f0d28124da24c21dec9dd120a0ce66f68942866b19549a0933f06223da213cc90113b2279c5ef893e82f32fdc04a40a5a27625ba04ac035159d01662348f9e80ab1dfc50487c313d100d61de83350c82016402a8095150602943c180350efe1df42a78c7d199a05e44f98975045a24fa0bcc78100aa025454180350a9e1df46be83350c8233343c1877f077a3674052852300b2196432d817910ea20b44d08915117636ac4cd89ad11ea24cc4b491ef0e96319417387ab08260ce45c084150d060e020bcc64118fa06ec13c817911fe38044e34279a0be25b20ddc8ed1c0224da0bcc641199a08b201ac783014a015401a8059066a19041de8039136a26dc49a85c712d609fc0bc8e23135e1d7439c4179806a1e0c4b580a5077a26d419a865b230a24d432089b7122e19644cc88bf106200e404a83ab0c1e1bec47b91ff05ce00f42e381f9037641cc19c8b8104ca0f843f240a580aa02541808a830f020cd432d83bd254a05e41ae8ba909b23e345368ed90212120a04ac055006a02543be80a51596153c91240a58f06015404a8e230efa00d419a86590c82196c30783bd1c4a153c79b83d70efe48bc63e80a512262d9c49540a5814a064486d40a59c16177204ac7830f020cd43208095014a25bc4ba896d255225c2063cd7d1c01029601a92fd012a1e0419a865b077a029406388391271031e04a80a5066a190432d83bd22ae1df4063422d8e9631e2063c3bd066a196c04a80a518d201546d0923b1a3a14b429a88fc814b01546d080590f020cd4320865b0c1e0ef417d8acb1a4e148c3be877f04f235f40d9907717a629144e9409580aa00d419a86590c82196c30783bd134626646d08f0705f6349c3be877f04f226b470489a480ab029404a83350cb60ef432c8049219e015204ac0a5012a015401a83350cb2196c1de89b51332245c4a889830b8e42644d7877d17d24bcc4e040a5812a015401a83350cb2196c1de8deb1b3a26d44cc891712a2289c4d7409580aa00d419a8641136e367404a907b00a9025601a83350c8226dc02a86590cb601241de90b280ab025419a864100aa00d44db877d140e05e46d3898c812b01543c180590f020cd432c86410cb6183c1de80950efa1dfc0bc80a5129e23bc4b2895d233238043788ef5080a153c79e40a580aa02540bc83350c821df423787830cb2196c1ff8055012a1df43c18179066a19041de877f18fa016432c865b0c1e029406393b71dea103c66388eb112e23c20bcc3350cb20ef471540c798fa11bc06381792132274a0bcc1bd18fa20cc16d8179081e1f844b6417998fa4ab2063c91918f62442052c3350c820ef404a877f18fa1df43c186590cb6183c2a78e0d1e7a10146e392ad20e902563c18035066a196c48b895111ee25ac164875f05b62b043be840680ab1e0c01a80590f020cd432c8641077a015449f895b136e3fac1f28f190efa281a02acc4d00aa00d402c85c7012a00e464c8950812b01542e38c4d00b20cd432c8641077a3fac8098095014a24b204ac3350c8219641de8feb202601542e38c4d00b2196c04a890d014b1d2c39c4095866a190432c83bd1fd6404c62681bd012a266c499917511e9025619a86590c820ef47f580550b8e025484c8936812b0cd43208659077a3fac02a80590f02183c0c883e5059e025447d88f90b46) (ReplayFast.packedGroup 6 0x1e1c9724d9192e21664649896c9ab709d41c88ae51a9a2bd40a88fdc9a9b0e4417e83c09a8b1724794410f8c7e043c7bf42838506029c14a4d3d92ce00d495e897c8d3f00d44bc41998d3e150a01dc19900750f3620283cc9a4f0fac9f34ced80ee3b4a669c0e901db03b404e4cbb85fa334a65ac78713ba30ac188877513d6148c2a789cd0ada306a651c9ef097a284a64ac743182906ee0dd893e970b03145c24c8f8e962052163c611058d2e3e0f08b8e99031674a324c79802a3f2a638c039289131a6270911898cf0054a2e4c65a3464d1262bc03523412ade01c8ab6989331248064139802a04e2338c6211b910f462e7867087371e1ca1b41c1a8422872095c75f038102ee3b183d080eb02ec03a4129825601d2076c12900e903260768074816302c403a40b5816a01d2059c0b300e9026604c80748027004c0644131802604c2008c011026103c600880f081e7004407940f7802203da1b4cd6111f9036e56f80e7011a0e441cf839d0736217c4668e2d0a36315c06d855706d2076ca06807486d3067c7ea92911f421df415080bd0d6e0da47144c57883a155428f4c5593c227bc2cc89d098932fdc6de4c438f0a41e261ec4d70da930ae1a0890496cb1e145b24c1da726286a1bcc379125916f69a585bd1365302e01c84e4980f24749d788fc98071f3c4cf4c0192c624a45f5c9d112124ebc4d5427784ee24125efcd4511e6244c16d894c9763255c47e8a4313892e9647e859b11f52e364b18c0f13a1093e1e4824f07852de6a3e89f096cb1a7434a9078952334f459e8074825b04b403a472da52202dc151456d8a0216645bc903487db00243168a90849f093c77343e787da0f521a0c3e714020d044d3872d0b5e27742b685230aae2e322b6cb6507ce28043b88cc11e1e183c4af877f0ad92e364e6840f18e227aa5b2c72d0682269c5c689cd07ce28042d78b64971b37ac9e64b8795b6046a5c2c0e7060e012491e939d20c12e0695489cc8e5b36746d083e7277a36f44af8a010ebe1cb25bcc78713b91626060831300923ddc2c48be91eb60fe4771925f0549162688283130aba300c0a885891e2e03da5b3c0c10add2d964ee92a913d52d6e2ae8776909306f4167861718151fe618c8d908683157c6c3834088a3171c1164341a126284c4c8843507ce280407c88db112a212c22889430ff200e44dd8cf5109248dc61e895f04fa36d41a089f688a30f9c3c18b5b0abe33d422847f99b422d6c1f38cf50e5b1e0c8eb43e78e5a26441f38a150f8e27aa396c72d139a0c646ce8f83137627dc3fc8bd7134e0f8c50989bb1f0a27aa3fcc72d06321dd44f585231f5e367482a89bb00723e0c4fb89a707c61dbe3c08b7913b90f9e1f38fe68ed318ec6c5876887cf424c3c389dd0f260c646ce8f83007226ec4f587f907ce1dec3238f5087cf1cb44f5878713ba0c647c183e71cfd1da653e92cf0c7636d42ae8b0521563704904472d8e5a284c2568649124a18ec4fb860f0876155c57d878512864604504472d895a1924492863b13ee155c3c18afb12f237ac8a944ad8aae1dc221dc5571b0e438a1cbc015084e4d3a020c009142228543ab87590eb628044e6895f0082031618385571bae28ac06282559a7a0952062c557145610a46eb81612651010650a875b12be1d644e687571402002450880c5008212b431d90e303860e3c1cb4041942a1d6c4af80c521c60e3c3ac89cd0eae28040e180091422010431d83978c1209a415f80da808300245088a150eae28043ad895f26f60bec02089bb16b6269c39689f7165e44ac1ae9078818b01044dd8b5b134e24142a08a150eb6257c3ac89cd0eae28040048a11018a27ac1cb82fb26f62ad47638d3d1ef245b449280cd01de075403a8ee7007a002c2368fd71b52069c8e883ef00ca10ec4c8851785da376a21dc35b077d0e5e50a8759139a002450889eb018a01044dd8b5b134e24142a0875b12be1d5c500872f0e4a250c25680ad16ca18ec5c3843b1ba1031650a875b12be1d5c5008009142203141cb8aef0c023b1a1cbc0c5142a0e5c256c009142228545ad8943008226ec3ad895f0eae28049bd9386872f1d5c500800914fa2842062ca150eae28043ac89cd084e01044dd875b12be2d6c0048a110a2a27ac6658ab50ed2250c69e8b650ede4e9c9c34041942a1d6c4af8759139a1d5c50080091422153c5c2863b072e01046ec8fb70c0212b47638b8d1d3a018424b80c509f112b650a8759139a002450880410eb6257c15dca5d0a9e0aea020ca150eae28045c283970012284431d89f70c9224943078759139a153c3ad895f16b6269c020807d00fe12d48b98429095a2ec40d9851d17de27ac03a80cd057e0af4482854707aa0fb401e851712863494236809f01fa0bb44c88fbb20b63b9c1e2451783220b9c0fa4041942a2e141cb800914221d5c500863b0c921d644e6854f0eb6257c5ad804104aa14740778a150eb6257c3ac89cd0eae28045c28397001228445ad86490c76010412a8bef0a9e27dc492860f0e5a1c9400581d71d8e250c0c88ce3171909563b48517199501062a78161119a002c12e82550c1a010421385172676060c9948b6717190e5e0048a110eae280431d89f70c9224943ac89cd0a9e1d6c4af80ed14ba147425886011db23ac44a181c302c2264400583971701)) (q (ReplayFast.packedGroup 6 0x1244d085b90b5e1c1c3ba8be90a46271c6c78bd28b7303042ae8f771e0508c6340898f0fa627a20c0c7dd1ae6094c176904904624f7c3ee82531ae60b9c47882f327a60b2c833867b15122a0c5c886590a4622e47638ab5019a014c0c08f8d0b7232141a380710d02153c4ff89cb0f6a2692029c06306b2014c3ff45b98fba35cc12982f327a6419c173823127be2a2432c89a105962e444f988f10cf622e455a80cd1d8e2a0c29181811f1a32141a380710a9e2c242dc89c691e34d4449e48b9871a0e3c005838707222e4445c8a828fbb08c49ef82cb20ce19ec494890905ce0bb41798947132a4f4c5c88acb0fba0e447fc838f070e22e63ff887317523be482d80710766130c27884f31ffa1272439c1ab1f1a29b4079854f0b5e1e423ffc35904e611b45cf47dd921224a4176899520ce0b9c4a382cb0fba0d6464847dd84624f7c494890905e64f4c1738947156a0334763906705da26545f8865913562b2c29182cb172228140c08f8d190a0d1c7bc854f13a21ed658485b9881e16e477084d7270508c6118892905b62422118cd7305b6094a0c0c2311ae6094c16d82f31ae206049e9425392061a0447f42319252242417982db27a64f7c0c0cec71f1a2ea20abc2dd07d904c60668fe281371b7431c8df11caa3bf45144011868e092c17a838715ba0b04008833104a6060411887fe8023026c0ab80108137026c0ab81308d571aac80046d397c20b022d0c6d31519142e1838bd689cf0c1443944bf981602944bc8dc312e107362a98421097e011418b8ef2814b16840e680a50c821f744b58a7907a624bc3bd8a7d188a0c6418088f10f6a252a0e6c0a50c821f744b581cd09ce157c2a9897111e2415c285896714f24a1a273c0a50fba25a4273855712da22e44b991d90b4122e64b8803512fa1f74a02896a89cf23c44b4852309cd227e5ac8c3a89cf142c4b387dd12d602943208a79125e02b40e684e717ba0f5c4b98e470bda25d44a547dd8fba499c01a89791d8a1f7644f892f014a28ec01a877f12f22acc4bb89110fba22e447880a514761e044b7863b151237944b88ddf129528ee4be91b3014a28ec31d88b9113e24bc7238fb31a362e446f2894b199e482416590c3242128ee44f892f12fa22e4052897325aa25e43208fb31a361dcc5448de522622444165894b189a333c86182b303663ae46ed48b99b3a168244fc0a5113e22e4418c831273e162245cc8b9061a168245cc8f1014a227c4a587750a9e25b44b88b911b8e4b9a44fc0a505f62e4444f897882bb0bec1608a6d02ba39f230ec2fb03aa0b04536815d01e5073630e896b014a25c445c8979006a37744be857712de1e1c51d8b850a9e07325c2c8b912f22b4405241cd92da252c4bf892f006a25f405286410aba15644788f8112ce346c5c28977039a3ae25c2c0a5170a07349044b85922224bc4b986810b9244c46474b718d6e1a3251dc0a5117225e43208a8912ce25c445c8979006a25f42bb896f0f0e46c245cc97125ca25c43c3896f0aee4b2a3eecf3b12e507360d981cc8d3f05f40d4461d89c225c42ba9135006a369c4bc40a592e21a7c5b8861d0b5e25c43ee830d01491f763ee88b914752dc63ee8e0b12ce25c45b886fb26052dc651d897916e24b8469e4b718fba25c45b88e470d3f1a7c4b34b718fba28ec3298aa90c3a16bc4b78a3b1b224e8251dca3b0b4112067f8848096df155c5c24a3b8fba227c4bc861d0b5e25bc4b5803512fa15e44b484d1007225c429c8b9511e2317c5b74975830a1ed244fc9710f9e25f43e1877d12fd18763ee897516e2244416a85a10602391c4b8889f12f22e544788aab1c4a25a216acb710fba25d46d589791bfe383416a8559113e0fdc3298e1b08bf118c22f84a5092a2ba216ac9671222252c16a861d037a25a42c48a3b11e138363ee8dff061a227c4b48e0d11e236ac4bc8b71122225d44b88e150a9e38966a9896c9c2b2b246ff4e0d8fba382e5ca89709bff36ac6ff8d9d25a137fe3ee93b312d22dc4488894b125e0b3c4ba81bd0ebe23c49d7896d0a9e16fe79b85bf1d6d36ae4a58b7112221f744ba864d1f661dc46f289690aba25b49d788f096e31f7432a8b711bca25b25b8cb711b560c6c478831712ce252c4b887c712fe371e3c38cf312dd36ae67387dc96e34cdc3eec9750fba302c6e38b711f6a25a418289710f0e25bc3ba854f1b552dc66e38c0b0f0e25bc3ee894b1bfe32a432d8de516e137fe968894b1b8e302c3c3896f0fba367418b88f10eea153c4b88ddf99e625b26edd18112ed371e4ba8c0b0f0e25bc3ee8dc70a46153c2ac897112da09144b44dc79b8e252c54185a192ce142e34f8970890314d420784d70eba142c2d080d309011a7e3e987db0d3d371e3ee891112e625d44b88dc7006a3ecc4be89690e861f4c4b38d9d159223c462293af1c9a25b41eb8f369b8f302c4bc8dc38f9e4b2a6e0d4470a391f763ee8c0b981625fa5b7cb6f125d302e4b887c30f721a7a3eecc0b0efa25f46e08dc30abe154c4b8897d12d61f3c4bc865914f21f726e1cac925f62b148aa4dc192e21df49808966981716bc4b7896b12e625a46e08c0b0aea25c2605cc0b12d537064b4853912e1302e1f184d118151a7e34f897c972b25d46ce896b0b5e25bc6f5931712da2e544b44daba55225b26d3c96f12e2) (ReplayFast.packedGroup 6 0x34c606183651a6135666ac8d431abb17bc14f87a29ab313f46a1c3f910ce1e8a69ec82b034e0a9c41581a70b1a1acc27a85ee9183018c35888c0882f38742aa80e5082e1462697ccb128d534a649887c51285348e01a91908673277419c8c2a9a033014040910c87fb3c6c8f983fd09f5333e44b84be8ba317444e54c918e7245a413e895c988b26ac6ae8908987b135c6ae48038f5e3d1a0fec63b0dba200c6d481fd213617b2605d21d11da0b6c4964b95921a245c5c988ea960f24cc4cc8b9311e92bbe4dc89031282456c49140a38af2028a567d41d14aa01ba528c5ff058127fe9f5879a92f3205c4414873837a32aa09bc5a5026e2a245418fb31a36183c320854f18fa24448bb88731242248c48a8919102624aa439c1370b4a2a2468d8a830a9e244443991fc922319041808c8507224eac1608b0903b61ecc079870f1e6921ce2d28a890c822a0c2a7860f1f6624444399181129121ce2d28a890c8204dc7d98d1b0602321454185230a9e244450389ad13a6103c63e879312ea0e1c1c787ff10e60a9476d81b314da0574079807492eb274c50383011d8e2ad458481db02fa03346918ee123f6167a488cf6f203e3ea43648efe8b4b205c4ac895d122216924b7c40515c1244648886411566365c53c890f129e24b431791809223256c48886150c2e253c487855925f524464ad85c91222243c32d83d3151637942ac86bf1b1924464ad89571f66253c98c878712aa4aa44a98681082a24b2240c03d090123c63dc89568b4b25343e98956826f3ecc6d0895901f2205c4a78cbd06320c6c189894d121e34bc3178ed0815302a409b450989ae16940698508919f0c3c567411b816645e408d48b985f23b8a42ac54f0eee2bbc1838f36902f060402989748f6b035494647979b42439432d85888e1b15e4823470795923cda340c54f159111f605a811a80a71e4c02987b484a7148c3b640538e0e1a044ff8d430cf61e4c0c087b91ab21e1c9c18d1b1ae600441298301150632142a7810900a625e416ac789097d014e541854f1a364eac1c88a8906021e1c0298ec728822c240ed80650f6600545aa86e30e1a11f427884f30939094e38382530302350c34087930f7235647d988b90a8e1e1c9c193df05aa23c4564854f187a042216ac7930d021ee46ac89ff14a21e2416a47079b3a1a063cb89ff1a861e4c48885af2706134442a92e10e0e22e434083e3030214e440b485584a6060442a88f11222350c4b786591172150432d879313fe16bc9c184d10f2e1e5458384e9208e027c4fa8889119e44843448177014521566a1896f0cb222e448885410f2627fc2d78855270525be488879313fe16bc9c184d10f2e060453c896e93ff1e4c5ca89fe97c30c745c84bd985a22e4a5cacd430f2608c49e981810f1202946a1879304624f4c3208a5111e229e44ba4b858eb23402533c52d19fd08c63c982308df31c6c68a86f894a329445c2891094a31f4c8248a511b3a094a528c79314a24e0c3c389fe94a303e43c98b95002209fc6a18a510cb222e46b986410fa641241458a670212153c79b8a831d6e4f7c0668d2d13e606f43af82b2970b350c52886410f262e540088d73067a09fc5ec8b930e0e094a528c7d320921e4c5ca80111ae60a2c942825317c21e1c528938312f204246f28b8497c31e4c4ff4b959a861f4c68d9048970b2e4c4884979830215dc4788d4312f2299c45c92e11f66094c5df891094cf34b495489f294a3350c0c087930f0e4e0c2bb88f10cf6190436e87190e361814303824d094a06cc0058a5102122efc678891127be3ecc544946a94a31b745398e2d12da51aa524c55d15a128ee18c8b9093ff06043dc8d5892f306044bac7d3209125be5ae88f08e0f1d8c3c993d31a864afc4f980f90f264f4c3838d290ebe27cc63e8d4306320c6c1838b2d14a2453c81e878901491c1e3c993d3197a16bc38389f30eea148c2ab855f1b1e04245e988b892db0e547d2492f860624ba4b5c51d0a3203941344969892613224b3c6e10e3924be0738fbc830306044f241e59f760ecc8bf401183ca00443dad3d304634fcc3e581818d0227a2084c9cb0d02271a008c7b503ca08c40c082cb20ce4b845c88deb18fa00449ef8589202624442d793830af22e442d78d3302120a14052834714910426254902e80232e445418da10b5e0044497894b02122d543c883911d8d252e0088ae50f2124be94f91208f6b07946b982cb20ce23c417493d3172207940c0823120ce35cc47882e927a60b2c65e891125c222e46f58f9b0b5e4e0c2548579125e271c29387b4925f1a041f1935b139524464dc8681136922e64d2868113411ed627283e3138e363c5e989f283cb08c40c082cb20ce4fa44fd892903ca251c87f82e927a64b844d58cbd0c5e299c4df41e5925208c40c082cb20ce1ed49ef82dd27a64b842c48b91165a26fc5f4901303c90e361c6838f00151f767fc8ade8f6b1f740c0823120ce0b2c3da903a8fbb419c165818104621ed49e980090f0e0e44572938315be03344e889ef211a307a0f2ca0513564f940f2934c8f6b4b845c889ab1b421ed4502423183020b2c83382311252265417782e127a6251c5c88f4b140a01244d585b90f6b16bc4df8be913a2315443d423183020b2c8338d730462262c17782e127a623c45c88f4b13e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cfe3e78e1c8e0701443b946fd80a2379435f80510d8612b43038773061a2d62368cb590c0d12b62568dbc855b0dc414282ac895b1df435f8051077a1b0c2568ad50da2110c485857d0dfa384433e85c9135a4e3c6f28c5113811bf60bc8e591b5224ac4d684051cd912b602884ac8da3413422146c3877a110c52d86c30efa376a361cddd088515ee5e38c4688870ef40288a150efa284c2218a8920dd110e02883bd142a110c2bd877d1426250c615895f05a230ac3c484bf1bca2e4c4dd457b8efa1e1c4ee89eb185627346de8a891c59110e1de8a1500a21df45098a79212510ce3af8872877b1e942198c2b008215ec509878108861b0c4af86d1077a273406a8f12877b1e94219857b142601442be87810dfa4dcc1a090e114f20ef237ec0511bc91b462198c2b0f4a01442be853d0a624dcc6f289cc8d871e94350c051253915ee3d2902a8a132f6425f44af8aba1dc224fc6351aa110ce3618cb508661f1470744338f02110c36187a500a21dcc53c83191c6a12bc21993731bda15f2219c05115121e943b885230ee60c643c084431bca35f44e584d7225901466ff87a50866014424f8e0f1b3a14242578c2a8a1337fc4ff85090d860152284cdff21ee10cc028849f1c1e1e9431d8e110c92282402085c90a12153c5418ac91c6a1d2c64845099bfe43dc32393850f4a27fc31d8781088610cc028849f1c1e1924492857d0a8e00f47088a090d9e1b4402088951b3a183c4e6857b06022af471a819105ce07e428486a08af727fc3c08e4c893f37fc3d283ab21c510ce6ff87a508663ac450444339bfe27fc3c0844309a24dcc26b873721ee191c9c287a50c763844324860f0d861b4436788951096236c6158925139a00f42a7857d093e38d40c882e703ea1f1c7078a8312be0e140da8432893f37fc4ff878108861e94268937309ae27342be854f15924382221c9dd0d86276a028cdff26e61e9439f8e3500a237fc87b86491246191c4d28eb3120600f42a087a50c7638441f189ff1412183c35f8443087e1c0c37e840518a242ec6b881b305b60bb40f9895d1c1e06141ae8ba880a337fc9b980390f4a43dc31d8e110c8e19244ff87810c1e1b0c2e4884b11b630ac4ee8925134e31442a0803d07c61a14341876f09ca127c2bd80509d6737fc1a087a51d631f0c2be473f9bfe4dcc87b863b0c8e19241458eb11bfe43dc31d86490f4a1cfa758c341270d37fe4ff877d1bfd3a5e2ba8f509d1f269c74b899e9cbb19f46284e4d98562774717c9eb139a38b6679895e851f269c4d2891513420a3c71489329c5724744f489e51d9e24ea714c5c9191d385649c88ed19e624b26ffcdff141e285452d863b1c22172433e8647135a1924495804913fe15f48d289c11c5238544854e298aba2a0c2dc93349c2b285449580f90fb6265c1809335157b2af4127838f08d937fe5078a1514b618ec70885c90cfa191c4d68649125627fc3c0860f0afa46944e08dff1afa274c2cf852d191e38d42c492d69bff24ac99a854f135a12f44958be912163cf401e85471cad27fe67d8803a5da36f44ff863b20ce19246ff86bf100627844fd8a1327d224a44d59163234a26fc706cd9d121227bc49489fb1e76251c564854f13a238346798962900727fc3248803180724943e7891c900727fc31d88030b9239fa401cdff1006300c4d348039b7a41e44ff863b20ce37fc4018c2b0f9e23f46ce933c90071afc31d86490c1e38544018e258f9e2752706c30d1c19200e31d88030a46151c5648e1d93ca377e79d893a900718ec324860f0f9e27944018f3b12762b246ef89c50a9e26cc51a8fe09bbf0c342cb80f90a02135c521895715ca18746ef480381f21e2425f87b306de0e441c9839512ae0b6c14288031c373ba44e2480380161ecc7f1842901e2200a70ac6bf13ee27744f591a50a8e26ec70a9181128538564f580f915920c342a789cd0b32135c521895f1c1b0e44572861d0f66377e0af8e7d240532d69718a0c992b1f3c49445b9862616e252dd20d140d27fe6ef90f71bfe30ac5048a15134e28043c389dd13d6151c4ff8a5b0cca36f435f8a8307221ecc2cb82050a263c048e94a5ba1ee27fc50a83410d7e19546de8a8306020e443d982c302be144c071807f161127fe4af8dbd140237fc4d390f7142a27ac6ed878713ba15dc50485cf0c1e1e2425f89ff124a195483389f718a226ec65a8c9514b527fe87b8a150f1212fc1d58a010ebe28242e786cb0d9a269c61588951bb600f40de82db2132273470689ff0d122b041be913303ed383601c87470a9e2b244a149ff934e43dc50a8789097e282450085cf213227343af89eb1bb61e1c4ee8577145a13444dd854f159227fa6ffc6470ca6197c87b8c7d20ce37fc4fb8a09142a2d5c4928a011c1a257c6de8789097e10544a18ac90ab2154c8e98e2718f538366ff864721ee285432f83410d7e36f4705ca8306020e442a987b316120b0c03f81a09bff191c6efcddb1bbb1f3c5294ddb940a284c3608a0c872f18ec1cb4dc78c7617a26e1c793205636ae68d91909b4f192c5a8424f86ba093c1504d918c6e3636179876c9b13153c31d86531e6d214615281a710a20a8a43bc5990b3a21da22fc3f70ca6156422f4d73881e14d45694d718d7e1c0c6c4860c9a7b35c41b1c82b06c634f26b8cd590d66) (q (ReplayFast.packedGroup 6 0x215c45089fd16761d2c0c8877f143641e437d85cb03f207d41a281b302f6105450386411d7105ee121874b0d221a4c3f387f5101209941a18f6502f6000a52dc405081e30cc503485595a22a0c1de8a068f3f1e7c4b2885514b615f62be802294b700d47c8919090ab053c4f889ad13a614b47138855006a464441391d9140e16bc6be8bd2904f00d44134855938227c44d689d310aa438a3cfc6c3029e36844e089f1135a274c3cf8855a0f24714425c78113fa278c1ff90468f3f00d472388268d871bc48c845c393a6281c2d78be48a13030442843538f3e1422083c1071d6d053e0a783530a1337ac8c843538f3e053e0a780350efe008a0a7c3531382242c50d85c312ca053c284878f1aed053e2e1843b129241e41868b91029d170e1a9843b0b86235c90045c386a62de44e089ad121627c42a390cd12920d4c5bc89c1007227c44d6890b0a8e170c83484e48b8716bc3c585cd004510ee69190de86a724ac4d6890b007a27c42a3854f08760d4c28e80cd150a145c4cb4353925626b4485803d13e2151c202835307ae170c5038623087d170e1a983d7080a153c495890b15a2296c4d6435393e20d4c2e18a1500461dfc73945c38a9e13ec04f843b125626b4485803d13e2151c383945b132e120c57643538a9e13ec04f843b125626b4485803d13e2151c42a85c30cca1c1c4cb816b06a5170e4d6892b140e188c42a8405007a27c42a3864d0b8510ee2a7890b135a10ec425840515aa1b0c69f8b330c9a4d22599c92b140e188c01e89f10a8e170a56ac43b154b153c53e46c388760fe41f8884b080a24ac2a786c307ae26b44858a5b807a27c42a38a150c6a10fa425c43b0a9e27c44d6890b0a8e24ac7db851d02be3c6c27d83d71096285431a8e6e9097153c28e8fb702be3c6c27d83f923e61b0e87987708877153c361843b1f6e14743a8c15f1e365202383c54f15a21c1a361c43b07fb153c7db851d02be0ff221dc92b1676242c4d6803d13e2151c202843b0b87366450a457d8efe41e221dc40512562cec2a78ad11a9d0ef64b289d3287a0ef2203cadb1d6d0ef64e98edf12c9031e20389e68047008c0639078851f0f5c6aa40c7851e031c503878113e210ec4e9859f1afa0ef476689ac877b1fe487141138ca60fdc55681131eb9031e507828f140e1e044f889c1142a242c063892b0afa0ef486e457d942a1e0448580c7008a24ac4f88d53135a15642be89491592438a2beca151256283c22f8aa513f9031e7c9901d135a274c2cf80c6877b281c5998a83144a2592147c78113c62704507828f0c9218ec4fe83bd21bd110e186835d07820f240a9828102e50ef64e08d9d121624ac4f88a151e7625241868ac9157a2ccc6798964851f438c3c08a8921ca37943b889d30b3e35f429192d680471384011904521c629e43b98949063235da04bc3d71b8d008e2708097051e1e042d7864700450a3e507809713fa172450a867d13e2138401c90690f9e286c1de892b051e46944b289ad0c8e281c2c98783097d0ef65078a15012e27f433e86490cbe4cac503428f93fa172450a867d125646944d68647140e46b44a482fb21c61fe455e409793e2138431d86530b5e41a41ff8097051e25248718deb21ad0a3e31d86530b5e025c8349027140e00e45078783097e164c4b290e30caa0f7c56441cd80fe426a028c1cd077a01444e98d85039a014490c844280a301442e186c31566424a028c5c3051e1b0c0288751109615f44c4891d0f1229e454484bf1b2e381449d8c0b13ff26cc5c988fc9097110c3e785c28ea3170c3e884428d43275c47f8cf312b1170e1de80510ea2170c3508a890e2d1a861de87510d42170a3a8c7870f02286a2e1c28f039a0ef402885c314f6389a2e1c5c30efa1d4414781cd0d86110c1de8a0f0afa35f47c98e111256172433e8629191e25249cf87c5921614c496b4751851e1b0c1de87510efa27048e290e28b871afc36181cd051e258c62a87610b8636a42028751270214123a8c5590ea1170e50681cd18aa27844f786c3051e1f145f38559109614c448485c30626421a425c96310960a2c8438cf5181d212e42589ee8f8b27844b189ef137e1f14425c947273e09423e2c96305163bdc5fe90868e0727144ab921712750a3e381828f0e2f1df46de4703851e438a256c30716b50a3e02881cd051e127e9248772851f1b0c55980510d8643940e68443077a1afc1478da90c0e10140d9870305960c0418687170f0e127c4e2895711fa267c4ea84d71989127e3be90e5093e12b239fc5ed02fa374224fc30d06021afc30381b30756127c4cd8dc519e224ca24fca7d0a461afc6d48405097a1cfc24f89188e7f1afc30381b30e7e243c678890c8e7f12f4202849e8e2f242c4e9896519a22f2471a428f88860ef4147890b11fa1df4256c7cf12110a3e1478443077a12b4495891d0efa3252147cb2f00a229e414744ad965e0734361844300a21afc01e84ad0e2e15f425e85471cae181238bc78714f22a243b88937127224ec49688a30a46306a37eca79127912b622183bd051612b44fe89f50efa1cfc4fd44ad85162cbc22183bd1c5612b43be9234895b0a2c22187cf210a28320e6c0511bca1b0c2568703063201440e686fd062e0c341658443077a1c5c3be878926a612fc5ca873f15dd1dbe47f8d2d11d9) (ReplayFast.packedGroup 6 0x182e465813111c600d446d87c30bc31df44734131894222dc38088db19061c0446d86410106021404488cb0f72239ca3b86dd0aee2a2445887711722148c18c85c5114a33cc2cb80ff118625b4591813085c30b8446f85cb11b61c044718a61104d172e01a864114f2182c47142e18afa178404f85cb0106021435a82e1116e0d74150830b0202229235ac2cb05de0a841ae88b68b970b8445b85cb1195178629e88e3054e0d7445b82e18fb2232a090c77f0bc20b8409045cb8a7615142a4852f117e22ec2e588a485c3238c170860b916e12863e988ca85c329e40f7c53d11bd04863bf88e309160484456806b00d2019c027804b009a37d441f85e103de06cc75c41ef8322021c04181ef03e60b8417482e70c5e22dc46f88a525c222ea090c5e103c201ac0348067009e012c0268893024220fc0d681b102fa018c11d84a111b61b5c35a860a89431dfc47185e1010e022434586290942181a090c1e11126178409086e71cd6236a373c1e1112604843bf88e30bc21f2446f873f0c0e1b9c3db802282431dfc47185e10bce0484245c70111b5048636b878b0cf2122c0908dee904f22dc40dc7db119517863bf85e08d231f0c01145e191c6232c2be88df0c821f3c46d45cb950e230a2bec8e30a7b1f2c46544a18d7e1c121ffc7d511950e6e4ee8b85139906de4f08b8513a100fe2e981b70bc2128401f4023804615f4419839b140e008c40d8f93135a1a44a1d439b8b9628544f8802307364074739439b8afa27c401189c10736278c1ff853d108a27f440d8f93208e26b240dc5cb204d14f6485853d138215f44f8802307363c8229ec9f1138214f401c857d0046252470f84ed25de16bc900906907fe1392097c31b01823b8c76b812f09f6442ca36457d8d8615f455980228afb209c2ac855d008e008c36183170afa09d440d8a8b04b634e2413c023104e3e4c6e18a1a904f008c3618bf71096155c36189fd104e274c4d689c113e2008c50a8ab31832281a425c6c3135a27044f8802314b62fdc4254a5b808e008c361831719ce008c518d079035f0c5c13a865b103632a410b817d035d152e2a58d90932f1c7c13a892692eb0f04803823c90af22644278a308be309d43288f311a2a17c43728ec9136646f452648558ca23cc22f8c65104ea17c468a872307f20fdc264483d85fe0e4459187b30dc643ba404c9df0f9627523ffc9d50f9e27723fac3f924a51f9e18b8ce48f8b0a2c605890f05a223aa3cfc9871c8e2552380c7cf1195121e3228f30890b121c242879a8dff02347ba8dca8de309f464e46db8ab23382348c7870d224112349c3e9180a13ea348c7870b97008c4f880351a36265c3e98a1a8b87188431b89ad1d1a281a2cfc7872096008c32a904a8a071d8c81d44b9804624ac1748a1888e31d8c825443f89ea13bc428443b8f46358c06186b287eb45b48a282c2877b08e40a38064868b110c19cc35d049e0a84236807b1dcd09961c68aa683e30ce44f540a5814a41e20bdc3f508c503b641e80a58f02194c01180a50d862a247a784a91afa405413b87c317610296329855f1b661b0a04bccfd01d9008e04b80230efe41e404bc097014a05ec4a48afd0d8505ee01a809702f6265c56292e11926148c2ac890b13a627045bc8bba82f700d494b8a1a814b025c0f88559158a008c052877f1435029604b80a5129207c42ac8ac5142a05ec90a8a0683e305ec0528949012e27c44e085af20d21b0c0f88a1b04ca41e20f8c17b125627f40528949012e00d41a28a1503e2025c052817b0b5e41a44f883ff138248dc86c434585c20b9c4cb87f9121507c650385c70c2e06444b281bd191e07c437f8f1484cb4b84931417b82f6348c871817b812e384c04b87f9014a252404b89f1121615f401a8fb3143627047139260814b025c05286471c2629e404b80a50c8e2fc404b80a5273e4b1c4e989f11afa167c3e240a5814a464405286f0829f10142498d48814b025c05285531591029604b80a525c215f2052c0971256281c48580a512ca0b6c0de814f13a603544f88531140e389c2d78ee11afa140a052c9d313e2242c2988ccd012e029455a80cd02f64012121c2f1248d05ee04b85af1f661e2c01140a5861a0e3c0bd8e7d014905ee18682c51de20bc40a7c559159102960799202812f025c4a4892b135a053c3cf843b014a2cec485817b140e0ef44f8830d0486510415589d3081e00f42968d53088210fc50a84b907ae00d442a8a89143632144ba8137071a0e3c34c86db03ca1ffc380806509e211c424e42438b8626b20bdc30d172215f2052c30d121626b44f8817b01d618ec73a8023014a158a0bdc9d3140e0ef47238d5314290296a218198812f26b43cf890b13e2053c4e9852d012e00e44e08e27015a13a41ff878116f1025e49580970046283c01a8a1b014a27f459d9180814b025c011864d006a02947239190814b24ac3cf890b05ce0a2c0a789d3135a259466893af01aa09f45038ee50565025e145817b014a286c34e879f121627c44d6814f13a614b44958243142a18d425e8d53012e37ca121c92b135a1e7c485803d13e2053c4e9852d14b619346dc930511260f5c1fc843f0c46281c36b86b51bdd025e04b8a06814b1e4c83c817b12561e7c48582e71b720614534878d014905ee495879f12160b9c4d6803d11ce))) (q (ReplayFast.packedGroup 6 0xbc015854f15a2098a1f0c417018a21740f4888d1c2621d4015802d283a19249bd88651bca0f847b98878882f07a44468ab303d222347098875040e2224015803110c218bc20b85230a9e38cc43c441783d222347098875040e222431780c510ba2b2443282e71d3103160f4888d1c2621d41038889018a155c5f4886910ca20b443082cf0c5e3a62156c5411c65081e4428207055a0c0443881e9111a031442e84e710c218ec4118875005600b42a38516855b07a444682ad113a00d40bc889510c222147098a7d10ea148c31a8e5a855b21a410382cb055a219420b88a10eb621aa20bc869055a081c0f4888d0c76105c36e8de50da1105e44287cf11290ab610382cb005e00b41868871082e22843c482ad10d9105e103830d10e20b2c017802d0c05081e0f48f83111907a60f4887d0a52081c3af88691c46221442e843d1e9e4cdc43a88610a8e188c20b87730c9a396c44a44178a5207a443e843d1e9e21d4103875f10d24cdc43088851c4621742a3802b005a0c0420b443d8a52081c3af8869111210f443086170b960b2c17d8e9910c9172e29482070eae22844428787110207a443e8aab0eea21e42a98575208e21d221ec529040e22140f4887d0ebe21a471180311e4e0c149998895155616f443a84bd087a21e2103c52903d221f410385cb1112185430b8875265a21822e5c1e910fa14a4103860f1bca21e4015802d1e9e1dcc3b888750596148c2ab862310ba21847608ea110c9081e0f4887d0a5200bc018919d0b9e171c448888916ca17ec35f878511421b1444a864d1b721c6c3b98771040e1a3462f8f4f1bca17a42f590b1112619e22becbe905f62aac038453d85fe0e446e545299132122c45088850a1f1df43e5889c894316c48c6448b8f7e22120f7c30903de110632881a506b61352131c2631129105e28b887087ff39040d1882a83d307a444084d70eba00b4018850f07f7166444241e98eba00b4018878711420fec44c88850a5e07a21fdc787114222142ce875d005a00c4286852d0a6221d442e86c325c21e0444a87b711390bbe3218b3e85c3031c49d42659426250c3e2852a825b04b404e40878cba3cc2041c9dd006a277a035d2af094a1c82034cc8b13a1019e2f683cf14b1013e69989d118aa258c4df87611b7d01364c48d1b13d5012e04388df05c2238c01a88db0096239c3e188ca8097020c454808711be0b84471803511b6206c45b83170ee6197c45d806700d20134035804b009e09945be8ce7107e171c3ba85230c1e0bbc80e8785117e39743fd42ef84ca234a170c08711be020c45484a10e0222dc68d88da84cb021c30588de83e7108420b417584ea05d20f7c1a5054105d618a8de882ab12c41c6408791961b9c3be87cb11c5020e465808701061efc46f408986ba4162043c8e7010e020c0f740878efa238a042c55d1bb22ffc0aa81748107020c47185e11196020c47180350f86236a041c48b094222dc0338069009a01ac025804f01122df404281f3115a020c04388bb0c463abc46983d71bd61c1c45288bf015a2cda043c06700d20134035804b009e02245be865925c2324c54488a5243a230c80987b51161020e456806700d20134035804b009e02245be8523150622c4167875f037a020c9708c93114a2f24461408380ce01a4026806b0096013c0448b7d0a462a0c45881bd115a0b3c04380831176188c0fb41f3894222dc0f98523159107ce25088b72646317c0338069009a01ac025804f01122df441f85c70c2e128445b88bb1c961a0445f81f30f0a205c8d241f391ce1ee4465413185f63aea090c3e909ed022609088e30112237c465877d0f7e239a090c04d009e019c034806b009604c441f808911be18b4170818502422ee43fd4089809a013c033806900d6012c098883f05c20614041808501123864314862f11b622ec5688e051b2e148c45288bf020202b42e588ac81130134035804f00d2012c03381210ff604c441f8087011207cc307864111b6014433e870483e70b2c026804f00ce01a4035804b026220fc0f986291722236a0f9c2e1030a021c04181f303660b2c3bb85230262078404180890c124dbc202844111762f9c5eb88a505ce0b6c17688ad1162099445b413185c206141fd88bb05de237c09888db0c6a0ffc70c413185de04c446f43ff85963e0a098c0350262238a177c3ff11b60fec45d863705c2061470c863905c20ba416e82ef05e622b445888b7114a069c5f691430dc22d3c354871887f70fec17085290a7a359436e857d11cd17168f481a88afb1ad446f453d806a36a4465853d11c514a631e818503c2236c29488df1b52182412d8a291512209a294c8db0c7a18cc04380830c1206cc0f943fb83c2107c21083fb11b615f42e2852911bd171645f88c3010a022405287a528ee232c2ba85990a4a17122bec57d1b2e237a2bec3fb11b6107c294c2e1030a18cc04380831c3207cc16582dd05de06cc45888b7071a0b021fdc41b0c7a0b840f0852911be00d407588cb11c6365c29e86070e7e05f42f383fb27de06a229ec6dd0f72239a294c52915d615f2294c4211186101445f853d0a52238a373c8e70d6b1efc46545298a5200243c0877d118e443c47342e18c16237c2be82e1115a182c46f83ff11b60ba4026806b009e01a402580671cd220fc0c8862d1c31) (q (ReplayFast.packedGroup 6 0x42644e880fd0f0a033406880cf141a11ac234800300ea3694435c4052559000e01c8177033e000c2f78a630a52146c120886e90830e7442048699bf213f2432c0c32049217676180389097212c39d873d099a27ec01c83f70ec60a74238856b10ba13f427d8df90a9a156c8768c551e66348242ec29d0072030c35b900c90971cec39e84cd13f61d8c358c03920024032266c84b00721ac43a0893b1096219442e449d807201842c58ebd093a13f427b85510bd2020475488c10ca213346af84a50a41219601c86b18d62215e01c836310ad218658886e118c6002a42bc8570f4521763a0877d105f1efc4a446b190ce0fe4358882e90af1acc698803890971cf44f2877d107f1efc4fe483393fa1ef63df89e488e311c43c087bd08e21d0439e80391272275c1b18d43105f00e41b18d5d09f91ef623887810e7a20bc4ee87bd1ee120be3c08ea488e31cec23889e0904f282c4a082d312b9208e3c1903a90371d5c60482c48ffb33f404e47fb8d121a1c28747f193da273c81085990f0e277a3f7cd7f124e47844b047e399fa056404e47df8f7223f23ecd3b301491f2600185288f6b24dc26b89388e6b1dfc02887aa8d8b1b14910470199ae26da33cc679126d06fe1158632814706f401e82db03ea07dc0df822b01451b9e2e38c7a8da3172c28746b593ee00d44fd44779b62103c35a93af08ee173c48146b59966248a33cc9331dbe23b2240d1bf1251012e0258856805700ac025848080b3012c015805882cf012c0b340a38056012c05143dd8056012c1ee46638096292a00cc02b00960062319c02b2265182e025802b1ff5180e015804b1ddd17ee0158de6803f00ac025801e830f012c01581868703012c01583808bc300ac3f140038056000a2e5c02b0fbd1506015804b145d14a6015804b0ff901b6025802b00d9147e02587f08a1f012c3f7450b80962e5a283c23324a5136616d87b71249132e4c48877130912ce35b8542889f1aa47dd4449a7a2378448f441797720e7e4fd89bf27d24d9c2ee419793c227ec4d58909137e13449b38541194105fe0be8abb0d8605fc20b8dbd073e065c93f4417812a2aea1cfc6c31b7a28140cbc641161505fe55d86c3032e1e243be839f240a2aec36185f3033e1e140cb818502fd0e7e55d86c30efa36f43c285f302fa067c0cb818517e22b2c32c841701e6153c1cf44178be615741cfc039262a05fc9b3911c81e729b4763839f01e510064ab894d0fb61f4c4af803512c50fee3e9891287c3256448791a5129d0d1e4f38fdb14050ab6417897a84bf1dcc3ba85530cc905fe08687d3123a27944f4925b13cd04364c6898b1226496c4c7410587f60f8415680290ec604340828fbb068e05fc3b1900d1fea2eb49f984ad037a3e642aa80091b82478c1428bad095a06f40048ada823b06f4502410586160a840828063021a00a43b1811d035605fe727900c823b0fec086817f02fa04743b1903b10de097c133c763201904761fd810d0aaa1d8c22485191e5a10740058b23201904161fd811d08920c2c082886f072610040b8806504ce0f02200c86f07260c2c1e1420797e606aa082c555150e0c2c28c8f2d280e146c20e91bb00164a4459184010996118c08282a2823b0fec2aa802906161d8c08e817102de0194224844f0a32105c20e8206889f05c4032830b10de099c1c983c0889304342814417882e10842248e3f0cc504761fd8555061612cc20e844f023a047c07280bd0016019413383c8896704341fd855506161d8c81d900d0a32360c43744178aaa147c08182a2821b1e041ae83fb0aaa2a1c185877d082e136415191430d5a131c3d18497021a12cc836873508b70584609410d8aaa05bc086810308b6146c20e85ba882f1df405d43fb87f61df420b40b381660a8a245c9b10b3226ca20bc2ad082e00a43b1848b201a139e327802e895b10f4494448b80721d8c50e93f30eda0fb47cb843d8f96247220bc55b01822f547dd83f309f50fee1fd87810a050fee1f0876301760fec50e8417207600a449584d92286393c0ab89fc882f1d8c50e80290a0613643df891d2286393c0ab89e487f70c2c3b180c128a10ab615682dd07c3255c166c74f0f7e1df44b242ad80522a6a11bc3c9046e4b0a131c1a7087e17ba103cb23001507a631c8718818b2d8431c87eb24a61e8c139882a80632fb43708fcc805f393c9869142805700bc450802b09162262017c8850056143c44c402d8c9610842aa896a805700ac43881e9111a081c43a8647110a00b43c38a79110221946cb88791bda4dfc42e402d818a21f444288a10b3a1d64018802d195e21e2016c1e9111a081c6cb88748057081c43a80c510fa07a4446802f005a098c4348761110a00ac42e939f10ca09f416682b2805700ac016816b05ae14c407f426384c621e40f4888d040e21d4062887d005600b44428525055a21949cf885d0a2e507443042ad84c621e4103887503d222340168c110a162172131c1e9111a081c43a8647018a21f4015802d1f6a12b4430885d110a14c428b4207818a21f40168031110a14b410388a10f0e220426b83fb0a0d081e062887d110a14b40168031190103160f4888d005600c410388891c2621d4062885d07c221843178263055a21e2131c41710e2031442e83e110c20bb40f4888d1c2621d410388890c5e) (ReplayFast.packedGroup 6 0x54c23641cd86ba07320f5c35d13f226a43178615124e280c0e6c07900ee162c3d1400d800600ec0b189f90c1e00e40f58a11039a26a43178615124e280c0ff835d001a09d403c92510f4507fe3be91872225073601d81630072000c0f589f90c1e07fc4938617039a280a0ffc03b000600e42a68a1103fe3af454e88670d5e1e8a0ffc0390efa162c03c87c0839b311c21081cc83d700e40b1860f0df62d243128a1f188e0736540815f04d1060e0c186291a55060e49286171401058e3078039006a52142ac8bb5165d00ee307803910321d0c01d9041212a058c4ac818306222ab45ad8a3711fe1d0c82087470dfa07320c1d0952082060c3a1830d13161f4c4f241cd93ca48b467980230f0e275a0c1c60f00721ddc2ac8b2d17222cba0b1d041212a183c5f8403b9032183c43c8c5b00760bdc40c887918b600ec307800308ca249c0b189a90c6a188c5088a0300722d849868065018607341f881831be2067c66988610dc2505c0ff8718830700e41f88b61261a019406185e70d2a2d9c86590b909f2159c430807b19a608940ea8182839b00e45b0930d00ca030c25985ed0bd213f40cf8df91602159c4308cd3084e36920b1c8791032316c307803902c6030c57486b71e5d058e43c803910320fdc01d84fd0d62035e62d8df91e6643aa01dc81910f2316c30780390076036406b855b10b90366060830f034a0a9206bc00310f226a440c8c5b007200ec30789270c6a188c5088a0316c24c3406b914326b2494c7e384c881af00e401d860f000621e44d489270c6a284440c8c5b0c46280c98681cd16c2019402489610bce1a543f48f171416277c4e7846b08d203644bd915d069e1e24165918301ad036601c8c5b1e2e273c06084fd028a258406c837102c6264a06ccc5b00720304395872501ae0b2c0f58119019a0ada06bc72b0e4a0abc15881b50372035c06c804a839b00e462d80c1054a0c2c875403b800621e44b0881918b6183c01c89070076249c44a89a90c6a188c5088a0316c24c3403280c3012e0a948128320812f316c01c8b61261a0194061819f11320fc42f381cd09f2159c588806f0992025c6bc86e12889073601c819f11320fc42f38b61261a0194061843f027e0c8404e81cd162233f403784c91af21b84136871c913300e45b0930d00ca030c25984fd027e159c5a2806f0a2a027244ac0030c1e00e4394885d0a9a148c4e787f1148500ee40c887918b6183c01c81a51d12206443c8c5b034a000c48389610c1e00e40238895186233b41fc89930076273c44c889121723bac4bd4899a126206201dcc5b0072183c6769093007230c41f883f9285606944488aa1261a135434a8b1121720894005803b012d225643c881918b6183c7d5830921d5224601c80c309a921e643c8ec1103221e45fb8747186922363958b68910324ec440893690f320643a3860f00725214291854f0aba221443c48898f72008a442c72914f22a2449d893711da24b4440c8a3148521e601c94850ab220643a3909310f21f4c49d891d01d6217a43ec90113b233cc4ad4879930224c4489862301d6263242fc85f133d21de4cd86231391073601c85e90bd60fc40cf8dad00de07345144875933e247431a89ea90bf188c4f344b3807234fc25948198c1e000c50b87710006285c40c8a05007215642a7855d135627448c989090c46186c4948a131e4e331c4b148198006285c01c8819212a27eca428559135618bc313892929062d5a40cc003142e183c42f8003142e29f401c85590a9e2064624487193a21ca48e648199a3646440fecb910dba07f4a0b84a51031217e42f89470c1e00e4394892914fa148c2ac854f0aba26ac90486350e7e284c1f884f310e236a436e903710ea07545c648759cc24d3c7238cd316e121c601c85590aba24242a7842b00fe21c40ec8e4719b921c60d989d103aa33c44b1486d857a0272435c05f283208cc26a485f8c1e00e40758a13109624a431a89ab0ab22172425c1a51c3e0c4461884f305491dae06082f90aa22142266c9ab13de15142b589d118aa442461c84798dba1014a0b44718ca20bde17b8f54823b2f3482d40038e761cf426689fb0ec60a7401c900d207643b400182f5116635d435b811d018232146ad85430c72076c0cf885f08f1047601c82f51aea1adc45990391e663f544358fbb09fa2d8424990fd03b5000e3b184cd21da40343b5873b109626ac4f785450e7a27ec14e84710ad6119401c8003023a067c812806110bf018c41a411da1da40ec80689ab053a00e4394811d13a2315442f886b09fa16545b08bd3140921ae436803890bf27444b190ed207640344d5829d0e52018402f8ff302c640948a185e71212026c76f8a0482c7017c030803909f6450c2b3411d8072258c4d5886b00c221c427e84fb1eba04fc0a2811d1b4a108c28a8511239e2c8c0b1885e823b3fcc49489630e561c9404e80cd0a2633f428a82b316463f3c08e487180c200e41f890251aea179c2f2925304da0edc04b84a1001521ae01c886b10db0fe47dd8a6f00c921ae35b803909fa16545b08493140a07bc87e892910de21ac6d2852119fa43c4005486b8e4e21aa001c73b099a258c3b190ed207640343b5884b135627bc2a2873d13f6214c14e847108ca00e4393809f0182030c48486b715f2026c4948a05007a)))) (q (q (ReplayFast.packedGroup 6 0x1d41ea815d084a075c8cb8ff900163b9c0a883be87fb06ec1bc8bf101561ca41fe87510c9a28dc46588bb0b3a3b3446947518f4a41e41fec1bb007236843d281bb06f21b0c104c03505f60224221820915790de60dd80ab001a0de43a8877f0f021f1c42283fd11ea266c4cf89a5133a268c180853117462c0c47448458f8e1d4401a878106f206ec3d280ab0e5235f41fe8a830a4640c43e188fd138a38044f347c783761d4401a87930f4a227431d8a890d851d460dd90950f4a235c1fec7a50d850de601c8da103771e9401c8379037600d46ce90e283770de401c81bb025f15740978588837706ec146437981560ff44e283fd0e4a1d444228379006a1dfc3c187c700a212fc4ce837f1a050de61bc8750908b1d443c083788f8f1c9401a877f0f021e0c02884bf06fe1f1c68188fa8f8f22343c184bf06fe1f1c532893a8f8f00d43c087c708860c345308a7904120ce23e3c5350e523c144c3475192ae0ff61fe87510f72258a3a8c035263d0ff61fe83790b3a1c94351c0350a0f1dfc3c1805118c212fa1fec0ab07fa274401a92e887fb02ac4a9879306f306ec3d283790e861ee483c86c318be27921bcc7a520f227bc3618ca90f8e29e44948641118d06ee0dd8a8b150a1e94055837913a214d4438437983762a2c54280ab0e521d1c49b8535110106ee84a81bb0c761e9405580390e561c942ae884521ca2d6c90482cb03660ff43a38379055d0ff684a8039037618ec2ae8845015648240d990e516b60b2c3d2872b0e4a307415741bba12a1e9401c91a90c9a06ec87286c2837706ec055c0390a9e0ff43a88851115a02ac5458a850d463cdc1eb8506918736bc01145078a0e00f4259800d0c4a151c54a46a38a0e2a2c01e9095096600e42a7800d0c76439c35184050c4a151c6cc428d92c61d1c49640ab915a0ff401c87930efa379401180ab0c762272055c77d004622b4428875107fa02ac01c854f1e6e3adc0668aab059601544618c2b124a257c4f589a71402250c2a38819007a0a3407e48c38f86255c461891c91b744e475b48d393561d0c4d048bf917e2422465c9ef0e862792456c03915560ff41868717061a0ff48714851807221441888aaa90a30ff401c901d0a9e42543f38dbc8ea300e42a78751203a022c09790948ea302ac01c85890ea2214484a47518072367401c80ab0b120ff43a888518efa0d4a3a8c72510a222b43a887890e8e2902428caa500711d46922851b8f1242fa1fec3fd006a00e4055935f0b12232c84a43fd8072153c1fe84bd8cb61dc21fec035015600e42a788d307fa101456888db149600343938725173222ea1fec0390a9e14741fe87510a3102ae01c854f121e4f1402484bd11a602aa25ec0391bd60212055ca5b0072153c48793c5001a29bc1808e770156146c2838a8515163cdc1eb9165097a12ca28dc0390602153c232851b10a2030c0778173023a0fe427b849b0bde067c14f80c91b4a108c7fc800b1d8e09341e240ab80720c04556854f278a267c31280ab13d52a9e3ed89950e8e24c2545c9090e8e23b2542c9ab0e8e24ca537cdbd14b71df401a80390a9e48ca487c0390a9e243c01a877d246502460b58090921f00e42a7890e8a37146c5368ab50a3a058462e4a4b92b21d0c4b14a2fa552254a50fd01112c528563948909140a26ac4e88c551c0106ee312872903761d1c4848a051356274481b8e0083771ca449988a3037527d6394896b940a26ac4e88c5517a525760648ef0921f2b2c84a46b980ea1ae473e48e79eae3ada471c4971d3a0ff246fcc031251222e394874711da222c49b48db92521d0c48f48d38072232e2a78056918f00e43938995140a3ecc4d5909913a21a043838de5212a0fe41f890f2918728944f348b78e4e003445b48bf8e8623fa45dc9f30e86281245bc0511e2922c68a68770915b008c3928d290e8e49120c9c1931153157418985089117228c44548a1944a2282452c99d0b32267a450c9f30e9624fa44ec43f0f86058a44ccc2b134e151c8184113a03a00d422f811300891ace01a923e87ff195c2c686b307fd22562d88bc090f31fc45e9485d80c651a240cc03d037a0b6c00681f48f8325043a589f48eef23f437ec8f30fb630aa358c6411b7918a63c394608c4b27bc3a3893a8bcf27843a389388adb01fc03d93a88acf312484a450792521d1c48644b394261d1c4a1443f92861d2c35a434f923e1d2c48642f78ada27320b1c9e50e9624ea01dc9590e9624b2006c163001a00ec17b86a703d50bde01d800d02c607ac307803915d217ac2f483f905ee141c41542f782c6000c01d860f001a17a43be8a1900720fe43d187eb230d07ae3be8b2682c700340f58bf702c507ae01c803b0c1e00d4006872902c61e045448d9d276637943b888750a461df40118d7d0f8609da0b1c0950075044e089845e801b00ec307800300720034888803502c629ec597416382c61e4c35a81eb1342186c4f98ab3248507ae97b803882c700e430780350e96250c3138a7b1265003601d800302c62c94001803b02c600344c980031fc9003601d8163000600343c089df0072058c1ae89cf0b4607ac6a38a11056f2f54112c90700720d744e787291a6e290c4b092a505ea030c0ffc8210f4620ac13987d683d700e40b181eb061200a41ae81630072073450f8aa3162a) (q (ReplayFast.packedGroup 6 0x38c46238a810c861b7ca3d40a98d5e1e7454e40978006003401d89930152444401c809706ba2f54508805908ca02ac0e680d70b1620ac3ce827324a61f5c17a816504363cf42789025033606ea10dcda30bfa4aaa0ddc3d5037647a43f18ed50dc218320ddc33f19aa1ff20b2c0390b1613bc74e8f3c81af0d7401c91ab0f461ab441080c3204a13f4a2981aa8157000c0068097165600ec4c980a922220d743be8a190f0625ec50880390e4a280c05587a31042030c9528fed12c102ae2c5882b0f3a01e4139866724a502a604b87810006020c2338469001a1df450c878312f6284401d899300b2213c01c87250d4e03140dd8a03128a1b2405587eb0f462cac2b9882b045209cc7f689610f560dbc1c083c10676048c17f83c5120e059405440ab8d4e119401c83f90939025e001800d1352016401d8993142219b42328039053a410404b8a0303de249c055806100c60fe441a8f17030a067c82589071032258417a894b12ba03bc6d2842302e62e9c00540ab801a410414e80030076264c01c82250006003401d8993053a00e47dd8bd5120e2844820809703de249c50189a900b219b44b08819030a409406186b700ca412c2f7827314c60fc411f80750442087c3c888630a323c347954097801a410414e8003142e00e45b0863900f23eec9868bd500ca030c8128f33012d0166001800d0076264c5088039139e02ac06b821b053a08745018b610c7201e47dd930d17aa01947d18058844b0bd46ba811c843b000c00689a9139e1ca433488788437000c006803b132602ac06b89a9139e284401c87290f021df40418a19018a280c3348582818b1a9c06241bb86ba215a06bc00d0006273c50890410f021df40418a190b46000c0069111007241041ae82b68157003400189cf0076264c50880390156410488887810efa020c1ae8a1917aa168c11240ab800600344e7803b1326284401c872915d6193c3558e4f053a3b0c8a18523120e1fc406b8a4312c10166001800d12c2241c820829d142e00e439489a91dbe280c5b08639012e2244812403b8006003401d897b001a1e241d5878315c500ee001800d142200ec1ba837106e60ddc50c8003001a1e1c4ef84690a521fcc3be9041053a25844f6805901ae02ac4d440d780060034820829d142e00e432783f715d21adc06180d709f90166001800d007225842388927139e1dac02c80938c9e31ba02cc00d000627b448389a91a9600f40b582ed0a2e024c080403b8006003401d8a190f0e1df44ef8a17066e0162055c00d0efa4104001878713be1ca439285991d9a14b450184790a090166001800d109e1cac19583290246049410e821b00b100ee0018fe5001b02ac3be800d00724ecc3bf86c3006a1e4c01c855915062b246ca92f7007610fc3e088a1069d02ae01c800d2766156484a8ac9001a02ac098c6591b7902ae0068a7b0071003601c80ab0376008c3be800d0c4a2a1484a81311b3a2a2c2a3828d0e8e0de43e784b286f31934442428d8376008c3be800d007204c46ce8a8b0156274484a86250f0e179c50a863b151233cc14641318376008c3be800d0c4a04c455384b2863b1f6c4ca4131826206ec011877d001a425454286250f0e179c055803900ae19342ae87730d1a0c74354837907ce1d1c49b92a9127d0f9e0dd802302621df400690950c9a00e402b855d0ee60c7434686a906f21e1c0558a1486f31b7458d8c631b463e9a098c1bb00461df400690950c4a1e1c05580390e52022c0988f27051a222c4e88c55188904c60dd80230efa159c006c1bb00461df43c380ab00720ff42ae800d1d8232a44658b570f9e507450a400d8376008c3be80ab06f200344e88a3726364352006c37905f60ff429181bb00461df43c380ab001a2e445f8864d1196234c45d89f501231d0c95489d6801b06ec011877d1b7a06ec011877d01561e1c0488c550f0a01443e3800d02624b0490f41d791f6166447e40918376008c3be83fd0072157446f8091121223f43e78c2a812306ec011877d07fa1f1c29193e1012228146de8131815600e41fe855d06f2187417d81bb0046119453c8ae51166075c31d86011f760f9c90140918376008c3be83fd0f8e148c9f0837905f6487c0488f83119502463a1803d06f20bec1fe8523001a1f3c4fb863b151204c44c8818501211f1e4cf89ab09e71f3c4d3437980720ff42ae85230376008c3c3872909e60de44a788f5114a290a1bcc4f30376008c1bc8a7907fa148c3be80ab0f8e20e4525863b27c2256a3e3c4f306f20c3401c83fd0aba148c0dd80230efa1e1c05587290f8e232c45f8edf11762e445ab87cf18aa290a3e3c1bb004629e401c83fd0aba1e143be8787015600343938c5f0c76014450a8a33243d13ce0dd802306f229e43c2877d0156254c51b891918be18ec45b89c886f300e41fe855d0376008c3be8787015651841bc8fb106f213cc1fe4379815606ec011803907fa15743be878706f21c9c9db80eb1b7913ce05581bb00461e2401c855d0efa1e1ca3087d327850ff60dd80230efa02ac01c8acb025e2b243c388b106f3232c51b88d30a5a51843a18d8f1f8906ee0558465007206ec1bc82fb07fa4dec279863b1b421874692807502ba18048b783d48ea3054416144f383762fc41bc41d78c3a4deca2d82fb08ca00e487a905909e6) (ReplayFast.packedGroup 6 0x25c205dc763042a34d400b82e9045214bc69b8a1d1446027c05f93b913ca064454f40a98ec6085469a801705d208a42978d37143a288c054809f017e4ee44f28191153e468c3c180b58f1240ea054c763045214bc50e8a230a4613fc1fb89e50152172406b89e88153005c3b182151a6a08a42978a1d1446148c27f83f713ca064431683d70e82177200bc2290a5e148c3b18a1d123a02ec27b8017045214bc2918a230ec6287448e80bb1a6e0fcc03280bf09f1005e2918a230ec62874114852f123a02ec71e8d370086071c84684f909ee0f5c1f480b50152279448e82310392084c00b41c9839208ce7bd89e6842724743b19456838f1d8c05d8abb235607aa05dc7631a6e02ec18a8aba81771d8c69b8a230086287429182a7017620ac03283f30926515c23140bb860a148c5118763143a34dc15382151a6a08a4297800904de08cc4f5821313ce18640e386572096279442e835f0176255c17784130d8e2b8205dc35f04de353405d42ef93ce20ec13e82d30efe0f04529836f0822198a0e3c043155e01fc0e381c4842709bc03180430012192c6d382131ce2255c0d984f504fa0b4c5c34233860a1d8c69b8a230086148c32e82ef046600da177c2290a5e0c1451187631a6e197495989e500860bbc0c281750366287410a8d350e8200244f385c70c26338c4f389e5288e3afa182c763045214bc4c487cd25464232177c65d04e2085a153c0bf028a337a10ac2290a5e1d8c69b8a1d1446148c10a891d00860c3c01482ef235d08563b18a1d1a6e288c0f082150ec634dc50e80c10a4613ec114852f0ec634dc51181051312287406083d707ee0fcc4f2873d0c5a1f348468867054e06142ee85c906071dfc4f442ef9b6e233a119c41f098a1182114c9c506961df43df89d2842b148c76b8ecb0a120304771856f1a4a13ec0a5819b07e601920e3c043060608a403288d907d2084c0e3917908f9084e1098233042908a61f984c108c5089632186dd05de3e9a041d2370cca362a039c221056e1ffc003c9d5006a27841b280831272001c48d822511f60b9c01a89e104421e9403989d71a5a32da112cdeb00e6275c970899d1b3a26c41f1803514e227548a589c2810700d44f0822100e6275c11289d9045229e432c899d010623ec6ce89b111061e140294083844208a453c8659133a08944ec800701f2020c4e189111b623b7c4aa4083844208a453c8659133a01cc4eb803513c21d0c04186810f0a26c44ed9383274508a601a8228844b00d44f089d50c820c12041c9d5000e01cc3b1860f17f6020c4f0822512720c1653c8364844b01cc0038bfb13ba246c4eb862f133a185c4ec92bf11f63ecc70984a90ec6020c53889b116ba275200cc02300321ee44f040198ec61f0c04140078ec6006404183e500321d8c0418007136201cc4eb83170ee61dfc32f89db1572267200cc00714e20062003c007277a23ea0f3c7ed0a51001e97b899d044a2764003831119522aac4ee89c30656008c0f380731dfe275a003c07313ae08944ec92f7133a001c1828f27155627744e1832b0046079c77f400780e624e44eb92f7133a08944ec861513aa151c07c80190ae6255419f89dd068e270c61b83d71d0a0b442e0800686cb1f4c4c3422593aa2acc4c382251c0d0d1e6fe88db190d0cae4ea807313ae0ee4195831728a900664ea83470c92276400c89b125ee267403989d7067e27741b28987062e2aac4e183b90ffe0adc0114365867e381a1a3c33f13ba1dcc18b83e4867f00d468d822984522782195c763133a31d467041e78f0a014200cc01911f633d44ce832b13c201cc4eb833f0aae4be441681e6867f275403989d7003223ec67a899d07c614e43a48bb68657006447d8cf5133a1d8c04189d500e6275c3748f1113b230644e1401993aa00644f0876301061a4400c82b78efa278200cc0191272389465489dc83cf277443f89d8803302b403989d700322f744ce40198cbe2ac44c3843500e6275c0f088370032275209cc4051901045609c81a525de0174023811503cd021645e8557278a01240428b6e80bb069432a83110426085c1268ad900ba2ea46ab4229930e1f4c4ea407393aa01cc4c38229044b00d4112422980e63922112c7d313c101ce11089d507561e14039879f0efa27743e789e080e7276c112899d17ee246c03989d90c46088411481bd0ebe24e453c8c5f0efa200c6564073844a01ca146c63b14f229f45fb87ad1b5230ec33083cf0e7d08a61108785044a26745fb891b13b2188c3af81bd059e08843d289db0b9e32dc5608cad0bf20dbc35f8051081e1ecc32689c310de16c49ec422584424ecc6da8f4f0ca623ec4e18a7912721df44d88a71177d08863b189df004627543dc87c301062782039cbf70c7629e45448f83063223ec4aa893900e637944e1821f99b24822039cbf70c7629e45448f8305960c6449c895504fa23ec4d891d9072e29640c28072843b01fc03d80e28377297c4de41658d660d1a062c14906ca0a8a01dcaeb018900365b985ea8007000c006803b1416035e3bf80a98f0a40ea04bc2db1939016604084fc8077003400184a7001a000c01c8a1100b2025c0498003001a00e45088059012e02ac501854d0076264c392904122221e0c3be835d150e02a44bd8a190f462cac4158fed04e6258417a87d68157))) (q (q (ReplayFast.packedGroup 6 0x26ac4f785390be637ac4b542a7854e420217bc9ef0fb6284a153c90914260bbc49489ab13de1e1c03982a7128e29e417b8789061a2b2450284bf1aa627443c28aab07be283401c89bf12c613442c942a793de26ac484854705de24a4509863519460a2c1828a051aa627441538de508723622182c9ef0f0e01cc1828ded137d0c1617789291356284c31a8ca305ee18ec4f78aa513a24824296873f07ae0c146f98908860b27bc5098d9d06390bde0758a130c7629e483f42ef8caa0bbc9a0890905ee26fc3c389ef00e63b046f6894685df1e1c03982f7137e13444d589ef0a723154177910885ef1e1c03982f713a2135c62a89ef1356195445589090a8e442417782f78caa3792177c65503fa3122153c9ef0f0e01cc538800f137d09be7178904846300542128fc8845f1aa4947421580ca3eec0a482a283c70bdc4f541d796ca17aa0e4c33705a904560d2864915262b642f6884b08ae04520e3c79311161892097c59d0b32008c3c3807282131e246be40d78f26165c0e380d70996424c8c887d30fa21e143c3878913aa27144f4810924fe1d74097860f0cb2196c326899f009224746c789792776122c2dc802b257104be3e987932322165c849878513d2042493f875d0f0e275425f87d10ee60b2c09781c91e4e362c48e92b918ca3ecc4cf885f005507262c0831b278504be3e9875d176a2fc448e8873080104263c9919121261b743208b910f660b2c30381b3057210043b093d481af071c1d581092052008c3dc804d0f26071c0848d7d20f2008c3dc80d714f2413c09784810392365c970878f23ea23f425f91a324962c720e4c1c701ae072454488388393071c08480230f721e4c2408d7d20f2035c53c904f025e0b3c0e4878f23b238e425f41c9838e042401180d714f2413c3dc89c50f52439490b412f938a279c2d790e51f66346c54488fd133e12049d7883881af071c08480230f721e9c3c990790c82196432680d68213071c3c985970f0e1e243c2812f138a4354a31818b1392346c48c81c90f661afc0eb864d0e1e363c51b8109082a1e6c4518333061a0f020ebc785139627242e784bf14f22a243b9893712a60b2c18c8747067a23e43cd8b931e2a19ec40b89af15d221da0e4c1c7025e43542cb818b1a361e241b7839103921dcc1658a3c839304bc2cb81c721aa062c4e48d1b12320e444a9878916720dbc3c289cb0b9e1e1c32c864d1336363c08491a5135e367404b88f8831707247d2412f838e165c10a87b3031604bc1808a51151104be10a859703163e940e3878700e61664559822f10ea267c3c289e913d619fc48e87b30d7e135c3c484bf0f2620e43b08285046218ec6c788cb1c56172444385d7025e075c66282db01aa2ee421b82b303c61c12118c1c70b2e1e2425f8839050a1d8410a818b1f4a1e1c0398599156608bc43a89eb0f0a29e43b98e2b05960c6490481d703662e0a117c1c70f0e01cc2cc8597042a062c559891d1f4a1e2425f87931b2e191c9bf92b714f22a240eb893b18162e4a0c5c1c70b2e08543d987850f0e01cc2cc89e909ae1e2425f879313ce062c4528229107208bc53c87730ee224ec18c855903ae122c6128bbe845f194c4658592845348dc1808a891e4a244416082c30dea2d7a0c5c7850f0e01cc2cc89e909ae0eac207818b10722a0c18085231b3d062e20780730b32062c02693c7123908560e3878700e616643c98391107208543938039119618945fb93b318be29e448e899f0c76426490f4215838e0e4441c836f0f0a1e1c039859913d208544f38229114a08bc9708fb30cb2122c612901514f229345d9422f93d6289448e8cf50cbe29e438142298f0a27a43c3807309ae103c0c588af198a30ac68d891c842b071c3c484bf072220e4142876107260e54005836f0f0a1e1c03985990f261bb4559891d039208bc4cf8229042a0b2c16d863b03ae363c65e8886845f191c46a422980e616644f58ab310721d844cf8875042a18ec6c78e2b110e04bc77481d6842b01cc26b87730c0a0c642028cc503ad07261c983950016190458d8f8b17224e641db8ad6838f1e4c2cb87f11e5e5094876903b002e1cec3e5878713aa071c0eb883d0e9e072436e8fa512da3e2c4cf806b095a0b74464406b84ea191403586048393165c41e874f0f0e275426b8b23002e00245d681c905a60b7449d8a9b03de09d46c782130b8e002c37187b3071628b48f141c98b2e2c8c0e4876c84270e548de41c9975a18840e484ad0d4a002c13a91bc83932eb430794010c422c8413a84ac838f135c3e5873b0f26071c3a783910f123e948f18bad039224ec8d182eb067a509c1498a39095a2dfc0c2827505fa27944ba85f0839303e46ad84ad0c4236320e3c1c7050a1e248f141c785be479c90d8fa50db23a545d640d7933e4f8c4f340b5a16a444200bc763002e07ac3b18017201902a63bf9370802f005c3b182151a6a08a42978d371446287429180a9016a02ec84680d70d6e1a644f2822f13d1035e05d849b0cf615cc3a0805f017e035c60a897081af39ec3c686bc8177163441040b5842a08a429780bb23461e0c3b180b48177005c3b182151a6a08a42978a23143a148c05d80d713d213ec3a083d707ee2794316819120c9035e3bf80170ec6085469a82290a5e2874511908d05d240044f28d2d0f1a) (ReplayFast.packedGroup 6 0x15f400793e9003226fc027936713f6516c8338fe084a3003c9f48019137e04c4069822109a2013c4d589fb1436149c2c18c51140a516c83341b7801e27ec4d5862f141a006401c841681a700642d78131001e013c0db80d326a60c1c5c89078836f4dec2d740d3809e00642d7945b054d013e00c804f0b5e09440989191147641e2027c0d304a204c42ab90370032274400789fb135606dc494862f137e013c43d8405140a41e42e6864121fe37bc19f4251801e27ec00c89bf12c606dc494890926aa251c09882510b5e173483c425193de003c4fd89ab003226fc098822114e2411a0dbc00f026206dc0238a31289d087e18d8d1b142506de06989ab003226fc098855713a240dc0db887b140906de06985570032148c00789bf26ce00648688019137e00e45138a7109c9034e06981b7043e20b4494421f836e258c0078019135627ec317821f032209444ca833f1b7a190475c81b305ed0cfe01c839e85ef0b3c13e813115fe286a128c1b701a60c6474982a6843f034c57d8946836f00644df89ab036e14e44f741b7803226fc09885af01ff0884268800f13f626ac5388c2881a704c44b1890923220a9c00c89bf001e27ec1e98ac912524d544a3401980323ecc1534019801e26ac0db80190262034c15380ff068e46440fcc54f0e0e238c3b841b781a6258c00789fb01fe28142e389d1213e034c153801928fd034e4f781311436034c2918a832191034e07f8a0502620a9c00c8909001e27ec8c88f2715062a247d989290a9e183c4d5919313a240dc01e8b9b0976034a0aec15d2405034e0988a1b10a624a44e88019121203fc50290a3001e27ec28281b70a1a136c069850b1f1e1e2c84b40ff801e27ec19f892901fe18bc6cb89aa81ff0a9c32080ff05ee258a07fc2a70c82098453c8947001e27ec0c8874b00322424153864115a23ecc6f28523135600f448489d101aa09f414582db055603fc0fc829116da32e200cd3bd1b420062087c4b1058a058446640199b3a0064257800f0262286c08785890cb23e22087c9630262286c3ad92448033367435884ae801f0984007810f02620064502837120f2391c68d896312521dcc18c8bea80333a6c4b1863b02620064110800f13a2043c4f791d921ca094200cc13120f20dcc502801906e24394484800f13a2043c7238d1b14f2258c10f894686e700641b890e5001e043c09890791c8e346c6004371826242a200cc5af001e043c8ec400f821e0a9c326833f001e03ac00c82611c8e2b441cb854f14b206149b24019854e003c2ab8ad0801f0a9c32689ef0262286c00785571b66431a007c131054e19344f7890904c229e46f28947137e16bc538800f00310cfe15381311b550c6e4f781310f86286a153c13120f1043e7a782a7276643440878131206e4e0413092e117190a9e09893b3021e258c4e880a524e6242406a92b0821f04c415391910602391c0878be701490a9e32982a705ef2a2413042a78262286c4e88759054e33d493b931724890a9e4b189d10262242406a826113de0a9c2ac88c4854f2b143f387d884c34644098c131054e1e1c130896317e21dc46c585530ab2242453891ca84c31e1c0398131054e27bc3b885530abe0982098c2a70c8e197c32c8a051252284c0988d0d12c50bbe2e38f1482630a9c32386590cbe194c0988301246e097c114ce0b0f0a0e44114413182620a9a15dc17d03b50a9e4f7878700e626ac15382bb18aa274426b852d05de0bdc4f789ab05762744296878700e6135c62a82a706364424195ca890dba2c6c631946b084a337218dc2a70ee60b2c3b882f712521e2425f8785141a27bc4d582bb13a214b43c38c5512c60a1418d83190aba26544df8371115e281436e8e6286370aec31442f78f0e01cc15d89d109ae3154153865b1e4e1dcc4b1831b18890bbe320910885770a9c15d86e510de1b8c00582f704021e243d784bf05de196c32690bd1c4603bc52e8ab526a50bbe25f82a705ee080450289950f0e0bbc03942bb854e0bdc1008a05132a1e1c0398789097e0aec177cde5227e1dc43b9803914e226fc291855712120cac49482ef26ce1392195c2cb09d202b44a382fb0866258a15dc2a705ee1e243c3864d067e1ec419583a11c460aec0cbca71032d0cfe153865b0c9a0bdc3c484bf132a1ecc437833f13f624a48a483659c460bec55a8aab1cbe491a19fc2a70cb60bdc100851a86570a9c32d82f7040228143c4884124090c7607891f32405080632086dd17222c443038cb1255e0804a3543058dba2b443d9851116350bde15382f7140a19045688b1116361b748e785110f650bde1538deb0be60bdc2a78de50e0e015c54188e3068d0bde1538deb121227bc3c3807314e226fc26882f718be2d744a342f78f0e29c46f58196854f26ac17b82a713f60c142f99081063a1e14833832b110626fa195caab1bca0c5c332431d85ee0c144d589090f0e01cc62a946f13a10c165028305142626ac17b82a713f624243c28a0d00a2419c9f48b771b7a000c55989fb0c4e27bc2a3878700e6176487f8a79061a2aac62a89d109ae290c70689630bfe22ca187ce9f07850c164d582f7054e27bc48485470f0e00e45388e87137d0bde4d589ef0f0e0bdc4ca8d9d063200e453889bf0a720c145028f831d0d0c163c3807305ee26546ce89bf09a2)) (q (ReplayFast.packedGroup 6 0x1f3c13241c9832e384c0dbc201212506be70281af032e138415383410dba190418286e9093e1ecc9c8821d28d506be0428197000e381437481b70f121b743208a3b214234ba042c085035e0c1c0038b91036f1f3c1a041af810a065c3758085032e001c27081af0f261f4c6de945b17220b2c3c4846e835f0c045418faf0ac5021610282fb035e0b2c0cb8085039213842b18229000e1e4c0db4205832e02140e484e1035e158c11487730cb2424a0e4c1af032e0c1c2af825f040a0ccc0e4898107220f0c08593aa854f1f3c0034205800e1f3c0cb80070afe1d1410282958f361e1440b425f835e157c291808501ae001c270825f0f9e08148e1425f832e1e1c039870d000d08a67928228840b0c1c7018340835f081454181970f122b2c00384e10f263c9c66081ae810b065c0038e23010a2a0c14a8f270f122b2c12f4295810a08165419092810b154c7118085032e0a541538a89072219941028b4b01de080c6a69325182d0a9e8498295832e1e2471180071e4e0a542d885b30a261ec42d68ab504bd0a560cb8f270f12388c0428007052a2c8c1ce836504bd0a560428553032e3c9c3c48e23000e138410f86e316c6097c17d857d057629b40bfc17f248d097e2708793035f120c0d7421f9082002c7ac80ef03b6148400a842c810b087c6f58084843f089410f8007052a2fdc12f4295800e089410f819706d2097c544878915060f7c3e789430a560b9c492425f8f9e2642128c7d1185508963e98006843f065c00384e10f264c6c3268e470ee6388c16581b78f1206be3e9846e832f22240034181929e411c4ac41158e8a3a5a051c4470e7d020e3e7895e80b71f4c7a6404f926e3c2449640078f26013c83c804f13d6016c0038251228d001e3c384e1184a016c02789eb000e087c8a3405b809e001c270879300b6197c3238fd1022a028c4ab8dbd05f62b9445980830485028e08a84e1000e016c32385af00e61344027865f01462b24186825f1f72148c5a080d723150456003805b0c8e27944f385c7009e197c48e860f13d61a2c647893a80b7013c4f589e50d16001c270805b0b5e279c61285c70c22028c53c893b191e247467a92fb11fa2efc5a040a3809e424a02dc04f000e016c2a98b410abe028c0db8956814723f406b8f0880b7013c3c99079009e27ac02d87d113120c043bd405b89c2016c61280a301ae271402789eb000e255c3c28115187e38ac9cf9396822b001c70f8cf52481028e709800680b70454027c0071926138402785af00e6035c4e280070cb24afc3b988fd25b60beca18893a809f001c32c804f0a461dc2027c4e1009e3094003805b014627c45688e051636112c1128ca92499028e862805b809e01cc003865925c229e45268a56809f138426780d7138a001c3c9878723224b8480a865925c223f45218a8912ad001e02780071bd6065c011818109c2016c4cf8d33138a035c05187590c823d046df41978f0a016a0c0c05b13d61edc23a41158f26459a02dc04f000e0c6402d8e03000e013c02d82512055028e15389e680b7016c4f489e50b9206042708a351a66267c3a280a30fca31ac48e40a389c21d1461290ac80b7001c6f5804e800f1e4c02d800722ce01ca003c05b13d6001c49d804f0e8a138426887b713e22b2453c87890ac612fc3c289e9267a18ec05189e70b26255a02dc04f000e24ec18684e118be2e442d78073184a1344638400791fa013c08a8197000e1e3c25f833d1e16255c723805a832f23f405684e10b7a295a08ac28b032e40aa02dc04711fa267c0d7805a809f1e4c4c4804f1276045447e919105c609865c982d4822b451c4f584e125760a54163811504c10b1e270804f1276451c4f592bb052a26241a1899f054e279c3208d8b0dd224ec48e895704fa1c4a14ac2010aae4be45b782c6822b451c4f58793022a46441008768822b451c4f584e1257608042b18056809f26244cf84e1052a0bdc07581150c7627ac48e8b05009e23f496c806685ef0a5480d89eb25764c6c65482c78f12160214ac4e1052a16bc4f38073184a267c15384d109c22fa463842a7938a035c43d429589c20a5480d89eb1722080456883130ac50a564c487bb0045098606b908e84a34c5c4cf831909c21e1c6f58f831a6612a44e2822181ae2f4c4f3421f8ca63d3c53c924c81471e4c37d80a318922472051c6fb014618ec0dbca892125028e4cf863509c220ec37d89e70b5e27543e8898920521e1402880a2832f13842de878713aa13442708c250072293a051cbf7123a3d3c4cf8deb11fa13842de857909a200e405184e912ae293456583df17e104c661489f681ff23bc4a78e0112b5013e5f88ace803327cc49093ad1401003e1308131054e006407f85cd128e013c4df8039001e27ec97089091c2602b44e889ef206e087c49490ff05ce3c244b18301052a09fc98e897c81ff04c402782a70cb2286c07f894714f2432207fc019137e16bc0988a710442134402782a7143610bc97090c881a706f457982c680d328fc40d404f809e065c1538e2301fe034c00c89bf135604c450d89d100d21d64293887b1b7e28142028c32832f034c00c800f032d03fe4d58019137e06dc4e885270262034c07f41b7836e24a4069800f0032065c098935f20f106de02789ab001e27ec0f0862f036e061487f825113a2) (ReplayFast.packedGroup 6 0x410c07b80bf120e025c49384410ca23cc433d81e681ef00e40dd40bf8aa21424589910b06d6129435b8ea680cf1e14505877d201a1ebc55d839112c20e541c991dd0e66173c7338a03046218e472a941706ae2c4420284a5135201ac4e78ad70e32012451481d9198a0eec1db86b700ce03dc48380bf023108163c2877d201a285c3d887af15760e2c4bd8391055a25841ca839323ba0dbc1028a03101626a4035892703ae27e49e991a5137a08945ea890705b63ba44e784291fc6183407881d8844b249c4a287ef1a59075e3be900d0f5e2aec8ee880b00d61e1c50b8d7b07160e444bd8393046218e472a941701361adc5888a290cf6075c56b81e7018644da102c7850efa40343d78abb071625ec1c882ad12c20e541b78247040a4f4c124890710aa0892124c77d142e08143c293d30f2a2aec1b7839523ba0e2c4bd839112c20ab480682470ebe1e1c3d789df13da297c4de900113524aa44e785511626101425292ad132d081655d839112c21d7c3c3877d142e35ec806838b12f60ab41ca836f0409091e3af87870efa285c6bd867b040b079c123820517aa40ba123c78713be35ec0f384d1137a2f54102c907040a089604b8926840b0c242368aa283cf316c8ef41d78f0e277c4e784d715760e44805838b03ad07963c389df139e135c55d839120160ecc1c582ad23ba1b8c0f287eb0d5a45fa0f2cabb0e72410414e844f03c9075e01c8c7683930bcc6fb41af875600d4978418784fa091a0c0c3151a3104562a68e3c821b001c4c190191f6602b63c980ad232102be4c28981131a4aa44c440ad800e260c056854f130a26044c689890f0e4aa403940ada03202b448992bb00ae262c0c88785021902b625e9018814f3b7c4f940a3a48e465a047c941015a240a042c5c90831004e00991ba80b7302c3e2890c803b0d0448289f726aa2492003c793003a016c04780070aa6483a003c05b010a0a9c4af80a314021d7c047801d032e001c19a8925252a06f43c28051195a2822003c2a700b6001c0cb8787022a01ca00dc1e70035023e02d8085032e001c06b87cf0f0e01cc26889cd12be0d0448285251485016e00e808f1926035c32c8a79257e016a047c01d09c2023c05380570c9a0b92053c08f010a028c8098197003a32a43c38073014e31f440b83e105aa13443a28a2c814f1e140cb408f832e1e1400e81970f1212fc65480a3010a1e1c03984d10e8a023c63e881707c20a1464c89f3124246944d1408f803a028c0038c5f24ca193400e8c5f032e2fa46348789097e32a4042878700e61344003857f0e8a06bc047818517a1023e5ef83fb23d6188c0de81f5007a013e44b88f2803b028c04281970f0e01cc26880070afe1d140278181003a24b449f808f00ae193464987730a46155c49982cb11da13941eb8c3517ee24340de803d0c46329c2f6408f803a001c3e78942803b06040cb808f17ee02140278deb0f8a3d3c00384e126961e14102878700e613442bf8745044a1e2400e84bf067a2e4c5d08b95160e2bbc47780af014e4f1c2728409090a061a047c20503920604027909300ae19342ab81af04fa065c3c3807309a2001c2bf874509c21ce46f6847f011e173c0c281d7120508160518205000d0726051800703920816932804f0146065c3c3807309a237ac13c41c98302013c04281970ebe06bc6f58bf70f8a098447741af810a4ed40034181835e06040cb878700e61344003857f0f9e0d047b04181835e013c0518085032e081411281c9192606046f587851a36205c92b875f07c106060cb804f0f12028c0d780070afe1e1c0398205010a08940e48c9309a213840c085ab0ebe4d7c12442258f123232102c78518f907260cb878700e613443a28738835f013c0cb878700e61344003857f127a1f3c4a18c93202e24ca027c0070f9e06bc02781970f0e01cc003857f068208940e489c7130a4b84823899a839308940278341035e021405180d7032e1e1c039800703920814954857f208e27ca102c20513464b844c642058f0e01cc268820525c2262c563894c840b1e1c03984d113422b1c4a741c9927e4afc62c41af809e001c0d782a70682193494292b4835f013c00381af0f9e028c1a0864d250a49fa0d7c007009e065c3c380732552001c1538341257e193494291ea809f021406b81af009e06bc0cb878700e637b400341b78d42271a0d7c0a31202021480981970e8a06bc2e78785120506be3c3807309a223bc5ed88ec8147081405181c9035e13840db80d7010a065c3c380730f0a0a9c8bd8b910f120b2c25f8b950ede13443a28b93125a24dc12fce3718f508160db81af09c2081453c8ac90c8e158a051c63b014629e40759092814718ec0e481b701ae06bc0428197000e13841028a7d23b21f3c8bd86dd1aca028c72a4205835e06dc06b805b810a016c00341c9835e06dc06b8085000e2acc02d41b78392065c7098ab3036d07260e4863b04bd07260cb8085035e0724132878909c2081453c830d058e1bb437785fd10de002c1ca85211ef2054477383c6858f0c345648e13058e0b8c43785b3072618342368f2285c70c343d98521072a0c72163c429084e198435287b284cb1b74182839507261ec458d8d7901e23f8a102c007010a1e4c102425f832e07243c484e1035e001c0428a790f263e0c44f86dd040b))))) (q (q (q (ReplayFast.packedGroup 6 0x1ec3c78d3f0f0613ec3c682f711ba03c62ca885d0636088c2f7829f0661026600682f701324ecc08483350b1204a4078807d02be10b47db41298a9e344a084c0992766153c00682f702123cdc75b88e701e1042604c8109033a45c43c793b30f12153c00682f70116077403f807b085a16ec28c4109821200343c493b30a9e01941fc83531e6d042604c800d05ee1e249d9854f1a7e3adc473835301e102662a78099224613e4084858d001e1e2485b8de48213026489181090a9e1e0ca3941098132448c2a784fb001a04f46f240998a9e003452e851d09624ecc216400d85ee0b8c1a88305021219ec0a5823900b218ec6e385eb07f20fc4449800d0a9e0adc198809927ba04ec54c84f88133052c1a88305021219ec11c82e30c7617ac44982f700b2371c1f8800d056e0cc43c1878f0252026215bd0e7074a4df204cc54f013251ca006c00d241215b40ec423982121e3411c414b8f1a04240a58239902e0ada0a5c1090cf60c141a882e300b218ec6e385eb07f20fc41de823903520d241aa800d0296321a084c78f02120c1e3c18789060d04261a882e3060a0bdc1b58073006a003c08482e30f1218ec02c82f7010643946f280230f720d0e47e8357133d042617182f701060d0c01a8641001e1e24011875b0d861ee48728ad10f1e379408488fd138a148c039836d81aa30b21b5ca4917c10da63c4878320f10d0e1a882e31b2e2cbc3c683050f06003c1a187cf1c550d0e4a18a0913ee38a449243058f06003c1a18789061a0c121b2c8eb19e624621abc0d7187a27121a8cab306871e0c3c49190867f47d40074323801e0c860039270863b1ee4007431b89362002183d02b001d02464658a3711760244469414b82960db217bc789056e0bdc18083071c0640aa183c2f705c60aac815878d026d0c165c8902a85ef431401142e5880a33fa171c7890f060b5600782c7800e47d2160c783001e001c3bc92708573001c15bc783001d0a9e25f897a84f3008c50c426188d6119c368412190560482124c271047d091e16282f11de108c617c886716024b7a112c54d1cf5079e20e800a8273033409c407393aa01cc4ef87bf10120adc4f141d3990a21ba0ccc2f50581065658782ae824304840f3416d87ae30ba0a2c27506120f0207ac2f5071a0efc2368151232d037e37f80e70fba2b7c0e18c6d0a4102e600b876c812f001c00740598c7a2ba402c869d1d86156481d878500b3016431e8ae907ee341406f8f5f116a065407a80610d7602e43c0809727cd03d631e8ec307ee341406f855901ba403206fc63d15d20164761855907ee1a9c2f680df089603d436e903a81eb39540fd872081bf016431e83f70bda2ba4a0b81d30e1233aa04bc4ab08f5016631e8ec30ab20fdc2f68ae900b21a9c04b817d0461025e06f80590c7a31bc76185590ab60fdc6e88ae90d6e030c27e8df905460c8404b813f0fd21a543538d05028a31e404e879101ea0e241a840df8c7a2ba402c86b707ee08940b680df0dba4fb46e894171016002c061841b19a505b631e8ae900b21a5435b86a707ee341411280df1ba2030c3f484fd0f2204fc0a2835105720e643708e54828b4e2411140df8c7a2ba402c86b71d86156c2ac83f70bda067c0ea8b4d064639547ca800b071a05b4385881d10d20f1202cc0590efa18f47618559164d016631e8ec30ab6011406f855907ee34142f68ae900b2067c12381990cea030c27e8df9028a04fc151809d0c0e0af476a8fc3078a0c8206fc3f70c7a2ba406f93e709461252123c63d07ee17b40cf8d0515d23d7c35d84fd1fee4f9c03a40598c7a3b0c2ad83f71a0a17b4574869f1ba2091c7af86bb00b1091e31e8ae90cea181a118c3af2075089631e86d307ee341431e85ed15d2073c0ea869f1d86156c0228205018601d42448064840b21a415141f986123d520f3c4f709f20fcc05c806483af09d41e08aa31e62054c37040ff8e761db207bc08312c21df43a7408381fe258c04181d712ca255c07b87cf12be1e142d241e583f20d1a041c08312ca075e07f88f112c5020e07b80832766253a041c0ff12ae1e1c4aa80f70106256c50f864d1bca28ba07fc77d01fd06ee01a845e81ff255c01a947112bd03de0dd8951000e1df44b1408392ae03fc4af803512c6001c3dc80f712a225942d286dd010503fe80789630efa51c44ab40f792ae1ee43c28964810700d44b1800712a2255c320808301d62b446cb8da91caa153c39f8c670cc210043dc818b12c9020e0418ab30801020e4ab80f712c6100468d808281ef075c80e80f70f0220a207bc1d7203a20e420081d7203a254c07b83170db603fa0ebc951000e075c4a68963006a257c3ed895683af25440038963006a256c18b8bf70ee6256432f81d7129e220c3c2933083af197c4a7865b12be19544ac895b12ca06ec1dc901d12a503de07b8d9d080104662078a6681ef00e44a8800712c603dc08c89590eea148c2af8557129e0f8c3c08677176d06ee4b28951000e258c01a895f0f86255a08cc0f71136253c4a887751f06155c4ad883910f6254a07bc319080102fe32d88aa812f1b7472a8ed503b208747d240678f0e1df43c28a171af6019c1028333012e41049fa409780ce1df4806820503ca2aec1d88787142e35ec3d7838b07220ab44b0897b23ba0dbc4ef81d71406) (q (ReplayFast.packedGroup 6 0x368441840eb817e03ac298819681d71404075812f26f60beca2d861d17ce349404f8777017e06740b587db021a249459a89a6833b02fc3b189912032061e3e18220825f02fc097808300e6135c0ce818725fd0676041807309ae02fc0978a430df903ae03984d7017e04bc075819d0106290c3bb4221801e07963be8278833b18ec5f8419791e6061c3bb40bf817e057638b86c2817f067401a800f000e26cc05f86c31f660804056412d8c820caa05fc9c5006a003c00389b3001a12fc4c4833702ba02fc0ce891d05da03e49e182fb234624ec3128f6b052629a44f2809f030a19347458db9032e17b490484d507e20af40ea812d06561e420cbc00f000e26cc05f8989033a2474176800d097e057407c89c527860bec49d8a69030a3dac4f28e8b032e46420aec15d0d8506be69286b91de105760ae89b302ff001c04c407180e205fc123415d835e2aac3b98775138a148c2ac899f0e2e00d43208221001d03ce53680f302b906be36187750f0e01cc26b84d1138a153c4d9419d8d861df40d7819d001e001c55589b2835f067405f80f9001a0c440d7800f203a31920d7c19d000e26cc2a784bd212506764e2819d13ce02fc0d786c30f0e01cc26b8099138a001c06b89b31f6a38044cf41af801a12fc4c480bf01060b5c14286311c3506764e280bf01f200349bd93c2817f1b0c3be88fd1312003c05f819d13ce001c4d9855d0b6902fe47e800f000e26cc4c480bf04a1067647e800f0be6001c4d9800d1b4216020cbc119138a279c4cf88fd032e035c04c41978a6a103c3ae878719fe01ca08cc1190fb606bc50041198232061c96941198f0e01cc2cc875d0fb604644d38187806a05363e9800e815f1e1c0578072815b02b43268035001e379419040ad806a003c0039271006a003c280800d0d8649fc555808b01060bec61a93bb015904ee1658f450105043661582ed1249022e045813b029a153c0c38775062e1df448e810d1249061e3be8186820f153c27c8dfd020e0d1a0c3cdbd029b153c155803500ae1dc400781970cb6244c3e9891c8277022c4e28919027600d468d92b5001d04ee4e689c502531df4086c7cf001d022e3c2808b01331df4007408b83c20aac006808b138a026447e8d9d0b01026600684bf112e03e42a7885f13d20aac4c4812900a2015c0f2408b837a1d7c045810d01f20b6c3e980990c4604ea086c54f03c20aac0a6818724de065c08688f30b1224c20c3c14d00ae30ac5128d611b3a263a0a6c00d199d02662a781bd0ebe003425f80f905b61f4c050813b007a02644c78ac90b7e250209dc54f001a12fc14289811592101c79b4099813206f409486c10d9601b44028e90825306f43af8cac8133003425f828506f63272045c78700e606f40f0800d097e1d7c15589cb133621dc04589370b1223e416d87d3007a26143e789cd18be205c1e880a11fe20262050c28501a20aca04cc06d100a06f4748408b8b9e06f40f0875f001a12fc14282ab059e2c3464e8cab22524ab40958a25029a3674206806d11f2201401e8e90801b1d8c17b80830f1a0034045813b0f06003c0038307014226bc4e489191f6606f443b8a4501310286094830701161e0c00780d7000e04ec17b8083001a028449089171f66367448a8d7311d502860ce8129060e022c3c1800f01ae001c111800d05ee404c04182cf053e210c4db8fb31b3a268c480852d007a035415b8787004603f45698e790142102c167827d161a0e140c381b50f910ade6798072853f088c17b8083059e0c1c3c1800f000e04a413e800d0116404c3c681bd053e26e4457899925c2462214fc129060e088c3c1800f0e8e04ec17b808304fa003404590130f1a3ecc6ce829f120623d42e7862308ee1e1c4098022853f0bdc04181bd19e2088a0cec3070f06003c003813b05ee020c045800d0f1a27144f389e9136624742e78fb32132267a09dc223033a00343c1800f021a346c09d4239930a132c4c688f328de2602111c19d001a0bdc045808306d200d40078007044626144c689310d86260c65487871f6616246d889811dbe23ca111c08b06d200d4007800d0f1a088c3c48a790046183c32c87b9138a279c55f881084470da401a800f000e003417b808b0106413c49f89350f0e36747d987b50cf10776088846c833b0eac094c7890d8503c643e89c881170da401a800f000e03c4045800d033a26dc48b89b50c2e04a20cecde50c1e04a61b48035001e1e24011800701e200343c682f7010604a41b48035001e1e2401187bb0f1a03c400682f701064cbc1b48c930116003417b81979bd607920c9c00f02f3001c8fc414b85de27da09dc78920f103c6160901d001e03c468d8789257503c6160854f192e0b0404bd01d2126003a045c08b01e204ec3bc8179012d04ee045800d0f1a0bdc0a580350f12324c09d414b8572022c006878d05ee4c3c0414129937226dc6e4891681e303c47a7808b001a1e3417b8129006a1e2409dc00f0046065c9ab41298f0604260078007205903c60458179064502663c482788117153c04c801507e238ec69f80f11152022c6e8864d02521e0c084412980c60c6c0c9410999f61652078c54f01320fc427d82f70f121e3c0788f2b18da16ea078c09907e2153c69f84fb180a1e3c3c18e3b002a1e3403d83a5021229740ad80f08213) (ReplayFast.packedGroup 6 0x1dfc6ce84d7001e23f406b8e0080b70064003800f006a016c4f589e70c3602944e2875d081e2fe418140a58032001c007803500b627ac4f3861b001a24ec02784e1007201cc2688435097e37ac2de88fd149a05fc011875708a227945fb877f123a031c01e82e7060203f4581911e80b7001c007877d00461f0c003800f006a07c200ec0070f861ad200cc019003a266400380d5001d015608882a2803b007402a8083246e013c18087731506191c2a9822880ab0294027801d0032015432f86470cb203ac02d877d15923ee40078523000e035c069405b8032007405280550cbe02b4155805b0abe2bca075c5530eea006400e80a500aa013c2a98ac90cbe0b2c056c77d001a02b40074055a4f22aa402a40ad800e49aa02ac7a51c4e0152052c04f003a006498b86531e9e013c3d28e271512020c02ac099202a001c06b80ac803b006400e805500ba029202acbf7009d007600c80eb1e4a013c544801d01da33342d78023009e196402a87f91afa03c4079835f06c23f0c084836f0e69044e00684bf04fe2c7c8d14109809e0c041618c53182d03ce027830101e61dfc3d18237199205cc1c7875081e71f5c7e18063103d03c680a85af00e6013c18082c5019a23a4523945881db013c1808fae81d7006400e80eb01da003c00c82c681db191c04180230032013c01a87810ff207043b884a91afa09dc3e1918b168503ae00e804f00ba1fe42d78d7d0046003425f808306fe33443d586c52531034e2d79292815b342c4d7401d803a017601a82d4803b013c02e8e130046418c0418553192e2b24687801d0f8624ec48e89e50322034c4f3401d803a250a02ec5531506013a02ac00f000e2bda00cc04f00ba03ac2ac80ed01e22b2470980230032003c3dc80ac8033013c7d98e130046156400684bf0f021dfc80e8113150601cc056808320c6166c00c8fed00a903c66cb80ed0ab23ecc8da804f0efe2a0c64b85d081db15640278fb3001a12fc564877525f64ecc16580ed126e273448c89c71a5a003c79d877f139503b62ac804f0ee2183c6cb93b325f62b2454180831f661e14028801901da052c49240ed8ab2013c7d98ac925f64ecc6cb8785003203b41a7891f124619f40b68559009e4bec56493b3123e2a0c0418fb31b3a365c3c280190ebe01443b8860f1a7e13ec4b78d0081db15640278a8301063ecc56492fb2766365c3c2801918fa01443b8860f1e2903ae02e804f1336153c0758a83010603b4568808b134503b6075899f0252269a075c023133e1ee4007803526ed017602e899f1b2e15640278fb30eea0c0418b830d276602b43c3807309ae27ac4f3891d13ca058c49d82e103221dfc379800e815b013c7d985590eea0c04041831713d6279c48e8fd1144a0c0a02ec05d015a013c2ac8a82815b02b406ac0350efa4de401140bf9b3a013a056c04f1b3a02fc280800f009e01740568a891222222205fc04f1a3602b6279800e80bb013c6ce8083009e003425f8763017e011402e8fb30ab202b43c0877f03762b243ba82cb01aa0dfc0f240d580e6020c00684bf050a14047268e1523aa33cc4758f3b11fd02b67d980830a02003c056878700e602be3e7826e815b003c00684bf004612dc06a84d91b5d017604180bf0ec2245402e88f501aa0b6c056800d015e12fa05fc04f1a360c5c36d805d11ea03546108cfb00e502be3c388c2815b307c039409581162722027c04f0d85017629680ec809f1df46de819d00ba1b0c3208fb31bca013c793812c809f00d4007805d0c821b0c6f28a491f661e1405f878700e615dc027800d074e020c1b581c703fa025202ec6c3033a3ecc056854f00b902b60ce8fb30ee2196c056805c812b205c3cd405d817e0464057404f809e0c4c04a80351e96003c02e8320812b013c075809519ea0c4c44d8fb8812f34cc25489af1b022f4a04ac05d0212013c1a080bf00e31d8c3e181e480bb013c2dc93bd0091013e027809501e2025c09780f100ba03ac03880f3131a26044c1898f1316264433e888281e703c467d80bf00e603cc2ba902c81e701c4078805d19f602fc9a58073205a134474787db026103c6654804e80bb013c1888071008e1954948805c812b013c03880eb017e1b0c654878700e636f47478777047205943ed89cd03c651ba048c78700e5013e03880eb017e057405686c30f0e024407880eb00e20254007815d015a024404186c30f0e01cc190804f011502460978095001e0574361931b102e03ac03880bf0f0e01cc2bb80ad01220c8417d81af01e605f46068ba881db14c447a407199f201c401a8fb3064501c602280711b7a06ec3be80ec80e301c4075898d017e0534075816480e303ac0b580730306138410082fb1e4a01c2100c12f02d601cc0c184e1007213440758c7d001a12fc04182851931060e0c1920b0401060e2b5818306224efc2768be311ee148c2548d811a21060e05f81831226245c7d987db1249060e04181bd0ebe003425f812f01d6088475188d11f66060c0288f8e84432f7c00684bf193e020a100c0bf064600d47298982833b00d4191404f810602fc00684bf14420d94679804e832f4aa404540eb812a03ac05f800f256a36f40cb82010d85065e709800f01d64ad405f40eb817e03ac04a800f000e49a2075c0eb02d71e1c361412f8f0a1b0a075c0eb021b))) (q (ReplayFast.packedGroup 6 0x3c027802b0f2e1f7a020c041009a06f400e87870056013c003800d0d02008c25f837f061a2e44666868e809b010400e8787000e006421a8023009e00ac1868b910f2e32a4340800d097e240449091611391010600e8035001e013c0158c5f000e1e2c09b401d809e00ac1868b91003a008c01a800f1ede013c003802b0d0200740118035001e3ea400e802300e6013c0158ac90a46347400c401d80e6013c015830d1722001c00c84350f2e32a453c8c5f0d022444041804109ae007405388fe8083013c0038019086a00ac3cb868114f232a44888083061a2e4404a401d806a003c0278007003210d401587970d0229e46548911061a2e44564852301ae44bc01a800f0e86013c0038019086a00ac3cb868114f232a44888083061a2e4400684bf0dce022a003c04f00560c3400c8435009a007401a8b91001e2fa42d7800701ae12a4893401d809a013c015830d00320d040c9878114f22b241ae8deb0952183c29180570046010402a8649003a10642e39220803b015c020802300a6007202ac04f0056064c1ae8ac9009a0c3402a824e80af1df40c94053809a064c027802b061a045a026c04f00560c340268007001e00d4221805317ee0ce2029c04d000e003c3be804d0046014c00ec01d13c9014e015804f009a001c0078a7900461e0403984d1003210d4307835d0b7a0c3420c85c906061f0c01a877f141101360208035001e47d4027802b061a01045c885af00e623dc00c8ca9122e00f401a800f136e29e43078c5f0e021bec1d5800d097e1e144dc805307a2013404182c90ebe0b6c78a86cd03ea07dc8e4822b06fa18ca026c04f005632a462f830d15ca090c459404193661d8c4dd8d0f025209e2015c019086a010402e804f014a37ac3c0807300562acc02b8023009a00e400684bf0226343c26880a90efe18ec7c18a890596020c1cb837f0eb629649d3817702fa1bdc12080ad0b36169c2d48ba5107629342a08bf505620f6406785e0815b00ac00c84350082013402b8023009e017455980a51bd6044c68780a90c762a24041875b0a0d02a694d87c3215e2792052c02b009e0174559878100ae008c0268041003210d48ec80a51c9a1f0c05440a58056013c02e8ab3009a006421a804123b22a0c2b18341015a02a202ec057009a41e202bc099009a01040bc404d805619040208019086a013c5c88ad115120c642b1826500ba0106015804f001a12fc02b8d9d00821e1c3c08023001e1ee4026864117222a244e2813b11f9013667d8041809a010484a8f9b006a1dfc052843e808301cc015804f1566367402b804d001a12fc02080350c822e44544800f0596020c05f8785102e02bc49b87b504bd02be0418073003202bc00684bf067a020c0398019086a0d945c781b6817f013c01586411512020c01a800f1b3a015c00c80230f7202be1ab88fc80830134015804f156601cc02b800d097e02bc05289cd1856250c49289f71412135c173827f22b2003c3be80411b25029605680a4815f1dfc62140ad8ec61f3c0c340a5809e00ac559804d26e1025e18783c680b71f5c3d14057809e153c02b800f1506020c015877d00461d6c00684bf06fe0134568901d0efe01443c08073232a4dd202bc04d009e00ac2a78ad1001a12fc02b878515661dd416587f71cfe45643e78ddf25c5015e015854f15a240aa026c04f005618ec00c84351bca2a24041804d19a21d843be828d001e062c86a404d803210d4015804f0c7643946f28f8305962a24041800d17ee48240d9804d00e612fc3b187e1056a09e41b7877d051a003c7d280af06850136027802b0c762a245fb8019086a379490481b301063e0c165800d097e1e1c0118cd10fc100ae00c804f00561e1c3c085af0046003c0268d1b1b3a015c02d8e4701061ee44f38c071389016e027802b0b5e013468d87810f0e36740078023001a12fc82787b9090223f485289e480af16bc0278d9d003210d42a7870715563794541813d11c6041a026ccfb0057015c015804d009e148c00c84351b0e4d2a02bc05b0056013449a8039001a12fc02b8097001e29c419e829500b6013419f4097806a01c44dd405780b600ac0268057136e025c00780350efa016c02689bb0d2200aa04bc9350032013c1d5800d097e47d43c28deb17ee2bbc47b89170f9e188c01e82e7137612ec723808305921d7c09580a103ee07d40c6863280af26dc00c8435012d01363b180a504f21df40278763014a09e46ce804d005601cc0078057015a020c05f89c919e6240205fc04d00561d8c0528279009e36740078057015a020c0398019086a065a02bc02b0f9e01cc02b921e815b013c5448f2712210296039802b0b36013400c8435014a00d43e189cd09ae2262052c31d0055015e5c08018809b013c2a78a83005601340119063010601cc2cd86a3063901362a78501003210d40278d9d1506379479b8083068e238c045877d00ae487c007402b80b6006421a804f0ec600ac28089b313ce153c026827901162a0c041404d8a9e013c05f8a83001a12fc041837f13ce1d5c2a791a31276006421a88fd1e6e0b447328eb6805701cc052805b0032013c4d989e7138a27a46ce875d081e23f40568bf90eba006402783ab009a00ac48e40ad93ce006421a804f0756217c30d804d1239029602d80730032013c4d989e7138a) (q (ReplayFast.packedGroup 6 0xa5a114c5c9045901ee2ea814b04e201740b28783054e0ab406380a705de09e42e4867b00a604a4003807b06ba1fac02b827701321eac1b78383045a172405684d709ba137c0418229011618541418f8f0366142c5a580b080f709e4003812900a61e0c15380c70baa029c3d1858d1056162c13982fb00fa01ec93e8b290df23a9c26484530cba116427d827701320a64128808120450bee3d1882b04e6163402980c705f60c140b98bc2860b0bfc5d783c085f71e0c15380c705f50c061c68fe885f709dc04c42f78ab62b0a177c5d50efa052a173c1790e7107865ae805483a714f45b182f503a503a6375877d0f0a0b8c1738eed05de03a40f0801d05db1bb4176941681d30b8c3c2877d05ce0bbc77680e903c3205c09681e1002202e2074c2e30cf60b9c77680e90efa0072074c6dd0456505c31c8c6303aa17a4986800b079e426c074844515ca4022177c67b012a052c12b86dd0456505c31c8c6303aa17a498683cf05da10ac0058e4f00ca02dc66942ed89623e92173c39102c909c605380970cfa014212bc0a70cfe025a124c00916e9089e2e786cb1519068e328827127ba1c6c11381a30491089e12b8226833b24ec02b853b0a8a0672171c93b00ae1f2c3be894685c31df408442d98dc62d8a16bc10701322b0415342d580ba00e404180af0aea32fa087c0e71456043c6eb425983aa1b4a01fc08d04b22b7a00ac015007d000630b800083af19140eb421b8c86086a017c63d005d0b3e2b58594859315ac3c842c78ad616ea160c56b0b210af62b5858e857315ac23d40738b0a01ca15bc58700e50ad62398072855b1e0403942ab8f1e01ca14fc015084e01ba06fc61705dd00fe17c80de8003000401f41d78612075a10dc06304350a7603f8cb08063190c018429985fe16da002c551000903862a880e0852b1d943b342938ca23cfa0e4c63703910a362e1827885071d5c2d0427ba42612e213bc75f1fd900de3258036804300841ee426f83060072132c64b1975097e3ad87e084a30bd48cb424f8e9a0a0a121c6df101508e632b92b2846f46e404a422b8dba3952114c58b1d79088e8468094844350040574211a7e60142104d409054d080e3a780988403478c15341fd975a014a0f8c34b010507ae2f182a683cb427405341e388aa09e20f0cf970129071e6b68278838335bc05841bb953602c20dbc6e1053106be2b88072833b24d48008932832f40041fb855b1a7e1ada011d1bb0045001e0038e4480cf001c0334193800e209a0c6c00705b1062e00387ee816b001c05a4187800e208a0c1c00703d505fe00387f082f3001c156416d800e0e8a025c007009505ae0038e6682cb001c55d4163800e4f5a0aec0070931054600391c6829b001ca05414b800e4f4a09ec00723b504ee00391dc826f001c8214131800e44f2097c00720d504b600390408253001c8444119800e420a08bc0072075044e0038b268223001c889410d800e422a084c0070539041e003900a81f3001c82840f3800e3942078c007206503b6003866881d7001c79740d5800e352a069c0071a6d031e0038b2a817f001c2b040b1800e249a057c00713d902b6003884e8153001c2b240a7800e282a052c007063d02660038960812f001c5084095800e285a045c0071351020e00389ce80e3001c50e405d800e26f202bc00712890156003890680a7001c5014051800e27e2027c0070ccd01361088315008d010627c84fd0a9a09ea01ac009188100ae0038a1700121e1c039859710de005c61689d0804702c404e401d800e403200cc00721d9003e372800a801b156c76140078ec6001c006878504f10036003877f003a46a2003c023009e014401a8023005650740418051001a010400c801d009a01cc25f8007001e1f3c4e68a0913ee2d5c67b40078056001c011810d003a013c186834480a300ac0118051009d00660158023009e0064028c63b14f10066027802b000e01044e28023021a23f400c8083006b2acc0284019809a01cc00c8535006a306a028c04d0056001c0068023021a010400e804f061a1874029820b0f2201d4572839127f639f40a88096809b007467d40238046279c00e8a01009a01c4007404d8046007490f4041809e00ac3408006806b001c027802b061a2aac06b809901ae01046be40238046007400c8435006a07842f980510cca0154007804f0056001c1868aab21a9008e00e8019086a00d40f085f300a2199402a800f0046140429a80d7009a167c7808072809b006400e8435006a07842f980510cca015400787b70a02035c20780230a6a188c0264055800e00ac027835d06c610ea028c04f14f200aa026cb8b07361e2c0284035806a008e0268023003a30ac02780071b3a1f0c47e404d8032013c01580070f0e01cc6ce8ac911fa4aa47214035806a01540268055003a135c822807280ab0074027802b000e0c343c380730efa135c55590d2806b03e42f9804f0056001c1868019086a00d402a8a7901162aac041891911660e4410194410211015601a804d80460074027802b000e0c3455592ea806b013401a802280a7013c015820914f10136280877d001e035c7008018806b006429a803480831e0400740358f4a007400c90790f02160c039401d805600d4654801d0f0e008c02680410901013600e8787000e006421a8023006a) (ReplayFast.packedGroup 6 0x4aa4041412382ca009c028867b035a01b413c806702ca009c028877d014e03a402985cf0122005433d80b102461e2480081e901f2077a0f4c4a1038621bc2d987ad21fa09b40e984c900c2401c18041238efa02543cc8053013204dc09141df98fe020a091c77d012a0244056867b0f120a9c800808b0c46089c31181bd0d0e1a242e785f70cde0cb419481230a3e182a0e1cb2305b2087a0d6d0010ca209d43fa85e880473c5c1f885511e2e3b5c24b82cf219604fc0cf8022827b017401c813c81d3009c028806d04f219ec07481ad0c7237c411586dd0bd2505c0ef84a50385077e435871d03f61a7a074c02700a201b413c867b051603a40d6942b0c7237c411586dd0bd2067c76a81d9282e0bb49c6871d038711146e741ad80da09e40d2c2570efa02520d1c63918ce17a2052c7c3012d020602e80af02ba14e403881f3011501b60138051014a020402e80390f4a02bc33d811302f618e42ba85e907ae01b465f808280db02bc2ba84d100da13920c3cb9300a9013613a804d1a8105ee1568116814b029c00a80810072017402987a50252322415680f0810303c43c1802702ca020402980510f4a00ec0894081855a02940b2802700a21e9433d80b3022635643d187eb06c20fe427e85e90102194446040b38f4a044c3d190010fd6022c1fc84f71ba6148c68e8082814b0a9c0b2802700a2029c3d280af015a19ec1b1882b056e015c1af859b016601540bd80530252001c08981a304e602c43eb9001014a022c0b3c0d50c4600f42e784bb0bea2e8c3d584090366059c1b78f6c816702cc029817b807609ba0bbc12f02320bfc5f78dd90386095209ac63f100d02ce415835f056e1b243ab80af0b361e943d5827702260dbc04c82731c2d005600a816480e71e2415340158e62009c02880af0cf601cc0bb8131054e05e413f8057002a025412b8af9026a00bc0598083183e03345728116816714f408b402f85fe0174057853900e2022c56f808d0c9e00bc9488f74802b05e4153827f00ae0bfc02e80af06ba4a94044823121f2027c0cf80b307de00540418071055a1cac2ba8bb282ef01cc013805102ee04c4153817904fe0bfc02b8ee301823eec1fc84fc82ef01cc39b802700a219ec09882a702f209fc17f80571aea14241b1876b0a46156c04a8543010605fc04582570c722f4c029407380e604c40bc414b9a3a022a05bc4c702f501ce0a5807300ae09fc1538789022d01ce05b814b012a095c0138051014e19ec14582f5030e098c6ba8543042a05dc307863900e609e402982c91c123e720c3c2bd026b024408b40b78296025412b802700a204d402b80b706b20d6c08b81778cf62be417a80e9116632140ed82bb106a07b209ac27f054e04c63c48186816f052c04a8257004e014405382f51e660a840cf8c85016e04d48918131049646dc1648391078504c608e8e4f07de3b7471d813101de14540ef413585ea2b7457282c8816f19ec57c82f5015a0aac1538289050e02dc08e8135224601d4128824709861b7c0f441359c9e0fbc76e82b51c7604c45b083d50a2a3bc205bc135016e1fec1e585ca8297009c028867b0f060a9c13f805706ba1e8c092c089034e06940cf92a505ea0d741b180c5042a016c76e8497224617a412382c50c723f0a013c5d50296009c086c783054d01ee1a684871f821e8c36f896880db1384057815d0a723fd404540278cf6029c2ea814b04e20bbc0368027021a13842e4812500f605dc02b81ad02ca075e1ae8089254a0ab40eb87a302920b0403181ab1f1a02348d341ad810604645c4417780f605dc05782ad032b13442ba812702fb37b402a41778baa04340418119283d049e80b8e21011501ee09785d5021a172403d41258baa052c05385c905de01b4086867b04e2009c094807b94be0ab2013c3250baa138413c873102f209fc02b8027000e05941ae8f3305ea02243d180c7055a052416080630f560dbc0cc8b151f19009e2ea827902ca0c940bc827f00ae1384057835d1e660bd404487a303ae0ab40a482c100c63e340d582c5234e03340468027010501b617785d504e2052c053867b00ba05943c182a700f608a43d1882b04e601b40bc827f00ae2f5417a805a80db1754138816500ba052c33d80a705de01ec11487a3105609cc3c182a7018e09e4036805717aa016c16582f5025e02641bf87ab06fe09cc33d86bf0e36086c0ca406d8baa09c40a581650cf6029c177807b045201743c182a7055a09e43428683015a0a0c19d850f00da1b3c337860307020494197406d8f46162c3c182a7018e09e414b8783054e0cec14587a3105609cc15680c704f2175403687a3105609cc2c58219064e08fc0d6817d0f56046409780ab075a494c10d866a80db029c03684690ce501b6056850f054e029c2ea8381065e049c092806d0482408c0bb82610ce50a0e3a5828b0cf61e8c41582730b161e0c15382ad018e09e43428683015a0a0c14c80b103220a44165818b07821f5c1b7838d0f5645f46ec8118853309e414bc13318ae04bc3d542298f060a9c15680c704f21a1434185d5015a0ccc3d0835d00ae02d413f822905071b3c337832d0652048c1c0422984fe017413c85c904521cbc26b87ab01060dfc0558283013108a613f805d0b9208a408c812f01560a0e099808b016218bc0c885dd1d56)))) (q (q (ReplayFast.packedGroup 6 0x38402d83c9162a1f5c357882102820afc020925902b103860b2836102e61c4203dc1830efa059403d81fb00fa03844f8827913fa26b44e0905d28f20ab2070c14719b605940c1807b03f601f40a3802d02c2209407082ac82c34f6c82e8288828f00b43bf807b02ca060c0fd814700fb01f40ba40e18f7e2794059c4d1127603844f3407b805a1df40ae807b04f225244fe890b0166281a03dc07b0559021e0b282750cba2b9c3f580870df21e8c93e825d27e101ee3bf807b19b600b463e84d10f061efc0a6c93b23463ca20a3c0b500a2022c0a68015014e014c30a8d5481c311444b840b385d62dfa016c165030609d43be8645005a02ac5508b1100d6002c35f80b301c205848de40b38c8a059465d80e5016a035402680b313fa223c4d640b381ca02d43df80d5035e1db2026c78304f2026406380b2805b060c322816504ea0134016842115ce1fac04786e10e424f3c262800a811f2ca46fd816c80f7015c02e817d015d01363be804d1a1201340b2818304ea191415a80e50efa02d403d81fb0436121c66186bf0dc2051c8de836f011e1ef43d5820f046901ee82e816504ea191415a82ab0efa0ab403d808f929227f44d6844d12c901ee3de84d1011e085c11884d11fdd01360b2818304ea191415a80e505561df405a805100ae09e40a6801502d6026415e81fb00f6013215ec0af00ba015415bcded0559023e05a85c9134a0f8c04742b585fa24bc0238b50809b0a9c1bf8645158206cc2ef818500990aae0b286d70d2e121a08fc53b254d02f61858171017a047a01fc03f057602320f3c38d07e901f607382ab00fa23840f342ab8aaa28aa090c16505fa15345488b3d02421a4a14cc95711fa3bec4e2429785fe043c6e64291a9122a3a145c4d10d3509ae12c826a8513039405a876c850f0fb4495428388921db2138c0530b9e077a131cc7b054d09864a8853b12ad096e5e58b6a84af26e429d89e884ab188448e418f8b921a140c7425189a6022a034c6130d922dfc165806884972b7c17c810e8473184c953421f84fe3ca2107c53f111d083604f912483c73d7479c8e80835f2794315899e832f243449f89410ce224b2090c05f0241064e2cc859b13a5062e2fd852882ab09f454f408f811e13aa097c0990f4a04bc059cc61054d00ce05781830b1601843bf88210f460bdc1ae803300ae0054045818b0166014c099803b016201440b580b503223ab2059c2ad0066162c0c582ff02aa1df408c8783054e018441087a306ba015c13f877f014e09e42e781df016602d20c5c77f0066029c3c182a70efa09e415680990316063611c80528317162c03088210f460d7407282f701161dfc00a8783054e015c199803b00a202d40c584fd013e309a0c5c06110420f5c2488fc1016218bc2ed40338b16018441087a306ba0bdc3be87bf129226b42a2818b04960634503803b006627f20c6c35d285225220c5c5450efa0ab417f815513a647dc3be8133007606ec49583ed13f905566ec8dcb02aa2fba0bdc63d084201ba0acc20d041e1974023414782de09d4391925310b6124c0b08159035d048e048817a81cb092c02b80e505c203c63c28789002a0a9c3be8095067a1e6c0488577015d0396072877f022d03960c6818b028e09bc07280f1024601ec08b4123831a062c091814704de03c4243821f0452078c12582a706fe06340c58123028e09bc07880af0c8a04bc0728275090e1c8c929885b0d7e1b84661849302c205648ca81ae81e3078c0cb80f104960a9c12580af012a064c02981e304520ab411cc59b04ed089e1da90c107521e8c4b4906c832f092c0cb87830129065e0f180f18f2603c2072c18b031a09bc0a381750245004e32e8239032e01940b8801280fb05bc0724037806e01f4113417582ea021a125c22905a60906171823b9292085e3df893a828f085c0c5822905a60b8c4a4818d0246051c0fd8dd4842f0b2c0c58123028e085c0c641fb84ea07ea10bc275042e07ec08b42178efa019c11e83c10f12401a021c0430cba3e1c11d8216824708a46f1812300ad051e0898147015e1df404b87cf0129051e11482d305c62524627940e80271554021824101ca047c0058013028e5132072c0e50483155468f423f982a0a9a007c2751e62345400742318f7e255a114c957059a026206ec36101b9004e58b801282eb05d432e827504b6071436f8036844f197413a807f098a259c0e2421f82de1b8210dc27518e607ee35688210fd606020ddc2e90375003632b800c83ef0aec2f741e18c7221820e1cbd30115069601e82db03ed04f62688bda82470b4402a406d8efa04ba00ac06d04f200540d240e980a6173c013c05d09a240ba00ac06d04f21df4057806d04f20244091805d0aea13440b280a7004e005407480510cf6070c327813d04ea07bc7988d1500ae1b94352800b237a078209ec0510c9e025401c80530b9e19ec0fd821b027a015c3c4853d054e062c2f5833d19dd086e33d805109ce07ea10cce4f261a3efa0fdc64f015e024402e85750072057404884d11895070e053806d04f2048c02e803902ca009c00a80e900a219ec045809500a607b40e1865104ea17a4391849124a5070e3c482a70122014c6448137072237340e1805510de1eb464281d305962e4c02b412380da09e43be80950f2a048a0f6c091015e) (q (ReplayFast.packedGroup 6 0xb40cc83c104e63e32043c9e513d226cc042899e80d3059417a802d0c8600c41218259014500fe01f87bf13a627042ba8a7e807f005c4f289c513d2279c03489f08043060c003816505ea0184044835d005a008435387a3024a00fc5f681e080c305941ae8bd51aea07fa010c1650306001c3bf82f50efa0224952835d005a01ec63e803f0042011412380ef248e11b48d3819b173e018406282070f4619ec1b387150f7e27f449589c1234a26b40e8845c80f7059417a8089005a075c1b3826a8043059400389e5005a24743168039011200fc0ae8d8d11f9001e0c1816500420ab403d80070106021c3be803b04f2014c57580ed0295021e0c18021055a01ec00386a7010e2dac1eb82d4810f01ec1568039000e015c3c182a704fe1dfc13880a6800f05940c1802100f6015c057802d016202b43bf80a7055a1df413c859b010e00ec029800715d6022c05d816700a9021e03d818300420ab402b8783054e09fc3bf80a7006603a203dc183004201ec043809d01930b8c417409d8306008403d8087002e05940168741037602743be803b0f7e24aca138a06813b00b40dd8183004201ec043801702ca0ab4145809d0efa1efc49589c1254e15d45ae8637121600c44d6409d810e00b43be808e810f005c0b286a7005a247449d82e90e82509c4f3803b16d60f5c9538637133e00c455b407b8efa021c417808703061df40b28021005a1d040dd809d00761efc4958a0700f6509a05dc551052d02763be802d0066023a043c0871275023e0dd87410f7e24ac5038fff284d021e0b28183004200b448e81bb0e82021c01d89e715d6509c291829701a9021e0b2802d123a06ec3a0803313ce509c291829702b900ce0b2802d03c239a41c780ef199606a42e28bed00be35ac0b640218f061df4019823b010e1df4019802d02ca06ec01089fd13e224ac1f6807b8a46152414b890a804300cc01681bb0efe021c3be87bf13ca24744f489710c5a06442e4808f1366308c6b4807b0d0a267c0ae8e21157e279c54788e5049e174c010408f93ca1dfc4f485c9006600b448e862d03760ab404381830efa05941f68523052e011406a80ab157e279c7c785f5036610141d6851d0a320b1c03f84c5096a34ec95580c90362445203dc1bb00f5021e019877d002e00b404389fd129212e414340878f7e24ec01681bb002e01ee3df804193ca0fb448e4033816a1dfc02b805102d6060c05782ad0066010202dcded00b900ce3bf8015005a02c4019805b032a017202dc02d016206443bf801501563ab40454041821a0ab404184d7045900ce20a8052805b00b4019877d023100ce0208165030600cc353865118e632943bf82751a2a2154156807b00b62b9c05d87eb05721df43d1808707fe0b0406586e11a4e04fc594809c808305940c180330d4e194463982751a2a0bf41c683c1169e1faa019c033030600b4020805b011e15a202dc77d00b5023e3be808e818f4f6c53540bb82ca07ec0ba408f808202d401982ad0efe135c4fe8965141e252413e8d92808300cc016877d13a600cc016818302ca09d417e877d04f227f40708a070c260ab408880f309ae1dfc63e808f06ba2e7c0208145050227041c688210206345432e89ac811f060c06e84d720fa1ce2019c033005a031c01982ad0f7a1dfc26b808f0b921efc05d895703061e9402d893b04fa3ca4019405b82ca0d741848aa3028a0a043c181531042089c0b282750cba2b9c0ba87eb00b5040e0b2835d08310386099816481bb059417e834d070e2c5205dc16503061dfc09982ad006600b405d87bf13cd02ee00b80bb018f1efc4e240bb811e01a43de408f8f7e27a2019c033011e031c0298099005a020c02e818302ca05fc05d86bf090e07ec7848054817700b405d40c7805a1dfc05386c9017705fc3c1812e811f060c0b28051011e04cc029408f82ca0bf4016808303061dfc05382750d923bfc045817f0cba2b9c3f58baf162900ce0c18165005a020c3c182ad054e168c019809906fe023c0298645039a039409788a705ad023e0168083055a168c3c182a70efe09dc053403382ca060c3c182a70efe05ac17e804100ae02d413f80328083059413a835d17aa01e4356805a806700b40ef82ac805b060c016816504ea01b43be81290c8a216415a402d82ca060c13a877d006600b435386510efe31cc03d807d0082021a03dc6a71a2a373a020c183006600b432886a702ca31cc13a8d1510aa00ec37081351b9e037404740338efa05941ae8309028a2a8c3c1828102a62084151846d03ba00a41258226805b060c3be802d00f6010401989f104f225244fe890b140e152413d82388083059413a81fb0aa20c5403e8041021e05942a8804108b60ab43c1877d21820b1c113851907922bc43d08dd2808305941e083c70fd61e846e98e810922040c38f8eb5163100ce0198165030601ec01682750082031c3df893b009b279c4cf8f5311f90106019818300f61dfc016877d0082021c33d80bb1d060f5c3df823313c9010607280b501aa4f6c3b6403382ca060c03d87830efa09d402081fb0aa20c54019807d0fd60f2458a816f021e089a020c165030601ec3bf802d000e1df413a804d0082031e090865d071a345c5e0404182ca060c3be807b0efe00b40298007009a0bf4063805104ea022c30a881b01de) (ReplayFast.packedGroup 6 0xbe0018785002a02543c4823e805b000c04a80af0afe015c096804b0f0a1e24017402184ca00fc01b4007800600cc0018211005a059407280210012016c0dd806d000e012c04887890f9602ca003c00700d6011a036c003004241744d589ef009651e4048406b839e06dc1c7884c805b008482e80090482012c0168165018e01a636e806a8043000c010803280c3000c1084021800600840b280e50596016c0dd82eb0cba09d4132804b01221e143c4839109a231f46a68b3d1ece2f3c48487cb0299016e00182e3022d008600180210067341c4df4021800600849f940258f962792010c0030032000c120812d0042009429d89ef13ce184c2e3805b0f0a1e2440b80330411016e0018502804b000c5bf81fc804300840ae8ff500e100863218241009602443c286dd0f12134402d8021004a0fb43e5891d11fa00fc798405b800609fc100404b8006045a021c27f00e500fe13a8315008500ee001812d0ed900ce2eb833d09c6309a017c015047d00b6001812d050500962688b9312e635144bb402180064fa410f897c800f09d43228b5280071df4089800302ca01b4012800706ba022417a80210d4e18e40d387a3045e0852010c00302ca01b400382f5004a1df408c806100f5001e00180250efa04640b2806d0012001c0bb803300ba0084028402580061df40944021800601b40038009015e1cbc3be8119024e15d41564007800600240b28055000e0144010877d007604a2010c00300120154156805700b602ba003c0030012015c3bf8015005a02c4003805d0efa04640208ce8800f000c0048057056e02ba001c77f0042009469e877d055a00bc053816b00a202bc13c80a5015e166c0038099004a0594010835d0f060a9c5ea800301a603540558068800705941d5802106ba00940038099005a02c43c18179054e2f5403082cb007e1ca402a80af0b36290c041827700a602ac04580030e520dfc566859b04be36bc1c287ab036606e40da80cf0d7e012c30683db079900fe02a837f015e166c7748083008200fc39c40418c2e18bc02980ab011500fe1bf8ee901062b3437d80ad04ee014c055808b031e00f401f402f804a0594010835d000e00b40c1877d0f0601845ea82cb005e27f44f889651256242c2a48156807f137426f8285007e0abc15881b9036a03440c5403f86fa0dec305863303121782017c7bf13ca24744ab8971005e23f439e828506fe3ba44e280ab0a96267a012c77f0efa0ab40898025000e1e0c0bc8041007e0594010835d005a1a9c73487a316d6068c0cf83d7168e05ec16a403f8efe00940b5802500ba001c01c82ad0f06134417340258efa00b40408165030600841ae803f0d4e1e8c0038025055a00e4016808513e225944e082dd284e281c734863903462dac0cf8b4700de05ec20281931b7e274a042c03f000e00843df816503060d7435387a30ae600943bf82ad007200b44d9802f09a2096a01fc165000e0084012802d007e020648e87bf125500fe01f89fd02ae259201fc23105ba0fb4419402582ba041482e40218efa1dfc012802104f200fc05780070132029c08981650f060ab401d818d054d01a613b8052804b1dfc0108057005a02c402880b504f200fc057800701ca029c012816b002a014404c802d01620ab42cd8783054e0dfc20a8053102a183c317808b01563c7416b403f8efe00fc034802100ae001c04c827d055a020402040698efa1dfc010803f00ba00e402b8007013209f405781130d4e0ab42ba84d104b6010607480a6807f1dfc010805d0072015c003809902d604f415640259e76025a010c007005a05940c180210efe00943be803b15d600bc02087410f7e00fc2a289ac8083065c4a4403f805a001c0c180210efe059435380250efa00ec01780e50f7e24ac146876c805f24744ab89e9005e27c2012c18300421a9c3bf8007005a00940ae807120ba09840ce82570efa07cc7ff808f123a00be33889e6804b0094064877d005e009401c818300421a9c156802d011e2dac1eb8b7b138100be3df80258072060c01086a70f06001c15680e5005a24744ab89b312e2509c4f38639013627c412f8a750366267c3048421080a2e144e24021800e00843be802f002e00fc2a2882f0a9220fc0c18783189a1df4072802d0f7e259449581c71b3625fc4d681910b9202ac50380df193a0094424801b8d960df400d403f805e005c003818300421e0c3bf877d01ca00b44f2891d12ae24ec4f889e912e2064433889e7015636bc06a80cd1632109c0f1809f02a900be003877d10660394017877d005a1efc143402f805a0102010c0210efa001c072802d007e071c017403f8f7e0082017c949023e2702010c0b5000e039401689e5123a255c49d89b304fa0c0c0c8862d0b920a449534007805a05940c18007055a0d7495282f5013e018401c802100ba02bc2ba84d1007e1a9c3d18125005e13a201fc1650efe005401680b1011206140b5809d00a20e348d2808b04861d4c02940218306001c0b282f50efa018401c92a5013e02241ae82ad0042005c01f86a7034e1e8c2b982151c9e125c5b580690f7e274c5d989c080d327144f389f11a3a267a01fc18302ca001c15682f500c2008414580170efa4a9404f877f06ba00b401f80690892021c3df89fd141e270404289ac813b059417a808906ba))) (q (q (ReplayFast.packedGroup 6 0x412044c0970e7602247cc876d0f96012c3c28c7d102e02440308017014a3d24054804501aa148c0048f7b07ae13dc69f85f9029e02ea054c00306160012052c003072222cc57281d301de12845d540a380060bd41c888b316ce06cc6428cad0d7e2d8c0e98b0881131f2c044861313c9022607f80030a4609d41848017000a01e406a831b0cba4c4a043c00315ca0e446ad8af5002601e4085831a810b000c17a8d752771015e00182f5252202f435b811d0bd20fbc08d40438c9e01340548045016e000c02680450c9e0bd47dd811d0e5a0fac23188d9008617a2026c00305ea193c10c40438e2a03d2020c00306161544284402f80e20b92001c26f02ca012c3c2878905c6024404380ab0096000c07283910f120b8c16582eb037609d46a68085014a004c47e87cb00e5004e13a853d107a084c8be80e2801f2c4453980888007000c0048087009603c4171400380060592006c5771365001e327854d044a0fdc08a814908c6131c05d400380960b8c00380870026000c041809102fe003436e9417080a33fc038805901d900360488785014e010c13840038026000c02582e30f0a02440038087002e0034145800f004201bc03e8081007e09f42cc8cb300da1b749fc9416801f004c00b804b0122001c00786dd282e101404a80d719fd003e009800d0006003c00b8087005d003e0438007009602443c291e5001e01043bc85790f964932006c01300960244003800d0042135c026806d00b202ca026c04b05c6000c03e827d0122004c01084d70f0a02040438cb2801b004c00b804b000e021c006805900d21db43e5891d0c6e267a006c08700260314009800d009602440098003002e1f2c04a822901ae0db447e4041812e025404e82290b9e3c7a006c007002e021c006802f8eda1f2c12a80968027012c171878501221e24017801300f60054153805d067a15e402b4013805e000c02582e30122001c04380a3009a01bc01f806d09a215d429d942709ca2d7400d83d7008201cc3288275062a17a401b8b210d52004a051c639045629cc034829f053a28a452c404d80960b8c3c4802f0006013404e833d0f9608a44d98f0b11f90136025878505c600bc8f280030f4a2cc40038087001e29dc3e58957123a01342919426809b173c3e5891d1e9218841598a970bf1003e3288275062a084c00786b702e2360c0e2905d009900be02582e30f121e14048802f015e01ec00a82a70aee0cf402b4089853a04ec4378fa480af021c3cd807a805f001c0258093010e00bc01f80370a8a015c0348f6300d9015e017803f000e024c01b8545010e232400d402f800e012c049802f0c722c4414e886f12da002a017c0070096024c00187a505c62cc43c28087005e0354026402f8126154402b80890eda00bc04b408983ca07048cf85cf0f9608a44cf8f49255a0acc20280cd1631015e13a81ad0d6e442c0c0400380960b8c3c28091010e1e24001805700f60054153805d067a15e43cd405780ae000c02583910f120b8c00380a30dba18e41158fa51976505c9c881d501c606846e88bed02b60b0c1eb83cf013a21b404f80891742341a051c04b0006015c1c8878905c6001c04380c700da028ca13801b04ea0bf41e083c7010a050c14940c787221e2400b80c50c9e1db43e58097013a18844d9891d172609d447e91bd1642038c41e40578006012c3c482e3012214f402b80c700de01cc6f6803e818f02743e589fe8007012c3c2878905c602440438003015701ec00a80aa8007021c003804b05c6000c0648789018e006413f80910042135c036878519660202064c00700960e4436e863904563e9402c8755282e4e440ea93f6818f021c003804b05c6000c1c887890122005c062876d0f96025c04e8621067a2474613827505fa027c1e083c7116a02140a180ba818b005c026c76d0f960882001c7890122000c33d804d00f602ae05782a70aee3052026c391052a024c29e80ab072214f414a80930f960132001c09307220a543c481ad0005022680a808880af015c06282a6815701cc055806c818b01740c3807a81573d4c01b40418c3e359a017c6210c3e2452003c00700ae012c057807b012215dc047802e805b02ac020802c8007000c0f440238006008a05dc003059d02d600182368057000c01540b380061332008c003002100160018004814b000c11e40a380064e0204ec0030401025e00181fc812b000c0f8408f800604b2044c0032235021e0018108810b000c80340818006283203ec00312c501ee001809480e7000c484406f800626fa036c003140900fe00189ee806f000c4d540218006274200ec00313f5006e00189288033000c4be400780c2000c00e81fd0006099c00185c70c26012c171878500321e24100800713de28345bf8237002e15142a4853d1356080c09580211252212478a801b0de1008601f807c800f000c02582e30f1208043c28613000e04b43e5881713d2468c19e8b7f0a460a3c10684fa803b000c1088003000e012c048801d00321b7401b8069026600842bd820303e2005c02d806b8f96035c14c405b8006135c4f786d5121100de001804b0f12080417180370f96497201bc0030096007436e89ef125200dc71889ab008f15141f640378006088c1f640338dba121a003c003000e0072016c0690161001e003802d00b9) (ReplayFast.packedGroup 6 0x1bec020809300aa022c06a82db014200f431182db037a069405181f48003001c00080f900a2023c029804b0f0a029c2e7804d00ba01c400880b10c2e1e2400380790106005404880490042002a026c0070096000407c808f00a61e1405385cf009a1e24024c00700920242026c00700a6014402680b10c2e000407c804b0f0a029c0098088809b001c000804b012203e404780530f0a029c2e78789010e01260bc81de8003001c02587890122000402e808f0f0a014c05385cf014a134409b82e68003001c02580a5013204dc02880530002022c30a80110162013c0de806700921afc7c7404989424abc3d9826d10dd0046047800700f2012c04880af0aee1e1400a80670f360ccc03b4001800e012c052809900a2014c3c280a70b9e15340008011264202c2008c2750cba0134031925100ad0006003807b0096225409d843501221e240548055014a05e404c8137054e140402880530f0a029c2e786bf0d961b343d985b3002202c40de82db014214a4406807d000217ea008c01100be012203ec08f0e7101ee00380ac80f3001c03d4073843a2c8a02dc01d0d6e016a012c06500e6009449781d50355000e0e9800280ef051400140759efa000a039c76b000501be459800280db07bc001406b9172000a034c075000501965b3800280c3356c001405f88da000a02dc5430005015e54e8002809b01e4001404995ea000a023d203000500fe8ae8002807744dc00140378416000a01ad025000500a67dd8002804b0234001402395ca000a010c2f50005007606180028037030400140198536000a00bc359000500461848002801b0c2c00140078262001a005c5790f360ccc00185d9030a2ef41544007800e0592004c003116635d408e86b716c20fe40fb4007800e002c00480650f9600ea004c0030016012c0488007001a002400d8ae5004603340084009800e002c00c826f009600340118017003a00240268049107a165c3e58095012e26cc5e2899e803b000c39d800d0016012c04880070596030401580411faa00740f5805701ee0b7448c84d70faa24943c2806d124636ec490401d8006010401580c115ca22cc02f802522f20fe4035848d07aa18040ed807f08610036001800b00960244003800d00362b9406680e7002300fc1248020801b002c003801904de000c0258ae501ce005c459801d001602440038785107a004410e800d03aa082c04f87cb14ae26ca006c00300960244459800d0016001c16582bb05420ccc02d401d8016012c009800700331f2c02b40138032000a005c0070026002c01a401384de000c0148013009602440f7905d008e0074037803728f200fa023d05d0096024400687cb00c226cc64d899e8027000c005801301b207bc0038047091d004e0258013006609ba023c0690f9e011a009c00b000e004c01ac0690f96011a009c0070596012c002808f0016024404b8229013a018401a8094800b0014001400b8006012c0058d5b04dd002e001804b000e0b2c1c88b3d15ca45e4137800303962fb40058029010e07bc009883d080631b202fc003023a017c8a1401b80360b7403e406980fa0b7c039406580360bcc039405b8e761e6a01ac2850069015e48e82dd12ad011e4ab82df11f900ee48e82f311f9001e137804b00ca011c010800700b600dc2998165006e01a400d8637007608ac02b81d500d9016e0b280030c86011403e810500e614dc02d8090808f09bc0b28065000e012c539803700d2029400d806d007e011c00e406d800618e40428057013629540cf86b70d522192032c06502c901ae00184fd09f21794531406584de000c003806b00ee18e40328a5501010196001800700d601dc5b08fbb0c7201b403280c31efa02060258057810a18e411580450101012600182f5010a012431c805703ce2c4405f4085800618e40fc4081853a076203bd0e900d601dc04081630155020603b804b00d6001c0348449015501de137804b00d61cec0038033089202e40358007009600cc224873b015202ea019c00300ee00ca006c579001901ae03580ea80db4c34001406b82ca000c036804b0122001c0828a7300d501b6003804b0c860594022c0030dba0bd45728b631fa6057c9418268800f001c137402b800603042ad8e7a804b000c18580c1054a069c6ba91430a860fe4102401991662b9400180c116aa082a003c16500060eac012806d00961e1404080190df6002401f8007006e00ac0f7801b008a01cc042807d037a028401e85450c3e00240fa81c9014712ec7f881be810b00fc2a2806d0c3e024405280b3004216649f04045806e1514048808500820914010402b807e151430f803a800f000c01f806d012200ac03980b5014607bc00d8045008601f4042800719e60082042c039284d010e00181ef014a021402140a380da00ac05a8b7f0039022600182f5116632140ed82bb01460bc2015c003020a2b9429e883d019a0874015402380060be4048802301b500968748089004a188404b4025800600940f7843c8113022439d80bd016e02e205ec73b011202ee06a876c816f000c01281ef008a1cec0258091000e05743b640b3814a02e2044c0030616009439d804b0112041405582530a1102ae39d905d0ed9022639d853d017100960b280970112184c012408980060224025873b0eda005c82e815d014a)) (q (ReplayFast.packedGroup 4 0x1140254005800e048c028800300ba134c057400382ca000400180590c72016c5b0802900ea0202001c165000e01e4000804b001a5054058800500aa023c048878502d6000c0048a73011600f406a8051005a02bc04c82db002a029c00585d91aaa2e7404f83db01fa04040678169003d00360b280050006000402580330dba0244004800d01f63b540ec824d1f4a002c00e8d6b078e00641e2400d80d2002e003804b011e0014048878502d6000c000800900a200b400a80a70dba17646aa818507ae00d401d884709f90026003809900aa020c083817f01a60db2001c04b000a059400086dd00c22d8c001802300de00840af81d51cfa011a002c165000e023c01f800d0012012c3c2800502d6041c0244009800e02bc006801b000201ac0328133006200dc5f680171f1a004c012866b058a09e404180ed027100060b2800700961e140538091001600240008789000e026401c808309ae014c2e782628003001c005800900e2012c048808309ae05fc00080530086070a004c0070096002c03980f9000201b4058805300120264008878902f10046003808303da022c015880f00a9002601080088017001c025809100a61e1405385cf0f1202940bc8137004e001c029800100da02c402580a5013206f409b8789054e02bc1d58785014e) (ReplayFast.packedGroup 2 0x9bc0b280070002001431c80030096024436e8045001e505c083808302fe00ba002c007000a0024001805d0246134401c804b0f0a1e240b58151054d0026003812300a2000c02e80af04a20004539804a800b05940038009000a022a004c0010c86)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477955 : (runProg 6 (evenMask 217) (s2477955,get4 s2477955 0) p2477955).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  intro h64 h112 h122 h123 h125 h173
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u173 := posOk (f:=f) (i:=173) ((endpointIff z 44 (by decide)).mpr h173)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u128 := (R u64 Z3264 64)
  have u205 := (R u173 Z3733 173)
  have u207 := (R u173 Z3735 173)
  have u210 := (R u173 Z3737 173)
  have u213 := (R u173 Z3739 173)
  have u214 := (R u213 Z3763 213)
  have u178 := (R Z3782 u214 214)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u137 := (R Z3405 u209 209)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3595 u214 214)
  have u160 := (R Z3614 u206 206)
  have u161 := (R Z3625 u209 209)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have u176 := (R Z3758 u206 206)
  have good : Claims4 f s2477955 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z3425,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z982,Z4154,Z982,Z982⟩,Z1744,Z2630⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3961,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u57 Z1225 57),(R u6 Z1918 6),Z2758⟩,⟨⟨(R Z553 u140 140),Z4026,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1408,Z2170,(R u64 Z2868 64)⟩,⟨⟨(R u65 Z830 65),Z4090,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1549,Z2342,(R u125 (R u121 Z3137 121) 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3904,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1035,Z1780,Z2656⟩,⟨⟨Z424,Z3977,Z424,Z424⟩,(R (R Z1317 u89 89) u122 122),(R u7 Z1977 7),Z2786⟩,⟨⟨Z586,Z4042,Z586,Z586⟩,Z1426,(R (R Z2222 u105 105) u123 123),(R Z2910 u128 128)⟩,⟨⟨Z882,Z4106,Z882,Z882⟩,Z1581,Z2393,(R u125 Z3194 125)⟩⟩,⟨⟨⟨Z164,Z3926,Z164,Z164⟩,Z1110,(R Z1824 u164 164),Z2678⟩,⟨⟨Z463,Z3994,Z463,Z463⟩,(R (R Z1370 u89 89) u123 123),Z2038,Z2807⟩,⟨⟨(R u70 Z670 70),Z4058,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1493,Z2238,(R u57 Z2950 57)⟩,⟨⟨Z916,Z4122,Z916,Z916⟩,(R Z1635 u128 128),(R u64 Z2451 64),(R u64 Z3271 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3945,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1163,Z1850,Z2694⟩,⟨⟨Z504,Z4010,Z504,Z504⟩,Z1386,Z2117,Z2839⟩,⟨⟨(R u71 Z732 71),Z4074,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1523,(R Z2270 u112 112),(R u57 Z3015 57)⟩,⟨⟨Z951,Z4138,Z951,Z951⟩,Z1705,(R Z2567 u178 178),Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3550,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z990,Z4158,Z990,Z990⟩,Z1749,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3965,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u57 Z1235 57),(R u70 Z1935 70),Z2762⟩,⟨⟨Z557,Z4030,Z557,Z557⟩,Z1412,(R Z2193 u171 171),Z2888⟩,⟨⟨Z849,(R Z4094 u112 112),Z849,Z849⟩,Z1563,Z2362,(R u125 (R u121 Z3144 121) 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3912,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1057,Z1789,Z2660⟩,⟨⟨Z433,Z3981,Z433,Z433⟩,(R Z1321 u122 122),(R u71 Z1994 71),Z2791⟩,⟨⟨Z607,Z4046,Z607,Z607⟩,(R (R Z1450 u61 61) u157 157),Z2226,(R u57 Z2917 57)⟩,⟨⟨Z892,Z4110,Z892,Z892⟩,Z1586,Z2398,(R u64 Z3221 64)⟩⟩,⟨⟨⟨Z190,Z3930,Z190,Z190⟩,(R u7 Z1129 7),Z1828,Z2682⟩,⟨⟨Z472,Z3998,Z472,Z472⟩,(R (R Z1374 u89 89) u123 123),(R Z2059 u112 112),Z2817⟩,⟨⟨(R u70 Z677 70),Z4062,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1509,Z2242,(R u57 Z2954 57)⟩,⟨⟨Z928,Z4126,Z928,Z928⟩,(R Z1639 u128 128),(R u57 Z2493 57),(R u64 Z3275 64)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3949,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1194,Z1866,Z2698⟩,⟨⟨Z512,Z4014,Z512,Z512⟩,Z1390,(R Z2140 u170 170),Z2844⟩,⟨⟨Z752,Z4078,Z752,Z752⟩,Z1531,(R Z2275 u112 112),(R u64 Z3059 64)⟩,⟨⟨Z955,(R Z4142 u112 112),Z955,Z955⟩,Z1721,(R (R Z2588 u113 113) u122 122),Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3756,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1000,Z4162,Z1000,Z1000⟩,Z1760,Z2648⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3969,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1291 u154 154),(R u70 Z1944 70),Z2770⟩,⟨⟨Z566,Z4034,Z566,Z566⟩,Z1416,Z2201,Z2897⟩,⟨⟨Z860,Z4098,Z860,Z860⟩,Z1567,(R Z2377 u112 112),(R u125 Z3155 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3917,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1089 70),Z1797,Z2664⟩,⟨⟨Z448,Z3985,Z448,Z448⟩,(R Z1345 u155 155),(R u71 Z2002 71),Z2796⟩,⟨⟨(R Z628 u69 69),Z4050,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1475 u89 89),Z2230,(R u57 Z2922 57)⟩,⟨⟨Z897,Z4114,Z897,Z897⟩,Z1614,Z2425,(R u125 Z3253 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3934,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1146 71),Z1836,Z2686⟩,⟨⟨Z480,Z4002,Z480,Z480⟩,Z1378,(R u57 Z2070 57),Z2821⟩,⟨⟨(R u71 Z717 71),Z4066,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1513,Z2253,(R u57 Z3001 57)⟩,⟨⟨Z935,Z4130,Z935,Z935⟩,(R u65 Z1673 65),(R u57 Z2502 57),(R u64 Z3279 64)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3953,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1202,Z1881,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z521,Z4018,Z521,Z521⟩,Z1394,Z2156,Z2853⟩,⟨⟨Z777,(R Z4082 u112 112),Z777,Z777⟩,Z1535,(R Z2324 u105 105),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨(R Z973 u148 148),(R Z4146 u112 112),(R Z973 u148 148),(R Z973 u148 148)⟩,Z1727,(R Z2593 u122 122),Z3373⟩⟩⟩,⟨⟨⟨⟨Z35,Z3888,Z35,Z35⟩,⟨Z1004,Z4166,Z1004,Z1004⟩,Z1774,Z2652⟩,⟨⟨(R u65 Z399 65),Z3973,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1295 u154 154),(R u70 Z1950 70),Z2782⟩,⟨⟨Z574,Z4038,Z574,Z574⟩,Z1420,(R (R Z2217 u105 105) u123 123),(R Z2906 u128 128)⟩,⟨⟨Z875,Z4102,Z875,Z875⟩,Z1572,Z2383,(R u64 Z3173 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3922,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1100 70),Z1802,Z2674⟩,⟨⟨Z454,Z3990,Z454,Z454⟩,Z1353,Z2011,Z2802⟩,⟨⟨(R u70 Z661 70),Z4054,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1486,Z2234,(R (R (R u57 Z2929 57) u61 61) u185 185)⟩,⟨⟨Z903,Z4118,Z903,Z903⟩,Z1619,(R Z2431 u112 112),(R u64 Z3267 64)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3938,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1153 71),Z1842,Z2690⟩,⟨⟨Z493,Z4006,Z493,Z493⟩,Z1382,(R u57 Z2078 57),Z2834⟩,⟨⟨(R u71 Z726 71),Z4070,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1518,Z2263,(R u57 Z3011 57)⟩,⟨⟨Z945,Z4134,Z945,Z945⟩,Z1695,(R Z2563 u178 178),(R u64 Z3283 64)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3957,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1212,(R Z1901 u69 69),(R Z2749 u113 113)⟩,⟨⟨Z527,Z4022,Z527,Z527⟩,Z1404,(R (R Z2166 u105 105) u122 122),Z2858⟩,⟨⟨(R u1 Z795 1),Z4086,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1541,Z2335,(R (R Z3103 u123 123) u128 128)⟩,⟨⟨(R Z977 u148 148),Z4150,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1736,(R Z2618 u179 179),Z3382⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3500,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z984,Z4155,Z984,Z984⟩,Z1745,Z2639⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3962,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u57 Z1226 57),(R u6 Z1921 6),Z2759⟩,⟨⟨Z554,Z4027,Z554,Z554⟩,Z1409,Z2185,Z2869⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4091,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1550,Z2346,(R u125 (R u121 Z3138 121) 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3906,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z1053 u69 69),Z1783,Z2657⟩,⟨⟨Z425,Z3978,Z425,Z425⟩,(R (R Z1318 u89 89) u122 122),(R u71 Z1988 71),Z2787⟩,⟨⟨Z590,Z4043,Z590,Z590⟩,Z1427,Z2223,(R Z2911 u128 128)⟩,⟨⟨Z884,Z4107,Z884,Z884⟩,Z1582,Z2394,(R (R Z3210 u122 122) u128 128)⟩⟩,⟨⟨⟨Z187,Z3927,Z187,Z187⟩,(R u7 Z1116 7),(R Z1825 u164 164),Z2679⟩,⟨⟨Z466,Z3995,Z466,Z466⟩,(R (R Z1371 u89 89) u123 123),Z2040,Z2808⟩,⟨⟨(R u70 Z673 70),Z4059,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1494,Z2239,(R u57 Z2951 57)⟩,⟨⟨Z924,Z4123,Z924,Z924⟩,(R Z1636 u128 128),(R u64 Z2455 64),(R u64 Z3272 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3946,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1181,Z1851,Z2695⟩,⟨⟨Z506,Z4011,Z506,Z506⟩,Z1387,Z2132,Z2840⟩,⟨⟨Z735,Z4075,Z735,Z735⟩,Z1525,(R Z2271 u112 112),Z3052⟩,⟨⟨Z952,Z4139,Z952,Z952⟩,Z1707,Z2579,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z992,Z4159,Z992,Z992⟩,Z1751,(R Z2645 u123 123)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3966,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1269,(R u70 Z1938 70),Z2764⟩,⟨⟨Z560,Z4031,Z560,Z560⟩,Z1413,(R Z2194 u171 171),Z2889⟩,⟨⟨Z854,Z4095,Z854,Z854⟩,Z1564,Z2372,(R u125 (R u121 Z3148 121) 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3914,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u6 Z1069 6),Z1794,Z2661⟩,⟨⟨Z434,Z3982,Z434,Z434⟩,Z1322,(R u71 Z1997 71),Z2792⟩,⟨⟨Z612,Z4047,Z612,Z612⟩,(R (R Z1451 u61 61) u157 157),Z2227,(R u57 Z2918 57)⟩,⟨⟨Z894,Z4111,Z894,Z894⟩,Z1587,Z2399,(R (R Z3237 u61 61) u191 191)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3931,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1139 71),Z1830,Z2683⟩,⟨⟨Z473,(R Z3999 u112 112),Z473,Z473⟩,Z1375,(R Z2061 u112 112),Z2818⟩,⟨⟨(R u70 Z679 70),Z4063,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1510,Z2243,(R u57 Z2955 57)⟩,⟨⟨Z929,Z4127,Z929,Z929⟩,Z1640,(R u57 Z2496 57),(R u64 Z3276 64)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3950,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1196,Z1869,Z2699⟩,⟨⟨Z513,Z4015,Z513,Z513⟩,Z1391,(R Z2141 u170 170),Z2845⟩,⟨⟨Z758,Z4079,Z758,Z758⟩,Z1532,Z2276,(R u64 Z3065 64)⟩,⟨⟨Z960,(R Z4143 u112 112),Z960,Z960⟩,Z1722,(R (R Z2589 u113 113) u122 122),Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3854,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1001,Z4163,Z1001,Z1001⟩,Z1763,Z2649⟩,⟨⟨(R u1 Z370 1),Z3970,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1292 u154 154),(R u70 Z1946 70),Z2771⟩,⟨⟨Z567,Z4035,Z567,Z567⟩,Z1417,Z2203,Z2898⟩,⟨⟨Z863,Z4099,Z863,Z863⟩,Z1569,(R Z2378 u112 112),Z3158⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3918,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1095 70),Z1798,Z2665⟩,⟨⟨Z450,Z3986,Z450,Z450⟩,(R Z1346 u155 155),(R u71 Z2003 71),Z2797⟩,⟨⟨(R Z630 u69 69),Z4051,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1481,Z2231,(R u57 Z2926 57)⟩,⟨⟨Z898,(R Z4115 u112 112),Z898,Z898⟩,Z1615,Z2427,(R (R Z3262 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3935,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1148 71),Z1837,Z2687⟩,⟨⟨Z481,Z4003,Z481,Z481⟩,Z1379,(R u57 Z2072 57),Z2823⟩,⟨⟨(R u71 Z720 71),Z4067,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1514,Z2257,(R u57 Z3002 57)⟩,⟨⟨Z937,Z4131,Z937,Z937⟩,(R u65 Z1679 65),(R u57 Z2503 57),(R u64 Z3280 64)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3954,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1204,Z1883,(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z522,Z4019,Z522,Z522⟩,Z1395,Z2158,Z2854⟩,⟨⟨(R Z787 u112 112),Z4083,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1536,Z2329,(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨(R Z974 u148 148),Z4147,(R Z974 u148 148),(R Z974 u148 148)⟩,Z1730,Z2594,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3897,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1013,Z4167,Z1013,Z1013⟩,Z1775,Z2653⟩,⟨⟨(R u65 Z405 65),Z3974,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1307,(R u70 Z1951 70),Z2783⟩,⟨⟨Z577,Z4039,Z577,Z577⟩,Z1421,(R (R Z2219 u105 105) u123 123),(R Z2907 u128 128)⟩,⟨⟨Z876,Z4103,Z876,Z876⟩,Z1573,Z2385,(R (R Z3183 u61 61) u190 190)⟩⟩,⟨⟨⟨Z141,(R Z3923 u112 112),Z141,Z141⟩,(R u70 Z1102 70),Z1815,Z2675⟩,⟨⟨Z457,Z3991,Z457,Z457⟩,Z1354,Z2016,Z2803⟩,⟨⟨(R u70 Z664 70),(R Z4055 u112 112),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1487,Z2235,(R u57 Z2947 57)⟩,⟨⟨Z905,Z4119,Z905,Z905⟩,Z1621,(R Z2432 u112 112),(R u64 Z3268 64)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3942,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u71 Z1155 71),Z1847,Z2691⟩,⟨⟨Z500,Z4007,Z500,Z500⟩,Z1383,(R u57 Z2080 57),Z2835⟩,⟨⟨(R u71 Z727 71),Z4071,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1519,Z2264,(R u57 Z3012 57)⟩,⟨⟨Z947,Z4135,Z947,Z947⟩,Z1696,(R Z2564 u178 178),(R u64 Z3284 64)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3958,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1213,(R Z1902 u69 69),Z2753⟩,⟨⟨(R Z550 u140 140),Z4023,(R Z550 u140 140),(R Z550 u140 140)⟩,Z1405,(R (R Z2167 u105 105) u122 122),Z2859⟩,⟨⟨(R u1 Z806 1),Z4087,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1545,Z2336,(R (R Z3104 u122 122) u128 128)⟩,⟨⟨Z978,Z4151,Z978,Z978⟩,Z1741,(R Z2619 u179 179),Z3384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3545,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z986,Z4156,Z986,Z986⟩,Z1746,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3963 u112 112),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u57 Z1229 57),(R u6 Z1923 6),Z2760⟩,⟨⟨Z555,Z4028,Z555,Z555⟩,Z1410,(R Z2191 u171 171),(R Z2882 u184 184)⟩,⟨⟨Z845,Z4092,Z845,Z845⟩,Z1553,Z2360,(R u125 (R u121 Z3142 121) 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3908,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z1054 u69 69),Z1784,Z2658⟩,⟨⟨Z428,Z3979,Z428,Z428⟩,(R (R Z1319 u89 89) u122 122),(R u71 Z1991 71),Z2788⟩,⟨⟨Z596,Z4044,Z596,Z596⟩,Z1428,Z2224,(R u57 Z2914 57)⟩,⟨⟨Z886,Z4108,Z886,Z886⟩,Z1583,Z2395,Z3211⟩⟩,⟨⟨⟨Z188,Z3928,Z188,Z188⟩,(R u7 Z1120 7),Z1826,Z2680⟩,⟨⟨Z468,Z3996,Z468,Z468⟩,(R (R Z1372 u89 89) u123 123),Z2043,Z2811⟩,⟨⟨(R u70 Z674 70),Z4060,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1500,Z2240,(R u57 Z2952 57)⟩,⟨⟨Z925,(R Z4124 u112 112),Z925,Z925⟩,(R Z1637 u128 128),(R Z2457 u176 176),(R u64 Z3273 64)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3947,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1187,Z1852,Z2696⟩,⟨⟨Z507,Z4012,Z507,Z507⟩,Z1388,(R Z2138 u170 170),Z2841⟩,⟨⟨Z739,Z4076,Z739,Z739⟩,Z1526,(R Z2272 u112 112),(R u64 Z3057 64)⟩,⟨⟨Z953,(R Z4140 u112 112),Z953,Z953⟩,Z1710,Z2583,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3645,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z998,Z4160,Z998,Z998⟩,Z1752,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3967,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1289,(R u70 Z1940 70),Z2765⟩,⟨⟨Z564,Z4032,Z564,Z564⟩,Z1414,(R Z2195 u171 171),Z2891⟩,⟨⟨Z856,Z4096,Z856,Z856⟩,Z1565,Z2374,(R u125 (R u121 Z3149 121) 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3915,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1076 6),Z1795,Z2662⟩,⟨⟨Z437,Z3983,Z437,Z437⟩,(R Z1343 u155 155),(R u71 Z1999 71),Z2793⟩,⟨⟨Z613,Z4048,Z613,Z613⟩,(R (R Z1453 u61 61) u157 157),Z2228,(R u57 Z2920 57)⟩,⟨⟨Z895,Z4112,Z895,Z895⟩,(R u64 Z1607 64),Z2419,(R u125 Z3251 125)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3932,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1142 71),Z1833,Z2684⟩,⟨⟨Z474,(R Z4000 u112 112),Z474,Z474⟩,Z1376,(R Z2062 u112 112),Z2819⟩,⟨⟨(R u7 Z703 7),Z4064,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1511,Z2251,(R u57 Z2956 57)⟩,⟨⟨Z931,Z4128,Z931,Z931⟩,(R Z1661 u161 161),(R u57 Z2497 57),(R u64 Z3277 64)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3951,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1198,Z1879,Z2700⟩,⟨⟨Z516,Z4016,Z516,Z516⟩,Z1392,(R Z2143 u170 170),Z2849⟩,⟨⟨Z768,Z4080,Z768,Z768⟩,Z1533,(R u125 Z2305 125),(R Z3076 u188 188)⟩,⟨⟨Z963,(R Z4144 u112 112),Z963,Z963⟩,Z1724,(R (R Z2591 u113 113) u122 122),Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3866,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1002,Z4164,Z1002,Z1002⟩,Z1768,Z2650⟩,⟨⟨(R Z391 u137 137),Z3971,(R Z391 u137 137),(R Z391 u137 137)⟩,(R Z1293 u154 154),(R u70 Z1947 70),Z2780⟩,⟨⟨Z568,Z4036,Z568,Z568⟩,Z1418,Z2205,Z2901⟩,⟨⟨Z872,Z4100,Z872,Z872⟩,Z1570,(R Z2379 u112 112),(R u64 Z3169 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3920,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1097 70),Z1799,Z2666⟩,⟨⟨Z451,Z3988,Z451,Z451⟩,(R Z1347 u155 155),(R u71 Z2004 71),Z2800⟩,⟨⟨Z633,Z4052,Z633,Z633⟩,Z1482,Z2232,(R u57 Z2927 57)⟩,⟨⟨Z900,Z4116,Z900,Z900⟩,Z1616,(R Z2429 u112 112),(R u64 Z3265 64)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3936,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1150 71),Z1839,Z2688⟩,⟨⟨Z484,Z4004,Z484,Z484⟩,Z1380,(R u57 Z2074 57),Z2824⟩,⟨⟨(R u71 Z721 71),Z4068,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1516,Z2258,(R u57 Z3003 57)⟩,⟨⟨Z939,(R Z4132 u112 112),Z939,Z939⟩,(R (R Z1687 u105 105) u113 113),Z2541,(R u64 Z3281 64)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3955,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1207,Z1890,(R u125 Z2728 125)⟩,⟨⟨Z525,Z4020,Z525,Z525⟩,Z1402,Z2161,Z2855⟩,⟨⟨(R Z789 u112 112),Z4084,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1537,Z2330,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨(R Z975 u148 148),Z4148,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1731,(R Z2615 u179 179),Z3378⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3901,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1019,Z1777,Z2654⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3975,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1309,Z1952,Z2784⟩,⟨⟨Z578,(R Z4040 u112 112),Z578,Z578⟩,Z1422,(R (R Z2220 u105 105) u123 123),Z2908⟩,⟨⟨Z878,Z4104,Z878,Z878⟩,Z1578,Z2388,(R u125 Z3192 125)⟩⟩,⟨⟨⟨Z161,(R Z3924 u112 112),Z161,Z161⟩,(R u70 Z1103 70),(R Z1820 u164 164),Z2676⟩,⟨⟨Z459,Z3992,Z459,Z459⟩,Z1356,Z2028,Z2804⟩,⟨⟨(R u70 Z667 70),Z4056,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1488,Z2236,(R u57 Z2948 57)⟩,⟨⟨Z907,Z4120,Z907,Z907⟩,Z1624,(R Z2433 u112 112),(R u64 Z3269 64)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3943,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u71 Z1156 71),Z1848,Z2692⟩,⟨⟨Z501,Z4008,Z501,Z501⟩,Z1384,(R u57 Z2081 57),Z2837⟩,⟨⟨(R u71 Z729 71),Z4072,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1520,Z2265,(R u57 Z3013 57)⟩,⟨⟨Z949,Z4136,Z949,Z949⟩,Z1701,(R Z2565 u178 178),(R u64 Z3290 64)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3959,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u57 Z1220 57),(R Z1904 u69 69),Z2754⟩,⟨⟨(R Z551 u140 140),(R Z4024 u112 112),(R Z551 u140 140),(R Z551 u140 140)⟩,Z1406,(R (R Z2168 u105 105) u122 122),Z2862⟩,⟨⟨(R u65 Z821 65),Z4088,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1546,Z2340,(R u125 (R u121 Z3132 121) 125)⟩,⟨⟨Z979,Z4152,Z979,Z979⟩,Z1742,Z2626,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3546,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z988,Z4157,Z988,Z988⟩,Z1748,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3964 u112 112),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u57 Z1234 57),(R u6 Z1924 6),Z2761⟩,⟨⟨Z556,Z4029,Z556,Z556⟩,Z1411,(R Z2192 u171 171),Z2886⟩,⟨⟨Z847,Z4093,Z847,Z847⟩,Z1561,Z2361,(R u125 (R u121 Z3143 121) 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3910,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1056 u69 69),Z1786,Z2659⟩,⟨⟨Z431,Z3980,Z431,Z431⟩,(R (R Z1320 u89 89) u122 122),(R u71 Z1993 71),Z2790⟩,⟨⟨Z599,Z4045,Z599,Z599⟩,Z1430,Z2225,(R u57 Z2916 57)⟩,⟨⟨Z889,Z4109,Z889,Z889⟩,Z1584,Z2396,(R u64 Z3219 64)⟩⟩,⟨⟨⟨Z189,Z3929,Z189,Z189⟩,(R u7 Z1127 7),Z1827,Z2681⟩,⟨⟨Z469,Z3997,Z469,Z469⟩,(R Z1373 u123 123),Z2049,Z2812⟩,⟨⟨(R u70 Z676 70),Z4061,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1508,Z2241,(R u57 Z2953 57)⟩,⟨⟨Z926,Z4125,Z926,Z926⟩,(R Z1638 u128 128),(R u57 Z2490 57),(R u64 Z3274 64)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3948,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1191,Z1860,Z2697⟩,⟨⟨Z510,Z4013,Z510,Z510⟩,Z1389,(R Z2139 u170 170),Z2843⟩,⟨⟨Z746,Z4077,Z746,Z746⟩,Z1528,(R Z2274 u112 112),(R u64 Z3058 64)⟩,⟨⟨Z954,(R Z4141 u112 112),Z954,Z954⟩,Z1720,Z2586,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3696,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z999,Z4161,Z999,Z999⟩,Z1754,Z2647⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3968,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1290 u154 154),(R u70 Z1941 70),Z2766⟩,⟨⟨Z565,Z4033,Z565,Z565⟩,Z1415,(R Z2196 u171 171),Z2892⟩,⟨⟨Z858,Z4097,Z858,Z858⟩,Z1566,(R Z2376 u112 112),(R u125 (R u121 Z3150 121) 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3916,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1086 70),Z1796,Z2663⟩,⟨⟨Z440,Z3984,Z440,Z440⟩,(R Z1344 u155 155),(R u71 Z2000 71),Z2794⟩,⟨⟨(R Z627 u69 69),Z4049,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1454 u61 61) u157 157),Z2229,(R u57 Z2921 57)⟩,⟨⟨Z896,Z4113,Z896,Z896⟩,(R Z1608 u160 160),Z2421,(R u125 Z3252 125)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3933,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1144 71),Z1835,Z2685⟩,⟨⟨Z477,Z4001,Z477,Z477⟩,Z1377,(R u57 Z2067 57),Z2820⟩,⟨⟨(R u71 Z714 71),Z4065,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1512,Z2252,(R u57 Z3000 57)⟩,⟨⟨Z933,Z4129,Z933,Z933⟩,(R u65 Z1670 65),(R u57 Z2499 57),(R u64 Z3278 64)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3952,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1200,Z1880,Z2704⟩,⟨⟨Z519,Z4017,Z519,Z519⟩,Z1393,Z2154,Z2850⟩,⟨⟨Z771,Z4081,Z771,Z771⟩,Z1534,(R u125 Z2318 125),Z3098⟩,⟨⟨(R Z972 u148 148),(R Z4145 u112 112),(R Z972 u148 148),(R Z972 u148 148)⟩,Z1725,(R (R Z2592 u113 113) u122 122),Z3372⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3868,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1003,Z4165,Z1003,Z1003⟩,Z1773,Z2651⟩,⟨⟨(R u65 Z396 65),Z3972,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1294 u154 154),(R u70 Z1949 70),Z2781⟩,⟨⟨Z569,Z4037,Z569,Z569⟩,Z1419,Z2214,Z2904⟩,⟨⟨Z873,Z4101,Z873,Z873⟩,Z1571,Z2382,(R u64 Z3172 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3921,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1099 70),Z1800,Z2667⟩,⟨⟨Z453,Z3989,Z453,Z453⟩,(R Z1348 u155 155),Z2005,Z2801⟩,⟨⟨(R Z656 u142 142),Z4053,(R Z656 u142 142),(R Z656 u142 142)⟩,Z1485,Z2233,(R u57 Z2928 57)⟩,⟨⟨Z902,Z4117,Z902,Z902⟩,Z1618,(R Z2430 u112 112),(R u64 Z3266 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3937,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1152 71),Z1840,Z2689⟩,⟨⟨Z490,Z4005,Z490,Z490⟩,Z1381,(R u57 Z2076 57),Z2833⟩,⟨⟨(R u71 Z723 71),(R Z4069 u112 112),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1517,Z2259,(R u57 Z3010 57)⟩,⟨⟨Z942,Z4133,Z942,Z942⟩,Z1693,(R Z2562 u178 178),(R u64 Z3282 64)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3956,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1210,(R Z1900 u69 69),Z2730⟩,⟨⟨Z526,Z4021,Z526,Z526⟩,Z1403,(R (R Z2164 u105 105) u122 122),Z2856⟩,⟨⟨Z792,Z4085,Z792,Z792⟩,Z1538,Z2332,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R Z976 u148 148),Z4149,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1733,(R Z2616 u179 179),Z3380⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3902,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1031,Z1778,Z2655⟩,⟨⟨Z421,Z3976,Z421,Z421⟩,Z1312,(R u7 Z1965 7),Z2785⟩,⟨⟨Z579,Z4041,Z579,Z579⟩,Z1425,(R Z2221 u123 123),(R Z2909 u128 128)⟩,⟨⟨Z880,(R Z4105 u112 112),Z880,Z880⟩,Z1579,Z2389,(R u125 Z3193 125)⟩⟩,⟨⟨⟨Z163,Z3925,Z163,Z163⟩,Z1105,(R Z1823 u164 164),Z2677⟩,⟨⟨Z460,Z3993,Z460,Z460⟩,Z1365,Z2035,Z2806⟩,⟨⟨(R u70 Z668 70),Z4057,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1492,Z2237,(R u57 Z2949 57)⟩,⟨⟨Z913,Z4121,Z913,Z913⟩,Z1634,(R u64 Z2438 64),(R u64 Z3270 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3944,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1158,Z1849,Z2693⟩,⟨⟨Z503,Z4009,Z503,Z503⟩,Z1385,(R u57 Z2083 57),Z2838⟩,⟨⟨(R u71 Z730 71),Z4073,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1522,Z2269,(R u57 Z3014 57)⟩,⟨⟨Z950,Z4137,Z950,Z950⟩,Z1704,(R Z2566 u178 178),Z3317⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3960,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u57 Z1223 57),Z1905,Z2755⟩,⟨⟨(R Z552 u140 140),Z4025,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1407,(R Z2169 u122 122),Z2863⟩,⟨⟨(R u65 Z824 65),Z4089,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1547,Z2341,(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨Z980,Z4153,Z980,Z980⟩,Z1743,Z2627,Z3390⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477955 ok2477955)
