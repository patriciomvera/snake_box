import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2438094 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3195149) (lf 155655) (lf 155655)) (node (lf 8412526037914533249156) (lf 119858981978166) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 9371806279240076607646) (lf 1859683)) (node (node (lf 1433759) (lf 3547567) (lf 1433759) (lf 1433759)) (lf 15906218155) (lf 14832771277) (lf 131407546245291)) (node (node (lf 48930482233365) (lf 57349) (lf 48930482233365) (lf 48930482233365)) (lf 1387141674136125476) (lf 8117540287063797563540) (lf 16040943823)) (node (node (lf 10805829787) (lf 11275477032) (lf 10805829787) (lf 10805829787)) (lf 68723839311931) (lf 139103053766861) (lf 8523833403))) (node (node (node (lf 1089541) (lf 3375385) (lf 1089541) (lf 1089541)) (node (lf 6715398561535624495238) (lf 116561118134336) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 6644392003) (lf 59930430972003)) (node (node (lf 5570256915) (lf 3391835) (lf 5570256915) (lf 5570256915)) (lf 7449468967) (lf 16040714443) (lf 59930565189709)) (node (node (lf 7969822190145161576596) (lf 12885991488) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 11437512784544503578646) (lf 53332287332377) (lf 141303419347177)) (node (node (lf 106113677910169) (lf 15302008932) (lf 106113677910169) (lf 106113677910169)) (lf 103916399665325) (lf 69825498701915) (lf 1153060609204256988))) (node (node (node (lf 1122313) (lf 3227943) (lf 1122313) (lf 1122313)) (node (lf 8560081976655523119240) (lf 125358956118106) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 8412670172895966150788) (lf 9003056068993060733092)) (node (node (lf 83418980732527781374738436) (lf 3391851) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 91882494649641645491191824) (lf 1728595) (lf 139104127639757)) (node (node (lf 120407194820755) (lf 1187975) (lf 120407194820755) (lf 120407194820755)) (lf 101717107974297) (lf 51133398278171) (lf 811059)) (node (node (lf 2886000675) (lf 123155503644696) (lf 2886000675) (lf 2886000675)) (lf 9298010295745849426076) (lf 140202699612367) (lf 140754602934462))) (node (node (node (lf 1679517) (lf 3473717) (lf 1679517) (lf 1679517)) (node (lf 102816082649251) (lf 139653681234026) (lf 102816082649251) (lf 102816082649251)) (lf 129207314784459) (lf 1908965)) (node (node (lf 10256524826167014998022) (lf 3449251) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 3557187619) (lf 1744981) (lf 69826572574827)) (node (node (lf 12684861595) (lf 14630838362) (lf 12684861595) (lf 12684861595)) (lf 105016045559979) (lf 68725718605909) (lf 1135041811574325428)) (node (node (lf 55528894275619) (lf 138549740404776) (lf 55528894275619) (lf 55528894275619)) (lf 140200686117051) (lf 141302345490653) (lf 1157564758318907584)))) (node (node (node (node (lf 548899) (lf 3326221) (lf 548899) (lf 548899)) (node (lf 10846892702916925472774) (lf 131953610063926) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 1441187619047604256) (lf 7181459491)) (node (node (lf 139273) (lf 3490127) (lf 139273) (lf 139273)) (lf 12684992677) (lf 15906611405) (lf 131407411962027)) (node (node (lf 88520954929301) (lf 1089553) (lf 88520954929301) (lf 88520954929301)) (lf 1387141674136010772) (lf 9003002018649834291348) (lf 17114718415)) (node (node (lf 10671579287) (lf 12215001142) (lf 10671579287) (lf 10671579287)) (lf 68723570860077) (lf 123709890928797) (lf 2072701))) (node (node (node (lf 565253) (lf 3195163) (lf 565253) (lf 565253)) (node (lf 57727649128487) (lf 128655746220096) (lf 57727649128487) (lf 57727649128487)) (lf 1613893) (lf 57731139018789)) (node (node (lf 12013723795) (lf 3375457) (lf 12013723795) (lf 12013723795)) (lf 12819243183) (lf 53331750412365) (lf 68727060930637)) (node (node (lf 1269787) (lf 14630821978) (lf 1269787) (lf 1269787)) (lf 105015777091735) (lf 15101272277) (lf 9445818464107210014928)) (node (node (lf 123705863938201) (lf 16107315312) (lf 123705863938201) (lf 123705863938201)) (lf 139100906021021) (lf 69825364451359) (lf 1139544861982818492))) (node (node (node (lf 237585) (lf 3162411) (lf 237585) (lf 237585)) (node (lf 1400875) (lf 139652607492186) (lf 1400875) (lf 1400875)) (lf 127557309071496) (lf 15973810402)) (node (node (lf 99516339626131) (lf 3285391) (lf 99516339626131) (lf 99516339626131)) (lf 132503030849705) (lf 6107586627) (lf 132507057823917)) (node (node (lf 981871590655615122) (lf 11275395112) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115288703145) (lf 122610379350171) (lf 2007251)) (node (node (lf 11208532131) (lf 138548666662936) (lf 11208532131) (lf 11208532131)) (lf 35738356244511) (lf 9371954918371161129118) (lf 141304359002337))) (node (node (node (lf 385041) (lf 3408183) (lf 385041) (lf 385041)) (lf 837765199746654370) (lf 129207314768067) (lf 1908905)) (node (node (lf 100615985504407) (lf 3391869) (lf 100615985504407) (lf 100615985504407)) (lf 3691405331) (lf 48933972254741) (lf 69826438324271)) (node (node (lf 14832378013) (lf 15301927012) (lf 14832378013) (lf 14832378013)) (lf 103916399583387) (lf 68725987057741) (lf 7986815065)) (node (node (lf 88255274378863047984037892) (lf 105565196386356) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 140200686117039) (lf 141302345490641) (lf 3195139)))) (node (node (node (node (lf 1597573) (lf 3260687) (lf 1597573) (lf 1597573)) (node (lf 11342766243) (lf 116560715481146) (lf 11342766243) (lf 11342766243)) (lf 106115557105825) (lf 15369789635)) (node (node (lf 1187977) (lf 3227987) (lf 1187977) (lf 1187977)) (lf 3288719403) (lf 7449747535) (lf 1071986469458690218)) (node (node (lf 101715631349911) (lf 11275378728) (lf 101715631349911) (lf 101715631349911)) (lf 6936804533563976614036) (lf 14967005335) (lf 62129856946281)) (node (node (lf 14966579351) (lf 12886089792) (lf 14966579351) (lf 14966579351)) (lf 68723839311917) (lf 139103053717661) (lf 14020088513050138345532))) (node (node (node (lf 1613957) (lf 3211553) (lf 1613957) (lf 1613957)) (node (lf 10920940892388331913224) (lf 119860995244116) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 14295802051) (lf 13134568224772871192612)) (node (node (lf 29138736029715) (lf 3309923) (lf 29138736029715) (lf 29138736029715)) (lf 16040452267) (lf 15101206735) (lf 110016382146554406048989228)) (node (node (lf 10404368998033204142098) (lf 15301910628) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105015642742935) (lf 15101272217) (lf 9445818464106941382832)) (node (node (lf 8264866511433774596240) (lf 17046839422) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 139101174472877) (lf 15101321423) (lf 14093884496544902529086))) (node (node (node (lf 9887797121271134814212) (lf 3309867) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10994520702001000833058) (lf 138553498501216) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1663051) (lf 15973810342)) (node (node (lf 117108525703317) (lf 3441009) (lf 117108525703317) (lf 117108525703317)) (lf 132504104607917) (lf 14698586323) (lf 139104127590573)) (node (node (lf 2214830107) (lf 12214919222) (lf 2214830107) (lf 2214830107)) (lf 864792845495992488) (lf 999920078253867210) (lf 1728691)) (node (node (lf 11476983971) (lf 102265856147496) (lf 11476983971) (lf 11476983971)) (lf 69823350956063) (lf 53332690018337) (lf 141304358772929))) (node (node (node (lf 647199) (lf 3391803) (lf 647199) (lf 647199)) (lf 7315234859) (lf 5436448843) (lf 1925227)) (node (node (lf 10671546515) (lf 3506557) (lf 10671546515) (lf 10671546515)) (lf 12148170899) (lf 12544200348022960848916) (lf 132507192090831)) (node (node (lf 8117414157133615939732) (lf 16107233392) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 102816351084699) (lf 105180088500219139439820828) (lf 7919698008)) (node (node (lf 125905692565667) (lf 125356405981236) (lf 125905692565667) (lf 125905692565667)) (lf 140200551866551) (lf 123709890896033) (lf 3449251)))) (node (node (node (node (lf 1335443) (lf 3227925) (lf 1335443) (lf 1335443)) (node (lf 100617059360931) (lf 128655343566906) (lf 100617059360931) (lf 100617059360931)) (lf 9445602264933595545760) (lf 1859747)) (node (node (lf 1543675923) (lf 3424597) (lf 1543675923) (lf 1543675923)) (lf 3154468903) (lf 14027448523) (lf 1941613)) (node (node (lf 101715094446217) (lf 12214902838) (lf 101715094446217) (lf 101715094446217)) (lf 9002857884217955877012) (lf 14899937430) (lf 132507192107217)) (node (node (lf 35736342732825) (lf 14630920282) (lf 35736342732825) (lf 35736342732825)) (lf 106115557187765) (lf 9298167940976811278492) (lf 141304224653533))) (node (node (node (lf 581639) (lf 3227941) (lf 581639) (lf 581639)) (node (lf 97318121808009) (lf 131955623329876) (lf 97318121808009) (lf 97318121808009)) (lf 14295867589) (lf 130307497435301)) (node (node (lf 29139004497941) (lf 3424613) (lf 29139004497941) (lf 29139004497941)) (lf 1450033) (lf 16174948557) (lf 132507057873069)) (node (node (lf 102814874558611) (lf 16107217008) (lf 102814874558611) (lf 102814874558611)) (lf 855785096552431766) (lf 14564368537) (lf 974931)) (node (node (lf 1335331) (lf 102264782405656) (lf 1335331) (lf 1335331)) (lf 7084401006900703232156) (lf 140202833862815) (lf 141304358756543))) (node (node (node (lf 1286277) (lf 3309873) (lf 1286277) (lf 1286277)) (node (lf 129204361732267) (lf 138553766936676) (lf 129204361732267) (lf 129204361732267)) (lf 113813212455107) (lf 62129454227497)) (node (node (lf 7822122132367603810436) (lf 3424627) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 8855301943827497320592) (lf 1728707) (lf 9298240007368015970476)) (node (node (lf 6241394717) (lf 12886007872) (lf 6241394717) (lf 6241394717)) (lf 1531963) (lf 999919527894007962) (lf 16980549813)) (node (node (lf 15235113123) (lf 123156577386536) (lf 15235113123) (lf 15235113123)) (lf 69823216672799) (lf 12986944728738600452128) (lf 141303419248833))) (node (node (node (lf 1695889) (lf 3375425) (lf 1695889) (lf 1695889)) (lf 90673421238059478307651620) (lf 13758980293) (lf 58830516477995)) (node (node (lf 1253401) (lf 3408255) (lf 1253401) (lf 1253401)) (lf 12550824099) (lf 134704738771093) (lf 16175194287)) (node (node (lf 6375612447) (lf 17046757502) (lf 6375612447) (lf 6375612447)) (lf 846779546229620890) (lf 123709890977949) (lf 8389615707)) (node (node (lf 125906229469349) (lf 139650057355316) (lf 125906229469349) (lf 125906229469349)) (lf 140200551833759) (lf 9445746397716005191840) (lf 3383707))))) (node (node (node (node (node (lf 286727) (lf 3244301) (lf 286727) (lf 286727)) (node (lf 8412526040113556504708) (lf 123157516910646) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1581121) (lf 7181475939)) (node (node (lf 1695903) (lf 3342661) (lf 1695903) (lf 1695903)) (lf 11879686309) (lf 15906513101) (lf 130307900334251)) (node (node (lf 10330320810210796666888) (lf 1105925) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1387141674136125460) (lf 9003002018649834406036) (lf 16040943791)) (node (node (lf 10805829783) (lf 12080021521) (lf 10805829783) (lf 10805829783)) (lf 33539064504365) (lf 139103053766813) (lf 8255266907))) (node (node (node (lf 73733) (lf 3408153) (lf 73733) (lf 73733)) (node (lf 1384489) (lf 119859653066816) (lf 1384489) (lf 1384489)) (lf 13624713411) (lf 57731139264549)) (node (node (lf 10134659219) (lf 3277149) (lf 10134659219) (lf 10134659219)) (lf 7449600047) (lf 16040845519) (lf 68726792478797)) (node (node (lf 7969822186296669536392) (lf 14227767301) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11437512780695877238806) (lf 5973385241) (lf 132507057856689)) (node (node (lf 123705863954585) (lf 15704342545) (lf 123705863954585) (lf 123705863954585)) (lf 103916399665309) (lf 69825498701903) (lf 1153060609204256956))) (node (node (node (lf 9739988966106397196292) (lf 3326247) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8560118005452542083208) (lf 128657491050586) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 179225160597510) (lf 9003074083391570215076)) (node (node (lf 86321931657363) (lf 3457387) (lf 86321931657363) (lf 86321931657363)) (lf 106114751783085) (lf 6107603027) (lf 139104127639725)) (node (node (lf 120409073901723) (lf 10200743943) (lf 120409073901723) (lf 120409073901723)) (lf 106115288719529) (lf 104576584825608357357961290) (lf 679987)) (node (node (lf 3422871587) (lf 125354526933016) (lf 3422871587) (lf 3422871587)) (lf 9298023808193998979228) (lf 140202699612319) (lf 1153061708313116862))) (node (node (node (lf 1679533) (lf 3506485) (lf 1679533) (lf 1679533)) (node (lf 129204361715875) (lf 138554572243056) (lf 129204361715875) (lf 129204361715875)) (lf 120410416439491) (lf 15638241449)) (node (node (lf 87421443301523) (lf 3187075) (lf 87421443301523) (lf 87421443301523)) (lf 3557187603) (lf 48933972369429) (lf 69826572574799)) (node (node (lf 14832345243) (lf 15033171975) (lf 14832345243) (lf 14832345243)) (lf 105016045559963) (lf 68725718605901) (lf 1040503)) (node (node (lf 29140078370853) (lf 139649252048936) (lf 29140078370853) (lf 29140078370853)) (lf 106115691372719) (lf 123710025212065) (lf 1157563658807279808)))) (node (node (node (node (lf 9518817198302440767492) (lf 3162383) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 10846928735012479320070) (lf 138550679928886) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 1441187618913386528) (lf 13060772240729089523746)) (node (node (lf 270353) (lf 3178833) (lf 270353) (lf 270353)) (lf 15906218149) (lf 8707854109071898132676) (lf 131407411765419)) (node (node (lf 84122774184073) (lf 1187973) (lf 84122774184073) (lf 84122774184073)) (lf 103915996881045) (lf 14967054547) (lf 17114718383)) (node (node (lf 12819095707) (lf 12482723857) (lf 12819095707) (lf 12819095707)) (lf 68723570860061) (lf 139103322218701) (lf 1711436586065690716))) (node (node (node (lf 1122437) (lf 3244315) (lf 1122437) (lf 1122437)) (node (lf 57727649128485) (lf 131954281152576) (lf 57727649128485) (lf 57727649128485)) (lf 55531042086981) (lf 13134568226422340206660)) (node (node (lf 14161240211) (lf 3408225) (lf 14161240211) (lf 14161240211)) (lf 16040468655) (lf 12396644407632502292496) (lf 68727060930605)) (node (node (lf 50031738724379) (lf 15033171973) (lf 50031738724379) (lf 50031738724379)) (lf 105015642841255) (lf 1777877) (lf 9445818464107210014896)) (node (node (lf 123708011454621) (lf 16912449553) (lf 123708011454621) (lf 123708011454621)) (lf 106115557138605) (lf 12913153249393756454942) (lf 9445872510601273245884))) (node (node (node (lf 368657) (lf 3195179) (lf 368657) (lf 368657)) (node (lf 58827026571307) (lf 125359358771296) (lf 58827026571307) (lf 58827026571307)) (lf 127557845942408) (lf 130857454813350)) (node (node (lf 117108525670547) (lf 3342703) (lf 117108525670547) (lf 117108525670547)) (lf 132504104607919) (lf 6107586579) (lf 139104396091597)) (node (node (lf 981886983952629915) (lf 12080021511) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115288703129) (lf 121510733439179) (lf 2007219)) (node (node (lf 11476967587) (lf 139648178307096) (lf 11476967587) (lf 11476967587)) (lf 69823350956091) (lf 1843297) (lf 141304359002305))) (node (node (node (lf 647185) (lf 3424567) (lf 647185) (lf 647185)) (lf 1053937981860438178) (lf 981897982156300482) (lf 16175145189)) (node (node (lf 10671562903) (lf 3416479) (lf 10671562903) (lf 10671562903)) (lf 12282405043) (lf 12544200349672429731908) (lf 13503521126143666798638)) (node (node (lf 12684861589) (lf 15704342535) (lf 12684861589) (lf 12684861589)) (lf 105015911276715) (lf 68725987057693) (lf 7919698008)) (node (node (lf 99517145063587) (lf 116560312827956) (lf 99517145063587) (lf 99517145063587)) (lf 140200686117023) (lf 123710025113761) (lf 3219847)))) (node (node (node (node (lf 1204359) (lf 3293455) (lf 1204359) (lf 1204359)) (node (lf 100617059377319) (lf 119859250413626) (lf 100617059377319) (lf 100617059377319)) (lf 141300197728417) (lf 15369789603)) (node (node (lf 1319057) (lf 3277139) (lf 1319057) (lf 1319057)) (lf 3288719399) (lf 7449731147) (lf 1071986469458493610)) (node (node (lf 101715094462601) (lf 12080021509) (lf 101715094462601) (lf 101715094462601)) (lf 9002857885867424759972) (lf 14899937490) (lf 13577312605488510992464)) (node (node (lf 14966841503) (lf 14227767313) (lf 14966841503) (lf 14966841503)) (lf 68723839311901) (lf 9298167940976811344076) (lf 1711436585126035516))) (node (node (node (lf 73735) (lf 3277089) (lf 73735) (lf 73735)) (node (lf 101716168335525) (lf 123159530176596) (lf 101716168335525) (lf 101716168335525)) (lf 15369543875) (lf 128108474425509)) (node (node (lf 46730922074131) (lf 3342691) (lf 46730922074131) (lf 46730922074131)) (lf 12819226791) (lf 16174948559) (lf 132507057873125)) (node (node (lf 87421711769747) (lf 15704342533) (lf 87421711769747) (lf 87421711769747)) (lf 855785096552530086) (lf 1777817) (lf 9445818463007429755056)) (node (node (lf 8265006124671624773776) (lf 92369177608216) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 139101174472861) (lf 17114603743) (lf 14093884496544902398014))) (node (node (node (lf 1286289) (lf 3522861) (lf 1286289) (lf 1286289)) (node (lf 10994736874783114616866) (lf 139653010145376) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 58829979623499) (lf 15973761190)) (node (node (lf 117110136316053) (lf 3482023) (lf 117110136316053) (lf 117110136316053)) (lf 132504104607913) (lf 14295916739) (lf 9298240007368016167116)) (node (node (lf 1946378261) (lf 12482723847) (lf 1946378261) (lf 1946378261)) (lf 833265998702641304) (lf 999920078253867162) (lf 134155586912434)) (node (node (lf 12013854883) (lf 105564391079976) (lf 12013854883) (lf 12013854883)) (lf 69823216705591) (lf 53332555800657) (lf 141304224686305))) (node (node (node (lf 9961593105864873607174) (lf 3440955) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3288703013) (lf 7315628109) (lf 59930565173323)) (node (node (lf 12282159251) (lf 3539325) (lf 12282159251) (lf 12282159251)) (lf 12550856883) (lf 121510330785941) (lf 132507192090799)) (node (node (lf 1302559) (lf 16912449543) (lf 1302559) (lf 1302559)) (lf 855787295844221098) (lf 123709890978005) (lf 852056)) (node (node (lf 125906229436579) (lf 128654940913716) (lf 125906229436579) (lf 125906229436579)) (lf 140200551866543) (lf 141302345441489) (lf 3482023)))) (node (node (node (node (lf 1597587) (lf 3277077) (lf 1597587) (lf 1597587)) (node (lf 11745419427) (lf 131953878499386) (lf 11745419427) (lf 11745419427)) (lf 9445602264933595480224) (lf 15772442819)) (node (node (lf 1812111379) (lf 3490133) (lf 1812111379) (lf 1812111379)) (lf 4228243499) (lf 14966989007) (lf 62129722712165)) (node (node (lf 119309428007061) (lf 12482723845) (lf 119309428007061) (lf 119309428007061)) (lf 9002857885867424645268) (lf 14899888278) (lf 132507192107185)) (node (node (lf 53330676293657) (lf 15033171985) (lf 53330676293657) (lf 53330676293657)) (lf 106115557187757) (lf 9298154428528259072156) (lf 141304224522429))) (node (node (node (lf 1122439) (lf 3309861) (lf 1122439) (lf 1122439)) (node (lf 101716168319113) (lf 138552693194836) (lf 101716168319113) (lf 101716168319113)) (lf 15369609413) (lf 9003074085041039229124)) (node (node (lf 46731190542357) (lf 3457381) (lf 46731190542357) (lf 46731190542357)) (lf 26941189365801) (lf 132506252353741) (lf 139104127639781)) (node (node (lf 120407060603027) (lf 16912523388) (lf 120407060603027) (lf 120407060603027)) (lf 855784546461073558) (lf 15101272217) (lf 974899)) (node (node (lf 2617548835) (lf 105563317338136) (lf 2617548835) (lf 2617548835)) (lf 9298023808194401697964) (lf 14967070927) (lf 140203773386943))) (node (node (node (lf 1417349) (lf 3375413) (lf 1417349) (lf 1417349)) (node (lf 102815948431523) (lf 139653278580836) (lf 102815948431523) (lf 102815948431523)) (lf 120410416455883) (lf 7047258153)) (node (node (lf 7822230220957683957892) (lf 3506547) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1466419) (lf 1728659) (lf 9298226494919463764140)) (node (node (lf 6241361941) (lf 14227767303) (lf 6241361941) (lf 6241361941)) (lf 94905178124558541550665770) (lf 1810525) (lf 16443547861)) (node (node (lf 8338730055520019054755) (lf 125355600674856) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 106115691405495) (lf 12986944728738332016672) (lf 1157564759124345056))) (node (node (node (lf 1302663) (lf 3408193) (lf 1302663) (lf 1302663)) (lf 11879686315) (lf 14832738507) (lf 109412288176133265261609034)) (node (node (lf 18143619768341) (lf 3441023) (lf 18143619768341) (lf 18143619768341)) (lf 12550824083) (lf 121510330671253) (lf 140203907735759)) (node (node (lf 4228112411) (lf 10200743953) (lf 4228112411) (lf 4228112411)) (lf 855786745484361882) (lf 121510733455565) (lf 8389615675)) (node (node (lf 125906229502117) (lf 102266795671606) (lf 125906229502117) (lf 125906229502117)) (lf 7084410014100092207262) (lf 9445746397716005126304) (lf 3227913))))) (node (node (node (node (node (lf 286739) (lf 3260685) (lf 286739) (lf 286739)) (node (lf 8412526040113757855876) (lf 125356540198966) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1441187619047702576) (lf 6778806307)) (node (node (lf 1695919) (lf 3211591) (lf 1695919) (lf 1695919)) (lf 12685025453) (lf 14832738501) (lf 130307900137643)) (node (node (lf 10330573015638421454868) (lf 1089543) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 1387137825643986964) (lf 9002984002601856041108) (lf 140203773485263)) (node (node (lf 12819112095) (lf 12080783412) (lf 12819112095) (lf 12819112095)) (lf 33539064504349) (lf 123709890928845) (lf 8255266875))) (node (node (node (lf 172037) (lf 3424537) (lf 172037) (lf 172037)) (node (lf 26940786663461) (lf 123158187999296) (lf 26940786663461) (lf 26940786663461)) (lf 15235326147) (lf 59930162520101)) (node (node (lf 10403094675) (lf 3318163) (lf 10403094675) (lf 10403094675)) (lf 11879702699) (lf 1071978771065200842) (lf 68726792478765)) (node (node (lf 7969822190145161576584) (lf 14228168788) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11437512784544503480342) (lf 6510288921) (lf 141303419347121)) (node (node (lf 123708011454623) (lf 15704662122) (lf 123708011454623) (lf 123708011454623)) (lf 139100906021045) (lf 69825498701855) (lf 1153060609204125884))) (node (node (node (lf 11342651529) (lf 3408169) (lf 11342651529) (lf 11342651529)) (node (lf 8560118009301034123400) (lf 131956025983066) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 127557846040772) (lf 9003074085041038983332)) (node (node (lf 99516071190675) (lf 3309933) (lf 99516071190675) (lf 99516071190675)) (lf 132503030849709) (lf 5704933443) (lf 139104396091621)) (node (node (lf 120409073868947) (lf 10201653272) (lf 120409073868947) (lf 120409073868947)) (lf 106115288719513) (lf 104576584825608357357961242) (lf 13651140118577370775602)) (node (node (lf 6644097059) (lf 128653061865496) (lf 6644097059) (lf 6644097059)) (lf 1564735) (lf 17114587343) (lf 140203706269886))) (node (node (node (lf 918828892453732484) (lf 3522869) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129205167055019) (lf 139654083887216) (lf 129205167055019) (lf 129205167055019)) (lf 129206509461699) (lf 1974505)) (node (node (lf 100615582834835) (lf 3219847) (lf 100615582834835) (lf 100615582834835)) (lf 3959873587) (lf 51132995624981) (lf 69826572574767)) (node (node (lf 10805813397) (lf 15033491552) (lf 10805813397) (lf 10805813397)) (lf 103916399648939) (lf 68725718605853) (lf 974903)) (node (node (lf 55528894308389) (lf 100067638165556) (lf 55528894308389) (lf 55528894308389)) (lf 106115691372703) (lf 141302345490649) (lf 3162371)))) (node (node (node (node (lf 1204357) (lf 3211535) (lf 1204357) (lf 1204357)) (node (lf 96218610196643) (lf 139650191573046) (lf 96218610196643) (lf 96218610196643)) (lf 106115691323553) (lf 1876195)) (node (node (lf 401425) (lf 3211601) (lf 401425) (lf 401425)) (lf 15906349229) (lf 5436465227) (lf 129207851638955)) (node (node (lf 101715094462613) (lf 10201636888) (lf 101715094462613) (lf 101715094462613)) (lf 134702859460773) (lf 14564352151) (lf 9372026984762365821102)) (node (node (lf 14966579355) (lf 12483436602) (lf 14966579355) (lf 14966579355)) (lf 35738221977645) (lf 139103322218653) (lf 1711436586065690684))) (node (node (node (lf 1220741) (lf 3277083) (lf 1220741) (lf 1220741)) (node (lf 10920688686960707141640) (lf 138551351017536) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 11953940565910645915652) (lf 13134568226422340206628)) (node (node (lf 7748434236364146507923) (lf 3490145) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11745452199) (lf 12396716465226540220432) (lf 68726792429645)) (node (node (lf 50031738740763) (lf 15033475168) (lf 50031738740763) (lf 50031738740763)) (lf 105015642841239) (lf 14564368537) (lf 8892402629997261095088)) (node (node (lf 123708011454617) (lf 16912621692) (lf 123708011454617) (lf 123708011454617)) (lf 106115557138589) (lf 15101321435) (lf 2089087))) (node (node (node (lf 630801) (lf 3244331) (lf 630801) (lf 630801)) (node (lf 58827831877675) (lf 128657893703776) (lf 58827831877675) (lf 58827831877675)) (lf 127557846040712) (lf 130857454813350)) (node (node (lf 117110136283283) (lf 3375473) (lf 117110136283283) (lf 117110136283283)) (lf 106114751766697) (lf 12470404363979179180050) (lf 139104396091565)) (node (node (lf 981886983818403986) (lf 12080701492) (lf 981886983818403986) (lf 981886983818403986)) (lf 101716973658265) (lf 121510733439131) (lf 1859795)) (node (node (lf 12013838499) (lf 98967321215016) (lf 12013838499) (lf 12013838499)) (lf 69823350956087) (lf 53332690051161) (lf 141304358904033))) (node (node (node (lf 253959) (lf 3522871) (lf 253959) (lf 253959)) (lf 1417261) (lf 1053955576194228418) (lf 15638241449)) (node (node (lf 12282175639) (lf 3441021) (lf 12282175639) (lf 12282175639)) (lf 12550840499) (lf 12544200349672429731860) (lf 16175194347)) (node (node (lf 14832345237) (lf 15704580202) (lf 14832345237) (lf 14832345237)) (lf 105015911276699) (lf 68725718556749) (lf 966760)) (node (node (lf 125905424130211) (lf 119858847760436) (lf 125905424130211) (lf 125905424130211)) (lf 105015911309487) (lf 141302345490593) (lf 3227907)))) (node (node (node (node (lf 1335431) (lf 3326223) (lf 1335431) (lf 1335431)) (node (lf 11745435815) (lf 123157785346106) (lf 11745435815) (lf 11745435815)) (lf 7121298999747529801888) (lf 1925347)) (node (node (lf 1450129) (lf 3375445) (lf 1450129) (lf 1450129)) (lf 4228259887) (lf 7449862223) (lf 1062978719843958954)) (node (node (lf 88520954912905) (lf 12080685108) (lf 88520954912905) (lf 88520954912905)) (lf 9002857885867424759956) (lf 122060287918230) (lf 13577312605488510992432)) (node (node (lf 8191210140627843104918) (lf 14228267092) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570810925) (lf 8265136760400524181660) (lf 141304224719085))) (node (node (node (lf 188423) (lf 3293473) (lf 188423) (lf 188423)) (node (lf 92919941079177) (lf 125358553464916) (lf 92919941079177) (lf 92919941079177)) (lf 125907840311491) (lf 125909316706469)) (node (node (lf 29139004465171) (lf 3375461) (lf 29139004465171) (lf 29139004465171)) (lf 16040452263) (lf 132506252353743) (lf 139104396091627)) (node (node (lf 102815008792731) (lf 15704563818) (lf 102815008792731) (lf 102815008792731)) (lf 855785096552530070) (lf 15101272277) (lf 1007735)) (node (node (lf 8265006124671624741008) (lf 98966247473176) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 139100905971885) (lf 15101321375) (lf 141304358887647))) (node (node (node (lf 1417361) (lf 3178801) (lf 1417361) (lf 1417361)) (node (lf 96218878664867) (lf 128658162139236) (lf 96218878664867) (lf 96218878664867)) (lf 58829979639883) (lf 1908841)) (node (node (lf 117110136348821) (lf 3359091) (lf 117110136348821) (lf 117110136348821)) (lf 7084346957107568115856) (lf 14295916691) (lf 9298240007368016167084)) (node (node (lf 6241361947) (lf 12483354682) (lf 6241361947) (lf 6241361947)) (lf 864792845495894168) (lf 999920078253801626) (lf 16980549861)) (node (node (lf 15235080355) (lf 116559507521576) (lf 15235080355) (lf 15235080355)) (lf 69823216705583) (lf 53332555800609) (lf 141304224686273))) (node (node (node (lf 1302673) (lf 3522875) (lf 1302673) (lf 1302673)) (lf 7315267629) (lf 100344827939109294114947140) (lf 59930565173291)) (node (node (lf 12282224791) (lf 3359103) (lf 12282224791) (lf 12282224791)) (lf 12282388643) (lf 134705007239381) (lf 17114734831)) (node (node (lf 2214846491) (lf 16912539772) (lf 2214846491) (lf 2214846491)) (lf 855787295844221082) (lf 123709890977997) (lf 8523849851)) (node (node (lf 99517413531813) (lf 131953475846196) (lf 99517413531813) (lf 99517413531813)) (lf 140200551866527) (lf 9445746397716005191888) (lf 3514795)))) (node (node (node (node (lf 1597603) (lf 3293461) (lf 1597603) (lf 1597603)) (node (lf 12282290339) (lf 138550948364346) (lf 12282290339) (lf 12282290339)) (lf 9445602264933327044768) (lf 15772442787)) (node (node (lf 3422724115) (lf 3178841) (lf 3422724115) (lf 3422724115)) (lf 7449468971) (lf 16040730831) (lf 68727060930667)) (node (node (lf 6789122479188201341064) (lf 12483338298) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1499191) (lf 1777753) (lf 141303419363537)) (node (node (lf 87045020344130017658339344) (lf 15033573472) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115557187741) (lf 9298167940976408625308) (lf 139104664527069))) (node (node (node (lf 1237127) (lf 3162407) (lf 1237127) (lf 1237127)) (node (lf 6789194545579406164104) (lf 139652204838996) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 15369674949) (lf 9003074085041039229092)) (node (node (lf 46732801155093) (lf 3539301) (lf 46732801155093) (lf 46732801155093)) (lf 62126769446953) (lf 16175079633) (lf 130307900350669)) (node (node (lf 120409073885339) (lf 17046683653) (lf 120409073885339) (lf 120409073885339)) (lf 106115288719541) (lf 1794139) (lf 1007699)) (node (node (lf 2885984291) (lf 116558433779736) (lf 2885984291) (lf 2885984291)) (lf 9298023808194401697948) (lf 17114587355) (lf 140754603065566))) (node (node (node (lf 1679493) (lf 3391797) (lf 1679493) (lf 1679493)) (node (lf 129204227498147) (lf 131957099724906) (lf 129204227498147) (lf 129204227498147)) (lf 129206509478091) (lf 7584161833)) (node (node (lf 7822230220957885309060) (lf 3539315) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 3691421747) (lf 14698569923) (lf 9298240007367613317292)) (node (node (lf 10805813403) (lf 14228185172) (lf 10805813403) (lf 10805813403)) (lf 94905178124558541550665754) (lf 53332555817045) (lf 16443547829)) (node (node (lf 1351717) (lf 128654135607336) (lf 1351717) (lf 1351717)) (lf 106115691405487) (lf 123710025212121) (lf 1157564759124345024))) (node (node (node (lf 1433735) (lf 3440961) (lf 1433735) (lf 1433735)) (lf 11611234469) (lf 15906480331) (lf 109412288176133265261609002)) (node (node (lf 48929945346069) (lf 3506559) (lf 48929945346069) (lf 48929945346069)) (lf 6863008549520194945170) (lf 134704470204565) (lf 140203907735727)) (node (node (lf 6375596059) (lf 10201735192) (lf 6375596059) (lf 6375596059)) (lf 1548349) (lf 139103053766869) (lf 8523833451)) (node (node (lf 6641602578041397330052) (lf 105565330604086) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 9371810785588751483038) (lf 9445746397715736690848) (lf 3293449))))) (node (node (node (node (node (lf 548883) (lf 3293453) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 128655075131446) (lf 1368103) (lf 1368103)) (lf 1441187619047702560) (lf 7181459523)) (node (node (lf 927837191354318982) (lf 3457357) (lf 927837191354318982) (lf 927837191354318982)) (lf 15906250925) (lf 15906480325) (lf 131407411962059)) (node (node (lf 10330573015638421454856) (lf 1106053) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 11363464594523139899412) (lf 9003002017000365523092) (lf 140203773485231)) (node (node (lf 14966595743) (lf 12214255633) (lf 14966595743) (lf 14966595743)) (lf 68723570860085) (lf 139103322218709) (lf 8255135803))) (node (node (node (lf 303109) (lf 3162395) (lf 303109) (lf 303109)) (node (lf 57727112241189) (lf 125357211287616) (lf 57727112241189) (lf 57727112241189)) (lf 1017928978064244931) (lf 59930430971941)) (node (node (lf 10403111059) (lf 3342687) (lf 10403111059) (lf 10403111059)) (lf 11879702695) (lf 1712209) (lf 68727060930661)) (node (node (lf 7969822190145161560200) (lf 14630469637) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 105015777091751) (lf 1549291054346960920) (lf 132507057660081)) (node (node (lf 106113677893785) (lf 16107044881) (lf 106113677893785) (lf 106113677893785)) (lf 139100906021037) (lf 69825364451407) (lf 1153060608667254972))) (node (node (node (lf 6198790635083801870468) (lf 3457321) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8560118009301034107016) (lf 138553095848026) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 118761216049288) (lf 16040927399)) (node (node (lf 117108257235091) (lf 3342701) (lf 117108257235091) (lf 117108257235091)) (lf 106114751783081) (lf 5704933395) (lf 132507057823949)) (node (node (lf 837756402579759250) (lf 11274616839) (lf 837756402579759250) (lf 837756402579759250)) (lf 101717107875993) (lf 122610379350219) (lf 2007267)) (node (node (lf 6644129827) (lf 131951596797976) (lf 6644129827) (lf 6644129827)) (lf 35738356244535) (lf 17114587295) (lf 141304359002353))) (node (node (node (lf 253969) (lf 3359031) (lf 253969) (lf 253969)) (node (lf 129205167022243) (lf 139654889193596) (lf 129205167022243) (lf 129205167022243)) (lf 129207314800843) (lf 16175145129)) (node (node (lf 10268893331) (lf 3375485) (lf 10268893331) (lf 10268893331)) (lf 3691405347) (lf 51133264076821) (lf 69826438324303)) (node (node (lf 12684894365) (lf 15301640199) (lf 12684894365) (lf 12684894365)) (lf 103916399648923) (lf 68725987057749) (lf 8523800631)) (node (node (lf 55528894341157) (lf 102266661453876) (lf 55528894341157) (lf 55528894341157)) (lf 140200686117047) (lf 123710025179297) (lf 3187075)))) (node (node (node (node (lf 1335429) (lf 3244303) (lf 1335429) (lf 1335429)) (node (lf 100616656707747) (lf 105565599039546) (lf 100616656707747) (lf 100616656707747)) (lf 141300197744817) (lf 15772459235)) (node (node (lf 663569) (lf 3342673) (lf 663569) (lf 663569)) (lf 8707709976289488486564) (lf 6376005711) (lf 1071986469458690250)) (node (node (lf 88520954929289) (lf 11274616837) (lf 88520954929289) (lf 88520954929289)) (lf 134702322458773) (lf 14967054487) (lf 1974385)) (node (node (lf 12819095703) (lf 12885426193) (lf 12819095703) (lf 12819095703)) (lf 68723839311925) (lf 139103053717709) (lf 1711436586065559612))) (node (node (node (lf 1351813) (lf 3178785) (lf 1351813) (lf 1351813)) (node (lf 10920940892388331929636) (lf 139650862661696) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 13758931139) (lf 13134550210374361710628)) (node (node (lf 1220629) (lf 3514795) (lf 1220629) (lf 1220629)) (lf 12819226795) (lf 132505178595533) (lf 68726792429613)) (node (node (lf 50031738707987) (lf 15301640197) (lf 50031738707987) (lf 50031738707987)) (lf 100617327796375) (lf 1843417) (lf 9445818464107209818288)) (node (node (lf 7084274890716363292816) (lf 17046683665) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 139101174472885) (lf 123710025195679) (lf 14093884496544902529118))) (node (node (node (lf 630813) (lf 3260715) (lf 630813) (lf 630813)) (node (lf 58827831861283) (lf 131956428636256) (lf 58827831861283) (lf 58827831861283)) (lf 1044953874766004360) (lf 15571108006)) (node (node (lf 99516339658901) (lf 3408241) (lf 99516339658901) (lf 99516339658901)) (lf 132503030833321) (lf 1745107) (lf 139104127590605)) (node (node (lf 981886983952621714) (lf 12214255623) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115288604825) (lf 121510733373595) (lf 1859763)) (node (node (lf 15235063971) (lf 100066832859176) (lf 15235063971) (lf 15235063971)) (lf 69823350956079) (lf 53332690018385) (lf 141304358904001))) (node (node (node (lf 385055) (lf 3359035) (lf 385055) (lf 385055)) (lf 3020251173) (lf 1053962173398221003) (lf 16175145129)) (node (node (lf 100615985488019) (lf 3473789) (lf 100615985488019) (lf 100615985488019)) (lf 12148170915) (lf 12544182333624451366932) (lf 140203907735787)) (node (node (lf 14832607389) (lf 16107044871) (lf 14832607389) (lf 14832607389)) (lf 105015911211163) (lf 68725718556701) (lf 966744)) (node (node (lf 99517413499043) (lf 123157382692916) (lf 99517413499043) (lf 99517413499043)) (lf 105015911309471) (lf 141302345474265) (lf 3350935)))) (node (node (node (node (lf 1597575) (lf 3178773) (lf 1597575) (lf 1597575)) (node (lf 12282306727) (lf 125356808634426) (lf 12282306727) (lf 12282306727)) (lf 9445602264933595545776) (lf 1859779)) (node (node (lf 1712273) (lf 3391829) (lf 1712273) (lf 1712273)) (lf 7449485359) (lf 100949364644900102929465414) (lf 1071985919098699946)) (node (node (lf 119307817394325) (lf 12214255621) (lf 119307817394325) (lf 119307817394325)) (lf 9002839869819446395028) (lf 14497235094) (lf 141303419363565)) (node (node (lf 1318945) (lf 14630469649) (lf 1318945) (lf 1318945)) (lf 68723570810909) (lf 9298167940976811344028) (lf 141304224719069))) (node (node (node (lf 319495) (lf 3178789) (lf 319495) (lf 319495)) (node (lf 101716168335497) (lf 128657088397396) (lf 101716168335497) (lf 101716168335497)) (lf 125908377182403) (lf 134706081079493)) (node (node (lf 46732801122323) (lf 3391845) (lf 46732801122323) (lf 46732801122323)) (lf 16040583343) (lf 15101206733) (lf 132507057873101)) (node (node (lf 120407194837147) (lf 16107044869) (lf 120407194837147) (lf 120407194837147)) (lf 828762948696850582) (lf 123709622493337) (lf 974947)) (node (node (lf 8265006124671490523280) (lf 100065759117336) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 139100905971869) (lf 140202833862863) (lf 141304358887615))) (node (node (node (lf 1679505) (lf 3211569) (lf 1679505) (lf 1679505)) (node (lf 102816082665643) (lf 131956697071716) (lf 102816082665643) (lf 102816082665643)) (lf 58829979607107) (lf 7584161893)) (node (node (lf 6641530511650192507012) (lf 3391859) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 8855234388183685070992) (lf 1794259) (lf 8855504637150434525356)) (node (node (lf 2214830101) (lf 12885426183) (lf 2214830101) (lf 2214830101)) (lf 864792845361676440) (lf 990912328639266970) (lf 16980549845)) (node (node (lf 12013887651) (lf 119858042454056) (lf 12013887651) (lf 12013887651)) (lf 69823216705567) (lf 12986944728738600517664) (lf 141304224555201))) (node (node (node (lf 1433745) (lf 3350935) (lf 1433745) (lf 1433745)) (lf 7315234853) (lf 14027432139) (lf 61030076801067)) (node (node (lf 6715326495144419672198) (lf 3383707) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12282388627) (lf 119311307415701) (lf 16175194319)) (node (node (lf 4228128799) (lf 17046683655) (lf 4228128799) (lf 4228128799)) (lf 855787295844155546) (lf 139103322218715) (lf 8389615723)) (node (node (lf 125905692598437) (lf 138550545711156) (lf 125905692598437) (lf 125905692598437)) (lf 140200551833775) (lf 8302034753247350751392) (lf 3547567)))) (node (node (node (node (lf 873787397950718084) (lf 3227927) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12282355879) (lf 139650460008506) (lf 12282355879) (lf 12282355879)) (lf 9445602263833815416992) (lf 1876069)) (node (node (lf 5570207763) (lf 3359067) (lf 5570207763) (lf 5570207763)) (lf 4228243495) (lf 14966972619) (lf 68726792478821)) (node (node (lf 7969714099905612644488) (lf 12885426181) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11437512784544503578662) (lf 6510288981) (lf 141303419363505)) (node (node (lf 87046200935750735069642768) (lf 15301640209) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 139101174472891) (lf 1826911) (lf 139104127525053))) (node (node (node (lf 1368199) (lf 3211559) (lf 1368199) (lf 1368199)) (node (lf 8560118009301034123428) (lf 123159932829786) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 125908377247941) (lf 8707908163813707907236)) (node (node (lf 46732801187861) (lf 3359083) (lf 46732801187861) (lf 46732801187861)) (lf 91882494582086001678942224) (lf 8855446076609906966672) (lf 130307900350637)) (node (node (lf 102815008776339) (lf 17046741118) (lf 102815008776339) (lf 102815008776339)) (lf 101717107974313) (lf 52233044189211) (lf 1007667)) (node (node (lf 6644080675) (lf 119856968712216) (lf 6644080675) (lf 6644080675)) (lf 9298023808194401632412) (lf 14967070879) (lf 140754603065534))) (node (node (node (lf 1417373) (lf 3424565) (lf 1417373) (lf 1417373)) (node (lf 129205167038635) (lf 138554169589866) (lf 129205167038635) (lf 129205167038635)) (lf 129206375243971) (lf 16175145189)) (node (node (lf 1237015) (lf 3252619) (lf 1237015) (lf 1237015)) (lf 3959857203) (lf 14698569875) (lf 1957999)) (node (node (lf 10537361557) (lf 14630469639) (lf 10537361557) (lf 10537361557)) (lf 94905178115550791936065562) (lf 68725987057755) (lf 16443416757)) (node (node (lf 29139809902627) (lf 131952670539816) (lf 29139809902627) (lf 29139809902627)) (lf 106115691405471) (lf 123710025212113) (lf 1157564759124213952))) (node (node (node (lf 1695879) (lf 3522881) (lf 1695879) (lf 1695879)) (lf 12684992683) (lf 14027432133) (lf 131407546245323)) (node (node (lf 48930482233367) (lf 3539327) (lf 48930482233367) (lf 48930482233367)) (lf 1482805) (lf 9003002018649834406084) (lf 17114718443)) (node (node (lf 6375596055) (lf 11274616849) (lf 6375596055) (lf 6375596055)) (lf 35738222026805) (lf 121510733455517) (lf 8523833435)) (node (node (lf 8412490009117514285188) (lf 116560447045686) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 9371810785588483047582) (lf 9445746396616225063072) (lf 3178765))))))
set_option maxRecDepth 524288 in
private def p2438094 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2a1e1ba81930aa522ee1b28a9f04ca099c4ce8965125a1dd43bc8a53147e11a455f801f0f2b05142a9468387be0dd21b2ca9f04ce25944968a7906c90da63f988ba86cb2a7c132825f133a2594496836906ca294c3ba877f14a228fc0a18145027a021c55486c100ca1a3c2c084a30aa10d961b48a9f04ca097c4ce8965125a0d945288779147e050c0a2813d157e2ac455480650aa20dc6244868e86cb2a7c1b4836f06e20d9456487950f7d0d963418a9f06d20dc41b286890d021d4c54487a68d072a7c1b4836f06e226744b286830d122ac40c68a870ea51a0e54f899d125a058c1b786c104ca25943478aa90f8a04fc2e2808686d32aec4b2899d153e0d941b48559147e1dfc529877914a21a0c56087990f792b0655d86150d1d2aee1b48559147e1dfc37f8a52956f2a2c27546838d060dd43a587a90d021f12341c36b07ea2ac43de87950f521a0c3a947958e8e1e543474369953e097c133826506d228fc3bc8a5106ca1dfc5298ab715761a3c35a8a4f0d76292c39a8a7495771a043dd87b506ea1d2c3d14ab78e8e1d3c34187a30f720dd21b4c99d12ca24b42ab8abf14a61dd45288ab70b0601921b2ca9f04ca099c4ce8965125a0da455d8a5306ca29443bc8a3f1542156455fc5c30b82021a1b2cabb14a62a7c1b0836504ce1cd455f8ac1149e2b243aa8ac6959318543a94ac18f8e1bbc3df4abf92ca24b453c48958ff2225255dca9f06d2099c12f899d12ca24b43ba877f14a228fc1d48065156f16042ab8aa189be137400f4a9f933a24b454f8aa10e9a1d3c1bc8ab71576294c3ba877f14a228fc1d483a70aae2af62c0806495772adc54f8aa10e9e0de41bd874d133a259449683f507e62ac40438693157a29443bc8a3f0b82156255bca9f15421d3c1bc837b133a25944968ab314a60fd41f9808708ba119c55b4aa1953e26744b2892d1542294c55f8ab10d2e2aec1bc837705f20bec560801e957725944ce8aa114a62afc55886970d222a7c4968abd157629443bc8a3f08ce021c1f98ab506f52afe5508a53153e26744b2892d07ea0ddc1bd875105f20bec00f8abb0d2a2af45288779147e170c2ac4abd87521b0255dc99d125a11a422f8ab7947e1de452883a9074e0192550ca9f133a259449687750efe294451f8aa108d22acc1bc8ab585f20bec00f4ab38eea29441d48ab695431a5436083a90b060de43a88556953f26744b2892d1542058454f8143028a2aa45568ab114a61dd455b8a510d822ad2556c6910d2e0a3423e8064953f2a840b0899d125a28fc54f877915592a864ce8965125a2a840a280a705f602ac09c813f147e0dcc3bf877914a629441f986c1010e2ad424f851a954326744b2892d15522a840a1813d1566007c17c8373157a1a4434b86c108ce29440438775157d2a86496896515521cd451f877914a22aec00f82f906e62af4550869095772aec0a48163147e1de4528892d12ca2aa45648373157a2b0434b4ac98e6a1d2c3d48aa18d6a1aec5504ac794ea292a562c5330a2d2aee51f877914a21dfc529892d12ca2aa44ce81350d822aea559c99d12ca24b40a1813d155611a4360869714a21dd45594ac38566076a560c99d12ca11a42328a3f010e1dfc55fc3f314a52af60c5899d12ca24b415b80870e0a12845298ab50eea1dfc5288a3f027a1b0254fca3f0ef229443bf8a53156a26744b2892d02c20e9c032845f08f6117454f813f003e187455dc6ff0d212ae60ee81da953f28fc3bc8a510efe294c39a899d12ca021c38386910e8e183c3d08a4b0f8e2a7a55bc99d125a1dd43bf8a51147e0e9c2308064956b26744b2892d0d2a1a4c30d861d003e051409f8a3f0efe2ace5298ab18e0e1c140434aaf901a1fae02887eb10012ab63608a508fcb1f940054aab8c3611a434a4aa98c36187400f4aa7801601443f288e30ffd2a9647b8866954701cc25586c38d86202a54ec735027a26744968a9d08fa019436886cd1543292c54fca75149d2a763be888b14a52a6e32b876a911716f42a846c391c6222a360c6c30d82019254cc7570f512a5e176839906e92a563a78a7295271d9c1e987b095230e3c3c64a8f8e922a363b78a8b8a3a144a544c75714661d2453b4a858e921df43c18a53147e170454284a10ab215441b78a878f2e1f02542c7490f7a1f143cb836f0aa52a0e00580730fd223944064a81901a01ca53fc7f111d929f63b2876e94f3136426d801e94e31f243e38a4f12ca24b45388a3314ee136426d874d0ea2007c53c86550cba276453dc2110c9d29e63b687730eca14742918a0313820874076865306761eec28c4a778f921f1c5278a770eaa292c32b8a750ee61d9428e852314062704076851694ef29dc50187650eda1dbc32a8a6d0a3a144c3da864894ef25944968a770a3a1dcc32a865d14da2764539c2170c9d29c63e487c7149e1f2c5128965125a133c3ab8a710e761d945018a731496195c3b9851d14ef29dc30b8619003e03cc28b4a778ea6145c289832f0f6a194a539c75712ca24b4306875305d60bcc17b82f513de285400f837f086e0c0418181dd015e190c3cc850694e31d5c53a8a4b14e61db45368a7094eb195c3b64a738eda195432e8a6d13b210f4295844b046a193a538c65514df10f43204a6d8cae18345254a6b887a13fa534c02d014a057c0a3807500c9) (q (ReplayFast.packedGroup 6 0x1f963f387e489eb015c02984f5171314bc2ce4b878e6626a25acc655012a26845ac865713512e161c7878e970702f41814aeb8c5622e43f888ed0f15093e26b8aea849b093412785450a8604ac097845708a62a9a1b4c73703ca2e041b4862c97031cec05e81e506090ef6211847908810eee1de805f07752dfe268855295c71d5c3ea8b7d158e1b2c5714b7d8eae1e943d18591162502a605480f696f70d0c5bcc21704892b1e1d98ac696ef120c23f863a96eb086c3274b7389ae133c2cd4b718df2086c3254b6f86860cca5b4cb6916db162c36787a096d32ba45b44b6b835616342fc4b698f421e8c2c68ac696cf1224032858d0db52d9600e86490c9e1be41104b63890a11025b0c6f90e612d6602a8057012e1b6c3994b5596aa1b3c3688b5896bf24c45aec60d0c812d6e5aa86cd0d962d6655e806516af0ecc3d24b558f421e8c1d88abc96a7060c0c7841a957b160c55e4b5187ce1f025a7c53b0bf92d361d7831495bf14b456f4b0182d212245804b4b886619025a4c77f164d2d1e0e48312968b083c19b4b438ea20cd25a0c5b10a312cfe37b8648967b14743b94b3b8caa1db259cc7650ed92cde1448064966b14743b74b338cb61db2598c65d0ed92cbe30a8648965b1e2c595cab711cd2ca631d879909fd2c9e3b383cd0f65225644a87ae964b0edc1da8b248923183c3a9448f891e1242568c34915a12c96365806496470bb41cc8312902b0d2416984148fdf01cc3f7881496430e1c1ae4b0389ae2c0a44bc89711d622aa58fc6c700c92c761d787a496371d8c3b64b19956e22d258bc43d0c752c56365873296271b2c5804b1194fe217a587ca7f11312bc61ed8af0908b22dc4224b0d8b8a2c2e38487bc95c3009c0128ae0961318343244b078ec61dba454c7af156e22a2582c2b3010d225644a88f4892312443d7485d91d62172581c5ad0a2922de47588b696031b340324aff887213fa433c86711ee21e257ec855104f238c41344958f6612543d84afb8ece1dba57cc07302622034414c8e510512bde179839f06e92bd6234855695e70e941ba4af185e60cd2577c65d0ee5211e1c0878e8fe71fcc4234aed8e8a216c47b88d495d716ec233855895d31b440324ae78b3e1eba572c6f50f7d2b8e2c787a091d323ac4744ae185be0c1256fc4cf0a2d2a5e1f08a9695bb167c28a4adb85d60cf419a4ad98a5e2b5e25e85fc95ab133c29485b30a292b4e2df851a95a30b4c20f4acf8dbe192a566c7350edd2b2e234855890cb1fdc4324ac78762019244dc2eb067e0cda3fac7f511352b061828abf913622bc4314abb91d6225a1b4c36910c12ade47b88f4956716f428d4aa98abe1e3a481c90300420bdc17a801e9083237c4204aa186b621be3fc886e953f1bd43284a9d8cd62a3e21e844e95171aec3d14a89899e14ac28b4a858dea1cc2427c8c9109d29de16f8387060129b623d8a6c81f70b7447a88fb0ff21fc442d887910d60c0c20380fb064122fe320863d090e1b24032454b84ce1a5a22dc6030d3619f21b7c7630f610db647b88be86cb186400f436386ca29343c187770efa28fc5288a5306da0dbc53b83630f7a116c2a58a9d1511152e1b28a4d0f06135c51f445b86ca293453b836d0f0622ec51f436394ee0dbc1b68365149a1df4529877714a21e0c51f899d12ca24b41d483a700ca0d8c2aa845b0a961f121b1c365149a29dc1b7877d14a60d8c3e24a7786ca29343be8a530f0616f451f436f86ca29343be8a5306de25944ce8783147e1c2c55f4a718f4a1d2c1b9436f86da0d945268783147e0dbc25084d70aa129b623e87a086df0d94526836d0f0628fc1b788bb89ae154a1b7c365149a1df45298783147e26744b281430e16021a1b6c365149a1df4529877714a21e0c51f899d12ca24b42c0858300ca0e9c1b6854b11760dbc3e048bb957e152412b83768a970fd41f9808686df0d945268783147e1ddc528857d14660dbc3be8a530ea229da1b6c36f05f6259449682f9003e1d443a78365149a1e0c51f877714a215f4519855b0efa294c39e85c108c615641b687c114e2109c2148ab686df0d94526877714a21e0c51f8581133a24b42c18065074e1df4529873512ca0dbc1b983750502095c2a681430a92021c54287a30f8e293c3a98a6d15161daa1b7c54b06ca29343bb8a510f0628fc2c0899d125a160c03283a70efa294c4b283f507e6021c55f836f06f2153445d4a798df61f1c3de48bb8eee29443c18a3f0b022674496858300ca1df4529873511761ef437d8a4f151e1cd43d186d1158d22ee3e38797149e22ec3a9436f84b60dbc55085588a970d94526877714a21e0c51f8581133a24b42c18065074e1df4529873512ca152c2a3854f06f20dd412b83f5010e128454287bd0ea61f1c52788bb94da1db2346c1dd0c850d9645d8a511552294c54f83650d161a34132826704be26744b2892d14f22acc0438465093e146c00f87c50f7a02a407383e10ea6117405180a706c206d43cb817100c92ace1fa8ab18b8e1f12554c8bb14a20d9454f826504ce097c4ce8965125a1dfc5598a3f08d2119c2308aa1003e021c032814505f6160c5434a8995121ea245dc365153e0994133825f133a259449687750ef2294c51f846908ce1184550801f010e019445d814505f60fd40b7837494e3226c3fa886314e1) (ReplayFast.packedGroup 6 0x26c43b185dd06562fcc4c485dd012e024c02980570b3a2e5c2fe4bf38b36135c2ee805300ae2fcc2ce85ef0a252fce05589b10ec61774195c32b0edd2f9e4768be38ff20c825e2c0cd062921b6440886c861b02ac2cd8577133a15f45e2899481570c344d485dd17d202ac18689a90bba025c04987cd0f2f14bc2fe40ab8bba014c02b859d0f2e0c344d486550dea2cbc5c8860d17221d6c05547978ee60cae28e83668157166c26b87530bba01dc03a86f50cbe1f143de864b0f9e02ac19583fa861b2f9c295830c89eb0f1420d430d861a26243b28be70a3a1e5c27a4b898efa1ec23cbc76b0cae2f8a27ac30d13121d942cd8b890aee26744ca84d717e61d4c3cb87550f3a268427a8bc697e717742cd84d70a360c345f38075128214cc054430d8b362e245f3851d09ae177428d80f306ca0c343cb8753065e2fbe327832d8caa1dca186c5dd0b36135c5f3851b01e60d9428e870f061a2fbc4c6430d80ee01e41868753065e0cb432987c10e192e265f3805300ae2e225f8c60d17d92fbe37f87bc97db0bac3ae875297cf17742cd8be589ae144a5edc995115b147c3b9459b8bba025c049805300ae22b45f289a117ce16542cd85fd0fa62f6c4d489b117d7195c58d4be98f8e1bd43de4be7899e17744568512951f025c0488a8e97cb22b404b80910cc211325f0c6610c752f6e3e485fc915b14bc4564bd58c1a07e43318640979b0f2c3d84a8d8d362a3255ac37f05be0c0a546c6030c59203e40780729333197c31d48ad80a6015c29585948fe31b145cf4689915e22b2055c5dd00ae014c05585990b3617bc1b3c4cf0a2502ae05585ef06cd15363bb869d0f150d9e02b805316e6177428940ab80a6015c2ce84d101560fc44c485dd0eca2a32055cbd506ce177403b807500aa014c3e287f106e60dd42a681490156006434487528a9b15340a283650ea51fc62ee87c513520d9c03b894100aa242c3a7875105e62ad417c82fb13121d943f886ff04d60ddc53a854f134210cc21347f180ee01d402a805302920ddc37f826a8f372efc4ca43678bba250402b805500a6242c3cd87f10e9e1d441798ab505f20bb41b3898907861f3c3e889a90b321d942ac846908461b6453a89a10c8618ec33181fc8fe31e6c2ee807900ae015402987f107861f442ce859909a22f823f8c79b06fa2f342f787cd0bba01e402b80530f8a1fc42cd8bdb00ae014c5b947f1935a156c02b80530ae626643bc878f11da1fc445c8b7313521d4c1b280cd0a0a10a437f89a5172a2f8e30689a097c31f145edc75306ca006c0a2855906f61a2c2364bd78a4a29f25eac5dd0dea1f125e6c79b073217743e286f50fc51a26344826a950b1dec1c3878e908f1dec42345dd979a2f5c5428bd5135a26c42ee859f0ab614ac5ed89a914ea2f844d04bdb96761dd404b809517b52f8604b80910eda195454748f58e26233647a88f711992f7e1768374979b2a142f0899d17ae2f542ee87df179a1dbc3b6851d0a4a25f41a7898117bb025c04886550cb6113c21e89a0979b2f5c5e64bdb8e661cc434c86df0f162f6659587ae97af2a143b189b097ab177403c80750afa161c2e44a858bba015c02985b30b7a1664542876513121d5c5eb4bcd97aa17742958097012602445e64bd78a56133c04b80911282242c544844701e610c400f836505ea1d4a542cb3b15092f565e5897c950b2a144d485dd012e0244295844f087a29d44d04bd385ba0c025e8c2f306e52f3e1e287be95bf03b456f4a8580a6015c2d985bd0b3219945424bcd824e13ec2234bcb8a4a1dba2eec05700a617742d985bd0b2917764ca85dd178a26725e4c655178f147c3b54bc593622f0e3b18bbe974f1df45d34bc18ece2efe28f876e977b02f41824bbb879a2c9c435c31f11f61fe6470886a8c5f23f43fa84ea8bbb17744d844e98e8a23543fc885b116a0c14274862e9773025c0488bb0976b03b41a281248bbb1d8c2ee8bb4976f148c3b84bb5812e02445d9c76d176319542264baf81da04925d6c5230edd2eae3b7852312f92ea6212844886cb2504485861706c902ae03a80530156052238ac2bd0e292e9e37087ae974b195c3b94ba3843a194a5d0c21d0c9d2e7e3e387a290ff1f1c3d047f78fee21fa5cec2e5064129fe53f88b89737196c3b94b998cb61daa350c7770d3e1e32215c6030d4210ac3154b978eca2cd25cac6030d36195c31547e991ca1fa25c9c19b08152abe55780729723025c04a805700aa1bd454286db0e592e3e16e8320971b02e41814b8786fe101a186c51d170e0c325c5c2df06fe0c025c3c75513421dcc32a865713522634542c097012a1f1c542488b8cd219223ffc7ff00a113d604b80950caa195c5c3430d861a14ac4ca430d8a5e26744d289ad0eee14742b3830d0eba2614445899109ea263658389b0911714741c78b8b017a14cc4be44f5934a26b4297899d0ace0c343ae898509ea1ddc3a587490a3a01e403b807500ae0154029853312fa02f45c5837d070e26341f0837306ea09ac00c801d029211b44454b8b8f1e23b43f8885f0ede1cec1814b59817a13b2186c9ad134a268434f805700aa1b6c297899d0ace13843bb8097012a024c04887610f16239c3fc88f5167a19545ac865b0cae26044d4872d0dbe1bd44d887df06de0d241e28247061a20523f3c3c506e5))) (q (q (ReplayFast.packedGroup 6 0x1ecc57b8c168c5718ac530869f14b5300657b8a09174e281a315ca610c56296a5b4ca0f164e27ea315c6030c5525764ae8a5d0d3e295a5b2c02f18012bde3b383d30f6525e630e897585de1d4a4b8c77b0eea287a4b6c431088d25a630b864892cb0bbc3a981cf0625258618a831b05de07fa4aec69d0d4e29524acca4b0a4a270a4a6ca4b0abe2902471c94911c625343c542fd806210dc17e49558a0a05b427f495181e60cd24a6c78d070e27bc2af89ec92931de43bd8a12928b09ec34842fd85fa00f401f8338928300fc329493b8d1e23ac36e48e583962392494c1e514ed242e18b8315051207fa471c8e314261de43c5490785be079418048f788d2109a475c68f05021a5a472c27d03f9238e50a855f142523863eb8b6891bf185c5b2401f9272007a46dc92511b5236649088d891af246446b48d592762352469c92d11a5232649f88c8916724d445948b1922a22c2457c90d115d229649888a491432444450489f923a227a449c929112523761ed8af6810f242c0434877921621da01dc02b0075011e0178c32806700ac0234023811200cc0114087920e021a00bc017010d005600a80868027004c043401f92e2007a46dc95d003d23664ac801e91af254400f48d592ea007a469c965003d23264bc801e916725b400f48b1929a007a457c945003d22964b4801e9143252400f489f92aa007a449c961003d21de4a0801e80fb01f400f407b80f6007a01fc03f003d00ee01d801e80ff01fc00f403d807a007a028c87700a1210e43b884280e722940394835914a20d23fec8a50ff92076452881c900b232440247ed91921fb2404c8df1011002e46f800a9073237c41c481f91be207a40cc8df10311fee46f87fa90972394425484991c6212241ec8e31079214e4708852912323ac46b488991d62282438c8eb10e1204e47b8812910323dc44f4279910209e243ac88110e9125e457849688eb234c23a474591ba1d12443c8db0e89214e46c8744902723543a2460b9166182a408c8b10c15133644984cc9013224426644979112125a23ac88708e909e6429827880e7204c0394805902201ca028c80900a1200e40180508fdb2014028400b8fda002a2a5c61d0a9509363c2824c97771d9c5dd4b65802e2d92594c75516512c060498b0096b71f545ad4b758ece3112592c6c516492c763ac8b1c96e30bd460a4b6b868a3012579c2ed15e52a4e30c8b70895718645ba44438fae2daa070c03501c10b0604682c0857f023415f419d811606720cfc08b033d030601280c0885b1e0454941e9804e07a2104c0370411082e01b820a807300e42214029805210b2021c08f0955008e0118042895b023c2564c6f8eea2a42636c77506dd30ce13e8c3297ab1d745ea4b6380622d8a054c03d015112fe04b84be81af00b406b40d9805a036206dc02d01b50b5e04a82d685ab025416a41af812606ba0dac0930369011e01d8046836f024c0db41b1812606c207bc03d01ed088601f822081bb00b406e42d9812a0b62102c02f040906ce04981b2888300c42204203805e080a0ffc02f03fd0806017820083fb00bc0fe4181812606025f9c47917e50ef601883bc98d7066c2034c6982de1674633c063078531960228124919b23343d84c638d6a1e8a630c1a7083d317e292877298bb119c30a87010d1d230e46988c295171d545454c5b8a5e111262cc52f0a25315e297844c91830114093485f91c2217a406c60d0caa1922400c8eb118105760ae841885471dd462386e700e62034472880105461a9435180508c9b08543264b2f8caa2cba62ac18d06e9314e25d85fa96031e8c58087a498a31adc35c8064989f097c1b94c4d8eb21e8a405c80b00e5312e140826a989316cc3e04c478ad60e5c3c742a38f1a1e2c1cb83950ad20142150c2a305420c7a622c3d90b4a1eca621c0b9072e0c0a620c15b0605201e02888a5100d30fe3bb869d0f1930f62af8a3098772e9c595854c98731dd43c64b558eaa2d523f4c7e9001530de132837296d31d545b44c35873e1e8a619c1cb040530c6022811c83a7074c0e88372985f1de42af878a8c8b2ce44ff463f8c7e1d1c32246c3895a1b0c0394c2d84ce0dca615c2ed06e530a6219863a984f16f43e24c2589ae1d4a0c0c18102ba06c2611c7d9097a1cc2610c2f31839307e21d863a963f0dec1b9816115591b563648b1e8da71b4c03186d4983b085c19947158cb21c5260dc2e507a60d7260cca930f62305e1e589fc982b087419d4c1380c2017c36b4c1189a215f43d28b7f14db1544146816114da019247ac8f515252e8630c8ba0857b27645278a53142a0af41e58404981f16442c78064981b162c2c680649817018403183b89813064c1fe4c07862e0c4c0b580d8980b0f940748334980728641c08a28980300c43204bff85ca2ff61e3831e91af235c3a24b05807e2c125fdc6fd07e61efa5fcc2c90dfa1cc25fbc02d006214125fac2df05ba27ea405c8e310152fce211846c964b24c459289f097cf00b4018850697570b7c1804b0f8eee1a7c3c548b98eea1e2a44cc78b161e13aa412c8e1113117be47088b88b372384412432b880e219c190430d85ba2f9c5c240ab8bba014c02b830d065602ac2ce83678a560d9a055c5dd012e024c3cb859b0ae6265405589b10ec6135c2ee85ef0a2a03b45d5432b8156) (ReplayFast.packedGroup 6 0x9c4550885a934b0b7c47688e710be21bc096835c914f27645998a4b112b27644ce892d16361dbc32a865d0a46135c52789c10b5718345628b3f103e192407580e711be1be400a803c825b0b7c05f8303016e04c2029c12d00a627344c289f7049a27ac2be87570f4a1e843b6865b0cba2c944fa44f18c0627ca029c12d05be29a45298a51125a26743c08053146613442be87570f4a29b41be859f19c2269215ec7ef114e16aa029c9d914a6336c512837f07961e045998a4b112a2e2c02988ff0fee331a029ca530f02276466d8a2507961ecc2cf87b10dbe0dfc16f8b331496225418180bd13821d544ce892d06b2135c0298a6d0f462af4142876f0a3a138c278887d057a19ac395489590b62adc44a87b299b726744968b5519b533be070817f064133b652786e1149933ae307863c99d307441344add90d223e419087b301be2b72534cbbf14d1339e51783c7141924d617a82f71191207e0768ac48543135c10e851b0b76338a118c089011a08c2029c93500a601540558ce681c30c84150881f01c1339e1dc87a4926b24d467386d1157a135c5364ce7926a135c53685831626339a49ac9310d761b1449a86e11271339e3608a570dc22952651c61d04ba1a4205fc2df070a02fc1814a69825a29a43c0878513c6299c51e8a610afa1d5c3d086bb1666296a534c12d14d228ec4f08ca30eb62ccc52c4ce5830e106a671c017002600fa667c30302a60d72651ca3b13c21344573484b9052212c129835f013604c2650c60f0d7e190a608c60d0cbe18f2573c76d0ede195432d851d0a4a296466789c894d30d64534893f1362278c51e84d10afa1d5c3d287a114da0a345998a5b16aa1aec57383b894d329a415d89d494d3328c3ab857d0f4a1e8414684d117ce0d6467189a50b3e30445bf855100ae01e45348b330a0e268435d8bf2934b328c3ab857d0f4213445f3835919ca2ccc6508b550d761b144d28ba71351328626887570afa2f9c4d08ca116b629545d38a5699cb1d5c2be87a50f420a3426883b902d62cd42814ce38eae15f43d2837d09a20b7c6704ca38eae15f43d2837d09a20b7c6518ce1998223ea651c7570afa13445f3898114da167c3d983cb13a632845ad8ca313b9330642f83030ede02bc28e850298d723fc3fb88f910e223ec42f82df07960dfc6354af9853a2be2536c7a50f4229b42a94cb58d821e8a573c16102d6155c2838ac1893e2fca096ccc1025a27ac126cbbf13dd04b66608c9f05be2b045198a5314a2276451f84c31666292c096885b156e204c300876d0ede195428e85231382192412686df15cd04b651989d91666292c09688958b3e1dbc28e8523112a2702659c51d112b1db4126c75513b2195432e8a4f0c1a0932278c75513b2214c3b686010caa1974527824d8c921b1437c864f0a3218f40e480ed044104b664f8a33147e27645998a4b196a1d542618a5305be04b418281dd0c1a2cec5ae864908521b7c44a84f0825b327c51989d91666292c65a8a53017a27043b7851d025a1ecc57b83c50796280c512834501da0cd43a88516825b28cc05b80bf147e130c4cd892b12c60b7c47d88f910a622243b685450a861954096824d1966293265ac9d905be156c3aa876d0ede19742738a4f06061b1465a4cb98dda1922560ccc10705131e16f8cb887072efc6708a3b05771db432a865b0cba28d451c87550c1a192436286f90c9e18ec31e84330392236c11084db05ee1d4a13cc0bd15822d62126c42111f2222447f824d0c12114c22a86730fd21f943ff8a810706078c15d8278898b131426387e499c32efc4ea4cdf8c1a197c3244cdd81da04825acc52116b1336e5998a4a99b32ccc4f844cb8996002a663ccc70ed9335e3ab8ca0998333044c0876d0caa14ac1b38a891986064430b86190b92335c4504cc1998214ac3b686550cb62f741b38a891986064430b86190b92229466bcc9101ce00ca665c63d1996289266ac4cf0a5a334e076851499a3181c2648890999707745c54cc1999627843068b3b0eda1974531836715122cfc6604ccf887a2a24282810b0895332e59d8cca999b1d6c267843d0a5613fc2c78c0f158e1b443d14ccb8eb6133c3b7851d17ee10f454784ff181e1b4431f82890f4533265c58cc784561012662c60d19870d9c5448649094633060c885c8997f190431d828b03f932f61a28cbb81da0cd265cc38303c60c0265bc025004e0c1265ac37d0f5532ce3aa860f0d761e843d1863b090a05bc2ca4cb18fee23fa635c30306ba31ac2038151013605d409880c1103220aa657c3d3064132b647c87ae99571b7c3944ca981a21422653c3d707aa2aba652c12f154d328e5d389de994332742c8858f0d822b1c3d14c9f8f021e1c5244c9d8f421e941d986c0903f207c4074c9b95ee224447c4c9990620672483c37f120d325e3c0877f14253016172831e96d330145b44c9584b21a4a649c5c50b8e005a648c49b0899323e1e38381080932361338b1e99171d7c06a83ad062932262118556990f281c34f8a04990b06340a44c8394a6157c5244c8194b6196c4f14c7f8daa019463ec43f0c8531ee15882b503b5086e10d865298f3099c628869098ef31443474c758d2e23ac1344c738cca1922638c77b0eee2862622c49f084d30ce01e8516982f1de43bb8a42982b0f2c1e989fc980b)) (q (ReplayFast.packedGroup 6 0x27ac4f7822f09521ff657b8adf13c908be4da824d13d6261448a878f108e0df44f487f315ee1ecc4f283c5045d1fee32a865b13e21d6c34447f38b3e0d9a33cc4d7103d0a864c28013002e0054458422f81da0d1420c84170672068415382a0816b014c05a822f13c60e1c6418a85114e28f4476885f175624a40ee8a5b0c431d6c33b876c8bb7159c61e422f816a014c1ac89710bb627644eb856b07a608bc4e7412d898602dc4298543037e04b2117c9d9177e1dbc4ea8525045d176e05a80530bb610863108a3f05be0e1c1ac89711666292c33c8421150a1fec42d886f0fe510864738ab7163610843d847fb870e0b7c18180af175607743ad835911c62a1434c855b0ede2c6c28e86550a061d3431e47f3956e0d7429f87b28cf30b7c519856109862a1447688e710a62adc58d86010f62195436f86488c4328fc1ac8b33149618843ad867910ca23cc4718b1b0d321b0e32a86898c1a2c5a33cc3871666292c51f86210eb62eac0ee8b1b0cef1954339c43d16b918861e58a2507a6280c1e282df070e28cc2b08a8511da217c18180bd13820d140768b43103d176e05a835900a625c426685db0ad6182e5998b1b1482195466245db87a6133416f83870b4a157c54288ed10be0c0c49485cf815e173a2e9c169024d173e3b78525099e14742d585cd8eb6125a2d5c9c3103e28122d2c3d314021dbc2928adf137d168e32a863c8ad7157c2d08a8516561eca266cbbf1462157c2d08b33150a28d4249c8e7156e2c6c3d784218caa1b7c584412d8926108454140b5825a02d451e84d113c6014c0f1ca3d05be0e1c5998a5b0eb613345998a5b03c628f205ac12d00a602d44ec8a33045b1344116448f85be0e1c542878d08e6123c2b4815502b60d74181885f10e515a62b887ed114508b651982df070e2ccc525875b045a1336476885f06061dbc057851d092f10f4282422d94662ccc52581e3950a156c0f140b5825a14f4029835912e202d41168496895b00544504497921e25fc16f83870416125c3d988fb11f2217c474887117560c0c542835d06b609bc0de809b0ad2200c40387ed1072214441681e902621a840378252892f082c4a3897f05be0e1c2d285a3099a23b4473885f10de2adc181835d06b61ec404d8af8845b0d644b8807104170b7c1c3849680e314f416f838700e223b4473885f10de2adc181835d0f66026c2d28131105620645e580c080e314f416f8387150a1e342ad8569091e082c26687b311f623e447e885f10e21a2465b8bab06060d741ad87eb0ffe1fb40ef809b045a2234424881b00de01c40ba80c104a61a7429284ad0bb5133654284a98b9a1dba24bcc4711da239c42f886f199d123e16f8a6888eb24944ca8b33146a1dbc58d85250caa19744de84d70b5628e205ac12d016a275417ec3d30583273c5e5822f95be26ca05ac05306b225c4096800680730b4439940098cea094a003c3d3000e264c4c3876f0a4a134440f897a800f0e1c16f800911da217c1818bab03be131c65b88f10d12239c55b886f07aa0f4c1eb853d0ede2c6c29280070cba013c2b580b502ae054c1af803912b6250c4a7807389a2207a01cc0390bb2123c36140398a4a14742cf85a300e6203c428800b04a6181c42984c106ce00e20cec43d0c7d00e64ff8cd3137900a60768122800f0f4c292800712b6250c56f894e800f0e1c476885f1756077c49482df0606131c65b88f10d12239c55b886f11de0f541eb80070ad2173411687eb0ffe1ebc1af8a8110921b9c12940078a4a0f2c1ea83d7000e1fac4188a81033a168c24785d8800f14941e583d507ae0b7c1c380070f5e00a425486e70bb2212c64c4029900a2a0440d884b0182027c04d88530cee0d7a003c52507aa0f5c16f83870b46173c40287ef1502206c441884b01821a8c003809f013600a4429835f0cf211d2004c3d507ae0b7c1c38a85188e1e342ad85690416002442f8cb71756131c181892903be1fac40387ed110a206c3b785cd0ba614940608007013e214c0008a810072204415186730f5e125c47e420b93262ccc26881e3133d00265e58a850ab600244de8b3309a2270c0f1c76f0a3a07163ad8a6a80472eac26381df154d0026542855b07960f4c1e2835909ae008c004895712b6253c59983450a5a03b44b383350eb60bd417b82fd09fd008e491891f122e2ccc296834501da24bc19a875b120610dc27f400991f621cc5428569070e1e3462383d507ae14f416f80090ede17343d782a300460d7c13887eb100e2a0442888c50dc6094c35881c715da24a2011c7af07960f541e983d705be0e1c116886110b61fcc409822f03c61abc13a81c50262001400388110c161ff4421820b0045071641587fb1082008c0e2820a845f1fac40387ed107e215c54088c5105a1b8c09882c10d6200140f28621041608ba116c2df098e0c0c3f6809b105a04c2004c76f11f621cc5428569070e1e3462383d507ae0b7c2e687af054608b41af8271100e1fb44288253000a0024266422d87aa0f4c1eb80a1026220ac41687fb108220243f6800903c6131c13a820b10c21fcc011c023045904b609688a7977e294a096cbbf114d02fe16f8387134a125447d88f910be23a443880bf098e2a141ae856d025a209c3ff49a585be0e1c402880b105a2694542878d0ada15bc3ff8a69898e) (ReplayFast.packedGroup 6 0x20c44ea886114ea276a4d2cc9d0b1a229a4c2c5b50b62338a430c52f0fae277c488898110c22d544ee89d7174e130c47d88530c022104330864f056a1c342d8844311c120c63eb891113021d5c2c388310b4a335c4ed842913ba240e5ca8b19174d23f629484cf0886231428a80f301ad1b963c083d50dca1ec2478c6cf15d1239611881e5133d238e4de888f835a0d1420c45dd8bba223a465c02d006224942c385088bbb024c04b85dd0bfd23163ab85871067133c281480d835a14c45da462180a61884406880596621e0451583cb0eda1ecc47d88ff10be2012310c0530c422cc44194895888615dc26b8883112a154a453cc9d196a0ec46064895834a051c0538b02911f024c04b85fc911b1d2428948858b0e1e92419c59f14c626a449c852f08861db432d88e114ad18863108053166220ca441c5770b5a17e2021c04300a2223a2d5c9c30b5628143a88cbc90c32a2c42cc3b311c1215e21e860d0cc22d7465f81c90c9520ce3c08a6310661ecc47d87f90eda1dbc32a865b0a3a295c3068857138e06b43278207180a282440f8ba1176a136c26c803a90af148c4188a38906724e44d483c507a6282441989c7035a14ec1a2841907622b1c60684b70bfd2106306881a906724e44d4876d0ede196c2918a57199a28e2355ccb10f65188602986210d562036598880c906314bc2c3881d899e0712406c59f101a271c3b6853b14562ccc52b83cb0b3e1e0416f86550c1a192436f85190f62037c07688fb17c62822406cbad06ce28e2402c7f70ff51b0e2b984d1038918863c086c30f6623ec47f885f0fee18843eb876d0cba1fee41f8a2a8d870f2c3558b3114551aae3eb86219662298a1c4c38903c71aac3c640538c421e240f189f900a61b0c3ed47ef84ee1e32361c6c316351bae21e875b0c751b8e1ea83d70f021fbc65388cb07121bac352878c8d8727bc4e686e30e2e1fec36146e3939a196c40689f08c43078c4f789f70c421b0e5df89ea8d1318543aa86bb0cc22074348462183c6273466c81e3139a014c30587990ff61db2305c7570b9d0aee330868883c7001c4f182bb14a62ccc5df8a5b147a078c54288ed10be29dc0ee862083c7294c5df8a3d190613440f142bb800e299c4f18a530c160aea33cc6070015182e00389e314ce1d5c3058b3314b61b14361876c8c17001c4f18b3114c9173e21e85a5899e15ae29584fe899b14b428144758eae13442be8502884320140cf4009838e00221c1c85f06050bf61c3878110b6219455b88f30f5e2a143c686e30ada15bc3558ca6849b2c44542422d8dc628244e386791489082e4748adc804b0094013830680e70f2c3d9407190821542003c073000e27645998a4b084201c444a8a3280e31384116400780e60e1c3c08bbf000e23ec47c885f11d229dc58d878d03ba189c32a869900e227540ce89da80e301cc00388f911d22a145df807108ea176a038c073000e23e44748a850abe01c2003c007177e27543c082fd0fe61eca003c073177e1e0410580070ad611d451840078f0213345df8006841701cc12685a100e3182c2708781000e082c2708781000e01c2126c4e1070e2ccc3c082df15ee1ecc00385a50abe2a14476885f0b9e0c0a039c053049a23ec42f807314a227643b686550cb619745258a4f0eaa183436287d5199501ce0398382903b239431e42bb8ede147c15d40b58cbe1834362863c80e701cc05a89e10eda195432d8cc514b102d61268073179602d427080531062275c40e88330ed9207647f87f711f221c447d885f0f020b7c4ef87d513a60f2c1bf8b8b06ba0d6c202830304e604ac0978291057e030440e8858906724444c087570caa195c4ed8539087a18345ae863b05161e643678ca900c920c612688fb1796014c3b7876d0a3a215c267865d0cb619543fc82df10c21f544198c15106121866628a5690af2b7c05a483f86fe3322419c5ab0c1a10f459440b593661dbc3b686550cb633144ac407389a201cc4f0876d15ce196c4214073849a014c47d87f905be2f2c05a89b300e6273c1e9883186420b0606f8a88816b23ec5e584d10eae15f45f3853d09c21e0416f876f18d633043b6851d06fa196c32e850309fe2a6405a80d1087a2f745898a56849b20c41608a510fe627643c0824d00a50b0641f883105822f2c4e4878115ee2b7c50542c18f0220fc57b883110660b02420c18d0aad20ce5988053106220fc5e587810f660f2c57b80b515be2102402c8051065212e0af80a501ad210e3ad8a58908327f43ea8a08907f167c1b38830870b0b7c1c248318f02014c1c18a5113b220c4126c7b3079628943ea824d149d20c65198bad0b3e1dbc4ec8b33149632cc4e0481b8cc2192240cc34501da2d0c66948118eaa1aec3d44385870a3102404c4730fd512a616f83851719093632e8b1a845f135c66940b5939226ec3ea89c680a70d640298971016a27e4117824d13d627341ac880911f223a425488e2901327bc4f685a115ee27945e58adf13691ff61728cae845f02d4029835912e227e412689eb13de08bc47c88e90ffa156c4048bcb1369202626889cd1636196c40447fd939a1e2c254c6990ff62c6a117c0b500a60d644b889f913de2f2c12689eb09a226d411788e909521ff2404c9f10a720712254c59f0a5a33544f282e507a62b72117c9b5049a)))) (q (q (q (ReplayFast.packedGroup 6 0x19ac25e863d16ca09bc36a81690af210642fe859f0f5e1b0c1a2894f130e04b450046c3928625ec09689be8cb3014c0e387d90bba12f4542855b0bfe06b432c4509975a046659a8118892f2ccc4e1442b8dda192a08cc5a307960f140e380530d863054490899114422ccc5138497137619ac215843d0232156c2c48a850daa23b431f885f03ba29da08cc43d0eb6071428487510232042c19a449787962ccc5138a211322125a3fdc0330fd71f642ee8781097a19ac227863708761ca439986df05a201940d585ff0bfa156c2cf8bd915091b0e0e380530fb20f2c1e983c50d861c9c59985aa8e4f014c0e387d90bba03e401984bd0e232ec458d46c3838e014c3ec83d3078a1c4436187268f5700b401885088e4f238c4ff46c38cd612f43ec85dd085600ac01986c3035a1ccc2ff82d10b121614032471180a6071c3ec85dd01f2196601986588d871f642ee86d50b1209ba32cc4bd0cd611322d1cb350b45169e2d387ae8b47071c029865907960f4c1e283590b462eb43618a0b145a27243ec86e3835a0d1420e8285078205bc25e85fe8d872eb459983cb07a61b8c3aa86c28dc71f4c2ee8a271262270c1d886e3035a3034372c4bb0bfd1b0e3e985dd175a0f4c1ac86c50d86162c0b786e307720a2460846e3958e00ac0168919121a06b41a281268d871b143e987a08b57289c502888f1385168e1e583d3078a16ac5d685a284df1f6413786d48b570f4c1e58b33078a1f4c2ee85ab0eaa289c4988a050d861e7460682d1082e106c1a285f113861ccc32a8bb68d871f4c2ee87a7162609be0d5826e8b570f2c1e983c50ede148c36185ab144d1b0e3e986c50f451a2605180d68cb30f2c1e281c700a62ccc32c8a3b132a24945108a350d8a1d5442c87d30f563034168841b0be22cec399465996660f2c1e981c700a608b432c8a0b0d122b7c4e44689966629644d6849781f2125a32cc7d30b0e232c2ee87a115c61b1451345a3941628b44e487d9111d125e019842b897a2a7217ec757110909be20d87270bfd08be3e987a4845b1d5c42141c780a610ac05f89df045a2cd40e3894712fe0e1c3c082df045e09bc47688e710be21bc55b835b06ba1b9424a82fc84df251c487897f070e1e0416f8a85071215b42b787eb04de217c273426f8f0221cc47d835d0dca12540be8a80845f071c487897f070e1e0416f87b311f623e442f88e910e22a141c4835b0ada15bc403883b045d089e0de826f04a5071e4ea8947121e25fc1c3878105be172c0e387b30dca125411388ed11ce217c437835b06ba0bf60be880f107208be53a8301037a09bc0f44227928e243c4bf83870f021e3411386a7045e275a0e3c38705be23ec47c885f11d221c4542878d07120d6c1ae86a90d4e055440385691076150442981c703d20c02116c2fd166a08b44ef448f8cae276a117c6c313b508b62cf83cb13a60f4c4e783c5070e0b7c116822f11da217c18180bd103226ca117c59f07a6273c542856113ae08bc5d689b2845b0e1c16f89d5092e27544a3890f12fe0e1c3c085cb150a1e341c486a90d4e08b44ed8565091d0bf659a82fd13bd14fe0df81e8891f1b0c4eb42fd8796274c1e989cf128e243c4bf838705be123c4ea82fd060602bc05e86891365123e1c382df091e125e476885f06022c6c53a81dd0caa276c306875b14dd123e1c3878105be1e3434c86a70d3a276c4ee875b0c1e123c3d788fb10be0c0458d81dd0b45123e3888b1a845b15a42d38ca6817f10ac029822d166202fa113c5a90b4e0e1c3c082df150a0e2429f85630aca0d743f58875150223fc37240bf966a269c49b896f070e1e0416f85cb0cb2089c42d886510de2adc479835b06ba1ec4542829d02fa14fc05f848e844f19641c38b3314ae269c4b7859f05be0c0c057849714722e0c4e382271412334c26b8a450ac22a1447987f716361a243fd4227870e0b7c1808227070e0b7c18180b717061e043d884950dc62a1447687f919dd1b8e16f838709cf0c0c273876e892f1d6c26784968cb32ccc52b89390b3e0f4c5048b1b0caa183428c85130c9e2e8407984d9007d08b64028b35085608b459886588d1306b434446598e960e1c3c082df1666295c3ad8a390cb21ecc47d88f910be23a4181876f09ce2a1232cc3c507a628243b78523197a271a116c05308562cc411640c1825e04ac060422d8f0225bc49b89a70cb228e4418885b10ca2adc47987b315ee1ebc542876f0ac215bc2b68523045a1b8a418c3870f020b7c53b8303170602bc4e381ad0d1228241e98af7044f23ec3fc8c05044e2c6a344c34519b919661c38b3314ae0b7c2678659060602bc24b46598f02216c55b87af0dbe215a253c659094d18862c687a4894f0794546442b8f02014c2e5862113c2277c21589d30796129c3d886df0dc2277453a868913b5129e1bf82df11f623e447f885f10e21fdc5c5830314ea1dbc1ad835d080e06f4137815302ea04040f4819f106a20ea215c62113c2014c3eb89df128e24444c0897f0f020b7c2e583591062167c2978443112a275c2d385a910c2276c32b84a713aa130c44688a713ba1b84301869b1122204c46788f9116a1c4c372842b1545129e3eb891113021e042c38cd70bea17e44ee84a7035a1b8434d88f511fa273a430c52f088624444c088e09063277c3c082df00a6) (ReplayFast.packedGroup 6 0xcac49f876702221d3459d8648822303ec48685310a321b7c3a2892112320cac49f83cd0ece03ec486800d0022003c29882dd01be03ac19087f911f60444043849d0bea15dc449877f06dd04463a2832b01f6243400680eb0fea246416e893f0ece24841e680df06421fe447d86df0a6201641588afb09ae15dc44185530222051c538837d024d2bee008800f001a224c3bf87b08feb0adc1ff432b81f6243429885b30f921ef43e082b706562ba408880eb0fea17f2574c5310a310cae15b80fb121a0cac57448f584ca0fcc1bd48cb871e101244bc2b9040e00ac017865504520904488488f878e2e1a431c2b1010e1c1413547ab806200ac33788f48e7b00c401687aa81f72464008800f001a1d9439e892d01f6156c5d688db006200b429482bd899e1402105c7b3092a0af20dbc243122103ee48c876501f62eb449240fb8e7a24b4008800f001a24643b28031005a03ec44984d10ae62cd428040fb8e7a24b417f80fb036e1d144908919079a24fc0068011001e0f1c44f83c501f229ac02d8059005a147456a88c505c60f0c1ba41b794fa246207dc73d125a082c07d893f0b6606da07dc4e10e7a24b4008800f001a24643b2874512421dfc59380fb071e1dbc46a851d0eae232a105c73d125a2464008800f001a1d9416e8745124200b42cf81b7127e1dfc29484cf118a23541058a68836f1cf449689190022003c006876501f20bfc3a28921036e23543bc830d01be2b520dbc4e100b601643ab858711961f243d287bd077206dc3e085fb07e60fd43fac49d010d1cf65eb89188a430e3c05e85670a420c0c431885f0fea23b4276873d17091d1648c888f127e1d9c018802b0022003c006802f0e8a22843b88931112e195432e863f1272210438c8b35089d225e4478b1b127d1b9e373880a910f00c4017865516b91dc632d8b1a87b31d9c1ec832102fe1eca0f1c39503c51d16447893f123200c401587450ee224b433784bd08911dc63a28afb0a4a243433788968e8b1d9c008800f001a007c53a8931006200ac336876f0a3a112a314c8870e8a1fd443284ef060a18a43b84b1996321db2594c4d10a0d2c6658c86570eaa24c244bc34f112d2c962678bf68f571eac3a48500911f2cdc447800d001e0044592891916862ca43df4b558cae2f1a5a1c00d001e004448c876516aa1f3c5a1801e96ab2c943df4b37964a246459b87bc8b47130c2d14b37966e003c00680110f9e007c3b28b4396321db259bc00f001a00443de8b298fa21f3c496801f0eca2efc46d875b14ea24c2592c91916121d941f5808300ba0eec2e387c10f9e12fc3b68031005619542244b198caa00c4017865716bd2c5e2dc87c08b4702f42d14b118eca2efa584c70b15d12a86008800f001a130c5504af9873e0dca576c39906e52ba6384808695cf0aac16b4aa7898613b2551c7c90f792a862de889294d70044007800d14d61d44551892d0ee62a9c58d851d15421d9449f890d11ae16cc6694aa394d62a8c3b94aa18022003c00687510e9600c4016851d0a462a82536c21307c60ce2535c011001e0034536801f0e961d3c32a865714d52a9e008800f001a29b400f874b0e9e00c40178a7512622cec3204aa38022003c00687510e9600c4016851d0a3e2a8628288da953b09943484a8d8dea31ca541c3cd063d29b6536874f18e529b63a8874b006200b437a893f0ec61db43b786550a3a29b428289250a3e12f44964a6f8f022f32536c0310056147422744e38cb6138a535cb65126129a63ba8b8491fb1bec2e287bc89c70794301862d116a22f44098865060a138c3b84897805600bc44b48f5897a113a471c193031a0dda453c5b714f10cae016802b0346063c08e4127805a00ac0938123032e037c195489785a6091a44ac05b005600bc1218247054e0b62447c5c70b8a0fa40434885805a00ac0144875824e048c0c181b290e7225c2eb486f9026239a2f3c49f0aad06de0db81af0bce06143e0486d830e06ca430c5291065216635f86bd00c9215e030805f0db5214e1da83b700c9210e3d187a10c7a05bc59b4835864220c64368744903312f4226480f82c60de214cc28106f109461ba827f06f5070614c81c104a120165ef8379055e312a3fdc75d03f218f23a0c38f03ca1d023f5c715116e233a3a0c5ef10be18b4393c74106011b8e0c381ae8d931d2c61a436386c61e1c50a46c386c6285232cc99d002a004c46946058c2a32e22eec3950d5e1e322d5c60505c222422d1c3870ac20c0c55f84ec8a130d2c59144978b8a0f5638487c487771f4462442e3831203da058c0b105c60c0a137c74f18e904b621c85a4804b2cd40124119802a005c01e4025966604640e3805306b2168c3c4802507761f641e983c5140a04b43718496825b0d642d18789004a1c9c1dd41198b4600940e3805306b21e241dd87d90bba1e0425e866b0cb2239c55b8119035a17fc2fe816f0b3e0f043d786c919550466019844c804b2cd408c83cb07a60f140e38053004a2eb45998a270fb216aa012c1190a120f2c1e28025182a26ec076881f16e2136c26c88d8804b168c1c383d507a60f5c1e281c70f020b7c02987d90cb223b4473885f11022adc0128a7706061dbc27384e310a61804096874904de06b4447841912321fac0898ac484df1f642ee890d0ff504b60ee87d90bba)) (q (ReplayFast.packedGroup 6 0x1bfc329402b8d761ad4015801e80631854329402f8eca29d2016c8db178e234a015c8c917d62292008c00d002100a6006807d1166312c3f38b8880431f243d040118fae2692007c34307b63082006c0210022003c006802f0a3a00c448a8029068222bc29188db0ebe2c92014c031122a00bc28e8021005a00ac0bc89250a4600a44864031805e14740108031005a00ac02c85230a3e243449680ed023e14642f5844680b300340078011005e236c09388d50a3a1cf4126857311261de42ad805b126201643c588ed0bde1404488830d003e195c58d893f0a1716cc1b3450183ca196c31687370ed90c36126851d0f550166017800d0022003c46d824d024e235428e805b12621a9c49c805903ca140202cc00d0022003c46d802f0a3a1cf441a88b3024e235402c893f0ec6016c49886a7127209343a18500849b00844968525121a142c07683450619049e28e812680b3156c02d89310f121a9c49c8059123a093453b40598dde00841f887bf0f8a1f3402c48358a3a016c4988011001e003434f812711a900be02d893100420044007800d005e20d4486834710c5221e30a8703153920d6010802f00b624c4008800f001a20d448a833f10c5221637f87be91071f1c3df486d8eae1d4a41ac05b126200bc0108011001e003441a88d90686218e5cd88a0906b100c17f80f9005e20d41118356906b2444010821700b624c43b9876f0caa195c3b18939153e24fa1c6c38d03ce0c223a1c05b166624c22e0c0f50675142e010852d11090c9e25a87288483159c290874316b106de1f887be805f00bc02d8931004229ac19b87730cb6085c488402f80b624c4010802b005e090419887730caa196c0db42938f8e1f02120c05b1262008453587730cb63074488417994d600b4017875f062d016e149875b124a1d24010805b0a46170202dc05b0edd05de2a884a30d1d021e0bb81790f65016e02d82930e8e00845358763127e021c19d80f51612194a043c29300b61d8c49f84970e92008410f80870b8e03d428d405b85261d243a3802100b61d8c49f83f707f2021c58485c50ca60cc428d405b8022003c006850b003e2cec41a805b1662228202dc05b05b20084015802f112a0c9c12042d985520b6241ac02f16760044007800d0526142c3ae88b1004200ac1f383db127e24740e38343042e090a3a2c34501da2bc22e1c0ed0a622c0a285c2930eb624943a480210cbe142c49f8763175a170640f890c8a1700843a386f50c96087c59f808707f22ac2273c1af0bf9041605e8104853f23a443d4293805e00c43308b5c84e71dec3c641c38f9e0f9c3df405d853e01720ddc1c303760c0202ec2930809008648c8b9700410166535805900ba16642a485c30b8223d4043402192321d94535802d005e008448a850b062e0044007800d0eda139c488834d04e622ba285c75f0eba1dbc3b689251262147c32b865b125a24e4280c7ab1221139e32d8887126109ce5d68b2511b504462b087790f1d03ee1c6830104e61012010c11101f62434075874500420c3441a8924861b0164016802b0a5a133c08f886d0a29044601080fb121a1d14490891900b200c4016802b0022003c00681b3022224fc3b383cd0a16236c29684cf09ce140408f88d50ab6037c3ba830c8f27199c325450b9232044449f8021178224b2088c79301f624343a2802100b206cc088850b0b7a220c431892491070164018802d00ba14b43ab85990a01218e0108835925a2c4448c479392322e5c53580fb121a1d140108059036604442858753123200c4016802b023e141406f89250eca0034008800f022216f44498021125a2a8430085c5010e016464289190e8a24845358793113e0fcc1bd82b1055a2f24328479385ba0f1c3c388348bab09941bd450b805a00ac2858511023d139e296812687b3200c195c83903d1044648c81110eca00844968011001e00343b7851d0a3e236c093c4cf0eae2fda088c745004201640d9891905fe016c008800f001a23541e183d9172e1d14490838f004224b407d890d12320b74016802b0022003c006811f01be1d9419088690ff223a442e887d0602101c5df8a7d0eda236c2ea84cf17ee1e4c3ad86271261008602d805905fe1d1408883c3004224fc2d980fb121a0cac1ec89190eca049a1ecc74512422464535805b0022003c00683c5078e227c1b988630f890cae298802d0056068c075811e824f0034008800f004224fc2d9811111aa03ec4868531024e1de45f28892824f246416e8745124200340078011022223541c780fb121a14c4010893f024e037c190830d10d2156c42e873d09ce2492093c38f0a6200b40158011001e003408f8ad51606065c4928893080e158443d88e9170900863a28921001a003c008811111aa0e3c07d890d0a62246416e8909120a00b40158767079a1dd4010832101be047c0cb840710fa21e442f8ab706061ec424a83d901320382010c775071e2424482802110d21fe4474885d10fa23ec6378a690602232c20387b30f62125413b847302b20a5c0bc8aae82230cac49f800d0022003c08885ad11261dfc2cf8745124224641e6876701f6243429882dd005a00ac59388fb11fe1fe43fb8321063e037c08f81970812225c3b6411192320cac49f8767001a004400781110fa62c6400f411181f6243429885131232) (ReplayFast.packedGroup 6 0x1ad43d0409396ca265429a8097012626c4048871081272d944ca852901252e1e2b7878e96cb2e1c4d8876316ca025c048853117652e1e5b285310127025c04980ab0b6617da5bec34318391e5626f879496cf07cc18c4b6592fa148c2978bb90ee52d7e3bd83810f192d6e3a884db01b20c625a1c4690aa12c663318a7286cb16b42a940579686015c30683651632025c048844696ab14745d24b438a3a015c30683651632268404b8091089219945d289a8966f0c5c051889e86cb1d1c3a680ab0a56140c1b280a315112c9604b8091087a1122591c14506f12c7e34f862c8237046c06e49038ec6240a58ec0e715892bae3538aea91331a7444c4b19884a1102589c1450aad2c263aa8640960302540488217068e091257dc75f01a6140a21ac435084d2bce1c089fa95e30b4c395431b8cc60c6a1d9c3b306192b8e1d28c2a958f1a6c33d4ac384ce1a52553c317062605ac5534abd85da0c4c558c3a107460192556c75d05de184c18b83130c7a19040b58487154f0a3403246a98c3a19fc1458ac311610e2e3c5878f0d520e2c3ff44cb891205bc03244c98992132a162ca8918e619444b480e70c3200fa01dc4bd0cca26242978c5b00760b145538aad08820ef42438ab1157a24c42da85f70306146255ec6f70b621292558c6f9054f1944153872c955b2624332852f097a316c55382c5099e2a241b381910b6224c437c8a9318e6235c3a380a30a050b1601d89890cca14bc25e8c5b154e12145b1858915120d9c03281910bc216c449882c516c100ee4c486650a5e12f462d8aa7089a18344208b3f0c9e1be449885b50a3203ac0788033042200ea553c01d09b210944b485130c9e1be44844a9f953e1634459889315430e9c3d14a9f8f4a1e841d4889294e30c341db87a494d712f429a85f4934b1f2c58689411262171c4c2c3eb0f8125063e5893f8e1624e61f487be9263262400a8013002e235a496c7b1092a021c14b8a80924b28b450e8bfd141509be178861505de1d0c17582ed04de11f421186490ca608845ea831b8cce1b72188c31b0e960c42490c0d30ebe0c5248ec4bd0fb217fa48ccacd1709245602888c70d6124463128726921b033406a81488bcf13442f38b7e915f25f400a8017002622ba429c2dd063d00360068852921300344c24119801a0462478c00d11e121660068858920b003465a4843801a210a47ac00d19c523860068c7e91b7003463c48d9801a323203ec00d00f923560068c7680f7003403d403d801a00f203fc00d00fd00fe006803e91a7003461948bf801a303a36ac00d0da922ce0068c0c9163003458f48a5801a314244fc00d180d225e0068b7c912b00345b34893801a2c4a431c00d15c520d600688e0900b003456347e7801a2d6a39ec00d15791b0600688be80cb00340324501801a2ab2186c00d0d8105e60b7816306ed049e23c846a80b300343a7803f024d00b6006803d151100ae3dd851a8053003401f803d061a00a417583368053003401687cb11921d8c3eb88d302f2007c3ac83af00f600f403e807f0052100401587a900b2016c39e870d0a0217243a187ab8e9a146a3a1c00d12811cf600687590f5223243b1801f00fe185434a847b0a0211aa02dc27d04d101660068179005a1f2c3eb88c900521d641d7807b00fa100401587a9061a1d8c469801f06260c6c3a78059001a00fc02d88db178e049e32a864e80b700343ac8877181e13ec6508a7511490166006803f00fa01fc386865280570c3401687cb11921d641d7805906260034186802d0f9623240bc8759075e01f443b805905160c5402d88a503f223c416b8165082900a6006830d005a1f2c46487630fae234c0bc801f0eb20ebc43b82ed16460c5401488fb104a1cf43d4802b100a057c47881268e7b003405782ed00f621dc2ad816d0a02224c0a4837904fa303c46d851f154d14060068877157a15f40fd88db16aa2292014c00d05da1d8c3ac807b10ee00a43d4816d0e7a22cc28083c50e861ecc2d088930c2a30923a1c7630efe224c2be8bbf11b5140600682ed15e60dcc28081488e7b003443b86e1174e2e242d083c511260dcc280c27d157900a6176802b00521b84459430d805a1f5c4698179003e0d241a588a1115e045e32e8c5e805b00340bc8759075e01f4016811706920b5c14387a2822f003401681790eb20ebc03e8877163a1e8c015828709120b5c03286d702da07e418d402d8eb20ebc3d2800d075e0c3420f875910ee00b465a817900f61e8c47884890dae0a2c189831b0ea2140408b8c328a0306c42c380d8861b00343ac83af10ee00b40bc801f067a235c3d188f1005e2292016c00d02f2007c1d7887700be0c3420f8349067a228446b87650cba2c746068c0f00590c363ac83af02d21e920bcc759075e1f540bc86cd0f4505e63ea8759075e1e940068179067a235c3b2834b115e0d24450875910ee1f541d78c0d11a614943d186c517322292126c169036105e63ac88770faa0ebc0bc82d305a21e8c006875916261b144b0816d0f4905e600687d50eb20ebc580841e80b305e4006875900b20edc3d2874f0f5a00ac03e807f049a1c344a0424d801a00fc39087170c9505e6006887702f10166006887700b205e64788b13024f229402dcbeb003d01663b185910b1a236c5df88d2805700ac006803f0c2a))) (q (q (ReplayFast.packedGroup 6 0x242208cc055023123c602a88f090b3015442c490580aa2412421c0551085238602a88e091b7015446d48d980aa236246ac05511a9005602a801480270154009401780aa005a649c055192522fe02a88be8dab015436a48b380aa22ca458c0551161229602a88a4912f015444b489580aa2252449c0551125218e02a8862906b015441a480580aa20123f3c0550fcd1cf602a873c8d830154360403380aa00ca032c05500c9140602a8500861b01541864cab8cca1bdc3284ca980ae19425d7c347175d329e35a8692994301542bf857b00c93276267852d0a0932663af875109a6135418b81eb00792c7e3018b1e991b16cc2948512990b0d1c65d4c8385160c6263fc7bf12fa0cea63cc4870912141a3fdc05503f21d743fd8641090e2a9a63bca65079a28aa558c055156131d6144816f077d31ae146828b06210a7e14f8b5e98ab033c1a5896098a3159c5874c4b80aa0c343484c418a26146c29980f6895b015400b84ac987b064c62a4c358e9e193c4b48c33856a0882610c0550b0a16240324c1b9832299c3bc8a4898331dd43bf8a4684d31a5434782b104d1303e34786930c3a0abc1344a7180aa29c43d04c0d80aa10f40e2863b0c822554244828b00c9119600e846504d5301e02a846100ca15e409b8552980319a43274bdb81e60cea5ecc70b0f8926b60c489ac97af197c3254bcd8cc2192a5e4c21d00fd20f63ec8af0906f20f441b4bc7835a17f25c6c66f0e650a861f583e905412d6e168841e966b03c403d4b25831e02b2582c0e300f52c063a5819103260cd257bc27b05a917ae02a85eb035622943974ac794de2cac5af4ac38422090a55fc21f0c952a3e3bb8bd9161d2a0e3a386488d5301542348461027a051403286a900f929ce5af8b2b00e529b64f382e513c921be437878a9363017c2ce49ad814e051a4d4c055002604624d0c5db1466158451f499d932a15642a88163090216724cac49908ee12fa0dac213066506ce0d981b502ca0114091499180aa1d2c3a38265116126360b583c29313171438287bc8883112c226847f08812606022824692fb0ad402b495181ea145202bc05500ad246602a85c7192600540098931007e00f419d402585fe009205fc223017d071e3d681c6800f0bfc00344358c3610d2462c4cf1189165e17b89508b27164c0308596804b088c01240bf8f5a02fa44cc7771131071e17f81c6800f1eb400348f58f02300221ac459086923163a48b5a90ef1d7c3d245a385be168a3cdc78118311bae3018ac680e71e0403944eb8ece2a0a1c4c77b07110c263c18cd085c71d3428b42bb8ef62f2210dc619043509c63c08af684831e0460d41fd8c3a2b0a055c34314d9025e3ad82ba812b14a4462400984e20022049c2ad19d1016e0e5805a8123029c17140798e1201d4327407780aa004c00b80150e8501d602a8b0480af005447a405580f201d403b8093133a2e344d08877054207f402a87550eb626b44ca85670a3e13ac476891880ab2e344d0866100aa02ac4ca40558126267428f8055135a025c04a805713522f5c39987c71319015e049899d0a3e024402b87730cba29ca048c9890eca2cd4049899d13121d945c689a1151e1e6a02ac093133a024434c86eb132a0154588898880ab024434c86eb132a015c5c689a10c7a0774120897d00aa2c044c0424183fa01e403b807510ee0a841c78093133a02f41848abf048107f65c689a103fa2c944ca41fd932207f44c08093133a147c53e8bcd131107f64c88093133a025c04a8c0717b626b404886990dd6265428f87730ede19743b189a913621f3c399405581221a6443b8223171a268402b80550c7a07f40e48bc68dd72e344d080570dd52f6e6038991171a268460689a90cba2f6c59e8a8e97b7024c4ce8c0d135219745ed4c0d812e02545eb87d50e65301e5c6866113412ff621e85068b9f0cf41f38332815702ac5c685cf13412f1e02b864e90ef21dc4c48765178e1dba43bc877178f024c4ce8525178e25f25fbc6f5108121de19682eb171a26843ae80570ea62e8443b489f8eba00640f9889e97d70e3c5e94be7899e1d4a5f1c1c90c9d2f7617580ed06820cda06bc01901ad2f5e5c689a10d321b1404889ac96cb1d543d04b5983921902275c093133a2e344d0851f00f201dc03a875d05421d242b388250ede29f439c898916b2207c4be409196ca2654049899d0ace025c0488bd711da209428f8bbf0ee61ce432a84eb085211225ebc093133a2d944ca85670f161cd40498bbf13392f365c689a1012a02443318b7a97930e1c3c64b65971a2684592cb650caa2c92567c207159d2ec60e581fe972f1d641d287a89723099c3484b8d971a2d965b2876513122ec43b94b8d971a26c430f86550cae26a45c886ef172d2f1e049899d0a3a147c055899501a61d7c4194bc181a61d7c18c4ab389ae2aca3a0c74111da2a4439a876c841f083c19940db8032036a5cec3c717390a56203840b052a0afa43bc4db09b221da5dcc01d08812ede16e8322976b0f9c5b74bb38a4a2e925d8c093133a147c292899515be25f25c6cb8d1636195402b865b14e729cc4c0410583360412466c1c903fd1b8637088cd0e2922e62af8b49165622e25ccc247048a07241014b498b422d225cbc05718e52e364c4876716cb025c048876d0ede195428e844c8e23) (ReplayFast.packedGroup 6 0x5222dc0f507ca0cea021c45b008603cc544404388b62b7c0218a89060b1d8c49a874b0e9e0cbc32783050caa02e2182c50f180200cc218896d0b4a109c2ef89948087116c544876308b62b7c07a804311920c1410f821700ae11c60198542860b33a407a8adf0ca6340c68b803306ce14ac218854312da109c4ca84770b5a11ba021c76319d203d4194845b15be272c10e8ba118021d8c67486531a06298436f8655008631ec08c84a301732cf428940438ec6278c32a89f914ca26bc49e873b0e6a07743308a5b040a129c34d826d116a22f445b836d10ca233c375830517661c4c24680b908e2010a22dc76314ca28f4439845b1156207c4e548ab8ec628f4291888915de278a444c74f0e29116e3b1845b01da33a44e58cfd13c61c5610b8c0088b71d8c38a89e30cba336c4e5834508b60cda439c76301e60bdc40f8715139633f44f147eb85ee087c1f18bda8e2b0d0c13a45d7951203cc674454386ce14ac24d896c86d31a6c1b4445b925a342a1eac2a90e5d0ca63b183d50fd6341c194859f170a272c175873908b62f242a188c901e62f6c28b8adb043e242428e8a2f14a6066c5448a3d0bae004c0c685bf015a2924057855d10e613b22ebc4a31082346a2a1c3290a8606443b183d50c2e1fac683845b1792278c17587350bae16c400b821f0666194c327833d0dbe34046818661145e29945308a5b0d361c5446888cf0bde20045ca86eb0852114421345d786521d8c1ea85430322185c5c289cb08b6294c29285d7002e087c32786611a1d175e3b18617094631cc4208a651766296a2a1c76307aa185c3f58d0708b62f24194859f170a272c17587390e6a0cec28b8adb043e1474517890914a6066c68c89690946005c2df8a49151228f42ae8c5f0bae320445584331112109c22885429a3333d44e5445b8ec62e141ea89cb0652064c22d80750b62294c10b87eb1a2a3464324860d1a37320462f4d198ec6272c2d88cf599ea294a22dc76307aa0ca43f58d15170a272c32986510e9a185c46480f3095a145c22d866514c934560c984a3056e2fc6009801711911fae194821d0c321fac5e48d110ca51fae3b183d513c61d8c1ea8bf10c32087419482eb0e6e2e8432986610cca1b7c2518a5b14ca34445b88333032226a4681833d18f6298451781dd0d361fac3164d118946064c15b801497e319545d0432997e21d8c1ea8ab90652232430b84d90a36144c1988d098a3a2fba194cba10caa0ca459e851888b7278c08b8d1486531d8c1ea8619043a194c36f8ba10caa34445178bf105d6063c1948d091a062994530866114b6116c34d88cf0e2a30044f14d1187aa1d8c1758bf1067a0f946888a651a3219745c289cb06ce336c51e4ab981e6136c28d445b900222dc39b8735043a186419b86530dbe340c530869b08b618b41248ab89a330f543b189e3042e12b40798d1799d2300268ac52f14a5344e1f2807505d60cf41f189a9066d3446684851b066e136c26c8d0b843a2322684c0f3066234046774bf18ec60f545c289cb1a12342c5f885130a3a343e5e48d0d99021dca685c0f3099e136451e88c90a460cb45d04d0996e2146c683c4db09b22322682caef14c9340e38187011351340637b86f9135133fe3988729050e0b521eaccf907a933f632e8cda99f720e44014cf98b8e03d41fc808116e2301c28d84db00f5338e37a87cf0f8509a6234826897930bac19f8c1c87ab0f5467185b30f5522be10e8619002a1c2432947ab8a5e1462256c2eb067e09d21eac3d507ee338c25687b70f721964603851b0e9a136c5e486528cb31eac03b44ad99c60f541fb8b8519f2226c67d87bd0e121bd46038659002612b400a88af022e007a67dc3d507ee2e143dd85c5192632a432c8cf5115d33e6586807487ab0bac671833b07aa087c67bc5c500ad33d632a8c5e87ab0bac671833b043e0f5402b4cf380661132678c2eb067e06d2671c0f319b2338c677c65319d3186430b803c99c703cc198821f092e0462670c28305ad3376334865099b7148c3b94cd98e121c2c4d44b4d8eb22d3266bc81b096212941de8446980f324c26c851a970b2f74465c21d125a232c01f492d89b2207a465c4db103d0fc61f887c4915316bc60348378eb630322ecc8a90bb11b9e37486e68f3f0fac3df43ab8eb21e7c1d54809819e0c521d5c315019e224a13ac217066d089629d82eb17ba03b465d8b6b168201d2104c3ad0756019202ec38f00ba101418080fb044a082441b81e882b30e3c3ba887d11da23ec465840718de2e1413a892d02b22022668c74d0d2e23ac0494c4f874e313a667c7c918911b8e2ff86e30be9331e3c287831425225e44b8757198e33363d187a10b1e0032665c1ed0c8133263d287a1198f1b2c0064cc183e6190a58bc7cf19821bf437d801507d62c5a662c263002933063de87bf032616dc1f48014997b1d443a481ef076a0c6265cc70b0f7d31f665c83b5076e31f265cc7510e920c6465c84f311e21ea265cc7510e92035418c439d873a0e6c03243a987520e9c0324cb58f4a1e841d488f098fb1d243a6806511e231f254fc7d3153d32ce1ed8332955314f44a48aa8995f1d3462c43b394b2196c4f0405580aa0eca265c05509952a9e02a8aa6957b015455e4a9f80aa2a7a556c0551559004602a8010801b0154006490980aa)) (q (ReplayFast.packedGroup 6 0x1984420864f0cb233640e48a07031e03ac3208ccf136e10a450585230ac222621b6c02b0ec61d945068105140616cc26d8c58820b1d940158041141202e43b18a0d0b8219a408286511082192439d8a050e9a1bac28d80e709490416015876501721d8c50687091262171c07886eb00561d9405c8763141a1c2449885c701e21b7c2e089fd00822824600821111ae301c07589b7020a2ecc50241058ec61d940158a0d0172301c06f84d90082282431d86690cb2281c38989ff0a3e1cdc39a843317aa109c4f28451020a19ec1b688208c7719a432c8a070d321a6c34e8a0514161834420875518021c244be863b0e76084421988d701e3136c078851a8cb3185437f86488b831d940158763141a02e438989ff0a3e010450485a395de273a2a2c4cf0a5b14b457d454383ea0c4205cc76500561d8c506870b0172041e10a8cdc8173041c3b187650056283438580b913fa150c2d987d10f85150e3b2802b0ec6283405c89fd0e16041c6138a01060b280c420876500561d8c50689a51416157c0208a09139e197439b8735140a1a9c5758c2f085223b42f7830513ca22b44ff8117094b2ecc4db41178ebe151205cc7650056010450489cf0cba1d8c506870b020e309c2a184a50f92280c05c88ad13fd02e610d8117136e14cc04284cf0eae02e437588d70ca610c415685a512aa109c23d8c4b08dd15160698c9c894b12942a1c7650056041c3b18cb9141912963b2802b0082100c0838763141a1c2c3f185b30f89041e3b1876500562834385804114120acc08387b9094a273c329874d0dd632bc05c8a02894b0acc3b18765005628343858cdc877b039c28d419b8c1a198c325412b82563292083c76500561d8c50682b30e16194c3b2802b0ec62834159870b008228243a686eb0f7a16cc50180b919ba273a05cc117163a26da020c7630eca00ac50686f5008227f43e78b0d0f7e1e7c1f4893080831d8c3b2802b141a1bd42d18659008202e42cf85b30b8e17142de873b140601d4500821509de273c5058c730abe00ac3b28a050c2a1bac5038c87161e1d0447389e51102151205cc6590ec61d940158a0d0dea02e42e086190f8a0acc11040b98eca00ac3b18a0d00821bd433380b90a861bac32440b98cb20854333804100ae2cfc3a680b88083196401587650b4628143b18a0d0dea19543b4865b139e0854324803b0c0a1d343758a03140e1c4c4ff873b17d2146c50580df01ce03c462889b700ae23b40cd84b30b36041c2528041077a112239dc5c719ed1c4e1b38a890b8e17144d442c58cca0b12375c6190c2e235a32cc76500561d8c506862d8dea199432845e18f8e225a2a2c2f10056136c3b287390e6a317c2a289b70252031407380ac8b8300ac3b28763151a28322d1c02b0ec61d945fb8a0c8a87136c0788b3d0a290c1639b81e50c59010e3ad860d0cc23032015c02b00861d9400f405993b21974527401f803e171c2e280590f721ed408d89190e9e01da08dc21f02361d3c329411b843e046a02cc01f0b8a171c02c80f305ee004c1fb8c7e80b3007c2e285c700b21efc1fb811900ee32a417186551679016600f85c50b8e1c2c3dd8c93123222bc3a88059167a234a00fcab9060a1ef437a801e860b150c3e28bd9060a2dc428d8c070ea200fc19d454387ee0fe43db88af0a8601fc30b8c070662194a2a1c1190cb1007e58687c10f7a0da41fb83f9060a22bc00985191142007c28e8aee8a431d6c43044f981da2ba2277c6fd11050da61fb83f9002d0ce6109833886af17942f084fe866716dc551423d858e08f2015c02b00850cbe3848650805719a410b8c01152a19443a6811b060a00aa194c6f50f250c1607a8cd88237046c19d8bdb19b233ba08dc3f90b81010e3b1811b0086341c10e875106761d3432984f91a12146208dc7630086341c10e84cf147a1d3419489f901da03d44e5864f0ca6123432a8d0314ca2984600866113c60da452d40438ec6046c19780ed01ea03cc4e58043043e087402b88c90a26128c2d88cf512d1010e197876301e633a407689cb0236010c1948c010a26193c32984ef06ae199427c852306660c1451e44ef865e03cc6748bee865f145c08dc51d06521d8c4fc8043145e046c06f80ed01e6143c4e58ce9065e278c10b8bee865f14743b1873b0e720d9c2978a3d14a602f4290810514ce208c55d885d09de2e045de87730852296c0ee86551611046e28e87630a36046c6868669065d13e66888d14865f085c5d08651152a345419d411b903e1d8c19689e30a361474194804302363412196c60d163109e6331864e8237183432f8b3f0c9e2e84324821712fa34541ab859716021c4c4644043865a0cbc021811b0ea5010e332804282370cbc19683290ec6150c10b89e3043a087c0218b3f0c0a015c5b580f507ca272c01985170a360cd428e8909031a16fc5298a49023602b44648d0d0866109c22484b908dd046e28e89f90e761ce427c811b147a05ac2ae837504f2287c0f285a314b61d54533432f8ec6150c10b821d0c2e18344648c8101e61baa196c7630a86085c10e83290e9e1d2c49a832f0a2e147419687630ee63204389c433197d150e02187630a861d3c17a864f0ca6195437b86f917e203d4375cb3d0a2d150e3b1845b091a32ac5f883e30df21fac677833a891b186432986f70df2) (ReplayFast.packedGroup 6 0x27ba683c75709fd083e17a820e9a0b0e743614cfd8e8e0c4a67bc75f074207d4176831284d3007430d826899eb0d3c0d6841e91d7186c23488ea99df11840fe4c3788c205b40324b2585f630dc592801299cf1d5c2d248d98c3a0be446c4cd783fa2efc662c461073932a6292897a994b022c0468408970f1d6400687a88d870dd41b9813d170d1abe3c086c287231abc1c88c3891ef186c47b4b8784be0192245c46109150e5e1cb8b86976309f45d840b98fb206b405c4c9d873e1e9a58fc1e5163d325668983348adf07ec39e87a88adb15bc2b687fe992715640b1885881cb039401e468d90ba23a415d8a770d321a3263fc38705be0d6a5bfcca116fd1cbe37d872e98ef0fbc1f6801496470bec5914b2d965a1ec261bc1450f2a09441ba8559194215d40b7847b0b39104e2fa84130bed04161a58104953b1bcc54e49318f7230da2bac57512612fc61ee8bf098e32ae4638446388c6005a4d8c063136131c6613851a98bf2f7c1bc82af04d530b614483c2984f1844309803c982b137400b81430ab1303e60a8b58981b0ac41568652980f16ec2df80169807128c38645678ace29325fac373054a105a5f8c2cb08352f6e1e18372974f1ecc5ed8ba717492fbe24d84a30e5d2f6e5148b27140d2f1e26e807102ee2c2400b4bbf85f230b25cac2f917292a8e37e87cf15452ef625186529767096c0ed4ba598ee28225cac26706f5159e2b38a369013202400a404189a22b840208bf3170b020c0a34b4f92e21e3a58ec4d7163923d647a8b4f1431071e50d81c713e92e06053803c96b3339c50f4ad389ae2b4a5aaca1d142a159c5084b4f974e286a0bbc46702ed2d0e1af8b3386b62c860bd813084a70d7c1ae829b04a52bae09b80648e871dec575415d82c2057203bc07704361d0a58ec5ad0aa12c66051803c96270d544854903940a281c4818a08961f0d2418b4b098d1e0ac434a4b018e0e325257dc1f50ec927ee50783cd13f52bbe0d2891c95d70e1c1af48d38a2e028c4694adb8c3a33143484141826e050456d806495d3145c3a980f30c3a00f2570c5511586155a56dcca300f529b65fa8a6c958706340a34abb835a247253fca1d07a6282a315ca5b14c2299c3158a7f161d2ace50b83cb144d2a8e165872e952b2ccc4ee491992321e3c5878c0294eb097c34a49a586ce2a242dd89a892f31d4c17d82f911a5234617688d092db063c4d4493d8ea625e4178807a926b014c50f49318af20192496c2ef05e2234a48dc16d02de0c62477c08311dd1436104850c8edb0bac3b64381870e0e044f44919942e211c513491784120c521eac2b707a923be042840091af14644d68558906b0b4441a48d195620c62467c2b7192a303a461c4df162522f60dd805c916f082418c48b585be0dfc1ae48ab95c2246a450c08507f5226628e876f80561dba44bca1714ea286a441c02b14e922061758b4c90e7137426f807e90cb28445e18a14906b1f5439747858f0a1e043be8a188f0b287c3c28a60828f02940a3482598e228743c28a5e904725743c6462b8c56299a3f5c95d0fd62962410cb391419202613081da8fd7297c34d8a628ed300ac52d8a7514c91ce639c87688fd3063c28c47bb92e21e0450e47b9856e0abc34847698ed2299a3dbc7d90e5d17062e08a3c8f3f2ccc4f1479387f20fdc00a414782be051a3bbc2df16411dce40287a88edb08243b5c33d0625196632c8a348ed31dd43be8a5e8ecb1d7c1894763869624823a0c9e30dca296a39cc7750eee298239bca590dd72784372c02b166519662b38a4a8c8319542d1463b8056298c53a8a588c4300ac4fa8a7513e1179e3ec8bc68b83147c2d68a528b4700ac3b6454d89ba2d0a286c1f906920c42276c7d70c4220d222ac02b177d114e00a8bf088a31f64372430580561daa125c2d30cce09120dcc3b50d9a3132020c4d10bce2fcc2ab402b80561d940204173885e112423b8426820b0194104880881e307ac56140bb890a082205cc4bd169d02ce25e85fa808302e43b18a0d016601041b389fe816717142e3893080831d8c506810501e2144c28c874d09b2136c26b803d140201040758cd90f7a194c3e88211060901063b18a0d020a269450580f10a26135c500856109b6146426c803d0372010450487390e6e1cd44a78987122e26dc07b852302e60fac3e286df0dfe281c34e854d11da23bc41288c309da19f433d80b30176115422984570fd21f94540824b0ffd03c60208a0901e22d5450241198e8e1d3c18b40f18a3a01045048763141a041405c81190a66170407884510b4609e6306821104f1114605c8763141a269450585330b820fac286860d0082282439b8735007a129436f86ff140e1a741dd8a030ace10cc2a6842711de1144461867a894b183425245c18c1a03dc66c8019094b19243298663044104660208a090ec6283408280b90e7226945058ab31402158428d84db180e235c3a4811907d624c41b6c70910810466306851d134a282c3e286ff140e198444c864f08522d62082c105140614bc1b686eb020a280c0208a0913fa13843b18a0d0172144c44685190ea2136426b803d1402129450286570b8203ac08c8cd919ae0ccc329810b0226011450581c9062e273c353874113c917060208a09136e148c5d244a586da1bac0828a03008228243b18a0d0e72))))) (q (q (q (q (ReplayFast.packedGroup 6 0x82462880649863085416382448a870d3c02288c1089a112c0d3847f0412150c03240e381c606846184be18c1a2f826c9c49d094617f227bc58b0019004e28a80eb0025122e3fc815882bf13dc0af884b061a122a6c7c60d0ea526966c989a49b0318346ca49a58c7616b44d248ad915a28f24d2c9a51b1e36026ccc4551471363e6c785a2934b1d5c2be84d10b4619542df852b134a169425584750862234a6cbc88314b536562d1876f0caa147441b4d938b4619541c5860d0b76353a6c8ca3d08aa294a6c7c657128b292c22a8a348d731ae44a2872a9b1b0a1c146841a9b1707ec31e44218262094a0a8c17502a21082351c6a30d4a200a624cc49056e1ef22dec5bd14712c0e28e8b029a9728e469fc88314690e060d083809a531bf432c45bd975a271a1c5c5bd09ae0e2a68dcd29143134663b7856d9a363462194c2110651004e0098d4a871722642894389871215b41c5436987f20da40098d3e9b131d1c30c890a9b0f09f41354d8583f20d341894d6f85d603a46b749df891e277c52b448f8cba123a620c01b1881360e508851f14292f5e3068bd69b0328e422a8a4e9aff190467543c1882e10741ce8209051a059c1e04d7d8dca2752392c725054a1a42197c217065d35ee1fb821905ea0cea5c9c319062a07ac1aa49df8cb6277a5bfca1513722e4c5074aeb95d62dfa641c4cb1905332e3368cca9af319042224c65869e3192017ca6314b200bc5054d77970e00346414d7594be180c52c4d7393ea195c4f84d71806611220a0c54d0aa2154c2308137114a05025a1c24916852c86590835e9adf0d0419a4d6d869a1fea147ca630cae2962119c2cd082a08cc147419b842a066a6b5c4d10afa1d5c2834d6994ae1b944ef4d6785da23441d0827d06f12b862688ae10a051936381864c9acb2cb45e94d638e061a5a6b0c3ff1a71357e13d826a9abb28b41e68a0a9ab7128c3244d399a720dea633c06118cd356623387010a95355e12d8378964b0abc5924d55856e1c326a9c03f0c9d352e00b80151a95354630b86191a95118e042808309ba118c2a84d4f8c9e192415a870c99db33b45294bd38c9e25f432448f7886623da596c4a10c912c8e1578b2305f201f2595c7750f662cac61c416582ca107a557c60f04be216434a49a390b62f4a4b5c775165924ce499896b13462aba6a6c92f12ce267c5574d4b807a146a102c20518f53526164821304890abe15783789a8f1ccc39482ab05a93516226844b08fe12fa6a1c44b084a11020dac2f307da06d26a0c28d07852d160768b4492630a244984d3f807a00fc19b486b90d61ec269ec46710e6155a174c2e900151b1e3638c1e8db3018402f86d88d83017c0fd86c091932ac4032813d18a9230e46188c8957b0bb45588abd062a07ec06780649a77190431e4d3984a209aa69bc3f50f8134d63bd878114cd326e3c082e519350ce61a383389a671bf43df4c5f89ca0c0a5b6c2cd03ee260258ac7ff0fca210e05b83028dd312e458a42a38dd20a8a1c5c38907151b8634d86e082370fdc08d46a98b961aa21d6c3ad108506e63ac87d3037222cc66444ed8eaa1f5c2768b6d10092b763b38adc87171dec1c54629805618a25d3c7ad174d2c960a28b248dc31df437044e38056138a012c7ad00492fd61ee8bf498ab0bb462f479f80561e7a46bc4d711ad046e385811a8d5300ac00346858d0a1aa2421c05f18a917b63aa8842817f0bfc05f45eb8bda17aa2bcc5af0af1010627d804090130be440442258682089261ac01d18692cc60158b3091c31d6c4704d318ea2144a05dc4cf0175348e0158b8e92eb1d744ba4d078b72348a319c7470c6531c63a68c70906b1b3441a474385be1d0a3bbc77b0eed13b63aa84ec974718645d14bcd8c1a2f32666c759199913e62d984f894e31d6453847fd8ece1ff25e5c02b1795236e30e88da975b00ac5d64c0f86b2303a5afc7cf16bd07c630981f0910315f468347bb867a2202232c08508c9108e3d687ba824f108c09344cb851a132a4c0c34f1301102e045808d081533ae35d875519d52ab60f98aac9a5f0a0c399405b9612016c34a4d2d91421f121c1c38302b1122e2458b869a57122436e49758c2625d244fc2ef113d0a161418285063124ee0e4803e86e30dc449d41f18eaa1b440f886429a5327cc5c58a28953700ac50b8a9b1435228604188a082c320442a9828902c20192693ca2b06fe27d2692c4a1084e01fa691c7d1130915e642c867f0af204dc2aa4d2188f6154a649c9b10aa509a6234854d192609a2319c74f0c660c4a1dfc50104fe0efa68fc185031e049263fc34903d60c4248bc349122d0dc6230837098a30b3420a4b5f8dfa0fa43e14b558ef631fa48cc6fd135120961e287c28cb30fdc3df4567904a24645aa86590ace1a7c5af8a2118a2289257ec1ab0bf50e061a7841c84e70e0413942bf82622bf415f4bc78c3611a45e348f789ba23da68ec0e7007924b612f892d15562322594cae11651346e2928523146534664de851f1381345e4f78525136924b612f8b22847b294429289c8817714cc08b80bb086224b205dc1170a5a02ec3b1420d841a08f268ac26703b5344e0b2816706292ece17c8bb29a1f0be41bc4ce583263392157c2af06e917ae16586f30bd5036600c80d89a0f13446834d0b86fe1012684ca1505be) (ReplayFast.packedGroup 6 0x18f2379c6f10de6015a454c8a900e137266e08d8e9b3b020c6ce4dc785da0de2602c2e5106230126e2c69109421a526e1c7010ca5370626d84d900f5354e42583748bab0fb42ea43fd810602141fe418b86f20dcc0c583fe9827304c3d14d1387ea0fcc02b4795819601ea2a6c54d0f2a01ea687c60d16ba18f42438aa69997344c0d84acb89ba2b2a63fc2671a1d2bf63ec8afc98f31354269807b0e921d3421e8cca98d710c42224b2d8c2e2c3e28985b11207145c67b851284f31984051851d04f2010a2c4c75f01aa162428142798ebe1354269807b03e619ca051c51d01461d343a484d909b601ec481866103e609e4420863d0066113438c89170b4619744d9852313a9245e4e385231471240e28e80a30e9a136426d807b0c8211043278211006508d645985f514e21e8424186d6814715b428e85170a2606442d680a319d2029e32086628147190428e85130a2e064400d80a3122e029c07982f10ff6167c33184410c021d1c30a8033161e08ec11a831519ba0df42518cd900ae355401585c905620dec4818209001a27ec5964b0f80361474289851703221fec22080330cc618543a386010146245c05380f305e2167c59b8319161e08dc1be8cdd0946336402b8d5500561724158837b13f6240c0068b2d8fd62cb42918d4a965b272c59589c8920700ac25b8c5b0852225c2d187691b5e0e0c48184c31935245e3fd86651b6e198c2208651006608dc11a81188ff7183433086628e2f0a2c0ff46639ab62f4a03ec66300f90e0e1c18a408e1b0f7c1b946818e02193638180568a1b0f7c02b40298e9e185c30c8029169911f626f84dd00f50f064ac876e8707195c522407d8c1a1fea016c349005a01fc243847d09120f0403e83af0eca07ac1c1407d805a01fc243848907822f541a4807d042207ac30c81db0a1a1b4c3408cdc8a1b199c169823e87831d7c06684d50a0d0e0e03d861709a6109a03ec38300f701ec03e4383805a134c03f848708fa09be30b842680ff0d246458209070500b63a782ef05e219a46a984310cd20bc4177874f1aa61d44137807f0cd200b45ea86d305a60bc4177874f1aa61d441a48209084e19246b28717078101fe334802d05e20bbc3a78d530ea20d24431843117aa143436b828b00fd14363a8874f04dd01fe36b82cd047e08542138649165a1c341c5846e80fb01fc03e80568783107c0c283c0805b00b41778751019a18546a98431084e19fc324426f88fa109a016c6150ebe19a4286864d005a31e4137450d8ebe1d4426a84d3161e07ac6a9426f869231ac28689170dba1bb4137402d869231ac3af8055117e2d3463f875105e200b421885069b7f115451e4dbd8dda36ee30a8c729b7304dc2ab4db78df21bdc02b4db59212146a215c615085536ce30a88d4927f1f4449f4db18b8a171c08380569b5f28d432b8a389b5b09ec16b4cbb868232ea273c98d15aa16cc2c480f509cd36ae4418a269b531f342d987c2975f0724110486f898621ba197c3f707f20cbc02b41b3869a19b43ae81f91ada2ab46d48b5c830f011466980ed175e061c0d94da985e210cc6a94da781d62a226d2c5c70b8a015a594cca116512ede01a8037176e253a2f6c4850bd9368e1fc80569b431e942c68904920f288c4eb8907148113ce45f84f31979367e24384fe9b3b02141ff4d9b99223512545c2ed074a31343d28a8b11e21b440b1891b03e631526cac5a100e531262d98c489aaf0ed46264d518cb62c7a40cc5351031350e3e4802109ee1e8a0f0c1e10992224268fc30d0f5126a6169866f1845015e02b876e8c5f130c3178b48841b0f3416e820c80af015c2d142e38eae161c281405780ae26a428e865505c6193a43fc6c510fd071629a85870389312e02f825f1895318e3ea8c629a0313fc2a38426924b249450e82e514150ef6324874d077a354267bc19117a533366ad8bd30322145a647cce108290a7e14f8c8e986730cc3274c87958a31cc0758d0098cb0ebc36287d5189906be2428319123613ec2ca41698bea17f40b481ae98a30d2467b48c3978e230a618c997071626ba607c779141a0e2c5004bb5843a192a5bdccab13512bce47d87f90ff927f64fe8af314152d661bc837303161fd24fdcb59181e27ea5b1cc8714152bee50083cd144526865168561144126362d985f49183084c5da47b184a226341ba479b896217d238ec2af1ac116ae3cd89fb0f6112963be877f1485112617c8d5687072bec032438183f60192170c9a1148e29442ae8a3a84971d243a58cd3066e0cd42da85b100e908ce2d582e10d621824448420d871e0e0a08ec4cb1999038e3aa806511e2307a061c045069e30c4169824b1302015c0d080c3051609f414482330a66347a061c045007e0b4c1a7824b1302084410681a116f630c40328203018624ec219844901c60e0420f818f02d60472071c71d0949030e1a780c301c5083603184b9040610ec22440f18e9e1d442134029818a00a201fc533007e03c428c403f808a00fc3348c90807f01141a780f118ca068410688c1007d08360f5820d002900fe022834f01e2048c06282e3007e3002460c4d90a2d150e244859488ff2d8c2fb40f18a660d3c022866901e230c423f89a90a86113422580d3163212742198d430c9111fe334834f008a14cc0c781a11182033c226844b08fe)) (q (ReplayFast.packedGroup 6 0x25c66db872c8d3f292c34f8a4c926b28dc34f8a3487c70f8c1f28056915f0bac64a489f938a1a7c4e147c39b961f0a440c7cf0dea0f843df4189910206241b448819702062400d481b8bce2a8c6e5424b8a62092a2d4c6ed0e8e10ac35c809287a316a41e887b284970d141254785871e04423c0cda50f811dce3a386490e92349444645f38e921d1c40d45e589ae16b428944758c2201ea08ec9a3023a29c2211c1ad068a10721abc89f1431058650e836b071625220afc8af142d00563c08a1b0f5a1e1464b842309a21d5c2be8475142a004400a87a90f42057c3b98d7f087e058414485e505c5057e2be875709a235ac44083570a6e17cc0af8552802b00543b9c883142d11d664b84230f021eb43c28acd0afa1d5c2e5851d0a4a2b8423a89b908c2034418687730fc21e82496cdcf063124266e08bdd0f8a084c484473385a612f433789a90e661ad436286cd1126225457e81ab094623de672841b056e015a469c1f71165230e63e81f3029122be4418a1a915316d407587aa913f0e2c3c24873868e14cc0c3486b97d2199c6e584bd17f1219650286571411216630b86191631206e2978b0e826707ec21d8104807b00f409980ac841f083c07947c58a62334a2b3c7890acd057e2be815e841b1d9c106473b8716230a392c4dd1a0119ce6c18a9a8bab1d9c43545c7871624b22e0c0cd15d1165e6e08db4863b1d9c64d401f863a007a2bcc2ab0e49136626c8c4085eb0bd45a2450f9b82234a26ac6ed1b65134e26c8b2c85ef0e2c2e0414f85e617520a4c4d3029d033617a814880f7033403d4139827201ea099c13300f504fe09f807a81e703cc03d40c7818e01ea062c0c500f505160a2807a829f135403d40a5814a01ea0a4c2f700f5006e00d8148829b006c0a74019803205321b4c019029103de00c80f6866f137c44f82eb066e15e42d985c70b8a01d41b483350b2e00cc287807b184e10cc2258447084e19ac4ca45798af219cc1758335066e165c6138bec8ce70fe403a436985d61d740fc8213166e0da419a457989be227c19b8083010a31c455c8b508a23268451144df85d632ec0768bdd07ee1cec248c5330a310cde3a88491066e37046bd873b11321462248c0f50a22124466c87c4892337041fb88ae863716cc3f142f180560c92134cb1b14cd098e6ae8a66838f107c65a84188197032c11686bf09ae183c0e3846904d2301c6068d62838f1d743078c2512ea0bc2065c38b045a00ac3598015019624d40298263038d032e35f84df0eb61af435d831b019607b433940cb8d7e08b426f8491194213443ad885900f6032c5fe44df8716005411684df10ca287a26fc0151a321af435f86bb00560e2c00a805306361acc3b7851d008a21043808d44892715d4454413b827601ea1b5cd3512e22872131cb3113a1005600a867f0c1e206a00ac36b0d7e08b43078263002a1a5c0498bcc802b0dac38085790029098e1318d62892313443ad8469086e2ca21b5c36b11ee01ea1b5c6bf0aea216426f813b06c908b643985ad092208b41c588730b3e216434c860f0056124c1b58b2b19d10dae09e837d18fe30e40c9836b1a7a015c26b8af516450dae0c9837d06d60abc127436b8a8e0bec1b58697056e301a249c85910e604f41e2849318730df41bb837505f60994603449390e608b424886990056167c6e98775092630e26e9c38b19d317043b74b258b4619744ea449190b204f435f875b092108b635d8859027a1afc30f8a5108aa28ec116849189a232842ab846905f6124245dca7d141521ce42c813d10e631fc0b788ba90e7216409e8acb05f61afc35d854d10e601ec265816d09be2c92127c24f00ad21ce2a6887308ce15640b1814500ca10d403d42fb85f20bea670c43308892d062978b40996b0aa4670424b81da092a245c48b10a5268e3d285911209204e16e81e51026268a60bc3e10831039e0738ce8978b064c5e9487581a621d21dcc74f178a0ee252fcdb70ca1093620f8417030a09321dcc6170c3201ea144c16b05120c2c1dc4705982e1c1452f4aa1996a22fc3688aa0987b015c3dac0eb0a311c1e2d987bc8e0b1e0c52344db8e0a1c1c02b407789b613643a685c70f6a01da3f4c135187a1fa41ba4cc7842230023c9c73b1805162e2c5880486d31e4c1b448a7878e3012317c55d0c5d13be45384ef1a52368a5b2ca230796284a056c0ad00f513be2778dcb052513c627889f083ab194432481d50441075e3df81930f7905e60b1817906ea075c13540ef943e0b7c4fc403d81de00f250cccc714321e1c52145ed8bda2d92692c4a312052d6e3e083eb00ad2d4603d8057108210cc69246c7835a1f6420f45b78cd61b1a16bcd290b6d09ee179841505ae09ec1b942d785e60b5c152837287630ec44594abb8a762aea1d8c3b116b516de5a88d070b6d30ce0d6853b0bfd304e619864892c31f5c3d345438f4a150c3d143b7876e304a2dbc5b700ad174e06785d282cb0ebc44986cd0e4605944b049998c1a26626e8c2d50e59373e17782f185e201ea010cdcf076a0edc47880209b9f1f246e74021916600820d7c1af0f51373e62687a50da222ca064c0c900f5362e3688d8a9b9716dc6e54dcd8832107c15482d69b9716e402b4b2396460abc0eb82fb85f601ea49dcdb719b918d631a85068c8f007400c893b0c8e) (ReplayFast.packedGroup 6 0x1f3437784a9024e1f0a254c3e90779070e04f87cd03860fac1f48057096a1bec33587288387027c3e687c1013e372c093c4bd1545027e093838b10ba23a43bd83870f120aec3c7869905c225343ad81c3013e1a745228a7703ba304204fc8e90ef60e2c0e18a3f188e0e1c3c78127129a1e241708a430952183c493875b11d21dec1c3878f057611cc34c804110e2217416f8a7706061a3413b809f087e10dc3ff8b2d104e2d0a254c127071623a43bd83870f1e070c51f8c47124e00ac15d84730082217416f889114ee0e541e98b311229070e1c588e90ef60e1c3c78127129a1e24170838706b223a4554892b12c61dec3c7856500561d6c15d84730d320104438885d05be29dc0ee8277100604a444886011a7504ae43883090cea04aa094c541099206f43a1412787162174474877b070e1e2425481c3147e0aec3c781270f9e04a43f74127871612a430f88e9038628fc15d82a70dde1dec1c3878f0bb6156c34c887105be17743df83c516aa092434887470e9a2624093856a8bbb1a4c1248bcf06b504ae095835e83870e2c254861f00822174474877b070e0d6415d878f0bba2aa415384730aca258c49586ef1252200c4ec81e1144a1f3c0e141e1805621743bd838705be07845c541c38d32070c5788a030caa2ce20f0c91103c112a6474838706b20aec3538a4f155229121e9c27719f614fa138cd5b17890906579827080e301bc098404190ba0e1c16f80410c4a02bc1814041809a0124034806b0096019c0208d4d10ba23a415d8071131e04a65c586270b4501c6026804900d201ac02580670082353447482df0ef612a44c982bb0d4e269c1c3878f0ab60a9c34c874b0e921d1c42e892912fe21c444f899b0abe265c618817700e2015c37987b90d220924156835b16de0f4c4c34071870e01c4230808106b2268c575855300be04a44d682410156261a312c359070e23a431f89971552266c2548625132518fe254899311d21dec1c384d10f1e156c18340418952264c42e88e90ef60e1c16f83590eb619dc4cb84d105761e3c34c855b0c820104183c8990a0501063ad80af060e077469d863f0c1e010233bc8e9070e0d64554899b0952264c3ad885d11d20e1c16f8303015e1896430855b150912a64748a8510ba0e1c16f8c5f09520b7c1c3856110ba210c015877b05be224447482bb00d2019c02488710c4a20ac426813100121d0a312c02b0ef60b7c448804b10ba0e1c41c8bab0a7f189429f44a991d2158461882bb005601a4033804910e221743bd838705be00941818b550eee02dc2728131112220b4427800881631d6c21e85350a0a0af43a6855b0f22190a011c38705be29dc0ee8b83016224a4254802312b6259c3ad867706090f5616587d9035a1b1c20e84cb07a92fb66e0881e979b0c54188875d03fd025e1c58bcd14a62fb422a809714792fb61c5883714a61b542bf8dbe979b1dbc28e85e493632cc453244639362118a5e4c75116ce37025cbc3671512064407b4b8d85d60cf43b24b7987ba2c242308d04823b1d6408e483794ca294c22a8a3d0ede168c441851d0caa296c267860d106d2dd623e816f02d636e423480ac96c714c46e0895096b3007430e8b2c815702ac4d1851a96a3290c2b08a36968b0bec3a94b3785d630d46e747918d321e42596c6910d2a128423541d18c9e0744609464b86e62d640c582b30c952ca61b983ef07da015a197c32f17912a863a786190c2e01ec6c44a878e9a192246ccdb106cd202e30b861900f51fbe511855f145910b65018a5319da10b2064c0c901591b3e36782af0aa6155c24f80568d9f050c5434395872a1fbc393464d8e961d4427f46358cd22de22d3c3d110161b9c2d343b5972a23646ac81430c9907c645f83b503e111d6309847483e31d7c2c888bf11e207ec0f883190e9e373c21b864283e322fc0fd859111e21d7c27d81f0835f1d7c55082ed0c6a22fc2be879903f606bc18c81f18c8607c423a463585da1d7c4618b9711e21b3c06a88d10c6a21b257acac50a6603ac3fd851287e71ef43df83f31b492ba66e58d3700ad242617a890892f3134c30a897895c31594401496d856e25b254dc7bf0f7a0fcc6e546598f7a19646e543338666075c32c805694d72afc3e149758c2e03ca151c8ed11f62dd41514875869a21d24a8c5b512a124861a08920913f1f6444f495d8c821ca249acc2114d5227e16984bd17191cbe25a872e8d3f1f345fd83bd9b961ef2153ca9b0d3e1e244ba8b6312ba1a6453e8b390a3a195449a889f054e1bdc2d883bc926b25d43c48b631672195453e851d15361a7c4ae8699175a24d4153847f8b620d9a153c4bd09a6316c23f85b51b6e0a9c02b447f897a2b843d583671b6e060c23f4ae1995e31ca54dc78912ea2d8c53e895d0a4a147c570889f126a369c6db45b98b722a6a570c95d0a4a147c44f82c512692b36259805686632e8c07983310c2e194a53dcba312d203cc328821f0b2d25d64ae8665174225d407a8a7a92eb25743328ba11b822a2428b89350a5e25d255cc2171956222460e8275031e015c6db81068e5f1f3c39749a38b7e16ec02b43278fb236dc19389a295370fac6714a7b9b6e25a40794a198fb216c42da89a39b6e015c165872a9343265428b40e7932a145c28980eb01ce198a4cac74d14f637024bac4550d3d))) (q (q (ReplayFast.packedGroup 6 0x6942f886f30f6d01b651e82f70a3e148c52980b91395014604b8768804f294c28f8a3c800b0014012c0cb0047296c4418dbd14c9001600282f90c3a335c0fe8b7907be119c2294005800a36f441b4005804a11f4011857505f605140028cc50d9d00961cd85c68047186c2348bc714ea15d2005c34907320bb43b24009801215942b1880680131e3c3c583930d5a201a003c06518422bfa002c1fd0e75000617f800b000200ac00280530b9621741c382df060601c44f181df098e24a44bb802700120104474877b05761e3c239815b0fda24544518127000e15c43038b14800b088c028802300a2088c0058001005601c4013804110e223a43bd838705be0d645298aa905761e3c13b84730fda0f4c4168891004a01b400281bd164102de21482bc8143227c265806f8a6a2472028c85d11d21dec1c383850f1d0096474877b070e1e3c038887116aa1ddc0de854100d9001e038802711d20aec3bd83870f1e11cc13b80410ffe002c16f82ff024e224402984c5016d000642e88e90ef60e1c3c7838511d20aec3bd83870f1e11cc03882770056009c020887105be1fb44018807105a20e44288025000e088c1e98891000201440368005037a0d6c1af83d7026101b603888e9057609dc3bd83870f1e11cc0208027100e214440188390fda20b443882df03d21a8412980a1026201bc0bd81e080031dec1ac800100da000c4b181e915521a8421040258b960094011c02b0ef60b7c0208071004e23a41c3878f057611cc1e98891098209dc40388510b9621c442e830309ca15a402885410006256c0118252804b01c447482bb04ee1dec1c3878f08e600ac0138009008221c442e82df125200943bb8303070a245405f84e50221014603888e9057609dc3bd83870f1e11cc013804100a22b82088c5410ad102fe47482bb10e21dec16f8891004a19d45aa40b185a61f64211400990ba0e1c5d5802b001221c44748387187e1dec0f1878f057611cc0208565004e201c42881bf0a8220ec16f82328013002427088e90ef60e1c005878f057611cc0f1804110ba0bfc0158071004e02c41118053070a02de2e58568816301c447482bb0d4e1dec1c3878f0056078c61f88710161027e307875b1a75002604f88e900161c3c15d86a70ef6078c1c38c3f0f1e21c40158071001228f405f80b1816205543a181bf037a0cac42640b1804e23a415d86a70ef60e1c3c7847303c630fc020887105be1fb440383d3105a20ec428889103d206fc05080b0801301c4013802b11d20e1c61f804110e2217416f8389104e21240df8009060502c60de8b32801323a43bd8397070e1e3c15d887105be139405b8891026205ec0044071870e21745d5400996aa1ddc0388008813f23a43bd838700161c3c3c782bb08e6078c020885d0222159451e892312b6200c01580bf17560146474877b070e1e3c2b282bb08e6010443882df025204aa005c04110e22174474877b070e1e2416f838b001602c415d878f08e600ac65b8a7706060e1413b87ed100e20b441d885100a2144404f8c3f037e026c14d824902610a6e03783c903c3089c5aa409f948a044451c405190ba0b7c474809f001602c465b877b070e1e3c1c28041057611cc53b827700a2231c401802b0b9613842b4829b12de28ac09381e10d610a6e474877b070e1e3c42e809f070a010416f8cb7057611cc53b82770b9613842b4880710a220ec0158871187e06fc124c54104672244598853e837f1dec1c382df06ba1d0c14d822682570f4c44840b1813e06fc05887d11312341c02b40b1813e21741c382df0ef623a4005812b060602bc53b81dd0716208c3c780b116a106fe42e838705be1dec474809f001604ac18180af071606fc411878f0ab614845a841bf87d2027c3e8888482570e2c005838711d230fc522896f126e00ac42e8a77024f0104474877b070e0aec3c7856502561a8a005c38b00822174474877b070e0b7c38782bb0f1e1a64239800b024e1a940158cb714ee0c0c1c286a300a2231c0df82330492257c088895a84931dec16f812b1462139405b8679112108ce35284730ef6000c119812b09ca28c20dfc09f11d20aec34c800b024e0c9c011c8e9057619c4153875b09c200ac35283870d421dec3c7855b08e6172c020885d05be32dc53b8303070a15a405786a30612140c41c851d0a6e04ac0018943004607a2095c473008221c43bd838705be04ac09488908017092425488e90ef60e1c3c782bb08e6027c3e6870f008221c442e82df00562e2c4488cb706060e141ca8911037e180440189150ce2181c33a82a706b60d7c1e283c70136002c4a786f50cbe29aa124c4a911d21dec1c3878f057611cc34c809f0f9a0e2c020887105be247c4ab8a230056224430086f5025628a43488249099220941ad44c985be1dec438809f0f9a23a415d84a900561bd44488dcb09921efa095c77b0c121a9409544c98c021a641e28b550f7219d451444a991d21dec1c3878f0ab6027c3e6838b10e21e2416f84a90a22288c2a0835d0b6614a456a83c5131a17e46d484b503062462254c8e90ef60e1c3c782bb08e6027c2e5804110e2217416f84a9171632dc181838504ee13942b4880312b604a2254c4c1191a027a193cb170291070e25487be824f027c42e81c3024e295449489dd0cce16e41934127813e) (ReplayFast.packedGroup 6 0x266c0c385a30082266c32a803112fe14ac07381ec8083012c026806700d201ac02482231a9a168c32b89a7006225fc25e8041131e1f644d481cd1b6d010604789ab00960134033806900d601241118d4d0b46195c4d384bd0caa01044c3808d036a022c4d787cd02061ca44c58699053d022e04789ab0252081c02089870056022c1e6877510fa21e43fc8ab7064a2c9c06f859f0f55023e025804d00ce01a40358049044635342d18657134e00c44bf86550fa6023c4c781b504662a0c54f423380960134033806900d601241118d4d0b46195c4d387d3006225fc047898f0252081c02089870056262c4358bff135e1fe443e808a836b012c026806700d201ac02482231a9a168c32b89a70dbe1bd437689af036a24ca111c76f025200c44bf8211044625ec118cdc115e9088e28e85231326133c021420f899e3602100c75b0a5610f463c895483fb1d343a48dc1039218f20f6cbcb12f507a63aa8a9e811701044c3808d01160f3420441e383e2141c21f8437001a24b2094c03112fe01ac0348067009a0124025812903c635346008cdd0e9a186430b8883134e36dc59a8a89158a34620f1c031028225fa094c03112fe04a44d38883133e05063068c00825300c44bf893b009601ac02680690092019c018897f0cd210ac4998129135e05043ec898f036a1b7c66e4141809601ac02680690092019c018897f0cd210ac4998129135e12f40a086df036a263c0e6c1a50ede14742da85fc836b01044c3802b079a32946588b88828300c466e897e825312f433487cd0dea2fe41de41038f9a1a7c5fd86fb15d102c633681f906261d3c5a58dce811f227c39986cb1009022609c806480831dbc28e81290162263c0a08983006225fc044808b036a25ec2918993099e11fc4a88057042601044c582f307da142c19d89af01be023c43e887b0b3623a408185a3015e195404a89ab14d2156c2f98860811f260c205808f06fa26ac6a982e2808304a4058898f0282260c1bf840b05be21f443d885f00820c0c4d580af05c506d609480b1131e00ac018897f068e03b42e182f5132e37045b187c50b3e16cc2d889af00ae1dfc19c83c50d563292094c1b5133502c60588031065a25fa058c0b1006222244bf40b180960134033806900d601246a681b5133607a40e681290a3a00c44bf8343016225ec29189930cde12f4635820f066907361f389af006225fc0f189a7039a2c6a0f4c03112fe0c140e689a703c7085c5be8cab07c506d63b7851f13262b7c654414182821dba0c3c45513250506175803112fe0cfc044808b0a3a05044bd85250a46266c4c9875f099e254423f8057036a33c410983c507c6226c4c780df194a21f42cd8103015e20cc171831718ea0c520a0c51d006225fc19f890905ea266c6e08141030d07863be87b2839b00c44bf8657065a267a0dfc0cd086219320bdc2f3196504ee1758759075e1daa095c2eb0b9d023e1c7840a806304ac4c1808f0e96012c035804d00d20124033813b1266088c59889a702f635340f489ab00620734100417b9662269c095808f0e961d3c111865f02f6073465f8433019a304a0bdc12b1306023c3a581bf16ba26ac21e81e082ab10c427f412b8b46023c11180ab8caa2cda047c17b044604ec055812b0cc21834025806b009a01a40248067126631cc32786df1b6e1bd437c81c9135e2ebc3be802b0116023c07a8ad31b82165c544851b132e266c4c9859f0aba1762055c04b00d60134034804900ce04ec4998155130602ac4d581e9133e078c3ad81e19326012c035804d00d20124033813b126607a44cf8b3103c2269a0f4c1e50cb63544422823083c72cc44d3865f16ba10f44c981e188aa266c5d6897b03bf22a40adcdb7108102ae0aa8983009601ac02680690092019c09d8933037e19540558031134e19840ad40ab8caa012c035804d00d20124033813b12661d540ad80aa837f012c035804d00d201240338b31134e00c43aa8d4d173614743b94031809601ac02680690092019c05a803082b701ac0348067009a01240258d4d11ca2114253415582aa1dba071c0cf1b16038a0aac15502b6034c4c9851f133622a40bd88411b6e04aa0bdc04b00d60134034804900ce00c20adc06b00d2019c0268049009609e40184155811a168c32a865d0cb6269c4cf860d0eba09e4687863d0b6e0d2c1a086990d8a23444c7898713560a7c4c541418a3e14944c980bb12f504ee5988dbd134d04ae59889a68253220c4d341278c2a1bb435a86910d1e1cac39486b9054a126423b82d500ae20140328c630f4e058c3a586830b5102ae33289a6812709fc45940318dca3532012c4310a09001630a8031004a0144002802303da190469d809f0e921d2c51e817701262eb44e5898116da0b4c2498836800b009400280ab13962eb451e85a3013e044452d40ab80a2009423e817700622f1c0558a5b0222208406683e3190902ae0128051178e3474002847d0062027c51e80ab141a2c443b78b0314a504466de865714c90016028802508fa00140188bc700b611846de8a65106e0444032813b06c904460fb8d9680db01b43b7409395b631ec229403193c626c430a80250dda1a4462e80510062328c12c847d00ae268c0a040318c2a00943768691000a024c3768030817f183c0fd875d0c7901466de805080e3)) (q (ReplayFast.packedGroup 6 0x2ef42e4410f8696043c3a487511b820c4c0f78104821f010c2998641021e01b408a81a10b92098464841158a66145c03680430c82043c01480bb0b2614cc01f834b01d61724648849b02161114188814700ca04540b88aad08662e020a3c34b0622010c01f805f050609f40c4841501560de4477410f869601b46d283e9028e069c03282c3082e1f3c2998517021e366a0a3cda507d2171429980bb007e0d2c20c84150f9e0b0c25f8065019e0c442228115155a10cc1784115977207fa036c5330a25010e320853300520e2c08a829b04120aec26b80bb04fe0d2c015804305e20bd402b82e706d6051c16d8d310a2e167c12080df059610541e283210ff223ec3d9806c828f0d2c08a829b041214cc01482bb00860bc417a805705ce135c05d803f028e095c12041478576082426b834b111a0c54082814719250bd629980bb0b7634c444684630209010e14d820906960bbc02142bb81d616fc28c429b822a00a41c58533007e0d2c031829b0fb609046e6839905750bc60628d1d02410aee03084d70a32235c4d68d20853700fc26b864104af14cc64388df0a2e186468e411580520bc4320811509ae14cc12b84b9089a0986087851684af069c26b853301760d2c104859d00ca095c18881ef0a2e043c4d68d1d1912112a12bc4d7057504262998d31111a14640848314822b068426b81151346015c259829a822b0bb41cc803f06960f741578c2b04ae099413088c9179a051425c8115175205ca178c4d7005202ec120899d053714cc28c8641021e1132120c9a30b3e0e2c01487db017609fc1a5824107320bb45fa4241871620dc26b853315ea145c33980df048100a6299803f069600a426b82f1034e0a6c15dc10915890a6e15d84d7075e1d643c48311169a0a6c4b28dcf1a622ec438b8aab13490bc615d87890a6600fc1a582ff169a34c44d282f10b060bd217fc03f019e0bc42998be485e30aec1d78789069626944d182f5061a0b9c39e85470586233c20a4029875e02ec01f82f1007e02ac19183af0eb200fc1a58b4d0626042417f808509222ebc25180290ca50bfe191834b169a04240d0803f01760bfc29985c90a310c8e1918334864b02144778c8e86470d2c01f832301760bfc1d785330f320bd4192874f0ea20bb46e78d310a2e03ac2e48c4511de121c2198415050e1b5a192c03f06960c8c3cc82f501760bfc1d78759169a0c4c067828b11e2041419c88cd090e120c192832b0ca50cd601f80bb05fe0ebc3ac834b0f5202ac5a68313019e16540318481090a11ec19283348673073c062861103fd0cd61d78533007e0d2c014808b119a2ec4329869506572b9c193cd5508290c962998085175e1114223810b0922128c19281ff039e194a192c1f30c66370462280c4815702ac2d14323875e373413b8d5685ff0ebc3ac834b0f960bc42a187a3034e09da0aec7cf07160d2c1cc82ed152e0f8417f815d082e0684168801b06d203145e64317854a36b217fc399182d0bd61d787591a3e20441d642f18faa1d6463283ad0a850ba647c88e90b462d3c1d942e787ba30ac152841484ff09fc2d142e38eea303a13fc03f139e195432d827e85771d643f3429b8eb223c42b7427f8cba28140f68a0883f71d7429d81ad06960c4c18a81fb03e603140828dc10c2210bc25b842708f617da012cdcf0ea21d2c29c802484ef107c1438dcc814314ec0d680a112390096069802484931d7455e40a1897a179c1ea808d8b6216d402b40438c3214cc3b98b470c9d00de42c8d88800709242d18043128e02344b1800312de195c01b876e8007092429a800312ae0b4c3ec84bd135236dc0d280a104a733942fe408d8086251c3b78525011904fe5af8056811b06744a140038006010e021894f049229f4372803792ce10f404640038492000c4b98043128e06744a18bcb12c6161c3ab80358b461dbc32a851d04fe20ca001c947033a250c021894f006e00d45e589630006257c1c58977079a1dd417887f911f62c9c2cf81b4800700c4021894f128e06744a182530056000c4808779027e252c5db82dd071e21a4474885d0f1e2a445f58c430b46158c13b862707b104fe124875f008606744a18bcb12c604fc2d1876f0caa1474281827f972e134c287413f84921d7c3bc853d0086253c0ce89431796258c0158037006a156c2c28c2103ea09fc1788323173a0f1416d8953156223443a98bdf0c2e186409f890c84ff09243af89431796258c43488e9108e1e2c2d1876f12a6195428e827912f20a9a129c4cf0491010e1248253128e133c14d8963049214a4021827e85370a6c5e5894285372b7c124427f8dca259a129c669042e09245448c01174225d2124c95b04a6092212cc5b51b6d094e129819d128d094e4ad85a30cb619744b3896f04a611540ef896284a7256c124cbad128508ce323864e84472dac0fbcdb70c9107b63068b370eba16dc3608104816b1d5405a41cd885214cc04541b58cd2265462c419d8cd214cc073418b9a5236920c3c34705e904a62808267077d023e0ce81f7117d023628e808b8cc2183432487730c9e11145ae81c9093a3704481406b85ce0ba2034c66516c20aa4572406787d21f3c699404d85d6085c19f84ad0c9e216418a404b92921e1c523404984ce097c09f813508be0192020c08101062ca40c540318082) (ReplayFast.packedGroup 6 0x1c3c14bcb1b10820e0a115c4b71009089625e8a4483f30f7428641c38fa21c1a0c1c2a90306070c1f584b100ad070e5248841030612f41c18b1a83672cc44eb418383060aa40464183881a103c3cb417d824629220bac02d113d058632d820f1481055e014815384f21dba091c7d1127e341c0e1870900ad02c61a480b08233220c52040358ebe00d2087c33d05d60f8c20a8ccb030622ba076c4b7186502ee01f85390646048a04dc1f9023206ca043c225005100060008883166229044eb820f14622eb40ce89be800300ac0008a4906b20cec2018b6501f629bc1bf8073092a026c20380870edd026e1bf82df10fa21ec42f887106060d6c45a829d02fa026c0a980ba810f00ac0008a4906b2100c5b2833b01f612545378a4506fe021c076810f10f6101414b8160821f0dfc16f885d10e20c0c1ad88b502020a7408740fb86fe0b7c47d88f911fe217c43887f717160c0c2d1835b116a101c07d84050456055c148817501360afa000ca4506b200042cf83ed0b6628fa000ca4506b200040cb876f0a3a03b451f87cd15ad03b62e883ec800300040768a31175a11544df84f9147d0006500888f10f600045f48a4681db0d6401584cf01da28fc1f6859f0ede2f2c28e89bf0a2a335406f835d140103b6201802b0f9a14a456a80df06ba280407684bd09cd0fb6509837f080600ac3b78bcb08aa14744df8a3107da216c55b807314921c4c37e82c487db133c16f8303015e17340ce890685270a4c53c827e83bf077c1f3c19d13ad077e3728b311482077c52243d794820e2c52d427185f2345203cc6610c1a09c44208079031e0f5a1ecc20f1a310f5e66383d59b82146a1e9c75d1a1d0f26330860d1b8203d407984331aca109a1e3c7571a3d0efe0a484ff0a0610e43ca806485b705243af82da877b099402b43ad85a6105c5688af1030a36da058c75d01610eae47e8bfb00ae369469b40678eb233241c58a8b074a0bb45cf85430756019c48d834d17610e5e297839684f706b41a0839907b610643ec827a872f19945d084d31b8203cc28b411983f604621cac4bd0a6a2a8c6e589350bfa0b440d2872f00ad0e4e1d4881111a633aa1c4c34f18c1061e43981871b810e1e25e891d070b20d445943818a5620721afc35f0d250c861e681468413186430b80c51b11026604c832082d3015c2d88168824b068c074812482630b741e68adc8237046c6d240bb826220a405d40b181622f5421d820886cb16c4446435f88ce015a1aec88f10ce2e721a8c48508f21542177c75d05de2d9a15dc615168a11a415d8d6318290cee64f8c97143d0ce61b385bf0cc50cd62c788bf0afa09745ac432b8eae1e82193c7470e9a140a192c883149d0c8e022834d0ba621d2122c4b30899090e121828304890c4e33286f500d233fa094c61d0251051e3b38146861f0bb457642ff94e213dc48242f5900a2582100cc7306ce2a2433286f719ed023e336860b040223c404742f189e60522174c4cf0999027e065809e85cf0bbc30c875285c30bac49042db80f6140a15dc7010d2d0a8e58280ac8247034c1a68539008a14b464c8122849b224c3d388bf05a2093214dc55b10c10a261c0876c84ff0fdc6d1427d8e9a33040a442618512190a128c0d102e102a60c880a8848310e467342378c3a1a52106c4870c721db2105c9ed15c6284a0fdc6110c2603120f5c1eb001507ce3af851d0e49072604089a306cd071e153878a834f050c040825106ea34e45ba83c2832b048408f823706a1062629c82bc80d711f40a2855680631d740f985088007000c0354009806200220b0c0030062082a0acc0030062169a0a8c00300620a8a0a3c0030062122a08ac00300620832087c00300620542085c03100060562084c00300621b9a070c00300620382078c0030fc902ee0018031150102ae0188802814f00c43ff407785162a9a033c759074a203c2a1404b8c2e186459a4029805222a401b85b30fa21eac66c87bc806f00a429988a9069600fc0258209096e00dc20984851af100de2d887fb014e145c033874f006d019e3208902809700a4454803f0096029c05585330a2e0d2c014807700cd029e3a680a680ef19042f94067862a21643a9404b915214cc2f2834b014206b401f8d310a2622343d58caf0096370418983ad03de0da45d888cd06f2194c1928ae71a060c9a025c5331a6207ea021c04b02c100a60148533007e02ec021806704120e6403b843b011501de1be80770b46016422a8dae80ef0b84299802b097219946de8257088a1c143a68429151a31cc17486df1b6e03ac28c859f0f5e32043154067869601dc1888067021e02ec299802b0a2e042c0788dcf06261d7459d844081e310bc2238477084e03c467e4077821e018c01f8077046207fa03bc06705de07240e7807702120c3c3a9410980ce010c299834b021204545628cd90ca504260d080eb024101de1778533069601dc446831480ef0c3c033834b12c9019e0878043005200fc1a5874d0e921d446e0831300ce04240e481cb00c201dc0a383eb01d61c3400c8194828f14cc0a3413f8f9e23f409f41478ca6336428c4077839201dc24687db038d01de29987b480cf37040e4874d028e019c08a8193083210543ed871f18e5019e2e28da500ce01dc0e341478e9a068408a85c51b4a0fa403b8cb8822b)))) (q (q (q (ReplayFast.packedGroup 6 0x80c39b884b069e08fa035c61b08d213740328bc7090e311400b82650d2e0afc1c5851d05ee001432681f317b501461c5836b00a211a426e8acb06e2155c3ba809719420bdc0354097959611a415b406b871601441b8877509ba11a42ab809714b60444182405187160dac17d805116460dd41bc8c7f04be11f4367824f08fa064c0c78559186e02b2028c0db07160dac06e8775023e01441d08ab107461184094806b099615d424087df12ba20da028c38b06d6036c06e877500a2027407f80cb05c6296c0888b3880a30e2c1b580db01ba1dd408f8c6705f601442a68d3d013e053c02b81930322069a04fcd3d0a9a11f41c5877513f20df417d853d0e7e1cd4171819500ca05ac05680df0322015c132837b078a2e3c434885d06021dbc41081dd05ee044404f83d6832b0e2c3ba825f051a1a44307802280a303743ba8050823f0e2c00240dd8716065406d836b01ba0e8455883a308c204a408f419581b60e2c1b5839b073a11842a5811f80d60be43b740dd81b60e2c1b582fb01ba053c07f847d023e02b40b587b11a820d841f7835e823f0e2c1b580db01e603fe2a58b9508ce31da06eca2d18ce27dc1be80db07160dac17d82631416037407f861d0252027402f80cb18e61b7207fc0ff07160dac17d873508fa02b406f8b8f0ff221f4203876f020234744e440ff87160dac17d873f0e6a168c181885b10ba2a9443d831f1a461014203876f040e037c114819701fe14744f089c90242047c11d827108fa02b206ec16b0f6235041b086150d21036e1c5836b05f60d6423084670d0e1a2c33f837b06f21ee40fc896d057e2ac402b81c9030a0fbc26b855302de31a414e8c2d01b602b406e85310a2901461c5805081b7135c1c5836b01b62ecc0ca8775012e1d8415d419594762eb44e4889903290d661c5836b06b215642aa847d04ce08dc2658c7e86b30e2c1b582fb057e0d641bd437187160dac23484dd1596155c3b782f9056f0adc47542f98aea3284528851f14750ade251861b04be29d4146837711c60adc00b426987160dac09e854f05f2051430d822d04d223541b8426987160dac17c8145045a050c379828f04d10be62a7838b06d6050c09e82f904ce187411b848909960194361828b1766356403a422d828604f426e84690c3608b45578b0900ca10d402b435d8716299c28f8b1d0d5d0d6613289a286771bd432c41cf8ebe133c2828315063210940e781f51a3a03cc1aa432994b6294c109879e835f0e940d7432385ca20c45ce41df83e221da0d9c1df03650c4e1c58000815334c40548a8884131d3c10441cb8396361a14bc5a1052e32b20a8c767151e2c7c2f7815085b7128c24e85f6856712246cf42ad89b61fd214ec16f078509c630e8270852f23a4617422585e62b2210fc47502c1084e3b78525033a272a0f1c8bf028105863ac850703c610fc31c8b86813b18745c84001800228fc22a8bcb0b4628c44df816107cd026604e809881c71d743068d8f0cc2038c5e4420b8eba3612033c7c700cd07a630c832883c31f1c1d541df928236920d9c7cb12822c2c5ad419b87320bb418c8315069207fa09fc7cf027e369437e8938827f1f3c4c2813e83070ebc3ac8c6282fb33e402b4155989622ca000c76f0002148c19d4141829205541df4001946200041b34119897a1f3418940b582921d7c0aa82da800302342d98a490002291458d8b31052e0502000c001148e16cc5248c1902fa288c04681830b3e089432a80b514022bec59388f911fe23a43fb819b071e27b40ef89bf175a28c40b089d703660b2434c8118836728c43c5855b0069066e3c684050d320ae408cc72b0bd21cb205ac2250caa060c53d4001811a04640cd87d30366280400089ed19e202d42d14001836628040cd817d144602340c18001142607a452085a30fa60d7410980b48367066c0be8a230b66292404681190306167c01583cd036627b40008a13153e07a44c88a411486078447d87f910a6168c103835c836706e40cdc17d144616cc524808d0232167c0158a450416284c039800111f627b43fc81b314022ffc103819a836733c40d9420b811a082c500821f0645082e1ac817d144616cc524808d0232167c1598207055a082c16e8bbb053a1292159c141044b16cc112419b82822c6a08cc2b3148a02340c1838313ae066c08c438396622912159c08d0566060c2d1835d17ae29021aec65b19ba275a19dc1df137d02d64eb817d0caa196c52084bd0d8a02d46978d46828f0e3c0a382dd11790a7652285a3166219541c189d707261d5435d860f183d060e12c833a82fb0a740be81830677023415a83238b460506522865d070605044eb417d82fa0a745228b1b0cba06d44eb41ab8e321c6c3ec86cb112620142c681ab083617ec15fc2b70326128c02b429d83060a7438c871b0fb21dbc28e82bf0bfe364c2fe84cb11ed0afe0c182a9834a36da14ec7d9030636dc0d28ad9053a195450c429d897a1f6458d8305149214741ca881b1462148c4df41c38fb2314c17a41838386291466f8a41038629144d489d7038629140c187711b522922044c7d9070a1e9c57e88928093099412f804900ae11742328088852f08544eb4225963629220c1c183044a070e0e1829d1491060e15481c31492060c14b42a9838629243ec82968307060c3208730853b) (ReplayFast.packedGroup 6 0xc640f7831903ea2c4a0a6c14d02e1087e267830680d7133c03541af8a5606bc54441cf899e1d5c29582e7016906be40581ce82c307c446187570042058410f81af01aa23c45c38a99087e0982031c6c503e2230c5c38161043e2a640308063061623821e1c6f3194d0efe44987e08313034c21c81888777032c53043b78dae0eda1dcc3670e261c2c6d843b78eae019445f850302d61ea2137c43104dd0ec6306866118250eae666851285770aec34a42cd8ac221ba15fc13d057e236c0a242bf857e186c347422b8fae0b342c5822b18650e2629880128187030c04183aa859b1f5c67a87a7059a22ca009c08d00250b1e3eb82e30f4d091e022866f17320a2c12342118b62061c28982111b8101563eb830d00aa0e2422182c701190e8e0d686d30fae0ec436b848307450ed60fc841687630b341468cf4875b183459f43ab8cde0b4c259897087471f5c45985fe822f1d7c29585a5022e0d9c01984470902126c25f43a196e20f521c2c27f199d0cbe1a0824882fb1f643d388b30bc6177c1c282d109460f8c20d40a58036029208dc11b02f90c06197830084671834330823110821dcc119439b856a363a13ec75d04f905ee1ed837302f62fd420b81d31abd0c0618080648717006c1b080c48397371c15781ca85ff1f5464e42d78cca095a0b6c2ff05ae015a06cc7590faa0ebc09d87bb06760aac3d3816d06ca018c0ff88cd17ba036219dc7a30f420c0440243318cca0e4a0a5c18d02950a861ac8ac300010a7e5608bf3170a0d4213ac7591a8508263e687c2823709fc384811b17460cc41ea40e58c32185c175834101ca09d4104417d8236125c5ec817c853b0e2c4f7839b13ea040c4f387cd0dea0a844f481190cca12f414e833b0e521cc44fb89e50d320ae414f439b910627c41cac395041e27ac5d6819d13690e5659889cc871719041c589f10b961dbc372851d1a2e039c4e6439397422fb21c5c20f08aa27aa1c1c9f50b462cc422a8d73139a023c4f542938cc218345f18dc883171f1c0c5829285430a843b789ef027e345c28f89eb06db0674107801685430eec15085a307060db46b943838caa0fa46e582a107d61f4402186fb096a1cc4394840d05a217ec0ad889486f319946e08256841318341044377867e2ae21b8c51d033a26ec4ca89a10a4a144c0c88a25011a085610a8a5e80131de40044235837208d20b2c75902c90aae33382aa815314ac0544257903e095a0f6c66103d905e602f817884c7018c131401d813a00720b0c8c302c10dae29e859886d314f42e443658a7a165200cc53d00310d8629e8368803714f400d414d8a7a05321afc53d08dd0d7629e846a829714f40a540018aae00021acc55100010d462a98000828b051400043398af60002199c57f00010cbe2c18000826f04dc000413d827a00020a1c14300010c6e2be80008603160400042ff8b7e000217cc5af00010bde2d6800085c715dc00042d98ae6000216bc5bb00010afe23480008577118400042b788fa000215ac4d700010ab62688000846b1d6411a41658e420592155c349075905663be8158853b1f34435429780562e9a054c02501510a263bc829684e30ce46614257833a095a0f6c09b03d9088e332822282f305bc0bc42698eb20eda132c02b0b55098e3ac8d76849f00ac47a424580562da2003c535000d05860f88160807b033401e40418e1a0102121c77f07a1090630c8646847f1f5c1d840c38cd2030a11dc0631acd01b62e2806c83c71d5c0f142378cca0912106c637041908b63ae828884531d6417f42038cd20cba0f9c749179107262958c6a836f183455041a78cc233820cbc2b50f2506563a383b883271bdc63941878c2a370a0bbc7cf05ad053e3ac8cc882531d74360403b872e00ea092c7550fe1026e1a6809a823f14bc1b2404984ce0122088c58f048103fe3aa887e817f1afc05f40dd8f920cca06dc619198d032e3e384ee80431d64010409f808a14ec0928217008a22243348275013e35245bd409f842e222431a824305b2307204bcd1d158901ae3af80d5060d01460c3856c80871bbc6dd402f8f9a1bbc383401793be168a002c0050e0a0e2c39c4005802e001437f8c1a803b1a44024868e802f21040028043183636ec00b83f1036e0c6c0028c1b00860bcc00087790e6e23046d24017800a00043bc8dbb005d00161c5836b00a2050c00b82fb028a099c30e80050d2e22c404e868508ce07e463b83fe800b0e2c1b58051002e0514133801d0a9e001411b401d87160dac02881430de601ac00b82fb028a1dd426b8837027a007433f8b1c80d70144134838b06d6050c00b814505f604f426b801d0cfe154468883b4803b1874677817700ca015c4988c7a800b032c1c5836b00a2050c3798017028a09a42658d2b0eea2efc1458005055a0874138401787160dac028853d045a00740358111012e005c1824097871601ac1b58051027a15245e388a50b5a20da035c77507160dac028822d027a09a45e388a50c75007652c877507ad005e1c5836b00a2050c00b88eb0de611a426e855104d21dd462c8836802f1374234861b07160dac028813d00ca005c1a88426802f0e2c1b58051027a019428e822d09ba11a430d801d028615245e38487188a005c13286970c820afc4be82ab00d61dd41ae8a3b0c9a07cc15e83731a82)) (q (ReplayFast.packedGroup 6 0x16c00a80cd08aa016c00a80cd175a1b944ec819d138103365198bcb0dca033208bc56d17462fb207bca210a3e2892012c02b146e28e45108025146a36bc50883cb0dc22754028830481ab016c00a80d50ede147c2b6819d00b2168a06aca331472168c5e5865d019b26f40ce89d481270e94626405b81260e5c02d409380b6035435a86ed0c2a1a4406687d30e22024c6d040d581aa0d5c4fd802b00b61f4c00a80f7022e28bc51e8a0d14c2287c261812f023a296a097c6030646301406f82070cca1eac2da8a5e822f1f4c08b811d8eaa1b1408dc65f0c1a17b44cc411781ee00540dc803b14da0d5c2d1876f0caa147408b885d0b4619541ab80fb09862eb44488601167e046c4e188a917a5046e30186231a35045e536886911f22b7418f82650e9a2b3a07dca350dca27540da8259018103de17182b505ee0d44289851b0a62024206ac05b153e03363b785a30a3a19543b9405b81aa1d5402d852f0cc2134c066811080b703ec06a80f70c1e1aec29788410cc2022c3808ceb09a603d421d835d00b503de06a852f10821984306864f161e353c6e081fd01062d0407b86d111e222cc0d482da81f703543aa80fb05e604463308ba11b9103ee29780d50cc2022c269843b05f60ea4330860d00da074432540f5856a0bdc28940f38a5e19544ef86150422265448140f180da277a06bc6150e29035600a809481a30ad462c40c1820e02340da40958a5e01d451a8bad1386168c042c65501ce277a03ac5a313be195c0ce85bc80e7220c51c406d8a5e06d406d86690b6a023426989a1020e0bec5c080f305621fd41bd40259b5e191200ccd130e122a6a00ac20f00320054012876f06da256200ac015006b1f1c57286f5161a075c03a862c804b1dbc192852511060db44e3401580320ca4267806d004a006401580d1004a006403680150fe601cc3bf802b09c200d404288fb11f223fc42f88710fee22ac5e5809505be0f2c1bf8b8b116a342c181835b037a04bc14880c1102e21240788309044d025650b89b90dca06744e84085803201b400a87f30efe00ac3d782450dbe2a241b3881f0bae03d45d1888b06d211c407940738056279c029805f8ede067468b4035805634245258a1513de017c1bf807311f623fc42f87f706061dbc4418407149e040416b89c0802b14ac036831b006a02146de8014810b0d9c2cf852b0eae0c6c2818025003200ac036809511f6217c04280d1941e28945e58053033a26ea042c025003202bc18d8ce7086201b42958035010a2f2c0688ab5142e26e437280c701b62742068cdbd070502562cf831b19ce10c42958757006a170412240858056292c50a89ef00be01cc2d1865701f501b600c81110752168c32a82710c3201b430a827115120d9c30b86190e9e064468e80910e3901b64ba8a8880d702141b4405f80d62892020ca25164e280a011c2bf02861bca00cc01915be133c0e28095003214a42678951004a161c3ab84ff08fe06fc218805715121a24079805f01b618641028ba28033142c2c380230a6e00643e984bd0bfe06a4449832a8033008c00c85870eae0ba46738431018e03440888065061a187412e86951b8a0d7417b83668033008c2c3875705d2339c21880c701a202bc08884cf0a6e010401a8019022d010603282fb0752096c020837305ee367423683588047161c3ab853500461f4c25e86e30bfe059c11740238a6a00942c38095070201b4057884b022e035c4fd811b11f60354011411b8ff2168c6b988650582348a06ac7f301a9045e012838119ce10c408884cf00561da4310877f022e29b444b811b11f6217c181837f1b56349a08dc7f3052d045e1d482fb076e0a6454c40d79096045c0b583a701ae078a08bc3c718fe017c0f140d5802a0912036c2ad0b0e025417b884b06a101ae52983cb1429009601281110019018e10189de806b1d5c15682610a0500963ab8035023a01ac0698539004a0c4c03188bf0b1e0bc43cc8505086201b4389835d160100960358025006a034c3ab83190a720b8408e80630b0e0c6c45f85910b1e0bc43f081ef0a0a097c2188d1d015a052c28c406b80c600d403582eb05e21d5c564406b80c607c445f8757022e00d4031811d0f320cd43ab807b0c3602a45f34063806a01ac1e340358eae00d42f0816100c6009406a88bf035e2f9a06ac02501a6062454c82630dad018e01a811b00c600d40b085e10eae035445f8117815205c206ac757022e2a6406a8506822f1d445c9814881ab10e421886d71b9e05c2031c035039e163c178806305d6202c436406386261d5c40582e710da01ec176826f06be127c2508d2c806b1d5c01a80d30a7200945e08063117e0bc40f785050862347454440638a8a00d63ab803501aa018c08b88bf05e214ac28284311b9e0c640b881ef01e62a2208bc0350eae087a000c00115820d4206ac7570b0e14d414f80b50a060af465e843903721b5c54c4035806a035427d811703b7202c10041178a56133c08b880b0cd20eaa06ac03501aa1d5c3d283bf153100d606a811100ca14ac267858719ce02d421881ef1b9e00d44a8847f00ae086412a81af03b500d62c380348083096c224804106c1018e0ef80630fc10a7e46181c484c31d5c15682a1053e13fa12fc2ed189e097c11d80411b3a006c1ae83c283eb292c37289d882e3) (ReplayFast.packedGroup 6 0x1f5c3d382f5097611442fa81a50bd610445f78056806b006401a80ed0e8e011c02483050caa07da024c0ed0e92023a023c51d01e900d607c8049010e011c01a89e2810f012401a8a5a808f01240468087008e00d4530404785ba1e0c02380351479021e00c809d010e0eec503409d801a28f40bb89fe810f1e0c32d8019001a0c14291809d010e040c54f824b141902764db80cb1395023614e89f88093006407c877f009202344ed89dd139a275430182dd0986028404e89b28143148c05e8628811b1b9451a8019011a027629d809c811b006407c80331386336c32a84bd18ad022600681ad0fae14c41c4808d096a364c044409d801a06b43eb8abb097a19941c388b3035600e2043c019001a06b404e80a1010e27fa050c04714da0d14050409d801a06b44f28087868a08fc55d40498076006600c801d801a218c0094019802600d40068013003a31940068019003a024c009804903061d6407680f9010e276c4ec89e313ba273c4ea89d10b42180c261831c810f2e6c0434093806e15b2024c00d03061f54049401d80260124009800d10c60072043cb0714b50076009801d01da1d243a38087190e15b2043c01d062603e45838d0c803b03e400e80870a3e053a043c01d002600d407c8b07190222b200ec013006a00343ea801901f2292c4ec8a0306c627bc51982dd008e293435a810d0dda1854443839f0d92027400e8221010e0dd2023c4c303ca196c30184e906090066009804705d6003419e80d918ca006206cc00d075e1f543b18c8b049900660098047001a0cf409d80f901b2059400c40478026011c024c6c50eaa00343ea811a808f003400987d5009204741cf83db11ba0bcc0718745020e06040238bf108360b4413581d903a6116c404836102f20bfc3918b3e8093004c00686b5023a237417980e305fe01240b184d4823b00340098863031603e4086805313cd04360868a5b13c6009c5cd410d821a1aa450b89d11b062e6a086c0531429041e076874b001a1f541cf83db11ba041c09e8143068a224c0d882ff08360b44180408f85f2023a076c00d0faa03b2083c00d073e05ea07fc1a507ca107207cc0130cce003416987d501b61ba46e0880501f236dc3988107159903e65a98ce50a3503be22a8a4a81db0cec366889306022d5a047c00d034a0b8c1a881c3026e224a033c535089d004e00981b30019004e009808f149e019c6cc408f80ce023c076876f0a3e2c92076c01301da023e0ce808e80cf083c03340ed96622762047c0131a32023c0198067087a14ac320844a811f004c68c808f00cd038e00683db15f102962cf85a1056a144a033c0a500ce06746b440a59106019c00b80f901b9025e267880b0ea5021e0c381f880cf004c3b78959110601564e38525149d011612785a1085a2852009c00d09da0294532876f001a296c0338a3d0a46272c04389f900261d14406824b01de011400889e314c20d5c34d84e2802702943b78067147a003429189cb035a14743eb805501c600443a38749023e004c04b858b11661e7416187b90835025e0068011023e1d240098081035a03fc3eb80ed0bf2201417a82f7061a09dc5628681043604340a6809681c702943b7851d00ce28f429189cb00aa278c006808713f2283416e8a5b14ca298434d84e30f06038c1ab4055801a08ac02a83a2814b003427680a481ff003400887470fae007c2d88d9302aa17e2052c0a513be2c6a071c00d073e06b43eb82e3058e03b461986d7096207e46c6401f801a00443a587d703f2313c57c88b3003d02963b78067014a34fc291888301bb06744e1406780ce1dba052c067033a245a033c5870eae147400687d705fa1e8440284cf0565007e00f83bc80b7130426182f718b1007e006839f07be1e9c1ba8135061900665d08716802b2164193400d8032007c02d8067024a03fc0b7800d062600541b281e11815019e3b7801f00b6005400c80670ada147430686611082193c384897d032e1ed2033c01f00b61bfc420405185ae1d34546401f8032016c00a80670ede014400f40678032016c00a806700861dbc052851f064a292a052c0431a95019e00680190056016c14e8313002a1dbc08e856d01ee03543c1819d00ce130c28f8a4b13b2180c192881303c20dfc6c14067803200540b0856c8033016c06e805b0f92333c00c88a10b661c1c4b687aa80331f2400c8cce8043024458c823b18a9003602d80150ede003401084df0ad9008628e805b0f92333c27c838518920fe42588168801b016c0068021002a1dbc06a86ff165e2ce2010c7c9025d00363b7851d00b6005403380210ada026c045866108762cdc00680e280cf1dbc28e8015014a035400a876f01ee016c189811d0f0615b4015819d00ce360c0b084c30a3e292c3018325114e081c3164161833a053a033c0150ede15b40b0851f14960c9402d801500cd058600a814f9afa28d2052c05b0f9206e413a85b3199e312413482350a260294146828b07f622a4462414b85d60cfc03e4093829e1d641d282ed0126224c48d8163039504be114858d14e1037606e8ccf0e1209fa052c2750f921d6418983a505da1e94459828119062b8c6e383f506c2029206ac9ff0a3e280a066ca3314422d244ff405b81aa0334362805b002a1dbc28e82330ad9047651b851f1499033602d8015128a))) (q (q (ReplayFast.packedGroup 6 0x42d189df0246046201cc00d0dd500060008d970002006402a8039007a015c30a85a30caa09c202bc02b1106295433487f3151214ac1388c3b10b201ca01ec0190002015444180390cd214d402b8615099e00f202bc6690a6a00ac52a84cf06ce134c06d859f161e143c0398c3a80ab0034000888314b100f623f89028073000424785a28003000401c8a5304261d04000c001007a01d401cc0390025010655b8005079a00ac593836f092a05fc070403d807201bc000c00d000a015401c8003003201044978a5914ae276c513808d15221dbc47688f30a3a217c3fb85a30caa027404f8a0500020e4c4ac4001855a0b6425e8c6b010e000430a86ed085602241128193157e087445284fd007a015a04fc3cd028d000616c82ad0002021a04eca27142e2acc41f408d801a296404687df01390236006808d14b1010600b8055003200e4156801300920014038820105ae0d9c47385d70b3e2adc3728041179626ca04ec699054e18543768665011f1a4435c872b054a0b52000c001028605146db86191769023634c82a70113185437686910cca12f401a872d0af22bda043c6650a6a12f46358009057a00cc5d080c680ab015401c801300de01d603a876e80df0064025c66704020d9c544804b042a05b202ac01900720ab40378a5700aa0b5c1e0406f802e01bc00c8039055a1dbc2d1865b13b20b5c29289b280e3199403840738ab60c9a037c039002e006402ac2d9008d00e601c805500de292c5e580dc80df01cc52b40678a5601ba02ac03900320154532804f00b7084c52940558072000c00c805b0b461dbc32a8067010e067402a851d00560dc46de8271033a036c1b38a8900e201bc1c782a70e9e175c025859f012223cc15c82c914e635843fb8b7e810f003403385a300b600ac00c8087145603cc1b387eb01e2167c5398a1a810f00e4039c04f0031019e2d186550ede016c01c801900ce01cc03ac19d00a901ce28e82d300df00342678dbd04e20d9c54487730096216419385051b6e0da424284b306d6215c39640678ede14742d186550056006403380f30182134c06d836715121dcc52e86df1632167c14d8a8e80cf0064033807311ce2adc3ec82d31352227c03786df1b6e132c63681a509e901ce002878b0ab601ba038c0051b7a08042958a890ee6071c42c855b1065019e3338699054e1bb441e405b801a00e400c8a630cce1dbc02780730479013e3338535097a31ac06d8071018100561008a890a56005201cc003003200e452b8a5b009e016c3b785a30caa019c4ac8073899e095a033c00d14b2289c637876f0a3a23a452b8005099e04c401d405b801a295c52c802b0b46195402d8a4b05121b7c3b782c512b1013e0068a5700e6296201cc79f000600ac00c84e1007201242d1865513be196c48780670b9614d402d89d3071e31bc3b788ed11ce23cc2f7885f156e1fdc1218075105e21540448295010e013c0cf8101022a00ea044c26d03ce0e346108727015e02dc318407593a600ac03a8dbd1529021e42a889d014e0a540cc852680eb00ac121815902120f3c63640678056276414486df00bf2f2c16289b280b71f6402380231842132c1688c231b6e2d4c5444049801a1cda01cc5a3001a0ecc03989de80471f643328047097a00e461040098cca12f4033400393e2220c02480030026017a001c00d000a27d4024805b13ca27e44f8891313ee006401189e900ea021c47d88f90ff223a44008391001209cc4288dbd0f1600344fb85651226158c05588b913de27cc27880030dbe0302001c0050cfa19ec0e08457000613aa043c00513d227944fc87f3164d01d600689f700e736f415340238092199c00c80230ede147468b89a901b6134c038ca89166a36da037c06f055226a2024c04913e1016e4f8888313ea0e5c4f78bcb066226d2024c6e51399011e332853515762bbc0198db7046e308c1658056806b12f44ae4019806a28d400c8072806b006402380350b45011e00c8074806b2eb406e89de805f003431d40238046030a00cc019005e27ac51a876f0ada00d40288a3c806b0034002856d0a3a28ec51989230cca095c0ce83311b7a0ad44ea80d5146e02942af865b02a100be00c80ef00321dbc2b6851f00a20674529877113b1008e169834f048d007e09e88a50045006600e801880230d1c008401d9152199416b8db7150d0046008809e803300643e686f50e0d006607d8dbd00322eb44e14019800a00641cb802b003e0a9c00e851d0a4600ec4e280f505ba180c166401d800a2c1c53089cb141a180c00e401f800a00345058d751392007616e805b014100664f58bad1369004e17b80d0802319943ec82d3042e0d0c07f8a5e800b0014006c02b00220064276800c8023006400881b90025004600e8013001a00643eb80f9006a1ad400887470e9200bc00f89d5008e162c4598cdb05a201c44d94047808e006200fc00d00321f5c01a802f00221d243a386b5003e28d4024858b1166336c16889c300e301c420d87b90111012600680190fae00bc023cb3d008d00be07c8655024d007e01a800d0032004400f87470d6a00bc3eb80f90091007e00680110e8e1ad417f801f11661bc4625404997361474023858b11660b44038841f08361ee4024840106a6339405c4049801a1f5c0be85fd096a0f8a023c6b5001a) (ReplayFast.packedGroup 6 0x2cdc08280da80e700043ae839a80b70004020805b00d300a406d405b8012185438a80168083000401a8009041e00b400b4035800200d402080da80a7036c00040418012010c000820f0ebe14ac05484cf012e20cc28284850081010e00082eb0ebe175c5f3404180fe005a01ac001006e0bac072803500021d743308be1026618f201ac001001200fc00b40098002199402084bd00b6002402186f50f9a046403c8069006a1cc41018dcb04120a1c1fd8185112a02ca004c0010012036c00e804080670004306812880130004040805b008212f4332875f041e14d46358dcf01d2022402980c3018200cc1aa8009087201dc03940c180020304145828d178103060008c2103120192029c04100b602040748089041e0a9c33289fb0182000425e86650a6a31ac6e7820f005603ac39686df1b6e068c07c80530ab6039a029c0010a6a014c2fb81ef0b3e03cc5e040f98002068c29a8c21031217dc032859f031a0944079c37d16561d02075c00101a612f4332853518d6373c3af828518420b545498052811303ac04480010dda185425e86650a6a31ac35b88a50b1210ac0c9835d19a103ae0008535055a1624452808881d3013c02040818002010400880db0002016c04f8041097a199401580e50a760d040fb8ba10102068c6b780e9078a302409085f7018a156c0d3860512d20a9c36f80e78b4625ac6404011813e199400880c18066206204fc37700010046000820f0ebe0bac3328011013d016e000804100b601c601487d901b6006600081750031016e1cb80418082016c000805101b5016e000807100b601045468051077202d61aa81b680e304fc020405b80821bd43b78099022d0106000805b008202d44fd86651b7a01c406d802780021d7430685b70cca04a403283ad17a6193c01582d70a6603ac06781fd0a3207cc34c859f06fa1dbc595802680e30004015856711ce2adc3b7851d014603ec01380f71b06039c6ca81f480b70004107875f016a01041b384cf03b601c416b80a9172e167c4738b13156e030402d40b58002026419880da813f034c1a08ba11215010600080b50082000404f80db81461dba05ac099002b0004014820f0ebe08046de84cf0a56076c00a8071015218041538505090a23b421488b70bde077431883c0809b000404f8665067a2e84107875f009a06545c6819303fe0a0c087409f80020bac07282228133175c100409380020cf419b812a80bb000421e80d30a72173415e814904fa132c1774053800214d405a404181261dba001c0010ebe0ce409640018002014c14e8003072a27d2000c12f00a6010404680010b46197402a819d0262049a020c05d008203e4000860d0cc21dbc598851d075626544f189d50246027a02ec04101f204bc07980010c1a198442086df0c9e081c2d1865d00ba040409889ce80bb0b741e68004808303e400080530082299409185bc80831eb409780f3071e036c000861f0056014c49b8ba51412042c16e81150642217c3fc81bb00ba2e3c04c876f10f203f4020412f825e03e400085a30cba0cb44ea811d013d04be07c805314722eb42d189c70caa0e4a079c0db0002014c51585a3041e288432e89d3033a2eb44dd40db825e03cc00080db0b46197410780f481b7000406d8131836a16d43fd41258a62183409240f38002014c079812f80a6000430680db035a14c4092c8a90cc2210457a808b04661a045e9843b01ba02f416d40f3938e2eb41078a3881b7036c0798125024f0034077412581b6014c046819d023f2cc402a40f381b6021c08f80f281b7036c1ec800080af30bc02b85611465036e06d80010247198411888410a6612ac3848da51879047e08e800081b7000406d83d8820f19845d083c90741036e000802b01b6014c3b785a300b2083c57a810705690476330839280f31bd43e68119097a01e403487c280a700045fb8052823700343b7410d8abe28ca080c0d50edd014e00080530202007432f85b5021312f429781b519e504060ad800081432eb405040f593aa027e5d689b280a700ac000865f0c3e014c07a89ef010e24ac5298a25020203e451987850ede23b4479856d10be1fdc1c9809f1405014e00080f501b6014c50a80f90cbe18343b7851d0ada21043b985b7190e08cc6db839d0ea21fa436a40db800203e406d40f5821203e407a4109800203e4080876f020f1474013856d108208cc36f86990511040607c80ff8ede03ee2b682b505ad036e3b7856d01b608c207cc20f000103d622a809c81e72f2c05040f187b62f42033c06700950036006823c81df003445d40ed801a27f2071c00d1ae9001600285d481c3003414740dd801a1b6206cc005052d03460068a7e819700341d940c7801a2492061c00d10ad03060028244817b00345b940b9801a1f7205bc00d0fb502be00687de8157003450540a7801a28b2052c00d0fc5028600689c8813b003451d408d801a298a043c00d14a101d60068a6680e7003436d406f801a296202fc00d0da5015e002878a80ab00344f04047801a287201ec00d1106298a00cc5350cca12f4023802318420a3414387311b6e069412940018002015452580190b4619543b78bcb12b2133c06e825713bd0006441803d00aa01d400080190dea236202ac0010a16006201ec001003200f42d189df0cb61bd402f89d8807b)) (q (ReplayFast.packedGroup 6 0x4003c0090235000e0018001000a002401e8881160e01d2001c0050002168c00480cb001e003401f80ee8003007400980010b46277c0048003000e0d540248200800f00042d1809913bd000e00085a313be00140138019009a0052000c00900a60ee400480170026007c00180070002010c004800500522e5c5448367012206446b0806d00d5001e00d85a30caa001401480270072012c012800b007600c40088149008a001c02380b704de05cc22c82390769007e004805b00a5000e001801d8012005e01e876e8007004c1dc8003002700240294003801a027c020800d013e168c32a800900ce2e5c167852b099e006c2d18655000a00a40a08003006601940b18955055e00bc21883ff031e008a001c52b099e006c21c84b90a0a07240234001855a001400d800900c200840218a890006185c0198000801b001401380090052199c01d82d3005a004c02881f90fb200341ba4011803600e402f400d830200aa004c00500520024006808d0b46038432e801f00a900360088009001a00140148531002e007430685a30caa2bd445488410116048c118812505261a0463d8c03087602e46a781a9017a1e6a008c0170c1a013c0088035001a002405280050052017441b80630b46015c32a88e7006e2adc02c84550199018e00b86990a6608ca02ecb0d07e6344c3858780809f00140148073002d007e00f804e802f067400b401180ba004400bc009002d00d646580348043006c01482ad0ea50006010800080c30b9c000405f83360002028c2ab0001013e03e8000809707ac000400b80160002024c1b70001011e03d8000808b0654000403f81460002016c02d000100f613c8000807701fc000403998a2000201bcd6d000100d65ee800080672ac4000403199160002017cbdf000100ae40a800080530bb4000402787320002012c3490001007e1a68000803b1d74000401b8ebe0002004c0510011004605d8000801300740088025000a0034004808700ea029c02e8029013a02ac28f81cd0c5d00260028025001a0022008c025001a0014008853b097a0004335809b0eba183401981a70b6e2ac403280cf05de04e400d86ed18a9006e000875d0c1a16dc558866b0066315400086b30c1e2a7405f8dd08023009402e8d91000a0034012802900ba1dbc07b80d5079a009a004c001015e026c176802b0d66183c00d801f0012004415b80c505461bca015c00105da00ac3a686110c2607ec0a28d1d015900ae000866b0eba16dc0948ab100ca04f406782ef18a900a6000875d0c1a16dc1974025833a012400e819d0e8206740148331007200943b78665001a00ac07b80d506f236f41e68a93054e075436f896a8053001407f80010ebe034c15685390a5a141419983390862019446881ef028a08ea00dc001003e099c63f861d15621adc15d400d800200141768399069600343ae82490062082c18a8061018a00bc189815d152e0f8400d830f03420c5c20a400d800a00a4006802f00020d2c1cc8313152e0f841878bb1062e0c4420a80cf03420e2a017c001001a0014017827b006d00be0008029001a001405b803700020d2c1cc83db082e0c5c078402980020014006815d0e8a00da011c0c90001004e37b84af0e590046335808e801b00fc000400980021d743358c28800b0004004803500090026004806f007a002400286f500de1b943b780550a3a07a46d88dc10a2500160048075008e00443068661001a02ac06882e51082193c36f820700090036000801100120034046814b023d0046004802f001b0004006865f0c1a1d740048075008e00ac00880a71082193c36f820714de23ec3fc80c705d60442008c00100120034107809d03da0282006c00900ea011c3328013001a027426180291b7a00ec00e80e30212167c18e400d8012008c00680110083000429a8665097a31ac6e7875f03b6013c00e8b97162500363b7800d0073133c16b4013802603fc011809900020ab410082d7009602d2011c0010012008c04e8029072e01c2014c455010d008e000800900de008c016803880331f6400c4023801200a444f80228053000404c8029023500962b0810c801300040128009006b048c0a940098002010401286610c1a1d7401a80091082353c24e808307fa128c08384d91b9e363c6e48995155a0d54299849102261132020c001004a1984107860d0eba002401a802b1082193c36f87030d0201040228b3707622ebc1e9824106aa1a64454876f106e03dc5638d82808b000442086810cc218343ae8bd5132a10cc49e4041804a083c00480d7023a16f459880f4804b002401285a313be00040ce80da804b009400483b9002d009602f8041006a00240128063012a159c41b88e7156e0112031c00900c61da2012c05f001200d4009883700c6014c012819d178607d2031c05f054e00d402089fb001200ac1b38a890b3e037c06c8b2b11f603b43fc87fd02bd017e000805b00121dbc2d1851d010a028a02dc6150a56133c32083aa8083002401a801700020bac19f8669183a085c06b83fd1aaa194201ac001008200d4107809302ad01060008009006a010401480db0012005c1dc80348083000403185a2806b000401a80090082016c034800100be02c4330860d0eba0374106822d16ee0e4c6b8405b8002010401a805b0eba198405886bf0d7a) (ReplayFast.packedGroup 1 0x12168c0008003002e0382001c001000a000c08180068007002400b80010006168c00280cb00da))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438094 : (runProg 6 (evenMask 217) (s2438094,get4 s2438094 0) p2438094).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h58 h60 h64 h100 h107 h115 h125 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u99 := (R u115 (R u107 (R u100 Z1780 100) 107) 115)
  have u36 := (R u100 Z1799 100)
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u115 (R u107 Z3039 107) 115) 121)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2438094 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3373,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z895,Z4068,Z895,Z895⟩,Z1586,Z2488⟩,⟨⟨(R u71 Z311 71),Z3620,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1093 70),(R u70 Z1946 70),Z2730⟩,⟨⟨Z540,Z3895,Z540,Z540⟩,(R (R Z1291 u28 28) u58 58),Z2165,(R u115 Z2844 115)⟩,⟨⟨(R u71 Z714 71),Z3982,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1485,Z2363,(R u57 Z3118 57)⟩⟩,⟨⟨⟨Z35,Z3432,Z35,Z35⟩,⟨Z945,Z4091,Z945,Z945⟩,(R u1 Z1659 1),Z2542⟩,⟨⟨(R u1 Z386 1),Z3735,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1129 7),(R u71 Z2000 71),Z2759⟩,⟨⟨Z576,Z3914,Z576,Z576⟩,(R Z1345 u28 28),Z2236,Z2896⟩,⟨⟨Z771,Z4002,Z771,Z771⟩,Z1512,Z2385,(R Z3205 u125 125)⟩⟩,⟨⟨⟨Z141,Z3501,Z141,Z141⟩,⟨Z1000,Z4133,Z1000,Z1000⟩,Z1744,Z2591⟩,⟨⟨Z443,Z3803,Z443,Z443⟩,Z1187,Z2064,Z2787⟩,⟨⟨Z619,Z3942,Z619,Z619⟩,Z1404,Z2283,(R u57 Z2927 57)⟩,⟨⟨(R u1 Z804 1),Z4024,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1532,Z2422,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3568,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1041,Z4161,Z1041,Z1041⟩,Z1886,(R u115 (R u100 Z2676 100) 115)⟩,⟨⟨(R Z496 u43 43),Z3861,(R Z496 u43 43),(R Z496 u43 43)⟩,(R u57 Z1225 57),Z2117,Z2808⟩,⟨⟨(R u70 Z667 70),Z3962,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1456,Z2335,(R Z2998 u124 124)⟩,⟨⟨Z854,Z4046,Z854,Z854⟩,Z1564,Z2464,(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3380,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z921 u51 51),Z4073,(R Z921 u51 51),(R Z921 u51 51)⟩,(R (R Z1612 u28 28) u64 64),(R u57 Z2506 57)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3686,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u70 Z1100 70),(R u70 Z1951 70),Z2739⟩,⟨⟨Z554,Z3901,Z554,Z554⟩,(R (R Z1295 u28 28) u58 58),Z2169,(R u115 Z2849 115)⟩,⟨⟨(R u71 Z723 71),Z3986,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1490,Z2368,Z3158⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3443,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z958,Z4097,Z958,Z958⟩,Z1693,Z2557⟩,⟨⟨(R u65 Z408 65),Z3758,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1144 71),Z2013,Z2767⟩,⟨⟨Z580,Z3922,Z580,Z580⟩,Z1354,(R u107 Z2250 107),Z2906⟩,⟨⟨Z778,Z4008,Z778,Z778⟩,Z1517,Z2398,(R Z3209 u125 125)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3517,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1004,Z4139,Z1004,Z1004⟩,(R u100 (R Z1848 u99 99) 100),(R (R u115 (R Z2641 u99 99) 115) u123 123)⟩,⟨⟨Z453,Z3823,Z453,Z453⟩,Z1196,(R u57 Z2081 57),Z2792⟩,⟨⟨(R Z628 u69 69),Z3946,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1412,Z2306,(R u121 Z2933 121)⟩,⟨⟨(R u65 Z821 65),Z4030,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1537,Z2432,Z3293⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3574,(R u7 Z286 7),(R u7 Z286 7)⟩,(R Z1051 u69 69),Z1895,(R u115 (R u100 Z2683 100) 115)⟩,⟨⟨Z506,Z3874,Z506,Z506⟩,(R u57 Z1232 57),Z2132,Z2821⟩,⟨⟨(R u70 Z674 70),Z3966,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1462,Z2343,(R u60 Z3060 60)⟩,⟨⟨Z868,Z4050,Z868,Z868⟩,Z1569,Z2469,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3386,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u115 Z928 115),Z4079,(R u115 Z928 115),(R u115 Z928 115)⟩,Z1627,(R u121 Z2522 121)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3701,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1113 7),(R u7 Z1968 7),(R Z2748 u125 125)⟩,⟨⟨Z559,Z3906,Z559,Z559⟩,Z1316,(R u107 Z2209 107),Z2860⟩,⟨⟨(R u71 Z730 71),Z3990,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1496,Z2374,(R Z3183 u58 58)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3470,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z977 u28 28),Z4114,(R Z977 u28 28),(R Z977 u28 28)⟩,(R u100 Z1721 100),(R Z2566 u58 58)⟩,⟨⟨Z424,Z3773,Z424,Z424⟩,(R u71 Z1152 71),(R u100 Z2042 100),Z2776⟩,⟨⟨(R Z602 u5 5),Z3926,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1365,(R u107 Z2256 107),Z2910⟩,⟨⟨Z787,Z4014,Z787,Z787⟩,Z1522,(R u107 Z2413 107),(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3524,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1025 u5 5),Z4145,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1852,(R (R u115 (R Z2645 u99 99) 115) u123 123)⟩,⟨⟨Z460,Z3828,Z460,Z460⟩,Z1204,(R u121 Z2096 121),Z2797⟩,⟨⟨(R u6 Z635 6),Z3950,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1423 u124 124),(R Z2323 u125 125),(R u121 Z2944 121)⟩,⟨⟨(R u65 Z830 65),Z4034,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1544,Z2442,Z3300⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3591,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u6 Z1067 6),(R u6 Z1909 6),Z2700⟩,⟨⟨(R u107 Z513 107),Z3878,(R u107 Z513 107),(R u107 Z513 107)⟩,(R u121 Z1252 121),(R Z2142 u58 58),Z2835⟩,⟨⟨Z682,Z3972,Z682,Z682⟩,Z1471,Z2351,(R (R u60 (R (R Z3076 u28 28) u58 58) 60) u188 188)⟩,⟨⟨Z878,Z4056,Z878,Z878⟩,Z1573,Z2476,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3415,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z935,Z4085,Z935,Z935⟩,Z1636,(R u121 (R u115 Z2529 115) 121)⟩,⟨⟨(R u1 Z370 1),Z3710,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1122 7),(R u71 Z1988 71),Z2753⟩,⟨⟨Z567,Z3910,Z567,Z567⟩,Z1320,(R (R u107 (R Z2221 u99 99) 107) u123 123),Z2888⟩,⟨⟨Z751,Z3998,Z751,Z751⟩,Z1508,Z2379,Z3198⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3491,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z989,Z4119,Z989,Z989⟩,(R u100 Z1730 100),Z2586⟩,⟨⟨Z433,Z3778,Z433,Z433⟩,Z1163,(R u100 Z2049 100),Z2783⟩,⟨⟨Z612,Z3932,Z612,Z612⟩,(R Z1373 u123 123),(R u100 Z2264 100),(R u57 Z2921 57)⟩,⟨⟨Z792,Z4018,Z792,Z792⟩,Z1528,Z2418,Z3247⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3550,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1034,Z4151,Z1034,Z1034⟩,Z1879,Z2660⟩,⟨⟨Z469,Z3837,Z469,Z469⟩,Z1213,(R u121 (R u107 Z2104 107) 121),Z2803⟩,⟨⟨(R u6 Z648 6),Z3954,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1428,(R Z2328 u125 125),(R u121 Z2979 121)⟩,⟨⟨(R u65 Z837 65),Z4040,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1553,(R Z2459 u64 64),Z3310⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3614,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1079,(R u70 Z1938 70),Z2719⟩,⟨⟨Z527,Z3882,Z527,Z527⟩,(R u121 Z1260 121),Z2159,(R u115 Z2839 115)⟩,⟨⟨(R u7 Z695 7),Z3978,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1479 u125 125),Z2359,(R u57 Z3111 57)⟩,⟨⟨Z886,Z4062,Z886,Z886⟩,Z1579,Z2484,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3375,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z896,Z4069,Z896,Z896⟩,Z1587,(R u57 Z2493 57)⟩,⟨⟨(R u71 Z312 71),Z3641,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1095 70),(R u70 Z1947 70),Z2733⟩,⟨⟨(R Z548 u28 28),Z3896,(R Z548 u28 28),(R Z548 u28 28)⟩,(R (R Z1292 u28 28) u58 58),Z2166,(R u115 Z2845 115)⟩,⟨⟨(R u71 Z717 71),Z3983,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1486,Z2365,(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3433,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z951,Z4093,Z951,Z951⟩,(R u65 Z1673 65),Z2545⟩,⟨⟨(R u65 Z396 65),Z3746,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1130 7),(R u71 Z2004 71),Z2761⟩,⟨⟨Z577,Z3917,Z577,Z577⟩,(R Z1346 u28 28),(R u60 Z2239 60),Z2898⟩,⟨⟨Z772,Z4005,Z772,Z772⟩,Z1513,Z2390,(R Z3206 u125 125)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3506,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1001,Z4135,Z1001,Z1001⟩,(R (R (R Z1770 u36 36) u43 43) u51 51),Z2592⟩,⟨⟨Z448,Z3806,Z448,Z448⟩,Z1191,(R u57 Z2070 57),Z2788⟩,⟨⟨Z622,Z3943,Z622,Z622⟩,Z1406,Z2297,(R u57 Z2928 57)⟩,⟨⟨(R u1 Z806 1),Z4025,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1533,Z2424,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3569,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1043,Z4163,Z1043,Z1043⟩,Z1889,(R u115 Z2677 115)⟩,⟨⟨Z501,Z3866,Z501,Z501⟩,(R u57 Z1226 57),Z2121,Z2814⟩,⟨⟨(R u70 Z668 70),Z3963,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1457,Z2337,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z856,Z4047,Z856,Z856⟩,Z1565,Z2465,(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3382,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z924 u51 51),Z4075,(R Z924 u51 51),(R Z924 u51 51)⟩,(R (R Z1613 u28 28) u64 64),(R Z2511 u51 51)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3689,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u70 Z1102 70),Z1952,Z2742⟩,⟨⟨Z555,Z3902,Z555,Z555⟩,Z1312,(R u107 Z2197 107),(R u115 Z2850 115)⟩,⟨⟨(R u71 Z726 71),Z3987,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1491,Z2369,(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3445,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z964,Z4098,Z964,Z964⟩,Z1710,(R Z2562 u58 58)⟩,⟨⟨(R u65 Z412 65),Z3759,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u71 Z1146 71),(R Z2033 u36 36),Z2768⟩,⟨⟨Z590,Z3923,Z590,Z590⟩,Z1359,(R u107 (R u100 Z2251 100) 107),Z2907⟩,⟨⟨Z781,Z4011,Z781,Z781⟩,Z1518,(R Z2404 u43 43),Z3210⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3519,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1008,Z4140,Z1008,Z1008⟩,(R u100 (R Z1849 u99 99) 100),(R (R u115 Z2642 115) u123 123)⟩,⟨⟨Z454,Z3825,Z454,Z454⟩,Z1198,(R u57 Z2083 57),Z2793⟩,⟨⟨(R Z630 u69 69),Z3947,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1413,Z2307,(R u121 Z2934 121)⟩,⟨⟨(R u65 Z824 65),Z4031,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1538,Z2435,Z3294⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3575,(R u7 Z287 7),(R u7 Z287 7)⟩,(R Z1053 u69 69),(R Z1900 u69 69),(R u100 Z2685 100)⟩,⟨⟨(R u107 Z507 107),Z3875,(R u107 Z507 107),(R u107 Z507 107)⟩,(R u121 Z1246 121),(R Z2138 u58 58),(R Z2829 u51 51)⟩,⟨⟨(R u70 Z676 70),Z3969,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1465,Z2345,(R (R (R u60 (R Z3073 u58 58) 60) u64 64) u188 188)⟩,⟨⟨Z873,Z4052,Z873,Z873⟩,Z1570,Z2470,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3388,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z929,Z4081,Z929,Z929⟩,Z1629,(R u121 Z2523 121)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3703,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1116 7),(R u7 Z1974 7),(R Z2750 u125 125)⟩,⟨⟨Z561,Z3907,Z561,Z561⟩,Z1317,(R (R u107 (R Z2217 u99 99) 107) u123 123),(R Z2880 u64 64)⟩,⟨⟨(R u71 Z732 71),Z3993,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1497,Z2376,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3472,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z979,Z4115,Z979,Z979⟩,(R u100 Z1722 100),Z2571⟩,⟨⟨Z425,Z3774,Z425,Z425⟩,(R u71 Z1153 71),(R u100 Z2043 100),Z2780⟩,⟨⟨Z607,Z3929,Z607,Z607⟩,(R Z1370 u123 123),(R u107 (R u100 Z2258 100) 107),Z2911⟩,⟨⟨Z789,Z4015,Z789,Z789⟩,Z1523,(R u107 Z2414 107),(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3534,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1027 u5 5),Z4146,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1860,(R (R u115 (R Z2646 u99 99) 115) u123 123)⟩,⟨⟨Z463,Z3830,Z463,Z463⟩,Z1207,(R u121 Z2098 121),Z2800⟩,⟨⟨(R u6 Z638 6),Z3951,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1425 u124 124),(R Z2325 u125 125),(R (R (R u121 Z2945 121) u123 123) u125 125)⟩,⟨⟨(R u65 Z832 65),Z4035,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1547,Z2446,Z3304⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3593,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u6 Z1069 6),(R u6 Z1925 6),Z2706⟩,⟨⟨(R u107 Z516 107),Z3879,(R u107 Z516 107),(R u107 Z516 107)⟩,(R u121 Z1255 121),Z2150,Z2836⟩,⟨⟨Z686,Z3975,Z686,Z686⟩,(R Z1476 u125 125),Z2356,(R (R (R u60 (R (R Z3078 u28 28) u58 58) 60) u64 64) u188 188)⟩,⟨⟨Z880,Z4058,Z880,Z880⟩,Z1575,Z2478,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3417,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u115 Z937 115),Z4086,(R u115 Z937 115),(R u115 Z937 115)⟩,Z1637,(R u121 Z2531 121)⟩,⟨⟨(R u1 Z373 1),Z3713,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1124 7),(R u71 Z1993 71),Z2754⟩,⟨⟨Z569,Z3911,Z569,Z569⟩,Z1321,(R (R u107 (R Z2222 u99 99) 107) u123 123),Z2889⟩,⟨⟨Z758,Z3999,Z758,Z758⟩,Z1509,Z2380,Z3200⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3495,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z991,Z4121,Z991,Z991⟩,(R u100 Z1731 100),Z2588⟩,⟨⟨Z434,Z3780,Z434,Z434⟩,Z1164,Z2051,Z2784⟩,⟨⟨Z613,Z3936,Z613,Z613⟩,(R Z1374 u123 123),(R u100 Z2267 100),(R u57 Z2922 57)⟩,⟨⟨(R u1 Z795 1),Z4019,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1529,(R u107 Z2419 107),Z3257⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3563,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1035,Z4152,Z1035,Z1035⟩,Z1880,(R u60 Z2662 60)⟩,⟨⟨Z472,Z3840,Z472,Z472⟩,Z1216,(R u121 (R u107 Z2106 107) 121),Z2804⟩,⟨⟨(R u6 Z651 6),Z3957,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1450,Z2329,(R u121 Z2980 121)⟩,⟨⟨Z840,Z4041,Z840,Z840⟩,Z1561,(R Z2460 u64 64),(R Z3311 u124 124)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3615,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1086 70),(R u70 Z1940 70),Z2721⟩,⟨⟨Z528,Z3883,Z528,Z528⟩,(R u121 Z1261 121),Z2161,Z2840⟩,⟨⟨(R u7 Z700 7),Z3979,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1480 u125 125),Z2360,(R u57 Z3112 57)⟩,⟨⟨Z889,Z4063,Z889,Z889⟩,Z1581,Z2485,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3376,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z897,Z4070,Z897,Z897⟩,(R (R Z1609 u28 28) u64 64),(R u57 Z2497 57)⟩,⟨⟨(R u71 Z313 71),Z3644,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1097 70),(R u70 Z1949 70),Z2736⟩,⟨⟨(R Z550 u28 28),Z3897,(R Z550 u28 28),(R Z550 u28 28)⟩,(R (R Z1293 u28 28) u58 58),Z2167,Z2846⟩,⟨⟨(R u71 Z720 71),Z3984,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1487,Z2366,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3434,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z952,Z4094,Z952,Z952⟩,(R u65 Z1676 65),Z2548⟩,⟨⟨(R u65 Z399 65),Z3756,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1139 71),(R Z2005 u99 99),Z2762⟩,⟨⟨Z578,Z3918,Z578,Z578⟩,(R Z1347 u28 28),(R u60 Z2242 60),Z2900⟩,⟨⟨Z775,Z4006,Z775,Z775⟩,Z1514,Z2392,(R Z3207 u125 125)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3509,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1002,Z4136,Z1002,Z1002⟩,(R u100 (R Z1846 u99 99) 100),Z2593⟩,⟨⟨Z450,Z3816,Z450,Z450⟩,Z1193,(R u57 Z2072 57),Z2790⟩,⟨⟨Z625,Z3944,Z625,Z625⟩,Z1407,Z2299,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u1 Z808 1),Z4027,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1534,(R u107 Z2425 107),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3570,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1045,Z4164,Z1045,Z1045⟩,Z1890,(R u115 (R u100 Z2679 100) 115)⟩,⟨⟨Z503,Z3868,Z503,Z503⟩,(R u57 Z1229 57),Z2124,Z2815⟩,⟨⟨(R u70 Z670 70),Z3964,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1459,Z2339,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z860,Z4048,Z860,Z860⟩,Z1566,Z2467,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3384,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z925,Z4076,Z925,Z925⟩,Z1621,(R u121 (R u115 Z2516 115) 121)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3690,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u70 Z1103 70),(R u7 Z1962 7),Z2745⟩,⟨⟨Z556,Z3904,Z556,Z556⟩,Z1313,(R u107 Z2200 107),Z2856⟩,⟨⟨(R u71 Z727 71),Z3988,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1492,Z2371,(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3446,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z972 u28 28),Z4100,(R Z972 u28 28),(R Z972 u28 28)⟩,(R Z1717 u36 36),(R Z2563 u58 58)⟩,⟨⟨Z417,Z3762,Z417,Z417⟩,(R u71 Z1148 71),(R Z2034 u36 36),Z2770⟩,⟨⟨Z596,Z3924,Z596,Z596⟩,Z1360,(R u107 Z2253 107),Z2908⟩,⟨⟨Z784,Z4012,Z784,Z784⟩,Z1519,(R u107 Z2409 107),Z3211⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3521,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1013,Z4142,Z1013,Z1013⟩,(R u100 (R Z1850 u99 99) 100),(R u115 (R Z2643 u99 99) 115)⟩,⟨⟨Z457,Z3826,Z457,Z457⟩,Z1200,(R Z2086 u43 43),Z2794⟩,⟨⟨(R Z631 u69 69),Z3948,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1415,Z2309,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z826 65),Z4032,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1541,Z2436,Z3298⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3579,(R u7 Z292 7),(R u7 Z292 7)⟩,Z1057,(R Z1901 u69 69),(R u100 Z2689 100)⟩,⟨⟨(R u107 Z510 107),Z3876,(R u107 Z510 107),(R u107 Z510 107)⟩,(R u121 Z1249 121),(R Z2140 u58 58),(R u115 Z2833 115)⟩,⟨⟨(R u70 Z677 70),Z3970,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1466,Z2346,(R (R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64) u188 188)⟩,⟨⟨Z875,Z4054,Z875,Z875⟩,Z1571,Z2471,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3390,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u115 Z931 115),Z4082,(R u115 Z931 115),(R u115 Z931 115)⟩,Z1634,(R u121 (R u115 Z2525 115) 121)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3707,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1118 7),(R u7 Z1978 7),(R Z2751 u125 125)⟩,⟨⟨Z564,Z3908,Z564,Z564⟩,Z1318,(R (R u107 Z2219 107) u123 123),(R Z2881 u64 64)⟩,⟨⟨Z735,Z3994,Z735,Z735⟩,Z1499,Z2377,Z3195⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3473,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z980,Z4116,Z980,Z980⟩,Z1725,Z2577⟩,⟨⟨Z427,Z3775,Z427,Z427⟩,(R u71 Z1155 71),Z2045,Z2781⟩,⟨⟨Z609,Z3930,Z609,Z609⟩,(R Z1371 u123 123),(R u100 Z2260 100),(R u57 Z2919 57)⟩,⟨⟨Z790,Z4016,Z790,Z790⟩,Z1525,(R u107 Z2415 107),Z3245⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3545,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1031,Z4148,Z1031,Z1031⟩,Z1866,Z2647⟩,⟨⟨Z466,Z3833,Z466,Z466⟩,Z1210,(R u121 Z2100 121),Z2801⟩,⟨⟨(R u6 Z642 6),Z3952,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1426 u124 124),(R Z2326 u125 125),(R u121 Z2977 121)⟩,⟨⟨(R u65 Z834 65),Z4037,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1549,Z2448,Z3305⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3596,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u6 Z1073 6),Z1926,Z2707⟩,⟨⟨(R u107 Z519 107),Z3880,(R u107 Z519 107),(R u107 Z519 107)⟩,(R u121 Z1257 121),Z2155,(R u115 Z2837 115)⟩,⟨⟨(R u7 Z688 7),Z3976,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1477 u125 125),Z2357,(R u57 Z3106 57)⟩,⟨⟨Z882,Z4059,Z882,Z882⟩,Z1576,Z2482,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3418,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u115 Z939 115),Z4088,(R u115 Z939 115),(R u115 Z939 115)⟩,Z1638,(R u121 Z2532 121)⟩,⟨⟨(R u1 Z376 1),Z3725,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1126 7),(R u71 Z1994 71),Z2755⟩,⟨⟨Z574,Z3912,Z574,Z574⟩,Z1322,Z2223,Z2893⟩,⟨⟨Z760,Z4000,Z760,Z760⟩,Z1510,Z2381,Z3201⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3498,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z998,Z4122,Z998,Z998⟩,(R u100 Z1733 100),Z2589⟩,⟨⟨Z437,Z3783,Z437,Z437⟩,Z1181,(R u100 Z2054 100),Z2785⟩,⟨⟨Z616,Z3937,Z616,Z616⟩,Z1402,Z2276,(R u57 Z2924 57)⟩,⟨⟨(R u1 Z798 1),Z4021,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1530,(R u107 Z2420 107),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3564,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1037,Z4158,Z1037,Z1037⟩,Z1881,(R u60 Z2665 60)⟩,⟨⟨Z473,Z3841,Z473,Z473⟩,(R u57 Z1220 57),(R u121 Z2107 121),Z2805⟩,⟨⟨(R u70 Z661 70),Z3958,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1451,Z2330,(R u121 Z2981 121)⟩,⟨⟨Z845,Z4043,Z845,Z845⟩,Z1562,Z2462,(R Z3312 u124 124)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3616,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1089 70),(R u70 Z1941 70),Z2722⟩,⟨⟨Z531,Z3885,Z531,Z531⟩,Z1263,Z2163,Z2841⟩,⟨⟨(R u7 Z701 7),Z3980,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1481,Z2361,(R u57 Z3116 57)⟩,⟨⟨Z892,Z4064,Z892,Z892⟩,Z1584,Z2486,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3378,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z898,Z4072,Z898,Z898⟩,(R (R Z1610 u28 28) u64 64),(R u57 Z2505 57)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3675,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1099 70),(R u70 Z1950 70),Z2738⟩,⟨⟨(R Z552 u28 28),Z3898,(R Z552 u28 28),(R Z552 u28 28)⟩,(R Z1294 u58 58),Z2168,Z2847⟩,⟨⟨(R u71 Z721 71),Z3985,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1488,Z2367,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3441,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z955,Z4095,Z955,Z955⟩,(R Z1687 u99 99),Z2554⟩,⟨⟨(R u65 Z405 65),Z3757,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1142 71),Z2011,Z2764⟩,⟨⟨Z579,Z3921,Z579,Z579⟩,Z1353,(R (R Z2245 u36 36) u43 43),Z2901⟩,⟨⟨Z777,Z4007,Z777,Z777⟩,Z1516,Z2396,(R Z3208 u125 125)⟩⟩,⟨⟨⟨Z188,Z3512,Z188,Z188⟩,⟨Z1003,Z4138,Z1003,Z1003⟩,(R u100 (R Z1847 u99 99) 100),(R u115 Z2627 115)⟩,⟨⟨Z451,Z3817,Z451,Z451⟩,Z1194,(R u57 Z2074 57),Z2791⟩,⟨⟨(R Z627 u69 69),Z3945,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1409,Z2304,(R u121 Z2932 121)⟩,⟨⟨(R u1 Z811 1),Z4028,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1535,(R u107 Z2427 107),Z3292⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3572,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1048,Z4167,Z1048,Z1048⟩,Z1892,(R u115 Z2680 115)⟩,⟨⟨(R u107 Z504 107),Z3873,(R u107 Z504 107),(R u107 Z504 107)⟩,(R u57 Z1231 57),Z2130,Z2820⟩,⟨⟨(R u70 Z673 70),Z3965,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1460,Z2341,(R u57 Z3012 57)⟩,⟨⟨Z863,Z4049,Z863,Z863⟩,Z1567,Z2468,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3385,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z926,Z4077,Z926,Z926⟩,Z1622,(R u121 Z2519 121)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3696,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1105,(R u7 Z1967 7),(R Z2747 u125 125)⟩,⟨⟨Z558,Z3905,Z558,Z558⟩,Z1315,(R u107 Z2203 107),Z2859⟩,⟨⟨(R u71 Z729 71),Z3989,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1494,Z2372,(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3469,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z973 u28 28),Z4101,(R Z973 u28 28),(R Z973 u28 28)⟩,(R u100 Z1720 100),(R Z2565 u58 58)⟩,⟨⟨Z421,Z3763,Z421,Z421⟩,(R u71 Z1150 71),Z2040,Z2771⟩,⟨⟨Z599,Z3925,Z599,Z599⟩,Z1362,(R u107 (R u100 Z2254 100) 107),Z2909⟩,⟨⟨Z786,Z4013,Z786,Z786⟩,Z1520,Z2412,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3522,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1022,Z4143,Z1022,Z1022⟩,(R u100 Z1851 100),(R (R u115 (R Z2644 u99 99) 115) u123 123)⟩,⟨⟨Z459,Z3827,Z459,Z459⟩,Z1202,(R u121 (R u107 Z2093 107) 121),Z2796⟩,⟨⟨(R Z632 u69 69),Z3949,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1418,Z2311,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z828 65),Z4033,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1543,Z2440,Z3299⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3589,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1063 6),(R Z1902 u69 69),(R u100 Z2692 100)⟩,⟨⟨Z512,Z3877,Z512,Z512⟩,(R u121 Z1251 121),(R Z2141 u58 58),Z2834⟩,⟨⟨(R u70 Z679 70),Z3971,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1468,Z2348,(R (R (R u60 (R (R Z3075 u28 28) u58 58) 60) u64 64) u188 188)⟩,⟨⟨Z876,Z4055,Z876,Z876⟩,Z1572,Z2473,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3412,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u115 Z933 115),Z4083,(R u115 Z933 115),(R u115 Z933 115)⟩,Z1635,(R u121 (R u115 Z2528 115) 121)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3708,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1120 7),Z1979,(R Z2752 u125 125)⟩,⟨⟨Z566,Z3909,Z566,Z566⟩,Z1319,(R (R u107 (R Z2220 u99 99) 107) u123 123),Z2887⟩,⟨⟨Z739,Z3997,Z739,Z739⟩,Z1500,Z2378,Z3196⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3488,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z985,Z4118,Z985,Z985⟩,Z1727,Z2584⟩,⟨⟨Z431,Z3776,Z431,Z431⟩,(R u71 Z1156 71),(R u100 Z2048 100),Z2782⟩,⟨⟨Z610,Z3931,Z610,Z610⟩,(R Z1372 u123 123),Z2262,(R u57 Z2920 57)⟩,⟨⟨Z791,Z4017,Z791,Z791⟩,Z1526,Z2416,Z3246⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3546,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1032,Z4149,Z1032,Z1032⟩,Z1869,(R u60 Z2658 60)⟩,⟨⟨Z468,Z3835,Z468,Z468⟩,Z1212,(R u121 (R u107 Z2102 107) 121),Z2802⟩,⟨⟨(R u6 Z644 6),Z3953,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1427 u124 124),(R Z2327 u125 125),(R u121 Z2978 121)⟩,⟨⟨(R u65 Z835 65),Z4039,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1550,(R Z2458 u64 64),Z3306⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3613,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u6 Z1076 6),(R u70 Z1935 70),Z2713⟩,⟨⟨Z521,Z3881,Z521,Z521⟩,(R u121 Z1258 121),Z2158,(R u115 Z2838 115)⟩,⟨⟨(R u7 Z694 7),Z3977,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1478 u125 125),Z2358,(R u57 Z3110 57)⟩,⟨⟨Z884,Z4061,Z884,Z884⟩,Z1578,Z2483,Z3339⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3425,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u115 Z942 115),Z4089,(R u115 Z942 115),(R u115 Z942 115)⟩,Z1639,Z2541⟩,⟨⟨(R u1 Z377 1),Z3733,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1127 7),(R u71 Z1999 71),Z2758⟩,⟨⟨Z575,Z3913,Z575,Z575⟩,(R Z1344 u28 28),(R u60 Z2235 60),Z2894⟩,⟨⟨Z761,Z4001,Z761,Z761⟩,Z1511,Z2382,Z3204⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3500,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z999,Z4132,Z999,Z999⟩,Z1736,Z2590⟩,⟨⟨Z440,Z3801,Z440,Z440⟩,Z1186,Z2061,Z2786⟩,⟨⟨Z618,Z3938,Z618,Z618⟩,Z1403,Z2280,(R u57 Z2925 57)⟩,⟨⟨(R u1 Z802 1),Z4023,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1531,(R u107 Z2421 107),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3566,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1039,Z4160,Z1039,Z1039⟩,Z1884,(R u115 Z2674 115)⟩,⟨⟨Z474,Z3854,Z474,Z474⟩,(R u57 Z1223 57),(R u121 Z2109 121),Z2806⟩,⟨⟨(R u70 Z664 70),Z3961,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1453,Z2332,(R u121 Z2982 121)⟩,⟨⟨Z847,Z4044,Z847,Z847⟩,Z1563,Z2463,(R Z3313 u124 124)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3619,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1091 70),(R u70 Z1944 70),Z2729⟩,⟨⟨Z534,Z3886,Z534,Z534⟩,Z1269,Z2164,(R u115 Z2843 115)⟩,⟨⟨(R u7 Z704 7),Z3981,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1482,Z2362,(R u57 Z3117 57)⟩,⟨⟨Z894,Z4066,Z894,Z894⟩,Z1585,Z2487,Z3372⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438094 ok2438094)
