import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2466374 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 13355938164155175485482) (lf 155653) (lf 155653)) (node (lf 99517413531813) (lf 3211559) (lf 99517413531813) (lf 99517413531813)) (node (lf 33539064504349) (lf 15435874321) (lf 33539064504349) (lf 33539064504349)) (lf 5704933395)) (node (node (lf 9961593105864873607174) (lf 69826438324303) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118009301034107016) (lf 3293515) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 9371806279240076607646) (lf 14362787926) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 122610379350171)) (node (node (lf 7896026205551422750854) (lf 2089143) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16040452267) (lf 3359091) (lf 16040452267) (lf 16040452267)) (node (lf 56630687899719) (lf 139652339056726) (lf 56630687899719) (lf 56630687899719)) (lf 9371954918370892693662)) (node (node (lf 4228128799) (lf 141303956119745) (lf 4228128799) (lf 4228128799)) (node (lf 1515577) (lf 16912523388) (lf 1515577) (lf 1515577)) (lf 5167996997) (lf 128108608413863))) (node (node (node (lf 1335443) (lf 59930565189709) (lf 1335443) (lf 1335443)) (node (lf 100616656707747) (lf 3178801) (lf 100616656707747) (lf 100616656707747)) (node (lf 139101174472891) (lf 105563317338136) (lf 139101174472891) (lf 139101174472891)) (lf 12544200348022960848916)) (node (node (lf 1450129) (lf 140203773485231) (lf 1450129) (lf 1450129)) (node (lf 129205167055019) (lf 3424599) (lf 129205167055019) (lf 129205167055019)) (node (lf 141300197744817) (lf 125356808634426) (lf 141300197744817) (lf 141300197744817)) (lf 68725718605853)) (node (node (lf 828750302635278472) (lf 208915598639164) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 97318524526761) (lf 3391869) (lf 97318524526761) (lf 97318524526761)) (node (lf 8486466157489704943750) (lf 126459138850916) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 141302345474209)) (node (node (lf 12819095703) (lf 3482023) (lf 12819095703) (lf 12819095703)) (node (lf 106115288719529) (lf 12886007872) (lf 106115288719529) (lf 106115288719529)) (lf 14832738501) (lf 62129454227529))) (node (node (node (lf 581639) (lf 139104396091627) (lf 581639) (lf 581639)) (node (lf 57727112241189) (lf 3359035) (lf 57727112241189) (lf 57727112241189)) (node (lf 9298023808194401632412) (lf 105564391079976) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 5839167513)) (node (node (lf 1220629) (lf 13577312604388730732592) (lf 1220629) (lf 1220629)) (node (lf 7315234853) (lf 3514795) (lf 7315234853) (lf 7315234853)) (node (lf 1597507) (lf 136352327729216) (lf 1597507) (lf 1597507)) (lf 1135028616763637916)) (node (node (lf 120409073885339) (lf 210015244632158) (lf 120409073885339) (lf 120409073885339)) (node (lf 3557187619) (lf 1187973) (lf 3557187619) (lf 3557187619)) (node (lf 1044949476249747652) (lf 138554572243056) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 7181459491)) (node (node (lf 7084274890716363292816) (lf 3260687) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 7084382990303170461848) (lf 15704580202) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 14027448523) (lf 132506789404841))) (node (node (node (lf 368669) (lf 9298240007368016167084) (lf 368669) (lf 368669)) (node (lf 128104447402149) (lf 3547567) (lf 128104447402149) (lf 128104447402149)) (node (lf 106115691372719) (lf 109963242962996) (lf 106115691372719) (lf 106115691372719)) (lf 8120770585)) (node (node (lf 47830836387863) (lf 9445818464107210014928) (lf 47830836387863) (lf 47830836387863)) (node (lf 3288719399) (lf 3359083) (lf 3288719399) (lf 3288719399)) (node (lf 55531042054213) (lf 15033172052) (lf 55531042054213) (lf 55531042054213)) (lf 123710025195735)) (node (node (lf 6241361941) (lf 1153061708313116862) (lf 6241361941) (lf 6241361941)) (node (lf 11363464596172608667668) (lf 1089620) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 113813212455107) (lf 130307497435301)) (node (node (lf 1351717) (lf 3277083) (lf 1351717) (lf 1351717)) (node (lf 11584825526706189451290) (lf 12482723857) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 101553901283135817486237712) (lf 8855486620552901755048)))) (node (node (node (node (lf 286727) (lf 131407411765419) (lf 286727) (lf 286727)) (node (lf 6641602578041397330052) (lf 3375401) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 35738221977645) (lf 16107044881) (lf 35738221977645) (lf 35738221977645)) (lf 6107586627)) (node (node (lf 1433735) (lf 110620845065368920025317422) (lf 1433735) (lf 1433735)) (node (lf 58827831861283) (lf 3490127) (lf 58827831861283) (lf 58827831861283)) (node (lf 35738222010417) (lf 15436529766) (lf 35738222010417) (lf 35738222010417)) (lf 999920078253801626)) (node (node (lf 3825410069) (lf 1144050660230742198) (lf 3825410069) (lf 3825410069)) (node (lf 8781505959783715651750) (lf 3539315) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 98531217785703672605851654) (lf 128657491050586) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 53332690051153)) (node (node (lf 6375596059) (lf 9482770506747171569856) (lf 6375596059) (lf 6375596059)) (node (lf 31339638497305) (lf 1105937) (lf 31339638497305) (lf 31339638497305)) (lf 6241787981) (lf 1908841))) (node (node (node (lf 73733) (lf 68727060930661) (lf 73733) (lf 73733)) (node (lf 100617059360931) (lf 3326257) (lf 100617059360931) (lf 100617059360931)) (node (lf 139100906021037) (lf 119856968712216) (lf 139100906021037) (lf 139100906021037)) (lf 6376054855)) (node (node (lf 1812111379) (lf 9372022478413690945710) (lf 1812111379) (lf 1812111379)) (node (lf 1053944579064430763) (lf 3227993) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 141300197728441) (lf 136351925076026) (lf 141300197728441) (lf 141300197728441)) (lf 68725718556701)) (node (node (lf 50031738724379) (lf 141304224653533) (lf 50031738724379) (lf 50031738724379)) (node (lf 132503030849705) (lf 3506557) (lf 132503030849705) (lf 132503030849705)) (node (lf 5436416071) (lf 138553766936676) (lf 5436416071) (lf 5436416071)) (lf 1153045214564941984)) (node (node (lf 1318945) (lf 3178761) (lf 1318945) (lf 1318945)) (node (lf 136901614297257) (lf 1106004) (lf 136901614297257) (lf 136901614297257)) (lf 1695823) (lf 57731139051561))) (node (node (node (lf 1630343) (lf 130307900350669) (lf 1630343) (lf 1630343)) (node (lf 57728185999399) (lf 3522875) (lf 57728185999399) (lf 57728185999399)) (node (lf 35738356244511) (lf 119858042454056) (lf 35738356244511) (lf 35738356244511)) (lf 8120885321)) (node (node (lf 46732801155093) (lf 132507192107185) (lf 46732801155093) (lf 46732801155093)) (node (lf 11611234469) (lf 3391845) (lf 11611234469) (lf 11611234469)) (node (lf 5033746499) (lf 117661166649416) (lf 5033746499) (lf 5033746499)) (lf 69825498701915)) (node (node (lf 120409073868947) (lf 1720444884026638398) (lf 120409073868947) (lf 120409073868947)) (node (lf 11289668610479358230546) (lf 11275378728) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 1044949476249747592) (lf 139654889193596) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 55531981545509)) (node (node (lf 2617548835) (lf 3178773) (lf 2617548835) (lf 2617548835)) (node (lf 9150449853405433495704) (lf 16644104312) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 14966972619) (lf 136905372803301))) (node (node (node (lf 1286289) (lf 9298240007367613317292) (lf 1286289) (lf 1286289)) (node (lf 101716705222821) (lf 3178821) (lf 101716705222821) (lf 101716705222821)) (node (lf 105015911309487) (lf 123157382692916) (lf 105015911309487) (lf 105015911309487)) (lf 52233044189259)) (node (node (lf 87421443301523) (lf 9445818464106941382832) (lf 87421443301523) (lf 87421443301523)) (node (lf 4228243499) (lf 3178861) (lf 4228243499) (lf 4228243499)) (node (lf 112713432342723) (lf 16107044948) (lf 112713432342723) (lf 112713432342723)) (lf 123710025162959)) (node (node (lf 10537361557) (lf 141304359002305) (lf 10537361557) (lf 10537361557)) (node (lf 103366442524820) (lf 15033475168) (lf 103366442524820) (lf 103366442524820)) (lf 129206375243971) (lf 127558718357668)) (node (node (lf 29140078370853) (lf 3178785) (lf 29140078370853) (lf 29140078370853)) (node (lf 105015911211163) (lf 13422362641) (lf 105015911211163) (lf 105015911211163)) (lf 132506252353743) (lf 1925227)))) (node (node (node (node (lf 548899) (lf 129758144315562) (lf 548899) (lf 548899)) (node (lf 8412526040113757855876) (lf 3162411) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 68723839311901) (lf 16912449553) (lf 68723839311901) (lf 68723839311901)) (lf 5704933397)) (node (node (lf 1695919) (lf 132507192090799) (lf 1695919) (lf 1695919)) (node (lf 96218878664867) (lf 3342673) (lf 96218878664867) (lf 96218878664867)) (node (lf 11806208975238511067168) (lf 16912924796) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 122060489179290)) (node (node (lf 88520954929289) (lf 17249018041) (lf 88520954929289) (lf 88520954929289)) (node (lf 62126769446959) (lf 3424633) (lf 62126769446959) (lf 62126769446959)) (node (lf 127007083520195) (lf 139652607492186) (lf 127007083520195) (lf 127007083520195)) (lf 123710025212113)) (node (node (lf 86441664369572614550798358) (lf 3195139) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 66524816023593) (lf 11274616839) (lf 66524816023593) (lf 66524816023593)) (lf 7315628109) (lf 57731273498665))) (node (node (node (lf 1122437) (lf 68727060930605) (lf 1122437) (lf 1122437)) (node (lf 6715398561535624495238) (lf 3375413) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 139101174472885) (lf 128653061865496) (lf 139101174472885) (lf 139101174472885)) (lf 14967038151)) (node (node (lf 3422740499) (lf 62129856946225) (lf 3422740499) (lf 3422740499)) (node (lf 3288703019) (lf 3440987) (lf 3288703019) (lf 3288703019)) (node (lf 106115288670369) (lf 12885590080) (lf 106115288670369) (lf 106115288670369)) (lf 123709890977949)) (node (node (lf 50031738707987) (lf 140754468831452) (lf 50031738707987) (lf 50031738707987)) (node (lf 132504104607917) (lf 3408255) (lf 132504104607917) (lf 132504104607917)) (node (lf 114912455614661) (lf 136354877866086) (lf 114912455614661) (lf 114912455614661)) (lf 6913040483)) (node (node (lf 123705863954589) (lf 3195149) (lf 123705863954589) (lf 123705863954589)) (node (lf 136902151184565) (lf 14630838362) (lf 136902151184565) (lf 136902151184565)) (lf 7449747535) (lf 66527500509225))) (node (node (node (lf 110512261243017) (lf 139104396091621) (lf 110512261243017) (lf 110512261243017)) (node (lf 57728186064937) (lf 3211583) (lf 57728186064937) (lf 57728186064937)) (node (lf 69823216705583) (lf 128654135607336) (lf 69823216705583) (lf 69823216705583)) (lf 8120967253)) (node (node (lf 86321931657363) (lf 141303419347177) (lf 86321931657363) (lf 86321931657363)) (node (lf 12685025453) (lf 3539301) (lf 12685025453) (lf 12685025453)) (node (lf 97322144410151951708749891) (lf 126457259802696) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 52232909938767)) (node (node (lf 2214830107) (lf 17249067199) (lf 2214830107) (lf 2214830107)) (node (lf 31339638579221) (lf 1491077) (lf 31339638579221) (lf 31339638579221)) (lf 58829979623499) (lf 13134568226422340206660)) (node (node (lf 3422871587) (lf 3162391) (lf 3422871587) (lf 3422871587)) (node (lf 34638710399003) (lf 17046757502) (lf 34638710399003) (lf 34638710399003)) (lf 16040845519) (lf 136904835899561))) (node (node (node (lf 1679533) (lf 69826572574823) (lf 1679533) (lf 1679533)) (node (lf 101716705222793) (lf 3211591) (lf 101716705222793) (lf 101716705222793)) (node (lf 140200551866527) (lf 131953475846196) (lf 140200551866527) (lf 140200551866527)) (lf 52232909905947)) (node (node (lf 118208171548823) (lf 679987) (lf 118208171548823) (lf 118208171548823)) (node (lf 7449600047) (lf 3285391) (lf 7449600047) (lf 7449600047)) (node (lf 918844288368394372) (lf 119861129461846) (lf 918844288368394372) (lf 918844288368394372)) (lf 140202833862815)) (node (node (lf 12684894365) (lf 141304224751857) (lf 12684894365) (lf 12684894365)) (node (lf 12819308727) (lf 15436128358) (lf 12819308727) (lf 12819308727)) (lf 129207314800843) (lf 13208364209916567371846)) (node (node (lf 88253503491431971867082756) (lf 3457315) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 103366643761306) (lf 14362001425) (lf 103366643761306) (lf 103366643761306)) (lf 132506252353737) (lf 59930565173323)))) (node (node (node (node (lf 1597573) (lf 68727060930667) (lf 1597573) (lf 1597573)) (node (lf 56628003266595) (lf 3309867) (lf 56628003266595) (lf 56628003266595)) (node (lf 95509714816837451367415836) (lf 92369177608216) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 6241820741)) (node (node (lf 401425) (lf 140203907735727) (lf 401425) (lf 401425)) (node (lf 129204227498147) (lf 3473749) (lf 129204227498147) (lf 129204227498147)) (node (lf 141300197744829) (lf 12482936890) (lf 141300197744829) (lf 141300197744829)) (lf 51133398294605)) (node (node (lf 6789122479188201341064) (lf 2072701) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 62126769446953) (lf 3539321) (lf 62126769446953) (lf 62126769446953)) (node (lf 118211393151171) (lf 131956428636256) (lf 118211393151171) (lf 118211393151171)) (lf 123710025113761)) (node (node (lf 14966595743) (lf 3293443) (lf 14966595743) (lf 14966595743)) (node (lf 106115288719541) (lf 1491079) (lf 106115288719541) (lf 106115288719541)) (lf 15906480331) (lf 66527500755017))) (node (node (node (lf 1105927) (lf 110016824881924623630434348) (lf 1105927) (lf 1105927)) (node (lf 8486322024707295297670) (lf 3522869) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 139100905971869) (lf 139648178307096) (lf 139100905971869) (lf 139100905971869)) (lf 122060220711062)) (node (node (lf 10134659219) (lf 13577312605488510992464) (lf 10134659219) (lf 10134659219)) (node (lf 3288703013) (lf 3211615) (lf 3288703013) (lf 3288703013)) (node (lf 9445602264933595545760) (lf 125357211287616) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 139103322218653)) (node (node (lf 102815008792731) (lf 139104060407996) (lf 102815008792731) (lf 102815008792731)) (node (lf 8855301943827497320592) (lf 3539327) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 128106595147913) (lf 136355146301546) (lf 128106595147913) (lf 128106595147913)) (lf 7181492323)) (node (node (lf 106113677893785) (lf 3326221) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115288604825) (lf 15301927012) (lf 106115288604825) (lf 106115288604825)) (lf 6375989319) (lf 128108608659657))) (node (node (node (lf 237585) (lf 139104396091565) (lf 237585) (lf 237585)) (node (lf 89464347826477860678582280) (lf 3375425) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 106115691405495) (lf 139649252048936) (lf 106115691405495) (lf 106115691405495)) (lf 8120868889)) (node (node (lf 702645114753925252) (lf 132507057660081) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 15906349229) (lf 3457383) (lf 15906349229) (lf 15906349229)) (node (lf 111063963566275) (lf 138551887888456) (lf 111063963566275) (lf 111063963566275)) (lf 69825364451359)) (node (node (lf 2214830101) (lf 17114718431) (lf 2214830101) (lf 2214830101)) (node (lf 11363464596172608782372) (lf 12885991488) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 58829979607107) (lf 13134568226422339960868)) (node (node (lf 11208532131) (lf 3490073) (lf 11208532131) (lf 11208532131)) (node (lf 34638576115739) (lf 12080021521) (lf 34638576115739) (lf 34638576115739)) (lf 62127843418185) (lf 132506789159081))) (node (node (node (lf 647175) (lf 69826572574767) (lf 647175) (lf 647175)) (node (lf 8560118009301034123428) (lf 3457353) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 9371810785588751548590) (lf 12483739706) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 12765570287955624935450)) (node (node (lf 6715326495144419672198) (lf 2040023) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819243183) (lf 3408241) (lf 12819243183) (lf 12819243183)) (node (lf 1026932878649892996) (lf 128657222615126) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 140202699612367)) (node (node (lf 14832607389) (lf 141304224686273) (lf 14832607389) (lf 14832607389)) (node (lf 12819292327) (lf 16107217008) (lf 12819292327) (lf 12819292327)) (lf 1053962173398221003) (lf 13208364209366475784230)) (node (node (lf 125905424130211) (lf 3227941) (lf 125905424130211) (lf 125905424130211)) (node (lf 35738222026797) (lf 15033171985) (lf 35738222026797) (lf 35738222026797)) (lf 8855446076609772716176) (lf 58830516477995))))) (node (node (node (node (node (lf 286725) (lf 131407546245323) (lf 286725) (lf 286725)) (node (lf 125905692598437) (lf 3227943) (lf 125905692598437) (lf 125905692598437)) (node (lf 68723570860085) (lf 15436226662) (lf 68723570860085) (lf 68723570860085)) (lf 6107619411)) (node (node (lf 1302673) (lf 69826438324271) (lf 1302673) (lf 1302673)) (node (lf 1400875) (lf 3342667) (lf 1400875) (lf 1400875)) (node (lf 1581121) (lf 14631223386) (lf 1581121) (lf 1581121)) (lf 121510733373595)) (node (node (lf 1253401) (lf 1892567) (lf 1253401) (lf 1253401)) (node (lf 12819226791) (lf 3391859) (lf 12819226791) (lf 12819226791)) (node (lf 56630687883331) (lf 123159932829786) (lf 56630687883331) (lf 56630687883331)) (lf 9371950412022486253726)) (node (node (lf 6375612447) (lf 141303419248833) (lf 6375612447) (lf 6375612447)) (node (lf 35737953542185) (lf 17046683653) (lf 35737953542185) (lf 35737953542185)) (lf 6241755211) (lf 131407143297191))) (node (node (node (lf 1597587) (lf 59930565189677) (lf 1597587) (lf 1597587)) (node (lf 127004935774371) (lf 3211569) (lf 127004935774371) (lf 127004935774371)) (node (lf 103916399665325) (lf 109961363914776) (lf 103916399665325) (lf 103916399665325)) (lf 1761367)) (node (node (lf 1712273) (lf 9372026984762366017742) (lf 1712273) (lf 1712273)) (node (lf 129205167022243) (lf 3473751) (lf 129205167022243) (lf 129205167022243)) (node (lf 141300197744801) (lf 126456320278586) (lf 141300197744801) (lf 141300197744801)) (lf 68725987057749)) (node (node (lf 828750302635262088) (lf 1711436585126035516) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 106114751783085) (lf 3416479) (lf 106114751783085) (lf 106114751783085)) (node (lf 1646665) (lf 128658162139236) (lf 1646665) (lf 1646665)) (lf 141302345375905)) (node (node (lf 14966579351) (lf 3514795) (lf 14966579351) (lf 14966579351)) (node (lf 106115288719513) (lf 13422362631) (lf 106115288719513) (lf 106115288719513)) (lf 15906480325) (lf 62129454227497))) (node (node (node (lf 1122439) (lf 132507057873101) (lf 1122439) (lf 1122439)) (node (lf 31339370061863) (lf 3391803) (lf 31339370061863) (lf 31339370061863)) (node (lf 9298010295745849426076) (lf 109962437656616) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 6510272585)) (node (node (lf 29138736029715) (lf 132507192107241) (lf 29138736029715) (lf 29138736029715)) (node (lf 7315365933) (lf 3162467) (lf 7315365933) (lf 7315365933)) (node (lf 4765294659) (lf 138551351017536) (lf 4765294659) (lf 4765294659)) (lf 1135030266232406172)) (node (node (lf 102815008776339) (lf 210015244632126) (lf 102815008776339) (lf 102815008776339)) (node (lf 3557187603) (lf 10200743941) (lf 3557187603) (lf 3557187603)) (node (lf 936859236700815496) (lf 139654083887216) (lf 936859236700815496) (lf 936859236700815496)) (lf 106993846205060452603936802)) (node (node (lf 8264866511433774596240) (lf 3293455) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 9150449853405433594024) (lf 16107044871) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 14966989007) (lf 136904835915977))) (node (node (node (lf 630813) (lf 8855504637150434525356) (lf 630813) (lf 630813)) (node (lf 128104984289447) (lf 3391811) (lf 128104984289447) (lf 128104984289447)) (node (lf 106115691372703) (lf 12080283700) (lf 106115691372703) (lf 106115691372703)) (lf 12691792315561036808216)) (node (node (lf 47830836371475) (lf 9445818464107210014896) (lf 47830836371475) (lf 47830836371475)) (node (lf 4228259887) (lf 3391851) (lf 4228259887) (lf 4228259887)) (node (lf 55531042086981) (lf 15301640276) (lf 55531042086981) (lf 55531042086981)) (lf 123710025195727)) (node (node (lf 6241624093) (lf 141304359002361) (lf 6241624093) (lf 6241624093)) (node (lf 103916265447589) (lf 14362001413) (lf 103916265447589) (lf 103916265447589)) (lf 120410416455883) (lf 129757943210180)) (node (node (lf 29139809902627) (lf 3293467) (lf 29139809902627) (lf 29139809902627)) (node (lf 11584834533905444192282) (lf 12483436602) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 114912858317001) (lf 9150634525732254580904)))) (node (node (node (node (lf 548871) (lf 130857723322570) (lf 548871) (lf 548871)) (node (lf 8412490009117514285188) (lf 3424553) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35738221977629) (lf 16107315312) (lf 35738221977629) (lf 35738221977629)) (lf 6107586579)) (node (node (lf 1695879) (lf 132507192090855) (lf 1695879) (lf 1695879)) (node (lf 10994520702001000833058) (lf 3178833) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 11806208975238779568176) (lf 15704965226) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 122060556427418)) (node (node (lf 84626873552489231146975240) (lf 2039929) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1450033) (lf 3252619) (lf 1450033) (lf 1450033)) (node (lf 98531217821735768226848774) (lf 131956025983066) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 53332689952801)) (node (node (lf 4228112407) (lf 9482770504547611443392) (lf 4228112407) (lf 4228112407)) (node (lf 66524279119913) (lf 1187975) (lf 66524279119913) (lf 66524279119913)) (lf 7315529805) (lf 62129454243941))) (node (node (node (lf 172037) (lf 62129722662989) (lf 172037) (lf 172037)) (node (lf 127005338427555) (lf 3162419) (lf 127005338427555) (lf 127005338427555)) (node (lf 139100906021021) (lf 123155503644696) (lf 139100906021021) (lf 139100906021021)) (lf 5839052823)) (node (node (lf 3422724115) (lf 1974385) (lf 3422724115) (lf 3422724115)) (node (lf 1053944578930204834) (lf 3277145) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 106115557105825) (lf 138550948364346) (lf 106115557105825) (lf 106115557105825)) (lf 105180088500219139439820828)) (node (node (lf 32437673615379) (lf 141304224653501) (lf 32437673615379) (lf 32437673615379)) (node (lf 132504104607919) (lf 3539325) (lf 132504104607919) (lf 132504104607919)) (node (lf 44535120453641) (lf 139653278580836) (lf 44535120453641) (lf 44535120453641)) (lf 9445746397716005126304)) (node (node (lf 35736342749209) (lf 3211529) (lf 35736342749209) (lf 35736342749209)) (node (lf 136901614297241) (lf 14362001415) (lf 136901614297241) (lf 136901614297241)) (lf 5436465227) (lf 66528037642313))) (node (node (node (lf 1122313) (lf 130307900350637) (lf 1122313) (lf 1122313)) (node (lf 31339370061861) (lf 3277117) (lf 31339370061861) (lf 31339370061861)) (node (lf 69823350956091) (lf 123156577386536) (lf 69823350956091) (lf 69823350956091)) (lf 5839069209)) (node (node (lf 46732801187861) (lf 141303419363561) (lf 46732801187861) (lf 46732801187861)) (node (lf 12684992683) (lf 3424613) (lf 12684992683) (lf 12684992683)) (node (lf 5570617411) (lf 119860189937736) (lf 5570617411) (lf 5570617411)) (lf 69825498701911)) (node (node (lf 837756402579759250) (lf 1720444884026638398) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1482805) (lf 12080021509) (lf 1482805) (lf 1482805)) (lf 1044949476249731208) (lf 59930430971941)) (node (node (lf 2885984291) (lf 3195157) (lf 2885984291) (lf 2885984291)) (node (lf 1531963) (lf 16912449543) (lf 1531963) (lf 1531963)) (lf 16040714443) (lf 132506789388489))) (node (node (node (lf 1679505) (lf 1957999) (lf 1679505) (lf 1679505)) (node (lf 128104984289445) (lf 3195205) (lf 128104984289445) (lf 128104984289445)) (node (lf 105015911309471) (lf 125356405981236) (lf 105015911309471) (lf 105015911309471)) (lf 52233044189211)) (node (node (lf 100615582834835) (lf 9445818463007429755056) (lf 100615582834835) (lf 100615582834835)) (node (lf 7449468971) (lf 3195245) (lf 7449468971) (lf 7449468971)) (node (lf 125907571876035) (lf 16643981396) (lf 125907571876035) (lf 125907571876035)) (lf 140202833862871)) (node (node (lf 12684861595) (lf 141304358969569) (lf 12684861595) (lf 12684861595)) (node (lf 101167217803412) (lf 15301640197) (lf 101167217803412) (lf 101167217803412)) (lf 129207314784459) (lf 129757741613220)) (node (node (lf 55528357437477) (lf 3211553) (lf 55528357437477) (lf 55528357437477)) (node (lf 104466222637226) (lf 13422960712) (lf 104466222637226) (lf 104466222637226)) (lf 123709085556937) (lf 61030211084387)))) (node (node (node (node (lf 9518817198302440767492) (lf 130857655943338) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1368103) (lf 3195179) (lf 1368103) (lf 1368103)) (node (lf 68723570810925) (lf 16912621692) (lf 68723570810925) (lf 68723570810925)) (lf 51132995625029)) (node (node (lf 927837191354318982) (lf 132507192058063) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102816082665643) (lf 3375445) (lf 102816082665643) (lf 102816082665643)) (node (lf 11806208974138999439392) (lf 17047142526) (lf 11806208974138999439392) (lf 11806208974138999439392)) (lf 1810525)) (node (node (lf 101715631349911) (lf 16712016057) (lf 101715631349911) (lf 101715631349911)) (node (lf 35737416605737) (lf 3449251) (lf 35737416605737) (lf 35737416605737)) (node (lf 118211393167559) (lf 125359358771296) (lf 118211393167559) (lf 118211393167559)) (lf 141302345490653)) (node (node (lf 10805829787) (lf 3219847) (lf 10805829787) (lf 10805829787)) (node (lf 66524816023577) (lf 11275395112) (lf 66524816023577) (lf 66524816023577)) (lf 14027432139) (lf 66528037642343))) (node (node (node (lf 1220741) (lf 68726792429645) (lf 1220741) (lf 1220741)) (node (lf 8486285992611741450374) (lf 3391797) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 139101174472877) (lf 131951596797976) (lf 139101174472877) (lf 139101174472877)) (lf 122609976533143)) (node (node (lf 3422773267) (lf 62129722695761) (lf 3422773267) (lf 3422773267)) (node (lf 3020251173) (lf 3490139) (lf 3020251173) (lf 3020251173)) (node (lf 141300197630113) (lf 117660629778496) (lf 141300197630113) (lf 141300197630113)) (lf 139103053766861)) (node (node (lf 10404224882845128286226) (lf 140754468831420) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 132504104607913) (lf 3441023) (lf 132504104607913) (lf 132504104607913)) (node (lf 128106595147973) (lf 138553901154406) (lf 128106595147973) (lf 128106595147973)) (lf 7181475939)) (node (node (lf 106113677910169) (lf 3244301) (lf 106113677910169) (lf 106113677910169)) (node (lf 101716973658265) (lf 15033171975) (lf 101716973658265) (lf 101716973658265)) (lf 5302214727) (lf 108807751488355205353373736))) (node (node (node (lf 6198790635083801870468) (lf 132507057823949) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 89464347826477860678582308) (lf 3277119) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 69823216705567) (lf 131952670539816) (lf 69823216705567) (lf 69823216705567)) (lf 6510256153)) (node (node (lf 99516071190675) (lf 132507057856689) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906250925) (lf 3359079) (lf 15906250925) (lf 15906250925)) (node (lf 13356277955) (lf 128656283091016) (lf 13356277955) (lf 13356277955)) (lf 69825364451415)) (node (node (lf 1946378261) (lf 141304358887647) (lf 1946378261) (lf 1946378261)) (node (lf 33538661834789) (lf 12482723845) (lf 33538661834789) (lf 33538661834789)) (lf 50033081278531) (lf 13134568226422340206628)) (node (node (lf 3422904355) (lf 3211543) (lf 3422904355) (lf 3422904355)) (node (lf 33539064487979) (lf 10200743953) (lf 33539064487979) (lf 33539064487979)) (lf 8781650092566125297862) (lf 128108474212521))) (node (node (node (lf 918828892453732484) (lf 62129856897103) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128105521225897) (lf 3227975) (lf 128105521225897) (lf 128105521225897)) (node (lf 140200551833775) (lf 136351522422836) (lf 140200551833775) (lf 140200551833775)) (lf 50033349713947)) (node (node (lf 118209782161559) (lf 203416228479026) (lf 118209782161559) (lf 118209782161559)) (node (lf 91277957943850287122169894) (lf 3309935) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8412634141899923931268) (lf 123159664394326) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 122610245099727)) (node (node (lf 14832378013) (lf 141304224751841) (lf 14832378013) (lf 14832378013)) (node (lf 12416639143) (lf 15704342533) (lf 12416639143) (lf 12416639143)) (lf 129207314768067) (lf 13208364209916567371814)) (node (node (lf 88255274378863047984037892) (lf 3522851) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 104466155389082) (lf 14362484822) (lf 104466155389082) (lf 104466155389082)) (lf 8265082710607389065360) (lf 59930565173291)))) (node (node (node (node (lf 1204359) (lf 62129722712141) (lf 1204359) (lf 1204359)) (node (lf 10846892702916925472774) (lf 3326251) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 106115557187765) (lf 98966247473176) (lf 106115557187765) (lf 106115557187765)) (lf 6241820693)) (node (node (lf 663569) (lf 131407411994831) (lf 663569) (lf 663569)) (node (lf 129205167038635) (lf 3490133) (lf 129205167038635) (lf 129205167038635)) (node (lf 106115691389105) (lf 117660227125306) (lf 106115691389105) (lf 106115691389105)) (lf 68725718605909)) (node (node (lf 720660063086346376) (lf 68726792364093) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 91880723694654925561987088) (lf 3187075) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 7896134315035445444742) (lf 136354475212896) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 141302345490593)) (node (node (lf 10671579287) (lf 3326211) (lf 10671579287) (lf 10671579287)) (node (lf 101717107974313) (lf 12482723847) (lf 101717107974313) (lf 101717107974313)) (lf 14027432133) (lf 66527500754985))) (node (node (node (lf 73735) (lf 110016824868412175078228012) (lf 73735) (lf 73735)) (node (lf 1384489) (lf 3211577) (lf 1384489) (lf 1384489)) (node (lf 7084401006900703232156) (lf 98967321215016) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 6510272597)) (node (node (lf 10403094675) (lf 13577312605488510992432) (lf 10403094675) (lf 10403094675)) (node (lf 4094042157) (lf 3318163) (lf 4094042157) (lf 4094042157)) (node (lf 9445602264933595480224) (lf 126456722931776) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 1135030266232520908)) (node (node (lf 120407194837147) (lf 1153060608667254972) (lf 120407194837147) (lf 120407194837147)) (node (lf 8855301943827497287824) (lf 57349) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 128107132035269) (lf 138554169589866) (lf 128107132035269) (lf 128107132035269)) (lf 6913024067)) (node (node (lf 123705863938201) (lf 3162383) (lf 123705863938201) (lf 123705863938201)) (node (lf 136902151184553) (lf 15435874311) (lf 136902151184553) (lf 136902151184553)) (lf 7449731143) (lf 128108608659625))) (node (node (node (lf 368657) (lf 139104127590605) (lf 368657) (lf 368657)) (node (lf 89464347826477860678565896) (lf 3408193) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 106115691405487) (lf 12215287860) (lf 106115691405487) (lf 106115691405487)) (lf 8120967241)) (node (node (lf 810733704834072708) (lf 141303419314385) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8707709976289488486564) (lf 3506535) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1613893) (lf 139651399532616) (lf 1613893) (lf 1613893)) (lf 69825364418639)) (node (node (lf 4093911069) (lf 17114718399) (lf 4093911069) (lf 4093911069)) (node (lf 11363464596172608782356) (lf 13422362629) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 12175256455500821782594) (lf 130307766132933)) (node (node (lf 11476967587) (lf 3162395) (lf 11476967587) (lf 11476967587)) (node (lf 11584834534455804051498) (lf 12080783412) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 62128917192781) (lf 136904835670185))) (node (node (node (lf 385055) (lf 69826438324327) (lf 385055) (lf 385055)) (node (lf 8560081976655523119240) (lf 3162443) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 9371810785588751548574) (lf 12886392896) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 12765561280206010400794)) (node (node (lf 7895918115861830975622) (lf 2039991) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16040468655) (lf 3441009) (lf 16040468655) (lf 16040468655)) (node (lf 1630279) (lf 131955757547606) (lf 1630279) (lf 1630279)) (lf 140202699612319)) (node (node (lf 8117414157133615939732) (lf 141304224555201) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12819292311) (lf 16643981317) (lf 12819292311) (lf 12819292311)) (lf 1053962173398212802) (lf 16040927463)) (node (node (lf 99517413499043) (lf 3309861) (lf 99517413499043) (lf 99517413499043)) (node (lf 35738222026781) (lf 15033573472) (lf 35738222026781) (lf 35738222026781)) (lf 5839167571) (lf 13355938164705535475786))))) (node (node (node (node (node (lf 548869) (lf 131407546245291) (lf 548869) (lf 548869)) (node (lf 125906229469349) (lf 3309863) (lf 125906229469349) (lf 125906229469349)) (node (lf 68723570860077) (lf 15704342545) (lf 68723570860077) (lf 68723570860077)) (lf 5839151171)) (node (node (lf 1695889) (lf 69826438291535) (lf 1695889) (lf 1695889)) (node (lf 58827831877675) (lf 3359055) (lf 58827831877675) (lf 58827831877675)) (node (lf 35738356260913) (lf 15033876576) (lf 35738356260913) (lf 35738356260913)) (lf 122610245001371)) (node (node (lf 2214797333) (lf 1892535) (lf 2214797333) (lf 2214797333)) (node (lf 16040452263) (lf 3424627) (lf 16040452263) (lf 16040452263)) (node (lf 56630687948871) (lf 125358956118106) (lf 56630687948871) (lf 56630687948871)) (lf 1843297)) (node (node (lf 2080595991) (lf 9482770506747171700960) (lf 2080595991) (lf 2080595991)) (node (lf 35737953542169) (lf 17046741118) (lf 35737953542169) (lf 35737953542169)) (lf 7315497035) (lf 15503777959))) (node (node (node (lf 1597603) (lf 68726792478797) (lf 1597603) (lf 1597603)) (node (lf 100617059377319) (lf 3244337) (lf 100617059377319) (lf 100617059377319)) (node (lf 103916399665309) (lf 10201235480) (lf 103916399665309) (lf 103916399665309)) (lf 6376054867)) (node (node (lf 1204243) (lf 9372026984762366017710) (lf 1204243) (lf 1204243)) (node (lf 837765199746654370) (lf 3490135) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 106115557171377) (lf 128655343566906) (lf 106115557171377) (lf 106115557171377)) (lf 68725987057693)) (node (node (lf 1269787) (lf 1711436585126035516) (lf 1269787) (lf 1269787)) (node (lf 132503030849709) (lf 3441021) (lf 132503030849709) (lf 132503030849709)) (node (lf 44535120453701) (lf 131956697071716) (lf 44535120453701) (lf 44535120453701)) (lf 1153045214564942032)) (node (node (lf 14966841503) (lf 3547567) (lf 14966841503) (lf 14966841503)) (node (lf 136902151184567) (lf 13422878792) (lf 136902151184567) (lf 136902151184567)) (lf 15906611405) (lf 66527500738633))) (node (node (node (lf 1237127) (lf 132507057873069) (lf 1237127) (lf 1237127)) (node (lf 26940786663433) (lf 3440955) (lf 26940786663433) (lf 26940786663433)) (node (lf 9298023808193998979228) (lf 11274977320) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 8120967255)) (node (node (lf 46732801122323) (lf 141303419363565) (lf 46732801122323) (lf 46732801122323)) (node (lf 90673421238059478307651620) (lf 3195235) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5033730115) (lf 139650862661696) (lf 5033730115) (lf 5033730115)) (lf 1826911)) (node (node (lf 120407194820755) (lf 210015244501054) (lf 120407194820755) (lf 120407194820755)) (node (lf 3959840803) (lf 10201636888) (lf 3959840803) (lf 3959840803)) (node (lf 8560226109437932765320) (lf 138555109113976) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1876069)) (node (node (lf 8265006124671624773776) (lf 3326223) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 9150449853405433594008) (lf 16107233392) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 16040730831) (lf 136904835915945))) (node (node (node (lf 630829) (lf 9298240007368015970476) (lf 630829) (lf 630829)) (node (lf 128105521160359) (lf 3424579) (lf 128105521160359) (lf 128105521160359)) (node (lf 140200686117039) (lf 117659824472116) (lf 140200686117039) (lf 140200686117039)) (lf 12691900407449786056728)) (node (node (lf 10256524826167014998022) (lf 8892402629997261095088) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 7449485359) (lf 3441003) (lf 7449485359) (lf 7449485359)) (node (lf 97926090784102505085681668) (lf 15435874388) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 140202833862875)) (node (node (lf 85837127663781805736280084) (lf 141304359002353) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 103915996881045) (lf 14362386518) (lf 103915996881045) (lf 103915996881045)) (lf 129206509478091) (lf 129757943210148)) (node (node (lf 55528088969251) (lf 3490077) (lf 55528088969251) (lf 55528088969251)) (node (lf 105016045559963) (lf 12885426193) (lf 105016045559963) (lf 105016045559963)) (lf 123709085573321) (lf 9150666052579047833768)))) (node (node (node (node (lf 286739) (lf 130857723322538) (lf 286739) (lf 286739)) (node (lf 8412526037914533249156) (lf 3457321) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 68723839311925) (lf 16643981329) (lf 68723839311925) (lf 68723839311925)) (lf 6241820755)) (node (node (lf 1433759) (lf 140203907735787) (lf 1433759) (lf 1433759)) (node (lf 10994736874783114616866) (lf 3211601) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 11806208975238779568160) (lf 16107618416) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 999920078253801626)) (node (node (lf 88520954929301) (lf 206716307046456) (lf 88520954929301) (lf 88520954929301)) (node (lf 35737416622121) (lf 3375481) (lf 35737416622121) (lf 35737416622121)) (node (lf 113812943986883) (lf 136354072559706) (lf 113812943986883) (lf 113812943986883)) (lf 6510321745)) (node (node (lf 6375596055) (lf 3162371) (lf 6375596055) (lf 6375596055)) (node (lf 66524279119897) (lf 10200743943) (lf 66524279119897) (lf 66524279119897)) (lf 6241755205) (lf 66527500755045))) (node (node (node (lf 303109) (lf 62129722662957) (lf 303109) (lf 303109)) (node (lf 127005875298467) (lf 3195187) (lf 127005875298467) (lf 127005875298467)) (node (lf 106115557138605) (lf 125354526933016) (lf 106115557138605) (lf 106115557138605)) (lf 52232641470535)) (node (node (lf 5570207763) (lf 62129856946281) (lf 5570207763) (lf 5570207763)) (node (lf 1053944579064422562) (lf 3359067) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 141300197728433) (lf 139650460008506) (lf 141300197728433) (lf 141300197728433)) (lf 123709890977997)) (node (node (lf 50029859659795) (lf 141304224522429) (lf 50029859659795) (lf 50029859659795)) (node (lf 106114751766697) (lf 3359103) (lf 106114751766697) (lf 106114751766697)) (node (lf 5436416009) (lf 128658296356966) (lf 5436416009) (lf 5436416009)) (lf 1153045214564843680)) (node (node (lf 53330676293663) (lf 3227913) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115288703145) (lf 14362402902) (lf 106115288703145) (lf 106115288703145)) (lf 5436465223) (lf 66528037642281))) (node (node (node (lf 40134926082057) (lf 139104127639757) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727649128485) (lf 3309885) (lf 57727649128485) (lf 57727649128485)) (node (lf 69823350956079) (lf 125355600674856) (lf 69823350956079) (lf 69823350956079)) (lf 8120885273)) (node (node (lf 83417800140907063963435012) (lf 132507192074449) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 15906218155) (lf 3457381) (lf 15906218155) (lf 15906218155)) (node (lf 6644359235) (lf 123158724870216) (lf 6644359235) (lf 6644359235)) (lf 69825498701903)) (node (node (lf 981871590655615122) (lf 17249067247) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 33538930286643) (lf 12080685108) (lf 33538930286643) (lf 33538930286643)) (lf 1663051) (lf 57731139018789)) (node (node (lf 6644080675) (lf 3227925) (lf 6644080675) (lf 6644080675)) (node (lf 34638710399027) (lf 16912539772) (lf 34638710399027) (lf 34638710399027)) (lf 14966972615) (lf 132506789388457))) (node (node (node (lf 1417373) (lf 62129856929895) (lf 1417373) (lf 1417373)) (node (lf 128105521160357) (lf 3342661) (lf 128105521160357) (lf 128105521160357)) (node (lf 140200551866551) (lf 126455917625396) (lf 140200551866551) (lf 140200551866551)) (lf 51133398278171)) (node (node (lf 118207768879251) (lf 811091) (lf 118207768879251) (lf 118207768879251)) (node (lf 4228243495) (lf 3309933) (lf 4228243495) (lf 4228243495)) (node (lf 125907840311491) (lf 16912449620) (lf 125907840311491) (lf 125907840311491)) (lf 123710025162911)) (node (node (lf 14832345243) (lf 141304358904033) (lf 14832345243) (lf 14832345243)) (node (lf 103366241058964) (lf 15301910628) (lf 103366241058964) (lf 103366241058964)) (lf 120410416439491) (lf 1892455)) (node (node (lf 55528894308389) (lf 3277089) (lf 55528894308389) (lf 55528894308389)) (node (lf 104466222637210) (lf 688145) (lf 104466222637210) (lf 104466222637210)) (lf 132505178579145) (lf 61030211084363)))) (node (node (node (node (lf 1204357) (lf 1941613) (lf 1204357) (lf 1204357)) (node (lf 56627600613411) (lf 3244331) (lf 56627600613411) (lf 56627600613411)) (node (lf 68723570810909) (lf 17046683665) (lf 68723570810909) (lf 68723570810909)) (lf 51132995624981)) (node (node (lf 139273) (lf 132507192058031) (lf 139273) (lf 139273)) (node (lf 129204361732267) (lf 3391829) (lf 129204361732267) (lf 129204361732267)) (node (lf 106115691421881) (lf 105565599039546) (lf 106115691421881) (lf 106115691421881)) (lf 53332555817045)) (node (node (lf 101715631349909) (lf 141303956185273) (lf 101715631349909) (lf 101715631349909)) (node (lf 62125695672361) (lf 3473785) (lf 62125695672361) (lf 62125695672361)) (node (lf 127007486189767) (lf 126458870415456) (lf 127007486189767) (lf 127007486189767)) (lf 123710025212065)) (node (node (lf 10805829783) (lf 3227907) (lf 10805829783) (lf 10805829783)) (node (lf 66524279021593) (lf 12080701492) (lf 66524279021593) (lf 66524279021593)) (lf 13758980293) (lf 62129454243913))) (node (node (node (lf 1351813) (lf 68726792429613) (lf 1351813) (lf 1351813)) (node (lf 8486322021408760414342) (lf 3424565) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 139101174472861) (lf 136349643374616) (lf 139101174472861) (lf 139101174472861)) (lf 14967038103)) (node (node (lf 5570256915) (lf 62129722695729) (lf 5570256915) (lf 5570256915)) (node (lf 4094009387) (lf 3539291) (lf 4094009387) (lf 4094009387)) (node (lf 7121298999747529801888) (lf 119859653066816) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 139103053766813)) (node (node (lf 10404368998033204142098) (lf 140754468700348) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 7084346957107568115856) (lf 3473791) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 110514274869385) (lf 139653412798566) (lf 110514274869385) (lf 110514274869385)) (lf 6778806339)) (node (node (lf 123705863954585) (lf 3260685) (lf 123705863954585) (lf 123705863954585)) (node (lf 136901614280873) (lf 15033491552) (lf 136901614280873) (lf 136901614280873)) (lf 6375989323) (lf 132506789404901))) (node (node (node (lf 7379382255801213173892) (lf 132507057823917) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 89464347790445215167578120) (lf 3309887) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 11732417495893935505438) (lf 136350717116456) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 8120868937)) (node (node (lf 99516339626131) (lf 141303419347153) (lf 99516339626131) (lf 99516339626131)) (node (lf 12684992677) (lf 3408231) (lf 12684992677) (lf 12684992677)) (node (lf 13624713411) (lf 131954818023496) (lf 13624713411) (lf 13624713411)) (lf 52232909938719)) (node (node (lf 4093878299) (lf 141304358887615) (lf 4093878299) (lf 4093878299)) (node (lf 33538661834773) (lf 12483338298) (lf 33538661834773) (lf 33538661834773)) (lf 58829174300739) (lf 13134550210374361710628)) (node (node (lf 6644129827) (lf 3227927) (lf 6644129827) (lf 6644129827)) (node (lf 33539064487963) (lf 10201735192) (lf 33539064487963) (lf 33539064487963)) (lf 1712209) (lf 136905372803273))) (node (node (node (lf 253969) (lf 62129856897071) (lf 253969) (lf 253969)) (node (lf 128104984289417) (lf 3342663) (lf 128104984289417) (lf 128104984289417)) (node (lf 140200551833759) (lf 138550545711156) (lf 140200551833759) (lf 140200551833759)) (lf 12765570287955625001034)) (node (node (lf 100615985488019) (lf 2089209) (lf 100615985488019) (lf 100615985488019)) (node (lf 11879702699) (lf 3342703) (lf 11879702699) (lf 11879702699)) (node (lf 1026930679425286276) (lf 125358687682646) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 140202699612375)) (node (node (lf 12684861589) (lf 141304224751809) (lf 12684861589) (lf 12684861589)) (node (lf 12416639127) (lf 15704563818) (lf 12416639127) (lf 12416639127)) (lf 981897982156300482) (lf 13208337187768711561254)) (node (node (lf 95119098552483) (lf 3178789) (lf 95119098552483) (lf 95119098552483)) (node (lf 1548349) (lf 14630469649) (lf 1548349) (lf 1548349)) (lf 8855378520966094717072) (lf 59930564976683)))) (node (node (node (node (lf 1335431) (lf 62129722712109) (lf 1335431) (lf 1335431)) (node (lf 10847144907794593103878) (lf 3522861) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 106115557187757) (lf 12215058456) (lf 106115557187757) (lf 106115557187757)) (lf 5704818709)) (node (node (lf 1187977) (lf 131407411994799) (lf 1187977) (lf 1187977)) (node (lf 102816082649251) (lf 3359063) (lf 102816082649251) (lf 102816082649251)) (node (lf 106115691389089) (lf 119859250413626) (lf 106115691389089) (lf 106115691389089)) (lf 51133398294557)) (node (node (lf 828750302635278484) (lf 208915598770268) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 91882494582086001678942224) (lf 3219847) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8486430125394151096454) (lf 138553498501216) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 141302345474257)) (node (node (lf 12819095707) (lf 3350935) (lf 12819095707) (lf 12819095707)) (node (lf 101717107974297) (lf 12483354682) (lf 101717107974297) (lf 101717107974297)) (lf 14832771277) (lf 57731273269289))) (node (node (node (lf 188423) (lf 110016824881924623227781164) (lf 188423) (lf 188423)) (node (lf 26940786663461) (lf 3227961) (lf 26940786663461) (lf 26940786663461)) (node (lf 9298023808194401697964) (lf 12215189544) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 5839167561)) (node (node (lf 10403111059) (lf 13577312605488510795824) (lf 10403111059) (lf 10403111059)) (node (lf 7315267629) (lf 3342687) (lf 7315267629) (lf 7315267629)) (node (lf 9445602264933327044768) (lf 128655746220096) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 1008927827197264028)) (node (node (lf 102814874558611) (lf 2089087) (lf 102814874558611) (lf 102814874558611)) (node (lf 8855301943827363070096) (lf 1089543) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 114912455598217) (lf 139653681234026) (lf 114912455598217) (lf 114912455598217)) (lf 6913024035)) (node (node (lf 123708011454621) (lf 3211535) (lf 123708011454621) (lf 123708011454621)) (node (lf 136902151184537) (lf 15436144742) (lf 136902151184537) (lf 136902151184537)) (lf 7449862223) (lf 136905372803303))) (node (node (node (lf 630801) (lf 139104127590573) (lf 630801) (lf 630801)) (node (lf 97318121824421) (lf 3440961) (lf 97318121824421) (lf 97318121824421)) (node (lf 106115691405471) (lf 102266661453876) (lf 106115691405471) (lf 106115691405471)) (lf 6510157849)) (node (node (lf 810733705035423876) (lf 141303419314353) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 1433647) (lf 3539303) (lf 1433647) (lf 1433647)) (node (lf 55531042021443) (lf 14362001492) (lf 55531042021443) (lf 55531042021443)) (lf 69825364418591)) (node (node (lf 6241394717) (lf 17114587327) (lf 6241394717) (lf 6241394717)) (node (lf 11363446580124630417428) (lf 13422862408) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 12175328513094859710530) (lf 130307766132901)) (node (node (lf 11476983971) (lf 3195163) (lf 11476983971) (lf 11476983971)) (node (lf 11584834534455804051482) (lf 1490961) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 62128917192777) (lf 9150666052579048063176))) (node (node (node (lf 647199) (lf 61030076833871) (lf 647199) (lf 647199)) (node (lf 8560118005452542083208) (lf 3195211) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 9371810785588751483038) (lf 13423263816) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 12765570287405265141786)) (node (node (lf 7896026202252887867526) (lf 2089191) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11745452199) (lf 3457393) (lf 11745452199) (lf 11745452199)) (node (lf 56629748359235) (lf 136353804124246) (lf 56629748359235) (lf 56629748359235)) (lf 140202699579599)) (node (node (lf 1302559) (lf 141303956250849) (lf 1302559) (lf 1302559)) (node (lf 12282290327) (lf 16644087928) (lf 12282290327) (lf 12282290327)) (lf 1679437) (lf 131407277777063)) (node (node (lf 125905692565667) (lf 3326245) (lf 125905692565667) (lf 125905692565667)) (node (lf 68723839311931) (lf 15301640209) (lf 68723839311931) (lf 68723839311931)) (lf 6107603027) (lf 13355938164705535475754))))) (node (node (node (node (node (lf 155655) (lf 130307900137643) (lf 155655) (lf 155655)) (node (lf 125906229502117) (lf 3326247) (lf 125906229502117) (lf 125906229502117)) (node (lf 68723570860061) (lf 15704662122) (lf 68723570860061) (lf 68723570860061)) (lf 5839151123)) (node (node (lf 1302663) (lf 69826438291503) (lf 1302663) (lf 1302663)) (node (lf 58827831894059) (lf 3457359) (lf 58827831894059) (lf 58827831894059)) (node (lf 35738356228145) (lf 15302312036) (lf 35738356228145) (lf 35738356228145)) (lf 122060556427466)) (node (node (lf 1677893641) (lf 1761463) (lf 1677893641) (lf 1677893641)) (node (lf 16040583343) (lf 3473779) (lf 16040583343) (lf 16040583343)) (node (lf 98530627489893313900199942) (lf 126458467762266) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 6510338141)) (node (node (lf 4228112411) (lf 9482770506747171700928) (lf 4228112411) (lf 4228112411)) (node (lf 66524816023605) (lf 139271) (lf 66524816023605) (lf 66524816023605)) (lf 5436448837) (lf 1071984270166769830))) (node (node (node (lf 873787397950718084) (lf 68726792478765) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005338443943) (lf 3309873) (lf 127005338443943) (lf 127005338443943)) (node (lf 139100906021045) (lf 117657945423896) (lf 139100906021045) (lf 139100906021045)) (lf 5839151175)) (node (node (lf 1543675923) (lf 9372026984762097385646) (lf 1543675923) (lf 1543675923)) (node (lf 1053937981860438178) (lf 3178841) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 106115557171361) (lf 131953878499386) (lf 106115557171361) (lf 106115557171361)) (lf 68725718556749)) (node (node (lf 32437673631771) (lf 1711436585126035516) (lf 32437673631771) (lf 32437673631771)) (node (lf 106114751783081) (lf 3473789) (lf 106114751783081) (lf 106114751783081)) (node (lf 4899528773) (lf 136354743648356) (lf 4899528773) (lf 4899528773)) (lf 1013431976714698912)) (node (node (lf 8191210140627843104918) (lf 3383707) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 101717107875993) (lf 688135) (lf 101717107875993) (lf 101717107875993)) (lf 8707854109071898132676) (lf 66527500738601))) (node (node (node (lf 1368199) (lf 139104127639781) (lf 1368199) (lf 1368199)) (node (lf 57727649128487) (lf 3506491) (lf 57727649128487) (lf 57727649128487)) (node (lf 1564735) (lf 117659019165736) (lf 1564735) (lf 1564735)) (lf 6510272537)) (node (node (lf 29139004497941) (lf 132507192107217) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686315) (lf 3375461) (lf 11879686315) (lf 11879686315)) (node (lf 6644342851) (lf 13422461000) (lf 6644342851) (lf 6644342851)) (lf 53332690034775)) (node (node (lf 120409073901723) (lf 1720444884026638398) (lf 120409073901723) (lf 120409073901723)) (node (lf 3959840787) (lf 11274616837) (lf 3959840787) (lf 3959840787)) (node (lf 1044945627757707400) (lf 139654620758136) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 59930162520101)) (node (node (lf 1335331) (lf 3490067) (lf 1335331) (lf 1335331)) (node (lf 9150418326558640242840) (lf 16643981319) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 13893198023) (lf 128108608430249))) (node (node (node (lf 9887797121271134814212) (lf 9298226494919463764140) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104447402121) (lf 3457347) (lf 128104447402121) (lf 128104447402121)) (node (lf 140200686117023) (lf 119858847760436) (lf 140200686117023) (lf 140200686117023)) (lf 1794139)) (node (node (lf 84023517438318590189256710) (lf 9445818464107209818288) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3154468903) (lf 3457387) (lf 3154468903) (lf 3154468903)) (node (lf 97926681079912863791333380) (lf 15704342612) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 123710025195679)) (node (node (lf 10805813403) (lf 141304359002337) (lf 10805813403) (lf 10805813403)) (node (lf 103366442524836) (lf 14630821978) (lf 103366442524836) (lf 103366442524836)) (lf 120410282221763) (lf 1062977070777794724)) (node (node (lf 55528894275619) (lf 3522847) (lf 55528894275619) (lf 55528894275619)) (node (lf 103916399583387) (lf 12886089792) (lf 103916399583387) (lf 103916399583387)) (lf 132505178595529) (lf 9150666052578913616040)))) (node (node (node (node (lf 548883) (lf 1071986469458493610) (lf 548883) (lf 548883)) (node (lf 8412526040113556504708) (lf 3522857) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 68723839311917) (lf 16644186232) (lf 68723839311917) (lf 68723839311917)) (lf 5704933445)) (node (node (lf 1695903) (lf 132507192090831) (lf 1695903) (lf 1695903)) (node (lf 10994736881380184383522) (lf 3244369) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 11806208975238779502624) (lf 16644489336) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 120960977551514)) (node (node (lf 101715094462613) (lf 17249018089) (lf 101715094462613) (lf 101715094462613)) (node (lf 62125695688745) (lf 3408249) (lf 62125695688745) (lf 62125695688745)) (node (lf 118210990497987) (lf 138553095848026) (lf 118210990497987) (lf 118210990497987)) (lf 12986944728738600452128)) (node (node (lf 6375858207) (lf 3187075) (lf 6375858207) (lf 6375858207)) (node (lf 35737953443865) (lf 10201653272) (lf 35737953443865) (lf 35737953443865)) (lf 7315497029) (lf 57731273498697))) (node (node (node (lf 565253) (lf 68727060930637) (lf 565253) (lf 565253)) (node (lf 127005875364007) (lf 3227955) (lf 127005875364007) (lf 127005875364007)) (node (lf 106115557138589) (lf 126454038577176) (lf 106115557138589) (lf 106115557138589)) (lf 12617996332616565440534)) (node (node (lf 1812127763) (lf 62129856946257) (lf 1812127763) (lf 1812127763)) (node (lf 1417261) (lf 3391835) (lf 1417261) (lf 1417261)) (node (lf 141300197728417) (lf 109964048269376) (lf 141300197728417) (lf 141300197728417)) (lf 139103322218715)) (node (node (lf 50031738740763) (lf 139104127525053) (lf 50031738740763) (lf 50031738740763)) (node (lf 132503030833321) (lf 3383707) (lf 132503030833321) (lf 132503030833321)) (node (lf 99135754491495030974873608) (lf 131956831289446) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (lf 1153045214430625952)) (node (node (lf 87046200935750735069642768) (lf 3178765) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 106115288703129) (lf 14630469639) (lf 106115288703129) (lf 106115288703129)) (lf 6376005711) (lf 62129453998121))) (node (node (node (lf 79791760533807327459983364) (lf 139104127639725) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57728185999397) (lf 3162431) (lf 57728185999397) (lf 57728185999397)) (node (lf 69823350956063) (lf 126455112319016) (lf 69823350956063) (lf 69823350956063)) (lf 6510256201)) (node (node (lf 83418980732527781374738436) (lf 132507192074417) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879686309) (lf 3506533) (lf 11879686309) (lf 11879686309)) (node (lf 6644392003) (lf 125357748158536) (lf 6644392003) (lf 6644392003)) (lf 69825498701855)) (node (node (lf 1286173) (lf 17249067231) (lf 1286173) (lf 1286173)) (node (lf 31339638579237) (lf 1490949) (lf 31339638579237) (lf 31339638579237)) (lf 50032947060803) (lf 59930162274341)) (node (node (lf 2886000675) (lf 3277077) (lf 2886000675) (lf 2886000675)) (node (lf 34638710399019) (lf 17046683655) (lf 34638710399019) (lf 34638710399019)) (lf 16040714439) (lf 136904835899593))) (node (node (node (lf 1679517) (lf 69826572574827) (lf 1679517) (lf 1679517)) (node (lf 128104447385737) (lf 3162439) (lf 128104447385737) (lf 128104447385737)) (node (lf 140200551866543) (lf 128654940913716) (lf 140200551866543) (lf 140200551866543)) (lf 52232909905995)) (node (node (lf 100615985504407) (lf 811059) (lf 100615985504407) (lf 100615985504407)) (node (lf 7449468967) (lf 3342701) (lf 7449468967) (lf 7449468967)) (node (lf 125907840344261) (lf 17046683732) (lf 125907840344261) (lf 125907840344261)) (lf 140202833862863)) (node (node (lf 10805813397) (lf 141304358772929) (lf 10805813397) (lf 10805813397)) (node (lf 846777897163456660) (lf 15435874309) (lf 846777897163456660) (lf 846777897163456660)) (lf 129206509461699) (lf 61029942616163)) (node (node (lf 55528894341157) (lf 3359011) (lf 55528894341157) (lf 55528894341157)) (node (lf 855787295844155546) (lf 1187924) (lf 855787295844155546) (lf 855787295844155546)) (lf 132506252353741) (lf 61030211084331)))) (node (node (node (node (lf 1335429) (lf 62129722712165) (lf 1335429) (lf 1335429)) (node (lf 56628003282983) (lf 3260715) (lf 56628003282983) (lf 56628003282983)) (node (lf 95507501207548606221221916) (lf 17046839422) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 46734814781461)) (node (node (lf 270353) (lf 140203907735759) (lf 270353) (lf 270353)) (node (lf 102815948431523) (lf 3424597) (lf 102815948431523) (lf 102815948431523)) (node (lf 106115691421857) (lf 109963645616186) (lf 106115691421857) (lf 106115691421857)) (lf 68725987057755)) (node (node (lf 101715631349897) (lf 140754200363192) (lf 101715631349897) (lf 101715631349897)) (node (lf 62126769446957) (lf 3506553) (lf 62126769446957) (lf 62126769446957)) (node (lf 127008023060679) (lf 128657893703776) (lf 127008023060679) (lf 127008023060679)) (lf 141302345490641)) (node (node (lf 12819112095) (lf 3260675) (lf 12819112095) (lf 12819112095)) (node (lf 11511308769138242289688) (lf 1490951) (lf 11511308769138242289688) (lf 11511308769138242289688)) (lf 14832738507) (lf 62129454243881))) (node (node (node (lf 1613957) (lf 110016382146554406048989228) (lf 1613957) (lf 1613957)) (node (lf 8486322024707362447494) (lf 3473717) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 139100905971885) (lf 138548666662936) (lf 139100905971885) (lf 139100905971885)) (lf 14430036119)) (node (node (lf 82814444134824463330082835) (lf 62129722499121) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7315234859) (lf 3277149) (lf 7315234859) (lf 7315234859)) (node (lf 9445602264933595545776) (lf 123158187999296) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 139103322218701)) (node (node (lf 87421711769747) (lf 1153060608667254972) (lf 87421711769747) (lf 87421711769747)) (node (lf 8855234388183685070992) (lf 3506559) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 128107132035271) (lf 131957099724906) (lf 128107132035271) (lf 128107132035271)) (lf 6778806307)) (node (node (lf 123708011454623) (lf 3293453) (lf 123708011454623) (lf 123708011454623)) (node (lf 136901614280857) (lf 15301640199) (lf 136901614280857) (lf 136901614280857)) (lf 7449731147) (lf 136904835916005))) (node (node (node (lf 7379454313395251101828) (lf 139104396091597) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 89464347826474012186542088) (lf 3350935) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 11732696719620923932702) (lf 138549740404776) (lf 11732696719620923932702) (lf 11732696719620923932702)) (lf 5704851481)) (node (node (lf 99516339658901) (lf 141303419347121) (lf 99516339658901) (lf 99516339658901)) (node (lf 15906218149) (lf 3424615) (lf 15906218149) (lf 15906218149)) (node (lf 13624729795) (lf 136352864600136) (lf 13624729795) (lf 13624729795)) (lf 69825364451407)) (node (node (lf 6241361947) (lf 141304358756543) (lf 6241361947) (lf 6241361947)) (node (lf 29140480991253) (lf 12885426181) (lf 29140480991253) (lf 29140480991253)) (lf 58829979639883) (lf 13134568224772871192612)) (node (node (lf 87650737709102135901454371) (lf 3277079) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 34638576115755) (lf 11274616849) (lf 34638576115755) (lf 34638576115755)) (lf 62128917192783) (lf 136905372803241))) (node (node (node (lf 253959) (lf 69826572574799) (lf 253959) (lf 253959)) (node (lf 6789194545579406164104) (lf 3375433) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 7084410014100092207262) (lf 139650057355316) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 12765570287955625000986)) (node (node (lf 118208171532435) (lf 2040039) (lf 118208171532435) (lf 118208171532435)) (node (lf 11879702695) (lf 3375473) (lf 11879702695) (lf 11879702695)) (node (lf 1026932878448541828) (lf 126458199326806) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 122610245099679)) (node (node (lf 14832345237) (lf 141304224686305) (lf 14832345237) (lf 14832345237)) (node (lf 105015642742935) (lf 16107044869) (lf 105015642742935) (lf 105015642742935)) (lf 1053955576194228418) (lf 13208364209916567142438)) (node (node (lf 99517145063587) (lf 3195173) (lf 99517145063587) (lf 99517145063587)) (node (lf 35738222026805) (lf 14630920282) (lf 35738222026805) (lf 35738222026805)) (lf 8855446076609906966672) (lf 61030076801067)))) (node (node (node (node (lf 1597575) (lf 68726792478821) (lf 1597575) (lf 1597575)) (node (lf 96218610196643) (lf 3457327) (lf 96218610196643) (lf 96218610196643)) (node (lf 106115557187741) (lf 102264782405656) (lf 106115557187741) (lf 106115557187741)) (lf 51132995510293)) (node (node (lf 1319057) (lf 140203773485263) (lf 1319057) (lf 1319057)) (node (lf 129204361715875) (lf 3408215) (lf 129204361715875) (lf 129204361715875)) (node (lf 141300197744825) (lf 123157785346106) (lf 141300197744825) (lf 141300197744825)) (lf 68725718605901)) (node (node (lf 828746454143238280) (lf 208915598770236) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 91882494649641645491191824) (lf 3375485) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 8486466154191170060422) (lf 139653010145376) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 123709890896033)) (node (node (lf 14966579355) (lf 3449251) (lf 14966579355) (lf 14966579355)) (node (lf 136901614297269) (lf 12885426183) (lf 136901614297269) (lf 136901614297269)) (lf 15906513101) (lf 66528037642341))) (node (node (node (lf 319495) (lf 132507057873125) (lf 319495) (lf 319495)) (node (lf 31338833174565) (lf 3277113) (lf 31338833174565) (lf 31338833174565)) (node (lf 9298023808194401697948) (lf 102265856147496) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 8120885333)) (node (node (lf 84672462880915) (lf 13577312605488242360368) (lf 84672462880915) (lf 84672462880915)) (node (lf 4094009381) (lf 3490145) (lf 4094009381) (lf 4094009381)) (node (lf 9445602263833815416992) (lf 131954281152576) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 1135030266232520860)) (node (node (lf 120407060603027) (lf 69826438225983) (lf 120407060603027) (lf 120407060603027)) (node (lf 3959857203) (lf 1089553) (lf 3959857203) (lf 3959857203)) (node (lf 128106595131529) (lf 136355548954736) (lf 128106595131529) (lf 128106595131529)) (lf 7181459523)) (node (node (lf 123708011454617) (lf 3244303) (lf 123708011454617) (lf 123708011454617)) (node (lf 136901614182553) (lf 15704342535) (lf 136901614182553) (lf 136901614182553)) (lf 100949364644900102929465414) (lf 132506789404873))) (node (node (node (lf 368645) (lf 9298240007368016167116) (lf 368645) (lf 368645)) (node (lf 101716168335525) (lf 3522881) (lf 101716168335525) (lf 101716168335525)) (node (lf 140200686117051) (lf 105565196386356) (lf 140200686117051) (lf 140200686117051)) (lf 8120967193)) (node (node (lf 1237015) (lf 132506789224625) (lf 1237015) (lf 1237015)) (node (lf 3288719403) (lf 3228009) (lf 3288719403) (lf 3288719403)) (node (lf 55530505183301) (lf 14630469716) (lf 55530505183301) (lf 55530505183301)) (lf 105784551419033653416149022)) (node (node (lf 4093878293) (lf 140203773386943) (lf 4093878293) (lf 4093878293)) (node (lf 11363464594523139899412) (lf 688133) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 12175328519692063703115) (lf 128108474179749)) (node (node (lf 93469629776035) (lf 3244315) (lf 93469629776035) (lf 93469629776035)) (node (lf 11584834534455803985946) (lf 1491089) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 101553310987325458780586000) (lf 9150666052579048063144))) (node (node (node (lf 647215) (lf 61030076833839) (lf 647215) (lf 647215)) (node (lf 8560118009301034123400) (lf 3244363) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 9371810785588483047582) (lf 1491028) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 122610379350219)) (node (node (lf 7896026205551489900678) (lf 2089175) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12819226795) (lf 3482023) (lf 12819226795) (lf 12819226795)) (node (lf 56630151028807) (lf 138552827412566) (lf 56630151028807) (lf 56630151028807)) (lf 9371954918371161129118)) (node (node (lf 2214846491) (lf 141303956250817) (lf 2214846491) (lf 2214846491)) (node (lf 855785096552431766) (lf 16912449541) (lf 855785096552431766) (lf 855785096552431766)) (lf 5436448843) (lf 15638257831)) (node (node (lf 125906229436579) (lf 3162407) (lf 125906229436579) (lf 125906229436579)) (node (lf 33539064504365) (lf 15302008932) (lf 33539064504365) (lf 33539064504365)) (lf 5704933443) (lf 13355929156955920744490))))))
set_option maxRecDepth 524288 in
private def p2466374 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c040418b8b1e0623ec07f4f03813e02740348b4117be03ac1d580db02453c0604f809d01062e2c7808f03181e23ec07f83b702453c0e31f8bf29e032fcc0418b8b0172040447d8eff8c7e303a77ec31911753bee43789409df336e43a94ef78d5e24d252fc5770d2126964d28a5e9deb21ec3b84ef38d962502778c9251adf35bc5654eef90f61dca776c399097d3bae43587729dd3137c3a846058c0a263a773c6c50d0d3b9640f89249dc720546f34ee192ee24ea76fc81512713b7640f891e9db71ccc41084e30ea1369639988170f3e1d426cac0131402264658e89909327264c26e8da494373654040499d9436156c4ce8a829db320043fe85850ab53b5e063835a9dab241c5ef4ed3870e0cfc1fb83589da31b1434549af935e019a588cd7116213b3e27087509d9b0d0c4c74d8f888e0faa4c7c98f1b1d3b2e20689209d9303241ad4af3810222244e18abb15e53b1e14282890cee19d409481310ab215446c44ec59c0a1d4a4a3c44b128d29ee58d8a7a887f13542ca84f6887b10fc036843c9d871cc43998d31111634e2760c35d06be0e041fa84be9cb317bc72c4acd886a2b3275fc59f0b361d8a75cceb91d7b1adc42d89309d73387475c4ebb837a1ae43944eb9926224cc35c8acc9d6f36f42ba4eb58b4a01cc35c88669d6716842784eb18b4213da751cea31d62310c3d18cce9d631ebc3d08c4c9d5f33d43c58cf69d473a8c6924ea99d4a216c42e8ea89d5b1e2401a803716ba1ea43b48b6c9d573a9442c88571d53368c0398ea7886a24d2752c931126610cc6d14ea399aa1ea46294ea19d4233443d48c4e9d431e3c3c88c429b471ad46d14ae1924a2c7c337c9a715c22c043fd866f11e53a7e1dc81bf024139de2188368947328e473b890c9c8305cc2d28e409d3b0ccc25b4e9b91d60bec4704e99843e09f253ccaff14f13a5e16a80729d2b2b1c43889a7165a252a749c91d1d2337fc58f4e8f9ca22dea746ce1512813a2e702836095432c4c5504a9d965e2a72744cddd158d3a1e5b78df516d5294e040845513822bc45294e85840a1f343b24e8390b23a0621b89329cff14043b84e7d840a1f3473dc83f0ec916c62d785b09cf3145c2a44e0f875a383a73bc9a5163139d620d83669ce70eb419984b49ce32af44e2c081133a2712737c40307b939b673089409cd722144a04e69884e24e2733c14907e5399621089349cc7214c0394a0f934a283a505cb13141539866ff8ac69cbf2b1c3aa4e5d88620d9a6fac02f005a37d272dc85711d5396642988ea9caf21444994e5588b20fb2729c8571c81394647d8b4e9c9f35bc51a4e4d90e2392e39887709c931cc43ba4e13805a00ac7094e478606024a722c4fb0ee116c62d8894094672c8c5194e4396462b22720c85900e5276656089d89c7f37b44a14e3d90e2250a71dc3f507d938e643d8778933f267c5884e379442276e58d89da9c6b2c445898a5c9c67069423f4e31928a16f44a149bd810204d44de89dd963a2772717ce01128938b621889349c5721dc4a04e29934e2cb44a24e27866612f2712c42707d928361fe8920934326845064e2391e628c45978b009c431bcc2b886909c3f10841f64e1d90ba01ca70dc9211c332c3c70bcb23164138566ff8a309c270cfc1ae4e118be21cb26f9cdf31419383e19984be9c1b0eb41b34e0b87ee0f6a704c5730d21381e4d28a38959b10cc0394a9b961e2c8c519835c9347268c54d4a99959a2bfc54c4a9596462a52702cdaf146d380e4a18e01961a37fe5978b2c9bfb37745864dfb96222c4c57d4df98d2e24826fbc4ff0ee137d639887549be72bfc58a4a039616280a6f8c3db1483269c5204def908e24ca6f6cb13166537ae4df8a73961629ca6f4c8511bcf25dc4984de592de1bac3964db79b6e28ca6f1c5fd16bd37862188932942f27845788a169bbf0cfc20183589bbb2cbc5694ddb8b4201ca6ecc4e10ea9375e39887529b7b165c6de4dd585be0a2a6e9c7690eca168c42a80729ba31da43b285a309e1373e39988170ff93736399881f0ff5372e399881f1af21fec6e4cb1f1b8f2cbc5704dc58e6620026e1c599059a01ca6e0c5990d1d36fe3438dbd8b3224c26ddc29307dd36e65648db796462c3a56ccaff15b135d66ba80129b6b0fa43484db382f20fb26d8c1490d1536be4d08acc9b5b25344994dab91fe352a6d4c86b1015369e4c980c51b4b26440094da38d6601ca6d0c46f07e5367e2158d829b3b203440982d90b3201ca6cdc30303bd36660f081de9b2f22844064d95937a26c603389931361364e43687729b23263c0628d8f931a004a6c6c5731021362e0658d898026019c4c68b1b135d361e3cf87529b0b0b341f54d83909e21340394d818ae235fe37c86869afb106c1f64d7b905235e6206891e9aef14342b684d89aeb02044c88b1d137935ce4de80809ae324746b7c99f164935b626a880a9ad70e9c0904d698f2624326b3c79f121935960fb836a9ac331b43c98c709aa735846a94d63870e31ea6b0cd55040a357e63d8d5d872230f26adcce50f2633a26accd5919e6196c6644d598c8a19246664d5798fa19246404d5587020d9c6a9cc7b070e316a6a8cd511a4e34c43c58d3e9aa3354469087931a4935463c6879f1a5d352e6a58d4f9a9a33743228ce09a9b194431f8cf29a9733ac67e863b1a35) (ReplayFast.packedGroup 6 0x4056403868e946b2c4c51a4ae396462b8a809c167097140463308cc6a01f0a4c184500d96422c3a805c16d07d940260cf83eca00f180c66e50058bde1caa720c9331c8224d2801c843108a01ca800cd8312653ffe14d83ea9ffb196c66349bb937602027fdc56510153fe616682a69fef16843b54f178a023c5a7fac41512413fce36789449fe3031c20a835a9fdf05841ad4fed8c9233727f5c5c7101526de0338abb136d3fa60bb87269fcf196c6704fe59032247a7f1c69719bd3f861dd89169fbf238c2cf88e89fbb06f425d4fdb8e62338a4c8c991002529ae58e8a6a9fb310844994fd7837e352a7eac7db122d3f4e40b8ce69fa302ec0b480da9f9f076c1074fcd80a204627e5c4fb0a913f260ee83ea9f8f0a9c1f54fc5965a22ea7e1c05102413f0634b891c9f7f01442a54fbd9d22247a7ddc3f516432c8c590891e9f730b241f54fb792063392564cac918fd3ed627787669f6721ec4a04fb185460faa7d7c4eb0ec53eb61fa84b69f571d4c45d877303c20c2c109827695a713ec5694fa98326059c0e14ac991f633ac4838cdd1f522b2447d890719d633746a5864d184a2bf60288e9e95930e8447d8ceb120e33744828ce506fa2b243c48d5b0f320ccc663827f00a22bf2564c8fb19d6241c66e8fa315923ea63248cc69f47337457ec64d18492b2656483a111f6241c5b080eb00a2352c0df84b91f52048a564c8fb120e2b2467489831a952b2e0b383ec95930df45648ce31f460df447d8ceb120e33741d08b611a9619243268cc7184a1f4c07581bf00a209fc09184ad01b605a41f64ac9920233bc4828ce5074223ec483873110e233ac66e8d4b0c9219344bd8cc7184a33b402888291592393427d862912822ccc59a8b1315fe2b2c57e87511172136c569c5d50a852b2656a8ad316462cbc5648af70ea622ec0f0830b04ed3c9e7938ad29f53106c20f80da9f4f180c66f4fa5930617c44744fa387423e861028e749f3f22ec48f8f9d9c2e2be27cdc4ef0ec5398e1f983eb02d63672430c8551cc5217e42f807110c13e6622c8c7e94df2c6c5374f978e6221c43b94f958f463bf27c9c9431f23112c63d4f8f80de01b4431447b8d161a1c16c816b1b7a01ca23cc47b011a11e27c6c6dd128938fe4778f6b12852b5e71f8ad69f170c64225848a9f131adc35c80729f0f01bc038843a9f0b17744368795103222e27c1c78d121a37f43ba4f8186d60d9c0ba80d89eff32941fe8cbc9ba337447bec0370ed12c0e58188f29ef707e43b24e47808e391a7bcc33f18f13dd60f68f751dfd3dde39887331a5926ee58d89ba9eeb38141ac4f7389aa15da744c7711d121d427b8c6af1a95275e04080e513822bc44eb4d7187020daa54cc33f06b11af654c875480d71af40358bef1daa1abc31d8bfa982f207c48e4beb8ea225ae6b88aca810b1e2c3a8406b98262a4c051809f00d201ac5f786c30e5a3b5447b8c030c46028c04e8b8b010a1a4c4b5897d182e302c7b88beb1ee62ffc39888290f163db448e84fb164a150c58984db15961d427b9c7cf0a96152427585209ee318f476a4a9796262a5a7b7cb1315953dae7b58b349e271cc43c88f129edb20a47268f2b12393dae56c87709ed308143b54f67874212fa7b2c86b10193d8e70089409ec33d3c4a24f5f8e6221c46f6c8f3128237b45824f5d8f16393478089449eb73c044a046bd80d201ac35e86c09eb328347abce1912193d5643589428d7b1af47a9cc0f17de18fc76aced517e53d464a18f4f9c0224327a6cb35117e3d2e57f8afc8d7b2a4c051809f00d201ac7a5872d0d793d2e034806b12e61af27a4c90f12653d1e47b88a69e8b15d44084f4392ee1cb27a0c44b12853cfe40b8f3a9e7b1f2c4754f3b8e661d4a4dfc9bf01013ce63da87629e6f21ac4734abf95822afa79ac8191239297e011814914bd37266e487fc9e6720543b24f3187ea2482797c40312413cb643889409623359c4148b109e57377458f4f2991de1dca596cb2d1e4f2cbc57b4f25914e202a791ce9112413c8648e8f1f9d22250278ecb1112193c6e507825a9e3321b478bc7390ee13bfe0f68dd6952701ac0348eff15261bac37a86bc9e2707b43aa4a9395263bfc7898bfa9e2b08f445d4f1397de19447854f118f6e229a787c8150ea137ae6f580809e1b03241ae4a939dfe2a4c785c8f9181d3c065998c0796262b5a5f3c1ed06b238146ec4a93982e3bfc5f78f0b17b62a4c5f38c0717bd269e4798b01134e28c4563835d0c3a1d52603cf07013e02745fbc0f317c70e8c0904a939dfe1b845fb8bef0bfa1c4c78086c50d26028c05083871526269c5568b2d0cee19d44a08945024a1534435844708962f8c1f6892f11ce302c437880b180d3c2e77f8bef1e162f7a549cf07161a2a4c051809f013a24343c4865517d615242a5863309b6046c06086209e17027c04e8f0b0cb22f5407981209e170e74783c65917a93c0677f806b00d21b0c37086c09dff2fbc5f98eff17de0274780809f1e0e04845ea864117e53c1e7808bf317de028c04f809d010a2e2c0348b411e0e19045ea811b01b6008c78688f70a4215247854f0d97de2fcc051809d010a2e2c0358b411e1a13dc31e8beb0f8614842a14f0d8f9e3c2e31e8bea9e1307b41b04f07876e3c163208bd49e07136c27d85429e032fbc5f98eff17de)) (q (ReplayFast.packedGroup 6 0xe5460e504f9916207c643504d86020c140ef504ba006202a824c0910b92204c59782a4a08f17342904eef8e723bba822cc791f9f3e444a24e1f9c3e34f440f8d2a9efb323477d8c8a9eeb34f46a18d351d7321b43fd4e4d833e052a70fcd3d179234aa5e8cf77179b207c3a84bc98e661d425cecb9d1a6e207c6924bc5806a3df25e0c5d1114e2ef604687009773022c0438700976b232c468880a97632ec45da865b0cc230aa5dacccd0cbe308a5d8cd1b186a197466b4b858c8a2e125d6c1a302012ea63d187ad1a4d2e9604e8056974330f41c78c1c973b20644148d2297332df46078072972b31546548c731702349a322c64519e619346154b93866e0b4c5c7c2c710191916322865f184d2e2e5788645160d2e26797891d105231aa5c2cd1b19fa191c61a4b81880620a45a68e4f123d2da6037814a96bb20345acc76b1647076c5914b558f5a24325a6c1ed1bbd2d2664383ab18592d061b5836905aa082a59fc33f070607b41ac4b3d8ae61362597c80b059a204a591c2c904112c760f58dd696371e447ba4b1392f63ae2585c78b1c99009e5bc8026960f2d945834b0596c22c12581cb5916052c065a88b0095ff2e0457f4af196d22bc2575cb7d15d52b7e5c28ade958b2dd45624ac396ba2b0a560cb4d15812aee5a28aba95672dc45594aaf96da2aba556cb4915592aa65aa8aa8954b2d9c5524b0988b2387a544cb411511295e59f8a56808700c40214039967a00e2050c0351f9d024e17a80a080af00c402b40538062014a02ac03100a900a604a803b0051007e00f8092803b0074049401b8036024a013cbc5004d2c1e5d68026960b2ea40134b039742009a580cb99004d2bfe5e6802695e32ed40134aeb9792009a56fcbd1004d2b165e0802695872e940134ac1972a009a55dcb8f004d2ace5de8026955f2ee40134aad9726009a554cb9d004d2a965d8802695132e2c0134a579712009a044c089004d021e0438026809301240134047808e009a021c043004d00e601c80268117022c0134045808a009a033ca5700cd004e52b80129453295c51449fd94ae27f2503ca57140d020655d808093332aec4cc4a8195762a024f1cabb13c526d657889b493372bc44cd499795e2265a4e1cb0b138526565858994950f2c2c56f4a8596162aa251ecb0b147927e658589f893ab2c2c4ea49cd961627324d6cb0b13591d0e58e874286932c741a44a7d963a2baa533cb1d14f9284e58e8a1293ef2c744fb49cb963a272a4f9cb1b13e5271e58d89c6949f2c6c5274a11963628424ffcb1b13fd274658d89d094572c4c51549e596262792532cb231605279e59189e694c72c8c5574a439646290a50fcb2f143d27be59789ee93732cbc4dc4a61965e2ab2162ca610589270653089c0832329840c84a4994c229224f8cac113e105965608164816f2b0405b4a2f95822aca516cac1154916fe57f85be89a32bfc26842f395fe0bca0ebcaff03ad23ce58488f294572c144794a1f960223ca50ecb0711e51d0e562874293e72b0c3a145bf950e16fa4f8ca890b7d27be54285be89a3299c26849e794c613424f2ca6509a10d265168348938f28ac1a449c3945e0d22179ca1f05e50b1650e82c483af27c40eb49c193e6075a4dcc9ef03ad06464f3819082cb27940b240b7938e02da040c9c3010126d64e0808080cf26e403349b39366019a4cdc9b500cd004e4cd8012933326640094997932e004a4cac9950025410e2d280729edb1e2c7b64be78f522f9a744c7311d11390604f8e409d5725e4755498d805a26327c1c7311f0538e639c8e389f2f0efc7ea4eff8f163e5a75dc7911dfd177e4bd8eba81cf00f4073431f81320c7a18ec099063906be04b81ae819f00ac067431b81320c6a0f8c02d03e107ce01681f281cb00f4072421b807e086a10ec03f0439141e02085068a170104285450980821422273c02f09cd139601784e4809f026c2ef40298052013a2f0c09b0bc1033601580cc9f9f0b247e74fd992ea3f627d0c3b11ce9028605090429d670eb47d04eb1806e3aca6eac0371d61148602485208a37012428d451f8092147a28ec0490a3913d601b84f480af010c02b45f9814617e22f9c0a30be517de05185f68beb028c2fa40d98066036206dc03301b50cde0508336866b028419a433b81420cea19ec0a10679070604f81c080a7010c029405580860152158c2b11ba9070e04f81c281f3011407c40fb808a03ea07fc04501fd03f602280fc846f011c11b4231808e08c2080c045020113c601b84f081bb00cc06e433981420ce2108c0350421071604f81c4846b011c11a4239808e08e2119c047046513de01b84f689e700dc27944f9806e13e2107c035041d082e01a820a841b00d41064209806a08227d4c09f1f513f460198fd09ee716547b9443f806e10fa4c6c7310e761cf400981f3131a2c6c4fa5043858e0ce2820c8490ec940fe0bc86c300e2111281dc871207540f62b88686a077380c6b450398ae2204281bc5e30a8540d64bf87d7122d40ce2108ef6a063190c663502f837e1cba816cb2d128540ae4208932a05315c44055027837212fa812c5d10b8623a2811c8e30b8a23aa292c525117140862b8889b1015407e02885489f3315c42e94ac99f322b22573caff15cd407647b9016a0370504345501980a2048a80bc9031a95) (ReplayFast.packedGroup 6 0x33b28fbc9b1135e35cc4c788770aa616fa8facd390e66349a859c3f7216547ce2ec881b117147c633b85830cf947be2ae867ca3db067c34751eb936a27b28f4c90718f9479e4838c88a3cb31ec4bc8c8c9fdf0cfc7f751e398f647864838cb2937b0cfc1ad83dd07b603140c489bca3bf43a46a651c998fe47244a051dd908e24e27f7c4011fdd476e2c889b0a3b335cc8ebca13051947565cb91baa3a7241c5f851d18ca231fa8e7c651191d47360f1835ca397211c3b54ed7867e100476b51c990e2471e4828ce4a38b21c484051c387c24706141880ca37f241c66e51bd880a247c15b83daa377114c2288d72a37320d458e51b78cbe306a8dac90718b546ce4838c6497b72f6c00d801f003a2b028d8c54f0ce946be3988c869fc71a8c7f144cf8bfa03145158675039a133a8d6cb0f161a290c6ff83dd0cd625128d5cc8511f645ba8ceca43233946a664389051a41469e7488944a34b33948d1c87119d12e1e2ae8a8300ce2e1c00944cf8b6e133c6ba40af830a02bc09a51a18e621e443aa519f830e45f28cec0a9015a0f8453282e9230d466e8cd8c849be30cfc2018f2f123e16446f8919902ae05841ee835b146a29128cdc8fb1a354666355899b156d465e00e8aaca32b00745755193920e2eaa6f8c33f1be137ae6f580cea32335bc48f505fa0be462a8c7c87b1a6146360f4835ea31741ac8c2518991f62f728c3c7f3051941ee47d907aa30b450c63f518392062eea8c0ce6b210145fe0f18d88a2fb0cfc855835b133602a44f08134a2f70cfc5928b1f146a28ac52083dd07b607543fb828d00c207a409a9179818a0d7a89ac33f080645dc7188b33166228d470b8a43221242ac79783dd0d4e44d44ed89aea2ef0cfc20189b5137627848bb8f2f123e1a9c35489af1be342ac15b8df1146145de19f8b25163e28d4520913507b945d6065835ea26b0cfc884835b225f031409a505fa26a44bc82f517395b228728b8c8fb183944d689a916fa28632128b6c38b067e100c5878b0d1c2e28cc5218f2f123e438454c910906b616440f180c50c2a26bc4d98995143e276c508873f026a45ae14683e0a2d3394c499516798e221c46365165926a24cc42e8da2a2c719446344993a2c2287c3aa83451325458639b87351321457e39b821ca2bb17fc3008990a2b7077415249d788a6275a8acd0931a89455e2fd8d00a2ab0d743998e22a2a723ec6495151943e2b1c3a9514f920e324a8a6c907188d452e8618cf4a29300ec01f8256a28f025404c825aa28b323c8a1c9071a9545068998c8ea27f240c698513d85ca0bbc129513b96fa303c7548d26a27304941ee5137933e291289acd4b0ca242d2899c90719f944c61fa8934a25f18ec896c8f920c944ae47d8f7ca2530f74092868aa24f21c465d4a17826a285c146512591f233ea891cd2510de348a890ccbd10de32fa88fc73319f1447647d8c7aa23723ec5a8511991f63e4288bc8b9049a22f288ac8f71a5d444e6438b511d51444647d8b96a21f17fc39f8a2aa21b0a64406510b8bf628aa884c33f0802441e065835aa20b066425d5103803e006c0235101920e33fa87fc7fd0b0a200287ec9dd14260a341f080a9026943ee41f90f6a1f3212c3b550f78f6a1d9287ac9051a6543ce39988210ff941fe399888320fd28e60f687a714722a62878ce4321df07b43ac49bd85d626f223dc93508f624c283ad06d0d661ad483a50ed8b923dca875d0e507b9439e3a0899121ce35ca874c9071909439e2288883128543965248b38a1c70c2c45f50e1871642ae19f90aaa1bf0d7430bc8ed0c2e1d52862c80b218a24da86ed09919c9436e26384e6a1b313ec58550d791f242d286ac5ff0c02263a869c7a91bb14346079811ca19f42fc53290cd8c1626527b0c44b07223d82862c54d2189432e6008bbb143543264818d20a18f1ec466750c58d2619e2861c907190d430658781d7162942fe39f90bd8c1229920ebcad9067e1ce4532860b0c1242ec3b9887f137e265414481e303ad42ee10b82151ae942e643d8f639ec6243285bc907192142d64838c8ea1673b4c126848aa1631da43b182d7041142be62a908f1a7d42b618c848aa1570ffc854c1e906b1429e12d825903920872852c8f920c5428e3058609025e35d2850c319117d427e53d89aea13b00ac016835ca13733b468e863b19fd42664828c7ea12f347c680863b19dd425647d8c8aa06340c4670863d199940c631d9030a12723ec6485091934a2ce2847c3190706122a846c3bd122d422e4e689de9bdb1ce443d8deca1132cc44a0508790d62382842c90519ed420e4828c8ea1032414698507f8ea635cc41089b0a0fb114c2288a1aa0f723dc644507991f611e283bc1311b1137ae4e689b28b77010422889410b7637ac28450759b062b344995073867e2992831d0631a9541c65308dc71d8e1ff282dd05b026541be47d8c5aa0c7418c835506d926224d421a8d82a0d723ec63f49d788a2275a834c8fb190d419e47d8c3ca0c7418c832c8fb1901418e31d905ea0c32994598505f91f6321282ec8fb190538562258b3f1c2a251282dc9dd1ae5416682c8391070e30ea82ccc410716317a82bcc3d0716316a59fc3f7167d1b1e36390571a061b4c67950578d921b2c67846c79a3e34043638d10a0ab170c2e68548a0a70a8c7315051987a))) (q (q (ReplayFast.packedGroup 6 0x303c5be8b7b067e1c146938ba903da1cd4398873722f236441c0850922ea26c44d789ab14022a344c78029018a3b041af830b07ea095425c821d088e01fc0278f4ca2eb0abc18a882d1f1223042ea872e8a130cfc200917481c726c44d78a711ae6263c28480e30c5d364619f90ab22120d746c889aea2f3138c41590eea293417c0df8c0d178e2dec19f894512823bec647844708a61144435887110ee34e41d18d731a6212e48fd83f522f2349a601c33f07161eb45aa8b0f162a2c347218a33134237fc84e894512823bec223886b10e221dc937863f180646a40f6914706ba185c0629149132646ea601d27112062dc46018d2d250737bc939c435162549be1c58c2524de31fc0df8ce3074628e41fa84b89daf0cfc1c492731dae25145998a35250633f467580c924660d741fa81ed1a4e44ec6f78d0d1a7217f4921cded227d3b5e9398c0d178e2dec1c4833f238a25045998b31146a298c8558ed719d60324919835d07ea0f441e781ed1a4e44ec6f78d0d1a7217f492186770b06155c83e5289902e1d42941c64119d547168e28c8ea4e70e2419f87ad16aa2c3c58a8b0d1c8628cc4d08dff128a250477d886b10e221dc930864d24e649e632c8ce2a4e749bc938923312060fd46f78d2ca4c30e2476b833f213a42ac0f6914706ba03245d391bb24c241f2898d131147149b669f8d41071649cc4a28b33133e49b448652678c7e499a939cb791816111c6469273186606fc1d184b908662b347c485eb0e5d49ce326920da44a33ea8f0c5fb19d126b619f905f135a4a0c93f82eba41a0bac8f08bc7181a33042259278a3c32d545868b191bfe26948f09277128632bc4388cbb0c9249ca942c90718f5478622591e11f210bae93f833f1a7e2f0c5bb8c09197e335422583f70f6224345878b0d1466290c6ff90ab1da60d6c1ee83db1c62250c0f181890152054c1758081136a35cc4c88a1913c20a3485f8134a41b49fc1e59285250e33045aa8b0d1bfe25049069044a50f112c93b909112894a1669f8cbf19aa1ec47b05283974a25ec932cd4519b2198461b81bf24ca33fc5fb8c90a4cb192466c49ada0be26b4932898724d249f493f92752503381c5198b1914b64a0a93fc38b0706330293ad26924fa49fc942886b10de21c49408b19134a49dc93a527fa4d249f493f928592862ccc59c899f134a4a0e5aa90aea4ff49a493e886b10de21c493f928196aa330469c8d31167e47ec693527f96322694857927724f549f62258f91198247868f0844b24f718fc6585279a15e0fdc91cca5d14b6296451a8a431bfe42ac54c83dd24720f6a93bc3f7215949d665d9273920632ca938ccf923f633da937cce723f63392934c33f0e0a34fc5e18c09197e0e2c22583f724d249bc4868b0f161a2c645198a431bfe26941ad83dd07b638c44a1848d02b2062417591eaa4df34fc936c79b1a5e499c935c63f19d149a669f838b197e0fdc19f9269121a2c3c519923319d149a669f879b1a5e1934933c90319f542ce4d290b2a4cb25ec8808d44a4c7073c1465101992244048afc63f19d926b64d6894516662ce451a899f134a43d44bd90af071624341c587ad216542be66083f7215d42ce69f90b3197d26b622589ad1666267c87a897b198241645aa8cbea1eb35146a0838b16a926b6225845108a6148c19f894110d643d46618cc120b232fc5ab8be5173e1eb477d887110ee243465e8cbb237626fc5878b1523f626b45018e431466268465c90e103da28e4200907d24c220ac014875322be095a87ac94112f643d46a0526183da20ac1ae8753018645827a6c879061e3d3292fc6a524bb101c490525b880a4966418891e9e2b3bfc4148f151bad495e18f82bd24ab101448f525388a2114c4e2907d15ea10144448827123d3d367a68942a4a30d1c1ee524f98d21944631524d8e7a08543b951fb908e1ee48fd880ca49713542ca84f2a48f491c68f52499a3e351c923c65119dd3fde7fb92468bb7176c2c788b8a48f1dac3b288cb0f9635b427840e78e7e2652053c0a701cd49161718258a4872b8c531867d11da20028f5d1eb035d461e0ea9186a48328d41ad523f88a611444dd8a8b0d4e1aa483e922b10620c543d7804f117945e60f6917922c148f635386a920fa186c8c6519f936e2864201833f233d48ee2018a311c0e37fc59589411e5e247c43b86a70d5220c483e52399c62250c0f1818905d6475e6b9886f23ad45ee19f8b1f14820f6c17583dd164a28d49148081136a35cc50c89e122f618048ae813503c645d291bc7650ed61f3c27852359c9e3cba919c3891d9148c6727835aa43721dc4428c8d120a34ba86dca9714d6457451590db0c41467e6ef919f24353dae44284ff1ed639aa917c00d01524634146522d849622fa915c315106222ea914c02b005a0d7a913c79720f548964838c8ca4472a8431745bb928a114c2dd89d70c5d4886141886b10f20a3450c89b7101a301290fc87120f54876030833f02b205441af921b87c2078c146521991f6323290bc94121eb324443890f4a42b193c657521391f233da908c3891dae42ac4d8508f87ee423a907c44b1289463619f83ff23194836438920b920a32ea904c5c70aed47b68f68686a40f20fc3b15205988e480e4838c3ca403386479751ff8ed647f65918810a3f72c8c3b251f98ca2) (ReplayFast.packedGroup 6 0x1abc7548b75126a24c47568b6110de0fd440a923311722d142ea902e83af2ccc6038b39166a2cc403591e111ee47ec7a58a43067e23ec645886f058a484c3cb8ded0e723bbc9268b9718fa2d3c5ee8c831ed6433c10b91f303ae26cc851845308020f728fdcb3311ee301c03591e111f6322c4378c7d19121ebc78b406b930200d4423806b126147864c088f70146302c47d8c8703da1e8c5a889ad222a3ddc5998f6f0ea6205c645511592823bec4388d2c9817260405187cf178a2c4c35c8ea696f33504892898116f2302c4d68d37067e47846f69114a26f0f6c89b890ca277310c32a8c44806f00dc7dbcd9118a93b5e545804e9b23038c90249ada0da1ae492149379b4a0bae7308efa81c718fc622403781c600dc93f833f05d51fe691c9276806f038c5d289ad20be3b5c9328ba5067e417c3fc803719ae1ebc49b8d9119d53b566d78a1c9b2333f46478bf70cae30d249bcc0f16fa1b143698d0d0d5e44ec67585fb0e4a17548368d3910de1ccc40b8a1d1e9622e201bcba522ea0e2c3d68b55162a268476a9149161a37fc5878a331c8636447db89430caa00dc36b838b16aa2c346ff8943161e28cc58a89a11e96390c3d68ce3006e337c51c85b10d5e0fd449b88b89f6f21c47db5113807600fc5db81ed04ad3ede32a8fb719b9364619f8a33213a390c5d18ccf198e07b48bc835d0c2e36445324ed59daa0e2c5aa8b0d1bfe2c3c5198b151e961eb419f874523f621bc4a1845324da49848f99211242e49a43578ea9222624d45b08bf707ea48cc5a2526d8136026445f52118dae0e2c5aa8b0d1bfe47245878a33067e427432a8cdd174e31fc6b98bf724223092934c65519bd49866648cc718fa2fdc32c8c22a3f700d48eaccd30caa339a8e4c451238b21e44a14e1d90b638728bac6491bb145268a381ed17f943d661290b3837e0e8c25c4937902a24da6ecc63f198d2dd601a8d0916ea3aa23fcd05f174a42cc8e28cfd21ea335c3fc8d2703da1ebc6068bc716f633ac8a48b331ede28d48bc8d911bb143d61c48c3517ee323a3fcc7af181e2df49418d391df62ce41628c0f16fa4a0c69c886f1df62cd47a591f31d52343419f8b31217e298c5218b33181a2f1c5bd91c919d617f4515874121ea45d44d7907d0ff2263c09883e2a393303c5be8ea91a1a4a0c69c8c0d178e2dec2ab8ceb0bfa45d43a08a2aa38b417c859915199ae18f46755149a38a250287ac33f080204a41f087f90cf942ce5d2838b16aa2c3c58a8b0d1c8628cc4d08dff128a25044388877216643d45d280a3006a43841c5833f213a1eb401b9109235207b49309179228e26c483e91d5171a2fdc5d5403799ba338c63f926117ee309201ad283108e00d401b876aa1eb0e2c5aa8b0d1bfe3bec6698cf91efa2fdc3308c30a16718fc1c58b55161a2a4e6ff91c8814749b404f80a315261cba76bcd3f1c6b335432a8ce89b231cd439b8d9097ef06fc5fb4d9d99aa192469f40e3a0be038c93f8d9d1a82330c87a844b1c6a49da6ced27f1b3a49a493a927d2501367693f8d9d1a7e4a1c6604d9da4fe2dc494387ad16aa2d5c5f28b9f161e2c347218a331bfe43844a289411df621ac4388877197a32ec8fd8cb91472100483e917919612dc693f8cbf08963d844a28b33167228d485940e3935a0cfc82f80e30d8a36745b88b7d181e35142ef8ed71a4e2ea40f691311a1a33ac2fe92431a721ccc40b91509daf177c6078b7d16252ffe3998a1e96e344041c58b55161e28cc870833f213a2c544d08e430f5a148c82f8ed7229244245b88bff03da45e48a3835d1362032430b89ab14ca00a439a873704ae00fc6c84bff87162d545879149067e1b145b68bff0bbe44c468285fd14ca490c69187392351490e836900108663e22898c6af08f52dc61c58b55161e417c8a4833f0d8a0f2c92185fd14ca49b48988035006e2f143b587b9108e2dc439c8b74a263417c3629130a4df17f419f80c5026202da921d217248644c4936c09f01461cb2921c5df002a2d9c35790db0d1606dc0a5521796ca2fcc7548cf0a2930e2c5aa8b0f1c861eb4362914903da28e41fa8bef16c2177c8008f3f19cd452667186c517de2d84898c5df16253b5e369863f07163b5c66f8ce30d5e44c276bcbef16c23aa466f4d9d8d8a34fc6a0838b24d633ec6ce8b0f121a1e6c4818d2e9b3b0e2c5bb8bc30906148c19f8e43146643846748d9d1a4a07b43d3835d121a032430b80c5162a2c344c989a11356288c0148ec184b6095c170831e9b3b177c5bc8c0b1625300e39c8a6481c726b482f926d01c643d45868dff242d038e291833f20be3b5c6018b7d181e30d40df8d9d16662cc459a8f6f141628d40718f4b19fa33ac86d8d0d0bfa28ac7609283248634e286dc6af0dc21ca26cecc0f16fa25144a08efb191e111c4358d39074612e425e84351b3a0bd45c940e3a0be300c19f8ceb0bf630d46068bc7181e2df45bd85230e0a390c5198a6314ca45245998b351672282c5508f4b1d821d14941913b1a723434437910f1bda1d0416291750fe215442ab87f924de22ec45c830f009e038c54680cb0d3a436a937cf4b24de094412788bd0a1249c60278067152149be2fd91091b2241f4071824d04820bca8bac67d0cea04c409486991b110b161ff81e9062a0a1440e82c49d8330d40df8c0d178e)) (q (ReplayFast.packedGroup 6 0x296451890af06b648cc0608c35037e37cc36e8cfd1d92323a6f9c403067e44d48be90eb23912e66201833f148237fc1ee91c91c6206248bb4b9593a62dc46478b951be62c944838a3519fa1b4c4e98b71071230d46f98b1f14822c9c7a58b25089633040df8c8f127e30345e38b7b0d8a100c19f890719fa1b6c8338ceb0bf6287c5cc8251105e20c46d3d07d0a12093c9164b998bf62f1c60691bb1a1a2a5c228845316f60cfc38285d50e4e1ac43568b99055e44fc2c390a70c42443c3a08da6a27f114422989bb219f2a2c31e804ea14f277419f80630b0e188406290fd026a07541f042519172094445e5067981a2f1c5bd8705247e33aa5cac9d316e22e547038b2b1be73cbc92d8c8f181a2f1c5bd8ceb170247da5cacb71191e100c6ef81e3172a2c7c6f98f4d8da644ca6f9ca41067e0d6c06090ab08963304647845108a630345e38b7b19d648cc88480c5186a06fc7648cfd0db617ec8dd8a1f21fa1cfc4c84b95a156323c6068bc716f6100c797891f1fde20bc83e8b818db644ca5b8c403067e0e2c3d68b55161e2c545868e171466290c7a58dff1e5e247c92d922906b247247f78815105e20640f18b7107b648844a14b719fde0cfc2019229127e49b44d7919f142219ac8b549d787b61fbc4a149d39a7e22be674863f241916ee19f84030a9f186c1ad41d78c7e33ea04ac037012a49fc2dd81d71be633045f28b55161a37fc4a2854f128116ee5b88d3e815f06fc7644095806e100c19f905f0e0a419c0578095128a2ccc5988a0b146a267c70b8a431e5e247c92d83db07ba205441788190b76055c19f840324520f2c6ef835b16aa07840f18c0d172a26c44d7899b151a28444e78765051a1e2403d807f061e3d34173917d009e096434d804d219d025604a85bb8716450204ac45108060cfc6f9909d215602545998b31133e385c5218b551e5e247c6068fef105e20645c0919e812b37cc228845312823bec43885bb115e02522ddc8710a9e44fc67e454f90ee21c4855833f213a114420187ad16aa2c3c58a8e1713423cbc48f8fef105e22c44d9907d098f280c01d90a6815f417c01b906708060cfc382854f07160e245bd8bc7181a30d40df84c7128a2ccc5988aa11c2e290c797891f24b60f6c1ee8815105e20a440c828302ae26c44d78d3913a6276c50885bb233202bc40685fb0c5e20442e58a2b099a07544f9828d0eda0b7445345bb9542180c0978131145603940ea862f099a263a263c54f071630345e38b7b098e48ec67544c788a2153c1c58389186a30345e38c0f16f60e04201833f19d617ec2638b3316622cd45508e1714863d2c797891f24b61d0c35486a7103221dc4cd89b713c2286430d869b06be0cfc12781e304960a3445f83e10b5a02bc31744c78bf60cfc4a08efb10e221dc26380c1018a048c4eb80570a461d0c5928aa1145618bc26685ba8e873cbc92d91f6898f46ec201833f231a0d7c0f181ed23ee3cbc5928a97145618842638742a3ef1aa4353907ca3c31a7c350907ca24b24143f2454f88060cfc6f9835b0a9e25145998b31133e385c5aa8f2f0c3633aa2a7d12b224a180c457854f16662cc44cf8e1716aa3cbc5c0c69b19d522be6068bed16aa1a6c900454f928221dc6ef81e321560cfc201835b213a2e048dd88af16aa33ac88480c50d3641f44c88f2f0a9e470e58f8a610ce922be4a088772376284c4388efb08a2114c19f840306b642745878b151c2e2994797891f0e8613347f7869f115e46748fb512588a242ac19f909d080644945998b31133e385c5218b551e5e247c6068ceb0d521a9c40c919ea24b1144229912b12823bec8928871012944ae5e390d18c7e2e9a04acddf03c642ac606809516aa087458790d1140144964a088771df611442298ddf03c642ac19f840306b642748dd90d1161e2d546759109247a43f4797911d94922caa868c33f08060d6c70b8a431e5e3fbc87e4df388060cfc5188e07148237fc5958b19128a250477d8f2f123e496c5aa886b10ee34e440a882f16f62f1c606907d02ae470a04ac095013230343d68b551be60962867c1310252033a833cd3f17862ddc604838b24d633ec67490671462381c6ff8b2b163225144a08f2f121a1aa4353879b2436494a833c38b08060cfc1ad9233018230cc0df8c8d1d930e8c868406b933e243201bc03700d6419a3fcc1bf0e5119be1c28ec880d700dc19f905f00d619bc8678bcb18223504661844b07ee0e0c3fc50cfa23a25cc36283cb219e44b419f86dd0db61b4c65a8baf17ea112c1fb838324ee297452d8a59146a290c6ff8a9906b642ac1ee91c91286078c0a98d7310de43f288ec9730d8a0f2c8678d0b0da64492867c6af0e5224c449a817105b210ea337c66f21253dae29984d309e53ab66b991bb1e9919be90c8981067e23ec756866e9e7f1e8c1624e719ce21b7a337c0a30d8a2d446438f3f135a1e8c645886f0e66205c162866f158d3cfe0518b5119061abc75289350e4a167c5664ead8d8a177c4c088fb01462d445894b79a0c2250a035c03700d62de228dc4d70b8e146a751c6b912692de690c911d03af0e0c943406b806e417c5bc909323c201ac75181d722562ccc7b781d711f6425464382c583da3cfa0ebc9812236028c4d6406b930201ac89580a3166a3d2c5998a3523c2260419f81d70cce) (ReplayFast.packedGroup 6 0x154c82f831f147233b45f78b611962338c428927313af25dc49d8f89066212ec38f88e711d621ac3c48f62916f32446618c37130642ca456c33111cd0c7e1c5844b088e0fd45d38b5f063e267c48687890f621e6c5f788ad198e3394081864d0be2014c73c8cdc916312ec46c872e863f0fd42258447063e22b66768c2518fe32c44bb90b28fff06fc25c431f87160c7c486879b21b90c7e599894115ca2ac41e783d107fe1004228845311560cfc586831f115a46ec83e89c515ea47c4476860b0c1226440f189b9217622242a887ff0b2219e2456cb33128221ac55883d107ea22046768ce712ee2104862431f8c9a33b45f78b6119be33744bb86e12261087610e831f04a51ebe4bb89348aa700dc2a947438b7e0f6a335cdb706b516fe0e582b30519154e61e88fb1f6d14b60718c4684ab0d7c89783e0849f1e7c62641d5988a18fc8a641cd839a07ca0b2c649188d025631f8c46806f00dc82f8095049e48640b28e512312154c201833f03aa07b43d18829123e2c947b78a350eb2094630e835e83ab09441c485531216100c19f8705222216fc5928b27163e282c7a58a411bfe0f6c1ee91c9128638c40c4886f10e245ec6b989bb137e1b4c2fe8a13154e280c51581d5051a08740f48831062a19943d782550a5a23022dfd1110aa6100c19f87051e5e247c92d866b0d4e1aa440c899b00ce26c44d789e1152244b436e86db0bf635cc43c830f23922ccc5988b35180e28ac5218f4b07b60f742df82e7026a003c4f98797117e1ddc280804e8aa739442a991110e0a1d0c598921f12851d0e201833f1c2e290c797891f24b619ac1ee882f0b77055c8cc42518aa609447288403067e22b43a182511ca222c451885ba91633cbc354925b0d4e26dc50c8403123e206434d833f148237fc5cc83db2392002414645bb84a216ec79748ad80fa01e403f86d72269094672882510aa7154c47b8c008aa71e5c438902d24d90946201833f0e0a09442a98743964a2c7c51a8a411bfe377c85583db07ba47244a181e3031221bc1468a19222202022a9cdf1174e19aa128c6d71c623a446f84165849e4864835833f08061d0c5928a3524522c7c6ff8a41164e3d2c59488ad071211444858705222246248b88251105e20c440c855311621b5c8dd907d1426032c90e812902c922c6382890b115a1d0c5928b271e962c7c5208dff222246241288831105e0cfc2018a35245224fc89686db1162369a2a9c6c50aa5094619f8403146a48a41c4893f08a2114c12885b1237626ec5458aa711621b4c45b804f0f5e3e7c915824b0a1226c245bc5d90cc922c62298451138a2af44df833f080628d4914893f247e46ec54b86df0bf628ac89f8587116218848878741018a2652458c065214d22b649f84511216100c19f87051ca244448c48743164a2c9c58f8a351e9629046ff92332212377c1ad90ab03c603144569117105e206483e86d7233d22b622884530b6246ec4dd907d13222a9c2ec910f0cca1b4c87e4743a312444472887430db644b22a9c693223226043fc44cd948a2ccc4eb424f88060cfc3829219049e25145998b31146a301c70b8a4324523cbc48f925b07b60f7441788291032055c8c4899b136e26c44d789e114322a3488884cd0d36154c2df828d21aa01ec43c82e7145604d400789f30f2e1ddc7568529009d16fe51a81e303aa0d7c30a8a2a8aa701f403f922f026913368888157231226bc603833f0e0a41ec8cc879710e24934266424fa432093c58f8dff243e2502127c45108060cfc797891f24b620bc40c91111ca2462412786a123c226dc4d7887714322504913907b16662cc46038a43249a0a341f084cd826219b44c784c78e7628aa127c403123e46247289111103220bc92d8f2f098e1144229824f0d5247dc91d899b136e278450c887712822cd47a58b3114862ccc603833f244e41ec926828d07c204d4062835f047e092c3bb85ad117d093e8c48e5122220cfc382919902c2055c913907b10e225045998b31146a301c521835f249a0f848ec824b047e093c43b894116662cd46038f4b117e16b43bb907a898f11442298403067e44447289189098e2c9458f8a35148229846ff8ddf06b642ac4a08efb03c621dc6b98a13051a0f840a980a9136243f44c8869f214646c2263c403123e20644178f2f24b639448888451067e131c83e899b136626dc43b89cf140628644a08b3316622cd45058a351486377c1ad919f03c6467434d8995019e18242a98a2b099a1cec2df821d116622dc0838258898f1144229833f1fde055c51b8a31134229046ff83e1128221c443b88b1115a2dc41468a19142a131c0404b7183c6073c1294095806e417c04a89d316e22e546f98c8f1e9a274c5b88c8f181a2f1c3628403120e33f436e86db20ce2c7c6ff894322f633aa833d27f071230d40df8c0d178e2dec201833f1e5e247c92d8693105e1c9c2ea8ceb0d52266c4d889e11ae63ab48e4824f16662cc451a8a4306be44bc1ee4df3972a274c5b88c0d178e2dec201833f1be61b5c36c866b164a2c7c51a8a411bfe377c85583db2392250c0f191d68cd71b6436b8403067e3cbc92d866b0d3e1a841ee89b1149235cc59c91c89be7274c5b88c0d178e2dec6f98b1f173233aa6f9c9d316e230345e38b7b08060cfc3828f2f123e37c441786a91732)))) (q (q (q (ReplayFast.packedGroup 6 0xbb41718eff1e4e22ea5b0c3af1ce92d160cd80f8947316e430bc18f1ae516de061834306b5153e3e980510a8d133e69e8d35063f1ce46c942578eba1d7c2d3421d8f4e2432051c6c50e4900ce00e801f008900c62a9905f079600c448c821d087a260c201844701460c7c12b8a390066323a12bc31f0aa6417c1e580311232087421e89830146100c2238c870067095c0198b6084af0c7c018855320be095c2db431f8aa6417c1e580311232087421e89830146111c18f84cf191e00cc61a44cf863e154c82f83cb0062246410e843d1306111c2678617174a195463e854f1845185e1c5855320be0f2c48c843d1306028c2f887cb181e2c9458f899f1bfe24343cd863f0c2e06fc397872d02f21b14221894110aa421a30bc053185e39e461344cf863e154c82f83cb0062246410e843d1306111c2678ba50c2d264e0df81228c2f10f463f8c250a9f0e8c0df84bd02460b440ba8442899f154c82f83cb123210f44c185f118fe30941d181bf097a1cbc168817908850c7e2a9905f079600c448c821d087a260c0518403067e040c02984cf0cb248cc7038b2b063e2e52267c4cf19d5145e36b8e6a899f0f2c0188919043a10f426786610c9a31f44838cc8899f154c82f89830146040c02983890be21f2c2a4831f164a267c486879b0c9a339428b8cdc863f100c2a9905f1e5e247c34988151325087610e80310806112c223855320be0c7c12b854f1472133a2a7ccb91306185a12bc40308961144455833f0cb248cc5bd8bc7181a323c6608d271462381c12b89831bfe2cac2f88f2f123e1a4c35386a9106a1c9483e86c523010c7e10e844b088e154c82f8b99063e133e660898316e10c7e22584470aa6417c18f8655195e260c5a2431f871600c4225845108a60c7c7c8854f0d363cbc592899f099d153e5ab8b9f17ca0e2c8b684cf921a1e6c905431f871600c4201845108a6111c2a9833f20be303c5928b1f146a29846ff92291bbe0d6c2a781e11306028c3e585f10eca2f1418f886102e61ac425c872d0d8a250460983a3172e2f742678c8298272e345e984cf1851303e82f85531306028c2f884031e5e247c34988150e5e06fc02989929733087401884030896154c19f905f020619649198c0f1982381c0298b2b1e5e247c349881513262e5632b8cd696c330d46168a39871628e210ec44b1962154c82f89830062100c2258447043a16dc30b8b6114722dc22dbc03108060e242db42578712100c19f8a371462381c4d08a4116562c64797891f0b222e545bd8c0d19ae349c02681ed1dba1ea441a825704b6495c5108a23142226c40ab926307c12e562018a3916da333a2dbcceb1472338a10ec55320be260c223821d0b6d2dc664790b318692db63d8890c96c30e041c584b9037e30d25a2cc7d2166308a2dbd0f518fd08765b0905f0aa6260c051810300a600c4201821d1c0e2cac797891f0d2620544c985b693af19843258cfc9327260c05185f10f96152439788eb11c21d942e781b706560cc400e8208843b417c2a983890062100c19f8ddf24520d6c0f081e3018608742db48b78c9a33222dbd01119d508764c180a308a6111c2f887cb17da2e9c3b28815107e218418f821d123e339c35881bd0d262c9458f8cdf0e5a28ac5308dff0d8a1cfc33a89410b6e439a10ecba717da260c0518447102a20fc430831f123e339c35881bd163e337c3968dff0c121b144c88941110246ea018c55320be00c4849906b043a4462458c35d1c0a468210ec97d11ee028c19f88fb16a2322475589ad20ba322c2fe8ded0da644b202bc6d7128100d63698cf48063112c2238553067e417c01a803116fa303c6a28cc112ee015c1fa8acd0d6e17bc42b87250e5e1b1425581bf11ce30d44358e8d2465015e6478977216630d40648389181e2df475589ad1a1a34e42fe89d71a4e07b48aa40318896111c1e5821d0cb200c46098c91198630dc4c18033837e0e8c25e82d1088605e40ba872f024617c402b403187160fd432c8a39089600cc4bb80a319722db46168433006206fc7c483ff8bde1cba019c97701460cfc1c583f50cb2112c1e588511bd21adc3578179006232d421d85fd05960b5487b8cbb0f36243458783ff197a43e4408880d0b96135475b4031959a00c40198b51168a06fc1d18122843b0e2c2258447043a28e432c88b712ee275c30bccb9190e42cc61643ff946629941ac873903c243dc65d421d8896111c10e8659116d0c7e4c1861710c10876455845108960ffc10e831e8c2f06f4458421d87160cfc3a281ed0f4e24345878b15161a390c51989a1213a0d7488980c50c2e264c5328a0114461cdc398821c863f25dc051844b063e1b144eb8cb916da177c8b44b67866212ea18fc38b063e24343cd91a913af25dc72b431f92ee0f442258447161e298c49a86930d5e10046828851063d10062fe8676863f32d45b389d6806b33ac225855320be0e2c18f86c519da2fbc5b08cb10bbe394c01a8a391626338a01acced07160fd420083ff079e00d467187a7121a2c3c5718977089632c45b08bef16be2e9c5f6893f1d5626b466f8ce70dae43cc83e403592ee112c6588b6117de2d7c5d38bed0716114c22380351d52339c66f893b0dae3e2419884bb0e3e23ac3c487b5121a4304672431f97da0c7a4f9cb0f12190c7e1c5844b088e) (ReplayFast.packedGroup 6 0x394e00a8e529d5300547544b13802a2c4a566c01515993aae00a8eaa9b4700546d14dc3802a370a6e9c0151ba501ce00a80729b0700546c14d9f802a367a959c17902da0fba958c6d312814abe2ca8574a55b0b4419c52a982d6052a821c6391211390616482a495132a244ba8aeb12f64a72544c0151c8210c404492a915120eb419b82d312652a262188e2d002a2a241b4817720860362954c431126a005421892ad15124aa48008e41126638742d2886305ae0d9a956c3b1075e2bac55d92ab8cb22c12954c01508622a24036929f097e0ec41d78aeb157638b47c4865f15e14a7e21881731269390621889791c8221644994e4192f210c47208934a53305bc25d4e41802a39041d68a8912f210c44998e5310a205dc105836ca47f05b40a64e4192f210c47208333066224cc428820b06cd390600a89790862390425f46178b5e185a552caa512022c02552c0151512360c21c92a315d6211c4208027253e2c0c91f8aaf15be2c046b38aa510e24a6291fc38107260da406b8aba954b00545808adf1512360c94f8b03161a37fc552923ea54f05dc952c36906da0ed410552a391f62c0294fc439253e2bac1d88975126a4a860bb8368a53f2a244d6929d882e2bc24d6c01513592a9600a8a891e822aa4213929d108e213c6c1929f129249cc3628aa502820fc44038da30d194a7e00a8427008e01142238e25160205a41bf836d0736082a94ec01501123fe46c78942a5371b742278948924f259c4984253881a249a0f2c73103d6079489e825283cb375c58e81e484a742ec6b98253057a26c289ec217227a1dca4d6c97b135907ae0f581e583ca362294cc90515654a5e0f3834106b948d61d0837e9bbf48d46ef5295913a44c2949c6d31df5231e463872aa52310240f78360832304bc2248190a51f0cfc58d528d8db22512945c6db1cd54a1e2428026a42308cc1829210a50712e425a88dd13094a0643d8942a4fb0c2c47252778bd2238293ac44f143549ce3698944a2371cec39e899496fb1a1c0c1c5d1101506060c081831289005600a911b16f949a618c840d1f3d499670b8a5aa4c70e8c930c1bf09692d461a18a64802b2d444838014a4b3063c52952578d262472929c1b70e4d490e43688baa47f241c583523d87360daa91cc2ed247148ee0e881c906b148e6170848aa45f109c1b6522d8d0a203a914c69b124142a620490a8a44f10241ac92218572122a90fc65115d5487615083f2a43718cc2a1521793f207ca909c5b90ee1484617e880ca41b0c1c23f4da185423682905c6930e514806206848aa3f70a9c1f8517f83d245fa883c40b220d47de4378942a3e325147188e70a3b3190458251d792fe1f5448b51b1a462247a8d4c8811375467e2d8804ea33b20cc877918d8b1a24728c0c0a9026545f620992588bb3176450d517b824a0fb274ec9791d392d96353891c892b0dac24a836c898b13142ad4a4b9e620fb220bc6511609005600a8b648033266c5258416802f1bec34340158032005c00a91778c7e2c12162c7a3058945c61de8118a2db287c586516b88420faa8b4c8b90a521dc28aac2fb066d3fce2298ff282b712440ad848aa29b0c9c184513f81e60dfa89ac22508c20dfa898c2a1101944be0df84bca25b1e9c0f68ef99df2243288cc9f503e11cd639a8737131d22c60f688b0a22f21c47cf51138a023c6287ec4e321f313746c450f5943e2c7a875c5c90d1d439e0cc81c4a0870da41b38933126a035c16b90429e7707bc79d50c59096212403950c180de01b443350b38faa152a857c5030a0a35d2855c437087201ca6edc933126210dc21c8dda9d2f24cc498876502f23a5a853ccdb0c7a33ba851c64b187142763208c38a10f2c9448f50678be215227dbc4d30a413b5676a8c389edb17c43974f4d90d6238a76aced51a013c9e1f683f30596111278ac3ed05960fca76ac64119dd3ade0648cee9d5b22e46fd890c9d1b064c3934e7985ce073c1454e5787da0fc417f8ff89ca308143b24df386321eb445f4da7881a0e0c0f68da69be31e8c399886f0ea237a67ca8db79c862be2162c7331daa0b126d3cf6f146a1d4c6c9c8ef06b1304e4a38b2d1f29303e0cc81c097f73b543a84b7197f6007400d8af08a4f1cdc1a08a2a8a4b104c41a891e89bf1cdc1a08a64890b20a4398878b10e214944a18941031e2dc426f87711d123db456a8c07005e16347218e1715f6375c48f926d117222ec0b182bf136e26bc2d88485144e26ec18d803f04963e0c8888bc689bf21c429289410f161cc441484df0b72149c57d8af91ede385c3a8891d0986303c53886290a0d303e2c68a6b0c3213925ccc0411731149e4388525128216e426f804112862dc40c7878b0e6220a493688b9137627145458a750a4e1d446d78b27123a2f162c48709009d149e2dc84c30b0e141c365804e8a4b21c43c5873110522ccc5988b351ede301c70b8f4b1bae1d446fa8eff1e2a247448f926d11760afc0e4858d05c2058c4d889b7144627ec18d8d7903e1137e438878b0e6220a426f894116662cd47b78f4b0a4a1d4226fc8710f161cc441484df24da2bec7b785270ea1137e438878b1052137c29488b889bf0104438878b0e6220a457d8af915ee3dbc70b8dff1bae1d446fa891d123e250c15f84df02c62dc45ccc9b114712dc6438878b1052)) (q (ReplayFast.packedGroup 6 0x4f9617f82a4a7c701a435986b521564002964c069259224c283ac06912ea41d29f0c06910a23e6c74b53df8f42318a81ac3bb206915be012856f054d4f76034856b00e61ac409d868aa7b707e4826538383364e0a9ecc72911aa1c9a9ebc16f03814f560ce868aa7a705041f853d1853620329e7c78d18d94f3643d8c6ea7971f649ba53c980a24bfa9cdc1a527354f1e39c87faa78b06fc39653c39cf228444d751818cf619d40c49180a7831f6447553bf80a2150a9dec32511cd4eee19884bea773068405f5337a66e4ede034827100a54ed61df9018a76703a404353b18bea1c929d7c48518e14eb61638334a75701a438c81bd2006239a9d4cf411d224c7a9d3c22304f94e36270938ca74b2994598894a9e3f3c7c60b53a38b9a391a9d0c2d507d54e7e0e9828ca72b4e54310418b8dba25140c5862ea73b1404744c87b1d11366e03485730ad605040a480731b3602229cdc6e317b54e6698f93979d22483a9cac64101992f363998bcca72701a43ea85f123ae1c941de83bb00a64e46859854909a637529c7c4e10a024e363c78e88a7171f542a05389a1ea24729c3c1a108ed4e16348868702da052a9c1c0bd029500ce034801b0065021639880849fc73f8c670869b1a054e062e085930bed4dfe21f86910d0e05b42d086c2a2e745cc78c537d80d2007400f801b15fd4dee29093798a8e15242cd84f6a6ef0144140537580a209fa9b9c3051e75440e3298c269e7701a48814a4f881a293a018c34b006100de11d80369be3205c6f84553927a154a5e8c7e917a122964118f3a914701a40b480728d7f228c04888a48d771aec03786be949f10545274031847600c201bc93d006d4bde4148f9e83d700b40f550af808242ba2a9c34b0aa53fde41f8ff6a17700fc85d45618ac24bda896c38b2259432e5b790caa5d71ccc97550a9870642a28bcc7a322f12c763c88b1ca09317448244ef58e723bd28dcc79123714dc63ca91128f431ccc3d046178136185a51cc041147144d61d09134a6df23d48a95187856e461a8adc2fd22b54c962e393249c83076c7204b45817a2d129b6c069003a006c00f8ab2a6d701a400e801b003e2c0a723c0691c8d440e00e9102a6d308243b5536783c2136c3b35365888e250a9b1c02103fe3e029b0c38106cd4d7e061835c97df47145f7535d9ee61a1a9adcb2307d54d663bd880ca6af1b2c77d51b1880646c29aac6cd1cd54d4e1d9836aa6a3100c48f4e0d840a38329a7ce171af14d360ed820aa697030408d53499c8a150a843c2a31019369e2068da7210d4d1e6d78b1512194d1601080daa68702f434542e3891a124c171831ca6831cdc0e48752a67f221c4a182ed26614cf60a5868aa6773c8c4a153398d46247299bd0b31f6e152299ac2bd0586124a999c2bb06394cc63988772a65f08440ef532d903e1ccc76e875307ea07841b3532b87220872994c82d135d40b6437902d1f294c9e140827f03b2083a992c4d70a394c8e420893097df21e445f406980d22fba7a9c15d09192fce350869f13612f7e010814a813f104404ec6a9124101a60348f528107136c310406997e601a41db88f911f6020a034c06907562f7a034c09f013a01a4990c123024202e406d4ddb8622376a782c675123a153440a880a97e73c145f94f0b83fe0db2783cb3312812fce5f98f071e154c7e1fe891ea63b03641b6531b8b5e16f445c531990de3d0298bc1e11bad4c562b98686a62715343434edf884e3b7a988c36b01723e02987c2bd09154c360a483f0a617207c3a94beb90522faa932c69b12393b3e932848c8f431e84767530982921a3a983cf850d464c1657c8e171e694c0e301906124e54c067e482308107027c04e808325fd47361a091cca5ff048c09080b902014bf640a88e4a5f715247db854aa5f3281410d52f7909213b440585cf09b14bd622c92f302d235f2979c39906d14bc61fe8c78a5df0ccc4714ec58f5207b47628b3ea5db109c1f552eb902e1fea974cb39134a122a973c02301b14b961518810a5bb0dac1b3817525b94b8e1b392e18846109403952df86d60d9c3b2876902ea168c96ec2d900e5366e40182d71b36398a6cbc2a11b2d4b6e15083eb060e203296cc3f10d0a20428e2c2e323894b5e48e8921105e101c4d752d587da0fcc0bc82cb00e54b4e1da83b700a54b465178b369bf70c645aa8dfb11753b3e40b8ecea59f16940bc8072a19b182486652cda5961ae47c48e53085224ca82dc67d0cea061c0ab905aa59724d4498842b1ca54b266c1843912694b1e7b78a351b261d52962c5f10e493ba64198ee8949f100c2098455149e26ba961cbdf003a006c00f8b00a58325e419988eaa57f250c718818105ca35ca95ec5f113061cba95dc02f005a1d625a1cb4317a626da95cc06715de20da95bc7471b254ad66b38db91b4943ae875868a97ab2f5400e801f00362aea6edc3171435005600a8ddaa15700548554033802a00ca70ec0151c39431600a90c4a00300548004e97802a3a5a23dc01508f5459600a9164a0eb005483a4ea5802a3a92881c015220541b600a906ca0a700548294089802a02225dcc0151771412e00a904a810f00540434045802a0112045c0150115011e00a8046809300540244861802a21827c4c0151f11398e00a8e62a00700548014f81802a3e0275ac0151d69) (ReplayFast.packedGroup 6 0x1b1497284470d1e0fa41bc81e1042239a447d8c91173a425c4a28b331ede1d6464343798122077c1bc8236a9df445484b54e3865a1f923bed4e30ebe531c3be86f30b9253c4a77868ea9e31a3c3bf83e903bd1df6a71875f298e53ac3be87b90d1653be48483e906f2077aa76d2e50d7e174a3bed4eb0ebe531c01284f10f021654972868d0d7e0fa43be81dea9d71d7c0488025120e1a1c34589030ac60fa427881df0fa608daa74ccfd0d96346aa73cd3718a6349469f8c710e6644b2a72ce610ea1538e21f94daa9c324e449884211315537e2428d14a9bb1b2c68954db8d0e536637994d78dc6352aa6ac6a31a25534e1b3836d07660362a68cd411a92351469d89371a51533e6718cef19ce33a449b8ceaa99b33f467a8cfb1b4a33e2a63c6f9299a23d4a635103a206533c612864719c1533e31d86411855440e679910319b953363438563283e24e2a63d4c70ebe1be4236809111fa53343e9823703be0fa434554cd804a13c42ca8686a9973194639864918c1532663e8c8d191632247c28c848f031d7c01284f10b2a166c34685d307d2147c3c081dea98f1be44a888fd0fba14ec392937ea98b35046618d3b1a520e1c95a54c3885601caa60c59b09e152fe3248b06a97b0aec8cc54bb8b124662955c17302ee007c00d80430066046c9558bd4a973050447c868b0dc21bdc20bc01b16e2465400d8416a50f4a1c557504b80e615ac82553d3a5c24f4aa5bc1a103360fcaa5ac19b017a0402a59cd330d36341aa58c06f00e2110aa57c983278952b63c693311bfa2432a55c6511a3d52a6328863f1a3e1b846804ea3903221b439c87930ee21ff45718ad4962725ec7518b1290ff085c43f8772a8eb0074a3a43ff93060ffaa53c59b0b421cba8b9c73922e5529619394a388c212f2a50c3330f8209faa4fc88f112200caa4ec8e711c20bd416387cd0669526e27485452933164c26c549780e610b4a2453a783ee4e9aa4ac4071249524e1a38a1ea92308041b75077825241da856c3912159523e79f88171bd152362019351223a0f72a45c0f329130e8c1bf548788063f92a42c05504ed520e112837ea9030c9c13b547f8cb21954611547d881a1232a3dc5f50e5d51e617c88e6a8ef153433a542d926250b43d754758036007c56f54738ba20694183801ca8e323a447082d3066951be4fc89b2a8db2184472546b8ae64fa2a34c3191f3d519e00f801b003a2c1aa32c7ad189d518e13f827d059e0ce2a30cccf19b23b74669545f859e0cdaa2ece191419516e1b583691682095c2165459974a0482a2bc20725ba1daaa2ac5130c71514e5d2811ea7bb1b9c9ee545191220ca4472544f837e0472a26c2f7066d402e2d28975201612ec0b98d8500e5402e2d282d3201601caa25c3bb096e12e4196817300e546a644191a8a893035c1b4514b8c7e452aa23c8dd11a20b6a216c42f085a01caa22c5a300e5510e3458687028215ac03951db881a29745928b33240212346bc8ecb057a4afc0ae91daa417103452e8b25091a3b2c0d4920aa8830eac1d48052a87f10a47ff543d87364b72a1dcc1d072631ea607c72f181e1c92a1cc7ad1d5950de2188367126638b416b85a510c550d60fc8768a86721ec7ad8eeea86307dc1b3542f926a24c4a16c857215550ae59f87311c4547865998b3115c628ac1e987fc97e72c3c5868e171bfe47245f991e110ee015a8f0c45324b647844dd92d697e72c346ff91c9161e385c92d89451c621b644dd8d7317e64b5aa14c0530a85509e14f801ca2db1ce48b65137889644da116c22d04421f92a12c8db0e51508e1f8819d0299508620f841d00e5507e215842900e550762a88a1aa837259496552cd92ee4b32a0cc7331dba207c6e45417988e1e9c67a5415988e0e446594af3928638c4579530f85864c3a910c2bf2441504e14b83eaa82324347008f40a81f0e041b59056a81b223c448801aa817202c4088301111e465a967d2cf189a1e6c69052cf8f1a1e9c627406980d24b3a969c06925a54b5603492d4a5bb01a496e52e380d24b8a966c06925994b2e03492caa5bf01a496f49ad80d226b200ac069002942ae03490aa9c3b01a470e4b7580d22dd2862c0692189400603490009d2f01a474b447b80d211ea8b2c06922c93a960348ea4a0db01a4836505380d2414a825c06920950076034801c803701a400d401f80d2007a430c06910c13e260348f889cc701a4731500380d2400a75ac0691d69394e0348e529d5301a47544b1380d22c4a566c06915993aae0348eaa9b4701a46d14dc380d2370a6e9c0691ba5014e034805280ab01a402a407380d201ca6c1c0691b05367e0348d9ea8130b0c00c523f87e20fac0ce923ea80f1e340f78dd705860d62a02c7bf112614543c354038e621e343a85401870e35a28b6d16d1ad1049e4d98127137d4c2e399930aa7ff0b5410753fd80d242ac49993fb85ae0db28cac069003e46529fcc99113620d0485453f780d2081472887690b464b729fad14f27e718fc68053f18e521cb42ce85f4a5c301a497049cb939627aa9f7c6a3182d4fb60348d831019231e034842b08520f940398da30ad61a32462c8c5118d465e034801f232d473e8e78c84a01306948044ef98f3e3be29f5c0690036007c55253e99022202c18082a4955301a400e801b003e2aa29f3c95b1015))) (q (q (ReplayFast.packedGroup 6 0x25145998b311ede385cad48b9d2a5156a66948d3b25123502ad3cb9d123d56966778cdb0c9e347aad1c4851a7d568667686511a39567e676959d8c7e33faacdce1f1a9156667308f7720b2543c4868b0f161a390c5198dff128653eca8e8cab18ea330c59f8c56ab2f13d427c802316d1565629d859b09f1564e3288d12ab23166c473558fa296338aac6c63f19cd562e03780710881561e29984d309e956167bb87892b0a1f5cac38d291a9234ec6a08945102e5392ac3cb9d2b0e25145998b311ede385c3a8891f2b1332e42068c6aab0f34ac63b8d43198a387c6b78d7aab0b32446498945190e2ccc7b7951cab0307ec16d4e299c5256046a44e29a87655d4aaa8b0d1c52387aac1cb33133e5452ac0ce2f2ae955fe66c864919fd549618c8cb8a8e74bdc2308c92a65f336c3248d009b332e74a398d2885530aa401295251b321d7c997957d003a051c0d286891ee615ac15184f1101a1ee43e588a6aafb0c0cab9c29d03bd4cbe237847100393666a9282a9004a111c26d878909ee10fc27a806f00e2166c972853f0d0e069400e8e47053a116c23784692ae636643ed87d52af639a4997557b8d8a55967bb8c93190e25145998f6f0ea22e74a39cd3b102e35026ccc1a5003a11a417c846f08b60a7472386c525ca008422387891b3239a406d81df03c2084413687d928e6040408f94cf19265594aba957999fa55de3208c34aaeb50ec48655659eee2c3c5868e431bfe1d54a7d8948a8e71b84347898b07ca24ea6ccd2e51eee1b1422387891cc236643ec94cf192625145998f6f133e2434328863f0702533413b86e103c2557c6894d99888e4b94a398d992ab5541e6a48d2b2a0e5592ab9c29d0d8a1e243df87c30f8e533c48181df03c255cc4a28b331ede533431f8d3f1a4e315469c8df1198155ce6958d3d1a8e1cccaaf554f9eee321c3aa9573158e34ecaa78d32aae71d545638dff2ae655646275573890a4a0469b55599a5e34b46f88cbaaaaf39847bb95590eaa2b1c6d78dff1bba2c54ab289452ae2555c3148ce71dea3392ab8cc47265632caab2cc5926563312a92c2a92aca1d7ca928f732ace00740d2956727aa0072ab7c94512861df443894f0aadb32a464c95698cb2307aab3c30705fe2032a92d5252ad20694ab3556b806e31caab4c6890276559e00e8e4705fe077aab2c02509ee10fc0379524a5ef31646a48d2b1a6a32b469e8cc51a860c6443683fd25ed558e7bb8e612abe5562ab0c98311cd557e3628755158e37fc4a2955da95233ba730ce611a8d556e7bb86c50f121f7c47389890dc255643aa8ac71b5e37fc58a894518b233149958d46aab3338c67a8d2b2aaf18fc7305555958e36bc6ff8b15128a24346a35525aa4a554e0d2819d0d1154960109524aaa305a40a546439ab2335c67e86431a35553e6ff9280aa9b07dc0ef554b9a9234eca198d329cdf0cfc7375527973a4d4461f90ef1941536e6368c6518de4dc4630437983be240411b42a986f2024404780252a4e1d7ca6d85630ae217042e4923709e21ee43e982a9090211f448395499a961c942518726aa8f313c6518cbb211e31b2aa2c36706da0e749eb5541aa7e550c31f8c4719fe33dc67c95411965550e6988c55198234e46a29541863221b440c8f9eaa7f075c69f553d823e04840b780daaa771ce43b942a9920208dc154553999d217ec67d533d99ce1ce467242a98042077c154806d2679536ea93875f06f2023c012802129b648dc037814b0d1a54de371905eaa6b325c64d864b183d54ce673943319c954c65668938aa5f10b4a96c39906cd54ae64d85fb193154a63a8891d29ab5354671552786f2023c21f8021004a13dc037952582961a3aa91c43f0d1d54867bb8f6f180e1d54a8d551f9ede301ca8d951d9eee545aa8dcd2319ea348466795198a023bd2a8bc75517a231bc0f68c50aa2b415c4864bcd9a72349c5e68d44aa1f351c62c8d3d1a9234ac63b950d903e44b2730cd391a4e34c46a292811cc22f42a83cdb91c3d463e8c78d38a9f7348c43d8d208f0325b4392437986f200943c094eb8faa1f2427a4781a9b20de4a869515004a1f2c278859525ca166c3da875f088e1e24a75868d0f020fa443588cb03be1c9410992492a1e2b64a7d9506aa2b1f2c37c889729d61e02a86c379004a13dc21f84f500e2166c3df87d92a19544e69c9511a86634c2a87cb3512855436347868707ca1bcc37186f90ba2024449c950b08b22422a85c3352a13262447355079a2a34c43288ce4aa0b0244047836706da03645b0839d08fd540e3e894c6a8630ed4a1854f9a9f23362a80cf77173a3a246db911516663dbc60387511a4633d46909371199d53ce1da83669b6f347c66d8d3d1a6a387c6db8f849d132e746a18d2f1a6e349467d94f31d1153fe6a48cff0d963472a7ed4f1090a5376a6e8cf4a9e334543658cf68efb350c67d86cb1a310de63be8091004a0de43e7875f0f6e1f44278859529e153ee777877719a6140467c50a3a1463402a7cccff0c863472a7bcd431a5e50cc69b54f599b233fc3258c36a9e734bc2808cd4a147428c66d54f18d1e0fa4a63c8fb046e077a1bcc77d298e009426d878909ee10fc27a80710b3614cc3e187db06f253b284bcd411a9233fc69d8d291a3a205c3a88e6126ad3dde7bb8d230e7234821bcc6e30de6) (ReplayFast.packedGroup 6 0x578c9848d7f11f611fc7d08b01003e4e6c34786e30de62eb47e88913023e440ab06cf012501581e15489570ebe1264ae995c12c0e4e6cb0196012c172bac58296098c7e2c1ab03d39b0dc21bcc00f8416ac0b4a7457555d381220bfc17c8f7326121a3c04483e5028213b4ae95603803617249845601a9ae007aafcd5bf15d557be276837125c556fe58386491585559637286f51a954e6e6d895af0d0d1266ab2939b093224c2a43cca91a72351469f948718e54e6eadf95652b82255c3af8447273612040488f732bde1f243e8868f024a554424a95f8abff24843518ce71fca33a2983cd3d1a9233bc66d8d431a6a4c1c68f55f9abf257f662d95fb8aa631e2afcccad1a9231dcae4948d867e5232af7d5bf2b824e6c24080911ee655944ab875f088e1e24343868f0d8a554424a95ef2bba57d43dd89092bef1b8482f55f5aa2a55aaaeecb0f161a385c6ff8945195a57746a455cf99d634e4ae78d44a9935324ad055ef8d8a1e243e687b520be1b84af755f399d6335caf8c63d19f957be64995bb2b062512af6cd472bd7336caa4c65b1a3d4e6eadf95652b82255c3af82a9088e1e2423088fb120a241caa495eb0fa613bc3e5952f273557aeaf495caaa93552434355e99a961b8c00f801b22ef45dca33539b9a961b8c9cd94750aa62aa2ab5cca91a8e55ac62a55e7aa6e57967f68cc6aa933dcc2e09548abc7165426a84f0abc3328c4388ca6abbf32ac6a48c57006e31d2aeecd3d1a86521c63b55bf91fe23d44ae89510d0e3dcc2e087251a9556c6216836caacb57044ab875f088e1e24ad8847908fa02447b995650d8a56fc49889390d1e0fd40b581252aa2052c0118907121e0dc41b58f872b6e13c44a287d316662cc44cf8a432bb2576e82c890cabb332a4639833f07b9574e16d8072ab7f5704ad8847d01223dcc23c89570ebe111c3c488fb120a241c1b8868f024a55441b595b72b7e56ec82c87d32ba6532aaebd5371961575664d855318c9574ea9b95d1870e32c2ae7ccd71a3634c49838d3eab9b1b14aae9537193232c47b08c44aacb5704ad8956508f9572e6a38d3919ae33f469892810a023c0477a55c99a7a20646a155b192ba56c2ae3ccdd198e192c61255c59936193460f55c3996632bc65d9371197d57060478f732aa556feadb95bb121a2c3c586899f148637fc4a195b5279a56f45a98b9b17c2476c65555bd867e0fdc1ee55bb99d632a469c8cfd1a6231cc19f85fb2b731ce48309280ab6f558c6774e139c262d4aadaccbd250232eaad9ccef187219646a355b192021a2c343819d1ee6024423b55af9ee6135404555a59a02336c3248d469b6f35246db8d42a79b4f3463655859a4e34e46a28cd719fa34c49cec81f27395596048935caab734eca90c87b1a65547e1d98368a95314ec2cd85f29c5310f416d495792ae10fc714868f07ca24e2714ce2912ae0aa422384db0f1252a4a90951f29e61b14aad88f72ac9556e47d9520aaab193c679551f8552255c7149521295210fcaa99595088e136c3c487d50fae1ef427a84f9003e01c434386f30ba2082c362890f11ce0cd422c8fa11922324ca8f8b331289548621f95532a4253cca6c92c2aa4352a421f9553088e136c22c95210d0e1b14a6c9475003e006c8ca8ac5155e24dc013552189b61e24a7986c529b2007c00d936b232a13d43ec8bcd0722465aa79c43f0d0d52a621f95531aff11b46bf92c29c53255c21f95530552111c183845b08de0bfc17c84690d1e1a1c0a483e50282022449c8e28a513358c6474e29ab2a136c3c48e2909d201cc16d81e129e64a243e1957aa5131b14a6794a9251153ce3ea87bf0fb2556a714c6c50f1238a4aaa928911ee1e24ad287e12b0a2514a798b3303c25482ad2cd3d1a86566c6808d3519b62b1c6ee9370a513533c6499289128a2ccc7b794cd0c7e47d2aaac6c50dc2240cad24e298d8a1e24473890f13121b8438d8bcd1c521f046ab8e60aa6f18fca91c655199138a61c08ba525fe2e847148cc0979b5554acd89451666267c4868bcc92af255c21f95532a462da4a9b8686ab5b1a3c5b4c01f00362da427b4f819a5234ec399909692af3e044ab84991d49566624b872e8933126449c507992f2239a4abc43f0d0e3e044ab847911f6023421f8f810d0e255c23c86c505f20c1c0489595088e136c3c49079299e24144838f772513558c4a28b331ede533431f8d271a724a2469f55639a0218fc6a3552782d64e0a83cc8e712ee241c380495792ae24c27c0c08d087e0aa434795970d0e1b1422384db0f123e044ae907908c2549c3e19564aa4f0234acb853f0d8a0be418180912b2a111c26d8789299e52a438095992a4e1f7cab181e104ed549e04695970f8e136ca6884612aa2111c3c48b41192625145998b311ede267c70b95152a4e31caaccc49f2b59554605d9550a9531b14a688b9d0dc2240c7bb8e61295225145998f6f0ea2564a83cc43f0d0e2574046809120f211e421f868f2b2e14fc3439595130e241c380872f02ce07040a5938301760dc408f4f81811a565c29f82f9060e565426d88e70f7e1f643ea8f812ac2417a7c0c789088e255c73086c52b32541c4c4955b128a1b8438d81e11666267c48683812b5e04845a080bb1f0156be05e80fb2aa2048aad6c49d0e5d56ae6778cdb0c7a3402ad2cf772b4a)) (q (ReplayFast.packedGroup 6 0xf0c23b9387032e04845c2495d92a258f49f186c28933008c2b98498892b255c3af82a90b4212540d295dd09d62574afb87c90fa223e4a3986e30d62007c03982ff05f20b6cb3188fb085a11e2a39c1a528e5594e4ba8ea8ac93316463b9233187157de4ae89572bba13ac0128495034a0aa43af85a12cca57dcb248da30d5e1c04048847d055a3aa456684a105b5592601181a50d26111c3c4966d0fca594cb2484790902190c1d6842d05f21c4c38a84beacdb069482f966b8dc61c4c3889479003d5926349963d2c9159a6675966799ae193c68d55f7abee1252b32c95d12ae577427582a9092a1d7c2d087b50f76240cb2f81a5120a11e4b098481085a1c0417f82f905b657d6358807292bb257424a55dd892a069415489570ebe168426d8eb1246e1ee43e987cb12ba57746d186af228611e42408ea9159a128417f82daabbb1b1422387892c6e5774b20956b2bea18fcaae89072ba958de36286932ba6111c48483712a5e0d9c1b583f5018258dcb328ced0bf633fab32cf31163e37fc4a2964b27ea351aae9c6e12c7a1b0aae0c0892ba5125615495c10929598eb2095ab2baa18f464b855318c1592e673964b19dd594eae5964d2ca65944797966198e23cd4637565faad64cbcb2995d50aa6318cb2ec63d18c1596e4378ce8acb30db41b3839d01b1595e31e8cd6acab0ebc1b356539932325c31e8c9aac93572cb2480d9073a0d9cb268f312ca333b4b27ccd90c7a33fab26cb1f1bfe56ac8ea95372c974a04672564986d60db41c0890d161e2c3470b8dff1e6234ec69992811a9158f60bb963cac27023cb095647920e190a5b6ce0116d958561b8836a9f3b34e46a28d1b19ae34c469f94871f3a3e125f1d4db18e1125e69d8cd919fe34cc9b88d40892b255c3af82a90b421e2475892370a7e14cc29d87d30f96125c24a86af0d6a58546a544958b422f8c23c849502ee1b0c24e8e292c8b10b41b3449d893a127c396449588f21254714d5fd19252f8e2d08e2902ee1b0c03993d72a5e036c06e80b9037e2f8a9ebc9870e5a065c9eb847d06060bfc17c82db087a034cb21c1df011138a648385a11a961ac40398e2906e20dec24a811f2ad658fcb20cc9919de154c631563f8cb218fc6134e29930e1cb40cb81c108fa4f5417f82f91c5158f60bc836c892f168491b88ff1ee2125a6b8c9691d51125e2d0923711fe352c3588d711202125ab1dc3fd19814f164b793c4892f557caa886911ee6024423b896f0e5a06fc24e849706ce0372b1bd6372c7333b467f863f1a8958de4908b2516562a5c4d2862119d233ac62290ad196135c62d088ff1a961ac40398693120235c2b1acced2c6733fc3208c36ac6333a4b16c659186535c6aaf8c911ae211dc4b7872d037e58b4b17d57919d558b6640864d0c7e30926b8c2ff05f2119416d83f5087a35c4490961d16494f561ce836a9d2b174400f49579d2a0aa49ea867f12ae06946ea80252092007ab15c2cb102140e614c9039003958a688e83daac4f100c1fe8c5eac4b1cc45f55623817e021ab10d05917423302b0fcca1141a32e2b0ec99f2c3724346475479860e51e2b0cc42d06d1585e21692f2ac2b584448386391ee60684b09c0910901584631c93830d2158266cc891d164a3dbc3a88c86ab470074ad155c18046135424c4bad9b322eb2aafc08f033a3dcc34855599a4e35145f58d3e9d2b0aa47c08e94a8e71c0404888fb09013e06357905e9e230cc483c4e958552168427c853f1baa565421f8693088e136c3c48f1127aa069474a801f29b21b8c37987d50f863e046cc92d89d2b1b1434984470f122e743ea87db0f8651cc7bb95591a8256a474a8d32aab3366422392d8a34f313caac8d20973b1b142238789173a34a469d8d491a8a534439987bf0fb234cc62b9433179a08fcaaf4b9d85f20c1c04881a50d8a1a4c2238b9d0e021c4c4738d99299e24748d39562973b0be418386c50d26111c3c486e112061b0c0bb817325b239845e68b9d07021f6447381231312118482853d5855210fc6ea80230933126434852d99eee24745928b1f1ede37fcacd875129f6250a788c023093225743484bad9c86385c48e95a8893305b40ce814a85531264ae09567175a0aa4b0893d5034a580c78884ef0f9e13ac96c960a9e234f540d28bad09325704ab396032c220aa4af1880b0ba2007c5618f110cb54f5624c95c12ace1d7c5d682a9262a36c434393d5160a022c02280490ad648dc8ca86392c1158464ae8bad08e21264ae095670ebe0aa498a8db10d0e2c14045856b11fe48dc583863f2329583e970836ca5b3580c045890708fe52e4039829b083a4b62b03c29b12b62032ae0cbad093210fc40883e90d1d196e00d865a9e231f247884bad89322eb4ab382a92b820694824801f16e21f3c0d2801b003e574c24089072c15574e00d91950dea57a2ae0c499175a559c154931516e214cc3e793d5207a0114ad6c6392c1540f681e801a96e3578c5b884f09a9b4c54582875f0d0e1a2c2b595e3029648dc29d816715d61c9c6a64bad85522eb424c55a380362e2aaccc9812b31554e9208b329aff349c6a38d452b4634c25d6c43f2aa6255c5d690490d0d2eb621f95ac96e301c49f44957860e202a32dc08b15d6192432d94670dc22dc224cc2a912ae1d7c24c95d32b82581c3e887cf174a) (ReplayFast.packedGroup 6 0x557c463875f05520cec6d1842912b6007c35784eb09a6135474a9122867711dc46384eb0ebe105c5ce955f09a6135415485a10f1211c48ec86b100e60cec236846f2be6242401181010d6201cc22387890f762e944ab895b003e11fc371869107d20b6ca82849b2a7a25424adc2ff05f20b6a4abc6b1088e0f94970869101b654543628715023638bcb3b4951aa2a59dc5868dff12864754b1f965a88df1b8434883e907ca0b6c17c890329c611fa236c5a109aa134caaf84eb23b21ac4011844708d2241448395ef003e1afcae580db0dc60dc41bd85d30e3e0474b1f95e486771ac40118693088e1e24237846d08be59ec00f869107d20f9416d88fd067609d44a8895b11fe534c2e981012996036c38f811b25121254aba8b0f162a267c70b8ad912ae125a905cce70cb230c24abd20b12ad47ee40c8cbea3b3009422386c300da05040bc86911c7a1b14b3d95ed2cd225146a58b3512063d2ca644471918e1d7c20b8477173a557c26984d50552168423886b100e659ac891c69107d20f9416d88df2cc511c646382a90b42105c23b84d509a62e74aaf847109d60094361806d028205e43488e3d23b2116c00f8e958de6190a71ec46923f511c62378471003e170c2f4869102da1b0a463c41708ee231c5cec4d51022559c6b683e90d22069474a48c785525654463847709a6135420b955f173a368c3578429202e448c35f8d4b1c7a116c00f86f30ba538f66d184290d5e38f2891c46f003e1be42e98955126538f64c58932973b105c23b955f0552168427c853f2b2a231c26984d50d26111c26d87891b322e749bf86b100e65a0c8918f7725b22eb46998d411a922cc471e51238f125a0c34883e507d21f1c48289032246116c00f877b0ba5448e8af8447192611fc17c82db03c2448a8afcd271a721cccaac51239b325a1489187591b5e2c545939571123a457ab42d50712862ccc7b787592b1d5a0e237801f12b6174ab40cd992cfa59fe6718cf50c7e349ab3ec7511b5e390c5938af91176350460b8d36973b2e74b3dc46f0df2007ab36cf6f0eaa321a8ecc9892cda11fa463c47709aa105c15491d91b46231cb3cc29b1021231e8ec84170552368c35785a109f21f643df959508ee134c26a84db1d5610a423887892cf2231c6a55679888e0bfc17c846905b607846478f77248e321c3aa8ac71b5e37fc58a964b2b6a4cacb3ac6511895476615485a109f21efc20b847709aa134caca84710fb2008c34984db0f1259d49bf86910d620fa40398d8d23b159deb1f8ceeacc7511c16d9479119e555e2e9801ea3b30f941f491d908b252bcb318908a3b3111c73096771212555c8ec81e12cb159dea838f77088e241c4638c8705f20b6c0f08755158e36bc6ff8b15164e56d4648932b182e3142b3ac41708ee1354269959508e20aa42d084f90a7e136c0d28b9d2ace35b4447801e973b0694a6c8b9d003d11c62378471003e1be444b85d2ace71f343ec84f2ace3240c321555f834a557a9acc29b26b1447e88f8cf4acdf4a044128883219559b604894a928f159965878e432a39598e5a28638ac6f2044406857110d6250ca3a48c7920e11fc0d081a50c71125669c8cd71a6234fc67e8d451e6a3cac9b844778552105c2d084db0f123754758875f0a7e14cc29d87b90fa61f2c24a88c70d6201cc23b9615aace0a6ca39c80d10224c862b888a688ef1abc3588693088e11dcb0a8c8f19225454a398b0f161a385c6ff891d2c9657244a286c5093a58a40df9320ac53196460e5615888e116448391d92bef12646a251d9a0b224345878b0d1c2e37fcb25863f196631947658cfe88ef1abc97092e32c6e0db424e8371130e11dc1e448c78b424764afb95672072231cb0a85711b6a2042b0ad567121218e4b03c1a10065231e235845906760dec46386c3207e05040bb869107e202fc2b882a325562baaafbd143088e323ca8a8b0d1bfe3214328964aabbb322c40c8c8ca8e71264a8a8b0f161a385c6ff9661123a3b2cada95c8a3b31684b1e92e30d86005424f898a92bf368c2149164892b0aa46ea8eb10f961f4c3dc853b0ebe105c2d0878911fe12546a586b12c0e01ca463cda3118e0a6c16d44958b421a4c6a586e50d5e11b422f8447092a254439681a91922126482b9515161e2c6470b89a52cc251f44abccbd1e6a32fa24ccd3918aa34c469f8cc118e620644369268892b117c23692e125c60db41e4895108ef04543964417855216844ab875f092a559c23b9237082d11de01284992092069400f44178552105c24a89572ace1d7c2d08eb10a6614ec3dc87d30f9640e44af86b10d5e01cc23b890723b24f9eb20956b27af18fc9c3d5d51a014766a9793d72c2940e633f880b0ba2229a6b8c9071935257e75885330f72450c23bc4810342410a20bc495055211dc47a841692bb589cb148f2e88ef19fc4af880a882f12544ab875f05521684349878911fe126420b86b10d5e3ac429f853b0fa601ccab3895d120211dc0d0819708ce0f0c0909621192258745928b852c7e32647978c62970b32a47978c7288ef559c23b9039278a4f9c2b89467003647645ea495d9202257423b842d093a0d9a4aec19712a21cb220bc2a9092a126447f849512ae1d7c15485a11d6214fc3e9895d2ace16844808b8508ce35c4361816d0d2215c400e8416970b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5a3e345868f0df23dcab17c3db26bb061c09a42bd917e0af445c4fa3ac5e3606b1f8fa2828b0f841ee82e90519005e6c086fb082e5a349ae88fd011a023c3af80170d1616540c981452d1e021c40488ff129a0de43e985f50e56190ab4ec5010eed4d7637d808f26b95a3637d808f002e1a2c2ca8f73111a5a3ab41c40d19294fe69fc8d72a02705ac8094d819b561b9420b875f0f1223fc47e86870d16578caa8853f0a761f4c3e595050e4e25bc0b381c12706047c4808d8107860db41fa954118fd4a660ba9298ab830354ad84d819b025494277868b2b822534b4a880d2cf601ccb598470acf701b409f967781120a92ae2c1b9023557066c088ff05522584450801b003a3532a92d5e316e25b2400e54f38df257027d4c4b709760ee47d45483a8de07c27e7d5251899105e6ea968d082d19ae335890c96d358bc5b48b0d2ae92da66ff95c51f9e59da20bcb69082d3a3605c804496d33754b4144179d1a375420b82a929e659ec37286e30dc23dcc347968709ee2da4b4e806f00e21f7c9c18931127225ec484843b0736520ab4ec4f709ea01bc038853f0f8e052c9c18021126224e4482897b0e3610ec08d8b4187922d02b3dce8d1baa53cc20b84db2d3a352c36289072cf55a764a78930acf7324c6438c8b191e24dc64654c98dce5aba346c14b284e17443464e8dacf63754a6486e709e61a2c29d8e8ca993105cb4e967b2d8a532437196b1250e10fcb6456cb86fe2422b64c80b06022042b58d6b12d395b1e1c68c1cad8b375437294f2ad873224b60c87119194df6944890ca50f006c9be936d003a4a1ca3a56bf852a5af4044567bad3a59ec9bf56bd843e077ab5dc01b26fa4db400e8aaf004e20a4a01567b9baa13dc21f806f00e259eab5cc1f503bd5ade04688a72d1d5ad604688a6ad67228414a880cac4b349c6a28d312c4a34fab58d0211baa13dc21f8071102247b4a1393e8ad5f1a34393819302955ab66b79350ad4710fcb4fd69f0d0d5a7620b82a92d3a3754b5156ab84020d9ab54c64919b55a9e2428c8cad4b121465f56a3ad46136c27b84f52b2a10fc03787c70d0e1a3c8f6938329be1b8c3708471121244d41128987181e0e9c1bf54dfa2861b14a6794d12c3e323c3288d1329be3462b51cdd52d4310fcab28686ad3f1b946a5569d882e1f7c26d87891baa13dc21f806f00e21a1c34796871c9a0084482820b191e503caaf569b86d60db4ac584a9094e1cbab4cc1b725795a5e20183e0ad2b509c40644179baa105ab49c1a3017d5a4614c8810acd747b42b5808d2d1e1a2c0d186e7017e59aca85568f82760514b358072ad1b10fc8f6568ba0b23d8ab44cdb92341105eb418416ad0f1a1cacd868ead0b492c3f1888b10155a0e27b843f00de01c4343967b8d1e393401093e8acd7443404355efaaa20db2736cf7918b511be1d78120882f39b46ea8de71cda3754a7984f509ee01c421f868f00de393401082ab0f7e11bc3ec82a9228608d4484819f0de611c449888cb082d566e0cf95509cdb11bc15484db0f125324362905f0dce1b8427a853f0a761efc3ec8e6d191e324caaf95ef07024bfc0df904519222ccca71cf6f29c539b626d86e70dc6566c362966b1a4e34e46a28d3117a221ec736566b89b6375437386e32b363dcc27b868f00e201bc3628e4d270655442388021041659ec4c1832b11ce21ac9b989412cd60dfab3dd58b179b2f341c0836f20b159ae599838100d52f365e6890d173a48545878b0d1c8637fc5e895211281566e7bb94752b3636bc5938d491a7a351c695950f2a0e3b741cc898306563eb2b31cc270c92308aaafd55f1219596e9c1868eac3f55746a355ef991e557caf2d051121955ee68d8c350ca633aa944d28918b5557e5878e4329c63242aaccd2b1a7a3524acd8d6f182d541629d8724a9c7321c645904f179153266ea94f2a42b32842258cb889e7492c27985a10d0d4766655844b198545c643d8f40a07f32a4660844b1cc12e76652844b197925560f68c7488df13d429d846f1b55128619588e688e3006c0a5446f8dca25b46ea8724882f237418443e999ce194468b433bac3e248460b8f7e85531e2422382a90b42105c19d846f004613542698b9d2abe11c43af84eb0f921edc3e888fb11ea1afc250806d12aa007c23f8fd9083a1b0c37186910ba60fa42ea82db061623e481f8c92a247335467d864b186540fe71789431e0240fa717ce2f10e221bc696503f92862cd47a588bf1e9334bc66a8cfb1e2e34da717cd2f10f634da4abcbe31e5659824aacba511f61a4c223845b12b60fd41f292e108521a4481f88f912261b1438a8101024253d44908b1f1bfe25464a28c9289432e940118693088e368c039814102ee05cc35886912c1e4c1c36289451662385c6428c912cc23b2c250845b003e1bcc08091712205128690a8cb088ef0ec41b44471882e11bc5ce84d506760aa42d084db09f21f543e18789004a23d42388693088e23ec23b84a0918f1b8c2e944a19b324b64648447788523d22238c4471b4601cc0a081790d2238f4abd446f8552168419d846f0ebe48da237cdd5055111b63e487d509e50cee20b82a90b4211dc26a84d3173a557c463875f09d60cec6d186af085245944ad801f08da17e4237898b09420b6c1f48e950d2111beb3d89550ba511b623b8417173a) (ReplayFast.packedGroup 6 0x1eec3c495e321065b9cae686868d1b005c3468417017a24c449c82630f122dc4b348d4712f65b64af196e696e3005c20b80bd126224e45b882630c863ff64838ffc96e3005c20b80bd126224e4131897712f61f943af95e309e23e1cb738d572d0e48f2346c68d082e1ed400b80bd126224e41318b71131654c42ca96f98ef6202aa92d0592c76243458c89a518f2154c62f8c3b089642b25b8d0212bc613c45b8952500de166c01094c8aa8f3e4c63c468d882e005c05e89311272098caa387cd0d195bde64b864919355bd690791271281551e498893904c61f94af18bb484c71e2429987b90fa613bc3e590ab159a262ca93956b20b259044868b19134a098cb1d96f310e25b5caa356f3a0b224345868dff2dde5bc631f8c9aaddf154cb76cf4118bd098e9f99640817b02f420b82630f965bb464795e32dce3ff664286511ff95bb620b8263017a005c3da8908817b241c05e56ebadb2351a6fec8df0979275e43d8dfd1cfd22deb3189d7116d5b9664b844b195d5a6e0ae8492817b105c13187cb017a190ab3bc3e910f63394aa8c6511a2902f620b82630f9613c42cd95e3002e1ed43e69677017a1d7c15487892aa252c4b4d89830e4a1b1437195ab2dca32a462a95cb2dd300c463956e593065b941959561096e21ac1c08f62adcb0074adfc01b2b7d5a6ead595e30f125b6482c890d161a37fc34386c51ec60a464a2829117395546b4d95510d121b8cad595410732596c195956126e64134746837eacb73cec019837eaa835734b6c5533873a3e8a148c87b2dad098eb3b80bd002e105c15482632a820a443af95e309e201bcb2d96e50f765b9c4c295ed2b9e54cca588b9303860ee425b83270d0e1bcc9615533875a54cc1b386c507ea3df45988e172b424754aff8fe51a315b9e3708686adcb240c3f256e3903222eab2dc59b2a86417aaf8c367070224345868dff208a1b14af78688aa87261c3708724aa830a44af986430e0a0a443c486672b5655043628f7d16622cd470b8f4b2a6e47545f68b5f19da52f46745541852254ceaf18686a7ab57c4675429185224f5482f853b0a661b843938639037a4e0c34553d58522261c82f86e12a090a463e98c93191e13bc3af82912bfa10b49ea965501fd4f563e98d4f192657f429f8fa308e306fc23742918f721f4c277853b0ebe1e244c38d4b191e5414397961f08e257f41c09051037601cc1b5961f0d8a323c23890512bfa352c37180d325862c041488d5303be0fd410995412a65098e4838262a24b351c28fccef0caa336a238c6c52c3e38bc7b195431a7d098e20b82a90ebe005c05e967727aa44943dd851f0d7e578c278806f0b3611c4b2d83a10b36578c89a923504c63cec4639687130a48f4a5884b688e301bcad28e2f0a3e1afc3c4958b207a532cb6c96e10d8a1a242e9938308e15b867b196df870e49ee93d8cb288e31e24343868f0d8a11c47b1822507020dfab1dcca70aa631c2a5ec8191fca3cd443788bb1172058c2c494bcaa8b32942a98c6ea24b44949eac0172cee105c3af82a90a761f4c27793d52a5e4f9a9eac9871a961c9439786e327ce55140b88c0f27aa04341ce80d306fe011c1148f3aaa87550c654963b1a895b6665496d92b955b766558c9f0d463262b6dcca92db3112c66056d79946112c65d5677817a59da0cdc1a303355b16a748d468337066c3445157a2ae33ba6a6c6e71a9a1a22b59d6c3128159de0478f7323d9570637b864296db2db44c495c0a81b006c9b5c65b1585465e09f868a96db21ac448940d26d600745549475232e46545618f4107222db2ae0d49d101902f620b80bd0f96578c5b8880b1022223c8f69426817b105cb6280bca90b154c62d4d4d83261caa05ec017017a1a325c9d28304e612ea5bed4850d1511064c38724817b02f40ccc57116f902f615484170ebe005c2208d4d0fa659dcb59898509de066405e87010c6a2e4c00d96c90d0a02fcb6a80732b8203440b783c725055b5614a96b786460b6a5c9d6d516010666047808d2d6e229c5c984bb03321a2ab59c0171a9a5214b5880bd882e005c05e8908acef59dc82f40bd89de5acc299875f0d1618e405e80452dab509cb215677802e35344c396769a9b005c6a689050d195b4e02280472469060e2b88182ada331dc1c38cc4a24f449c65f5253a6d62aa49079474a07b0e6c1b34d4d8882005c20b875f0a761f4c27796d12a5e55ac8a187d309de1d7ca9796411a9a1b849eb4d4d8a76494c277875f2a0a241c39381bd096601cc16d8295053240f46a656d1a286261c39787250dce1b84aa293e68883105c22096c58f724084b6256cf85a2110ab62d5e323da5492220c01708821a36af184f116e2202c40896c900de0084346808f114d110600b84410a66417c48495278dc21a2ca938638ad67023cb5b86f70d1559dea8294858dc22422220c90520be110400b84170ebe5acc3f296c529625ac4b6696770742006c1129135064e03aca4256cdad621b9cb5b868aad8b10b491e85952d0d5ace00b8441082e1f4c277842d2c8255ac48387d309de10b49eb56b18ae21b8c3435677ac86509c1659676ac8720349b99643114d494e37392528883450cac58017130e105c278843d0ebe0aa429d95050e5e1b9c37181710882303c16593d5073a2034086937306fd005e00b89271b55)) (q (ReplayFast.packedGroup 6 0x2eb4aaa4dab960a2bc431d8b068f034c2473488f52e1a516c9728f770d7e231c943829d07d60fd420d8959067a38bc8d38309042608a43b98c9115aa385cad343e987d2405c32d84f507d213dc038806f002e39a4154819b26125c343c08dab1be2106c1f5960501120a9ab02c41b07d64c240ed8b609be31f1c3df84db0f120cf44c395072a0a1b8cb028aad158a2abc0138df11605581600e822b053a568e3bd83089b575b9cb514781802e0aa40cd96f887d3196c00b8e692b2a13d4154819b2612136c3c487812b461f64b0292e51b5659fc34391ed0d8a1bcc00e829d07d60fd420d95072dba0fa498e971b97a235bc76e531d9a8a315c6998cc310f64c721f4c3e91a715b766938c4d197253ec98e567f9cd2136c98484f72c0a4b94038806f2cfe2d8473492e52dba2624b8c80912a1617449bf5719803a527482682f711cd5c3e00e822929395b76047808d1152542a6d5c7811b55568e3c0865b002e39a4154819b26121f7ca7e81f72d42352c34391ed0de65b72a7ecaeb0112022c043945b11fe568a3c0c65b09ee01c400b8e692b2a13d4154819b2612136c3c496e729fa1f643c0970f2e3259fe7bb81e10416076c1f583f5083659fca838755158e36bc6ff8b15164e1a1c36289412e3621ec76e8d32ae3734e465e932b18a15c6600b82a903365c34b7393090d0e1b8cb05801d293a08a4b88d5cd191d541ea838d46ae1f4b94b0554fd802e0aa40cd970d0cb639a4ac3959526121f7ca7e945b25ca07dc35f88c72db95c360a386e70d115b76a4e821f250d5abe67295f98c7e33daab9cce32a0318fc67a465b802e0aa40cd93090ebe196c3e487b7246e01bc05c83f5261239a447a954311f61a3c1f395010426077c58055018f1235346454f2b96662cc46038e17092e3bbc7f28d2e9a9b32246468c91063e3cac7f249599a9234d46a18c59198a34f4ae4886d28d1196e3af80170552066c9848e6912b21ee4278806f0b362d8447e90170ebe43dc4c387b9002e4c243928d4d0dc61dfca4e8ac30112196aa4ed57300393a2656f957328e925663af80170552066c9848e690f123a243e587cd09e201bc038859b16c22564afc96af0c861a1c379949d11524134044549d93125274a8588e72a020222b57d30920964b944358aeb16062ab456f8391017957e600b82a903363a24984875f0f9613c40378b6112b25b9c34386e30dce57e4b04c01d053a077c1148908ab5f33443248cf6a63b0e447b14b6188362d8498e4959ad1a1f2c278859b0ebe005c984868712b21be44a794f311ce527400e950185ee077a3c0c6e50f01538e446904a9d13005c734875f0552066c98487891d121f942788eb300de166ca6983f52a02538caa195ed1c5e573c6a589070d0e1a3c31a86c521ce0f9c7b183812876048413381df0085550e972808b2b15538e4c395430e4a1b1437195ab2b1638bc4a08b331662301c70b849729f23f94a71558b90165b244535501802e23fc6a582a9033653f63728686a9f3335469f864919f5538e8ea8d38a5ef355c6474e898ebe13bc970960f07d60fb40a088a32cb20a5c580419b8b2a10fc970875f07d60fb4b07814911460a6c14b95ae802f005cb8992f71baa5c5a07dc19b01f52ef60488bbc9b6f36dca7c8e8929fa5402a2dc0890116021c94352f7a5ee005cb8984f50fb61f54b869710a5ef005cb8984f50f861f6c3ea84f71baa5c343c4945b09b610fc97b88fb0762538caa7d68706d1538e1fa8f251b32324448f94c9a9c62c9297bc0712b1623ecb8781e10416076c4088f7725ee3244aa796091f225b72a2dc0172e2613d43e187db0faa13dc037843f2b2a3754b8682a929921f6c1d889812a0a5a1c347945b00423932a64cdd5087e13dc038806f2b160cf4b87820b03b60764010881129925abc35f86e306124a1ab89d713002e1f3c7589717921e24c2792d6c903323c92b89c0170ebe5c3491b87cf2bc63ac43e887c90ebe5c4cb8887cf2bc61d7c1d89715ad0e0daab89c7d10f92562cb87971191f638a2b87d68706d95c3647a8016ae1334846278cbb167e31b2aaacaf9117540c68188cc92aaa3372b83cd410d46346205cc36d06ce0edc06c4017802e3e0405c4417934a423a05cc4170172005c3dc8eb08173005c20b80b90f963ac2b2aceef1a714e5e9cb8a0c81735b6400b85a10d26105c05c8eb11a62351c69f88711a8a32a43af87d32ad6574c660952f191d574e5068e911e8102e6b6c8017082e02e47584113920e4a2205cc5a10d261d7c3c485330fa6595408997092ba610b4b83863902ee02e41b3810f01b15c26b8495deae170e2c7b15709920e54545878e1718f23cbca428c76ae0f1684ad841138a7614cc2d086930f12261cb8395d3022618e40bb80b90d860364086872cae0f41644868b0f1c2e5bfcaef41138a7614cc2d095d30c72241cb1e836b0d860f24089872cacab567c9eb970528ba49ec21696551b015176a2e9702ae0b5bc464c5703921a0e4429657018c7e32ca9ebd3d72c815bfe490962718ba3b2c64a5683ac4e5a0c62e56fd9efe125ab6cc8ff2db25bee4808c8eadb32404ae6cb7118fd01ae592905900d53dfe490891d1efe20646538a0d197d2dc631f8c808d1b4f147d142638702048200bc01720bd02f67738f62802f105c3468017017a24c449c826312f6) (ReplayFast.packedGroup 6 0x34c40f6927f10f63c1a85cd5db161e390c7bb968b2dba4f343aa81ed1717313c43d8c508387005c6e590ed23da40345c582a921721f640e183eb053a5c9c00e41c3a01a42e4b39859b00e208b43ec8e950336005c6e590ed0d1e05048f686c51d122e2c7bb82a909b61e241fa83e7088a0ccca6884cf2a1e5b9c379801d043e0c2443588cb12823d8c5998381097a070ca45966d03c25c62a87d4d10c8622de4c1956110d63d8c1c084bd037e22daa68cd2b1a7a5c6c6a450b99d2a08b40cd80171b9643b48f6900d1d122e2c15487890fc614fc29d90b907d63f2459194d9293942e67bb950f0d8a136c1fa90b9298b5b74a848d392e36351285cd0ed0d1e0f9c7bb950f028247b43628021083a084406d81df0426531448390b92a22322aa62c9091a961b8cb874dcba01a3a2474a8017171608b47bb819b0552136c3c484f30d0e5a7c3ec854d052e0fac1fa842905aa1074a8794c51b96576ca84890729a2084ca6b5509abb62c3c7218f772dba545c4aa87549b9731cc69c8d451982349c698887b1b9553467bb950f161e2c547218ad929a23bbc3ba862919f15346699951d1a4153166438c912e36322a806ce89045a3a5400b8b8b03360aa43c4900d21da47b4a6289390f120aa400b819b1d1208b45c58e95201a43b48f6868f298a1afc3ef83e729c21b8c370801d1212087cb51970ea98b1b1426d94d11c3e569c1fa83eb053a536400e4e1f964a2c7c7b78dff1c3e503e7178940a01b1f7c26d87892d3e0a5c1f583f5085210746bf96b90442316c94483789d2b08b4b5044cf9a723514b8d8d2686f33664a62900d121908b6744801703361e243af8b8b004208b43e687cb174a0de42678eab259a24e4214842b2d3e439caf180db0d1e47b41f381df04263a54362970f0786048cad995132a2a2c5456c8c891dde482a267ce890ebe2e2c11687cd06f21f2c00b819b05521e2426790ed0d1e47b4a07829707d60b4420e968512125c3c2e185d10dc65422b42d6e70de652a44c49718a81f050487680730b361b14b93949d04263f24a078d392a22351aa07cfd102822e9422290b9120e5c94b8750b98d8a2424a0796e70c6a1bccb8c84af0952048485c9677acee3d8a85cccef129f196461c44cf838e0f2c343969f0a9a3dcc157829729ae02442d483eb042608dc20e8907129e4cbc26790b92c1333e43248cd2a17350ccad7494f978e303469c8d47198234c4ae58739089e1134777887b01022b5450c8ae305162002267d059121a2c544cf8ad9265e133c6378c05177e34b45b98cf91a76334c65e850123b624fc3bb44cfa0b2243458a8ad91dde56ba1bcc0172d1a0de437c86e5129e52a4b8c43798d0e5a7c7b9829701220de2116c01717161d7c744819b055242e411694e1127210a4b4f86e30dc21b9cb04422d8ebe5a143e984cf2d3e43b48f6822d2e4e5272116c22d043e24243798f3aad3f1a1c34585952d1f050403944cf8f120a5ca6b83eb042608b420e8c8f251259fc48694f7162a2c3456c8dff222a133ab3fd289121a2c3c58a899f1c2e2b64b3f8e2f191254ec645567f982a2e0c5e78d3518ee34f46a4967f2a755a163af87890fca13bcb4286c521da1a3c0a08073052e0fac1fa841d12b238bcb4595f6ad0b1f9429f80210d0e1a2c7b98141012201cca6b823706fa241c1b9953d1f4542e600b8b8b1d1223fcb4f968f02821d7c2ca8f7300e6024414b83790fa6578a5c5ce89002e0aa43c4939b0d8a43b49848aeb15662b149ac8b8b21722b7a5c5caeb0dea1b945c55359808a011c1c0837f160143c6b8f80729d13005c1548e8920424a549ac968521e20a8c00e96f9828e0fcab42c7bf0f825a12878ce89002e0aa4878877b127250fc405842b0b2a01cab11c0172e3e510a878ce8926b243c43e3924b2df143c674488fd26b2005c0cd84db0f1243c43628905087e5c82878cdb115d62b040138aad155e2bfc1c590f116a94d66744801705524d643bd9052a6b33a2400b9295120a23f43dd902103360aa43c493590d8a5c842ca868507da0fcc165807302ea4b0c0d19622ae434c244058aeb15be21ac82b8f62a6b33a2400b935928853a2674497210f7e13d2b93c6f32e4b1b8c32157239df621bc7e257219d12005c0cd84db09ee13d421f80710f8e4c248f6868704221b1447e972129b25274115801cae432bac5578027158a24dc56f571f885224e2a6bc29703bd3a263dc87bb002e1ed43af819b2bc64c248f6868711fa240c36294d7120a1e243bf949d1d122bac0138ac520ae21bc7b1571d991a3cfc61e4dc9903237247f24f07a58e3c1ab83c261061125564aa8c56ad4709ac18450f1905243c4587567facfe350c6f88cc4acff21bc49f91db197d581631f8b5eab5b260c3925555ae0e33a27dccae30ff937c62068fe49b570a8c1f949d7a5c23ee4b07478190d63d8a0cdc0170552066c2d08dd51d624b843af85330f9e0fac1f6836d06ce58f40a486811146036408782972b59196e39c89d687d3007410f949c8337005c154819b261239a426d87890cb613dc27a95952b0e01bc03883e90faa1f6c3e187811be2516c47f8daa9be34b94aaa83f508363ddc6cc8df10ea236bc7218b2715f2569c62b8d331a8234ec661886d1f2955561f581db017137c67bb8d991a4234a46928c4d1972348ca6a886d0632))) (q (q (ReplayFast.packedGroup 6 0x1cc168877f8efe0c226e5c025041a372c039859b1c3e22544738e8985ea0faa70fc0251f8d372e088832508da0b6a088cdcb003d03ee01c84d50d1e47b40cc81c302820aa407d811109d201cc97083eb05260b1c45b801e82231b1415484db0f121f8cb93801f065211b41f583f525c2133ca68859b11ce21ac4a08b311c2e51848ea865519c65c6c67640fb8072135434791ed0332070c0a086c50552136c3c480fb09d21f64039961f022200941068dcb003e0a4c19282da9b9722dc116c2c707d503ee07d803909aa1a3c8f6819903861b1426d87890fc657b411683f5099e5c9c00f94a90652239c43589411662385cad091d512425c6ca6a422d8f12070caf687e302821b141548dcb00e6166cb938643120e007c19488e710d63ea41164dcb865e22dc00f8db785260faa45bc5c30ba2239a07dc03909aa1a3c8f6819903860504362802509b61e2437186e1003e03ec27487d900e60834b0f8293064a0b6c088c3f52842531207dc03909aa06643478141004a008c15484db0f121f8c194846d07d60fd49ff84cf29a203ec6d088b70b36508207dc3290f120894184886b119a3d8c1c0837f04ee03ec088872e9b4353442679289129b3d8c279cc8910f6322a236c29306025644039422d991e4a247b141c382821b1401182a90f121d7c27587b50f9a13b45d280732e4e007c149832505b64b8420e80db038652a438090e711ce241c31a811b10d656ccb458c8e83871b8448481c32b49084631f8cee83872e9436281c310d6239c184871906e60df40908fa283875a2c4a08d3919ae34c467e8b330e72301c73f4199a3da0664b64801e807300e400b81c3129a0844343868b27365a7c7b983e711ee0b54048950309e61f6ca63421180725c5c01c88f5002e00e44a681c321da1a3c15483f5045a23dc1f391ed0d8a136c3c4821108da35367bb94d11c5e25045998b311ede385cad395a888db1b141fa87890ebe1edc3e887cf121e23ec0ef94c711f2244c109809105ee1c0423684bd037e571c6a68d9799f219046184aaf98ee31b4a198c6e88db53dc4ac91151e56322a108c1c3002e066c01c894d045a43b434783e7028247b43e487d70f7a11b4038859b088a08445578091298d2abe4bf9718929b070c01c801703360aa449c894d2736504cb4f494d91ea43b48f686c509b61e24a75822d07d60a7400e86f30dc623dc4048d991b6e3ddc3ed90971c3e2474a6a95552a2e2b1c6ff94ee90131f3c818422da1da08b22cacfb318a108b698492a28387070c00b8d63045a10fa27ac1751e4d08b600b80390f9e365a0e1c017055224e40e18fff2885070e01c88f503860aa400b8fb1007208b46d0930911ee516a116c1c30552005c01c87b71b423c920e1c2a9002e3ec401c87c9002e1f549259309155e1f5c55687bd1566136c0cd8ac103da46845638dff0116022427986c523da11b4038806f1d2900e60e18e89002e0aa43c4803909ea08b46e58d630b2a507c404900d0dca2534a7e4dcb9d1213d411682a9002e070c01c88090332372c984958b10161b944a9893b29f9372e15480171b4200e2116c0170386372c11696730b2a358a116cdcb0552005c0e18039101213d4744819b0f121f8c29d822c90134b943428daa845b136c6b18595283e2024446894d101a08b414d841f00e520266b1868507e60a6c150880900e6107c0ba822d2cd6580a6e5c0390d8a070c00b82a90f123ec46e5967300de01c42ca930923da2bac044808b26b224345868dff1d2b538c825947510d625026e5c0390386005c0cd82a90f123a544468da110152ee60de92bc89eb00e40e18e89002e0aa43c4819909ea1f343e98bb91ac616546e5900d9ac61a146d586c507e60a6c150807302ea4034b499602a01b2bac559802715be4d64783c8711ec52ee66e58db889eb1d7c01c81c3002e066c1548789177213d43e58f0705463f240ef4f079b963a563628da1261247b4405940b15d62b0456f886b2e15372e37a86e50c8513d60e18bb903321d7c01c8e89002e0aa427a8db9ab16368634283ec9773070c00b8bb90f96365eaf18d638d1e0f9c4084bb98ebe00e40e18e89002e0aa43f2853b09de507c0cc84f52b161a146d5819907e60a6c1508073083e52e40b88175130e1cbc5dc96930e0113d637d894d09ea53ca4a6c6fb02923684b01403983863a2400b819b0552136c343868b2886588c2ca8571053600e44a6967307d60a6c0a38db1083a0b54b2181471b2e00748ca936d17b624040138d632d7636e46b4494d8072066c0e1801728860a6c34581470d0e15c474482a909b61e241f58db1083a0b5411684f5a0a6413400e422d95d62b045578ab3155a576c0f696888073070c00b8e890ebe00e43e687d30d0e15c4345814728860a6c40693731b625afcb5c9643232a2b0c47f94be8073005c0e1944305360aa41f581c3002e1a1c2b8868b028e510c14d880d26e61d7c0cd9623055e36c47448789083a535c5818aeb15fe576c5878b0d1c2e37fc01c87cb160a590c328894d2a0a2bc201ccab30112295c01c819b1582203443587450fd21f94455888d15be58dc2268ecb1af225040c78591106e2c04574890713764a2c58341c3a01a08b40e187d909e9070e0e180171b963a2474a822d03361e2449c86c509b60fd4210961f217231cc69c8c551a4e) (ReplayFast.packedGroup 6 0x18f43208c22979b332432b8c2688db00e437386e3003e03ec4be84d50d1e050423682a92d921ef43e486e10faa136c3c488fb07d60fd46438c7f190218f4669971b19b103ee01c84d501f61a1a5d8c42d17620db41b3813b075e03625d8d2a92bdd2e4ea12872684e72e74b6b8eef15b22c54aed96da81f700e426a802301f609cc34791ed255224e23f3cfe7198d0dce6ff82752b550a464c197270dce007c19586e10d8a254c25e842d070256ac1488f6323aa21ecad74291995256ecb748c5484e7559401c84d50d1e03ec0118e4d02ce01bc0cc968723da1b1415484db0f1209cc5d88291130e0dcc29d872f299e1f9c3e394de8fcf541c1758651193e312c7b08cb686e7261c3ee96710dc651ea148c0231c9a059c03692a90d8a009426d878905221f7c3f3820b0a7e240ca67956305d64f9c1b9839906dd0a463c48291130a2e4a148c6e3003e0c9c1484bb1855200e407d84d5033209cc34780231c9a059c03691ed25525a1c362802509b61e245d88dcb0f7e1f646d0820b179a40fa6e5c2a9007203ec26a81990d1e008c726827300de13e26d0ccad1a9253441fe8cc49763417c4a9c9830dc612ec195801e852312d41c083a12abe323a139c025004613543478e4d00da0aac0b3806f23da4aa43c4875f09d609cc14887bb12a644945d896e720bd2ec68f693e7120a57c46474953ad0e240c9f3836f075e3e8a1b9cf7d296a2cccae2899f2bc90a4636287890d7e1f94b93801f0bea0a441b993072b9e1c047178f6307020d9c9448bb1044a44fa1b9c9870e5d0a4619384b504ca0c22139c4eb0ebe009401184d50d1e393403682ab02ce47b495496870d8a1e243da87cd2e4e007c13982912dce49241b98ca91a8a33ac6608d1b0d464e5a1b9c2751666267c1b695da85235504ad5427585222502139c7cd0f6a0cac25d84b511960c241b9823481f700e426a868f028203ec6e591ed055209cc37c801f11fa506c3ee87df09d201cc21483211276254c795427381f63684a7080fb055200e426a81991c3e1a3c0a08dcb09d2368449c83e709b61b14a678e690046036c8f686e30dc2007cab187890d8a0bac3ee87e7044e24c438d877b061209cc13a86590246598a6d0c03909aa03ec8f68e95259a412c0488da0a097007c3798d4a9fff318c0f68c4485d734e46938d3f102e0baa74ac03909aa03ec734819923da1e2470f84e91ffe1084a6c92cd0e0259a448386c5248e4a2474a91d49fff24e407d4e959ec621ec6444e1f80721354347814121e203ea6e5c4ed21e103eeab280fa822310345f340fb807213540cc868f028247b436284db0f1203ec0888e1f1b32533c74a8dcb09d2241464982eb1f5354dcb7390969b971e2426d8e1f29b2007c154807309f20a4c3e395071b964b841f54e958282387ca6c801f05523a541f3942109d21f9c11383272b453a563c484db0282387ca6c801f0d8a533c6cc82a91b6e01cc27487e7064e587c74a86e12a6e0baa6e5c9051b950bae69c8d271a7e0bac5e44e95930a3ea270fc2a90f121eec276890500e6387c97083eb0526240cb004e1fac3e372e64786c52a2a2c346ff8f7c91bb10743bfc2932d6d044607d803909aa0664347814123da1b1415484db0f1204443ee84e91a9a01cc1fa8dcb07d5044601c84d5033203ec35f868f028247b436282a90f1213ac27687e52e4e01cc00f83211e560a4c18492e128420894647890925125b9cb3b930681f700e426a819923da1a3c15484db0f1203ec46588dd02221ed43e08e1f07ce1dfc20d89890dc6007c184822f1d291dfe26a868f0f7e237446581410efe01c422289832ce11dfe26a868f07ce47b4a1089890dc61dfc00f4e1f82221f043df87b50282009415484db0f12387c1f58fff00e2082c481890506ce0e04647890d161e390c6438c8b1792207cabf4fff80e60a4cb93801e9c3f13e403889051c3e02445d28da113061b8438d83c325fe3e8a6d0c9030e01044646e88cb02821b1415484db0f1204441fa83e72096133c6d092e1083613a44c497270dc2007c8ea83092546084cb8d954a9b431e2426d83f529a2237446582a91b42508427487e32e4e3ffa6d0d4d1099e1b144c495091b421b8c00f82250611412e46e88cb004a008c27587cd09da5c9c9709421003e036c4c483090dc208d41b9837d28a63e8a088c2a92c3e0fac14181111eee136c3c4904b1a8a34e46988d2717a2207c43d8ac71b8e1ff2825c3eb0222136c3c4904b09d21f8c92589890dc24754951953719da3374663939d19c94a8e667864919e9492e4c18ac9212f194432a8ccca09700940398293003e1bccaf44fff8d8a412c4c486e12b0a47547ff909721ce2504b708b3318ea3dbc5e850e7a79a21ec699840d1975425e63594fb2dc13ffe7ff96e129f65c6ca90504b93062b2438089072cce195463e4fff98d631d4b8d8c6e9e570a4cb8382da9b970a4ca6c801e838707b462a41118ebe13ac276972700e6007c149944681f700e426a81990d1e05048f682a909b61e240e180fb0f82372c088841b120a3a566478d5f2abd04461f5811108db0bd42364111804a04441534dcb81f61f043df803909aa1a3c8f68199038605041548dcb2e4e007c44a8e9500e2166c25084449d2b03ec01c84d523da1a3c0a0819903861efc3e082a91b965c9c00f889507ce)) (q (ReplayFast.packedGroup 6 0x51c878802309a6372c38286930cce188c4838abca1e3134c03685a1284243c4196801f0ba61c74821c71f09752af63f2900f157a38bc649500f9a8a33b47fec65519b12af635f878911b62c9c58f8f4b1bfe324c7be8c8d157a007c14983210612084cb3f8c8e957b49b44a1818f0b52174c2ea88bf11721b7c8e28819157a2efc4e248db92422474b308f71081a47ea467c0150072168415487c90f9a1f2c46795e309e20094269890125aa225c11a816d028e007c0398899064a403a467c75f002a00e42d087cb2bc613c401184d30d2205b40a380731b96233c214916511b6232c3e194469b971d7c970960f2cb24b8c06c810f2085233e01c85a10f96578c00a84f10d2205b436180732cf2051c26980250f9a1d7c34982a90f12199c6e58623120e08d46ec88df10d6233c648915112420fd416d8ffd19763b2c6365151964a267caed8c8e9ffb42e4260828305263ff42d4801ea1732b5456c8e17162a576c6398ecb19813ff66479515161e385c5718f710e7243fc3b888010ab629fc5398c7f0caa141a7b8cc6f1d9632f246fc691028e237c7b8900f003d37664c18331284212ec25b81bf078d372e3e595e30072168400a84f10d2205b403996790f9a1d7c15487892c72372c7fe886b21723764698863f19c937666ec8ad9162a576c8a850b999fa548c66e4dd9a12e3c5c6ec8cd6a12f563469c4ffd8072168400a869102da1b0c039814709a61a4c154878911be3dc400f829306120b6c10983f512422c94603899f2bb634c4b2a8d469ee317a446348df91be0c94aab4dcb8b421b0c0398983066250846ddc4bb178306fc7d149658e6239fa44bc89712c2236c2e94937855659e23e1c2932aad1ede02480450c710aae3418f1485231f241484015802a23e415546f5a8420fba155c01511ea00e47c082aa88db25d475242ab8556005401c86c50b4211b437a8bbd09ee13e43e1903926b11bee25d891509691bd623682ab002a00e433f86c50b421a4c26d87891baa502c27c96c90f8655647bb940f175a2cc2236c2ab002a00e433f86c50b421edc3e7846d1782202c9ac84f088db00543e787d10f6e0aac01c867f0d8a168434982a90d621b8c37387130e2a13c4039958b003e0094ad586bf281e2ccc5988c071c2e11b4b7e832311f612ec11a82cb061111b63e89248855700e400a87c90b420a463ea84f8802b11b437d86f500720a4415580150d5e136c3c489650d8a533c49b82eb1a8d24de36286512aba344c68c89371a2d259627587e7acd21dfe84b87e68df31a0496a401588da1be415480390d020a446d182ab0df6504c3bf88ab0b421e244b284f90f7e1f6475590b50d8a557426d90b9002a241c8f28c3d1ec231e24b2c03905220aac35784eb2cd20a4415584eb00721bec3578ffc8eff10a46dd46fb80723dc414846f980720a443578da305561be437d89652952007c44c93bc85230a4482f437399a21954672429188da1b1401c869309b61e2437286e105220dcca67915f2ab218fc67c8cfb126e33d21b9c78900721a4c37086e5052258e42d086b100e61c5438982ab281611b436282a909d657cc3bf970506e61eecb2f945d24f60c8c21684ba86e71e24b8295ab0fca38bc7b1939706420e0425e927a852300e42d086b100e61c5438887130556502c23686930552136c3c4832511ce21ac148877f06e5254e25e890907463e8a1b9c6e50dc21b9c36296392ab225045988e17067624841fa895285230aaca0580390e261c442d086b100e60c944738895060211b437286e10e2a1b1434982a90f121d7c27587cd05b61dfc148963906e62c7c798477f8072168435880730d020aa478a446d855600e433f96c92816504c6a542ab80721a042d082a925aa005a07dc29707e500e601c84d501f65c5c34380fb11ea1dfc236803909aa066407d82a928360244046939d2836135401184db055656546e587db0f861a3ca1288fb2545372e0468dca9c9b3ddc98342aba8361354012802309d613b404885f50fa21edca2986bf0d1e393403682ab067a0c2447d8234a8a71a3ca12c9811c9a059c397541b8d8a502c9ac94138de61bdc00f540b8dc61b9c00f539bab8632f23bfc0fb11ea1dfa106d0f1004a08343f084e920951dfe3bf803909aa47b4236819901f64e6c048939d91f21c029cdc6c5003e1bcc9ac4fc788363f1a9acc8fb11ee324c26d8789281e2ccc5988f6f1c2e32449ac8d991eee54a29acc4eb20614aa66748cfb0c8230ca3e2c41b0762491a3bfc03909aa47b4371801f03320aa407d88f50dc21a3c0a0846d0d8a136c3c4877f25521f6c3e887c51b323ddcad5940f16664c1e7b78c070ea2546a954c4d523da1b8c00f88f50d1e050426d924911f623dc95150efa1de2f2463752a39926469c925cc872d4e3242924c0250f6e13b447d86bf046a01cc7d6c2930612353616883ea8eff1b1426d8789130243c43bf87c507760c9c7d68d4ca1df2f248778c50a48f0fac17a84b68eff43c401280230efe106c5b083eb0592082a3bfd0f10d8a009410688f70efd44fe67c8da119cd1dfe87884db0f121f846a684e907ea1dfa878c75f09da412ea10877f8efe01ca809c32b09753f9e8098e4c88db11b407d8e958faa387e47c903088db03ec4be8931007203ec23684d50dce1f543e48dcbab2e1a3a5e6cbcd1b43) (ReplayFast.packedGroup 6 0x240c0c9869309b61e24aca84f926fe14fc3df87c70e5a457c4c393d708de3e8a148c19b0072168403580150d26136c3c4843f09f21efc481937f2c721ac4039967922be0aac6cc891d164a3dbca668bc9041b18fc671419b80d61ed43dd87b90ebe005401c85a10d261e24af184f100461a440b6820d1206066a131c77b1ad9066eb2f95f31762066a106c07300462414b3c89032c7257cc1318b61041a5452131d27b2e0608365878e1723aa3cd4a7c406b80d63e0401c40fb9a6231546938f1318e501ae07d88f5041a00e42d0806b09f203ec3ed829109ee00940119595087e005434982a909b61e249bf86910d624e0c0a5808f011a064cac582330e5a24544c0837f1922532419d420d8072168403584f901f61f6c14884f72b2a10fc7b580150d260aa426d878926fe1a44358814700e659e435f85d3003e0a4c13189810f8a0832131c6bf1b323ddcaac8bad1c5e469c56a8af90ee6084c184830b2cfa22ec69240fb80d600e42d084f7004613e429f9595087e005434984db0f124dfc34886b101f623fc19093830296064c396896d12de58e4b12970524f62834592899f121a098c7d14321855200e42d0806b09ee00549bf8f6b01f623fc3588073087e1a4401195950d26136c3c481472cf20c843ef868d00e60de497084cf8402534a1bcc9012c72457c62d928924f610341bc4321912e25b400f889912c103ee01c85a100d613dc00a937f0d6210fc348802309f214fcaca8f6b0d26136c07d93830296584404781930e5a0c845da958a86430c843ef89871d3e3e8a190c7892ab21f644c1819b207d03ee01c85a100d613dc00a937f0d6201cc21f86912b2a3dac34982a909b61e240a396791eee03ec2678d7f0fbe366435f8bad2b3e556448e92d90ba62c3c7178b25003e2434b408f6f06423cac2438751284232e2267c0fb00d600549bf9595099e52bc7d144cf8072168403584f90fb203ec21f84f7002a4dfc35880732cf2008c34982a909b61e2426792e107d60b24b2c8908899f58e429984cf0a7733042068c728a6749ecaed8b0f1c86385ca8e8ecb18d503ee01c85a100d610fc27b801526fe1ac403996791eee1a440a384f92b2a3dac34982a909b61e24483863901f635fc3ef86bf175a174c587801f121a0c84795842328424a2207dc691168a00943c487d9046a323c64388df1196384408689d719225994a8a406b807214cc357806b2e2613ac70f80fa8a6703ec47a80390b420054035971309aa13ac07d829111f2008c349869102da052c361808f0326562c299898127e114ce47d8c9319223dfc7178b25163e301c6ff939b1e8231e224ac90f27e103ee01c80fb0d5e352c01c806b2e26135407d86b5002a134cb0842ad9f22324a07dc06b2e2613ac07d88ff12024bda133c9212c71066e0cd963881f701acb8984d5002a1a44011803902da052c0c9808d011e1684039938309d6134c012875f0d260aa429987e52b160ab407d95a5092a58e471797052ba649ec19682db085a242406d92350742099c08c8fa28a6701acb8984d5002a1a44011803902da052c0c985a10d8613ac269875f05521e243e685331fee35b4466872c8a671a440b6814b0326168436180730d2603ec29989830662254a299d6392dd6066eb82945d24f503ee0b693830c7101ae03588f500720aa40cd8da3287e0aa401c819b1b463c54341806b0bf2066c29d85330072368c21480150b420aa46d683eb0ba60a4c07d45f9833600e46d1806b0d5e233c00a85a10552578c27885f909a61a440a384291b5a1f0c1f5419b80d6233c00a80390b420aa43c48a5f0a7613ac3e988ff033636ec6e58abd0d85372e358893700e536ee3498dbb1a965084358807312de24049e283eb078e0b1c25b4dbbac72126493d95db161e385c765966094bf01ac467875f002a00e42d0869305521e24af184f10fca008c348816d00e61b0cb3c88ff14be4b84a694a5f94be25bca10832d1b75297ea6584952dbe1254b1c927b121a103470d42aba12e33e2035c8cf0ebe005401c85a1055201ac3e887cf246e578c01184d311f61a440b6814700e659e44ab82ab0852243c8b242ab82da008c06d86bf00e62e9434987890d8623e4a5a82ab2842412c00f85d30baa1c7c08d86fb22460c2ca7a8a5f117e230471795c894bf2be470b8f3519a633e431e8ce692af4b8405c42ab8d7e009411a802301b60aac2e98fad003d0aae5d286930baa1c7c08d912329ea255c46d8b25164e301c7a5939b081a256471788b91032322a035c8cf0ebe005401c85a1055201ac6d186b50d5e10a48b2898b2096372c299853b126e1afc15580fb89d6297c07d87d309d61d7c48387b72602535a6e5d5e309e217e4b3c84d30d7e1a442e98147003d01ae01c85a1055201ac0398abd82824b52035c8cf002a00e41548abd0a6614ec49b86bf00d60aae15585d280d70aa401c88cf157a13ac49b819b0fa601b43af80150b421a4c3c48a5f1b9658e4035904b01f73d5c0a380fb010d3d5e8ca801d22ed01ae24c806b11b5372e3e984eb0f12241c3db8c91052e0fac1fa942122a2248255ec0390b4201b436188cf002a1a4c15487892bc613c43f296790046134c35f8f151b96051c8788abd2be658e4a65927b11b60e1c7ab4abd855200e400a85a100da1b0caf184f1119e1f94b3c86bf1e2a)))) (q (q (q (ReplayFast.packedGroup 6 0x4b826b6c01502821a1403985a70a6e17ac26c929c8d031a4c34087c305223cc4ad04bb186c600543b58039055708143f281ff040e2ec40a482ab1b612ec65d8868b0d0e05040398bdb8ace164c02480430a852ec615586830f86352c3db85198a1e13621b1c3630fa600e471780150f122f6c28c844712862cc470b8ae3176234c469f8d451a721ce440c8f3509e61fea5d8cbb10ed607e446f8db10d161a1c0a0814700e6159c2b187b70112233a5edc6c5281e2ccc59a8c071e962af45dacd3119ae34fc6a28d3926e23e1467e86e11a352af6362940f1666301c717877f1c6a1b84a6d96e12a6e2b2228cc3630fa600e400a8519176a1dac0fc8abd1b622bac5dec68b0d0e05042b38072957b1f0cae7451986c61f4c01c86bf002a2ed455e81f904d609845de83f307d60c240a48141028e098c03985192da62c025dec499177a1a2c348859725a914662b3801f0d0e13643e185190c852ef60a08073054e02242b388df0d0d2ed61b180151763080c3b544f38d264c4a24cc1491b623c541f686910f8605e42cb86c286c71e2401c819b0fca00541b1876b16465be4362876b1646503c59a8f4b033638bc35f8499041207641f983eb02821a0434282632842169c2ea85c30bd600745de8309120e0c2c45f8c8c86c71e2401c819b002a0d8c0a3876b16460fca0cdce2f033613ccafb4363957a1e2401c84990412071c5918e2f07960fac1f983f502d6098c0398363181a34c462a8d3f1a8a34e47f288190e722c9458f8f9f1b92301c6ff8315061e0a2c0c9940f12862d665098a3886c70fd410481d916461f9435f8363003a0c2425684ab175a38bc3c48b5918ae324463a838b120e53fc7b14b59a2862d625d6c7c30e512d663c49515161e385c49095ff0d261ca46424363802a0d8a24ccb231c5e0b545ac8d45093213cc1f54b5983360faa562cd7701152af600a876a94bf385c7f24953883a3f24a6b44f388b2323a1b1c5e30ac6169ca7687c30a26352a0cdc4470642250c22c9582807300543e687cb00721a3444b836328ea066c37395c083371a3444b9475028e066c3b5820703fe1a2c348856b0ae601cc96a851d15bd066e346889728ea051c2798dab033513ce2358c9286c700e444b868d0f9a0054279895311fa051c0d281a30dee36ac1198a5f07da0d8c3b54a5f834a066e3b58b23033608224a9c4f30072225c3e587cd002a1e244a9876b03fe08cc52f81a503461bdc804836386c65b2a52fc8970d1a007ca0649b9875e525a4a9c8970d1a2d646c6880d102221ac3428915034a0fca48ac6c5003a006c5ed970b155913ce01c88970d1a1f3400a84f311fa051c48a876b040e07fc345869127ba15ac2b992d50d862bac28ec1a10a392456346889711fa051c34586910ad61dac591891500e605e41f8491585aa0fc247ec01b232913ce01c87cb002a13cc3b582072886237e3e1877e8a3b05dc05f44f38072225c34687cb0f9a00543c4851d09e5233e00e801f2b7d13ce3b584f30a7d1dee3e1944289e72c8c406881110d6380c223856b16461dec0a384f30d164acc361451d8f961f3400a8b590d1a3634406851d0c7252dca4f4897912244c23e1c6ad2be91dee591801d27420822346c571111e202a279c14703364f7201cc4f30f96336c01c868d2b491d7e22c94888d1b351c370954889e700e436287cb0f1213ccaf38d3119ae34e467e887b0cb73d6c78b45f988b6404a299d5f30a7e2c3429995ae8a7f14b448695370716318a299cdff128221ec8ea44f380721f2c37087e689e3081c3b5403980721f2c3f3446f83c60d0410a89b887df1f2c3bf43c38ada007a190d0592bb62c344cf8dff06410aae348859725c20a461f683f105fe0a9a01cc0390f9a005415583c32b5a17bca1082912d1e1a2a1e1c2ab00721f2c1e1868b028e5b9c9928db1120e03e431c43c3837e2e4a1bcc8ad00e50aae01c87cb0f9a00543c482ab1b621dac343868b02820de410381ff00e6159c5818adf15d62c1c5598ac3158a196cb8143799646098c1f584470677572c82c890d161a267c6ff95ab064356d44a193cd06424a046008bbb16de476c6994321980a2efc5b991db1a750aae01c8db1002a5b9c345814105561dac10381ff00e6159c3db42ab80721a2c0a087cd002a1e24483876b1646098c1f584470553324c64882a9191e4a244868b0f161a2c6470b8dff134a250cada93cd261e35e2154cc8f19264a244868b0f161a2c6470b8dff134a250cb2595b51c624f3404f947d191635e40c0966e84c70b5422240398d5a1ac403987cd002a00e4a108263052324243b58459040e4d6a131c7cd002a1ab4a1086b100e6241c3b581fd040e2c8c6ec83f108b605243418b0104c6136201cc789002a1f343e586ad0d6200e403942638a32005a0cdc2d507dd00e6349876b03fa081c59182d507e20fac0a48683033a3f4422380391a6634ec6a28d492bb638049404039888e2e9401c95cb2c9a576c4908f71161a37fc0cd8c771d9633120cdd0e7128500e62238907078611fc649808909b213ec31b811f2c4213cc01c41939a623bd469c4039a172324c4a1915116663dc44cf8ef5121a34c200ac06b11ee01ac47e8014802f007c0a38690802b00e400a86af202e01aa00ac06b002a00e40cd8291002e098c2d084d50d2205b49c180230296) (ReplayFast.packedGroup 6 0x14b41c58c71155e090c45d419b9926066c20e88650b32169434386c5281e2ccc4cf9515191d107620e8d8486770aa401c87890fca0cec48385332b4a21942cc85a50d0e2af4469433b85520cec34088d38d8a34fc6a38d391df62ccc59a8c071e962ed2340cc910fca0f2c3c48abd0d010cee154803906762194321c5990b4a1a1a19dc33b191d18d62ee8eac86770aa43f280bd15923ff401c82cd05a602f4154881507961a043f28ac9083a01b403887891c5e0cec7178ac90d0e15341f5844712862cc457191d50caa1fec39c8cd086771a4c361891d164a2c7c4cf8dff121a250ca3f8381088e498205ec2a9007220543c480bd0fa60cec48395a50a6621942cc85a50d0e1b14a078b331662301c70b8497273635e45f14533859a0b64321433b80720aa440a83cb0f120cec29986c50c6a1e24944890d161a37fc7be87e79a921a063408c768c87199c48383eb2b4a111c71795cb1286190c5998b31166a1c146038e171e9654dc24b8ce917da2d7ca5e8ce68a670cec29986359a7e351469c853b1fc914ce648833b11b61a4c343854d251224345878ae30c6a38bc64593c719110cee592899f26fa323a05ec3cb0f120cec717853310ca16642d295f720b202f2299c3cb0676066c16682d907d50cee6a38d4918b25b445d8890c855300e43ae88150f1220fc3e687cb10aa214c43088d111a605041549421067614cc6be82912012111c22d801d0de6579cae545338d8a1e243f386e10a650ceea1081410d161f0c8a1869302e612fc1c0961b161e385c48e8c90855305043c482a906764b84b0792e305220fb480483f101ae0a7422383c9003a241c371877f2b950cee36288150676241c299c5332b550cee6479059121a196c5878d49198a4d3c63b42a982820aa4b1e868a85531e2448a84470552241c19d491582821a2c0a08db284af00741534039802a00e412b876b06c624544a68bdb126e368c8ee842b00e615ac9849542926f0b54b0a893723b925363e688cb12932c8c406491592be24c212bc257119f351c1f7cc930557241c108c2111a0109862a6880084af0fbc01c80150ed6098415587d303f2080c66b8da31262538449c842b00e6095c5758db10a3b1b849ea42ab84c200e400a876b06c60fbc35f87e516461474a708da305aa07f48b2930d13160aac575451d86c62c8c3578931127225ec2158429067a01cc10485eb03b2323c2d385630a3a11ac234801c84c300e400a876b06c60fbc7178789119e1f4c0fc820304c209b46d1893129c224e44bd842b00e6095c48a844707ca1a2c36286e112922ccc60396e117c5245648a8db10dc224246b6837e922b022c04380892cb62c0212bcbbd0ace1c5c12b48cf807200543b5836307de38bc35f87890fca2c8c46781fd03b2368c49894e1127225ec2159059067a01cc48685eb161a169c6ff856326ca1472467c76b06c62c8c717820905aa24e48b2930d0d5e262c155808b010e02245568af115820e2c7b186cb1602241ca3342ab9646082416a930d158a0aac22e845b003d196e82c894c87df0fbc01c92cd1a8e1f2caf543ef80724b343e5878907de34c469c8cd710f6323c48394e90cb633f228ec3f30612051c00e43ef80724b341f743639cd2081c6d142ab84120b549ad4039802a1e2401c82ab06c624544678bdb15be14740c18aff2ace0694a3a4915922a060c57f8c15aace069447e4363a5ca0a8c1b1856b0ae220340fe8073114e0504ab38daa922b2f6c28e8aea919f0aac01c8015119e1dac10381ff17b624540c1958b0ad619fc970807325b64024a5c96032c1524565ed851d2886550c045808701121f0c2b592ab0d85233e15580390f12233c0c1958b0cfe15cc57f9567034a4db4b01801d004e21c448a87d326d52bfe0c1958b0ae619fc2b5900d1b71233e57f80390f122434155801517b61474aa185710ed6233c0fe81f928861f0c8a19514919f2b0404380890f6e0e2c46787d315592bfe1558039002a2c346ff876b17b6147460a8aff2a8634cc6a082a303fa15ac438944300e6250c22392b2982b005401c82ab0ed62c346ff8b0f1c2e2f6c28e9543182a15ac2b882a303fa2034a218073114e559c959451d829212646d886912c2a559c2b5857100e6147400d4c15802a2f6c560808b0112550c5598027114e15ac438880d12860a6c5918447288601cc3e1826d0d2605e40b98ecb25062c0a5edc57309b2202c2e7958a86c74b9415181df0ae2203418288a685570d8cb0f82aa976334f469a8d4310da1ce4ae48b83182a2c3c58a8e1715c63d2c56c8f351fca3dd43fe922b0ee6058c2c193c285570d8c1e580391a8e35243408c77002a0aac3b546819a7a34d46a1886d0e7257245c18c150f121a0470b8ae31e6a3f946f8917d1eea1ff40b18583136e28645138e79063e2b646038b1515f6243445d838b05be0c6a340c78915aa2be4587877111722434294838b19b61f4c62c46359a6a34f439c95c91a86385c5718f3509e63dd22bfce9312850d8e1b180391c5e0f2c00a87890cce1dac1028bb10d8a503c5998b31166a301c70b8ae31e9618d46988c551a7e351469c8193249a206439c97230ff61ff445c82b10b5615fc264899c8c6b00e400a876b040a1f940ff82070d022f6c0a4829106ca02fc31a89091adb03ac7d14bdb802a35b4148868f17b6)) (q (ReplayFast.packedGroup 6 0x42bc1a38a648e132c346ff940f08a611447178b151e96148c3c48dad24da162440c8d2d120e36ca2c4cb0f1c2e496c58a8f4b24da2c346ff891f123a22e498d84070b121c248cf8a8b151a26ec59d89b09b672c3c70b925b08a611445868dff105e20645df8b7319f24a2c4dd907d25ae1aa46734dad9c5e2c5456c8b0f0f1230245bb8c531a5e34dc9268ef5120e33ec31690af068e300a6b6c0bd176a241cb824d57a32e01ca5dacb5d017a059415487890a661f4c5da8c791aae24341c09051187a0e4463d8d6d1afb1d7442492dc9adb1dac6b6820703fe15c49f44d7781ae0dba6b6c76b2b16081c2b594969aaf2ed464896c3161a37fc58a8ad91e962c3c70b8943128230f45cb8b4f17ba32346448451245649346ab891f123a22e498d84070b1241f26abcc89191a2f745a78b97102a20bc5ed876b040e07fc9f48b010ad60294039814f13662e644ca8d538e761dc25dac6671c5e324463c8bb51662385caee891f123a322c6448c7f0e7218348f04bb5a81e066c228845319162e5c5ee8c8d1912577463f8b6d0ca22ec631f8e7096db4c6c2dc8afb180e3bd25b0c2bb17312d7605e816515761f4c5ae4ac1a4222b04114947296bb57f44838b03abaa18fcb204abb8eb614ca46fcc970caa3262469c9070a65059646788d3107e02f415481650ed6081c0ff93e90ad615cc03988df15d604fc06a80bf191e241c6b648df85520594469883f0ed6081c05e81ff0f961f343c488df120e5c1429681ff040e20fc9f4856b0ae62d841c08391072a2aec41f93e90ad601cc06a813f017e0dec0758b5d18452aee581949715752d86103883f03fe4fa42b580730ae624345868dff16c2380c4a2886b0d8a2034720967b01120dd634580d502f202fc1ba836896c320fc9f4856b00e615cc346844708962bfc09f80d5017e2d741ba96192dc92d7641f93e90ad601cc346857315fe035409f890716ba17cc05f837501ea0da42178b6c95ff021c57f4b5d8ad601cc2b993dd15fe04fc06a80bf06ea0da4324842f19652bfe58180890732596a46fc78911be44ea56fc6551885237e9f4856b11be0e048288391292e31ea46fd3e90ad615cc63c8adf27d215ac03985732c3a2ccc4a1894510d61b14406967b11be1a2a56fc0731f2210b463e8b0101aa0da41d78661183905963e58165155f335c647890727a925366c68aea922b291459983db128614fe1418f6482cb02f4469883f0f961f341548789129a5bdc29f8165188514fe29f8915155d2b060ee9210957b100c19f83da955f380c0188aad98c21924632494d920e25324afc38b072a306a4acc21724892536a8a8b0d1bfe31e448a8937928630f40188c5a922b21ac5ae48d38f9644943e5900f017a1f2c3c485d911a62dec5e38c0d1a6234e466b8ca910f61ce448395cb19fa3c5c56a8ad91c2e2b8c59a928b079e32a46068bc716f6248448f8591104e41f43548cea879f101420383cf21fe41f2469c7cb0eb7241caf3468194ce46ea2eccc8f0a6731f4220c65518fd0aa63ad806a84a7318432a8c62817b1e2401c88150eba0aa405e8849218a212c0a0844104a6241c3f385d90fa614cc24b83f511a634c469f8d471a8a31543408cc091a7576c5878e1711a6247c6a448d3962a3d2c5878e17123e34cc62b8cc31a820c6443888ba8d030c6488b45d982821f9c4838441029e2054299868116f62f1c6068d311a7e351c6a28cd718e633f4660853b10e235e488b8b27163e0c5c1888f4b1bfe22e494d928b0bb11a06340932e8fcf508472a4681aafe050440a94430d8a125c1fa891f163e37fc4a09537234656ba299c7c31a9511060a092e12c7a125a129c039017a431442588490552094c3e98c8f102a1e24a8a8b0d1bfe14cc2208c928c6b508424b45338d261f0ca8a8b0f1c2e2474ad04253991e05043c482532842237c24bc68f100e0fc2129c8152512094c24b955d2885125e40a928904a624345868dff08835acc19dc6c528850c564388c8884a724345878e170d261f0c18a8d49198a094c63b4315921a2c3c70b891d1a6633646a08d1d10e218d205ec2a900721d7440a8789017a0c54483833b0fa6125c03785990b4a167c2998d3918aa11041cc8e748883351c69f8cc106325c8c362844129d114ce9848b612cb20fd44ac8d4b08821b14a078b331662267c70b9703123e330a24bc86525c24b8c166837107d50cee48388150fca5694a1e903d0b3216941fa86870d8a503c5998b31180e385c48f8496862b02f415480390eba1d6c3c483150fa614cc19d8c8e8a6714cc432806f0b3216949848b608a67106c166841d261a117422d823729ae2c04562801e8677205419d88650b3216946488c931c5e1a1c3628f7d1ec62cc47dd8d52867701c4a2b8423059a0e041f5844719262434700819a862b02f415480390eba1d6c3f2831510ca16642d28c8f0d0e1dfc3708d56862b01c4036945708460b34b0783b3261a03620cdce2f128502f61548039102a1e2405e833b0fa6066c4838459083a21942be85990b4a14cc5bd8bc7181a34c469f8d471a8a34e462a8c7319d633f42fd86870d8a4454b9194331bda2ccc5988315042a0d0c6038e1703263cd428186a91b1114ce01c833b017a1e2415487d30336116420e88650b4a1664483881507961a1c36287e71c5e503c7b18b351e96) (ReplayFast.packedGroup 6 0x1e2424f82bc8bbb081c6d191dc893f26b482f42bd908e2ed41fa827316465904a92880d10d6241cb79427385aa211c0ff90ab0ad64fa2093c0391246009c3c486671c5e127c1398d311a7e32a469c8739024e120c754897b1a361c2c11d87d319ae17745ac8b3316622cd46038ae31e96064c77791f3117e0af427e84ff05c20c6c51089ff14f6086c2ad828910012d66754897b281e1f9648396c48e1709cc013849f024e1f9449180392ad5049e1398d39007232a44918d3f1a62127c71787891982112c7a08b3316622cd459c8c0714863d2c4d281931dde049c639870b0fa6241cae5470b998234fc01382a90f12315418c88bb117e20542ea8bb507ea42ac245848f0d66169c1c0838f0352159c3b58c3503fe0d9408e80eb15d5049e6068bc716f61e2419f95bd07ee423c1ed8c5505ce073c14287d30436335c50191f309fe049a139c49f004e0aa413987e50e16081481e84391c3a1daa3f2c39908620d9c3ae82071b4624e2385c49f0e162ccc4cf878916b11c2e24f8273004e1c2c42d875d120e54cc96e470b8072248c0cd8b9d04ea1f94139849f1c5e009c1548bb521561acc498898b0e0a17ac2d3854d0e152e6e64c8f4119611c2eb6b87890e162d66483970324f51c2e39c818f0cce2c3c58a8ae315b21fec40089071dea3bbc15b82e9039e16e4384862d14ca0f5c5f08b59051509ce24f802704e61c2c754897b0fa6591a385c2730fa6127c4918b9b16661c2a5cdc907133e301cad78be3273650041ba470b8e1609ca49bd6ed18b91c2e01c892303361f4cb72849f120e19547f64273924600e401387890fca09cc40a870b1c5e576cb1d8b15161a3d2c6ff88bb2dde30fc18c8c9484e7148c139870b9d5225ec82f42739c5e41645da95452bb658ecb4583f5162a2c3458c8f4b15b237fc4d2926d03365bbc0c782732dae0bb45cd8c3f192a1ce43b883191be616e445d84930b1626ec3858ed6893f127c64744f1adce346a24fc9230072009c1548789093e13c41028f691c3a216c21c8937075a4b725dac93922ca1abc4c544f1893e248c01c802705521e242788e1d0eba10e48b2893712f6473c63f49379c5e551c599899f121a55d41c08d7689e338bc278893907ea10c463c95471f222ce44d28c8d187a42b463d44f189e2368a24fc9231c5e00e40138789093e1f4c49b8ea912f61dfa49bd2890bb33d3caa3449f9c5e1e24a8a8c79161a37fc49b40399246009c01c88471c3a216c3ae81410d6a10ac8b285d9245e4b8c7128e5701ae127cabe898b158211fc5aec9071f452b06373868a8bb3009c01c8e1d08561ad40a0884710ba2b043e985d907e20fb417f846b1c7a43ac00e4ac1804e00e470e842b0d6a050449188471c5e20543c48ac11a6234e439c83f107da0a0c22387fd25022bfe5738b34958338bc5608b0907da41642238f509583415c7178ed11ec5248e013905f0c4b21443578de6804f189401382ab1a8d18960138c9282cb1aa435389ae817b1b8431c4027804e02f43e98cd727aa241c31240bd8c4a02f40138ca91a8a059469f8c550aa631cc5608b39134a248c1c0839919820ff47c5492395822ce44d28625004e059405e8ca90aa631cc62a89231a7e0aa46be8bdb0ed6081c0ff93e915d615ac03980d5027e0da405f83f5085e03ac6608c350632112c1c7848a95831894491802702ca02f4654855318e6241c6988d3f10e20aa44a18f411282111c66086c52d8a0e646be8bdb0ed62b0410381ff06fe1f0c9a18aea924718940138d3102ca34fc4388d45017a1e243338d390e72206457f87d319ae2d74102839b247a0d9c1fa8bb515aa385c57189230ff61a4c2a69686976b4dc48994b5d99ae34e46988d3f10e232a46068bc7290e3e745928b1f0e0a301c6ff819326e2503c4a191c909fe114c7384aff82ca009c6a28625017a32a42a98c7318aa1f9469f8d39103234c439c88710f122bfc6608399120e2d745988e1715c63cd47f287fb0d260fd42a6954e96bb33f42918d3f1a722064698873910e230345e38b7b281e250c8e4935725161b744e28ceb152217ec1e78ad515f249340c988b9215e467c1a386a727110f3e70b8ae3079e3f9257fc3fd28d118966478027976a009c3e9875a804f35b45ae8bb5017a059415487890fca009c4868381120e352c2968d812b3e18946be876b15fe081c0ff956727ca4fa4990880c95ff2f6c3b58ac103fe0dfc3bec0eb00891896b57837510e22434312858916662cd440c8c071e9622ec1218eee8c4b5abc0cd940f06ea114c22886670e0a162440c8b6d0e1218a43128ea307ae45ca384cbf1175639c22c4d58d19f10dd69358cfa804f148c38489072b3e241c5868dff161e385c154837510d616245ed876b101a202c10381ff1c8215ac039802701125bd406a9616804f1dac103886b101615ac03981ff17b61b1449f956f004e21c43e191971565162640a875d10924c7ca979126804f2f6c3b5880b040e07fc2b587c31aae009a1bacb0d1bfe0aa43c489431e822504223845108a61b143be8589102a2f6c3b5820703fe4fa42b5857100e62bfc09f83748efb1b1448382a9197e1df41cc8d7d17b62b043b5837f040e07fc3e19343004d1c265868dff162a2b6458787891c5e066ca07845108a61c245bf8c111a66315c69d8907249a1ce477a8cff0c5a))) (q (q (ReplayFast.packedGroup 6 0x4c2c5e88c171dba3bd499f9281057e16340b18b9880b33ddc2918059072201747558c7b120e49ea02ec381079a01745ee8c1100b62b5477a89070c522fc21e6c87b128250cc599823f1ede4c2c880405d872221ec7bb85230cce106456a8b311dea4a0402e8ac71b5e371c1e644198cce390c70b8df522022f448dc8c171dba1634383861902c646621e6c5b90c520f341748dc521fe1324283855b14ce29c21e6c5b90082063c04089bf14aa29cc22a8be30a0e287426483d7100101767778ef5047e18a498590b719fd016e7218e172659016643d834b0cce2434a568f63161e2c545868b191c86268456c8dff134a37d477a83cd12323aac279805b00b2025c02e809917ba2f948a384931e8207841fa841917c20d9c52692cd073a2fe432f8b4289e74a040c785b915c6085410b803f10f628e44df84f3142629cc7a08be31aae29921e6c90d161a37fc9408b1515b23bd45878e431bea385c43d94ad042a085c7b1834b079a120c5da84f3831e16e45718217007e02044df8a5514e611545f18b7d14c90f363628667079a13cc60843cd831e16e45718e17007e28e44df8a1314e62f8c53283cd1aaf0d24032828b21e52f8e2dc862d0996141a5dacbdd18220e649964b7d868e0f5c85d84c91b890f361e583cd1dba47621a4ca6714260d225acc0272b1d20e62d1806a8a3b06fc7084321804e3ddc45587890642246428e8c05177e2dcc6918d2d18de314489681ed071620544868b0f1c8628cc3aa858f19ce13743858cbd12f220e415790e11b463294574c421127520e61c5883915d22bb44db80cb239a3b341ae470b83da0e2c4868b0f1c861d5426e912d0b1e2c5456c89a1227a2c644d28b0d1bfe28cc2ee888503ca113c38541e5871626ec574883900c2501c1a181e48e174c3c41c8ae915da26ec4db8181081612322eec1ed071624345878e430eaa137458a8ad9134244f41c5890d162a2b6492687710ee62c346ff8b0f1ec6250c2dc818f147242ec8ae8b508a3b009c1908f770fc61e2428e8c4f18da34848968815104633947558c6d189e0e2c4868b0f146634840f69709194632ec4868b0d1bfe2c3c5198e4316de2eec600870b110217744a2844f20fe032c20583608bbb2204441890d163226945868dff0cce24fc5ac863f0bb92d660c086cf091a34541fa86af1dc11c2e65d890d161a37fc7b18943031e113438592cd29e1293e0b381c08e171b1433386230bba1b3468a86af12ee4b122eecbbb18021c2a28ec3211d56009c3c495db162a2b647778b0d1bfe4a04176887b2d163bd42dc803f13422c3c5718a331c8641647bb86672b1e37d428e8bd91876317c6318a39249a112c76d8a1314ce457453283498692003c2ad87fb1002208c73c451d85da063c2dc803f114a14745eb8c451376020476d89af140a032c94b821a8a3b229417685b9229200c489681ed0bb90c8601387890642120c28e8bcb182234cc6948d3b18ae556c63a838b121a3d8ca568b15161a085c56c8dff149e3bd228ec321004e1f8c3c4851c94bf24345868dff162a2b647b18771128628e42618a6b09c9293e94085b9031e00c4529451d9eee14746028bbf1a4634b46378c5119ce0e2c89681ed121a205458a89a115b244f43288d171246288631f8cf89247199c311899d10d6248a4cec9830be21b8445687c30e49248e4868b0d1bfe2c5456c8f630ee2250c2dc818f0e171944738451d9eee14746278c6d2a1a348228ec87b0a3a3ddc483957307a62cc44a08d4b1f461b14384c5f1295d0f4e40f8e431c2e2b8ca8b930b182e3b747ff83f50ffa184c1418a6506a60f4c62e865b88b20faa28ed515161e390c28e8c4f18da34840f6930a8a3b5454587905710f63d8c36284f3190d0c860138f770f12199c19095db161e2c547218ae315b214746088d331a5234ec8ec8cc318ae4c74aad8c751dde3bd44aa83cb089a229489685b90bbb28e43aa88211426299c2618e790ab63712279cae31c2e305c2798dcc8a3b1e2401390592bb62c3c7218e1714661c24333851d06423ddc38595db161e385c32d887b2d162c346ff89070bba537477993ef19b91c2e01387892bb62c3c70b90591c8628cc38486670a3a0c847bb87050bbb241c2ee47099eee348c65e8c6f18a2339c7b89517081a07b430fc61f06c11776aed8b0f1c2e177432dcc6d197634842068edc8bbb576c58a8ad9161e2b8c70b866710f63bbc77a968b05da16e4362818f0e1258143168a6503a2177434986870a9a37345fe8c6b068642ba2eec91d1242305c4128bfd149e31aa28ed5db161a37fc58a8ad9161e2b8c70b8e4306423ddc643865b1f22322c6448c912a2e4cfc985893f103e3bbc77a8c171dba130c2c682bf039237343fe85b9133a0a2a24fcb3123c2297a20bc50f00910af6a3f9011184909ce6978eef1a6d09b60389456824f0e441c98c18804f009c467403984e61772013c0270552248c01c8127108e1dac1368d311a7e21c415e87d303f2080c66b93e91b4615ac8ee89312a6201cc4c5816b0a3a1a2a15ecc55093e32a469f884719822ed47a0844b04e62ce420b8c7284db0aa40138127108e1dac4918039057a07e4101826f04da4fa46d1856b23ba24c4a988073131605d40b8870b120e048c7d1470b8ad601cc0b58da316f90af61548027024e211c3b589230072) (ReplayFast.packedGroup 6 0x42c2918789121a2c3c58a8b0d1c862b646ff8df51b02025c37086e70dc62d641228f631cd625145a8886b19da32c449191b913060de40a7907d193205043f38c7e86f3400c1bc4b51921a2c5456c87311b022c346ff8f631cd6251443584470c7e32cca33898306564eac25d8cff16a210b46324b5997da276631f8bf0848b24345868dff241e2c5456c8a570e6236045878e431bea22ac1228ced19ba326449191b925163d8c4a2886b088e113c6b989b1029e400c039829b245a3c52122c90d09061cc458a8ad91b022c3c7218df5161a37fc3f4894516b246e44ec4097804e1e244868b19134a2c544d080590fc617c452f810b012e09146b68cb10f022e4a6b6c789121a17c452f8f6310d62e4c6619701161a37fc4a284471cd61e243988b1515b236042f88a5f0a46188c4838b51208a317c625d2e117b30fb41f5814114d5025e2f88a5f0f12025c5ec42458f1224345868dff241e2c5456c8a570e6236045878e431bea17c452f824519da326449191b91ec639ac4a2886b088e113c6b989b1029e400c039910d1e2a0a6c0a48d8d1609091624187890e62243458a8ad91b022c3c7218df50be2297c3f488ab189646e44ec824498971e2448685f114be22ac5acc483162a2b6452b87311b022c3c7218df5161a37fc3f48e6b128a2d644ecc9d90e1631d25acce1712462ed2085c05916b2042a5f2d67518892d666bb8be516b12fe67558cb097c719445f14bd58ca22f546344be59aee2f4a5f1ceab196d2f56223844b193e39a4a1f8da297a719448b7410b821613ca52fc843002a297a5d6cb471361042e0858d90963b20d4207891e8217042c58e8b5999c21b2c2ee8cdc963b19448ef4b1797da19445fc410b96b21b1401380590fc61e242f8810b265624341ca81e513060634356872483cb32c4942863f2ae106362f88983172652bc396888f112206dc5ea410b804e1f8c2f88b590e621b1402c8b0f162a2c6472189a1134a01ac0f2834b14be0634085910094af085c443933093b3111c8ec92e107d63ec41f6829b0416228c1b64245963226945878e43163908fe2c88750821717c452f8789021608fa0c6c5f1012e0e441ca8be5295e2f4a04bc789228e07845ee80972a5e2f9204bc099012e295c248410b961e248c5868dff0f122c5456c933f0e62360438286c50cce312c4a18e3110d618fc5d881811726042c1c891e282171b145c9818d161e2c5456c8b19134a2c5c4ec810b048a32ca5c9c5f113062c1c42288ac960f01cc0de8bac960310b422c92f507d629ae14d8072848b1b145f192848217390c8dc87890e6236046fa8e170a46027c248848d136226bc1fe8a7116fa435453289c70156029400785070eea08f41228753021620545358c9b184e2c043e1807303762e4a580c29b221a36345834a6b920e31e43bd829b221a36345804a5f908615ac35685a694af026404b84470896124c5f083f507d63ec41f6829b02921f0c98a8a56847f2c3c4918b0d1bfe2c5456c933f1c8646e46fa85f10e0a1cc436285230cce08fc52f8391072a32c4a578c2494bf2c346ff894310d638c45f68b1515b236042f885dd19ba1b746b989b1029e400c52a8cb1130622b43e18d6c94ab2c644d28b0f1c2e10447a989208bbb241c63f423f97da1cc458a8ad91b022c3c7218df5127e063c998924d0ee216e451c8e71010229ac3118503215e18b452a84e514ca46841a3823f0bba1152491ce171c8620cc8c694028bbb2fb45878e43237237d458c89a51c2e2e6427284112342099c11e969a83cb1e243988b1515b236045878e431bea268451986c50fd222ac5ec892318ea33b44aa838b0bba1c2c896913d0eaa21ac4428cc30b1e13745f181e50dba33fa491c7890e622c5456c8d811246297a6c0c041007e1dd2491cb0d1bfe199c3828c4b128621ac71886c50a4618fc5a88c6517c641644914b518e622c3c7218b47237237d458a8ad91c2e07b404e8755136226bc4d984dd14e22df486a8b511329248e5868dff162a2b6499f8b0f1c8637d44cf873112464a148ed91b498971cc45868dff162a2b6499f893f031e4cc43b8803f18952f665ec838b2291297e5868dff0f122c5456c933f161e390c6fa8a331c2e267c2f887310d8a148c6318ba71ffe2fb41c5912d169a46743aa88151932297c435893f23b632c44c188ad0ef535f66d194429aef1abc4bb93229adb01cc6abc56b0b4d312e2dc8bb0813b105404e4be3930617c44ce8725108a1f0a035c78909b63c3c0354bd785924d32491c6e112452ed604f927480b301645104b1da61e2c72510cce71916241c5104923930617c470b8923102a495c3924b7d802208542838774968f138c4198750949b241c645405980b213ca383c6af12ee50b2279cc890643241cb57405d8b6a131202cc321004e1f8c3c4866710f62d6402c8b4717ae01744a08b33180e267c77a841918ae3aac62084f3187910664a08b3115c6385c5998f6f1e3e4c2c5e88edd1b9a163415f81630b66427c262405d80ba3aac6208c3d083213ce4839702883321ec5868dff1e8230fc48392cd188e1b2c62543cd90f62434a568b0f162a2c3456c8dff1dea4a042dc844d031e02044df8a0514e6086c5f181d114c901765eb8b4718ae0174486838100b62b5477a8629240901765878b15161a390c70b8ad91bfe)) (q (ReplayFast.packedGroup 6 0xd266548c551a4e0d242f0ceab19810d266988d3910f63d046478b33146a2cfc1a48c728833016404b8c8f259a450a1a4c7070fc9062604b8eab00b233ac01387e3012e0d2400a8bd518aa349c660818919523854639870721562d444998d1b1b46232c8868c8f0832194c61a4419873a0da41b380d3059225320c4c0270fc6016404b801517aa06246478bd3034a11a434688fc8313016404b80270fc600545ea8c8f03122f4a1e9c61d06b90d266bb8d8c832729cc283409780b2009c69387890cce351404b805b80b634c469c887b181a2dec20c89411e02064a02dcceb004e349c6a28d39103e31546988789069233041e98ca900b631ccb568eba80b72dec5e38c0d1a6234e4647881f10f61cc4333839900b62b54598819310fe49349408a3922ba063c533890719fa42bc1a38bfb1456138c02e8ae51b990f4e6608d3118aa34e4647887b0e620f2c2f083d30732016a2f0cd391a6230345e38ad51662064c43f92810b7249621a4c0271a4e351469c881f1a6221ec9d48ca906923aec6b78d788693009c64787890cce0f2c8998d311a4e34e443d8d45163a1cc46068bc716f61b6c36e85fb069211346b98a130bc20a2c92681d318062b522f0c81f0ffa506457284111ede2eb21a4cd311a7221ec6938731181a2f1c730928109c62ccc5988c0714562b8c777887f249a0d246b941e589f6064a0c4c46b08d223f42b8888f1b6a203a04bc09720bd03ee6b985e103021c3a04bc189004e1f8c02c8d3114962df46758c731a8a349c3988c550f12079467e85fb012e2ccc7b791b9168e03ea04bc945012e00c465440fb98e6349c6988731181a2f1c5bd8b3316623dbc2938a2b1c2e03ec1a1809d21f1025e2f88a5f2842025c4a241e5930617c4370899d03ca2c1a5bec02700b231546938c7303da35146988789198214ec93f8b1d191e241c133cceb1a8a1cc46068bc716f633f42fd82670e622df45998e6b13c92df651a92c70a4e28ac1b084dd0686362a525d05f0d8a315469385f114be292c4c18b93111e2c1e44888fd036e1cb2525cceb18e635143988c0d178e2dec3c48cc10a7649fc647890719fa1b6c36e85fb1496099e3538b471ade099a525cb1d03da1cc44f28a35180e4b1c515836114ae13741a180cb27f1279659291db0d8711345da41ad910a14143b8418980b2009c6938d310fc606240d69144851b1cc4146888715ae295a146cd73137e29cc14644a1a37220d45c0428d94261fa44d8814f24be101c3618b25163e1a2c6038a41024a2df414683de83cb223c2f385131f3106b62f88983035a1b9c37188fd112212820d6c5f114be10b44c18b0717260cc4447889111fa06dc7768c8e831333ac3f48d450e6231546068bc716f61e243338cc1163a06240d68ca92732483c9cb883316662cc43548c0700ce26cc5418c8f120e33f40f2855f0b6622143b841e58e6217ec5328347068a265426e850313c906b662a8d4519822c74398852311561e245f28d1b0d4635b40d68c4b00e215ac2f681e510d6223c448894111fa2cc40a38e17149507964c481e4835b1a8c6068bc716f6111c4a28b3316622cdc6038e17157e295c04f806713622a440d685a9191e3056235846911f906b66b985e1035a1c3a5f2c5f114be312c5f286e3182906266a280150d8a06242b585ed0b4e297c34996c50e161a440928d911952112c1fe8a0d2ba62c7c4358a41101e0a0c1ef4d91a5ca052457541899a8a33ac0c48d8da16a5b126b6c833168e2e066b7933883131b1458e87e9181a2f1c5bd878917ca32a422583fd17f21aa435389b1196e2ccc5988c0714ae323c5c08188996f112c6068bc71c62250c4438d730dba450258ed1b91ade2c720c4ce43148646e44db89b1143235cc0c483df273e0f725fccca907fa1fa43988c0d178e2dec3c486671242574c5928b1f0b7a221c7b78b47191e241c67e86dd0bf635cc50f8a67068e0d142af8991215e13744f24be5a5c22f946d893150d0e2bac2b882a3112e0fc40a3919497cb1f0c14d8d8d261a0fc4575868325c92f8e14c95808e1715cc28c4635828218d230fd42117b1063648390508217241c63c4097888e2f6202cc059004e1f8c0858097189e3484672818d1aee55420c6cce5031a17b452f9550831b34cc67287890c3e32ecaa88ce5031a5aba30fc39126563d845878b0d1946390c70b8a331bfe25142238bd907ea4b8448f892118da4adc0f6861f0ea9025e085802700b21f8c04b870b19c635dcac9470b9aee2f946bb8841002a1e243854b178b5a1dc2385cbd50e162fe49958f61161a32646ff8945088e2f4a385cbe30e624cac5878b15161a390c56c8dff1bea360458b870a97ab21042b585ed0d66169a385c9450e62210448c87e911561c2c5ea4bd397b250fca614b51a15624e204bc0272b1e025c6c8418d8cb21b840c64097812e2d448c24b599cd641f44a24b51812e2f4a1bcc6a924b909163288cb683cb542c47382f5101d025e085802700b21f8c2f88a5f012e0e041c8838b072a0de40f286e10dce1b8c12243799962318c6128983085a06fc95e84bf06621f0a122d701130618fc7d18c8118ca519c0df8461085a12e20f2c5f114be07945868dff128209144358b93196109162f88a5f128221ac5c992852e0107962f88a5f031a079204bc059004e1f8c2f88a5f0e62) (q (ReplayFast.packedGroup 6 0xfdc19f891484cb016427986af1316368c35a82d520010796279802700b21f7c3c4841903ca10c41d68b691272383c1d684311c020d9a0f2c4190c6230d402c84f3004e1f7c3c48265168a323c1cd81e5131624d44988427215610e42cc8dbb2e29079601380590fbe1e2420c8d3f0c6230d41328c8f073613cc5a28d39102e330469888710e6207942138ca91e822ccc5988f6f15c61d4c3fd81e10a9a5c520f2c02700b21f7c81e8059004e13cc49c8f8f1a7e34e440b87dd0fbe1e2413781e4968b1abc552cceb0ca6346a132c419198218c469880591a7e21c439884f3004e1f743ef8789168a262c3578dcd00de2f4c5a88ca9102a3d045998f6f00d61d4c6e481e104c918c620c805909e6009c3ee87df0f120ecc3188431154a2da449c8e0f9f1e0d9c6ddc8151a621cc40f082010ea601cc56385991bfe3b9ca074631804e01643ee87df00a20ecc20c8d311a7e21c439884f30f1233043188d39102e36ec707842719523d045998b351ede301c7a58faa9c1f34fc69c881700a20ecc49a893913163e3c1b381e59a621cc40f082010ea601cc56385eb0b4637740f285429b77016401387df1b7613ca318cb45131637646e6441989e6009c02c87dd0fbe106421888391c1e2da449c8f8f1a960eb41b3826f040201cc2cf85a30b32150c31886869c1f13cc20c802700b21f7c1d68e5d16d238061d681f71cee10c449c884d1b06213c6f880d52d0e15cc5444df18282405404b4b69875a10c4b558da2954b10c40288dcb168a10c43598da312520804196899d2daa54bc0fa8238907325ec77b44198832352c2798419004e01643ee87df10723e8a132c4390f1240f45b486c5262a01bc5a8843906ce0db413280d502d22a94344880703bd2f4e357806f16a201b45e9809728860bfc15186e30dce4faa41cc789076601446ec8dcd1eee38048558839215617ac2138dd900a21abc2a18e030b4e20546f8968726a5380e2b185670a4138063578939102a0d9c10094451be30784100875300e62b1c2f58ddd0a860dd486c96ae9b9b1abc6c180151b9a24e26ecc3b301ae06ec80c4dcd8d5e4b24855892b1aaf17ac6ab4dcb9272547c06b8d82883313cc01380590fba1f7c20c84f300b2262c01387df0f12372c5a28e2f1b9a11ec3628f63120e50ea6e6cb451c5e1acc6d190ab040224cc81e82cd2aea2c346ff819b2a8e111c97643cd879a3d8a6e5c4f300b2262c01387dd0fbe0ecc0288dbb168a11ec49889350dee3e3c21390ab038a36f4b4381229b770ecc3598da321565aaa5a2d3e3259102f605e89071689106637086af0d165b9c21f84192c6237244838dba9b931b84357868b2dce1c2c2b590ab16a2213c6c188a3027e0db40fb87b69b8b0f347d944198dc21abc34596e7120e10646dd8c8c9b8708040394dbb9c5e153464592eb15ce2cd44a19547088e4bb473481411b8510661d986e10d5e1a2cb73856b21561064451951e89e701640138d7f09e60fba6dcd6ab00e536d668c865f186535de2428d1889e713cc01380592b1e35fa279c02700b235dc2798d7e9b67175445c4dad8baa1c9a6c8c659185d362e10f94809aef01646b68d8b004e35fc85b8d769b1701646b68485004e35fc9128d778c7e32da0b7c16f02e20da220cc2010e16106496e80212d224434b5f93209adf1ab42f587249adb33a42428cec996f33ec2428cfe97f315342d34be5815a033a5ead0d52926263a330c66119b5016602c88ce978300341a281cb07b60f8422481349773140c4f34bb5834a44125d6c2ff07d92e4e19f8a1e97032f047084b7d865622449d54b0785ae4b7255fc1bf28512abe0b5868a94bf508422d84ba9497390c51990df14c928e601080d8933b0eb41008276929b196461b48d1942239e2465c655199d230e1fb838709151f9664d833f18c91f8e0ae82e28e1f31749078c5e8e0f116430f46818bba579a24bc6810ab5016624b80590fb22aba367c83524a91b36657865519611b2e5f691988c6b14944d745e1804a51aa14cc9831c1d07d60fa829905b512861dc81bf097d125e02c87d9157510663db80d326a50d26667865519c50a360bb807284cf12649dc801a81f7025c2b58810812f4f4c039405b91a654da02cc02700b234c46938c55012e2054468805b1082216442b8d391b4621ec07d894116663dbc75d8c73031342ac49a40fb80b6025c42c8da31082234402c802725960d2202dc059004e349c3c486671a8a016c02c80fb1a8a009c04b88c3102a349c69887e3108a400c421818920be32a49cc8cc10f862ee20c4c14f18aa1b146548d450e6230345e38b7b0a461e2467581891a361b2c36686cf1ada128483e828c83131b146548c0d16f62e4c6608b1d263e2fe458f86a71bfe26c465b40fb80b235140138d270f12199c02d8059012e22ac42290031086009c3f18d311a4e31546a28189029e20543988c0d178e2dec291878919d6099c68d93390d4635b42508b25163e2ca44d88c071bfe2afc5468a571cd603ea133c0271a62349c62a8d45031205043c487c30ef61b8420c863518e607b46a28cc1163a14ec93f826688334b8424b4189829e20543988c0d178e2dec3c486c519d61dec68d86cd0d9e4ce46b684a1164a26c46038a571ae5025e02c8027012e062420c834918aa323c6548d270bc2385463987072285) (ReplayFast.packedGroup 6 0x3dc03580bd131624c205ec0150e16355c37096cd0d16293c3938537017903de03584f30d5e191402c83cd09e61acc1328acd004e01643ef8da3065a07d43ee80150e161abc35a806b03ca1e243db8db50cfe2f4c122853904de18e4b0896d501ee15c40194bd3921a2f4c8a196c697a746dc6344b4598ba0e3460f467f85364c321e6c6f30cfe562a132c78900b213cc357898b02262f4c438806b120e55d4586956d1bfe3e4a089c6b3283e24ca035c4f3004e01643ee87df0f12014403583b9022609946988d3f079a34e46c68817281e50ccb918b3304260c2c7b7931704ed176617e81dd04710f3603583cd004e01643ef87dd0bb213ca575d07321110f3601380590fbe1f74279806b02260ee402883cd004e01643ee82650fbe13cc03583b900a2079400a8b450e160ee402886b31b462b3419681f515d603b408f81211fa206cc710801b226a323a6ddcb0f161a2b8c6ff92eb1df615347734c9f8506373a1e6c84d1b061ad40dc8123024205a41e64b459272108456684350ad61a3cb439383023d17660898d4a879b38842fb868f0d1610fc90d4265804e01643ef87dd09e601ac0898d4b004e01643ef87dd09e601ac08985dd0ca243a2122cb0f162a390c56c8b0b193e13ec9c085f70b861a44b0881490115044e1dc80510d5e25ec0df8e9f0e52436c37186e725fe5294019406b84ca01640898d3f00d634e440b8d311c5e009c3ee87df00a209146c68fb284cb01640898d3f00d634e440b8cc11a6238bc01387dd0fbe01440f284f30f121abc1228f411f664a0465486c5088e323c48383a704ca0faca0f85eb1ade24ac00a85a71c06150a132c283012602846e7827715ca084c6038eee848b1e242ec411380b201ac71781e50f120f346dd8059079a1e2401387df04761f7429181e500d63ddc132805102262054122411380b20f344c581130f12009c3ef823b0fba148c0f2806b1eee099402884f3168a32f440b8244968b08ec0288e2f0f12148c132924f28022c346ff8f4112621acc122941f102e32921e6c78900b2009c3ef823b0fba148c0f2806b1eee099471786670e0a0f3465d8c6d1a5a0e1c40b8b44879b009c02c87dd02261e243ef823b0a4607940358f7704ca38bc02884f31c1e205c65e8c6f28022c3c58a8b0d1c862b646ff8c9f1e8217aca0f8ca4822701640358e2f03ca1e2408983cd1b7732ec63683871ec6479ca7843cd80b2009c3ef87dd09e607940358f770226262c49988150f1208ec291826500a2091692783cd048a32c21e6cdc92801044e3c48059004e1f7c11d87dd0a4607940358f7704ca38bc3338705022620541e68cbb18da34b41c38b45a56a24347568f63161e161c2d78ae3009e1fec5458a7b09890f3640a802700b21f743c487df0476148c0f2806b1eee383c132ce2f18122f0c6978cbf18e234dc1c383cc80d70794279802700b21f7c11d87dd00d634c469f8c73198209941fa8b4513160b9c6cf8dba85cf21c43988c73178e2dec654844b067e3d045998b31180e28ac5218eff1616132caec83db016a073c173899925f136eea0f8b698d6624c25a2c051168a360c0dd817502460e9c6474b458d5e21c439880151aae507c6758ca9067e3d045998c0714562c2c2fd84fb2a4e33f2132c05900d63304279826513162d146c186b512692d1649984f284cb016469f8d3110e2009c3ee87df00a213cc3c486af022620546c1884f04ca32a47a085d996662cd47b78c071e9636ea132c14128861b8c37388fd05420fc2089c4f30d5e24e2035c1e509e61e243338b4507ea01ac2ec80590226262c132893109e5044e0358b4507ea079427987890cce044c2ecc8151b3e383c5b44113804e01643ee806b168a0fd413287df00a2079427987890cce00546ab941f16d221c4089843b037605d40918381074e17625b4cc01177632ec6368ce52dae328c1c3833f121a19ac5878b0d019628cc5218dff1e82251471889bc8227044c43882d105aa2c545868ad91bfe3bfc1098277074e551a035cb4504ca0794279802700b21f743c48d2f197e31c43988387121a2c3c586899f1c8637fc0358bd316d224ac6c18d9f0376329c39486c52de92da665f8d57283e10646534b4584ca13cc02c8b45131624d25a2c26503ca13cc01380590fba1f7c3c48b450c6206ec49c881516d2383c65d8c6d2dae328c1c383f7067e24343358b0f0182290c89c817a9c1f009c02c87dd0fbe01440f287891b92044e48681131c02500493d4e0198c6373631f8c649b9321c43c48b0f162a390c7a58ad91b7722e42ea8c9e96d306ec036806f00a21e24a2186e10dc61b9c49a871716d20e044868b0f162a390c56c96af193f1e24398887100d64d225b4c12125fe00cc2348bd8968b1e243338c09178632fc6388387121a2c3c5868a33148637fc318814f168a329c22583f71e825bd471889bd19d12d1603694430dc20dd2318cd83127109960f284f3004e01643ee87df0f12368c35a86af04ca2da421482d1193e0e041d3890d161a37fc3188b44993f2f4c02882770426327c5998c07133e3bfc4868cbb070e31b264fc631193e32ec7a08ca2993f084ca569143251118c63188bd39a3219446744b6980b213cc357898b0d6a40025a2cf93193e194464c463190d6449c438916727da328c1c3828307ee0cfc89b44198896))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x5cc3e181c1011e023499b88eb11d221144544f99a0be25f47cc501591f631e2809cecd188d404647a8d34a01f112c80645bba37a16ec1ee4d779a3a344c68a8d771a3d35b66b68ce2a01b0e140648ff7a482476a7f6c5fb1f77483c7d6d07316613eae521912881b302ec0b480d89f3b1e449854f8b8b4a3e2a7ccc26d122d3e2e2ce88ea97cf100c5f34f85885e4a82557c79d18992026635881718dd1f866358c3b1f2a317a136c5d704da1f8440489730d5e3bdc4988aaf1c3920262eb87e111f220227c0d16516d242aa3f0c5d704da1f8482f89730d5e3c3e77b893105b236fc21d81710e5136fe77b86af1b7e2b3275cc5531a551f8613685d70c861f843ed8eb88c8725cc3578ef71262190c85547e18bae09b47b087e11e1e3e0447c8f6a9f0325cc77b8d6f21553dfe7b089751eeb0ec4a1b4d1799ce33e431d8d169ed732147b4cc810c7631fa7b0c9711d06368ca174eed8c7a3392752d07d1285398631e8cd084db09b47878c8884db175c47a8ea504da175c77687d10f9e39847878c7f19264e1cafd965c9ddb175c47a8f0f0bae3d843ed826d1cc2175c47c96511cda1e247768f690e6212144148cef19b6455c2708bfa9ed3338c7b2cccf0c7a33d27b0c26d1cc23c3c7144f5bac76350a7abcd4110e235227a9cd2510e234aa7a8c08f2d693cc62d288689dc342746804dbb99221214643490f9b763202154ce2f10da34f2136c5d711f2175c77087cf0552398481887cf1226243c13687c30d0e1c942e085930be93cae16782d106d93b8677090930bad3b8677090690bad3c3e47d85d69de712146494eed99f633a4773c63d19a93b862eb88f50bae398447d96a719253b466238cb318ca0e0c19f8be69c2b38546404dfd92fa1f543eb8ba5077a06fc090872d25fe06846fe4ecd87122f9a023c1d9008d3ae675290309d5318f464b4ea591f2175a751ce37190139862eb87d511f238f671e90649cbb23ec6444e3d91f638de63e8e158c7a31fa707cd0110f633e26fad3cd18ed3726669887b19b53716673887b19dd36ee6038e7f18f936d642389309b670b3c16a84ba96d3216c5b448cf88ca119c47e45d7919e175a6c6d10b19f935f6102923c838b059c0e24d5799ea33ec9758cf710da33ea634d1dd0d160b544b3c16b00e511ee357896708f5285e245848d05be05fc50b423f8b1a08fa552c21f2a99200e86288030d622a925e9c63f18fd2d364258b4c96bb227c8144b4d8f864f743434aa582761a22540c1bb0e4d293e39c8eb893ff15c4597498ba18a176a467c059120223fcae647df832e068409045398a720c6a3eec3ad2c31191619684b48bbf4efc7d145dbaace2034720876a8baf5bec02c45ad87fa385c521931f07b620548e044f387162d32261c1bd0e550c761dc84bc85d7589c48f41f5826a38dc18e41998ae606620f2c90118fd02f6076804480d72b647a5887526620b8445d4059919e009e01380592b1e349a02cc0bd00d630d45528059017a34fc0fa8d39102e34c443881e518e6009c3ef823b0f12199c67584c3090613cc17594331f665c8c2718b3316622cd41708f6f15c63d2c45292eb11720c6c2d584c50a732a0451344f389e6130c4bd86c50d5e11ea261c06b017a13cc3578059004e07d429c8f8f1a7e34e469888710f123e8c66096e70986153465492eb15fe3d0229cc059017a34fc0fa806b186a079463984f3004e1f743c48015154a34e440b8d3110e21cc45e38b7b0d5e33ac29c897b12762b3421085eb0b4e32a42a6833f25d62b945738ae31ede28ac8878b3515f2375c30091c91282250c45c81e71322185a29ccc3519d60324698887119820e1429c8ca9067e0fdcaa98f408a731abc69c8d3110e23e8c370901b0987205cb7386e10a9a1a2c975814715c6070457c8db30e4d09966c186b51b3e24d20fac06b017a30d455280bd1a62016469f81e500d613cc01387df047607d46c1884f1f4631cc3708d7d0bbe32a466083f705cd07d627986af017a34c402c8d3f03ca009c3ef823b0fba00546ab8939135a0fd4a0f82e7198102f605e806b01ed02f603582450f12016401387dd03ca01ac3ef8523017a099471783cd102a08ec382963103ea24345ae96c683eb2c3c58a81f51c863d2c56c80631bae22ec45c8b0b1dfe079c17085ad009e2a2c4ff821a84cb1e2401380590fba148c27981e500d602f440a8d83029e0f3413285390986243432289072d8d130e4388b0f162a07d47218f4b15b237d46eb940324da22e42ed8b0b03de175c03384c314da29d4272863b0a0d14e6132805900d636d2132c059004e1f7427981e500d602f440a8d83029e0f3429187890e0a58c40fa890d28020e3461085df0dc23e8a0fac871161e2c547218f4b15b237d46eb940324da22e458581ef0b0e16b493840bd80d60794279802700b21f7c11d87dd0f1202f47bb8e2f04ca07d46978c6d185e34b41c68dbb121907d61228523079a07d44bd8ea483eb58c429c96311c5e07d229cc90d28020e3461043cd98c609be32c8c1a84cb01ac27986af048b09941228c2484cb19643288c2a83eb2c545868f4b15b237fc9368d8103ea0e3432c8cb11b8a339a122c65f0cb233820facc2118620e1c6e240bd80d602f407bcc2f0cb2339205ec06b1f4603dc2798059017a54c42b58f24817b009c02c87dd09e6) (ReplayFast.packedGroup 6 0x114c16082b713ba095220cd13d05ce260c0888ceb083233f223dc2e7227a0444654847b12f636fa23dc745067e33f467585fb1a8a100c50f8ac7163e11ec69f8d5110521d4430c892488f733ac67e8983083318f45c08cd685cf44f40888d3104da0d2c20c86af05ce1cc439c8d271a7243a48ee8f8718d10b9e89e84190d5e04446608ca9067e33f467585fb1a620b9c69386251a7e11ec69c8847124e351c839887116623d0223dcd3f195234c4436847b1456351c5998f4085cf44f420c8111198233f46758d310a120b9c8798d4685cf34fc65483f7069600dc17345098d5e25dc31e92c519ad10660888d3117821ce469c87311a4e1cf439d8ca91a8a330489e8cfd19d617ec136863d1f46335c20c8d3f0bc2176c0a780cb0d52027c8628b25152e28d431093670a1117863988d27067e0abc418831724b61f0c5928b27146a3d2c8548c5500a217842ea87270a9606ec27780728bc323043b788bc8bb734fc6a283f7067e2f1c6068b7b2df6351c43893a91e8220bc5998a351f9514fe35890c4883304446988bc10e7234e43988d270e7a1cec6a28ca919820fdc89e833f19d62f1c6068b7b04da20fc2ed85e11a8e106451a853f0d4e1aa47e5453f8896574c29f895c8bc320fc0888ca904da44f42ed8d47083228d46758c0d16f62f1c5f38c350d1a0cfc1a582af2152178462a85210296407e2f8901e9f9726bc4d9898f13f203141ad835f070607ca2edc83f12da22344b088e11016176c2f895e2978304446548d4519820fdc89e833f19fa33ac2fd8d31181a2dec1368667143e23cc50e8b1f1462292456c866f186a247c506809f0b22186c31e835b06be335c1c0838303c20b0462a899b136601444f089f904fa2f0410981f310521d2c69f87750be23f2a224c4492b7944f60888d4a9cb717b472d513b90e22baa89cc82d03de375a86dcd4521b6349a806c40d2019127e40c849ea26f496c96b5131927a55ba816c817205925761a5895c9bf70e446fd51298e0a417a497c92f1fb144963e593e092cb1e3c4b242a991560aa275ec42525e93a0e4bb8e831f1250ba589c97b16263af456649bd8b7a26f26f8cdf100e5099e0a48266a247026495f495d867e25726fdc7a31bf500c649e8030957f1c6455f406b8f1601aa6fecdfd1da1445622d9246a017007c943492f925e402a6cdc8071b3525fe4bf9392a21b01c49fe510b8f1a4cfa01bc34b006d086639e821896fb1c6c5be48038dce200a3e2c45b0f89295e3c88a5693af01c44eb487f8e7221fa882c33f23612676196899c85531db4154446f8e7a11ba788c8591e21440619f9696a1ff0e84a5250f98be24e2a251c4a3253d2dd64bd8b74a1e71b9423d405d8b0201722b7c0910add13162c084c4a1e31354957406985b201a2875c3b926ed43a64238764843321d410c8772a1cf21d491c8772a1cb21cc6b9468d907e1a3286fc0a90289436e4238763205340a43b250b988963d0487295bc9e1f16644314643840e1d92088c1110c8625cc82f46438222417c35786431e1d3ac67588cb2a16b23e4881509f91d6408c2f9507fa0fe326284bc35b172628c2844cb6910a23a5a088c8f902213eae7b58205050209f419382389f23081481e46058c0e18127b5c1ff25bd044647d81111ed6320463f826d1da23d363208c1c9c7f31fc31d8c84822323ec0888c908297422484f411191f631e463d826d0222417c0a588f51e9a425c6498c7f19123e447d58345068e32345a78bdd172e30f443887972752574c71f882f10621aa44d7898f0a0632027d5cf912d820ff47d5503f992638bcaee93a89e9b23d4136897d213a423c8569535121f243c6598c210c9632ba487c8fb212e428c6408c7f0bf632245d08f4d207e322c63e88ef187a21ec3ce890e9e9b112c1fe8a5d164a2ccc245931f12860c2c40a8f4ca15b0edc48b414b91f6052c47a8c7918f63224b138e6d1926112c64688711f573d04ae98b310d263eaa0a5d05f022223ec0a5509f907e1d8c3b295e323f9052e13688f5213a052c640500f877e245a0a5d09f1fa252d40a5900f19623ac63208c20829725f448b83bf174a046c0dd81b510c2052c3b180232bc63ac4343509f8d161a443e195e310aa1d8a5f3c44b17cd403e7368c792c4e31fc5a78bdd172e324c62d900f183942764be85f1122e1cb4392901b03761f0c6e98861059e23aa84bc3b527ed423e41f87630eca578c10381ff27d142366018b30a11320fc3b187652bc6080c0fc93e8a0d3578c3b1503f94561ce46454dd183fe3742814d5e31f335b247208810822304448494ef392fa245c81f901a9da326048464e2991ea38a2088d069022241ea5f3c3fd067e4032088c8fb02210e96a9c848522ad04460888c8d11ea3bca088d05f12fa3e641c0906b02220e949c983b107760ef447c90291cda3b445f38da119353b466d08cf697cf1cc46d08cc918ca2f9c623411191f223ec82f8f9920d60e041368ed11946328464a873120fe0edc1df903f18ba39b461f8111192d41fe64d904b8c82307a768cc891da2321a814ccf50c8230b2768d05f1f3241ac1368731205232cc1fe904b076e0efc81f8ed11991412e1368c272096195c664504b91ea406a814d06b04da40a481f863d18f940fe4be85f11c221c9408b9390a05309b447a8da1203725f42f8872d0e4a)) (q (ReplayFast.packedGroup 6 0x1f240a58d96877726041a584190aa60b9e1dd8fd4808723bc37286e30d8a0d2c02186af12e63bdc49883f505b23e1c21d817105ce11b46728d3519765bd42a98b33146a19bc6178f9728f511b64b988ef0e621ce423d846d28f50b9e17393231eed11b623689731eda125c42385531f2e365a24bcf531972251c5998553146a3e5c51e447ba67a211c671446d9a56211c69e404391de1b9437186e70e0a1b1433385bb00862dbc600936d1a6a32ec69982dd2dae4e5c9cc89450d4e1aa45988e17148646f455e83a9936e28648c340438cce1b1438286e50b7623bc1a587310e72010c1d495ab0aa63d943e8964f2dea2cc470b8b33146a0d2c2018f2f05d620543b281e1087b186c1af43a99eca1f240a58cf90c7a334a021c6670d8a1c1437285bb069610f447786e30dce11b48a996f50aa62ccc59887db146a385c52183a90e361c4c38b847b0086330c1fb866f186e23ec1df93c880870d2c20182eb102a1d8c3b284ef1f6e13ac0f0820303f215241af80730086030409f817a88f71cf439d873111de0d2c694921519722ff45db8b6b1a4a2e24201809d237a1a9c7e543a98fb6245c7cb83a91e9a3202236c7390e620d2c4be87d5122e11b423d8269102a20fc69d9399197909a64be87d5122e17c45ae88eb0eca00741678269041111ee3988d2919722ff45db8b6b17ce2d22236d4751a5634f441f8b5c858b095482f86e50dc61b9c36282c519ca33dc6518d350bf60cfc8398a1f16622b1c23d8981092e34cc357965320ea11b475588391a4234b469782d9159a1e8478785a30b3e2b0c668449799ca33dc2fd834b092e17fc3208c2e892f328c2018d35067e287c58f9073166230045b78bbb1a5e4d445758921013a45f44a2859110ee41f223dd20f19750e963eb900e858b095482f86e50dc61b9c36282c5193654ac6568aa9074a326464d8ea92a560d2c20c8ca710e2250447d8b331ef228aa1d2ccad19320d2c1d286af12e624c449a82d9087605c47548973195a0d2c7b6847a874b3aa41a583a508f7329c43889411666142451543a5992a32ac1a5897d16ba1f5440a89171af22c945158e6d0756412a162c25520be1b9437186e70d8a199c19f83a50d5e25cc4988935102a0b6423d965320ea3aac56686bf1e1e15f42d1859f20d62b0c1628bf11a022eac6648cfb19ea3abc7078cf90f4213849c68ac717f6132c27f8dff1b8e252c24b8d56858b17ec7738a1d14ca0aa456c8ae7166218f46698cdb0bb6333c1628dcf12963bfc6218283088e084c8a64ac38dc61cbcacc84a7122e1f6c55f868f0a42008c7f3447b92e61abc498893505b20fd41a58f87087605c40ba847b28f641ac19f8ac322ae17eca9c8cb310e2251c2a98b33276a28d43378c2695870cfc5328b3122a623ec1568ac319192c6e48b88fb07812b0e438894a88f725cc3578935069624c416c843b02e2205419f82e7108241ac7b6847b1a0232cc6648cf51c1e112c270878f12963934599447b8bf62994598863d195e336c6e48946874b095482f83a5212510662ff87d5119d0e961a586e70dc61b94362847b20d6260420c83a516362b0c5ac8b5b19ea1f449c34b5b8bf618f4ad5913b19a92d667cb87cf1d712b0e1d28ac30fa21f6c6d08cf4963726047688fe11587100c19f834b0aa6455c7119648874b0cfc1d28a1f14ca2c7c5988f2f013a4d4429286a710522f0c5bb8c0916b2350a20cc34b08f641ac2ff841920ca18f456187c90faa333a561cda1119f17c481a860180a64bea2ffc9811da206fc1de89150fae2e9497f8123024203ac01980db0656118494c441988060cfc20c87d70faa36846138c471d9a332220cc403067e1064a338c270bfe332481a90128bff2d7481a91d7102a233c6234419867e17ec31e8a1f14ca2c7c5988f2f013a4d4429286930d4e205420c8cdb17d22d6c5d18b58883326042f892bd0832475a23dc33f0e0a199c2dd847b17e234045b18bab196633fc9cb844b07ee1a9c354920f16662cc451a8a2b1c2e290c30085ff0c2a46f41ed835f1366072c4ca48cf87022c6a23dc5fb067e0d2c23d8a1f14ca2c7c598863d05d6494c40a8ac316ba233c8a94b5d92fa1f542f88e9a958732bc9078cda947b32e43378c2c8b770cfc6588bed16be33bc67683f7272e112c9cc920f0b222cc470b8a430b75257648a9102924f594c83a8f76922b0ef48eb48cf9f5a5bd22edc01b003e0074561450991f639b223dccc319fe3fb46a442e792e21f24844426d8b3e17da12ac11104da34c489e82e704aa11ec69f8ca90cce1cc4693873916ea35142018d390e7a1cec241833f19fa33ac5e38c0d16f60d2c2848d472ad621c401b95790206176c40a9351164a2c7c51a8dff251647244a18453237626fc4c88a3d018a0e5c1ad45db8bb6323cb2b9315037e0e84028872720323a7c2f280ef1d1a00cc9ed96948bb71f0c196820321d6595a284c96f1f4606fc394896f0d621f0c8628b5d119e36cc3b2447b8e62349c39c8d3919d60d2c4c185092af1106625888ea84ab0b9c89e811108f6349c589811119520cfc67e8ceb0bf634c46a28403143e23cc5158b1f1462292420c85db2df6351c48f881504a91786196820321d5176e1a594868a1314740a54255966632a4201833f178e30345bd834b0cce247c5c2809d25162454353907d2376) (ReplayFast.packedGroup 6 0xfac1f985ad028213e43b24dbf81220a8473183051b7e399c7504dbf9b7e3ec2750d0b109d602226dfc5ad2939052e3e788fb08f6355c11b92c30dc612640a5826288f71abc23d414b82961e849618bd90dc615c4b588dbf00d21264aa14aa98ae22aa43588e610f85098e1318f651efe13ac27787611d42022a7bfd35b0ed13d969ad876484c73d943b4876313c6098a7b2c4eb09de022c2d687651d43535c43245ad964616b41314d57828e355a38dc8fb0f9e4294028900f077e25cc750808d25fe1c6c24c81012a793a86a31823903f23f249568280955f3a845578cce87cf0f9c3474f6187da0fac0a0814917ae02e2557caaf1a413d761fa8f4d9f7a2512731c2a11cc53bde8608ef692af0b5c4ab4197832e1cb2757ceaf06693c9e96a868a9e4b0ed448b4ef789f20faa07ec49901fa069c0d88f269dcf0be44744ecd98363ae63208c649d5f0b1c6a643238646297a754c6411bd13a6e1de81bf25fd398614d90c5102139766b68e4d92e6044a23dc97308f624d2711cdb50ec616640394e0f877a513a236c46d19ed37a66178c33090a30b2554d3151b62550c55486889b8b081c4ab4dbf8ae64c543e180692cf1125e24b8cba9b7706042464db58ed20b5c3b14ac1828e2b026b6cc932496322200bc017028e12646d58086802f023404780169aaf3c543e18ac09aa731b463b8c75275e31aa669cdc519c930165b98bbf180a286a65bc5a510c931a611c827e925f25d44974c1386520896112827e981305045d6cbad07e1300647588e105f60cd232ec65d198e194c611465d8c9e19746124bfd8a92151c2cd85f697d318441ad4bc19e76518a5ddd60d1de92e267178c8718b6322c63d8c8d291e30f25c2c9390b4e507a404c80918e12e066438c8b102e323206ec17501b92dd66448fb31915243e6458c7b191a243c61e4b699e465aca5adc2fb04fd13e616c844484cb168c27c411384ca044a5accf2515521a3a5a4d231124124be4978e6495d715c43474ac38f42187a554c14121890ea61d48ce4947b214c7cd49e380de01b4432494780da081c6e94927a5c201cc0a08290921f0c64b914839876e1de23d0c8490ad65b24ac58f252072158434881492a851de697092e306d2081c06b80728dcb212404b4363908e0d8c312c76b002a1d922ffc5031aa516ee3e492068b5b05041f9447b96d2507a120cde91d75044e0898930802f15cc00b41998f9e245a088c11111f61b940cc8c89048211ea236ccb719e90ea66b68cee833323ec08886e303323a8a03ac075202906663ea85da80eb41bc236819900ea39720ccc9731f0101d647d85ff0e72189408886c50b761b94b7a8b311486385c47786e30dce0ab463f807517e22d8c6598cff28ce283498f83fd013e46f416e86a707520f6a03ac6e50e721b8c31e87790332324415686c52dea2cc403a8c7a83331f3c63e40759486385c47791bd0cce283498f83fd013e16b434986a7102a0f6c1ee88a703321d9416e81ff230e022450c8a11014a278c09a8075169e26ba3bcccbd207e34ea312c1110dca1b8c4be87c9215a176c847890f1a7517fe47d85ff02221b142dd86e50dc631fc64086250bf65bd431e8b311c2e32345328c7b169e2f745cb8c9118fa0d1c1a28a0d263e027c92d87cf0d4e20544d987632b16265426d854d17711896b7a8b311c2e31ec64895dd263d17fe08886e50dc625f43e490ad11f6176c847890f1921176e4be85f1122e4b4c97d45bb82221b948a94509876a1f449fb446d9cba41bc08886e50d8a41ac2368f610d5e25cc4988935259220547c790ab0b46167c8a98e2f11f63204646863d055a31ec6438c7d1eba304c27d8c3d277e303a236d06502221b9423688fb08f5132e45f882b009d125eb528cb888f732346dd8c9288db41ac08886e50dc61b9c36288fb192631ec9618c91273218f440a8b5d18f910f61d693f688331f4c9fb43bb840a3dac162c28104fa0bdc11c4255885a0d9c10389b88483594c83a8f7e804f199c1a582550d8a010c6758d3119520cfc16286e70dc61b9447e8d47004e0eec12087310e72349c69c8b751a8a100c20c8d3f10e2154c4a08c8f064e0e845998b31044a09e451a8e1703c210f45c2441993060cac41f889111c509063728d47004e0cfc67e85fb1a622f1c60686c50cce41cc6c68a1f15aa2cc45728b25158e09045898d271d5634fc6a88871161606b44a585032376299c20c89ad1a7110669758edb0ab509063728d470dce1b8c47e85fb0d8a3514120913b1a7d090620185fb20e618f466b833f143e28c45988ad505ba2f1c6068b7b13060cac2f88fa511d621ac4488815129634e449287fd0d4e1aa41428289136e41f45028505035a186c3bc835f0482086a1ddc04304aa0b143728d47004e32a46758cfd0bf634c436283bb0e621ce439d873d1a4e34e420c89190d5e189442390db033224c482387170aa6152402895768833351c660844b07ee0cfc5e38c0d16f635149cc9397241e16443548b33166228d470b8a43237a3f2a1ddcd471f763302162cd4b0087095482f82c5008640520a5c6af12e636d2021c6e50dc61b9c36280430296339467b8e61077634d20a5c9270e621ce4835936f0776052c20c964f0806154c3e88ed12552365c43889411662385c48f881520d2562a20cc7311ec9052e1a585ff1eca))) (q (q (ReplayFast.packedGroup 6 0xcbc14082d711c91c6e1d993f68df312e4b6784bc84bf0cb425a825f05b51a366a08c571dfa330a33fccab2b7a330a30fcd391a4e207c6a246018f4a1e9c62145f7967e381479f45db8a2215022d6c2270f0d14fe3d18bea89f32f049b98b5a89335c24651447b9d6232c21e1c89d10250cee2ce85f6853b3c8c4a0427191ee005a134c11700a503fe07f8ce884cf0a6c422880c84c71e0c4724257852e0fc211acbad04cd066643788170e66052e3fd8aff128504464ba8e6481ff21bc67340fd8a2213ac59e40dd89de507a00bc8f5002d025e3ed83bf26e901d66e48cd0808725f41d2401791f20056852890b1c7a0054021807520de26041d88199022100568528e3d012e00548eb89150faa17c41d888cf0dc625fc24e80dc802b429404b89811c7a0b9c00a8fa108360ec43e2945f033212fc1b48bd7037e03641f84015a14a025c4c090331c7a23ec00a845d08b6005c80586e30bca1cb40df80fe802f116c22e89810332005c37192c2802f116c22e849d0bca4b0a00ad0a5012e260471e82e7125e03f400b885f02961b8c373900b046a095c00a8913222a508435685a70e5e380c55f425793020b9c7688600846b17ac38c942106463024039414b812e42944c08e3d125e03f400b885f0d7e12646b794211e4e0fac0a38141014201cc4a988dd28b6098c8054017812e429449780fd075223ec00b814b0dc6402c1508e6702020fcc7e88e0f0539065e6f48c368297429471e8097130235bc30f40ff875232440a58c9281fb429404b89811c7a0b9c3e78ed100a62b0c06e86e30dce4bec2f58719284212ec1f582f5058e095a06ec9810f9e0b9c6b794211e4e3dfc1f5814109d62c8c039841d246d025e8528e3d012e25f43ea85f1122e23ec07e80dd0bb642b4371901a81fb08d4373819681bb03748528e3d012e1f544be88fb122e4b342f880fd1de61b8c37392fb01fe1f5413892c311d223ac1808ef681fb1f544be909d0dc61b9c134885510c21f0c0a08f6d02e20fb206ed0a51c7a025c3ea897d11f617c407e80dd1de61b9c11ad20d1dce11fa06ec7d5213a1b9c06e40fda14a38f404b87d512fa23ec48b92cd0be2005c06e8ef30dc64bec07e80ff9636045c7b686ad0df103f63ea82712586224447440dd8d1a20fc1344097a14a037447d80971ada25cc35784271269025e06e88fb046a025c71e90a508f60cec4f180fd25c221946e282cd261903f68528e3d01ba03f447d8235012e0cec40a8c930d5a166434386c501fd0cee3e784f881ff0f0c6464097a14a393404b80ff06764b84434806d0cfe255a19dc6ad0ad65c34906847f05fe204a04bc7a101fe212c3e180970542201cb86847e846b23ec07e80dd046a3d842138d6c846b23ec07e80dd214a38f43e7847b06761afc27c853f0bd613bc2a58053046a324a29fd2e11b0a219227cc7650ec607fc10384ef124d08d671787cf214a20e41db806f00e21ab42f584ef1ed60cf471187630a8208d43438815208e1b14a05894106122cc41418ae3078634bc69b83e78e721ff21f2c7971df90f0e6448c3d0f2e243a19dc7a118950a76b198ee102973aa4236411381b20da207fd5672c2a11fc3e186e7288503f606e90a51c7a23ec28487db076a245c4b98d6c81bb38f485280fd088e23ec06e80ff053a052c19d811319250cee4b986af126a24c4a0f83e51b81052e85288fb01ba397207fc0dd11f638f40a590a481bb23ec07e8447214a38f43e7847b01ba324464980ff09f2066c3498b311582385c23f809105fe577448f83f5261a3a84012957d0a422eb40fe814100e617ac277854081ff111c1e19567102a212c86287c302822eb41fa833b1e990376852847b1c7a1f3c47d80fd088e0a74b1a83e7192613e43498ac108fe03fc17f85ad02924c3406e80be89f3066c5988e1711b50f9e85280fd088e23ec23d8e3d053a58d41f39567102a212c86287c302821a2c3628bad07ea3d3476a43e7a14a03f447d83c388fe1b9c5a696150f862b0214ec051077e1f7c23f8091053909063cb926882273664717811312862cc459a8e171e96247cac48241081a1f846384241ad4a32ea089cd331a5235046618c750482315a07ec8fb01fa429471e81130297052c6b6411391f603f40898d6c853b1f6c028900f077e4bec39192fe822723ec07e90a51c7a25cc0898f971712324a131c5e50a1a0f0c463414b92e61abc49a842b283e17ac60740fda14a38f43e7847b029613e40298b1b01fa024497d871d0e2e36c414e40fd89f2052c852847b1c7a1f3c1f388fb046e03f496186e30932098a1f3d0a508f623ec1f344f98296429423d8e3d0f9e23ec27c808d01fe14fc2d68149017e03745d645ad811a02442d68089043e07e4a4e45ad8e0a199c27587631b6a20543e18bbd10ca1b142be8ed52d6632445988e17123e24740b185ad16be2fb4658840f233116b67588d791d9914fe15085ad0a7e399c044453f8ae613ac5ed853f16b116b69ed905289f338f485288fb029611ec3e783e701fa4b0c37184990b5a1c6c0fc89e309f21da47e484ef29ae01ca38dcf7b0b5913e64f184f88b5b2b14275808a81fb11ec373814701f90f9e00b92c30dc62aa200bc6e7002d052e852847b1c7a1f3c38d8d57029602446df829d004605245d68f1507e6111403787c30aee0f9a14ecea1053a) (ReplayFast.packedGroup 6 0x254c259943118d103a601980511d3e352a02cc0970066014474f805920aa1f4c3ec87c70fb603a437e8d4a81d335fc31b83a880b300cc55f81b300a20ee408f80d31d3e03a4086841700a20ee40198abf0366043474f80e90af20164075410d83ee362c00e40eb80a20ee4019811f01a63a7c5828af11206241c07587db243d03ae7d5937880b303a4012801f226a240c47f88f90dfe0164162949b1b8503a67938700812f03a401980510772047c069857906ee2a2455f81b30a1a007c89a83270a1e144407584651c8e025c48440eb80662afc02883b9023e034c2bc8377151206cc286801f226a0c9c287851108622ef44b48975121103a602883b90066047c069857906ee2a242188e9f01d2133c03940e989d2151c2a187d90bc609b42ce893880670ee402880e9044a1f4c3ed85d701d603b42bc837b08620ddc022850f1cee0d9c086820104d601cc25a84e9006612bc2a1437b86f63594019c0eb01e203b407482250fb6175c2bc814d01e60ee402888ff00660c9c1818277133a07dc039804509d215a428c403380661204289841b07e20a6c1518073008a13a481b4d6586f608943ed80e901d61f4c07880ed0fb20ee4028885f1d1a01146b281f72b2a561c21f8d8b006623fc1d48d7f0d7e174c37486369d1b15e407580f301d208943ed85d70fa60144012850f095e150c274842d00e608044ce895b047115e61dc80d703724062257d59509b2164c2e0857886f703ac07880ed077201441bd8d650a1e150ca4c84ae9aef34fc698831f1a7112be1dc8d77203206e42574d778772035c0868fde9acb01140fb8d8b0066144c2a185e32c890dee07580f101e603b407483b900a20dec08681b91aca00cc25784e9008a07dc6c54d658122359401284e9047226740394d659aca01121bdc0eb044a1f4cac387db01d203c43ec83b900a2406406b8fdf09d23a340fb8d8b006623fc1d48d7f06f618de3288d7686f71ba431b40eb877208947f080eb1fae035c086837b0fb61f643e980e912023fb21bdc4312cb209ac1bd84b49fcf1f6c6a54fd7844a1f6c1dc8fd720313f8611287db077201447f08fd725fd3f8611287db0fa61f6407483b900a206840d981a32032035c7ef80711fc214dc7f38d4b1f124f147f6c3a91afe18fc2364fe783461c9c6a54fe183423f7c3ed8fe11d1a13a42a185eb1a953f860d08fdf03461f6c3e980250c6e352a739c5fd0bf633c231bc5eb0a863754393437783ee10c4a69422581d20ee40288225011e03c40778fab06ee00949bd4377877208940d9901901ae03c407480ef00a23eac04792fb03420b14100836500e639cc2f5859d0b3e24e412ecd4b11ea0ea46bb863b08d9089612e80e90772014406980d7021a0df474683770a8e1434287803302020c9c112437d804a07dc7b58e99003a0df4289937886ef3a34274842d00e60cb41bb40e9877201443e387dd01d200cc28a863701a62414481810081d31f1c1dc8051274e03a40d081b3010e406428880d70a92151c2cd8fdf885a191403947dd844e0c9c13f43778f0a09fc25a837704711e16048808d064e09fc72384b48c6f0ee402890190a92151c0dc859b095f10b4a48807288db11b4680437d808a0404110c1f7044209f212ec3b900a20da412e827f0956406212ec3b920320ee41b5825d03ee0da43ee8051037e06cc257811f00a20df411387851e76178c2a4437d86fa08e404883051fbe2ff431b8521004604027e6c0e903663f327eac38d06864d7a60bce432616079c4528e170e66305c76e823f06a6105453289b3219a46627e4c7b90ec517162e285d10e593f0e19a82f505f20faa7dfc5fd1a213ef6218897512653eee4b9893312621adc8554fb7920638ba7c0c7931ec53dfe1d984189ecb1eec38d49fd809e07c44fe8a909b8337046754f618e66205ca728efa9e4f23d4b6c4b8f908a2e3c4714f238bca3efa0a8c17f02a247aa77bc33f0cdd3bce412882713653b9e31f8d6919ed3b864828c809dab31041ca8c209d9b013c45c4b65905e2d92754c1ff0ec93a860278e67863628a45484ac5868207cc1b0431d83660c7205cd63d017127fe84580cc90ab215447242a58ae227fc4098ac500420a9272ec13503960f820b2d25b02ca44da0eec1dd046139368758e3d83b208e2707c13507c1380e1cd93f69b930b241534dc5840a0ecc1b34ba9862e207445d4b4d8c7e2eaa127c24f1a7e2d34692424f9752093c62a4dc199ae13846934dbf98fe194464243bb80a20eea6c2cd150f2634626b7cdd31aaf080c03943f987f226c2604c4b7097a508421682d902e2110a5f5cc951726317a3d2c7a119a21e946904bdb9e7e32e22fbcc8718b617dc61e45ad8f8e16b23d5c8dd19a21eac6974bc199ba33a4663911319c9249e185849291af235c4934bbd8976045425b4b89a59e24325adc05104f52d6602892fa969b1e9c62943c7878e12d259fc06927f52cf66948e4b1a652b16047857127090f161e2827895871f4ca1a4ac1ad8e316a55fc3b91f852aa60ff876a89eb13d41f6497f96a242ac9fd49578a2213624a9c4a9095e4bfa497d35d07c1249e17a880c921f1e843cc879b107e394462148dd8f261e6466a48db90c223941678dd2919f0cbc1008280918f015413d47c58cfe31d23d0c78d0f32333a3c1ce1d00e624e416a87648e47)) (q (ReplayFast.packedGroup 6 0x4bea70fc871256125d670f8f972169194e13886bb12ea3f642d28421289611646428ac90ca609c435d89751fb21694210944b08b2307413886bb12ea3e5c70f46c98d923c8220ec3ed083a05b4039500b8c8233926d8d3151b62021a27acfd109e93fde15183f09fdb221c22889428987260c2614fe78e7642f2233c46708ca23f27f1cd451a8e3304ae98ca8972b30cc3268cfa832b06543934245848a55ea105c2d704150af615e8c35172a33aa7d4cb151e9622ec64644f189e233ac3bf91752dce3372278cfa919ae18f432784f119f93f8695d8b6a9fbf11741f542ffa7ca0bfc7ebc45d11f909ae13584be9fa723dc4818fa28d2b320c34a8c849f9b21bc69f413b82761a3a7d5c69b19dd3e9e42185ef11c13e966a3890304213e4ea10845d09753de6675869b1a193d9644a889311f92ffe4bd8acd09710b26259893d0a323de45cb8bdd169e321c63f8c7b183a31e4806838501920fdc648835b059228c45ff8d968caf309c664865719b93d1e6a2829d1a8d3cee671879f19d10f165ad83c4999b0b1c19b423180a233320ecc1d904613a8e2fe93889d1b06d439340498a1e01226f5c1e7001a4a5c1ac815f1bd50bc64a082f11289389e1dc8e269ce7284c4c88131028939361078e1d0d7210ac49a4ccb99264ac464046fd992631ec37e851925d2551a633c84716f324c43b185a11d2d19be6468c870f163222164c973058a3de421b83f5135a19bc7038b7911ee0b2400b8cbb196a1cc42fe88f296f326b44b9843707ea0b147bc866f146223dc7bc80170cae2de2337c66f18f52de66658b0519a10b264b9843707ea0b147bc866f146237fc081834b135a23dc00b8b7905924c8c42087d50be23e2458d832f11d50b264b988f718ce1f6c48b936f11f20b2422587311a0e49cc67b4c6791ea154c6494b7991ee005c7bc8ca3193a2c163988b0488eb11d447e4437926a1ae480042c992e60b144d688fb11ee23d447c8519002e12cc21b936f1ef20b2435c8f892002360c165880d10d62de2164c973058a0b2447b8017086e4dbc47d8f79069623e425989ad126a24c416c843b02e21ca43628a2b16665aca21bc9ad12e60b1447a88fb0a3223e447b8017086e4b24633443791ee005c4d68973058a23d447d851911f21ae47c49001086e319e9b78e6d18ce4c0c63242c992e6210499189331f120b4447d88f9122623ac2f88ea2854f46bc515408b812211fa044c08b12e6022485a408b854e09c404542a7884e24cc49a85a51c9a008405c900100e6395c05d910c817301b4953408b884e24cc49a85a51c9a48fc1668073017205dc0ed92a48113109c1db836706d209c406b80d31ce60b2403980891266169449a4089884e0edc1b480d704e2034c739836703b60b244ba896311f6022404682a71b06021c039808f12e215a47a3880a811305345d6847f07d9021e0458089010e23f2739c4271ce539de7968cf69ce7508c9764e4d884e24cc49a8def1c3a21740b6963d03fe0a4271ecfd319c5104e4138413123d386e35388251239370e41f880c9b3f39ac44285b90eed359647783410686265485d89bf110e1dca68cc86d07c9345642391fe858b0b141074d0f8cf6161448e4ce1884e3e42666c5f10fb21522634c3330fb23e92162cd9f058930ae4a1909124012ff619f942a960b17f450f48fd803623ec961401f8faa419a00dc8fd003a007c00d8b050c7e519c48392c2977b17c42a14af180da0a6c9f64a8992f240aa4cec84b27a1191e71e828086fb33fc3238c3681db05e436040a18142024c13b404980a20ecc07880ed06fa01224b4ccef0d46352224ac8f911f63b440df8dfd1d36023c24a49539666252a0e0d2fb011e4154392872d02e6070246ac55710fa1fea467c98105cd20ae70d890c8fbb01a40bc876b0b421354b1580728f6f068c0904701983a190463f46ff84e2320a1fcc3fb07f1097e12f8ce08dfb31ec9788c908bc70fc41f5819d241915e622383eb0a3112ce2598e7319b914661568c78899f413c64844b39ce63e9a257ccc30d3632c220bc09106690dee48e89210b0a0554a044377a83e0fb218ec82b26510b1649a884f1f110ae61038072847b375c45d9341057208f4a41426d9a3234547968d1e84c73f8c6878d1d0d2a33b212fc65d199a195c615425d8dd25152112c973041f24cc49884291f1104665198a6509be0d841a1898f081626ba086c40d1fed03ae77e8b2d1f2503a628884eb0a89025e0398e1d1f35011e02883b90fba0ccca5090eb1e7606cc02382d705920b543ef825e808f01440198333077252848758223012e06cc039820f01d2011c28884eb0a8a03ac18e84bf034205d408c40eb91aa3f22074c3b901a23f3204bc06f00e217b410784ef10c2098c2a2405987720144726827e806700cc1dc8051023e3a7c2bc8abf01a606cc02c80e9021a03ac04b8225012e03a40198abf036601441dc87c71eca1f7400f9378844b3f9c97d854717fa166c4678072812f00cc02883b9023e034c02c8abf036603a408680eb1d3e3f9c0198abf00a20ee408f80d31d3e15e404b805901d206cc08680eb0092144400f913525f60b147d5820100e617b412e40eb8c72143c3db40e980b200cca2a80e90af201443e385150a92178c0398201065a43aa074c09100662afc0d983b900a203a43ed88fb1f2e) (ReplayFast.packedGroup 6 0x259622c84211cca05cc499461391da2474309875082e7169425c84b702e60b4c039495d89d6021a3dbc2f928bd125647c83bd037e3a6c3db849492a3488c59946c98d2e1b22450c12f14351f5e3b680168f933d943c3437d86fa347221dc17505aa0d9421d430392e6393211bc303046d1ef62a98ca2894f52c425380ed28f5125e24b8cc2832f065c61c46579062103c88b45e78aa6307a29ec89f114223f21e0cc7121e631aa164c557283900d647d8c7f006a1f5416488f917990b261e088fb059200d43ea87d7174a25c447c81bf077a3a6c6fe84330346424224cc6b715990f0674a803485930b2401a87d511f23a0c81843a59902180c64142f7895606cc4489078859323e417b80350faa0b2217bc7c9006a1f5c3de82f7096612643ea83c10c7a0e9224dcc771a5632b46628c5917fa34d224cccf5193631946598c4717fa33da1e0cccf18c2325c6218caf17fa33421d2cce3193231146728c6317fa32c217bc0350f7a005a164d2cd2061099632b8da12b8d0716047808d115104066288c432a32311a01ac1c5006a394c4b88101126a05c421a942f2596210440a87c911f639b447b8f7711ea146447c8015190212cc5158a1d166636bc64982f71eda2abc63e8c870ea618f47ff41c5806a394c4b88101126a05c421a942f259621043e488fb1cda23d447b88f90a323ddc00a84b314562ccc0e2936f1eda0bda0e2c971074a00d4420897102024b2c47a942f11f639b43e4893511ee3ddc47c8015096628ac5998e53086a14646498c7f05ee36841648c64817f02fc043410191ea00d442c87c910823ad447c81c50f9200d442088591d6a368c47c810111b2394c0bb816d00d2215c4b888f711f609941b492d307620cd404892fb2061099636384b30782099481843c1a5aa3f0c24d891681eb32b419f8c76808b03d402243b59f7e33ba080c0351ca605dc42c87c910823ad4034885711f204041e080b920260ed4818802500a613dc85943c192e20404474803510b2368c47c87c910823ad4729817302da01a442b8815038a126447c84b311ee3ddc47d88f5078222a41838301175a12ec2bc8e6d0bce324a0e2c971038a40c2080c03510b2368c47c87c910823ad4729885712e2040429e9030878323e425988f71eee23ec47a83c1097e022c96a8e6d12a2324a1e0c8f711f212cc47a86c71eee23ec9b783c1077a022c96a8e6d12a314642f3d06105ed0f0647a936f11f223ec47b8657078244fc25d84472c260fc414185e7118f402c61745e790f6252c57f83e68a7b00d442c8da311f21f244208eb511ee394c0b68069102a25c42f381c5093202e4809802500a614842a3449991f212cc47a86c711f623dc13283ed07e2111c1418c9311ee3ddc47d88f505ee2ccc5988f6f15c6321c83d84991d7630f224ccc6f1bea1ff217bc8f511f21b1c47d894b191621ec83d42659eee39b45158b332206245428c8950838b3e5c881410191f212cc75a88f50d8e23dc47d817702e605b403482651baa14f40118025122e02e49b7895d02020e9488141019eee0f0408d810103424b547368519054e287c5998a311296345c43d8498806b25c44988933006a01c47c586b70b3a07147de8f25180107164b881c5094a245a0e2c1791802071421d403591f223ec47b88f512e224c449981790f9201cc8558acd283e0b2c16a82d10a3239b447588e3204621ac85286af0be212cc9b782f7118e0a9c599894b006a34143988a6515aa31f44b28c809a0b33dc3698d06806b00d468242a79cda28d41538498918f010c46342f785ee08e445480251e891f2642887c912e22de217bc30505ee238a886c7a3102e3bf457d899f2656523c837d06f18e543ce9ef8c60a1cf4fc403781732761436e0df8983097d28f63e58a3c90cf169416b900310c2219a85ec32b08ca12f284ecc51103e313220ec5a500d210720eac1d520ad12d634d8c44845b12d41168e899d120cda219c4331f1142460df92bd28b110ce21993baa11f1adc1ff508b8656528a844c2fb11f928be1f18a2f0cf541d6218906792f624ea832c7890f2e1d9c1028c54a0a725cc964843700d23eea825c573010d37460128dd0a07f4b4433a503989da01ca21cc9731f76217421c8e1ca06f23d46a15035866a2392819c0d7073a0da242ec933126a21747c4502b81aa021a75fc85d0c85291e75f8c008a6314c4a6046ef8dde291a80dc2b906cd404e1db9448a01f12e425f82f9066d0ed61da83689a2b168468a4a478de223f2517ca2f148d40362e681a311f92246447889111f93f66948835d252e0d841a1840b21f904661c181ed0f221cc47218a331d761d54948835d0b1e1374478811899ab1f3c04b4b17a3862472439c78b10e62c5c45c408b811e022a53fc80d0b9620424bac1a511f91f6e234921c8d771cc426e84e3005e301c2fe8eff10e22c2c5158d81128207445988b3514c62b8c7a584010cea49b405985b3132a285453f855d102e5c8c6e78ec705610d4e0e8878b0e621a6434e823d136643f4501875529060d4c35d423d8f1644e4416823c8d770744a41834f21ce086a329ccd519b2333c2428cd0838b23e40e2433b86ae18820e2d10311ee23ec13886bb12ea24b44b189710ca60714818419d87e20fac0ce847e838b0efc3ed80510676023c048847f25fe07141f6433b8676)))) (q (q (q (ReplayFast.packedGroup 6 0x20fc40a83b707624b4c4898911192603f49548c91025617540e087250e5e374482481b10e0504ae0958ca31a0a4e6465d412b90e2551c5988b351c2e3d2c63f88b924ca1e5c62440fd908e20fc6498519102a0df48988b311c2e321499c8c7e81f7111c25c40b789d61c2a00ec01d1e4e347c4238968813732b46778c3918b231dc1c480c92209026647b9082804f417c00ec01d04e220fc09f8099070200741388f2701fa175c423884b0f8603ec862814f1092205404d8d45178e351c5bd8c0d195233ac6988cfd004e21c42fd8c7327523304216816727ee315411b816b12822cc459a8b371c2e3d2c92d88bb04862b645b2891d13661ddc3b9861b0bfe49344d889950a0a18ac4778d73025602da11bd1c9061e3f120b3c7970f2a315420c8cd68137007413880fd108e03ec862884b10925abc3e1866701363c9c108409b8e0a20540b3809b2b3d059e4388793164e2c7c7a58dff117225047d185d50d8a2a0204dd705102a247443893a924b64d4404d86a71962318c4dc8fa28137053c04d960502ce08d631f8bec82cf18fc8cc409b99ba32cc63289b92c7d026600e82711e4e03f4423883f0e0a03ec33390c5029e205404c803f027e026c0b38cff16c634045f88cfd19ee326c6b4879310e22c3c58a8b0d1ec6385c7a58dff26362d9492d8ea4813733ac64c8ced19de2d7c5f6809b19c9059e40a883f108e43140a78f2701f609c407e801d013204fc2eb884b0f861c1442485fb0c7e35146a38b7b181a32a4698802710e231cc9d48cc1037a10b40b3816b12822ccc5988b351542385c7a5863d16ca496c4d88a23151a077c02785050c5e3e8c06f80d7075e04720efc8b9117a1e5c18d416b8d8a4c54647839903b1059e10b8c55191e0814a97413faa7e33a204cc271107e02644e9401d90961f0c86296e70dc200743458573027704fc043409981fa09c442587c3218a02646988ce50c7e33dcb7386e1003a1a2c2b9813f1565026607e8847107e3c9c138870501f6199c862814f102a02646758c9919da33bc5af8bed0137356c6b48871161e3ab470b891d24b652ea04cc2711e4e211c07d90c5029e205404c8b5317c232a46558cad1ad21e4c4388b0f162a2c347b18e171e962b646ff891f16ca22ec3bb8943057647145cc4099902a20fc42390c5029e199c79380fb04e203f404c85d710961f0c382813b0136351c6b48b0f1c2e247c98f935107ea33140b38c768137205441f88470cce3c9c07d870504e203f409d90c5029e02642eb884b0f8621c49d4809b12862ccc598899f1c2e35a448f935119820fd4639816787323dac1b480d520965a1a04dc2711e4e03f440a883f108e199c07d8705027621c49d490c5029e02642eb884b0f862124229845101362f1c6068cc102ce2c7c6ff89410d8a4c540b58e710c46009c6398399085a07667b58183a0560da20b5c271251644ca0b3c91f26a20fd4639890720663e8a04dc45108a621c46b48793162a3d8c7568f4b15b24c6c04d877700822ec209dcd49179630446a28f571ad21e4c58a8b0d1ec63d2c6ff931b128647242298bb0813304ec6488c93191e21c46b48793161e2c545868fa91ec6385c56c8dff013247145b2925b0eee250c5a78b9882772d4c5f08ca9195632b46b4879310e22c3c58a8b0d1ec63ea470b8ad91bfe471448f8b650eee2d844a1401d84e203f442587c301f63c9c8628849108e20fc40a96e70dc25ac49ee88070d160074451816b02ce1ca44c38907030607640ef81ff1b5a04ea0efc1df2b6208dca2683c683b307e4b5e41838e52261c4dc87270baa17d409d83b9203104eeaef956b20ae59047ad813b195a31dc69a8403220a1e4c30d882a8277521461f8ca310e250e207ec83f04e203ec07e813b0ae2201c0c1890303b108ae2f38c1a83b300741158f2703be07fc0fc93e6830704ec42593dc827703f442587c301f604ec0c181d90dc60a920ecd1ed0039060e07e889b1006007209dc29f078503f6138884b0f8604ec043857301fa13c209dc84b218a09c409f87c30d161b84482971081f709c40c18f2701f61b84adb818301f643140a0884b0f861a3c37088470d8a08d4b1c40fb9e4e060c8628849102a076407d8d1b1a8e33ac99c8b1f1bfe323c3628141128a111c09d8bd902f22baa07dc1d91e4e060c36290c5102a03ec1b88f4d2ab90dc60a083711c7515865d688fc86e306941fa8bad11fa38846a540fba18a05042238e3b107e212486280fb03061b140ec8371102a247c592899f22c620fc42490c501f6060c3628f2703b20dc440a90172956247c58f8dff1282158448686511b0915861c391270e0e473a1b8cf27102a33a46778371088e158448f8a93163d15860a08e3a86e33c9c6778c631e9a25142068b331962267c3838ac92a2a1eb46224235902a201c1f983f1088e3d720ecc8471a3a47e46a2413b82821f6c47e900908d605e41f988070275060e862814103063fdc0bc868a830743140a08e091096211c6d88561010e01a40bb823481f743140a0884b01f6201c348884b01f62014862814110924b845d68f27201223f4710818315d617347598b011f0a58f40ec83b10eba1e1c48440fb8dca03ea0c1cf270306212486292e1189637c40bb836906e2022a2b0cdb10ae21a440b6814900e6158404345db89d6176a4b8c1bf0e4d) (ReplayFast.packedGroup 6 0xa9c4a94c2b812202343814c118be225f43ea81c180a623dc47c81c097c317c44be8b5d1d5e23aa37fd06b17c223ec37f4bf1802e2b2a5f0d21917b223ec84a90930d363cd458f8dff11f2332a2fbc8f71c5d064664585f718f50386070819097b323dc5ec8be11c5e40425f0c8f505512f667179036979b3d5c6994bc192e60b125dacc8d19163c646444bb189ba1d525d0c86f25d52d86218838382ce0d9a186c383061a11344418c2a80af1bec4dd91a900ad2cb6067800d21bd2c0670f8f011dfd2bfe43b86d71ec514062808cae95d701c442d9368879b2bac1e68c7295d7306c63188f91d712b2e5408ab398f630f46448c8b2bba4c1468c4aafa02a52146494a938d4226ca43ac87521c92a066418a4b8d3631fa50dcf6f2e3a322a4e9c3072c0d26f61fe8b2b134a323424583191879264e6728ce7198e1e545e0498185060fc24b4c55318bd04de09b8f2e92c33bf44aecb2d2561012648c80491005133e9db81c080932464267401b8a1e144c0288049023e048406981b503ee3a6400d422180a208842f8901f0a96134c069877d023d244e2e788a885df1dd417787709223113c6dd43bf910e0efa487cecf124123b64c1833311ad23764138fb325022e6477a48d78be24f02439c6a11fe9207e7b28e470f0d201e4719023115120163f686748c3f260c7b292771eca23f419588e2892b21cc24a861f099f133c48388050c7e235a402ccf9103e33d224ac807100a366448a88f9174a23ec24a903091af339c40f8ce290e721cc26748d588c2118c47e4873920e23ecacf861e900f21cc62b8807198521ce84e8873100e32e2439d09d103e32f4403c39110052016402909d100e0e5482788fb0c3d201e618881f1859201662b8c37072a200e30f88fb099d1f464c1842d097212dc0de87c3866201ca3dbc6ef12c104fe47b801711f223d469a8d33027e38bc6828f208f170cbc9e0470b9cd622149094707910a37da37dc6d9089e2512372c1bf1306389a346c40d2451197678d8ad08c8f1b6c715462b92e63dd21bec1e706fa137a2fac1bf074612f22f3c63f1ae116f62de82e5137513c64818ca289870ccc2f887d918d223ac420885110b2394c75a84c3037a17445da84bb060e23f225ac2031f11129e04f8e1b135e1b0c8d489428813248c8858a1a879f20b420481ef1b26361a1e3c44f1f190f0e43c83bf889a250a1dec3871ace38646bd439f868603141ae437d91da23c45254137a23a2af2022c045026e02fa1b8d109137908f6032823c867321bc1e743378e6221ca17fc79320c90a96485803084db1ce446a425f85f6235a0a4c90f11b904f63c59138802b3c9c00a4087827a021a09bc137010d050e0a1808681a3034404340d381a6021a06dc149010d02ee05d8086814b029404340238046036a0a6c02302990086010814c81f3008407c4241984a30a49148c36845712d462441b983521c9a0b5cd69121a1e6c62940d580a235aa013c027218a212c423883f102a035404d88f902d623d484987d1037248641df8ed111f606ec62d822b00a256ac6448871048235e458f8dff1996320a120ccb5196612bc3698f2084574bfc04683390c8e518a0dcc8fb0e0232020b5c26311ea1b1c47d909b123a2c7c6ff81b902d631fa0dcccfb1cee34020b5c6c7163e37fc31d826c82572504b7a95e0813723ec47a8c93102a20fc01388470136324490c8c8318fe322434d88710afd026e12081b90256097c0dc8241088e05ac47a80d5218a211c41f8815130223e40de82a518fe3244115809a854b212c424883f28423ec425d90b1066e455417a95e31025097e0dc8241088e05ac47a80d5004e212c8628849108e20fc40a825f28423a2456586fa84bf111c12f82a520be06f437d8337012217d4873872f0d8a1a4c648809b1d265aca152c25f01da05c415284bd20be129c39785c30e510a9619b80910bea1cbc82f41b984822e94223816b218a06e41de825f097205d44c9905e84bf260482f424182d61f3c1208ed120bd09063e7844702d6035441f88f9048231fc9b7822b84561904aea4241a18a2124a108fb107da42c409e895c82d720fc47a884701aa20546468c9118b6324c6448c7b10e2090461e412b8cba097a07ecba118f5035647a88fb01aa03f428488491072014c970802710964314423883f102a23e409581b1088e15e41f682a1114604e447e960f0ec21d7415290a3190605ac15dc6d3190105ae6468c8910e25acc5988b351c2e3d2c23d83e502d50a962f2854a83634aa46498c8910e2250c5988b351c2e3d2c0b5879707ca1a3465a9265196105ae62b8c4524ca3122095c0fd109220e485a40d581fa1424424883925c2212c862883f07623e840b7936306d21d840b380d51146260404383f107da201c17f88f909b2143481840eb87620e7c28c8c93192204ac09f8c7f0d36342c62487971a16312464e8cb510e203aa09fd4b319c904aeb61857e81fb211c01390c5107e205447c88fb01fa1a4c034817706d20ec428c8c932432324409f857f10e2341207ec027109643144248847107e205407e92dd02de142447c812b085a26e40b389812205059e25f87b7097104ae47d88f90a32324c648813f0d8a1b1c39385d50256486209fc8fb11f25acc7a68b3107ea385c809907f263e11ea07ec50911f623e44238027218a)) (q (ReplayFast.packedGroup 6 0x27ec4ec870106b60e2c0f9800d155f072cb1747019c2e0274201892126a2290c19f8615018a299409a81870e01286e70b84031e4e24849a8859122fa3f942fb8a4314660cfc54c835f071a00ac0b0899b136e26cc4f089cf14322cb430a80c514ca1c044f18bcf1926241488d8d3493c7114422991871c1d1c0655e8e6f0e02461a4dece1708061bfc79388ab12424d442c8917d1fca17dc5218a33067e199c91486a11ef233bc5af8ba7133626dc4d989cf143200dc42e8a9906be0e34596485d9c2e100c49086a126a216442fb8a43067e21744de45bf8b7e2af24ecc403067e0f7488082e90b7d26f641c8a6492d733a44148ce292bb17dc70b840326a22484350895d1de5039e0738a6492bb16442fb8a4308060cfc421885d14c9254e85e86ee90871d04413884291bb12dca588c0891431cc467a4877978e2dec6ba48658dfe2dec5e385f714862af4737828702522282421ca43217e1fcc421485d8cda43340e59100908741dc1f04839858251bc0e6470180f604d237fc27120ba41ac70b840324511bf670b8ecb1486112c73781571af2164419f905f14ca1c1433686aa8bef2fb470b8f2f0d362fd42fb8271181917de5ee890713b107363a381cc8b1b163c2c6892488df0a2423745e38d4220aa2c0c32b130606fc86d84bd00d251e22a9c07100da1b022a3d1810c4114fe1ce80d88a43454c62c838b1a8d12ce3da85d689371f042eb447b8e6e11de1a28a1e876f15ac42686b31ac50ec646a92628757209446e42a785aa05d4039413f827e2502105ca57110e113456b41c1906625ac5a340ed8cee20a448e8b1f1bfe2c9454b8941128a0bc443b81871ae6299c076858109ba1572076c53f0c4202a48b040b99ec21aec599409b83821bfc13880b904161f3c1d88f6b11ee026c3b28763040e13bc275842d01da01ca105c8f70f9e026c105422b9d22499205cc8fb017103f634d86d3272d02e605c87cf04e203f410588f7004d03f60e088f7045603f415340b984e223e405c42a799222fc4685422b99222b2c67440fd99221a6c5598c8c8173070405c9635017223ec954915301fa04fe15d8c8281fb03f48a981c1017223ec7be8b311c2e11ec15383ab04562cd47a585f710320f9409f43ab9a121a6c67342a7a5523cd46cb8ce681fb23ec47b80fc84d317ac277854a81fb026c3e787650ec6081c0ff826909de01cc275808b01fa4b8404383ec81fb02e40e080fc84d3005c878958a81fb405400b915311f603f46488c7b191a09a4627822b10e2574a134c319062a1bf205cc1c10f9e1bfc13488f70136005c3b2876309de13ac41c80b91f32390404890f084d323dc0e086ff0f9e026c00b820b8eca1d8c59184ef09d602e20e0c20b038242d2105c7cf12e6302c00f41c18f9e417c7688973003d06c687488471f321d8c87884ef09d6024472080b881db40ac23b40b9901a20442e58574803f007c05c88fb01da083c7dd8e2881db23dc00b88f522a6007c90c88fb11ee0c5447d8c8311f223dc07685d50362330c62b8d3319fe0c643cb80ba836323e447d89170362316c64083b711f61c020d8c8f911f632049588c7b1662385c2068191a45231fa0c4c69b01d71b4c14e40bb92ba22fa05cc01f0172245c1d590ad01da17ac47a88f726de02ec6b688f512a62f04a0f886318b60b342bc819b190e286c59940bb91ea007c04d86ff18b60c0c2a990148173205407685eb122e0e0400f88f5017223dc58d88fb11f2062405d809b002e219407581b1059a0b646c740bb902a217c434806d05ae0b3416c836d0af206441f585e3033a0fc4abe8b2f011a02ec6cd814c832340546498c91092e26f498f411787d611ac23488fc817301a402980ed0bca007c47b8b1b11f2045c2a38521017236d404d885d196d02e601280690171045e08b8069004a13ac05cc0b904164b9c1b6411791ee045c21c8dd4822f17ac6ea809b002e278c36040ed838223dc00f89170756126c47a80ed0dfe009c6b640ed922e03b4392872f04d20a9a076c8f5122e42b447c801f24320eac24d80691f121abc35c900110ba0b340c8819d012202340768703022e1cb20c8c1912029126e48b801f093612cc392872d0d2609a42a5854909a623dc07685c70b9e48644218e971ba9210e47d8843192112ce48b82a700a64b4c08b872f288223dc00f84b3041e38a24a9d485202912ce00f86932432324425985c90b8a210e4058ab28967324434986c526de5acc5988e172dfe248455983f525b6402447e449b922e007c47a849b0a96014c9699441022e4864397872d0d261adc2cb86c511ee2abc648936f00e22da45598c5b081a4b9424b82092081126e03789170b42529c3928c0f022e0a9e82a80ed91ee23e497d401f8faa25f42f88843003e01c42d18c00803f210c60887d512fa245c2f880ed1eda1c9408b81b50376415400f88fd09a62d7443084f681db210c3ea897d122e30441d590ad0be200d447a88f711f2005c07686c100da06ec600872d054e20fc61594710b8a22a2153c06d180213dc86082a7004a4124048902501163aba153c6c509661c0c046900928e2126c43582a6908743e44be85f10faa245c60890b3022e1cb42e686c50e5e0eac85688f511ee23e400b904726de12cc3818025011a06940cf90b128e221ac45482a717c2210c96a42a78a32) (ReplayFast.packedGroup 6 0x100c49085910bee00b44db8a19136627e44cd89e114860cfc0f98edd028a02d409a807b030e16fa03bc0c3005a385c9a884031242164416085f7133627844d78263009a290c19f834b0e0a260c0df81c310720a9453281d51c4e111c55e8e6f039602d43369199026a01dc86a42639c2e4d4420189210b22030c01689bd0bee0cfc01b8263013a20e45328c8d120e54e2131c9bd19d101364de86ff009a34fc5e18c33006e096432c8262809b013482f42639c2e4d4420189210b22030c160802d0bee28cc19f838d1fe2197c8cc404d8dfe0f8461a82630099133641f862484c71bfc2018a33067e277a120cf331249013637f83e1009a090448c834b0796315464789830742098a1f0c04d04821c145198e17080624641e5892103860f84228cfef05490f864c1834b07025b1c13181d4854b0cfc2fb80c3005a385c201892126a2164441c8a6505821c14519835b0c2a46645d382588387030c70b93510582100c4908591005a26f42fb8a4314660cfc27982a5071639bc1ad8fef257218d430a83e0809b1c14061802d137a17dc5198e1708060cfc3c4804d26a224842c882c1038613cc152838b1fde243495c899f0999070e37f81c3171a306412c849b185109660618e1726a20b0420189210b2200b42fb885d1525070e0618e1726a20b0420189210b2200b42fb8a33067e0e3432c8ff108a246644d9807910b901363c48241018600b437f85f71486385c7218403067e2f1c61a81c31a1a013462a87cd0fb21f046938cd71a6207bc0f38fe70e62299477490cd20ee28544d981450d423b92026c6ff0186070c68687890bee28cc70b8403067e07b41c48d271fe216dc3e587b510ca335c698858d0d3e0134492858b0b0a096427f86d7110a27bc53b852e84b31bfc06181c314660cfc20181ed1a4e385c68685f707123fc42db88650d3e249440a81e1104a34e43b590f103d200b45e381e30f6a34c47f38995142a290c0a2812f13221f2c66b804d0f12260c8dd90bb10ee2af416e82df110e0a0c47e8259101e06dc50488cd1bfe252c362872c838712cc24d81c31a4d21965e3802d03da45fc69387b51fce34c2120c9830bd22724120886493bf48cc67548658dfe2f1c2d4808f018600b44de85f71c2e100c9a88921102a164416089df1a1a1a8483e88651a724ae444881ed11ce0ccc62a42418f1216a437f8e1726a2277c12044518186385c9a882c1080624842c88789005a1bfc2fb8a33067e0e347f8890d23322c548d68ad908a600c483e8451107236045c887c1219509060618e1726a20b0420189210b2200b42fb8a3312320cfc120838d0cb23fc44868ba719be41f48d649df902a12cc2eb9021009127262f489831c2e100c9a88921102a1a4c47085d10e49039e01586a70c2a039c4d948dd9116370a462c1bf0212436a1f0c66d2331098e19988d5097a23740db88ed11fa015460941098bd2408c474902500d22312061ca33067e100c1af802b153226f42fb8a431c2e4d44490859102c2030c3a2810904c6266c95c89e1139e27241c68a650fe60f6c1f0818701522abc09a49c98dfe323c19f86ff080628cc1af89df139230d40648cea93bf3c9c37f8d470bee26f470b840312424d442c88a33067e0d7c01580c30e8a058413192b90212112cadc90809393040c79386ff1a8e385c201892126a21644519833f06be00ac0b085f704c626c451d89bd01861d1495c810915320e5c31ace1726a21bfc521833f14ca00c43f98abc84c728cc19f840306be385c490861b04c50ade1a5838b13be0752131ca33067e100c1af8a431c2e4d4415b83e1015246f40c384471242058450d8a9912320d2c31a838b1da60e340ea80cf1392276c09a86671bf2098c4efcc8518f61b94b634263984a32c4131899786661c064c185f48c6b1bfc675410994660cfc201835f1c2e24840b0935115321bfc2fb8a430c2a02b431a82b7237a0f840c3866d026a277c4e681088c6b02b430a81610b2200ac4cd89cf0213033c1c68cea818728cc19f840306be385c490816100562a640618615015a18d408480ce8c6b385c201892126a2164479385f714860cfc4e489cf13b6266c29282b7237a34ac1f084530cda04d2061ca33067e100c1af8e17124205849a8859100562a6437f85f714ca1c041c680c3178e349c39a86348e030cfc5328e1726a201243f48a3308060d7c49081610b2200ac4de8f270bee290c3808bb71a564ae464382b7237a24141f08d2101521cf439d8997133227844e78a1913c62abe91480ce8e03385c201892102c24d442c8802b0bee290c19f852509be266c4db89e1139e286459681450d361c0250dc9bd080628cc54c86ff1a7e0e346198c8d1da632fc19f835f1c2e3c9c48c892107960d2c7ad80c1070255540df80af19f6406437f89bd1b3927663829198937b385c2fb86ff13b22dec79388ab19d6059450889db013a351c4de840312424d445218a33067e00dc557835f0c2a03143808a6513c60f724ecc9bd1c2e3c9c4559351105245f42018fe51242290c50d8ab319de00dc5578157220227640e5921714292abe0168e1726a220a420189210b2245f47f285f714860cfc4cd89b7107227844fd8a1914ca07cc4ec80b5155d2ace50d802d1c2e4d444148403124216448be8fe50bee290c519833f013a05944db89db1422))) (q (q (ReplayFast.packedGroup 6 0x1f3c5d1863d174d12b65d786030da618ba17bc3d112890a8e43d8bbb0992052a09cc2a30536050c09c856900e50946046808f022e06720e4c841006a25e46f08c7305ee12b40e48251126512b642089791266222c420880b12f236f456642f7908225e46f080351a4e24c46f78c67159a1f342cb8d14839300d4420897919ae24cc01a897919d6138469887311082378463988ab084232a4755833f095a17f417b81c90666287c62a8ac71e250bde56689790b3a41b20e4c1e3006a108465488ab159a3aac256897919d617f44208de118e60cfc2be83f51a621e3c27087310fd22dec5e382f720f2351c4359073143e23cc56a8ac714921c1c3b887730eaa13f40e481ef20ee39cc8dd83dc84a32b344bc8841006a17b48928d27096634c41288c550fb24b02259c88b0965094601a8421195222ac75584ad19d617f419f84c303da1e441288a1f1cbd0bde5668979108222346de880a84a307b4261803519d622ac75584ad0bfa1084654833f07ea094467e8a1f1462323c56685ed006a1084654833f07ea33ac420923306be30d406082f71d91094601a8ca903da0cfc67585fb143e28c412844cd8fb24bba259c9790965130e4bc80351d861cc43998d311a7212ce3df884125de061a256cd0b006a34320d9c1b327662afa24dc4ad04fe0a0411193fe87c30ccc1f044518f9a10f220cc8ed0986215c56643e187724f2a1dac08700e50e5e1dc87fe86c706fc1d087d315fa014480c85e101de09a4039817502ee1e1447e85e520aa25c215bc39b08310ace34985a51e6e4cea152c7cd1cb1098e21992bc83c746240f18c0c84b310c4a9642418f36243211acdb30411078e5ee823523a5070e1c5821c807343a401c88470ec63e640d895e280730d8c01c418791162104406880b11c623845c782f50b260cd45668a8882af0b2c7c44135975e4ac45d540bf8efa02fa073c1b70e3e2244ab040c3875e436a05ac32d00e5013667791532ac500765198f27009a02d4290801d221233ba00ec1571466100c19f8f27009a02d437f8d4718b213cc06181e321c2417c4de8d43179e00b42fb8a631c2e007407389b3219a299409a8fab124904d642192b881cf199c4c1834b0d3e24942c28cef076a592433a86c50caa147466d401d9466100c793804d016a1bfc6a38c5909e634ac4de8d430186078470b8d11003a039c49286a719dd039e41284cd1a790076793804d14661bfc6a380b518b213cc69589bd1a86344425984030186078470b8241018600b45198f270dfe01346a380b518b243842fb899b13c226dc50c89af09e634ac4de8d431a2212cc0ab905f0e0a100c19f852106b6078c5e78a43233243540628a6522fe039c39d8d3d028a34d400e813502fa187a0abc6ff1e4e01346a380b520be1c145198403067e14841ad80c318b2078c87084f3179e00b44de85f71c2e33149a889210b2205844cd92b9156e25741cb86ab0e7e3f2a05acf270dfe01346a3834b0476055c05a81872da20a9205ac15704763c9c02680c3005a17dc5218e1708060cfc68f8df926a224841608591133620e44f08a6504c602d400681cb125d061e79389bd009a350c19981570dfe351c06185f714860cfc4c181c307020e346498c39132e235422388c5157a39bc24d81cb05663444098818683873c9c0268a3308060cfc1ad81c31e4e26f40268d4304b234ac3e6840301860784519833f06b603044c1833307c10966793804d0806030c0f086ff137a350c519833f06b6096405480c113060ccc0ab85f703de079c0c382b718720f860df83b90dca231413c8e470342047215bc33f0dfe3c9c061804d137a350c519840306b607846a3866106661f6487581c284b328cc201833f06b63c9c4de804d1a86290c1ee84470dca070e75b8c38830f08ec5e7802d1c861e2424d87cd0fb21f046888d2b19b634d44c68fe71dd236220abcf27137a01346a186ff1a8e290c5198e1708060cfc1a5892124be055c7f78d1f07ba0e34b688c93088e265c61c404d9c2e013411d82b7013a0962026c1871c2e100c026892114660d2c894905920be070c22842b7830e385c201804d124228cc11d82592ba23fba12cce17009a4d4420189210b22030c160802d0bee290c19f899b10722784532826308a6112c5cf8259016a003472e42639c2e100c49080c314862af473781cb0cda02d20c3ce170dfe01349a884031242164406182c1005a26f42fb8a43067e2f1c660844b157a39bc0e58157136e266c4d78aed156e061c53290d50df9061e16087470fe620da03bc6ed11f9013637f89bd00ee2f1c02680c3005a17dc5218e1708064d4449082c10b22061c1318abd03960adc0f692b90fe60e5e061802d1c2e4d4420189210b220b042fb89af067e2574532905f21aa276215bce1726a2100c490859101860b0401685f713661bfc5e3833f1072217405a8a6484c7030c0168e1726a2100c4908591058217dc0268077030e266c51f89cf0dfe040c2418a33067e00c441c839706b6299430a8be4830f1bfc4de8d3f148628cc2018919067e0d2c1e5814f0d4a055c7f78d1b07ba0e044c181bf088e1be203bc04d0906030c0f086ff148628cc70b8403067e0d2c490826300ee1a9435081571fde070c1ee81d5088e0ccc15b87011a06126c48390eb1ab101de03b905e816b030c70b93510582) (ReplayFast.packedGroup 6 0x5447d88f9190238dc47d8043190a23e464088f522a6320c36983a5003e005c648907b006a10e43e78e6d036237b4645403591f6005c648803511f2320447a915319061b4c47b801f202a5acc59883a520f6321c398808920e6316a044c1e3000e23ec00b8c91006a323483d88f9190223d48a98c83190e2c0447b866f00863214369801f202a5acc59c89a5166a3d2c5998c071ede0e944388b4f20a618ac6458c7f18f60ab46f68f61205a1aec1a38352808723ec47c8f68803f23ec47c8c81002e324400f806f00da38fc01a822517820c0c431401f91f6005c648801f0d26010c5e08631283e0edc34a8c7e8087001c47d80171922007c349811118f6022462d907b11ea454c01a8c8d10e223e46408b4f11ee09c46458c83074a04fc39c8b331456301c1a1834126e231f4021866f04c617fc6ca404399aa1f3c0388782803f001c47d80171922022462d83cb006a323447c8c81169e41ec47a915311ee09c464183a5003e1b4c70f8b3115c6010c6458ded0ab20d0c1a08995142a026c1128e3e84c7322c6468e1f166a21c46438b8116024434035821a8137323443888151c3a0f9c33782b12e45010e47d88f9002e32446408bc11c7d007e6408c83074a1b4c81f8e1e802f23d48a9891911f623e4640907b11ee005c63f8c830d361b4c1318c7d003e492c646809b10e2142414e8c5b0c76103464288cf18f5007e47d88f904c631f46408c7f0faa18ec3208c85183a25f40218915003d098e47d88f91c2909563ce8e7e83bf18048638c4c828b31546938d311f3a34e209ac7d90a8100fe0df803f257903ee3cd8d2e81db03ec4a240b781a60da203bc2f51999010662387ad19f500ee01d8c4716aa33ea01dc63f121a31143d68ce8801736fc005803b0dc2573201dc00b1e4e36fc38481448017320c05b81e31b7e00ec648800b008201dc4158c7f0bfa24345868dff161e298c70b8b4f0696120c36281350cea19dc64982f706f502de6418dbf007632441d7800b008201dc41583f5037e00cc05b855303be52bc6468b11190e03b4ae641df8be21c7480740b7800e078c03b8dbf037e00ec6488041075e002c4868b4f257a1ca44b88c8d12de17ac5888c93190e2fcc3bc8c7880ef00ec6488a811b7e06fc34992bd1e4e573437080b6801700cc61e87890f4e002a01dcc7f0ca200ec6424041808236fa005c7ad190e002c646404184c601dc4c18f270082320c0a2d5cd016f06fc05b842d0076240c0768d6c816f17ac3568726808302dc63f8077130600ec6488f2719261a6c36b86d30db2320402089031ad9010600381e304c6010403b8983191a1eb401d8c911e4e324c3828b4f0906148c07683f5085a106c490857d18f22c945938b1f1206301c7a58dff148232247f68871138a02046b9924d24562a4450c8a271362013c0ef8129117e20641218f29028903b60df83af06ce0da410381ff01a626e4274850f0bd613642cb8726816f010463f8077130600ec6488f271926573405b8c830bfa03b205bc26300ee260c646803b19223c9c64983af1216240c6448d6d0bae21c47b589411662385c05b869312e217ac12a40b7853a24741fa95dd06d202dc06940ed991a2d3c0764263808201dc4c18c8d007632447938c93169e1b1463f95cd0dc2320c2fe80ed8d3603b4643826307ea0a7443882d392063222131c3af06ce0da410381ff1372034c277850f09b215342b495dd162d03b60f180070d3617f44148b17123a2c7c6ff8a611df603b203bc3af037e01dc64692bd007e573203bc8ab04c61b147938c93075e00ec64881bf006601dc1fa842d0bd61cbc349829d10e2322448195cc80ef01dc0b3900f0972256c0d292c30b861b8c2a9872e84c706fc01983af0e5a14742f5842d070504d637595cc80f325bc0df89530a3901de25f82d3201d01060198c3c807f17c4a578581007b1ba403b403b837e00cc1d7897b04c62d82013c1bf2579002e51e89471371001e5d39111178e2d348c18007172d00264298fb4800f464c0038bcf11ea44aa003d12b008200fc2618baf0c0600f4369862f15462b6471c8aa116662a7c5318e1700f2002c00480071676009c5d98f2d178600d45e586970cea19dc01d8fc1124220d44198155170d00ee2618baf0c0600f402086d30c5e2a845998aa315b2009c5d98f2d178600d45e5803f1c722a7c5318e17167613fa013c04109862ebc301803d0da618bc5508b330c4604d4020803f09862ebc301803d0da618bc5518ad91c722efc01d84ad0c461db44358871178625f40138bb70f1e1e445d18b910be2010c1738917099e23a2013c97d004e16ec47085e921e2202a01dc4c3175e180c256876d007e00ec01e8b3b008243445e384f3179612cc3178a9f1546385c5318a7915b239243ba8777176e1ce44358bbf004e1d8c26d88f5179e21c45e184ff176625f447085d50be214bc5d144ff83c61a5c7e089210cea19dc161858502aa4ae2279d0d1178e130c5d78603007a010401a8bc30a4213fc5df84f31e31148601a8bc309862ebc3018623007a01044b98963179e1b1c4a88e1e89ff43445e384c3175e180c256803f007a01046338bb71c9213ce56d8a2d0c5e23d43698bce89871f5c89544b38da64dba256c041007e1e242598bb71c922b6c51690d1178e00f447a8bcf04e212b2259d0d1178e)) (q (ReplayFast.packedGroup 6 0x1c5c47245398c0e2992262cd69161e390c09e8b1515b23d2c57187931e7e205c95a87fb11760cdc03585390989276622391f690cb0ffc43249cf9306401443242a586660a924e4c18f05da175a2b7c5f10f9623821dac79b10fe1ce438592811f66063c336413990160a8414d813911fa15942b783b4816b25ec5668bff096e06f405a49c588b63f5a4dfc333075a12da4dec833022126ee4bd89ad1bc20b8416b8eb4936f47241568164936b0adcaf349b38e621c2c20442df9906241c16f499b8666436a16fc2df19e10eee4a38c0085bf00544cd8d0c849b0ecc3e983ba83eb241c005417f920e353a0acc3f7067e0e1c5998b31167228d44cf8a43134a3b4c1ad890d07b656f42469227091609340ac82df02fe02a40fa49b18f961d9a4d7c73d06f5266e31f8cde93333c9c6954997991e2656b148c7e9323222c4724195834606523d1c7991e2d0bbe3988e4905de21d212dc69f1321012e39888710f462ccc59a8f6f1416301c7a5875504b62c2c45f84db00962b4a08cc4e309ba390c08c813d118d217667585fd1805049e0938ed48003003c000885c93232ac45928d0e931f378c28e498d88225a6a4bec1bf073a106c22c84b9130608b24b9c0151a61258e06b8dd292c3507c8ee84b521d125762a886990ce9256e1dc902692a70e642f785e911aa1f42497cf111f11245e19984a08b2b165462749158df6145c1564657862e195a485c80d275a239a47dc1b501de04823d4c8fd0bd21ba4a5744e189c21ea45e443c1878231ba47cc02f0056188247bc1a90239217642e84e68ce70cfc7a090b916662cc45158ae30bfa19cc5d08ce691eb0d1c1eb838312961b6417b48f38ab2154414286c68287050c1f648e98df60bc417b48db91b606ba2d2c5a50ea9236e13189ec85fb013c0338a9083bb0bf40ee44d589aa1d8a467c38f035d233650982f6918f031406586c6918b1b4c7b148a1a2ce4ac210ec38b03da2a6c10e489f90d6392a446c1b1144d0b3e13e82cf04fd21e63c68cf490ef0e9c80c42218fb2088211bc879046d21d61738a03043516f62de809a90cb2b3483342c9850e0a14164485d80ce29b223ec1a5274511ce23e889f08e5204e5eb881288fb3d4423e484383622bb441d471f902e32e2387c87112c11c3667a8cb3188e40b467c45f392b636da20bcc01213e105c2f9458399921e7467b455b80da236a23ac0bd02350ae615c952e88e711cc23a4529855a3b5a244c79b18850c6e3878c7685c325ec716414b8b461d84a9740058f260ad439c887102960b8477d800515ca2b8c6038af922d10b863c98b33166a301c7a59168856b1ce44388b6d12822ccc5988c0715c61dc42d98a4e82971e4c438831b09123bec0028ae715c62c9c57c891d178a22e2002c79305c2052c0c782e7140609c454182f710e2293c1f38005164a2c9c603899f1e963bbc48688bb039e090c10d4005923e24740b182b50b0619a408880050ab512263c98b31166a385c5718f4b123a293c45c85830e1a013a18dc14b0f260b844388a8b15221c7c1568a2912823d8ca199723089e2cc41218e1715c60c6c48f82b507cd052e3c982e10e7221c44a1857f177640ec0a58b3316622cd42c185b3180e385c5718f4b1dde247c1f388bb11721c3415a8489048614a4750471f8e7229bc156818f0dba2eec151850685c31ce443882e1166a47dc8e282e90e3e5b8a170c8711e962b6445d82e11ddd20e64388b15161a3d2c6ff91c511751e165ec8784801308141cd800925c51ffe616864d19e91f5e9708bac8fab058c36547cfa59e3c723c7c04912391e167e68d388e8f351476e8d268e7f209c412809a8e6b3c9cb62471f9f722be2383d057191d1bfe1bd82e68dfb231c67b46f99fb63392375c8a119ed1b1e181809a8d870ab404d46bb99ee3bb466846ab83521242352d421096d078e0f188768d2f078c41c469583c64ae21d5c1e30755001e00381e323e1015e00381e300ad19be00381e310e90b260f18007059116f60f180070b7919b600381e314a510260f180070811129e00381e3094d08f60f1823c87f3078c1fc4353800e078c1a9431d83c60c72330c1e31bd5197e0f1800722fd046600381e3023118d60f180071fb118ae0f180071ac9189600381e321f9043600381e30219187e0f18007182d054600381e302a105960f181648c2f078c7794605800e181230ac00703c63f2a300c00703c6376a2fbc00703c62f9a2f6c00717a900660f180188bc3001c0f189e48baf078c0038e708b87001c0f186c28673078c00383388b7f078c0038af28b77001c0f190768b6f078c00391da8b4b001c39a458d800e078c8d4455383c6001c5f9452f800e078c82d4521800e078c838451d800e4332284c1e3226d13fe003912283d7001c0f181ea89e7001c30b44cf83c642ba261c1e3173112ce003915c895b001c8b0437183c6001c1b84439800e078c8dd43b783c6001c83e43a5800e2662009c00700250e0e003899086f7001c4ca4303800e263a17bc00703c635ca173c00703c626fa156c1e3000e26ea138c00703c62712131c00703c626d2040c00703c60202112c1e3133506c60f189b680cf078c033413f83c626ca088c1e31361026e0f189ae8113078c85d4043800e263201ac00703c63b1a00fc071160d005e6278c4d090a314a00ac8f911ee) (q (ReplayFast.packedGroup 6 0x200c66b845915ae0fac66f83331899337e22c8983096e0e84626cb23120e1d9457687cb1899335e22c89830732106c73a84b7040e07fc1958fc6999f15cc33087c3199d335606c8a390521333e4c1902311d627148214ccdabc6388a660c1470d621a2a65bc5e90d5e1caa65ad03901b532a62ce8e68993b4b3455f42c7858e0c940ce4c8f8bf223f2641c5f11e7931ce3e68983066606dc72c8f92945f18f4579483d8c822b5a3fac0a90c411fc621685ef295d135e26b92088e831b1434543e38bfa20f434e81290e82291455883e30fea19ea3a0c5fd221e28ac3a087f30fe216ec5174c558b3a24c2626c64b15e52de651e8947292d0f261b4836d040a0f2244ac243117d1eee3da8b788a631eec44a822706521e1c47285310ec5312e3e6880711c60c1c18083ea90ab0cbc42a4c4987ea0fdc7c8906e919b0ba446646b58b864a02359c6b50d652bbe40e881b013520f60338aef107930d648085ca8c9f193c5794c338c822bb2615c54d0d0d201653088048d671acc03941db87e22eb40ed4ae9811a076c128439b884e4bb471280d906d20db41cd8bd68dc325e4574456b8dc215ac47e4933926624c43598acc98531a1cacd82de982f24144b94679920e2bb22c6c88111061fb433c812f02521b0a135c7ef04d6163260aca63182a156433a4c1594c6299420083450b751c7e65f871f197930466088cfa8f6f25b43db4c1199f2206467f4c0f96022bd440b8ad2981b33e440b8cf4981738f46744bff9602206457a4bf592063732538c50714e229d41c1821904e121f639c887d1bed2ebe8378baf12192fce34d85fd1c2e298c7824bf18ec61dac3e98b2297db2b043728706975723fc6328bab20dd1196383896f08ca0c9c5f3c381225e2b025a2c34b071a2d1400e8c3697cb17f487a922892ff3574559470f877212fc0ba811c8e070cfc84b46f79176162c45f46f383761984393450189f6241c118850119651b9e5cf854f920e2f3a08cc0510a86153c2f585e50142507c08b402f805e046202fc06100bd000e1a08002845b1e5c38741ab88b208b2070c1ab01c11b8e038897e8273421c09c400590320012360c06d1cc1199e33387028d1f199c36040218cce00820a6c667029915d633385748af7199c2bd42df8d1e0b7a345c68b05bd036e06d82de827704ec16f456d8ada0b7a35ac6b505bd1a0e34182de8d0b1a1416f414182820b7a0a3c14705bd159e2b382de8d671acc16f46e18dee0b7a358c6e705bd1abe37182de8d5b1b8416f46618d620b7a2cec6af05bd15ce35682de8ae315c416f456b8de60b7a2b1c56305bd12a62b982de856715ac16f423d8b3a0aca02fc05f0479006e1d9801a8007000c330449b8952126a116c3a3045918d6017863497c321bc88640e18daa0382239c30708e5264e4c98ce8879f0e1c1e74abd957a3a3a5eec90720c52f6e3e68d6e92bb17f44ae48c78056231a004c7cb001109467ef825084430e74110465f805a197a219c97b0865011e3e380468c4b00bc3124a29aae22bb2425c39d14511a5e016869682e701a40b945db8f72176a20cc97b083103a63dc80e8864701c419141498f1205223ffc7ff15a501060208aec8583573455941cd85820732321c84b0c852f66b188af490cf394c4334b919e4e2e425eacf3b15b52f3e93d8b06968b2d143634bcbac0a3a3a46fc8df0d8d2f1e8ea8b00978b5b442e54bc39ab62b6a5e0cd6120dd14c6269853083ab075458d4bbf8c7e3a3a5dbc4eb0a9d2ece1d292f88d0f1a1c16f46898d120b7a5d7c907173d1a4634882de8ef71dec16f4bab8c7e318a5d3cc7522b20e1c6614ba38f261dca00ac015231d217600a885c932f00544cb4b9f802a4a22383c0150e0d093e00a824e8e6b005439a4747802a1d1a5a0c0151681078e00a81e2828b00540a24b99802a47d200dc01500350bfe00a82fe972f00547f143c5802a0f125c8c0151f492e3e00a8f46857b005415e4245802a09125c6c0151aed2e1e00a8dc096f70054a7345df802a177a5b6c01518292da600a8d8c8a77005429d4b5d802a35fa5acc0152bb12d3600a8fa2968f0054ad94b3b802a55aa597c01529992cb600a927e8063005401843c9802a0f224c3c015130d2c6e00a8c54960f00546604b01802a34e257ac0151a7d261600a8984931300544c44af3802a335a576c01519f92b6e00a8cea95af005461a4909802a2422569c0151a4d2b2e00a8d50957f435c8314abd96be18fc5b14ab7a59e576a559c015191d2abe00a96fa95471f645ac4a9f8252026a54dc0152876323a549c0152be52a2600a8d451a72349c29d971a950317ac2a241398272203253cc27115e929de1c98c3894df0054b1c4551802a2dec6548d39026204a42a842c98ffa0b243fd426b825e0f7a0edc1db1b91059e1358166919b233414545838b06311a468c8d11c7129b66208bdb1979294e2cb880a8a7b14f4906417982f2111251fcffb00e523a628b88e8947700ac01683608d8f405465445cba2a6351a2a8c5590aa21b1a10ed2db102220340ce85cb022d057e0f6912d043a0d640af831c8a73133c1a18538945b086c0e780111db128a685590331b71286e1ce90ab2066406a50ac34306f5282e3b987770e76141a4f7c2ed0cd927960f082011b0e3e2476f49e3889e175a4efc39d1c4a0364917460791c6) (ReplayFast.packedGroup 6 0x2094413874512e62c1c747801504c23ecc5988e170c7a027c30b8001150e2bcc4558b1b0f663bd427d82311699000657689730c7a2bcc3e585f10e8a2c1c747858d015613ec320800081571b1c11d8fb3166618f45798b071662385c04f8a350bf637b441288270e8a3a3c2a0854909de014c08180010a060f8c837853b165a0d0446383430cbe0d82000cfb31662385c04f873f13a22ccc550863d0bf637b431780010162113c072400f81322c0440a8abf018e002419a8de7160e11dc4b685cb002a14fc56d8b1b0b962bb48ac8825104e25cc39c8e8f04c2003c12a8af2801f45642e58b1b0b1a1b1c5768825104e1d144b987391d1e205429185f10f96003c27d85030a0a150411784db09d62a5c5b480ab25022cc470b809f0c2e2734075837b06860294754906e81d717ec0e3800d06820fe434d939481571b1c2e59159104a209c747844d089e170c1568b1f0e7e37fc05592b1038e0fe2007ce8f12e64564413882515da172c13085fb0e7238e410b8215049208bc5b48001089e003c07542498b963a3c8ac8827104a098471c82150bf61b6c1248ded016203ac000426195b2301c59a928b045d03ae2e5844f089a17ec8ac88270e723a3c055873f138e0ab4181840d25161b6c2aa8b31053a18644f340ab8b96113c8ac86a90822027c0758b8f164e1b6c5738687119a0982007c5fb104a209c00780b10156092411782ad152e29a439f84e70d521882124d28b0db62542000c825104e4a045dd8b3316622ce454b8c071c2e269471c809f048e092410a873f2402122c4e3891b01560004310458d95da25cc39c8e8f07fa112c7a08b3316622ce46038e17134a2b6c5b4809f068e0d1439f83030bfe140c71c82470492122a29fc5cb102a4564583853f0d8e1f3457691591ef63a1429d858d09aa2b6c0c486868b1b2bb41fc818915b514fe3e68f4116620074728906e88ef2afc0048aed258a337a1fcc0db0d150eee74285f10f960eea19acabf1006002477142f985f20c1c30340099566241455f80090b3a2b6c7c48b01155e172c34980c7160e2acc4b98015066a0f7e3698678866b1ce41578e8f01220bc696686c6812317f4225894b1662298c4ae8c1480af17f47478a63182a1004363812507e100265598905157e2acc0638057155e200c2e5801505e21c84004808395e61c5456d4009960225cc39c8aaf0b9600548ac8825104e031c4018abf00ae17a42d48693160e2acc3828e8f102a1f2c56d8b97045e2a5c00485730e220cd4837853b171e4cec223844f09ea020c22685d710ee20f2041c5a901222c1c747881516360c3475785d7055a23942fd873f0b9e032c0418540866b1a4c10389070ed2583c57684db018217ec31040098d262e5c56d87cb0b52024406685fd14560f7c004833511ca173c2a4854100a613bc1f1c39d0ef10f7e8ac85cb160e574c837853b1d960d0c1a08b8f26762c9c36c844d15ce23340f1855910010bc68ac85cb0bd20244349881515b62e5c4838aed0c7a2bcc3e5902305e203340758c01001214ea178c7cb0d261c443c58eaf088e4cec4a3853a84d711342eb422f964a2ccc35a40579566015c61a40e188ee17b2066c07100da1a3a02bd0d7019a03848ac8aed15b61a4c0638b0715662afc58080570ae61c441178ecb1242283483783f50d8e081c5b6960f06ce14fc78a422f9566031c5838b0122b2015c11786db0dba24f42fd8b25163e2a5c13586c7172e1fac00a8b930f6a251c837426b8bf63a3c40a8b6d1e2a051c47e82dd05260ab408b873f05aa4b8483780cb0c4218f426d89b115e508be8ac893d272e1b1c5b68f15028e23f41498325022e0fd45c7886b002a08bc18440578bf63a3c36993970d8e2db413583f508221cfc02b8b3114c645ec33b405785e2015a135c6d301d624844028b1e81c31d1456d8aed0bf61a4c0638b0711562acc55f8b011d1e246448089770b3a3e2472685cb055e1b1c369844b1d0641bc1fb833f07c61e744ae87f3156a29241ed40cd95b6435c57685fb0d26031c5838ab3157e2c04747880315a62e64480859d1f12208441185cb0da61e7464e86c70896305419f8347068a2cc44a587ef110622042c68ab1156a2a5c52480cd07be09ac54f40cd8bf60fec1fc813f0c4a0bdc4e6862101c203323ceca2b156219dc33a81250fda4e94223844b1e2a1b1a38ccaf30e2b241c31e8aec8e2315cc33080728e0315242e792fa818f2acc48380c688c323b402a8c13100d031e56d8aed018e2afc5a68983037e384451740c7957e260c5598815018e200c2308acd0d6e24c2230c98312763e2438a8711125e0cc42e888d50975031e55f8b131566031c3e58719120e2afc559846106561c04132471995e62afc01e86f199ae2bb227ed02f04c9031e55f898315662c0440a890512e633ac46a80c710d621ec30385cb06561eda063cab3102a2afc4c18ceb11aa2c048ac890512e61ce441288270d8a3a3c37888fd06561c0447588e315ae17c44a987110e322264579906f189a43fc84584bb0b961b1c58d838107ea00743ce8ad5166254ec12a8ef510fa252c57684fd08a60edc3568089018e182c3814ceb8bd2174447046f193061bc437681c515da15bc66fcaf319af18f456d42a593060a92626c8150dc22acc4018c4d2842241c51e8264989b2afc55988150dc2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b1c225809105121b6413c43019f1221644bb820f1f121b1c19f8e8120dd02ae1fd82bd12e60c043f4800107f62b5c0558e53086a1eba055c419163625dc83a893b0dc22c4c055906f07ea1b1c9478ad2860325cc1fd841900a62c6c2f8897710f624f43f480010e723a3c2ce8f89093224bc35c8adb066221640e285fd11d62c4c3c48ad3098222a416e830706020b6c0f08dd7158e37fc6ee8dc7143e3bd492687fb07ce09b426488f522d61b1a260cad315b617f443d87e900021ce474785a90b9e150c26d8dd517922fec260814d158e37fc6ee8dc714ae49341f38ab311ea2c2436343fb92ee0fec56681bf099a24ec39788d90bd20ec455944cd837e10cc263c3a315650fee0df908e87bb1f941ee8c9a85b324c449a82d90d0e1a2c6de896684f31b1c58080010ffa0a1c3fd8e8f0592155c2a883fb24a2078a073c5730e2210b4198884501ce12fa02ac27704f21f6402a44a18d363a8a24dc4a9101502d605a86e488ef240c565446792f60c2424c902f0bd62b32232c29b2cf2271434186f488831474263837a871741a4343417b837e1c441bb82b3284205ec0394377ad9223f43588686867b15c43608194866b01fc36f4327a842050a02cc89b00b10bfe17f880a861325ec250893b065a3e22182c80b04ce0bfe1598072859f051c4488138808f011c26642498666394c4bc8248854f01443ec932705ae0a0212ac1bf04aa217a13fc90300a206fc57e92ff0fbe068c13f80690c8a3cc213fc7c70e521c9c24d85eb0c8a21a212ac97b04fe218c2cf825482f705047fb817b01a212a416f428b80a21f4c2a5427f865a0b64250426180a21f4c2f2901920aa3fa2124c43512b5091e2b8868683672bb431d8ada832b1c440bac57102cf1abc34340bd85661a1a05ac983159a10d42108e53093217bcb09947912ea273a011c02318fa110455940598ae2202a011cab31582008c05a404787c21f64199830500b2224c02340b5990a474455940238e0e01445598b9f070206fc12380230246059c2f580b5017a324c4b78be709720cb40ba9421088502f655980230bca091c0b3870700a22e7c74f81bf070224f405e82c1120603c464488fd064e092205ec70700a22e7c74f8ab3004617941c081bf048e059c2f580b5017a23f407882c0817b01440468227043e4bfc6b681b30179008e560824702ce1c1c0288b9f1d3e06fc1c0827f19260654011808d064e089c10f92ff097a322405e897b249606ce2878bb68047014474f81bf0046068c01e92fe804701440df8123004625c40bb81b3268a08e20d9c1bf00a2240c111851103664bfa0cac051037e048c74f826119121f1c48182cf0a964bfc12a819502ee1684347871084ff2b045cf84650dde4f12130c051037e048c124832d04aa492c3e982690a9209f42a5807303f2134c068425592f63e24397424984fe12f43e9897b2495059e1c0870700a22e7c0df81231d3e068497f89031912092412a8de50a92150c0118c930fa61ba401e924b1c8e0c9c4bd94a702cd09563838b9f070217ac2f288fd08ce0c9c6498e4702cf09fc13b87d3054e492c4bd8166804701444b885490a8605dc3e980231ba90926383805107022e7c0df8e9f03424bfc4818c890a1e144c31980bd11fa391c23383271b16324c13f81f90a6e492c4bd872c848f2b043838b9f17da1c24118847d07c108a60a082de81d71e5c3c98b1a80f70d2c1c581d4802745646998d41174e3e02000cadb102a2afc5598001181e2ffc8ac8b0115ea207486b8aed00f6026448085cb12e621b439c881b1d1e2c4c58380eb16da1b1c00986930b3a073e369809080272c4c5838013127103ae40a8abf156600046078bff22b22c0457a90d715da01ec04c890116262c1c2e586bf103603ac2ce893900261b1ca0f8ca9085228bc0e3c4ef0bd6169c2b38bf107e6051c06d88fd158608a419e8308802725cc436873915da17ec3828e8f1e822ccc5988b35180e2da457190731e964dc41a3834520de2bcc85584ef0bd60bfc2d38eef0bfe06b42a68013074a20045488a05050e013c850821a81d7205455f8ab30002303c5ff915916022bd440e90d715da17ec03d809912022c4c58385cb12e621b439c8e8f0da64ac46f68b331662301c531863d15e603ac49c81c70d8e41cc0488347068a41bc34e90ab15de13bc18182ff0bfd071ea0f8e6909de17ac2d3857b004a13543e98aea81d73a3c34986b701221004363812506ed01ee559890500022abc2e587851602435c05885230b522bb42fd8af51036303c5ff915915662afc3828e8f12e61afc39c807b16262c1c7a08b3316622cd46038b6920e63d2c1a3834520de0adc58d83190f2e22fc2ff804f01ab0dec547407b8bca2bb42fd88150d8e083c03d86930b3a1c4c39086d325622ccc5988aa1180e298c33a854d0ba613ec77a862f0f2e2d3406f80d5163501ee36387390bf620747478815127239a4a0f906f09de2e142a685630da64ac46f68b3106820d0c5318ae30cea19f4400869d15de276c508813300f60a2a058d0d7016103962ce8686816328bc57640ab871e0e24583907520dd003e6248ef680032acc4838000801301fc39c85b90b6a3bd471c88011cf2073c1fe844b04360e3c123848a80032b6c55785cb15da205455f8ab3018e002404c83351bce456400786c51602) (ReplayFast.packedGroup 6 0xb5e5198e43049e34dc6928c5310461ccc0f6837d073e1d5431280cb0c69095e1278b7b04ae2c1c5808ad317c22c6a12bd5db20b202345878b15161a390c5198f4b1bfe095c65e8d2318de314487783cf225a07b48bc84dd11de1cdc463835c84af2b8c721886f0fc222ec53683171f9e08361be85368173015c05c8907170102e602b89031c5e2b2c05c90d71eee28848618427041a47dc5998f6f133e361c48681e126c10836213844725da241c1418c8907ce2b947b7899f1bae35a40f08d5483df1ccc6c340b9a44a015e32f870500ae02e40f78c0d19f507be02b87050cbe02e4605863f000102e61e5852303de3ddc56580b91d1e2c1c58085cb15ea2b6c3c28ad315da25cc8378be1056a17ec12b8b3316622cd47b7820d1e963b6c5478ecc84af2c042fd8af50f0a25cc15a8e8f25624a6c1e182f701020b9c5338a05041a2b545c68875145a149c572420d9c8629945e484dd0c6502e61088acb1c5e02e46598cf919f6337467a8cf718ca0ad42a1940103ee40ec7b188390bfa278a05ccacb017249aa0f7c3cb03de02620fbcb0f162a2c347218ae309be3d2c6ff88a50a6d07be10881f719f233ec67a911f18ca1e7c0f741f7a4d608343cf80b98c7e023636f8ce680af015c56581f7160e000458085cb15ea2b6c3c28ad315da25cc16b8b1b011a39a465486930da602e4958408d9f1e023412b42d7a05a0e7468c42579f1e2b2c12b8f0f05ae07846eb8ac71bfe503c95886f485af109c2744257884e0b5c12b86e283ef015c0fb8e6919523e241088acb1c5e2f3c1ba842707f633e46068cf519021a0c1c0839106ce080462343fb8da63d8c1c083670c7e08041fd41f783ee0842274d22f04af0d9c1d9864a83ef015c32f8bcf102a2b2c7bb842706ea07dc67c8cf519ee3204341838107220e4c1b38c47184e27944258ac70bd6168c2ef8ddd21b107de71788151eee095c22392ed050618fc2138ce719c631fc2748dcf207a07dc57242578c7e3ddc2138ce318fe13a4b25903d166607de7b789e480af109c0fb8e6919521a4c7c482af04ae2c042e58af515b61e145698b9915da4a4c3698b3114c62b8c4ae8dcf0506015a12bc211179e109c12b853f088e4bb45eb836713be573229fc3750e1a18fc1fdce3d09d1095e213820106ce0ecc5a641f7813208445e78815084e197c0fb83fb088e4bb45eb836713be32346458c87187a21bc6fd408d884e3e242ce8b3f04ae0234069864a87f7197c1ba81f7120a0fea274c0ff19c637ec62243fb97a61c320fdca8b0c0107de7c78427120a13a429f864b161a48bc0fd8dff03b607dc0398f0f19020fec06d85a312ad13a63e383b32a3e01441b393a703b60b5c06988a30a2213a454047eba1ae2bb23efc4271cd23e2414d821c85ff167417f45618b3a1bbc1598b5085ff1f7c57887eb05fe1ac4357842b028215823f9c14100e50e6e213839b206618c23efc89d11361fb43ef47ef8fb623f23f6c6b111f904ee09d868a85fb0bf445f47eb8b3a1f7c57880e48fbf227444d87b791fa051c34547b38e0a001a300c31d009e180446047af878e320217fcd8305fd1e7648195e681cb167407282b30952507c03983f902823fda3c5c847067a167438a83770566507a3acc6ad0b3a1bbc34582b30282507c318472194f2222238ac59d12711c4e2a686ee8e0f241caa346f58d8a039232fc65f1576435a377c6ad01c91b860278df28dbf38f46718c630e6607be2a1890d1df22c3c58a8b0d03de079c5718f4b1bfe14da35cc31915fe3d8c58a8b0d0db23d2c6ff86f71be60f0c29446b58caa47a2341c733084e243477c8b0d03c237fc1b389d913bd163670e892b0b1919ee2bd8ca88cbf579c54945379df647dc437931b031e14da325ca3901b2395a322c1710e5d18ee0f090e88c670d0450a45e58d8a0b62224c12f0891174e27d889e8817102c18e44f199421e34278459f89be14e22c6c14107d90f763698cb31936447c1fb844b172619c41ee431b98ca1b4c18d457b828238722b6ccb30896326a2abc46b034d13862708555a4e640ec67b455198ee22846324543870e1b9a29fd5750ffe1e7c5ca4537919a373a273c891101509ce1398d4289c3350c9398cfa89ab4d1c3ac44cd85be43b43454257852e095c1288020898323c433d41fb86da07ec1b68201168110d621a8cbd19664a4c65f4435886a33e467d9319193510d63699273241e2e749498ca6811b009472b814d011a3fe412841678ada059a1fdc6d31ef90f66579864b15ad0e7657c844715c6327c976427784fa09dc3ec8092860325fc6af8b068593240469e427991e20f6433b420f8fd2000474787fb11e61ff201acadb0bfa1fa40008e8f143a28ac9d28ae71562114c3fe82c90d3a00d2048c44b12960244598828515c60f9a0e7c7e900021a4c2ce8adb0bfa09e44b9820f0d8e2acc1808ad31732073c3e087bf16362e945798b8719be13845768acf1346188406082bd17ee03cc583811f1d8a0e7483741cf95662b6c0e785f10e31073e3f4830117322acc10786c71f1221641578adb0b3a1a4c4bb88eb11c20cc44358b07120e3a3c0e78aec860309e44b98f8910b21adc4bb87b51d2d083e7c4885912ee083a13cc76d01562c1c43d87390b3a2b6c2fe8f89055e1a4c3f480011d1e0c045158a4515ca1fec1f38559259a)) (q (ReplayFast.packedGroup 6 0x50fc7c4402f8cbe148c382802f00d63a3c5838af515b62b4c57686c70bf602347a08b3316622cd46038f4b156602e41278b1b063222fc37b890512e61cc42ff924d035a2994027834701a902e657a8f41166a3d2c5998c071ede2cc45698e8f0a4608ec4828acb12e61cc477f85ff00be06b45329073068a0d1c18183a513ea2a2c50281f10436375c18884ca811b01ac04640a1953637644bf406b805e015c32f806b179e55cc05c8acb06ea028464d8cf708963d0481d8b3307020e1c1c88393180e31946238c271902392c77f8051109613ec10985eb109a177c21f8f9904ee2042050cbcb01422ccc59a8f6f180e267c7a5932b1ace18fc1c38c990df2339463f8c45169a318c5d187710bfe212c02f84fb0c52189c2f58f5f0bbe0d141a384db060644643aa40a18c7e2e6a02ec1d100c61b82025c905004500be02b865f0a461c140178e8f160e2bd456d8ad315da17ec0cc805d20de092c5998b31166a2ce47b78c071e9626941428acb12e61cc47258eff0bfe06b427d82131566028413984df16d20d0c1c18a0104360c640f6804a814341bc5698b0707020e145968ad71636014408c80a109b610fc3a8881510210a16017809884e71134188815b117620b40fb424ba0de2b6c5698af5160e015c95882ff15964ac417f89731d1e1fa407241f78dee0bf2042c2f7055a044418e84e30109039694d92b112820f0c32380e515aa18a472540e585ee299c17387310bf6390c26f8a650a7218cc26e89e70ea216142af405d833200bc569805700ba2cd47a582c5084e2bd458387df102a24a47ca80e516350666017808d95ea21c404640e59b962d32046c09912e500be5e780e52a020664072806b06ea015c32f8523011a2c3c58a8b0d15b237fc31f8c650a862d8c721879f1282250c1e1837d089e07dc67b86eb295a1c2c43a81ed005e46820fbce4314660f3c54a879f0eda0bfc2fe8aff05ee09c41738a750a1607dc47784ad220e0e7c06281110e921a6431041f78bfa2a547218a650c6613744f387550cd20cea0f7c2b30b4d07460e8821a83330394035837500ae01745998f6f133e5404213863f1ace28a41c08c8106ce241437589e480bb01744a18447287e332c7c4839a81cb01ac1ba805716be2f546718cdd01ca318c2a18d67161e2c545868ad91bfe4ac494d82ff0df233940cc877082bf359c5878a331c860ab40af88752682102c91d419992820f0c316859e81cb33746718bd500d60dd402b842700ba437495886d30e622ccc7b18f6f07020e441b389e5188901ae1ba887100d64372046c63f1ace0e1c632406b90e20234afc405d884e16746548631109e05040728bad20121abc47e40578cbe015c02e806b160e2c042e58af50f0a2b4c5cc86c703de41bc22581990ce61c4a0f7c65f00ae017403585cb160e1b1c5cc8ad30f0a2b6c57a8b010002148c382834b08ee112c7a08199205a2ccc5988b351ede2b8c7a58edb03ee1d4a035d14f00d607bc692921518d6150c81d90c883df11dc291870503de2d5c6589121197a32fc38f86e718be32543998ef91d5a24347b192b503ce16bc586858709ba013c2f68a8a83df17747db824b18de07bc652424b8496148c40b890307f5092e6388ca71f6e07be2a1941080d7430c23b85230e0a01ac6589121197a32fc38f8c950e0e2ccc5988b351ede267c5718f4b1db607bc6b38ba11b9e22e445d85ab050e0a14027824b1ccd01ae29187050bba4894510834b10de205c0358b3316622cd47b7899f15c63d2c76d81ef26562e840fbcdcf11722ea42d581cb13f901ae437870680bb015c32f870500d6013402e8b0715b61e145cc8aed20de1b1c7a085fb1f59017602e8bd503ee0dd202ed5730a460dd41398cbd0e3e1b9c02e42738b120dd4291881700ba0e1c700406b809a015c32f82571eee2b2c71782731d1e2c1c0008b0115ea2b6c56989730d8e112c7a0902d05462ccc59a8c0716d201ac5c68345068e2eca139cbcf2ae628845658e2f06ea3ddc2918705102e01741c8839304e60cdc5998b351ede301c7a58da50c7e22e426d8c4719ee175472285de866f38bc16bcf412de109ce40b8e2f15962e6c64c8ce518fe31146128b33089601444258f6f177617ac781808484af02e404c41f78f3e540205cd099011b18fc770405d90de24347b192b51d5a2c3c58685af0b0e013c5718dff15162e8421a8a7b00b9015e046914f00ad023632f80570c46148c38280b912063ddc5658e2f011a000438f8c0b1012150c0fb8a4d121a2c3c7218e87161a37fc58a8ad91e96205c7b18943073a0f0c690844f04761dcc38585d705ce21d42fe8c03002218ca0fbc001159624345868dff162a2b645878e2f1eee349469782d704e6250c1be83bf04761c2c2278874811b197c02b80b912060f2c291922521ae095c11d8e2f15963ddc311808d03ee32f46918d2d18de150ca008ef9295a2c3c58a81e71c863d2c56c806b0ea22c2c19b84dd0a0e086c5038a7483ef38bc5658f7703ee32e46908c6b0a8650047568f6320762c3c58a883909e62b8c7a58ad914261ff45d48e790ee507de71783fb19761b9c62f84c51ad217f40fb43fb8e0a0fec599899f121a0e1c5d743fb9c5e250c1e1844f07f613a6483802287f73ab495a85b109c614a21cec86f102e206c8fb83c31f9e113c45f85b10a51) (ReplayFast.packedGroup 6 0xc7c8fb85b90786113c2eb88750bfa0044026408b927212d43b240419206003a012c65f001e188c0178523084e00944818c9318f638bc6468c891ad21e4c81d8b0f162a2bfc6458579089e11345718ad90e723c6414182e7100213240c94037884e1f4c7bf82050792036471283f1175a022c71980930bb223f413d81a10c7214d45618e570ecd003e017865f058200dc1c0804101ba211c48280ff160e172c57a8adb0d8e25cc225887112862ccc59a8b39146a3d2c4d28119167641bc3e9800f1ef643a43b18ad7040613ac02880970efa034408f4119908e0e0401c82b70f122c6c1c7831915ae22fc50d85d500de1adc277863123962aa42d383f506ca15a4247877d11ed03fe32f802f0582010401b80dd008624144238381056e049c50d806f0d6e17ac2778aa90b4e48442b4877d06fe11cc4c540dd81fe2c1c2e58af515b62bb40008b010f0a1b1c2fd8f4116622cd47a580dd120a41bc4b9873920e5037615b8b1b071e3bf456b878901b903fe02182b701c750540718bce811302245d140e38722038a06ecebf143601bc04b4041806e00bc32f8041108e03543ef81d520b22cb48374041879600dc1c082c1005e197c291870500823a3c58385cb15ea2b6c576800116021e142fd89050d7e25cc07f906f070a2cb456b8b1b00a21f4c134941f01ba387c3698b31166a37b45318ae31e960d044ae8a4f07ce09b42ac812a81bb037438a8b311c3a2b8c0a0898107cd03fe000842719c20d9c58d81db045a19ea020c037058200bc02080438a863802020c381084e33841b48367024e035c0ed81ff15d202dc0a6867a806f0b04017865f00822c1c2e58af515b62bb42fd80ff0d8e112c08c890512e621c47a08b3316622cd459c8a351e962694097815b20de0fdc19f8037153241cc85c92270262010a0adc8710fd21b1c2258e8f0e8a246401c82b70f122c6c18c822d02b61bdc9878842825f211c363859d0e2a02841fa90ab20de071c59d41198b962c1c363844b15b62bb42fd8af500022c043c291f716622cd47a5890512e61ce41f29073163641bc7bf8b4c81ff010456d8aed0bf62bd42e58b071d1e0b0401787450cbe148c382891902321fa4423878b00be03543ef86d312e62c6c075906f011a21c470f8319045a2ccc59880bb146a301c531858b0bfe03fc02785a90b56229c33e81250fb504661e5804115b62bb42fd8af50b962c1c74782c1005e197c291870500022c043c289050d7e25cc08c86d3256208b46f68b31166a2c6c5318ae31e9633844ae8a4f07ce09b4837855903a604ae1a18303074a2a2c50c804f056222f208ccb01160e2bd43c2890512e6000406e8b31166a2b8c7a583e707ca0a0c58d87d3169a0144134941f0e2a15ec1f840418082084207fca8d151e29f431990a91075035642387d31f362582020c2c1008203541ba80ff120a3b9c5868dff0aaa04ac369856c81ab010401780d5108e0b0432f859d0e2a02841fa90ab06ea03fc4828ee7161e2c345198a431bfe04ac08c8937025e32544b481c795321f4c31d412f9dce2c346ff82d6823321c449f916706e2328a020c02f01aa211c32f85230e0a1e2c02f87df011a21ac1ba81191dce2c346ff92b1128632cc2238041287e1f4c04b806f12c1046666e8bc31189035616080d502325c0416080d50232075c0978c9b089640ec842412f8582035431f811999d203fe6588c99089640ec8e340d5a4f60b04017865f0a461c1406a81d701fe18fc67c886f00820464599899f120a3b9a08cc23b10de17f431f86fb0786250436b82e7140624147738cf7161e2c5439c879318062b640e887728083010462386b9007503fe32f802f058203540eb89050d7e3b9c5868dff01bb24142ce8e4d0336111c2c68e690e2a10a4a0f85eb09de071c2b185a681ab339c07f8cdd01aa318c4828ce701fe33a45af933d19ca2f0c6b4903b1ec62c54227844d0db62b6417387710bfe18cc316916c81ab337467484271f2200ec6228b15161a1eb418c8f4b1bfe22ec9498815195102862f584ef03dd02364238af1101a3e245f880dd23b9017e01788470fbe197c3dc8fc921d213bca0f896116460872026cd69161a37fc1e18c8b18b60b9c319916c804b1674213867b19520fb45d68e5710b638cc04580250aee1a22017c02f120e013202bc6fb0a2e0f0c43a404d956600bc942802f120e01341c88057005e430c1c080d50cbe11dc31185230e0a324c011897f18fe2d3c05089031b0632242b088710e6217f4046954718f22ccc5988b3516723dbc6038a2b14c63d2c4d28b0b1dfe0d1c1a9805f0252046436c812f080104a636b85b30ce904661a3834510ea29c418884c903ee04a4260408d884e39a402ec08d06cd013606a8057005e11dc4868b15161a2b646ff804d1962331465c805d120632ec8938b0b1dfe13ec08c8c952dea1b1431c80f3033319646104119921a2c346ff83cb0eb22bfc4a1894100cb063c4f7405d98f6013601789071926013401780d5120e146481d82d2809b00bc4838c9300ae00bc3ac865f08ee03542918705009a241c643890d161a37fc5878e431d0e0f0c57f86fb055a2a2c1738a03162a2b647a58315191231fc3988eff0bfa019402e8a6481ab489401740b989224ccc246404d920600be017804c80cb0ab4042806503f502361008f8880d7))) (q (q (ReplayFast.packedGroup 6 0x96207fc6d319910356170800e812300049218b00811b3f9c4d78a6480d717c4551405f91fe0b02026c6f914c9010632e8752801f010416088ff001d0106480800e806f034c1b5402f977e2d8a007c00f157e003c012d1ab0ca2462a010cb0d1bfe2c547a58b0f15c60832007c00f005e008458385cb15b6010402f8ad3006e00944838e8320de1b1c19f844b12e61cc4420897715da2da42fd8b3317fa2c6c035804c8083008456d85cb160e00bc007808d12e6005402080250d8e0f7c048404195b62c1c02082f0815b2b6c4bb8aed169a18f457985f10f7e1cbc0da81bb1eca394c47040918bfa2c0439c844b00023a3c04893a512961a741a2834716622b8c1074041960200540e780011d0641bc483833f12e61ce42258aed16d217ec5228ae5274a56f43fd86c5024a15343444021805e0aac017854f001e00bc01080ad01aa18fc02f8e83108225dc020800f005e008405680d5004a013474187e911562c3c5868b191466290c6ff89a50df603cc1df851705ee284c08c85e7089603fa020d1b30a86241c0204119920e0c6a07fc33f07ee1d0c76940f3adae328c63685bf12860b9446140d5801e00dc01040ad80be3a0c3f48cb118c6150c671890519ca1be43c6890d161e2c3458c8a33148637fc4d292cd1932112c19f83f71da641cc90795bd244202b202fc84112ee017a056c3db06b6079c056867102a6285a010c02f00420aaa068ca3317d22992010c02f001e25dc0688851120a00846588bcf0caa19646578c210be21f2c2b780f311d6071412e90888043003c4bb80d110a231540178905259a03fc01085fd0c7e241c06a87e519ee423467c40ff801e00bc0688905259a21444bb8c9919ca334c2258b9b16662ce44cf89a501ba31147418c630a86230c486830b0f32235c66340dd87220902068c02f001e22ac0468f7701a2009406e8b57196232f465c8cbb192a17f43c68e8318be1b9c5f59073158e28245188ad50caa3b6c45291091dea044432c89ab144630840148501188207b476040dd804a0344046802f004203747bb89070bfa03545998a2b0c7e1f9206ecce319ca318c669878d0a863d3c5cd40d584ea1b4c67c8c9b22e233da068c02f120e2f3c012800f1d06023445580d101aa2adc5a695e70c7e08c467a8cf9193633dc27d844b0f1a2eea06ac00f12ee16745868dff0bca09d2068cc9918c6334c225815917350236482802e80bf24c402f859c80d71b4c31e894b15e621ac2f887d911c100de420888b01aa2032017cab3001e00bc068808d006e017e741884112ee4b346f7893101aa3e1c02f8f88806f31ec007802f00d602340688e83108225dc96685191cda00dc6438c7f160a322201bc02314b22c3463f8b89121a195401b84f111860c2c46b87a119a103564bb932302ae10da068cc93001e00bc035808d004a146463f8c8b191217f439c9281166628ac7418e6c812f21ac2b78074811b25dc2ce86ad05b101ae481802e806f4f3c635402f801e25dc01788411d0600dc9668def12623e1c7c4859d0596017e16a8a7f10221f742ba4037801e00bc7418023108225dc01b8041004a08440078519161a37fc0269273190101364bb859d264501065c4890d169a579c3c485f100a21c044704037801e00bc74180230fd222ac3b680370a3201040268b90808325dc48695e700821e240c3404d961a2c646ff89a52a8e38c493d80230f5e1c84172848b18b60fdc63c4037911621044bb929504ce3e2449d941f0bde3e9c3e0890a805f003c01b802f042100de7418022805f00dc007802f259a146442889772bce17c43e5856f11d621ac0e2830b05f6551c47e8b390ba226945e786ab1e8500de007802f10a225dc3dd402f8422003caf385f112ee0084011802f006e2c340268dff0b3a00940518274809b2c346ff82bb16e900de01b8c7e805f0084af3800f004a1464736804d00be00bc035863f2606022e673873319c501ae5148cf480bf16742f88977126a24c43228e52809b579c00780418f7e17c44bb8b4d008201441188f650a961444470885709ed00be5878b0d148637fc017904480831efc2f88b4d00a208c40da854b0a2237543974037921a18fc43c95f8805f0f7462d4025a59a003a010ce83001f003c4838ab30042241c00740218042003c28c8903006e00947ad8c930046316c81d87bc804b00dc010865f005e003c01288470fa63dec04590e918ce1d8c7c3892d087613ac3c18171132e00e60288474806f197c017800f00420094481851900721f4c1808c93009a3232012c0210a32003c4818037004a324c0118e2f12862ccc4cf890d17862f04020804da0763222020ce2f12862cc465f8d37194e34bc39c81590bfa41ca01bc51919260c0471789431666267c0b58c88804b197c017800f1206008428c8f7f1536324c71789431666267c4868bc30cb22f6481d8c2e8043003c017865f004a211c02f87df011a3d4401089070a79008606a878b004201ac8ee4021a83e10ac2778aeb004236aa012c00f120e197c007802f0082009401180370601009664980250082197c2918705191a31ec7178c891ad21e4c58a8b0d1e962b646ff8b75191630f45da887f23ee37cc18c85b9089e1bdc2944025992631ec64680410476009400786230e0a31fc6448d690f262c545868ad91bfe2dd45a78c8b176a) (ReplayFast.packedGroup 6 0x62c47881db013631fc8df864d000618120c5c78d121a2c346ff8b1515b21c2c5878a65068631fc483800f18fe1e34676890d161e137c00e8c990e0a2d7c30f8ce7162a2b645868dff2216385c2928a9d124628cc66e8b4d031607447658f1d105632c440a83f5059e39520e8cb5f0e0a1a4c36587d502c2009c7848cb1078e133c177418b89be442c70b85251246007453186d310e649cc04d84090a5e0c0c264818a82b7318c0e8815a83b7105441581610cd5016e793805a839f23fc0e440d58282400c167405ba296035402d4171801e3ff206ac095039e03543c691e681ab03540b881cf03ae453c0e88095121a2c3c58a8b0d1c86385c1be8ad91bfe3a1c292809d0156479c491910b0362281410d8f8309f608c490141d7801e42da0e7c0d502e2074404a81c9039e1e34afc41d38352269449341d18a8601ec384823107c211f437241cfa7e617c44868b0f162a2c344cf8e431c2e2b646ff8e870a4a02acafc873112461c2c2f0863f179e311c4c181bf18d2171455141c9801e29ba0e3c00f0e622dfc62b8955176218aa0b8c0d5012a2d34483802302e21e346c84171838605c44a741c3801e25320b8c90d161e2c54586899f1c86385c1be8ad91bfe3a1c292809d015619646178c190e621c2c491910b168617845028c2104363bac634412b8be24b143978b7d0079046632a8c6081ab46d46e640b58c321d42056ca1f158e28c41e9875681571e9c0f681c3161e390c70b8a3306fa149404e919d073e026c31285a4812b240c12b405d883e0742026c147008f330478a8710801f003c82f8b13009a2acc82f8119008d013682f80471d060172023c00f20be26b4026805d15a62b6c8378b99008e04ac2e5404780ba2bd40238b1b16023cfc5638dc720be1e145d08dcf0a9a0a0c04a85fb0bfa1bbc5764095808e2c6c79f8ac717262acc0b886c6809b003c82f89ad009a2b4c5cc81c716022b6c83780471636417c0078aaf0b9602ac0e7809500460e2456b8027174a2fdc0564095960217f40238b1b001e417c0e782f103da0cfc5c98ac71462434c7868af3004e2b5a026c1c7008e013406a80b518b2311447f809481ab01346718d2b11fe540205ac04d008e035403d8159016a0b24645415983ca33ba05ad05f0cb2056496680b482b330744808c3881ab2eac63b404da0be011c007804d037e035461e8c45074610cc0138ade81ab417c007804d037e03546438ce3074610cc01388ca81ab417c966905f001e01340df80d519160e8c2198027178d035682f800f009a06fc02380b50702008c03d8433004e2e945fb8aac816b417c00781bf12f6035405a8c7f0746422c21980270e5200f4af340b5816a195431f8e6d067e325c3f28107874600fa06ac00f037e316c63183a30caa10cc0138c60809b011c0268c450cb23062026d20b20be4b3402380d5009a309460d8c2d183e0cfc05a404da0be4b3493c804701aa014c455905f001e120c3d382bd169a19644818b5f18c632647ff8ce5067e0134305860902b22b1c568846f141e381c4c790e106ba28940838ec082b30cfc29187330eaa1d4c26d8821177a139427d8a691dea0c0c56e8289042a2702026cc99067e3394399804d143e2b545638ef50eaa13ec26d8bbc824f05641224035806a2c0205ac5fd03da1e9c39989a6806b25cc00a87390069011e00780471626075a023c127008e003c0eb8419016a579c57640b5824e003c0eb8419016a3c9c85340b5816a003c093804703921064af341c9816a011c6a741c7801e25e40e940b5927a003c0938979008e2bb456d81c703ae190456b81bf016a245a0e3cadb024e003c0e48b9915a6305c00783a1008e2bb42fd812703922c04063833312f21db443d938f01562bcc39a87d91cb62b3474e84bf088e116446a93a50d8e408c19f8e53094641ba093c127008e003c5899062834340bc5a6412b80ba2aba093c04720c601740238aed024e00045698af5034225cc580886d15b64e3c579812b038d049e023812720c5075e0239062834324140d041c7969a011e00781c712f2076c124804703ae1dfc0ed800f038e25e4124804703ae079c8cd4047920e011a0f3c64f15b5076e12281d7838e075c00781bf04920ee4219886483af071c0078419057905ae0b58c6e8157003c0558b0083ab06dc23184bc83a724cc42c8e530d663a9a0e8c9c50975071e48381a19566017602e8901058223fc02e419388ca15c4360418789ae08a20b8c00f08b245aa06fc0df04261d7a0b5c38d1861056e612838d18c5017602e817f00ba36fa0acc00b0efd054e2b5812e829b19545644021961e390c40b88a5004104be12387b680bb0174677863f1a02241c02e8c928257003c23389ad04a901760078b13001e26b402e812b120e003c4bd8b4d037e0e8c5b08965160504ae483812a81ab257c0ea405d801e26b40ab8acb001e25ec717805d004632344868b15161a3d2c6ff8995037e322c7b181530d8a1264394405d80ba003c4bd814d132901760ab8f771596003c02e8023121a2c3c721899504aa04bc23383f508420f0473680d118fd01760078431075a017406a415792060b020a9c86f1df647dc36284470e5a12ec2ea90e2829b0ebc0df8b60825f003c12a83088257003caf38b4d04aa119a08cc119001d049e4d6800e823f17f480341199376)) (q (ReplayFast.packedGroup 6 0x295444680b8827b1e34398870b267e26cc0408411144e1f8c4154135906a247c15f875281f31e344868b0d1bfe2c5456c8b0f01f2101c2f140f99c2e1b3c3c687310e16248c20483b7251900a64c1889111c2238c2f4802881db24345868dff122a026c20885e281cb0cfc70540d1905e1a7c78e4013911620343df85f10026239412f93ac819f003cabf40ad828623f2055c06103d20c4c854836109260d0c0d789cb019d025648d9180810b111c7ee4057837a0172025c1630ea608fc15f86ca80530cac47e40138be21efc4704003801e000c00980291e4e2d72014c0990027003c00180290026012a02ac5fd0119004e00180290026003c793863680534074009c00f0006004c014804b9e4e0ea2014d0990027003c001802900262dac6948c6b1a4a32e4ac4854300aa2b2c690882b121a1a9c3548b0f162a2c344cf8f271332385c7a58ad91bfe16dc7a983bf0cae00862e181110e1616c46cf8a010e7a37cc10d4013800600a438280851e4e003c5658d530a8624345878b15161a267c7218ad91bfe3a1c0098021077a125c66240219c2e149465f8d431a5e248c398870b0bc1004e0078acb1aa6150c4868b0f1c863a1c5868dff162a2b641be8bcd1a823524699804b1e82004ca56894300421cc41df870b089e03942eb815f00ae08ec0e34085800600a45fa808524ce0ef44818bce810b240c0e44079920e0722014cf27000600a403c407f80fe47140fb4079801e18fc23689071ad9012e0078acb121a2c3c7218e87161a37fc58a8ad914662f346a08d491a66250c59e8941027a4cfc0c785b9010a442433640298f3a012c01480558c7e240c67a40299206003c31f8029000629bc5a6837516c620a43cf8d67162202ac587869b0c32311c721801d09aa2cbc3e383b919360784875890504fe0164196817a8053003c0018bf51aa5000e0148003157d0106007959c80530094001c00315b600a40118719001e00a4011800315a602544b9873115b641bc8ac8e8f0be2010402a8b070a762cb41c28b1b15ae1f644838f2700a208c45b48aa30b96152c5228b250b52415428685c717ca1d1c2928ecb1af237543448b010d4e205409282cf0b862d6202ac04100520e040018adb20de2b4c04a80ad16360e2402a807915ad02b601480ad004501562e58983070225cc39881ed0f220e2456b8709037e00fc3628aed16d217ec5998a1f158e28c43aa861d06be0fd407640418be200a4011838100062b4c04a89730e622b6c837834f069a01545838b2d070a2c6c56b87d9120e0144551854b0e02136c39180f90082034207cc00f22b246443ab40d1801e2b4c4b9873122b22a243aa8daf032a2c9c9144055800641bc014802315b6025402a80ad83a207c202ac00f067e1b1c22c8983069a0d441a788f10be20e0456989730e62456458d879107122b5c8178709037e1a4c2c0817309720804a1084db0b2e015497280011de2051202ac2330ebe403426c877c80533c9c0018adb016202540018ad312e61cc456d906f005203443c88b1b01f223b402a88150c1e1d3405640f9801e41bc8ac8b070a7603e41ad8b491462183450f40f98c36184487a8eca80ab003c001809512e62b4c3c88b1b0be21cc456d906f22b2260c476833303a220545a68ad7019204d40f08907038217f430686ad0e4a1cb40348711036e0b340e984030d8e0fac24e89c508b6015412e80f90471074e1ad8e4f124907063c88b1b0e62070209ac35d1c0a1d5a068c00f005217c4001809515a625cc3988adb20de456406884db0c1e187430c8a65143e2b5458f8a311d960d7458381ed163631a42e9813481a3003c01485f1012a000c56989730e622b6c837915903a6079c58d87d900a208c40e8854b09f614ec21f84d31512034427b8ad50b4636a43b841d183a223b20f3c73103da46844588ac70c22287a0e9c00303f500a60078003012a25cc56980290f222c6c3c48ab30be2456402081f1120e014411883a71546152c38090550a1a31a43918dd5160e14ec48f93270e4e074c595404192e61e4458d8789156617c440a800103f6241c028823115461c047f54029801e41bc1a183410be2148c4b9873115b64564747870503de136c26e830313522a9c10681fb020600a4332862300822c1c6d38b1b0fb2079a020cab3067e1b1c4c184590dca17d458d830b03da0102106c00f06820d0c7478adb09ba0c0c4d48633144a186430e8ab30a4645644558815106a1d3c312841506c228dc51a89a1164a3b2c58388ed16363b04014810303e107be007906f156623c44b9873115b645640f7820d0ea22b3c6d789a3164e18846bc8693160e009c0f8420d801e41bc56d89730e6207bc55988f122b2205441a883303f60804583853b041a3a2c3aa420d801e17c42e589730e62456474781e103da2c6c3ec890700a208c41d3827d154613ec10985a90eea301c2f04201804e23b43498b1b0c4207b435e41fb956607c64838b4c83df003c8ac861b06ae0d549638b251241079e7918aa283a30ccc1dc82a68383003c56d906f22b2287c58f8a31031614ec48f874b06b1062e4c188ed102a12849c486ad0d264b120adc6a70381056620a86a901962d2202dcef51dde4a0417684ce8007016c340805b18c6025437c815b19c633940ac800f0f1a33b45af890d161e385c51989230a4a) (ReplayFast.packedGroup 6 0x2b45808001002a1ce46bc8009164e296c5988ae71222250c4a087fb089a04f202dc00715b602c482f8003018e2bb451780c70601002670b8ae3123a1fec3498c2a800f0fbc0038c631b9a46d4003d05f0006017403080072d5e072438288ab00b62f3c004821d169a0204af34009881a2c3c58a8b0d1632267c70b8ae315b237fc4d2802f013a35e476583bf122216442c4887b08263ecc1d586170e7e08bc0d882250f36280c5088a2713da00240d782e280b71c144558b5f19623374673805b01ba2d346229175010317c43e5806b0462014435785cf04d21bcc42a807280b710345878b15161a2c6470b8a3315b237fc4d28d791d96104c94583bf078e164404086cb144e05840ae835b05c60d041a1879b00b5001e8f381d70bba1ad4001905f016201842ee8007121a19643cd80cd120e3072066c7cb0be21ab448386f3187a08c4028828b0a26143c1348f7300e61a44101814707d2036a003d05f0162017403085dd0c460f2c3828907161e385c04e8b19134a2c346ff8b1515b22b8c5198b7518f610346bc83bf122228ec00385d7191624fc2da85b90e72104c39f88d11001018602e80b120be000c05696af20be000c058805d015a0724af387450fd220fc19e8061112e0354080821d059a0332030c705115632c466e806101ba2d348ba806b1889033619e88fd0d620332166c12f16e10876486863f0f36311a097c7db11fa1ac40da80ef0aad040619e806b169903365878e171d623b2c349812e80c3018458740ad907e0354356868b0d2619843888305053621ac448821d07e60fd4223846b2676084a02ec0b120be000c02e8ce5018e57e202ec00320be02c4056805d019a0c1c1e58483059a2c545868ad91bfe04041da960882030b3c08043078162417c0668301969a0bfe4c18709037e009c35786b10e220c8c47e42c9988a339c3cd82c9121902b641f833d138a02b44488cc10ae6064c38840cd8162417c00180c785aa031c15e405d854a1f3402e94210cc2218466740c78d5a260c0df94af0e5217bc2f48711284227145b340b1816233bc9fa85ca8163417c3828003019a41bc4b98adb0d8e032406380b082b3260c3e6833303aa00a209ec5b50bad0326107801d1662296c201833f1d1e2c1c0ac85f708963d04488848d1c62221c46d40c7841e100c19f897305aa0b5c5768b01018e17ec39c8b690e062c940648925027a2b5a066c0cd2bce033482f80030be21f2c17f8301008207ba180ce012d06000cb82801d14b62cc45a68bcf0896483c7a0848b0d8a21ac18586f328d90bfe17f81c885af260c3e585f1107e00a464181b70d620cc416b42ff80060bbc70082f1803a5c12177c9830be22cc45a68709004e1b1433087111282218443588ac85af1c4439540cd83ae0b5c066825285cb4c3c9408694819b417c06681d705ae5a0c311870505e2237a16bc2d723690b8634981b885af0334b41905f0c461c1416b82e105ca243417d801d05fa296c5988d2d189e32ecb6b830d05dd0b965878b15161a0b9470b8a33054200745908ad91bfe02747098ca3187e32941df879b07550b5e066968311561fa416b890d05c20bec00e8a5b16620bf465d891101e50bf63cd920285f7325465180dd187d0b8606680032d06417c35686230e0a0b84178c9070a32322400e8b3114b63fb463d82ef9222001a170c5f11932196451e8c1f0de62f6a16bcb0f003a042a066d05f00060b54129800320be0b5416c800320be0b5416b898309061ab417082e5121a1e2415e88df120e06fc00e8729166219843888331187a00c443080cc85cb2c3c58a8b0d003a2b646ff8ca3187e0ed465242e1a0be000c17088610cc206f49ec42e18666000c3e6905f13064bbc40383070dca0af216ac9830d5a4b1416a866110c10b5e8da800320be20fc16a82d705b305c40f742d78006417c41f82d505ae1e244868b0f003a237a16bc83f2052481a16ac9830d5a4b1464183310e210b4e3cd82cf8f32310a08bd42100e60a4c08b42cd921a160c35d86490911017619982a5130650846258861037a32dc02e4029907e00a2165c8dd164643ea150c1ef003a3262056c0d51b562034405830509360a842b8841f01590b2658a8b0d15b237fc1da4065a5023ecc0328eee858b2c7c49242bf84ce28fa15dccc101aa05d43f740cd9eaa238a007c00f01990ac6007868e854f003c5a242a3801e30420bcc00f02f10a1e0078494850b003c5e64197801e065a13fc00f092d09f600784f484f7003c5cb4277801e2e3a139c00f0ca5096600784ae84af003c2364255801e3022127c00f0cfd092e00787c48493003c6b64247801e0ea2122c00f16b9090600791d8847f003caef4239801e2dfa119c00f130d08b60078d3a8437003c4c24215801e2622109c00f1921083e0079158841b003c6614201801e31d20fdc00f186d07be0078cec83db003c6a041e9801e34ca0f3c00f1a39074e0078d4883a3003c66c41c7801e33fa0e0c00f08850606007844482f7003c62b4163801e32aa0afcfb328662cc473c8fb8821b20d44de40619c2e3b2c6bc8591161a2c646ff89a525160f1c1df82f7055a29f44f4883700c24cd432681ae820b0434082947c828b241c736413d8d26009a05cc78d121a2c346ff8b1515b24cfc58789230e62390c70b81351632269409e8181089e)))) (q (q (q (ReplayFast.packedGroup 6 0xb483785cb12e61b1c01c80c915b500e6001905f000e41bc0268af3041e100c19f89730b962b6c34d863d15da0af403087cd007101865d28bf7156501361078403067e25cc2e587050f962b6c34d80c9007300a45808001002a00d439c8ae0805b00b416c802d04a600b4af3802d009a1a4c82f80392d0620ac0568ca30f32325a01cc69311be0cfc2018b491056030415e8373015e00c63cc8c7c805b00b40e4802d1c0200b4108802d20be000c3e585f1009a1a4c003870500625c14058806080631f2c4c18029169a1c2436286670b1233ac2e8881518d2247458f8dff1f6625142ca8031194500b6001804d0d26001c0168d3503a631dc65680f519de100c6ef8be503c21ce407f8d3c805b417c00187cb009a001c0168239040207a40b181ef067e17f403a820d04820fdc040848d091619640d4830b03f604043cd817b04620144289850f04d223f415881770072087c0fc8b5a820317f419f890d0cd62c3c58680c520e63f9c6ff873d070613fa03ac1ef0bfa0cfc0f487cb005208b46018b0f121a19643cd807503f500b682f804d0d26001c0168c6d18ba318c2fe81012d06317cb7f882b2ba62c943b78145145504060018c630bfa31745a587cb0d26260c0148c6f0e7203a43cd8c3b054a0ccc476818b056201a473681bd1ecd03a64868f1d10562c54586840715b237fc7f683aa805b188c00185230e0a042c19f801d08063cbc6ef8b49166220ac5928b1f165207840168a4101d203fc13a86d901621b5c0538ce51a5a32ecb6b8be52ba61fdc07240a7803a2cc47f680a705cd02c608186590161029e54289d508060cfc053866324de2f9439e844081ff1f2c73d40e981d203dc0838c8881d31e6c03a80c7920e265203ac107007e0ee461e404d800e417c0268075155a4cbc06796f7003a1aec5878b31121a031c06dd5d7241e1e6407f40c784ca260c27e85e90cce1fe203ac04d000e000c3a288ab00ea031c5a58c77040231b462e8c6118be1e64225890d1eb22c3c5868b1914aa1a7c066ce171bfe2694172931e818f01340638d3503a632b466d801d0f3227ca063c075009a001c063823903d208340b1824103a20cfc3cc890d161e2c345218dff0496112428b8fed241e19c4098808d05cd031e02688df015b0dcc00e8b0f121a1e648f44075809a094c026851f009a0b6482f8983009a000c46f801d057a2c3c59881bf121a1ca43c486c50052250402ec0750caa334a026c04d1c020174026905f000e08445a6810300061f2c2f8870500c202b40b1406180060bc4b829683179e296c030844b240220fc448927c80bb013482f80271699013682f80030be2001c023805d18ee080462e8c6318be5a0c34d844b272e013448740b1803a296c19f8cb116be3094225810480bb453c001905f008e001c085805d015b0cfc3e585f103d2083412081ef07ee17f404088c3091a0c2c0d487270d8a37b4116883f1122181a040ca5d14b2267c5158dff121a1dbc7a0405da0be001c001804702160cfcb41801d161e2cc4486805d0d8a483c4a08cbb19621dbc5f2405d808e17c439381a9120e007452d8519091a31ea023c5f113064af439281bd007a21841958c82800f011c04c8006809b1b140dc40478006001c3da905f008e017404086b1028e04f40a386b1011e000c02685f1198215cc330871110c21a440568053002603a42bb40ad8f6a0cbc10189911ee61d9a040c05d0f6a3d9404080ad0cc21c4443080db020223f2056c081015a1ed435780b081033d943da85f1019a17c47b287b5018e014c0748a3d0596156c03981410452020434540c79eca031c47e85310b5a20fc4308853030d031ea0286af02ce088c1fc405d809a1ed402e86b1028e031c09eccc10d22198466640c7836a051c358808f0f6a17c42ed86f30e4e21842b987111e2a11ac06389910aee1a4202ec7b51eca017406d88fd015a1984388886102030c94471871d11c902b67b287b511fa2414056804d120602c408081410452146c3c3881f03ba0fca080c7b510c2181c17c832505ea06041f540db8f6a17a435780b1019b156c38840c785a20b1a058c68b0d0e050466640ad9eca240c3da80ad11fa089c29887c910c2146c3308228815b1ed42f486af015a215438840ad8f6a0e2c345814110c101767b2804d0f6a17c42ed805d147a156c165871100e61bcc11480818d5e15da02ec5f10f6a241411880510a2a152c47e82270a620ca43b083c4809b017422e804c80bb260c3da8f6500ba06f4040405d93061ed47b2805d0103218447088e30bde1f0a02ec9830cc2107c65b8c8e80b3260c1529421122d011e023805d0421011e003804712063802023c05d0392017482f8007008e000cb418b4d2bce040c3da87050be2018441f805900262644298832f11fa1c443588e8c80c35c1400e8a5b16622f3c2c4844b118612347a088831c620c2c0a8886b25fa523202ec903000d011e48180470391016e32481d0808f240c001804705de579a023c90305e1001e82f800301620f2c003820f20de172c4b98adb00b62c1c02e8aed1566011c5808001002a1ce46bc8b25164e2c7c5b48ae71bfe0d041f383c72516250c4668283088e0abc1f583f302820602023c83f01aa0cf444b8b6d008e23f202ec007041e016c29d8b0712e6172c83780b120be1c1400186230d5a) (ReplayFast.packedGroup 6 0x1c01183810102000c015808515da25cc837820f004e2b6c34985fb00b21b1c20180971602000439c8b930589025e3e58027037e00a416b80ef001e047451e828c80b3020400180850056016417f4085810a00ac7004085810200ac003838d00f6150c0428c2f1872001c1c6807b0a86021461389830666008c1c0800302b20a940b5887b012e0a9c56a8b310f464a04611844704aa23b204bc4590d4902164c18333000e008c3728917037e23542f485c50e5e01a4ab040818056418a03ac83f11222392018ce1724be3fcc4d9402b89d2001e003802b0581001e47f800680572404003c00700560b02016c2a118c5001e48280068057240c003c007000600b4107906f0b9600ac583853b006220fc86b8aed0da6180c56d869b03121a344358b1f10162984a3b403192e63a3c1078b010002005439c8d79164e2c7c5738dff07ce09b43fd86fb1f664a0417485590cd20b9c3198ae0805700b4015800720be000c0188aed15b628bc02ccb4d0f9617c44c1906f004e1c240df805900ea11740cf8085038a0204470408588ba1f2c41f8dab046a1d9c27784eb064d01d638480270f9617c457686030b961b4c4c189730052199c5808001002a33ac2e6854109b601d4598894b088e0206263817280eb083c56d869b152a385c42e862106aa2492020c22b128100c686b802d8062579c018802d000e417c0018e0104220724b578bcf0e0a01d4020868d1c320872020ccdd0c9a010203ac075169a18fc02b8c8080eb31fc5a680578f9617c4035823100a20e9c2e782690e4601cc0dd82608063234c018802d0056001c82f80030be21f2c02b80f7010a01d202bc1d720be000c3e585f1006200b4015800700ae020403a83cc8103318c042826e80af417c00187cb0be200c4016802b000e0204206809700ea241c63f869b1056196402b40758f9617c437681b501e21c9c31c800f02f201d4128853516461da204bc7cb0be2031c042c6ed036a03c40288727001e01d2040c6ed04b232c432c8c21036a03c43938639001e01d4028853518821d8c3cd88151e3901d6134828d023500c68a7803111a5018607682f70b1e16144ee8546806346d401880c680af1e6c60c404d838607ba018d1e703ae000c82f8007005a00c4081802b0e0a010402682fd1219013634d83cb161e2c545868e1715b237fc7659265188220541da8f7101fe22444a4404199622d7c622840d0f3603744158b0f161a2c6434f8a331bfe26941df86fb015603b2018c7cb0be208ec483823109f6144c47e82dd006232241098c7f0bfa31ec3468c8b164a2c7c39c8c07145637fc71c83410a2e1bec43a4031907e5142016c02d042200b4001905f000e00ac018851e805b00b4af3802d0056001c82f804108ba0af437681b7130603c4a578729034e17bc0b682b0808300b416c802d0056417c00182bd130606fc3d4832b0bf2297c1fa8e5907fe1e24349882a805b417c0158007000600b40e48031807200c2016d05f000600ac003802d00725abc82f803908ba000c63981b70f96260c1e58041043a2c3c70b922924ca0fd440a84bb0ade0cc40e28fb10286082427587668083260c2418cdd05923114369883f0f361e042b7402d80625abc01887cb0052148c4c18483079600b434d8041043a2c3c58a8b0d1c2e2b646ff9265102a025c9588cf9076a311a020c983054a23b41998c6928422054430886b010a15fa018c7cb1306011c018804d00a600fc0209421094a3e2a026c0470f9617c44c1854904d2144c15888fd0656015a020c9830e1206fc2fc803c8063011c4c182a5066631a415881bd0b8a015a016c48307962b24164402b800e00ac107906f0b961b1c00e8b31005a2c1c22592730fd500b6015802d000e417c0188af30de206dc4c186ed057a52bc07880610e5217bc199870f056100c60db898300722b6c576864115ae009c384800f0346069455983a3023a12e40bb81c0805700b4003905f009a00ac69a81d318ee32b407a8cc52d060074587890d01ba1e6462c8cdb19de2d1c108869b036a03c4028934b169100ae026802d02fa001c03a802b047208040f4820d04820cfc01881d10f3224345878b0d1466290c7f38dff1da603941278fed0a2e072c09886fe806300ac1008075009a08341fb833f048207a411c802d000e417c0f785fd0cb2010404081fb0dda122c24681b501e204043cd817b120e014423c811b1fa2069a015c075009a001c82f80030e8a22acb41802b169631b462f844b006231843cc890d1eb22c3c5868b1914aa1a7c70b8dff134a0b9417540318896000c2f887cb18c61a6c91495d3165621ac9e689a5107e49f4245402b80ea0134016817d000e417c00e8b0f166224340158031120e036c35d4031991200745878031121900ae00e8b312d061c1445585230162029c01586230da6483c5e740a7803a2cc452d833f2d06339465d96d701e61a6c5f28f410fee04da015c01d16620cfc7f6851704c62aac331869b24522d245928b290056029a03ac10b2e090136016905f009a318c31f8c65023200e60db89830be200e2026c02d20be013403a81ef02e201d40db89830be200e40e4407580ea02b4af3407588060cfc0db89830be25a6401c872d0d262d340d18b4901820b041d1811c809b06dc4c188df193217c4b7880398dda1cb2016d05f0e0a)) (q (ReplayFast.packedGroup 6 0x12a49f986ad012a054c1fc899d03fa4132010c079001a008427480428043001c483807b004224347738bc28043008403d905f0e0a5abc5878e1722fa2c644d28b0d1bfe2c5456c8f4b1466267c43887932076250403f840d1d9635e41df8a3b0b22008c04f80c10bc213cc032407f801a2f3a010c007001a2d2c5e08c6d18be31c48b38c63121a195c81d844d161e2c545868e171e962b646ff8b65013e0082032c70b1be61a5c6c94023881a24441e188710f2603b401186cb06322632011c0ed0d96076c477834117461c2c43a400d80ca008c482806500462404006807f16990036006808d15e601fc378408d811a06fc0068973000e2bd42e58871012e0194011820f06c62c6c0758b3b120e06ac57683f528422b6c0c4808d0bd600344b9800715ea172c438809700ca083c2b980a10e4e2ffc58086c51f3e090ca194097801a019401180070123240412240659e4e003404c8007001a172c57a906f12e621c456d807f15da02ac36380650da6025c5594065801a2b6c03f8aed00ca28ba042c57310920acc19e837680cb0034837800715ea172c56d807f01562bb44b98871048a023424180af16022acc042809d163603ac32389411286019436e866d180e0c3c57d8090810b00340428ab2815f0034837800715ea172c56d807f01561b1c122808d01422acc015d42100560a6c32d40a18ae6028204ec007001a2bd44b980eb163641bc2e58adb00fe02ac3638aed10e20234747820f16662cc451a8c071c2e49342ff917d013a2d94463813f0c660d6c32083f515ae06fc0d540a190920282055caed12e63a3c107833f003a100c59880812392191c4db8b25146a2da41ad873b0e7a03140f14097841e1a6c2e5894104ee2cc41fa8a631caa049420040958d5a1dea046c00d233606cc03fc00d21ad016e229928c801b003402d82c080f7001c1ba400d920a003202dc903001900b657f80d10d850036006804d001a073c03f83cb000e00340f68201005a01ec0568b0d1bfe2c5456c800303d21e4c82f8483050a074c7b18943031e075c0e386d30c8e019402d821280ff001c006802d039e08fa02dc07f045900b60068003005a071c82f821306c6016a016c1d7001b00340168e008113142433b8131060502161b18b4c801b0034011807b20be00b40018b4d06c6579a016c4e9001b001c0068bab178224345868dff005a46d42a8402d801a31b4042905f175631dc81d80071782459c7b1818f121a0014637802d0006022436d8c5b00ff2c346ff84470796120c04b866d1072205403f4089a076111c0028c6f0006319462d80bd0e2215cc20e8192801b031c00696ae80ff0cf4ac588fd0566051c3f34059814e00be14d8710801b031c016808520be00bc16084830e0a000c3a283cb00fe35a45878e1710e61e4c068917d161a2a7458a8ad91e96298c4808d011706180c088809b027e29445088a7b001a316402c85ff249a18cc1bd916d051e022422b808d0da20bdc187821705e502363018b830f26192404685050c9a1ddc31780df1871023617b830f03ed0226301807d0daa04b48f7405990d60aa433786d517e633ba006cd69161e385c439917d0f2603440018901170604fc0888603162a2b645198745047602242ff8633011a003402c8c3906c65aa2044c86b055219bc36a8bf3159101fe6b48b0f1c2e21cc3c980d122fa2c346ff8b1515b226847a58a6314660014438903b1c3e2bfc4a0818f16c6044404d81b1027e294417b89db14f627ec41c821905da02bc28e8ba303e623bc39d835906ba157404a402f9e4e00bc0638210805f00bc0428d69018e00b482f903b07961c14241852d157a2c346ff88711282063c58a8ad9161e385c3c9807f013a076c66e88ef06864a2c2ff808880ff2c346ff88711282063c5878e1722fa2c5456c8f4b00fe03040888cdd105e4a2c41c866c80ff21c44a0818f14a202ac22a82ed2d3a01fa017cf2720be021401680c7042235a481d8b0d1bfe21c44a08b0f1c2e0f2c3828483159200bc060863f0155031e4838c8920be00b447f80c7120e0f2c04287050906036c6498d69161e385c439917d0f2603446b48b0d1bfe2c5456c89a11e962d3c61e811114a202ba06dc8ff192635a45878e1710e645f45868dff162a3d2c3c983cb0e0a120c438903b15fe250436c8b4f0cda053403f40c7920e322482f802d1e4e241c0428c930c460f2c382848318fe40ec3c988711ec635a45878e17169e030405540bd8d5a1a2c0a08153017a05d408b40c1a2fa2d9404e81108157063c5288ab9066a1152016c085000e00b45a58bab178231b463b8c5d121a459c81d8b0f161a3d8c2298e171bfe02ac63286db136e318a055d1b5005b02ac04296af1ad22c3c00e8c9b0c7e00b2058c6bb06c61bf2057c79310e240ec7b186d908aa2fbc10b807f12b214ac3bb40ad96aa35a462740ab810a241c6448d69161e007463c40a7998205d447e409787960b74731866d1ea9021600388ae81031b74229894480b306c409f89fb03e63f541bd4057800e3232015c7f30fcd001e0038023120a001c0118901000e008c1c08081010a41bc0158ad707120e1458d8b070666260c0018159054a1f34230898310c209540de88d5021212fa015c02b010a2bb48378081000e008c02c8b2d1636000c02b8cde80b300ac0428aed19be) (ReplayFast.packedGroup 6 0x30a2063c741281d025e00180230086001c0628063057215f42b980c70f5624345878b15161a385c7a58ad9157a0324047c0970566023c862958a811f023c3578bdf0d1103266ff87ab1c5e3d244c9940f0336496c1bc83b70c7e0a8c98d40c78ae602842f58e2f018e1b144a08f6316662f0c4cf863f1dce33ea063c9711699031600395e70006008c00380bd1a9e579c060c00312a60e6422887cb0052014c060806f085e07643e884eb11aa14342a240c18006114401480530f96254c4c18861057215bc64184ef065615149038912817b002c5a64047808e02ae0018983073201bc0de86610fa232dc46a4047800611440148053008e1f2c4a9898310c20ae4641856f0ae613bc1958a810b4e171c4544063800e353a023c00307321f2c7b58643240e28f403984eb085a060a014c00307321f2c5bc40078006001c060800300c6001c3c4802308a200fc483800b00a602f402385f1005209a42a580ab05621d840bb95b080c7000c003806301831eac483800b011a1e4c5ec40bd824e000a057c0fb18a5018e00180070046114401f82d500c500fe1698cd10f62313a003c043121a001c01f8907014b2d3c2a98c8c807f000c003890d161e385c011845100ca241c01f805318fe49940528815057a02ae4c187cb0be2320c2b785490656244a052c2bd00531f2c01c8028807f000c1d7803f0a65001e001890d161a37fc58a8ad91e962c3c70b80430046019435680ab120e5acc6448b4f191a31fc7f68871000a40ec92d8b6502ca0de46458111076e13cc2d4870b263622fc39d873d102a0c2c181958b09520acc052842d1e162f8c45180068157019401182d511a50276001839900da10bc0b78f91201d025e03890c505664fa203dc06d1371010e03d97048047010c0e480430422010c011957280af40ec4868f59161e2c3458c807f1c2e37fc4d2931f250200c698785910d29008e02196af0046010c398878d121a2c3c58a8b0d1632390c70b8ad91bfe2694743813522165c1407c803100ae02044d98379196201fe2258a5480af32cc67983fd089624443d940238046010c0e440238046010c4844023808655cc02196af008608443c6890d161e390c7438057008612141ba80030f1a24345878e171c861cc409a8b1515b22c346ff803120c6248c07c802300920e644c1895301ce068202bc0432e09007e00183ad0d5a4b14476801f0e21010e48381d700fe14640218d211a5632e46508b6b19c640ec02b8d250f124b3c3d286511a26000c6718659012e30b2021c9071926241c0218c88812f006c118409385c21232021c90703ae01fc63c85190f1a24345878e431d0e31fc0218c7a80ff241c64389071926241c03f808d800633941b98659001630ba03fc065120e121403d8c8d0e0a1e344868b0f1c863a1c49180f90046012403f808d057901ee483807a811b000c3568983037e0ebc073872880ff000c3568049130617c401c812b0e5a00b425880e680f7000c64c88df0cb2002c60f40658006018e483812680af40ec4868f59161e2c3458c8a550d4e0332021c3fd121a3d645878b0d163229543538e171bfe2694367920f1e8224442de848a805b2054024889111cd008e3c6890d161e390c3988e17026a2c3478e891f2806101c3ea84dd0136184c070401d8696000a003c7110d15000e0018007058100361e1802c8007240c0014007920a000e79380031566000c2e5800715ea25cc4388245001a2c1c837905f00860e04596838516362b5c4838aed00461e243ca8af300a209a447d801d163e37fc7a089430d8e111c13e8123037601cc10182810126353200ec20f001a2c1c56d853b0312001c57a906f1d1e247c060881517fe0084598801d0d8e0cf409784f90271008e001890715da2b6c02185cb000e2bd44b98871001a2c1c82f870500462c9c58f8f4b1bfe0f0c94d89430c8e121c15686f7219e22fa021c0030b96001c57a897310e2083c2428245001a14ec583906f1d1e417c3828adb01921b1c4838aed00861e243ca879701d62bcc02b8b25164e2c7c5958a351e9637fc4d283c32536250c3238021088e0ab413e89e9151601942be80630c822b5c0d78051074e124c091830b0376355c1404065809e01944188317117901964fb8111220e032c56240578006172c82f870512e641bc0068adb01921b1c0038af510e2083c583853b03120914747891f22fa2d94060881517fe22d44598021067a562c59b8b390a9a269490085c30a0a1b6c4f8404380062bb42e5800715ea25cc438820f001a14ec583906f1d1e008c5928b1f146a301c6ff85ff07864a6c32382e70c662da41ad873d018a0dea011c003041e00345838973000e2bd42e5865715da21c4242853b20de3a3c04f8b65018204fc0108b33146a301c2ff863316d21cf430a402187864a6c32382f68007000c64980030086008c001821318b6417c3828c89081a00345cf88710f26500432b903b00423d8c4158b0f162a113435386a91c2e28cc7a58ad9169e04fc08884c31af227e427987711be607346c94043801a31ea011c00300ad0086206800d173e1e4ca00865710562c3c58a8b0d1632385c56c8dff134a2d3c011882f1af1000e82f8007001a00840e98bc518ee34d46a18cc500061e4ca00840d161e20ac70b801d0d2635e465688152b9233bc34d833d06ee))) (q (q (ReplayFast.packedGroup 6 0x7c003804d002e00b2026c00300ca002caf3890300990196482804d8006007c123803d04ae241c0fa8c930caa09ca01ec63f048d005e8288905009a37a41ca8016806f00dc7e980030066579c481803781ea037c16c82bd01ea037caf3800700ca03a407a80df070200dc28f801f011a38d40028bc6806f000c10281bf011e21243b5859b0b4213b43938037007a0a7c55240f581d2007c12440f384e6336a074c003120e26d400f80e9032e196412340e9800600cc3ad40df80061f4c21e401f81be055c00f40e5800606fc3e8807313a6035c08e40df920a007a026c17b072a07ea00fc01f009a0b040038dbf01bb2a6c6af85330037000c11887d90035013600f8007009a241c07140cb87223112026c907169a000c483817f0442579a01cca771989008e448900311cd007e00f804d003e0b6400181f50391007e0018007003e00e406580dd003e579c06f801f00ca00e40118210804f009c0df89831c22422c0ea90db11fa01a445b4023804e1a4c01181bf1306384436280070702047c074891d162e5c145928b1f0a9a37fc5308945088e09e425c8173145603947bb40e98d26260c1c081bf102a0a1c070859701ca12e423184e681cb0fd46d4829c81c3000c21687d10562235406b8a7f17ae0dba06fc0030072007c00380df0197032c82840df800e0e0403280c301bb007c5a640db8006030c055898306560cc4068871100e61ca402b84ab11fa158c08986888187000c4a98983037e422c068872b0ae61c4421683310185034635787ec8073007c01c8b4c8197002caf340398006007c01995e6803f000c0328983000e0e0400f890720a2324c00581bf174a048407887a9065612fc25e83f5085a111c11e83fe805b31641ca8c38803f000c032800707021144483801f0196324c63f947f0d360ccc4c185f118d200e4476802d10d601042bf86c5088e05cc96240cb800606fc372899b01960694240842d0bde16041ff401f80ca001c1c086ad01960af44c1801e8197000c3f8899a80cb01946a740c98f963eba062c215148e105a058c9b9000502b671a8819178d024e350949480ff15a44074055928e000a003c007120601541604057930606dc358872880ab241400340318f3630f2014c0030f9a1c6a011c0030052002a003cf27012e001c02b8031004634d46568cc51a861e4c7d58f588047000c0188057004601545b78ca31a5e154c48680ad0f563dfc07b4055800600c402b800700461d1402a807f089640ec5bb80b10f561e6c6298f7f17b101fe5a98ca70f2640ec0688657089a03b202acc9516ae32fc2a98d688063015c0038023006234d46568c93198a33bc34d8f590f121e6c0658c5880630154644800700aa146402b802318f601fc1fe803101b62c7c0c84031800631ec45587450fd239f401880dd187901fe63c80558642015c003802300aa0314049807f121a03743c480cb1716311434d95d28127000c011800700ae01540628c99012608146be87cd12c655a2062c003192a2d5c65e8cb104b203a43cc879b195e31047bf819880ff112c5878b0d163201fc70b8dff134a4c7c50685172502016c7f6930f0b22301202ac0031156015c00380230e8a1fa473e8055012600c406e8c45120e0872018c44b07fa2c3c58c807f1c2e2694914931f141a2d7c018409380ae001c5a98c9905f630fc34d85fd161e2c344cf879b10563c7454a8dff081e104428b86fb077e03b4131825b0b1e27843fa813280ab32545ab8cb1188209642fe879b10563c744868405080e2c3c586899f0d2a37fc12d851700b63fb409883d500aa0b9a02bc3ef018a32240018093000e031428c8c7b00461d1481d8ca716ee015c3d5879b1786314c126962c818b0c84049800700461d1448380cd121a2c3c5868e171bfe2af406296f101620322066c0030f121e6c3c98e0318a503261bc8cbf196640ec5b2925b0c8e0eda062d1a51735024e1f78093018a3222049c0c51212001c0628519004a1c1431186ad019a03243cc879b01b62c7c52c8c7d000e146401185f101be03841fe8093141903860018cb1188219641268c2081bf000c64c8c3f0cb2093460f40db9bfe4a0464540cd800600943568007018a1464011883f1cfa0334599899f18fe24343c4879b0292196432185f1014230643798072819b1ab431187052a8e4114718886b110e126c406880b0bae0acc2b8817d11fa509c14a8711027601ca062c321018a1e6c3c48907004614b4065ce03000503164838025000e008c06280452bcd03164868b0d1bfe2c5456c80250e0a001c01187450192031413a80758c523bd2022c0030be21f2c41f80a1240e190c1dd876509d601cc0ff902b032a011447e825f00e9032600380230e8a243458a8b0d15b237fc13a80c50e723bbc940870b139103165ce8ca5197a2dcc02b40bd856e000a058c44b00ad02960f7865103cd001e003809780f2084a031c003014210b415c92f30cc205a43454007800e018c649408f800610b47064063800e0aaa021c4710005001e0018043000e03140478063014a243405e87aa80c7023c03180c5000e010c0118097121a00ec058879306e9025e55e855306e9023e0038097121101be2b9806f011d025e0018063018a001c0118399012e01bc036842f0cc240cc9798f9126c6228c815803b161a37fc063c0c70952) (ReplayFast.packedGroup 6 0x2e401885f30116067408782970c721dac26980a6814b1ab400f868b19821ca439281410b26170403d80b900e623f408a80310526029416d40e99206004c4838f270491000e554800281cf039c00140df87c6000a06ece7d0005035e4df800281ab3dfc00140d392a6000a067c97d000503360a5800281970ae400140c7a5e6000a062ce0d000502e63bc8002816f190c00140b58442000a054d02b0005029e0698002814b3cac001401d9bb2000a00cc01d0031025614c8002811f275c001408da6a6000a045d60f00050226a978002810f10b4001407fa6c6000a03dd2e1000501de988800280df3af4001406da5c6000a030c01d1385017e1cc800280bb035c001405586da000a025c36f000500fe21180028067106c0014031840e000a017c205000500a61d6800280370ecc00140139e4e006c00980cf0036075a009c0070026006c00b82128037006c28f801b002600a4017879d007d00be00d879d005e004c0148745115600c40058d5f009500c600d875a805f000c00d8007002600a4005802f0f6a251c01890f71e7203140ff87112bc600cc2668229196900c6001883f10c210940a080d71e16395a017c01b2bce001c00d80130052002c4838d5f121a2c346ff802f0062250c435805d04ce0252018c7051abe24345868dff162a2b643118007088e32240188c8b16ea31ec63e887d031e09aa018c0d51e2a0252017c77f0037004c00380171926000c003800b002600bc2f88055002e3dfc018801a80ab000c3e58f7f00aa176c51e92e100e6035c785808700be222c148405f800628f497087cb00aa0a4402cc003107e225c3219034806300c4644401b8026001c00b82c10006002c0098f7f000e005c6af801b0e8a22ac481804b98fe012600e890d161a37fc5878a631c2e2a544cf800b0206001c1e585fd0d3623e49329229058631ec37d809f009238c4253869504b6163c2c28621230202a44ff4049921a2c3c70b809f161a37fc37d926524520b0c2fe869b152a23e4531800707961134644851700c1006e017800700261f2c02a801b00871c44019402f8026001c00b8dbe8037000c3e58a3d128e4b84039814101ae3c2c1484017800628f41f14013812e004c28f800b002e004c0ef806d1abe24345868dff162a2b645878025005e292c4158f1d05861e741a48e431d0e002c36683730df6006a017c1df0016357c4868b0f1c2e001c0178059105500be0ef800b1abe24345878e171c861c1400386930066012448f804306922f1c30c8bc88027009400b802f00da324c0058d5f0096240c525801300be3c72025c00b1abe4b3c5c4804b161e2c5458687cf1c862b646ff8e87190e002c6af882b058631ec37d841113663222036c02f002e241448382110016012c96780e3179e5abc55e8b891e3a20ac2088b0f162a2c341618ad91bfe1bec4d9957280974b3c34d82590d3e2d7c6228ce300ca339458e820b01d900ce0198002805f009400b802f0016055c0254013902a004c024405f80be18fca0b405f988a1e9c671404b9abe001c9678b89161e390c70b804b124201663c783f5009f03545d6805907e1012e0018693009600ce06a80328097321c0248f77016a31fa017c025002e002c48380e3179e24141088007259e2e245878b15161a390c70b8ad91bfe012c490878f07ea035415d802f07e1012e74396af0e0a001c34982bb00923ddc2c4891f0e164a04021840f089e129a00dc4111365005e00b81ef02e2006c00b804a8037029400bc0250036147c00b879d0f49005e3ad823b1156002caf380170d9a240c1a4890d161e390c1b98e870171006e01280030442006c160404b8006088410940439fc2338c045804a80670b7c05382b30fad007e356868680173c9c00180070836002c6e2801f12fa013a00fc003003e001c20d800b1b8a017a005cf27000600cc003806d12fa31fc00180070066007c4be800b008501b6001801f0066001c02fc21b024e000c1d7841b08b212dc03b865a8067000c00380330836017c22f877f12de0e5a02fc003000e2b24019801f0087579c32a890301e5007e00f805f174a000c003841b0efe579c0df8983008617e407887a880bf000c003801f0016241c4be8d4e803f000c00383af083600cc4cd877e802f03741604007802e017c00340179202001e0038017003e038c0038017003e241c6af4065819632c201cccbf0722314a00fc065057a000c003801700ca2a6c15b8007002e019454d801f120a00e413f8393032d019603282c11206000c032801f04923dfc2994065920a000c0328f7f0eb5019600f8247120e18fc12b40378f26519200bc017006e2d3202dc003057210b4036866125e6228c063902a806f001c00b80370319005e0018017009f002c299401780f224144838017042100b62f5806f0ae6503c3628970802f000c00f8037002e0194016804d02fe241caf385eb09de148c382857d00e2001c1c097052d5e00142c4806f10921dac554807b011218fc6238b63009e2cc470b922907ea0ec405b807722aa01fa027c8711fda145c02d89b705ce09c45928b2714e62a446038f4b1416013c44a4089823e21c42be8b5f188a337495886d316662cc46038e1714c617fc926925b0b76022433e869317f101ee2b28f9880cb241c00f8374809b000c03d82b8805b0334a324017806e)) (q (ReplayFast.packedGroup 6 0x21c42fe840102aa00641e885bb07aa1cec9d240038002001457a4001800a2acc4828f27000a025c2e5800f0006002456d800720be00bc57686d3000200145178005012e002c06e87e90da62c1c34d85fd0e8a22ac3e585f1147a02dc02c807310d6053c0c492b10082103c598869514c6161433a4001800200540204009800a025c00185cb0d8e2b6c34d8007160e4e5c36987ea800f025c0028adb0006003c2e5802f15da001c00080150d922acc8cd80c1145d001e002802f15da2b6c517800f005e1f2c51e80b701622d32001c005005e2bb456d8025145e001404b800f005e00440038b010002172c00a89730e72418c00b80030036111c234894301a2002200dc07b07da050406c808f00e5000e2f887cb10a615cc27780c90006150482383f8802300143638011160e007c007802f20c62b6c5768909008a28ba008c00512e6006c58085cb002a0004363801123362acc002802f15da003c02f80c3008e0f6200dc005005e418c00d8ab28023001400580970e722b6c35193390afe2c9c58f8ae71bfe1ff49aa828907ae10e42599388801f001404b800b0b9625cc5698731001e2c1c01483cb005e2bb401386030da62b6c34d80230fd2007458d8791163a082c0ad803100222ccc5988aa11c2e298c932809f080219d4086806705ee2a0c0c2855d0a0618ba008c0970016001434d8aed0da6180c4b983c724e623a417385c314ce2c9458f8b6914c2100433a80b30aba0044030401d812e002c002800f160e2b4c0178aed0b96009c3698adb0d36008c55f89730c7a2bcc2f8802907961cc43ec801d03124ac402083f5081e10445998b31102a20cc1128b6914c651444f08401024a02cc1f6813302fa2d3405a847e803b00bc4358b4d012e00140178aed0b96009c3698ad315b61a6c31e8af300462afc014806b003a400c15f4027800a025c0178aed00520f2c0078b0712e62b4c39885cb15b6001c5808001002a009c58d8791163a082c0ad803500461e3c5928c0700e900d604b800b0d5200dc0d88a19006a057a013c02f004e2d3201bc09700161a9c3548110804f00144b98029000e00040178aed15a62b6c2e58015271e2bcc831806b0d5e009a003c005000e2afa018c517110a2ccc5988c0714c604a43b8400980122cc2014c005012e00c458d86c7001e2c1c56985cb004a241c5768adb01fa025c005800515da17ec4b987910e62172c0ad8b0704161b1c00f87e9005209ec9cb8a0d110a1b745928b27163e09c45b4847b15060d1c26781e30abe13742684029800a025c00589730f221cc42e5815b15da082c58e86a9022200a401ac6dd0db60bda014c00b012e00144b987910e62172c0ad8b1d0d52026c53d8aed0bf6007c3f4920f16662cc430c8f6f180e2da48d081ad068e07ac2af8bb8804f17c43ec823100a2152c269843f1baa1a1a00fc005012e172c00080152751003e002905f001e007c56d802f15da20f400280cf1565007e00280331306025448b80d7037a2b5c4e28adb057a30cc3748029130623b412e92c510ce01da007c00520be007c2e586c715b600c458d802f15da1b4c31e8af3006a2d34559805f0be2260c81780270e12003c01b4035800a002c04b897315a61e4456d85fd0d361cc42e58b01000200d400a8521068e0d145638b1f23722f440498624806f017c01b8891111e2324077846301ca0dfc2cb915b102100de02f8983006e400c0b9806900ba235402585c9102500de02f8a5301c100c60028adb20be00bc576863d004a2bcc05a8b4c805f241c012c0051565008e00280970b962c0400a8f1e803f0014559905f00be030c0f8401b80be034c055898301ce015c06d802280173a3c002c00b000a31fa009c085002611a4235833d11f9002e483800a802701ec1f683eb028229aa002c659000a3072006c071006201b2005c0051699001e021803f009d0016002821300f200160178905003600ec002800703ca0192003c0050076006c00f800d00161a6c31f94151e39001600695cd000e3c9c01b800d004a037c0428013007218fc67b8d01000a33e201ccce519de00146734013804a001c01b80df0ae6021400580131e4e08cc01d801b001a350c01c95e71c5e3d8c2f580a2807700f401b401b8026006c565401f803e00be00695cc803f0124017800701be15f402a801f10622404006806527e6003400580e300ca007c006800b002600ec57f8b0f161a385c6ff8abd09c2170c5e74065803e0034005806519ba339467786d31e0d0156003802f01be205400680250026002c79385730466579c27785eb0006169c39285670d0a029c05f4049805e00f600680d52bcd00de00680131e4e00f412b402f801a004c4b5801f1052540200fc00d00260dd2006c90301d2004c006801b8f560354017400d800e004c01280e9120e0034005801b1abe3c744868693161e385c48f83f514963c9c356808b003e1a2c11987290b32050405c8073022a00c402a401b81d20354299400d9206004c00d800d005f00dc057400d91fe001c0058013004a03a440a89070116006c6af8a4b1056243463f85fd161e2a5447c82c3005e002c4868b0d1bfe31ec64984110df60032017c01301d2241c3a280491a85006e003801301d2205400d802f01aa02e4046876b09da578c05392e50159022e79386ad046602942b9871100f6) (q (ReplayFast.packedGroup 4 0x2c6c18c83e515f22bdc70b8dff01d6025c0058003000a001c4b9887116ca2c1c32b91170822044401086788003000400280970016000c56d8bdd0e0a25cc2e588710a4600240038b0717fe20c405e8b1b01d60c644838aed0bf60034009869b0da64ac40c480bb16622cd42088a631e9619d42d581f6801b001404b800b00062c1c18c85cb0d8e09ec1fe844b1e821aa401b8b35167227ac7a589a503ee122c247807d119d002600080050121001e0028ab3120200940028083000a2acc0008005012e000c00489730b9621c41228483017a2b6c58d80eb0d36241c57686d32562010414e8b33166220c44178c0714c649340034009800a2acc00280010012091402f8011001e00cc037800d19aa031a007c0050002025c0058003048a417c02f801100fe172c0078009160225cc05e80eb056a2c6c39c8adb005e2bb42fd87050a4621c4363849f046e066c02d808104e20ce42be8a9115f23b32008c0050002025c001824520be02f44b9800916021ce456d802f15da17ec2e58871019e0134363849f005900260008005048a417c01789090002028404380c500c6032c026808900120274029875d019a1c5c2a5400f8002025c002824520be00bc40a8bff01422424004c08700be031c065804d011200ac03f8f99095202a2003c0030016) (ReplayFast.packedGroup 1 0x50132001455980050106240400280030012001c58389730b9621c456d8001017a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466374 : (runProg 6 (evenMask 217) (s2466374,get4 s2466374 0) p2466374).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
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
  intro h27 h44 h58 h61 h64 h106 h123
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2466374 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z2726 u61 61),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z882,Z3500,Z882,Z882⟩,⟨Z1487,Z4003,Z1487,Z1487⟩,(R u57 Z2074 57)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z2820,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1003,Z3668,Z1003,Z1003⟩,⟨Z1586,(R Z4067 u27 27),Z1586,Z1586⟩,Z2306⟩,⟨⟨Z526,(R u123 (R u121 Z3038 121) 123),Z526,Z526⟩,⟨(R u71 Z1152 71),Z3833,(R u71 Z1152 71),(R u71 Z1152 71)⟩,⟨Z1754,Z4131,Z1754,Z1754⟩,Z2433⟩,⟨⟨(R u7 Z694 7),Z3309,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1375,Z3936,Z1375,Z1375⟩,(R u6 Z1912 6),Z2630⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2759,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z926,Z3545,Z926,Z926⟩,⟨Z1511,Z4019,Z1511,Z1511⟩,(R Z2142 u58 58)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2847,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1045,Z3719,Z1045,Z1045⟩,⟨Z1622,Z4083,Z1622,Z1622⟩,Z2339⟩,⟨⟨(R Z578 u108 108),(R (R (R Z3181 u58 58) u61 61) u64 64),(R Z578 u108 108),(R Z578 u108 108)⟩,⟨Z1190,Z3874,Z1190,Z1190⟩,⟨Z1798,Z4147,Z1798,Z1798⟩,Z2477⟩,⟨⟨(R u71 Z729 71),Z3335,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1406,Z3954,Z1406,Z1406⟩,(R u70 Z1949 70),Z2659⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2781,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z955,Z3589,Z955,Z955⟩,⟨Z1531,Z4035,Z1531,Z1531⟩,(R u44 Z2227 44)⟩,⟨⟨Z421,(R Z2885 u64 64),Z421,Z421⟩,⟨(R u6 Z1076 6),Z3763,(R u6 Z1076 6),(R u6 Z1076 6)⟩,⟨Z1640,Z4099,Z1640,Z1640⟩,(R Z2380 u106 106)⟩,⟨⟨Z616,(R (R (R Z3232 u59 59) u61 61) u64 64),Z616,Z616⟩,⟨(R u57 Z1225 57),Z3902,(R u57 Z1225 57),(R u57 Z1225 57)⟩,⟨(R Z1846 u108 108),Z4163,(R Z1846 u108 108),(R Z1846 u108 108)⟩,(R u57 Z2506 57)⟩,⟨⟨Z786,Z3386,Z786,Z786⟩,⟨Z1422,Z3970,Z1422,Z1422⟩,(R u71 Z1988 71),Z2680⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2801,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z981,Z3620,Z981,Z981⟩,⟨Z1565,Z4051,Z1565,Z1565⟩,(R u44 Z2243 44)⟩,⟨⟨Z481,Z2906,Z481,Z481⟩,⟨(R u7 Z1116 7),Z3801,(R u7 Z1116 7),(R u7 Z1116 7)⟩,⟨Z1707,(R Z4115 u106 106),Z1707,Z1707⟩,Z2409⟩,⟨⟨(R u6 Z651 6),(R Z3261 u125 125),(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1295 u58 58),(R Z3918 u106 106),(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1879,Z2586⟩,⟨⟨Z845,Z3446,Z845,Z845⟩,⟨(R Z1453 u61 61),Z3987,(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2034,Z2696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z2742,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z892,Z3508,Z892,Z892⟩,⟨Z1492,Z4007,Z1492,Z1492⟩,(R u57 Z2081 57)⟩,⟨⟨(R u71 Z309 71),Z2829,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1022,Z3686,Z1022,Z1022⟩,⟨Z1598,(R Z4071 u27 27),Z1598,Z1598⟩,(R Z2324 u105 105)⟩,⟨⟨(R u44 Z543 44),(R u123 Z3050 123),(R u44 Z543 44),(R u44 Z543 44)⟩,⟨Z1158,Z3841,Z1158,Z1158⟩,⟨Z1769,Z4135,Z1769,Z1769⟩,Z2437⟩,⟨⟨(R u7 Z701 7),Z3313,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1389,Z3941,Z1389,Z1389⟩,(R u6 Z1920 6),Z2647⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2764,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z935,Z3551,Z935,Z935⟩,⟨Z1516,Z4023,Z1516,Z1516⟩,(R u44 Z2175 44)⟩,⟨⟨(R u1 Z373 1),Z2858,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1054 u69 69),Z3727,(R Z1054 u69 69),(R Z1054 u69 69)⟩,⟨Z1626,Z4087,Z1626,Z1626⟩,Z2348⟩,⟨⟨Z590,Z3198,Z590,Z590⟩,⟨Z1196,Z3878,Z1196,Z1196⟩,⟨(R u44 Z1804 44),Z4151,(R u44 Z1804 44),(R u44 Z1804 44)⟩,(R Z2484 u108 108)⟩,⟨⟨Z739,Z3351,Z739,Z739⟩,⟨Z1410,(R Z3958 u106 106),Z1410,Z1410⟩,Z1958,Z2663⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2785,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z960,Z3596,Z960,Z960⟩,⟨Z1537,Z4039,Z1537,Z1537⟩,(R u44 Z2231 44)⟩,⟨⟨Z437,Z2889,Z437,Z437⟩,⟨(R u70 Z1089 70),Z3776,(R u70 Z1089 70),(R u70 Z1089 70)⟩,⟨(R u1 Z1653 1),Z4103,(R u1 Z1653 1),(R u1 Z1653 1)⟩,Z2385⟩,⟨⟨Z625,(R (R Z3236 u59 59) u64 64),Z625,Z625⟩,⟨(R Z1237 u27 27),Z3906,(R Z1237 u27 27),(R Z1237 u27 27)⟩,⟨(R Z1850 u108 108),Z4167,(R Z1850 u108 108),(R Z1850 u108 108)⟩,Z2551⟩,⟨⟨(R u1 Z795 1),Z3412,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1426,Z3974,Z1426,Z1426⟩,(R u71 Z1999 71),Z2684⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2805,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z988,Z3632,Z988,Z988⟩,⟨Z1571,Z4055,Z1571,Z1571⟩,Z2278⟩,⟨⟨Z501,Z2910,Z501,Z501⟩,⟨(R u7 Z1124 7),Z3810,(R u7 Z1124 7),(R u7 Z1124 7)⟩,⟨Z1720,(R Z4119 u106 106),Z1720,Z1720⟩,Z2413⟩,⟨⟨(R u70 Z664 70),Z3294,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R (R Z1318 u89 89) u122 122),Z3924,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z1884,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z856,Z3469,Z856,Z856⟩,⟨Z1468,Z3991,Z1468,Z1468⟩,Z2045,Z2700⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z2751 u113 113) u125 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z897,Z3517,Z897,Z897⟩,⟨Z1497,Z4011,Z1497,Z1497⟩,(R u44 Z2121 44)⟩,⟨⟨(R u71 Z313 71),Z2836,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1031,Z3696,Z1031,Z1031⟩,⟨(R Z1612 u64 64),(R Z4075 u27 27),(R Z1612 u64 64),(R Z1612 u64 64)⟩,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z558,(R u123 Z3085 123),Z558,Z558⟩,⟨Z1172,Z3860,Z1172,Z1172⟩,⟨Z1775,Z4139,Z1775,Z1775⟩,Z2463⟩,⟨⟨Z709,Z3319,Z709,Z709⟩,⟨Z1393,Z3945,Z1393,Z1393⟩,(R u6 Z1925 6),Z2651⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2768,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z945,Z3563,Z945,Z945⟩,⟨Z1520,Z4027,Z1520,Z1520⟩,(R u123 Z2213 123)⟩,⟨⟨(R u1 Z382 1),Z2863,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1060 6),Z3737,(R u6 Z1060 6),(R u6 Z1060 6)⟩,⟨Z1630,(R Z4091 u106 106),Z1630,Z1630⟩,Z2359⟩,⟨⟨Z599,(R (R Z3205 u122 122) u125 125),Z599,Z599⟩,⟨Z1204,Z3882,Z1204,Z1204⟩,⟨Z1826,Z4155,Z1826,Z1826⟩,(R u57 Z2490 57)⟩,⟨⟨Z769,Z3373,Z769,Z769⟩,⟨Z1414,Z3962,Z1414,Z1414⟩,(R u7 Z1968 7),Z2667⟩⟩,⟨⟨⟨Z187,Z2790,Z187,Z187⟩,⟨Z969,Z3608,Z969,Z969⟩,⟨Z1549,Z4043,Z1549,Z1549⟩,(R u44 Z2235 44)⟩,⟨⟨Z448,Z2896,Z448,Z448⟩,⟨(R u70 Z1097 70),Z3783,(R u70 Z1097 70),(R u70 Z1097 70)⟩,⟨Z1661,Z4107,Z1661,Z1661⟩,Z2393⟩,⟨⟨(R u6 Z635 6),(R u123 Z3244 123),(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1272,(R Z3910 u27 27),Z1272,Z1272⟩,Z1860,(R Z2562 u58 58)⟩,⟨⟨(R u1 Z806 1),Z3422,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1431,Z3978,Z1431,Z1431⟩,(R u71 Z2004 71),Z2688⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2811,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z994,Z3644,Z994,Z994⟩,⟨Z1576,Z4059,Z1576,Z1576⟩,Z2289⟩,⟨⟨Z507,(R u57 Z2928 57),Z507,Z507⟩,⟨(R u7 Z1130 7),Z3823,(R u7 Z1130 7),(R u7 Z1130 7)⟩,⟨(R Z1741 u106 106),Z4123,(R Z1741 u106 106),(R Z1741 u106 106)⟩,Z2418⟩,⟨⟨(R u70 Z673 70),Z3301,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u123 Z1355 123),Z3928,(R u123 Z1355 123),(R u123 Z1355 123)⟩,Z1892,(R Z2615 u59 59)⟩,⟨⟨Z866,Z3483,Z866,Z866⟩,⟨(R (R Z1479 u89 89) u125 125),Z3995,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2054,Z2706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2755,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z911,Z3524,Z911,Z911⟩,⟨Z1506,Z4015,Z1506,Z1506⟩,(R u44 Z2128 44)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2841,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1037,Z3712,Z1037,Z1037⟩,⟨Z1617,(R Z4079 u106 106),Z1617,Z1617⟩,Z2334⟩,⟨⟨Z574,Z3158,Z574,Z574⟩,⟨Z1181,Z3864,Z1181,Z1181⟩,⟨Z1783,Z4143,Z1783,Z1783⟩,Z2470⟩,⟨⟨(R u71 Z721 71),Z3325,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1402,(R Z3950 u27 27),Z1402,Z1402⟩,(R u70 Z1941 70),Z2655⟩⟩,⟨⟨⟨Z88,Z2777,Z88,Z88⟩,⟨Z950,Z3570,Z950,Z950⟩,⟨Z1526,Z4031,Z1526,Z1526⟩,(R (R Z2218 u105 105) u108 108)⟩,⟨⟨(R u65 Z396 65),(R Z2880 u64 64),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1069 6),Z3752,(R u6 Z1069 6),(R u6 Z1069 6)⟩,⟨Z1636,Z4095,Z1636,Z1636⟩,Z2371⟩,⟨⟨Z609,(R (R Z3209 u122 122) u125 125),Z609,Z609⟩,⟨Z1213,Z3886,Z1213,Z1213⟩,⟨Z1835,Z4159,Z1835,Z1835⟩,(R u57 Z2499 57)⟩,⟨⟨Z777,Z3380,Z777,Z777⟩,⟨Z1418,Z3966,Z1418,Z1418⟩,(R u7 Z1976 7),Z2676⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2794,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z976,Z3614,Z976,Z976⟩,⟨Z1561,Z4047,Z1561,Z1561⟩,(R u44 Z2239 44)⟩,⟨⟨(R Z469 u106 106),Z2901,(R Z469 u106 106),(R Z469 u106 106)⟩,⟨(R u70 Z1103 70),Z3789,(R u70 Z1103 70),(R u70 Z1103 70)⟩,⟨(R (R Z1687 u105 105) u113 113),Z4111,(R (R Z1687 u105 105) u113 113),(R (R Z1687 u105 105) u113 113)⟩,Z2398⟩,⟨⟨(R u6 Z644 6),(R u123 Z3254 123),(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1291 u58 58),Z3914,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1869,(R Z2567 u58 58)⟩,⟨⟨(R u65 Z821 65),Z3437,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1440,Z3983,Z1440,Z1440⟩,Z2023,Z2692⟩⟩,⟨⟨⟨(R u7 Z294 7),Z2815,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z999,Z3656,Z999,Z999⟩,⟨Z1582,(R Z4063 u27 27),Z1582,Z1582⟩,(R Z2300 u61 61)⟩,⟨⟨Z521,(R u123 (R u121 Z3028 121) 123),Z521,Z521⟩,⟨(R u71 Z1144 71),Z3827,(R u71 Z1144 71),(R u71 Z1144 71)⟩,⟨(R Z1745 u106 106),Z4127,(R Z1745 u106 106),(R Z1745 u106 106)⟩,Z2422⟩,⟨⟨(R u70 Z679 70),Z3305,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R u123 Z1366 123),Z3932,(R u123 Z1366 123),(R u123 Z1366 123)⟩,(R Z1902 u69 69),(R Z2620 u59 59)⟩,⟨⟨Z875,Z3491,Z875,Z875⟩,⟨Z1483,Z3999,Z1483,Z1483⟩,Z2063,Z2719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2729,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z884,Z3501,Z884,Z884⟩,⟨Z1488,Z4004,Z1488,Z1488⟩,(R u57 Z2076 57)⟩,⟨⟨(R u71 Z301 71),Z2821,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1004,Z3670,Z1004,Z1004⟩,⟨Z1587,(R Z4068 u27 27),Z1587,Z1587⟩,Z2311⟩,⟨⟨Z527,(R u123 (R u121 Z3039 121) 123),Z527,Z527⟩,⟨(R u71 Z1153 71),Z3835,(R u71 Z1153 71),(R u71 Z1153 71)⟩,⟨Z1760,Z4132,Z1760,Z1760⟩,Z2434⟩,⟨⟨(R u7 Z695 7),Z3310,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1386,Z3937,Z1386,Z1386⟩,(R u6 Z1914 6),Z2639⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2760,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z928,Z3546,Z928,Z928⟩,⟨Z1512,Z4020,Z1512,Z1512⟩,Z2170⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2853,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1048,Z3721,Z1048,Z1048⟩,⟨Z1623,Z4084,Z1623,Z1623⟩,Z2341⟩,⟨⟨(R Z579 u108 108),(R (R Z3182 u61 61) u64 64),(R Z579 u108 108),(R Z579 u108 108)⟩,⟨Z1191,Z3875,Z1191,Z1191⟩,⟨Z1799,Z4148,Z1799,Z1799⟩,Z2481⟩,⟨⟨(R u71 Z730 71),Z3337,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1407,Z3955,Z1407,Z1407⟩,(R u70 Z1950 70),Z2660⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2782,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z956,Z3591,Z956,Z956⟩,⟨Z1532,Z4036,Z1532,Z1532⟩,(R u44 Z2228 44)⟩,⟨⟨Z424,Z2886,Z424,Z424⟩,⟨(R u6 Z1077 6),Z3765,(R u6 Z1077 6),(R u6 Z1077 6)⟩,⟨(R u1 Z1644 1),Z4100,(R u1 Z1644 1),(R u1 Z1644 1)⟩,(R Z2381 u106 106)⟩,⟨⟨Z618,(R (R (R Z3233 u59 59) u61 61) u64 64),Z618,Z618⟩,⟨(R u57 Z1226 57),Z3903,(R u57 Z1226 57),(R u57 Z1226 57)⟩,⟨(R Z1847 u108 108),Z4164,(R Z1847 u108 108),(R Z1847 u108 108)⟩,Z2511⟩,⟨⟨Z787,Z3388,Z787,Z787⟩,⟨Z1423,Z3971,Z1423,Z1423⟩,(R u71 Z1993 71),Z2681⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2802,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z984,Z3623,Z984,Z984⟩,⟨Z1566,(R Z4052 u106 106),Z1566,Z1566⟩,(R u44 Z2245 44)⟩,⟨⟨Z487,Z2907,Z487,Z487⟩,⟨(R u7 Z1118 7),Z3803,(R u7 Z1118 7),(R u7 Z1118 7)⟩,⟨Z1710,(R Z4116 u106 106),Z1710,Z1710⟩,Z2410⟩,⟨⟨(R u6 Z653 6),Z3291,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1306,Z3919,Z1306,Z1306⟩,Z1880,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z847,Z3447,Z847,Z847⟩,⟨(R Z1454 u61 61),Z3988,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2038,Z2697⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z2747 u113 113) u125 125),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z894,Z3510,Z894,Z894⟩,⟨Z1493,Z4008,Z1493,Z1493⟩,(R u57 Z2083 57)⟩,⟨⟨(R u71 Z310 71),Z2833,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1025 u5 5),Z3689,(R Z1025 u5 5),(R Z1025 u5 5)⟩,⟨(R Z1609 u64 64),(R Z4072 u27 27),(R Z1609 u64 64),(R Z1609 u64 64)⟩,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z548,Z3052,Z548,Z548⟩,⟨Z1163,Z3854,Z1163,Z1163⟩,⟨Z1771,Z4136,Z1771,Z1771⟩,Z2444⟩,⟨⟨(R u7 Z703 7),Z3315,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1390,Z3942,Z1390,Z1390⟩,(R u6 Z1921 6),Z2648⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2765,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z937,Z3553,Z937,Z937⟩,⟨Z1517,Z4024,Z1517,Z1517⟩,(R u44 Z2179 44)⟩,⟨⟨(R u1 Z376 1),Z2859,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1055 u69 69),Z3729,(R Z1055 u69 69),(R Z1055 u69 69)⟩,⟨Z1627,Z4088,Z1627,Z1627⟩,Z2351⟩,⟨⟨Z592,Z3199,Z592,Z592⟩,⟨Z1198,Z3879,Z1198,Z1198⟩,⟨Z1806,Z4152,Z1806,Z1806⟩,Z2485⟩,⟨⟨Z745,Z3352,Z745,Z745⟩,⟨Z1411,Z3959,Z1411,Z1411⟩,(R u7 Z1962 7),Z2664⟩⟩,⟨⟨⟨Z141,Z2786,Z141,Z141⟩,⟨Z962,Z3602,Z962,Z962⟩,⟨Z1538,Z4040,Z1538,Z1538⟩,(R u44 Z2232 44)⟩,⟨⟨Z440,Z2890,Z440,Z440⟩,⟨(R u70 Z1091 70),Z3778,(R u70 Z1091 70),(R u70 Z1091 70)⟩,⟨(R u1 Z1655 1),Z4104,(R u1 Z1655 1),(R u1 Z1655 1)⟩,Z2388⟩,⟨⟨(R Z627 u69 69),(R (R Z3237 u59 59) u61 61),(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1269,Z3907,Z1269,Z1269⟩,(R Z1851 u108 108),Z2554⟩,⟨⟨(R u1 Z798 1),Z3413,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1428,Z3975,Z1428,Z1428⟩,(R u71 Z2000 71),Z2685⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2806,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z990,Z3633,Z990,Z990⟩,⟨Z1572,Z4056,Z1572,Z1572⟩,Z2280⟩,⟨⟨Z503,Z2911,Z503,Z503⟩,⟨(R u7 Z1126 7),Z3811,(R u7 Z1126 7),(R u7 Z1126 7)⟩,⟨Z1722,(R Z4120 u106 106),Z1722,Z1722⟩,Z2414⟩,⟨⟨(R u70 Z667 70),Z3296,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R (R Z1319 u89 89) u122 122),Z3925,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z1886,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z858,Z3470,Z858,Z858⟩,⟨(R (R Z1476 u89 89) u125 125),Z3992,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2048,Z2701⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z2752 u113 113) u125 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z898,Z3519,Z898,Z898⟩,⟨Z1499,Z4012,Z1499,Z1499⟩,Z2122⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2838,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1032,Z3707,Z1032,Z1032⟩,⟨(R Z1613 u64 64),(R Z4076 u27 27),(R Z1613 u64 64),(R Z1613 u64 64)⟩,Z2329⟩,⟨⟨Z559,(R u123 Z3087 123),Z559,Z559⟩,⟨Z1174,Z3861,Z1174,Z1174⟩,⟨Z1777,Z4140,Z1777,Z1777⟩,Z2464⟩,⟨⟨(R u71 Z714 71),Z3320,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1394,Z3946,Z1394,Z1394⟩,(R u70 Z1935 70),Z2652⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2770,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z947,Z3564,Z947,Z947⟩,⟨Z1522,Z4028,Z1522,Z1522⟩,Z2214⟩,⟨⟨(R u1 Z385 1),Z2871,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1063 6),Z3739,(R u6 Z1063 6),(R u6 Z1063 6)⟩,⟨Z1633,Z4092,Z1633,Z1633⟩,Z2363⟩,⟨⟨(R Z601 u5 5),(R (R Z3206 u122 122) u125 125),(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1207,Z3883,Z1207,Z1207⟩,⟨Z1828,Z4156,Z1828,Z1828⟩,(R u57 Z2493 57)⟩,⟨⟨Z771,Z3375,Z771,Z771⟩,⟨Z1415,Z3963,Z1415,Z1415⟩,(R u7 Z1971 7),Z2673⟩⟩,⟨⟨⟨Z188,Z2791,Z188,Z188⟩,⟨Z973,Z3610,Z973,Z973⟩,⟨Z1550,Z4044,Z1550,Z1550⟩,(R u44 Z2236 44)⟩,⟨⟨Z450,Z2898,Z450,Z450⟩,⟨(R u70 Z1099 70),Z3784,(R u70 Z1099 70),(R u70 Z1099 70)⟩,⟨(R u65 Z1670 65),Z4108,(R u65 Z1670 65),(R u65 Z1670 65)⟩,Z2394⟩,⟨⟨(R u6 Z638 6),Z3245,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1274,Z3911,Z1274,Z1274⟩,Z1863,(R Z2563 u58 58)⟩,⟨⟨(R u1 Z809 1),Z3424,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1433,Z3979,Z1433,Z1433⟩,Z2005,Z2689⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2812,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z995,Z3645,Z995,Z995⟩,⟨Z1578,Z4060,Z1578,Z1578⟩,Z2294⟩,⟨⟨Z510,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z510,Z510⟩,⟨Z1132,Z3824,Z1132,Z1132⟩,⟨Z1742,Z4124,Z1742,Z1742⟩,Z2419⟩,⟨⟨(R u70 Z674 70),Z3302,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u123 Z1357 123),Z3929,(R u123 Z1357 123),(R u123 Z1357 123)⟩,Z1895,(R Z2616 u59 59)⟩,⟨⟨Z868,Z3486,Z868,Z868⟩,⟨(R (R Z1480 u89 89) u125 125),Z3996,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2059,Z2707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2756,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z919 u27 27),Z3525,(R Z919 u27 27),(R Z919 u27 27)⟩,⟨Z1508,Z4016,Z1508,Z1508⟩,(R u44 Z2130 44)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2844,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1039,Z3713,Z1039,Z1039⟩,⟨Z1618,Z4080,Z1618,Z1618⟩,Z2335⟩,⟨⟨(R Z575 u108 108),Z3178,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨Z1184,Z3866,Z1184,Z1184⟩,⟨Z1794,Z4144,Z1794,Z1794⟩,Z2471⟩,⟨⟨(R u71 Z723 71),Z3327,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1403,Z3951,Z1403,Z1403⟩,(R u70 Z1944 70),Z2656⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2778,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z951,Z3582,Z951,Z951⟩,⟨Z1528,Z4032,Z1528,Z1528⟩,(R u44 Z2224 44)⟩,⟨⟨(R u65 Z399 65),(R Z2881 u64 64),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1071 6),Z3756,(R u6 Z1071 6),(R u6 Z1071 6)⟩,⟨Z1637,Z4096,Z1637,Z1637⟩,(R Z2376 u106 106)⟩,⟨⟨Z610,(R Z3210 u122 122),Z610,Z610⟩,⟨Z1214,Z3895,Z1214,Z1214⟩,⟨Z1837,Z4160,Z1837,Z1837⟩,(R u57 Z2502 57)⟩,⟨⟨Z778,Z3382,Z778,Z778⟩,⟨Z1419,Z3967,Z1419,Z1419⟩,(R u7 Z1977 7),Z2677⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2796,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z977,Z3615,Z977,Z977⟩,⟨Z1562,(R Z4048 u27 27),Z1562,Z1562⟩,(R u44 Z2240 44)⟩,⟨⟨(R Z472 u106 106),Z2902,(R Z472 u106 106),(R Z472 u106 106)⟩,⟨Z1105,Z3791,Z1105,Z1105⟩,⟨Z1693,Z4112,Z1693,Z1693⟩,Z2399⟩,⟨⟨(R u6 Z647 6),(R u123 Z3255 123),(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1292 u58 58),Z3915,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R Z1874 u5 5),Z2579⟩,⟨⟨(R u65 Z824 65),Z3441,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R Z1450 u61 61),Z3984,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2025,Z2693⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2817,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1000,Z3661,Z1000,Z1000⟩,⟨Z1583,(R Z4064 u27 27),Z1583,Z1583⟩,(R Z2301 u61 61)⟩,⟨⟨Z522,(R u123 (R u121 Z3029 121) 123),Z522,Z522⟩,⟨(R u71 Z1146 71),Z3828,(R u71 Z1146 71),(R u71 Z1146 71)⟩,⟨Z1746,Z4128,Z1746,Z1746⟩,Z2424⟩,⟨⟨Z682,Z3306,Z682,Z682⟩,⟨(R u123 Z1367 123),Z3933,(R u123 Z1367 123),(R u123 Z1367 123)⟩,(R Z1904 u69 69),(R u123 Z2625 123)⟩,⟨⟨Z876,Z3495,Z876,Z876⟩,⟨Z1484,Z4000,Z1484,Z1484⟩,(R u57 Z2067 57),(R Z2721 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2730,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z886,Z3505,Z886,Z886⟩,⟨Z1490,Z4005,Z1490,Z1490⟩,(R u57 Z2078 57)⟩,⟨⟨(R u71 Z303 71),Z2823,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1013,Z3680,Z1013,Z1013⟩,⟨Z1589,(R Z4069 u27 27),Z1589,Z1589⟩,Z2317⟩,⟨⟨(R u44 Z540 44),(R u123 (R u121 Z3040 121) 123),(R u44 Z540 44),(R u44 Z540 44)⟩,⟨(R u71 Z1155 71),Z3837,(R u71 Z1155 71),(R u71 Z1155 71)⟩,⟨Z1763,Z4133,Z1763,Z1763⟩,Z2435⟩,⟨⟨(R u7 Z697 7),Z3311,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1387,Z3938,Z1387,Z1387⟩,(R u6 Z1915 6),(R u123 Z2640 123)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2761,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z929,Z3547,Z929,Z929⟩,⟨Z1513,(R Z4021 u106 106),Z1513,Z1513⟩,(R u44 Z2171 44)⟩,⟨⟨Z368,Z2854,Z368,Z368⟩,⟨(R Z1051 u69 69),Z3722,(R Z1051 u69 69),(R Z1051 u69 69)⟩,⟨Z1624,Z4085,Z1624,Z1624⟩,Z2345⟩,⟨⟨Z580,(R (R Z3183 u58 58) u61 61),Z580,Z580⟩,⟨Z1193,Z3876,Z1193,Z1193⟩,⟨Z1800,Z4149,Z1800,Z1800⟩,(R Z2482 u108 108)⟩,⟨⟨(R u71 Z732 71),Z3339,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1408,Z3956,Z1408,Z1408⟩,(R u70 Z1951 70),Z2661⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2783,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z957,Z3593,Z957,Z957⟩,⟨Z1533,(R Z4037 u106 106),Z1533,Z1533⟩,(R u44 Z2229 44)⟩,⟨⟨Z431,Z2887,Z431,Z431⟩,⟨Z1079,Z3767,Z1079,Z1079⟩,⟨(R u1 Z1647 1),Z4101,(R u1 Z1647 1),(R u1 Z1647 1)⟩,Z2382⟩,⟨⟨Z619,(R (R (R Z3234 u59 59) u61 61) u64 64),Z619,Z619⟩,⟨(R u57 Z1234 57),Z3904,(R u57 Z1234 57),(R u57 Z1234 57)⟩,⟨Z1848,Z4165,Z1848,Z1848⟩,Z2541⟩,⟨⟨Z789,Z3390,Z789,Z789⟩,⟨Z1424,Z3972,Z1424,Z1424⟩,(R u71 Z1994 71),Z2682⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2803,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z986,Z3625,Z986,Z986⟩,⟨Z1569,Z4053,Z1569,Z1569⟩,(R u44 Z2248 44)⟩,⟨⟨(R Z495 u27 27),Z2908,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨(R u7 Z1120 7),Z3805,(R u7 Z1120 7),(R u7 Z1120 7)⟩,⟨Z1715,(R Z4117 u106 106),Z1715,Z1715⟩,Z2411⟩,⟨⟨Z656,Z3292,Z656,Z656⟩,⟨Z1312,Z3920,Z1312,Z1312⟩,Z1881,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z849,Z3456,Z849,Z849⟩,⟨Z1457,Z3989,Z1457,Z1457⟩,Z2042,Z2698⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z2748 u113 113) u125 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z895,Z3512,Z895,Z895⟩,⟨Z1494,Z4009,Z1494,Z1494⟩,(R u44 Z2118 44)⟩,⟨⟨(R u71 Z311 71),Z2834,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1027 u5 5),Z3690,(R Z1027 u5 5),(R Z1027 u5 5)⟩,⟨(R Z1610 u64 64),(R Z4073 u27 27),(R Z1610 u64 64),(R Z1610 u64 64)⟩,(R Z2326 u125 125)⟩,⟨⟨Z554,(R (R (R Z3074 u58 58) u59 59) u64 64),Z554,Z554⟩,⟨Z1168,Z3858,Z1168,Z1168⟩,⟨Z1773,Z4137,Z1773,Z1773⟩,(R u44 Z2446 44)⟩,⟨⟨(R u7 Z704 7),Z3317,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1391,Z3943,Z1391,Z1391⟩,(R u6 Z1923 6),Z2649⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2766,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z939,Z3555,Z939,Z939⟩,⟨Z1518,Z4025,Z1518,Z1518⟩,Z2181⟩,⟨⟨(R u1 Z377 1),Z2860,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1056 u69 69),Z3733,(R Z1056 u69 69),(R Z1056 u69 69)⟩,⟨Z1628,Z4089,Z1628,Z1628⟩,Z2357⟩,⟨⟨Z593,Z3200,Z593,Z593⟩,⟨Z1200,Z3880,Z1200,Z1200⟩,⟨(R u44 Z1817 44),Z4153,(R u44 Z1817 44),(R u44 Z1817 44)⟩,(R Z2486 u108 108)⟩,⟨⟨Z749,Z3353,Z749,Z749⟩,⟨Z1412,Z3960,Z1412,Z1412⟩,(R u7 Z1965 7),Z2665⟩⟩,⟨⟨⟨Z161,Z2787,Z161,Z161⟩,⟨Z964,Z3603,Z964,Z964⟩,⟨Z1543,Z4041,Z1543,Z1543⟩,(R u44 Z2233 44)⟩,⟨⟨Z442,Z2891,Z442,Z442⟩,⟨(R u70 Z1093 70),Z3780,(R u70 Z1093 70),(R u70 Z1093 70)⟩,⟨(R u1 Z1656 1),Z4105,(R u1 Z1656 1),(R u1 Z1656 1)⟩,Z2390⟩,⟨⟨(R Z628 u69 69),(R u123 Z3242 123),(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1270,Z3908,Z1270,Z1270⟩,Z1852,Z2557⟩,⟨⟨(R u1 Z802 1),Z3415,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1429,Z3976,Z1429,Z1429⟩,(R u71 Z2002 71),Z2686⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2807,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z992,Z3641,Z992,Z992⟩,⟨Z1573,Z4057,Z1573,Z1573⟩,Z2283⟩,⟨⟨Z504,(R u57 Z2926 57),Z504,Z504⟩,⟨(R u7 Z1127 7),Z3816,(R u7 Z1127 7),(R u7 Z1127 7)⟩,⟨Z1725,(R Z4121 u106 106),Z1725,Z1725⟩,Z2415⟩,⟨⟨(R u70 Z668 70),Z3298,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R (R Z1320 u89 89) u122 122),Z3926,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z1889,Z2594⟩,⟨⟨Z860,Z3472,Z860,Z860⟩,⟨(R (R Z1477 u89 89) u125 125),(R Z3993 u106 106),(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2049,Z2703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2753,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z902,Z3521,Z902,Z902⟩,⟨Z1500,Z4013,Z1500,Z1500⟩,Z2124⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2839,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1034,Z3708,Z1034,Z1034⟩,⟨Z1614,Z4077,Z1614,Z1614⟩,Z2330⟩,⟨⟨Z565,Z3096,Z565,Z565⟩,⟨Z1176,Z3862,Z1176,Z1176⟩,⟨Z1778,Z4141,Z1778,Z1778⟩,Z2465⟩,⟨⟨(R u71 Z717 71),Z3321,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1395,Z3948,Z1395,Z1395⟩,(R u70 Z1938 70),Z2653⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2771,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z948,Z3566,Z948,Z948⟩,⟨Z1523,Z4029,Z1523,Z1523⟩,(R u123 Z2215 123)⟩,⟨⟨(R u1 Z386 1),Z2872,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1065 6),Z3741,(R u6 Z1065 6),(R u6 Z1065 6)⟩,⟨Z1634,Z4093,Z1634,Z1634⟩,Z2365⟩,⟨⟨(R Z602 u5 5),(R (R Z3207 u122 122) u125 125),(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1210,Z3884,Z1210,Z1210⟩,⟨Z1829,Z4157,Z1829,Z1829⟩,(R u57 Z2496 57)⟩,⟨⟨Z772,Z3376,Z772,Z772⟩,⟨Z1416,Z3964,Z1416,Z1416⟩,(R u7 Z1973 7),Z2674⟩⟩,⟨⟨⟨Z189,Z2792,Z189,Z189⟩,⟨Z974,Z3611,Z974,Z974⟩,⟨(R Z1555 u27 27),Z4045,(R Z1555 u27 27),(R Z1555 u27 27)⟩,(R u44 Z2237 44)⟩,⟨⟨Z453,Z2899,Z453,Z453⟩,⟨(R u70 Z1100 70),Z3786,(R u70 Z1100 70),(R u70 Z1100 70)⟩,⟨(R u65 Z1673 65),Z4109,(R u65 Z1673 65),(R u65 Z1673 65)⟩,Z2395⟩,⟨⟨(R u6 Z641 6),Z3246,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1275,Z3912,Z1275,Z1275⟩,Z1864,(R Z2565 u58 58)⟩,⟨⟨(R u1 Z811 1),Z3425,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1434,Z3980,Z1434,Z1434⟩,Z2011,Z2690⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2813,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z996,Z3651,Z996,Z996⟩,⟨Z1579,Z4061,Z1579,Z1579⟩,(R Z2297 u61 61)⟩,⟨⟨Z512,(R u123 (R u121 Z3026 121) 123),Z512,Z512⟩,⟨(R u71 Z1139 71),Z3825,(R u71 Z1139 71),(R u71 Z1139 71)⟩,⟨(R Z1743 u106 106),Z4125,(R Z1743 u106 106),(R Z1743 u106 106)⟩,Z2420⟩,⟨⟨(R u70 Z676 70),Z3303,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u123 Z1358 123),Z3930,(R u123 Z1358 123),(R u123 Z1358 123)⟩,(R Z1900 u69 69),(R Z2618 u59 59)⟩,⟨⟨Z872,Z3488,Z872,Z872⟩,⟨Z1481,Z3997,Z1481,Z1481⟩,Z2060,Z2710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2757,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z924 u27 27),Z3534,(R Z924 u27 27),(R Z924 u27 27)⟩,⟨Z1509,(R Z4017 u27 27),Z1509,Z1509⟩,(R u44 Z2132 44)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2845,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1041,Z3716,Z1041,Z1041⟩,⟨Z1619,Z4081,Z1619,Z1619⟩,Z2336⟩,⟨⟨(R Z576 u108 108),(R (R (R Z3179 u58 58) u61 61) u64 64),(R Z576 u108 108),(R Z576 u108 108)⟩,⟨Z1186,Z3868,Z1186,Z1186⟩,⟨Z1795,Z4145,Z1795,Z1795⟩,Z2475⟩,⟨⟨(R u71 Z726 71),Z3328,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1404,Z3952,Z1404,Z1404⟩,(R u70 Z1946 70),Z2657⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2779,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z952,Z3583,Z952,Z952⟩,⟨Z1529,(R Z4033 u27 27),Z1529,Z1529⟩,(R u44 Z2225 44)⟩,⟨⟨(R u65 Z405 65),(R Z2883 u64 64),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1073 6),Z3757,(R u6 Z1073 6),(R u6 Z1073 6)⟩,⟨Z1638,Z4097,Z1638,Z1638⟩,(R Z2377 u106 106)⟩,⟨⟨Z612,Z3211,Z612,Z612⟩,⟨Z1215,Z3897,Z1215,Z1215⟩,⟨Z1838,Z4161,Z1838,Z1838⟩,(R u57 Z2503 57)⟩,⟨⟨Z781,Z3384,Z781,Z781⟩,⟨Z1420,Z3968,Z1420,Z1420⟩,(R u7 Z1978 7),Z2678⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2797,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z978,Z3616,Z978,Z978⟩,⟨Z1563,Z4049,Z1563,Z1563⟩,(R u44 Z2241 44)⟩,⟨⟨(R Z473 u106 106),Z2903,(R Z473 u106 106),(R Z473 u106 106)⟩,⟨Z1110,Z3792,Z1110,Z1110⟩,⟨Z1701,(R Z4113 u106 106),Z1701,Z1701⟩,Z2401⟩,⟨⟨(R u6 Z648 6),(R u123 Z3256 123),(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1293 u58 58),Z3916,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R Z1875 u5 5),Z2580⟩,⟨⟨(R u65 Z830 65),Z3443,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R Z1451 u61 61),(R Z3985 u27 27),(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2028,Z2694⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2818,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1001,Z3663,Z1001,Z1001⟩,⟨Z1584,(R Z4065 u27 27),Z1584,Z1584⟩,(R Z2302 u61 61)⟩,⟨⟨Z524,(R u123 (R u121 Z3036 121) 123),Z524,Z524⟩,⟨(R u71 Z1148 71),Z3829,(R u71 Z1148 71),(R u71 Z1148 71)⟩,⟨Z1749,Z4129,Z1749,Z1749⟩,Z2425⟩,⟨⟨Z686,Z3307,Z686,Z686⟩,⟨(R u123 Z1368 123),Z3934,(R u123 Z1368 123),(R u123 Z1368 123)⟩,Z1905,Z2627⟩,⟨⟨Z878,Z3496,Z878,Z878⟩,⟨Z1485,Z4001,Z1485,Z1485⟩,(R u57 Z2070 57),(R Z2722 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2736,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z889,Z3506,Z889,Z889⟩,⟨Z1491,Z4006,Z1491,Z1491⟩,(R u57 Z2080 57)⟩,⟨⟨(R u71 Z308 71),Z2824,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1019,Z3684,Z1019,Z1019⟩,⟨Z1592,(R Z4070 u27 27),Z1592,Z1592⟩,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u44 Z542 44),(R u123 (R u121 Z3041 121) 123),(R u44 Z542 44),(R u44 Z542 44)⟩,⟨(R u71 Z1156 71),Z3839,(R u71 Z1156 71),(R u71 Z1156 71)⟩,⟨Z1768,Z4134,Z1768,Z1768⟩,(R u44 Z2436 44)⟩,⟨⟨(R u7 Z700 7),Z3312,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1388,Z3939,Z1388,Z1388⟩,(R u6 Z1918 6),(R Z2643 u113 113)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2762,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z931,Z3550,Z931,Z931⟩,⟨Z1514,Z4022,Z1514,Z1514⟩,(R u44 Z2172 44)⟩,⟨⟨(R u1 Z370 1),Z2857,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1053 u69 69),Z3725,(R Z1053 u69 69),(R Z1053 u69 69)⟩,⟨Z1625,Z4086,Z1625,Z1625⟩,Z2346⟩,⟨⟨Z583,(R (R Z3184 u58 58) u64 64),Z583,Z583⟩,⟨Z1194,Z3877,Z1194,Z1194⟩,⟨(R u44 Z1801 44),Z4150,(R u44 Z1801 44),(R u44 Z1801 44)⟩,(R Z2483 u108 108)⟩,⟨⟨Z735,Z3341,Z735,Z735⟩,⟨Z1409,(R Z3957 u106 106),Z1409,Z1409⟩,Z1952,Z2662⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2784,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z958,Z3595,Z958,Z958⟩,⟨Z1534,Z4038,Z1534,Z1534⟩,(R u44 Z2230 44)⟩,⟨⟨Z433,Z2888,Z433,Z433⟩,⟨(R u70 Z1086 70),Z3775,(R u70 Z1086 70),(R u70 Z1086 70)⟩,⟨(R u1 Z1650 1),(R Z4102 u106 106),(R u1 Z1650 1),(R u1 Z1650 1)⟩,Z2383⟩,⟨⟨Z622,(R (R Z3235 u61 61) u64 64),Z622,Z622⟩,⟨(R u57 Z1235 57),Z3905,(R u57 Z1235 57),(R u57 Z1235 57)⟩,⟨(R Z1849 u108 108),Z4166,(R Z1849 u108 108),(R Z1849 u108 108)⟩,Z2548⟩,⟨⟨Z792,Z3408,Z792,Z792⟩,⟨Z1425,Z3973,Z1425,Z1425⟩,(R u71 Z1997 71),Z2683⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2804,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z987,Z3627,Z987,Z987⟩,⟨Z1570,Z4054,Z1570,Z1570⟩,Z2276⟩,⟨⟨Z496,Z2909,Z496,Z496⟩,⟨(R u7 Z1122 7),Z3806,(R u7 Z1122 7),(R u7 Z1122 7)⟩,⟨Z1716,(R Z4118 u106 106),Z1716,Z1716⟩,Z2412⟩,⟨⟨(R u70 Z661 70),Z3293,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R (R Z1317 u89 89) u122 122),Z3922,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z1883,(R Z2590 u113 113)⟩,⟨⟨Z854,Z3467,Z854,Z854⟩,⟨Z1462,Z3990,Z1462,Z1462⟩,Z2043,Z2699⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z2750 u125 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z896,Z3515,Z896,Z896⟩,⟨Z1496,Z4010,Z1496,Z1496⟩,(R u44 Z2119 44)⟩,⟨⟨(R u71 Z312 71),Z2835,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1029 u5 5),Z3691,(R Z1029 u5 5),(R Z1029 u5 5)⟩,⟨(R Z1611 u64 64),(R Z4074 u27 27),(R Z1611 u64 64),(R Z1611 u64 64)⟩,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z556,(R u123 Z3083 123),Z556,Z556⟩,⟨Z1170,Z3859,Z1170,Z1170⟩,⟨Z1774,Z4138,Z1774,Z1774⟩,(R Z2459 u64 64)⟩,⟨⟨(R u7 Z706 7),Z3318,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1392,Z3944,Z1392,Z1392⟩,(R u6 Z1924 6),Z2650⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2767,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z942,Z3557,Z942,Z942⟩,⟨Z1519,Z4026,Z1519,Z1519⟩,(R Z2196 u59 59)⟩,⟨⟨(R u1 Z379 1),Z2862,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1057,Z3735,Z1057,Z1057⟩,⟨Z1629,Z4090,Z1629,Z1629⟩,Z2358⟩,⟨⟨Z596,Z3204,Z596,Z596⟩,⟨Z1202,Z3881,Z1202,Z1202⟩,⟨Z1822,Z4154,Z1822,Z1822⟩,(R Z2487 u108 108)⟩,⟨⟨Z761,Z3372,Z761,Z761⟩,⟨Z1413,Z3961,Z1413,Z1413⟩,(R u7 Z1967 7),Z2666⟩⟩,⟨⟨⟨Z163,Z2788,Z163,Z163⟩,⟨Z966,Z3606,Z966,Z966⟩,⟨Z1544,Z4042,Z1544,Z1544⟩,(R u44 Z2234 44)⟩,⟨⟨Z443,Z2892,Z443,Z443⟩,⟨(R u70 Z1095 70),Z3782,(R u70 Z1095 70),(R u70 Z1095 70)⟩,⟨(R u1 Z1659 1),Z4106,(R u1 Z1659 1),(R u1 Z1659 1)⟩,Z2392⟩,⟨⟨Z633,(R u123 Z3243 123),Z633,Z633⟩,⟨Z1271,(R Z3909 u27 27),Z1271,Z1271⟩,Z1857,Z2560⟩,⟨⟨(R u1 Z804 1),Z3417,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1430,Z3977,Z1430,Z1430⟩,(R u71 Z2003 71),Z2687⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2808,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z993,Z3642,Z993,Z993⟩,⟨Z1575,Z4058,Z1575,Z1575⟩,Z2287⟩,⟨⟨Z506,(R u57 Z2927 57),Z506,Z506⟩,⟨(R u7 Z1129 7),Z3817,(R u7 Z1129 7),(R u7 Z1129 7)⟩,⟨Z1731,(R Z4122 u106 106),Z1731,Z1731⟩,Z2416⟩,⟨⟨(R u70 Z670 70),Z3300,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1321 u122 122),Z3927,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1890,Z2595⟩,⟨⟨Z863,Z3477,Z863,Z863⟩,⟨(R Z1478 u125 125),(R Z3994 u106 106),(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2051,Z2704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2754,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z905,Z3522,Z905,Z905⟩,⟨Z1502,Z4014,Z1502,Z1502⟩,Z2126⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2840,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1035,Z3710,Z1035,Z1035⟩,⟨Z1616,Z4078,Z1616,Z1616⟩,Z2332⟩,⟨⟨Z570,(R (R Z3104 u108 108) u122 122),Z570,Z570⟩,⟨Z1178,Z3863,Z1178,Z1178⟩,⟨Z1780,Z4142,Z1780,Z1780⟩,Z2469⟩,⟨⟨(R u71 Z720 71),Z3323,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R Z1400 u27 27),(R Z3949 u27 27),(R Z1400 u27 27),(R Z1400 u27 27)⟩,(R u70 Z1940 70),Z2654⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2776,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z949,Z3568,Z949,Z949⟩,⟨Z1525,Z4030,Z1525,Z1525⟩,(R u123 Z2216 123)⟩,⟨⟨Z391,Z2875,Z391,Z391⟩,⟨(R u6 Z1067 6),Z3746,(R u6 Z1067 6),(R u6 Z1067 6)⟩,⟨Z1635,Z4094,Z1635,Z1635⟩,Z2369⟩,⟨⟨Z607,(R Z3208 u125 125),Z607,Z607⟩,⟨Z1212,Z3885,Z1212,Z1212⟩,⟨Z1831,Z4158,Z1831,Z1831⟩,(R u57 Z2497 57)⟩,⟨⟨Z775,Z3378,Z775,Z775⟩,⟨Z1417,Z3965,Z1417,Z1417⟩,(R u7 Z1974 7),Z2675⟩⟩,⟨⟨⟨Z190,Z2793,Z190,Z190⟩,⟨Z975,Z3613,Z975,Z975⟩,⟨(R Z1557 u27 27),Z4046,(R Z1557 u27 27),(R Z1557 u27 27)⟩,(R u44 Z2238 44)⟩,⟨⟨Z459,Z2900,Z459,Z459⟩,⟨(R u70 Z1102 70),Z3787,(R u70 Z1102 70),(R u70 Z1102 70)⟩,⟨(R u65 Z1679 65),Z4110,(R u65 Z1679 65),(R u65 Z1679 65)⟩,Z2396⟩,⟨⟨(R u6 Z642 6),Z3247,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1277,Z3913,Z1277,Z1277⟩,Z1866,(R Z2566 u58 58)⟩,⟨⟨Z814,Z3427,Z814,Z814⟩,⟨Z1439,Z3981,Z1439,Z1439⟩,Z2019,Z2691⟩⟩,⟨⟨⟨(R u7 Z292 7),Z2814,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z998,Z3652,Z998,Z998⟩,⟨Z1581,Z4062,Z1581,Z1581⟩,(R Z2299 u61 61)⟩,⟨⟨Z513,(R u123 (R u121 Z3027 121) 123),Z513,Z513⟩,⟨(R u71 Z1142 71),Z3826,(R u71 Z1142 71),(R u71 Z1142 71)⟩,⟨(R Z1744 u106 106),Z4126,(R Z1744 u106 106),(R Z1744 u106 106)⟩,Z2421⟩,⟨⟨(R u70 Z677 70),Z3304,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1365,Z3931,Z1365,Z1365⟩,(R Z1901 u69 69),(R Z2619 u59 59)⟩,⟨⟨Z873,Z3489,Z873,Z873⟩,⟨Z1482,Z3998,Z1482,Z1482⟩,Z2061,Z2713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2758,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z925,Z3540,Z925,Z925⟩,⟨Z1510,Z4018,Z1510,Z1510⟩,Z2135⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2846,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1043,Z3718,Z1043,Z1043⟩,⟨Z1620,Z4082,Z1620,Z1620⟩,Z2337⟩,⟨⟨(R Z577 u108 108),(R (R (R Z3180 u58 58) u61 61) u64 64),(R Z577 u108 108),(R Z577 u108 108)⟩,⟨Z1187,Z3873,Z1187,Z1187⟩,⟨Z1796,Z4146,Z1796,Z1796⟩,Z2476⟩,⟨⟨(R u71 Z727 71),Z3333,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1405,Z3953,Z1405,Z1405⟩,(R u70 Z1947 70),Z2658⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2780,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z953,Z3585,Z953,Z953⟩,⟨Z1530,Z4034,Z1530,Z1530⟩,(R u44 Z2226 44)⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R Z2884 u64 64),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1074 6),Z3762,(R u6 Z1074 6),(R u6 Z1074 6)⟩,⟨Z1639,Z4098,Z1639,Z1639⟩,(R Z2378 u106 106)⟩,⟨⟨Z613,Z3231,Z613,Z613⟩,⟨(R u57 Z1223 57),Z3901,(R u57 Z1223 57),(R u57 Z1223 57)⟩,⟨Z1841,Z4162,Z1841,Z1841⟩,(R u57 Z2505 57)⟩,⟨⟨Z784,Z3385,Z784,Z784⟩,⟨Z1421,Z3969,Z1421,Z1421⟩,Z1979,Z2679⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2800,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z979,Z3619,Z979,Z979⟩,⟨Z1564,Z4050,Z1564,Z1564⟩,(R u44 Z2242 44)⟩,⟨⟨Z474,Z2904,Z474,Z474⟩,⟨(R u7 Z1113 7),Z3795,(R u7 Z1113 7),(R u7 Z1113 7)⟩,⟨Z1705,(R Z4114 u106 106),Z1705,Z1705⟩,Z2404⟩,⟨⟨(R u6 Z650 6),Z3257,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1294 u58 58),(R Z3917 u106 106),(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R Z1876 u5 5),Z2583⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3445,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨(R Z1452 u61 61),(R Z3986 u27 27),(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2033,Z2695⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2819,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1002,Z3665,Z1002,Z1002⟩,⟨Z1585,(R (R Z4066 u27 27) u106 106),Z1585,Z1585⟩,Z2304⟩,⟨⟨Z525,(R u123 (R u121 Z3037 121) 123),Z525,Z525⟩,⟨(R u71 Z1150 71),Z3830,(R u71 Z1150 71),(R u71 Z1150 71)⟩,⟨Z1752,Z4130,Z1752,Z1752⟩,Z2432⟩,⟨⟨(R u7 Z688 7),Z3308,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1369 u89 89),Z3935,(R Z1369 u89 89),(R Z1369 u89 89)⟩,(R u6 Z1909 6),(R u123 Z2629 123)⟩,⟨⟨Z880,Z3498,Z880,Z880⟩,⟨Z1486,Z4002,Z1486,Z1486⟩,(R u57 Z2072 57),(R Z2725 u61 61)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466374 ok2466374)
