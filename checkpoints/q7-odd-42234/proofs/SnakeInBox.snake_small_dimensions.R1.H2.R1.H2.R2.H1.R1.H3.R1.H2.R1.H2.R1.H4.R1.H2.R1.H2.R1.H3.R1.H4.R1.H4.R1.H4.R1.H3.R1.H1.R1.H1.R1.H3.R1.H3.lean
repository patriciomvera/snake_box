import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s2458864 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 136904835916005) (lf 155653) (lf 155653)) (node (lf 2886000675) (lf 3211577) (lf 2886000675) (lf 2886000675)) (node (lf 94905178124558541550665754) (lf 100067638165556) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 132506252353741)) (node (node (lf 9961593105864873607174) (lf 69826438324271) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 89464347790445215167578120) (lf 3391845) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 106115691405471) (lf 13422805064) (lf 106115691405471) (lf 106115691405471)) (lf 48933972287513)) (node (node (lf 84023517438318590189256710) (lf 8255266907) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4228243499) (lf 14227767301) (lf 4228243499) (lf 4228243499)) (lf 8412634141899923931268) (lf 123709890977997)) (node (node (lf 1286173) (lf 3244303) (lf 1286173) (lf 1286173)) (node (lf 105015777091751) (lf 12080021521) (lf 105015777091751) (lf 105015777091751)) (lf 1663051) (lf 1013431976714698912))) (node (node (node (lf 73733) (lf 136905372803241) (lf 73733) (lf 73733)) (node (lf 88253503491431971867082756) (lf 3547567) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 35738222026797) (lf 105565330604086) (lf 35738222026797) (lf 35738222026797)) (lf 1744981)) (node (node (lf 1187977) (lf 925807) (lf 1187977) (lf 1187977)) (node (lf 128104984289417) (lf 3539307) (lf 128104984289417) (lf 128104984289417)) (node (lf 106115691421881) (lf 131955757547606) (lf 106115691421881) (lf 106115691421881)) (lf 123709622493385)) (node (node (lf 1253401) (lf 8523849841) (lf 1253401) (lf 1253401)) (node (lf 91882494582086001678942224) (lf 16643981317) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 98531217821735768159698950) (lf 9298167940976408625308)) (node (node (lf 12684861589) (lf 3522841) (lf 12684861589) (lf 12684861589)) (node (lf 66524816023607) (lf 15033573472) (lf 66524816023607) (lf 66524816023607)) (lf 981897982156300482) (lf 7047258181))) (node (node (node (lf 1122313) (lf 109412288176132714901618730) (lf 1122313) (lf 1122313)) (node (lf 30239724216359) (lf 3342667) (lf 30239724216359) (lf 30239724216359)) (node (lf 103916399665325) (lf 117660227125306) (lf 103916399665325) (lf 103916399665325)) (lf 1761367)) (node (node (lf 10403111059) (lf 1007667) (lf 10403111059) (lf 10403111059)) (node (lf 102815948431523) (lf 3219847) (lf 102815948431523) (lf 102815948431523)) (node (lf 1597507) (lf 136354475212896) (lf 1597507) (lf 1597507)) (lf 50033349713947)) (node (node (lf 101715094462601) (lf 8121098305) (lf 101715094462601) (lf 101715094462601)) (node (lf 3557187619) (lf 12482723847) (lf 3557187619) (lf 3557187619)) (lf 48933166964805) (lf 105785658228184424664121374)) (node (node (lf 10805829783) (lf 3309861) (lf 10805829783) (lf 10805829783)) (node (lf 101717107974297) (lf 98966247473176) (lf 101717107974297) (lf 101717107974297)) (lf 14832771277) (lf 13208364209366475784230))) (node (node (node (lf 9887797121271134814212) (lf 7584129069) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 100617059360931) (lf 3490135) (lf 100617059360931) (lf 100617059360931)) (node (lf 35738356244511) (lf 126456722931776) (lf 35738356244511) (lf 35738356244511)) (lf 122060220711062)) (node (node (lf 99516339658901) (lf 2039929) (lf 99516339658901) (lf 99516339658901)) (node (lf 401453) (lf 1089553) (lf 401453) (lf 401453)) (node (lf 46734412161093) (lf 138554169589866) (lf 46734412161093) (lf 46734412161093)) (lf 53332555817045)) (node (node (lf 50031738707987) (lf 3482023) (lf 50031738707987) (lf 50031738707987)) (node (lf 11363464594523139899412) (lf 15435874311) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 119311039013063) (lf 6510321745)) (node (node (lf 123705863954589) (lf 3178801) (lf 123705863954589) (lf 123705863954589)) (node (lf 136902151184537) (lf 98967321215016) (lf 136902151184537) (lf 136902151184537)) (lf 13893198023) (lf 66528037642343)))) (node (node (node (node (lf 9518817198302440767492) (lf 132506789404873) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11208532131) (lf 3473723) (lf 11208532131) (lf 11208532131)) (node (lf 105016045559979) (lf 116560312827956) (lf 105016045559979) (lf 105016045559979)) (lf 8855446076609906966672)) (node (node (lf 1302663) (lf 132507192090831) (lf 1302663) (lf 1302663)) (node (lf 97318121824421) (lf 3539301) (lf 97318121824421) (lf 97318121824421)) (node (lf 105015911309471) (lf 125358553464916) (lf 105015911309471) (lf 105015911309471)) (lf 66526963769369)) (node (node (lf 118207768879251) (lf 1024123) (lf 118207768879251) (lf 118207768879251)) (node (lf 11879702695) (lf 14630469637) (lf 11879702695) (lf 11879702695)) (lf 1630279) (lf 139103053766869)) (node (node (lf 2214830101) (lf 3178773) (lf 2214830101) (lf 2214830101)) (node (lf 104465954168998) (lf 12482723857) (lf 104465954168998) (lf 104465954168998)) (lf 12175256455500821782594) (lf 7181475939))) (node (node (node (lf 1122437) (lf 9150666052579048063144) (lf 1122437) (lf 1122437)) (node (lf 125905424130211) (lf 3195205) (lf 125905424130211) (lf 125905424130211)) (node (lf 33539064504349) (lf 119858981978166) (lf 33539064504349) (lf 33539064504349)) (lf 46734814781461)) (node (node (lf 1204243) (lf 132507192074449) (lf 1204243) (lf 1204243)) (node (lf 8560118005452542083208) (lf 3342701) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 106115691389089) (lf 123159932829786) (lf 106115691389089) (lf 106115691389089)) (lf 136903762026649)) (node (node (lf 48932092846103) (lf 8523817057) (lf 48932092846103) (lf 48932092846103)) (node (lf 132503030849709) (lf 1032197) (lf 132503030849709) (lf 132503030849709)) (lf 118211393167559) (lf 53332690001999)) (node (node (lf 1302559) (lf 3277083) (lf 1302559) (lf 1302559)) (node (lf 35737953542185) (lf 15436226662) (lf 35737953542185) (lf 35737953542185)) (lf 1679437) (lf 13134550210374361710628))) (node (node (node (lf 79791760605864921497911300) (lf 130857655943338) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 56628540137507) (lf 3244369) (lf 56628540137507) (lf 56628540137507)) (node (lf 106115557138605) (lf 126456320278586) (lf 106115557138605) (lf 106115557138605)) (lf 12617996333166656897046)) (node (node (lf 46730922074131) (lf 1666398938913718322) (lf 46730922074131) (lf 46730922074131)) (node (lf 129204361715875) (lf 3408255) (lf 129204361715875) (lf 129204361715875)) (node (lf 5033746499) (lf 128658162139236) (lf 5033746499) (lf 5033746499)) (lf 104576584816600607743361050)) (node (node (lf 119309428072601) (lf 3162371) (lf 119309428072601) (lf 119309428072601)) (node (lf 3691405331) (lf 13422362631) (lf 3691405331) (lf 3691405331)) (lf 57730333745221) (lf 123710025195679)) (node (node (lf 12819095707) (lf 3260711) (lf 12819095707) (lf 12819095707)) (node (lf 136902151184567) (lf 109961363914776) (lf 136902151184567) (lf 136902151184567)) (lf 5436465227) (lf 131407143297191))) (node (node (node (lf 1286277) (lf 13429788193594112835628) (lf 1286277) (lf 1286277)) (node (lf 6715398561535624495238) (lf 3440987) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 69823350956063) (lf 138551351017536) (lf 69823350956063) (lf 69823350956063)) (lf 66526426882133)) (node (node (lf 7822122132367603810436) (lf 16712016089) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11611234469) (lf 11274616837) (lf 11611234469) (lf 11611234469)) (node (lf 97926090784102505085681668) (lf 16107159664) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 68725718605909)) (node (node (lf 120407194837147) (lf 3178761) (lf 120407194837147) (lf 120407194837147)) (node (lf 846777897163456660) (lf 16107044871) (lf 846777897163456660) (lf 846777897163456660)) (lf 128107132035269) (lf 123710025212113)) (node (node (lf 106113677893785) (lf 3391797) (lf 106113677893785) (lf 106113677893785)) (node (lf 9150418326558640242840) (lf 109962437656616) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 16040714439) (lf 57731273269289)))) (node (node (node (node (lf 1204359) (lf 128108608430249) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 3195197) (lf 1351717) (lf 1351717)) (node (lf 855787295844155546) (lf 125356405981236) (lf 855787295844155546) (lf 855787295844155546)) (lf 6107603027)) (node (node (lf 1695903) (lf 131407411994831) (lf 1695903) (lf 1695903)) (node (lf 128104984289447) (lf 3457383) (lf 128104984289447) (lf 128104984289447)) (node (lf 1581121) (lf 136353669906516) (lf 1581121) (lf 1581121)) (lf 136903762043093)) (node (node (lf 100615985488019) (lf 16980353213) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819226795) (lf 15301640197) (lf 12819226795) (lf 12819226795)) (lf 56630151028807) (lf 123709890928845)) (node (node (lf 85837127663781805736280084) (lf 3162391) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 104465886920854) (lf 13422960712) (lf 104465886920854) (lf 104465886920854)) (lf 129206509478091) (lf 6913024067))) (node (node (node (lf 73735) (lf 1925227) (lf 73735) (lf 73735)) (node (lf 6641602578041397330052) (lf 3342663) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 68723839311925) (lf 128655075131446) (lf 68723839311925) (lf 68723839311925)) (lf 12544200349672429731860)) (node (node (lf 5570207763) (lf 132507124957392) (lf 5570207763) (lf 5570207763)) (node (lf 58827831877675) (lf 3391859) (lf 58827831877675) (lf 58827831877675)) (node (lf 106115557105825) (lf 131956025983066) (lf 106115557105825) (lf 106115557105825)) (lf 136903761928345)) (node (node (lf 84628054252200188107210772) (lf 8523620417) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 106114751766697) (lf 10200743943) (lf 106114751766697) (lf 106114751766697)) (lf 127007486173379) (lf 52232909938767)) (node (node (lf 2080595991) (lf 3211553) (lf 2080595991) (lf 2080595991)) (node (lf 66524279119913) (lf 16107315312) (lf 66524279119913) (lf 66524279119913)) (lf 663629) (lf 127558718357668))) (node (node (node (lf 7379454313395251101828) (lf 8389533803) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 88859811120682653817520134) (lf 3424597) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 139101174472861) (lf 138550948364346) (lf 139101174472861) (lf 139101174472861)) (lf 122610110881991)) (node (node (lf 46731190542357) (lf 2039989) (lf 46731190542357) (lf 46731190542357)) (node (lf 1053937981860438178) (lf 3178881) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 13356277955) (lf 15301853284) (lf 13356277955) (lf 13356277955)) (lf 121510733373595)) (node (node (lf 7969822186296669536392) (lf 3227907) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 31339638579237) (lf 14362001415) (lf 31339638579237) (lf 31339638579237)) (lf 99135164195684672269221896) (lf 122610245099679)) (node (node (lf 14966841503) (lf 3457321) (lf 14966841503) (lf 14966841503)) (node (lf 106115288703145) (lf 123155503644696) (lf 106115288703145) (lf 106115288703145)) (lf 6375989319) (lf 127558852591782))) (node (node (node (lf 1679533) (lf 69826572574827) (lf 1679533) (lf 1679533)) (node (lf 1384489) (lf 3342685) (lf 1384489) (lf 1384489)) (node (lf 69823216705583) (lf 119860189937736) (lf 69823216705583) (lf 69823216705583)) (lf 53332287348761)) (node (node (lf 30238247673875) (lf 136904768684216) (lf 30238247673875) (lf 30238247673875)) (node (lf 12684992677) (lf 12214255621) (lf 12684992677) (lf 12684992677)) (lf 125907571876035) (lf 53332555767885)) (node (node (lf 102815008776339) (lf 3178765) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638307680279) (lf 16912449543) (lf 34638307680279) (lf 34638307680279)) (lf 128107668971721) (lf 123710025113761)) (node (node (lf 7084274890716363292816) (lf 3522869) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 34638710399003) (lf 123156577386536) (lf 34638710399003) (lf 34638710399003)) (lf 62128917192777) (lf 66527500738633)))) (node (node (node (node (lf 1597587) (lf 136904835899593) (lf 1597587) (lf 1597587)) (node (lf 29140078370853) (lf 3350935) (lf 29140078370853) (lf 29140078370853)) (node (lf 103366643761306) (lf 136351522422836) (lf 103366643761306) (lf 103366643761306)) (lf 5839151171)) (node (node (lf 139273) (lf 1080995317913600174) (lf 139273) (lf 139273)) (node (lf 128104984289445) (lf 3391851) (lf 128104984289445) (lf 128104984289445)) (node (lf 35738221944865) (lf 123159664394326) (lf 35738221944865) (lf 35738221944865)) (lf 123709622509721)) (node (node (lf 6715326495144419672198) (lf 8523735103) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16040583343) (lf 15704342533) (lf 16040583343) (lf 16040583343)) (lf 56630687883331) (lf 139103322218653)) (node (node (lf 14832345243) (lf 3375385) (lf 14832345243) (lf 14832345243)) (node (lf 31339772813337) (lf 14362484822) (lf 31339772813337) (lf 31339772813337)) (lf 120410416439491) (lf 1876069))) (node (node (node (lf 1122439) (lf 7181459531) (lf 1122439) (lf 1122439)) (node (lf 8412526040113757855876) (lf 3457353) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115557187765) (lf 12214845494) (lf 106115557187765) (lf 106115557187765)) (lf 14832836821)) (node (node (lf 5570256915) (lf 1085498367650955440) (lf 5570256915) (lf 5570256915)) (node (lf 10994520702001000833058) (lf 3539315) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 869299194305118368) (lf 125359358771296) (lf 869299194305118368) (lf 869299194305118368)) (lf 1794139)) (node (node (lf 88520954929301) (lf 8389533793) (lf 88520954929301) (lf 88520954929301)) (node (lf 7084346957107568115856) (lf 12080021511) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 8486430125394151096454) (lf 69825364451359)) (node (node (lf 6375596055) (lf 3457315) (lf 6375596055) (lf 6375596055)) (node (lf 66524279021593) (lf 16912621692) (lf 66524279021593) (lf 66524279021593)) (lf 14027432139) (lf 13208364209916567371846))) (node (node (node (lf 237573) (lf 8389484621) (lf 237573) (lf 237573)) (node (lf 127004935774371) (lf 3359063) (lf 127004935774371) (lf 127004935774371)) (node (lf 9298010295745849426076) (lf 117660629778496) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 122060287959238)) (node (node (lf 83418980732527781374738436) (lf 1876181) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3288703019) (lf 1089543) (lf 3288703019) (lf 3288703019)) (node (lf 1613893) (lf 138553901154406) (lf 1613893) (lf 1613893)) (lf 122060556427418)) (node (node (lf 32437673631771) (lf 3293443) (lf 32437673631771) (lf 32437673631771)) (node (lf 93089501971846011145191444) (lf 15033171975) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 99135754527527676485861384) (lf 1843297)) (node (node (lf 53328528777241) (lf 3195179) (lf 53328528777241) (lf 53328528777241)) (node (lf 136901614280873) (lf 131951596797976) (lf 136901614280873) (lf 136901614280873)) (lf 14027448523) (lf 62129454243941))) (node (node (node (lf 647185) (lf 69826438324327) (lf 647185) (lf 647185)) (node (lf 31338833158153) (lf 3408225) (lf 31338833158153) (lf 31338833158153)) (node (lf 96114251527134608856825886) (lf 128656283091016) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 53332287332425)) (node (node (lf 47832447000599) (lf 8389615675) (lf 47832447000599) (lf 47832447000599)) (node (lf 3288719399) (lf 12885426181) (lf 3288719399) (lf 3288719399)) (lf 125907840344261) (lf 68725718556701)) (node (node (lf 837756402579759250) (lf 3293453) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11437260579666835947542) (lf 10200743953) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 8560226109437932765320) (lf 123709622460577)) (node (node (lf 2617548835) (lf 3473719) (lf 2617548835) (lf 2617548835)) (node (lf 34638576050203) (lf 131952670539816) (lf 34638576050203) (lf 34638576050203)) (lf 132505178595529) (lf 66528037642281))))) (node (node (node (node (node (lf 286725) (lf 128108608659657) (lf 286725) (lf 286725)) (node (lf 3422871587) (lf 3359035) (lf 3422871587) (lf 3422871587)) (node (lf 94905178124558541550600218) (lf 102266661453876) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 132506252353737)) (node (node (lf 1302673) (lf 69826438291535) (lf 1302673) (lf 1302673)) (node (lf 89464347826474012186542088) (lf 3424613) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 106115691372719) (lf 117661971955796) (lf 106115691372719) (lf 106115691372719)) (lf 66526426865689)) (node (node (lf 84023517546408279781031942) (lf 8255266875) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4228243495) (lf 14228168788) (lf 4228243495) (lf 4228243495)) (lf 8412670170696942895236) (lf 139103322218715)) (node (node (lf 2214830107) (lf 3260687) (lf 2214830107) (lf 2214830107)) (node (lf 105015777091735) (lf 12080783412) (lf 105015777091735) (lf 105015777091735)) (lf 58829979623499) (lf 1013431976446263456))) (node (node (node (lf 172037) (lf 132506789159081) (lf 172037) (lf 172037)) (node (lf 88255274378863047984037892) (lf 3457347) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738222026781) (lf 109963377180726) (lf 35738222026781) (lf 35738222026781)) (lf 51133264076883)) (node (node (lf 1319057) (lf 7584211025) (lf 1319057) (lf 1319057)) (node (lf 6789194545579406164104) (lf 3178861) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 106115691421873) (lf 136353804124246) (lf 106115691421873) (lf 106115691421873)) (lf 136904298930389)) (node (node (lf 13745439023113) (lf 8523849825) (lf 13745439023113) (lf 13745439023113)) (node (lf 91882494649641645491191824) (lf 16644087928) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 113812943986883) (lf 1826911)) (node (node (lf 14832345237) (lf 3162395) (lf 14832345237) (lf 14832345237)) (node (lf 31339772715033) (lf 15301640209) (lf 31339772715033) (lf 31339772715033)) (lf 1053955576194228418) (lf 7047258149))) (node (node (node (lf 40134926082057) (lf 131407411765419) (lf 40134926082057) (lf 40134926082057)) (node (lf 56628003282983) (lf 3408207) (lf 56628003282983) (lf 56628003282983)) (node (lf 103916399665309) (lf 119859250413626) (lf 103916399665309) (lf 103916399665309)) (lf 52232775721031)) (node (node (lf 84672462880915) (lf 811091) (lf 84672462880915) (lf 84672462880915)) (node (lf 129204227498147) (lf 3416479) (lf 129204227498147) (lf 129204227498147)) (node (lf 5033730115) (lf 138553498501216) (lf 5033730115) (lf 5033730115)) (lf 104576584825608357357961290)) (node (node (lf 119307280490633) (lf 8120967233) (lf 119307280490633) (lf 119307280490633)) (node (lf 3557187603) (lf 12483354682) (lf 3557187603) (lf 3557187603)) (lf 40136939708425) (lf 105785658228184424395685918)) (node (node (lf 12819112095) (lf 3162407) (lf 12819112095) (lf 12819112095)) (node (lf 136901614297269) (lf 100065759117336) (lf 136901614297269) (lf 136901614297269)) (lf 14832738501) (lf 131407277777095))) (node (node (node (lf 1286289) (lf 8389435469) (lf 1286289) (lf 1286289)) (node (lf 127005338427555) (lf 3539287) (lf 127005338427555) (lf 127005338427555)) (node (lf 69823350956091) (lf 128655746220096) (lf 69823350956091) (lf 69823350956091)) (lf 1777753)) (node (node (lf 117108525703317) (lf 8121032793) (lf 117108525703317) (lf 117108525703317)) (node (lf 368677) (lf 1187973) (lf 368677) (lf 368677)) (node (lf 55530505183301) (lf 15704506474) (lf 55530505183301) (lf 55530505183301)) (lf 68725987057755)) (node (node (lf 10404224882845128286226) (lf 3514795) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11363464596172608667668) (lf 15436144742) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 128107132035271) (lf 53332555735073)) (node (node (lf 106113677910169) (lf 3211569) (lf 106113677910169) (lf 106113677910169)) (node (lf 136901614182553) (lf 100066832859176) (lf 136901614182553) (lf 136901614182553)) (lf 14966972619) (lf 62129454243913)))) (node (node (node (node (lf 1204357) (lf 132506789404841) (lf 1204357) (lf 1204357)) (node (lf 11476967587) (lf 3506491) (lf 11476967587) (lf 11476967587)) (node (lf 105016045559963) (lf 117659824472116) (lf 105016045559963) (lf 105016045559963)) (lf 8855446076609906933904)) (node (node (lf 1433735) (lf 132507192090799) (lf 1433735) (lf 1433735)) (node (lf 128104447402149) (lf 3359079) (lf 128104447402149) (lf 128104447402149)) (node (lf 864796144299262110) (lf 126458065109076) (lf 864796144299262110) (lf 864796144299262110)) (lf 66526426767385)) (node (node (lf 100615985504407) (lf 1024093) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819243183) (lf 14630821978) (lf 12819243183) (lf 12819243183)) (lf 47833655337027) (lf 121510733455517)) (node (node (lf 4093878293) (lf 3195157) (lf 4093878293) (lf 4093878293)) (node (lf 104465954168982) (lf 12885426193) (lf 104465954168982) (lf 104465954168982)) (lf 12175328513094859710530) (lf 6778806339))) (node (node (node (lf 1220741) (lf 8855486620552901755048) (lf 1220741) (lf 1220741)) (node (lf 99517413531813) (lf 3342661) (lf 99517413531813) (lf 99517413531813)) (node (lf 68723570860085) (lf 123157516910646) (lf 68723570860085) (lf 68723570860085)) (lf 48933972254741)) (node (node (lf 1543675923) (lf 132507192074417) (lf 1543675923) (lf 1543675923)) (node (lf 8560118009301034123400) (lf 3285391) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 106115691323553) (lf 125358956118106) (lf 106115691323553) (lf 106115691323553)) (lf 136904298930377)) (node (node (lf 48929945329673) (lf 8523817025) (lf 48929945329673) (lf 48929945329673)) (node (lf 106114751783081) (lf 1089662) (lf 106114751783081) (lf 106114751783081)) (lf 127007486189767) (lf 69825498701911)) (node (node (lf 2214846491) (lf 3440925) (lf 2214846491) (lf 2214846491)) (node (lf 35737953542169) (lf 15704342545) (lf 35737953542169) (lf 35737953542169)) (lf 630859) (lf 15638241477))) (node (node (node (lf 110512261243017) (lf 15772237994) (lf 110512261243017) (lf 110512261243017)) (node (lf 56628540203047) (lf 3342673) (lf 56628540203047) (lf 56628540203047)) (node (lf 106115557138589) (lf 128655343566906) (lf 106115557138589) (lf 106115557138589)) (lf 12617969311018801217558)) (node (node (lf 46731190509587) (lf 2072825) (lf 46731190509587) (lf 46731190509587)) (node (lf 129205167055019) (lf 3441023) (lf 129205167055019) (lf 129205167055019)) (node (lf 6644359235) (lf 131956697071716) (lf 6644359235) (lf 6644359235)) (lf 104576584825607806998102042)) (node (node (lf 6789122479188201341064) (lf 3187075) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3959840803) (lf 13422878792) (lf 3959840803) (lf 3959840803)) (lf 48933166948361) (lf 123710025162959)) (node (node (lf 14966579355) (lf 3309863) (lf 14966579355) (lf 14966579355)) (node (lf 101717107875993) (lf 116558433779736) (lf 101717107875993) (lf 101717107875993)) (lf 5436465223) (lf 130857454854342))) (node (node (node (lf 1679493) (lf 13429788193593710182444) (lf 1679493) (lf 1679493)) (node (lf 8486285992611741450374) (lf 3490139) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 34638576148527) (lf 12885934144) (lf 34638576148527) (lf 34638576148527)) (lf 48934106603545)) (node (node (lf 7822230220957683957892) (lf 16712016057) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12684992683) (lf 11275378728) (lf 12684992683) (lf 12684992683)) (node (lf 97926681079912863791333380) (lf 138555109113976) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 51133398294557)) (node (node (lf 102814874558611) (lf 3211529) (lf 102814874558611) (lf 102814874558611)) (node (lf 1499191) (lf 16107233392) (lf 1499191) (lf 1499191)) (lf 114912455598217) (lf 123710025212065)) (node (node (lf 123705863938201) (lf 3424565) (lf 123705863938201) (lf 123705863938201)) (node (lf 9150449853405299277976) (lf 116559507521576) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 16040845519) (lf 66528037642341)))) (node (node (node (node (lf 1335431) (lf 136905372803301) (lf 1335431) (lf 1335431)) (node (lf 29139809902627) (lf 3277117) (lf 29139809902627) (lf 29139809902627)) (node (lf 104466222637226) (lf 126455917625396) (lf 104466222637226) (lf 104466222637226)) (lf 5704933443)) (node (node (lf 1695919) (lf 131407411994799) (lf 1695919) (lf 1695919)) (node (lf 128105521160359) (lf 3506535) (lf 128105521160359) (lf 128105521160359)) (node (lf 35738356260913) (lf 138552693194836) (lf 35738356260913) (lf 35738356260913)) (lf 119311441764505)) (node (node (lf 118208171532435) (lf 16980345020) (lf 118208171532435) (lf 118208171532435)) (node (lf 16040452267) (lf 15301910628) (lf 16040452267) (lf 16040452267)) (lf 56630687899719) (lf 139103322218709)) (node (node (lf 10805813403) (lf 3211543) (lf 10805813403) (lf 10805813403)) (node (lf 1515577) (lf 14227767313) (lf 1515577) (lf 1515577)) (lf 120410282221763) (lf 6913024035))) (node (node (node (lf 188423) (lf 7449960547) (lf 188423) (lf 188423)) (node (lf 8412490009117514285188) (lf 3375433) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 68723570810925) (lf 131953610063926) (lf 68723570810925) (lf 68723570810925)) (lf 12544182333624451366932)) (node (node (lf 1812127763) (lf 132507124957360) (lf 1812127763) (lf 1812127763)) (node (lf 58827026554915) (lf 3424627) (lf 58827026554915) (lf 58827026554915)) (node (lf 106115288670369) (lf 136354072559706) (lf 106115288670369) (lf 106115288670369)) (lf 8265118743802991411352)) (node (node (lf 84628054252196339615170568) (lf 8389599345) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 132503030833321) (lf 10201653272) (lf 132503030833321) (lf 132503030833321)) (lf 127008023044291) (lf 69825364451415)) (node (node (lf 4228112411) (lf 3359011) (lf 4228112411) (lf 4228112411)) (node (lf 66524279119897) (lf 16643981329) (lf 66524279119897) (lf 66524279119897)) (lf 6241755205) (lf 1892455))) (node (node (node (lf 237585) (lf 8389484645) (lf 237585) (lf 237585)) (node (lf 88859811120685952352403462) (lf 3473749) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 139100905971885) (lf 12483280954) (lf 139100905971885) (lf 139100905971885)) (lf 122610110881943)) (node (node (lf 46732801155093) (lf 2072805) (lf 46732801155093) (lf 46732801155093)) (node (lf 1053944579064430763) (lf 3211649) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 13624713411) (lf 128658296356966) (lf 13624713411) (lf 13624713411)) (lf 122610245001371)) (node (node (lf 7969822190145161576584) (lf 3252619) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 31339638579221) (lf 14362402902) (lf 31339638579221) (lf 31339638579221)) (lf 99135754491495030974873608) (lf 1008928926708908190)) (node (node (lf 8191210140627843104918) (lf 3506473) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115288703129) (lf 125354526933016) (lf 106115288703129) (lf 106115288703129)) (lf 7449731143) (lf 1071984270166769830))) (node (node (node (lf 918828892453732484) (lf 69826572574823) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 31338833174565) (lf 3277151) (lf 31338833174565) (lf 31338833174565)) (node (lf 69823216705567) (lf 123158724870216) (lf 69823216705567) (lf 69823216705567)) (lf 66526426882121)) (node (node (lf 47830433718291) (lf 8523849851) (lf 47830433718291) (lf 47830433718291)) (node (lf 846773498580123812) (lf 12214902838) (lf 846773498580123812) (lf 846773498580123812)) (lf 117111747289283) (lf 68725987057749)) (node (node (lf 120407194820755) (lf 3195149) (lf 120407194820755) (lf 120407194820755)) (node (lf 30239992635415) (lf 16912539772) (lf 30239992635415) (lf 30239992635415)) (lf 128107132035209) (lf 123709890961617)) (node (node (lf 8264866511433774596240) (lf 3359031) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 33539064487963) (lf 125355600674856) (lf 33539064487963) (lf 33539064487963)) (lf 101553901350691461298487312) (lf 66527500738601)))) (node (node (node (node (lf 1597603) (lf 136904835899561) (lf 1597603) (lf 1597603)) (node (lf 55528357437477) (lf 3408193) (lf 55528357437477) (lf 55528357437477)) (node (lf 104466155389082) (lf 138550545711156) (lf 104466155389082) (lf 104466155389082)) (lf 5839151123)) (node (node (lf 270353) (lf 1080995317645164718) (lf 270353) (lf 270353)) (node (lf 128105521160357) (lf 3441003) (lf 128105521160357) (lf 128105521160357)) (node (lf 4362575905) (lf 125358687682646) (lf 4362575905) (lf 4362575905)) (lf 136903762043081)) (node (node (lf 7895918115861830975622) (lf 8523604031) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8781505959783715651750) (lf 15704563818) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 56630687948871) (lf 8265136760400524181660)) (node (node (lf 10805813397) (lf 3408153) (lf 10805813397) (lf 10805813397)) (node (lf 66524279136309) (lf 14630469649) (lf 66524279136309) (lf 66524279136309)) (lf 129206509461699) (lf 57731139264549))) (node (node (node (lf 1237127) (lf 7181459499) (lf 1237127) (lf 1237127)) (node (lf 1368103) (lf 3490121) (lf 1368103) (lf 1368103)) (node (lf 106115557187757) (lf 105565599039546) (lf 106115557187757) (lf 106115557187757)) (lf 14564368581)) (node (node (lf 82814444134824463330082835) (lf 132506722107568) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 10994736874783114616866) (lf 3252619) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 869299194305052832) (lf 126458870415456) (lf 869299194305052832) (lf 869299194305052832)) (lf 52233044189211)) (node (node (lf 101715094462613) (lf 8389533761) (lf 101715094462613) (lf 101715094462613)) (node (lf 8855234388183685070992) (lf 12080701492) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 8486466157489772093574) (lf 69825364418639)) (node (node (lf 6375858207) (lf 3522851) (lf 6375858207) (lf 6375858207)) (node (lf 94300641436780481776779288) (lf 1032209) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 13758980293) (lf 13208364209916567371814))) (node (node (node (lf 368645) (lf 8389484589) (lf 368645) (lf 368645)) (node (lf 100617059377319) (lf 3408215) (lf 100617059377319) (lf 100617059377319)) (node (lf 9298023808193998979228) (lf 119859653066816) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 122060287959190)) (node (node (lf 99516071190675) (lf 1876149) (lf 99516071190675) (lf 99516071190675)) (node (lf 3020251173) (lf 1106053) (lf 3020251173) (lf 3020251173)) (node (lf 46734143692867) (lf 15436071014) (lf 46734143692867) (lf 46734143692867)) (lf 120960977551514)) (node (node (lf 32437539397651) (lf 3326211) (lf 32437539397651) (lf 32437539397651)) (node (lf 11363464596172608782372) (lf 15033491552) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 114912455614661) (lf 6510338141)) (node (node (lf 53330676293657) (lf 3244331) (lf 53330676293657) (lf 53330676293657)) (node (lf 136901614280857) (lf 136349643374616) (lf 136901614280857) (lf 136901614280857)) (lf 14027448519) (lf 66527500755045))) (node (node (node (lf 385055) (lf 61030076833871) (lf 385055) (lf 385055)) (node (lf 57727112224777) (lf 3490145) (lf 57727112224777) (lf 57727112224777)) (node (lf 96114251527134608588390430) (lf 131954818023496) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 66526963769429)) (node (node (lf 47832446984211) (lf 8523833451) (lf 47832446984211) (lf 47832446984211)) (node (lf 4228259887) (lf 12885991488) (lf 4228259887) (lf 4228259887)) (lf 125908377215173) (lf 105181121531399715726917660)) (node (node (lf 981871590655615122) (lf 3326221) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11437233557518980268054) (lf 10201735192) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 8560262138234951729288) (lf 1013431976714764496)) (node (node (lf 2885984291) (lf 3506487) (lf 2885984291) (lf 2885984291)) (node (lf 32439015923739) (lf 136350717116456) (lf 32439015923739) (lf 32439015923739)) (lf 132506252353743) (lf 66527500509225))))) (node (node (node (node (node (lf 548869) (lf 128108608659625) (lf 548869) (lf 548869)) (node (lf 6644129827) (lf 3391803) (lf 6644129827) (lf 6644129827)) (node (lf 94905178115550791936065562) (lf 105565196386356) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 8265082710607389065360)) (node (node (lf 1433745) (lf 69826438291503) (lf 1433745) (lf 1433745)) (node (lf 89464347826477860678582280) (lf 3457381) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 106115691372703) (lf 119860995244116) (lf 106115691372703) (lf 106115691372703)) (lf 66526963769417)) (node (node (lf 87421443301523) (lf 8255135803) (lf 87421443301523) (lf 87421443301523)) (node (lf 7449468967) (lf 14362001413) (lf 7449468967) (lf 7449468967)) (lf 8412670172895966150788) (lf 123709890977949)) (node (node (lf 1946378261) (lf 3326223) (lf 1946378261) (lf 1946378261)) (node (lf 101717107859607) (lf 12214255633) (lf 101717107859607) (lf 101717107859607)) (lf 58829979639883) (lf 1013430876934635680))) (node (node (node (lf 303109) (lf 136904835670185) (lf 303109) (lf 303109)) (node (lf 95119098552483) (lf 3490115) (lf 95119098552483) (lf 95119098552483)) (node (lf 68723839311931) (lf 116560447045686) (lf 68723839311931) (lf 68723839311931)) (lf 48933972369477)) (node (node (lf 1450129) (lf 7584211025) (lf 1450129) (lf 1450129)) (node (lf 8560118009301034123428) (lf 3244397) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 106115691421857) (lf 138552827412566) (lf 106115691421857) (lf 106115691421857)) (lf 123709622493337)) (node (node (lf 31338296188951) (lf 8523849793) (lf 31338296188951) (lf 31338296188951)) (node (lf 97318524526761) (lf 16912449541) (lf 97318524526761) (lf 97318524526761)) (lf 118210990497987) (lf 53332690034775)) (node (node (lf 14832607389) (lf 3195163) (lf 14832607389) (lf 14832607389)) (node (lf 66524279136297) (lf 15302008932) (lf 66524279136297) (lf 66524279136297)) (lf 1053962173263995074) (lf 57731139018789))) (node (node (node (lf 79790579942186610048679940) (lf 15973834954) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 56628540153895) (lf 3178833) (lf 56628540153895) (lf 56628540153895)) (node (lf 139100906021037) (lf 123157785346106) (lf 139100906021037) (lf 139100906021037)) (lf 47834326425623)) (node (node (lf 1220629) (lf 811059) (lf 1220629) (lf 1220629)) (node (lf 129205167038635) (lf 3359103) (lf 129205167038635) (lf 129205167038635)) (node (lf 5570601027) (lf 15033417824) (lf 5570601027) (lf 5570601027)) (lf 104576584825608357357961242)) (node (node (lf 119309428007061) (lf 7584096321) (lf 119309428007061) (lf 119309428007061)) (node (lf 3959873587) (lf 12885426183) (lf 3959873587) (lf 3959873587)) (lf 48933166964745) (lf 123710025195735)) (node (node (lf 14966595743) (lf 3211559) (lf 14966595743) (lf 14966595743)) (node (lf 106115288719529) (lf 102264782405656) (lf 106115288719529) (lf 106115288719529)) (lf 990906280989769924) (lf 131407277777063))) (node (node (node (lf 1417361) (lf 8389435437) (lf 1417361) (lf 1417361)) (node (lf 127005875298467) (lf 3359067) (lf 127005875298467) (lf 127005875298467)) (node (lf 69823350956087) (lf 131954281152576) (lf 69823350956087) (lf 69823350956087)) (lf 53332287348821)) (node (node (lf 117110136316053) (lf 8120901689) (lf 117110136316053) (lf 117110136316053)) (node (lf 499757) (lf 10200743941) (lf 499757) (lf 499757)) (node (lf 55531042054213) (lf 136355548954736) (lf 55531042054213) (lf 55531042054213)) (lf 53332555816989)) (node (node (lf 10404368998033204142098) (lf 3547567) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103915996881045) (lf 15704342535) (lf 103915996881045) (lf 103915996881045)) (lf 114912455614601) (lf 106389051217826615441096736)) (node (node (lf 123705863954585) (lf 3244337) (lf 123705863954585) (lf 123705863954585)) (node (lf 7084382990303170461848) (lf 102265856147496) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 16040714443) (lf 66527500755017)))) (node (node (node (node (lf 1335429) (lf 136904835915977) (lf 1335429) (lf 1335429)) (node (lf 11476983971) (lf 3522875) (lf 11476983971) (lf 11476983971)) (node (lf 103916399583387) (lf 119858847760436) (lf 103916399583387) (lf 103916399583387)) (lf 8855446076609772716176)) (node (node (lf 1695879) (lf 132507192058063) (lf 1695879) (lf 1695879)) (node (lf 101716705222823) (lf 3408231) (lf 101716705222823) (lf 101716705222823)) (node (lf 864796144030826654) (lf 128657088397396) (lf 864796144030826654) (lf 864796144030826654)) (lf 123709622509781)) (node (node (lf 118208171548823) (lf 1024061) (lf 118208171548823) (lf 118208171548823)) (node (lf 16040468655) (lf 15033171973) (lf 16040468655) (lf 16040468655)) (lf 56629748359235) (lf 139103053766861)) (node (node (lf 6241361941) (lf 3227925) (lf 6241361941) (lf 6241361941)) (node (lf 101167352037526) (lf 12886089792) (lf 101167352037526) (lf 101167352037526)) (lf 113813212455107) (lf 6778806307))) (node (node (node (lf 1351813) (lf 9150634525732254580904) (lf 1351813) (lf 1351813)) (node (lf 125905692598437) (lf 3211591) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738221977645) (lf 125356540198966) (lf 35738221977645) (lf 35738221977645)) (lf 51132995510293)) (node (node (lf 1812111379) (lf 132507191877809) (lf 1812111379) (lf 1812111379)) (node (lf 8560118009301034107016) (lf 3482023) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 106115557171377) (lf 126458467762266) (lf 106115557171377) (lf 106115557171377)) (lf 123709622395033)) (node (node (lf 84626873552489231146975240) (lf 8523751521) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 132503030849705) (lf 1187847) (lf 132503030849705) (lf 132503030849705)) (lf 127008023060679) (lf 69825498701903)) (node (node (lf 2214846487) (lf 3522847) (lf 2214846487) (lf 2214846487)) (node (lf 66524816023605) (lf 15704662122) (lf 66524816023605) (lf 66524816023605)) (lf 5436448837) (lf 15638241445))) (node (node (node (lf 6198790635083801870468) (lf 130857655943338) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 88858040197222780681601030) (lf 3375445) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 139101174472885) (lf 131953878499386) (lf 139101174472885) (lf 139101174472885)) (lf 12617996333166656798742)) (node (node (lf 46732801122323) (lf 2040037) (lf 46732801122323) (lf 46732801122323)) (node (lf 129205167022243) (lf 3473791) (lf 129205167022243) (lf 129205167022243)) (node (lf 6644392003) (lf 136354743648356) (lf 6644392003) (lf 6644392003)) (lf 122610379350219)) (node (node (lf 7969714099905612644488) (lf 3195139) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3959840787) (lf 14227767303) (lf 3959840787) (lf 3959840787)) (lf 57729259970569) (lf 123710025162911)) (node (node (lf 12819095703) (lf 3375401) (lf 12819095703) (lf 12819095703)) (node (lf 136901614297257) (lf 117657945423896) (lf 136901614297257) (lf 136901614297257)) (lf 5302214727) (lf 130857454854310))) (node (node (node (lf 1417373) (lf 1957999) (lf 1417373) (lf 1417373)) (node (lf 8486322024707362447494) (lf 3539291) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 34638576148511) (lf 116561655005256) (lf 34638576148511) (lf 34638576148511)) (lf 53332287348809)) (node (node (lf 7822230220957885309060) (lf 16711884985) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11879686309) (lf 12080021509) (lf 11879686309) (lf 11879686309)) (node (lf 112713432342723) (lf 16644030584) (lf 112713432342723) (lf 112713432342723)) (lf 68725718605901)) (node (node (lf 120407060603027) (lf 3227913) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638441930775) (lf 16643981319) (lf 34638441930775) (lf 34638441930775)) (lf 128107668906181) (lf 123710025179345)) (node (node (lf 123708011454621) (lf 3473717) (lf 123708011454621) (lf 123708011454621)) (node (lf 1531963) (lf 117659019165736) (lf 1531963) (lf 1531963)) (lf 8781650092566125297862) (lf 62129454227529)))) (node (node (node (node (lf 1597575) (lf 132506789388489) (lf 1597575) (lf 1597575)) (node (lf 55528088969251) (lf 3162431) (lf 55528088969251) (lf 55528088969251)) (node (lf 104466222637210) (lf 128654940913716) (lf 104466222637210) (lf 104466222637210)) (lf 5704933395)) (node (node (lf 927837191354318982) (lf 1080995317913796814) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 128104447402121) (lf 3539303) (lf 128104447402121) (lf 128104447402121)) (node (lf 35738356162593) (lf 14228111444) (lf 35738356162593) (lf 35738356162593)) (lf 123709622509769)) (node (node (lf 118209782145171) (lf 8523833455) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819226791) (lf 15435874309) (lf 12819226791) (lf 12819226791)) (lf 47834057990211) (lf 123709890928797)) (node (node (lf 10537361557) (lf 3227927) (lf 10537361557) (lf 10537361557)) (node (lf 35737953558581) (lf 14228267092) (lf 35737953558581) (lf 35737953558581)) (lf 129206375243971) (lf 7181459523))) (node (node (node (lf 319495) (lf 7449960523) (lf 319495) (lf 319495)) (node (lf 8412526037914533249156) (lf 3408201) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 68723570810909) (lf 136351656640566) (lf 68723570810909) (lf 68723570810909)) (lf 12544200348022960848916)) (node (node (lf 3422740499) (lf 1085498367650955440) (lf 3422740499) (lf 3422740499)) (node (lf 58827831894059) (lf 3473779) (lf 58827831894059) (lf 58827831894059)) (node (lf 7121298999747529801888) (lf 138553095848026) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 9150562459341049888920)) (node (node (lf 84628054252200188107210760) (lf 8389599329) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 132504104607917) (lf 11274616839) (lf 132504104607917) (lf 132504104607917)) (lf 127008023109831) (lf 52232909938719)) (node (node (lf 6375596059) (lf 3391779) (lf 6375596059) (lf 6375596059)) (node (lf 66524816023593) (lf 16644186232) (lf 66524816023593) (lf 66524816023593)) (lf 630853) (lf 57731273482311))) (node (node (node (lf 368657) (lf 7181475917) (lf 368657) (lf 368657)) (node (lf 96218610196643) (lf 3490133) (lf 96218610196643) (lf 96218610196643)) (node (lf 139100905971869) (lf 109964048269376) (lf 139100905971869) (lf 139100905971869)) (lf 119311441649815)) (node (node (lf 46732801187861) (lf 2072789) (lf 46732801187861) (lf 46732801187861)) (node (lf 1053944579064422562) (lf 57349) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 13624729795) (lf 131956831289446) (lf 13624729795) (lf 13624729795)) (lf 122060556427466)) (node (node (lf 7969822190145161560200) (lf 3260675) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 33538661834789) (lf 14630469639) (lf 33538661834789) (lf 33538661834789)) (lf 99135754527523827993837576) (lf 1008928926440472734)) (node (node (lf 1318945) (lf 3522857) (lf 1318945) (lf 1318945)) (node (lf 136902151184565) (lf 126454038577176) (lf 136902151184565) (lf 136902151184565)) (lf 7449862223) (lf 130857387475110))) (node (node (node (lf 253969) (lf 69826572574799) (lf 253969) (lf 253969)) (node (lf 57727649128487) (lf 3318163) (lf 57727649128487) (lf 57727649128487)) (node (lf 69823216672815) (lf 125357748158536) (lf 69823216672815) (lf 69823216672815)) (lf 48934106505241)) (node (node (lf 30238650343447) (lf 8389615723) (lf 30238650343447) (lf 30238650343447)) (node (lf 1433647) (lf 12482723845) (lf 1433647) (lf 1433647)) (lf 125907840311491) (lf 53332555767837)) (node (node (lf 120409073901723) (lf 3244301) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638307581975) (lf 1032199) (lf 34638307581975) (lf 34638307581975)) (lf 8560262142083443769540) (lf 123709890961569)) (node (node (lf 8265006124671624773776) (lf 3408183) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 33539064422427) (lf 126455112319016) (lf 33539064422427) (lf 33539064422427)) (lf 123709085573325) (lf 57731139051561)))) (node (node (node (node (lf 873787397950718084) (lf 128108474212521) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528894308389) (lf 3440961) (lf 55528894308389) (lf 55528894308389)) (node (lf 1548349) (lf 12080627764) (lf 1548349) (lf 1548349)) (lf 6107586627)) (node (node (lf 401425) (lf 1076488969238724782) (lf 401425) (lf 401425)) (node (lf 101716705222793) (lf 3457387) (lf 101716705222793) (lf 101716705222793)) (node (lf 4362477601) (lf 126458199326806) (lf 4362477601) (lf 4362477601)) (lf 119311441666201)) (node (node (lf 7896026205551489900678) (lf 14093884496544365527102) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1450033) (lf 16107044869) (lf 1450033) (lf 1450033)) (lf 98530627489893313900199942) (lf 9298167940976811278492)) (node (node (lf 12684894365) (lf 3473689) (lf 12684894365) (lf 12684894365)) (node (lf 35737953558569) (lf 14630920282) (lf 35737953558569) (lf 35737953558569)) (lf 129207314800843) (lf 6778806341))) (node (node (node (lf 1368199) (lf 7181262891) (lf 1368199) (lf 1368199)) (node (lf 30239321546787) (lf 3195211) (lf 30239321546787) (lf 30239321546787)) (node (lf 106115557187741) (lf 109963645616186) (lf 106115557187741) (lf 106115557187741)) (lf 14832804037)) (node (node (lf 10134659219) (lf 1007715) (lf 10134659219) (lf 10134659219)) (node (lf 102816082665643) (lf 3449251) (lf 102816082665643) (lf 102816082665643)) (node (lf 869299194036617376) (lf 128657893703776) (lf 869299194036617376) (lf 869299194036617376)) (lf 51133398278171)) (node (node (lf 101715631349911) (lf 8389402689) (lf 101715631349911) (lf 101715631349911)) (node (lf 3691421747) (lf 12214255623) (lf 3691421747) (lf 3691421747)) (lf 8486466157489704943750) (lf 69825364418591)) (node (node (lf 86441664369572614550798358) (lf 3178789) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 106115288719541) (lf 1187966) (lf 106115288719541) (lf 106115288719541)) (lf 14832738507) (lf 13208337187768711561254))) (node (node (node (lf 630789) (lf 8389533797) (lf 630789) (lf 630789)) (node (lf 127005338443943) (lf 3424599) (lf 127005338443943) (lf 127005338443943)) (node (lf 1564735) (lf 123158187999296) (lf 1564735) (lf 1564735)) (lf 118761685827734)) (node (node (lf 117108257235091) (lf 1745077) (lf 117108257235091) (lf 117108257235091)) (node (lf 368683) (lf 139269) (lf 368683) (lf 368683)) (node (lf 55530236715075) (lf 131957099724906) (lf 55530236715075) (lf 55530236715075)) (lf 122060489179290)) (node (node (lf 50031738724379) (lf 3350935) (lf 50031738724379) (lf 50031738724379)) (node (lf 11363464596172608782356) (lf 15301640199) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 128106595147973) (lf 6510338137)) (node (node (lf 87046200935750735069642768) (lf 3260715) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 106115288604825) (lf 138548666662936) (lf 106115288604825) (lf 106115288604825)) (lf 14966989007) (lf 57731273498697))) (node (node (node (lf 647199) (lf 61030076833839) (lf 647199) (lf 647199)) (node (lf 89462576903014139050622984) (lf 3514795) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 106115691405495) (lf 136352864600136) (lf 106115691405495) (lf 106115691405495)) (lf 53332287332377)) (node (node (lf 47832447049751) (lf 8523833435) (lf 47832447049751) (lf 47832447049751)) (node (lf 7449485359) (lf 13422362629) (lf 7449485359) (lf 7449485359)) (lf 125908377247941) (lf 105181121531399715324264476)) (node (node (lf 981886983952629915) (lf 3162383) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 11437260579666835849238) (lf 11274616849) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 8560262142083443769480) (lf 8302034753247350751392)) (node (node (lf 3422855203) (lf 3522871) (lf 3422855203) (lf 3422855203)) (node (lf 67623924883483) (lf 138549740404776) (lf 67623924883483) (lf 67623924883483)) (lf 123709085556937) (lf 108807751488355205487820872))))) (node (node (node (node (node (lf 286739) (lf 136905372803303) (lf 286739) (lf 286739)) (node (lf 87650737709102135901454371) (lf 3440955) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 94905178124557991190806554) (lf 109963242962996) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 8855378520966094717072)) (node (node (lf 1695889) (lf 132507192090855) (lf 1695889) (lf 1695889)) (node (lf 89464347826477860678565896) (lf 3506533) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 105015911309487) (lf 123159530176596) (lf 105015911309487) (lf 105015911309487)) (lf 53332287234073)) (node (node (lf 100615582834835) (lf 2072701) (lf 100615582834835) (lf 100615582834835)) (node (lf 11879702699) (lf 14362386518) (lf 11879702699) (lf 11879702699)) (lf 8412670172896167501956) (lf 121510733455565)) (node (node (lf 4093878299) (lf 3522835) (lf 4093878299) (lf 4093878299)) (node (lf 105015642742935) (lf 12215001142) (lf 105015642742935) (lf 105015642742935)) (lf 58829979607107) (lf 6913040483))) (node (node (node (lf 565253) (lf 9150666052579048063176) (lf 565253) (lf 565253)) (node (lf 99517145063587) (lf 3178821) (lf 99517145063587) (lf 99517145063587)) (node (lf 33539064504365) (lf 117659958689846) (lf 33539064504365) (lf 33539064504365)) (lf 48933972369429)) (node (node (lf 1712273) (lf 7584210993) (lf 1712273) (lf 1712273)) (node (lf 8560081976655523119240) (lf 3309933) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 106115691389105) (lf 14362329174) (lf 106115691389105) (lf 106115691389105)) (lf 119311307448473)) (node (node (lf 48930482233367) (lf 8523817073) (lf 48930482233367) (lf 48930482233367)) (node (lf 106114751783085) (lf 16912523388) (lf 106114751783085) (lf 106114751783085)) (lf 127007083520195) (lf 69825498701915)) (node (node (lf 8117414157133615939732) (lf 3244315) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 66524279136281) (lf 15435874321) (lf 66524279136281) (lf 66524279136281)) (lf 1053962173398212802) (lf 6778560549))) (node (node (node (lf 79791760533807327459983364) (lf 15973834922) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 30239724199971) (lf 3211601) (lf 30239724199971) (lf 30239724199971)) (node (lf 139100906021021) (lf 125356808634426) (lf 139100906021021) (lf 139100906021021)) (lf 12617996333166656897094)) (node (node (lf 29138736029715) (lf 679987) (lf 29138736029715) (lf 29138736029715)) (node (lf 102816082649251) (lf 3383707) (lf 102816082649251) (lf 102816082649251)) (node (lf 6644342851) (lf 126459138850916) (lf 6644342851) (lf 6644342851)) (lf 104576584825608357357895706)) (node (node (lf 101715631349897) (lf 14167657960940944228416) (lf 101715631349897) (lf 101715631349897)) (node (lf 3691405347) (lf 12886007872) (lf 3691405347) (lf 3691405347)) (lf 57729259986953) (lf 123710025195727)) (node (node (lf 10671579287) (lf 3227943) (lf 10671579287) (lf 10671579287)) (node (lf 106115288719513) (lf 105563317338136) (lf 106115288719513) (lf 106115288719513)) (lf 1695823) (lf 128108608413863))) (node (node (node (lf 1679505) (lf 13429734147099646853164) (lf 1679505) (lf 1679505)) (node (lf 127005875364007) (lf 3391835) (lf 127005875364007) (lf 127005875364007)) (node (lf 69823350956079) (lf 136352327729216) (lf 69823350956079) (lf 69823350956079)) (lf 48934106603593)) (node (node (lf 6641530511650192507012) (lf 66527433523256) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879686315) (lf 10201636888) (lf 11879686315) (lf 11879686315)) (node (lf 55531042086981) (lf 138554572243056) (lf 55531042086981) (lf 55531042086981)) (lf 51133398294605)) (node (node (lf 102815008792731) (lf 3383707) (lf 102815008792731) (lf 102815008792731)) (node (lf 12148056213) (lf 15704580202) (lf 12148056213) (lf 12148056213)) (lf 128107668906183) (lf 123710025212121)) (node (node (lf 123708011454623) (lf 3375413) (lf 123708011454623) (lf 123708011454623)) (node (lf 9150449853405433594008) (lf 105564391079976) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 14966972615) (lf 66527500754985)))) (node (node (node (node (lf 1597573) (lf 136904835915945) (lf 1597573) (lf 1597573)) (node (lf 93469629776035) (lf 3178813) (lf 93469629776035) (lf 93469629776035)) (node (lf 105015911211163) (lf 123157382692916) (lf 105015911211163) (lf 105015911211163)) (lf 5839167571)) (node (node (lf 1433759) (lf 132507192058031) (lf 1433759) (lf 1433759)) (node (lf 97318121824393) (lf 3424615) (lf 97318121824393) (lf 97318121824393)) (node (lf 860289795624386718) (lf 131955623329876) (lf 860289795624386718) (lf 860289795624386718)) (lf 119311441764553)) (node (node (lf 118209782161559) (lf 8389369917) (lf 118209782161559) (lf 118209782161559)) (node (lf 11745452199) (lf 15033475168) (lf 11745452199) (lf 11745452199)) (lf 47834058006599) (lf 139103053766813)) (node (node (lf 6241624093) (lf 3277077) (lf 6241624093) (lf 6241624093)) (node (lf 855785096552431766) (lf 13422362641) (lf 855785096552431766) (lf 855785096552431766)) (lf 120410416455883) (lf 7181492323))) (node (node (node (lf 1613957) (lf 9150666052578913616040) (lf 1613957) (lf 1613957)) (node (lf 125906229469349) (lf 3227975) (lf 125906229469349) (lf 125906229469349)) (node (lf 35738221977629) (lf 126456051843126) (lf 35738221977629) (lf 35738221977629)) (lf 12544200349672429731908)) (node (node (lf 3422724115) (lf 132506789224625) (lf 3422724115) (lf 3422724115)) (node (lf 1400875) (lf 3359091) (lf 1400875) (lf 1400875)) (node (lf 106115557171361) (lf 128657491050586) (lf 106115557171361) (lf 106115557171361)) (lf 136904298930329)) (node (node (lf 84628054144109948558278664) (lf 8523751489) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 132504104607919) (lf 1187975) (lf 132504104607919) (lf 132504104607919)) (lf 118211393151171) (lf 69825498701855)) (node (node (lf 6375612447) (lf 3178785) (lf 6375612447) (lf 6375612447)) (node (lf 31339638497305) (lf 16107044881) (lf 31339638497305) (lf 31339638497305)) (lf 6241787981) (lf 128108474179749))) (node (node (node (lf 7379382255801213173892) (lf 7584178277) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 88859811084653856798556166) (lf 3391829) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 139101174472877) (lf 136351925076026) (lf 139101174472877) (lf 139101174472877)) (lf 12617996332616565440534)) (node (node (lf 29139004497941) (lf 2040021) (lf 29139004497941) (lf 29139004497941)) (node (lf 837765199746654370) (lf 3539327) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 97322144410151951708749891) (lf 138553766936676) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 122610379350171)) (node (node (lf 7969822190145161576596) (lf 3219847) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1482805) (lf 14228185172) (lf 1482805) (lf 1482805)) (lf 99135754527527676485877828) (lf 122610245099727)) (node (node (lf 14966579351) (lf 3408169) (lf 14966579351) (lf 14966579351)) (node (lf 136901614297241) (lf 119856968712216) (lf 136901614297241) (lf 136901614297241)) (lf 6375989323) (lf 1071984270166769830))) (node (node (node (lf 1679517) (lf 62129856929895) (lf 1679517) (lf 1679517)) (node (lf 8486322024707295297670) (lf 3195229) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 69823216705591) (lf 117661166649416) (lf 69823216705591) (lf 69823216705591)) (lf 66526963769431)) (node (node (lf 1237015) (lf 136904835801273) (lf 1237015) (lf 1237015)) (node (lf 12685025453) (lf 12080685108) (lf 12685025453) (lf 12685025453)) (node (lf 117111478853827) (lf 16912466044) (lf 117111478853827) (lf 117111478853827)) (lf 68725718605853)) (node (node (lf 120409073885339) (lf 3326217) (lf 120409073885339) (lf 120409073885339)) (node (lf 31339772698647) (lf 16644104312) (lf 31339772698647) (lf 31339772698647)) (lf 128106595131529) (lf 123710025179297)) (node (node (lf 123708011454617) (lf 3506485) (lf 123708011454617) (lf 123708011454617)) (node (lf 34638710399019) (lf 119858042454056) (lf 34638710399019) (lf 34638710399019)) (lf 1712209) (lf 62129454227497)))) (node (node (node (node (lf 1335443) (lf 132506789388457) (lf 1335443) (lf 1335443)) (node (lf 55528894275619) (lf 3277119) (lf 55528894275619) (lf 55528894275619)) (node (lf 855787295844155546) (lf 131953475846196) (lf 855787295844155546) (lf 855787295844155546)) (lf 6107619411)) (node (node (lf 1187857) (lf 1080995317913796782) (lf 1187857) (lf 1187857)) (node (lf 101716705222821) (lf 3228009) (lf 101716705222821) (lf 101716705222821)) (node (lf 4362592289) (lf 119861129461846) (lf 4362592289) (lf 4362592289)) (lf 136904298930391)) (node (node (lf 118209782210711) (lf 8523735135) (lf 118209782210711) (lf 118209782210711)) (node (lf 16040452263) (lf 15436128358) (lf 16040452263) (lf 16040452263)) (lf 56630151012419) (lf 139103322218701)) (node (node (lf 12684861595) (lf 3277079) (lf 12684861595) (lf 12684861595)) (node (lf 31339772813353) (lf 14362001425) (lf 31339772813353) (lf 31339772813353)) (lf 129207314784459) (lf 7181459491))) (node (node (node (lf 581639) (lf 7449960491) (lf 581639) (lf 581639)) (node (lf 8412526040113556504708) (lf 3424585) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 95509714830349899919622172) (lf 138550679928886) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 12544200349672429617172)) (node (node (lf 3422773267) (lf 132507124760752) (lf 3422773267) (lf 3422773267)) (node (lf 58827831861283) (lf 3506547) (lf 58827831861283) (lf 58827831861283)) (node (lf 869299194305118384) (lf 14630764634) (lf 869299194305118384) (lf 869299194305118384)) (lf 9150593986187708924056)) (node (node (lf 84628054252200188107194376) (lf 8389599297) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 132504104607913) (lf 11275395112) (lf 132504104607913) (lf 132504104607913)) (lf 7896134315035445444742) (lf 69825364451407)) (node (node (lf 4228112407) (lf 3424547) (lf 4228112407) (lf 4228112407)) (node (lf 66524816023577) (lf 16912449553) (lf 66524816023577) (lf 66524816023577)) (lf 761933) (lf 61029942616103))) (node (node (node (lf 630801) (lf 7181475885) (lf 630801) (lf 630801)) (node (lf 100616656707747) (lf 3539285) (lf 100616656707747) (lf 100616656707747)) (node (lf 7084401006900703232156) (lf 116561118134336) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 122609976533143)) (node (node (lf 83417800140907063963435012) (lf 2072757) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1417261) (lf 1105925) (lf 1417261) (lf 1417261)) (node (lf 111063963566275) (lf 136354877866086) (lf 111063963566275) (lf 111063963566275)) (lf 999920078253801626)) (node (node (lf 1269787) (lf 3285391) (lf 1269787) (lf 1269787)) (node (lf 31339638464533) (lf 14630838362) (lf 31339638464533) (lf 31339638464533)) (lf 99135754527527676485877768) (lf 1004422578034032798)) (node (node (lf 35736342749209) (lf 3162411) (lf 35736342749209) (lf 35736342749209)) (node (lf 101716973658265) (lf 128653061865496) (lf 101716973658265) (lf 101716973658265)) (lf 100949364644900102929465414) (lf 1908841))) (node (node (node (lf 385041) (lf 69826572574767) (lf 385041) (lf 385041)) (node (lf 31338833174537) (lf 3342687) (lf 31338833174537) (lf 31338833174537)) (node (lf 69823216672799) (lf 126457259802696) (lf 69823216672799) (lf 69823216672799)) (lf 66526426882073)) (node (node (lf 47830836387863) (lf 8389615707) (lf 47830836387863) (lf 47830836387863)) (node (lf 3288719403) (lf 12483338298) (lf 3288719403) (lf 3288719403)) (lf 117111747322053) (lf 68725718556749)) (node (node (lf 120409073868947) (lf 3260685) (lf 120409073868947) (lf 120409073868947)) (node (lf 11437260579666835947558) (lf 1106046) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 7969930299079227113608) (lf 123709890896033)) (node (node (lf 1335331) (lf 3424567) (lf 1335331) (lf 1335331)) (node (lf 34638576115739) (lf 128654135607336) (lf 34638576115739) (lf 34638576115739)) (lf 123709085573321) (lf 66528037642313)))) (node (node (node (node (lf 1089541) (lf 136905372803273) (lf 1089541) (lf 1089541)) (node (lf 55528894341157) (lf 3522881) (lf 55528894341157) (lf 55528894341157)) (node (lf 35738222026805) (lf 102266795671606) (lf 35738222026805) (lf 35738222026805)) (lf 6107586579)) (node (node (lf 663569) (lf 1974385) (lf 663569) (lf 663569)) (node (lf 128105521225897) (lf 3506539) (lf 128105521225897) (lf 128105521225897)) (node (lf 96716463925156082222497824) (lf 128657222615126) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 136903762043033)) (node (node (lf 7896026205551422750854) (lf 8523849849) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 62126769446953) (lf 16107217008) (lf 62126769446953) (lf 62126769446953)) (lf 98531217785703672605851654) (lf 9298154428528259072156)) (node (node (lf 14832378013) (lf 3490073) (lf 14832378013) (lf 14832378013)) (node (lf 35737953558553) (lf 15033171985) (lf 35737953558553) (lf 35737953558553)) (lf 129207314768067) (lf 6778806309))) (node (node (node (lf 1630343) (lf 58830516477995) (lf 1630343) (lf 1630343)) (node (lf 56627600613411) (lf 3244363) (lf 56627600613411) (lf 56627600613411)) (node (lf 139101174472891) (lf 116560715481146) (lf 139101174472891) (lf 139101174472891)) (lf 990910679573102740)) (node (node (lf 10403094675) (lf 1007699) (lf 10403094675) (lf 10403094675)) (node (lf 129204361732267) (lf 3187075) (lf 129204361732267) (lf 129204361732267)) (node (lf 869298094524989600) (lf 131956428636256) (lf 869298094524989600) (lf 869298094524989600)) (lf 52232909905947)) (node (node (lf 119307817394327) (lf 8121098337) (lf 119307817394327) (lf 119307817394327)) (node (lf 3959857203) (lf 12214919222) (lf 3959857203) (lf 3959857203)) (lf 1646665) (lf 105784551419033653416149022)) (node (node (lf 10805829787) (lf 3227941) (lf 10805829787) (lf 10805829787)) (node (lf 101717107974313) (lf 92369177608216) (lf 101717107974313) (lf 101717107974313)) (lf 14027432133) (lf 13208364209916567142438))) (node (node (node (lf 630813) (lf 7584129101) (lf 630813) (lf 630813)) (node (lf 127005875314855) (lf 3473751) (lf 127005875314855) (lf 127005875314855)) (node (lf 35738356244535) (lf 125357211287616) (lf 35738356244535) (lf 35738356244535)) (lf 999917878962077846)) (node (node (lf 117110136283283) (lf 1135043460841767092) (lf 117110136283283) (lf 117110136283283)) (node (lf 4094042157) (lf 1187845) (lf 4094042157) (lf 4094042157)) (node (lf 55531042021443) (lf 136355146301546) (lf 55531042021443) (lf 55531042021443)) (lf 1810525)) (node (node (lf 50031738740763) (lf 3416479) (lf 50031738740763) (lf 50031738740763)) (node (lf 11363446580124630417428) (lf 15301927012) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 110514274869385) (lf 6510338129)) (node (node (lf 87046201075363972919820304) (lf 3309867) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 136902151184553) (lf 10201579544) (lf 136902151184553) (lf 136902151184553)) (lf 16040730831) (lf 57731273498665))) (node (node (node (lf 647215) (lf 69826438324303) (lf 647215) (lf 647215)) (node (lf 89464347826477860678582308) (lf 3375461) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 106115691405487) (lf 138551887888456) (lf 106115691405487) (lf 106115691405487)) (lf 66526426865737)) (node (node (lf 84022336846697872777953286) (lf 8523833403) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3154468903) (lf 13422862408) (lf 3154468903) (lf 3154468903)) (lf 7822338331541218279556) (lf 123709890978005)) (node (node (lf 981886983818403986) (lf 3211535) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 11437260579116744491030) (lf 11275477032) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 8560262142083443753096) (lf 1013431976714764448)) (node (node (lf 6644080675) (lf 3178809) (lf 6644080675) (lf 6644080675)) (node (lf 94905178124558541550665770) (lf 11275321384) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 132505178579145) (lf 132506789404901))))))
set_option maxRecDepth 524288 in
private def p2458864 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xd8a6cccd7f1b3a2bb251dc33f06bd1266578823b00b22b74001800115aa0be451d8d9b04a61264040897f129e26946c8c163120a059251dc23b15e2366417c8d7f15da016456e800300022b546cd8253093202044bf894f134a058c19f8a3b1b22368e1ff8d7392ce280a24ccd7f15da171c6d08af90932367c57a833f1ae6364445e88bf12ce2964545849c9b3f367c1c84d738b8e368457c8499092a35fc576833f1b222b1c6b94d9b80b200044e2894f134a058c0b289051b35368656f8ad707920e3c24284830129367e56f8ad70912121c04a43fd84ea08ec0938125036203bc02c80250042000456a83fd15e2040c4c9894f134a058c0b2890511ce2c846bf8aed1b3a27a44af89cf1b360a1a6cec33f004a008c1af4d9b847635fc576833f147636444b38d731b33117424a838f07922be251dc31d03aa28ea6b9c31d03aa280c1ff8a3b883a126457c83c9097d175657e85218a5a36221fecb050476049c09281b115ba009c010800515aa0dcc1228241162a36145908d7715fa0fec4af8a350a410fee012802313d20fd61af8d8086b3258c51d427584760bfc13a83fd048a0d643ef87e716222334590435995e206c46b983f507f6049c09280ef06b1127628d86470baa1ee21fec27503620bfc6b983fd07ea0fec1fc823b024e0494077805915ba000c0008ad5162a12745788253138a271c4e4894f12a6255c4d28981132e059404081030e62185c1ac87d70f9a1f4443685091652191c48e8d9794ba2af45654359804a008c0108287139e257c4f48358893b2c5411d8127024a03e4582849d1af22c846c6cd7715fa1fd46c3c8cd1621360e3a687829af31f5c3fd8a2f95fa274e29687d0893b2c1458a8add004e0094010800515aa0a1c4e989631476127457e85219af2155404085211302277655d8a2e893b35dc6c6427583620bfc6b983fd07ea0fec11d8127024a03bc02d805915ba000c0008ad504ea27740b28d8315e2361c5828617093a36444b38a59155e364c040897f129e276415d8d958f1e23226c9c6170e62146c3234d91804a008c4f3835986b22bb46bf8d8d91ce2c826bac3bd1ae9127630b8af105fe08ec56e80250046000c56a8b1504a6270c4e3894b12a626040408731093a2c846bf8aed06b2279c4f4896712be296451a8d8d101a191c6c7c5090fa1361e57882ff047603bc02d8add004a008c001800115aa19040818991132626544cb894b129e254c4ab89d91302272415d808104a61e3c43d849d164235fc576835913ce27a44b3895f151628d46c38d8d9af22bf26c3c69b0cba14243dc4d8383620bfc13a823b024e049407c82451b06361c5904d8b8c2218ca6c4c68f0cb9361e13a8d85824e04944734d83960a2c546b983f507f62b740138025004600840028ad51aee2bf46c280811302254c51785211b0615526c2c025004635e46c1ca3512be27a41ac8d8191a22bb26bcc027004235e26bec611160135d622684be93bb09d417f805b15ba000c56a89a3134a26a44a5894f12ae25fc4c989c513ba020415d8d751afa2bb26bfc3c3071935f6468849d164135ee46b8b24893b27844d7805b00b22b7424e81df127e0c8a6bac23b024e04940138025004600841ac89e713d2259c4af8a8b146a35d407c8245160a2c544738b211aee2bf46bcc5550b9615626bbc52d101a1f426bac00300022b5408182530a361e3c43d87b89ae7016c02c80030002058c15c89a91ae32aac4ee4d6f867e10ac1ad4d6d867a0e5c122835f0f7a279c6b5cac7151535a627287a89abb17a46ae4d67859a21326b2c259101e1f426b1c3191ac3223404a4d5f910e21326aec3190129356e3c488409a4f349c65e88fb1989356607e80fb1a11355e5e880d3181d35561bb87bb1a5f27e4548caad152134ae06286309a4f33146a88cc31a5634bc16582cd058a2e845ad8b0f11fa349c654859f0b3a165c00e809500e605dc3878d4e9aa7066420a4d3b92e234ea6a8c8f31989353e20a81d10db135360bb86d89a97120420a4d4992c22a126a3c21d17e1351607c83789a8709141bb4d4197a21ac46394d3f8c9218c469ecd3714b134ee43080609a5734bc16582c517422d6c5878d2b198a23cc47e8cc3195205d40b7809500e6211438685eb0da934d6331865919e134ae69782c51a562e8458786db198a23cc6618d350e1e01ca69cc95f13d20d7269bc96714993466004821f1a3134d638686da9a671c340394d2f998a34bc42584191a4f23cc66184471a4d34be6978197198a349c4254d318d3a1972697c413108e07245d08b5b06320254696c5e5109534ae6548d2991fa3312693cba1161e23cc47e8cc3195211142cb80729a4b25fc4b9c061129e25ca691c94b019a34864a480089a3f167c4254d1d81aa346e0048d1980c2252455f89709a2f00245228abf1291345656389f29a2710e420a4d118a5a1962687c4e518e5343649089271986232c6604d0b8b32135a684c2490496341e0048081129a2b044bf4d0592fe0202681c85d197d3406269884499ff043c32e4cfd84be1f4267dc3ad184133e667c8c990d0a31ba67cc66f0ce631ca67bccf518420eb46004cf587360e846024cf399e6333466b87d919c933ce6798cc70fc2332a679c7db0fd63352678ccf119e6320c3378c8699e719ec3348c9899e3324465186651981) (ReplayFast.packedGroup 6 0x258c52a8dfb9bee36926fcc28315d137de01380231bdd37d62fd88b69be72ca44958b211be3232c4928b249bdf183c3194ded87860e2a6f5c9ed050637a64b089d09bcf23244f38ac7155d37963a7859d0db9378e59488ff11e62bd45928de1887e10524f8cb2911e623f45928b090e061d1436c449793e2117407784971b9e2be46f08af107920e2a6f0c127024a06c402c8add004a008c0008371165211bc0b188d113462bb44a5835f135e27bc0ef896314aa37760138023119e232c5808b250de618da6e7cb291b9306c402c800115aa118c2328163020626945608992892f27c45828127024a06c402c8add00022b545908dc9162a125c6ee81031322252c4d78dce9bbb2c8422e81d502ae03bc56f8ad71bba2ba447387d70ff21fec58e8afd0a5a1f2c447888d012a2ca40e9874d12522c326eecb2115f211740ea8b2908de249c48f8af5163a2c9421f8337097537260928127164236d4574849715f22c8447387d70fc21f6c3f28b1d1622372457e49f193e22c8403f8127024a06c402c800115aa37640818993129e26940b18ddd02c9377e1e68dda9bbb009401188d115da0cfc1af89ef12c629546c58da49bb7097c1c64d8b804e008c6c54dd99b020094011833d06be0ddc6ebcd1513cd374e4af8a8c93e32c1403f8127024a06c4077800115aa27c40818991129626bc6e94dd5877a0e2a6e9c05915ba374a6dac7e711cd27c64f88ae900b22b740008db512ce27cc1bb834502c6268c4a589af1ba7370c6e7c1df1b9724a45944db595be2b5c0138025004600844e68a4d05061f5c3fc87e70ff62c7458a8afd0a5a36243e58b01111e22343198611012a2c243a8866093e3075402c8add000227c419e834515da2bd40b189a3129626bc6e18af903be0f4421c893f1b9e12fa6cdc7db11cd361e3ed8d8693e307541bb89f312ce279c6e18af9004a008c1af8aed07a22ca448f8927164a2c742268251866e12fa03fc0ef00fe094407c8af115d208ec4f880ef00fe094407c8af115d208ec1c683c5145f370c57c49f1964227261e6838c92af167c36e47b78dfe1b622f8c96513e1094603f8ae9047604940d880ef00b2000c0008ad50be21edc57881031326265c6bc894f12ae2bb44d289c902c605941268251067e241418182ff1b96366a3dbc5f10fae2c1403f8ae90476049c092812101de2b7c56b801f06e60dd45178b210f6e36d458681db15f20f7c47888cd0d362c440278afd0fda0aac6e7c33716391ede3eb823b02422b7c56b801f0f6e2c546bb804f15fa233458887ed163a373c58681db15f237461ef83370555373e56f8ad70d2e1f443e6865b0a6a223c3a680948f6f009401187b7119a23445888aed0fba0d7c57e89e70d36259c32d8ac50e4624745944a2f8fae2ba411d8dcb162a370c57c822f16221fc4517422f8fae009c012802300421f44284852d15fa1fdc58e8337045e2bb41af89e912be28d42a885ef1175373629686950cb9372e3eb87e10fb61f9458e8b1115fa370c57c8dc9866e3714586893511a62c926e3c44f00e5371630188ba9b8724ac59445f180fe2ba411d8127024a06c407780590006000456a85f115e2040c4c98997129e255c4d289c902c60594126890506060bfc6bc8aed067e239c6cdcb211b3a279c4b38a0307fe107c6cd8af89b7b2b0c4f4835e9af30efc1c645f1960a01fc574823b024e0494077837311ce2c846bc8825103620844078afd16222c7458a87870be236f45864dc18c6636fe4b18a548be3009c01280210be2156451a895f15021ea26dec697004e009401087a91502257c51a85551b77142432e4db98c6636de5428aad14a536d645f8027004a008c6d388d116022bb43198db386be36c652a8daf94fa27ba6d6cac3149d35e66d68b151aee2bf44688aed004e0094011802106be27a44af8a351af136b60138025004623344688b1115da1e1c1af87a91b5735244f64da991fe2ca26d3c68d0cb61d1459488fd1611363e2848660845f0f4411782a49b1b2b1c5624d8791b62c426bccd8f0aa90ff628887b884eb1e1c3d4407f8476049c09281b101de009c012802304ea0ff403f80f915e235e45908d7f15da36346c388bf11820d7c4f7896314aa18cc6d2c8cf1601368659488f31649367e57a88f91649361e2e3823b1afe2bb40ea805915ba0094011800115aa361c0b189a5071a0e444a783c908ba25fc57c8b290102076c1828b0d1b3e2b144b389e706c610c46c24d9f923a1c8c399892f124a2c2458e8b250e0636662fd87809b0f35fc5768d99067e279c4b38a031b362be420f8d8707fd366e1e4838c9b1b35fc5768da11b3e2be457a841f1b320cfc4f389671406361c1ff88f91b09361e22e83909af32bc43eb823b15be2b5c3fc87e70ff62c7458a8afd0fa21f34295888f012a2ca41c8848512562be24e3cabb138d01fe1fe8275047604940d880ef00b22b740008ad5160a12645908d7915e2040c6bf8993132a265c576894f12a6255c4d289811392058c0b2833f1b3a24144f38967140601fc040830307fe10ac6c2c8cb164901fe11d84991642000c56a807f04a61f7c6c34d798476126459082451b1a2c5224cc7e71af22c521fec2750476049c09281b101de0094011802107fa03e45788d85164235fc5768499050e273c4af89e9071a0f2457c849b8936)) (q (ReplayFast.packedGroup 6 0x1972001c07f036203bc00180f915e20bdc1f985c9164109d6013802504e917264a98ded15f2008c0108137133626744af896113d227446bc8ae915ae2bb46ce85c91346247c5944ad7877a2b7c56b8025004237541c68483090a08ec5948095050609f449487d70fce1fe418e8b0d162a2c742fd8d63117135e60108023026e266c4af89e9078a35e45768d9d14762bd26bccd7911ce097c6c38b149bdb008c01083b7026e266c4af8a4f1bee24dc7038b0087e703bc03f800301f22bc417b83f3072625fc57c8a3b15ea2b144b38aaf11a22bb41d7833f15d22334467838d16222c0412f860f162a1e1c4644dcf90e637263c387b89b4b144c6bdc7870f792b165268dfa94f31e1c43987d90f750fce5948021004604dc4688aed0b92266c4af89e9004a37c457c83c914762bd41f9835e947711f41c54a2f84be1f3217bc6770cd6369459040df9502273a001c07f036201640008ad501be0dac0818993129e26940b1800305ee28bc4a9c3b312a528be0118021026e266c4af89e91b3a254e5768b2907ef247c6bd43f18a5a1f2a17bc003000201640d88ad501be0dac0818993129e26940b1899512a6260458280ef15be2b5c56e80250042198c09486830d121a2c5808b0d15fa2ca46c4852d0cb6179c58a874d012a0bd4040888305ee11741fb83f11b920e2c1c88af9077a0f1411d8aed15d20d6c3f38dea85ef2b7c56b86630d062c0432d868b15fa36242f38689161a1d3404a872316520094011891d158a259c4f38a2f0906375451d8aec800701640d8800115aa037c1b581031326253c4d2816300fe03bc590800308ba0fc46f68aed05ee17241c9838a8b9300940118021026e0d8c50a899a85ef03bc06f8b2100062c143318df30792373c57c4003964201640d8800115aa037c1b581031326253c4d2816502c626544a98981147a2c1403f80ef004e008c00182f7072637cc34b8691161a2c0437086110c6e2934527896712be29945628a791652017456e800515aa1c9c36187650b9202042c58881123937ce56f8ad70cb619741c6838b03a2179c69bc315012925fe1d58d80882334dc56242f78046008409b899b12be27a46ce8d8080072c8402c81b100022b5406f836b0206264c4a789a502ca058c4ca895313022764582807f01de2b7c56b86630252000c1e4865b0cba0e341c585e7062a121404a40039642016c56e800315aa2be44688aed1b3a0cfc20f89e713d2259c4af8a03158a286c1ff849f05ee020415d8b29045f1cdc43f891c81bf2c1403f81b102ae03bc011802115e237cc57c822f06da0dd41b88df91642037c09b899b12be27a4594845d08de2bd4012802306be344c57640df88ba055c02c8add00022b5434186890d162c045868afd165211d42378af502c626944a7897f0102171c3318adf15ae00940118d890cb6142429685250e9a2c5404a888301be2bb41af89e712ce2a2c47187be81bf2b5c00f843908220b1c00e80df018537e601180211bf20fee09b899b12be0fea6fccaf91b7b009401188d115da37e46de89ce9347016c02c800102c6268c4a58a0f941e10da6fcc6631bf22bf43408da49bf300940108df911e223341ef865d16222ba429682830fbe2c526fcc02500421f5c4128df8942b2b0c4f4422f80fe03bc0118021142a0dbc1b98d77026e266c4af89e9149e08bc5944de38d2a196a117c3f5045e2c8224cc7e511cd08be11d8de315fa239c24c87e50fe22ba458a822f1621378e4948b0d0d2a378c5808b099b162c24705c7450cb50fd6012802307e935de59486631aee2c8434186890d162c045868afd1bc72b7c56b8d890cb6179c296874d162a02541228ae90656249c58e8da98c06364641188ba9aef198c11d88cf16021a0457e8da91aee23c458a83df1b21285603f8e0b142a378a706ca3515032b0c5404de38042008c09b899b12be293c013899912ce27cc1bb88c70c662c0419e8de29c1704a46ec8b210d062c045948dd91642382648f8e0791aa2c92701cd151399380653e899e942b0e641d38a1515d937fe296865e9bfb21e43e04de391ba2bb2093c8cb024d36a611d8d771b51372e55f89a29b532c544128d91848a2ba250ac8d11641049e0938b24892f1a5c32d42fb8dbe1b62093c9251651049656089a480ff06c40ab80ef024a049c03f849701f22bc46f98af905f61ed66f1847d1b522bd237ec0590002364217dc2fb161a2ca44948b211196248c592447b9b962c3217dc1d500b22b74000875903be26bc4d8894b129e25f44d18a1514de058c0b2861705f62ca4399847b16421bf459280251bfa23446b78aec8dfb009401188d715da0cfc700447b965211ec48f8b2488f72ca422e80250046235c3da42fb95f22bc4012802305f62c841e48ded09722bb420e8dfe85f72bc437e8b251c06247c57c8af1004a008423d82fb1baa2bb46b789e912be273c13e8ae91266381a701c6171c062be237ec6170eb22be4578805d00b22b74012802315aa241c7058aed067e38241af89e713de259c4b18a5914ca29546fb86fd16521ccc23886c30c8e17340404e0b889a0ef425c4e098c2e380e59487331c05381e1e28b1d1c0b0cdc25e4e03804a008c6ea87b595da0cfc1af89e712ce29645578ac50c8e232448e88e70a121ed443687d70f962c52700cdfd06bd37fe1b18dfd93de) (ReplayFast.packedGroup 6 0x183c69f4e6191722ec272fc0f90c91397652680f912ce29643244e559caa0d7272dc4e50c5d3966307862e9caf21b43dc4e5580b6279a729c60f0c61394613287d49c9f09943e84a1f8b461b724b2c965143d39362d186da9c9721e43dc4e49868a0de2723c5130f79391643c87ba9c870ef425f4e4189ba142c2aa4e3f8c32252a71ec45f06f138ee12287bc9c731bd471bc6130c2a346a4f9c9f3158e26622a1c64b0a8604ca4a6cac11299349669280809c6b03e41bd4e339346153a718c33d06f138be42085ab0b1138b6067835c9bdf034c6f74e2b875a0cfc20f835a9c5324ac5de4e2384be0e425d6c3ad11cd02165d688d3174a235c5c188cb176a198c05380a5010e02147118bbd11ce0ec45bf8927176222ec45b880b113925c64b880609c4f12f4712c39311cd388e05380a50fae1fac70a4e218e461e0270fc0a7014a22ea1bac92711ce0dd45d84e1d8e46247270dc60f1c13034c3184d2190220ee45bf4bad97722eb470c8bb5119a38224a5c94b1a4138667098bb89c2f144c3234e1591762ec2709c91f177938461d888e69c1f034c1ae4e0990a62e92703c2b1056e1b14361815d02c2161c2c18d1a9bf7134c2dd85049bf31e1c3c48cd7110e337a6f9c35f06c20e4c20e84be9be3180445d4ded878a377e12f82aa9b8f11446e34ddd911e098c3e64dd9878a0e226e1c1ed0e321dfa4bfc53512fd29be0f3877914dd36f62e184fe9b6b14cc6da87cb0cc2223c4468117012936d600d85330f961f4444782689b4f32e434b8c9a9b433684639869718dd368634d86ab1931367e2e185049b3b223c45c4d8b8146029c5cc8ba10d2e1e0a6c3cc810fea33426c2cbb1125a2ef26c0c3af008604da6bccd7718ee1fd45fa4d778fba1f7c5f44d638dba1b5433080c10e1e05e2699c65b0ac21982584c1c1039a12ea582c70f1a652bf62f285d911712bc61ee8ae983de054a56ec6ad0f052b5e29587ca95ab19cc4734ac58d261972542c74b0ef529be45c8a5d911e3582128c1ef04a1293e07286a5029d28e640588ba94230cdc25b4a038736239a4f8c8bb061a22c24f4c255055127563eb87d093a32ab451c49858e9614a432f497f911a1f2a4afc7fb11cd254e6d68636929f08ec1c647b58fae206440680028bab221c458455180b6273224dcabd14b9049e69e864680b72b1c52c40599ad629fa001c059162900060018b2112a6000202cc275162100060008003164203dc093849b1652016c02c8add004a008c0108929123e2c9446b8aed1c0e2c046fb8a4f14aa257c4b1899b13de04dc1b18d9d03be10dc4d88ac11421126e00080031642049c0128023004224dc59288d715da23545808df7149e29544af8963133627bc24d813687ef144c3dc405d8e06244a000cb2901de049c0018b21160a0fdc02e8af11b862be41d9805915ba008c010800115aa15444af899b026e06b4494897e8aa3009c012802313d2293c6ce835f15ea231c51d8633078a2c0457485d511cd01760018b210766049c012802300420cf41af89e913de257c4b1899b146a295409b88e7024e000c59080f501de370c5948af903aa017402c8add004e008c493891f12522c745928b0d03be26c44a78a6f130a2c542a887b51601154601380210d1a1c4c290865d0f0a154457e49858fae36d43f28ae90b922bf24bfc10303be264455f89ae8bab1f9c3fd85d487ef2ca40018b2107ee2bb24b0c3d104a1154628485ef0aa117562ea8b1492bb0cac25a47b58c6e362c37d447b94ee0fd6040895d1309000e09380ef08f603e4578800311a22bb41fa839307562582001c0ef000611ec07c8af10f6a0e4c093897f15f228ec57a8ac512ce280c4688aed11960cfc1c58b2508ba2696215840093472a2c5638a328f6b11ec07c812701de0fd657888d115da1ed457c83c914762bd4467833f16020fd46d88df68f6b234457680250046233c4658b01164a1ed46fb496195f2232c51d8d9e88f72c1409380ef08f6268c34b869b161a2bf446688d11bba2c445768a5307320ebc4b08af115d22a146ef8b150fba09d24d1c3931be6268c578447b960a049c23d869116021a5c5868025004600844e88af911a2232c4768ddd15da2c945278a5512be258c4cd89ef026e0fd41b18d6f03aa107419e8af5097211f4578447b960a049c07780250046269457c88d108f62bb4578833d119e2c041af89ef12c629545848ddd161926960778127160a233c5808025004626944e8c027004600840ed81371336257c52786370de636124d2cb0d11a2232c5848aed164a1ed652a843112c627bc1b146fd89a214e217bc33d06bd049e17b812687f705dc20d4127824e0fec59045c9866e37121fdcb290d06382458043758fae22ea094c96513a9049e58281290cc603bc0938af911a22bb423d8af1067a0fec1ba8dbc88f70f246f943fb81de04a46bb8dd880ff29fc3d4400382ae01fc001847b01f22bc43da8af90b920fec6e18b2087f7055c3da8af912fe0fea2e4c2f708f706c400186fd134a253c4c988bf00fe03bc01380230042000456a8b05020617244e88b21074e04dc4cd895f149e18cc5808da708f527462e481b100061bf44d2894f13262b54000810300fe0fec4d1c3991b010fee460802300420fea2e4cb050006055c2e48b210d1227c458645c98006232c6d043f38a5a))) (q (q (ReplayFast.packedGroup 6 0xc3c4234ecb90ba3222764c85d191d3b1e12f83889d8b0d1423784009d8709941c84ec181f219d43254ebf8912357275ec7170e3201ca75dc06f00e2115a75cc6651cb13ade242810b07153ad61ce834508be0dda759cab1119135563c78d549c1b38342aa4eb1848a019c3dc4d37807a34da72dc6790c22396a757c21d1d5b13945414eab861622da754c33f067a307a750c1cd0cc139863c3878919a5037e06f82829ba7144c3ee88c91ba61ee24becabf12f936de26985a294b3232452c8646823b142408e40ff810203fc4c18aab132d2a2e19f835a950718bc6db87a8823b03bc32540679a5e0dda031c11d15062ea4032806300ce1b7c46588cf0e422ef44668ba50f0e23445c188cf172a029c05280a30f06198c47486af0d562dec5c880d30a261f747298a4d158e2a2c3dc8dcf10da3982541c06300ce2a0c4658ea09b0b0b344254b2f910e22d2541cd8506ea029c0508ae300ce1bfc5418b910d5615f42bf8527119a1412541c11d15060dd43818bb91b0a190459780870a7e3aa44438bb110ba23345d24a51957a2942754c7cb0a6e3a9e2cf88449b0b20044038ba51762361442e8bb89b0b201c1ba87031b0a2e82541c0851196019405380a300c6019c7534691957a2a0a08ec11d176a232c08e8bb500ca029c051806300ce1a44753c7831d411a4608e8bb51732018c03386910d2e1c82750c8cf0e4139fe3c387df1cfd28de55e8a36823b2ef4750811c9d4b1a3c6884e578a12395a751c78f10f239ca4feca2113f93a861ba8bbd0e063a7e4948ba0943f00640608a1e9caf395c4224e9d89ca18da38ec3dd09690dd603280a70146018c03383750e3a1e0c38d4e9b8a2636be32387b91b172a4452f471d91aa0dd403280a70146018c03387830e3918e646c871e86eb019403180670c721d641ba8b991b161a3434a8699176a1c7c5c88b7b1aea3a6c3b34a5594aa36bc1ae4e9b8cc63a663f888e69d2f38a41bc437586ea2ed403380630c721a8c465871e9d2b34545264375973a0dd43998bbc9ab30de46ac8376930326040404b8d8a26192a1bacbbd171a0dd2731c7d711cd0dd63318374971b2ef431c8663014e029405186df072604743898b951aea2dec3568b91124e24ac5d88b8d097e113445d8b8307622dfc40b880b1cc535d61db83a707662e345c38d7517053a4e33188e68c73018c03386390e353a4640a88ba94f729f453d4e8f803205dc50f4e89879212f2740c20d05a101960328bbd1d022ee448f8e889d1b21b445b4e3b8f0e38ea745c5f106b53a264678bb49d0f226c422486f90de3a163c787b89d070cf41ad4e8191aa0192733c10f158901967338bbd00ca2e844948d209cff08743d44e7d8c5e35ac5264e7b842239e6069835e9ce709143dd40659cce01946904e6d848a23243dd8dd39ba62ac2734cacb13ef2af44fb4e1f95962a3e55e8a8e9c2b08741ad8dab1ad11d9e4698ba480cb2e545de80650e8a2e7430888fd1cda2e0c3b3892b171a39a45c3839b067a38545bd83750cfe2e4473989271762387c4048823102a2ea45bf8ba50f0e08744b3c8c9155e259c73bc9e714fe39d61af862b0f5139ce05380a10fae15f4296865717522bc43f38b7e86eb029c05283749c2b029c0528e149cd3029c0528e691ce62dec70ace6f0fae249c70a4e7381460284738c10f078e054a737c68311cd39a605180a107260ecc7344e6d91ae399a734cb7b021e054a6bac0a5014635d2733c06500ce018c39087450e3d01960438083177a1d543ab87670e0601945dc891f1769398e5d28963175138a65308a7d13f5296652d8ac31561258e307851309ca191c69e862e823b247c5dc406597322e54050811d0146258c0a98b7b0cd6183c39186df014a019403188d111962e0c5dc80d31ca62ef4526896714b2397c5c38925171a12fc51d845892c704745cc8b950e461b7c05180a100c62b8c1c988d11706398c5bd814d079e0f8c1f080c501d62e1c5bf8b8d00320cf47338b95014e02840338ae3119a38a428289ef0afe258c5c88a550cce394a733cb951732029c0508087165e019c5718e67174a141410e835f13de258c52a8e530cce2e44406853d0aed399e307881910022e445d486670a2639960938e529cc723445c183930c1e19ac0698e53149a29544b3896314b227bc72f8b8707920f345c68b7f1c53232c4668bb9174a10c469fc21d06c534864658bb4823b03bc5ca8b990c1e1c8c36f80a70146028408e8b831a422ed433486491cc6296406280d312ce2dec52681550c5e0e4c26c88e70fae15fc5c887fb16fe0f747148b8c9a432e5436f8723023a2e0c0778b990c1e34845bd866b01a634fa690cb83014602840318ae31a42041c1e780eb02a934860778b951732183c05380a30142020c597806715c62e1c08f833d003202f40aa839307c22e3469089fb12c62984324864f0cce14245c8857d103214142bb4d2186f211945de411d9cca04744688bb4823b03bc5cc860f014e028c0508083165e19a43248a5912ce293431784d91a4204740aa839307ae39a2690c4d9173219a47338019020e2dec6908b9109ca236c5d24e6b8772257a690c0a70142021c597857f0aee1f5c29e8d2111cd39a64738b7f0fae1fec2bf8b909ccf028c0508083165e046c08f83c102a939960778b99018a23445da86691cc7) (ReplayFast.packedGroup 6 0x3afe01f8ebe9e9b0f1c75b410180660402191c09d06450c8604e832083bf026c0ef41dd8136077206cc02301b1088601282208447009411141038066040a127c035049d093601a824c84a700d4129451d806e147228fc0370a3d13ae01384ea89d3009c27440478042011a022c021008917ce04f85f28093008402440d78046035a788c2e91e211bf601f86fc9b7b00bc6de4d9f805e367a305c0a70c1514f601f853c8a6f00fc29b453b807e14ea29cc03f0a71140e017850280a300e4028460d814e1832302c0a70c09182605386088c0f029c30340e78056039a074c02b01d103ae01580ea8677029419d4339814a0ce2686c92d1a1907c605181f0809b00e4026404f8072013a0f9c0a303e5357601f8d5c823300ec08c411b8076046a136c03d04d909a601e8268823f00ec08f44ff805e13fa076c02b01d908e6016823883eb028c0fa426f807a09ba135c03d04d5141601785048a0300bc2804507805e141a11bc02d046d08ce0168232846b00b411a4231805a08c2777c0a31ddd3c4e0158f129b6f16ec6db4dfb805e37ea7a5c6970cb125263c387910f2600241118949157e26f27a4c1a50e423cc6038845a9b2b012c0a94a5d8b3a1b523bcc779169e2e5423f8481012a3654798833714ba202c45c85db0f953d1e29a87d49e8707bc3c24f2f8f021dec0f786b49b2b1de464a8b4f172a11fc24080951e620cdc79783df07ba32445e58929190e17ec1c988bb0fae208c7948c6c95632b0c5588d949e5f3cc419b8c8b0ef232545a78b9508fe120404a8f2f190e17ec7a18c911d1a3d1c48f8c93087e12fc45d88b7122607bc41188171aba17ac3818775179631b46448c850cb21a2c3c38c830a261ccc30b8dae9e5f24a44918f2e9e8f1f5c79f4f43866e3d0a7a2c59d10893d0e4108f3e9e8317ac2ee88b89e7f22cc2ef88ba9e7b21b44594f31992a323c49389211e5f32444658c929e07167444888449ac3012c2be4a6f8b3a17b24cfc3991a891de63bc899f066e323c6b08a6f192135863f589331e063222537c99f066e323c3bc87d707be232c47888cd1926322449c87ed190e1aac636499f933e3cbc644499f933e1de43eb8b4f172a29bc64887f10fd631b46478d61192929be4cf87790fae2d3c5ca83df1e62232c47884bd18da324c3f68c95191e248c5378c86933f322c4cf8f2f919a324464a891f1e05267e7978c6d0ef232243ed8c9107be3b944cf4f2f8ef21f943ee8f2e953b2ab454e4f3b8a5a1a542ba4f398a5a198279bc31308253bfe4668efe9e6b012c0aa4f33845a0ab2798c3df1dca23344cfcf17133e320a797cee919213cb60ba841493d72af44f54a9995862a62795c19309713b460df84149d97072c20a47799d9631b43bc8c91192a3b441c983dd17963ca634588e69e4f185c6414f258c021e02791c2c508253c8629a85ec92fb25f40404f1f8b22211276ac5131da93a162898e849e3b033c21a835c92f3018453a89789e0f1ccc779c6170c8d1b8e3718c848ef33b2c1ef8ef31196324c7838eed191e0cdc25e833711660f7c5a78b95119a23c46448853191a22ec44588890ef202540f186b29e371de445d4f19838a12f2783c8cb1926206c4108eff9d923222779c3df1d962d3c5ca8b03119a3bb46478821066e23c425b84bd0d2e1a7c468843b1dde013c20d8f1105593bb64668eec9ac3247c4948c93190e10fc25d86031da6079c6ce8d609d973b2c1ee8f07191e0cdc4118eff1b8a2e547794eff972a2c0c77f4f0d8f0e3222783cecb07be32444938c949df71d1432c4ef9866e208c459494d929a0022779cef909753bc616584129daf08443d84ecb9d96309477988db18123b5c5e583991de23b8c4668c909daf3b2c6128ef311b630247788641119a324476b8a029dbb03141ae4a29958228a276bc04b160633c476e8ed69de732247798f07066e3bec6474f079d9630947788ef3179612dc21c8c090732267c6488ee38cee239a4cfcecb184a2f2c25b843918120e6419e84bd03aa10ec20e80f9172a2c0c4128ee311e23c3435580411dde04d420d899f1e2229f415289fb1e0d3bce78b8ef29dbb1ab40f781551dba12e278bc8251e2b1ac44784f13817e06540754f11841608da787c20d08253c3619e82ad0556084411d835b1e17375c1bd4edd817a3b72771cb031dc623445e5804b055a0aac104823705e20ba42094f099252321a783c23b06f53c164298c8c9de73bcc6484f0391a6324a780c2490f261eea77fc43d087601cc77ec5ff11753bee5ca8b0310ba324c21f84b709720cc44898ebd1df33bbc20a4ef7859a104a77ac5250cb93bce7688c949de332547788ed119213bc67728c829ddf06fc0c981f29dd7079c0ba81d29daf3244641866319e219dc5e5804b15e13b5676a87b89d973bac1e28a3b1dae32445ca8b4f0712095c5818ecb119a3bbc6478821066e23c425b813f11a2067421d81f3046e1aac02782ac9ddf3b5c6488eed9912232c42e8c929dd70f1451d81c11d970f1476b8c91097a12e419b8c8f087e324c4668eca9dd323346444ee7866e22ca772c8250d3623c2771c6630cea31b4770c82511e13b7e6478ecb19253b7621c843d01d53b6e2cd88449daf3b5c64a4ed98c2e321276bc3c51da13b56461864a9da7180c45c4ed1924e247c6478c931d9f0cdc21f84b69d9b)) (q (ReplayFast.packedGroup 6 0x3852820c8cd197140fe40f88f0a07b1e343c5903b90ca40e64318d1aa06f233462f5035919a2f4a819c789182940c640483f0a05f1cac800502d90f232f2815c6130c2a2532081c0b302051d8e4f78e011b7e27b44e88d4901a619f402184e5202a36043b18558a0530834167502787c21a7c4788f4d021e196c32e838b071a1d3c3e38483002609aa812c60f194d408e635845f1871408652a8e52a03f043c1f9501d86ae35a21f9c69d07e5406e13285351fed40662728632a02f026404e8286a02b13943fa862f118635a2809c2fd060a09fa808c8d316b9131e2638a24a01f234c666500d92261b64805c41d02ae1002804c8d318bd401e0d88378a00b184c3ca89b4a0070b0c42350018c1e19227ffc60f13693ff619f84291ff703541ae4ff9838a12ea7fbc015002200f27fac0430ab13f2e10e8787110a3f2a7f9c84f19c93fc62f18db69fdf1e443c98d069fdb14b44048feb910e1f2a7f4ca0d159d3f9e4698caa9fcb1bd437889729fc70ec47d8c33f1f613f864698cb49fbf0d7c314c8c30c521ea27eec213043238da7edcdd715c53f666d5835e9faf232c6594db381a636cc7044fd58c2618544a54fd38fea35a27e8c10f029d382633e8e089f9f034c5df4fcd8c3e25427e5c7a91a0a16d44b94fc990d23f1e0308aa8930f0adc4c34fc5974e2d846924fc38bce3d343a94fc18ff631d27dfc6931f7b043c32d4fbb8f2a3ee630e8a249f6f090c11f8d069f6b0f1c7d9c10f07153ec6213821906b53ebe30f861d02be341a7d6ca0714d2381c1ff4fab90721b0a7d4c5ef0a9d3e9e7d38c870cce31ca7d3c6650cda31b27d2c78f1d353e8e2378d429f4311bc1bc4f9f8bd214da7cec5ef10da22c27cdc8010f953e662ed86049f2f11cc2388d249f2b058468d4f939972326c3928caa973b2e7400a8011002628627c8c9e715c53e3e275800914553e3651f858a9f1727f41bb4f89867e28927c3c84f19cd3e164a889a69f0723fc4828cb69f0300dc2e6851f001228c27bfc6f109ce18ba7bec951147d3dee3c38a249ef318c47bbca5114d13dd630b86489ee73dcc1da83ad17c13dce5f383b118093dc67b883a5076230027b8cbe107362f8a571c41f15c53dbe47f88fd18853db67b68f6f19521ccc64c4f6f8e4e1cac64b4f6d998a329c3928cb69ed70d141bb4f69857e21227b3c5dd0bce15f27b2ca6710a62aaa7b1c0f90c993d867b08be307722f0a7b0c3a7074a2efa7afcc3110a630b27aeccd10fe62ffa7adc1c503e53d661898317041d3d5e13187d49eab33347a9c85319bd3d4616688469e23178c4224eb390121f2a722c8f911ea312a71dc5e70bc6135a6f0c03f007619726e7c5e70a792dde3c78e4496e7118c2378c2096df072c0bc4b6b99c6214c6684b4f969e33744298cca96cf33445ff8cdb1c7630e25b1c08f0ea92d7e04680890ea92d6e47c88f318a52d5e0e7811a89ef13dc2bb4b5389de15da3fcc1cf023d02863f787f9199901460508050840f081c4fc4b4f90a221746644b4b985a2c9c6004b47822a0e2a5a1c33b167f0b9c4234b3b956619bc55e4b3780de05e2599c03f007a1f52322c64506f52b1e1058ac6964f08746b74b0b8d9a2112571c33f075208741ad4adb8b3e135a563c2e90461258e333896295871f646e7401d963e007255ecb0715792aee5818aba95732bec55c4ab795e62ada55acb2715692ace5878ab2955f2c8c5574aad96562ab2555cb1b15552a5e57f8a9694fb2bbc53e4a7595ce29d2535cb1714d5299e5898a6694cb2bac5324a6195ee298250ccb0b14312b0623e8de0812b2b8c04a4039805200e255fc02d1e2101460148050809b00a4026404f8052013a023c099008d011604c80448093026402440478062011a022c031008901260188048812b2b6c04a4015802a0252009c013012900460088094803b2dac00e4abd96a6007255dcb4f00392ae65a3801c956f2cfc00e4ab596e60072559cb5b00392abe5b7801c955b2ddc00e4aab96ce007254bcb4b003929f659d801c94eb2ccc00e4a6b96c60072533cb5f0039299659b801c94c32d0c00e4a1996ae0072045c08b00390226044801c807f00fc00e403d807a007201cc03900390236046801c807700ec00e406194320182004ca19001125be50c896e92b329d44ac4081955602024adcaab12b52556555895492a32aec4a84a4395762a5a4dfcabb137d265655d8994931b2aec4c6496d957625b251ecac11479276656089d893172b044c549d7957e275a4e1cabf1385264655f8990936b2af44da4983957a260a512cac31d65261e561898694472b0c5334a05958628124d9cac7136525de563897694432b1c532497b944225ea0deca21037902ee51080ba941b288450649a1944226824d5ca7d135526ee53e8a6a937329f453044cf955a133a103caad040d232655c88c8936f2adc46449b5956623224d9caaf119126b655a88c88baf290c2eb44cf9446133a4d5ca25099d081e4dc8206930f26d41034983936e081a4bdc9bb040d25de4d98206837b26b40de41919356064205dc987017502064c1808080c325ec030497592ea01824adc97700c100264ad800892b32564004495592aa00224a8c9510011381e4818e069c2b1fd470a4db5802a36d2684c0351a113d3e1d98e6e929300944a44dfd8f1e37f278bc3e31e2d) (ReplayFast.packedGroup 6 0x1fcc8e051d780160034007918523ab232c55a51d38f0e29628e7c3e12269471e2729168a30b2bdc57991c7230a2bbc8e688d11645473648f8b2aa30b2cac007800d001646148e5c91f155d46168e5842b165611bc1a2800f001a002c8c286970d461abc5838b0314ea03e4069915ea30b472c595846f068a003c006800b230a4734007800d00160f7c53283e114ea472c1a288eb119a2c4c59389e71a2a0de41bb80ef01f208ec1228abd162e196c4bf87cd0e9a223c04a51858856003c006800b11e2473c8c291d1919e2aea8e7cb2b001e003400591cd9242007289ac02b005244d28e5c02b00520e4c1cc839b15ce2c8c8e4c6af2269471e59591c592462c3a8e1c9fd06f53a5e07c8e971cbd46ee30891baa37f05d48df86dca3832bac19b82a6a37f210c20d51bd8fe6239a8ddc0d3229546e621f8412a36f10e420951b5801e003400586df0e0628648d9c6110c6146c63348e528b5f16b42d78e58831f063c0c58e52a35f085c81551ad87ba3d6a8d5c60f160d43c60f7877f0f021ab487851a984b6120c1c751a78596211a8d2c46506ed468e32b8782a33f00a4016919ea343417455e519f866e0ab28cec7cb0fa2223c1344e8d8f0e09147b589f91bd2274454882850ab21eec18e85ef1d19466e3c5878d12951d8e10e876306bd449e10e912692a7254c54650e589ca35a41af88c321c94666007800d0016201c4108a6b1cfe299282ec02b005241728cbc865232b1e2c3c68d1aa217442c09951938a26010c3eb80d30cd6183c4f689e713de274402d8dbf1c02155c70b86311b0217bc39186df232307543c05059a0b20d7a8c2c813230a2c4a8c7c9b713723b0272ac60f0cd6034c72a8e5ea31b213c00e518b8a263ac28c4c7bd01ee3eda8c3c85d00394616007800d0016201c410881f14d629948218afea307139c26f8d1aa30319943078e5f1a7a38228bfc5e30db545f6085814aa2f707140fa51798c96362c3de51778a261fa402187bd22eb268c2ab4495848a03e428987e900863b0452f8a631bd226844fe8285026a12541be5173903e15fa8b8c5190a36341a22ac45308aa01ca8b7c37922db27f4464516b8c221b8470450c38c1e19ac8614e9586f63a5431951698c1e19ac0698a550c65459e301857ca2cb134429e51638c061e128b0c9f511ee28928afc3791a7334e44fa515d882a0bac20d515b85fe080415c5159918a0d6a8abc1c503e145566938c44a2a72e8400980111565454636c86dd034a16f40394d19842e34628a7c78d068228928a6cd1513660de41bb879101e203d4684514b88561ba48a4c35d1b6218c28a3c1c7023145161bc830306f5450e30c850b0c95450612f83cd055144fe063834306b944f640e804b0af544ee46a8b70a2731c8c3bd51378026005401d513583de0552899c1a108b144c60d28458a25f13fc3d8512d910e1f32542c5fb150944ae3458675194544a62568df0a24f0d7c892cdab20e5448e3998c9aa24318043c2511f83de0f1c0aa511d866a12ea88dc6110d89446605e80e6a22f0cd445b4dc38e8a370a88ac6692001444e0fd82db057544463f58bf283ff07fc111510f81a604ca886c13522172684531510990ba441e4668ba2a20b080413f51038972440618482ef0675416e3cc905aa1ff214466f50fda0ee400287dc1ef1fa30f1c7e850f98c6643de6df89b6a1eb07bc3bf4e0f8756383a879c60f17d543c62ec8606a1df1574268850088f711ec39f50ed8f123852875c84521d313542f08536a1cf0ebc73c50e59b6218ca871c8cb19cd43863a6874b1fed437e0628632a1bb35244d650db806200d45ae90d9843a0a0a86bd017043a2e8a869c4e10a9d019686980a3014e01943c250d583de1a647384dc39b861c0c86686d903ce05e40608e0aa1a7028c0538782a1a300dc019864aa19f0a1c14182f90645433638187450efd432e36586c302c205743738d1aa09b0cfc214904ca1931b9c31750c78d323ef2862c3b10752319a861c0d30c65430634a8d10a17f1ee44618646a103217484042fd85fa0c1414250bd8f2608fc3dd50bb89a616ec28050b990ba334285bc79510cd42d64b68974a167234c67750b18c2218ba853c50b214d42be0558100a15b32fc42e9040a1570ebc70750a9919a332a853c6190c8d429642e8bd28a3f183c32344cb8996147a851c8190f61428634d8d10a13f0ebc7168fb112e542762f085a2a127424c36a5097843a415a372c6e5212d426e66f8789199942664278cdea12f0574362509580861552849c1cb0db5424613387d4a11f03bc099508d84c20e22845c80307e138b619f84291c594226331867b19e2196c0878bdaa10f11cc2388d04a10b07143aa4fa1868a3e82841c5b90c092e0e5c18011002a004c53e5081919a304283fc8d9192919be3378ca68dc71bcc371507d919e321a83dc8cd16b941e64668caaa0ef06c40598164a0eb233c64a50738f0e1f7c3d4507191b23342837c9eb140d41b60098a64a0d7004c5575069818a0d82833c8651dd1419619a88baa0c721e466b5061919e3ba282fc8cf169941760878150a0b7415c648505993de3804099505791b2333282aca8b1f62414e1098d1aa0a3186c0598648a09f23346684da39b46279a826c0d506c1412e34f8fbca09318540668630a08f2a444d650458d62203447850438f0e)))) (q (q (q (ReplayFast.packedGroup 6 0x29d4034869715e60f2446888f114fa0ebc50c4693801e00340058693156a2c1e4928b2a95cf20844784693a1462caa034c01f001e0034005866323422b9c3498aaf00d22af482e83c71cb901a6007800d00161a4c55786691576470455a893700d22ae2349d1a115ce198c00f800f001a002c1e788cf242223c44658b03160e2ad43328693161e2a5c89a881f15f624ec00e51a1801e003400591a1160619ac34086830cfa2af454b8b23161e2bcc00e920991962ad44908b2aa34346844678b22a343002c006800f11aa4732349c663003e003c006800b0d02199c8d08ae680d301a400f800f001a002c4678aaf0cee2b9c1e3920880d3007c007800d00162c3c4678aaf16761a245738693021e0f1c03452379126469a91ac0431fea479c2aa5233910e2112918c1c7023548be4058a2e9b731fd42728db921c948b6216821f06c548ae28992298c2e1c9432352278ea2196a912c5390cc1118607b9224837b057c23081bca44b1cd480052238fbe144c2729094a443180c8b952158086485290dc435019e0d8a905c823233d2b869008b13001e00340058ae09d9b09ac18b8ecc8d271a4c00f52098d4a44d28ccc617243528669008b13001a002c00788d114fa2bfc56c8a75119e2c0c27280d323322a1c5448dbf0be218dc31986df118e1844307835f14322af410e87450d2e2bac32c877b2412176c29c5199801e002c00688d114fa233c5819201162613948cc920aa1cb087487288c51ad11a4e349905ca43f13743c587a8a43b08ec154521b8e66192290cc5fb1161076e0ed8130a42f25a402252158a1a1552909c6170e4a1922908c01f0d3e4172907c51322f148362ce88891089482e00e885d23a9482600f8029005a45064079140a40f043c34c865ca40b183c32552038daa17ac4225201801e003400588cd155e234c8e6d1cd156947fe06991dea3fb0f1c0878a3aa3f7043c34c8e0aa3f3249c59551f7862a09aa8fac31704d547ce1e381ef096947c61358390a3df031c09951ed83ce1df28f5c20303f20d6a8f4c3490c2a28928f3c5cb0be5479626d8d1a9c43075471051e391ea2ac28f0c66b1cbd477e30886e90c6145ee12e87d280d301a401580290d2605348bd865aa3a30b2c20d51cf91923e2e1228f8aa38b1a6432d51b585962132851c92b20a7232c5914af78632123200fcb2b001e0034005801f15f62bdc4928ab495ef232c57b8b2a9ff708648294e9d885e3fea57bc00f001a002c57b450f8e76143c3234e5d95f624ac5954b1788b6105257bcaaf003e24ac57d45438c1e19ac069916906ba279c4f7805b1c02150a52ac0d30cd6295470d4af3903e46d2035c6811d39007e007800d001601ac591801f23a92bbe308866b1c361ccc72e476381a61d8a00fc00d0016003c0358b2323a201ac591801f0cc62bcc58386650cd62bba579c00f001600345798a97162e2c4c57b8a750cfa2c3c85191b5230d428e007800d001640ee40f9186962f00bc01690a295e7198c33c868115df2c3c8e78ae693e704cc4f9837a803f007c589806b119a2c8a00fc00d0016003c0358b2311a229f45958af3067a007c54485f115de29941cb821d06be034c5738ad923892bbe007800d00160f7c570401f801a002c007806b1646234453e8af315de2b9c1f08af715fe007c5758ae1a3ba461a56cc6af239d007e19e8ae115b2007c1cb821d0fea35a4872878d0f160354066903a95ef0f84007800d00161ac481f918695df2bcc006800b001e2bdc0358b2311a229f419e8b2b0732034c5778b1723c229948728a97101a21744298b1f1556221c8ef8846a1cb08743fa90e4a3c3003c006800b07be203c8cf918695df217458f8aef15d60f7c8eec821233d2bbe3c380d307320cf410e82450fbe0d7c4f689e7152234543dd891906ed01ae595800f001a002c0358aef11ae47728efc2cb110e468e13487cc80d72bcc595800f001a002c03591a323bb247c55a51ab90fe25f28d1c00f001a002c53291ab0736003c006800b0fe6247c55a8929124e2c3c58f88e711aa2c0c3418ae703de468a8edc0ad02c5475e23b80f506f146d601780290c061a542bf406ba39a01aa8c2c8170f6101ae579839b067a2bdc595800f001a002c55a843f230a29d446a806b12261c0c8eb406b801e00340058a1911fa234c589806b12251e6e4db88c91b7e17c4319835f0f4a239a035cb030016003c0068a190c22034c341806900d61c6c8da8f4f149a295c4d985f10f360d7a509c157082910de21b895b1425461659583dd230a475e4948b0ea357234c589518595ee10fc0158029001607bc89a84b902961a64240811e95ef2bcc595800f001a002c57b9185156a475c55788d714fa46ac1cd8ae712522c3c4698b1323b62bac1ee91350cc61ab474c8afea3b7002c006800f156a234c58991ab15ce2cac55788d714fa0e6c8e08929161e07bc3f991db11ce468e017802b0052003c006800b0cc619a433f814d23462af28edc00f001a002c5578b2b23b3249c00e51a3952e180c8d18576a383002c007800d11aa2aea8d5c00f001a002c5578ab516560e9c006800b001e235c53e846f068a00bc01488d311aa2c4c581868301a624a45878927163e47041bb89f51b5a28541af88e70fae1fc43ed87a5152e2c5c31986030af214b48d551c1805200b411d88e70fae) (ReplayFast.packedGroup 6 0x2f2c46a8bdca4b3324c6778b911949495e4d08a56a4ab1bcc6d95253842213643d85251868a0dea927c46f1ed549363798eb8a49710c4741c3951d05492639585130a9e42fc51952479b6e1b52922c10f07820e326f5c0431bd639e2921c01902f1482e34e857ea387034c1cc835ca2cb11741bc4dc788ca371a322c6451cbd40be8e18a949d3f082c1194e4984ae0e2270cc01701d52ef622f8e488d4f0f5c35380e51e69018e0318bbc9c271b4c20a4e038c1e45e25dcc01b0a092ed619e837a965b006c29b4063965a2ed40318e9e97430dec7018282933f0cf44cf40e78032039a596cb2d00c6248c5d04bb1900e1f2a5d4c11b23812e968b991650af92e663c387ba972b08e41074b918cca40ba5bfc20904652dee26a8538965b232c5dc4adf9c523d8a053c33d06b9025e1828d048107185c3998e1680cb005c0bc406380c62e540418bb900ca1a8c04b406381062ee40318bbd123e01943578bb4814b1bdc270862e81470314077814c80c7020c5dc8063012f384c5da406380ca020c5dc80a7014a028c03187810e462ef44908bb111761f5c5cc8b7b0cd62cb404b8adf0d56204c410880717222e945bf8ba92446144c8c48a3294ef0e7c0698431067a34e43b3474187ea29dc3a04d7581a60d8a690c0f70e7a192267ec3c51d8d2e665cc8cfd24162ed267ec0831c311d9e2328d4486eb167c36a4087859e2132042c80519f9020e6908767177a02940538927176222ec3eb88b710da029c05183750f021c8c032866311aa02145ca888717521e1c04187451732183c91e8b9111ce1ab46ba8b7a8107029c05183750f02019404180870eae1a6434a8b7b172235d48bf43758e060dd2920c39105260e2a91fc177083148f63398e9aa477183c74d523982ee1b6a908c05b1c2d482e34b8064a4130d14900ca2513ea35128fcc5091fd547de0aa8153017a047a8eec7a9118a0d7a8e9c57d22ca15fa144c47d05120654689428991b601b423e83bd06d20e242098415041a064c1198289096919164638644a39b307c6298ea3189547061c691f70715468600c80e8a33f11042218072a31335ac02d90bf0c8e193444188c30c32186c8c450bf9ad6016c85f4e1b8cd6386a7e6c6751d353a9630e8fcc970f064c0bd47d38c06202429686951e7646845c38ea51bf61f4c8cf90e10e9a1df40e0865ea33f22343a585ec8fa7223c3e9830911693a962908ea5039e1d2c870888f20612e1e8d08b87101214b434a86031e76467c2e18d9f0e2a14847528073039e1d2c87083291b3946865c388090a5a1a54301919f0afa422c4bf87d1111e43843a6865f021a044c02682590071467e00d87cb0cb21f444478b5ea2ff19fc47351598d2227ac8ac87a8a2a3180c350877aa26f202c89ac25d0f9943865c380130022005455b50a3866e22ea829d01b18d224ac677501b923e404e49b8c6a9fef149c01f4ed780c22aa44334ebd8f3e456272ed17f0db138865bd8013002a004453a4de1867a474a6e3c33d072a0dda68cc9051449002e005915088ab002c22a4b5f80164382599c00b226d2cae005901a9647002c7fb408b8016022a58fc00b16bd022600580888077002c01d408d8016023201ec00b00792c6e0058de0807f002c01f4b1380162cca587c00b1d792c1e0058dc6960b002c5824073801601ca581c1a50332105a57fc19702f12bee0cd84ba95b3067c0f94a1989ce137c68c46938c0620242bc421b8c961744324418f8486404c3dd409581ee19240d7813080d319247108130805f086c10a8d1a8057183c319821d001e137c1af83630686063c4a882e512e900a676b8362803f0f1423e8ec6801f085c1a0835e801b0f141c7400b80160034007801f00562cac57d8aaf23f224ac58f8ab900520f149054029801a002c0078ad915f62abc46b8a7d24022c4c0148a6b0fb601a47088a6480532b64829801f0d262cac0158ad900d24804589802f0052003c006800b23f224ac4948b1f15722c3c301880911ae15e42bf8a7d0a561a843568b0314ea183c1d980d31432223c44387c9012a2c6c242878911f60e443cd81c7067e2b045304a19965624a4587802b23f22c7c016c603116100ae57f92011626003c006800b15f62abc3f880691c4a003c006800b15f62abc72e800f001a002c57d8aaf1432480458987f115b201a446b8a7d0056417453a402b801a002c0078ad911ae29f45878afb155e47e458f802b005207bc0a5802d160e2992016c01f005200b419b82a3070e12f2583d2011626003c006800b15f62abc3f880691c212bee4658ad895c3034c6dc4ad9801a002c0078ab515b22c1c57d4ad9801600340078ab50d2601a49008b13003e2cac48f892112462c8c58f8b0f119e0f245708ad9160623445328a750c1e29f41d780d31b722a5c575c6ab207d1a4e007800d00162af43498b0f15d62ad44918b2a95d7002c007800d157a1a4c58788cb155e28664948b2a8d27003c006800b0d2600748fc920916451a4e006800f00161a4c55c801f14322bac1e291dd155e4734006800f00161a4c55c801f14322bac1e2802923ba2abc8cf87d721aa29d403488d714fa41761d988e695e7045c1c54a19801e002c006869314322abc007800b001a00a400f8ab921aa29d41dc920116261fcc03488e69433003c005800d0052007c3498ab921aa)) (q (ReplayFast.packedGroup 6 0x25fc3e692bb119e302433186810cb62f04084810d1636098c5c14fa991a23ea45748c0a974b2e9494cc063053a0132574c8d1183a232c60d8ae91246303a7d4c8d12576420460b8c1d1196306c46788cd124624946078c050d2e4acc7d450838bb2420a7d4c8cf11a230246038fa9181e19e44658c1b0de6304c4668c110fba13949588c152576420460b87870cb619642848b7b108a21b494c88890f722e0c54681c71b5a1b74317861118193ea64688c13119a304460387dd119e302427292b1182a4aec8408c170f0e232c60d86970cb619642848b7b108a21b494c88890f722e0c549810d03820d645e087830d023ea296dc46f068a0dfa965c3c925ad4aee46892cb119a30444658c1b2562305494c92bb25b3303c4918c1ca533222c94c52d7839e07441c552d5924a3072969c2e706714b2e46888cb18362334608885d182e4b2c9588c15108e30744928923180a303c95d8307259e22cc968c8eb09794b3e3b888b6a59b096c6ec40b7816e058a965c1d111a24ac460a8845108e178c1888b82a5931a6c5bd52c784b20aa295dc8d115d24aec605874b17054b1613387cca58711bc960ca25257b2b2448e52bb91a22ba43a68c0aa56f217460d52b58bce34da956c2f10825374e1e4838895d3190446888cb183623344678ae91ba6301c95692b70bd62e0c95d8c1d00c61aac4928921180a305c40f8603207e0f841ef804d17494ab603186ab038a4ad460e89251242301460b9163103e180c81f83e125594ade46888cb1836307403186ab124a24846028c17103e40fc76983e107be0cbc0268f671705374e5748723119e2344604860f1196306c4668c110cce13946e992b7257e304c9608509257a191a960c8d11196306c3e5880725714afe27286670c1e385c95ece3314b54ade33387230c1e21b495b8c130f0e3a6a95bcc1d12424adc60b52bb911e4ae660b892118394ad60e881c5183a24944908c05256a305a6e9cae911a2232c60d88cd18221fd43ee87ed17c2304c60b91371ba617ac5c18c1d03a207144928c05256b0f7c7024dd391a2233460887ed182e1f7460987f517c244dc3eb88cf1812139433387230c1e232c60d87cb0a12179c3238b8314b61d246d68c0d0dd218ba574c8d11196306c4678c09119a304460e89251242301460b92b3180e374c9118c13100e2ba43fa8ee717c12ba646888cd1822233c60488cb183630744928c051242305c9598c072446304c6e988070f96142427286670c1e38cc57452af8b3a167c29b4ae9946a296c2aa854f0c9601042f780ef11720cdc5f0804317821abc1f08ae8a4471394333860f0f0e144c3ee8e3314b62a3470b89170f7138ce6d6890b0c5d374e46688d11822233c60492b3180e1394333886d1ba617bc9118c130f0e144c3ee8e32a44723344688c1111964adc60d4dd391a2232c60d88f31ba6233460888cf18124acc60384e50cce4ad435788ed17824abc0f38781097a1b7c19b8e5917c2294c4e8922318264ade429888718294abe9578b8311164aa295ac4e50cce1e0c3bd81e70dbe39645268d6b256e2e0c446888925694ade447888b256b304c60a85130fba392a959c063103e180c355903f0ef60f841ef92ad809a45cc2be84d11b3d374e46888cb183623346088319255e2e0c24284811802300c1a28dd3180e180c9564dd390da233c4688c090c1e233460892b1182a221c60987871ba54ac646888cb183623344298c10a55f222495452ad8d5640fc2548782a557207c3558574a553214c60a52a798060d1460052a58b7a168a840c8d11196420460d4e3d872a38f2951cc47043a2f925a5cb4b17c54a860368720a53f313442e8c46a53b03040bc529b8fba1f6463d529990ba305a94bc06300222cca371c6e3190e1ba4654455f8abe15942e252958a061712949c613042e3472948c2c708254a3e94786dd0daa06642e08720a51f17642dc8608a51b37ec36e86d50332170c390528b821a196a437d04710dd4a2612d838883b7034c1d581daa50f068422d4d598c1e199452c88c90a3614644fe8d58a50b0c444234e339c661ee2941c3e109714a062948658a4ff0cf430780f901a619ac1cc8d4513ea27ec6d68e01137218c436f80689a7334e46a2527d80c6004c00a8011156949ee29e92798af615f42df8504a4ef07346ae527580960ab2939c04b055549c618b8b22a4df045c32d4b2380c62c8a932d265199d432e48290ca8ec70ebc3b144958cea12528a5c6112295422631090888ecf0e7c3b34e55867a395244bc063032a01ca44ac8950126225a865c611219543963fa90e48ec71fd43b1402f804a00ba50cc025143112561ce8494a2e300dc8b8514b867e452a7eec0251fb9422633e90889f6f00d47db523d8fca48f2911c66b244546ee19f91baa2ef19d48bb4e55873239527e2cb151f89118633584608dcb24143724f8189923e027ddc9011f753c462f58f109c971e3c7255137911e44da762c8ff1d8946a61e291a8820706c40815029861e40a25bdc5e116f5451e0609146a4db13642ba526b90ba3352934c0630026004400a8a6a9dff233c77f526780c6004c0088015157149967c38ce095af2b5c9315231818248c27f9cff319bd498e0318011002a004c5895261839e0e4292fcc37119630d292ecbfb04be335a69bc0631a6d2c8e0098b22a4b7) (ReplayFast.packedGroup 6 0x3e473c8e550de61bd437881db043e10da501c7db14054dd63078a58a3570c2419d50d3910246aa2d7c5af21a54dce1e38a3aa6e3202c851536f90f21e3c91e536d8d5a49140878fb31e9a261469b536b8dd21b22225c44b089201ca9b4c6d90daa05bc2cb80729387093c4e18222a6cf0f3c1e6804ca6cb111479151578f0a455c3bd536385d60b4a9b0c10b03a54d7e57187871bcd3e7e3e68f9f0fa14d764298c9aa6b701342bb42c98592004a9acc43d087601ca9abc80315ad4d56223844500e54d4e2c18d24a6a32174652534f90a6327a9a6c47d07114d2e1ce8347047a46929a4c889111600429a3d34717e61f9c66353478fb61fcc5fa5345999e1fcc5fe406399821b84659400b80c6002a22ac06308a92d7e0318b5e9667018c599502780c6409a595c0631655004e03180128023018c008401580c6005275fc0631d7d2c3e0318b0e9b6b018c6da4b0780c62c1a582c06316090136031804c809f018c0274d5d80c63572039c06300e54d0e4658ce717ba31fc6348bfd0d622b9a9a0d33f199e232c666533f91a62334675533d95d2306446d8ccca677184c30a8d08a673018c2098415058a05bc0395337843e0b941ad53359012223429587cea667018c5918011002a004c01f87ce8e17018c385870700e52e363398b8ca66325d40ac8980a65f0bc411b532d87963eca835c063002a41aa995cc2b048a32ea994c77f0f061704303519f80c6467a93bc6590cc21a7408c506d80c601cc58285930da93b2e031801520d9283e031838d0fa249dc3e645d383324a72249c493126624d465f4493998224e4672437b83a23b2a06fc0df20e50b7e1cb82450fbe1e1c10e87a914fe2a246b58d15025217c45cc87bd06ee0dec0c7827f06b60d7c2e981b705be124c0c5897d141d4c9e18b8268a64b018c388871500e54c8e9918cef11ee32da991c8f311fa32d2990cce711e633a298fccb311fa33b298ec84b108a0c4c167531b80c6004c008801514c14c66631892b19bd4c5e8298ceaa62b30ec4958c4ea62709143f487bc95cf0f7c57353119b161932987c5e109aa1682986c7050db14c2e00d859b05a1032e031859700e61c140b486d8817725cc4a680cb02b602ea4e9c81113a54c2608a8390a60f08a47ac529d838e4a72979c1d125e54c163ff87cca60719fc3f884e50a9d4c060b78418a5ff0b1442352fd861622d297dc74b25014ade95b8c16a5f321e460a5273904649ca97bc6250f514ade95b8c10a5eb0e9c60052f383921b62978c3371e814bbe3eb88b29387270c4de52ed83de1e0a975c9d712e1476e36486c3036a476a958d2b118394ba633488e69c4b38941c452e58ed612ea958cae91832437e48f8927125224ac60d8c17181e301446a88d31812304486f8c130fb611841c992b103de39bc5e052b180c64ac44898b0f066a23546048ae9183212ec97486630cfe19a46038c0b0c064aec3c1831925c94ba686f8c1308c20e4c4698c1115d2366c60c4461a56211844898063161e1dac96ec335097d1186958891308c21c0c47e8c0c88c3018c95888d318222ba460c90df18261f6c3c388d518122e0457689130dbe1c0c5878c0d066a184425f92dd096e07bc3ba877708ba2f0495d88bb0d0621b46ae83190cb22e0c60585c70e6648f448e8daf180e2b2c28c882314a2126c54789b517c218c42308b99015e3eda958c06311a630445748c1921be304c3ed878711aa30245c08aed167210fc4888b07180616a430088ff256207bc0f384a5096212bc5e088bb116e1a0c43692e90ef64bac6008389047649c45cc85e5151a171436a8a811b5a13642b68c0d0f52140c30882e309822894317863306960d340c68d1aa5d723546048ae918321a0c4698c110fb64b9a974cae9183217ac938838918024b9e1d388e6a563018c58386011222234c6088ae91832437c60987db0f021e1433192b1116e17ac71284bd25ba0c645c152b180c62c1c30089110f0a198c3c088d318222ba460c8c130fb60cbc19b84ad25c64b5c5c185eb0bc63ea42e2856d1059437e03188d318222ba460c90df111e22345c181e725620cd419b88ad161e2f8448987810f0a1fcc25692d70cc64b8e7b888e6a563437c447888d17064b749588c071012371296ec06303ce12fc25e8911160e074479252b191a630445748c190fe22354604867f1c49437e0318ae9183223546048fa91012301c33f88d31822139495892bb101601443eb88b712260cbc21f84a3160e12c42568c030b521e043c288ff25ba36fc4dc92e325ca302c35a860f21be052a972c74b0e9a2e0a971c72301de194c8008c0aa5bb1c8c60184e515d2306433f8be117022ce454388e71ee20ee496b838b071209945e08b8301de194c0838f111816023460a860f0c9213043c48a5b136e35a46d6834d005e39640c68632a577018c88b8b0ea563018c3eb8601115e2c1c48987772103389425f4fa980c622cc45883350c022c3c583891295d3234446688cf119630446048c1b2562305495d9081182e30747d48887100e3fac3e685090476248c4928ae9181e3014605869725664b7432d88f1180e03bc1c983e1070a0f7c2728bc118022f843fa80430aaa28d45198d1506f6231c719411382260222970ca511cb14b7e0e680c2a5bb23448408c17256230547d488872062301c4038feb0a66))) (q (q (ReplayFast.packedGroup 6 0x31a23bed2651cba23543be92f3002611fc98b52658efa4bcc00983111a6e49943d7820ea753247c9d454998ca214da932d48b1cba023c18a831124ca083c00b93f502f201b446a88dd0472208ca11549783da01ca932c08f0036005c280806f24c952564298cd2a4cb05e49fa4e5d8efa006c72e92650f5e5254009817503a21b5c6db8597059a13fc4238803102a226aa4ac31529230b1c10752659cba1df400d85051bf6140c0388d850daa07440098d37058e11fca488825103e499446b8b94a4cb516c9329493924250f2a48c1d1002611fc98b948f8db6102c489546f99ca42646665439a87251ba72ec7ab1cb952365ad88ff18a1522e18c92849cbb006c2828dfb00de3972a43ccef28e3518c668546fa8c233baa31c85d19d1502ea058c949cbb3974a17c1d103921b5a72ec01728dd1df6a179471290e15b42b484fb0efa1674422939f0da91df604880171cba05e40c988d5119e514c3be9462a913217462654878f56521a67cccf918fa328c3368cc0a90f0244a17801b002e140403781791cb952166538cdb1c8e3202a41cb6b28d652064918cb8a8ff0cfc4d2547d99ba332c4298ce6a8e31eaca38419b82a2054c0cd80eaa8f71e3c3dd5479991e183c650532ba6562fc2a3bcc410c1e30faa3ac56d0aba1962a39c935198950b6a168c88a8e350bc0488dfb002e006c282806f28df05e436d546d9bf61b6aa29c74728c550be3d59453119e50baa34c691151e51a4a35ce6128cd51a66648c9b198e31d42898e4aa8cf1ea44299465982a08745fb542fa8a62354a1785e30e8e3614a31d45128b5518647988fb19c150bea1794531cba05bc36a858f0bca176403988d5222e4c5e9f79316a8bf337c666885319d5418e8318cdea8bb332443c8cc6a8a750bc00d9453103e204c28154538f5650bc00d85051bf6140c03885bf1012208ca29545b96d633baa29c0930db61b5420787470bd6514c107823928b3235ca2bd45528a351446758929198551566628ced126a33baa29c26d08fa513aa28c91f12463302a27c339116d51366678b71176e33645fe8c3718360b7e19e82dea89733bc652872b198550c6a188c9aa89333542898c7a9cc33984664878f198d50fea1f8ce9288f248c65f543f924250faa22ccc5192a19946535443969e51066738d0d19dd50fe49c8cc4a87b33a4a1dc92518c950cea198ca6a87323cc47a8ce2a85f1eaca1750ffa1fe3392a19ccc5249a3252a17d42f28661674a1bc8d5284550d6651872b198150cea1788d5284919be662866f19d950be6fd942ea8631cac65c542f9b0a1b6c2058913284550b63798cb8a8573224646884f191d509ea139429179619c464354298cca19ac5e854279932320c33e8bcca84b3614a1144938926339c675893f1985508e5a79264a8433334672885d19d5507e46a941d8f561412a0dc5bf09fd45361c9839b071a43827f7d14d136611d47f754199a120dda8c3d18714cd505e0398597108950560e681c70835504e0e380c1023d5046289860f0a9e0d644db540f80de01c422c540d843a0ea4141540b8cf619a46628745194d414e1c988e720a61a0c1e98bde88d711ac2368d04a8130ecc24c5407848621f43dd54058e9a1d2c9d0c0132741500e2df85c30f0921be3c7886ea8030cac9fec48309794fe619b880b055518364898071119633b464088d319a213943f888d7183a331433c82d70dbe2dd45948bbb0bde181430685df0bba176c2ec884519c64ff451a854f2802239c9fc8cdaa8031fc44738a030a260ecc61c8ca717be4ffe0878660a7fb1e249fdc4e5150236b442a92939ad2412431b92930c5d4fe64898393119633b49fe8bff27f231ac1d693faa7fb232c67683b127f7235c60e53f98b820cdc40584bf1e7e1ddc30253f7960a113c3878703158211f40ba84b709760f1c0f9464594b627d432253f59cba36dc36d53f39112222c94b53f1916e22c418382e7102e0ce29f7d01b27db319c4928ceca7d7089c96353e98586212a56ec60315b94f9e02586ad02a94f961a689b2a7c708ac1b453e1861e21329efcc3310ba30da9eec8050f993e560ae8f94a6fb14b49be53db862a09a27afcf5f186d4d769ae8c9ea7b30e1c3ea53d7821e4f561e3838ea7a735243d4468f8d1e4a029e8c04f05454f3e12d8390a79b3c1464453cba71a1f529e4c32b05454f1e32b8390a78b042c1c7535199424d4464d53c38a6600fa8c6ca67231a2aaa9e0c6830cfe2f229dfc5351d7e121c2449262a7474e7c9d153bda4e21f429ddc117090a0e429cbc535090a120c9cb53b999a24ede42e8ceea76b14cc3ea53b3878a376a9d8c47d08294eae12f83c510164eaa9d7c9a1211e0e429d6cb0712254eae5078cfca75324cc67453a7a73a33a29d2c76d116d4e8e0e885eb06324e86008801515594e7e2f581d10632004a9cecce3109e33429cdc4851a6e0ef42419399a52e0e329cbc01327194e564498891252d4e4e446888f252d2506635894119d126fe4df8974a723214c663538f877e3b1a9c6c5330a6a004401f538b833a07c29c4c0150022004c55e53878b1a17b42df84d6a3cf15548f38558a70b217466c5383877e4a229c0c85318f14dfe3e6826715ad4df640887cea6f7176c29b40cb8e92032a9bcc88b065a22d24e1c1f905fe0b6c4e1537787ba07bc0a746f1a302) (ReplayFast.packedGroup 6 0x103c20580731a3e398432c946d04224c5c23e92ed2a5a33346768cdf17f6335c61a87a900b23a8aa96cf612a56247ca948c92aa573254a94d50311cd51b61798eab115617b400a5453aa42527c0e89453291634044448014a8a70744a29946d00295486250863d2a4152d60e894b4aa4f48dca115525aa4a12340e681d10cbd549624486590e9e538600994e0aa47329460d8c37133e2f72a90c4a12a3f1eac6cf551da9160b14423884b0b3a226aa8dc1cd252d54661f484be8efb1eac3be503b8032167c81d4945928a546465f892f18b95466496893118c925166628ce9128a31aaa8bcbff183a42ac5ef55159256249c63255138e0a01caa88cc930c1e3292932c93b24c9543e6488ca318fa199ca86cc91189e337c6518cd71832183c72c878f067e43daa85ce1117fd542648f8cdb17be3074a83d409190153c604894f0aa0b03e45e255038d0619a45e655019922328c61a8c1924fe2f6aa17c5eb00291df63be84a1285e1b34a7681d10c7a367c7888014a85f128431e942ea9ff4a7c62854fd839a07240618088a9f7004ca7d44258856109460254fba4fa00448c354f9a916123a3bec4a10c7a1df2755c3191d5553dea7994f5998624c463454f3924a248c62e54f18126123a7b2d27d002a004c0088f64a96b02440e48db70db91df62508dfb293e367c00c877d296a1b7446581d10e062c14a788015091617ac88b8d0ca9e31c0c18c830b116e3432a5cc60f150552d625085c30a0e367ca4f94b903a251b4a5a8014a8db0c2c18c946ca9771d14a2b54b9894250be6cf8dfb003240ee36e877d833207240bc44a18f5653cc46a94f325e650bca5d94b9157a12843be94f109de299c55a903b29b953c685d94f0a97753cc979942f09421df41ba8d4d26d21b5416290bb11aa211c556808b011a49f4a6094baa9e750bc2508dfb29e3212c20786daa983207c406889aa85f1eaca174a5d94ba0042a17c4a1285e2354a5c84a1285e4bcc46794f10daa1674a6054f1a9721df4250942f25e6233ca6e54b9a9161282a17cdfb285e53b49018dfb297153be038931ca9db0c6442244a18f561282951cd4d25461b5255ec0110bc648e2535caad15762af45558a9729ca29aa97ccc7917ee334c64f92f917ad53ae6708c3719b23a8c5fe4eb1872e3ac2a74c6610cb21a7c8a354e7923e33846498ca519b231fca72c60f26dd473662491cd17c95376a2b87472742005400891cba39649f2a6cc89924c55356339866918d9534e9fa8c94a9a34ea46778ceb124e339aa66c5bb09a613faa4ed0f71cb1510e6278c19067e100249dd43d292624ec63553f59902199c65352f98a2642523fcc14d07060552250c77d09424bcc3fc93f502ee05bc46a92a30daa533423f92f9293a1d5458f85eb0bba13cc039911728854be63a792f8a99b1284a59c8d529a552c643c891ca93b1d1c97cc01529614a8e6db84d301191fe625088d50ff2508a92dd2a31805491e34694d88ff3128446787f89c8b4be460947f989424bcca59848f01260c6418a924729ba0c2c9d2874529aa22dc2b485bf299a140400c87f90ee21c8c722845d0fae20b492d80c529ca12fc20e949d28b6517c48f8c5119c230dc60d8ca519b231fc1a2839b10f219cc28994d106b953961e883dd28b63d54734cce1186e306c6528cd917ba21e44cf8e691239538e61c839b1839496e979848f061618849bb93f502f2065c25f839328b63d5492d8ca519d631fc33a88e6a99b53343ea54b3a9ba5354979877d0906538c3a394b2a9c71284a6e915121761b52a6ed4dd094153863a7801529bf004458d54dd919e515aa6dc15728fd536632d8659252e0454297803ea99b1574a6654d78f12312aa6ac4a129a7233c98b54d1a17e279aa67d39119a5491e0499246a99b134429b54af8182046a7aac91f1ea9523e670887919b112866fd84a1291e52baa65c60f1b5d53267b988e6a98f2c6c58f54afa95e508aa62c0110039530e33c8c98a96f461c55a54af894252bca5b83ed1bf650bca4f84d9103e208440385030a0e005403886d50e9e1d1c2f58723116e0ce423e88d1289a516ca53c923294e321aa5bcdfb285e52dca2994c1a742004493e94bb923e41aaa5bcdfb0da952be2508dfb06320c2c36d840b122652ba67dccfb186a0e546334cfb99ea33eaa57d49f28db22dca1144a19bf650bca4f84a1296e122ca3694a1166e15b4a5786d50bd652ec4658d0d927e343467294bf925232fa49fcce9198a24fc67654bd909e3132a5dc8b70946244aa5ccb370db552de6fd942f28da528459b86d5296b1d1ca29881f288152ce00a801129633d9493e4b37802a004459b8504a95b144c9ba54a7924631cc65d8cb9257e3262250d49f1cba37ec3be808f06320c5418586db294215bca5394ad116e232c25054af922612943c244a18faa20a446b8913265e128415154ad811e37ec36d9243294d52aea5588ff11f6312aa55cc531206338a921c91311ae3aec0cb92430a09529ea539422a8fb2484a3e53a9a75233b44908ce4934b2694a54ca0d119139167228c5112063382a53c30b0632527c45b54a599a232546408cdb257e329aa20d43f2881528e63c867f19195286281850700322cdaa4fc5690b7e141aa4ec30b0632112ca4dc5bf116d39762ae84d10a051df672e88cf0ef949966778ce7125e)) (q (ReplayFast.packedGroup 6 0x2272ad8cd852b5f2abc55a891f155956b62ae8e690f56235c91c9425a84a52daa48d491002551f64229571113539a63d58dfa8abb15744658e6896c7024c5b14e698aba233c734547584ce0e22734c7ab0aba140c40f94412b5a15743d58503101a207c2b6850500de37eca4f8d9f03ea56c4a3a953f0f0a07bcad794871d0e5234391947d2a8239a2ad7c3c92b5d56c62ae87ab0a06207c93255af87164a7436d55ad91a21572743d57124063a1a8c9d1932b5710ac85555a9919e140aad3ccc717ea31845718c12a24b08748928ae2ab4b183c3328a82a9873e9c63794c31905498e9318ca48abb1eac2ae55a39b5a3962ad0c6590a12392a924ccc118fa33e49248ca29d6b091475a553b884a54ec601559f82164a5aacec7450da9566e07c8fa0ab3333b45ff8c811872329c1d28ad4ab2f183c8235595915e12f209dc38902760e42aa7d54f225619dc6374a6b80260044535559399da2ffc64094d3183a0ec44af559196464a5c1c7521199b6325464094d3194e40943199211149951d63a29474ab1f07b494e86d8ab1b030401d5023a046314aac5cc51188a1bcc61f5589a86a33b2812d025192956163a495850dad472e445934923954fc69f88846ab0f1d2436c9003037e22a43c05585837e1e02ac1c3310975480e2ce9202ab030afcabfc32705e5003601d803d001955f660e83ad18d555ee2ce87470da955e665d83f718e555de02783e7054555ce64e8e5f17a955b63c89054aabb321c64c8c0f1bde2f42a81d503194632443358bdaaa07540c64186771795555e202840106020aeaaa9c8f92ab954ee2188c3aaa670a840a54f2b832e3caaa94cc231c2e30baa15c34514b12bee0d08afaa4c732643798c82a48712dc25d83dd1ddd3d5e4df8220966f0d1461a477da4c63d5c589455daada54cc2ae8091212636dc2cb941e8abb1574ab688d50ef902f605e803a8efb54cc6fd95570da91576ab69533120e15740fa87d72aa655cc3a387451b6e1b6c46a8503293e50ac59b856d1052235c3be92b10f0a490c0f7953b2ad654a259bc9070fae1414281949f28562cdc037856d10224a7446b95470f0a490c0f795772a77313c92f953b19d955de7b89528aaeb33c447355738aba34329efd3df185955c64228313109555be423830f0fa955b62ae94d0aad70e6c1d98bc2aaaf367c2828dfb00de01c4aab5569994a324c60d8def17b9559e15f8846aacb05cc0445187a4fa004c8c3477d8efa096c1c48391079652baab1c32b096d340e19584bc8c77340c65c455d8c7654cc2ae88d50a0a37ec03786d50db6424c422934916dd558661d8465183d18ee9e793170c76424c85d856d28ae525e0f391628c77157431d888b269222248e5c01323964e8231dd3170aba21142cb8dfb217618ec2b4949728ad557e48f8c529fd33fa41ff555d88561012a4bd163222e525aaadc2c9108d555e36d8b6f002e4c72801c16902e6400c0395233a17648cc41653cf8c7a367a801d00301114a9e75492a6a39b0e2c1c4803b04c24a5a2aec1f509b21f5c9e795332aa61c8caab856d0ad2202441188d50a0a37ec03786db253a055c0e5855d0e8a1e14489924303de12c446b841d095e22dc1c5886d2ab611848e68c4f186a54ee2379500a39b52ac7b8953b151a2b248e688e7123a540caacc46f184954ee5408a15140a54ec5458ec5185a08745f1455da79e54ccaa995570ada23542828dfb0db601bc4048e611046157439194ab03ea1f5caac955b2aba33c446b92e318322c845b68bb3189e2fec6608c3519ae328c6488ea9072e11bc6ac555da53a1972aadcced17fe30e4a0583a511cd5566a9988d51bf61b6c282806f16de005c0e5929d0cba1d5404991f0aaaf4f3c46a8502aaa71b54a9ec8d51bf54f3e3eb953d28ae21c43a293cf0ada15a4411945b262e1e140f795532aab3d546755553923e2ff4652954d97ba0ee477153cfaa7a515c3a288710e4652ac0fa87d70a0201bc2df93cf2a9a202c730945b262e0cdc45b886d1eaa31fc66c8ca52a820fdcaa8ce1f1239553e5e68673179155363a38749105a4c5caa4954b80265372aa4c88f2a414f3e3a38db70e92552441686db253a4f3c5d455498db64a745d4954784ce0e429a7cc9b269e3292aa2ccc117b619f4648554388de30d2aa0cc5108de30da7b0cceb1ec2239aa9fc56d0ad21deaa9ed45710e21b54a9c91511bf554ee6238c4b24b61e243d45539a17614042e186d4aa6f31442318c68aa6b087460d55338e12367aa90c32f116d2ea6008817890e31bfc6cf477d96464a5c1c841f58f5607d2250c4a110e621c466944a199aa21e466e41f5894218f43be9521175207d425085c30a0e207ca98c8cb284554be3a385ecaa4b0cf4758546d9026207c28041f58f5607d2a17c31106160bca0fac77d2a4207d45d4c4d31096522c680840f0dba0744a1741f5894207d45d494538e0634325d4d42303eb07d431e84a08ff330b41cd8c1083eb5484269877d0942514c58281f50adf0b1442541f5a8a61df42508b05088a1c3c38185c30a0e208c404856f0ada527ca9084d109a6006ca5a81f508fe445c00a88d70bd608d436e840f28d907d67559525091a006c00c848903ea235c07587f907d62ea2a29c4a10b86141c404877d2a42134c268949f104615b426c87d728a64a3436e870502ea) (q (ReplayFast.packedGroup 6 0x333c661876317b952b64068050a7034e0463a54a7ab6232f2a52c1ef17bd48ce6478ca1186639545ec43718416134c7f88371246552862098307096d507e63c8bf7193e30546468bd70c1e4be45704dd3a6b255fc0394b6f865e12ea1b8c20b09a60dc414d881f10260064a0f850700de2dbc36d43718536232c1b88dd328d353dca33ccef198a48e649e8c6a9ba70a6c409820b09a63fc4a2d829b1042204c105801b103e507c468949f09a6424c7f883ed06e2201c0fa84d90fae374c3a78015065e23ac45b9271071248e26e9c3ed0e461d54049826b294e374ca26541f919e0a6a1b8c29b1196082c14d837109a61d2440f8813119e528436d43718416134c3a48747002a55c43a281f50536201c410881f10261c8c00c84d90fae570446783710c4e529467746279cc2188c6708c7f19263364adf8ca48c47249462f8c5718b2318495f8c5486e31dc41f694390e460cbc0f788d1116e2d5c436927128b60e44730944d28d22b2c48e8623118e189ca33941f14fe2a1c6b5805b06b20dc497c8c6f0d022f3297cc6670cd62f221b8d2f92b92231c1b8462798ea326c6638fcd17a5188e73094ad2b96519c53f8a87136636fca0f860f0c46189c637806b1799507ea0f8c8cab9731d4644868117a552b673094ad28ce29fc5438d6b13660d6497c941f0c1e57265f68c9d1d46309aa56cc751912326ca568cc6ab8f249473455c5924a317c62b8c5918c2570e9118c5486e340041b89528ab83204c467949f11d21e1214dc20b09a60a6c36a55bd866e0f1425a429b8416134c00c829b2b7a1b6c8498aff1225539ea738cdf19ae31f46488ca30f1e56fe43c94caab7b534414d820b09a600640fa86db21262dbc57f819328ae13cc98b55159922183c651468598da1a146434e35984a38d45e544f38e8e12ec19780148537082c26884d30db6424c0b78ff105361eac46a949f1226111421f807309da13cca36c94119da33944978c66928354544a044f389e6202ca3644f3ab761f5c73084f3105956eeadd8ced18ce24c466055bba9ca24ac4948c5ca9cb33144a18c6a89e71c8c3a38745002a0cb445b886d09e6335c63e8c911946532e2898667299513ce27994dda63224ac62a8c5718b2539463050bb85a21ebe18783130fa913d6604821d17d513ce6408cdb194e409491e429b8416134c7f886db02de424c00d81f529a2515c98b94dd065e0a6caa485bf0ee24d6425d429b89ea515c3a2801b0e460a6c27984ed28b6539ca2f44f3a9a2537498b832f217607d49ac8412853713d400d94dd29a24c5c19781f509de13cc416807326b256ec14d84b689eb006c3d784f500e656ee98b94dd26b255faad7c4311c2956b607c8bb4ab530c241795585887655fe15e957eaa7b30d42328c66aa7319fc639549b8c1e385a145c2bd05160bcaa41c21d17f551b6a36888f116e0c243ea546d802a0ce4951544f85ce104aa0fc85319254aa615e8412a54717742f588b6a1770af4189949b00e53fc68499203172b55c400a420b8416232c5ca86d50b7651b4a20953f0f5642ea5cac20b11962e549198ff1041548e6a26923900b2520a91cc923197a4cac5bb8cba972b082c7f88b94a4671eaca114ff19026207cad44e13a55230425cac1f50aba25143d58b950f56082c4678dfa841707d42ae820b1c261eac14c85bb1bf6235472ed359262d384e77b89131c263534ad74e139dee384c91c9093011653725cad239296d25166c286d328490a6636d840d1095082e2ae820b0f564a8c14c89451fe2424c5ca8913088a10fc46a8503293e208c11c95ad012617aca274b958aba25147f886db02de424c39182991cba4a8c0fb87ab041607d426c87d728ae4c5c3a3874500260b1c1978413087601cc2df88b710da49c45ca82711046516ca2f891f164a2dc466c8ca518fe306c670936f0ce63a14289861b0c322a4c4a6835912d61554a048044928b1eaca9c86d52a7e16eca0f94568ad32fd443c8bf68533157495187ab1cba07d44148827112a15a4a688913088a10fc46a9233128a37ecac287470db6004c206825506360a64107543784ae0e2414d820ea54715749518ff12472424c557808b155a53744958913087e2ae2919c6d50db216ec0b780729cbb15740fa8e5d1e0648dc3d59233286e0b340098175083548ce404880b246550de3d5855d29a250dca9e9238a86f2abc00e8927155939763d58e5d1012140c46a87ab0aba397440495392176424c105880b0a0648e4a1b850100e208e4a48874728ad56e61cb804301f22e82a1bc08b11aa537272ec7ab286e39728c6c5e70bd61f5272ec7ab0aba082c0fa85050a0637ec72e8071102248e484986d504724634a4887470bd6508c3ea8f0f087e2512a48d49104c6004aadbc2c1041d56d672a8ab6ab6733544908cda85170a2c18d5535aa6a2ff2a8fc08b011a0224a6c5425859a106a105c8dd041539a662f885318c5082ea8f820b0ada1eac281420b8aba39a491c88d70f56140c105881f284956c63798c8c84171eac281855d1cd248e446b820b10125092105c8d70416515aad6c01329223d6418488b684171eac28280710aba235c28181f52b5a208cad882330416104c21c9316ab6315740fa8e6911ae48e43d585052b5a140ca4f95b100de4c5c8b1843903de54fc20980e90e8e0da425988b70626) (ReplayFast.packedGroup 6 0x21142f4947cabcb3614166820f0b3a211c18b889aabaf149426b470b8e16544c34255d58db21b540b7859300e5573e1c98388ab6f05dc6a6915d082a1b743859513034a16f4390554b82ea1eae8ae87aaa90b544c2b8456d8ada534291ec43b1e1e56da3d5c00b082915c63c085710efd15b62b6920d234e1eac9d09485241a469c9d08175247a46fc36c841522ba0694a0b523d89024c5a3d5c7ab0ada48f4a42c74928ad48f690691a72a951eae2b68815102e573c46d920d234e41ac0ba923d0db21b742cb9457262e544c24087aaa47b48348d3906b02ea1b745bd88d9290a3a8491e506b802241aaae7c8db2b9d57461ba8ab4ab9f15b48d3920d102a205ca2b891f25622ff463f927d076205d43db8c9312bf19fc4af55cd8026005400893890ce62a5aac1c847058a5556a899368aa73522c77855138e02544aa5dc69925d9521690691a7244a05d436e8b7b0cb2198408686b6a55b4ab4118530d96f6198291ed1a7244a05d48df930d22ba505a8d3c88b234d489600a9297244915b640a88170fae15b439194bb19b6338c6768bff0f1e515c98b87470e8a1d249d0832f247a2364812523d99b6320465385130ce6385c91e8a5f10da274454888b7290a239c2f782770aad4f5623e93d496df11fc5b754bba97615b439188150fae2364a734e9b8cce3a6aa5dd4bb0adb23642b6552d92fa2784191552590f236ba2b6c56d28ad54661098341047e25daa5fc59900294a8603892a08d0b1a1433d9538a10b2fc465e8ea3185515b640a88170fae15b498b94bf1e5e180436c816f210a01caa5fd3170ada50e440a881707da1f5cace91f30b022dec330865901de198c46d92b1297e336c6768c8128122f7aa5fd4bf16422db466b8c9117f631f46758cdf17b621e43c783af0086034c099899b133a36b454c8a91108213cc5bb90bd1216216c8ad850d209225444ed54bf923e336463f94b9a8122f72a4fc91f29d54b461cb833d048a37aa8f9c69921e9462e88b807288b70bc422d456d902a205c3eb87010e0a01cc98b856d210b236c98b87ab08ba11f4acc94e7122e421460c891f18354216842891f1ee233646708bfd18fe30dc652878f067a462a842ccd717f631f466f8ca3186a1e3c28995248f5b17ec88b47ab866a4d64af284bb23e6079c8ae8413295e0b041749085072115b646d87010e0a01cc40a88170ada19645bd855d0f5a57522b6c7010e0a01cc19a93592bda1dd434c847d2a31157636e817705820af401f852f064913ce66b8e4b19bd0a2e4009422841707d4145820b0b8618f49684325802a05d436e428b83ea082c2e1828b0e061c243d5850710123432145c4f304161eac145855d0b86134c36e8199003205e40df83250dfe515a192d49f0a0e4a342b687828517082c31e87ab0416170c0fa84f31bf6141c40494be83eb52e446595cd0f5637ec10585c30a0a13cca5c86dd0e061c3c582801903ea0a2c0bc81bf064a20a4add8b072b050c96ae687ab1bf6082c2e1850509e652e436e80190e1e0a2c0bc81bf011e02443818b0503ea0c946808d1f11560bacae74325a93e227488b95ba851757343d58dfb0416170c28284f329721b74582949f21de07d4222856f02ea54b441488950bda0054192828aaa5b57343d5820b0b8613cca5c8b05088a0fb438189070a0e15b487781f509b21f5c41188d70cb2104c67882e72b764fdc25b83932562239c5b68bb319ae2fecae88cccaa57335c5fd8ccd1cfe3062a5cd4b92b9a082c2e187ab0a0e141400c856d293e37ec279928d0dba1c14a9554b9ab9a082c2e187ab2972575c6fd84f3297f4a3438294bf00e552e610585c32b9a1eac28284f3251a1c146fd86dd0032141c2b6949f297254ae0bc81bf0f0552e610585c32b9a1eac279928d0e0a01cc6fd856f284657c410585c32b9a1eac6fd84f3251a1c14039856f0a0e15b4a4f86df03ea13643eb8823262e4d6497683352a0612dc1c9952b29720ef4a969554a97339844738c9117f633346518c19043a52e2af8c20b0b8657343d584f30a0e15b48778658a10b421413555ef96e6408aaf6c7050eea447688e8072abd72fb464e8c9f184e0914a3d55e98eee12eaaf3cbeb048a3092af2c33526b212ec25b81ef07d1578e2fd952eabc31e1c1fb55dfab9232e2aeec03f0076197aaedc3351a3e0bac9214235a6b20b1477b82352bab0cd49ac82f2a5a32004406850689e7082c2e184f32baa575c0fa95d90e061c143b5926500e61eac28295b1064e4b42aecc8cb2881575e409881f0a0d575646784f2aba70bac42555a9a6b2105aa32d46519914c467428513262152fe2b79422a8cb51945415453843a45627adcc3d17d231dc6118eb518a913ce7ad820b28a613ca8d6cb07097646b425b541d924e52fa842c30f2b513d6e10584f30e061c3c58295cd283a13442e181f5210a56fc19495bb11a63d6c2b685069eb72c1c25d84b71eb604f432e5085841613cc3818b050b8607d4add8b07066a12ec9519084aba30b7c61a44f3a8ae534410585c30ed650743a495cd03ea1eac98b84f30896237aa95d52b19d9573e25d95baab9b18f4105541d841607d42ae85c3283a0dc6367915d0e150a6e160841a8417082c269829b11960dc436a55c990a632f2ae0d57f183556fe3a78751002956c63a38749002955fe63f8c9317fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c14199870308ba4a4ca9e92430f554a4e996915d08261adc368855d0cb138e619f8217252638e45125685a2b638bab3fd67f2c4d5a0eb179681a6aa244a8d7cc73181e59dc27291aeaceb1174231846f18ce59d461a567b8e062c14386967aa35f2a0451291af0f5159fe1999657088a59a2b3ec3c51c922d1c006567ba22e4834302567998820cfc6055677988a0cfc6075675960e0f1450856738c0a3aaab38d59d16f63bea04fc09f01322e5c2898556acdf096c591566dac5e59ae19b83d1089612dab17c6012c5d05b60b69587155d4a4e2728a811b5a4a4a71bc6370c5e035471b5669858a48fc1618aaeaccf3534038844104560bcc16082bd2ccd291e4b58a47008a479ab33c6d90daa05d4a5f808d0b455996a89878103261b62ac3d20d1caf004c445955a94bb167c72b84d682f301b403886ff0f6e0dd4ac381792692559c52e42c3844a0b0c179558184560ccc036807107a2112cb2d96612b020da452e80e8acc7079c3bb9349116d59861ee965f83de12fab2ed5dd0212196ab2dc1e712c159662cb8d84a5bf56dc96f8010acaf167c90691a7064959560d18368aca7165c4255651a34e004ab27c16f0db1593638186030f02244c3bd819d0d5a1b640ba81f0ac2705dcadb8de508361d44165801094df180c3a286952c2629bc3c1888b03ce41aab25cd851dee165c9ac5649ac8208d2b23c8830a361ee2b22c3bd0711590ea7681c920d5590623f848120d529be44485f90a5229bab1fc489090e41aaaebc59f2bad58f69ac93389d970044765563ba6b23bc2b1cd48d11e631a493e93592c6f222c197847f259e12ea8aac8ff22a958d69b28b04ac5f082cb1751cb877a14a4292939b239558ce1218885173158c63019117290b01cc0f69484ac5f165c38085c4ac5b00dc01a87bcac573bdcb14d20d234e10640e48012ac4f2c149b456258e06180c48985710ef6067435686d90daa06fc2cb8b0703e13a7e2cb85c485d30ba474f562391ae2ff2b10c1ef15b9587e21f8912ac3b1ab4b0dc1bf032607c2b0cc6030d2a1deab0bca2b09d1585637f9150ac27180c34a8745222e544c3bd4fcb91063f2ab08c47d0825583e08a960d8a4a00fab05d3c117961a2c6365607a7360e2a385c6630e161dfc3bd81ed2adb18040395361987a19fc61f456d91a615b2986c7490db115b62b694d0a3df252451251cb968e473285fc799267941a6083803a8acf19842b3865a9dab30241cd8c248adb15b446d8815102e33b43eb8ed49f174bb45ef4ed597fe30741d88c8111b245fc64a456d91b615b239fd457123e544c3a28ab502da1b622b6c56d291a3e2c40a881700a21f5cb038cd719d62fec63e8c19189e10aca2b833f262e1cfc85f91cb1946144cab691ef13d6126c547960d075e2f6c0f78ed5122e191c307905a9dab0e4c2898ed50f7e03bc1399069029547be60c8c4f067e48345038acb28860ffc0ab82af108e21b4454888b123a41ac391848503ce074c3db878302161ad28e5cc19189e0cfc63e8bfb0e8a47ecb058bdb13ce27bc46c8043075e47bc6b98e011922510c069815702661b74077930ca17f30646278ceb08562fec906845d123624648e58ca32ada42fc1c983af17b607bc25e84b9065e0cd422c906b032e1d249b0556d8cce416a85fc513067e10ac5d98b6d164242fc52689e714660d7446c8c911ffa03349ba85af2ad9472e22e8c19067e2fec5d98b6d164248343a291fb2c162f6c4f689ef00860ebc4e88a911c0242f48e587bf047647bc2ab85ef27760e4483593f32a4116b61fa8a4b0b5947be340905aa3971424288850d0cb21984843866301de47bc4a6473f989e515c3ac8c19067e33ac2158bfb19ae2db4590948d241a1ae461a824508de0e5c7b589f513f227dc50a8a0515222b2c6b7835d28860ffc10980ad055e347c423886d23961efc48e81a90a261444286873f12aa29cab06c513146e27ac528833f08562ecc5b68b2106ba23646488ffd0cce183c2d780cd2ada26d2b05d1fb17b65826855905aac0f205440b87d728ae4c5c958891f17fa31fc1d8960311cd06be0dc81aeac0b30dcaa08d42ac071a2c339867f17ba329464987450dfe47cab00c42b067e0ffaaffc3b107722f020d7c1af026916b62aa85570b5a17caafec23b0711527e5fe8c5119b2527c61b9541152a0e9412289fd1ed5566639e891c9f17236c7c5559397ca0e9460f4f8b8fae15b440b881528ae3e2c6768bff190230741d8959311ce1a2c3398bdf23f6329aac9ccef190233b43eb931728ae564cacc874523e62f7c34595089f173e2cafe8ceb17fa31fc60d83b111ce1a2c3398bdd23f63292afec8d92bfd564eafe94570dfe58046768cef19023254ac9867f23f65422b00d5ff19d62ff463f8c1b19260ec44af55ff923e335c66f8bfb18fa30646278c9110f210ac19f95ff13362a342798e850a12328c3a291fb0cb219845ed866301de010c06983af026557fe50a91e32156183c5ed91fb194557f6a2b86ff1f1633b45ff8c8129c6257c64a4f8ba54e019c7b8949f123e2a5466c8bfd186e55047c54067a54e335c66f8bfb183230d462783971d4609142378066abf74d649d8553daa7a33b2afccc7f18da1bcc6394abd957a3532afbcc7f0a2632922b6c8d30ad957d620d831b02ea004aaf9d48b03a241aaaf8c59f09ae) (ReplayFast.packedGroup 6 0x15da22bd31705aa515c3a3891f0e9249f41978c930e8a329430786690ada333c66c87870e4608d4495962f2c72222c967895318a2115c4168c7f0a26296419f92b10896258222bc91f0fae208c8b1968d17f90b5611a856d12521f5c16a84572b7632e465d8c8722aa235c3c392b10db21b546dd8cbd10f242045bd8913087e1144b3b929d0cc23264acb9578a1031b643eb882317e20ec4489843f08a24a742b395749b77165c9d6445785aa08d422b86d90daa36ec5bd8913087e2c1c228929d0c0219847974dbb8db2235c3eb88230c0615c43bd81ef03ce198c34a8913295e12bc252838b25c52ae6227891288af0b5446b82350ada24ac62f8c610f0e36ec840882d1572244c22b819700152ae662b8c550cfe235c6028d4d2c9e41b436c891315721034205943722a7280c61050818fae208c3018f731d261dea713d62f00e6454c4894dbb91ae30146308c570fae01b448984450db21b5498a929d11fe0cfc385931910f21cfc62a8b7b0cc2316430790471d091cfe30185710ef606fc35681f08e17244c222806d0db24a7417583752c4a483442385391152222c33087810ef62ea40f286b485ab08d42b6891f28ae4c5c66c8ccf1926389ca468c5105aa1cfc6dd882318fe1c2c84093ff281e1804797878123e6079c252804f17ba0f4430083370fae082c2e288b70b1e164c93882a3044e2ad45a392e7186d4ffe27287870fae01cc22581ed18361e0419f94090bde50445ee91f319494206411870b18fe0cdc66c87d72cc22f7484081ed00e63da419b83d1096e4216300820b0b8a22dc755858f1139420619b90808e7f0b5448f856d262e515c11a962f06ea4214039882d03da59943bf88a90e7e454e0cb86d88e7f4c5c19b94572cc21ad4422873f0196561a16ac91f1c4e3144a46856d199e33643c38c93262e515c11a87d700e2454c6dd882318fe580c27282d50896306c19f940917ba47cc65293499e5e17bca0842d598fe0cd466c9661009e2f74a048c1b2cb60cd4038966b04565a3ca17848f05e6095c16a515380e215b466c9085105a31fcac096031836454c175934903ce57b43c0534986ea561c55a91fba692211a8a9c3352cc252e2842c5712c62079c444888b24f9389e48f8cd9262e515c11a8d4d1b76208c19b8c7f2c06389c84286011e5e1e04ace81e72baa163c55a88b724fa0b1c18c841323e610e47b48bdca10b593c0394e27a62e247ca2b8dbb104631fcb018337046a336421d96611a9a0cdc21d8e2717ba599c7b4d4091835389e16195d09b77247c2b6931728ae08d43eb882d17fa180c2b8877b03de198cb4542358ada24a43eb82350d9a1b3c713870d160a1c3c38188d72b7632e465d8c0f04160cd458392a31ed259dc6dd8823235a18140e88eab1ec136ee3c39155190e2fc410e83b11fbe2a34473866319e21a0c3a88bd122a632f48428e4b021e36ea8a9d57114ba454a7b4c41506f611fc7b0c01522a5389e11a86cd0e461b7c2b6891f0fae515c98b8cd9199e324c3a287470e921c04a89876b066a329493e866912c631fc41189531ec2527c2418e269ec3222c7b44953a6b211fc25d42358dbe15b449487d7046a3d8441689530e1a2c1438182d70666235cadd8685197232ec6438c73161a2e7c5ac8c0f160e1e1ca048bd107ba12dc25f81c323f632f443c93fb151a0fdc3dc8a03193214249ff8c2aa3f71c345838b0506661c0cb3d82c320764d2455949538ada3d8441682350dbe247c3eb9457262e2c945b88bb719b2333c63f8c93291a1c04a8983372c061e1c27282d72bae3384a4789530896306ca048bdd27f62a341fb8a03194a47ec61b495398fe59840278bdd2812306c1e8822b2d1e0da411d80c512a62ddaaebcc7f2c060cdca898c5119b21b7caeb8c1b067e50245ee966105d658a4652860f293958a634c92ed2bdb22a442355d7866e544c380966b0896258481d82c32cc62ad27b0c2350ada24a43eb88231ec21c34582870311ae56ec5f88cb91976321c8aa8c0f2cee082c19a8b070f0e08741d88fdf151a239c3318cf10d06575c32d8bd1021e42127efca81142a3f7c51255d7990e198c67886830cb6575c5e881091612561c01d4f61904608d448f87d728ae4c5c64987012a260cd47b0949f2c521ab43ba8bdd1e9e306c2258e429ec31c043018823123e1f5cb188889111649f40f38add0f062f743318f61090a57b47a7844b256108d62b68929123e08d44169691160a1c0c19988d72b761a1465c8cbb181e4fdc5018c2aad2315b44169457262e336463f87050e02544c19b960326b259840278bdd2812306cb3583d104565a3c23e847f06d209bc00b80e8ad1f0f4411582a2846b15b448f8929046a39841f687d710465a3c582870311ae56ec5f88cb91976321c8aa8b9f16b2303c19a93f7076242146158a8d05be0cf4512862511cd5a3e411891f0fae2ff4a2b9317192658a4331968d8d5a5a2e5ee96898772239ab14c60310462ff43eb92ed17ba0ee473742358ada08d441696290e1a2c14381935506660b14b2b82c3247e2acab14d457262e58bca89833726b20b141619657247e2ad211ac8232d121c34582870326aa235c16295bb2cae08d491f962915655a26a2b93170c0658bc382951323160b14444888b24fa05d424081e7282a074ab43d43512c6328a949c70d26aa)) (q (ReplayFast.packedGroup 6 0x42241c19435194654349ba860f09be146c51289b3151a2b245268b77123a41243afc4731f6d0e0e2b38b09021e2b6425f8383097515660bc8b0505ae08d466b856d199a23547b486df11ae4ac40228c4f067e23fc02e8c91120e20c490685590ebe20b463e96870cc22dec29c86dd2c86576a3afccc119221e1c5d98b21113e1f5c4118bfb043a159c6518cf12b4a183c27389b3149a394c43480d51f8d156619a8b0927e6559c94b404582f2244c11a8cd70ada05e4666878711aa3da481d8cdf10f223ec02e8cc111ae4ac46488bb316da2c843eb86df160a0b5c19a93f7186a42045fd882318fa139433c968727f64a4c51a8a8d159213cc5bb891d0a121444125872f0ebe19644c085590d6e25b40908044a1030cf447d8787043a0e5c751906f9fbe2a3281dc8d705324834b13967f0e1a59227b4c05d2b753d4e19f92c094bb4c040b782c3862210520bcc56d046a333466b9457262e33ac0bc82c30e461d146518a5d18fa4afc648945f0e921d1c835832f11161bfc10593a50c7e068442382eb282d297652e8f5295bf0cfc4d94a5d8c061d243a3906b065e115e44588b6858708d4675856d199a3d4c98b823528ae05e4b1782c303da079c039958705d6347c8fd8aae858708d466b856d199a515c98b8179058631f467584571922488c651962f26b22974ace86d916f629be0cb8f6894bb08d466b856d199a515c98b8179058631f467584571922488c651962f26b2313c2258c19067e20c44168337083a23cc3c38b6d16421f5c36f951305ae0bac1789629009e2f6c069806b149a294c52b8d73136635242f886150c2635a41ae821707260e644ac84bd054630d44ef84851a6e555c0ab8de4858733ac4798cd70f0e3d4cb0a8c912c5e4d642259631189e3064444888b067e29bc8358ca303ce183c2b88add13661b7c5ed8a4d1c3505e698b94570ada08d46668cd70fae0b0c0bc87230e8a1d1c3a48ca320d60cbc81d882d18fa5984289804f17b644ac52e8cdf10f24c4407780f9235230d252ec7490e8e41ac197966117b61d14651872314ba0bfc60c84bf09760f1422e8c3515be267a81dc7490e8e41ac37f8ceb0c061a843c282ff1ea536ee24184b685ff0cbc44592ce82f3515c161823519d64c5c2b68ccd2c2a20b47a983370dfe58bc17f86d91b7607b40bc80729b770cdc25f84bb078a0724a7c42c3846a33ac2b68ccd05863d4a1bec9fd06f90b0e11a8c9119d623cc98b94570ada333466b87872c5e0b0c39187450e8e1d24651906b257e183c197888b18fa4b3c41184bf0976254c5fd839308ba120c6278c35068a473a16ac9f506ed0b0ea2b962f046a324467588f3262e15b46668cd70f0e0b544168c7d0a0e0cdcb3084e52446013c5ed8ca30d020bfc62782c32b3a55ec36c8b7b02ae297460c80d31b7607b47b4d29d0cc136ee19f842b097e12ec1c9845d06ba41bca3f4a5d866e58bcb3689612cb634dc0f6968f00e50b0e19b82ff189e59845ed87d70dbe544c161836d183210ac069833f0c6e293452b8d6b0be229741ae8aaf0726598c25f436daa260cdc161966d12c25a3c81d966300790bfe17f83752cd24da217fd5132cae59a216ad62f2c6222ac444888b14de41ac65181e70c1e12fc25d8add07261174b20848517b6313c9048c34846b08d446a8235123e15b43eb9457262e336416a882d18fe580c17f8dbb0e461d143a38749194a49f47b4943919c2523c7429311152203bc56691a911ce24741b68c369ed31d243a3927d18fe580c19b962f1116112c9678c1b28122f741ee8e25a91612f26ddd317123e515c11a82d518fe580c37f8cd911ba306ca048bdd0edf1a9487a4457ac5e1edc9ac844b032e05e422c42ff923e4c5ca2b856d046a0b5441683372cc22f7463f960319b223747b442d58dfe1f5c41196150c061a845fe87450f0a32940f7954c846b24a42b687d7046a0b5439184570ede56ec65c8cbb190e455446b878725620a6465e88791226107421f9677188a29ac5f88823066e1a1463992a328122f441ee82ff08ba11bc25e8c2b038a3ecc3aa42ff98e613948aa87872cee29ac6228b59161a24745658ac90d222a3c50291af0f522e6450183ff138a085c17f824c94d708741d8835b13da279c6a489b325ee239a14cd20d1b76244c36d9093053255c42288ba88edf115c16a8723046a15b43eb88d70e8a1d1c3a490812562454c9738b070c02082c2e2859327fe1dbc4168a6b066e3aac45b92711bb238940f7956b11cd389619b9121097a0f7435a476f8e8a4ffc300820b0b8a164c6e787490e8e1c8c3eb88230ede38947088bea9c4b448435693ff0c02082c2e285930fae4d6c45b9085097a49c471292e2a6b7107419784a3095a00440098e2127125644ada476f8ede07bc9ad53ff8cc6540c0f79120a5cf08d44898456a5c7208c35683e8a2a758bc9d6508185aa1d243a3874508ae235c39182350ada24ac3eb8c5f18ae318462c92670cd24204a6e88232991420646b892b180a1f5cb41888b1226522c42382eb205238948a9445785aa1c8c2b6891f0fae515c98b8cd9199e324c3a287470e921e1c652927d0cd2183c1978457291e539c6d788230c0614245fe92e725c650bca4f93ff077a420425e542f8cd210e49ffce1118354b9e48f848308fe527a971c4bb21031dbc0f7804d03ea) (ReplayFast.packedGroup 6 0x389e55f88489ac705dc0464aff91fe3e222b8c3dd00961c0c0f786ad15e215c486687470e9247dca009296955f17f474f4aad808a5342538c8dd192529aeb2594b68ec309549e446fb80c229c437d475f873638c239fc2cd041d1c2e17895388c1b0eb45e045dd99aa4e1466344578d2a19621c1c77b0ac61962033caf71089017638085fd0ef501162b687d7008a336c6768cd100ba1c8c0338457104632042ee88d511ae502c60e860d0e9e1d449d088e728120e4c1c194e28d2310fc23f9243082918366408c9509ca336c3c38ca72422526c52d8a811ad20d5c47345dd80ce2354022806700ba33b43eb940b09e7235cabe88e688af0114676805d00ce2ffc3eb88d7183a0ec447388d52815019e03394568707120c7d98bde846b0f1423e838e82f302c406c4067808a019c4118c8119de0174391856d19a233b466d87d70e8a1d1c3a48ca7274219cc95f8c95262e239c1c988dd183a538c0bc94a52801019ea2b9317008a15b44168cef00ba1d1c3a4860327420cbc22b8b6a80bb15b40228cd119b61e1c67687d7046a019c46a88d7192a307402e8cc50cf60e0c4118337190213942798c53067e183436a86d905322deca558913160e11442dc929d116e19844368ca7204a1774289875b1b5d183646b8c1d18a60cfc640833711aa3254662867b0dbe2c1448894090c1a2f7c88b83dd142212fc75581e32742357444485e52956358c2ee44f391ae307421f891327ee10365018c3887070114676806711aa325402e8cc50cf6235c60e87d72a1501760228067046a235c60e88d5192a15b46688cdb0f0e33b43eb870300ba103420e843f160e52ac6298601067e1e041c18a6b03de2ffc5ef88232a0d019ea2b8067008a08d467686ff2c2a320446e8c1d02f21dbc5ef41798fae0ecc7944067a8ae05e40228c9500ce314c6778b5b046a15b46688cdb0f0e33b43eb84f31046320433f84e50d22307419f870b23e64d24653470b992a320433f95088d2301142b6823502f213cca2d962f2b02112c03981ed12c113ce64a8ced0fae20b45ff85710c0607bc1c184f282f3011464a806718a633bc5ad82350ada334466d878719da1f5c36f8179183a10ac19f8a6b17fe208c640867f09ca50245ef85dd28ae0cdca89966105d658a4a2d45dd992a329c812949c82f305e4a2b436d9faa4f944a54179808a019c11a856d0e02544c225833502f2208cb30804f06da516a0bcc2352a260cd4380844b008a32542b68ced0fae20b45ff8603070605e40f784f3ad122f7a0bccc9520a612fa033c04519de08d42b6806728ae011467782350ada05e4a89406796d63534033837526b25964556417996d610ec162965702f210621c1c6630d063e2a11ac04519da1f5c98b8383046a56ec46b957d11aa1b6464a81970e7e45fc64043839ed24c5a11ac7032b7505e6368817727d22ab2033cd4d06ea2ab4166962a808b15b411a8cd7199a05e4022838309e62c1c488820b00ce178c2ee85c480cf08d466b856d199a1e1c0bc89070706011427988d5160e244421f8c4f089a4ac419f829919be21e43858cc111fe16a4648872317662db459087d700ce20b463e8691123a11742378c35078a376496b966e8d2319e42728acb15921a4442b8e390f51019e11a8cd70ada33343c38179120e0e0c02284f311aa2c1c488843f189e1134958833f0532337c43c870b0416113c3eb88230bfe08e403385c50b261d7c5b18755113a4b5c25688b68ebf1d44835832f1d5622dc9388f592612022a385c8ff192212443918bb316da227c3ac87450e8e1d244a38ca327fe41ac568860f26ea0bd4512851b159225f42b3c473123913ce391841d0f0e1f5cadd8c6711ae1d143a387491832328c83584f3189e23fc231833f0ab24c6443c891d159627ac5478ae31d0a2fec4118c7c8ab3222c46a884719220abc30794a907fd13ce38193550c02082c75585c50da6106c1898307116d0e0e022841d02f215b411a8ccd19ae1f5c1c188d5089a10fc583844f08a24ac44888c91189e002c36a829911fe4a742c785b919be21e42798cc10ab231f45bd84e50cc2543c3b092488ab321e419f88ff19221e1c5d98b210fae208c2b38bfb286a328c678821d0c1e4dd451289b30a36146452d8a8d1592279c3248b77123a0d84055875e89e71f5c3c081ef03ce12bc25284b115fe41ac1c588b7002e019c18b932f10464f421c1c04502f208d466b856d2b76319c3818383189e23fc23188d5081a4c6443c88d71832313c19f870319ae1f5c36c86d5201a065c39f929d16f6281c63e8661151e3a14651440d8e16389a1c1cccd11ae30643818c67083a335c3c387d7088a4d542238d4d11aa41b400586d519225934557840d081605d42c7882d18fa004c12a9437041e139461a82110f5236ac741404582f208d47b480451226235c3eb870d160a1c3c38186cd0d9e0cd4951838309e63f1c835855900ce208cb3991ac9f8f07447fc4559a0d6120c25d84b7078e2b62279d5712be63fe48354383ac821052022c1791226011411a817919ae15b4666878711aa3da402e8cc111ae4ac46488bb316da2c843eb86df160a0b5c19a855919be0e0c4168c7d0cf25a1c9fd8a8d09e6142432c86610d6e04fc1ee84be8707335c66f88790dbe313c19f88ff198232443c38bb316421f5c4118bfb00ce))) (q (q (ReplayFast.packedGroup 6 0x32846748c8f244631ea0fad437155e01143eb882b24ca52bc35581f5254e0b547a585090ac61e0c0f78ae9166656546678bfd19de30dcaa095810f0e3ac2599cccb0f0e55d216ac1f5286e4a9ca578045155e499441586ab00ba521416b87d715d2530494f959519d251e45fc8ccb18661e1c1cb824508de2bfc16a41f5808a2abc41594af0d5649941e481f508ae4a047058525022a045c5998483239907d60228aaf105650dc93294af15d21aac02e948505ae1f5c0fa94c198a22c945b88bb719ce333c6498bfd19de3294a9a9581067e1e1c307948d15fe23245468ac90be258ccb23904d10be3e5c4b8891d0e7a25f20fac04515d22abc93283c9295e2d6c94f842b067e5654a1181f510561aac02e9485191e51e45fc8ccb0f0e23242f890ab17b207bcaf887830bee5302acec92119a1565e36c86d516f653a2acac92121714b3e5928bb719ce333c63f8ca52b024b3aac3c31504dd5606673887319dd55fe5928bb719ce333c6498c7f19de329443992ceaaf33ad45ee5575991e2fe46658c3317b2305caacc21d01a635b2aa6c787291a183c87b54c5992a329c52a8bdea98353041938e24a98320aca608b4329f6211c0f382eb097d52be557944086fb09141be54a9802653128bad1750f71529e2728c80a59f183c27286672bc22a34430885f259d529642e903b989a3284a3c8c7b28922f6461988f91d8240ec52d54818b2e1c0436a4ff980223fe2557c045119e2abc66c8045103e50dca4093d1232552066248c1308560cfc0228813198e207c63b8c8b09ca336c4108bf5193a464c9e48bd52a16249463053c9875e45a28c9ccdb124632ea557c045119e01144098aaf19a21e1c6778b5b18a6207c640882117fe1f5c64a919327a2409446894af1839464e0228813155e334440f8c81192a13943c38cef18a620845ff87d7198a1bcca1b8c1d067e10ac10e87631c2a56945ef8397194e412c61c4aaf808a233c0228813155e333c3c3881f18fe3144a4688210fae324ca408c93008a204c667881f18fe3144a4688210fae50dc60d9193067e183cabf8ca50d3e4f22a40d3d1194a183c4689193983654d419f94a8955f01144678045291a204c40f948127a224945578c5f18ae570c62c4aaf808a207c9e8882110262abc63a8c89188e2fcc64d860f294a2344a538c1117a60cfc8c954a5903e204c63a8c9b0a2620845f98c2d29ba11bc122837d17a52abe022881f27a22abc6208c3f244630f2557c7871042207c3eb94a511a2529ca648be918da2abc6038bc913ce0cfcad554c98f0e5324a86c5132446527c5808b93169a2fac6048bcb075e2c9c4f689e71522462448b95e0a94b1e1c410881f0fae5374a5294f9a9f238d63c3851324462fac61295e717960d1498983a31a5e38d2a85d4a729b90df676080f907460df45315509924a315a8c7c345231d541e4dc89b6a9f32fb46418c27179a13943408e8ca9cf2fac61295e7181213d4adc8bcaa9bb207c410805107c207bc35781530f0647dc0e69594a9932fb46418bcd18160cfc21594b9875e3852a57c33f043a52a64d98a7f1ad1529e1e4881f104201440f786af02a605543bf81070e0a03aaa52cbc917d231b46378c2301f2183c1a2824522da4b6aa4fc6670cea2f2aa4ec209007952060228821103e52043c3892317e231cc6438c452446326446893c925b259dc34f842b1c2a0ebc5e850f3a1e62fb29e4d3c90cb552060228813290150de4688044a86352046684e8d808611bc1d18e8c9fe3530c7308ff119a2326c9c2943124753fc65b58853193e32f47f8872b12c550d6643942f92463252967cdad259e3962a0eccd127ff249462f53fb89ca51aa9fbc01902314fa6afe9178a7cb556461f52cfa59e18ca9e8c6971c164f2632c8b7b0ba54e966538879193d4e4663c887919014e16a2e8cd0a6b7323443c8c94a693334c9c88cd8a6030bb417884baa5ef19a464752e791ae305a971d5c919854b3e0c686faa52718043808f2ea49318042255211872e3062904d0472625174e36a85d30db93df68248f7ca2bf03ec066915ea3f7281c2004fff9ffe328a8f9cc57180a39e45e351cf8bca168a8d7c5e90bca135c04651adaa26032c36a4a1f8182287c36e85bd0db145563c389b2a2a7070c0e68152a07751e481d8c32a257376461b50f5866212d2866c1c10715400e2cb9002a13331446498ca5186e183c1a289b29d6b324c6528e1b18352ea675a8cd6832706fc0c98ba8a11316f436e508591f25802836c6cf22b93ad675a8c34a0a7240c56f503b868a2892806c3b1164d2e9e64986691949027e5d3809f171d3fe6009801514cd3b8e7718c749fe3529c6704ee3998e3224a4d8c9a955f31b46378c070c1e2b7a556cc49188230f4a3b8e1690532fcc62f8eb51859209e0f687808ae30f7425e456d8b3e3fc21c1c109007501163eb856d008a20a44138aad145633b449f89410ae2235c5ef8383183a0ecc7718ca683bb06b40ee4a2b808a15b45158ccb124e3332515c0450ada20a44138aad155e33944978c67125a33045159098955f249c4a0941d0ae22f6446b8c1707661f5c46a8e6f191d28ae381820b155e4eb21c1c7030d2a0e0a4b7c96f14550e0e3a283828d131a243418c869f17231c73c4f8998060ecc5e24f69858a48fa74fc30f041a09ba71cc0ef02a5) (ReplayFast.packedGroup 6 0x51dc6018be5178a19ac5708b72884b536c1be9367079e0f341e180e92a1a109424a8cc7193a304c5fa8bd50c1e19ac19f8ae1279231dc26c86ab24411256a0e94db06fa0f0c1e780e92a1a0e4c0fa849515d22e948e34495a9b60df407486ab07860f3ca868393238e4b54602437d81d2536ca86839303ea0df46248c4728ee30ec60f8787092a1abc1ed83e310e2300c9538be52b5e30f224acc3b188231240fa8bc5092a2dce61e86ab1749125633584e50a2612547608be514b60f646d68def18050df6adc941d01d2536c1be8b7318b224946534b738f0e23e4a8681f50c1e2dcc1ed83e3254e28944fa8a8d10e23d6c3338f9c90e3180c56e877b028e45cc2be84d110e12dce3c388f9072607d45d292f92b86463c5b9955d254e0d141ec8e3518452e9630187830ef6067c0f88091174a22ea1bec78711f203a4a6d950d03ea1aac357837d18b224948c7437d8cc61aac47c86af2b861e1c1c98759231e2dccaae92a707b20df2aaec60f0f0e28944fa8a8d1a8a3e74611550d99163224aa683c925660f541ef83e1254e31b46bb94e727a2320aa6dc0e903ea23c433186ab0d2e1abc02794db187e311c5e29477187a543461d88d115d23c6c5708be4aa1b249462954db81d207d447886af0d56013c34b86630eb255744688ae91e36536c6458cc717aa327463b8bf529f3183c570c3af15c1536e215833f11f2198c6d08b1116ba2e8c6448da717a631d46688bf30a261fa41d790ab14aa279c36f8d7323121b6448d94da9b4310ac19f88f90cc635dc8b795ab29f2329ca648da0a9f31e1c30789b3144a279c54690ab1f3a2fa28b7cd7718da320ca868c9486fb0df447c87871aee463ca7c8c6d1b422f246118be90c1e0d1423780f9074645ba78dc33705560ab4104932f1e3612fa1becc891b4e30b45e98c7519a22fcc307846f0a260df2ae1cbc3068a56aaaaed55d01d1463e8128c81194e2f7c61c8513231d55760fa88f10d5e1a5c355866311a22ba4a0e955d2b7331844928cdaaabb0cfc47c87872a9a471cad583ab18b2557462a55ab8f0e2f245e6955d8c1e411e8238f9ca38f0cfc212955d18b22f1c8e38c54aabb1e1c19f88f92aba034c1ae89e713662494812555d924a2f7aaa6d50919294876108921ca8230e541cc8bc6a51f2174a3c4d59927a577a074c0e928813506358804b251a4a3c2bf4767868a28944fa876681d351a4ae888d101d20e4c1ef83c907c2464c6a08cc3197231146628c0f17e230ac9958b2708de375c7b54d41a54e35046ac865b24c7451c36c4d598d3657b26a0d5ab2b721bccae140e9aba2234424881f511e2198c6ac80e919862c345ac8b9f1972321c6228cbb198a35446078c992cee10ac3c3860f15fe26cc4cd8a5b151a29344f38d410df21bdc7ce95f90d622f44aae80d31a4242ac1b08bf10422087c50c8337055a25cc07980411362077c0974f9d8f0e13943ee95e11f3a50426a0cc0f1c36488c6a040e9aba2356407491929ab307d4478869b0db21b54acb8b7b0cc2045c94e8f2b09064a5c2f285d9116106561cc8d5881d307d447886632ba223444708ae90db203a4ac59263067e55343588eef032a2dc45db9341192633bc5ee87870dea183ca4680d315fe26cc52d8a4d13ce49646f780f3143239e46f983af066e2ff2aa6d2632bf2144c0ca9341192633bca258787291a4dd20cac6f32b5503a657488f111c203a4ad5819518a24d046778ca52af20cfcaa6419595d22d6c4918c5319a2329c8128bdf067e1e1c87b8e1a81d32ba433188e10d6256ac0749627268103a65ad892318a633448128c81067e589205fc0bf032a03a2ae8d5d128d158ae62a8bc701a601aab13cca52896258c63f55d195d2234436f88e103ea589c1c983df07920f8447691932ba21964284962b1972321c5f88bd12ab230aab15d2a72b5658aca46892326822ff4a9a96050f0e1f7cb17cfdf13e958ae6688bff17be30e4aacc7870fbe5562ae8d2a72b86330c64395d11889589e4789601066e464cb1386410d361a7cb148ae911a20cfcae0842b2c5632e46438da117e22f443c394b8ac570cfcae095ed12462ffc1d78bdeac4f1b7cb13962998a631444918c44ac4f2ba419f9627198632e46438cc51aa232645f8842b0f0e183c91188c918e617c435890ab17a1589e4688ae9067e198cad5962719de33448128bff16b610ac3c388c90fbe17c455786b12a2d589e46888e1291a248c9a08ca528961e1c3078963136e31fc6df86b12af158963c384e52ae9585665c8c87198a303c5f88cbd1856580e3ef9080ac0358040d2819f097d580639095fd8b8222eaaf9c42b1c2957b6ae095ab2bae576e4918c52abaf248cada92d919a22ffc8218c80aba332645e8842b14a9570e95395ab2b72570ca3b8c0324b636cc5e255b999de3294aa095b8ab874b6449195b518722ffc1cb94c4a327464c66c55b9a54e2c945b88bb7199e33bc61b8bfd2896306c3c3948d072e3562adac42b25b156aea178c92ab4b3c4c0a5559d8fd22fcaabfc115238155d687b862e955f30746408bff204a3aba2eec34f15d107d602288cb008a23340fa8aaf0bb907d602288cd03e952be1cb83af1785521694b8011033550de3c791cda08e0fda0fac045119e01140fa8825155e1f5c35c94af0eb24f44abf82d51d63567466542d590ba)) (q (ReplayFast.packedGroup 6 0x3344a8856b149a02944ba82d700e646b40b6456b9ae6016c9e8891b2931017e3338cdf199a483444f86b911a633ac215833f0c1e2db45d98b212a260b5c19a88b3111641ac7a68c3500be2934052812e80bf35cc02d8ec50c9602cc4a88aa52a9e017c433449d97b6034c855835d06c22fec1c98211066e1ec415688bb0ad6013a097c6df2a2618c482482d71a39025e0748097199a234c0748ceb29a203a46488c4f067e328c30788f9144a296c4648a0d1366279c526842b012e3334807928f19ae07d40978ced093a1e945ed962118fa526448d8ff38db2055c9e847a581a6430c9298360893b33b49068c91189e0cfc3078a2514b626b454889b3149a2ecc59086df2a26386c19a8bdb11665884436888b18fa41ac28986670a1e06a43e08e5920923d3426d8d09186904be947900f01d23244627833f1946183c47c8a2514b6232450689b3149a025c6668cd716da2ecc5908cdf19da04bc24e8bdb03de58843bf878118fa4a4c33185fb0a265264287864b12361cf49e8908502ae02cc15b82b50dae26042d184c112a112764858e1a825f4a3c80780e91922328c0fa834f0dbe544c70d833517b63cfc45981ef2c422274a87831909b212ec17887b0812f403c94780e9189e0cfc6518c9119ae07d404b8703025e3fcca4093ac825f1c0c24e842518fa180c3c08913096222ea04bc799067e335c67588f9085650846488ca30c1e289452d89ad152226cc4cc89e7149a109463e96210c062f6ca8180d32156430c70d835d06c22fec27386df0df20e4c10887a5012e0cdc3c080f3055a0754020812ea01f03a466b950d120e49b4947950d01d2319c6518c9103ea403c6278cd72aba33944978cecaae71ab40f2877eaabb1c0c20f833f0c1e127421289b318fa279c3018e0f0ef61ab45ed555389f201caaa7c9a713b641dcaab4d618d5a180c6b0550d81d24c5aa7dc9a920ed4a3e0748cd7251e4ae63c38ccd11a6515a947c0e919e233046488c4f19ae53ec947889f125a24fa947ccc1067e328c307945725725434469849d149a2b246668ced2b123dfc9ba851b2a5a21a64838ce516da2ecc590928f10d154b606a86f50c6121a67cb8061123a2aa443c8868aa330354318550d95fe33b2a7dc0e92b751bc633286f09f971f7c7e5476791fe1d9aa04c67f2811453694b914c9a730cf469c5419802e55fa9b5c7dd2bc1110e308936a8513110c1444df786f203f407d9418805737dc01546f187321bc205dd02b01753eb64808faca9cf1f74a7352df82ee4b7a348c32b0d2116be33385aea29b2c8c8a6546b8f3251aa6f5c3af1bd5037e3ef80de88c3235c23054dda9ba2d2aa7cc09d2a59528623f94a0a9b70054a7d52158fd24852a62c7df2c655296387964e95c31a0457054078f1e501aa4dc68b28114db61e0936ca6d723dc9b541db8cfa076a71ec33d1c795266333949aa8ff0cc4b47541d8f265462a00c33f2aa54f4647c947ea4570f14a0050fb8d3243ea336c66d24554aae30192aa9657099c595530b87da57ba16ac49105a933ee1a78cfaa5ab2384aa752c98bce52625c3c093261506fe0df8b86a5730cfc24e89b2a51f0b5c42b8b050532337a24ec8ff19d9025e24e8bb316da2c841088217043a087c5fd897312e20cdc4a592750a322f6c3de87b90c9603dc04b527587ba49d2936c787268149ae4698c4690fb21f4125947a81d3232c07452218cb64b2433051c7aae630ba8c7c69b0cb6583c32c509fa98a307284cd6151975411e45d8f3f0c0940ee1ae905313cd3ec66e5816481d323340744f9d856e38ba7add271055538fe30d8e3e9d6314249364e35aad216cc37d4d3981a60e6469c4def9246321a6b6c6af16652dce35783db11e12cce1f188f085ab50441cf8bc081d307d407482d519b2324c667878716663d2c34b850916e62d2c46888f117ba2ba41e483df01a630dc5fe9535174b1f7c6b64b738d2e196c0fa926527a20f0e30183c311e12cce16a8ccf1926336462880e90eb207d435c8ca5166633bca468b7318fe1f749678425067e2ba25b9ccef291a333c3c38c5125661aac67388f10fb20e4c1e483d507be426460d94c117fa279c7d84b3385aa324c62880e903ea33bca469265194a333c66c837d18fe109419f887191a2306a212c6670c1e1e1c823437d8d5623c44388ba485ab03a40fa837d05aa3d2c34b8509084a2d2c46888f107920f7cad98eb12b2a2fe43ef8b3285ab0df4758837d253e0df416a926a96971abc1f088f0892b0d14215839922d10b56074842506fa07d424a83c911e21aac16a44958f0e03a4212837d03ea12545a588f107c2565481d4b4b8f0e1abca5244958f0e23e4074842506fa07d435588f107260f541ef92a7251e4ae446495950be22c9c5fc4425a4ca0df607481f529b60e4ca86837d07924acc1ea83df07c24f449538425188e30b464d8c1117a631d407c842b0a8510969538275013e3104a3b8c0317ca2f1461e92f915c109d664e92f90849027e3c3809f18de302caf98bec813f1e1c47c8d790c1e4be44d98a252b5629fc4f38a3314b62a34aae886304ea2d2c04f90d1093a3e742358be9213e301a212cc9d18262fd45ea94f918ed0df6a6d80e903ea0df434b865b27a2180c1e1c8710f061dec0cf81c103e10df607494db2a1a07d41be83c3079a0f3c2128c471882) (ReplayFast.packedGroup 6 0x28ac19f8ca30c1e335c5b68bb316421c8c1a78aff1366232452d8a8d159229fca4c8c7d185e234c666886919ca33cc4398a7915862184b23891d04761464843845d08de30d46ec83912a562fec07784e7217a02ea434c7490e8e21a48354c2f99da1d243a3906b0e4653443078aff14b6526463e8869865e37122acc09f00be06543a4874720d6313c6488ca30c1e335c39185590f0e333446993168ab333b46338463083e23fc19f8aff1592247498b892f10f233942ac8cde832b027c66b92b9013e33c46608c4f067e3244651860f19ae017c391819519da23fc57f89b726ea2b246df945110d224b46724869920e183ca96851b11fe227c9a08f7f10d10656add809f80be065404f8c2f18921e1c0974c2f8e8e1d2439193e911963ba466c842b185e335442e93f0985f49a464e8c8b0e460d3c57d832f17aa395461783c9119a120c73082ff09793ba646588c5069e1e1c77494812a9e56544668787299156561a78afb119a013c1a78ccf193631d45e9842b2932296c50a90ab2bc22fcaaa7c34f0f6a2334a64cccf298324846654ee187be3b82a40c787209d4fa646593e919b631844928cd8a7d31e1c82788cd27d1365e6cb9498a7d34ffc667409f80be06543a38749013e336c9f49481191632743078c4919b623fc19f89b71b7e0d3cad98afb0f6a2f5463b90c309ca4fc64668cc6a7d33184492948096672084599409f80be06543a387490e46027c62993f1119630fc98d947718820d3ca4694c1187a144c3339375254e0f24241838b071203bc12d93e90fd22f92a60cc51069e1ed40b653f198a648ce46590fd98762494628409f9196027a6d0c6ab22c5027e19f805f032a1d1c3a48723069e4fc4774809f194a33bc30788ff136e28944dc8ac9293231fc35587b519ce560448e95410792233447893410fae209443094c08f6b2bec40f95d0813f0d3c3a487470e464fc4774833f0d7223e404f92bf0c1e26dc4dc94990f6a48cc63d47b591f20cfc95f860f135a2a444648a0d1366279c53f89b7137210ac3558da10fae206441287b52c5a56545d78ce917f2332cb23821d10ca218c3d48361209a25c47cb862b1b9643f42004da19696368447852bf994e24846505233924232026d0c34f07be0f2491989212bdd027e47c834f27e23ba419f8afb013e1f5c4098821103e3684af68c9a9b4323e4215833f069e368465394c918dd368630792bf13662f245f489e72155027e47c833f2ba2027caf6954e813f013c19f8759069e1e6478d8da111e20e4c1e4809eabdf40946f39516abdb183c97c89b71372233477155d18d56180c573916f809a474a57dcb4b03de0f84357950d104201448fb815502a6041c94b80eb065e120c57d4ee999262a947748c951242323c19787992ba257b43cc8c951242323c02795e122dd57b65a581ef07c21abc41084bd00a2120c8fb55e190423c6e1ef8f1b15cd5746197881f1da6222c9e653f1a8624fc465395b998b2249465253f18c1e4994adc95d118d233bc66788ff08c62bfc52d8ac92932247463f886d291e180c9f855d1a09e249481b55b9a4ca183c19f95b92ba231a467788ff15fe26cc52d89e729322b8c63f8f1717f95746307833f11f24afcad589b313ce574449289f118a957466358c8115c63c5c5ff55b9a4ca183c19f95b918d233bc5ee841f11fe570e6f38e0eab73183c19f842b11f24afc4d989e72b5e249462a8bc70d56034c1ae8393207d56be6358e0f17bd56ae9d0892524cd562e674885d209d27c640f860313e155fe62f8e0f17a5025e1968096a863315c64a8925192506560ca88cb23261e1c46588cd28613c661ef83371e821d540e88f18a86350c4667555d9196562aaa7c8cd1935543e0088015002623345334195832a32ec66d88cb12463362a40c8cb19b1065602f819509394a4e465816d18a10656aec88cb032a58a20fad5db188906564658723032a5204a8694c325260cfca878cef03ea31faa87c60f067e23e452c85131902248c639550d87c21ac481f5481919646b20cac8cb0e4646b40ca9293119a509c19f87230c1e52045ac8b9f17a233146618cb901a623fc57f842b119226cc52d85f1149a40041b090c31c3603cc37c8a18a903183c4669427067e0d3c3919481176e2dc46778bdd199e23fc9ba8aff119226cc2898a5b0be2293463f92592ad254b440f80f3143239e496583af0eaa4bc45fe54818c1e0cfc37988f91366248c52694219c362f7a0cad427032a4a4e6538c99251f248c6524195832a2f446618c2b085639520cac33f251e2c945db8b7119de2f74aa08c3711fe0652947c60f067e23e4512892314b649b65ef8e5f187146b6a1a8c92954b004400a8aa4a01f03bc52d90009a3b004400a8013152d2a960098aba8ad7232c628449d919651a20fac51311fe4dd20b6c8cd253d04be4668c46812f2084459405f83ea03a466b928f201e025c3c38ccd11a653443c38ccd0f1e234c67587930f2222f46518c910c1e313c5b68bb3164233b402f89e713de36fc0b6962118fa199c2b580a502ae04bc36c416d9ae610ac6518bdb1c361b7c36c8157246215ac76293d118fa30d422e860307161e0425988ba80bf337c6668c4f11a633ac215833f194632443078b6d17662c8424e962118fa4a4c289866700be0dd436c84ff02ae1ec4108904d06c2)))) (q (q (q (ReplayFast.packedGroup 6 0x33445b38397043a0cf48374a9796322d945d58d2494fb2c445ae8ba31a4929d600588cd04aa003446883ed119658c4af64a659e0a418244dc03f00761982005c8cb001a12740ca800b0d3629d4a86889b0e9e1d44adf8a652ca22c6a44dc65b25024b8c8a3889b0f56005c240811894eb065400588cb04aa127453a874f0ea22334a6d847f0596594cb1e4a758d36196432d85290a4a226c166941511a2233491d94da847308e47ac489babba02f4b09847f25bd002e4658255001a12740ca88cd1136002c3a787512b7e29944689651128b531c34f894494cb1d443a7961308fe00424a2cabb14ca2a5c5338ab7156629d4af98a7c80170654acb92a11bca251400d82cd233e483411c8539041e53a4136800b058525160ca8d410b2e5654b2b803e9137232c466849d032a2514465889a9a8306548c7959684ab23440ca849d11960f7c00688cd1a821d3c3a892212be21a6c412903f112a536c23f832b293a520416382552be9520677a817722ba106c11b9480a93b012c93a82ab157e0824a4e55f187be508c573833710421a7c02782ab055a34dc591830f04aa52769978412a44306546a087510e9e233424e88cb07be488434d903f29b611fcb1e859728f948860ca8d410ea21d3c466849d11960f7c4a28ae7066e2084adf869f009e0aac1568d372c2652724a2c7510e9e536cb19847f128935064668195093a232c1ef800d1a82565c91096269a8323340ca849d11960f7c006869b104a4a0481f865b1a82451c3d5848108fe536a910c195093a232c1ef800d2b2e57c444dc8cd093a48841668d852c96211c2ce847f11355926061843d01d9590e60d8c37067a306c61b8bdd2c730e6473c5633a9b611fc16596131a3e52dab13d4232be30cdc4109600a5130244047817501120c9416885bd2b5148860ca928d093a57c4a5b8de5ac2605dc240847f1bca48928c7c72102de1b74910859f00750036468849d08fa06541e48a3b022e0e247d9800d0e9e5644184830f2511003624e847d001a232c46683c90712065451d81171f66589c8c795c12c632dacb14c9232bbd463e34d918f250242340095627ac7a165c6c28ecca513106c77784bc801b065424e83c91476045c23e8b4707124a241ce8e49164600342cc852f0dba1b540b788cb0e4217042e185ed15b6225419b8821117536ce08783cf1b663ecab0ac32d2c1f096c155534399b2333c3c3934285870b0c20c55bf8b3e56fc44591b4abf322ec458830d067157ce19e8762ab83324c5ee95c11836333c5fe8c7f2bdf231c57055ed9926333c63f84e52899578666288cb247233baae8c117252d3bd658d81191de95656a7486dca6871f746b45289879a0e749a1928880b3333c63f8ce10fba35a402c8b76a6870f341ce9342aa9f2f5c4298bd2a9f3196432d92e30a5253e2343c68718da19f45e446878cf21a1c5e5528f8cb2196c5bd928e8c1315f42bd85bf0c1154ae4659264a9f3451c952c6dd254a1b62a70c8cb29932334a115349879a3b929a1c74f0ea2194c59189c8a5131d3c3a894e0873b121c9444395872a0e745f04e31872a38c2971c6590cb61354947d1470db948eeaf29539237f0bc411c4f7f8cb22dec36a4db39a6e0e325b1c03b007a0e32531c4bd096e06740f94195832a326465388cb251d0bee87b8e08832b234446688cb1b664d246d9849d2bb2232c46688e1032a0fb417d91ad25c63ad453142fb919646b44708195093a57646d98b631196233417d8cb919863dfc6394b6388fa0f241c583892a1a48c43d5841b22ba2d8c74042fb91c2065424e847d07920e2c0778389047657644658db3119a39848df82fb1d6b248c5b542fb893a5764470819508fa0f241c580ef071208ec6d988cb113e23342488ccf19de338492c948f14b6297c6d68a9128f64dac3ef8c7f26862ff4a868eb51e3248c417d51bf8cca183c3eb881f22f2144c63f8923190136ce46591ad11c2065424e95d9119a227c46591bf2326532457484910c1e36cc6938b59197233146618c2b17e24cac3c3833d043a1f7c1cb8a25139e27d4546923a9b67183c4708195093a576446688cb237e464ca648ae907da199453186f31e7a1e1c4918db2a993232c19b882107be3c64b00920d26d21b64038806d087605d48d388bb097e2c8c302927303e548eea62886504fe0ddcb23847729f136ce5ff8c39043a1f7c1cb833d155e36cca868bde9e7b248c6684a638cca306c6678b2528961e1c531950d18fe13943ee944d24760cdc4108f3ca37f1274470819508fa0f241c4838b2c7a01bc0389659282e3b349f988211e3246fa531cbb7186e2f74378c33d0c1e478452d8a63142a268437852e3a5c632e28cfc2cd234e211c444801302ea1064b2c919e9ccb183c7325481861e0a9278ac8191e2925be8ae82d089d701244b784eaa7e30cf44da53e9806e00cc01a9178a573167c192528790ca25d27f8c37b22ba4a1c0614f7f8fba3fc2774d3a1234e516a6e2c08f02ea1b6436e85bd1e924a84390841903464b7c6e285a300360b426e2c59f059a0222515c6af23ed262647c88ff19dd06560ca805f28b230622acc2ad05520c24137419580be2ba205dc98901ad017e02f809f1922335c62781950e921d1c8358ced1456156405d87870f1e333466f88d329a230be1978869911622ca05dcced11fe) (ReplayFast.packedGroup 6 0x2c02c88cb119a234478d83df0f5605bc14e935900e60cc425b429da6d2508a04bc00b08fa0f2451d8389053a025c3a387492b21025e1e4847d001637ec04b81ef0d5a01741cad35909710a761878309083612f40f79230812f0f2423e800b119a23443d58dfb1e262d2c0f786af2a1642640aa405991a2002ca9580590e8e1d241ca80970d56207c30188f123a6488414e83e5028e36848369512812f0e5400580590e921d1c391952b07da233446888cb012e57b43118ee8812f0e5400580590e921d1ca9588d11196565c0279193012e208446888cb13910e5600580590e8e54ac1ca86ab103e180c478936723a50e5600580590e8e1d2413087232a562334465930d1af2469c730948d16d6232c4668d790c4d09861ce853c80b354ac1f688cd11a2232c005839504c201644348a659af257b45b594152a1121a602c800b119a54ac13088cb072a50e44688ae911c22084acb804f10d2299422e956294cb565c41088d111961eac0ba89c9232617ec8e149c9865a48ec4594869a682497c63f8ca519b2324c19e84248a774e4463b4059aa56002c466826100b217ec4e48d79072a398446891ad0dbe4e64005952b119a098402c89c911c2232c46883951cc235e42fd91ad0dbe571c9a08c7f194a324ca9a84e50c1e0df63338a8284c3207c1be4059919623341ca800b10d23d9424395b70f5654ac29d80591bf6586c91888ed0f061dfc1c886010da2098428384d7007901664e488cd1af2232c1ca800b10d23d942438e61079e42348e0838901de08ec02c8cdb192a329c81293f5241e320202cc8cd119623444708059270229946bc8e611ed24fec53f8d6b292a35ec3dd851327493da664d8cc70c1e199c90740599cc24d0466c8c932a6a01624e4c00b10d254ac4668821073a565c1be853d0bf63da40bb961b24621e044e487012a26095c2838333235e22e27b4c6d90dba544c1998afc9bf71eac918838a8a7b4a5c7b44395aa560fb446688d11196002c9069369296e5554162856f1a3e469c6fd853d25565614acb95ed2b8a0e52acbc8211ad9561690691930eb21ae458c845d085a558eae28e34a96f2334468800b234e21a400a9297164614f42828f69071a4aac1e792e2873b0f341ce4de5a6d21eacadb816f2672379422d95e5296d4da6038870126d14fce9f98848a2df1aac7708b4b22dd54be2fe877126b2463c52e8072a9f32afc039923d2b0a52dca7c94daa5fb4d4472a8ef517b90a7640f829d1175488657b92fd091938d664a8ca718d630e460e8bdf086234e2216cca519262c946778bb718d230dc60d8bdd2442267c335842f085a27d46d68e352af148866348465244153e62fb8523297e54baa6ecc5918422f1ca40c60f23c142063a48b1893e72a9471093891a3a49a45c190e11d9603e433580d30732010c19e824513e535e66bc948118e909d6730908129ba09d49fd8a7f1ad60fdcaf554e7a8ba21e413a54dd9936183ca6e4ab399b6329c6408c1d0a262acaa6ecc9b198e3044a6e8c2ca98f3094604833d298d537619e91cca83f507c6645081a102301aa63cc83191631b4a738c88a10331dc6118c7918ea42045f4549da9ba1d245154f1b90423c6c6b6804ea91b32946498cd919de31fca4794caa90356746635415a7fe24946308be7180a318c8408c20a73332549fa8aaf19a10e5666d8c95190231ac6688c39183a2ffc2188395067a410a8d6d1ad0d5e1dea9adc60f23994c363a387492b5649f2967cca51926333c63f8c1b17fa4b3c5ee52e39c423b2c7fc93891a3a2a945c192cf8c1e2b8295cd2a900e54a6ea8995d4a477023c049831324e2106c20982a702de116a910cca51926306c69c8bdc812f2bdc04b51f7992a329c61c8c1d1caa2f7a8e1cd6d235a544c1998f3ea35b1e04b0d86d8a33f353416382bd2baa022a8c9d26724fa4e2455293a121c2388453b8b82a31f0c9c4a950a596960f840f786af23ee426641582a1097941be1ef956294570f840f78a2a9ed30f344e48d3707153d6e4f38e829e7b0f840f786af029d35de380951326b25474a898f691dee35da535cd4d06ea29aa782c33d23853bd68528bd89d533534abd93691aee004ca9c82f12bc937962cf83750ade544a6bbd4b70b3e0dd43808507108a2b6c8d7853a9a835474a114b6599b2333c94d92cf19b12c6653181752b6e50940444a63811e024495c486982ea12248ae9513261906560488dc480170654470849d001603a43a7875111962ba446888cd16ca1a6caec881f14c62b9c58c8cef27420cbc4348b6a963346b48c98d4126822ff43ef8b189a83248c84c8c2f1ec12eae19788b296cb23344688ae91196065400580e90ea21d3c24e88e12bb2298c53a9193235a2d946bb8cb91e7a4d025b2cea916ca314c6628bff19de30e41cb95d696cb3aa458c8923188a30ac5f88c73197256d41cb9042963352347549341186e2ff4a9a8787072e58bcb024a7587be2b9c19b88210d3e22cc0278f5a94c70f246d9800d04ab2c8c9cc423981a60d82006c32f0906298a005c49d032a003412a88cb001629d434d8b190e9e1d4446888cd2846543440f804d16ca3bd400982c708fe0cbc209843b047222ca5b2c7510e9e00640bb801124f20b0c32b96489633065453a869b1196002c006849d29f25434a644ab7a6b6322a559cbff1872)) (q (ReplayFast.packedGroup 6 0x10b400582c7100e03a431381950f6a1b7c30388cb11a21ae43e5809f0fa2223c0ba88cd28721d6420a8ae908ba12241349597081e38d49a7892518ae317c6318c210c1e58ac3c4833d21ed10b600582c7100e03a4313819513e64a6c30388cb11a21d6435c82ef1166223c00a8325119a05d426a87ab0fa2117424482692b2e10b4ae38e348c4f221cac14607a7863d2a163c2c729c1103e6778c3718d2119421642c781d2002c20782c7101a232c30388e92652070c1ce460796320e72207c00b058e203440080e911964da4303840f0c4e48dc00846278c4e224ca6d46279d4e2c4a207d55500da2344465808f14c6420404492df038603b43578782858f03a4465800b058e4204240952a858f2264313419582ee06546a640e9801603a440382c71136005c00d8ddd081e0244446897f00ce2b5c3e5825904ca08349bd8051091a047c46888b90956129c25188f1083256943594afb8f9222d2559c06f1e61299666186651949226e00580e9100e103c44680970f961b742988d62881f03a446582c70016201c20747218b3a226a074c8cb01d21c84a64489b9122359a390cf03001506568448e8e81d30b1c0748195090211fc00941959196002c3908801284603a4465800b032a0e72390c2c71196002c207c899090206564688dc481d30b1c0058195090211fc44c80e929b10656465800b032a2004a1180e98016203440088cb058e1c840ba8177081e347c07447218016203440088cb058e1b7436c85bd0b3e1c84a4581a325be0224074c89b01d1065646582c70016226446881949133027c69b8d5d0f99157618c8898858f0b1c00588070aba22343e585db1161157600588070aba299446595b70016201c31389f30f6a4a84944801514d70cbc44788b28abb002c403855d14cb3774aa580128abb232cadb800b100e189c4f987b50aba135419286dd111e05bc3e687210612170445a49f3807a00fc3e847b58daa1b640ba809f09aa00fa2aec8cb2542002c40387d10f96223c93882d102ea23447a48416858f002c16388cb2b6e15743da80910a6a1964330869f02320f241c488cd11d2099494691af0f951ed6465855d119a508c3da800a8abb002c465855d10d3233443449c98a62342a2aec55d29c123ae1ef825d06560a922aec00b119656dc58c88eb0c4e48dc406855c91d7232c4008626912b3e1c667445ba896329461b8bdd1caa306a163c00b119a0b1c22d88cb2b6e4a3447580910a6a3c0c32c8661112a1a7c08c88e91c9d23ae00582c7119656dc466928d08b61ed444a88d11b8a3d2494894d8912b4a84a8f93c309ae16f439090bb16051ed6adb8b19246e14f600a80131135116e6a686d50db2116c29a87b50bca53a4728889a88b7353436c88d1119605bc0ba889529b2467c209845b29224f0c32c88e90a79225636c816f02ea1b546a683750b2e226c99c845b29210b1e16388cd0016232c434cf0328451ed60498091297e1b52311cc11067a30b21e1cc95190230745ff8bdf15c23342163c00b11962344adb8dc50c4620341e18f490c4e104ca6c853d058e3fda311c8cb119a188a1e1c8cb0785189eadb8b19246e0054009803f04e9188ea1195b7119a002c58c92370abb0054074453d8fa21f2c18b889887872334a1195b7119a002c58c837501d2203413a803f073b3d44449801284eb4ef43be40e98a6e1df44499186813f1f4493887ca80b3203c29b8d6500b1025e2f285e10f95019e3e685e90fa10176a66884a80b314dc01e87d08017002c4708ae900b2027c3a280e880b3233446888cb001601643a286971e96196c13a8067012e4a04959805d252e11fc1ce40978e8a196c13a8f7f16f61c04a8993590aba104c23e847f251e48940f785db0f05019e00580590e8a1a5c32d88cd00ce025c40f83c2812f01640058745119a2344465809728465474aaa40978e8a025a13ac175039a1eaa033c05900161d147a586970cb60fb446688d111963dfc5bd95130dba15740ba8275251e019cacb93f314c90a76ae38b6a80cf1b740ba942300ce379213ac00b00b21d147a58b7b0dba05d434b8f7f2a26157438285090cb6233457488cb209607c413a93f30f0639842f785fb244a09842438d790826107414e954d1cc2571c6408c6b19a22ffc5ef83a92bde385214ecc7f19b233bc649948f17fa2f74021868122e909d600580590e8a3d2c5bd86dd02ea233446582751aba2114a11427591961d1446688d1012f3794a114059919a234457488cb00161ae402c8097053a1c8c3a3874904ea1aac3da8edf27be536ca97916f11d6528420e93590e021e140f792fc84eb23344688ae9119609d423f94db1ff24e249d0926921c2347493e8aa515f6183c97c88f307cb144c6f0427587da23344688ae911960f9478d8afb2bda4b8c8d3827487cb1d6476f8b6527be536c85293511dea395420e841320de0b2c13a429d80b2002c46688d111960a7435592b300ba0e74240847f29b617dc3bd8d412a250e769ac87ab2b6e0f94209817502de2254a7c429d80b2025c1f688cd11a22ba4465800b053a0144af6839d293a09d490683e5234e12044f94275a98e35e4a1c8e61156609d4a738bf7295e507a1f2d3692c790e7646680591196002ca118d77073a1204535429d80b2233446888cb00163c6c14e848128460e766bb8ea8853b) (ReplayFast.packedGroup 6 0x314c20f8d391c7a329a8e1c3d9183a32541e68c39067a0f8c5ef83df18d60e4c65b8611119633bc99184310dd2383c84f89e7238626ca8fbc8cb19dd38f660e8c39067a31ac5ef8c9500b2314c20f8e0f13ce345471e80ef1c1657828e1c8d1183a0f3461c833d192a0f8c5ef80d307be31ac4668cd111961e1c3c48cef19b6338c91c84310dd23cc46628e0f280a27bc8608dbf00d632028d7ca190c6546b6467800a8ae311740f78570a34731643348c56a33f3254a538cd0a3273e6c64850999842317c5e3834521312cfe59f88b2a30f0054a54517b91b62e0289acbc51e0a300a888c85910b625d2555c0150022004c55550ef991a19a464f4a3f93b628fcb4250bb83c615c2852c4d50a6d426662c8c631a8a1e248b650899372192a840c7ff0f951a263448bcb0cf62f4229ec0110a7941be4839340a0db494c73c504b841a09a2801d275041209ba4d3c94b12a225c44d382b1084e059420247298a361ca27c2cf8502c93fde12f93dc963f042c58f4ff1806e00cc9028b508e531ca428f4de584b2019a4cfc0a119ca379466540a1814244445fd47f78fee339466587f118f51fde3fb899f18f93e6e63e84e51999343e6438d0f19713dfe00c8f7e9f0f30fc33d8c448fef1fac3fb4f7f8a4a49da7b4c22d00e5108621089729ecb211c66f4f4992061e2452c4f33806603fa798c80f0c153c4e61d9053180929ae5358c770fe2331a2b2c56511693bd63c490529dd720448bd4ee985922132754ccb9126a333a753cad909753a3e19982f29aef35dc36e4e5580960a9a726c3cb0096585271acb8121ae2df2414c829188d37ee02591d29bcb1fcc5fc4de19a6e226487787d487cf333c8398bfc844b089415382a906620f9a6eecccf1b9233626e2cca517ba306c61b83b32b5936de1f382a499ef33ec67b8c189b4b55ac97a8bc09b2b08b41524d778bc213549524d6587ba36526b1cce7182e10ac6264d4d99c21e246674d41809a15e268fc3971869342e63f8ca51b4a333a1bac3750daa400c36c4b65847635ea58fc3c10715298e46788d514c52c4e1988f329607526c5ee422b866608ac1564abd866a411a53ac051029529ae3ed87e518e9298e46c945e82e705cc95249c9a28e19823fbc7f718e9267e3f68ccc928b339c3f58cce8e3b078c38e48eb8fe21fcc5f4489b8ba6168c952806f253921a691883908e433104a828c1e8da7569c624460b912644d2283c25f079a116e5078ec6858f537462b419591262132074c2c71821016607485070e92002c02c8807032a1d4478c81d102ea023c965845b110e50948d1445b8016065402c8507011e03a43a4875102ea07444038f192596182c468820b11961c8c328837b08362ba420e820d0fa214dca8691f70da6116c64946d3a86a248c64c8c2b1caa2f42328c08f12dd182e403801b04d21f34443896e8a0f002c0748059100e082c283855f9bba004a283c1950016016440380e90416027c28387550ca223c41e488cd0a5a29d4299889911a2267c55e89448a0f082c53580130e410166074805911961d24a20439d8b86141a145c2e705a1016600580e9032a0164465828b073a200491b8f0329b50e761058899013e1d5429986512c260e7458d428b801623443a287470516203c400880d246e0144591929725c64f54515428b8e8e226404f839d0e8e21a439040599196002c145805887f740941e14059801603a4105889929b2103c1fd830d013e0654468889b00365244131841b0826233436786d326b246fc1ef82ab0abe016428187450c16171244dc00b01d2082c44c94d9081e0fec04f803f14c64f0c2938413001606545a588d10876233411b88eb169e4b3a0cac0e90016065440388cb0416226c00d8ddd00261d240ba81d106f650944688f491566393244dc00b01d20654403820b1196234444d88871fd64bfca0b816f1606272475389f288cb31a42328c369607226443493329137002c07481951136023c0ba81d112dd226e403820b1132226c4f98011157b103c1fd489b900e082c00a888f0f870c34459420b8bce17ac3e54195919603a410588cd032a05d40e8942528450656005819504162334a9380128417002c468819501d2226c4008abd246e536c0ba89c90112167c422820b0f862b6a55ec89b0516002a44dc8cd1135298e3aa93c3013d226e44d819501d2002ca118a630eaa027c44c96132785298ea11889b00162344074817503a227244f9859f21263d2420a49c9839e07447f8499f8eaa4e3404f496f92de106a44dc00b032a03a43a4809f11321c84a64886991260b2c42683fb0b3e00fa390c7492b6200444f9430d861a0c243e6440f861e0c4c3e641959196002c07485eb0bce3e6c0ca87212845065600588d101d2179c2f587cb1e061d3c3a380930122082c4e48b1f157a4a847a482d1247d03a6074800b032a103c403888d24311ed66538c1d1872267c5ef47ab99962f645fc8ae118f5189e29a8f4a885b2d2c355857d1dc20132207c8cb001621a40ca4325992a508465342c79912188cabf419581d2002c16388070c4e065400d8ddd002605d49524195801603a41638627100e06544f987b525361c041929359066a1eac00a848116123baa192c0e900160b1c4038627032a27cc94d842d0f560c946db84d52556103a3d5c807011e0af444c8412881f))) (q (q (ReplayFast.packedGroup 6 0x18447659297164635fc5c1831f1a3a36e4a8749d580260054008803f1646201c3e847e18026005400883db1c42499c94b8b231afe2e0c01f87e11263201c13a47e1a742004c00a8011157649a40058b9d0e661f8437491d48fc3034c18f8013002a004401f80391cca144c68e857b12623d822bdc6ab13a90f6e00a801300220f3c5b1431f8c7a233c31e866300260054008803915761f849c4866b1c420c7c4689484863f004c0088015007200fc331863d15761f849c486651ec2199c68e89d5003a19ac710857b07260f841e783db07c6499c8708b831d960cf418f8ac5103220345339269043a09143c3827f139e2a0450a8e74963718ac1af4ac58c7a004c00a801115761f849c48039007e198c3338d1d119a49e24eac81f22cd1f8633180150026537a0f5c0e303d6053227bc5fd09ed18f60098011002a198c58d906b2712004c00a80110cd22aec31e88d911aa536a31ed06b0cc6004c00a80110c7a2aec33489d48c7b41ac3318013002a004401f92970c7a1974a48463d8fc241ac331801500260044022863d16362cea31ec66300260054008803f007218f42bb8b1b2b9915de30185768c7b198c0098015002218f4710867713ab2c6c9c4463d8c7a2754ae687572a7d27560098015002200fc94b8ac48fc341ac0098015002200fc94b87e11a3a573433f868b15762b1471047e1a0d6198c0098015002200fc01c92970afa180c7b08b3b0cf6362455d457b8cc6004c00a8011007e00e43eb89d524d23fe483587db0fca1f842bd4ff99ff234743318013002a004401f80390fae233446792789ff3275493487dd2a1d27560088b230026005401f89d48af7461c7fc8d1d0af615f427d8603157619ec7b0549180260054008803f0072573459d8603101215f2a46c6190f2a28926ffc6951bfd51fe0d2871e8b7f16fc2e18780a47f1a7402583d7021a042491f803ea84332543798ceea72322cc9c888b0a82b0434084855f00754fee32b81cf013d4fe634d93f58a5a20349f9c6590416027c0e7865ca7d7217465a5327a64e1f429c9ca912b410fce1f99031021a4e4a984c381140a285422e8e2b083e0cfc10883ff06ba0abc983c0c5041e53f24f9c0850a66097c40280671fee4c244f98ec3260e57429f1cacb12394f768e980911ece07c63bd8783033e07c29dec5e90af94e963558ee089a706942e184d32ba601ca9ccc72b18714e46302807106714da615a83fe8843108c210536799de1c9c65a519d89a246729a8cc990c1e321a9a7c7330a3d4c2e307876695ef106420981c915ed426662c860f21313b6676c811f1905408e811930b2ac14ce66558cb510a632ba999d1df0c664c3663f84e5199d4bf630095f89db3047c76c52f998d21ba462b52f59842249461b4d9d861a367224bc74d092d4b7e8ef92cba4ae04da69dc85f1a754a9667491f790ba47da950c8cb290d4a6e3368cb6a173206485c45118a1a14446834123867a29fc5448d15025217c45da828302460d7a948c6e3196a330c3708c92a51f1a1c639868117a14a367de838d07161d343a58d36a5130e6c85bc7f122fd400e50a8a25229e0d8c1a1842f929610bc4b84afba33642da412c79714491d8675289808d4f203c283460989aa148e04b85a289270aac1548331046d0d9e5178085090a357209cc52709e215e2082c04b07ba4a4419b93f924ea2c8c0f1810505e212fa082c04b007a0cdc1ee93f924ea096408281e300e642ec25f81cd0342052a082c0710bfe08dc27c8afb0af100f646b803d0d5a1ac4a2b40e587ba012c80182aa807b04141ee804b02a22bc43538d6501b6078c46b8825007a1d84249813906ce04e401e81051aca078c02583dd02a2039440888db2522005493c436786ce474c2bd86090b7e08ac0394139820a012c46b8af106ce04146b2804b07ba054406d803d03c61d8401f8527002a46a409c44938cbe1494aee403d869e2ba446b810500960f740a880db15e24a3c24983dd00960cdc2fc82ab24ea15f410485230079209646b810500962bc441283671ecd49ee655927790ba32c2412c1051aca078c02583dd02a2036c57887550ec2583402581051aca078c57888248ec3089c3b08012904b19743aa46a787ba03840f48f348ab351fc0394105820a235c412882329a10d9e412928e823f18443078c96820b0414946804b023e024408681e311b61a9c1b3801b24f50d9e94683dd023e078c79a81050216012c09cc3670ab1047e94683dd023e3cd40f788d128b1047e082928d07ba012c07280db01c204e491f80bd24ee15ec2918525252e047c195960ea47f006c11388db13d2004c91f852924f149de05e84ed089601cc1989288820b4a341ee804b10224a4408292970a5649dc2be80db0bbe28bc1f8811e820b20441ee804b27d64a3408281cd03c6022479a852701c215f42bd85bf089643d4039529184ba0cac155528f9046124a946c6ad0d625162944d289055612d41c3826ea513024c047832b055634dc25a527787ba012c79a857d0af607a42df925f88964f8c039525391ae534291fc03b023e089c12b82a8a47707342475239911a2244a1152259d8e097c50752218bbe17ac3c1520f86720c1c1858412a40b184465b51c382124f0c3ea453d8cb6043429e4e3d91e20f341ef91c300b2408c63583d9183a30e464a83e317be) (ReplayFast.packedGroup 6 0x281c4f383ff1c560d741578211260d2eb61c9930888b7097c405845a877f097c40583be8e3b097c405871d077f0efc507938e8e3b202c12f87d10a66329c2938c810f9a438400d8cd1183a1c74635954519da19cc5d65545a47e232ca2d4bad99da1fc45d653c587964f1238ec25f10160cdc1e28493090a022c027932f0e3954be46a9024aa4f006c7cf55259112222c00940cb8196424a801c3a9043a1f7c3c38a81142a1ea4916835f0b6a137c46088c72005547e0e181c1072136de4118db6aa3b0d148b68f6aaa1f32a44918cb69a5b34b44234f4791223d1aa85c1d1002535d62188d74aa0b0f1451d51d1890e47429f5c6e1196d47869f58caa891b106420981c9091934f66078c9917a2386c69e91e0a9fb4d6420a54f9867a58e2885c66b22164002a77d03f24c94796308868123be18bc05280d101924792a73c2cd0831538698788489f731e447dc54db894a4e2a277c52709de15d29f6d3ed19d5098e00982630592224c18d51ed8e9a47b2a37c53327f719643a592d58cba4fec32c47afa5aa328c5ed867518f915765ec8683191d046634494d92a06536c331865d0cb2073ca6f874b0f5e004c08c94dd21222024449855d28ea0ef44a0946e8d131a24aa247afa9b2539c40895030cc6536c32e81150cb2073ca70801729be235ca7787af28464e5442354ef802609a48c654e78cc6536c9f99502a9c32024a6e54df90065376105809ea9b7540c29694d9ac162f6c648868118f9021e0498891010d532663987271901531e44894bf9126004aa5bc481002552a6039871b06625982a53cbdf074e30e2750c6610cb614b435b49af83a23a82045c80b066e0a92044c089011502364d781de811702340458012a027221c40594a519de33b47739012a94b221c40588b3065a0ccc4588847108a16e42ec8073002644b43e59029261e4d541bd94a4a867467ca19549d910e22d4a4ac5b91089524690c8012a90b4c943c254458c0222c29c4c88711654d7e44392e390163b9a94bd359090212ea933c1ef24cd49a69748ca6a4cf1ab46b2523f84be202c8964f8b992a2ffc5ef8c1d07860ebc7c54dab81a61a0410e8397067a39e46d590e4a4730f8434f88f0a3b30e5c70a4fc38d3e043c32e8fc30cb53e363108907198a508419f88f916ea2ca46539025288a50cc5268a5700b628842f89457288247640058cdb2aea32dc7b687910f1e364c3c986c3223641444a885ab1f194766653833f08560d3c8ea8bdf2a2e12543538c38a3ab201ca8688cd16d6221c7f58845116213549bd5187a04a329c1928d3d24d9459e64a86e9196d453664886e919654386447888d00253fe63c0877f0c061ad25afcb5f0cc102160428cfd0d4e4c5a7b0c733196902163538f6106323574009808524713d8624293169d97421cacc8d049d832c1c25c4e9b8a563aca266c8f7140e29a420083ff0d86081426685ab05ba3e52743cbcd17da31bc6418ae119351fbe65587ef17dd395666787ef17f936de72a8db686770b9c19d4e75803653ba702c3c11f652c8e356804b1645374675d89129a5f03e46a28e2923312e0e292923e956b3a8c6978d8894cf23fc6354829806600d45da8b3c8efb0f74702443793b225340b0955687ab185c8e6431f8c221ccc74d42758e66549201fc3d511e100e663d8bd91e2e2fe200ec9f7136a1e1c414401589ca2f22009d3a100230074765803920d60c7c00980150022247c55a88d717060ec413a803f237a299a13ac03920d6249c21b9186807f37449348013002a004401f82750ffe536221bcdd124d2004c00a8011007e221c3be42e586be0d6c0c582e5086d388602185ac9ba30074765803920d61f9c18f8015002600446e88ab511ae38445c14dd1a74200e448f906a9b130e94122924e9aff23141a0834312a23edc4c088850f75347623e8390973b1a848b34ab192022ac25b1c4d90d2500769d0803920d600744959266803b00747b0803920d624a49d04b3b8b2e1c3414c8e869647180c411857c803b00749d04ac5961e244a00ecac51a3a00e48358b2324d21f9400e831f002a004c00888e7123e0e4c8a6846115692c8e01c906b00260054008803f16461f4440591d8958b2aac00ec0150026004400e8039124e41aa55dc33710463b4a555c3371b51229e4e78a8d04fe229c5cc4a6193721922498c33f26bd00e60098015002200e400e88cb24fa2174a8747e19d820cf4a8340398026005400880392b56475212ac0712bf100e659180150026004401c83db04aa2ba21edc8211ba109569d083db119e01645ce88fd0fc224c49c487332a1e4e2468e8013002a004455d861104aa438419e834f063e00fc01c879909ca4b8c5158f610dc255d44b1878924d22aac4eac8071fd524c63f08d1d0026005400888cf15760f6c02c8b9d0c223b2c1a78039252e23345338ae11c420f8434f819a8fc30f6c9d088cf00b22e74009801500222aec12a90e1007e00e42bd950d1ec21d4c71086e115de4e2434d95dc87b7095487093a1002a00440098a6108de3b2c1cb803f119a232c533927d043a35bc4f38d151ed60914498926884ab0054009801104aa0f245b14255919e004c00a8011157609541e69297164635fc5c183db1c42034c93383ab007e00e43f0938913aa002c562857b0d361d4c32c4ac5802600540088abb173a)) (q (ReplayFast.packedGroup 6 0x41e67488cb19ce50ec7ad83cf119a332c4688c170212328467488cf191e411463d88cb19ce248c65f86a717f2087435788f10fae294c6a48d69118a214c66e8a570be2293402d80510cce3d340f791c902a603140778107272a0d846f9919901d610746b18b4314ba32c27add0e3186650f4674810919420f8446788cd191e51e466588cb208a31ec3338f5b11a22d2c60b880f17f201441cb91c9018a36e27add44719cd36ce19e821d13663d6a084d3f911a22d1c619869f182e0cf4a9583e1119623346738ccb1b662fe40288397043a50fc46781ef2392054c06280ef02120d7c07589e7034234548b284b89b67203c9138b4b197d2d1e1e7869f1f7a33fc6d98b4726f936ce34f8cff0a6a3ef40e88db2a6fb4f0c32b8ec29133074444c530b9b62386a984c3e3101e23c2913c7592bb142e61089140a14342e467450998f6646b2816ccbb205a3312249d52709253c6687087ce846f08dc038904685ab0b545e18c01075630826f2cc2b2732309a6b6c8cf02e52bf64078d6c82e70b4c0b988cb2a62565ca34489b8d3e043491346278216376a303c74528de382c313889a85a705cc46582d30d3e2b9ca114495a6120fc2169c8cb02e6508c155c00b101e2d2c1f18059066e580478c86d50db244dc57e8193002607243be41738016203c46588d12a6205cc1ef8337226e097414b93a51e32580436c86d51dde2bf425e81c900250a5e5738f1b0d65097600591370d4e0cdc1ef8ae7101e1a5c34d897f2c02013c00988b307b61d443e494e90db105cea98800b092a09740b990a126fa1d448704173801612543539531101e0aac19681730556426414b9531065a016419982d304ba083a155c04f04ba002c24a9531101e0aac303801b1bca157c3a88a1f80b223b444d865a8c0f002c24e86970e8a382c3038627143d097600584950d4e54c4407825904ba05ce00588cb02e625fc9e1876725a942660058495101e232c47887678d2e51a224ac8d10016203c02c88cb2132013c24a83cd04be45046ef952705da08da24ad431092a301460e8c03178240cc605930b18011256811876718a62f7c677919f194e125461c47678ece43f4adc89250856315c5e38d39184142660058059119656b4a3394690d561a9ca7790230ece0e4c492909918ad1d9e3b38bdca8cf002c4078e3d0d56519a3b3cd4d18a254446528c690ece30da0b9c01702e6004c9c6820b2b2905ce3a88172ab2b025caca4173803202440b94ad9897e12dc0e18ad8a133426461d51d9981e32e463991d9185556be29987caab5b232ca1c426d862a09b2ad5c7b310da54947308e6cab4f2fc45708cb8ab4b30fc5e28c3d17ca2b8462355a1866a0bac7e3559997ba324cacc8c7eab3b02440f3874d2651566660d8bfd15c2333aa08cbdd1986382464952d1979e32b46428c71181a30a49688beea7d74fac64a42d585aa5044602559184b2274a9a9c58526a5561619f89b6ab0711bca8e4f779eee1b0aaaaccc72aaa31da5abc38b07122d5c00b826aaaff1c5c5835563827e0e3a75bceb70025558622f951caaab304c5fa8ae117a9261e11f8986aa9b32b43088c8aaa9732ac3088c8895732fbc3088bea8e3701c4036871b157155166538617196d4f969f28c94aa5f12c40f194b1aa4a22da7c1cc1d19a2314c6358bff19b63e0c498544f98022f8c6128bc315c2308aa0dcc29195631c45f78c0d179e36ac64253fd9a9235a2743ce8718153e468298f90a7470244047889ca71f2f9419f8be0a64f2f1c6028ae118ad030e0618088a26b307c89a8c3ea06740cc608411198a60cfc60e403b822200ea902d2051929448e23794b08da7448c655401da54e27ac00e86d2a6131a6c406852d21424c1e2f592d4801b023c0064ebf9aee2ffc48f96229aef3afc6bb52dd97ee214c5f944b5896a513c8d583889f3f4b745874ebf97c20ecc5df8f7303de3dc41c98bff123e249c5fe8bf91c563afc00985fb1f3e422696e8b0f21121e0296ec44f25b942262fd85eb222e2c3c807c91309464a8a7cfc3931ee23dcc5f083b3177e2ffc4938bf903de38ac48f8bfd1d7e004c2fd88e509723b0421f871722422f9455487810d321a945f487230bc617ac5f68beb21e621147d48bf726de2fd43ff8bf30f122bfc807838a9d7f07bc2428ec10e2e180496b87809c570cbc9fe4e299ad20d5c3194d7797e224a45ff4bad83de0f4c22684bf066a2c3c2d84aa983de2a7e356878494171e4c51282030f7910be007922d085e0d8a00ac0151795250e99387ca877f101c1df86c890d726ec54f471d958230d2360c0f90746397c7148fa08baf2aa443545b1889a244a2adc55b2835116e2f58754877f26ec505429b8bce073c0094067901648fc12f871d077e307422d83cd07960f145ef8067072203bc6768c6b0fa21f3428490e12a3e045c0e381cf0222329c7cf80890cee16c46298943198a4c5c301878105362c3a2d8cca719a2338c3c4833f1206516ca978085a11226da033c71d077e116c1e28c6b079a33b41e5839319a2307491f8ce30f12097c405845d0fa21f34033889910da3afc9d181c918a652ac19f841f175a38ac2d895af192a235404245b18a12338c5dd8b751652279c6b9840107fe0adc15882b50b6235dc65b45b19f5e187435f86c10bae16c47ca4e2b883e0cfc22e89b51366) (q (ReplayFast.packedGroup 6 0x23b64769446a1fb082411848ed8c4223b43ac955c91db234447640c981e6032474ac63324ae04ca476cf6f11da20046238807189a21742b548ed988a1b7c4768c410d2e232c6298c510dd2310c70594890e8a1a5cac7877e94ef07b494e48eda51e43f43578a77187653bc6018bc501a6013c61e86670c1e19043108f6f183e4a9c1cc80f9119a23b462395a50926139411d8e9494ef43f4357856b178a300c53b8c52a1fb4a3c3078c030c42232c629937d21f929de53b8296a6fb2d2c47888cd07be5692947c6210dbe3dbc35588cb18a21ba46218efb28ee4a3c61d8b4b274a23349be929ea9df0dac14b4efb8a5a3bea7b7c8cd1edd229e34f88a6a913249461d4f6f919e3dbaa33c6750a26185c51a8a5b0c96364c07b85aca46724f42b54f6f83ea3dbc60f92330016310c9659467187e184446888cb18063144ad28f1b253d519e1e488cb15d653fa7b7d233178a002c6298f6f189230fc6218611188e1e1c1b5948928ce1a0461e88d118064a9c4d989e729f244d492d93a52a7615aaa33c00b1886314c7b79233188e30fc5e288d106d63124308878728ce300c95380d3136653a65268630a9133114491856aa833307c41581f4a467314c624800b187e48cc6218611188e1e1c1f08c531ede506461e87dd09ca5224620869f1196314494f86e915ce234492d8d69150629fc33c89b3188a20ac9535419aa1a5062a44c73312c6519e374856aa88f233c61f543d83de0f1c25e543b902a22c2a18c7e522fd50864c494ab18a64a346298f6f0e0655ec4898b07089e165c06595712635506646594fea6c30f1425b526ba6c230f44938c4d123e24a46288c452832239c3f8926aa833307c1cd9593074e300c19b8bc5089a59829f3c74d021a37fa9e1c3dd27cd4e7e132803aa5270a5c98a8c52852f19044679477052e4a4c60f88cf187e232c62886e91886002c35386df03ea201c9be83cf0d5e23c29bec80715d2233c466804d2b4a15ec35586031b4214ac3bd8d9d038a4c6a14bcc530c82233ca3b88cb18a22ba446688d103ea307c9be8925253e30ec1e48aeb052e56929bec8cb18a2314c32088cf28ee30fc46688d103ea43f4623948916961f5c62388072a1a565c6248c3d24b61e1c272837c83eb07d49be4753919e0f3c5a3869f021e3ecc005865d1f7a179c0e88752a7332f949d58c4c86cf20141b38cfca42703bc909537d98a6314462288cb1252313a9b4c4e521854c861a180cd06bd4be645f88c3118e3f7a973cc511196313c4938c52a59730ec947cc5309224a3687e88cb2629272e4e5824ea44f06d40dd9442a33b079c3c0446b868a25444a6898108d64da28afc69527f5448e38893250ed6463a746d2cb0c61269e48189a694bb008c52e4d638cd2280a57dc7dd1d192abea698aae914f2d1c6b14005800a2bea3ecc7d9114d048e1d18122997f190465f42758f1e09d26bac8fb22452ad600d919c8e530cf48af4665919659d2328c7e7156905fe1d58d7482ef1994394416b82e21942044c16b011105c60b88088822b045404440dd81ba022206dc0db011103ae0bb8088815302a40444019803203aa0bdc01902f5005e00b817ea38f005c0bd411b802e046a8d5d2f918b5459639a80fd2229438e65a8cc30e4a329286cd64319253d6e01c8bd894c33b6465a8c371926548c5ee8ca513f603e4335873314c13cf63748aee88cb11946774f1598b6184462b46878d0e4a3c6434e8b818a03bc0a84cbfa38e54a43248e1701f22f225add42119892d0e3798e08810f1674043460b8c160dca065d513019526264c48b5b18a1261632d86610d2a14e225ad425273e359a1b9c01311222b5a150c695130906fe973833f189a0cf461980c188fa46e4560843f294212dc25c833b05ce28ec72480c101120b440df96350ad900e6467803918f60a84357869f020e002c66a8c8f197e328465886e10e4a258c85442a19196234460b82a1020e233c0058cb1191e339c37493210c2200e463d8cd5119a332cb12833d18660f3c5a142a18542233c647803918f619e465f8b4b096903fe46286670a26184452d8a8d2932364c32583f70f7a1cd405a8373060a03fa6f9c33d2c49358e08783cf03370144a0c88d103350a8625a83e116860a8268dc10f07c24a325a1cce919ce233c647803918f6041c66a9441119a332c9118ca11057043c94642a1896a30cca2081ef07c21f5c08388cf001632c46478ce70dd24c84308803918f633544688c17119a0cf4665882b0f0e13944d98a2514fe29344fa8d690c6a0d5c06291c91e7a0a840779165097912d6a1e8ce687cb185c1f24039820e00e45a14109848a0e5c3ef90d8807312d46198ae9067a04241f0853f020e335409080391e2a0e5c6658787043a232c4678ce7191e23dc30888c9121a3a2a25acae91196339ca1f81070d6204244668f171a3632846748bf907c2232c6738ccb19aa2ebc5b48b1d119e07bc6478d63253e11f425a8389097a10ec8d54d638dd21ccc30b821d0fbe23dc3c3833f15fe56144648a8d137617c4a6296470d8a413443288631a4b057c6924d1b87c2232c087928d28812d0e8d68cb094bb1b1436181850986346a084cce92926438a083cce9021232847ad83cf119e23348228c8f28f2332c63d866709ca232c6738923197e1abc3538051020e18cc062911f24c9) (ReplayFast.packedGroup 6 0x3d7c1d288d128bd09e6a1183931b8636442ee82792c0e042c93e8e2b03de515a2c6c483090a004a144d39b1c0909e613c8dc31b221774a2f9345051216349b694568b1b508c2ee858d11c90a2613c8dc31b221774a2f934501de043c14448e5994a508c2fc945b07261774a2f8ce11d3622c466c80452672185c4a7839316ee2a34a2b88e51b5a07bc55486ad149e1b7c0a78d2b19250a2665294230bf2516ca1c83930bba517c2c68e9b11620a24a47804504764ce41c4873308ba247446e8acb1926126c88a458d8bd65884a2b4289a84617e4a2f8ce11d3622c40228cd926722ddc54989b911ca466213cccef1b863644a118393199e17740288e0d217232947a690e128be338442a8d4d28c209e4a3a8dd50712004c077826520d214c4538860f28ae518463f945f0ce635346c88393284617ec689858d2bc617b499c87232332296c1448a2484f331fc65286731e9a43849a28393199e17745fe8b2516e2227c23e939b18a251443ac85fb222e22dc25188dd1926544498682791ad22a0c54386df1b7e3cbc319918d018a2dfc1b442798726084410a827906d203143198a4d14a626cc4e8834d1c82345c8f34e0d80a2370c6c885dd1c1a42e686a94569c1b177463f945f268a2ff4652867314e2336463f8ca50a26333c98690b91a1609cc13b8e0d268542e65468a9315020d6483982790aa9364685c8bfd1b2231a2935d29112c542e696e90b918be0ed41d4933ca1734b744298c631b230ed41d48d909b8742e4aa78dc325b942e65fe8bdd1b870ebc1dc8d9195d2517a689c44b097212dc0f68c43866a01ca144cc7f0d724d145fe9423118e23046678ce110ae21546a68b25176e2dc452d8a5f0936288c56588e707260e941d883b91ebe306c5ee81ef1c56310c66c82891e9a3144009834b069a171ca2d8d1307160e24132906909823e544a686cb210e20d448e4d13869631fc46388c1199e215c5928bb716e2117448e88dd106a324c98690cb0a16133a621c8c726de33ba556c74b1559307e1d291bc85130a241de847d1476344c57acaf5038e471a57ad58d038e05ea556c68d14eb14d432c4a0f866636422b5ca0f071107d62b581f5187a2bd44698c4702da313c3f888d70cfe18846298929262a311453a861128ee310c6e186991f12239a53ac16d189e314c4948c45284215ac0fa8c3d15ea234c62384e50fe2235c601867f24d6307c53a8a4d14a6352447390b918921e1c3d48351136529d69358c1f02da313c6298927189a24a462293150ad607d461e8af511a6311c27287f111ae300c33f86210c5e18cc36f80c501a62f147a683c703de43ec715931b0bf63cbc3918a7514be239c85c835718921e1c9e94a7582da314c98a8c4f1252311487d8c4103de0f1c4938c4d03ea30f42b5867f0c42445455680ef275629d2935c16d189e314c98a856b03ea18841b5926aa51f1a6492d5233900a011285cc16d189e07d461e856b0cfe239c493931507624e625f2c7032ce123b644183fc8b93221c1b9d12d167e40a20fac373189217240fa437395ea241c1b9880925ce31322e4d42115ea235461f88d71806234c1b987d702da313c3d98045188618446299315124e3134411860317ca0ec42e48c410d2a239c3418bc524b658845548c1f254e1d34ad592ba8b932bd446b8c0302da313c1b98c53124e31344118be50762235461f87d725d10dce62988ed18820dcc624816d189e4c5448f8927125231446268c4511ae234c46a8c03188e30fc3ed86690b9238445f248ed82da313c62990b918a605b498a8c5302da313c94788ec9b0707bc3be48ed91da48cc1b98c4918a605b46278c470fb6360c62888d5187e239c4938683189a2f143018aa9252741945874d83988e1a5494f860310a600b4625952503ce360a476c69502da313c476839328322f147c483b70772236c46b8c3b17ca31442e4929e91db307c34a8373189205b462792cb24b62f149498c4711da314446a8c3f0d06366a949cc5302da313c947c8d3123e314292dc3c7105548ce0b68c4f074248cc61d437386e6457c0fa43f187e214b49838d10a2bf14b48af437382da313c62083732596314c0fa9233123e249c6288c4d11a623543018c47187e19a49b891bd17c948ce1b5816d189e0e6c1d39593180600f45e25135a0ca4c9285cc92918890dce1b9856b987e235457a437383ea307c620816d189e19a44768c5111a6311c949856b06e63d346258ad729790dce4768c5111a605b46278c410cd2307c2b58f4d078e0dcc7b7c48328e92b5e3018d9d21c22b5a57acc5111db05b4aaf8c4e8ad7307c14b8be502da313c5e283b9237a311a14bc25f19fa0f14507417f879223c20b6c56b02da04be965812f1ede201c4678c3f11da23445738c0311e223345f2925b07c20f246238bc5183e53e46d589ef187a36fc9fc8e1b188104be4678c3f15ea2e2409786ab0d621a6c6228bc51882234460188cd188e0a5c378872b18a504be09786af188a232caed8c50825f232c62888cf187e23b47b78bc5009e04bc468869718063104a3b8e1b14ae17c446695a51e3630eca9d817f217244d2097cbc5187a198c9198c3b119e30fc7b7880711a2300c06988cb18a204bc5298d49119a311c4298c4b110e3b9c5f283af21c904be4678c3f11da01ac0975233a466311292bc1cd0235))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x242c14e8e61169e241c9e6800b26721844097950d03364e0442984e519a61f741a995df0cf238cc52d88d10cda51949ae882124710d4e66987dd09ca54341f086112b2e01448e480c50c6a294c6a488d128d504beaa789070d520d4c14e812f279a241c00593390c2224344848e61169e0d3c2b28f5f07922bac9c08f1b15c24b722b2c33d1bce3c1214ecb4f120e0a747af8b7f28be201c2b290e128b6242c4868923124a577c73488cf11a219545a593cd1c26553c069833d07322954782935d13de457c6df806b2701181e3d386348acb241ca2d9629120e2dfca2f856502da2d3c40388b1053a3d7ca2d95ad119e234430193cd00b2384c9c09339067a1844303954f0d020e6406991df149a295c4d985f11cf224943cf812f1cd1181e4838b7f28be2d3ca2d88070c0d15965a7890716fe517c40388b1053a3d7ca2d846f1d6a577c30193810aca553c303cb4b2b8d15964838b7f28be2d3c4688e130856233c9e683ed100e0a747af8d390d020e649ae91bb0d2e181c99c455f83ce22b4300929686171204796429d920e516c8f3829d07923dbc14e86230abe0c2c29f8b4f11a2201c1e488b111e2233c3e585db002615947a686b28bc3179c2f086d4973b1ba473247c7919e0162311c90728b62ec43118b4f120e1f1c5958391173a3aa23e3c6231762045c1c887c704be0e2c04785350abe0c2c29f8b4f1eaa0f2424b93909763188c9cb829c973b247c403945e8c472d3c2af890728b62ec48f3455f920e345c5a790e10abe4d7408b84972c61157e483945b061614fc320855f11a258c4ae38565969e233c40389070c463c6c5a5885304f2507a185cb4f27020c2c1bec88d1d350c2e9c0830b169e241c1be852728b6157cb14857b0aca01322afc9071a2d0df69c0855f06fa0f1c483856528be24dc734437d920e1594a2f837d0716163480d4565879e41122afd3812c620c2c0268b4f120e180c2af8b7f28be27c435588cf002645cc0e294030a09157e5a7830b009a241c68b86030d56233c5ce437d920e0c2c5a7880906fa14ac29385651cd2157c026893728be35644f886ab0c06233c14d8b9da2e6367c3bd455f8216157c834456586fa149c2958907169e202468b858d07923b8c9cf838886fb0df4483830b169e20247278565021607040e681cf007601343e8838528b60a74b1488090af6180c5ce869309da12e47fc88bb1a260bbc9ac9130a04f571ca2d4565969e4384759437d969e20242968e4f06fa045c813437d920e14b432e86950d360df2185cb4f120e0c2c1e28e69079a24dca2f430b84be4cd44048ec71bb6073400990e1061658542b28eeaa4331d443a7801286fb0df4a2f48f591663cfc44e4623ac6204be5a7812f100e1954369412f999223d45a789071cc2066caa788cf279a002c99c954b0dd2234470980d3025e188c4d98a4d23be18d433195cb09b22b9c301804d22e504be46888cf169e0f240978aeb1e3635e2847c5e9116104be9e6890700164ce4374954b0336553c6638e610eb22d3c1e48aeb2702572ca2d9385063e369c4688ae71c2609e496e80d32376010c318812f14ae28ec4d0908e94e3010c74646a9abbe248ca2d4203900e23c20cdc8e1169e080c0cd8b3324f90d4e4688e128337066c1a98c5e83374e14483945b079e233c0059339279a080c6638e61169e2b9ca868d792702066c18f935c86a7241c492945a8337233c1018b4f021e2ccc0cd4203998e3984664885910b623d45d18b5d120e198c357869f0d521ac4aef942d26ba4f3400593812432183c289933906a629c47328a5b14be02bc6d68a23152249343618a5d106a080c3e0527d920e516c66389071ebe517c467800b2a96398496e8cc911ea2d3ca2e93ff2a1a35e47398a8d11a2188c51252198e56516a691c3352649287e50a88f508560cfca468d2306b91b4e87092191dc5195632a8b4f11a22d2c4678e132a9e4f343699381274a4acc5758603143e22ec09784ad06f51b4e9e68b4f11a2384c069935d120e14fc78d827925ba010c50f812f00b2516c99c86d30dd2442c57780ef1ebe42e61e48a3a943f241c13c935d08560cfc4858a548cab2d3c4838f93217214d4299852d1dc6079c93e810d039a1954aa787830efe18045bf945f11a223c44678e1320c20e4cae58a1f01a64ce438f947f2296354c097527d920e516c24b91e7923e517a85cc907169e3e4c7a58d16a04f4384ad781149f271d2c3a68ee3a1c22eac0094b7f920e2dfa754c5330a6a045c2af8114904b0d1c4124d9187963642720c65d0cb20434a6e4e0d8b821812702c5330a6a50526e1d0e1116936460878dda9a57216c4298a7c86fb3aa449a95c884f309e41be8d17a8be2dfe48f945a8bbb1ab48b1437d8bba0df2538d4c31db255d44db84e513720d4a1bec27925ba36446e194231c260e5c1d88f5f28be0df44038a4f9e9a438445892c50f96176c009437d84f2370c6c8942325ba384c1d8945f072e3d7c46793cd2a1a4e0402888e51cc235e400593391db21ba41be8cc91936331c333851304ea516a1bec853043a13941be8c9e86a73e4c77142799b22370ca118d4d199e2ff413c8c1b2a6a0e5c1d88f5f28be56b4a86805118fe233c3fa8c93261a35a45438d491b7e0d4c472d0d5204e3f0a1a9cc93194a5444333863306a626b213ccbfd04f2) (ReplayFast.packedGroup 6 0x234402c8e3d183a314c12e86af0d621a7c8cf8f8d28d1097660e88cb19de0164629842b0222051c4108e3d17be0e6484f825d0ecd1c260a3881b0e12019c8d647098e12051c919c6a700151c2640d8ce919a21c249db481b919a206a80dc3cb2461206e46994d124fa544c9738ced1036234c67792330666406c79f88bb078a16343bb84bca5cf234c6768cef28e61bfc64a8bff19da206c4698cef27de4b9ca68481b91a6206c40087ff29a148ce6ca881b246642ca40dc0451036051a919c90724662334a6852339b2a2334676890719b648cc98394572a261bfc19a8c951176180c98ad43119014c1e6ca88d900164fba6cacd95119a33b4a728d95119a1c0c98b4d9591b6365461c88d3119a53444668ced11b232544698cef183a0cf491986df24264c1ca8992e7066a22ec5ff88b31b521b4c3b9822d0abe1ec46298dbd085651bc84f5307919a49f646994549b2b36540a38bff19da234c46c8c9524fa484ca2a92e7a466544c19a88bb0c064aae4af8c80a53748dc0094d95919a234c67793a9119a20141ee9013066e5154a8981ef045a12f43d894b51b294a1e076801920d20e2a40dc81b008948ce46988db119a33b4abe8c1d24aa4a1c19b839311b248cca7183b317be3d34b008d95866e544c6ca8ee71e7e49c2943c8cd24fb234ca685255828e2ffc1d88ceca49730e41d28bfea4271ffc0224b19a41a469c009848106f62c628fbc80b008945ce2149556a0eb1e3481ec34b13653e2e4e082229c2b256c4ba89a912a2130c8ed4e0ba8ea567c1c54d8785e206840394d3d9116211c15f941689a3316426882c696e74c8c02c8988807f1aac01f4ad79eb6323c6588c331e7a3282093cca517ba19ac09390c28ec717f427c857e8ce334f46434147919a233c668867119b61e1c5ff87df11a2307410e8763028e33145dd8b2916ea32540058cb727d6481424e88cb19de5104a868bdf075e495433e916b06860d045418a5709ce137c2f8895110ca486c4ba4671828e12743b193f90ec63344338950d254919c66538bff19a2234460e821d028e33145ef83af0ce2232c4678cef192a409492a8b4302220cf452680591872016c65b83c9155f484c51d476395d22abc3b1834f119e2b5a557c763028e233c557929f194e320466288cb119a33bca198a4d00b6475466d800b25352abe0a3849c8ec741d44668621028e232c5ad8cef198a320433c876317fe33446c3919f28d250fc4689239183a201c10e8cdb00161e1c9028a828ec7233c0a38c95198a32045ef8bff119a334457483fbabde1d8a0a3c8cf028d0f0e28989ed142a2a445a79466828f2ad467488cb19de051c6408bff192a2dcc5578807119a23446688d8715d208741fd83c31ad22a242f88f8b168e2d2c61c924b18d50f0e9fd897f28de334446187890786338c7028887225a5114705865b0b424f84a0243fb97fe2ad46748b73155e2ba44668cd1100e23c41c9814711a232544658cef19022eec5948b75204a534c1fd8db9079e2d2c06680d5187231ac19e8431207a3852827c863250d2abe64a88cb19de051c66d800b196e1ba44689173209e32045ff87e9192a1e1c557517391a23074005920511964c8c66d8b73028e2ffc4668cd1233e0f0c10e878720e629fc7c190a1879e20aa7c1d2e718712dce0a386af0d2e234456bc8cd07f52ad68fb904e8af7079c94b4147828e207c46590a119dd051e55a8cdb0d56051c01f8b4b02fe15ec60e4ab5919a4a844f8c80d0d560074301950d119a10b40268ad70a4e15fc9e794968af72f7c0268c3917fe232c93e88cf0af6233464a85092ab233422b9cb4b07c207bc25e84b9281e0bbc03981a503421e148e4857300a12426465932289a31ccc62d4255882612242438012828f232c932801d903e180c12a89090d56207c4788603003a36843bd814703ca3d9c0a0c9f1002500767c188cf0d56207c4788909079e2dcc30188cb119a4f3c55a84d1001615ec991947f0282051c32e8783003a48844584f83919e2424355881f11e2180c46592ab22e6051c3c287830bce09549838d9d00261d247c15307903e180c35588f1121245cc0a3878504aa233c465800b1f071c7c03695f8803b1c8c76c875706f622c47c1886d204600749f149098c06207c355804d0af615fc2688909119a233c28252e7867a26ca96ec0f701e6341a965c51f2b46296a94fc8cb24fb2334a43526f949a016c8cc510da21a46620dec0f70379479eac08cd8a3cb2384a68502f88563c12813c887108d3efe3cc88e11eba1f6c8098cda9a9f353c16186d90db6178c0094d4f82ea353a7b7c10f17623efc8d48f638e96004a33ac5130cea3d8a7afc51318a93d5620792d311693cb66588f5b22d6305a75ac8c90be242aa754c3192a353a6e30b92009cd30e5c5744e13848a40bc7394dc18f0e13946e095849ab3107c69c4caf995e32345eb8c1517ee0ebc8dd4d178dd24792669c8cd025f241c097902697074ef444e49e9a5324f7231ec6170e6a03dc32442278a4a14a40258663170605440a980db03ca089c4f4863c8d1f1d2c3474bb18e9a49ba5a7c7bd060a1ee2484c06f0c02170c8ab48ada74a3c6a354d32522a119b614e94ce8cab445c992412f920e04bc68b4623a64a1dba1a9c7df067a08741ad89ed13ce2a4468a819b9ce624646a1412f919e)) (q (ReplayFast.packedGroup 6 0x3b141cb8399030a02b45fd8bdb066e07bc25e94f101b206a40e881cd2c424ddc33186a50d3232448c98ca30c1e3964512914f0dd21e2c7c240d997b607bc19b84bd199a004469b831913fe2f6c9398ccd00462ae431080d9131a413a55ccc7d199a32449778d6893ff1e1c66b880b1dc5262e19f88f905a610ac50a8a8b06c2031449d8b2d199a33b45b6890728ae4fbc01183931b5a262c5fd83af17b607bc87d8e2b195e042c00885fb13fe214c66f9525222e2ae2657c14b029e1ab40284ab9aa264c946598c911db22ae24ffc1ef15521e143c086630d4a1d1c64891931db24534317498b85a60cfc47c842b142a2a2c1b080c512762cb4676890728ae4fbc1c9833713162f6c0698c9113fe319679f8bcd866e163425e81e715560044027961493ff0cdc6768a810fae47dc40588531966335c66f8787144a1ea430b84d919461a345d8863f2a4a4c9445b88470bf60afc008498b85a64fbc49d833704e20dac19f88f9085628545458361018a2cb45b68491120e515c0118a051502048457283bb08ba16344ff8a0127a23cfc4c58185015a1f5c41180d9233635a463e4b2d920e515c9f7834f07620ecc48f8d7729c62f7c19b90fb15ca163479f91f7102e202caa28cd11ef6336a58ac34f076235dc1cd8c2b1842360cab54ae5866e50f24dfd525108d24ee16993a891330b4c483889f29a1141e47c879710b6141a2f0c5e119651c265b68b211a0d0c3645888b30f9a1f2c2fd8603061a2cb413446a3902e3b9a314c2d316422db449c8a05210a4f4415a815d1a4917866518cd70c2e478a283ca051f7620ec7ca840483ff0b8c4df81fe85a7233c083c8cd020e0b4c668814710ba33a41bac8211c790b4e1ba88cd020e36b43318cb7192a481416986e9198a38243178bdf0d62467a1bac8cd020e28542158147235a203c4678e3d192a51c40a38d6d1e62203c3848067110e3fac61c85e11e0a4e845ef909306ea1ac42cf92c88417082c44c42d38d461a5c3578c950dd20c92083c8cf0a0e041c4919040820f141ca1f833f08562854314800b1276217458a87990a0e041c4918ae517e20b4c58ec33727112b9650a8dad150210ac19f8b27043a42ac1c98bd111e254343318c73121640521b9c88706e524ee2838dee86e70dcc42345078a0e418428381070c52002c50a834f0f3221746478807169622b4472cbcb195e0ebc5f54507820e18a40058939142a36b447c842b067e239449d885d162a2d2c47886630d561a5c2838ae5166200545e48bcd0c1e39640528633144a1be406691968a0f2854472833f08562c5447886970d56198c4668dad069e034c81790ab163a141c78d8c32963b43cc80c8be8962b201c4078f5b21562fe249dc1070c52002c50a88e5119a24ec40394c092772334215833f169623c45e986ab205e08e4855804f185a08448a08bf291cb10ac19f839307be0f841ae8caf01a640d2083c6290016249450a8dad0856241c19f946918ae40dc42e8c65100e2394478839306ba2c9c0698be7020e2f1a472c6ab0d2e1abc62a8c5926d22f1a314c925120e18a478a8c5b28d2315c3ac893b162a249457c8b45157118a649286292a1e248ca1a943f16b22c343088ab9162918a63148a1508560cfc76e90a9163a0e4c1ef8caf119a2392657c42b067e0d746b7834f164e3f3c27a4b1d8c523b7485488f908560cfc1a783ed119a239442e8f2d163a2bac4038f1b11e2198c5128789195e221c7f585c9109a51149874b1d991e3cb458e8b691571239664488e5298142a65a5880720f3248401c4edd942a3b745a588cd100e49ea76ecc8508560cfc5e7902f215630a43538bee8c5318a483c862920c22494490892321522c56215833f119a32e462f88e5942a36b41a78b15185a0f245758c751e362fcc02890ab17a61abc472911f1936031433391de962b3c145e983e12a1a565c0288bf323920e5c76e46298c522c546458b61195a553455cc85310c6219449c8a05142a23e4215833f15fe453c3c5879f1f2a555c82692ea8c53249447c842b067e21743c38a251db23c547968c85196218a455c8ae70d2e543a314ca15150208743ef862906c13cb676c8a1508560cfc1a78611191e50d434b8ae709ea2fac5458361072e0ebc0628c2521f62f2a49cc93917264d744678bb29cb723645c94afd8a2621e48ba4939927224f69ae8bb292734df46d6834f15fa2e6c308936d173e24e45a1893d1e5a2de45c5950d171e396c883536d95fa2e6c30888f900f201dc03a805700a6015419f936d1f8a28943c39106a6db2eec4908baf124a2e2c50a842b067e201c5a58b7921564db257ec621142a002c5dd8925124624845c58b9f175e2bf440380d316962de29bec621142a1bcc3748b9f17364d745d9800b15fa03140698b79220e1abc50a810716fa2c9c5718393072e2e2c5c291c9295a05fa083d59710ba041a57ec621001601e403b807500ae014c02a842b067e0d741b0937d16f2233453e821d15fa2df29bec62100160ebc9b6d02f16fa1a9c5c2535d923e2eea0ffc79f03fd4cd65a688d916b9131e26284c6a6370adca0e5307865e07bc75584bca5cf01c4036871e92d325a44b58dcb12e616ac2da91db0c6949f64af8bfea13f2ffc7c6c7e725d11d9e1b488db04651c2694f87091872051c40d86df1196208467788cf192a) (ReplayFast.packedGroup 6 0x8665b6815b02ba252c65987b1098213fc37f92f283ff2814169889919ca07bc5fd877d08ba4f440ab83dd066e036410888f9120e0cfc1a78799043207fc0c0815d1966517c3cf858b144a3cfc15288b309fa163469b8ea9110e4ddc0e895870f6e386210cca0508ba421415793d105a6226467288f9067e02e451287891bf23d920ffc0d9140a0b4c44c8ce503de2fec3be845d210a0b6c0fd93d116da24e447c833f07da086418a81a903fd13f635286992a290c560f78bfb0efa0c541ee833716da34dc2478f3f24ba0e1c2c582951292054c86a8a250d4a3b6202ec0d9140a0b4c44c8ce503de2fec3be845d210a0b6c0fd93d10422009449c88f9067e0fb40628185015a01746668219062a13f41c3923a89fb33345b68dad24ce4ddc33186a50d3232448c98ca31cb2183c37b9195144908661698bfb07ba0364108889919ca0cdc5b6893911f20cfc152858b1966057c0ffc86303fd01760568185018a07bc3be83dd066e205c1028f3f1a6e0a92008c90705a6515c44c891f16da13ec06c80251272288c5028a151b5a23e4215833f043a086410984fd07260f1c1ae8c351d8a11bc0c280ad210a004463e805d0cc61a9434c8c911946183c052895b12f225c47fd89a913be287c26391130bc201ec374816480bb09c42158a2312720b4c44c80d9004a13ec48f890728ae087410c8a15067e13f41c9835d018a28141e38c351d8a061423790850022014463e82af19ca33340f78dad11f205343148cdf20b6017465987611dad0176672858b108e0174a9247618c2202943338ca3021a26fa314cb6d10b220ec3148fdd144901761388051029a31f410e8ccd042204340e78ca30efe1b7c3d884d90bc2216446c805d19bd1786109821916da00946d686290cce38da008cccd03de33945b688f90c06588435688151572458c46c87230dbe22ec19783350022544c3a68cb31db21b0c70385ab1dad13f616980d909f6226448f8ce5120e515c138821d199a07bc49c8a05142a36b4215833f09fa30d4762839706ba03140c280ad195e03bc7d089fb137217843019621102a2ae498381cf002117861388caf01de2db40128c7d00a2055433186a50d323244651860f228602947fd44fd85a6036427d8899123e3394483945704e208746668213043207bc5b680251272288c50288f908560cfc1a783ed1c561d8465187930b1620543ff8cb300a2335c2f086170e6624ec7dc84370b8e421c27e93d10d8616ac7ca4793885613ec1698899123e3394483945704e2036410e8ccd03de38ac3b0802512720cfc1a783ed0f26014449d85fb1e7e349419a86a5290924ee0f78e2b0b1a0044a1e84b902160cd4899814a8f2707bc48386ad1572458c2c6943d09720cd48984761a1aa0144b10881515721d3400844fb85a6241ca6882d3120e514406c82d308560cfc48f84fb17b608746668a152c111af63f4878f15f913ee169891f17b61af427d8bfb0f2630d41cc87608f270f145e64761923e0b4c5ed8a1508560cfc1ae80d3192244fc78e86bd09f6036449c8a0511f230d4762846f210a07ec16d8bfb066e2db41088ee71556013c1539271035207fc431905683ff00944ad897503fe26a44a88a250c3a059235ec91f01b200941698939140a23e4215833f16da2f6c2c58cb30d7a2fec40b880b199a335c10f82171f721e1c51288631d4a3e544ed88532aad1af616980d9142a0cfc21590ab0c53425c648458ba42647dca418ccc89fb0b4c5b680d9004a24e450288f908560cfc37786ed09fa1004a0082db1f2d13f637686ef05a62db406c893911f20cfc35e816109fa2fec40b880b199a335c10f91ee89fb2db4012821d1ff633343ff8fb919ad13ee2fd84fb123e0b4c5ed8b6d0b8e024450a842b067e242c27e8cb30c5205742c58863199a205cb048bfa8c53036401289391446281447c842b067e1004a00891b08e611c40fd87610d89162e06c82e305a62db4012889912723e5c3148cdf1dae549410e88b7066e2fea27ed213008a3c0c09744fb923e17ec1698a1508560cfc5ed84fb192242ac27e44fb85a613ec06c44fda1462fea27dc5fb042213ec5fd821d199a27fc2fd8f3f0f620cd427e9325104e01ca27dc5fb214503661698a1511f210ac483833f15160d841c980c512764fbca2b8b2d19da036427d8bdb07320ebc61a8bfb066e205c63244fb81b20b4c19f88f9085628545458361018a24ec5968ced16da241ca2b93ef00460e4c49c8a231b5a07bc4c58bfb195e0e5c61a90fb1c56042c65180110b8e13ec648860f144a349490988150ffe32cc8a68c7d19ae178439986c30cce1e443c985ab1efa162a692c8f9194632443078a250bf62db46d68f3f066a2ae463e8667014a341c79795131966141c458888919bd341e2fd89fe957317ecb1089ff8bd622c227dc5fb0d4a447c97680510bce13ec40a85749317241c169945727de07bc06c833f11f210ac50a8a8b06c2031449d8b2d19da008c49c8a05066e205c3be8f3f08ba42149e88185015a081400883191165081615781ef0efa2db46d681d1039a58849bb8c7d0cc61a9434c8c911946183c51280a5040a262c4a88791291a335c8138cde93170b744ba40d985a60cfc47c842b142a2a2c1b080c512762cb46768b6d120e515c9f78023072624e45028dad15020fb4666898b186a))) (q (q (ReplayFast.packedGroup 6 0x3f143c387df043a09c429f84e515c235a4757805116f22a1c33c83e11b7e2e7c31a80c5239108c6980823084bb234c5db409d881e2ecc27d825d1702103c5d983b10bc21f5c02a807900ae01dc0298075013a2a5c46988d514fa15c486b8b93043a1e245d789cf10122a046b48b8e8bc30ec402a807900ae01dc0298075013a2a5c46988d514fa2e4c10e87f30f12405c4e78a811ad246f45c786630cd20fc45cb457180f201dc03a805700a601544278a7c881f103c2adc8cb176d103e02a807900ae01dc0298075013a2a5c03c807700ea015c02988cd1a550c5649b831484bb027412e831591ae2eda12ec8db025d02762b8809d176e234449e409d8ae22edc03c807700ea015c0298055013a2ebc12e827d90ba29f212ec09d0bc22eba04ec3150ae209741388887204e09f404e8ba30f6223649828feb081e2114680820d0b76156c98788b51eaa2c6419a82ce813b09f48138b810ae22edc12e8271225a103c1068269013a0a045c5409d8ae22edc12e912d047602744e78939171211f49d88bbb123e2ecc3e383c9147618a67958af4850324945dd427da04e0bac12e912d20522eec12e8571176e221c4918925173e2e2ca229358813b087404e809904fa0a041d483b1075e1fd45c58bb316f254345c7431584e201e403b807500ae014c02a8ac70c7229f43148571062918e61388ac70bc218a68138bae8bc315c45db8933119a2eca2b8c571175e232c1ba8bb28b57232c5d9458b91ae2e022b8c25d04e2141a2b6c23b2259141e4438847108a22cc4588b3f060e17642dc833900262c1c03989130332352c2e4425d80f201dc03a805700a6015412e8a7d0a0e2ecc2b688d711aa2e045c983b112be0dd45c78809175d15b65db805500ae01d403b807900a6097453e893d0a0f201c4658315175d13fe08b939489f72eec24ec91f176d0dd64938bba862b21745db42ab8faa4e541c6425d90062e3c40087d722f62ecc1d888e70cfe396a11bccef291e3772111cfbf0fd633a210cc1e70eee52c2109c3d32cbd07fe662867b1929051e198807281b3051c46780d9119633bc35582132b15051e466814703fe233c8cf8c9501b2232c67793b919d2565c468821300ce2f7c60e8f1b0d2e30e419e839918d6329c218916883ff334446780d903fe329c34b92a504270dd40a341ff919e002c9028cb719a2336c3c38c810fba467c64a80d9028e199c28992a11196565c41088d119de2dcc5ef804f183a1ba40ff90c3150629341088d6b16ca0aa2102c0d31b8107fe0a383e3079a2f7c3f08c3881b34a7c06c814715ce127206cc8cf093a03644658b5b16e633bc3588bdf0d36409464a8663198a233466888d1183a2d0c5268dbf03fe518c60e81470d4e30e48c3825d1ed907fe02d814707be40946538cdb00161e1cac28cb71f062abc62940d9919a036434f8ca7028e12746408c9519a24a7c46582ab19de2d6c7b6896323aa336a06cc8cb009e12744668cef028e3344a31805d87be0cdc41083db11a20ab4104823680231a5477d4005942a0b4c0088ced00ba2ffc92a900d19a200147fe907e800b07fc50a842b067e004402e82d319da2ffc8068cd101b2084c7f1890728ae22646748b75004a24e45118dad11f2001410289751d4a28942838ed6840b1ae41a785b50dda16ac46c8c95240a545c361862f0e4619fcb108c80800b07fc50a842b067e004402e82d319da2ffc8068cd1069e241ca2b889919d203641088cb7242600142d4881b10b21ec46718c2f241a23642b68013192a13fc3a496212a2d00160088a1505a633b402e8bff201a334444c842b067e49541ae80d91fc62dd449c88f920fe00944bc8aa712e2084c7ea80cd144a00147fd41ff85a64fba02ec2d303fe01749f741ff85a607ee483945680bb22640088ce9066e01741698ced01b224e450288f9067e0d3c10283b329c62f7c572858d08ba3cfc84293d123ee07ec16d8cb702c207fa102c011142a10ac19f835d040a334410c8bdf01a641fa10cc899002233a41028cd1102e10ac06c8211142a0cfc1ae8aab1902031419b805d04e2009449c8a051b5a07bc1ee8d831e7e0a9422e8d37210a07340fd82db029e088c33186a50d32270464a9025014a25e2102c011085623e406c821105a633b444c8ce9142a0cfc1ae8aab1902081405680c5066e017449c821f042e1fc40ff821917be07bc1ee8d831e7e0a9469b81cd1d26053a10cc2d3002222646748ced155632043f88f28840b2854215833f06ba22640088ce905a633b450288f9080211746c18bdf01a63254555845d1b062f7c640868b1d3241c20ffcb75004a47dc40b880b196e334466d8fb92071050e350916280bb22640088ce905a6281450a88f90856241c19f93ef28ae0cdc02e835d1c5a06145ef85710801017644c801119d20b4c9f78337120e515c6768a05069e0ecca718bdf15ca11742c693d11e7e05748fb8cb680230b4c9f780d9004a084444c82d3127228146d688f9120e0cfc1a783ed09f6247c672945703de00445fd833707ba1df4b2f845d281e42149e881fb05b601740ff8ccd0446205c4de89c11e7e0a9493a8d3703a208644bc85b5028602e40b08cb3040a324437b8634840b1bfc3b7414383de1df419b83dd102e0a9479f8d3703a206a46e582ad2cbe241c10281650342050c35c86390efd) (ReplayFast.packedGroup 6 0x32c7eb930f263e18440938b0f00e633040cc87270d8629a44dd89b52b0a0cf438e8c4e824f232c46b8c1920de018c02a807f1226235419a871b0432180c45b84bb2a4a11740e889af090a2b74a8040cb9196235c60c906f00c6015403f891311aa2c14387920d1a7a06dc366833500262c241858d3300bd018e0658887108a018c48985bd024e3c0c58287030c0a445a093c887108a018c48985bd1196032c9718bfb108e31f483788d7183223546488fd7261e18443ea8ae1041a0c3c5ed82691e9a41ac2cd85d920d2445c9b9902880c7032c443884525c601444658bfb108e31f483788d718322354648843f160e113c228902905a616542c885b91fae22dc30887d5065e12b42588ae10a6e0b3c0098bdb1c3204340a54055919631f4031891300aa01143868b050e062af202ac8cb18fa018c48988d7183223546488fd7263e1844093833d067e30d462793b1234e11f40cc8ef700aa2bd48f841b7919601148328b04824f1b7c63e8cd70fba32442728787136655d453f866329b2199c33c87a91946330410e8be50e2e1c64a548bfa80c7232c46a8c9109ca335c3c388d7183210fc5838c4f05a60cfc7eb8611120a018c093833713662fec53f8e7e80c7232c21f8c4f160e0b4c7eb890511aa324430888d718320cfc2728cd70f0e180466080630cf255d2093c053119610fc6278b0705a63f5c48288d51922184446b8c19067e16a420e8cd70fba13943c3883116422db445b8ced10da2bfc4d988c9151a29fc50688ed0f721eec3d4850d03f2087c7ca8437210e100203fcb07119617fc4698ccd0196335c03f8bfb1046428a065c887019501fe4658b0719da10fc62782d31fae241446a8c910c220cfc093821d0fbe06dc4d9807e836f0874093853f119623546488b0705a63f5c308843f189e0cfc2d4841d106223fc0db8ca31366279c1ad82ad1a3d0b4e3868298855b2c1c2ff88cb087e313c19f841d11aa3244855836117b6031434e952f1fa106de02988cb189e23fc3ef821d0f660cfc6488b21113e241c320860f1ffe017c4d98aff140e3f5c4f38a5b151a1ccc156904d21560d84a6296471f9218ac06682dd20020ffc0db8f32855b014c122873311fa18443ef833d072e08744db8a25136636fc4dc89bb139e27d44f39481021209fc927835b06be011c170818b0c5a25a2093c8cb1bf21e1c3c48cd719be032e4048ee70a0d026682480fb24dd015e465805701324e94a20809900ae0f7c4078887207e3fac19b85611171026602b880f163a1a9c04c805707be233c4688ae91196233406c880f2bb22d2c02788f10926198c11d80cb0f8e1de476c82d3186e32949868bdd01d2049a065c057101e57645a5804f0d4e02641ef88cf11a22ba446588cd01b23cc406582ad05a7248456b42adaa822982093d0c3024e0e646d6864481d33d8465240cb8926096407488910026079c0658331097e4cbc15640e98f963d1485288448133015c4079239119a234402b880f092a013c12e80990a6a3cc4074801284bb3c6c02e40e9abb2079c3a686972651026640788cb1fd61f2c44892d50d2e510202bc80f00ae232c7f5926480af232c4678b730d4e234457488cd01b2203c284805705aa0264932912d047609743e380e90503119453040e99db20a040748bc718b2315c62d91ab15dd03a619e82d50862371c4fa8a15144a3af40744281984e2f0c6128c2901a619ac3998b9c84bb05b4811825d18d230dc5ee8c931ab2329212ec2d313ea493c4928c20813314cc29a952b1e62004c407912d04b2232c089849728d1015e2848f31101e0f8c78b80570f9a0964a95959701324e3434f889b021a196c0e28153051e2114a4e930e8133232c46788cd01b2530ca7a892518b2315c62f8c5518ba139439586f32595015e465888724c90126a619291194a438c649930d259500860298021216a0122029c053176602645be88d104ba015c5db828122122e2c5d788cd115909765dd805317662e7c491855a80af16ac029cbbb00ae2e3c24e8b9300a62e8c48f825c893b235427d440f8c024dc218ac5fb1e821dea029c67f00a509f63889120813b07943c2405780ae2eea044c3370111015e04c8b7d125224ac4938b9f00ae2e2a044c3dd24e501e6044807280ef1ba472c40758712406c1c8405795562eba02ac3c51d9e0302029ce9900a62e7c4948bba80a702645be8315170a0e6c1d383a117022de45c58053066e02741094053975e01e403b807500ae014c02a88d7176e236c13e4315862a2de41d9840e86eb205c6f8431587260c545c083ad171607bc04c8b7d06ea2ebc6c1858d177617ec48f9089176d0c5618a8b8b03de12741ba8bae893b0c545c5809916fa258404ec44d09f5026604c8bb3013a0ec4207cb811776235c24e409d977602645d9849d0b1602645d9834f177601d403b805500f2014c02b809d1f8a1f9c13888d311aa29f471a8b930f0e08744e78a81142a24ac49487a911ce2e2c5cf862b0cc61a0c334835f16f22e5c19e925b1709026604c855a8137034c3408d80813302648848bae813301d403b805500f2014c02b809d1f8a09c404c809b05022e2c4668ae911a2233c53e8b93001608743ef8b9b0c221ba42078b8f2a1a2de41d780d31c6a3a344e78663142a40fca7c83c91709103e03a807700aa01e40298057013a)) (q (ReplayFast.packedGroup 6 0xd45a8866911ce249c48f892912560ee41d88b6916e22d645a28b31175a2ce201acb7500622db40228b61006a0e941dc83b1076a2cf45988b39168a043c1449245012614d41328b5f05c100d60228b6116ea2d340188b6d124e257c4738b691692198c341867b125614b44048b3116b22d140f786031e7658849f3946f22c6537c6cf4033902214b434e8e40806300cc01a8b510062016c01b8b59119e0b545a64037919e00d45a88b75008a2d8401b8b49101a232c5b8803100b62d347f8866b16622d2c4928b44806301145b080371692203401a8b51006200cc4cc81b7168a0a649d2803f0d56233c5a58b35167205fc5a68b31295e034c335813285332d64465829916e906de4658b75124a2dc201bc8cf006a2d440188037169a199c1698b31119a2d74272830b16b206dc52f89d10aaa1fd43f68b352b2e2da2185cb4d119a2d74272803516a200cc4658b71249a293402d82d597222dd2169c8cd05a60e4c29f8121009e00d40228b6111a22ce41d583af07322d1459a8b3d101e097c24942d3a0f600d45a88b4d0cce183c018803309ca3a54069849c806b01145b088cd006a232c02b866d16e100d659a804516c24fe45a488cd16ba1fd401a8b3111a22ce41d790db139e2a044678b4d01971a0406990e4806b01145b093f9169223345ae8035006200cc5a3869f11a22cf459c833d26122cd41cb87f5043a2e82022c2d3008a2d443d980cb119e2d340058b550c2210dc1858b5d0fba1f7c5a48b3526923c5c34d8ee11dca0f644658ae9167a0b544148b71067a458221bc53705a5032e169853705a601145a88035006258b45468a95150204a41858b5d086e125459a80cb21b650341d78b4524722cc224ac4372c5a0c2c5ae8a9513fa2a4c1ac82d3008a2d440188037092a233c7728b4d169213942aa88cb0cc62dc4478885d10422da224ac393079a20a221bcae905a50c2e46682d396da2dd424a830b167a0b4c59883a709f600d401b87db1af62a544fe843685a70b841858b3d0aae0b4c01a80330ac227e496d8b41086e0e4c1cd83a1074a2ce45a28b350872094221bc033006a247c5da843716e1158601a8031006e37a45488d7b0f7e2d7443688b711620c7440b8b35074a0a122abc30b0bde180c5a48557167a27e448f8b7111ae4ac41cd88288aaf1f9401a8031006e274454885571af619fc99a430b8ac201145a8830b05c2162e3a590c68ac30b840228b5106161a645d88561002515c64958b448ac3249c4958b69168a1634197943c8ab7180ca1d430b8ab62cd459883b90fce239c598868306162d322adcb310ab62ce4493892912562da45ac8b451556526c5a4455b923e235c5b8449d91a22ce2022cb75093a01141698b6c89f72d7448f84fa808b01145ac88cb0533248c5b84045806e00d414c8b550c2e00cc399864f14be2a4402285370f81011624e80450c821ecc436887316d223345ae87dd0fbe2d2459a86ab0c06565c77088f113d222e229bc78720f5127614c8b550c2e00d40198037093a2db429b864f14be2a446bd907a8a6f1ccc06c449d85322d5430b849d169a19a49f48787024f2d7409384fb91a62dc224ecb750617247c89d429996ea42645b6829905c324a45ac4299a1322db45ba829905a70b8448f8b70853342645b68b75123e2dc438182d30cc642645b68b750f6600d4019803705310b4e84c8b6d16ea1ecc01a8033006e0b4c5b8870305c20c2c5a486730533249c4958b69168a234c46a8299169a3984701430ba1322db45ba830b092b249c5b4443791ae2ce2185d09916da0b4c5b882e10e0600d401b88d30c062d7446a877b1af62d343918a930cd226e428f42e18fb64042169d099055b2db4093c91f16e9011601a80370fae01145b682d316ba35ec54989b9024e2da440f82ad1691049e1698b5d008a049c5b642d3808a2db440c8b4910262da43eb8035006e2ad443987bf152626e4156d05f036f19043338ff08197032c5b48b5d024f21744658b7081972d743c387d7103e20845a48b35043a35a482f40458fae1ecc01a8033006e23840228b550c2e032c5ae8d7b152626e4327873316e9032e065812716721ecc470804516aa185c3eb8035006200cc01b90d122f2239c52f8787076227445488b5d166a1efc40b881d16d22d244528556824f049c33488dd1699049e3d988e1008a2d5430b87d7006a00cc01b91790f0e236c5ae40cb8cd223645a6407f984a19a4613406380a6191c7328a5b0dce36b450a802a80bf5354637867f1905015616682c502e2059c2ca8072802f232c46a88d719223064837806319ae01543c3807f12261b7c676805f00de01c459d85bd0e2e170c7eb931f108a212cab88cc10c2221b444495250e4e005c1669641082a055c0b8911b09ae14945348509194633c424d9228802f313c167833f002e4b04093954280bf232c46b8c1920de018c02a807f122623540658845109654941568b05036e0c2cad0805f0ba634ca156c8cb11ae3064837806300aa01fc06588452a4a21b44258cd719da244c3c388d519223f5c98f82ad066a1c6cad08219097e12ec5558add090a0fa2156c6110dbe2c3c0398cc103321c9c0938c35067a4b0422e846f082a313a093cac11e9a313c5ed833f05f5032e03188cb19ae235c60c906f00aa01fc67689130dbe1e1c46a8c910b02) (ReplayFast.packedGroup 6 0x13eca228f51100e32b4477832f04d64d3461448ef8f0e0d4e1cb835289f722b4575805118e22fbc4668cab2a4a22ac27d88cf11e22f3c6428697023e2b82249c60116d222b45f788cd1956303410e88b716f222eca92881f03ce3a2425e83e111de09f4968430d890211fc25195250af50b4e06c88cb196a2d745b8849305a60c32249c0d9119632d45ae8b4519522d6c5b89525110e12040f38cad09760c745ac430d915a23445ad80d9119632d42498b5d168a32a42bd831d16b232b440388cf16be0c325acc8d1181a22b45f7849318520e5c19e8b4519522d6c5b488cd195608744848787048a09fc4e78fdf16b115ee45b85fb0c0215ec0094493968a32a45ad88ad16e218a45c08489090e549400985fb25fe124a5c0cef70826105416282cb241e2de41358391038e2df6a928df500252de640393888c530f2451d847d0c524ec25bac1ef25052dc646588cd26712db64568bef119a32ac10e89f1119e201c6388c8516962f3c1d795ef1cf12da64568bef119a32ac3fa87df18e227c46564b658cf23aba5b0c92301b12d7e45688cd27f2201c91c941a968b2d1406c4b5d924a316a5adcb5519612d664678c84968b2d144918cb496ab2d1446691e0915b22b45744b5189025492456c8cb196a2d441a788cd1956217465888ad2a1d2d4662d8b4d924a03624e3c4d5138d2d2656392ac968b23847eb4b438c5a2ae24e3c52f28f9093630589c704992d061d18d42831340a442487c523e902360c4808c967b38ac00942758a2609d2016c80900592a5e1208a9684df02440478539003609ba59dc11523812ce60948a6c966f0adc4754b3584b2549a598c38501852cb64c685dc963325fc87092c50025069e07181a68baf01842eb4b058cb214d4994495d81260f142c6895c943f0e341c5823b143d2bf607586da957b0f644d94ab990b621642d54ab58dca262a557cf7117f6484461a4aa79f6216aa54bc6390c1529f637989a894bb3c346454a1f88ba27ea50cc62d0b5525366b482e3129927fe30285aa93f755445cc470997f224845fe406397fa248c5f840318062018a029c0530e1127a60298ed6938300c40298e148787014c01883c2934f00c402992dc88d700c4029846a9317014c018935281ff00c402980fe930300c40298a5c8843014c210497d80a634ea4bcc05300623b2a217c053006210ba4bac05300623fea4b9c03100a6400a288c03100a61442266c03100a613324b8c03100a6345a4b4c053006235fa4adc03100a6460a4acc053006246ba172c05305c9255601880531c4125460298031134d25360298f568e8300c402987409297014c88846f180a61bc24a4c0531bed24f60298f32927700c471f493980623e3a499c0531f910db6018836c8df7014c37d447b80a600c423d45ad80a600c42d648f980a600c471b48eb8062014c7ca48a58062466a44dc03100a6434a44cc03100a63fba414c05300624cc216fc05300620b7a40cc0532675204e0188ea49003014c0189188805700c4029802a805f00c4029802e8fdb00c40298a188fc300c402990ca8f93014c8b847c7806240aa3dbc0311fa91e4e0298fe48ec3014c01890548e57014c0188fca8e3b00c402990868e37014c0188f968def00c44ac400980620022379c03112a91b36018894c8d63014c0188fac8cdb00c40298fae8c7300c44a8462d8062252a315c03100a63412305c03100a62602302c053006225f21fac03100a60fd2040c03100a602022ffc05312b51786029897880c3014c03045dd80a625d22e9c05312e516ae02989708ae3014c7db456180a634222abd525108905461f081508aab565ca86801c8a6f144c3338e6487ef1fa41fb44fb83ca1abc0a988f11152073c3c1449d91d63f045f9449590a6125214eca81053a12566678c931a9a4c343d44493916e3aac19c44378d5a3502207c38d24ae0e221eccb37189d0d9641185748677204430542999e8e52fa144c69d0511011602282990617238446b869d07a60a24a68430783c604340a742e188fe105a119cbb904650b56183833a855b4bdc65040a191c2239c0508bf9237a332a022c04505332384a2c404591ae2384a6883d305aa235c17085fd07b20a641568aa90b7a1ab40f794030f0601c402288b10aea488414d8757029e0c2c4438dcf00364c72185c36526c64e8c29387c9041e036a022c8d705c217f45548711008a0c2a1ecc3d3055a235c17085fd03de1ab43c18aa90e22011421c84b90902004c2f588b106171f5c18592e91926247c64a430b994e247c65242e18d5a112c46e82d503de00f41e991e50c06458c14c871f11b6038417042d591c20b54b10925285c30da40a782e92826106216ac3d311c21d1c3a48013055a494a169c47f1de10ab63019306808b01141d288d7186e247c61c42998d5a07bc97684b9051253c40e887568513180c9769307036f1d2c3a68012808b00f475f403583de1772018c03516e200c4156403591aa00c45b68b750ae22d340188b6d036e2cc43418035166a2dd40228b61124e247c4948b6916e22d64405833715562d240278ded167a0e9c4698e9916b906de01a8b3516ea00c45b6804516c2249c48f892912562da45b88b59168a0cdcb30840f160d049e29686950af900d601a803116da1fcc093403f9e9a00de870937e806b2dd45a6803116da)))) (q (q (q (ReplayFast.packedGroup 6 0x5444678c93010e032c3088049119a2344acc8299168e329214ccc7f119e324c3338049079e2334667815117fa1fd40288d4d19c2021c0658611261a33bc60d95351d5e12549488a7f150e1abc101c05b1b7e4664745863282a301243538049079a23346a68087019631fc4678b731926333c6778cd9291e1f7418f8ca502a21a7c0878fbd0e46287a0a8cc7f119a333c66c87dd19de523c4688c1b00920f344678c93010e032c308930d17ba013c34080d30c66508c5268a53104235ac6a48b99243a4d0a043c04918fe233c5b98c93119a333c005805902da234460d833f24662ff4a9a87f5010e338424a8a890be205445a390e717b90546a8886b2810f23346678c7f119e01249198bfd0fea2344a9a805902da306c19f800b19264c345b98cef010e31a4a9b83a9083e456450383ff125e0abc8138ce6810f021c0a880490792233c00588e904061d145d88f030cb2163459583888407233c005808700920f24466923300a2234402c92cf03de3d342b98153272a3d142c64151919a233c024923311a205fc5a58697259d021e467800b119a012491988d100b25704a349441100e221c8968b3f258a3d341328087002501264688c37119e012402c816d068a002c0a882990d3e544435788cd199e31fc1018bfd0fea2dcca9a86b32882221c40385c91fd64abc426404982a20a64357869f2896233ca888ca5119a333c63f820317fa1fd461b8b7319264a4402489630a123364a2088d1100e306ca9a8feb067a1aca14cc8cd199e31fc4678c93186e080c5fe8bdd1b562ba2101c8cd0406013c14c946900ba510216fc8cd02e50a6614c820302a2198c46688cf19264c3434b82df02e632d216fcbdd186e329407c88cf19de466452d8dad11a255a214cc20317ba05443318c37119a233c649930d0ad9080e0a88c7f119e324c4668ccf0d5e1a7c652944b04063364005926a84070544357869f119e198c4668c93261a233ca888c3711a2306c19e8057119e2dcc64988cd1ada3534948957482a30e7c16f815126122ff20a8c2df073e30dc46688cf19264c3463f8b73199e09c43fa805115d20cf410e8151040631a43599265100e44b411d82988d67333c6708d4d21ba125214cc8cd199e08741cb833d19de233c5b991a513ea27e45128de91a9a1acc13f420385be0e7c1f08203119e2334649930d186e0e7c6678c7f0fea09c40288ae902a208741cb82df112a338414c823b28820f8419e91c903de03140a9835f01de3c2a14cc3e104e2014463f88cf192623346679441239207bc06281531b72199c652959d160a0a6432b87d482a32334667821d072e0cf467788cf1926230c30892f90f5232d44fa8a8900b217c40b6835f15c63e840628c6901de054216fcc37119a233c649930d16e6333c6778cd90016032c308880f17fa2ba41228787072e560c16f480f98fe233c649880f0cce329433c8cc30016032c30888cd199e33643c3839f19de30dc5b983e32b2e339c8f38ae9067a26d45128acb151a499456181ef0a12567432c87230e962474009845d1a05203e1cf8c37101e2ff457488cf1926002c0658611119a333c66c878719de4c3463f8b73164a0cf45ad8a252c4a26cc54692910dce29fcacb934319ce087c10b8ac30a1a22b2407c8cf1926002c0658611119a333c66c878719de30dc9868b7304e209144688c1b289a0e5cac1439f919a233c649930d186e2f7463f8681073e15b643888cf1926034c19e8b5a873f2ba461b8bdd18fe233c64988cd199e36ac5fe839f02e7015c0b9439f919a333c63f88cf192630dc5ee8dab17fa203c19e80d316aa31a41cf868119de4c345b980cb0c2218cc5268d15136646946a6856d24c92d5663f88cf19261a04466930d16b22d5457480d3067a2d6c02b942296b7233c5b98c93119a333c66c800b0f0e032c30890f896ab31fc4668ccf119e2d546494b59919e324c4668ccf15ce2d564688bfd1b56306a5a2c89b0b5525f6452897c95d733648f387871c25293e2f3838d03a234da008c0110015276642389cb861e412a104c20904d524264ec862a915b033406a8a188d670c745bc41fb8dee272a031c90728d207ec7b691ad00c6233402b8d6c80c7241c0fd8f6d2882036449188d125b2326448d872300c61acc467950d00b250d45e8816d2cee0ebcada8a5521561b7c4f38d731fe51ace48381fb1eda510445691ad121237941e488f1119e293c359490983f60364491890700c63db446892d919322c341b5833d072e242402c94351f4e23340b68cb91a1e56d459391d913de242c43188650f1a36fc47c4909919e07ea456c1fb120e51047b688072359228e0428a8d06de35ea3f7c8a3260514ae62a892b190113ee462834106861ea4004961689272384a2b88e111aa33c2186c52b0bf215f2169c92b196d032e45688cd168a32a406587ef16d232c2065c0d911c23f5c65a8b5d15d22d544678c8519622d1465488ad17de233465582d3195a201c5b689f1169627b46388bcf1a920ebc06542d385a605b44708b551fae32d4215833f115a2fbc4668cab043a233c6428cb1168a32a448480d90f0e23bc61483c915d631c48218d69075e29fc5e789b30d5e346c76c42d3919632d406c8b5d119a32ac4658cb524ee0b4c9ac8b45195210744688c0d16e203644568bef119a32ac1868493095a) (ReplayFast.packedGroup 6 0x37ca14950d28d1037e66294f30c420494065935100c6326402e950d11a2355c8ef8a4d00b603649a780df23310496310935100c6326402e890700b223440b68c0f020e296ca34950d284e400428f80df81de1424a868bd11cbe30ac1e48eb307161214870405d8c420aa402e83e1050242b406f800b00b2201c0b68ae911e23fac91c81070cc6142464c806314b6147a06fc2a9215a18844668d0f197201746398d5101961b8c30881250d3e3f0c91c8ae715d230ac4038bf11cd20cf465d932b043a037c3c396250a8a4822092d0ad0c4223346878cb9050231cca618c9900c6049440391f925950a0646695de824b18840058cbb0dc60a0202ecae9009e18843438bd1055231cc1a790ad01b20e7c065800b00b205b4b3b842b020e266c4fa8125185623343538cb900ba2fc446194b8824b0d3c31080cb00b259dc0b680d309220e6478291d71f4211bc7b589e7047635cc1ed8ec517e236040c1907703be04944d8439f855242b430888cd00bb013c5e88c7300ba569a154c90728d10a0664c806312c5080e37096248093232c01540318c72276a015ccef119e012401582a911a2080c1cf855513e24fe4353803105010e7e10194f719dd080e01588cf0552234460d8049103e2dcc64988cd199e33bc592950d17ba4fe40698ca52a2219ac16f8cc328960e7c5fe9535075e119461b83c90ada231419f8c5100b228ec10180ef14b649622b6c35f13ce016c4d9864723f23532232c66b0d821bc21cfc049055200ac9fc82df2896330c652950d17ba233c4688c1b1926233402b86a71ada30dc948918085bf4e944f842a9809200ac40f88cf192623346678cd90f0e0aa42aa86030d562f744688ae901a60b7c573817f085a2ff4a9a8c370a122e9216fc2a90056012457488d10d56207c478855517ba233c649800b019618444668ccf19b21e1c5b98cef18d200741e68c3708ca0cf42b28a61144a107c4fa8c511c6203bc150865b092e1c8c00992c1234e523a154c871119e324c1548a65194a002c66193672522032c30888cd199e33643c3804900562dcc677834f05be2ff4a9a87df1506137c1cf83a9aa1a53da1cfccc319262c945ee941101a60bec5268e651ad6016c28d8d2112d10b7e1548ca5119e002c9488cc31926032c30888cd199e33643c3804916e633bca348f1717ba504457782fb149a30dc19f805b18a24964077950485532ba4024869b119e002c9488cc31926032c30888cd199e33643c3802b103e2dcca34923911e22f741e4839f05f500ae015944081d31e1c736402b919e324c01580490022032c308869b19ce2dcc4668ccf24ca4fe477088d119b2479c5fe8e552a6a306c3c380e9186e0f2468d8bdd01a60ebc1018a8d0fb2377411d850907123d2c3a5858c8407233c64980cb0c2233bc50a8aff06c6314420e862881d31e1c1228e69067a28943ec402b8092233c4668ccf19de3294015800b00b220340b694410d5649944688ee111e22d2c0bf953507262f7461b90d91bae566a018c8cf05be002a015c04924ca00ac9d294408057499467780e90196329467388cf16e6324c4668ccf17fa234472a8c1b04062f7433580d3075e00c466c91e7055230dc1e48a1f01de466452d8dad142a217c01542a9875e03e419e8aea8063233c02488d11836324c1018bdd01a62ff44668ccf01963294a88866b19de03a41d780310a120134932880d28821aac0bf92790036250a101c04924ca33bc07483e104060aa482283e119ce233472a8cef119e2dcc6678cd923ce27eca20845d03de2dd488084bc8553080c93283e1119e234460d8ce7119a395467780e92a222dcc66782a919b2479c3c38a7913f62a3422e8a2507120e7e19e8c3685530f848228048840708ec024926507c2233c4688c1b17fa33bc074951116e62334667904519b2479c3c38245186e0e249a6845d1ea605b20a8c1710829021e5648a23159629443758631030a1b12024c8d11836012415483cf119a333c1cf80512a6a0ea4043869f021e3ecc67f8fbd071a454c95a408782a2021c46688cf19264c3463f8ccf19de3294074866704064a444b192cb19b214244ea420398fe233c649866700920aa41e78087019623349868cef0d5e080c478880726850ea64668ccf18fe2ff43fa805100920aa41e788cf1926021c0658611261a33bc5928ce728821abc2b68b47194a199c101885f0f52487c430878d115a36e431983a9149a31a402d81ef1c724662101c61114fe080c543456d8552233466788cf18fe021c06594410d5e2ff43fa8049079e324c6778cd923ce1e1c18f856c873f012415483cf010e032c63f88cf192623346678cef0d4e33643c387dd073e479ca20831f0d5e15b64158ca4873f0aa4043804918fe233c64988cd199e565c661929126ce258c3a98ca48553233c64980870196184402488cd261a31fc5b98ccf19de2c945ee804f0d02234460d959915c2034c3198a4d14a6295c6b58d4912ca1a9c66c8b5b26861e1c3ee8dc106820d0c108821f06aa0d4462882a9047629e46bd87bb19ce1434442825d0d9a144463489e303ae11a4190849e85530f34154934d1042499214cc2570e7d05464678c93010e032c30888cd02a20a6446895988533233c64988cd1a9a021c0658ccf18fe05445fe87f505323364677948f063e329445380488533)) (q (ReplayFast.packedGroup 6 0x125e0058048886324044da86b0885b3f6c5d443f19922184455843e39afa204a1efc5fb0c0259ac2258961038607b469b8558879f1a541e743c183de0f0421c847d09710f3e29688091c9e51bc08a865c879b233c645405780ae01221d4caab1b061ad21c1c335252d0c4619e914485bf160c37386c284c30ef430085fb0b1a344a08fc4a110da232c831838305be0c440f788d5023e01747cf8ab702e615a41c9826085bf232c8318b070e2e0b7a1c1c913160e12844659063125240b40f7811f22410c46465906305bf24a4816426192be14ea0cfd121275905ce30192bb22c5047e250886d023e2c3c3b99116823f198c25088cb20c621b49d686011f5216c445b87d71c8a0cdc708856880bb0cdcb304057919e00e606c95090017002c669401188de4802005c8cd11a2015c02e80d9124a248400889070c422dcc01c811f001635e4065861104c21abc574810718aa317c5f38c6124461e1c10e8c591ad229fc4d9833d21424bd2083c6af001601441f091c903de054c0cf81cf02e6041c7b1426195d2017406c801100ae241c4908039023e188400580cb0c225554374892516e61d641308c752b962f4c5f980d300860ebc99991bb149a295c0b6805b1342020c0998e871b4e03bc32e865b092e2dec3a59525236a004a130c6210016032c308878705be2f2462a8be9075e08741308de71cf10986005826085bf1e1c310800b0196184427282df178e2efc10e907314fe26cc130c33f04c10b7e27287870c42002c065861101a62b843408dc117ce55d4130c16d067a0f6ca274039982e00e45ec8c7b19961c243d580d30d0208741d788c71fb2439208fc26100ae004402e80d90c42221c403912d0f962ba44788509167e198c35786970532357c81480590196047c3748e870e66399496580df01a613945e94299812e4292130c05701b22484008890705320f841e48261182e2f6463d8ccb186636ac38442618532015c44388070792098214cc05701b2249400886212926301462a8c5f17ce201c896821d0fea08ec14c83cf264e2f1c4638dea8533201c443826193b244b202bc05711a203644928011120e18845b9800b019618443748261079a0f8c1ef8c21180a315462f82df1be63182130c8d100ba03644928011120e098478d882118aa317c63088f124461a5cadc42618c42002c06586e90c22234402e80d9124200444838b73182e524c01c8bd918f6332cad980d324461a0427287dd1b8258943c392bf150605b419e86972b3a08449ef8261053228ec3a58115138e1962055c0ab06f10b7e5e3868118a909b603892fc841f211c96988b6833f05543bf878325ce068cab6417f83ca042c0a941738d5e2d2c0f783e102a605cc0bf9153039e12f445792ec82ff0f840f78b3d145505ce35781ef07c2054c8e480910bf628ac97687850bc6179c1ce81a309ae38648344141802617ec3a594ba820f07bc087832f2cbe12f48df81a104da0c441078019070500864bf90e10f86004a00ec35f13ce27bc4d98dbf0f3a18d2008c8cd00ba1aac06c8621028205b40bf8555103e23c4574810714b604b400e83cd0022008449284d0804305cc00540118c4201740bf812d00220084065412da5660b7c3a5812c82ff05040b6805d120e18845b980d911a205fc00880cb0c220ea49d293f9256e0cfc21589210e1256cc01c8bd919961e1c75a417f8752241c02e88d1028205b406c93a5256e248495f87091eb6188408389f500ba1aac06c83af2b3619ac8dd8c33019605fc406800a82830174310890700b205040cf88d107e210b495b843108cb4e94355817f061e20341ed443181961ba431080d915ae217464d8c2d15de2f4a216c05d120e18840a0819f20f203621f8c9070c4201740a0819f0753524c06c419f80b21aac2aa860311a20b7c1d4877b0f0607c4973961b033e070c58b43a98d56155440f88f10752234402c875706f60714559947f1b410ea6301809103e23d0494c8f6685bf207c30182df256610b42f3916e8283188402c80cb00ba1aac1d492fb00424acc096c74d0281008602e93f907e21aac40f88f107262ba42aa89070c42234437486110a7e2dcc06c8759003a09c44928c6118422be462f8bc7067a1e1c0698565136628942198435149a279c4cc89f50c6a47cc8eb84e70fda174c01080f11362077c09643f18d56207c4789349079200721d4c05d01b20ea49d294928753017435593f501b2524c574862100b2032c308890716e6036409783db27be24841d443db879211f4314838b071210f457a942523a209aa187c3c908fa18a41c58389087610f457a841b061e3a021d4c33d19aa00e45ec8ccb17f208743c38de729f10e7e0ae80d70de6263a154ca2122350a069ec8660824b1fd45b240df980e034c5e44063815a06140b1405d96c2233431d805d00c61a6c40f8d510c42233457483f11972002c65d87870196184406f8bd1024a30ac19e8565136610c44f38c5d29f23b846a3412580ba018c40f869b120e23c41e4946881bf207c34d83f11976233465c8ae92a1a317406f8c2b079e23c206fc4310f0e35446d98b3317e1018e66280df1976188400586e311a223345748cb90f0e0494310935100c632646a88bd1284e19c470d8c2b149a016c4d990012cee249407790b918b9049602e89070751037e64c805d120e) (ReplayFast.packedGroup 6 0x233c465802b0016015c024880716962f2c09680d917d6010c60483af007205b400289cf0a7e322427a88e50fea0a0c4f6823b1a9244b424a8c8c81b304b429f80570092201c5a5804f119a097202ccad9122501268d688cb092e233c015942f092e036483e8497079a0124483869700ae125c096853f119e154464788cd15ce041c6bc8497179600e40b68049181200144e7833f00ae01e409684910c52323c4668ae714ba32245f588e509ea010c1d789e7050626cc11f906707c6016206cc43311962ba424b83cd00f2036424b829d0e66185c01c816d0092001452d812d0a7e015c28980830cc6193c07788cf293e07bc1f08153119a014478d8ede825b233c096849718d904b646688cf00ae1924465812d0e611926465802b00163b7a03ec07d02c918a601c816d11c223fc3594551892e3bb2268c8cb0056002c77f44658a26185c52c4433919600ac005907c87b7057c201429d919e320a091c909057100e6024803919a501664f290ce80732334024800b119e01643bc803880b31194024800b119e322414e80590246322c7648887100e51143e583db0f99048e02488cf00721194024800b119603644678edf19122fac3ef829d2bce1ecc58084d111a204b4604810709ea31b419e839711de2f2c21a84330086048c0848ba1139a03d46b5872b17311196467873e87b7272ca7043c993964f6c20b430f8c2e541c324429d919e016403c8709119623444668ae90056002c5f5906109ea0c3c1ed8c57079211f49a68a3b28ea036411d826501de0a74641873f08ca014463686290fea10f494391c91796527c1d7804323321544141473f91961cc6015800b28690a76015800b168e4fe408b8115179631b455283af00861fd414189cf053a4e5476d43db91962d34015430f80ae1c2402c83db061d1c26465802b00161de402b46f3867e057c4da91fa8de3008c01283628d8305b462746b381b233b22c1c5870b0628620a2d5391096211c24685e504a902be0878fbd0cc214cc9df8fb307223b0c0a28b3102e22caa055c0af01551a6e29480128ce30d0c31c40cb84be3d1c2c68cfc80f301e465480cb196624a465b4081810229ca0f8c6030d2a07c22acc605242e16b2169c559025d01e603c8c5b01960b4c65943118fe22b5203cc0cb19660c4403c8cb08c8f0f1c7054573863207442f58012862319c40658cb3062230342b98c7115562fbc1d886030c8e2aa45e788d5190a1a0c8de8fe68c8f032c6598311181a15cc6388aab17de0ec430186470e262c3c642844f066a22ec3eb88e70d0619a45e78c9703de588435984ba8ae7032c6598573196a1cc434d8bef0d821c4c4af8c848d831b04655869b0e12032c29f882d0ae632d43988cb30fe2244c9d68601117612c4379469b8e1232b40658cb30622303434d8d8329362f3a34dc573196a1c24656869b122610fc32383190e7e1bc437181d1091d1a6e1888c0d019632cc389869b190a50245e746f18d8215cc65a87311956129437889128e7f1b042b98cb50e6232ac323858d0bd61bc448984a50dc51cc61888c0d019632cc1cd83b1076630a45f78bcf15ca07bc34d858d201e1b8a384c647062230340658cb321c21c241cd83b1076630a45f78bcf090a2b92384c64721c2079c3608573196a032c6598cab0fe21bc49d686f39d264482378c0cb19661fc4389917f19091b8e79293ac8d8315cc7f04375866e0dd2359c319036d1abe7d091d701e2158202ac05510891a7e78f80728c8f191c338c5731969191e323869f19621abc33886af0d3e1a1c65846af8d3e32c40658cb30622303458387170c0222c445b87d7066e12c45f7878507623a4a353c6a7160e1c5c3008781096222da353c6870ce318047d493ad115e57a203cc927196d015616582c500aa004c2c88b8700f1051e5838ec1096e07b40a34647819632cc1888c0d0c8e0e6c1d88c2917de163465b86710d4d1a6e3898719161e1c5c22794a88ce30cdc6fa4647819632cc65b86470d361abc338869f8d3e32da357ccb70d3e32c446a8c85019632cc3018c710cfe398c7d446ab88fe52da34dccb70d36032c65986a7115e3ea4323469b8d3632dc353ccb10d3f032c4938cb28d3732dc25180cb1966247c65a8687a576244a323c91f19690c460658cb30622191a340c33707a212da338c8b71961197643185d28c8f235c65a463b8bfa2aa22eac6a51edd16c60db90c68ae7032c6598311923e32da10dc4b109660da20ddd3e721c1027e46c8c95013e086c81281ba84373654401908b0a5a1f4418b921924c619820ddc6b917be307461c8ca711a633bc23c81bb043627d20ddcc3917be329c07c80d919da369460e87b5062206ea23cca5b043736b450a8e1b121e3c120ddcc3917be036467680f90d0649b410d81bb126a1d0204fc8d31006236464a8c1d240a03646768bdf0d06369461c833d01a632dc2b98cef0b62459c49b91df229645246358a4d14ae314c20e945700b6268430184790a5a3cec4bf809f0fa213c42408f0f1fda05aa23ccc1d192a2f7c06980d919da1a0c6d28c39194e1ed48c380f9012a1cc418884790102285a2d8c0d929a115ce4fa8dad23be42ca253c259045215a425382a68adb120c25d45698452201496345598c0620242ea45558fca3a12063c34301e6031c82c453b9fda04ba268c8cf184a))) (q (q (ReplayFast.packedGroup 6 0x1e5c3ca8dad1446394c72c82df223602b449c494187ba12fc0d0814e922b1d4c2bc811f0f1e4b023abc33f207515ae132856a8c4f2a94009448b980a21c449b8f7307662f1c3ab8871126e3dcc60283b3178e25041c9848b18aa1ab44c7448b90e230141d98bc7128224dc3138c611ee623044a186730fca31ac406848b1e0e297c46a891518ad122e438893719ea30143f683b30c4e31844a08f73178e23044068c6b128619cc3f2889f0eb20e4c38188d518ae245452f8e17171a143c39181b9122e03bc4a882f5081607943c085ef20124dac4d1930288171c0c48986d90716102c24549518ab224f451980071ad609343df4915901a31ac6a48a9111a6317c3c3936b1ad2245c48a835114b1250e30794b318ad240e3de8b4f049a001c49e48c18a12481c5918f5f18b11d5e4b48c588cd7299c56f44cd918a133205bc8c7016d075e3089332837b075c0de40c98cd6032202acf5100a90b7e48082de8d731ae43ab471f8d721c7a36dc6b9238d05ee35c817a8b4b1ae42d245a18d7216822d3c6b90b4d05f635c817c80f31b6c03c46d98db201e23b0d56500f103ae07580788b33166403c47078e0e01e2387c70f00f11b46368807882d305a403c46cf8d9e01e20b7c16f00f105d60ba80788b27164c03c470d8e1a01e23a8c75100f11d263a480788e8f1d1c03c47458e8a01e2382c70500f11c0e38180788e031c0403c46ff8dfe01e22cec59d00f11d3e3a780788b1f163c03c459f8b3e01e22cbc59700f1006e00d85331285008e01189c08de30cfc4a843718fba0dc2235c90308d50f5e3788760844f0f5c11340b7918202da573c7f51d5d021e3088086837b1cd40de42758c2e09d201fc809007d032630a80c895cb0f1c75b49a7834a354a4bcc8ff12f125d66e2872a92b727c45b342df8c220b7a456c023115915d61d68b14886f10dc2ba40018002269a012c02512e904164088104804f009c4ad4939804e24e2571c1b7248d2b6e24192cc8c8f1634323430d90120c3256bc811052d2af63458e6a956f0ef4b034ab38b7639d2401c3d124bd04e6401813889ef1a8427b41eb8d4a07aa557c071231d1f4e1e787d2954b1a5497d452b8a561c2a03fc07f0e81088e11186b28abb157439f4a83a3461e7253ccf870d8125164a2872a94e73e243604a65974e1caa3fcc7f90ae5298676a86969457538c3594a1fa9461d4a50cd57d0d65285e9a2872a93e33d7435949d58386536a4e3cd770f85267e278913c8c4f3dcc49b862713322502313c393126e3dcc60283b30c4e2f1a4ccd0e1245d1b5636a80788daf1b5c03c46dd8dba01e24c7c87110463934025817f0c0635848478012931312241c54969a18e06dc12d895692cb19842ed8d330a71255e08783cb071924fe67389270e55002e0059062885b002c21643a980160ea21f8c00b07e124de0058cf6926b002c557492f8016267a484c00b2b1123ce0058abc87b3002c1ec48f180163a82029c00b00a513f600584fc91d3002ca3648e58016426a113c00b044d2386005922691bf002c9f648d180163fe2467c00b20251fde00587f6919b002c69a47af80161eba08cc00b0231232e00594d88d13002c34448bf801636da112c00b044922f60059192915f002c7cd48a7801658fa451c00b1ffd2256005953c90e3002cadd485d80163cba426c00b19f5210e0059442905f002c686482d8016540a415c00b2a01208600595768cdf002c337481f8016514240dc00b19f1203e005925c901b002c98b480780164c623f6c00b21891f660058df887d7002c1f547c380162fea3dac00b19811eae0058b208f3b002c63347538016337a1f4c00b07d11d060058c348e7f002c67247318016237a395c00b19d51c2e0058c7c8e13002c65146cb801633c235ac00b0d691ade00586b68d2f002c648464980163062314c00b17b515e60058cd68ae7002c6664551801620ba269c00b105913460058cf2896b0a9c1ee804e892f002ca2b40b78d861b240da80b6816b3dd430b80b520a226dc4dd86c485330a643e54495904637ea219c82300961ab48e943718f0e185c56a86730a260dc21f2c60510ca0f860ae85aa879b275c3169113243d0dc651288a2859b002c6518c7d18320f94666429d8016517a12ec5fd0af105b600590fe825b1ec446d8b4880af015ca1c40d9960631fa02ac055108d015e991898900ae04b407582cd108e015c4c4812d01d605d40b780d92cb2480c03980130e163d62096c16d00af002c12e812d00ae23cc359859f0db6206c668822312ae1c8c4c488bf117a106c20a915d06e20b2c26995132816486426b8845127e329c284886d110e36bc66d425d825a167c36d89570ae62c2a096c00b1312097420c82c5025a353a12ec00b1312097498b800b26b2165ca2b8d670e022bf212ec00b131209742ce884308361aac98b425d8dba002c4c4856f096a2bf4096d51328ad03663688845131204b407586d102ea2e544c4812d01d61b440b785e901b104b63688d851311015e4c4859f025a015a0b6c59f131204b60ba8557020f002ca6840d995b6170c2b7807280af03640058989262e515ca68951300ae1aac8ae40d98016262436d85971cba353a02bccef28c24834991404991fa1b2a01cc6830c5e18c4068895a80570d148b68bbc8017234426888cf119600ac0059435119a) (ReplayFast.packedGroup 6 0x1a2433c83f30e15029e31087b50c5223c407781da800f1e6453387530d6623ec4a1829d10ae21543c487b50f562c2c003872312121c9c397872d11ae1924092819102b627ac05381770c560ad44da87890c2a184c0ec80610bfe29044d48e2f02ca2bf455041d98c2618543c48429209a0ffc10b8a0900122a745208e2e82ef27ac3c985d3040e413410b87c6814f27ac47d8789110226d48028615014d056e324875311f61eac5038a9b02b60ffc0bb84291689056e32483ed0c421ed43a987ab056a0adc31587c70f26174c0c080d50852210c0ab815b0db21b74029870d098201cc2d191cf0bb214d488b88cd109a45220c8c46f04721d02092c64912121ed4359872d0e5e1c8c3a987890f56002c0928a071536246c396872f0e4e1c8c47d875d02ee0ad415b862b0ba61f1c4d98a4d2a5905de203884102ae160436e41258ea61e24359800b10e215e431088fb13d62a3c4da90050c2a029c17a94c50f860cdc47a87d7104621f46e4870b0e8214244ff86b70cb1029e3d5862b00a6174c10b904c800f1d4c3cc829d1286299c58580a7000e2c1203ec7510e9e004a003c0070c421acc47d885710aa1e243da87ab032201f443f8881024a1c24365860f136a56145038dbf137254b480085d30e3618ac0d88406824b220443f886d11f6215c42a8789024a05dc43892e30f86087477a8a7f03b105de3d586150c2605dc4f689e71a9235cc203887110524b8c31c87c3042e0766818825282ef18843cc87b50f5621c497187c3043a40c4826870b117a16ac3fa83fb0f6e1ea43148a7f078e043c4a7897680fb064400386b311f6215c42a87890f560764092824f04fe18543098177123a085c5658ac913d6281454c904d080e01842ff8a41135201f4717427f8d6623ec3c492c084a73f4c385424f8f121ed43d58ab4824b23ec42b87890f6a1eac23884730472184437081250c52093c8b5898b1eed093e3708611040e29a4372423988c61e7422e86210f6a19943e18fb50c520fec385880916321d4408b88f083b3188435988fb0f121ed43d587090d96183c7a489b52b0a4b0454d8dbf1ab654b42e6871a8323001c31086b311f6215c42a87890f6a1eac15a82b7072e117423183ef07f21e740c88cfd0e121b2c3e1860f1e920874ac288c91b7e17c4a9683610e361454456419188c61e7422e86650f8608747da885710aa1ed43d58629049e034c11c87b713d616ac37a81d90321093e231879d06d61ecc3108857109e1ed43d586290d12034c11c89ed13de093c6f48dbf0f2618cc33289c513c61e843e1825306460ebc13f4397856e20dc00386b311f6215c42a878902ed093e4f78dbf0f12382431481259b22407c3e181250e15081e06a8a5113d618d43d3904c82ef18843da87ab2582247430787b715961c242d58a5113d61bd482687a7043a23e43e18d910d11001e3d986b311f6215c42a87890f561d0423788d70c92001c0bb82b5106e4b0448e86150c1e1f1c3db8acb1592264c4e285ab13d627dc50284291ffa3b14782839702b2093c080837e82ef001c324874108de23ec3c487ab10e205dc48e886d10fe220497187c3126a087410384291b464132103c5d30b5618ac3db89b51192281c4fe9007080d05de5658ac9200a28148f4862d07fe10a42d540078c921d0423788fb0f121eac00382b7042e05dc30883bb040e4b8c43842078e821f0c49a823d040e3daa1ddc86d21c224740d48acb159227ac502904d154e101a0bbc46f11924b044bd887110da08f457a40a78ea61e6414e894314ce2c2c3598579001605dc46b874111f61e246ba8ac923d228145659005151e27ac23792c1159e215c42a87ab0c92580c3e183bb0f6e22b42d58429209a3b1478283ff0f46056431482b513f6372411d85110e16022405343bb8f120adc10b824912f505de3cc829d0f561d4c3da878910ae1acc533885512862c2c0058ab50af223ec46b864910e20eecac288c920a626b49608dbf137217c453f8a9108ba05dc4c186650f861f7c10e90731732413411d802727ae4c842e5c3af0c5105de31087b50f561c2436581772a5a1c6a1ddc49106d61eac3da878910ae2ad447d88550c26183c3848983115a1f1c3db8a01145a16ac37a85cb0f86199448e8acb14a227ac8268ffd0f4e0eec33e86368b971bd430787090c261f7c10e904d13da279c4f78d491522363453d90731ad22e646e4891d0c4a08ec28e845d0b964f5c3b281d90c51260e3c482b7042e260c3e187df047e42f44bd8a9493070adc47d83370cca24745658ac91306281454c823b1082160456c4665878a0cdc22e8665097a01bc996838b022e07ca56cc3c5080e0ffc0ab841d00f2255c56c4ab591f6184437089b5258229a42388473156a1b0a585c33f160b235c3244afd941a101a57ad2e30f85101620283ff02ba1c6a575c8fb080a20f40244ae991f624749608ac90c3a28142008b3707fd2b7e1ec92c282fb072c0be4a678f32268c14e40a78c921d0449b80a693ff4dac3ee8709173208ec4ab484d8c9221343f6922f0f851b1e47d887f110220d436389c182be05744ff43db91f620dc1ed889a9347235434b498f9202288c4a885870d85146628c84df259525465118a2522360d2c47549438ea61cfc427857287fb1e3c43d83fc816f288c480882515620d242c180b69273)) (q (ReplayFast.packedGroup 6 0x1c8c36c4187896a18440c344b588de1aca0c3c8c9141a215c42a8907113e12443ac87ab096a101c1ff81870ba62b4c4a344b5920e227c24887590d6620dc25a4515920e4cfa25ad2c10e721cdc15a860515a2251a232c79711590efe3089005136a1e5c41d883911d60efa1f7ca0715960fba22fc94302da4cfa1fdc80d0d821e741fa8649083e24dc3a0845f07b252ac5318697000e1d4c48383fb0e06234c9a088e510aa215c1dd8465042e0adc6d18e8287771924360869706ba1d5c4f3860f1ae61c244218745077511963608649083e117c3d580d5115a16ac80286131b96281c015907710850fee48386c10f3a0fd4324841f126e1d0422f83d92956298c34b87530f5618441fd85790f1e0fc447986f30eae26d4a8e8a8d13ce0354503824b04923a0c1ff82e3106e4d0442a87a3115a16ac3dc85170c090fee1fd827114c61a5c30886c10f3a0fd4324841f126e1d0422f83d929561d4c3d587b30d66119457f9053136a547456489e7140e3a0c1ff82e3138621541f7446591a623921fdca6307ea192446987c30d2e1844360879d083e52ac3a0857311ca36ca1fac8db11ae0a721f7c40107fe057c0ae8837056a16ac48e87370c090eee0ab86d8872f402c36c437f8f1e144c042430388ba12ec25b81ef07d10c060f6871509761dfc22e8e1c85f7017440b83370d46013c47a8317054d0ace46a829c855324243858709103611920b2c6dd0db216f4291401b803605946da428ba37618a2045c337096a022a13fc8050fa214cc4e98e050226013c11482a684a7205c47a88b306323cda103c3f500a629047ce4007800e081a127c8d3092d08e646d893482470c0409141b38e1e06ca103d06f092d04963eb87ff024907de46c8696814f0aa452640078f6a1d4c3cc829d0d6623ec53380070d82029c463887111ae10fcb0f86490dbe0cf43a08ac108fa055c0cc841303e60f1c3148eef1c1212ec52682e7144201cc3868727223507ce23e8413269a528425b8f0f051506ce3868072824b3a8c2bc40f58cc63ef436540a78f320a7400386c114ce1d4c35989430f12029c00581250366183c38480f508ba076e43888d7087e587c8dc84150e1e1c3455f81750d9e01cc6e9923d066a004c07584b7097614bc0f9813d0cc103d653381b30c1e1c243a987890f320a7435980070d82029c0058125128603d43a08871087e587c8fe8ac108fa1c3c3868eef223903d653381b30d66029c0058579000e1b043a988fb0f32250c14e88570f6a0dac07a872d123a2b2c56489f7151e2a640fb89fb06ee1f5c3ef87c303b6235c49b41f78d66184c30a800b0af21b043a988fb0f56091412487c30c72276c8ad8d5b0b9a392c3eb887103b70cdc34888f481eb183c38486130c2a1e24360812511f6215c3da87ab03b61cbc48e8ac9153203d41248639147d03d647d87b50e5e24745658a8f13ee27ec1bf8dfd0fba03bc07a85090e1634c431441db86d6183c3848789024a23ec3d5881903b62a5454889fd159a0dfc1bb891d01de0e4c43888d70e4610fcb0f89350e1e1c3450880730cc21aac2ed85e9222d076e307861311f621543c48dfd16ee1f743d1851d145a28c451e87c707ea16241598d5b12f62a820d9c6b3014e002c2bc8799053a001c3608a670ea623ec4a187890f6a1eac51289b3151a29340d9872312121cbc39688710eba235c3ad81db2aea18c4324847d0f42137c06687410ac22e620edc7530d66002c09288fb0f6a235c21f961f2372192420a86df0e1e1c3455f82fb02ea01cc6e98629066a0b048fe88f5248603ac7bf84d283671e2409288fb0f6a4b0422e887111ae10fcb0f8649082a1b7c387870d05f601cc3148335096e490c1e387c32c061d02092c8fb0f6a1c9c30886e1258226d422e887114d210fc057ca132235029e3cc800714ce1d4c4a187b3014e02bc09287b50c221acc47d878921ee1b8430886b30e4e23ec42b88550f121eac31889b514d2446c0c285ff1352064630888fb136a29a456586c3223620d4056816303662472057c7b50dc2184435987270c4223ec42b87890f561c243658a59061e26d451289b3119255d45348acb14b629343d384e50d86446c05a8631106a20f47c081b1030a24744bd83031315029e00386c10f32299c31087530d6623ec4a1829d10ae1e243da80a70e122424365860f14b226cc2848a4d10e2183c3cc88d72c3e192436f952d1d72386c82488af004e18a44048eb306fa07dc01f87d1111e041413440a78f320a7400386c114ce250c3a9885710aa235c0c8845d014e0fcc0578895087e587c8dc815b082a1c3c3868abf139605d40398dd3247a43849e540af815e043caa3807c814f235c32481250f5618a40ed879d014e22520edc8d70c921ed421f81db0e16056c1fd87c283231e644a18a67053a001c360875310ae21543c4819110e1029e103807d014e266c6d68a1502ed081e89b848704ce0fac1c441918c92049431087990f6a1eac21f961f0dbe06440ed870b117a056c3e18fd307f629fc54386291a2a36fc8fe88f90e8224d411e837683b740c41be90e10d5607660ba84148323587c387870d00e60cd421f8211043a374c3e1807d02b64b8c79c8b0921c105de06983ab1d3a39e400785ab0f4e1edc319416580fa223c962415b887e4b8c9b88913111a3832092c6210f6a) (q (ReplayFast.packedGroup 6 0x208431786350242199c06681910e72040212ec85510ae0cf474e85ab1b961844480821d2696007499082fa84730b9c194848c83bf36cc24f82f9064106d605680b70e56298c34b86110ea624043a08007087e234c46b89130ae623944a186490dbe2c3c38b833d066a1acc4d98a4d13ce06d40f7862901a6181ca7c41b5867a28944fa8b6f09764a5c009857b08ba3574951886d258214543998708830f10fc4898b0f066a3ea445d8f3f0abe1ddc092cb6f002502de53186970c2202b41f68741000e1d4c3d5812f02da216c37486b3030e1f0c25a825d1572372c09281b503da079c3698579048a02dc5468b771bfa1fa4284870b0c0622ec21b83352aa506d63a9874114c602b41f686970c2204bc0b6885b0dd21acc0c387c304ba1eac55c8dcb024a12d426788531202001c1c186d3035206d46d68a23104a077c31482390e121ccc36286c302c620e48f442398da6241c7c9828483bf1a5c3d5854912e21c2a0dac0070eb2097425a84910ea621643d5885b0ba626c40b6874114c602b41f686970c2204bc37486b3030e1f0c55c8dcb024a133c1c186d30352077c48389011336273c52d8ac9036a1c2c11c87091f260a14314809b217d0a1624094bb0d3218043bf89a70e3d08e630887330cce247428784750c0906d625a800702da1d4c3a08a63015a0fb434b8611025e216c37486b3030e1f0c12e87ab1572372c09284cf07061b4c0d487b31296290c4b6885310a2240429f860304721ff445d831d0a9218a402388db2c420a14324872304820cf44c581b50d85152634b86e90e824cf48af8aef0e110e0e3a9874107da184437486b30f8604943d585790ba2091405b9359151a2dbc5bb8dfd0fd21c2c11c855b113a17ac91096210cc61a5431487090e661912092c7ab0ffe04942bc80b71519097635984b5099e05b400381870f86298c34b86e90ea6216c09789070c22240405687410f5606041c185790f1e1524039860104ba17443eb8815024a39b43858a8d067a0d1c18f8dad0c921c244b884390c522dbc0db94ba8ba318043a985790f1e1f0c359861112021eac45d88b1065e4e8c00985eb0bd216fc21b870b0fd20c7c7368ea30e120d1c54694bb1b5a25c4314425d8c021f0c34b81d503ce07bc314804d074603442c9881509f2156c45d825d065e17a4009454983021a5c3088071066a1c7c2a481d503de18a41d180d10b26168e3018e908b2718a434b870b119629c22a4c953252e23d42bd801311524a8c3c04383830205b400384b5025e02b43ff86d303ce15241c180728a9312d4003816d025e1ffc36981e7030e298c34b86e90ea6214c30889010e82180446d933d126a0cf421a80d522920d7433189e70f0628844d987231f55133e0b68007025e1d4c3d5886d00161ffc36988b3116206a419a8601113601cc0c08ab8896b1acc1fdc9250f390bee2c191da830f061c384816d025e205c48380ad000e0bec89b897f002620341b0c817066e079c6f8929685f705b40978817015a001c1b08337155637c447a935916de0bec0f68f6886c3241c406418782da04bc3598a630d2e1d4c42989010e82001c399818706c215e43c7933d0e661ba4308833d124a2bbc960879d0c520efe22e8d8286c31acc39986970dd21844480874111b6192419e8aef0c5206d43618839258211746c18894836b1a5c374885910b618444808a6914a227ac80289b50f2e22b44868360830f298c34b86e9025e18443a989010e8220cc41a88db0d8619249f88a68830b386c32440ad8ea6061c395885910b60f6436094ab14c61a5c3a087ab0d6611bc05686e9077e24341f740ad8d66061c395829d08be0fec1ec86c12956298c3a080070ea612d40da87ff0da602b43ca87971076216442d87990d2e0614503890d121629444f58361115a4cf21b0c7ff0f321a5c31a84d90f624cf41088360815b11bc4648a0d030a20dc05692c0830b11bc48683fe815b26d456588c9141a26cc526874910b2216c34b87ab106e0adc15a890d12163b142c990c10e1611ecaba863109b606140568b4288f7198c94588ca836b12d436087410d6611bc3a981870e56216442d829d08be0fec1ec94ab14c61a5c00387590af2002c3c791e3258226cc4d688c9121a242c5468ac9149a283476283ff036a20f415b82b50b26190423d85d10f82392c12287c31556236c3858649099e136c2a488ad0c61133e31a84cf1159164e39186970f561c2439d89790ba606143188667105a5884385451788961804a5d44b5800e298c34b87410d66061c395829d08be0fec1ec85170c1e1c243a284b50dba1b64380870500e6135419a86610cb22c2434c877327ee473c88b44b58c1e1c243a28741096a01bc0f687050efe1b5434c84d5139112d6360846f096a42fa28bc6970d8211bc28b4589824a1f0a291c3990c51145e30787090e8a1e6439586c111b64cf4a07800513ea064c0d284b50dba135428ac6590cc21a64077862907320de226ac4d5213912d63608157253a4f4432d8a070d3227ac817862883271d1436a86d9032e4a746f1866109aa2dec29a85a2830f0fec003845f07b21b04a558a630d2e1d043a985150ae6239425a81870e061acc48993ad083a114428b860f0e121d1437186d50db212942c9858f253a064c353888f1309145e4648a0d07fe3b1441b81572582) (ReplayFast.packedGroup 6 0x19241d78134863700c439580cf0fae20543ff8579102e1f0c028820b0606001c3a2870b09060cbca1e86290086591432483af026a1b7c46c869701a6184431893af14ad04d63248629016e04d436043038d66133c38580070062120c197943d0c52010c04780930ea61e3c39187090d721ebc1fb94cb0d7a4c4454686970bde03bc37f8247016e0e3c36083bd000a1922105c7530f1e1c2c3918007006206dc3598709099e532c34b820b002617ec3a385eb222e09d4992828b8cc63d0c3d7420b8e9209d433187af078e05fa067c72b000e00c43a9820b0af2033c43c86b2819f00c40038d070b1a1d4c395820b0af21e3c42c885b00ae1c8c3d5828b00260cbca1e88bb0c52180c13087690ee21c2c32480b7245638ac25d86b30d821f0c1c9841d000a1fa45468ac928f60fdc72583fd123a1c2428684730e361d142b880cf0c3e1d5a145c7530af2024404787490e9a4e8c35987090d46156c3e1870b0fd209d457287ae84171b4c1058f93011e1d240e581cf1baa3b0c32488d925ae0bec4b78f4d0d2e0e4c14586c085f723647a6882c83bb1f5c3ff88150af23e9438541d98bf6209a09ad1bb03ed02de003803108fa587c14e80b7026a07649d8841302de07740398335057a15ec00985eb0159077623e81350826076430081b900261d1c0dac58f0da904d623e93590c0206d420d8175026a48c43a2816d0daa091c2c78012826b18041c58391095a12bc12381dd0f0102deb0f872b00621acc267829d000e04d405b8367102e0cdc56d88f4816f4d64300961f11b6192439586290f860ebc05b816d048e06dc3c0877b03aa198c34a868d0e161a5c02180d325bd091e1978317116d05b69ac860108fa4d341c884af2242194c3c040b7a6b2180435986290ea61c2430b8733016e0cbcaa48df10af21f5c40a878f02d902de46d86490c521f0c1d793590c021acc3a982470f0207540f384af096202dc08d8a3a848f4d6423e81dd095a28ec5ab81cf041b1ffc36941dd8c0237c445b92a30ffe22720dad3590c0210ec23e81b905a206d4106840f072212bc08d81cf0f0106e61978313116d06d621d82d1036e08343c084af269904d600380312c3e0a7446d86b308fa18a43a993b1082604d419a832f05a23c3c0f983910966071c9188013036e366209ac64908fa12ec0f681e70db604d20b6cfcd0e1504d623e84b7078a1f0c1c984bb03ce07b40ea80b7026a22dc3008073057a105c18d817b04760e143b888b30bde1ffc40a85790e161e3c8bb89650e1104d6049927106260e4420b817b2b1902de3e1961f0e5611f42bd8013111a177c2f58f3f0af209ac3bd87d7102a0e44331870b01de09d40218709026a1a344cd86971b5a47fa018c1dd11b600c2056c5e50da900c60da8007015a02dc0ee88d30e5605b435984cf0e821d4c324833d047200c4380870526b201cc19a81b90fae1ffc40b85790f8609141818d5483733cfc45d86ab2bd100c63a08649067a02dc35981b5000e02b40ee88d30e56133c3a9885b02da23ec1f68a630d2e1eac0dc845d048e0bec3148f0513da2a4454e832107061b4c2bc878f0aca183c38487450db200c48a38d8f1bf90e0e40b8588864305d43a486d885f71acc47d81ef050a0bec009874903b21e04300935885f700d438581ef065e254c30091211be2552427e86990fae15e4a1b8708850b17ec3a38780848f02dc3598741037211dc23a845d0c9206d400380ad03ba234c395816d0ea61eac20e8435157218142e3824703de2dbc12ec1d90025091e123801306c2079c1f484b8848f0cbc25b83e9226e094a0dcc007015a06d40ee80b711a61cac0b682390e82192435984cf0ea6298c34b890d037108e63248741126a0e6440b83370c52077e79f86ab1b0506e619e88d30e56216442d86b311f61eac0ef8f0506ba18a406a81ef006a2ae43858991040206e430784fd0e121d143bf41b9867a0d7478289b311924b0452689fd0e460ddc1bc877f23d606e44858663115a42bc26d8e5884031e5423241df8d6623ec1f687ab13da279c54e8d8d1a2a24741bb83790e4603bc01889b30f1e15e43ff86d302ea079c24081d28063230c30a86130daa1604420915b040200c20eec1b5016e02b4003829d0e06587a0dac753016e1acc47d80ad14c61a5c3a080070f3a22541fa8649126e0cf40da829d0ae623944a18703109e215442b8913083a4d5430081dd1d3a279c68a89b306f2183c07787090e8a196c36c878109fa586a0eec33d0eb21eac2d585d31362278c0ef87b7136a28944d98a1d13ea279c1bb81dd06f1077e19e86b3042e3a0c4f38a151a2a26cc50d83772696183c123870906421d148c8849e836b1acc1fd933e8323236c14e40b7816e064499f8942832306d43ce80ad016e1cac53186970c221d4c4808741000e1d643d5889f11a6235c2b988e50d662254324893710aa215c19e8a25136627d450d89e71b8e38c474e85d31362278c0c8841d03bb3c140ee81de832322543a088d70c921e7448086970c220cf451289f51c6226dc4dd89b313ce29fc49b86b311a615cc1f687ab12261b7c587823904ba1f0c0c88da904222afc3858d6915ee4bba0c8c7ab0e821a5c3ce85730c9224dc4808611067a28944fa89b313ce26dc4dd825d0f86215442b8e9d0b5626446e58dc70476293445f870b117a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x46ec52686c1144202ba0c2c1e70ffe0f3c08b8db51d8636f411887b082c71cac14e8029019e001c01881630e1606140d781ad117623d43bb856c835b1acc38585790dbe188418e8337066a1f0c02881dd0fd2435431488cb035a42fa0d7c6b30f321b7c31087d7102e014486a8629119606bc18e833503ba4cf40d6c6110f861c2c02187530af21e3c395805701a60ebc0d286c108fa477c7468a4d14a607544d98de909720a1c1aa81ac835f205c3e1870b00a2435431480430c42232c3eb85790ea642fc06983af034a1b0423e84bb03aa1dd409b9393133906963e183af01a61c2c021872b00ae0014215899b05f506163a985790f1e1b7c3848667035e06943eb88170f86081c43688ab07ee2a346d6818508fa1b0400290be830b50f425b8629077a0612103d1170d6609d40eec7010e0a01ca0d7c6010bf61ddc2c695bd09761f0c19a87e900e61c1413a86b2834b15e438485130cce183c3a9878f0dbe22ec4588337065e21b43e187e907ee2a345498dad1372396432584d901de1ec410481a50d660e6413a8704834b16341c841638af20a7431080cf000e1d4c30188150ab6588445d832f015a1c24416889d2c4218a44368aab0c061e3c395885910b6015c36f87ab0b8e17a43598437073213640c087051cb22ae42e98733149a372c6c6805b1442247431e80b522361c740b140ad902a180c45d832f15565884026855b0d2a2e0a014c621019e001c0188029015a55fc14e81dd034a180c40a8695117612c43c141a5834a0fd43e186b3001615e4abf80570e561074310870b00a21fa486a86291196010c207843b08921b043248005040e0ebc4cd8ac908e606bc48e440f8c4206941fa805121aa232c31485790f861c2c3f486b3001655fc39586df083a1d4c0398701035a236c324845901a64d348ef823b149a35aca3d41ad8c22010c3f487ab07260ef432480d323be45247468a4d14ae0d0c1a08d6b1342501c7258133035a14421fad0c7078a205c5558375009e2c4c03941dd800e55fc14e80cf00620f3c14b858d13e61ffc6da8dbd0f622c6446d82f121fa4eea056c031005218840678007015a0fd40ee83cf163212140f3811713e61e046ea8ec31b6a1804118912e83bb0fd401480cf000e00c420781dd218e0f1419b841b9556013cb0a88f4881f120c25188f483bb0fd40188029000e077445888b30bf60cbc25683f995e6004a0eec007006200a40568799267a0d3c3e186b300161d4c47d857907ea10749d181dd065e0c5ca1e88bb1be205b43148603275a1b0406983af0e161cac19f835d0fd200144f38207159235cc470856683bb02b401480cf0062001c0098fb5016e07721fac0ad0f3200a420e8621000e00c43eb87ff102e20543e180510e16435431480b71196010ca5586c1267a0cfc06983af215627bc70082fb813604cc0d682078f860cfc85589ed153a2a443a985790f1e1c2c09a86110c2a184c1fe94070d66002c10341dd8d8218a43a985790f1e1f0c20e85fb104e1e044ea84af09620e2c45b929d0bca1b5c30890bf026b034c1d78756815b00c401480cf000e0a742b9843f089a2c1c37194ab0d82192430081e703de275425784b10ef618a435388bb0cc61a5406990e10e16134c02785791c9237049978611054602b493840298c42033c00380290bf6077409a885d0f020a74b1089d509622c1c77e86a72a7e17942e241dd800e00a404881dd0d661c240d282970af2002c1cc82fb2afe0a721ccc5fb1e7e22c419b83350bd21f0c03987010b861ccc21b870b0fd2532a17dc60f0fae205c40a87c30e160fdc18f8a8d0e024d6422586c115fe192214bc0070bf6223495d88b10ffe0a720eec75311ca1e3c10685788053107431080cf0062001c3a98029118a23943c787890f2a1e5c2bc81dd0dbe4cf49a087ff052e1f0c384885b10b21b4c17d8f4d115a18a41d7902083bb1ffc36981e71e9a2342014c70903ba183c01441dd8d2e237434b800703ba0646389819083bb1a5c0ee8399275a06421ccc8d5281d0e0e0f390e083bb033c003935908761c4431180b68323236414e4029805219242268190826b1e0442e84b11d2100a635986210e1210740678031000e1d4c09a86c126b210fc14e872b06ea133c3e183830c5220b405b80d3075e1b7c38085c31c361ccc52b81dd0be200a21c1c6010c8e07bc56e85790f021c2c3f4831f0e0104d61a78709083a00c42c680cf000e1d4c1f6833f20a629344f38135053a0e0c31481ef078e50f47158335002611640858f2b03a50e0e3d290ab0417205c3e141358c42107458386010e2e1e043bd81ef075218a485587c2819f001c01887530f56033c14e857311ca215442b86b311f6235446b86970c92082c384860f0636107421f86c1067e561446489b51376283409a838300263d3496b86290726034c3ab438391f61c8c2e38747080a0fbc1fc8aea86cf403c2c6431b92262c3c3b5876925760cd42f583038b1a12ea105c8d50d2e1d140db861109060cbc09a92e5122504d646b864911aa1a5c241832f287a18a4069841d087e2c1c3608601048e573c3ab40cf91a6001c018872b019e1f5c40a87ff0af2205c028820b09060cbca1e813511b2232a09ac0070e56033c3eb88150ffe15e440b87c300a2082c18187450062120c197943d0c520c6c12382610ed2) (ReplayFast.packedGroup 6 0x241c44f87ab02c605ec1c68393031a06461e586291196034c707914913ce27bc2db8d731b7e0ffc31982dd09ca175a0c6c3930c921c2c3e18185a1da4d020bdc6490f66203c12f8381195e234c3148ae10ae5058e1c8838b04ce097c1f5801300a205343b681d2826b02b40038031026a22dc45d90e10f8a547c3c081d124c104d6003801d015a244c0578031026a0cb4009816303a2073c71141638f0207040e18e22826b001c00e80ad122602bc01887530f8657e419c87ff101222ac0478eab04ce15cc472870b10aa215c0918135278e424209ac9070eb21eac38486670d72235c324884d15ce36e40c686fa82471e043bd938b0292558a057c0930bf6223445b88b105de202c19c40ad803a00c400386df015a17ec05787130e062c3c38b87190d2e1844091888d02f60df445b857311ca1c2c19982ef05da1f0c09a87090cce2b9c58241358d2e184404981b71e4214d42d293b50b16198431491a1070a2b841b486488247001c01880ad015e15e43a9878f03221acc381801d0f3a1b7c58787170e261a5c00581230e661c2409a81630d82184448388fb26821c2c34b88d70b16192431488cb0409058e38587030e261a5c3088717161e241c2fd86df11a64d5446b9341073a162c32487dd0c52232c5708ead0f8608441998e8f116e0b042f285e90cc2135c08a41238f1e184416b890711f617ec2e387ab02c6069436088d326aa235c9a0864910aa0d0c1a08185123a11742338469082a014c09181570b0e356c435911a830b1e3c30882d70f562b2c5648a511446061436182e70b0e160c45b88ad010e17a431a89730cc6136445783650f85069630888fb08c624745648a2305be263a0c8c7530af21e3c359800b000e02bc38187130d2e2c3c16b88fb015a1b7c00e879d0e464a8c17382ef11a615cc42a81851592247422e846308261b020c2c6110f56288c4c7911b0d82055c20c417b8126024444687ff26ae42047fb88b50a620ce417687b111b236f20b4c733293104d604882a1021e07c206bd0c7119502b60038191000e02b43b487230dbe00743ce87530f561a5c06b8745036e1d3448086110d6602bc58782d7065222dc43690e10af21e3c0b188d30ae6215409a40d78ea6001c018801d0f3a02b439180d7120205ec34b87090c1e1da436f87ab0d661ae40d481d1015e2c3c46982d70ae6239442a816302d21b04231833f069a0d2c4c7864914b62b2458f891d105a21b4440887f1162014c40490a70e1505ee00380ad0ed21b7c00e879d02f6035e38180d70d6505ee3a985790f1e1a5c384860f0e4600743ce87ab12021acc35c800b011e4e8c45b88b10fae0c7c385881510460a742b9833902c6215442b813582d21b04231898f257902de81e836c80e301c4036871e815b02dc05640d7924a1caa056c0ad0d2e04d4384860f0dbe00743ce80070ea61eac14e857311ca1c0c587885510ae1acc480873302c605a43608463131e0cfc1a6834b1592247441b888110fe1b1c5348a6d14a2283406b840307b60f8206bc60f084610842ee80270c56263431a81bd01ad05a63a9890110ae215400e879d00621eac453844511ae4574209864902ae0b0415e83430682446c0098a6902d6071c52889eb09820e2c45683930c0e10ba0b1c901136a29a436286c302ae20d4960845d08c645743604135815a00740188007016e0a743598703026a002c3a98901161e23940b18bb127461dcc34a88b1116e0ccc2694163a18e15e434b87030c2215cc36f879d002607c438588cb0fba5894756821103fa058c45e8e7c82c715e42b9870b0fba2c3c19482f50d661c5c381836b0f722e6447685090cb21dcc75588b711760c4c26982f304e24e0c20e9355049a192436084690de504d634b87030c222c3c2b986df079e1c2c45e90c7026a18a4465801321c218bc1948a53116e22cc4e885ef0fae202c7fa87c2826b045c1e7870b0d2e1b7c8638bb10cc211ec31487730a1218bc52989d1019e1f0c1998a38819f1fd484a40b791a602be00e880c815b064400340298ffe2c6200ec01d0d2e235414e81f7003b033c00380310c4200a400e89130e5602b43c0877f04c218042fd86630c92163425d84b9066a0cbc1c983c700e6004c31480b711a21b0408b91bb02d2074a056c029000e0074489829d0f321884067803103ce07bc31480b70d8208340568483095623d43eb8817102a232c0d2933c815b1e6499e87530af21e3c0f7862903da0754489872b0c420014215899b015e1dec0b187c301361c2c05687090c1e04d20b1c3f5075102be0f7862903da075430186010e1601cc04d833526c21f0a00ec0290c42033c00380310ea61b7c0578703161e1c644808611066a058c0c281d503ce07bc3ba87770c521a1c87081ad096e0e4c1e283bd0f8619240698593102a15cc10e801d067e1b0456091b90db605ec15e826b2b1a34720d6c1e721c215e43c7886d0d66117423e84a91aba1b04230861112020cfc96087330cb21c220c2c007015e2c3c19a87030c2200c436f8029019e1d4c25d8e43097e11f42c68649078e1b042fd82970c521e0c2bc80d30cc61e3c82994e882c722ec79f8777060502be36f80290c42033c003803100ae0a743958163052e1ffc369858d0d66079cade84bb09720cd41c983c7077a07743148649030a1c2441687331c36)) (q (ReplayFast.packedGroup 6 0x9be34c8d8304a20cdca9288891d521d3424083070cbe52eca078d8704de22a415240198d32360c0f78339066e205c35188d9185e3cfca928ea9036e0c1c32f8941003214e21c2c291126e053c1818381802e125a1b2c59f10890ce619b880b06520cce7f5949d1f322cba194c80b066e360c7738f3f21c23aa43a691c4859f07bc0f881c31b05039625294f1091e244c7068eaa811324d449b814f0522099c0c880e501123a7c423801c829f0a440a786b2840f078c103414f8522053c39589210e7d06366968332829f24dc49a8267029e20bc0bec1f12afe2aa42fe8b06829f0a441338935126e041c19483390f6a07c4583843f11aa053c00388d31566140a0a7ca2b052224dc49a826703e210fc36088ff06ca053c34c87090e6607bcabf8b0711aa29840ce846f083a192419e83930606234c45e817d0f0216e4a4a884b10da0abc7f4891c82fb1a64331861103de07c4abf8b0711aa10fc22784510eda05f42e285e30b2a1ae404781d1039e12f40c682cf0186211c062886d0c66104448e418d9c3254cc59a414f84ce24dc0f7893503e255fc58388d5087e113c22883930efe06342dc85f5060655c498e80131c32073c0a74365926e24d413381f1087e113c583957f0522001c1aac1a50b2e4c7403c86d50396065219cca2b052224b439f4333858a15bc35586d12b510976177923711221aac12e43318b3a1aaa194c2911456041c0ce8649067a099c49a893707260ca4583844f087e1b04237882f2afe268c36088ff0e7e15e4439870b0fc60cc42dc85f506661c24289860f10de51f43a9433383de1b0447f869926521c8c0db87450656184425e94ed12290cc60f78781031a1c8c34c891d1b2e1c22194c10704ce24d449b81f1105d0c5e78087bb0f72092c28843138d320aca181c291000d0bee1148259054906b639187330e121a640d6965c85e71d2436a42058b3a15bc10242efa46e3d44422859d0b3e165c355801305db4d640a841a591220692173c80b1e7d0b061608844817b07bc35680bc85bb247c60e4191820a02440c842c9908a4bfc160c59700e50ace0db853c853f05d4a928054852f039477c4295a92a0632149c929181d0a460ce839b25610a3e374828484cf06746d285230c9109363a58a74832b004c1648194841b03f407d8052817b012c79a8d650ad202f4293899e841338147204207821a1a746b241af80962074905419d98721d040d788d3033908160ee81fd8b3a07863a386d4835b1a64a37419d8e82369449b819d035a24d40f081f1acc20cc456241e183c24f7a0cec19d0e81078661c87411b4a0e4c0d68937126a0cdcb2f81c7925230aa0dec5970da906b63a08c011b4a24dc0d68c33037a30ac2ba81ef145606bc0e1cb07087e55fc30094f11d56542c37141bd8e8224a461c41af923e30da0d6c741124e30e20d2c59d108906766158929145503960448823066e0c5c072888d020906464118337012617e46e180e4831b2c3c3c2418582de01e20b1c34f0762271a003c00708bd052631c8a48814f1bac0ae80a70c5d04fe38186d482471b7c8d98702815f51d41fc4007803a001c469880c815b03ac36c4031a18e2ec49c5877e800f1d4c05785790f1e02b400e8031000e0a742b989130d66002c091809311aa1a5c09f87470bd61d2c683817b0e121f5c18f870a827f17ec04980910d661e043bd938b027e05242c586ad08161c2438587dd063d048e14e88d7015e001c00e829d015a244c091889d02f623540b1417b8c0622dc45882ef10460ce20b1c0af0062001c14e8123113a004c359800b015a1d4c2b9885710aa244c2bc801d0f3a1c2c45e87dd02f6058c0c286011d7622c4244829f05220e220c2c2ef083a1e3c9aa8073031a06440f081a10c520a34147917c82c7001c00e80af053a02b448988bd02f615cc2bc870b0fba19240188123113a004c359800b0ea623ec20e885710aa1e3c3ce88f5116e18049aa86c1031a064419f862905260a542d8817f0e1213f48e64123815e00c4003829d0d66002c05689130ae615e400e8753056604f445e817b11ae0cb412d813d0e16058c34b808f0d6623ec489841d10ae21543c7879d0c9206140c89355088e229c300924102460e2439183cb2996455c32987088323192434b88fb0f1e1b0419f818d0c52255c9ad8708831b1924360833f08c61a5c47d87ab1c1e034c1d589eb07de0eea0c2c25b0e16058c20e88bb1166180418c93550d820cfc2128709265a18a40278e0f054e27b410893fc82f715cc2bc879d0f86134c136935508aa1b048928648827b180c755817b1b5222dc18b813c82f7180c755832d061204f630188d707220e241f5813d153d058e3ef87dd0f861c2c1968da8815f007440680af134504d600990e1212102be05680071226007401880af0c22183c38487450db2431cb0d87810c024d540c940af815a001c48980310f6600743a980af088a0bc422982ef0d82234c324857311ca04d43e1880f1b52202c15282a70796013a09acf910f3902be0568007003a244c057875300621acc47d841d120e1e7409a86030c021c2c039935508aa06040cb819d03421b043248463067e058c0bd87c30fda06120bdc649113e05ec7638ea9245d05ee19f870b0c421eac1c9819082c7192419f86b30f3a118c30080730302180c385862111f6) (ReplayFast.packedGroup 6 0x11245948c6b192a334461c8ce3183a1e2419e845f08a6336c3088901156226cc94489cf13ce3204501933710aa3a743018695154a1a0c2e98bdf12d60acc023810917fe208c0258b23065a15fc2928efd0a09117e22488e911a6334446b8c1d1872235464a81c525121114640444991d2235c00c88d3038a23542248e6108a623f440392b11256315c62f8c2118c2184419e928910f21f6cb018a250a562f9c5468dc911ce1424341845596462f1a229c7030e8a0ec436c961916f6102c3308699228d112647488d711a6071446a92b11256315c62f8c21251214ac222c80922bd071646981c511ae006446a8445192a3344653822325d111160e288d7003223544958c5f15061114474888711ce1f5c3f888b10c0614aa1cbc70312260e5c0fa43a18e060e04b40420f910e48dc97f8b0f12264d5430094451016083a0e2c8d311aa07142228c6b192a33446538c3919b619a41d08d9a888b23544958c5f1506318446b87db058f006447341c591d2111430188d51012112481194ab038a31ac64a8cd1204a329c61c8ce318a61e2433483a1068a307c9008bff17be1ab40258b230afe1424293942b1b3e44e20e2d4ab1012180c46a892b100e4a3462b8c5f18b22a0c61083450f12183c46b8a25003230144fa8f6b2b360b1c11d8bc70e061f3435684530f0a07148704449888a23a4404860311aa235c958801906fa36740098449089a0b1c64a8cd1204a30e46718789067a24043cd91bd01a62ffc5ef86ad00962c8c0f2857f0a4e4f3c3c242c79256201c47e8c5718be316461086110f121ccc19e89b714b246f44dc850917ce2c8c16344538ef61e04b0e86d8889b198c41681e50f061e14488837a88931c0c190444591aa235c00c805f0a56111464a8cd1194e1fc49744445803224ac74c8c5e885f308c3f88c2c88473d3c5ef44218f3a0eac3f6862912d21f0a209c31712d23dca208c8fd0e6e1734361440b8e8a19621f5c3eb0816224c0db440f8e8a196a205c3eb09fe37fa1f5c52d21220faa204c9d90fa9100e34a87d709a214b49fd408790224892013c7090e6623f4565849b13d6294434b882d0c52466404380d3218603cc916802687f31d1c00943f78a5a3bac1f5c1b721810f86456835e815b1c0c1d880ad0e8a1b640ef859f088a0b140ba801301d6104c18c955a827f1c0c09f43cb87c24daa09fc3cb027d0f8628987ee8797224c44883cb07b71d2400943cb912622441ddc01302ea1b621dbc8ff28410ed630884e7219102b63a280ac827f4bfc05687490e8e4a6a056c703027e165c2cf935500e602b40b794e687631d1409f43ad89b6161c28589aa87530d04338439d867e204c47589db22e617721cdcc4d1dea3372040c0810e850e6665c87f118e50e1610f89328703165c14f807886df30546038c0b1826185c399936e86732b545f6431789160edc3064307875a122a181c90528410afea928845108e166c15f801285e31c943938ca683c316640f042eb98d60ed45ff42a980164dac2bc42a5923e239c60d83b317b909f60f786a504f90a4623e81ef287a1a9488f827d066a225cafd4267806a348ca1e425da0ba2f5a127c7ab0c16014c2b889dd217a1f043f4851c84731d0456f86c083bf167436a41c38e0207742258335043212fa0cec2a3054a208c027414f88720972044c1e3066e22ec823877d0b8207440e486d680330a440a78937003a006414889370702053a00cc08900320a44384814f033a192419e8267126a24dc1c981ef155609446c1870b0386015c0ef86df03ba1bfc17882eb14c2199c30782392aea001c4258847299a1f648c28572847313648c288bc83bf0a4449b814f072624d4133825103de02246c181c30e5619240ef93590d8200145468a5b146a53c4555870b0eb228ac00c8709113e04840ce827104724b8c77386a30af21f5c3fc85131af61e1c9b58b4f06de23b400583650a02093c33186670efe1a5c3a4863f2ab60372127c5590e7a193211cc291126e053c1c9893504ce09440f780891b06070c395864903be4d643608005159253c402b845d145621b418c891d00261c8c0e486d883bf1c04a0782850d5502261488937029e022439580170605022614880890d82077c154814f0522099c49a8937072609446c1823908121aac69688e483bf0a4404486c1126e24d4133814f066e093c2bc880b03be0aa64838496849f0a4404486c1126e053c1548239049d0aa6148819d003223dc04486c1126e24d4133814f1456241c1c982a91556125a154c7090c2e192419e8a2514b61ccc38582a9059a05a40f782510cc61a5c13e935881130a4400c8709126e24d40ce8649029e23dc51587330c2e001452d8a8d159211bc491891d0f6a21b455d92e31dce1a8c38585790fae1fe428987870f7a0dbc3274019811224d449b814f066e06741488649067a099c1c98a2b0606005c02b872b067215e41c282511b06107422e80190ff209bc45b86010bf64d64360800513ea01ec1b287450a72145203dc70b0fba1e1c32486c1000a2a3447689f508ba190419e87ab02420c1c1cc8a07136a0e6c03d8885062d0e6e30e864102420e6c0d4928500250e6e2b0860b25b6265408043998c921b040028a8d11da27d43d58843210a057c1578317109222142d0860b098226542b0810125b50c1e30f81611349))) (q (q (ReplayFast.packedGroup 6 0x1844793420f838a249c9ce41c5841e235c00c88d5004e33a46478ccb186651e460b833d044e337416088e7125e0cec0f281c524ce073cab942c1804e239c497833b051b1d24136c0472759089e47d91bd0f122fe43cd80c501a62f640f793c2841f235c00c819283cb587c01341c599d230cc6268ca117b211bc69741c18b761682025cdad0096412453e41bd94ba346461f41938fee239a0bdc49d11cd05de3f588e6828b0dec3aa4027804e21c209ec0470db21c3c039409d984a19ec615404b8c2236b40254067991a19ec65e4063901214b43e7404b944618c4031911a808f1c340de4031a5fe0b04387844702de1b64161807c80571f5c517892e804f2354474802b008e1e7435986970096234c46b85730c92019c2bc8787004e1b041db833f083e02740188611126223243e185f112d2383c31440318e0600c41d8874512261a545bd8a6f0db1027646b86490d82107c19f8463076e15e43c387091146183c5038acb15fe24c41ff8a5b0f860abc2328469072d009e47480470d66012c03388d311aa1a5c01591a7013a244c9aa8601027a1c240138667089a064c385413d92264d54300842d036e431c0e2878127162754a8f81c124820e2c14688ba813b051402540278e12469c1d080670af2235c32488d30ae620c446a86970f3a227c4838913083a4d542d48601027a05ec43695250352009c356809c804f1a5c30888fd0f0e18a4ae186970c52034c1d587090e66184447e87ab06860d04013891d08ce1f247838e6514b61bac6d68a1512b20d8a09ec7330ae61e1c3d5870b115e020c4b187dd14b61bac54083850f51019e46b864911a61e74443820f109a1b04231833f0891012e0038047805623a446a88d711a6019c6688c6b192a307402386630cd21a0c03a804b194e2f7c66d8c53006225a4308890512622ffa023c04700ce234c668822309e5019e46988d7005623540bb80670cc619fc341813d009624ac62f8c61187630142458a83178e1e1c3ed833f12d22f9c10e80310c2219ac73b40318e061d140188912809723a4023804b028b2c3c48882c50289012e8d3866311aa012a0c9d52502f504f64748047005648fc28388090a55019e46988d7044e23a4015804711ae48fc2838f731cc5012e4899355088e18048ab87850ef607940db952502f6017a023c8d3008e235464a8c6b005623a4668806719b6064c33186690cfe329c640813d2956314c46b8a19183a012c5ff91250c4a24c20c9c04719a2019c66d88d71432366a033c04711aa325401588e900ce27c417588e700eb19a433f8ca7079e3202023c8d3005623a444f88d500ea39840c9826d12562be462b8c6318be318461d86110fb6235c602848b1e262bfc4e689e7151a45fc42a88571ffa239c72585d30d0625ac4f18bc7008e23045f3821d219d09b603a802b11d2235446b892b18ae317c630848b04da366c331867f027a3152216c695027b2ec45528013090e04f4587891125510cb630886eb2a310c5e36f8b0f024618bc16b84df11590bce02f8c8d1912322c6418c6d0fb609d20c9c02b11d21c0c17987450db2431cb0d87810c020c5c0c98912862f1c0cb4042f391ae01d446a892b18be3184245826d9506366a113c92b18be31842458d9a838b134c1364075805623a446a8075079e235c4958c5718be122c113407591d200ac0e280752956235446b892b18ae318c62f8c051876122c62c8a830c221e2419f8733237a1e6c7a490b717ce034c284845518a9071603a88d70e0637440e287450762431c36c84d52c36198414281170269071603a88d70e06374446a81c51ee624ac5f38c5f150646f20e2c7031016097c91787d121c21354179407591ae05dc0e2892b18be01d41e7822680eb235c0e288d5150601d48de8be680eb48bc03a848921c101d6405922f04be44dc87087d107224f1403a951f0536457458788d0838b0e4c18b8f731bb6042c4cc417791aa24ac62b402b91d207143598895065a234c3a088d70c920cf400c883111aa1a5c3ce8573089215e43c381770d820edc20f842d0f86114c3089585136a2324ab0802b0aca1bcc4dc8a07159617c4125884307fe119454581610202444c6b8899688a71b043a088d70c920cf422988a3140e0ffc1cb82af08d31d244df41778ae61e1c46b8649067a1eac1d091a711fa18444da88c9144a26cc56585f113fa296c53f8a4d1a860de43e180ef08ca1c240db8de30cb61c2c45786630d321f743d483b50c520b8c0bb446591fa1ccc0b4891d0e1621b43018823116111262b988d70c92235434b879d110e083c42386c1076e0abc2e4841f07fe1f5c404880b140e22bca2987c2865b001c0e2c8e911aa071419688d70032112422988d308d231ac64a8cdb183a3344308846518a62414498804b17fd119666887db192a239c85b8683190211945ef446991d20714224845311fa0cb446b801911aa24ac62b8c5f1842318460286110f0e1f6c19e9289144a31544fa860311ce1a0c5e384652046350c5f38823141e4de458781b72c31119634a91a7154a0aca224c8e9065a235c00c81c511aa3fb4469844919a2325422fd0b71901112600c892b18ae317c113d0b718a9012e46a8c9511d2334485b8d9b1902198c341860310462f7c591804b0a4a089c2bf85051b3e3742196c1c511d2235446988d70032) (ReplayFast.packedGroup 6 0x3a64636439788aa0e5c66840cb90162324a8e85f10195115605680271556071419b880b052a00641cb845e86530ca40134397838a009c056833710162aac14a8019294a44dc4bf81b70026079c23d831307420e5c6168bd31822034c22d845503e9116e013843f08af1aac25d445588a6048c37144539016293452b8d150be2493c065d4f90476032a1d0c02703ce1c0c3714397803223f43088303072e301c06f8c23067a1e6a1cbc019216d0c0e819878918f21fc412e4295878a36440278dde838b009c05694a50039032e108808a815b235c469802b105e1acc32480270ae6113446a80ad06061a5c0e2820f0196184400c8741067a0e5c45782950c52232c0698633149a294c52b89b31a9217c43cf91dc852b009c1cb81ef0d3207c4ace8b07089e531c14a41c5804e20bc226802b11aa1a5c35980ad0ae619242bc83a1078a25a456d80c10c52051c36080d3038a1c2c6e086110e060a340df8012838b1a540e243a1805615cc2bc87870e7e20bc3598873004e113446a8697060602b432480190e820e8419e8611144a26dc4648a8d1b7e17c45618f0110c21424229870b115e217c28688ad0c660d74465841d03e1114e0568457154a1c8c1b18238889b00ac003444999123d3c5e9444799163d3c5ea442d8cf6239a0f4c3d303d203840aa43cb8766443a1ddc58d015d0dee2c68e0a85a3009c23e91b8840f043c168820723521a6a168c69d19fd0ab61d98bd683bf009c1e2843f08fa2b0477791b912ba43d472482d0831b2f2c1d98c08830b0314401402b805620ba036c027087e01b20b7c6df0db105162cf86dc80db0634a9c814500fa0dec22d806d059105160ef83ba827b196432d8b7b228e1b72036c027087e01b40b78185027a16740a242a196f61b520c6c0270e1e1c340398177858a063206bcf470d5500ae46980d70056235464a8669194e009c3418bdf0cfe32040f7866302ee2a9415982a12afe2c3c193948b09750a86013863b275905de9d380d791a6035a0a3c663105a071446540d782ee009c46a80d7055a051c0f783c721aa043c02882a10b1a50f488193d6838b2ec4313414780562354493855c81af00ac33183cb081a035c2068027078a07143bd8717028e4a042c6440d804e2b6c0db41c5804e0f142fb85fd0389100eaff89c6838b16340a3417782ee00ac201840d038a249c05683a111aa235c6658c3319aa2fe46478c170f0e19fc308833d18f6232455289fd06c636240fa441f887e07c2206c17711aa071446b8927199630cc66e8cd517f2323cb018c16838b23540158927004e323c2ae867f038905de01581770806249c331824d11aa323c2ae867f056631ec449852d2add0ab6156802a82ef05dc015840311aa235c4938019125e198c6658c3319ba2fe46478c1711f61e2410e867f067a31ec296840b0c22259a201c02b11aa0ab649382ac86c7009c355836282fb009c46a817c82ef00ac4938176879f1c0c1d8874508161dec2dc84d48797009c0bec05f02fa20b20bbc8d5055a323c2ae867f006631ea015c8d3005502f61ee80bc810f0cfc3998dad142a28145118aff291a0cb47f182df0f2e1f842e988eb0b0a20fc38e84068057009c01588d7060605dc60e80870142239a043c08700550bae175863282ef00ac0438927004e0c0c46b8c1702ee239a1d0c0270e060ec43a281bf0db2165c2cf90f10737451c4c240ad91fa02b41db40878606021a1cbc81122bd0d8e9b28b0f03c90c0e20187f6841f009c38181938762165c9d640a1a4aa0ecc0508bde82ef0ecc0b18bd9014307bc91585b080572354013802b09a205dc46b80a1192a33a4653902519a2336c60e8787041e064c08888e724aa0ecc56d8bdf1e9a004c0df8303144a28d454683cb02fa3202107c40d183902860bb802b11aa249c01380a10326235c66594791942305c66a8787189a2bfc52d8d9b02c60ecc56d8bd91e9a004c0df8f07233251240779266837f1c0c0fe4193804e10fc23e8ac1018246e477b83c7078a0b2c135886882ef4e9c01588d502ee235c49384a11cc213440138ccb28f2328460b8cd519ba23ec0c9839302c60ecc0df8bd9239a07160be8c7a82ef00ac050c4d1010f235c163402b804e235c0e2802b19d230749d381770726495412f808719fa1214a6390eb055500ae0e288d711aa009c01580a1041e249c1c98c8f1996328460b873302c60ecc12f808719fa2f6463d84850b1a07bc27282ab0bce176c28482278f021b7c965420f838a028446b88d5124e0e5c66540a191aa07141078927004e323c85b80a115ae31ea0c9c027191e305c66e8193044e06fc1e383c517b224bc7a7402b838a235c01583630736083a1b1c703004e0a341b1816325610e6e0e2802b11ae23544938397804e0e4c0608c8f28f2305c66e839b02c60ecc3c48a7f149a2f641c287f718f61394714438582fa009a015c20f038a235c46a892700550d8e1e2825f276633f456d82ab0b1a0a6c0ef42eb819a25f2015c703191e51e460b82eb19ba0a34a63802b11cd0bae0138193044e0cfcb0f8c4c838b235c00c81c519d205de0bb8cd0838b23540e28703004e55fc36f88d705d6249c61942eb8032249c0138c8f1942305c5778bd903e20282107c9271995071646b8019041e071466882c38446239a146c28d004d071649381c48583)) (q (ReplayFast.packedGroup 6 0xc1df92c083bf009c19b83c502b62aac006870315b6004c2fd874710b906ce00880ad11aa04fc006849303c6009c46b81df033e06cc535811f10f200520f1d3ab004d077e01393ab03b324a465d41b38f66003406f94ab11ae07d40cf81b3125232620d9c7b314d63984149833f12524d448e68c72833f009c56d8337031b208c47a413f8022009c1e2833701ca549424290cd097903960e28027066e22dc77c90831089037e01383c5087e11f450840ad8022009c044c017000d00464698010806711bc74b401180561acc46a802b000e00ac34b882f001a00ac384860f0e7e00cc2bc8873004e00441e285730f0e134446b80c10c921b041db8aff151a2b245cc823b1bb211742c6891d0e6606fa008c02b000e00ac35988d5105e003401585730066134403e87410af21e1c46b8019070a235c324833d0e121a5c3078629105a03e403681bf06c61b041db801080db23f4036407d805615e4384873f0e16235434b86b30cce183c2898787004e21cc4968daf063e1ed4391870304d900ce417802700662b5c015803300fa001c01381ef0e16097c1e286b3001a1c2446a8697117a199c6ec8f4d0b1a0aac0df918d0a12176c399822680fb00ac0198007001a1ebc314825f004e1acc46b86490e12235434b88bd218637649d98a4d0b1a03bc02d9199037d00ce01983850056001c3fb802700660f740f7802b0ae6235445e807d0e0606fc14680130656389203ec02b0e16003438488d50d2e199c30788d70c921d0419e86b30e7e23f4399807d135a26cc9ba8d49149a217c430850b1ad218cc10b88ac80fb00ac01388d50d2e235c3248019083e003401587090d661ccc47e870b0cce183c01387410f561cfc360846f014e07c420e872912f900ce015874111ae0064324800d0066001c31488d70c921d0419e80190d66003438488d50d2e20b4069860f067602441b186c12b3611bc4fa8e971b5a1ccc091828c806700ac38486290f5e00cc003406d8e660c3a019c0f90d66235434b88bd2186293468a805b2b36466409f86c0801b235c46988d5011200cc0568027066e003403680df01ca33143598cd11902325466d868514d6063408791fd235252ac088807d0c22080a0c6c2c70d65039604480e51e12022401380ad001a037c0728685006601b419b818d021e47f48d494ab033e01f603e86611e9a4cb46ae80130bb622da0cfca6b033d06365358685058d03960368027003a02b206fc207052d01b60068089006602b4013801701be1a14535806d01ca331460e8cd11902325466d86e10c221e1c75688e700320d448fe9625120a314a072c0ad00660224006806d01be009c00b818d1e1101b606f802707ba0cdc03681d900fa011c5838913097e28440d981e301ca0afca92810f12ca22da0c6ca6b0d0a23f40c691fd033f24a465c8611181e32ec6399677188a1e1c6e0917f135a0d5c9fe400d811200cc056800d01be009c19b88231dfa2c1c77c88f512264e8c18c8ea6827b32e4607967717a2355c1d9879a81bf009c19b88231dfa2c1c77c90a32a4a2c247e38d32801b00cc00682950d65003604486b70d1200cc0568027027a037c00e8a6b058e009c1e281df001a01f432d865916f61b5436e870f2539063653582c681bf04f40448033015a009c00e80df03be063209ec0890d6e00cc056819f03b201f432d8659027a045c5bd855683b3009c4459571210654820cfc033015a009c00b8089066e037c1e28059087e063678482930c2223f45358689088e11244948c4518e6355c6e040df94d61a241634089815a037c46a808881bf009c0f783dd0d323e7c0cf4089815a009c5558033119602243598c1d19a22f7c66d83b31b35022606f80ad004e2aac019833701120f14206815b031a1c0c1d886d916f6198456d8397253a0764009418d8112009c01980ad1556037c00388cb05463224645818d1b350a8e0138337078a001c55588cb0eb2000c01383c5072e1844555800714d63984027833704e20ca41568a73067e0d341a58c1115da301c60984e510aa215c1518a8d150236b44a686eb0c5d0a8e3088e4b16ee143411d862d054616ac10886eb1d590e5e013843f03e50ca60138aab000e097653588e6802b097460a40038c2223f45358e61119628944d98a35151a29fc52688e700060ab400a8cc717a63044a4d8c74802b227c1388015180e304c6b48b77042208ec0ce401591960ed442b832d0766174c5e48015148d0ab61568c14811300cc05680271556037c044800681bf02b40138aab0066071406f4295983a32045ef949b19b507160138337078a2b6c5be815b83ce121425e40df804e005c044ca6b11960b1a019c8d5065202b44058027066e0224019852d1dfa2c1c06f90e111723bac2fc801281bf2c247e388f081130ca40e28089190e24a464a40898652071401380ad066e202c14a8019294a037c851815b25c6420c953886d21c2022485d845d072e52ac0e3861106061e2496090b729910c0e4948cbc81bf1a14013833710160a54a5286b70606037c1cbcc1d19a232049448c38860752941cb40df81be071e4948cb881bf0c0c14988fd0032071c308833d2512037c3cd4397901644dc9f9807d0a6623c48a38164865302b401383290e264dc430093ac865302b41948027066e202c55582950032071446583971912) (q (ReplayFast.packedGroup 6 0x960018403004a3324019cc8d00ce2f5a012c00d0066000c20188fd004a2f2c5e08bd3178a0cfc0564025801a00cc0018403009a23f40448b111822322462386110d06034c19f80471e9e12743e98c9b0e66021c52d8f071eea1424079869309b218cc0538a4d14ae288482985f105be1e54012835e8113000c201804d113e003401384910fe600c48de8663105a1a0c3e98b01181230fc27a8c8b067e022430f861d013a29fc544931b025217c41f18fe306be279409590ce813b0cfc29f87890f52136442a857709d214245138e4b0c5a2a5415b823f12f5022661f833f19161e2447e81bd13662a3453f8e4b0f52142426c85768067009c001840300662f2c5e98bc30fe60b4447393c1028e180c0dc40338006100c0198c2d184a019e3f98e6e8067009c0198c1119123d3c02cc7d7030d00ce16880270006100c0188603237a06e40a340318006100c46591bc802b21cc074400d91ae00340138015002e20ba00ac007001b234c0064011983a30546008be118061944609400d91aa00cc0158015001a0064001801103fe1a24342809d07e64d1c02c8031254e29e447f846f256224a465c8bf1190e4cac65d821d06ee1e1cb1740598006019c4948cb917e2303c6439603197500c6013803116a2076a008c00d0032000c02c8003001a24a400c8010802b0054249800d0032000c02c8929002a124c00680190006004200ac015001a006400180d713e2022206bc929002902262168c94802b00ac013800d0032000c65c8bf1185634a46078c87067a022465d80ad197a00544439237087e3d4402a826901ae1052056c611043a1fcc3c4896711cd02266438611181e0034615833d1972000c5f8821d0fe600ac6628d29161a00640138491120e580c3c38cbd1366005453f89e707da1ea427382e4801b235c469800c802b058c00a8cd117fe07fc8de401582c623f44948cb917e259dc643821d0c2200543428fed19761e1c4d98a7f13ce2c6c839400d804e2354044800d00064ac40b180ad00b200560b18014815b198c34480f519fe043c1e38a4f1f690226019800c808f4d1c47340338926000c0198cd1183a49540234033925200cc607405999a2011e8de8bfe8067000c0b18493002b24a4008ccb9237a2fc2006c027011220ba001c8d3001a000c46b8ca70066004401380151556000c00c86b319a20c4464040338022009c00a8aab0006078c0e28cdb1cc21acc6688c810fb600cc46b800d194e185c00881e319b6144c359867319c6037ca55836b04e2044460e8ab115aa0f54023837f151a0ecc43d8735120500ce46a81de802b000c0068ca7002a000c0138011066e003446b8cd10d6619bc61c88d50032307464a90250066016434881051ac604f466d405999c61e2461c833d0d66004401394ab0f36034c6cd90b717be336c0c88c808067003433782c30d650056001800d194e000c006801103c6005466282f10cde00cc73088d7008f004406f94ab0c2e078c66d8027066e04441878a5901de144c8d4818d190100ce0138337002e235446b80e5192a307466895250446121485d8422802b00440f180df0006003446b8cd119b61acc3378c5311aa30743c387db192a409400a8ce32956067c82982071901005601383c5066e0394a92848525ae12dc0238b06800700440068027015a000c00a8aab0366235c0198059004e202c0c3405980321ebc12e40338006004400a8027155606cc46b8019001a1ebc056803319363a64637403380b21ccc30b817d2956004401380151556003400181b30f5e02b419b92a703b2202c0198a59023e142411d87cf1e3221b40f392c126e211743008b07097500ce95380190066535c623403383e21e24616803317a507c6618803317ad047e95380190c2e1ebc0368a25023e1c820ecce612a0e32fa02cc011000600540d98027155602b419b800d11ae1c0c46a80190d6a01644059137062a004c0e3c749074106ce1678026823f27d4927842f11cd016602f825c802b004400188d7023e05f40568027066e003446a80150d22016464e8105027b22349714105804e10fc22d86ab1da2004a02cc0270022235400680ad000605f446b811f002a01644948d2680b30044056800302fa235c08f802711aa003400a87790c1e24a465c8cbd0f12000c615801111ae303c19e8cb9003202b40068493004e1e6c6ab88e707ba01641cc4015892600540e394ab0032076408287890605041647389290732321c1be8105027905f600180ad004e004400688d511ae529400c817d1916327433481b3155609720d9c011294a07620bec003004e004446b8019294a02b4006811f155605f412e413f86c6587c2fd88892575047e00188d7015a003424980191b36071a02cc027066e208c77e8297160e016200ac92926a1000e056802700220cdc00683c511aa037c09f94ab03c606cc3ac8aab03be0bcc00a8c9d18921ccc46b836f03e20cfc08f8002802b2354056813f0022078c006802703662aac02f8a6b0406047c43c88d70029080e46a80ad027e00440f1800d004e06cc55581df05e60b0402f8a6b1cc2037ca5583c50406326c64f8c4118de1184829820791ce370453f901c84072354056813f0022078c006802703662aac0ef82f314d6398406f94ab078a1ccc18f8c3d11ae07c617982c10eb2398419b836f067e) (ReplayFast.packedGroup 6 0x1c0c1468013004e1a5c2c68089008e183c0c9870881130f1ca1e83090711011e013800d037e163401583630d820cfc35983b70e060a3400980030f86087434b862901a639e457089e713de1c2c02d89b31c021e1c2bc820f298e551c384882d258a4244077856300d100be0068017002200ac01786c106c6079458782c51a5900be008802b001a005c35988fd0d2e18442b9864900061f0c497873f067e00bc58782d70112198c0238741002a15e4056809d01761c2204ec741067e0fb447e8611043a1ccc04e878d0f16028c4f3885f07c102b63318b0f004e55fc001882d11960fa4688876b036e0c9c25f4047801a2c3c013957f00561acc47e86970c22000c3e1821d00c6232c0a38047064e36ea044c00d161e0cfc001802b0d6623f430887c3043a1cfc044862900c61d0400a8579015a1c2434c80bb849a0c4c4499566815b1d041f688fd0c220034399809d0f1a1e2c0518a4d10be0c5a051c46f1b1a345448e8fa110ee21d4106409d914208e2044c0d31cf236c40914063804e55fc00181ef078e12fc25c82d51a5a1632024d30b1cf1011e34b83c70c5220b473c83eb13ce45542bc402f802200ac324833f001a005c35988fd0d2e1844013857300061f0c10e87ab0e7e244c9d6841d08a216a41ad89e713de34546b9805b144241d44d98dbf0f0e1e2c2bc802f008e01243a08ec510c223aa024c3eb251e232a023c6970e1220b4333863b0e1500be2b987870af21a5c30886490f560cb417584d9117a18ec2fe80ed0b8a16042c88595005e1d042378fa1105603bc6e6402f87d6163438487332332012407781571d86030a00bc44d0023009c00680030022005c017809d01122f845f580472afe2c3c7a78335177e086425d948b00c64ba45f64047801a011c0134089804e0034008809d002e00bc0448c111912028cabf8b0f1e9e0cd45e982190976522c03192e91935028e013800d013a011e00b8e93008d0276013801700061f5c2839346805f000c0b1802f183902260088027002e003404e80030111027609f8026811346f433180472afe2c3c19a8219097e12eca45808929e2123c1f483131f8e588402f4089804e0c6c3c185fb0b19011e0138913275a1804890877b03ce0bfc2588031a546004a012c21909750046003800d0022009400192b102c600340e38003004e239c3eb934721c23ea2017c003004e0e4c0b18460804b1c0c0138663079e20b401a805e8023000c008802f004a2ffa017c01119a1009600892b1004a338c19e800302c624040568c94804b000c9588163192a1fcc006802711ce1a0c3348bdf18724a3c6534011804e003400188fd004a0dac00c801117e62fdc5f08beb0f120cf4308928917d2180c0178bbf03de00d435680312afe2c3c95d83352442227475584ba805f1a0c069879a802300941b58019004e0034001801118223324644802f188e10fc04481ef16de018c64d8669008e00c40bd4089801a009c21f836b0032000c1f48bd329421a0c023807f0bf62234343407f8d56004c0f384b8805f0034001846f0ca2331c0178031093a45fc63a402f801a000c0268bd31e9e1f5c24e860324fe049c64d4011804a0dac00c88fd004e003401781ef00220fb421f8b6f2562018c160807f21de46f203fc33d043a009c24889070f1202b458089b310aa279c1724063804e07bc34c83130bf648843434011801a009c012802f03de0dac00c88fd254e00446468c4b0c2211bc8de8663143e58840b980310e4621b473092c080230dac953800d004e00bc0f781210fe6006447e889f000612443c48011043a02b45808c3f0ca2322c8de866300620144636803300b2273c4fa924f1f4208f407783e3029a279406282f713da352442b87a90a96433a02cc21d0f122a0450a88570f522a2c1af84e308522cb40bc4033944a26cc4fa89e71f42028c1af4031804e00d43018809252500463c4836b003223f46048c03002218442378c1f2a3a19fc334823b180e302c0dd8062805f0dac00c8027001a000c1f48033005e10fca5080310c0646f4331882d154a06dc00986871a224e8a019c36b003200ca017c36b254e000c026801911fa00343c4802f015a30fc9f28bcb0ca23a6c0188c8b1906180c4048126805f30245e08683183d00960068003004e00940f7802f17c6271c1e38f9f006a014424e8be921aa0ce2017c00d004e00940f78003005e30446168c8902c60f1c7cf803512be31d2017c00d004e00940f780030fe600bc21f8b6f00b2058c04488e7184a198c33f807f05662a946114089878e07ca02cc02718020f1c230402f8fe60034013802503de000c0178c8d182a30c40b183c71f3e00d48bf8c78805f1fcc0068027004a07bc47e80030f1202241c9801902c638ac7cf8aed1812300c02c80350c22014460390d509ca302c39980a7005e01b407786e306ce0e2a017c4e50c22009c00680350f1207bc090834d1e9a004c2fd87810bc600bc53f8a871b7e0eb431980b7017500be3c4802710aa1ea401793ad09824a52044c00d004e07bc8de866300b2022461283c71c563e7c01a877f036e017a044c0ad0cfe19a4953833f187a59e4033c3c70511016601381ef180230241e3867f1f3e00d4603402591fa00340018027080600945f98bf717c22fac5df87890c221a0c069879b271e01640018f4f177d))))) (q (q (q (ReplayFast.packedGroup 6 0xd4992911710da549473981d104ce30e2011c003001a247c5ff821d19b620340838a81142a288c002886520e6314c485890d10c603741ad8d3f118e0cf41a083431872008c4c0921b0e462f7cb1080510521037637f80dd064204aa0b9c321053e1b648d383f882db5494082812b89a603a6a9288b1116617ec074411385ba020206ec6ff064245440a1874705fe004a058c12f0103000c019934700fa306c66c8bfd2a6a33bc3c38107101a24ac49380810162314406e812b151a366c0a68c7f022630dca2685412625053605d93250e220cd40828219252e5492095c0030d1a31445fe8cd9164a2a0450a90730b6a0b9419e8c37176254947a8810515c6134c5d540dd800633643c38bfd194a04ac4fa8a8d1b36037461b833d033504ae0018ca519b2249c058892b17fa2c945408a1520e616d4172833d186e03746cd40b1800620c45fe80b113ea36246cd8c370cc603746528bb12a4a0414089c00300a231fc86a8b02820b180c32a80ba81bb000c339867718fe2f7405cd621006a099c992858d066a4a8a058c003164a2a0450a90731fc62a2c2da842912650206001800d19de249c495880d020e54d45fe803319b2306c9a3807d291e020462880b10d1a02e45468ac9046e53ac5cc850923fa08ec32c804d17ba06dc3a59123157a0cbc0b68c7f060213dc03982bd04a902e6001800d010202c43468c5119c233bca478bfd19b22c949a386211502285454c907310ae215426c82e5067a0d0461b847d23fa2ec40268bdd157a31fc27d86030d1e15dc26084c30026356c17a824703720ae41c889df0cae04542f091510d52060437f843b0db6105a058c00318a233846778cd9268e329405c8a8d046e53ac6cd95f708fa19dc05840b9800631445928a1510aa0b9419e8c3708fa366c339867718fe02c61338bdc8103000c6708cef291e33643c38bfd164a4d1c19f8651186e02e43468081139e2a340c78237217a366c2848e67081601345ee8abd18fe15dc26c83e7224e29fc544812b20a617c414388131fc627941914081867e1e1c5408a1515fe41cc42b8a8b06be131442a84290162020205cc003001a33846778cd90ca230dca478b25194a02e45468ac9046e366cafb86770c862f7448e845d04cd02e6006833f0f0e2854a468aff10ae2a2c30d8855085202062ee89870c7100ce001803300b3333c48f8cd08067000c24b80030066041c406888725c6000c0198107101a01f4076849d00a2037448f8c1d17fe32040408c53020a329c55691bd0d1601645ef40818006247c594880d0922041c44f8831237a2af4331867317be329c0f78e71155a30e418982f50172230c3c680810dfe1d143b74081843a2c9c4f68d49243e279c5108d7316521d64006890b10ca218c47593d10d8a1b2423685cf010102e6006821d164e27b46a4921f13ce35cc00289cf08560cfc3d489b310ca152c14190cf047a27844eb862d0172555a06ec003006601f460d953500062ff4083880d19de03b463f805102262ab406e8c51157a2f7402cc27d00b10376001868d155a221c19f91bd0d162f740f7827d1ce20c4c61b808f065e03744fa8a1515160d7c20e80c5097605346f08d370c7e4ed48e186ff0b42065206ecaad0626023c3468887249e3e8411d80ef276a103c0a685a11dd20372089c00318fe3294082c673237900ce5bf803281eb2aac6404059a6b2044a019c003101a041c24b807d183633bc6a68ce100664eac61b833d00b21fc44718c7f020a03d406f8ca50dfe2f7407c806c80b3000c083880d092e000c19b880b1dce2aac173888f18fe239c33186730d1632941598bdc8067000c6778c1b101a041c24b807d2a6a285c001800d17fa2c94310885510ae03b463f805111ce2af4331867317ba32940f7827d155a43541598c37065e254c19e8c512a8200cc02c89f5249e3e8411e80ef081e053440980c50bba0d7c21489eb07dd051e0db8658827f0824207413d800630dc4ba83bf06ed04a63bd876f0efe14cc30081ed0a02446431f4127866604ba091c80b163a04ba08fc1510025041640586a10c0613bcac8810507ed044e0f78b6f0625043eb1b81b681db2024076860322690416290811321c103d60a183831575015e0f6805681db20243508035292e0134870830d1da603a6197801281cb1d840e940df95ae0642008c011009e097c4cc8485278900be017812e81af07bc71585b081ab0cfc19e86c123fa1d02061c3af15561f0a060c4350df203548a4406180c216ac525862d0be61374286854e81771a5430196190f0a0bfc0db40ad8006237a051c42b164e11bc4f584cc813b1b7c1474089801a183c9ba8eb12ae901f6001873080c71d148604057887a115a023c8871012180c7699445167e0cbc03981dd03da209c14283da805f221c177402b866e0f140ad8998804f000c14e4017a0ca077200ac175064245740ee4011866e202c6f6400d80ae000e46988d711aa0034001801100561f0c3248017002a0e4c00c83af0c52009c7a6928f00c603040158573000624bc48993ad089e18ec2a8807d0ad6531c14c931c802b005c008802b0ae61a5c3248003125e003401780470e820054307820f0e110056015800d037e0d8c360833f0d660edc00187c30e7e00542bc8703051a531c0df801306c6009c9d6956706a9011e015800d037e) (ReplayFast.packedGroup 6 0x14a0acc047110e07f42b981950246211c42287c3055e43a459389e71ae64214a00846f02ae1d0436c87490269010600785730f0e065432486c1000a2a343849647139e0cfc49084910f5601f4310886300821f0c10e8b27031e27b44f38d491ae6071c83986190c360bc40ac8a290d9a13a411f8e4682b3065432486c108561c74315815904310bc659389e71ae608744318865000a273c055871b0b56278c842893b06464412020c00f0ae61e1c0ca8649000a2a34384964714b628d44fa833f00661eac03e833701021c2c289936b0f7a21b448c8917047622dc2f782eb0e823e8433a894901de18a426e86a515e201042a942eb866e0f142c6943d033a0e3c25b815b0237046c99740798dfe01e2012d325066a10ec01242c7801e1c2430b85730f0e00cc03e80dd066e2aac31487af0e163f34163886d0e820b9e23e817482871a848a886030286525c01a8dcf03da549402684f7231504a603e868d0dfe1d14031840b0252103a011c68d0dfe1d14011877f0db229dc32d4151aa0a2b6cae840cba7620f243ea8f47276a4e343558150801b0034065422f801a08ba043c00d010d012e006804a816f003405b4239801a08e2053c00d080901c600680a68007000c03842e5801a254203dc00d00f50a9600182a484df000c13742d5801a24e2168c0030e3d0b3e001893e816b003405a42cd801a0dc2163c00d05990b0e0068824857f003473642bd801a131a15cc0032bed08de0018236856700349004279800609e2156c00d13010aae00695848547000c86c42a1801a547214ec00d2581021600680848533003450541d78006075a14bc00d2c490a56001930c8527000ca88428f801a5232146c0031a9909b60018d0a84d3000c9a142678006251212fc00d2ae90976001957884ab0034212424d801a4732124c00d06d9091e0018a64844f003445142238006523a083c003020d08660068842841f000ca75420d80065502104c0032ad1081e00693748407003444c41ff8006207a0f9c003142d07c6001880c83cb003488d41e3801a40120efc00d1359076e00689b483b3003446441c7801a26ca0e2c00d144906fe0068a58837b000c59241bb801a1b120dcc00d0d8506ce0018ce0833f003448e419b800630da0cac0030e55064e0018c1a8323000c5ee418d8006324a0c5c00319b1061e0018cee82fb000c63f417b800632920bcc00308b104ae0068406822700341ff41058006333a07ac00317f9039e0018c508067000c24b402380460a7c355874f006502ae432865c80f30a7c011833100f1016637f868d02561d143bf877b0ede45440f685fb0dfa14e4073863e801f000c02c8003001e125a011c29f004653f2019c59d0db9008e3838380801f000c8f28003101a008c019807d0156044c0bc800f0dfe02046408105194e19cc6cd400f801a05e460e8b2902261e1c055883100460cdc007807d02f627d46cd866301ea329c5558c8129362f7c2ea805d03de09f46c180dd18724a9c20e845d18a61d7c1bb80ef04924ddc4a080c500e60d7416b89e71ae626cc431861d073905ee0028c5301ba2f7c555949b190105e648f800e82eb22dc2bd86012c75051e33980828227003c019891f19b504263468adb028d03d633980f481bb017413e9358815704bc007c003004600cc03e8c1b19b233bc083880d001e02ac3468aab18fe03745468a95142a27f4a4d8bdd0baa01746c18c37083a117419e875f06ba03bc062937681bb000c03e803301562aac0828cd90f0e1f6c06e8885169e2e64284824b016230da082c6ff0e8a0a8409540dd800601f40558aab18fe00cc66c87db0f0e23b460d8105000600343468787164a27d4a4d8bdd0baa017413e8d83186e10749ac845d067a1d7c628837701de09249bb80c506ba279c6b980dd13650416001800d00fa02ac5558c7f006633643ed878711da306c5928a15140a526c5ee85d500ba09f461b841d26b20cf41ad8c51144a085c06ec66d1d89036603e8aab066e0f142ea80b1033a2dec71340b18d1a19640db82ff245502ae001803319b232940558d9a801f000c40681070066336460d802300fa003c5468a91159a366c0558ca50162000c37f874522a21dbc06c40b1800600345028cef291e33643c38aab18fe526c5ee85d500ba09f46c18c37083a4d6422e833d18a2247420086bf144902ae00186730209003e0018ce1006633bca47880d020e33643c387db18362c94011807d046e2e6428480b10256042406e80ab1592003c42b8739155631fca4d8bdd0baa017413e8d8310aa30dc20e935908ba0cf45748c5081bb1a3417a814681571f6c5cc823b01ba042408989f50155042600187db021102ae00187db17321e1c592860b155631fca4d850d17ba175402e827d1b0630dc20e935908ba3c042b08c51102602ac3ab412b8d1a102a089c003173208ec06e800f02130ff4082caab18fd037600680030e72247422e84772255003e001800d10ae28543c38b250c1618ac5558c7f0a1a0ea45128813001e47ac42a818b0ba502c6001803319b22aacafb40818d422aeca4b95248047000c019807d268e02040588113020e203448f8cdb17fe1e1c01189cf151a366c33180dd194e04ac08280511902526c5ef90d51872256c2a28108825721b4a928e73176230e206ec6730cee32045ef86032c42)) (q (ReplayFast.packedGroup 6 0x4f54715814b097209ac0d08e188083081435580412a4a0c84380817703b902760118033001e027466d8c1d18a604440f88c950d66061ca188c81102a10ac063811f194e409467186690f1e239c0e387570fce279c0698bff1ade2f7c19b821124e90276011803302021b040f88103003a1a5c384860f032a19240028a5b001e04d438586670af2144c32580ef29321c8c2878a8d13ea266c215833f1236245c04e86290d6a295436f877f03aa079c04d820b01d1027634b870b0cce183c3d5809d0e82350c4a487c30f22136c40b8d8304be03a40e4816e813b07bc2898667032a0f1c09887c3195e1fa406287bf204208ec04e858d071d04c640b833702b603a2081c01d0d2e1d14320800f0c921b0409a870b032a001454689f5133610ac19f85790f561e6444f8831029a05440a1862901a60d744f389ef1ae636fc10c908502ae0abc36c88470dbe077443691490c6e0b5c461861309c227a44338183154604dc09889910492153478081028287003c2bc86991f7a050c3a041518e8a19043858195000a2a34215833f0af211c448c846f08e61d0486381090c521b7c38280d307ea45243e188c30c2618543f488ed049d053600781950c9200144fa833f0af2198c4658fbd0e8211bc0a1cd430f86205c77383dd04dd04d608f801c8203008c080813500be247c0c5849902f904d60808023006607c448f81298316091c47387e7155603d208fc8150c0603a42d181e70e920cd40ee8780820304040f8411b809e064473d82a682131d140fe86d516f6167c33081171cae0452080c00f0066031c075c023123e062c0c680dfa86205f2063c7452c32168c19a81dc8167062c0be817b044615540d940ad8fce1f945f440a38fca2b5204bc33706ea4d64129408d803a01e63ff8887204e0bbc4228ac7012e1ec468081c080830a7ca128847108a0b241b282cb0b3a10f408f402391b2003e0208023001e02b4019800f0ae6065403e81230f8603b43fa870a8083008c00780330ae615e43ee87df0e161f0c55581f0804b4bfc34f402383e2003c35980330eb219242b9807d0922041c0118041004a01e436080a30e8202cc3e180ed00a202340f7827d01be0cd4557929721c215ea046c70b043a0cf438486170e661eac31487af008603e474b80c700da443482c8477114a023206fd32503de09f49ac807303d6504c0d340b382460652051c00f0d66041c011804100f21b0401287090c2e1ccc01986490ae6065403e802b08fa1f0c076821d0e1602043148043000e221c4858175108a0c742c08287167206e2040c47d03de09f41e3839480f3003c01287090c2e1ccc01986490ae606543d5807d000a27d405987412b363e8431480ef01f609f403c87c301da020402880a3114a07ac37686ef00e60b5c2d54079801e0654324800513ea566c314803300fa037c03c40b3801e0654324800514b6273c019857300fa00ac3e180ed043a020402887d90f1a1e2c0c786a503de09f488f83c701c605fc71580a780e61eb400940258066003c03e80b30d82001c3468aad0d56009491b81b7014d02ce03e8033155a1a34320800f0c9215cc0ca87ab067e001421589cf13ea03ac3e180ed043a2c9c38589ed13ce35246b98853243e1d4c084874108de3e849278ec5022602cc11e824102be1b3437b899313be040415d804305b20a1a084cbb10b1a04d4009853316560cbc1c88263022903ae00781950c9200144fa807d00661a3440593ab0e823e840778f930cb501060078041000d029e542877f0ef607b40f3860100264d6495c407b821211f40a8852f2cf9010600785730af21e1c35981070046065449080330c9201f402087c300f61c2430b80810d82046c3a0847d01d6009405340eb832a1e1c3e187090c2e0204360875900a20a44075411b921a23ba075c7090e16144c30b8733043a1e1c0ca87ab0c521ebc0218fcd100206fc1e180c7110628cc1a0921b10ca218c03040a78d42180ca4b803522a2013435c85e716a6050a040c33f164e17c40ec407b8d1a01ec360814d09a603a40f3874d090200943bf407b8d1a1f0c2b985790f0e065421583530e822ec40b64041801e15e43598107004601ec3848733058e008c00787090c2e1ccc41885730f0e00cc32481950f561b0419f800508560aac0e381db151a26ec53f89e7140e591c6b7821f042e010436f81bb0372218c0ae816111d6132455580a70b562d3c1e6870a8083003c0ca86490d82001452d8709004600cc03e808100821c2c2fd828b010501ee0838337006601f4346807b01ba1aac0ba95250abe00948f640dd812622242bd407b801e01f4019810715561c2c2bc86b3004619242b981950f561b0421580dd0e8203ac314827d07ba360c13794f100f503ae00289f5249e092c3c38a8d11da0cfc8eb86af0c5618740e389e71e3a02aa06ec00f032a19240028a8d00fa00cc34685730af21e1c0588bb10a1254943de80d984760362011c00f0046001a03cc33d10160cdc0ca800508de27d41bb83791a8a08ec077862901161a9413e96611b0e4dda02cc07d01ba1bfc190833700b211f41e284b700f208d408d819c80f30c8412d8257002625bc0f080ea80b301f40948058804701f401986ff001e1924011807903fa1b0402081590af1063e38587090c521ebc021850f1a420a0c14380c705f2) (ReplayFast.packedGroup 6 0x47f400d87410f86350c3f48ea308ba1d4c07591a70281015e02b81f08147045c4c440578052005c019800f00ae336c60e8125194e028c1b08bff0fce2364094d2e91929028e6538cdb0252028c640413592aa010c12182fd0f7d04a66538617030e205446c80e9192a338c374878f02522f7c1928f4f149a1f9c0e38bff067a0dd419b8c3926b211f49b0412991b23254653801b213d049602b8cdb001e00cc00b8029008204d208fc48103ce18042af935900aa12e4afd83e881d71d340f38699021a52ec3bf81d30c020664168405780ae03aa06fd52500261aac197817480af00cc0148017123e003c02088d90251010603388150082037c02b804d0512044c9ac84ad2bf9015e020869511b22054301857d0ec614a41688013065e015a089d62103de2dbc0db40df80821a5446c8375066e2aec16881ed2442015a014c1f101be1b040ca8649000a296c2bc86b30052005c019800f023e1c2c089870902d207da089c1e7032a00144fa833f0af21acc3a688d900d21a64a5d810d02261dfc300833712820b4208fc1e70d820654324800513ea10ac19f85790122003c46c80670d2e1c243748a550c5200d4b10811f0006073c0e887c31f461d041e38caf0972068c0bc40df83e200a400b8033001e037c66d8187183a314c088842b026a061c66d80910c0623640338c95194e1ba43348a5511ce2f7c3f386ad092a2ffa033c1e70c06019a06fc0290066003c46c891f0316063406f88d9123e06340c581e70c06019c0bd8aab1f1a03d2033c74d0d2a1e0a014c0290d8207c40078033002e1924033870b032a001452d89f5067e15e435980230d2e05a438480690226205c03141138f8601447d190d50e8101a634b81950c52232c8dd4067902a07c4031c0e9000d00a60148063031605f4011811280c700a4007891f026d00a603186df002e00cc0078603102a23640148067032601a407481f080d3039c19f818702f61ccc123818d031601a40d986ad0f1e0222033c2dd005200cc00788d9102a018c36f8017123e336c6298111194e32542158a550cd207c45ef88e72c421f9c35c92f117fd00a6019800f11b2005c0338cdb183a314c64a861103e2061c21588d9192a20540748ce30f1e1d5c0698bdf00525882033c033001e018c36f8017123e064c07381f111b20634308833f0316205430180e903661e3c5589053151a293403388e30fce097c31880f509b2034c0d7819080cf06cc0c58f4f1c96064428480671646083a031c063001e049409bccdb026b3204a18907e824b018c0754113a8620632031c1f100c600cc00788d9102a005c074803500d2040686f8c1c80d320b40348187013b314c04acbdf23763252034c82d058201a419f891f037a062c0bd8191031a088c0d9873301a61e3c103875703b60a7428d8429084e29a416f871a80d3247c07340638066003c0f880418d2a180c3bd8029836e0cbc2d140178066003c0208017032a1acc031802907f5018e00b800f008207c404b801c802f003c0208033002e07c4014c029002b120400a40298ffe438401481ed00c500a63ff90e10052018e45888b30c02310a014c705087a0a14092401b86ea4d6402e401783e2005c00d8ca7030e3074629842b0222003c0208033012e338c0148bdf0cee018c6408abd17fe004461c80f90a8641fa031cca7030e001452d899b08562ca430188d9192a4094069916914aa03041ae80950eae16cc36f89e70f2a1e5c0348d7301e61bc2014c017001e00cc020809719c6006c6538187183a314c00289f50856044459487ff0f6600a404e8c95204a32044af8bff0022360c61c845d1ed61ca411d808b042235bc4f38d7320a6044c3ca8797056a07ea00dc017030e3074629800513ea10ac0888b29001e01043ff87b30066018c3a2897f003632040278bdf0d162af45ff81f106ea0cdc00888cf226e236461c8ce3002632540f380d31e0a279c6b981010cc214cc304813508ba129c0e481131ed602a436b82b5056e07ec36f8613229104d625d81d3032e1d840bc8259044904063ff897f226e004c077827f0476494200bd0df008200cc00b81f080371a6409f40178eb2003c00d891f037a05ec0738023031a091c00b817d0202064455e80f50022066c10684531a7209741048429084e138437d4101923e003c00d8023031a005c0be82470526031c07ec95f01e903968d88e5909c20802063c17d01ce0cfc0078097036605ec0de87ff0f3209c4008805d0336083420e8729018e27d452d813d1f42143c11d80fd0116084454589e71ae6414c3ca879708d5031e19f8a15140a0a3c1618a8b02261bdc16d8f8a802f1ffc301837d1b3a004c0f38749002e1e0204ec6032c4200d43a481dd21c2445a014c6ff0ffe1dbc3a486d28037003c04b87ff00c61d1446c891f031a039c0be801b033600a44f38d151f42493c4af80ef047603d4330930506ea022c299860921c208b4114876103ba1b5a014c00f0036066c031817d0ffe23640c6897f0e8a257c07a8337226e004c18981e703223c1420e84bb135e0724299816480371ffc4bf8745005600a42c6801b03ce045c76180e4812f1ffc1b94041812e065435983fb012e027401980410039025e04e80230066003c08081f1192a336c020809717fe1f9c9348c95018e4c5208fc6030865040e23e81ef078e))) (q (q (ReplayFast.packedGroup 6 0x15e42b9800900320e4c06b86490c520ebc3e18aab0e161f740ca800700120e4c00c80d700fa01ec5398005151a003a006c00d0201005e40b81310835003600483930066003400c80d707660284008c91f0321003e19b815b2a4a02c428480d91af500362098018801307c40088017001a008c1608029001e00240c386b3183a329c64a8c390cd21ba400d809f17be0c9464080f908f23d3c52b864b1342151c1e5401b8012307400b800d00460b040088c39192a1acc6538049001e00a43ff87b30066006c03c8bff19c600743919621255500765ff8187067a1acc33486e91652007452d8f751de6257c07d85091902180c21b84d91cb2097c526879714423e040dc401d8dd20cf402e40098022008c0068017001e1e64004801d032a192431486970e123cf43a0401d905a008448f891b032605ec0c6819103360cf407c80d315de520488586e714b636b450a820905460a9415e827b0a9a13aa004c0490022005c0068023005200cc007801b00f20074160800f0ffe1ecc3cc891f037a064c0bd8247031a066c07a81b30012257c0be40098e660cf429f86030d5a00d436f808901321e543cb82d50012296c5188f0709961424208843714d21364970405d9446071441c81b880930044011800d002e017402481f080bb20b4031805d0119018e047819480bb20b4953891f0095012600780330052025c00892a7002e003401182c10ffe012402e81870d6630746538c9517fe314c671842b0cd21ba400290210182296c066895f1902180cb1087231de6142421b84d91cb2097c5268a570f2a28842f882df07ad017695382c100ba018c0ca87ab0c921c2c3e186c10d2e1c243a08753085611bc37486670e661ac439480c114a227ac0f180a507ad018e48f817d01fa063202ec6032c421ab401a87230dbe007495382c1123e06f40c980e702f6091c0c680f5041a066c0d98087013202244fa8a5b15921e543cb924f22ca08bc54b4049801e00cc014809700224a9c00b800d00460b043ff80bd00ba360c20e845d0092061c3598c1d194e3254a698c3918a6338c64086e9000a27d47b5823b011608441ad89e713de35cc8298dbf210a0ac40724049801e0cdc3ff83dd05f6360c22e805d083a02f41388097254e0b043d98049032a1eac324870b0d821a5c3848741035a1d4c00286e90cce1ca44fa8a5b159210c492790a7033e1e5c18281fa8093003c05e805f123e06340638192802307c4011800d001e00a43ff8017006600ac02b806303ce121402486b5002201a44d382d10c02170c3c1812d039e3b0a034c1e7224223440e595fa80230124011800d001e00cc0148057105a00ac00b81f50022061c04a8c1c8023004448f817d01ea2af40c84049801e00cc014800d00ae018c242802b009a1ffc3018139009201e40b58ec30ad648c49d891292bf50126019800f005200ac02b800d004620b400b809700920604034808d830e027460e4069905a07d4034808d032901a6026882d0582247c0de819302f606340d980f503221ccc0438a5b20023c1c079850916c601a2047c08d0d8101a641682c1037a064c073817b031a06cc07a819104120cfc9e48a4d038e109c51087950f2e160c3f04049802e003c0198029001a008c02b80630122180c015804d0272025c2d3882d0ffe168c19a807309f217143d881f50dbe0844034808d123e30746538c9517be0444024408d8c9218a48dd869680d3064c0bd818d03220cfc02440638ffe43849bf92c52102004c298937b1161015e0f783c71c56015c048864680af1ffc87094908043008448f8193067a066a025c187041a008648f817b032234bc0cd400d801a07c2008c64900d21b02006c00f0052005c01988d90042019c025800d0d2e18a446581950c9246ec3608361011900360078033002e00a446c80210096019c0068187183a3254640867f17be46ec7a78c530ff60d845ff400da1be003c010806711b21ffc4bf800d0d560d84075891f02fa063407a81910ff63d3a006c00f0042019c3ff88d9123e05f40c6867f0c22039c19f8097036606f43d9804b0322034c02b89f51592257c07a801125c60cdc106819b10da1d7c1bb800d08a6067c078823b0f2a1e5c31886bb023607ec4f382b51ae604aa02bc0d31b5a285483686328097023c3ff897f062500863ff8020805300a40f84041908a28842c081b88053015c2bc86b30c921eac0ca802907da005c019800f00821c24399861700461a5c37480630e16144c33394990a6e4b2c52d8a5f01a6136c5118a910c5206e400d85810f861fa413a82990ea6012c0d4855680c7065434b86e90d661c243998649102a018c3148e1b000e29340748a211556079c0f281570135018eb1081ef0036018c0e580070137120440a942504621ec427c84f105d9018e40a8062808300cc02b85790d6619240ca8029002e1d64007889f00821c2c01186970dd2035431488cb01a6477c5268a5314ae35ac5108de913a2268400391a7013606dc0d481e706c2120408f87810f86000c3f48043026603bc0e9815702ce079422180730e6e16042df81351b0a142426b81708137288430887ab032a03a406f9525102e171c0128f5100aa21143e1843d276216042cd809b0e82110c05481ab067a080a06ac0d5022e0fc43a991a7028212040754117951a27d4020870b01aa) (ReplayFast.packedGroup 6 0x24f465781b1018a3de40dd4029803236b451181c5236207941a6834b073d008e0068029015200340148023123e0292011c00500de00a4011812111ba00c446d805f00d2134c48f8cdb194e33446408c9500ee09546d680fe8063001403780230066237416081ef00522b7402b80350e461b7c48f8cdb1652314c6538cd1192a1e1c3348519000a00341c980310cd200d436f81ef15ba1c8c356805704c209e44328863013e0b94a0185bd14b6147c284843711562112018c1ef15ba38ac0ad8030813f001446e844b1a260b442c680e11a5a0ba41b4406f8052003403780a8811b001446e832f066a018c0ee808d24922172037c00d00520e4c019802300ae006c0158065800a026c037832f066a018c0ee807311a2020c25880130b1e1b5c03280bf0ecd026e002826103de38ac03187810e02077422583350425018e3a383da8053003404d809f000a00a404d88db0046011448f8cdb18a630e46538cd119020d141664029800a236c01980ad000a0cdc555804f07be00a403140ad800a026c46d8337004600cc0068393008a2374128844b01431c04300885d00531d240144023801a028401180a9923e492a011c005014200cc006839304c2008c02b80a709a609e401588b1065e222403e40a7800a4a3c026801b0d2a019c8e58577014e000c2e1844b05a208ccb2a40a7800a1a5403391cb251e01342bb9619150a06dc2c6908d1a2613b459d40a597fe0ee45ef402380ae008a050c033001a0e4c04d809d013f247ca53409d800a360c128809d03a2123c2258601260d0276002851704a1026e00288db066e00ac0194099800a2b6c03e81b7251e006c03780990dbe1c040c2806a813301bc0da8005100602fc36c4089800a070c0fe407d800a574455b400d800a0034044809b11b605ec0be86730131012e00288dd03de06340a580c503ad003602b80050112026c08381f10066003403e8293048e05ec0c380e7013a066c1068045068a064402582b3008e0a3204ec10500fa091c56b91bd01e9026e0448033020e003402b844502fa025c04cce990209025e002867f11ba063204ad0b702f902462ff94fa8113001446d8089025d023e00283bd071a375433084851655023600283d3042607bc1978335050a12e400981cd0e92052c42e80e12ad9022e9cb8280811307c4044810680ef32548cf8077194d022600d800d01124d7c48f8c9524fa320201dc005077a00ec0d2837a807700141de81a50b1a2adcb229475015e48c413280130076073c0a24089820e015c00682d30065021e40486d28107079c3a488d08103001455d838312c101f655580ec806f001440483bd0ad63fac1be80370a4e00ec55b400d800a236c006407b800a07bc1e9869902a50196048874700ca1b5a037c005077a01bc0f687051a260a142c64069815a31dc3fd8bf480af236c002400d80d204140c587db00ae006c0064069923e334466d87db00ae329c00d812880af006c02b81f100d2062c082818d00f300146cd94310d0605f4022819080d307c402b801b123e336c64a8cd1000a366ca188683190201145ef4063800a04bc1e8833707be070c8ce802880bb085490a814924690166002874503de0f4c34c81c30efd015e002801b0066015c0c58105031a1f6c0f88107077a035c7378190804b001400c83bd01ae0644082818b0f0e061c0de8759004a05f414a826905c60084111823703662e64286885503f209244de8a45246a0882010c005004a0ef4010405783e2001400d803300ae0ef4083891f01ae32547378bde80af13449a38a6b15b6019c3134049866e00ae0028261077a056c014d4b1025d009600286951762472c2054023800a04bc1de8023038602ea011c005077a04bc010c1c30211007605b85aa803723740024019869e001200bc43b1e45004606582cb05c100160028106801b091c4734009858a0772002c009000a005c008800c802f00cc0028009003200ac4e380172bfe172c324401780120064002803300560e4c02b81ef00fa38ac07686a504fa01440aa817f01c64384053400d909a221c0034005801200641c980330022192400d8629075e0eac3e1879d066e005c01980110c92002400d862907561e741d787c3001a1c242bc86b3032a00642b9801d0e161ebc3ee80210ea60aa413a8a8d00b2001453940218ae600241c98019066e056c3848649032a5494010800505ce1b02010c5130fba01f4004801914b62a340418d7b0dfe08ec0fe82ea803b192400486290756030c3ce401b83e2003400887090af21acc324819500661d6400480190726227c00d89c7003a1c2c02880210d2e009400286c10046001a012c60f0cce1fa42898a3514b62a3428f850f0e7a245c3df824304ee16b2011c009072600640f78e2b003611f408184b9021610f40099525004900860f78e2b0d4a09f40bf81550026038c2fd9221231500760048019072600cc00e8011000e2054b1092d701d10076019801b001a004438486b30c9206540048019072601f42b986a501021b040028a8d01721c2c02884d3055205fc0744011820200cc00483b302c60c1c00d8bdf00120ecc0b183070022006e19b80090032360c0f7858d1e7e17ec40b807d0d4a488445b400f9e9a5492006c009003200cc00686490842192400480190726035c31483af0f86003c0988006801f)) (q (ReplayFast.packedGroup 6 0x792007c6031552003c034809f0b7a2112015c00d003a1f0c004801b0d2e184436080330af215cc3c386b300561d041ec846f048a071415089f507260e8c96d862901de0a24028807a8057003400b801f0af215cc3e187df0d2e184437487590f0e227c03480a7251e1c2c45e88cb0c5200c475690b1069a294c431802193a2017200ec00d002e002400d8697006615e43598337003a1c24399802b0041007600b800d007e1a5c30886e90ae600741ec809d155600c600686970e16232c14b4021801a005c00f86110ae61e1c1ec81db14d21ba4360823903ca220c442815d02be02aa00ec049002d002600680330012003400d8697006615e42b987870d661b04010874107b211bc00e87c30fbe091401887090c1e071415f82a1151a002c1c983a30f7a02643148513006a1c2a018c00d0af2001c00685730fbe11bc3c380590c522d044fc8a911ce621b4018870b117a232c57d40318c0602ec88b81dc803b0034003800d007e00841ec874100361a5c01985790ae61e1c3598099003a1c2430780310c5220b404180f92a4a021455d85130e1500c60068017007a488c385401d807e026404e8745003a022436c859f07350086006801b0066001c034809b011e0264010808329620cdc03240098012001a012c00d000d007e00687aa802f0654006c017006202a40f880570062003400f8045002e07cc08287f1004a05f2018c0570062005c48f89f08063015c0574025810200ca00fc05703e2007c0978017268e134400680950065007e00b81050fb6062a00bc057002e07c2004c0250096002200bc05f014a005c0c8801b031a1a0c00f803111cd007e0068045003e015202fc01b015a017c052818b00360634082801700f102b605282cf030d01e60188078812b01f4022803f0159017e006804500aa11f404a4055802e00349d8961100d202fc174805e8023011402a8f51002102ae055862a814b006c0578017123e32545ef80a51cdd02be0f8812f007e0034022807d020e00cc056c33701ba01fa03ec47f059601f2054c05704cd00160f480048133070c00240978436001204ac6810009024e1ef8004811f0984002408b8782001203ed1b7000901de109800480eb0464002403d807a0012038c22b000901be225800480d30ef4002405f86d20012025c4410009011621c8004807f0f44002403987a60012012c1dd02e5005e00b81f080130a7c0b98009083100763a286d4802f001446d8017020d00660a78004802f001400680170032009400e8038804b00140068019002e00cc1e080a8802f001446e8017020a063404a8005001a011400ec3c10065005e00c801700a212744738005001a237421c868500be07bc03d8b6f021a050200bc005001a00641e98439008a11f401f812f002e3bdc3b38ecd02750066002800d07a610e41288032801b041c0f8801d001a012c012801d003200341c9803300c200c402b812280c3001419b880b007a23746c182510896180445995fd21c2074442e4025803a0034012804ba496247c01cc0f5074a066a012c0050032202c19b80250072111402783df117500e6006801d004a00c400c8057066e202c093800d003a0094018801900ae14ea018c19b074e0642012c01d001a0e4c04e8032803b07c400288db0036006400683930066008c9d5801d030e329c0529025192a00fc1bd809b00ea223403b8a4d00b62dac01282651ca204741c64025800a00341c9837b111a098401280ef20d24454298859b0e4617b2012c00506f622340f793ab04c20e3465780db0a6200c43e5401d803200349d58025123e0072012c0050036006400683930066008c9d58261007e0dec0f7809b00be223448f818d02f61ccc0128a5b0a3e466428480ef0f9639443ea8caf01b609e4018c59b222e0622012c005031a00fc14a800d0726008c0bd809b06f6223404993ab00a2017c1308dad0096396436f885d05364634728838720d2344c71d8ab304f1008e00283bb111a14d43a58e51011e022c08a93871a25007607a83b9032100660f88005001a0e4c011818b01ce061c00c819107720e9c07a819b11b604143ed803102fa1a2c019801b003a0014149817b031a0cdc0ad8261032205f40c588db020a1e1c3ed81bd296206cc11180b326de093454688570e460d341a58dad10ba1b7c01c401d800a236c0c5818702fa006c0c6833702b609843ac81050f0e064407381bd113e2b6c03e85c7004a1844a5881b30446215c42a80611b922ddc286823b033a08441348ead14fe1bac00e40618c221e1c5468a931b5a07141ac81d7069a0d2c0688060804b001400d818d11b604140c880e7113e02645268a531ad635244e880248063008c006801903220ee407a8029955600ca00cc0050046061c073818b001a0e4c014817d0fca00640cd83a5068a03d446d81050f0e00cc46e8097013a05ec14982b9037e245c1264019800a008c0c5800d0726039c014817d0fca061c01988dd251e026c04b818d02f60a4c15c81470e66296c52f8a811b5a274454885af0532006407a88db02fa062c134827304d90066002801902fa062c0de827111b6041414a878700e22532014c0050242061c0c581bd008a00f402b836b01ea04143c3803311ba07bc1859621006a026c0c6817b048e0a4c39186df0a3200a452d8a8d1b2602d48cc94c501de) (q (ReplayFast.packedGroup 5 0x4b2c526850900b6288472887d5233206e4077858114760622002c1f1001a005c35985730036000400280330eb2001c38480090c5201d4005870b117a013c00787c3005e003400f801700361a5c3a083a3008603243fa860f113e1b041ec846f2b360acc4fc88a513a229144319234801f006c000880b007e0cdc04980711172077404190e080170034004862900361a5c00387090c1e00cc00287410d66000402388e500521f0c1d18087002a1b041ec846f0565002600b80070066006c000803900c20024028808d00ee028403740098072180cb10930700c5001e0068033000a15cc00d8001088a22f4003800d002e007c00084450e16002c3e18741001218a41d1801b00ea1d14359869700321b0400780130a12033c51a8a331b5a281468a886300d621944868fa101a2024476240138002221c204400f801a005c31487410d661b7c48786d902ae451c7628661140e142451b80ce801700042228009009e202c19b8093117500263a2803903de1a64a5d877f0c02077403783352cbd001600b800d0ae60004429803b0ea5000e00680170d2e1ba430881ef0d32001400187230efe52ec30082d08007005c00f846f007207bc03d80ef021a4b6c0a089f513ee0cbc0e284bf083a1332000c05703e200342b986b30af200240198001001e1f0c3ef801b0d2e000c3848733003a1d4c00580210c52004c3a08ea31b165202010c00d0f86011401c81ef011612e43a0845d00923a8a00ec00d002e1c2439986970dd215cc4b1870b0c221e1c0098741003a18a4416948101f201b452d8347069236b45118e3310ca218c1568630803b01f402280392c423c4403f4013808a01a423e808b2c224ec425b84b905d202fc04b4003801a002400d80330002003c0018007001a005c00f84d3117a1c2c34b86110dd215e42b987c30fbe1d643c3889f00261d0400e8629119600c475690b110c60d240108a52803b0114087807d007252ec2fd807e802701a405180e8800700340228113009a001c34a80670c06011403e810f0176004c3c180030a5207b403985c30aed003e0068095000d00060068017003e00cc00485790ae61e1c35986c100361a5c3748611003a1f0c01587090e66258c38580250002003c1ec8239044e220c4428a6910ca218c4e081e48003005c00686b30e121ccc2bc85730fbe1a5c30886e90f0e18a44168519007a36bc28d804b006a077c0368a91217a0002025c471298a012670f819e807b003400b801f0af21c2435987330ae61ba428c86110f0e220c4428035044e01b412f8a6901ee139c1f281e4806b005c00687330dd20d341a5800100a646640af8a5b1446) (ReplayFast.packedGroup 3 0x20e015c0f88017001a006c34b80050dd218440008027110e1acc019802d0e1622f400187090cce1ccc85880411499000e00b800d003e243400d8001004e221c019802d117a048c00386b30ae6218c43287410d2e0014374861100221b041ec800300ea42c412f8a4d0f161e346b988eb1d89000e00b800d000e009c00080330246221c00883d90d8200b402886b30e82001400d807b0006043411d8f472ab6470a003c1f1002e0034034800100361a5c00286e90c22009c443923f006e1acc38588bd03fe008c04787091162445c39986671cb2))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458864 : (runProg 6 (evenMask 217) (s2458864,get4 s2458864 0) p2458864).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1448 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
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
  intro h54 h58 h59 h64 h122 h127 h188
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u118 := (R u54 Z2753 54)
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
  have good : Claims4 f s2458864 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2675,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z804 1),Z3582,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1451,Z4048,Z1451,Z1451⟩,Z2051⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z2821,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z974,Z3776,Z974,Z974⟩,⟨Z1563,(R Z4112 u127 127),Z1563,Z1563⟩,Z2238⟩,⟨⟨Z496,(R u57 Z3122 57),Z496,Z496⟩,⟨(R u7 Z1124 7),Z3917,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1742,Z2357⟩,⟨⟨Z633,Z3385,Z633,Z633⟩,⟨Z1353,Z3983,Z1353,Z1353⟩,Z1852,(R Z2485 u128 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2691,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z866,Z3620,Z866,Z866⟩,⟨Z1483,Z4064,Z1483,Z1483⟩,Z2117⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u64 (R u54 Z2861 54) 64),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z996,Z3809,Z996,Z996⟩,⟨Z1614,Z4128,Z1614,Z1614⟩,Z2260⟩,⟨⟨Z527,(R u64 Z3266 64),Z527,Z527⟩,⟨Z1186,Z3933,Z1186,Z1186⟩,Z1772,Z2381⟩,⟨⟨(R u70 Z676 70),Z3439,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1382,Z4000,Z1382,Z1382⟩,(R Z1900 u69 69),(R u54 Z2553 54)⟩⟩,⟨⟨⟨Z141,Z2726,Z141,Z141⟩,⟨Z903,Z3670,Z903,Z903⟩,⟨Z1512,Z4080,Z1512,Z1512⟩,Z2170⟩,⟨⟨(R u65 Z405 65),(R u57 Z2925 57),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1035,Z3868,Z1035,Z1035⟩,⟨Z1640,Z4144,Z1640,Z1640⟩,Z2294⟩,⟨⟨Z561,(R u64 Z3282 64),Z561,Z561⟩,⟨(R u57 Z1225 57),Z3951,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1801,Z2406⟩,⟨⟨(R u71 Z717 71),Z3495,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1404,Z4016,Z1404,Z1404⟩,(R u70 Z1946 70),(R Z2620 u59 59)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u54 Z2766 54),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z935,Z3722,Z935,Z935⟩,⟨Z1537,Z4096,Z1537,Z1537⟩,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨Z459,Z3052,Z459,Z459⟩,⟨(R u54 (R u6 Z1073 6) 54),Z3901,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,⟨Z1704,Z4160,Z1704,Z1704⟩,Z2330⟩,⟨⟨Z599,Z3335,Z599,Z599⟩,⟨(R Z1294 u58 58),Z3967,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1830,(R u64 Z2449 64)⟩,⟨⟨Z769,Z3545,Z769,Z769⟩,⟨Z1420,Z4032,Z1420,Z1420⟩,(R u71 Z1997 71),Z2652⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2679,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z821 65),Z3594,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1456,Z4052,Z1456,Z1456⟩,Z2061⟩,⟨⟨(R u71 Z308 71),Z2835,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z978,Z3783,Z978,Z978⟩,⟨Z1572,Z4116,Z1572,Z1572⟩,Z2242⟩,⟨⟨Z504,(R u64 (R u54 Z3160 54) 64),Z504,Z504⟩,⟨(R u71 Z1142 71),Z3921,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1746,Z2361⟩,⟨⟨(R u6 Z644 6),Z3412,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R (R Z1370 u89 89) u123 123),Z3987,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R Z1874 u5 5),(R u57 Z2493 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2695,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z875,Z3633,Z875,Z875⟩,⟨Z1487,Z4068,Z1487,Z1487⟩,Z2126⟩,⟨⟨Z368,Z2891,Z368,Z368⟩,⟨Z1001,Z3817,Z1001,Z1001⟩,⟨Z1619,Z4132,Z1619,Z1619⟩,Z2265⟩,⟨⟨Z537,(R u64 Z3270 64),Z537,Z537⟩,⟨Z1193,(R Z3937 u127 127),Z1193,Z1193⟩,Z1777,Z2387⟩,⟨⟨Z686,Z3446,Z686,Z686⟩,⟨Z1386,Z4004,Z1386,Z1386⟩,Z1905,(R Z2565 u58 58)⟩⟩,⟨⟨⟨Z164,(R (R Z2750 u118 118) u125 125),Z164,Z164⟩,⟨Z913,Z3691,Z913,Z913⟩,⟨Z1518,Z4084,Z1518,Z1518⟩,(R Z2193 u59 59)⟩,⟨⟨Z425,(R (R (R u57 Z2929 57) u58 58) u59 59),Z425,Z425⟩,⟨Z1043,Z3882,Z1043,Z1043⟩,⟨(R u1 Z1653 1),Z4148,(R u1 Z1653 1),(R u1 Z1653 1)⟩,Z2301⟩,⟨⟨Z572,Z3317,Z572,Z572⟩,⟨(R u57 Z1232 57),Z3955,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1813,Z2412⟩,⟨⟨(R u71 Z726 71),Z3503,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1408,Z4020,Z1408,Z1408⟩,(R u7 Z1962 7),Z2639⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u54 Z2777 54),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z945,Z3737,Z945,Z945⟩,⟨Z1544,Z4100,Z1544,Z1544⟩,Z2226⟩,⟨⟨Z469,(R u122 Z3092 122),Z469,Z469⟩,⟨(R u70 Z1089 70),Z3905,(R u70 Z1089 70),(R u70 Z1089 70)⟩,⟨Z1715,(R Z4164 u127 127),Z1715,Z1715⟩,Z2335⟩,⟨⟨Z610,Z3351,Z610,Z610⟩,⟨(R Z1316 u89 89),Z3971,(R Z1316 u89 89),(R Z1316 u89 89)⟩,Z1837,Z2463⟩,⟨⟨Z777,Z3564,Z777,Z777⟩,⟨Z1425,Z4036,Z1425,Z1425⟩,(R u71 Z2003 71),Z2657⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2683,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z845,Z3599,Z845,Z845⟩,⟨(R Z1475 u89 89),Z4056,(R Z1475 u89 89),(R Z1475 u89 89)⟩,(R u57 Z2070 57)⟩,⟨⟨(R u71 Z312 71),Z2844,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z984,Z3789,Z984,Z984⟩,⟨Z1587,Z4120,Z1587,Z1587⟩,Z2252⟩,⟨⟨Z512,(R u122 Z3203 122),Z512,Z512⟩,⟨(R u71 Z1150 71),Z3925,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1752,Z2366⟩,⟨⟨Z656,Z3422,Z656,Z656⟩,⟨(R (R Z1374 u89 89) u123 123),Z3992,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z1881,(R u57 Z2502 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2700,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z892,Z3651,Z892,Z892⟩,⟨Z1494,Z4072,Z1494,Z1494⟩,(R Z2140 u58 58)⟩,⟨⟨(R u1 Z377 1),(R (R Z2906 u118 118) u128 128),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1013,Z3835,Z1013,Z1013⟩,⟨Z1627,Z4136,Z1627,Z1627⟩,Z2269⟩,⟨⟨Z550,(R u64 Z3274 64),Z550,Z550⟩,⟨Z1200,Z3943,Z1200,Z1200⟩,Z1784,Z2393⟩,⟨⟨(R u7 Z697 7),Z3470,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1390,Z4008,Z1390,Z1390⟩,(R u54 (R u6 Z1921 6) 54),(R (R Z2590 u113 113) u118 118)⟩⟩,⟨⟨⟨Z190,(R u54 Z2755 54),Z190,Z190⟩,⟨Z922,Z3710,Z922,Z922⟩,⟨Z1523,Z4088,Z1523,Z1523⟩,Z2201⟩,⟨⟨Z434,(R u122 (R u121 Z2976 121) 122),Z434,Z434⟩,⟨(R Z1053 u69 69),Z3887,(R Z1053 u69 69),(R Z1053 u69 69)⟩,⟨(R u65 Z1670 65),(R Z4152 u127 127),(R u65 Z1670 65),(R u65 Z1670 65)⟩,Z2311⟩,⟨⟨Z577,Z3321,Z577,Z577⟩,⟨Z1271,Z3959,Z1271,Z1271⟩,Z1821,Z2421⟩,⟨⟨(R u71 Z732 71),Z3512,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1412,Z4024,Z1412,Z1412⟩,(R u7 Z1976 7),(R (R Z2644 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2808,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z951,Z3749,Z951,Z951⟩,⟨Z1549,Z4104,Z1549,Z1549⟩,Z2230⟩,⟨⟨Z477,(R (R Z3103 u123 123) u128 128),Z477,Z477⟩,⟨(R u70 Z1100 70),Z3909,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1722,Z2340⟩,⟨⟨Z618,Z3372,Z618,Z618⟩,⟨Z1334,Z3975,Z1334,Z1334⟩,Z1842,Z2470⟩,⟨⟨Z786,Z3570,Z786,Z786⟩,⟨Z1431,Z4040,Z1431,Z1431⟩,Z2028,Z2661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2687,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z856,Z3613,Z856,Z856⟩,⟨(R (R Z1479 u89 89) u125 125),Z4060,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,(R u57 Z2078 57)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z2856 u127 127),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z990,Z3803,Z990,Z990⟩,⟨Z1601,Z4124,Z1601,Z1601⟩,Z2256⟩,⟨⟨Z521,(R u64 Z3220 64),Z521,Z521⟩,⟨(R u71 Z1156 71),Z3929,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1760,Z2371⟩,⟨⟨(R u70 Z668 70),Z3432,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1378,Z3996,Z1378,Z1378⟩,Z1889,Z2541⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u54 Z2706 54),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z897,Z3656,Z897,Z897⟩,⟨Z1508,(R Z4076 u127 127),Z1508,Z1508⟩,(R u122 Z2155 122)⟩,⟨⟨(R u1 Z386 1),(R Z2910 u128 128),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1025 u5 5),Z3841,(R Z1025 u5 5),(R Z1025 u5 5)⟩,⟨(R Z1636 u128 128),Z4140,(R Z1636 u128 128),(R Z1636 u128 128)⟩,Z2276⟩,⟨⟨Z554,(R u64 Z3278 64),Z554,Z554⟩,⟨Z1210,Z3947,Z1210,Z1210⟩,Z1795,Z2398⟩,⟨⟨(R u7 Z704 7),Z3483,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1395,Z4012,Z1395,Z1395⟩,(R u70 Z1935 70),(R Z2615 u59 59)⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u54 Z2761 54),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z928,Z3716,Z928,Z928⟩,⟨Z1532,Z4092,Z1532,Z1532⟩,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨Z443,(R u122 (R u121 Z2980 121) 122),Z443,Z443⟩,⟨(R u6 Z1060 6),Z3897,(R u6 Z1060 6),(R u6 Z1060 6)⟩,⟨Z1693,Z4156,Z1693,Z1693⟩,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z583,Z3325,Z583,Z583⟩,⟨Z1290,Z3963,Z1290,Z1290⟩,Z1825,Z2435⟩,⟨⟨Z752,Z3519,Z752,Z752⟩,⟨Z1416,Z4028,Z1416,Z1416⟩,(R u71 Z1988 71),Z2648⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2817,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z965,Z3759,Z965,Z965⟩,⟨Z1558,Z4108,Z1558,Z1558⟩,Z2234⟩,⟨⟨Z484,(R u57 Z3112 57),Z484,Z484⟩,⟨(R u7 Z1116 7),Z3913,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1731,Z2348⟩,⟨⟨(R Z627 u69 69),Z3378,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1345 u59 59),Z3979,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z1848,Z2479⟩,⟨⟨(R u1 Z795 1),Z3577,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1442,Z4044,Z1442,Z1442⟩,Z2043,Z2665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2676,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z806 1),Z3589,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1452,Z4049,Z1452,Z1452⟩,Z2054⟩,⟨⟨(R u71 Z301 71),Z2823,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z975,Z3778,Z975,Z975⟩,⟨Z1565,Z4113,Z1565,Z1565⟩,Z2239⟩,⟨⟨Z500,(R u57 Z3123 57),Z500,Z500⟩,⟨(R u7 Z1127 7),Z3918,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1743,Z2358⟩,⟨⟨(R u6 Z635 6),Z3386,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1354,Z3984,Z1354,Z1354⟩,Z1860,(R Z2486 u128 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2692,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z868,Z3627,Z868,Z868⟩,⟨Z1484,Z4065,Z1484,Z1484⟩,Z2118⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u54 Z2862 54),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z998,Z3810,Z998,Z998⟩,⟨Z1615,Z4129,Z1615,Z1615⟩,Z2261⟩,⟨⟨Z529,(R u64 Z3267 64),Z529,Z529⟩,⟨Z1187,Z3934,Z1187,Z1187⟩,Z1773,Z2382⟩,⟨⟨(R u70 Z677 70),Z3441,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1383,Z4001,Z1383,Z1383⟩,(R Z1901 u69 69),(R u54 Z2554 54)⟩⟩,⟨⟨⟨Z161,Z2742,Z161,Z161⟩,⟨Z905,Z3682,Z905,Z905⟩,⟨Z1513,Z4081,Z1513,Z1513⟩,Z2175⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u57 Z2926 57),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1037,Z3875,Z1037,Z1037⟩,⟨(R u1 Z1647 1),Z4145,(R u1 Z1647 1),(R u1 Z1647 1)⟩,Z2297⟩,⟨⟨Z568,(R u64 Z3283 64),Z568,Z568⟩,⟨(R u57 Z1226 57),Z3952,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1803,Z2407⟩,⟨⟨(R u71 Z720 71),Z3498,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1405,Z4017,Z1405,Z1405⟩,(R u70 Z1949 70),Z2626⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u54 Z2770 54),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z937,Z3724,Z937,Z937⟩,⟨Z1538,Z4097,Z1538,Z1538⟩,Z2223⟩,⟨⟨Z460,(R u64 Z3069 64),Z460,Z460⟩,⟨(R u54 (R u6 Z1076 6) 54),Z3902,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,⟨Z1705,(R Z4161 u127 127),Z1705,Z1705⟩,Z2332⟩,⟨⟨(R Z601 u5 5),Z3337,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1295 u58 58),Z3968,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1831,Z2450⟩,⟨⟨Z771,Z3546,Z771,Z771⟩,⟨Z1421,Z4033,Z1421,Z1421⟩,(R u71 Z1999 71),Z2653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2680,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z824 65),Z3595,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1457,Z4053,Z1457,Z1457⟩,Z2062⟩,⟨⟨(R u71 Z309 71),Z2836,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z981,Z3784,Z981,Z981⟩,⟨(R Z1584 u127 127),Z4117,(R Z1584 u127 127),(R Z1584 u127 127)⟩,Z2243⟩,⟨⟨Z506,(R u64 (R u54 Z3172 54) 64),Z506,Z506⟩,⟨(R u71 Z1144 71),Z3922,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1748,Z2362⟩,⟨⟨(R u6 Z650 6),Z3413,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R (R Z1371 u89 89) u123 123),Z3989,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R Z1875 u5 5),(R u57 Z2496 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2696,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z882,Z3641,Z882,Z882⟩,⟨Z1488,Z4069,Z1488,Z1488⟩,Z2132⟩,⟨⟨(R u1 Z370 1),Z2892,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1002,Z3823,Z1002,Z1002⟩,⟨Z1621,Z4133,Z1621,Z1621⟩,Z2266⟩,⟨⟨Z542,(R u64 Z3271 64),Z542,Z542⟩,⟨Z1194,(R Z3938 u127 127),Z1194,Z1194⟩,Z1778,Z2388⟩,⟨⟨(R u7 Z688 7),Z3454,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1387,Z4005,Z1387,Z1387⟩,(R u54 (R u6 Z1915 6) 54),(R u122 Z2581 122)⟩⟩,⟨⟨⟨Z187,(R (R (R Z2751 u113 113) u118 118) u125 125),Z187,Z187⟩,⟨Z916,Z3696,Z916,Z916⟩,⟨Z1519,Z4085,Z1519,Z1519⟩,(R Z2194 u59 59)⟩,⟨⟨Z428,(R u122 (R u121 Z2973 121) 122),Z428,Z428⟩,⟨Z1045,Z3883,Z1045,Z1045⟩,⟨(R u1 Z1656 1),Z4149,(R u1 Z1656 1),(R u1 Z1656 1)⟩,Z2302⟩,⟨⟨Z574,Z3318,Z574,Z574⟩,⟨(R u57 Z1234 57),Z3956,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1814,Z2413⟩,⟨⟨(R u71 Z727 71),Z3505,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1409,Z4021,Z1409,Z1409⟩,(R u7 Z1965 7),(R (R Z2641 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u54 Z2779 54),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z947,Z3739,Z947,Z947⟩,⟨Z1545,(R Z4101 u127 127),Z1545,Z1545⟩,Z2227⟩,⟨⟨Z472,(R u122 Z3093 122),Z472,Z472⟩,⟨(R u70 Z1091 70),Z3906,(R u70 Z1091 70),(R u70 Z1091 70)⟩,⟨Z1716,Z4165,Z1716,Z1716⟩,Z2336⟩,⟨⟨Z612,Z3352,Z612,Z612⟩,⟨Z1322,Z3972,Z1322,Z1322⟩,Z1838,Z2465⟩,⟨⟨Z778,Z3566,Z778,Z778⟩,⟨Z1427,Z4037,Z1427,Z1427⟩,(R u71 Z2004 71),Z2658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2684,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z847,Z3602,Z847,Z847⟩,⟨(R (R Z1476 u89 89) u125 125),Z4057,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,(R u57 Z2072 57)⟩,⟨⟨(R u71 Z313 71),Z2845,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z986,Z3791,Z986,Z986⟩,⟨Z1589,Z4121,Z1589,Z1589⟩,Z2253⟩,⟨⟨Z513,(R (R (R Z3208 u118 118) u125 125) u128 128),Z513,Z513⟩,⟨(R u71 Z1152 71),Z3926,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1754,Z2367⟩,⟨⟨(R u70 Z661 70),Z3424,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1375,Z3993,Z1375,Z1375⟩,Z1883,(R u57 Z2503 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u54 Z2701 54),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z894,Z3652,Z894,Z894⟩,⟨Z1499,Z4073,Z1499,Z1499⟩,(R Z2141 u58 58)⟩,⟨⟨(R u1 Z379 1),(R (R Z2907 u118 118) u128 128),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1017,Z3837,Z1017,Z1017⟩,⟨Z1630,Z4137,Z1630,Z1630⟩,Z2271⟩,⟨⟨Z551,(R u64 Z3275 64),Z551,Z551⟩,⟨Z1202,Z3944,Z1202,Z1202⟩,Z1786,Z2394⟩,⟨⟨(R u7 Z700 7),Z3477,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1391,Z4009,Z1391,Z1391⟩,(R u6 Z1923 6),Z2594⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u54 Z2758 54),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z924,Z3712,Z924,Z924⟩,⟨Z1525,(R Z4089 u127 127),Z1525,Z1525⟩,Z2203⟩,⟨⟨Z437,(R u122 (R u121 Z2977 121) 122),Z437,Z437⟩,⟨(R Z1054 u69 69),Z3888,(R Z1054 u69 69),(R Z1054 u69 69)⟩,⟨(R u65 Z1673 65),Z4153,(R u65 Z1673 65),(R u65 Z1673 65)⟩,Z2317⟩,⟨⟨Z578,Z3322,Z578,Z578⟩,⟨Z1272,Z3960,Z1272,Z1272⟩,Z1822,(R Z2432 u127 127)⟩,⟨⟨Z735,Z3514,Z735,Z735⟩,⟨Z1413,Z4025,Z1413,Z1413⟩,(R u7 Z1977 7),(R Z2645 u123 123)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2811,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z953,Z3754,Z953,Z953⟩,⟨Z1550,Z4105,Z1550,Z1550⟩,Z2231⟩,⟨⟨Z478,(R u57 Z3106 57),Z478,Z478⟩,⟨(R Z1105 u118 118),Z3910,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1724,Z2341⟩,⟨⟨Z619,Z3373,Z619,Z619⟩,⟨Z1336,Z3976,Z1336,Z1336⟩,Z1844,Z2472⟩,⟨⟨Z787,Z3572,Z787,Z787⟩,⟨Z1434,Z4041,Z1434,Z1434⟩,Z2035,Z2662⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2688,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z858,Z3615,Z858,Z858⟩,⟨(R (R Z1480 u89 89) u125 125),Z4061,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,(R u57 Z2080 57)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z2857 u127 127),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z992,Z3805,Z992,Z992⟩,⟨(R u64 Z1603 64),Z4125,(R u64 Z1603 64),(R u64 Z1603 64)⟩,Z2257⟩,⟨⟨Z522,(R u64 Z3221 64),Z522,Z522⟩,⟨Z1158,Z3930,Z1158,Z1158⟩,Z1763,Z2377⟩,⟨⟨(R u70 Z670 70),Z3433,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1379,Z3997,Z1379,Z1379⟩,Z1890,Z2545⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u54 Z2707 54),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z898,Z3658,Z898,Z898⟩,⟨Z1509,Z4077,Z1509,Z1509⟩,(R u122 Z2157 122)⟩,⟨⟨Z391,(R (R Z2911 u118 118) u128 128),Z391,Z391⟩,⟨(R Z1027 u5 5),Z3854,(R Z1027 u5 5),(R Z1027 u5 5)⟩,⟨(R Z1637 u128 128),Z4141,(R Z1637 u128 128),(R Z1637 u128 128)⟩,Z2280⟩,⟨⟨Z556,(R u64 Z3279 64),Z556,Z556⟩,⟨Z1212,Z3948,Z1212,Z1212⟩,Z1797,Z2399⟩,⟨⟨(R u7 Z706 7),Z3486,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1400,(R Z4013 u127 127),Z1400,Z1400⟩,(R u70 Z1938 70),(R Z2616 u59 59)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u54 Z2762 54),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z929,Z3718,Z929,Z929⟩,⟨Z1533,Z4093,Z1533,Z1533⟩,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨Z450,(R u122 (R u121 Z2981 121) 122),Z450,Z450⟩,⟨(R u6 Z1063 6),Z3898,(R u6 Z1063 6),(R u6 Z1063 6)⟩,⟨Z1695,(R Z4157 u127 127),Z1695,Z1695⟩,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z586,Z3327,Z586,Z586⟩,⟨(R Z1291 u58 58),Z3964,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1826,(R u64 Z2438 64)⟩,⟨⟨Z758,Z3521,Z758,Z758⟩,⟨Z1417,Z4029,Z1417,Z1417⟩,(R u71 Z1991 71),Z2649⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2818,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z967,Z3762,Z967,Z967⟩,⟨Z1559,Z4109,Z1559,Z1559⟩,Z2235⟩,⟨⟨Z490,(R u57 Z3116 57),Z490,Z490⟩,⟨(R u7 Z1118 7),Z3914,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1733,Z2353⟩,⟨⟨(R Z628 u69 69),Z3380,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1346 u59 59),Z3980,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z1849,(R Z2482 u128 128)⟩,⟨⟨(R u1 Z798 1),Z3578,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1445,Z4045,Z1445,Z1445⟩,Z2045,Z2667⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2677,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z811 1),Z3591,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1453,Z4050,Z1453,Z1453⟩,Z2059⟩,⟨⟨(R u71 Z302 71),Z2824,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z976,Z3780,Z976,Z976⟩,⟨Z1566,Z4114,Z1566,Z1566⟩,Z2240⟩,⟨⟨Z501,(R u57 Z3124 57),Z501,Z501⟩,⟨(R u7 Z1129 7),Z3919,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1744,Z2359⟩,⟨⟨(R u6 Z638 6),Z3390,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1356,Z3985,Z1356,Z1356⟩,Z1866,(R Z2487 u128 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2693,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z872,Z3629,Z872,Z872⟩,⟨Z1485,Z4066,Z1485,Z1485⟩,Z2119⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u64 Z2867 64),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z999,Z3813,Z999,Z999⟩,⟨Z1616,Z4130,Z1616,Z1616⟩,Z2262⟩,⟨⟨Z533,(R u64 Z3268 64),Z533,Z533⟩,⟨Z1190,Z3935,Z1190,Z1190⟩,Z1774,Z2383⟩,⟨⟨(R u70 Z679 70),Z3443,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1384,Z4002,Z1384,Z1384⟩,(R Z1903 u69 69),Z2557⟩⟩,⟨⟨⟨Z162,(R (R (R Z2747 u113 113) u118 118) u125 125),Z162,Z162⟩,⟨Z907,Z3689,Z907,Z907⟩,⟨Z1516,Z4082,Z1516,Z1516⟩,Z2185⟩,⟨⟨Z421,(R u57 Z2927 57),Z421,Z421⟩,⟨Z1039,Z3880,Z1039,Z1039⟩,⟨(R u1 Z1649 1),(R Z4146 u127 127),(R u1 Z1649 1),(R u1 Z1649 1)⟩,Z2299⟩,⟨⟨Z569,(R u64 Z3284 64),Z569,Z569⟩,⟨(R u57 Z1229 57),Z3953,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1808,Z2409⟩,⟨⟨(R u71 Z721 71),Z3500,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1406,Z4018,Z1406,Z1406⟩,(R Z1952 u118 118),Z2627⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u54 Z2771 54),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z939,Z3733,Z939,Z939⟩,⟨Z1541,Z4098,Z1541,Z1541⟩,Z2224⟩,⟨⟨Z463,(R u64 Z3071 64),Z463,Z463⟩,⟨(R u54 (R u6 Z1077 6) 54),Z3903,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,⟨Z1707,Z4162,Z1707,Z1707⟩,Z2333⟩,⟨⟨(R Z602 u5 5),Z3339,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1312,Z3969,Z1312,Z1312⟩,Z1832,Z2457⟩,⟨⟨Z772,Z3547,Z772,Z772⟩,⟨Z1422,Z4034,Z1422,Z1422⟩,(R u71 Z2000 71),Z2655⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2681,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z830 65),Z3596,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1462,Z4054,Z1462,Z1462⟩,Z2063⟩,⟨⟨(R u71 Z310 71),Z2838,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z982,Z3786,Z982,Z982⟩,⟨(R Z1585 u127 127),Z4118,(R Z1585 u127 127),(R Z1585 u127 127)⟩,Z2250⟩,⟨⟨Z507,(R u64 (R u54 Z3173 54) 64),Z507,Z507⟩,⟨(R u71 Z1146 71),Z3923,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1749,Z2363⟩,⟨⟨(R u6 Z651 6),Z3415,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R (R Z1372 u89 89) u123 123),Z3990,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,Z1879,(R u57 Z2497 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2697,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z884,Z3644,Z884,Z884⟩,⟨Z1492,Z4070,Z1492,Z1492⟩,Z2135⟩,⟨⟨(R u1 Z373 1),Z2895,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1003,Z3830,Z1003,Z1003⟩,⟨Z1624,Z4134,Z1624,Z1624⟩,Z2267⟩,⟨⟨Z548,(R u64 Z3272 64),Z548,Z548⟩,⟨Z1196,Z3940,Z1196,Z1196⟩,Z1780,Z2390⟩,⟨⟨(R u7 Z691 7),Z3467,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1388,Z4006,Z1388,Z1388⟩,(R u6 Z1918 6),(R u122 Z2582 122)⟩⟩,⟨⟨⟨Z188,(R (R Z2752 u113 113) u125 125),Z188,Z188⟩,⟨Z919,Z3707,Z919,Z919⟩,⟨Z1520,Z4086,Z1520,Z1520⟩,(R Z2195 u59 59)⟩,⟨⟨Z431,(R u122 (R u121 Z2974 121) 122),Z431,Z431⟩,⟨Z1048,Z3884,Z1048,Z1048⟩,⟨(R u1 Z1659 1),Z4150,(R u1 Z1659 1),(R u1 Z1659 1)⟩,Z2304⟩,⟨⟨Z575,Z3319,Z575,Z575⟩,⟨(R u57 Z1235 57),Z3957,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1815,Z2415⟩,⟨⟨(R u71 Z729 71),Z3508,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1410,Z4022,Z1410,Z1410⟩,(R u7 Z1971 7),(R (R Z2642 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2806,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z949,Z3741,Z949,Z949⟩,⟨Z1546,Z4102,Z1546,Z1546⟩,Z2228⟩,⟨⟨Z473,(R u122 Z3094 122),Z473,Z473⟩,⟨(R u70 Z1095 70),Z3907,(R u70 Z1095 70),(R u70 Z1095 70)⟩,⟨Z1720,(R Z4166 u127 127),Z1720,Z1720⟩,Z2337⟩,⟨⟨Z613,Z3353,Z613,Z613⟩,⟨Z1328,Z3973,Z1328,Z1328⟩,Z1839,Z2466⟩,⟨⟨Z781,Z3568,Z781,Z781⟩,⟨Z1428,Z4038,Z1428,Z1428⟩,Z2005,Z2659⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2685,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z849,Z3606,Z849,Z849⟩,⟨(R (R Z1477 u89 89) u125 125),Z4058,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,(R u57 Z2074 57)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z2853 u127 127),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z987,Z3792,Z987,Z987⟩,⟨Z1595,(R Z4122 u127 127),Z1595,Z1595⟩,Z2254⟩,⟨⟨Z516,(R u64 Z3213 64),Z516,Z516⟩,⟨(R u71 Z1153 71),Z3927,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1757,Z2368⟩,⟨⟨(R u70 Z664 70),Z3425,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1376,Z3994,Z1376,Z1376⟩,Z1884,(R u57 Z2505 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u54 Z2703 54),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z895,Z3653,Z895,Z895⟩,⟨Z1500,Z4074,Z1500,Z1500⟩,(R Z2142 u58 58)⟩,⟨⟨(R u1 Z382 1),(R Z2908 u118 118),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1019,Z3839,Z1019,Z1019⟩,⟨Z1634,Z4138,Z1634,Z1634⟩,Z2273⟩,⟨⟨Z552,(R u64 Z3276 64),Z552,Z552⟩,⟨Z1204,Z3945,Z1204,Z1204⟩,Z1789,Z2395⟩,⟨⟨(R u7 Z701 7),Z3479,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1393,Z4010,Z1393,Z1393⟩,(R u54 (R u6 Z1924 6) 54),Z2597⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u54 Z2759 54),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z925,Z3713,Z925,Z925⟩,⟨Z1526,Z4090,Z1526,Z1526⟩,Z2205⟩,⟨⟨Z440,(R u122 (R u121 Z2978 121) 122),Z440,Z440⟩,⟨(R Z1056 u69 69),Z3895,(R Z1056 u69 69),(R Z1056 u69 69)⟩,⟨(R u65 Z1679 65),Z4154,(R u65 Z1679 65),(R u65 Z1679 65)⟩,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z579,Z3323,Z579,Z579⟩,⟨Z1274,Z3961,Z1274,Z1274⟩,Z1823,(R Z2433 u127 127)⟩,⟨⟨Z739,Z3515,Z739,Z739⟩,⟨Z1414,Z4026,Z1414,Z1414⟩,(R u7 Z1978 7),(R (R Z2646 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2814,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z958,Z3756,Z958,Z958⟩,⟨Z1552,Z4106,Z1552,Z1552⟩,Z2232⟩,⟨⟨Z480,(R u57 Z3110 57),Z480,Z480⟩,⟨Z1110,Z3911,Z1110,Z1110⟩,Z1725,Z2342⟩,⟨⟨Z622,Z3375,Z622,Z622⟩,⟨Z1339,(R Z3977 u127 127),Z1339,Z1339⟩,Z1846,Z2474⟩,⟨⟨Z789,Z3574,Z789,Z789⟩,⟨Z1436,Z4042,Z1436,Z1436⟩,Z2039,Z2663⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2689,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z860,Z3616,Z860,Z860⟩,⟨Z1481,(R Z4062 u127 127),Z1481,Z1481⟩,(R u57 Z2081 57)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z2858 u127 127),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z994,Z3806,Z994,Z994⟩,⟨(R u64 Z1607 64),Z4126,(R u64 Z1607 64),(R u64 Z1607 64)⟩,Z2258⟩,⟨⟨Z525,(R Z3237 u59 59),Z525,Z525⟩,⟨Z1163,Z3931,Z1163,Z1163⟩,Z1768,Z2379⟩,⟨⟨(R u70 Z673 70),Z3436,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1380,Z3998,Z1380,Z1380⟩,Z1892,(R u54 Z2547 54)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u54 Z2710 54),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z900,Z3663,Z900,Z900⟩,⟨Z1510,Z4078,Z1510,Z1510⟩,(R u122 Z2160 122)⟩,⟨⟨(R u65 Z396 65),(R u57 Z2923 57),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1032,Z3861,Z1032,Z1032⟩,⟨(R Z1638 u128 128),Z4142,(R Z1638 u128 128),(R Z1638 u128 128)⟩,Z2283⟩,⟨⟨Z559,(R u64 Z3280 64),Z559,Z559⟩,⟨(R u57 Z1220 57),Z3949,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1798,Z2401⟩,⟨⟨Z709,Z3488,Z709,Z709⟩,⟨Z1402,(R Z4014 u127 127),Z1402,Z1402⟩,(R u70 Z1940 70),(R Z2618 u59 59)⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u54 Z2764 54),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z931,Z3719,Z931,Z931⟩,⟨Z1534,Z4094,Z1534,Z1534⟩,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨Z451,(R u122 (R u121 Z2982 121) 122),Z451,Z451⟩,⟨(R u54 (R u6 Z1067 6) 54),Z3899,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,⟨Z1696,Z4158,Z1696,Z1696⟩,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z590,Z3328,Z590,Z590⟩,⟨(R Z1292 u58 58),Z3965,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1828,(R u64 Z2441 64)⟩,⟨⟨Z761,Z3522,Z761,Z761⟩,⟨Z1418,Z4030,Z1418,Z1418⟩,(R u71 Z1993 71),Z2650⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2819,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z972,Z3763,Z972,Z972⟩,⟨Z1561,Z4110,Z1561,Z1561⟩,Z2236⟩,⟨⟨Z493,(R u57 Z3117 57),Z493,Z493⟩,⟨(R u7 Z1120 7),Z3915,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1736,Z2355⟩,⟨⟨(R Z630 u69 69),Z3382,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1347 u59 59),Z3981,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z1850,Z2483⟩,⟨⟨(R u1 Z800 1),Z3579,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1448,Z4046,Z1448,Z1448⟩,Z2048,Z2668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2678,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z814,Z3593,Z814,Z814⟩,⟨Z1454,Z4051,Z1454,Z1454⟩,Z2060⟩,⟨⟨(R u71 Z303 71),Z2833,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z977,Z3782,Z977,Z977⟩,⟨Z1571,Z4115,Z1571,Z1571⟩,Z2241⟩,⟨⟨Z503,Z3158,Z503,Z503⟩,⟨(R u71 Z1139 71),Z3920,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1745,Z2360⟩,⟨⟨(R u6 Z641 6),Z3410,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1365,Z3986,Z1365,Z1365⟩,Z1869,(R u57 Z2490 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2694,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z873,Z3632,Z873,Z873⟩,⟨Z1486,Z4067,Z1486,Z1486⟩,Z2121⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u64 Z2868 64),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1000,Z3816,Z1000,Z1000⟩,⟨Z1618,(R Z4131 u127 127),Z1618,Z1618⟩,Z2264⟩,⟨⟨Z534,(R u64 Z3269 64),Z534,Z534⟩,⟨Z1191,Z3936,Z1191,Z1191⟩,Z1775,Z2385⟩,⟨⟨Z682,Z3445,Z682,Z682⟩,⟨Z1385,Z4003,Z1385,Z1385⟩,(R Z1904 u69 69),(R u54 Z2560 54)⟩⟩,⟨⟨⟨Z163,(R (R (R Z2748 u113 113) u118 118) u125 125),Z163,Z163⟩,⟨Z909,Z3690,Z909,Z909⟩,⟨Z1517,Z4083,Z1517,Z1517⟩,(R Z2191 u59 59)⟩,⟨⟨Z424,(R u57 Z2928 57),Z424,Z424⟩,⟨Z1041,Z3881,Z1041,Z1041⟩,⟨(R u1 Z1650 1),Z4147,(R u1 Z1650 1),(R u1 Z1650 1)⟩,Z2300⟩,⟨⟨Z570,(R u64 Z3290 64),Z570,Z570⟩,⟨(R u57 Z1231 57),Z3954,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1809,Z2410⟩,⟨⟨(R u71 Z723 71),Z3501,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1407,Z4019,Z1407,Z1407⟩,Z1958,Z2630⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u54 Z2776 54),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z942,Z3735,Z942,Z942⟩,⟨Z1543,Z4099,Z1543,Z1543⟩,Z2225⟩,⟨⟨Z468,(R (R (R Z3076 u58 58) u59 59) u188 188),Z468,Z468⟩,⟨(R u70 Z1086 70),Z3904,(R u70 Z1086 70),(R u70 Z1086 70)⟩,⟨Z1710,Z4163,Z1710,Z1710⟩,Z2334⟩,⟨⟨Z609,Z3341,Z609,Z609⟩,⟨(R u122 Z1315 122),Z3970,(R u122 Z1315 122),(R u122 Z1315 122)⟩,Z1833,Z2462⟩,⟨⟨Z775,Z3563,Z775,Z775⟩,⟨Z1424,Z4035,Z1424,Z1424⟩,(R u71 Z2002 71),Z2656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2682,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z840 u89 89) u113 113),Z3598,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1468,Z4055,Z1468,Z1468⟩,(R u57 Z2067 57)⟩,⟨⟨(R u71 Z311 71),Z2839,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z983,Z3787,Z983,Z983⟩,⟨(R Z1586 u127 127),Z4119,(R Z1586 u127 127),(R Z1586 u127 127)⟩,Z2251⟩,⟨⟨Z510,(R u64 Z3174 64),Z510,Z510⟩,⟨(R u71 Z1148 71),Z3924,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1751,Z2365⟩,⟨⟨(R u6 Z653 6),Z3417,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1373 u123 123),Z3991,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z1880,(R u57 Z2499 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2699,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z886,Z3645,Z886,Z886⟩,⟨Z1493,Z4071,Z1493,Z1493⟩,(R Z2138 u58 58)⟩,⟨⟨(R u1 Z376 1),Z2904,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1004,Z3833,Z1004,Z1004⟩,⟨Z1625,Z4135,Z1625,Z1625⟩,Z2268⟩,⟨⟨Z549,(R u64 Z3273 64),Z549,Z549⟩,⟨Z1198,Z3942,Z1198,Z1198⟩,Z1783,Z2392⟩,⟨⟨(R u7 Z695 7),Z3469,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1389,Z4007,Z1389,Z1389⟩,(R u6 Z1920 6),Z2583⟩⟩,⟨⟨⟨Z189,(R u54 Z2754 54),Z189,Z189⟩,⟨Z921,Z3708,Z921,Z921⟩,⟨Z1522,Z4087,Z1522,Z1522⟩,(R Z2196 u59 59)⟩,⟨⟨Z433,(R u122 (R u121 Z2975 121) 122),Z433,Z433⟩,⟨(R Z1051 u69 69),Z3886,(R Z1051 u69 69),(R Z1051 u69 69)⟩,⟨Z1661,Z4151,Z1661,Z1661⟩,Z2306⟩,⟨⟨Z576,Z3320,Z576,Z576⟩,⟨Z1269,Z3958,Z1269,Z1269⟩,Z1820,Z2419⟩,⟨⟨(R u71 Z730 71),Z3509,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1411,Z4023,Z1411,Z1411⟩,(R u7 Z1973 7),(R Z2643 u113 113)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2807,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z950,Z3743,Z950,Z950⟩,⟨Z1547,Z4103,Z1547,Z1547⟩,Z2229⟩,⟨⟨Z474,Z3098,Z474,Z474⟩,⟨(R u70 Z1097 70),Z3908,(R u70 Z1097 70),(R u70 Z1097 70)⟩,⟨Z1721,(R Z4167 u127 127),Z1721,Z1721⟩,Z2339⟩,⟨⟨Z616,Z3359,Z616,Z616⟩,⟨Z1330,Z3974,Z1330,Z1330⟩,Z1841,Z2468⟩,⟨⟨Z784,Z3569,Z784,Z784⟩,⟨Z1430,Z4039,Z1430,Z1430⟩,Z2011,Z2660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2686,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z854,Z3610,Z854,Z854⟩,⟨(R Z1478 u125 125),Z4059,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R u57 Z2076 57)⟩,⟨⟨Z315,(R Z2854 u127 127),Z315,Z315⟩,⟨Z988,Z3795,Z988,Z988⟩,⟨(R u64 Z1597 64),Z4123,(R u64 Z1597 64),(R u64 Z1597 64)⟩,Z2255⟩,⟨⟨Z519,(R u64 Z3219 64),Z519,Z519⟩,⟨(R u71 Z1155 71),Z3928,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1758,Z2369⟩,⟨⟨(R u70 Z667 70),Z3427,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1377,Z3995,Z1377,Z1377⟩,Z1886,(R u57 Z2506 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u54 Z2704 54),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z896,Z3654,Z896,Z896⟩,⟨Z1505,Z4075,Z1505,Z1505⟩,(R Z2143 u58 58)⟩,⟨⟨(R u1 Z385 1),(R (R Z2909 u118 118) u128 128),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1022,Z3840,Z1022,Z1022⟩,⟨(R Z1635 u128 128),(R Z4139 u127 127),(R Z1635 u128 128),(R Z1635 u128 128)⟩,Z2275⟩,⟨⟨Z553,(R u64 Z3277 64),Z553,Z553⟩,⟨Z1207,Z3946,Z1207,Z1207⟩,Z1794,Z2396⟩,⟨⟨(R u7 Z703 7),Z3481,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1394,Z4011,Z1394,Z1394⟩,(R u54 (R u6 Z1925 6) 54),Z2601⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u54 Z2760 54),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z926,Z3715,Z926,Z926⟩,⟨Z1528,Z4091,Z1528,Z1528⟩,Z2214⟩,⟨⟨Z442,(R u122 (R u121 Z2979 121) 122),Z442,Z442⟩,⟨Z1057,Z3896,Z1057,Z1057⟩,⟨(R (R Z1687 u105 105) u113 113),Z4155,(R (R Z1687 u105 105) u113 113),(R (R Z1687 u105 105) u113 113)⟩,(R Z2324 u105 105)⟩,⟨⟨Z580,Z3324,Z580,Z580⟩,⟨Z1283,Z3962,Z1283,Z1283⟩,Z1824,(R Z2434 u127 127)⟩,⟨⟨Z745,Z3517,Z745,Z745⟩,⟨Z1415,Z4027,Z1415,Z1415⟩,Z1979,Z2647⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2815,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z959,Z3757,Z959,Z959⟩,⟨Z1553,Z4107,Z1553,Z1553⟩,Z2233⟩,⟨⟨Z481,(R u57 Z3111 57),Z481,Z481⟩,⟨(R u7 Z1113 7),Z3912,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1730,Z2346⟩,⟨⟨Z625,Z3376,Z625,Z625⟩,⟨(R Z1344 u59 59),(R Z3978 u127 127),(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z1847,Z2476⟩,⟨⟨Z792,Z3575,Z792,Z792⟩,⟨Z1440,Z4043,Z1440,Z1440⟩,Z2042,Z2664⟩⟩⟩,⟨⟨⟨⟨Z35,Z2690,Z35,Z35⟩,⟨Z863,Z3619,Z863,Z863⟩,⟨Z1482,Z4063,Z1482,Z1482⟩,(R u57 Z2083 57)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2859,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z995,Z3808,Z995,Z995⟩,⟨Z1608,Z4127,Z1608,Z1608⟩,Z2259⟩,⟨⟨Z526,(R u64 Z3265 64),Z526,Z526⟩,⟨Z1181,Z3932,Z1181,Z1181⟩,Z1769,Z2380⟩,⟨⟨(R u70 Z674 70),Z3437,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1381,Z3999,Z1381,Z1381⟩,Z1895,(R u54 Z2548 54)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2719,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z902,Z3665,Z902,Z902⟩,⟨Z1511,Z4079,Z1511,Z1511⟩,(R Z2165 u105 105)⟩,⟨⟨(R u65 Z399 65),(R u57 Z2924 57),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1034,Z3866,Z1034,Z1034⟩,⟨(R Z1639 u128 128),Z4143,(R Z1639 u128 128),(R Z1639 u128 128)⟩,Z2289⟩,⟨⟨Z560,(R u64 Z3281 64),Z560,Z560⟩,⟨(R u57 Z1223 57),Z3950,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1799,Z2404⟩,⟨⟨(R u71 Z714 71),Z3491,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1403,Z4015,Z1403,Z1403⟩,(R u70 Z1944 70),(R Z2619 u59 59)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u54 Z2765 54),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z933,Z3721,Z933,Z933⟩,⟨Z1535,Z4095,Z1535,Z1535⟩,(R Z2221 u123 123)⟩,⟨⟨Z457,(R u122 Z2998 122),Z457,Z457⟩,⟨(R u6 Z1071 6),Z3900,(R u6 Z1071 6),(R u6 Z1071 6)⟩,⟨Z1701,Z4159,Z1701,Z1701⟩,Z2329⟩,⟨⟨Z596,Z3331,Z596,Z596⟩,⟨(R Z1293 u58 58),Z3966,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1829,(R u64 Z2443 64)⟩,⟨⟨Z763,Z3524,Z763,Z763⟩,⟨Z1419,(R Z4031 u127 127),Z1419,Z1419⟩,(R u71 Z1994 71),Z2651⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2820,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z973,Z3775,Z973,Z973⟩,⟨Z1562,Z4111,Z1562,Z1562⟩,Z2237⟩,⟨⟨Z495,(R u57 Z3118 57),Z495,Z495⟩,⟨(R u7 Z1122 7),Z3916,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1741,Z2356⟩,⟨⟨(R Z631 u69 69),Z3384,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R Z1348 u59 59),Z3982,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z1851,(R Z2484 u128 128)⟩,⟨⟨(R u1 Z802 1),Z3581,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1450,(R Z4047 u127 127),Z1450,Z1450⟩,Z2049,Z2674⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458864 ok2458864)
