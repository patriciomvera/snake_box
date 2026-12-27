import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s1825498 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 4362592315) (lf 68726792478821) (lf 1867876)) (node (lf 7969822190145161576584) (lf 129206509461699) (lf 1900728) (lf 7969822190145161576584)) (node (lf 101716168335525) (lf 122060220711062) (lf 3547567) (lf 101716168335525)) (node (lf 101167217803412) (lf 123710025179345) (lf 98967321215016) (lf 101167217803412))) (node (node (lf 1695919) (lf 1581121) (lf 139104396091565) (lf 126458199326806)) (node (lf 10805829787) (lf 7449862223) (lf 139104060407996) (lf 10805829787)) (node (lf 1053937981860438178) (lf 1794139) (lf 3514795) (lf 1053937981860438178)) (node (lf 35737953558553) (lf 6913024035) (lf 105565196386356) (lf 35737953558553))) (node (node (lf 117110136283283) (lf 5033730115) (lf 1080995317913796782) (lf 128658162139236)) (node (lf 1008894837821505688) (lf 131955422773452) (lf 3416479) (lf 1008894837821505688)) (node (lf 12819226795) (lf 139103053766869) (lf 3359091) (lf 12819226795)) (node (lf 12953526441) (lf 13208364209916567371814) (lf 119858981978166) (lf 12953526441))) (node (node (lf 118209782210711) (lf 1630279) (lf 1085497268139327664) (lf 118209782210711)) (node (lf 125906229502117) (lf 121510330671253) (lf 3375413) (lf 125906229502117)) (node (lf 3959840803) (lf 6376087639) (lf 3441023) (lf 3959840803)) (node (lf 106115557187757) (lf 128108608659625) (lf 131953878499386) (lf 106115557187757)))) (node (node (node (lf 13020446866) (lf 4228341815) (lf 68726792429645) (lf 2064508)) (node (lf 50031738707987) (lf 6241755205) (lf 15571026104) (lf 50031738707987)) (node (lf 128105521160357) (lf 53332287348761) (lf 3424597) (lf 128105521160357)) (node (lf 11437260579666835947542) (lf 123709890961569) (lf 1376296) (lf 11437260579666835947542))) (node (node (lf 10403094675) (lf 106115691389105) (lf 1957999) (lf 123159932829786)) (node (lf 12819095707) (lf 16040730831) (lf 1024065) (lf 12819095707)) (node (lf 12685025453) (lf 999920078253801626) (lf 3457381) (lf 12685025453)) (node (lf 31339638497305) (lf 107598678076773038304280612) (lf 119858847760436) (lf 31339638497305))) (node (node (lf 954848893111279762) (lf 111063963566275) (lf 7584211053) (lf 131956831289446)) (node (lf 11476983971) (lf 5839151171) (lf 3547567) (lf 11476983971)) (node (lf 8781505959783715651750) (lf 123709890928797) (lf 3506547) (lf 8781505959783715651750)) (node (lf 34638576115755) (lf 128108608413863) (lf 128655075131446) (lf 34638576115755))) (node (node (lf 963870386419851410) (lf 127008023044291) (lf 811091) (lf 963870386419851410)) (node (lf 1026919682631049378) (lf 120960574849172) (lf 3506485) (lf 1026919682631049378)) (node (lf 33538661834773) (lf 123710025195735) (lf 102264782405656) (lf 33538661834773)) (node (lf 106115557138605) (lf 132506789388457) (lf 117660629778496) (lf 106115557138605)))) (node (node (node (lf 147339658756124) (lf 106115691405495) (lf 132507057873069) (lf 125358553464916)) (node (lf 10805813403) (lf 14832771277) (lf 1925339) (lf 10805813403)) (node (lf 1400875) (lf 119311441764505) (lf 3359063) (lf 1400875)) (node (lf 104465954168982) (lf 1013431976714764448) (lf 123156577386536) (lf 104465954168982))) (node (node (lf 29138736029715) (lf 106115557171361) (lf 7449960551) (lf 131956025983066)) (node (lf 14966841503) (lf 14966972615) (lf 8389533793) (lf 14966841503)) (node (lf 15906349229) (lf 51133398294557) (lf 3408231) (lf 15906349229)) (node (lf 106115288719513) (lf 130307766132933) (lf 128654940913716) (lf 106115288719513))) (node (node (lf 30238650343447) (lf 117111747289283) (lf 132507057856721) (lf 138554572243056)) (node (lf 55528894275619) (lf 46734814781461) (lf 3195149) (lf 55528894275619)) (node (lf 132504104607913) (lf 139103053717661) (lf 3187075) (lf 132504104607913)) (node (lf 1548349) (lf 127558852591782) (lf 1523770) (lf 1548349))) (node (node (lf 119307817394327) (lf 126458200121538) (lf 8389566565) (lf 119307817394327)) (node (lf 56628003282983) (lf 12617996333166656897046) (lf 3424567) (lf 56628003282983)) (node (lf 93091568007182266614972436) (lf 123710025162911) (lf 117657945423896) (lf 93091568007182266614972436)) (node (lf 139101174472861) (lf 1925227) (lf 126456722931776) (lf 139101174472861)))) (node (node (node (lf 13691617436) (lf 864796144299327662) (lf 139104396091621) (lf 138552693194836)) (node (lf 12684894365) (lf 15906611405) (lf 2072701) (lf 12684894365)) (node (lf 10994736874783114616866) (lf 15101272277) (lf 3490135) (lf 10994736874783114616866)) (node (lf 35737953558581) (lf 6913040483) (lf 131952670539816) (lf 35737953558581))) (node (node (lf 46731190542357) (lf 869299194305118368) (lf 132507192090799) (lf 128657893703776)) (node (lf 123705863938201) (lf 132505178595533) (lf 3187075) (lf 123705863938201)) (node (lf 4228243495) (lf 123709890978005) (lf 3359083) (lf 4228243495)) (node (lf 106115288703129) (lf 129757943210148) (lf 105565330604086) (lf 106115288703129))) (node (node (lf 100615985504407) (lf 125358017388738) (lf 1085498367919587504) (lf 100615985504407)) (node (lf 10773348923201055662114) (lf 102762974726246480931749908) (lf 3244303) (lf 10773348923201055662114)) (node (lf 3959857203) (lf 1826911) (lf 3441021) (lf 3959857203)) (node (lf 33539064504349) (lf 62129454243881) (lf 123157785346106) (lf 33539064504349))) (node (node (lf 6789122479188201341064) (lf 12175328513094859710530) (lf 7852564533) (lf 6789122479188201341064)) (node (lf 127005875298467) (lf 119311441649815) (lf 3359035) (lf 127005875298467)) (node (lf 101716973625493) (lf 1008928926440472734) (lf 126454038577176) (lf 101716973625493)) (node (lf 9298023808194401632412) (lf 1071986469458493610) (lf 1736788) (lf 9298023808194401632412))))) (node (node (node (node (lf 1335443) (lf 4362592311) (lf 59930565189709) (lf 1884262)) (node (lf 7969822190145161560200) (lf 981897982156300482) (lf 1769656) (lf 7969822190145161560200)) (node (lf 128104447402149) (lf 1777753) (lf 3195211) (lf 128104447402149)) (node (lf 103366241058964) (lf 123710025179297) (lf 100066832859176) (lf 103366241058964))) (node (node (lf 13825851550) (lf 106115691421881) (lf 139104127590605) (lf 128657222615126)) (node (lf 10805829783) (lf 14027448523) (lf 210014103650366) (lf 10805829783)) (node (lf 1053944579064422562) (lf 52233044189211) (lf 3375461) (lf 1053944579064422562)) (node (lf 31339772715033) (lf 7181459523) (lf 1474612) (lf 31339772715033))) (node (node (lf 117110136316053) (lf 13356277955) (lf 1080995317913600174) (lf 131956697071716)) (node (lf 1335331) (lf 5839167571) (lf 3449251) (lf 1335331)) (node (lf 12819226791) (lf 121510733455517) (lf 3391859) (lf 12819226791)) (node (lf 12953526425) (lf 13208337187768711561254) (lf 123157516910646) (lf 12953526425))) (node (node (lf 819742003801809042) (lf 56630687883331) (lf 958563) (lf 819742003801809042)) (node (lf 810742502202319010) (lf 120960776315076) (lf 3391797) (lf 810742502202319010)) (node (lf 3959840787) (lf 6376087583) (lf 92369177608216) (lf 3959840787)) (node (lf 106115557187741) (lf 16175145191) (lf 138550948364346) (lf 106115557187741)))) (node (node (node (lf 17717067785) (lf 4228341807) (lf 68726792429613) (lf 117661971955796)) (node (lf 87421711769747) (lf 13758980293) (lf 2072811) (lf 87421711769747)) (node (lf 8560118005452542083208) (lf 53332287332377) (lf 3473749) (lf 8560118005452542083208)) (node (lf 11437233557518980268054) (lf 123709622460577) (lf 116559507521576) (lf 11437233557518980268054))) (node (node (lf 10403111059) (lf 106115691389089) (lf 62129856929895) (lf 125358956118106)) (node (lf 14966579355) (lf 13893198023) (lf 925793) (lf 14966579355)) (node (lf 15906250925) (lf 1810525) (lf 3506533) (lf 15906250925)) (node (lf 35737953443865) (lf 107598382910851810972958756) (lf 123157382692916) (lf 35737953443865))) (node (node (lf 954862087519248530) (lf 1613893) (lf 132507192107217) (lf 138553901154406)) (node (lf 93469629776035) (lf 5839151123) (lf 3383707) (lf 93469629776035)) (node (lf 106114751783085) (lf 139103322218701) (lf 3539315) (lf 106114751783085)) (node (lf 11584834534455804051498) (lf 131407143297191) (lf 131953610063926) (lf 11584834534455804051498))) (node (node (lf 84628054252196339615170568) (lf 127008023109831) (lf 811059) (lf 84628054252196339615170568)) (node (lf 1026919682631073957) (lf 1761367) (lf 3522869) (lf 1026919682631073957)) (node (lf 93089501971846011145191444) (lf 123710025195727) (lf 105563317338136) (lf 93089501971846011145191444)) (node (lf 106115557138589) (lf 15638241449) (lf 119859653066816) (lf 106115557138589)))) (node (node (node (lf 1417373) (lf 106115691405487) (lf 139104127639781) (lf 126458065109076)) (node (lf 10537361557) (lf 15906513101) (lf 1925307) (lf 10537361557)) (node (lf 58827831877675) (lf 15101272279) (lf 3408215) (lf 58827831877675)) (node (lf 101167352037526) (lf 1013431976714698912) (lf 125355600674856) (lf 101167352037526))) (node (node (lf 46730922074131) (lf 106115557105825) (lf 7449927759) (lf 138553095848026)) (node (lf 8191210140627843104918) (lf 16040714439) (lf 8389533761) (lf 8191210140627843104918)) (node (lf 8707709976289488486564) (lf 68725718605901) (lf 3424615) (lf 8707709976289488486564)) (node (lf 12953526455) (lf 130307766132901) (lf 131953475846196) (lf 12953526455))) (node (node (lf 47830836387863) (lf 125908377182403) (lf 132507057856689) (lf 47830836387863)) (node (lf 29140078370853) (lf 102762974726248130400632900) (lf 3326221) (lf 29140078370853)) (node (lf 864788446912544936) (lf 8265136760400524181660) (lf 3219847) (lf 864788446912544936)) (node (lf 35738222026805) (lf 130857387475110) (lf 116560715481146) (lf 35738222026805))) (node (node (lf 101715631349909) (lf 58829979623499) (lf 8389566549) (lf 101715631349909)) (node (lf 56628540153895) (lf 12617969311018801217558) (lf 3473719) (lf 56628540153895)) (node (lf 93091568025196665124454420) (lf 1008928926708973774) (lf 119856968712216) (lf 93091568025196665124454420)) (node (lf 139100905971885) (lf 61030076801099) (lf 128655746220096) (lf 139100905971885)))) (node (node (node (lf 148439304618014) (lf 864796144299327646) (lf 132507057823949) (lf 119861129461846)) (node (lf 12684861589) (lf 8707854109071898132676) (lf 8389369917) (lf 12684861589)) (node (lf 129204361732267) (lf 14564368537) (lf 3539287) (lf 129204361732267)) (node (lf 31339772813353) (lf 7181475939) (lf 138549740404776) (lf 31339772813353))) (node (node (lf 46732801155093) (lf 869299194305052832) (lf 132507192058063) (lf 131956428636256)) (node (lf 123708011454621) (lf 132506252353743) (lf 3195139) (lf 123708011454621)) (node (lf 11879702695) (lf 123709890977997) (lf 3441003) (lf 11879702695)) (node (lf 12953526453) (lf 127558718357668) (lf 1490998) (lf 12953526453))) (node (node (lf 118209782161559) (lf 125358554259650) (lf 8892402629997261095088) (lf 118209782161559)) (node (lf 99517413499043) (lf 121510599237829) (lf 3408153) (lf 99517413499043)) (node (lf 3557187619) (lf 53332690034775) (lf 3359103) (lf 3557187619)) (node (lf 68723570860085) (lf 62129454227497) (lf 125356808634426) (lf 68723570860085))) (node (node (lf 7969714099905612644488) (lf 113813212455107) (lf 7852433461) (lf 7969714099905612644488)) (node (lf 819750800968704162) (lf 122060287959238) (lf 3391803) (lf 819750800968704162)) (node (lf 103915996881045) (lf 1004422578034032798) (lf 128653061865496) (lf 103915996881045)) (node (lf 9298010295745849426076) (lf 1941613) (lf 1753174) (lf 9298010295745849426076))))) (node (node (node (node (lf 1597587) (lf 34638576148527) (lf 68726792478797) (lf 1917034)) (node (lf 1269787) (lf 1053955576194228418) (lf 15571026104) (lf 1269787)) (node (lf 101716705222821) (lf 53332287348821) (lf 3375445) (lf 101716705222821)) (node (lf 1499191) (lf 123710025113761) (lf 102265856147496) (lf 1499191))) (node (node (lf 1812111379) (lf 106115691421873) (lf 139104127590573) (lf 131955757547606)) (node (lf 14966595743) (lf 14027448519) (lf 1024113) (lf 14966595743)) (node (lf 3020251173) (lf 12765570287955625001034) (lf 3391845) (lf 3020251173)) (node (lf 35737953542185) (lf 1876069) (lf 116560312827956) (lf 35737953542185))) (node (node (lf 117110136348821) (lf 13624713411) (lf 1076488969238724782) (lf 138553766936676)) (node (lf 2885984291) (lf 6107603027) (lf 3482023) (lf 2885984291)) (node (lf 16040452263) (lf 123709890928845) (lf 3424627) (lf 16040452263)) (node (lf 12416524441) (lf 13208364209916567142438) (lf 125356540198966) (lf 12416524441))) (node (node (lf 963857191877664914) (lf 56630687948871) (lf 958547) (lf 963857191877664914)) (node (lf 1026915284316102818) (lf 120960776315028) (lf 3424565) (lf 1026915284316102818)) (node (lf 1482805) (lf 6376054863) (lf 98966247473176) (lf 1482805)) (node (lf 103916399665325) (lf 15638257833) (lf 1572928) (lf 103916399665325)))) (node (node (node (lf 1245321) (lf 4228341791) (lf 132507057873125) (lf 119860995244116)) (node (lf 837756402579759250) (lf 14832738507) (lf 2072795) (lf 837756402579759250)) (node (lf 8560118009301034123400) (lf 123709622509781) (lf 3490133) (lf 8560118009301034123400)) (node (lf 11437260579666835849238) (lf 1013431976714764496) (lf 117659019165736) (lf 11437260579666835849238))) (node (node (lf 84672462880915) (lf 106115691323553) (lf 7584211051) (lf 126458467762266)) (node (lf 12819095703) (lf 14966972619) (lf 925761) (lf 12819095703)) (node (lf 12684992677) (lf 53332555817045) (lf 3539301) (lf 12684992677)) (node (lf 106115288719541) (lf 107598678058756990325784612) (lf 125356405981236) (lf 106115288719541))) (node (node (lf 1237015) (lf 55531042021443) (lf 132507192074449) (lf 131957099724906)) (node (lf 1351717) (lf 6107586627) (lf 3178761) (lf 1351717)) (node (lf 132504104607919) (lf 139103322218653) (lf 3252619) (lf 132504104607919)) (node (lf 11584834534455804051482) (lf 130857454854342) (lf 138550679928886) (lf 11584834534455804051482))) (node (node (lf 119307280507029) (lf 117661570228418) (lf 679987) (lf 119307280507029)) (node (lf 1368103) (lf 47834326425623) (lf 3359031) (lf 1368103)) (node (lf 93091568025198314593337380) (lf 123710025195679) (lf 1245208) (lf 93091568025198314593337380)) (node (lf 139101174472885) (lf 16175145129) (lf 123158187999296) (lf 139101174472885)))) (node (node (node (lf 1679517) (lf 106115691372719) (lf 130307900350669) (lf 128657088397396)) (node (lf 12684861595) (lf 14832738501) (lf 1794235) (lf 12684861595)) (node (lf 58827831894059) (lf 123709622509721) (lf 3424599) (lf 58827831894059)) (node (lf 104465886920854) (lf 1013431976446263456) (lf 126455112319016) (lf 104465886920854))) (node (node (lf 46732801122323) (lf 106115288670369) (lf 7449927727) (lf 125359358771296)) (node (lf 123705863954589) (lf 16040845519) (lf 7584096321) (lf 123705863954589)) (node (lf 3154468903) (lf 68725718556749) (lf 3457383) (lf 3154468903)) (node (lf 12416639145) (lf 128108474179749) (lf 138550545711156) (lf 12416639145))) (node (node (lf 47832447000599) (lf 125908377247941) (lf 132506789224625) (lf 47832447000599)) (node (lf 55528357437477) (lf 102762974726248130400632852) (lf 3162383) (lf 55528357437477)) (node (lf 1080961229026328744) (lf 9298167940976811278492) (lf 3391869) (lf 1080961229026328744)) (node (lf 68723839311931) (lf 1908841) (lf 117660227125306) (lf 68723839311931))) (node (node (lf 119307817394325) (lf 58829979639883) (lf 8389566517) (lf 119307817394325)) (node (lf 100617059360931) (lf 12617996333166656798742) (lf 3506487) (lf 100617059360931)) (node (lf 93091568025198314593222676) (lf 1008928926708973726) (lf 123155503644696) (lf 93091568025198314593222676)) (node (lf 139100905971869) (lf 13355938164705535475786) (lf 131954281152576) (lf 139100905971869)))) (node (node (node (lf 1433759) (lf 864796144299262110) (lf 132507057823917) (lf 123159664394326)) (node (lf 14832345237) (lf 1695823) (lf 14020088509751603462204) (lf 14832345237)) (node (lf 102815948431523) (lf 15101272217) (lf 3359067) (lf 102815948431523)) (node (lf 31339772813337) (lf 7181492323) (lf 100067638165556) (lf 31339772813337))) (node (node (lf 117108257235091) (lf 869299194036617376) (lf 132507192058031) (lf 138553498501216)) (node (lf 123708011454617) (lf 132506252353741) (lf 3219847) (lf 123708011454617)) (node (lf 12819243183) (lf 123709890977949) (lf 3457387) (lf 12819243183)) (node (lf 12416622761) (lf 129757741613220) (lf 116560447045686) (lf 12416622761))) (node (node (lf 118208171532435) (lf 1026937276964839618) (lf 1085498367919390896) (lf 118208171532435)) (node (lf 125906229436579) (lf 121510599237781) (lf 3178789) (lf 125906229436579)) (node (lf 3557187603) (lf 6510338139) (lf 3383707) (lf 3557187603)) (node (lf 68723570810925) (lf 132506789404901) (lf 126456320278586) (lf 68723570810925))) (node (node (lf 7969822190145161576596) (lf 120410416455883) (lf 15638143161) (lf 7969822190145161576596)) (node (lf 1035923583082487970) (lf 122060287959190) (lf 3440955) (lf 1035923583082487970)) (node (lf 103366442524836) (lf 1843297) (lf 131951596797976) (lf 103366442524836)) (node (lf 1564735) (lf 62129722712165) (lf 1785946) (lf 1564735))))) (node (node (node (node (lf 1597603) (lf 34638576148511) (lf 68727060930661) (lf 1966192)) (node (lf 50031738724379) (lf 1679437) (lf 15571026104) (lf 50031738724379)) (node (lf 128104984289445) (lf 48934106603545) (lf 3391829) (lf 128104984289445)) (node (lf 11437260579666835947558) (lf 123709890961617) (lf 105564391079976) (lf 11437260579666835947558))) (node (node (lf 10134659219) (lf 106115691421857) (lf 9298226494919463764140) (lf 138552827412566)) (node (lf 10671579287) (lf 14966989007) (lf 1024097) (lf 10671579287)) (node (lf 11879686309) (lf 14967087323) (lf 3424613) (lf 11879686309)) (node (lf 35737953542169) (lf 107598678076773038304280644) (lf 117659824472116) (lf 35737953542169))) (node (node (lf 810733705035423890) (lf 13624729795) (lf 1974385) (lf 128658296356966)) (node (lf 11208532131) (lf 6107619411) (lf 3514795) (lf 11208532131)) (node (lf 16040583343) (lf 139103322218709) (lf 3473779) (lf 16040583343)) (node (lf 7084382990303170461848) (lf 131407277777095) (lf 126456051843126) (lf 7084382990303170461848))) (node (node (lf 963870386017198226) (lf 127007486173379) (lf 958515) (lf 963870386017198226)) (node (lf 1026919682362613922) (lf 118761551593620) (lf 3473717) (lf 1026919682362613922)) (node (lf 33538661834789) (lf 6376054815) (lf 100065759117336) (lf 33538661834789)) (node (lf 103916399665309) (lf 16175145189) (lf 116561118134336) (lf 103916399665309)))) (node (node (node (lf 1376393) (lf 4228309023) (lf 132507057873101) (lf 123159530176596)) (node (lf 1946378261) (lf 14027432133) (lf 2072763) (lf 1946378261)) (node (lf 8560118009301034107016) (lf 14564384981) (lf 3539285) (lf 8560118009301034107016)) (node (lf 104465954168998) (lf 8302034753247350751392) (lf 119858042454056) (lf 104465954168998))) (node (node (lf 1220629) (lf 106115557171377) (lf 7584211047) (lf 128657491050586)) (node (lf 14966579351) (lf 16040714443) (lf 794689) (lf 14966579351)) (node (lf 15906218149) (lf 68725718605909) (lf 3359079) (lf 15906218149)) (node (lf 12416639157) (lf 107598678076773038304034852) (lf 126455917625396) (lf 12416639157))) (node (node (lf 47830433718291) (lf 55531042086981) (lf 132507192074417) (lf 138554169589866)) (node (lf 29139809902627) (lf 1744981) (lf 3178765) (lf 29139809902627)) (node (lf 132504104607917) (lf 139103053717709) (lf 3449251) (lf 132504104607917)) (node (lf 855787295844155546) (lf 130857454854310) (lf 105565599039546) (lf 855787295844155546))) (node (node (lf 101715631349911) (lf 126457663250626) (lf 1666395640378834994) (lf 101715631349911)) (node (lf 56627600613411) (lf 12617996333166656897094) (lf 3408183) (lf 56627600613411)) (node (lf 93091568025198314593337364) (lf 123710025162959) (lf 116558433779736) (lf 93091568025198314593337364)) (node (lf 139101174472877) (lf 1080992019110461608) (lf 125357211287616) (lf 139101174472877)))) (node (node (node (lf 1679533) (lf 106115691372703) (lf 130307900350637) (lf 131955623329876)) (node (lf 10805813397) (lf 15906480325) (lf 138554170359994) (lf 10805813397)) (node (lf 58827831861283) (lf 14564384921) (lf 3473751) (lf 58827831861283)) (node (lf 1515577) (lf 1013430876934635680) (lf 128654135607336) (lf 1515577))) (node (node (lf 29139004497941) (lf 869299194305118384) (lf 132507192090855) (lf 126458870415456)) (node (lf 123708011454623) (lf 8781650092566125297862) (lf 3162371) (lf 123708011454623)) (node (lf 7449468971) (lf 105181121531399715726917660) (lf 3539303) (lf 7449468971)) (node (lf 12416639129) (lf 129757943210180) (lf 102266795671606) (lf 12416639129))) (node (node (lf 100615582834835) (lf 116561924366530) (lf 1085498367919587536) (lf 100615582834835)) (node (lf 55528894308389) (lf 102762974708232082422267924) (lf 3211535) (lf 55528894308389)) (node (lf 3691421747) (lf 9298167940976408625308) (lf 3416479) (lf 3691421747)) (node (lf 33539064504365) (lf 57731273498665) (lf 119859250413626) (lf 33539064504365))) (node (node (lf 119309428007061) (lf 58829979607107) (lf 7852564565) (lf 119309428007061)) (node (lf 127005338427555) (lf 122610110881991) (lf 3522871) (lf 127005338427555)) (node (lf 103916265447573) (lf 1008928926708908190) (lf 125354526933016) (lf 103916265447573)) (node (lf 7084401006900703232156) (lf 13355938164705535475754) (lf 138551351017536) (lf 7084401006900703232156)))) (node (node (node (lf 1695903) (lf 860289795624386718) (lf 139104396091597) (lf 125358687682646)) (node (lf 14832607389) (lf 6375989319) (lf 16980484285) (lf 14832607389)) (node (lf 129204227498147) (lf 1008925627905638552) (lf 3342685) (lf 129204227498147)) (node (lf 35737953558569) (lf 6913024067) (lf 102266661453876) (lf 35737953558569))) (node (node (lf 99516339626131) (lf 869298094524989600) (lf 1080995317913796814) (lf 126459138850916)) (node (lf 864779649745649816) (lf 123159329751244) (lf 3227907) (lf 864779649745649816)) (node (lf 16040468655) (lf 121510733455565) (lf 3482023) (lf 16040468655)) (node (lf 12416622745) (lf 13208364209916567371846) (lf 117659958689846) (lf 12416622745))) (node (node (lf 118209782145171) (lf 125358554316997) (lf 1085498367650955440) (lf 118209782145171)) (node (lf 125906229469349) (lf 119311307415701) (lf 3244331) (lf 125906229469349)) (node (lf 3959873587) (lf 6510338135) (lf 3408255) (lf 3959873587)) (node (lf 68723570810909) (lf 15638257893) (lf 128655343566906) (lf 68723570810909))) (node (node (lf 7969822186296669536392) (lf 129207314784459) (lf 1900760) (lf 7969822186296669536392)) (node (lf 1035927981531652258) (lf 118761685827734) (lf 3350935) (lf 1035927981531652258)) (node (lf 103366442524820) (lf 123710025212065) (lf 138548666662936) (lf 103366442524820)) (node (lf 35738356244535) (lf 68727060930667) (lf 1835104) (lf 35738356244535))))))
set_option maxRecDepth 524288 in
private def p1825498 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xf023c8c245051609623c7c25707791e360d486c48f170b0c17747898352102c3b384bc8f0f082432f40f581ea063a364c0930052011a205c15903b21b22106c20d0416194a06ac40b01a91d160af87448f0b0f9c0ba4783819e133a3c0c25305c51dfe29a84be8efb0e6c2d8477b85520afa3bcc637086218e23bbc63b085a18e23bac21500451dce269852307511dc618b87388edf09ac011476d873618123b5c39b0c451da610085e48ecf075c06986fe8ecb0b0c178476387ba0ee21d5c0d707551d8621b83cc8ebf05c4168c46905a20eb21f9c3f306491a0e01d868309711cbe18b872e8ebb17bc1ef85f080fb0b142fc405b80b601f225cc30b09711d6e01d85628eb30d742fe4757861e11fa375c52509c60eb4375817087470e8c166c2cd0a411d5607880ef0a511d4e1dd83b7025e038a3a8c6c3057d1d3e07986d08e9b17940d985ba8e971b7c3954749800e031c333474787be180a244c1c309111d1610481888e870acc136474187be0f3239fc3e707711346106820b09a11cf624181b3036e15aa39dc31b0e7306dc24140898112133a39bc31b0e5d1cd624586048e6713dc0c3473182b21482397c1c30905140e12782d284f3194c28182788a87074c2a1472d8e5a18a41b0861c8e5b0d741af861a8e57057c0c3472980aa0bd2393c5c90802171207bc0f707a50ab615882ad04911b461ce86d08dbf080410485b88abb1b342abc401074d0ffe1cd83a686eb0ffc32684010c850dce1ba801f06e5101e057806487ff0ffc20386408aa717142a5859c8a9f0b9c04e82e28a93000c2a4454d802a0232176c2ed0315152e06b86728a9301042a3c18102fe04b4072454382b2069406b816c81ab035433844ff87ae1b7a008c4ff002100062a680008a07154c28145418a9e1502290c5570a8513ee2ab84fa89a71574269451d8aba147228cc5210a3111be2a5846e8a8b152423745418a8a11ba269c54108dd12fe2a3846e8023134c0084001897e000236fc4790dbd1c161cc87048e4b0fac34546a787ae1a9a339c4750ce51c1e14587068e470fac242453f817608fa154c4590552118229ec53f0a7913962a784e489ab024411c4411881e104400c401b89aa006a390c361058e0bba38fc38b08c112ee25d80008e3b0f3c309471b885209841e6471980aa15ba38bc3eb09011076163860c8837107420d471582be08240e6421b815a02c433542198436007410c471386960d3400c41f7802a005c0fb4711830205f404d804880b3085c02c81908e1f0a4c15f419f833e057c0ff81868e1b0fb436b45438a8611ba37dc0f30df60efa385c15902ae16da384c47b08f2184236fc0d70e121a9a366c3990736191a2a8c6cd0dbe144226ac55109a91c2633f816c8e0f09141424705877e1a8c1d3470388de1b7c1774701861e0b9237fc15902d91bf60408083004e01a237dc655030d149e0ab865e8a13153c28445018a9e149a27bc50109ed1be60ab80d702e11bde17783bf0a6a145a379c3fd0de51bd602a81a10a22080c37081888de70e6c1d444d989b2006a378c42908b91bbe02180828ddb10ac1ce83be8dd700bc12582e68d4f11e406b867089db1a9c27646e9862e1aaa373c03b02e11b9607983c0898303cc23783c10982150a371c56109e3153c27845338a9e14ca370c5190a4213d236fc5130aae150a36ec47b0d8d144602a82f08997141402a84cb0a220bc236cc6d902dd1b6e16182d28db31a9427046d7837a120236ac0f907a50ebe1d7849c8da706bc0be46d188620f02367c3e309011b360af846e8977154c25d44d189a2006a365c05503151b2601b816e8d2700ec34946c7858612e601d82d4896f12e425b46c5807605ba12ec24505160972286c17102e6065c0e8823e83e307c428646c385260a3c1db46af84d61aba360c29504ad1afe00382690d7b0f3435dc3d1087a03ea35cc5ff062617ea35bc29504b91ad621e845e8d67180c1eb85888d6307b40bf46af88760f32356c12d00311aae0df84828d5306fc24046a78aba148a28ac54f0a291a962ae85108d4714bc2914697848609ba20dc41b0031130e20f8696875f130c28443ab8756118c1d746a18566117a34fc14300451a761f1847e8d3706bc24146998376120a271c55709c514962ab85248d2f108400c469584aa0062349c2c305ad1a460d781908d1f11bc270855d0a81109621280188d1b0f94345c1c1090115562ab85548d130c4c23f46878946156c2704685861e120a275c65709c11306260853089931324275450d83de0062263c4c70a191a0e0b886818a1a148427445078aae141a33fc4c509cd156e2ae855a82eb06cc240416b82d6119c0ba44f9899613e233ec1b3090519ee1ef847e8543099417782a1077d19e625185150a9e158233bc1bb090119d60d781928ce705640ed816c8a5f1574297467187320ea2337c31d090519b60f480188cd70c3c17e466987760ee414b841d0031199e1dd83b9052e095a332c39b07fa0fda331c39b08020fd229cc55d0a71195627985358a7e14d2294c6550001131626285288cc3035c2c8465f80aa062232ec0f3030d196e1de83b707d6038a26bc4e102dd134626b84bd802212f4268465988560f0225bc4b70001133e0008011096e154426746578aba13b232ac01b0976154c26b465389ae006a261c4c30ab1) (q (ReplayFast.packedGroup 6 0x11741f7810909060c3c18c837881d709f43838147003a0a2c003800304b2005400b8857011a0ca407b826d05ee0b941f280eb02f2120a1bac37510b219121d4c471075120e6252883890b3193c1fe8650851709f4145430b8616191423b86188517001c12d8257076a0a2c42bc857016202a4194485780461a7c0a080ca8dab024c046427d892a09f436a848d003e008410f821d07ce1e3e3d7884c8dab007c24a8021043e087413e80070006096400a828b051e02341948491091a0d641b582b50daa1e3c42ac8410c111e3e0fe824b07aa08a41f6845d0906089416f866182fe18241d6c67f094e0eb433086008ef3211425386348cff129c2d544b38c9a178432186510b32172c20081db0cfd09f600384b3076a1de413e878e90a718541ce861290a30e542c84779896612543bc836b091a213e1f3884d90761822425c1ad02f921262ea82c30ba51de600f800700060ca4046801504ad0eb63bc86cd0a02180423883ac8ef3158425184a70ef1211e2808601108b1b341a18527875a149c2d880d70b2d08a6114845c90871904218863e90831294303483f8c4e0d7c31e483d80aa15b2366c6cd0c820e7431f483b894a129c31d4839895217d2259c00704b512c625984b10bd90c2e23884730c210c1618583050ade0c243074305860a0c1c2ba430b8c3a182c1858570840f0a3c12b41fb802a005c0fd4205840a081c3294837851e0a541cb46ed873a1bb236dc21504790bb628984ef05d90c4636d82d3058a186a180c05d060102260218310810f021c0444775865a12e2023c2e70a9e011a340c03b0b9e1a042fb44cd842e1dd2095c45f08ae04ac0a9445b8836116a005c4cd001520d6388804900260392419c12702a920c6152826c905f0b0c381466d827605520f5c1eb0cd920b618782fa814b0e5c052838c8e87150c23c83990d1d13f61e7874307a1078e27e81ca83c3078c0f0801890570d842fe434388e211d42d6433f86860cfc00c431186220b9a414c0990f810ea61cd83a8904f04b407446d585620ad436a43958b8603cc31b429187220e5414882c0904b0bf4411c02700c520860a280fa903f0d141a48018903b000c33a81af004e151a0efc1c103bd206e04b80be903310c42d84817829e08fa40ac45908ae053c15e871303e21282409c4a50b6510461c280bb08221172408c31305f5203e290855f0945155e1cd8556901b167c0af859c8eff176c06b85848aa7154c2c146ed8efe1bb23e8c7d10cbd1fbe0a280228f33018417e442b87b210aa340c2c50d011b660d087ee8abb055c36c452787e21572220c19d0a4d10fe21f802108811bae23c86ea8cff11e433f468182b21a02341c47b0d051b660ce86d88abb11c42ae46e788f61b9a168c47705a112e623d84b88f1b11ec3c640d587ae0352399c4730e65034623c80d08a8711e42a1430d861a1e62053c02b014d1bce00180dd0e210fa61f486f29017031c1e848098006011a403c7110fda000c3c94805800a0232401c3e70ced14de01d819d02dd0bb61768510884b055c21285368cff066c06b83ab0cfe1bfa400c15703151ffe003826c8ffb1cdc34c80468ff7001402347f987320f023fbc0c701c91fd62b085150ec91fce1ef84808fe3014c1b382f08fdf080c32f47ed8302009c38843a988020ea227fc19b09fd1fae0af877e8fd314843f3c4ef0cbd1f961f681b509010bb623682ec8fc716dc3a785de8f27064c3ea819087870274360800500910bd60f281e700310bbe0c0817d07720eec04d829702620062165c52f0d4a1e4c17782f5086611a416482cb07851e4e29786a50f251b7618386dc8887051c10f801f08851f8618782e281230ca424a80a101220232231c50109ca118c1d640d588e203523efc14f046d11ae04d804688c7118c23543a18c420e842ea47dd852e0962179c09704750a7e0bf8183037a03920adc2f3053e0bc2068c0d102b605c20efc3ed090d00de0ef803702d51f6e09d823c8faf0b1c3eb47d9842e01923ebc36105e11f560a180fc8fa71b841794783860e1442399c2c5065e0b52363c46f01e61cca069c0d30f051996051806889970f94242420f858a11ec18386c706c2132a0c4c42d0cc90146107805103111f46275816e8f9f06041118182884b13dc0c543db87b61092260c6550e5510ae215839d09811f3610181868f970c4c34c47c98626120a3e3c1c509051b6623d82c3060e00ec36c851087870f0c0298754899f093c12684ce8f8b0c3417247c3882e105400c47c1808605fa213c0150026109a3dfc26304ca14a20fac1f303ea00623dec1890f7713dc23746f381be0ee2212c47907361094379446b88d605b2052c0a5017d1ee620b841502fa060404d80188f6f06bc0c7468188f6076c197816f0d020b52053c0a700c504e60c4813903151ed6018815d02dd1ece17282e7013e1a5232cc39d0cb11ec617f82b10d2d1ebe18c867c88a311441cb47ad86c2187a3d5c14f047506c60a7845c82330314092811880b702f40d8805a8f53131c2a246c5834e1b123d3c391072a0a4415282c08f4b1c0417383450f47090c12c47a186720b923cfc48d0bf91e761c88397054e0b02379c0d70de51e6e18c8482884b131425f4423884610923ccc34705c91e5e1cd84d28f2b0e742904793877e11a417743a181e61caa077c3a101de) (ReplayFast.packedGroup 6 0x1ce2e885890c0616ec0cf85e4805700ac0758005048a123403980a1109a1254194809107260a3c160801f011a050404a847d07210286122849506520f9c05f84b105ee028442b40bf848a001c19480050122094429383d307da0f9c39b80bf0d920b9423e8095047208f409480188a4f0c641c8407380e621520fdc1fb07fe16c20fdc3ff0756165a039c48d00e6215a05fc1eb03761f7c072817c80e71234075836d092200ac1f1836907da0f9c003800507aa1254039825f002e039405f847d063a0e0c38881fb0aba1dfa05fc24b0efe1a6433e85f70a4e1822039c00506320b94039839708aa1e3c3bf4073800a0b9424180970ffa01cc05f478f81361ff23bfc6cb0c111de62fd876b860e15b2293c30b0d9a180429385230a5e134c30285f905861634310874f0b7d1b2e25485e48d4716f4365856e8abb0dac11d814d00450ad62d280d70b150a9e15382b508b903ae24a80ea8a1b143435187788a1b129c31c88510da218da276c5c90c4615742bd44b38802181221fc15308b9047608e80ca875b1294324433f8a1a166a03bc18300ee05f216fc5350e9d03ae24680eb10ad096e16f85d1094e0eb410485c281d7096c1c2824b07aa10fc18c833f07c60f943c88259051e12440758375071e08a43b587af0e6e120c2fb81970966129432285cd0a9a189c327857f07fe13b432f44b3896616ca3b5c3e302810e3e18c869902810cfe12d83190f420e1421f824b07aa1dac1f6833f002a0a3c1c6839706b21244241819700e602940dd87af046a08a422e84290c12211c2b084a3071e148c296852f09920afc10485528ed7096c18c838507de05040e084828ed3128c375855e84b70e1412d42df8a9a0b7a1c2c48d07091c1e19c884c81d70da407542a386520e3415187068e730f9c4204727858617ea25ac31d0d310a2e14584b48dc7060c0be81bf0091067e079819e8d6f18e425785f28d3f1da42e844d5856209ba050c36d065202841c94095812a1352179c5d50b7e17a40ff821e8137026c17946938c4e18642da86930afd199625285ca8407173c10185b68cc3009c00445f78e1620322abc2090b7915362f182090b990e3e1c782090a99152604185490cca01fa2a6c54d0bb50e3e1c785c48a9b155c2ef438f8b921c9c1ff40eb86520e3c05080ea8a1b035c2da443f86721ada1bcc00301c900ae24a802a86af0d5c217842d0c8d0d5e32484310c990cfe1f3825883ab1dac30f41338c4e16d42e684410afd00ae248802a813f0b6c360402b80560c9c04f40e781ce18ec25685ec81cf12ac25785f481530cf400c409f81ce0ed4015829502660014122824304a612340ea83df07d610fc04f83430152213c0a08379042a085c33e8023070e0ada054c0a905f5027e04f8357067e08640d78443900e10ae18e8738874317e42398608867f1f3c0f58049037205f204fc09d013e060a099c0e7005604cc19c8341109d088e2ea80550ad107561f380e682671b0401540e78922039a091c1db03aa1682073c13300560a541d082db06820cfc19c8259000e213409183ed07a6053c24186990446039a1e9c1b10c7a12bc2fb41b18952129c2f6413380560a543d183a105b60d0419f83390042051c0a1813d02660f4c21581b1109910ae10c845d10b60fba1d0c02b052a097a015c49100550bd617a818280571234015838587ce21521bcc607094a178c32785cd0c32189c325859b0b6a056421543438686186423d85b4868711d423985a4857f17743f18584843f16fc1d0858c843b18ec31b86390b8609742c8403f83d6060a016c03f005907363f6819281ef05640e981cc81530c4c426402b892a123405480f7043a00ac3c7821f088600840a1854d109a0da432c831907a6120c0e083ee84530d0c3ea40eb84520ca2015c21d015203dc0fe824b07aa00ac075821f0042051c0a1813d0a9a117442c835906d20e1415f83ed05ca00bc39b86990906065c16f8847068615842518843108a14b426483790e1614340b781db0efd0de640c85ae85bf193c2e685b50c4e192c2bf843108821b8c25142bf8cb20f4a114c69f05c903ae015821d0f5e02a2015c0f70056087c0108147027a0afa015c21d015203dc07581fd04960f5401583590cfa0b7c1878379056a0a9c11483ed07c6117411286608fab191423c85b4805703dc1f683e30f221f5433e832905be00aa10ec21d0281216e0da8482843b03dc10e854d06b204f40a38021043207f412583d5057e21641f683e30d36182442d885d895217ba42dc8450a46156c25484a30be610c42f848598702117207bc01f01ed15360548021003a1c1c194869f05ca153418c884c8cb3090c136402b8e020c6c23e8193005601922a6c0a9003a1a7c172813d028e008418c82bf88ba04ce14782be81cf039c099425d81e61962054c495091a097405484b084bb153412e83290162008c1b588578c121b5625385fe8d3f00a436a44b58ca217dc25a863c88570b0c215454d891a153442a422b84560e5a2a6c147027a0bdc22e44b184b6097c002854c85ef0a3c12f427d802a005c0fc40eb892a03aa0a0c8390ca212b42fb40eb84fa03dc01181410d3e03ac1da80ca851712c4303410985ee09b207bc0b101520ca4248870681d71244075827d0e0e04f40a3801d0516001c0018259002a0a3c046832910ae))) (q (ReplayFast.packedGroup 6 0x15c011804b029a085404d40e9838203a40ef43678bd212a431343658c9e076c276433b891a215a190c1d302b20a742a18562862b0fb41c542f788b21c3c22f42c98592098c38142ef88f614da170c47b05ed0976001850c834b0f6412e4129834a04a2075c33b01d50ac623c8462853b11ec36240f187ae03c2127c471049d0a26162877480b70c5402d41a1844206820d6c1ad0d6104261588108843f0b841e141d988f61cc20ebc60b0bce15bc09185bc839b01b43c9419f8ef611820adc5e9095e187209cc5ab095e1682005c48d001501ae38c860a8017073423f800b05d601ac30440938caa1d3a035c4a70d71014630383d90b11006e2e1819f0b21004606e82ee801707343bf86770efe07340ba83430efe024c0e683210bee0a741be82a10016178c30c86270b6a17342bf8307033a01542a6874506ce13bc0eb81d90a0e1b7434982890021002e0e682a10bee1244005860b0baa16fc2d385710412076c01d819d02de138432b8725043d002e0e682a10bee0d942ee85d31092167c2db85df0ad21e54183803b033a015426d84ef0a2601ac02881391002056c00d80f300150d960e682a10bee0d9422085af0b8e15e40ed820906cd11060e682a106ca17dc2d182c3039a0a840ed84410ace17241ce846f09921e3439285828883076c0e682a1041215b41b3c03b033a1f421b2c5f70c2616942de84ff0c2a10442b781db0882067427784f109c613ec3ca85610f6a19cc0e582c90946031408a836506ce14a214ec29d0c11155e24081c3063d0a76248829d0aae129c2ec45578aae129c30e4557839a1dfc2fb81e90586155c1a184a70cfe170c31c857504121e5427784408aaf070c2404541863a1502275c0df037a0bba244c31d037e121a1d3c31d08fd06860cc81a10ac90e2e0e284808127024c30442a1863a12220ffc1af0901048e0af81a103fd024e275830b039a024c0cb85f9024606cc0dd81c103861a2430085f70c061744102c5fb07321acc161876b09a614842b6852309c2144c298838b049e154c15082050b121e242d1412389d6073434485d10c06217404983a7035e06dc18585f9032e048c2d143a78ba2180c300830b012617ec1cc85f905860e9c0df81c50bee0ffa1d3c56d032e1b7c207838b85860e6429084ef0cbe16ea0a8c1db02b217e42b686b907320b0c269814389c21e342c4410d890e0c74006837d0286180c30083990bf21ae42b685bb0b120b0c0af820900aa068c3de40e982a2043408780c7104e03a411f812f0e3d050e0a8810d021e031c07f81450286117c1c5823c8247048c1cc8159074d06660cc819d0ad50e9e2b6803b02de0e9c2704337866e18f2293c15f0a4213bc36c4485862e1212275c3d30a4e024c0cb81c1036614ec31e86350bb216ac2c885c310a2152c10484eb0e55024e0e68480805300a404980488a930c5c2a0c1c5090914ee25386088a4f073433b451f8d6618020e6c48d0399143602f87928a03176425ac4af0b9d12c62f784af0c6910be2ff84af0bc9100630784af0bcd0efe0cd81a90acd0ea62178650808301040044339803a085c07e87b685470ce418c82e2839b18240e68840853b129c31b41cd89220732126c043037e0c6c2a441cd8c12073436a41e9894e183a0e6c77f0c0607341be824d039a0f9c0f4830b07da0f542fd83130f96204424185f704c2065c151829d0c9e18642cd85cd05ee16d214ec5f705460a742c486050b760bdc2d142a38d9a17142ed85931086082437d429d8ba618542de86110b16169420083be849b1ae433e4241800a018a0e6c1e9039a180a0f4c33906321cdc172869905c61b2415141cd85d60fb41f383d5061607a421c84b10c1219f418e8303053a07f41f386cd07da0f5421985890c0a17e42e886010ada1004161824d039a14ec2b0816302c2198c1fb84a3022a0d9c26c87bf0002090438241e98c060c2c21c860903661b342c486050bf2174430082c3039a05640c8818f0b4612d43f687f703d21f7a0e6c4010366134c3ca85230a620ea435386d1019a168c07684b5039913fe2ab85d2896317ec266860308731b3418585890c0a17e42e885bb05861fac3a744358862188a219c4310c0910462188614881f057c2dd43ff88de13dc03941ff83fe197a05fc613017e1a8a1dfc15f03b613fa1d3c5f90bf6168c1618340866f129431d40118022147c19b4099812e02640bf43918c2e129430c43858c4a129431342f782ae0e6406b819b0e9e0bdc298434182b2134a126c2c30732140428a85330a820ffc15087f10da2058c1268754867b053421c8410864f057c363423b884207bc250421383c2084c11d42f78a4a138c3af852085b717540ac85a6853717640ac85aa80570af4015427f886609941df402b881e00ac13f40f181e210d43fc427f881e09fc19d829a849f093c20483a684bf035c1d4425b8c921b443264251899a0642122c3b30f71072e0ed8159039504a6079874f02ae19543e640a9867602a2050c0e105e9023621886f6805700ac14a808d07c602841a08706811b02340158295070a097a075c33d07121eac00c40bf8b1603cc2de408d80560d0442a802b06720d0416d808d052a092c1ea83e707da1e8c4168491092a0f4c33e87370d32143441f825a81430f7c12f4095891a2132048c5a308f617e2046c3270055) (q (ReplayFast.packedGroup 6 0x3ea174c1b903da08e20bbc177012d02361b0808c855f113421c41438c3e17bc0a185da852f0a5c171425984b20b9a14fc1bb0bc9060e2e885fb0ada17e40c185ba850b0abc300427d87c20f42111c32d058a1a0a10cc51905e1080e0ac874283f3035c37541e785ce0a5438041e580720b520ebc74110420f420c6c1e503ae063418384ad0c2d0796256862483af057c37a818d895a15f20c1c307010104ae1a3830d08d61282064c01306a902d62a38027085902ce25785ea812f128421084c3083e0114174829f000e096202ec05d0d3a0f8c17586770bca12bc35c4085891e0f4a033c5ed0b8602042ec405d87c61aa400883e3063e11fa008c3e30cee122434481ff0dae11fc24083030632065c00880070d7a098402e848f091a04c401481d70bfa019c2fd406b87361ea2033c6bd04c20d8403585150ac2128c21483cf01da019a035c3610f15019e28d84f700d616ea02ec3e303cd00461f186d70d1219dc02e801110160f8c0ff86d70cee1a2435e805d84da20c4010812a80230f8c36b81ff00221af2014c2f70586182a008c3e30ec212040cb847f06321b5c0ff8689091219dc0018067079a0f44214843b0fde03b40648011016a01741b68495043200a40c181d104fa0a140598085012e04c636f8202812f025c2dc84a90b99025e03584ef09f61c5404b40b386da0ca41c480b2812f173c25485e280d71cac111818c805300a40248097016501761f1847f063219dc24486d70902000c05a868903fe065c1818497026200bc014804900ba07f42fe81e50946158428484f100d607ce399860880d716f4035818c83cb0d841b3413183060bd40f28130816b02d40c181f303ea04c615e8382816b05dc016c049013a1282008c42907c612040cb847f06320c0c0ff8689091200b433b844b0022123c261834d016a0e4c1ac85d10dbe128c2b084f10e9616ea008c3fb00060c2c21386e303a204c40fc849506ce1824254856b0b7217ac2f3832f06c2004424e402d87c600b400380dd08fe0c0418c866686030f8c01680dd0ec6106433b83d2825710ec09542f785861072045c31907a500b601683e30dae07fc0458243076e10640f3c6770efd00b61f180ff005a07fc045883104da02c407d822c816304ec35a408b8d760f72016c3e300121abc045802d00461fbc09d868905ed01760f381ce805b0f8c35780ff021619dc00e805d02a602c41e5802d0ea2116a045c3e300120f3c1e8843d0ede01741e5802d08360c02016c08b00590f2e1b8831305f90c061f186af01fe042c33b8751070502c602e83cb01f60c0405886908a1b110434b801f10450d3e17f82fb015e0d3a26dc4db104513ae18784ea88830c3c28641b5861e1d5c241844107d60f940de81b509d71354275850d8f6219aa275c30f069e136e00f80af0d2e20b21a7c82300c60b94002834f04b113561738047004e001425cc66b09aa0bfa01ec31b0079121618c847e833f04fc0cf84a10902049c082822f02a50aae308862b065a18d2142c2ab05090b0e16282c30c35020e02281bf063620a4041413f821e008409f875108ad043e154810e88f716e42f7856b02be11be2f485f30cbe0e6c3dd41d78c16174c2de806b0fa6075a1eec3dd0799006e00d863688c7158c040858288bf19442d981db0bc10b261cf82c885db0c6c0e2403d807a0b9a008c5590aaa14541768728801b0034008444186361f1a219c6670ea6038c00b8256885b20d42a343818ada00ec2d1413b827e04ec1e7436b870211fa1b4c5ff068712ac303433b8c0a10b430342af87fa1812155c2af05560f32116c3cf05660f420f0c1e10471053e219860280570fb42a0400b867600ac1b484950015037e2dc84ad0b95015e161878280570cec1a1849500ae037c2d1880300561742054c2bb06d6117c0a7822d01520e4a074c3ed01d2150400642e18be2161c2d085f305c216e221cc38708fd0f661f6847e8427001c3a9414b8296084a1e1c17f00320eb604b823e8717181c25685e485df055c17741c5838a1c8a1c2c19d0dcd006e2ec801b0bd90e0e2308457027e054a1b2c1bf09090a762ec860f0bda15d42d581d3053900461f581bd00210d0e2468854867b06d438b405180a2180a102c7a9097107ae1f6868a821f1d44230410b8026038433440ff87d613aa015c00b06da0dac07f848d06b200ac085810d875a192a085c48d070a042c104815f07220c2c16188410c8a0ea41cc880e821719942e6402b8c06002c1b6836b005603fe0dd867d099a063c1c187db004500ae2fd848d061606ec005836b06da008c086814d07aa0fb421c833d005607ac11f40df891a1dfa008c0df0022043c085813b01fd05462c381a50b71050e2bb80810b89048e23b860081031444370812280af002c19d80810ba20dac1b683590286180c2468399073a17e442a816500ae18043c2849106c9050e24681430be212a43254143873a124430240818c061744246800b067618241b6836b06b2020442040bd894a1892040c1650efe17e41a1805701020fb40ed81590bf60b0c04dc4d3028615b2040c1db02b2020404d85710c3e1e1424885bf086a082434382ee81370b0c3b585450a3218043b2856d0f0a01542dd4081801a05641be8165074a03a40a88487032e06cc1024057854202f40e1831d07da003c37e80830102) (ReplayFast.packedGroup 6 0x15b4181855101030b1c2fe406b88fe006c18c842e80bb056c16380b2803711fc18184810916123c246809f0012017418e81bf03860c5c0db83150e5a12c401484010a02051c09885f70272056c0ec806b09de147c17084af003501ae0a3880f0e3620ba02ec47f0902122c247848d013e0204189806b035e1c340dd840100ba17f409185d1058a057c080406b88fe020418984810916123c246809f00d6043c03ec07d0bf9043e0048197021e06cc2fb85bb0bfa04fc27f860f0c2218542e9835d0736203c11b8429082203b438e413f8bfa15b400485d1041204fc31a85ad0c820aac1b68289040a14142ad851d07e6128a09fc5890b46035c11185fe821f05342ff406b8d161f942b6806b08020b14059c0b30c5101ae25881390bee002408785ed0be6179c2f5806b0511043e2fb81470012134c27084af053902060a9848d005211fc00483030902065c245848f013e04fc34587e50bee04c4040810f02aa060c30585d503aa00ec0e984d309ad060e014800903060d8437a830a830718bc2e0816d0bad0556247848d0ae215cc1b0832c827f15b404f848d005212042458605001211fc181848f0ba204fc110815482db1e1c02a84ef09ea148428c839b0fae18aa0aac6010bf617f43a6839b04f504fe04f848f091a00a40a985d10916181400486010b4617e42f2839b027d054e246802908fe0c7c0048481032e122c247809f035e004438685bb037604c4366810f0ada17440af85270a4213bc17941518b92177c2cb803f0af505360e38185095e1d320a3c39b0d6d04fe19081590d1d049e272847901ae1bfc2e841238b7212bc2e1410f88f6173a085c77d0b5904163668009029e203a080c6cd00120ffa07bc2090ba1038e3d6862a813f0f9c23f810101ee0f9c20c83b9024e0edc0858481020a038c0918007045e027c250410181ee0f9c20c83b9024e0edc18c87130942042c2408105045e038c1c18007040d03de20c83e70916118422c84290202007421e8147028a12341db83b90d86092c066848f0216120423f81970606043c3448319063a0e1c0048029040e128400281d103e201940ca81310bee02040b684e109d2156c27c84d3098e214c16982d7094600ec2b585730ad20c8c07b40818aca16842d4859f0b4e16741b08080820310641f382a908b21184245810b08fe11140878319070e0402091c10f027e0ee2081c8370f45039e38981ef102d03762508225054d02460a686da80ef07b425040098bf211dc0048600807f01540d185110dc21d12004c091074200fc03b86e9001101de01f867706ca00fc004868902a500261f58009035e122c0dd8197091e048c2dd8131095a048c2fc847708ce17cc3ae858703720542004c03f0f9200241f583df07aa123c2458123088e12ac2ba85c30bb216441ca821d034608242604009807e0fac09184470d360024073402d82f600b201fc077007e048c22380e7035e07b40ba81ad0cfa1c940be83df01ba073418f40778246111c08181bf030607b433b83eb090605fc03b807501c205541744183807e054e091844701cd040e081803f060a123c091844708ca1234245872d02a61ddc2ba85c30bb2082433c851082a712ac0914103807e048c255861c81ff16142c3858f06b6118a01fc5fb01fe122c2478123088e11940a983df0f3e0d8401f818d09060c0c18e86f303061e4c026869f0205060e0c68483063a054c01f879f06c2123c091844708ca060a0c6c153007e1e7c1b0848f0246111c23281af037e060e2dd85d1031a179201fc1bb03da05f41d9803f0941054e2468123091207fc33b848102a60d8425685ea82a7123c2328183053d048e30381530245067e0f684c308a60eb40bf4123824617e20a9c3a102160242080c15307ce120420c83b70772123c25081f7033e095c1338243020209f20a9c3e7090210641db8175055e1a2c140810f0d7e08bc36084a0827f04fc09381528373195432e403f83da0d2c38980e1007e0ef40be81b9043d042e17b841910060f9c08581f5021e04fc0a941f58e260e0c25082bd03e90abe1f18419077205d433b81eb102a1a2421e82f50425099e1f1841907720edc1a6868900221b3c0e3821301f210cc0718243025a049c1ee84a1055e11820ebc75303ae10cc1338658870b114c11f43398486075a17cc40d0e7d0bae11c8155847e04f40aa422d84da20c43504213845a0f4427e865904250a061ef85570cf508de0af87bb0e55041e253862880ff0c6c0df804300fd009e1f283eb004e122c18c800b063a0c0c366860105d600a42fc85fd0b7611dc1404027830a0df4013410385e20d5c33c402787da0bac2ff85bb063a0e2c0de81ed035a05f40838103046e009c33a42818ada123c2e8827b86c21542124c2890b4508460ab838481831dac3b24009862e11f418786f307be002c12e880706721e4c00480e1076a0be412480c104221edc336823c8183026406042118422133410a828104f620cc24b81f507850b361cf82cc825f0ee41db80e10d290116022834905c9039609780e486db18d41ae862a86cf194431886170e660cbc1d74027804e1f621a6c31d0d390cb6014818286171c24014870b0b8a16f42dc85670b6e12a40d3803b03a617340b7848b09c21e5c276404784de1a5c0028046860317a4163846e85ef10641f442f5818e)))) (q (q (ReplayFast.packedGroup 6 0x103420a87c300da01d403cc41310ad01d61a4831901761e72039c5eb058a179a038c5bb107a0bc2036c413081a0502035c413081a01ac122848080d706ec0a04069847e08e409e8832807b010c0df800f010600f4374824d04aa1f043568180807b01fc0df831b0dde028c01e808900d1019e0ab839903360f5c0fc405d82ae035c3b9405983ae1d24109401b8036159c2ce81a70b71012600f80b706e20a42023c4a50c2d00b62f3856b0b421a042f5401b834206642d0400d87d61524006401380360f8c301848d00b2012433e806b061e0c64396801b07c6123c245809f0d9a1cdc0098303008e0fb41ea86010b121cd42fd856d0b4617440a7847906821bdc0d48159101e148c27082650ece102c353840309a1004e02c8049036619f4246801b07da027c0d6807103da067c25086d301ce004c3fb8675103a01b40164049891e0164024804700360f8c1f6809f0bf2179402e869b0632020202cc04700360fb400783e3013e0164039806b091e019c126805c80e7016402487370bf1019e033805980360f8c30185bb00b201ac038801b07c6122c24783ed07aa01cc2c480930c0901c604f809680d701242fc4059891e006c1f18603009217e42dd801b07da162400d83e3013e13ac03583990bee011c07985fb0b4615b402a847903361eec0c5404980b2012402380b280b3006c1f18049011a0b3c004804707da0f5404f848f0376122c0f6819f0d9a12840bf832b0d3200bc18182d50a0a14bc269840f057d012604682cf091a006c1f6809f0cfa06cc06e801300b201c40f681ad02fa026403a8379009101c6245801b07c601e40a7807080f3037400d83e3013e122c247808d0366011c24683d50ee203da038c05901ba006c1f1809f09161b34247808d0cfa06cc167804707aa0c7c038819301da048a02cc0dd00360f8c04f848b0d9a123c046867d0366011c24683d5012204ac03c81f103da041439780590e5a0ae407f80ed029e048e30185d10b460f040ec853081ff063c0c982250de203fa082c48d011a037400d809f00f207b4247848b03660f8c02383d501ef03dc076818f03fa04a207bc6030d9a053c1e085310a0e048a03cc01b011a06cc095809101ba19f4167848d07c60fb42508239047e085c22a844f004601e404e8353051a03dc18f825d009103de06e808d036619f4246801b07c60fb4397806d06e61e4c15b800704e101e604681b3047207f400d80dd0916123c33e8303059e011c24683ed001e0f8c04f81ad02521cbc03c872d009a04140a780f682531b341678009029e04a2095c49f0709037604681b300360374261849f08a614fa06ec08d0cfa06cc07383130856123400d83e307da12840f882bd027202441c9812b042e03741bd412b8322063c0958406827308cc11380b708ba06440c78065028a04ae00180fc81cf0e240734129825204ac2a284c70247048c2ff412b8eb20a6a094c2cf0012203c251829b0ac21424091c56d049217f207fc303059e00240268071047a07f440780f789461fd416d405980b2008a059c5bb0166168a046c5e50102006c1f685890bca03dc2b681ab091a17f41f18603013e18041cc82cf0012011c1ea837d091e174434f805d091618140a7808d0d721a6c19385ba811b0e64167800906c21dac046880f09460994131816302c2158400085150a661fc407884d881ef006c1f1804707da027c217848f00fa0172040c4af0bfd01f618e86aa808f1234023807c80c318b4162861280bf163c162858a8027005c0098353047500b60d6819f005a1c42023c48d008e020433e830f01ed011e040873b00360f8c07f830f0d361354220805f00c2011c1a3830d0256206c2284047810203fc187809f00360fb41f1873b0d3613542478483008e0bec1ac848b032e0f5409c85010bca11b423484af0402164431a86370c72035c2188768808f011c3d1802105660a9400b841f087d02062468129010203dc033c6e900cd020600d83e3013e0f541f6848f0252123404085fb09d6122c1878483032e04fc13081430246180c098846d08d216240a786fa8287027c1a38177061904fe17d82ff069e02bc41182e68253123404f8129010204fc2d3809783761a640f6817f05ba025a09fc73700360f8c04f830f0d3213aa094c73700360f8c04f816509d603fe24680f7810217ea059c01b07c6123c07b80b307da055c2c4819b0cba180a059c06b08f2006c27783e302ae027c24586cd0a4101ae04f860080cf006c1ea83ed07c6168c2c485e50b76180c094873480bb18042d185d10b12179410186028037027c246848f0916120423f81970606006c18783190636019c34587e50e1a048c09885f70e5a02cc02e856b0b4217ac23c830080bb1cb40ad85f701661adc09c84af08f215d42ec805d02d9019e246847f00360c3c18c872d06360c0c240848f00d606bc0dd85fd02b60b1c07f80670ae903fe16380ff0b7612d4163803f0ad902ce30f8143058e18aa035c48d08fe006c18783190e5a0c6c1818481091e027c03581b3021e02cc2c985db0c3e17142bb81010c55043e2c085a90b4e16742cf856502030b1c01f40b3813e123c245847f0606006c187831b091a0c64396848100d606cc08084790165040623481d507360542059c47f00360c3c18d848d0632120403581b3091e16ec2e885fb0e5a) (q (ReplayFast.packedGroup 6 0x174409884ad0be617d42dc85f10b0e057c046406780ce01ba029c39900a61b9205cc0c701f902460d780110122110a052c7e1014a1c0205bc1a30cb902ce104808c814b136c220409d89261742048c3190d35019e14a87a300cd023e32d8041863606fc020408d83720692044c0170191021e12a81f081070224303407b8b3212942cd405187ce106c097403180621dfa021c6750f6e10ac028403180260e2a015c5fb0bfa0cbc2dd820f0ad9009623883350a05008e0f6884a8037115c22c83cf079a0aec09d87ff01f5000642080430daa12a4000801b004a17ba00dc6d5008601e425480010be20c6427181db08ea05641cc85210036161c2a581a903361cf42dc401b863205941f6802b0fca1d5c00d85e902de0b1c01787a10bd5000636a804300f20c6427d84e303b611d40ac81650f5e077c39b80730ce605bc066802f0f4200c42a580250c56008c2a98715041200040e5402586320192011c2cd074618fc17c86468003138c23a87af0632077c39b807302de009404780cf005e03342aa80d300020a1c19984df093a0fec2028119026a04dc0c384f10ac2128c39f83190f421ebc39b80e30046019a018c4e303b611d40ac807302de19cc27d85550b06158c2ca858f0e2a082401882cd039604940628087096e0ccc26e849d08120362039c165013e160c0ce856280871b54365804300160594039807b0c221a341ef81750d12016203dc0730d96010c00584e302ca0e94252861707c60a84074856f00f606a42c540738d96010c00584a509c6016c0ed847502b2065c0e081c3036619cc0b7807b019a00ec041857680871b2c36a804309c601240398197038206cc33980cd00f61804041c3df0776199c003833880f7076c23a815902de19cc0b2854b0eb60ad2039c043094a016e36786068093070c33740438952138c0ed81590086016c306862b0bd6041c039857300921e342e0833d0b1d01ce15083e7094a18c202dc0430bf2129430382c5065e18042aa81db08ea12741fd84e30a0e0f9c1db83b90496033416986ff0606065c24340438c0612a40ed847502b212941cc8521005201cc021860d0c62016c02f81df0626041a02dc4e30a4a035c1eb82d102e5010e01484e303b611d40ac8165058a185c0f4831303be0ad42c586ff02e6066c0d4802f0b7a016c2b7403f8b3215f42e5803f0c490106021804080df0c3c34e808d09a9019e187882d05fe02bc037405380ce14c2027c053009e14a203ac677107101b61ac881080d3181c2fe86050b1218042fd82850b76168c163839b00a9018e1cd860080bb0c6434c404983b60bba022c1ed00d205f2020c18101c21ecc0bf4015801e0c4c00a881105fe0dc4020807b1046020a020c01510220dc404c80cb001e0c4c3f087c510360e5c41b8062802b0c4c0078023002a0264048881b0196040c3f0402386261e9200ac3130906065c3ab83d50082003c01780450496090c10f87a30a1a1f7400a8017106e0a3c1f2826b078e0f2405980a506b20dc411582350462008c0a484a1022208a4024849306ea162402e8645094a190a02ec1fb0a4614b429c84c900ba12942e586f90b65017632881890c9d01262fb85d10452162402484a50c8a16d42a6833f02e2139c27084c50ab60eac22484a2809317dc32185cb0b66117c10480d70562078a022c3130906065c3ab8041001e135415182e30a9e0f9413583c704d20cac1a2881f068e20240e382830cc20124335802300ba125c08d83f907f616243048229094a190c2d9845f00e9010600783130eae120c022869b037a0d1440f834707de01ec3d1826907920b9c0208179023a01b203dc31310220bfc1b8806f9046090412c400f8e5e0e2a002c31308fe0f7c18981c5001e1cbc03782fd05fe0dbc34b826f000e02dc00280b906fe01ec1de865b025a12840a0407b88460502002c07b072e027400280cb868e050205bc2c10526005c32d406f8626120c03780cb06b202da065c04d08561cbc1ef80cb091e0502065c3130906065c2e881310282122c1ab84a30ac213c43a280de816f1e9c17d40b38032207c1c6828f05c502b62c4809f877e15940d1859c81330c4c33e40978f5e1b52049c52504bd02461b88798811b0c3c34c408980261822041c3450e010206259860080ff06cc243407986321a7203ac49d024e1562035c1af01f201aa036c2a3103e125c06d811f019501ae0c7867500a302b4028404586321a643f08045014a0a3c031406587ce11fa01ac15d006a05c2031c2c1054a0dbc17d405d868a207c1bf814a80ab11e402e404b82be1e1a002c0050095000e001806280a3000c0324047881a104c3e1849100d60144036807500f20fac20a833d0a8205040e080bb00fe0154040804680ab01540fe81e10a99020605e832f094a16cc2be820f0b9501fe31884a50c6501e6392828a80eb104c040805107d61a22028c40d082610543e18051109a01d40a0405180a201ac24884170f86104c20683fb001221340a0867d085602ec0d9830305d6074430484a50b6615f430b803b06cd015601486330b9a1864099857f0c4e13d402a830706c20862028c07f08261244035840d00a201e408688410b6a17342cd83a902ae066c079865d09e613c429a8561078a128c130882b06b220443134081881a213203fc413081a124c420854c80db) (ReplayFast.packedGroup 6 0x12e4012c025091e182441d80130c12009436a4027891e2132012c02100f2123c013802500520502012c4950926008403c8027006a003c012802d07aa01a2016c4850041009e016802100ba123c013402d891e182404281bb005900d63468021091e0f94045847e80230044004403385320a5a017c4a7066d00ae18781e6801f003c0158097004100b6367883a805706c401087af0d95009e03c8140804b01e400a402380f2181a010c48f0022182200dc067014900462fc800b8952179400886d5094a002c021803a8017008c393802b0daa009c18e802300360044252837d08e6002c2fe80210b4606ec33b83d5004a15b430385890d7216ec367836100ae180c16f8516804b004400d84a50c9a1b3c01240218056168c36a81b3004e0c740118011059e210401f8021042a03d405a825080170b3c005802d0366016a016c2cf092a174400585fb005e042c2c085650b3a17dc04f82090fd100ae36a8027063a008c00d8011094a0b3c23986070e4e17ec015832f093617f4005849507c61b3c2e88175032e000401a84ef0aee012c2e2402b80461b54013831d00221c9c25286070606006c040849908e600cc2ac849d03b6174424a85fd0056055c0b381690b7607cc0d981750a161b3c1ea84c50c0619c4300402b8daa11cc00d80110102008c013831d0e4e00cc2ac849d03b6174424a85fd094a181c01581b30d9e1b340168602806b05643b6809a806714242fd80350dba15da013c01b0022020434c80330bfa009c366851f0b4619f401c4027894a009a019c4a50c0e0b3c34e800a80471b5425282cf0626008c00580278d3a181a011c6d50f96168c2fe82c50daa0c4c00d8011010212942398033006e181c1f182a100fe008c30085bb02ae134c2708589004e15b2011c0110036008a01cc601058a16ec02a8588806f070426540338f9600ec36685fd0c0600b40ab80990b7500b616284d30a461804353858880231b5425280110626019430340118952179436a82cf0022002c2fe884100ca200c3c28303063a17ec161836100e2144c28383810e65004636a83df002200a200dc4a5003600b436588030c0d00b600d84a5005a0f9c303402d803600b402384910bfa0cbc36a8473090211fc1db83b9032e0c0c189824b019a0c4428784c90926174433985a2805b0b3c00d84910daa12a424c83df0fe619ec0cb8303063a004401484930059004636a801100e9006e1f886d5094a00dc00d8025005f004430340258c020b3c00585fd065e1b5436587cb058619dc1ea8699060606ec03e837d0ada180c2c486b9005e148c2958045098e0092017c399065e11cc24c80d5049e011428281f305a600bc0198039099e030c2a3404586c20e6429786a50a3a0b2c078827f0fe20c94131827880371b54254801b0092179200dc5a3006e11cc25286070036180c30082cf001617f416283990ada16240d480d7008a1a3c373404582b2027200dc6cf094a181c36581b3038600dc36a8499086e0f8c1e68261003617f424986890ba217ec3bc83610e42144c000810e803710dc0d98495003500de02186d5095200dc4204043894a1c34303403f80fa1c340088091017219d402180b4807703a4303403781d2179201ac4730a1213942c480d70ada00ec0d482d901a205ac01a803703ba133a00dc3e30d3a0c4c24886cf079a0f3c00d8427007e001c12380fb003a02c4402836b070e0ca201fc313021209b4418822d015208bc11a80eb072500a61ef868902ea0112013c0d70421008e0318604801300242568082801f123c30440098c12123c30485e5004600a43008313090607040cb85d10046009c04c85f70d120f5424685fd0916004c1ef800f007e00242dd833b0412181c3018605073a1bb4407826100d900fe16286150b7a13fc02f8061011a185a007c00f068e0292014c6090ba217940118027091a17f4245800f002600fc23682c70052187c24287af0e4a0f7c027403f8c1217442f28023004e00fc2fb8601091a17f4009848b0676003c3928045009e0d842dd820909461584056848d0bfa0d84392800f09e2145403883030ed602fc1a3806f010e0b8a027c5a70c4618942df858d0c4201cc05940458e4a0f7c2428058807f18242e885e50046009c246848b001e004c33e81750f5e0c0c30087250bf600241ea85fd06760d842fc86070b46056430287470ada16241ce86ed0f2a0b2440782650a2614c410580c101de013a013c60103761a640098725008a0e2405d842300ed008e24685fd09161744063805d0d3219dc3e580290046103c01f40238f9619dc34c81bb074a003c00980230bf6009c1f7804500d60e240728076807f17ec181800900260cec2e8800f06c2009c0a8803f07360ff429084bf101e157c29e84ff018a15b2063c3a5091a122c00980c7090a005418c87af07aa120c0e08068818f17442fc800f0ada12342fe82c500120e94009848b0676181c2d18605050a05641cd80c707b61622063c2c503821a34241860306061e5425f855f0a7a03161fa83f704ea09dc1398115022e044c06284d30a0a031c25e833103c9031e106865306c6203a062c163039212ec25183630ca501be2428347063212841d882e2801f1234009806f063a10ac00783a707aa1f1c03e848b00d101be18e84830386065c21580130f8e181c247867b0916))) (q (ReplayFast.packedGroup 4 0x163421a80530c3e0f9c05e4007804a00240028011090a0f5423a800f0b76055c24980070d9a12fc29a86050e9e1622003c00900221ce42424005800a00c42d18009001601742fc4005804e004c42b4003800e004c304800b000a000c012800d0c26162c30883d7000e004c30484a9001600140128493001e16ec00686150c26162c2f381e90e9e1f2c29880930b49003600380130c121b2c0038003004a003c397801a800f123c304800b0722000c00a884c800b00840da8609000a07ac3654005804206d43048003005e0c3c1ec80148007123c304800b0bf20c3c001800704a61e042a7800d00820bb43a983e7000a005c2478018802f005c019808e803302541aa400d861e000c12982e70a9e003c3fd848f00a212540068825055a0e3c1bb400d8006094c187854f05ce1fec24a848f0f02001c249801d0436006433583cb0156003200cc01d003e12542a78051091e0b9c249800f014e028c0578291001b0d54044803302420ef40bd81ce800700940078019005a003401e80290006007c057826f105900a618784b880330c3c014866105ca00641a883490c121d5c1f3883a803300a4330802b00320284016c029009a00b43ab83d507ce123c3428197004a003c30484930b76204c086807b094a03cc212825a805b0fac3ab4029861e) (q (ReplayFast.packedGroup 3 0x243d787cb0e6e16ec2fb85a30d0a15b41048001038213bc2c480b7094a008c30140058062000c2e880050bfe00243d7873700ba0c642dd84830ada17dc2d18209032e00043f34005800a001e0098342800b1824018809700621cdc2dd8007000617441af8589000a15b400681010bf90036246853a800f00c40f58342800b0c242b640038006123c29d40038bfe0024365800b000617e40e0879a800712540128009000a004424283d5001e000c24985bb0bfa001c3108595058e0034366808100aa18fa006c025000e0024008848509320f9c08640078bfa00240028011090a0f5418c80030926003c2dd8007058e) (ReplayFast.packedGroup 1 0x85f900161824004801306d1000600085ff094e001c3044001800a17ec01880030ba2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1825498 : (runProg 6 (evenMask 217) (s1825498,get4 s1825498 0) p1825498).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h36 h59 h60 h63 h64 h100 h122 h123 h125
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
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
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3915 u36 36) u100 100)
  have u66 := (R (R Z3916 u36 36) u100 100)
  have u3 := (R (R Z3955 u36 36) u100 100)
  have u67 := (R (R Z3956 u36 36) u100 100)
  have u8 := (R (R Z3991 u36 36) u100 100)
  have u72 := (R (R Z3992 u36 36) u100 100)
  have u124 := (R (R (R Z4110 u36 36) u60 60) u100 100)
  have good : Claims4 f s1825498 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u63 Z1538 63),Z2758,(R (R Z4106 u36 36) u100 100)⟩,⟨Z578,Z1890,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),Z578⟩,⟨Z979,(R (R Z2222 u105 105) u123 123),Z3620,Z979⟩,⟨(R (R Z1319 u89 89) u122 122),Z2466,Z4032,(R (R Z1319 u89 89) u122 122)⟩⟩,⟨⟨(R u71 Z313 71),Z1587,Z2794,Z4126⟩,⟨(R u71 Z714 71),(R u7 Z1978 7),(R (R Z3210 u122 122) u128 128),(R u71 Z714 71)⟩,⟨(R Z1053 u69 69),Z2276,Z3763,(R Z1053 u69 69)⟩,⟨Z1381,(R u57 Z2503 57),Z4050,Z1381⟩⟩,⟨⟨Z457,(R u1 Z1647 1),(R Z2854 u127 127),Z4148⟩,⟨(R Z787 u72 72),(R (R Z2060 u72 72) u100 100),Z3331,(R Z787 u72 72)⟩,⟨(R u71 Z1150 71),Z2361,Z3833,(R u71 Z1150 71)⟩,⟨(R u124 Z1419 124),(R Z2616 u59 59),Z4068,(R u124 Z1419 124)⟩⟩,⟨⟨Z519,Z1746,(R Z2911 u128 128),Z519⟩,⟨Z889,Z2161,Z3563,Z889⟩,⟨(R u57 Z1234 57),(R u63 Z2394 63),Z3883,(R u57 Z1234 57)⟩,⟨Z1509,Z2677,Z4086,Z1509⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u63 Z1547 63),Z2770,(R (R Z4111 u36 36) u100 100)⟩,⟨Z599,(R u6 Z1923 6),(R (R u124 (R Z3104 u122 122) 124) u128 128),Z599⟩,⟨Z992,Z2230,Z3710,Z992⟩,⟨(R Z1345 u59 59),Z2474,(R (R Z4036 u36 36) u100 100),(R Z1345 u59 59)⟩⟩,⟨⟨(R u65 Z399 65),Z1618,Z2806,Z4132⟩,⟨(R u71 Z726 71),(R u71 Z1994 71),(R u64 (R u63 Z3268 63) 64),(R u71 Z726 71)⟩,⟨(R u70 Z1097 70),(R Z2324 u105 105),Z3780,(R u70 Z1097 70)⟩,⟨Z1389,Z2563,Z4054,Z1389⟩⟩,⟨⟨(R Z469 u66 66),(R (R Z1687 u105 105) u113 113),(R u64 Z2861 64),Z4154⟩,⟨(R u65 Z830 65),(R u57 Z2078 57),Z3339,(R u65 Z830 65)⟩,⟨Z1158,Z2368,Z3840,Z1158⟩,⟨Z1439,Z2630,Z4072,Z1439⟩⟩,⟨⟨(R Z526 u67 67),Z1786,(R u57 Z2926 57),(R Z526 u67 67)⟩,⟨(R Z896 u66 66),(R (R Z2168 u105 105) u122 122),Z3569,(R Z896 u66 66)⟩,⟨Z1275,Z2409,Z4018,Z1275⟩,⟨Z1518,Z2686,Z4092,Z1518⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1561,Z2783,Z4116⟩,⟨(R u70 Z661 70),(R u70 Z1946 70),(R u125 (R u121 Z3148 121) 125),(R u70 Z661 70)⟩,⟨Z1004,Z2253,Z3716,Z1004⟩,⟨(R (R Z1371 u89 89) u123 123),(R Z2484 u128 128),Z4040,(R (R Z1371 u89 89) u123 123)⟩⟩,⟨⟨Z424,Z1625,(R u63 Z2817 63),Z4136⟩,⟨(R u71 Z732 71),(R u71 Z2002 71),(R u64 Z3278 64),(R u71 Z732 71)⟩,⟨(R u70 Z1103 70),Z2336,Z3786,(R u70 Z1103 70)⟩,⟨Z1407,Z2579,Z4058,Z1407⟩⟩,⟨⟨Z480,Z1724,Z2897,Z4163⟩,⟨Z854,Z2126,Z3373,Z854⟩,⟨Z1207,Z2374,Z3866,Z1207⟩,⟨Z1481,(R (R Z2644 u113 113) u123 123),(R (R Z4078 u36 36) u100 100),Z1481⟩⟩,⟨⟨Z560,(R (R Z1796 u67 67) u100 100),(R u57 Z2951 57),Z560⟩,⟨Z905,(R Z2193 u59 59),Z3575,Z905⟩,⟨Z1293,Z2415,Z4022,Z1293⟩,⟨Z1523,Z2700,Z4096,Z1523⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R Z1582 u127 127),Z2790,Z4121⟩,⟨(R u70 Z673 70),(R u70 Z1951 70),Z3158,(R u70 Z673 70)⟩,⟨(R Z1027 u5 5),(R u124 Z2261 124),Z3722,(R Z1027 u5 5)⟩,⟨Z1376,(R u57 Z2490 57),Z4044,Z1376⟩⟩,⟨⟨Z434,(R Z1636 u128 128),Z2836,Z4142⟩,⟨Z778,Z2040,Z3318,Z778⟩,⟨(R u7 Z1127 7),Z2356,Z3801,(R u7 Z1127 7)⟩,⟨Z1413,(R (R Z2589 u113 113) u122 122),Z4064,Z1413⟩⟩,⟨⟨Z506,(R (R Z1742 u66 66) u100 100),(R Z2907 u128 128),Z506⟩,⟨(R Z868 u2 2),Z2142,Z3385,(R Z868 u2 2)⟩,⟨(R u57 Z1223 57),Z2382,Z3876,(R u57 Z1223 57)⟩,⟨Z1487,Z2654,Z4082,Z1487⟩⟩,⟨⟨Z574,(R Z1875 u5 5),(R u57 Z2955 57),Z574⟩,⟨Z939,Z2205,Z3589,Z939⟩,⟨Z1309,(R Z2433 u127 127),Z4026,Z1309⟩,⟨Z1531,(R Z2749 u113 113),(R (R Z4102 u36 36) u100 100),Z1531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u63 Z1541 63),Z2759,(R (R Z4107 u36 36) u100 100)⟩,⟨Z579,(R Z1900 u69 69),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),Z579⟩,⟨Z981,Z2223,Z3663,Z981⟩,⟨(R (R Z1320 u89 89) u122 122),Z2468,Z4033,(R (R Z1320 u89 89) u122 122)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1614,Z2796,Z4127⟩,⟨(R u71 Z717 71),(R u71 Z1988 71),(R u63 (R (R Z3237 u59 59) u61 61) 63),(R u71 Z717 71)⟩,⟨(R Z1056 u69 69),Z2280,Z3775,(R Z1056 u69 69)⟩,⟨Z1383,(R u57 Z2505 57),(R (R Z4051 u36 36) u100 100),Z1383⟩⟩,⟨⟨Z463,(R u65 Z1670 65),(R Z2856 u127 127),Z4149⟩,⟨Z792,(R u57 Z2067 57),Z3333,Z792⟩,⟨(R u71 Z1153 71),Z2362,Z3835,(R u71 Z1153 71)⟩,⟨(R u124 Z1420 124),(R Z2618 u59 59),Z4069,(R u124 Z1420 124)⟩⟩,⟨⟨(R Z521 u67 67),Z1760,(R u57 Z2916 57),(R Z521 u67 67)⟩,⟨(R Z892 u66 66),(R (R Z2164 u105 105) u122 122),Z3564,(R Z892 u66 66)⟩,⟨(R u57 Z1235 57),(R u63 Z2398 63),Z4015,(R u57 Z1235 57)⟩,⟨Z1510,(R u124 Z2678 124),Z4088,Z1510⟩⟩⟩,⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R u63 Z1549 63),Z2771,Z4113⟩,⟨Z607,(R u70 Z1938 70),(R u125 (R u121 Z3136 121) 125),Z607⟩,⟨Z1001,Z2236,Z3712,Z1001⟩,⟨(R Z1346 u59 59),Z2479,Z4037,(R Z1346 u59 59)⟩⟩,⟨⟨(R u65 Z405 65),Z1619,Z2807,Z4133⟩,⟨(R u71 Z727 71),(R u71 Z1997 71),(R u64 (R u63 Z3272 63) 64),(R u71 Z727 71)⟩,⟨(R u70 Z1099 70),Z2329,Z3782,(R u70 Z1099 70)⟩,⟨Z1392,Z2564,Z4055,Z1392⟩⟩,⟨⟨(R Z472 u66 66),Z1693,Z2888,Z4156⟩,⟨(R (R Z840 u89 89) u113 113),(R u57 Z2080 57),Z3341,(R (R Z840 u89 89) u113 113)⟩,⟨Z1191,Z2369,Z3841,Z1191⟩,⟨(R Z1450 u61 61),Z2639,Z4073,(R Z1450 u61 61)⟩⟩,⟨⟨Z551,Z1789,(R u57 Z2927 57),Z551⟩,⟨(R Z897 u66 66),Z2170,Z3570,(R Z897 u66 66)⟩,⟨Z1290,Z2410,Z4019,Z1290⟩,⟨Z1519,(R u124 Z2688 124),Z4093,Z1519⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1562,Z2784,Z4117⟩,⟨(R u70 Z664 70),(R u70 Z1947 70),(R u125 (R u121 Z3149 121) 125),(R u70 Z664 70)⟩,⟨Z1013,(R u124 Z2255 124),Z3718,Z1013⟩,⟨(R (R Z1372 u89 89) u123 123),(R Z2485 u128 128),Z4041,(R (R Z1372 u89 89) u123 123)⟩⟩,⟨⟨Z425,Z1627,(R u63 Z2823 63),Z4138⟩,⟨Z735,(R u71 Z2003 71),(R u64 Z3279 64),Z735⟩,⟨Z1105,Z2337,Z3787,Z1105⟩,⟨(R u124 Z1408 124),Z2580,Z4059,(R u124 Z1408 124)⟩⟩,⟨⟨Z481,Z1727,Z2898,Z481⟩,⟨Z856,Z2138,Z3380,Z856⟩,⟨(R Z1210 u72 72),Z2377,Z3868,(R Z1210 u72 72)⟩,⟨Z1482,(R (R Z2646 u113 113) u123 123),Z4079,Z1482⟩⟩,⟨⟨Z565,Z1860,(R u57 Z2952 57),Z565⟩,⟨Z907,(R Z2194 u59 59),Z3577,Z907⟩,⟨Z1294,(R Z2429 u127 127),Z4023,Z1294⟩,⟨Z1525,Z2712,Z4097,Z1525⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R Z1583 u127 127),Z2791,Z4123⟩,⟨(R u70 Z676 70),Z1952,(R u64 Z3174 64),(R u70 Z676 70)⟩,⟨Z1034,(R u124 Z2265 124),Z3724,Z1034⟩,⟨Z1377,(R u57 Z2493 57),Z4046,Z1377⟩⟩,⟨⟨Z437,(R Z1637 u128 128),Z2838,Z4143⟩,⟨Z781,Z2045,Z3319,Z781⟩,⟨(R u71 Z1142 71),Z2357,Z3805,(R u71 Z1142 71)⟩,⟨(R u124 Z1414 124),(R (R Z2591 u113 113) u122 122),(R (R Z4065 u36 36) u100 100),(R u124 Z1414 124)⟩⟩,⟨⟨Z510,(R (R Z1743 u66 66) u100 100),Z2908,Z510⟩,⟨Z876,Z2154,Z3433,Z876⟩,⟨(R u57 Z1225 57),Z2383,Z3880,(R u57 Z1225 57)⟩,⟨Z1488,Z2660,Z4083,Z1488⟩⟩,⟨⟨Z575,Z1879,(R u57 Z2956 57),Z575⟩,⟨(R Z945 u67 67),(R (R Z2217 u105 105) u123 123),Z3591,(R Z945 u67 67)⟩,⟨Z1312,(R Z2434 u127 127),Z4027,Z1312⟩,⟨Z1532,Z2753,(R (R Z4103 u36 36) u100 100),Z1532⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1545,Z2761,(R (R Z4108 u36 36) u100 100)⟩,⟨Z580,(R Z1901 u69 69),(R u124 (R (R Z3102 u122 122) u123 123) 124),Z580⟩,⟨Z988,Z2224,Z3707,Z988⟩,⟨Z1322,Z2470,Z4034,Z1322⟩⟩,⟨⟨(R u1 Z373 1),Z1615,Z2797,Z4128⟩,⟨(R u71 Z721 71),(R u71 Z1991 71),(R u64 (R u63 Z3266 63) 64),(R u71 Z721 71)⟩,⟨(R u6 Z1063 6),(R Z2297 u61 61),Z3776,(R u6 Z1063 6)⟩,⟨Z1386,Z2541,Z4052,Z1386⟩⟩,⟨⟨Z466,(R u65 Z1673 65),(R Z2858 u127 127),Z4151⟩,⟨(R u1 Z798 1),(R u57 Z2070 57),Z3335,(R u1 Z798 1)⟩,⟨(R u71 Z1155 71),Z2366,Z3837,(R u71 Z1155 71)⟩,⟨(R u124 Z1421 124),(R Z2619 u59 59),Z4070,(R u124 Z1421 124)⟩⟩,⟨⟨(R Z522 u67 67),Z1763,(R u57 Z2917 57),(R Z522 u67 67)⟩,⟨(R Z894 u66 66),(R (R Z2166 u105 105) u122 122),Z3566,(R Z894 u66 66)⟩,⟨Z1269,(R u63 Z2399 63),Z4016,Z1269⟩,⟨Z1512,(R u124 Z2682 124),(R (R Z4090 u36 36) u100 100),Z1512⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R u63 Z1550 63),Z2780,Z4114⟩,⟨(R Z627 u69 69),(R u70 Z1940 70),(R u125 (R u121 Z3137 121) 125),(R Z627 u69 69)⟩,⟨Z1002,Z2250,Z3713,Z1002⟩,⟨(R Z1347 u59 59),(R Z2482 u128 128),Z4038,(R Z1347 u59 59)⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1621,(R u63 Z2808 63),Z4134⟩,⟨(R u71 Z729 71),(R u71 Z1999 71),(R u64 (R u63 Z3273 63) 64),(R u71 Z729 71)⟩,⟨(R u70 Z1100 70),Z2330,Z3783,(R u70 Z1100 70)⟩,⟨Z1402,Z2565,Z4056,Z1402⟩⟩,⟨⟨Z474,Z1701,Z2891,Z4158⟩,⟨Z845,(R u57 Z2081 57),Z3351,Z845⟩,⟨Z1198,Z2371,Z3854,Z1198⟩,⟨(R Z1451 u61 61),(R (R Z2641 u113 113) u123 123),Z4075,(R Z1451 u61 61)⟩⟩,⟨⟨Z557,(R (R Z1794 u67 67) u100 100),(R u57 Z2928 57),Z557⟩,⟨Z898,Z2185,Z3572,Z898⟩,⟨Z1291,Z2412,(R (R Z4020 u36 36) u100 100),Z1291⟩,⟨Z1520,(R u124 Z2691 124),Z4094,Z1520⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1565,Z2785,Z4118⟩,⟨(R u70 Z667 70),(R u70 Z1949 70),(R u125 (R u121 Z3150 121) 125),(R u70 Z667 70)⟩,⟨Z1019,Z2256,Z3719,Z1019⟩,⟨(R (R Z1374 u89 89) u123 123),(R Z2486 u128 128),Z4042,(R (R Z1374 u89 89) u123 123)⟩⟩,⟨⟨Z431,Z1630,(R u63 Z2824 63),Z4140⟩,⟨Z769,(R u71 Z2004 71),(R u64 Z3284 64),Z769⟩,⟨(R u7 Z1122 7),Z2346,Z3789,(R u7 Z1122 7)⟩,⟨(R u124 Z1410 124),Z2583,Z4061,(R u124 Z1410 124)⟩⟩,⟨⟨Z484,Z1736,Z2904,Z484⟩,⟨Z858,Z2140,Z3382,Z858⟩,⟨(R Z1212 u72 72),Z2379,Z3874,(R Z1212 u72 72)⟩,⟨Z1485,Z2647,Z4080,Z1485⟩⟩,⟨⟨Z566,Z1866,(R u57 Z2953 57),Z566⟩,⟨Z935,(R Z2195 u59 59),Z3578,Z935⟩,⟨Z1295,(R Z2431 u127 127),Z4024,Z1295⟩,⟨Z1526,(R Z2721 u61 61),Z4098,Z1526⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z1584 u127 127),Z2792,Z4124⟩,⟨(R u70 Z677 70),Z1958,(R Z3183 u61 61),(R u70 Z677 70)⟩,⟨Z1035,(R u124 Z2268 124),Z3733,Z1035⟩,⟨Z1378,(R u57 Z2499 57),Z4048,Z1378⟩⟩,⟨⟨Z451,(R Z1638 u128 128),Z2839,Z4145⟩,⟨Z784,Z2051,Z3320,Z784⟩,⟨(R u71 Z1144 71),Z2359,Z3806,(R u71 Z1144 71)⟩,⟨(R u124 Z1416 124),(R (R Z2592 u113 113) u122 122),Z4066,(R u124 Z1416 124)⟩⟩,⟨⟨Z513,(R Z1744 u66 66),(R Z2909 u128 128),Z513⟩,⟨Z880,Z2156,Z3488,Z880⟩,⟨(R u57 Z1226 57),(R u63 Z2385 63),Z3881,(R u57 Z1226 57)⟩,⟨Z1499,Z2674,Z4084,Z1499⟩⟩,⟨⟨Z576,Z1880,(R u124 Z3098 124),Z576⟩,⟨(R Z947 u67 67),(R (R Z2219 u105 105) u123 123),Z3593,(R Z947 u67 67)⟩,⟨(R (R Z1317 u89 89) u122 122),Z2435,Z4028,(R (R Z1317 u89 89) u122 122)⟩,⟨Z1534,Z2754,(R (R Z4104 u36 36) u100 100),Z1534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z1546,Z2764,(R (R Z4109 u36 36) u100 100)⟩,⟨Z590,Z1905,(R (R u124 (R Z3103 u123 123) 124) u128 128),Z590⟩,⟨Z990,Z2227,Z3708,Z990⟩,⟨(R Z1344 u59 59),Z2472,Z4035,(R Z1344 u59 59)⟩⟩,⟨⟨(R u65 Z396 65),Z1616,Z2804,Z4130⟩,⟨(R u71 Z723 71),(R u71 Z1993 71),(R u64 (R u63 Z3267 63) 64),(R u71 Z723 71)⟩,⟨(R u70 Z1095 70),(R u125 Z2305 125),Z3778,(R u70 Z1095 70)⟩,⟨Z1387,Z2562,Z4053,Z1387⟩⟩,⟨⟨(R Z468 u66 66),(R u65 Z1679 65),Z2859,Z4153⟩,⟨(R u65 Z821 65),(R u57 Z2076 57),Z3337,(R u65 Z821 65)⟩,⟨(R u71 Z1156 71),Z2367,Z3839,(R u71 Z1156 71)⟩,⟨Z1422,Z2626,Z4071,Z1422⟩⟩,⟨⟨(R Z524 u67 67),Z1784,(R u57 Z2918 57),(R Z524 u67 67)⟩,⟨(R Z895 u66 66),(R (R Z2167 u105 105) u122 122),Z3568,(R Z895 u66 66)⟩,⟨Z1274,(R u63 Z2401 63),Z4017,Z1274⟩,⟨Z1513,(R u124 Z2684 124),Z4091,Z1513⟩⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R u63 Z1553 63),Z2782,Z4115⟩,⟨(R u6 Z638 6),(R u70 Z1944 70),(R u125 (R u121 Z3138 121) 125),(R u6 Z638 6)⟩,⟨Z1003,(R u124 Z2252 124),Z3715,Z1003⟩,⟨(R (R Z1370 u89 89) u123 123),Z2483,Z4039,(R (R Z1370 u89 89) u123 123)⟩⟩,⟨⟨Z421,Z1624,(R u63 Z2811 63),Z4135⟩,⟨(R u71 Z730 71),(R u71 Z2000 71),(R u64 (R u63 Z3274 63) 64),(R u71 Z730 71)⟩,⟨(R u70 Z1102 70),Z2335,Z3784,(R u70 Z1102 70)⟩,⟨(R u124 Z1405 124),Z2567,Z4057,(R u124 Z1405 124)⟩⟩,⟨⟨Z478,Z1710,Z2892,Z4160⟩,⟨Z847,Z2117,Z3372,Z847⟩,⟨Z1204,Z2372,Z3861,Z1204⟩,⟨(R Z1475 u89 89),(R (R Z2642 u113 113) u123 123),Z4077,(R Z1475 u89 89)⟩⟩,⟨⟨Z559,(R (R Z1795 u67 67) u100 100),(R (R (R u57 Z2929 57) u59 59) u61 61),Z559⟩,⟨Z902,(R Z2191 u59 59),Z3574,Z902⟩,⟨Z1292,Z2413,Z4021,Z1292⟩,⟨Z1522,(R Z2696 u100 100),Z4095,Z1522⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1566,Z2786,Z4119⟩,⟨(R u70 Z670 70),(R u70 Z1950 70),(R (R u125 Z3155 125) u127 127),(R u70 Z670 70)⟩,⟨Z1022,(R u124 Z2259 124),Z3721,Z1022⟩,⟨Z1375,(R Z2487 u128 128),Z4043,Z1375⟩⟩,⟨⟨Z433,(R Z1635 u128 128),Z2833,Z4141⟩,⟨Z775,Z2005,Z3317,Z775⟩,⟨(R u7 Z1126 7),Z2353,Z3792,(R u7 Z1126 7)⟩,⟨(R u124 Z1411 124),(R (R Z2588 u113 113) u122 122),Z4063,(R u124 Z1411 124)⟩⟩,⟨⟨Z503,(R (R Z1741 u66 66) u100 100),(R Z2906 u128 128),Z503⟩,⟨Z860,Z2141,Z3384,Z860⟩,⟨(R u57 Z1220 57),Z2381,Z3875,(R u57 Z1220 57)⟩,⟨Z1486,Z2651,Z4081,Z1486⟩⟩,⟨⟨Z569,Z1869,(R u57 Z2954 57),Z569⟩,⟨Z937,Z2201,Z3579,Z937⟩,⟨Z1307,(R Z2432 u127 127),Z4025,Z1307⟩,⟨Z1528,(R Z2722 u61 61),Z4100,Z1528⟩⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z1586 u127 127),Z2793,Z4125⟩,⟨(R u70 Z679 70),(R u7 Z1976 7),(R u125 Z3193 125),(R u70 Z679 70)⟩,⟨Z1037,(R Z2271 u100 100),Z3749,Z1037⟩,⟨Z1380,(R u57 Z2502 57),Z4049,Z1380⟩⟩,⟨⟨Z453,(R Z1639 u128 128),(R Z2853 u127 127),Z4147⟩,⟨(R Z786 u72 72),(R (R Z2059 u72 72) u100 100),Z3321,(R Z786 u72 72)⟩,⟨(R u71 Z1146 71),Z2360,Z3830,(R u71 Z1146 71)⟩,⟨(R u124 Z1417 124),(R Z2615 u59 59),Z4067,(R u124 Z1417 124)⟩⟩,⟨⟨Z516,(R (R Z1745 u66 66) u100 100),(R Z2910 u128 128),Z516⟩,⟨Z886,Z2158,Z3521,Z886⟩,⟨(R u57 Z1229 57),(R u63 Z2388 63),Z3882,(R u57 Z1229 57)⟩,⟨Z1500,(R u124 Z2675 124),Z4085,Z1500⟩⟩,⟨⟨Z577,Z1886,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),Z577⟩,⟨(R Z950 u67 67),(R (R Z2220 u105 105) u123 123),Z3613,(R Z950 u67 67)⟩,⟨(R (R Z1318 u89 89) u122 122),Z2465,Z4030,(R (R Z1318 u89 89) u122 122)⟩,⟨Z1535,Z2755,(R (R Z4105 u36 36) u100 100),Z1535⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1825498 ok1825498)
