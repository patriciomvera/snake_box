import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s1544199 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 62129856929839) (lf 155653) (lf 155653)) (node (lf 88255274414894044026257412) (lf 3506497) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 34638710399019) (lf 128655075131446) (lf 34638710399019) (lf 34638710399019)) (lf 1802388)) (node (node (lf 1695919) (lf 9445818464107209818288) (lf 1695919) (lf 1695919)) (node (lf 128104447385737) (lf 3506545) (lf 128104447385737) (lf 128104447385737)) (node (lf 69823216672799) (lf 131956697071716) (lf 69823216672799) (lf 69823216672799)) (lf 53332690001999)) (node (node (lf 31338296188951) (lf 70927023841401) (lf 31338296188951) (lf 31338296188951)) (node (lf 12819243183) (lf 1089660) (lf 12819243183) (lf 12819243183)) (lf 15235342531) (lf 15772442787)) (node (node (lf 2214846487) (lf 3424531) (lf 2214846487) (lf 2214846487)) (node (lf 1396149973103861798) (lf 15436226662) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 7181393997) (lf 136905372803303))) (node (node (node (lf 565253) (lf 132507192090799) (lf 565253) (lf 565253)) (node (lf 1368103) (lf 3195211) (lf 1368103) (lf 1368103)) (node (lf 9224227824150620029098) (lf 139650460008506) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 14430027926)) (node (node (lf 10134659219) (lf 8658034745) (lf 10134659219) (lf 10134659219)) (node (lf 102815948431523) (lf 3473789) (lf 102815948431523) (lf 102815948431523)) (node (lf 140200551866527) (lf 16644014200) (lf 140200551866527) (lf 140200551866527)) (lf 140202833862871)) (node (node (lf 101715631349909) (lf 70926621089889) (lf 101715631349909) (lf 101715631349909)) (node (lf 62126769446953) (lf 12483354682) (lf 62126769446953) (lf 62126769446953)) (lf 47833655337027) (lf 1062977070778040484)) (node (node (lf 12819095703) (lf 3178785) (lf 12819095703) (lf 12819095703)) (node (lf 828762948696850582) (lf 109961363914776) (lf 828762948696850582) (lf 828762948696850582)) (lf 15906513101) (lf 8855486620552901755048))) (node (node (node (lf 79790579942186610048679940) (lf 9372026984762365821102) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 100617059360931) (lf 3277149) (lf 100617059360931) (lf 100617059360931)) (node (lf 68723839311917) (lf 126457259802696) (lf 68723839311917) (lf 68723839311917)) (lf 6376087579)) (node (node (lf 99516339658901) (lf 1144052309766652090) (lf 99516339658901) (lf 99516339658901)) (node (lf 7315234859) (lf 1187973) (lf 7315234859) (lf 7315234859)) (lf 96718788228421268288241696) (lf 9371950412022486253726)) (node (node (lf 102814874558611) (lf 1157564758855778496) (lf 102814874558611) (lf 102814874558611)) (node (lf 8855301943827497287824) (lf 15704580202) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 118211393151171) (lf 128108608413863)) (node (node (lf 106113677910169) (lf 3522857) (lf 106113677910169) (lf 106113677910169)) (node (lf 66524816023605) (lf 117659019165736) (lf 66524816023605) (lf 66524816023605)) (lf 14027448519) (lf 1126030764565946538))) (node (node (node (lf 1679517) (lf 111225898279994892218925104) (lf 1679517) (lf 1679517)) (node (lf 89462576903014139050622984) (lf 3457383) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1564735) (lf 125358956118106) (lf 1564735) (lf 1564735)) (lf 68725987057741)) (node (node (lf 118207768879251) (lf 141304358985967) (lf 118207768879251) (lf 118207768879251)) (node (lf 15906218149) (lf 14362386518) (lf 15906218149) (lf 15906218149)) (lf 141300197728433) (lf 141302345474257)) (node (node (lf 6241394717) (lf 3547567) (lf 6241394717) (lf 6241394717)) (node (lf 101716973740197) (lf 12215001142) (lf 101716973740197) (lf 101716973740197)) (lf 99135754527523827993837576) (lf 66527500755017)) (node (node (lf 11476967587) (lf 3473719) (lf 11476967587) (lf 11476967587)) (node (lf 136901614297241) (lf 123157382692916) (lf 136901614297241) (lf 136901614297241)) (lf 101553901283135817486237712) (lf 132507057873125)))) (node (node (node (node (lf 1597573) (lf 69826572574799) (lf 1597573) (lf 1597573)) (node (lf 99517413499043) (lf 3195205) (lf 99517413499043) (lf 99517413499043)) (node (lf 1414163272302936090) (lf 139650191573046) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 1761367)) (node (node (lf 270353) (lf 2056371) (lf 270353) (lf 270353)) (node (lf 8560081976655523119240) (lf 3408249) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 106115691405487) (lf 128658296356966) (lf 106115691405487) (lf 106115691405487)) (lf 52232909938767)) (node (node (lf 48930482233353) (lf 70927023808625) (lf 48930482233353) (lf 48930482233353)) (node (lf 16040452267) (lf 1187847) (lf 16040452267) (lf 16040452267)) (lf 55530505183301) (lf 59930162274341)) (node (node (lf 4228112411) (lf 3162391) (lf 4228112411) (lf 4228112411)) (node (lf 1396149973036613654) (lf 16107315312) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 1486246156383649858) (lf 136904835915945))) (node (node (node (lf 1613957) (lf 140203907735759) (lf 1613957) (lf 1613957)) (node (lf 30239724216359) (lf 3211601) (lf 30239724216359) (lf 30239724216359)) (node (lf 9224227823600260169882) (lf 123158187999296) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 66526963769431)) (node (node (lf 12013723795) (lf 141303956185273) (lf 12013723795) (lf 12013723795)) (node (lf 129204361715875) (lf 3383707) (lf 129204361715875) (lf 129204361715875)) (lf 9371810785588751548590) (lf 122610245099727)) (node (node (lf 828750302635278484) (lf 141304358969585) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 97318524526761) (lf 13422878792) (lf 97318524526761) (lf 97318524526761)) (lf 56630687899719) (lf 1892455)) (node (node (lf 1318945) (lf 3391779) (lf 1318945) (lf 1318945)) (node (lf 35737953558581) (lf 125354526933016) (lf 35737953558581) (lf 35737953558581)) (lf 1062970472298815684) (lf 1925227))) (node (node (node (lf 7379454313395251101828) (lf 62129856946281) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 6715398561535624495238) (lf 3440993) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 106115557187765) (lf 13422788680) (lf 106115557187765) (lf 106115557187765)) (lf 138003542139035)) (node (node (lf 6641530511650192507012) (lf 8389501021) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4094009381) (lf 11275378728) (lf 4094009381) (lf 4094009381)) (lf 106115691421881) (lf 53332555800609)) (node (node (lf 120407194820755) (lf 3187075) (lf 120407194820755) (lf 120407194820755)) (node (lf 12148170915) (lf 16644104312) (lf 12148170915) (lf 12148170915)) (lf 7896134315035445444742) (lf 1071984270166999206)) (node (node (lf 123708011454621) (lf 3457325) (lf 123708011454621) (lf 123708011454621)) (node (lf 66524816023593) (lf 126455112319016) (lf 66524816023593) (lf 66524816023593)) (lf 16040714439) (lf 62129722712165))) (node (node (node (lf 385041) (lf 132507192074449) (lf 385041) (lf 385041)) (node (lf 89464347826477860678582280) (lf 3391851) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 69823350956091) (lf 136354072559706) (lf 69823350956091) (lf 69823350956091)) (lf 123709890977997)) (node (node (lf 100615985488019) (lf 141304358887615) (lf 100615985488019) (lf 100615985488019)) (node (lf 3288719403) (lf 15033475168) (lf 3288719403) (lf 3288719403)) (lf 7121298999747529801888) (lf 1153045214564941984)) (node (node (lf 10537361557) (lf 3195149) (lf 10537361557) (lf 10537361557)) (node (lf 103916265447573) (lf 12886089792) (lf 103916265447573) (lf 103916265447573)) (lf 110514274869385) (lf 62129454227529)) (node (node (lf 12013854883) (lf 3391803) (lf 12013854883) (lf 12013854883)) (node (lf 101716973658265) (lf 131953475846196) (lf 101716973658265) (lf 101716973658265)) (lf 132506252353743) (lf 130307900350637)))) (node (node (node (node (lf 1335443) (lf 69826438324303) (lf 1335443) (lf 1335443)) (node (lf 125905692598437) (lf 3342663) (lf 125905692598437) (lf 125905692598437)) (node (lf 105016045559963) (lf 119859250413626) (lf 105016045559963) (lf 105016045559963)) (lf 12617996333166656798742)) (node (node (lf 1319057) (lf 991333) (lf 1319057) (lf 1319057)) (node (lf 1400875) (lf 3506553) (lf 1400875) (lf 1400875)) (node (lf 106115691372703) (lf 139653412798566) (lf 106115691372703) (lf 106115691372703)) (lf 69825364451359)) (node (node (lf 84628054252196339615170568) (lf 70927023743041) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 8781505959783715651750) (lf 10201653272) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 13758931139) (lf 128108474425509)) (node (node (lf 86441664369572614550798358) (lf 3424537) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 105015777091751) (lf 1187964) (lf 105015777091751) (lf 105015777091751)) (lf 761933) (lf 136904835899593))) (node (node (node (lf 319495) (lf 131407411994799) (lf 319495) (lf 319495)) (node (lf 56628540203047) (lf 3424599) (lf 56628540203047) (lf 56628540203047)) (node (lf 35738222026781) (lf 131954281152576) (lf 35738222026781) (lf 35738222026781)) (lf 66526426882073)) (node (node (lf 15944596496403) (lf 16712007864) (lf 15944596496403) (lf 15944596496403)) (node (lf 1053937981860438178) (lf 3506559) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 9371806279240076607646) (lf 140202699612319)) (node (node (lf 1269787) (lf 141304358904001) (lf 1269787) (lf 1269787)) (node (lf 132504104607919) (lf 14630838362) (lf 132504104607919) (lf 132504104607919)) (lf 98531217785703672605851654) (lf 1612345848116068390)) (node (node (lf 35736342732825) (lf 3162407) (lf 35736342732825) (lf 35736342732825)) (node (lf 35737953558569) (lf 136349643374616) (lf 35737953558569) (lf 35737953558569)) (lf 6376005711) (lf 7449960491))) (node (node (node (lf 630789) (lf 62129856716849) (lf 630789) (lf 630789)) (node (lf 1384489) (lf 3539297) (lf 1384489) (lf 1384489)) (node (lf 103916399665309) (lf 125358687682646) (lf 103916399665309) (lf 103916399665309)) (lf 1126021967399051418)) (node (node (lf 47830433718291) (lf 14020102025498287898684) (lf 47830433718291) (lf 47830433718291)) (node (lf 11879686315) (lf 12214902838) (lf 11879686315) (lf 11879686315)) (lf 141300197744825) (lf 106390194929471084095471648)) (node (node (lf 981871590655615122) (lf 3252619) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12282388627) (lf 17046757502) (lf 12282388627) (lf 12282388627)) (lf 8486466157489704943750) (lf 1908841)) (node (node (lf 8265006124671624773776) (lf 3211569) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 101717107974313) (lf 11275305000) (lf 101717107974313) (lf 101717107974313)) (lf 53331750412361) (lf 68726792478821))) (node (node (node (lf 1302673) (lf 132507057856721) (lf 1302673) (lf 1302673)) (node (lf 92919941079177) (lf 3285391) (lf 92919941079177) (lf 92919941079177)) (node (lf 69823350956079) (lf 126458870415456) (lf 69823350956079) (lf 69823350956079)) (lf 15101305037)) (node (node (lf 6715326495144419672198) (lf 140204578693311) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3154468903) (lf 15436128358) (lf 3154468903) (lf 3154468903)) (lf 9445602264933327044768) (lf 15504023779)) (node (node (lf 12684894365) (lf 3162383) (lf 12684894365) (lf 12684894365)) (node (lf 846777897163571348) (lf 14362484822) (lf 846777897163571348) (lf 846777897163571348)) (lf 128106595131529) (lf 66528037642313)) (node (node (lf 8338730055520019054755) (lf 3277117) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 136902151184537) (lf 102266795671606) (lf 136902151184537) (lf 136902151184537)) (lf 132506252353737) (lf 1080994218402152620)))) (node (node (node (node (lf 1089541) (lf 110621361578709332299202606) (lf 1089541) (lf 1089541)) (node (lf 8412490009117514285188) (lf 3457353) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 105015911276699) (lf 128655343566906) (lf 105015911276699) (lf 105015911276699)) (lf 1540282755446259734)) (node (node (lf 1543675923) (lf 827445) (lf 1543675923) (lf 1543675923)) (node (lf 10994520702001000833058) (lf 3375485) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 105015911309487) (lf 139653681234026) (lf 105015911309487) (lf 105015911309487)) (lf 123710025195727)) (node (node (lf 84122774184073) (lf 70926889590849) (lf 84122774184073) (lf 84122774184073)) (node (lf 62126769446959) (lf 12080701492) (lf 62126769446959) (lf 62126769446959)) (lf 15369576645) (lf 130307766132901)) (node (node (lf 14966595743) (lf 3359007) (lf 14966595743) (lf 14966595743)) (node (lf 105015642841239) (lf 98966247473176) (lf 105015642841239) (lf 105015642841239)) (lf 6241755205) (lf 136905372803241))) (node (node (node (lf 1368199) (lf 140203773452463) (lf 1368199) (lf 1368199)) (node (lf 127004935774371) (lf 3359067) (lf 127004935774371) (lf 127004935774371)) (node (lf 68723570860061) (lf 117661166649416) (lf 68723570860061) (lf 68723570860061)) (lf 66526426767385)) (node (node (lf 10268876947) (lf 17114816699) (lf 10268876947) (lf 10268876947)) (node (lf 1417261) (lf 1089543) (lf 1417261) (lf 1417261)) (lf 35738356162593) (lf 8265145767599913156766)) (node (node (lf 50031738740763) (lf 141303956119745) (lf 50031738740763) (lf 50031738740763)) (node (lf 132504104607913) (lf 15301927012) (lf 132504104607913) (lf 132504104607913)) (lf 127007083520195) (lf 128108608643271)) (node (node (lf 87045020344130017658339344) (lf 3408169) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 66524279136297) (lf 100066832859176) (lf 66524279136297) (lf 66524279136297)) (lf 909391) (lf 138004616011947))) (node (node (node (lf 1286289) (lf 111225898279995991999184944) (lf 1286289) (lf 1286289)) (node (lf 57727649128487) (lf 3539301) (lf 57727649128487) (lf 57727649128487)) (node (lf 864795044787683484) (lf 136353804124246) (lf 864795044787683484) (lf 864795044787683484)) (lf 53332555817037)) (node (node (lf 47832446984211) (lf 1720445434923302974) (lf 47832446984211) (lf 47832446984211)) (node (lf 11879686309) (lf 12885991488) (lf 11879686309) (lf 11879686309)) (lf 106115557171377) (lf 141302345490653)) (node (node (lf 1946378261) (lf 3416479) (lf 1946378261) (lf 1946378261)) (node (lf 1482805) (lf 11275477032) (lf 1482805) (lf 1482805)) (lf 48933703852041) (lf 57731273498665)) (node (node (lf 2885984291) (lf 3473717) (lf 2885984291) (lf 2885984291)) (node (lf 106115288719513) (lf 105565196386356) (lf 106115288719513) (lf 106115288719513)) (lf 62127843418185) (lf 62129722662989))) (node (node (node (lf 1433735) (lf 132506789224625) (lf 1433735) (lf 1433735)) (node (lf 128105521160359) (lf 3408241) (lf 128105521160359) (lf 128105521160359)) (node (lf 69823216705591) (lf 15033401440) (lf 69823216705591) (lf 69823216705591)) (lf 53332690034775)) (node (node (lf 7896026205551422750854) (lf 1153061709118423230) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 7449600047) (lf 16107217008) (lf 7449600047) (lf 7449600047)) (lf 565315) (lf 15772475619)) (node (node (lf 14832607389) (lf 3293455) (lf 14832607389) (lf 14832607389)) (node (lf 1499191) (lf 15033573472) (lf 1499191) (lf 1499191)) (lf 1044945627757707400) (lf 132506789404901)) (node (node (lf 29140078370853) (lf 3375425) (lf 29140078370853) (lf 29140078370853)) (node (lf 9150418326558640242840) (lf 119858981978166) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 8855446076609906933904) (lf 1957999))))) (node (node (node (node (node (lf 286725) (lf 69826572574823) (lf 286725) (lf 286725)) (node (lf 95119098552483) (lf 3522881) (lf 95119098552483) (lf 95119098552483)) (node (lf 34638710399003) (lf 131953610063926) (lf 34638710399003) (lf 34638710399003)) (lf 1605780)) (node (node (lf 927837191354318982) (lf 9445818464106941382832) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 128105521225897) (lf 3539313) (lf 128105521225897) (lf 128105521225897)) (node (lf 96111964126363120197550110) (lf 136354743648356) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 69825498701911)) (node (node (lf 48930482233367) (lf 70927023841393) (lf 48930482233367) (lf 48930482233367)) (node (lf 16040468655) (lf 17046683653) (lf 16040468655) (lf 16040468655)) (lf 124258103099587) (lf 8634112179769926238370)) (node (node (lf 4228128799) (lf 3178773) (lf 4228128799) (lf 4228128799)) (node (lf 1396149973103861782) (lf 15704342545) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 7181393999) (lf 132506789404873))) (node (node (node (lf 1122437) (lf 140203907735783) (lf 1122437) (lf 1122437)) (node (lf 25841275035683) (lf 3244363) (lf 25841275035683) (lf 25841275035683)) (node (lf 9224227824150620029082) (lf 109964048269376) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 122060220711062)) (node (node (lf 10403094675) (lf 8121032761) (lf 10403094675) (lf 10403094675)) (node (lf 129204227498147) (lf 3506557) (lf 129204227498147) (lf 129204227498147)) (node (lf 140200551833775) (lf 139654620758136) (lf 140200551833775) (lf 140200551833775)) (lf 123710025162911)) (node (node (lf 101715094446217) (lf 70926621089857) (lf 101715094446217) (lf 101715094446217)) (node (lf 91880723694654925561987088) (lf 12885426183) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 56629748359235) (lf 1044961022799544484)) (node (node (lf 14966579351) (lf 3211553) (lf 14966579351) (lf 14966579351)) (node (lf 855785096552431766) (lf 117657945423896) (lf 855785096552431766) (lf 855785096552431766)) (lf 14832738501) (lf 9150634525732254580904))) (node (node (node (lf 110512261243017) (lf 9372026984762097385646) (lf 110512261243017) (lf 110512261243017)) (node (lf 127005338427555) (lf 3318163) (lf 127005338427555) (lf 127005338427555)) (node (lf 68723839311901) (lf 128656283091016) (lf 68723839311901) (lf 68723839311901)) (lf 1558297154291458074)) (node (node (lf 10537345173) (lf 8658067565) (lf 10537345173) (lf 10537345173)) (node (lf 3288703013) (lf 10200743941) (lf 3288703013) (lf 3288703013)) (lf 96718788228421268288176160) (lf 1843297)) (node (node (lf 120407060603027) (lf 1157564758318907584) (lf 120407060603027) (lf 120407060603027)) (node (lf 8855301943827363070096) (lf 16107044871) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 127007486173379) (lf 127008828350631)) (node (node (lf 123708011454623) (lf 3162411) (lf 123708011454623) (lf 123708011454623)) (node (lf 31339638497305) (lf 119858042454056) (lf 31339638497305) (lf 31339638497305)) (lf 14966989007) (lf 1126029664987136170))) (node (node (node (lf 1679533) (lf 132507192107241) (lf 1679533) (lf 1679533)) (node (lf 89464347826477860678582308) (lf 3506535) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 35738356244535) (lf 126458467762266) (lf 35738356244535) (lf 35738356244535)) (lf 68725987057693)) (node (node (lf 100615985504407) (lf 141304358985951) (lf 100615985504407) (lf 100615985504407)) (node (lf 15906349229) (lf 14630469637) (lf 15906349229) (lf 15906349229)) (lf 141300197728417) (lf 141302345474209)) (node (node (lf 4093878293) (lf 3383707) (lf 4093878293) (lf 4093878293)) (node (lf 101716973740181) (lf 12482723857) (lf 101716973740181) (lf 101716973740181)) (lf 99135754527527676485877768) (lf 66527500754985)) (node (node (lf 12013838499) (lf 3506487) (lf 12013838499) (lf 12013838499)) (node (lf 106115288703145) (lf 125356405981236) (lf 106115288703145) (lf 106115288703145)) (lf 101553901350691461298487312) (lf 132507057873101)))) (node (node (node (node (lf 1204359) (lf 69826572574767) (lf 1204359) (lf 1204359)) (node (lf 125905692565667) (lf 3342661) (lf 125905692565667) (lf 125905692565667)) (node (lf 1414164371814563866) (lf 105565599039546) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 52232775720983)) (node (node (lf 401425) (lf 1859763) (lf 401425) (lf 401425)) (node (lf 8560118005452542083208) (lf 3424633) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 106115691405471) (lf 131956831289446) (lf 106115691405471) (lf 106115691405471)) (lf 69825364451415)) (node (node (lf 84626873552489231146975240) (lf 70927023808609) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12819226791) (lf 1105937) (lf 12819226791) (lf 12819226791)) (lf 11953940561512599404548) (lf 13134568226422339960868)) (node (node (lf 4228112407) (lf 3227927) (lf 4228112407) (lf 4228112407)) (node (lf 105015777091763) (lf 16643981329) (lf 105015777091763) (lf 105015777091763)) (lf 1679437) (lf 136905372803301))) (node (node (node (lf 1105927) (lf 140203907735727) (lf 1105927) (lf 1105927)) (node (lf 56628003282983) (lf 3342673) (lf 56628003282983) (lf 56628003282983)) (node (lf 1548349) (lf 125357211287616) (lf 1548349) (lf 1548349)) (lf 53332287348761)) (node (node (lf 12013756563) (lf 17181909224) (lf 12013756563) (lf 12013756563)) (node (lf 129205167055019) (lf 3408255) (lf 129205167055019) (lf 129205167055019)) (lf 9371810785588751548574) (lf 140202699612375)) (node (node (lf 828746454143238280) (lf 141304358969569) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106114751783085) (lf 14362001415) (lf 106114751783085) (lf 106114751783085)) (lf 56630687883331) (lf 61029808136231)) (node (node (lf 35736342749209) (lf 3178789) (lf 35736342749209) (lf 35736342749209)) (node (lf 31339772813353) (lf 126454038577176) (lf 31339772813353) (lf 31339772813353)) (lf 1695823) (lf 7449976939))) (node (node (node (lf 237585) (lf 70926084202605) (lf 237585) (lf 237585)) (node (lf 8486285992611741450374) (lf 3473761) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115557187757) (lf 139651399532616) (lf 106115557187757) (lf 106115557187757)) (lf 138003676356763)) (node (node (lf 1237015) (lf 8389500989) (lf 1237015) (lf 1237015)) (node (lf 7315234853) (lf 12080021509) (lf 7315234853) (lf 7315234853)) (lf 141300197744829) (lf 53332287299617)) (node (node (lf 120409073901723) (lf 3195139) (lf 120409073901723) (lf 120409073901723)) (node (lf 12148170899) (lf 1015815) (lf 12148170899) (lf 12148170899)) (lf 8486430125394151096454) (lf 1044962122311188646)) (node (node (lf 123708011454617) (lf 3440943) (lf 123708011454617) (lf 123708011454617)) (node (lf 66524816023577) (lf 128654135607336) (lf 66524816023577) (lf 66524816023577)) (lf 16040845519) (lf 68727060930667))) (node (node (node (lf 647185) (lf 132507192074417) (lf 647185) (lf 647185)) (node (lf 89464347826477860678565896) (lf 3441003) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 35738356211759) (lf 14630748250) (lf 35738356211759) (lf 35738356211759)) (lf 123709890977949)) (node (node (lf 118208171532435) (lf 141304358756543) (lf 118208171532435) (lf 118208171532435)) (node (lf 3288719399) (lf 15301640197) (lf 3288719399) (lf 3288719399)) (lf 9445602264933595545776) (lf 9445746397716005126304)) (node (node (lf 12684861595) (lf 3244301) (lf 12684861595) (lf 12684861595)) (node (lf 101716973625493) (lf 13422362641) (lf 101716973625493) (lf 101716973625493)) (lf 128107132035271) (lf 62129454227497)) (node (node (lf 15235080355) (lf 3440955) (lf 15235080355) (lf 15235080355)) (node (lf 136901614280873) (lf 136351522422836) (lf 136901614280873) (lf 136901614280873)) (lf 123709085556937) (lf 132507057823949)))) (node (node (node (node (lf 1597587) (lf 69826438324271) (lf 1597587) (lf 1597587)) (node (lf 125906229469349) (lf 3375433) (lf 125906229469349) (lf 125906229469349)) (node (lf 138001528627387) (lf 123157785346106) (lf 138001528627387) (lf 138001528627387)) (lf 1540282755513507862)) (node (node (lf 1450129) (lf 991285) (lf 1450129) (lf 1450129)) (node (lf 58827831877675) (lf 3539321) (lf 58827831877675) (lf 58827831877675)) (node (lf 140200686117047) (lf 131957099724906) (lf 140200686117047) (lf 140200686117047)) (lf 69825364418639)) (node (node (lf 84628054252200188107210760) (lf 70927023611969) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1450033) (lf 11274616839) (lf 1450033) (lf 1450033)) (lf 15369543875) (lf 130307497681093)) (node (node (lf 10805829787) (lf 3473689) (lf 10805829787) (lf 10805829787)) (node (lf 105015777091735) (lf 17046683665) (lf 105015777091735) (lf 105015777091735)) (lf 893005) (lf 136904835899561))) (node (node (node (lf 581639) (lf 140203773485263) (lf 581639) (lf 581639)) (node (lf 88859811084653856798556166) (lf 3473751) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 68723839311931) (lf 136352327729216) (lf 68723839311931) (lf 68723839311931)) (lf 66526963769417)) (node (node (lf 10182836931262867980292) (lf 140754200363192) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1053944579064430763) (lf 3539327) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1581121) (lf 140202699579599)) (node (node (lf 17044376608787) (lf 141304358772929) (lf 17044376608787) (lf 17044376608787)) (node (lf 106114751766697) (lf 15033171975) (lf 106114751766697) (lf 106114751766697)) (lf 98531217821735768159698950) (lf 13208364209916567142438)) (node (node (lf 53328528777241) (lf 3227943) (lf 53328528777241) (lf 53328528777241)) (node (lf 35737953558553) (lf 10201563160) (lf 35737953558553) (lf 35737953558553)) (lf 7449747535) (lf 1630363545496281130))) (node (node (node (lf 368669) (lf 62129722499121) (lf 368669) (lf 368669)) (node (lf 22542605918217) (lf 3375461) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115557138605) (lf 126458199326806) (lf 106115557138605) (lf 106115557138605)) (lf 137453719216282)) (node (node (lf 30238650343447) (lf 2089087) (lf 30238650343447) (lf 30238650343447)) (node (lf 11611234469) (lf 12482723845) (lf 11611234469) (lf 11611234469)) (lf 106115691323553) (lf 106390194929471083827036192)) (node (node (lf 981886983952629915) (lf 3293443) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12550824099) (lf 10200743953) (lf 12550824099) (lf 12550824099)) (lf 1646665) (lf 62129454243941)) (node (node (lf 8265006124671624741008) (lf 3309873) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 101717107974297) (lf 139649252048936) (lf 101717107974297) (lf 101717107974297)) (lf 62127843434569) (lf 68726792478797))) (node (node (node (lf 1433745) (lf 141303419347153) (lf 1433745) (lf 1433745)) (node (lf 128104447402149) (lf 3309935) (lf 128104447402149) (lf 128104447402149)) (node (lf 69823350956063) (lf 128657893703776) (lf 69823350956063) (lf 69823350956063)) (lf 15101304989)) (node (node (lf 7895918115861830975622) (lf 140203773386943) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4228243499) (lf 15704342533) (lf 4228243499) (lf 4228243499)) (lf 9445602263833815416992) (lf 15772459235)) (node (node (lf 14832378013) (lf 3211535) (lf 14832378013) (lf 14832378013)) (node (lf 828761849185206420) (lf 14630469649) (lf 828761849185206420) (lf 828761849185206420)) (lf 1044949476249747652) (lf 66528037642281)) (node (node (lf 1351717) (lf 3277119) (lf 1351717) (lf 1351717)) (node (lf 136901614182553) (lf 105565330604086) (lf 136901614182553) (lf 136901614182553)) (lf 8265082710607389065360) (lf 1080994218401956012)))) (node (node (node (node (lf 73733) (lf 132507192090855) (lf 73733) (lf 73733)) (node (lf 8412526037914533249156) (lf 3490121) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 105015911211163) (lf 131953878499386) (lf 105015911211163) (lf 105015911211163)) (lf 122609976533143)) (node (node (lf 1812111379) (lf 2039929) (lf 1812111379) (lf 1812111379)) (node (lf 96218878664867) (lf 3391869) (lf 96218878664867) (lf 96218878664867)) (node (lf 105015911309471) (lf 136355548954736) (lf 105015911309471) (lf 105015911309471)) (lf 140202833862875)) (node (node (lf 101715094462613) (lf 70926889525345) (lf 101715094462613) (lf 101715094462613)) (node (lf 35737416605737) (lf 12214255623) (lf 35737416605737) (lf 35737416605737)) (lf 15369609413) (lf 128108474179749)) (node (node (lf 10671579287) (lf 3408159) (lf 10671579287) (lf 10671579287)) (node (lf 105015642742935) (lf 100065759117336) (lf 105015642742935) (lf 105015642742935)) (lf 7315497029) (lf 136904835670185))) (node (node (node (lf 1630343) (lf 9372026984762366017742) (lf 1630343) (lf 1630343)) (node (lf 100617059377319) (lf 3391835) (lf 100617059377319) (lf 100617059377319)) (node (lf 35738221977645) (lf 119860189937736) (lf 35738221977645) (lf 35738221977645)) (lf 1794139)) (node (node (lf 99516339626131) (lf 16846250203) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288703019) (lf 139269) (lf 3288703019) (lf 3288703019)) (lf 35738221944865) (lf 9371954918371161194654)) (node (node (lf 50031738707987) (lf 141303419248833) (lf 50031738707987) (lf 50031738707987)) (node (lf 7084346957107568115856) (lf 15435874311) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 118211393167559) (lf 128108608643239)) (node (node (lf 87046200935750735069642768) (lf 3424553) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 66524279136281) (lf 102265856147496) (lf 66524279136281) (lf 66524279136281)) (lf 6375989319) (lf 1126030764565946594))) (node (node (node (lf 1417361) (lf 111225344864161882050265136) (lf 1417361) (lf 1417361)) (node (lf 31338833174537) (lf 3359079) (lf 31338833174537) (lf 31338833174537)) (node (lf 864795044787617948) (lf 14362312790) (lf 864795044787617948) (lf 864795044787617948)) (lf 68725987057755)) (node (node (lf 47832447049751) (lf 14093889002892771967038) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685025453) (lf 13422362629) (lf 12685025453) (lf 12685025453)) (lf 106115557171361) (lf 123710025212065)) (node (node (lf 4093878299) (lf 3449251) (lf 4093878299) (lf 4093878299)) (node (lf 33538661720085) (lf 12080021521) (lf 33538661720085) (lf 33538661720085)) (lf 99135754527527676485877828) (lf 66528037642343)) (node (node (lf 2886000675) (lf 3359031) (lf 2886000675) (lf 2886000675)) (node (lf 136902151184567) (lf 109963242962996) (lf 136902151184567) (lf 136902151184567)) (lf 62128917192781) (lf 62129722662957))) (node (node (node (lf 1695879) (lf 9445818464107210014928) (lf 1695879) (lf 1695879)) (node (lf 128104447402121) (lf 3441009) (lf 128104447402121) (lf 128104447402121)) (node (lf 69823216705583) (lf 139653010145376) (lf 69823216705583) (lf 69823216705583)) (lf 53332690034767)) (node (node (lf 1253401) (lf 1153061708313116862) (lf 1253401) (lf 1253401)) (node (lf 91277957943850287122169894) (lf 16643981317) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 581699) (lf 15504007363)) (node (node (lf 8117414157133615939732) (lf 3326223) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 31339772698647) (lf 15301640209) (lf 31339772698647) (lf 31339772698647)) (lf 1044949476249747592) (lf 136904835916005)) (node (node (lf 55528357437477) (lf 3408193) (lf 55528357437477) (lf 55528357437477)) (node (lf 9150449853405433495704) (lf 123157516910646) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 8855446076609772716176) (lf 62129856929895))))) (node (node (node (node (node (lf 548869) (lf 62129856897103) (lf 548869) (lf 548869)) (node (lf 99517145063587) (lf 3547567) (lf 99517145063587) (lf 99517145063587)) (node (lf 1414164371881812010) (lf 136351656640566) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 14765555860)) (node (node (lf 1187857) (lf 9445818463007429755056) (lf 1187857) (lf 1187857)) (node (lf 6789194545579406164104) (lf 3252619) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 96114251527134608588390430) (lf 15301836900) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 69825498701903)) (node (node (lf 48929945346057) (lf 70927023841377) (lf 48929945346057) (lf 48929945346057)) (node (lf 11745452199) (lf 17046741118) (lf 11745452199) (lf 11745452199)) (lf 1613893) (lf 1876069)) (node (node (lf 6375612447) (lf 3195157) (lf 6375612447) (lf 6375612447)) (node (lf 1396146674501730326) (lf 15704662122) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 7181393987) (lf 132506789404841))) (node (node (node (lf 1220741) (lf 132507192058063) (lf 1220741) (lf 1220741)) (node (lf 30239321546787) (lf 3342667) (lf 30239321546787) (lf 30239321546787)) (node (lf 9224227824150619963546) (lf 117660629778496) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 122060220711062)) (node (node (lf 12013707411) (lf 8120901689) (lf 12013707411) (lf 12013707411)) (node (lf 129205167038635) (lf 3539325) (lf 129205167038635) (lf 129205167038635)) (node (lf 140200551833759) (lf 17046683772) (lf 140200551833759) (lf 140200551833759)) (lf 140202833862863)) (node (node (lf 6789122479188201341064) (lf 70926620958785) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 91882494582086001678942224) (lf 12886007872) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 47834058006599) (lf 1062975421309026468)) (node (node (lf 14966841503) (lf 3277089) (lf 14966841503) (lf 14966841503)) (node (lf 855784546461073558) (lf 119856968712216) (lf 855784546461073558) (lf 855784546461073558)) (lf 15906480325) (lf 9150666052579047833768))) (node (node (node (lf 6198790635083801870468) (lf 9372022478413690945710) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005875298467) (lf 3375457) (lf 127005875298467) (lf 127005875298467)) (node (lf 95507501207548606221221916) (lf 131954818023496) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 138003676373211)) (node (node (lf 12147957909) (lf 8658067549) (lf 12147957909) (lf 12147957909)) (node (lf 4094042157) (lf 10201636888) (lf 4094042157) (lf 4094042157)) (lf 96718788228421268019740704) (lf 53332690051161)) (node (node (lf 120409073885339) (lf 1157561459784024256) (lf 120409073885339) (lf 120409073885339)) (node (lf 12282405043) (lf 16107233392) (lf 12282405043) (lf 12282405043)) (lf 127008023044291) (lf 131407143297191)) (node (node (lf 106113677893785) (lf 3195179) (lf 106113677893785) (lf 106113677893785)) (node (lf 66524279119913) (lf 123156577386536) (lf 66524279119913) (lf 66524279119913)) (lf 16040730831) (lf 1126030764498763946))) (node (node (node (lf 918828892453732484) (lf 141303419363565) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 89464347790445215167578120) (lf 3539303) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 35738356244527) (lf 128657491050586) (lf 35738356244527) (lf 35738356244527)) (lf 12839366271999406604316)) (node (node (lf 118208171548823) (lf 141304358985919) (lf 118208171548823) (lf 118208171548823)) (node (lf 8707709976289488486564) (lf 14630821978) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 106115288670369) (lf 1153045214564942032)) (node (node (lf 6241361941) (lf 3227913) (lf 6241361941) (lf 6241361941)) (node (lf 103915996995733) (lf 12483436602) (lf 103915996995733) (lf 103915996995733)) (lf 99135754527527676485861384) (lf 57731273269289)) (node (node (lf 15235063971) (lf 3522871) (lf 15235063971) (lf 15235063971)) (node (lf 106115288703129) (lf 126455917625396) (lf 106115288703129) (lf 106115288703129)) (lf 123709085573321) (lf 132507057873069)))) (node (node (node (node (lf 1335431) (lf 69826438324327) (lf 1335431) (lf 1335431)) (node (lf 125906229436579) (lf 3162439) (lf 125906229436579) (lf 125906229436579)) (node (lf 105016045559987) (lf 109963645616186) (lf 105016045559987) (lf 105016045559987)) (lf 52232641372183)) (node (node (lf 663569) (lf 16779067570) (lf 663569) (lf 663569)) (node (lf 8560118009301034123400) (lf 3449251) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 140200686117051) (lf 136354877866086) (lf 140200686117051) (lf 140200686117051)) (lf 52232909938719)) (node (node (lf 84628054144109948558278664) (lf 70927023808577) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 16040452263) (lf 1187975) (lf 16040452263) (lf 16040452263)) (lf 13490495683) (lf 130307766132963)) (node (node (lf 6375596055) (lf 3375385) (lf 6375596055) (lf 6375596055)) (node (lf 101717107957927) (lf 16644186232) (lf 101717107957927) (lf 101717107957927)) (lf 663629) (lf 132506789388489))) (node (node (node (lf 73735) (lf 140203773485287) (lf 73735) (lf 73735)) (node (lf 56628540153895) (lf 3359063) (lf 56628540153895) (lf 56628540153895)) (node (lf 35738222026805) (lf 126456722931776) (lf 35738222026805) (lf 35738222026805)) (lf 66526426882121)) (node (node (lf 801725406134829203) (lf 140754200363192) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 129205167022243) (lf 3441023) (lf 129205167022243) (lf 129205167022243)) (lf 9371810785588751483038) (lf 122610245099679)) (node (node (lf 828750302635278472) (lf 141304358969537) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 132503030849709) (lf 14362402902) (lf 132503030849709) (lf 132503030849709)) (lf 56630687948871) (lf 1612349146718330950)) (node (node (lf 53328528793625) (lf 3195173) (lf 53328528793625) (lf 53328528793625)) (node (lf 31339772813337) (lf 128653061865496) (lf 31339772813337) (lf 31339772813337)) (lf 663631) (lf 61030211084331))) (node (node (node (lf 368657) (lf 62129856946225) (lf 368657) (lf 368657)) (node (lf 8486322024707362447494) (lf 3490145) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 106115557187741) (lf 119861129461846) (lf 106115557187741) (lf 106115557187741)) (lf 137453853442267)) (node (node (lf 17044108140563) (lf 8389369917) (lf 17044108140563) (lf 17044108140563)) (node (lf 7315365933) (lf 12080685108) (lf 7315365933) (lf 7315365933)) (lf 106115691389105) (lf 106390194929471084095537232)) (node (node (lf 120409073868947) (lf 3219847) (lf 120409073868947) (lf 120409073868947)) (node (lf 12550856883) (lf 1106044) (lf 12550856883) (lf 12550856883)) (lf 8486466154191170060422) (lf 1071984270166769830)) (node (node (lf 7084274890716363292816) (lf 3522863) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 66524279021593) (lf 131952670539816) (lf 66524279021593) (lf 66524279021593)) (lf 1071978771065200838) (lf 62129722712141))) (node (node (node (lf 385055) (lf 141303419363505) (lf 385055) (lf 385055)) (node (lf 97318121824421) (lf 3457387) (lf 97318121824421) (lf 97318121824421)) (node (lf 35738356211743) (lf 139652607492186) (lf 35738356211743) (lf 35738356211743)) (lf 14832853197)) (node (node (lf 118209782145171) (lf 140204578824415) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228259887) (lf 15301910628) (lf 4228259887) (lf 4228259887)) (lf 9445602264933595545760) (lf 1153045214564843680)) (node (node (lf 14832345243) (lf 3260685) (lf 14832345243) (lf 14832345243)) (node (lf 103915996881045) (lf 13422960712) (lf 103915996881045) (lf 103915996881045)) (lf 128106595147913) (lf 66527500738633)) (node (node (lf 12013887651) (lf 3473723) (lf 12013887651) (lf 12013887651)) (node (lf 136901614280857) (lf 12080611380) (lf 136901614280857) (lf 136901614280857)) (lf 132505178579145) (lf 132507057823917)))) (node (node (node (node (lf 1597603) (lf 69826438291535) (lf 1597603) (lf 1597603)) (node (lf 125906229502117) (lf 3408201) (lf 125906229502117) (lf 125906229502117)) (node (lf 103916399648923) (lf 125356808634426) (lf 103916399648923) (lf 103916399648923)) (lf 1540279456911376406)) (node (node (lf 1712273) (lf 1024101) (lf 1712273) (lf 1712273)) (node (lf 58827831894059) (lf 3187075) (lf 58827831894059) (lf 58827831894059)) (node (lf 140200686117039) (lf 136355146301546) (lf 140200686117039) (lf 140200686117039)) (lf 69825364418591)) (node (node (lf 84628054252200188107194376) (lf 70926889590897) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 35737416622121) (lf 11275395112) (lf 35737416622121) (lf 35737416622121)) (lf 13758963909) (lf 125909316706469)) (node (node (lf 10805829783) (lf 3490073) (lf 10805829783) (lf 10805829783)) (node (lf 101717107859607) (lf 17046839422) (lf 101717107859607) (lf 101717107859607)) (lf 5436448837) (lf 128108474212521))) (node (node (node (lf 1122439) (lf 140203773485231) (lf 1122439) (lf 1122439)) (node (lf 88859811120685952352403462) (lf 3490135) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 68723570860085) (lf 12885917760) (lf 68723570860085) (lf 68723570860085)) (lf 53332287234073)) (node (node (lf 10182836931263069331460) (lf 17114816747) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1053944578930204834) (lf 57349) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 35738356260913) (lf 140202699579551)) (node (node (lf 32437673631771) (lf 141303956250849) (lf 32437673631771) (lf 32437673631771)) (node (lf 132503030833321) (lf 15033491552) (lf 132503030833321) (lf 132503030833321)) (lf 113812943986883) (lf 1612349146650951718)) (node (node (lf 53330676293661) (lf 3309863) (lf 53330676293661) (lf 53330676293661)) (node (lf 66524816023607) (lf 139648178307096) (lf 66524816023607) (lf 66524816023607)) (lf 647239) (lf 138004750246123))) (node (node (node (lf 630813) (lf 62129454063665) (lf 630813) (lf 630813)) (node (lf 31339370061863) (lf 3391845) (lf 31339370061863) (lf 31339370061863)) (node (lf 106115557138589) (lf 128657222615126) (lf 106115557138589) (lf 106115557138589)) (lf 137453853434010)) (node (node (lf 47830836387863) (lf 1720445434923434078) (lf 47830836387863) (lf 47830836387863)) (node (lf 12684992683) (lf 12483338298) (lf 12684992683) (lf 12684992683)) (lf 141300197744817) (lf 106390194929469984315408416)) (node (node (lf 1286173) (lf 3326211) (lf 1286173) (lf 1286173)) (node (lf 12550824083) (lf 10201735192) (lf 12550824083) (lf 12550824083)) (lf 48933703852103) (lf 66527500755045)) (node (node (lf 1335331) (lf 3375413) (lf 1335331) (lf 1335331)) (node (lf 136901614297269) (lf 100067638165556) (lf 136901614297269) (lf 136901614297269)) (lf 62128917192783) (lf 68726792478765))) (node (node (node (lf 1695889) (lf 141303419314385) (lf 1695889) (lf 1695889)) (node (lf 101716705222823) (lf 3342703) (lf 101716705222823) (lf 101716705222823)) (node (lf 34638576148527) (lf 131956428636256) (lf 34638576148527) (lf 34638576148527)) (lf 1008927827197264028)) (node (node (lf 7896026202252887867526) (lf 1153061709118554334) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4228243495) (lf 15704563818) (lf 4228243495) (lf 4228243495)) (lf 1597507) (lf 15369789635)) (node (node (lf 12684861589) (lf 3244303) (lf 12684861589) (lf 12684861589)) (node (lf 846776247694688404) (lf 14630920282) (lf 846776247694688404) (lf 846776247694688404)) (lf 936859236700815496) (lf 62129453998121)) (node (node (lf 24741763391523) (lf 3309887) (lf 24741763391523) (lf 24741763391523)) (node (lf 7084382990303170461848) (lf 109963377180726) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 8855378520966094717072) (lf 1067481769849749676)))) (node (node (node (node (lf 172037) (lf 140203907735787) (lf 172037) (lf 172037)) (node (lf 8412526040113556504708) (lf 3539273) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 138001528610971) (lf 136351925076026) (lf 138001528610971) (lf 138001528610971)) (lf 14899929286)) (node (node (lf 1812127763) (lf 8658034793) (lf 1812127763) (lf 1812127763)) (node (lf 102816082665643) (lf 3416479) (lf 102816082665643) (lf 102816082665643)) (node (lf 140200551866551) (lf 16107143280) (lf 140200551866551) (lf 140200551866551)) (lf 123710025195679)) (node (node (lf 101715631349911) (lf 70926889525313) (lf 101715631349911) (lf 101715631349911)) (node (lf 62125695672361) (lf 12214919222) (lf 62125695672361) (lf 62125695672361)) (lf 8412634141899923931268) (lf 130307497435301)) (node (node (lf 12819095707) (lf 3440927) (lf 12819095707) (lf 12819095707)) (node (lf 855785096552530086) (lf 102264782405656) (lf 855785096552530086) (lf 855785096552530086)) (lf 14027432133) (lf 9150666052579048063176))) (node (node (node (lf 1122313) (lf 9372026984762366017710) (lf 1122313) (lf 1122313)) (node (lf 127005338443943) (lf 3440987) (lf 127005338443943) (lf 127005338443943)) (node (lf 35738221977629) (lf 123158724870216) (lf 35738221977629) (lf 35738221977629)) (lf 6376104027)) (node (node (lf 10537312403) (lf 16846250171) (lf 10537312403) (lf 10537312403)) (node (lf 3020251173) (lf 1187845) (lf 3020251173) (lf 3020251173)) (lf 96716463925156082222497824) (lf 9371954918371161129118)) (node (node (lf 87421711769747) (lf 1157564758855909600) (lf 87421711769747) (lf 87421711769747)) (node (lf 8855234388183685070992) (lf 15436144742) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 127007486189767) (lf 131407277777095)) (node (node (lf 87046201075363972919820304) (lf 3457321) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 35737953542185) (lf 105564391079976) (lf 35737953542185) (lf 35737953542185)) (lf 7449731143) (lf 9224444023324234498218))) (node (node (node (lf 1679505) (lf 111225898279995991998988336) (lf 1679505) (lf 1679505)) (node (lf 57728185999399) (lf 3408231) (lf 57728185999399) (lf 57728185999399)) (node (lf 851282596235411612) (lf 139652339056726) (lf 851282596235411612) (lf 851282596235411612)) (lf 53332555816989)) (node (node (lf 84023517546408279781031942) (lf 14093889002892771967038) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 15906250925) (lf 13422862408) (lf 15906250925) (lf 15906250925)) (lf 141300197728441) (lf 141302345490641)) (node (node (lf 2214830101) (lf 3482023) (lf 2214830101) (lf 2214830101)) (node (lf 3557072917) (lf 12080783412) (lf 3557072917) (lf 3557072917)) (lf 99135164195684672269221896) (lf 62129454243913)) (node (node (lf 1306066984232058915) (lf 3408183) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 101717107875993) (lf 117659824472116) (lf 101717107875993) (lf 101717107875993)) (lf 62128917192777) (lf 68727060930605))) (node (node (node (lf 1433759) (lf 9445818464107210014896) (lf 1433759) (lf 1433759)) (node (lf 101716168319113) (lf 3457393) (lf 101716168319113) (lf 101716168319113)) (node (lf 69823216705567) (lf 126459138850916) (lf 69823216705567) (lf 69823216705567)) (lf 69825498701915)) (node (node (lf 18143619768341) (lf 1148555359906676926) (lf 18143619768341) (lf 18143619768341)) (node (lf 11879702699) (lf 16644087928) (lf 11879702699) (lf 11879702699)) (lf 13356277955) (lf 15504007331)) (node (node (lf 1302559) (lf 3358995) (lf 1302559) (lf 1302559)) (node (lf 34638307581975) (lf 15302008932) (lf 34638307581975) (lf 34638307581975)) (lf 1044949476249731208) (lf 128108608659657)) (node (node (lf 55528894308389) (lf 3440961) (lf 55528894308389) (lf 55528894308389)) (node (lf 9150449853405299277976) (lf 125356540198966) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 14832672917) (lf 69826572574827))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 62129856897071) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125905424130211) (lf 3178821) (lf 125905424130211) (lf 125905424130211)) (node (lf 1414164371881811994) (lf 12214829110) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 14765555860)) (node (node (lf 139273) (lf 2056419) (lf 139273) (lf 139273)) (node (lf 8560118009301034123428) (lf 3375481) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 106115691405495) (lf 139653278580836) (lf 106115691405495) (lf 106115691405495)) (lf 69825498701855)) (node (node (lf 48932092846103) (lf 70927023841345) (lf 48932092846103) (lf 48932092846103)) (node (lf 12819226795) (lf 139271) (lf 12819226795) (lf 12819226795)) (lf 55530236715075) (lf 7315693605)) (node (node (lf 2080595991) (lf 3227925) (lf 2080595991) (lf 2080595991)) (node (lf 11437260579666835849238) (lf 16107044881) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 1486237360290627650) (lf 136904835915977))) (node (node (node (lf 1351813) (lf 132507192058031) (lf 1351813) (lf 1351813)) (node (lf 56627600613411) (lf 3178833) (lf 56627600613411) (lf 56627600613411)) (node (lf 9224218816401005428890) (lf 119859653066816) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 53332287348809)) (node (node (lf 10403111059) (lf 13872528070709319761976) (lf 10403111059) (lf 10403111059)) (node (lf 102816082649251) (lf 3359103) (lf 102816082649251) (lf 102816082649251)) (lf 7084410014100092207262) (lf 140202833862815)) (node (node (lf 720660063086346376) (lf 70926084087873) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 91882494649641645491191824) (lf 13422362631) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 56630151028807) (lf 1062977070777794724)) (node (node (lf 8191210140627843104918) (lf 3359011) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1515577) (lf 123155503644696) (lf 1515577) (lf 1515577)) (lf 15906611405) (lf 9150666052578913616040))) (node (node (node (lf 7379382255801213173892) (lf 1974385) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127005875364007) (lf 3408225) (lf 127005875364007) (lf 127005875364007)) (node (lf 95509714816837451367415836) (lf 136352864600136) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 122610379350171)) (node (node (lf 12147990677) (lf 8658067517) (lf 12147990677) (lf 12147990677)) (node (lf 7315267629) (lf 11274616837) (lf 7315267629) (lf 7315267629)) (lf 96718788228420168508112928) (lf 53332690051105)) (node (node (lf 102815008776339) (lf 3162371) (lf 102815008776339) (lf 102815008776339)) (node (lf 12550840499) (lf 16643981319) (lf 12550840499) (lf 12550840499)) (lf 127008023109831) (lf 1071984270166999238)) (node (node (lf 123705863938201) (lf 3309867) (lf 123705863938201) (lf 123705863938201)) (node (lf 35737953443865) (lf 125355600674856) (lf 35737953443865) (lf 35737953443865)) (lf 14966972615) (lf 1941613))) (node (node (node (lf 253969) (lf 141303419363561) (lf 253969) (lf 253969)) (node (lf 89464347826474012186542088) (lf 3359083) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 35738356244511) (lf 131956025983066) (lf 35738356244511) (lf 35738356244511)) (lf 15101305051)) (node (node (lf 118209782161559) (lf 141304358887647) (lf 118209782161559) (lf 118209782161559)) (node (lf 1433647) (lf 15033171973) (lf 1433647) (lf 1433647)) (lf 141300197630113) (lf 1013431976714698912)) (node (node (lf 10805813403) (lf 3178765) (lf 10805813403) (lf 10805813403)) (node (lf 99517816152213) (lf 12885426193) (lf 99517816152213) (lf 99517816152213)) (lf 128106595147973) (lf 66528037642341)) (node (node (lf 11476983971) (lf 3359035) (lf 11476983971) (lf 11476983971)) (node (lf 136902151184565) (lf 128654940913716) (lf 136902151184565) (lf 136902151184565)) (lf 132505178595529) (lf 130307900350669)))) (node (node (node (node (lf 1597575) (lf 61030076833839) (lf 1597575) (lf 1597575)) (node (lf 99517413531813) (lf 3227975) (lf 99517413531813) (lf 99517413531813)) (node (lf 105016045559979) (lf 117660227125306) (lf 105016045559979) (lf 105016045559979)) (lf 1540282755513507910)) (node (node (lf 1187977) (lf 1024121) (lf 1187977) (lf 1187977)) (node (lf 8560118009301034107016) (lf 3473785) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 106115691372719) (lf 15436054630) (lf 106115691372719) (lf 106115691372719)) (lf 69825364451407)) (node (node (lf 84628054252200188107210772) (lf 70927023743073) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16040583343) (lf 10200743943) (lf 16040583343) (lf 16040583343)) (lf 125907571876035) (lf 128108474425541)) (node (node (lf 6375858207) (lf 3408153) (lf 6375858207) (lf 6375858207)) (node (lf 101717107957911) (lf 1015825) (lf 101717107957911) (lf 101717107957911)) (lf 630853) (lf 132506789388457))) (node (node (node (lf 188423) (lf 131407411994831) (lf 188423) (lf 188423)) (node (lf 56628540137507) (lf 3408215) (lf 56628540137507) (lf 56628540137507)) (node (lf 35738222026797) (lf 128655746220096) (lf 35738222026797) (lf 35738222026797)) (lf 48934106505241)) (node (node (lf 1220629) (lf 17181909176) (lf 1220629) (lf 1220629)) (node (lf 837765199746654370) (lf 3473791) (lf 837765199746654370) (lf 837765199746654370)) (lf 9371810785588483047582) (lf 140202699612367)) (node (node (lf 828750302635262088) (lf 141304358904033) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 106114751783081) (lf 14630469639) (lf 106114751783081) (lf 106114751783081)) (lf 98530627489893313900199942) (lf 1612349146718330918)) (node (node (lf 53330676293663) (lf 3227941) (lf 53330676293663) (lf 53330676293663)) (node (lf 66524279136309) (lf 131951596797976) (lf 66524279136309) (lf 66524279136309)) (lf 5436465223) (lf 7315742763))) (node (node (node (lf 630801) (lf 70926084202577) (lf 630801) (lf 630801)) (node (lf 8486322024707295297670) (lf 3514795) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 103916399665325) (lf 123159664394326) (lf 103916399665325) (lf 103916399665325)) (lf 122060556427418)) (node (node (lf 30238247673875) (lf 68726792364093) (lf 30238247673875) (lf 30238247673875)) (node (lf 90673421238059478307651620) (lf 12214255621) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 106115691389089) (lf 106390194929471084095537184)) (node (node (lf 837756402579759250) (lf 3227907) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12282388643) (lf 17046683655) (lf 12282388643) (lf 12282388643)) (lf 8486466157489772093574) (lf 1071983720075411622)) (node (node (lf 8264866511433774596240) (lf 3178801) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 106115288719541) (lf 136350717116456) (lf 106115288719541) (lf 106115288719541)) (lf 1712209) (lf 62129722712109))) (node (node (node (lf 9961593105864873607174) (lf 141303419347177) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 101716168335525) (lf 3342701) (lf 101716168335525) (lf 101716168335525)) (node (lf 69823350956087) (lf 125359358771296) (lf 69823350956087) (lf 69823350956087)) (lf 14832853149)) (node (node (lf 118209782210711) (lf 140204578824383) (lf 118209782210711) (lf 118209782210711)) (node (lf 7449485359) (lf 15435874309) (lf 7449485359) (lf 7449485359)) (lf 9445602264933595480224) (lf 1153045214430625952)) (node (node (lf 10805813397) (lf 3326221) (lf 10805813397) (lf 10805813397)) (node (lf 846777897163571364) (lf 14362001425) (lf 846777897163571364) (lf 846777897163571364)) (lf 128107132035269) (lf 57731139051561)) (node (node (lf 15235113123) (lf 3506491) (lf 15235113123) (lf 15235113123)) (node (lf 136902151184553) (lf 139650057355316) (lf 136902151184553) (lf 136902151184553)) (lf 132506252353741) (lf 1080994218402152652)))) (node (node (node (node (lf 873787397950718084) (lf 110621361578709332567638062) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6641602578041397330052) (lf 3424585) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 105015911276715) (lf 126456320278586) (lf 105015911276715) (lf 105015911276715)) (lf 12617996333166656798742)) (node (node (lf 1204243) (lf 1024053) (lf 1204243) (lf 1204243)) (node (lf 58827831861283) (lf 3219847) (lf 58827831861283) (lf 58827831861283)) (node (lf 140200686117023) (lf 15704490090) (lf 140200686117023) (lf 140200686117023)) (lf 123710025195735)) (node (node (lf 88520954929301) (lf 70926889590881) (lf 88520954929301) (lf 88520954929301)) (node (lf 62125695688745) (lf 12080021511) (lf 62125695688745) (lf 62125695688745)) (lf 125907840344261) (lf 130307766132933)) (node (node (lf 12819112095) (lf 3522841) (lf 12819112095) (lf 12819112095)) (node (lf 105015642841255) (lf 92369177608216) (lf 105015642841255) (lf 105015642841255)) (lf 7315529805) (lf 136905372803273))) (node (node (node (lf 1237127) (lf 140203773452495) (lf 1237127) (lf 1237127)) (node (lf 100616656707747) (lf 3539287) (lf 100616656707747) (lf 100616656707747)) (node (lf 68723570860077) (lf 139650862661696) (lf 68723570860077) (lf 68723570860077)) (lf 66526963769369)) (node (node (lf 99516071190675) (lf 17114816731) (lf 99516071190675) (lf 99516071190675)) (node (lf 1053944579064422562) (lf 1105925) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 35738356260897) (lf 9371954918371161194702)) (node (node (lf 50031738724379) (lf 141303956250817) (lf 50031738724379) (lf 50031738724379)) (node (lf 132504104607917) (lf 15301640199) (lf 132504104607917) (lf 132504104607917)) (lf 118210990497987) (lf 131407277777123)) (node (node (lf 53330676293657) (lf 3375401) (lf 53330676293657) (lf 53330676293657)) (node (lf 31339772715033) (lf 98967321215016) (lf 31339772715033) (lf 31339772715033)) (lf 778319) (lf 131407546245291))) (node (node (node (lf 9887797121271134814212) (lf 111225898279995991999184976) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 26940786663433) (lf 3424613) (lf 26940786663433) (lf 26940786663433)) (node (lf 864795044787683500) (lf 131955757547606) (lf 864795044787683500) (lf 864795044787683500)) (lf 1810525)) (node (node (lf 47832447000599) (lf 1720445434923434046) (lf 47832447000599) (lf 47832447000599)) (node (lf 15906218155) (lf 12885426181) (lf 15906218155) (lf 15906218155)) (lf 141300197744801) (lf 123710025212113)) (node (node (lf 2214830107) (lf 3350935) (lf 2214830107) (lf 2214830107)) (node (lf 6863008549520194945170) (lf 11274616849) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 44535120453641) (lf 57731273498697)) (node (node (lf 2617548835) (lf 3391797) (lf 2617548835) (lf 2617548835)) (node (lf 106115288719529) (lf 102266661453876) (lf 106115288719529) (lf 106115288719529)) (lf 53331750395977) (lf 68727060930661))) (node (node (node (lf 1302663) (lf 141303419314353) (lf 1302663) (lf 1302663)) (node (lf 101716168335497) (lf 3375473) (lf 101716168335497) (lf 101716168335497)) (node (lf 34638576148511) (lf 136354475212896) (lf 34638576148511) (lf 34638576148511)) (lf 1826911)) (node (node (lf 7896026205551489900678) (lf 1153061709118554302) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 7449468967) (lf 16107044869) (lf 7449468967) (lf 7449468967)) (lf 4765294659) (lf 15369789603)) (node (node (lf 14832345237) (lf 3260687) (lf 14832345237) (lf 14832345237)) (node (lf 846777897163456660) (lf 15033171985) (lf 846777897163456660) (lf 846777897163456660)) (lf 8560226109437932765320) (lf 66527500509225)) (node (node (lf 29139809902627) (lf 3350935) (lf 29139809902627) (lf 29139809902627)) (node (lf 9150449853405433594024) (lf 117659958689846) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 8855446076609906966672) (lf 1080994217999302828)))) (node (node (node (node (lf 303109) (lf 132507192090831) (lf 303109) (lf 303109)) (node (lf 8412526040113757855876) (lf 3162443) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7010609527555859234970) (lf 12483264570) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 14899929238)) (node (node (lf 1234000593027235859) (lf 8658034777) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 129204361732267) (lf 3441021) (lf 129204361732267) (lf 129204361732267)) (node (lf 140200551866543) (lf 139654083887216) (lf 140200551866543) (lf 140200551866543)) (lf 123710025162959)) (node (node (lf 88520954912905) (lf 70926889394241) (lf 88520954912905) (lf 88520954912905)) (node (lf 62126769446957) (lf 12482723847) (lf 62126769446957) (lf 62126769446957)) (lf 1630279) (lf 1062977070778040516)) (node (node (lf 14966579355) (lf 3522847) (lf 14966579355) (lf 14966579355)) (node (lf 855785096552530070) (lf 105563317338136) (lf 855785096552530070) (lf 855785096552530070)) (lf 14832771277) (lf 9150666052579048063144))) (node (node (node (lf 40134926082057) (lf 8855513644349823500462) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005875314855) (lf 3490139) (lf 127005875314855) (lf 127005875314855)) (node (lf 68723839311925) (lf 125357748158536) (lf 68723839311925) (lf 68723839311925)) (lf 6241869851)) (node (node (lf 12147925139) (lf 16846119099) (lf 12147925139) (lf 12147925139)) (node (lf 4094009387) (lf 1089553) (lf 4094009387) (lf 4094009387)) (lf 96718788228421268288241712) (lf 9371954918370892693662)) (node (node (lf 120407194837147) (lf 1157564758855909568) (lf 120407194837147) (lf 120407194837147)) (node (lf 8855301943827497320592) (lf 15704342535) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 127008023060679) (lf 131407277777063)) (node (node (lf 106113677910173) (lf 3506473) (lf 106113677910173) (lf 106113677910173)) (node (lf 35737953542169) (lf 109962437656616) (lf 35737953542169) (lf 35737953542169)) (lf 7449862223) (lf 1071986469458690218))) (node (node (node (lf 1417373) (lf 111225898279995991730552880) (lf 1417373) (lf 1417373)) (node (lf 57727649128485) (lf 3424615) (lf 57727649128485) (lf 57727649128485)) (node (lf 864795044384964764) (lf 123159932829786) (lf 864795044384964764) (lf 864795044384964764)) (lf 68725718605853)) (node (node (lf 100615582834835) (lf 1720444884026638398) (lf 100615582834835) (lf 100615582834835)) (node (lf 12684992677) (lf 14362001413) (lf 12684992677) (lf 12684992677)) (lf 106115557105825) (lf 141302345490593)) (node (node (lf 4093911069) (lf 3514795) (lf 4093911069) (lf 4093911069)) (node (lf 11363464596172608667668) (lf 12214255633) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 99135754491495030974873608) (lf 62129454243881)) (node (node (lf 11208532131) (lf 3424567) (lf 11208532131) (lf 11208532131)) (node (lf 136901614297257) (lf 119858847760436) (lf 136901614297257) (lf 136901614297257)) (lf 101553310987325458780586000) (lf 110016382146554406048989228))) (node (node (node (lf 1695903) (lf 8892402629997261095088) (lf 1695903) (lf 1695903)) (node (lf 128105521160357) (lf 3482023) (lf 128105521160357) (lf 128105521160357)) (node (lf 69823216672815) (lf 128658162139236) (lf 69823216672815) (lf 69823216672815)) (lf 53332690034719)) (node (node (lf 18143619768329) (lf 2105473) (lf 18143619768329) (lf 18143619768329)) (node (lf 11879702695) (lf 1015813) (lf 11879702695) (lf 11879702695)) (lf 15235326147) (lf 15772442819)) (node (node (lf 2214846491) (lf 3391763) (lf 2214846491) (lf 2214846491)) (node (lf 11437260579666835849238) (lf 15435874321) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 6107537475) (lf 128108608659625)) (node (node (lf 88255274378863047984037892) (lf 3473729) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1531963) (lf 126456051843126) (lf 1531963) (lf 1531963)) (lf 1802436) (lf 62129856929871))))))
set_option maxRecDepth 524288 in
private def p1544199 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x3792714cd651ab9389e28c871e9c23124c6b94d459a8a3842698ce270a5234c45314e278ea2088411f879b15de2b6c29487309c4b200c3a9872e9c4714a43074e21912a2baa6d8c4871b61387e11f87489b9f1a0c46c460b81ae2b3c06586310c5618bc305810715f62b9c56d8e1d1b4a373a70ecda911562b2c3c88d1e9b9f23fc49c893512562b5c57f8af716062364553896313f21304262843f0642373c5654e1b8d66386641b88f49c2f14fc3a34e1591aa384e6a98a449c23007c00e801b022a0d7c700898e9b4b11846d24e0f8616020a706c95b1491382e32d86ce9c131e044554e078a3e1cb26eccdd91b4938160d2861e8b6716cc46a4daf803e006c3a8879b1b5d380e1f388ae9b8b22ac457879107ce3712700ca9d13ad37fe45f86529bfb1a5c30f4dfb8a3e15826fcc8af11560f9c1f78acb158e08b4577877b1a3d37766b5862115ce14fc6ee4a55953a29526b8c01f003622bc45583ef0ea235c45634df7999e26da6e9c6210a7e2bbc1168ac71ba60fbc4584df59522265652789949be7236456d8d31156137c631a863915ce24e457d4dcb9b962bec47f892912562bfc57b8ae70c6a175456d86210c3e147c29f86770d562bbc57188050cb61b4439a8d11148937be45587970f0e378c57b8aef1006235a6f6cdcb15f6007c00d8d6b11562b9c3a8863515b61e5c3cd8af7158e249c6d5c267064226f46d584c49bd71e5c4554de98c3e19dc6f18d4311b1347631a8d1c9b0f23fc6c388d915de19dc29f86229bcf203439a4de58c3e19dc46c8de3955a256c4ef83809bc3276c55489f89b17187c45788ab0cee36d46c54ddf9ba622aa6eec63515b537264558dd315b618d46e44dd39a26374a6edc95b15153766475861e9baf2a2c6eaca8d13f937463c087991ba22bba6c5c9b71b15374e577879b1ba308b45634dcf958e37363cd8d5c9b9718dc6e4cd6b15cd371e46c85bf11ad370e23783809b17370c56383eb1b15371668f8aca9b871d4400f801b045a09ac57783210f022bda6e0c5110a0536fe37a8dbd8a26140a6ddcd5511b136e61ed8db7927222ba6dac963154e23626d9c33909e136c61a6839e9b530f544574cf192562c0c57f8895112e2bac5658d1b07aa22c46d4877b158e33c45774daf84ce2b1a6d6c9bd097e36ae4ae89fe9b531d444958b03047e1e6c5778adb1b0e14a45578da799ce1cc26d2cda11a4d368e28d80649b430d141ea839e9b3f225c5654d9d92ba26f26cdc78907de22b26ccc8ff126e23544048af69b2f07841584d95904623da6c9c8b70ca9364654e8a9a9b1f1bc43bd87469b1b24e44554d8b95961e4c68f4d8987b62adc1a28d1b1ae60c2c12581df06de132c4574cf1803e006c1ea88b1115e1d446c3826719e22a9a6c3c8ff126a235c4018af69b0b1a8c30f4d838ef622c26c0c92d1aff0f9c4564d7d8ea21d7c57b8d7b925222aa6bcc90b1aef19f446c4d758cee187a6b9c345079e0e7a6b8c267136e258c4ed83809adf1ab43124d6d8ff21d226b5c6a10c3d35a633386509acf0fbc19c828c9acb1e4c6b1caeb112a2bfa6b0c51f0c41357e6a98a129abb0fac4584d5b91620fac6934d598a2617fa6abc9091006229c46b8d55950e354e5548aa69aa31cb46888a869a9f2a2c6a6ca8d14f5352e35586249a932a3c4534d4786be351621f8afe9a87241c57f4d4186a20d3c00b40039576000c55a806f046a25d44d9ca85136534fe1ed88ac93cf258c4f34d3d957a2adc1ed83a30922123c0414d3b87b622ba69cc5190af934de2b08d359a5e26fa699c77b115534c62b08d2f92be286a696ca31151a2ab2695c3e7126e22b2694ca85141d349e565889715fd349640688d69a471a24296860e9a432bec4478afe9a3f22645754d1d9a262b6a68dc34507aa0e8268cc7811a2f24d44554d158f061d32689c53f0c4134465548a5a9a1f24ac4574d0d817e1802685c45300c9342617482989a0f287c54a8a069a0b1c8c39085a50fda019267ec5c919f9340e41c85c90105340615687c499ff08e43c4874a94cf2aa45334cfd861e020a67dc92911e933e637e801699df1bd46774cf78ff631c267ac26319e7296c678caa9136d33be37b801699db1bdc4464ceb81b603646724ce993c2339e53f8a6099cb08bc1188cc19982001a671c4a10d6a23f2670c0d70705337e116838099bb1be44464cdb8e4a1c7c3c9821699b30d4c1aa801692e725cc4b4c057129b25344b44cd78ff61cba4a3c947000d335637f87c299a71bfc380801699a3001c02b8947152a259a667caa913b533364b185291997296c3964cc98d5e1932663c3470892108a662c47911ad330e29f861c8a6b14d42814cc180de252c54b8972997f25cc0374cbd95522a1a65dc4ff0f7532e611c874a996f039c3104cb5847e1d2a659c0bf0c0532b628986029953031430143c1878230c45f98cb3195a0ee41dd83a7177a2e7c4488cb518550f061e08c0319160ed4453875119521d8438f851918890f0665983a7076a0f241e583c117aa2ee45cd889117fa32d610980c506e532ce453875119521d6c3b8871f0a323102658c0c7018a01945aa8b6107662da2657ccaf189e18cc61c4caf8c5218b461e4cad875e0ed45ec4cab9952320c6468753193532a66548c7d0eb63202654c7550ece322a653c025014605a40a7807100c9) (ReplayFast.packedGroup 6 0x2b22d9c5b10b6526f62fe837492f70f8c6d94957868e11241b7495187c60ce4274400180023482002c37d0989000e037895712f50006065800101ae2b3c00183a7000a254445749598bba1b4a4a8cd27074e22c43a888ff156e008400d8da11a360d14230830b12a22b1c1e38ad7127224b449b84cb15ce2c0c57b836f1b9e077c553824b12c61e1c5098dc892a31d44010801b1b9a1e2456d8d3115dd12d652d8aa91425000e00280cb0002035c06a8003159e12d46d48acb003e007400d88af11560f7c3a88ac712a209ac4dc895913ae351a4a8c32115ee1e2c68f44b59a762b5a001cacf00062b9c57f88971596368468d8461044233c2001cacf000606dc56b892d07b62bfc5818683112e2b2c4588751125a2c0c1ed88ff003e006c6b98d1b068a1184265822111b20dbc553827312c62b1c4db82668007006c00e8115132625744de899112b629244c68963154e23fc56784b515ae24b449b83db16062bdc4588db10d062b4c46c86d311aa366423d85dd1006000c6d78ada896b006c00e8115132625744de899112b627f447f8acf096a351456544b5803e006c6d08d1b068a0f542308221116213043a8842b04ce0dbc1398ac688e3053432a400195be00140658001020211c41d388ae88e323fc2388ad7127224dc5738af708e22b5c1d380210036187c31086771162147c3a884b515b617742b086d3096f383450b44b58f0e1e6c56383b707862b3c6c48aca88e32af455b83b3077e0f1c5678acb158e368468d823b0c42187c2e381a5010500060008adf000a032c2388ad71a762b3c25a837d0042007c00d8dc50c4222bc4558adb0a3e0fbc3a88ac71a6e099a25acd3b159e37e46b8447180022b7c00280cb003e007400d861f0c4219dc457895112ba264c4ec8115036e2b9c6b58b0308e212dc237835f0969254645587510c42147c010801b137a28642b08adb1c3a36bc6ef8ace88e3147c6a184708a5f13f42a5447191561d44010801b08e237ca25acda5159d11c645587870f3638745778ac7159e08b46f740018a5e2b7c00280cb00022b5c49b8af7125a2c0c57f893915ce23fc55e8ab70042006c30f86210cee147c2e3847115b617742ae8a13142e258c4ad8aa714921b3432b865b0bfe2b8c27e86ad0a96020c25a8acf048e34f225ac8ff156e006423c88d515a61ff466c88bf19ba2bca238c61f0c42171c28f86770a7e35f4577400191fe2b7c00280cb003a006c0008b0312562b9c57f81b7022a26444ad8a490c3e19dc35586cf0cb62b8a000c52f0316118447f8adf000a032c55d8001156a11a4237847115a62b3c06e834d1b420e7c4c583a515960f7c4a88221158e25d425a806f12c616ac6ba8aa70c162bbc4ea8ae7036e3512305c81511a914be47f8adf000a032c3058ad7127224b449b8ae716062bdc2978adb0bba008400d861f0c4219dc28f855d1b6a284a507c8bb111914be30f86210cee171c46c8aa7155a258c4ad89b713be283c2978ace8c1723fc0028021003a006c3058b03125624a45738aff15ee06dc08a89911326256c4ae89fd143213142608321087e2b1c5658d5d1b9a1d446e4cadb0bba15926adc3d51161182e47f8adf000a032c00e801b0c3e188433b851f0c162b6c6e48115036e2b9c49a8af70042006c46c8aa712c6284c2b087510eea356c5634dc99b6a26326d2c3d51595182e33b88ff003a006c46c8aa712c6263408a81b715ce1b6457f85ff0a323882002c1030c1600126cfc14d0851362e3f580649a3b27045494005800a34824e0c267020f25844e0400595be041c065800515ae34747018d268e6b200c39a4d1d91fe24e449689371be22b9c5818af715b63474310853b0c3e2bbc28f86771afb200c46a8aa7155a258c4ad89b714be283c5678dd30e6636bc3af88b107de2b1a507c3db1a7a22c41108dae8a5f374c1c0400595be041c08180cb1576000455a8005159e14bc5078ae71b3e2c0c6c58461031611c423480dd15a6262c1a68951074a25d403785ab1afa275655e8ab7048e27526cfcddd1af9362e6c5891115ee22ac3c08d7c9b1722bc1ef8ac71afa22ac00f801b0ea21e0457b8321098a375413549bb951a26ea6c3c8d91aa6294a6beca0f15ce36a407d8ab70032387430f86210d3e152c00984fd0c0617fc33980c8941f18d470e8ada8a5f00145678adf020e032c6d2852e93ab361404144b5803e007400d89b713aa098425a835e8a5f14bc6ec8b028a5f349c68d83d511621d4411088ff003e006c7148ac704ce26dc4b18aa71aea2362002cadf01962af455b80050a5e11841be846308de2b4c58188b91bba23e447b8aef0d421ad43598ae7010618d44158adb15ee188428f88ab1afa1e6c563452f820e040c065852f160637246f6452f820e032c455852f12222bdc6e88de88a5f041c0658d8b1bd100160698adf020e040c0658abb000a2ad46c3837d08de11ac5818dcb1bba24ac494806f15de2b9c57f8af712ea18d44a88adb141e14bc6cf8d7d803e006c6be832104ca36ae67987309b0f23fc6c38b031bba24ac4948aef15ce2bfc57b863515b636ac6cfcac71b9a367a6d5c01f003635f41168daa9bab37544dd4d879a4e23fc00f801b1c522b1c6f28aef1a3a2b9c49a8af7064213144fc89fd12c6256c55389bb1b0e09ac3ba8ada9bcb38a456388ff045a)) (q (ReplayFast.packedGroup 6 0x22341a38ec499a70534669888c9d77144c745c71f0e7a140a6d5c8b912b6017402d80591b560d1c20a845f1266195433a4dab972236ac73fc92b1d9d36ae45c895b00ba016433a8963125223f4446847119a701d40398b0d158233e4669883e92c73b3c5c8495b8cae19dc4ad8b711b563aec7698b8d1dca2da44b18b611d9a3bac5aa8e8b0db223ac5bc8da10c563bb40658e7f14893a2e4b18b611d9a3b4c6d48b8c92c73b947698b8d1d762e444ad8b710cee195c74586d916f2258c3158eef96aa28b67758ec492c72da47668eed148a258c5168eeb1d062d52775c091011e3baa776c091011e1b3c0db8b551dd70fb47684e8b92b62dc47728b691da62e345c88677112a225c5be8b5d1d1622ac573879116aa18bc5b64e8b915622bc57387910f260e9c5aa8b6d16b23a0c01f8a37020e3a2a774c1b71d063b9e76586ce9dcb36ac757ced3171a2e444968eae9db324b4049809109260f6c2784ecb9576291275dcb911d9e3aec5c84ec787ce3b1275dc8ff115623fc7578b69123a3b2c5c44eaf9c063b126d5c95b00ea01c435f86670d81256e7578b9517223b1c5b0895b11fe24044818907171a2e245b488ab0f321e043cb8e03115e1d443c58b5917022db45ae83a707e22df411681fd16aa3aec01f862104ce147c6d5495b9db2256c76988af1719256e76c8ec71d5e2e445ca86771d9e2d84455875112b6188428f889516fa1e2c3bd879317122e045ac8803045a277e46a8e970e65256e45583a716c2032c764878b0ef61e4c5c48b8116b2200c11688d5155a256c4ef83849db701c4586811b014203c276ccec716c23abc5ca8b910cee195c03a80710db22de435e86451da62e3444a889716fa2d7476c88b1074e3b6a76ccb950ea21e2c76c87910ef62e245b68b810bba200c771c8d51dc3215c76fcaa71dbb2aa453b4edb87ce0fac1f68b6916b22d542378d1f036e2a9c556896312b629144ef86cf07020e0c31a822d01962db46898b809db32e2403a80730f8e1f5c3e58b7d170a1dec3798ed790861eea76ac34708453b4e4478b909da303140974ec797223b1c767c88f17193b1e7578b95172219dc32b807500e22c345608ec7116222bc47f86d90d7a19147658b8912863b341a2888d1d9e10ac2658da101da334c5c287cb1cde34dc4684ecf86de1c447644ecd9d8a2e42765c78b1d9322545be4ec797220f54762c89716b93b0e048808f1d83039c1f0812c9d7f1fec3964ebd9242177431986cc9d7701c4586805d158203c400980a10a3a180a75cc0cb1ac13ade75984c49d6b118447b495f92be2932759c4610ff223da758c0bf06e93abe02c805d0d421aac33a43f787ee03141fd4ead9c1a22324aeca6112ba27841c04eab8f02220a754ca5f12b62ab446a4ea78ef6210a752c53f0f0e15ea751c1b70d9d3a86116872e9d3f17743664e9d922211bc6f18d1e9d372ab474cca8d13bd3a5e5568e95951a297a749c6f90f75257e727895f15013a4602d8ac103c6085a747ca351d1b293c4f14e0d8022004c3814cf9961a2b0437d8cf8951738345454e8b8ea21dec3c58b81171208b4744c32104d13a1e1f6812e9d0b2aec5434e8381ae184a740c0d71cff258c51686129cfb0c8442c4e7b812a024c02e805b11fe23543fa8e798ff221fa73bc1e5111939d63fc872c9ce7024c0478e7187be3872737c7fd11a939b64898d209cd70fac4564e69910e399e122874e9ccb23fc46a4e6388d235da730c7031119280e55984c112c325845014e5f8a523976406872c9cb71a0c46a4e59917223da72bc895172139562ee891b10c1394e1ea834506dd39462ee88569c9f249c2ee88609c9b20343974e4b8cee1932724c0d71c8f118c1c14e458cae14143024e4386920d2c00b4e418226276e4ed8aa9131935366a6899092972a5c4a54e3f8ffe25ca71ec1b7098d38ee0da897392e601ba71cc0d70c2938de39784b50ab538d629485dd1c67215c718ca7719972aa46654e2f901a3512716c1af08da1312715c3eb051d38a621684c092cf259c02b4949972a1ff45c449479292251a50fc293052e190c09b813b0b0a160466848db922211a446d4459952a287a22bc45900be115a710c0a901e1387611f828c9bf316842ce871e9be7209c12187489be30f5c1ce4def91ea23e424b8cfc9afb151c6be4ded827e193a6f4c0150a8a1d1c3a588270491374e6e98de9177e1dac61f4de98eea1da45e34de5812202543768b789ba7374c6404ddf9712243c5ca4ddd8de21c8a6ecc3c31bab00fc08a4dd3988a1dbc5e64dd19ba231043b78bc89ba31d5c3ac8bbe9b9706540d084ee9b93246c6504dc59052179c4414db38a7a1d1a6d7c8230e8d369606281289b33143c3914d8986660a3a50cca7f143135f641287469ae31f1c38f46df8dbe04b26b2c2210701358e23c8dce9a8f2bcc3e88aea9a8b11bc46b4d4384420e8269ec963145a183a69bcd53153134c64b18a5b0e61349e40e8cfa958f2bec5638d269a431a0c68fc46f11b133c63418dcf19b334b43074af7951a28c2573c3ed115d2b8e6798266958f00045618adf00022b0c1f680cb157a2adc00c80c502562b1c6b2804895bf0fb44584ac787da22c43c88d6295772aa45164ab585be0dca4f9c32104d5120e037848312ee29c44f949d984261e3c39049d78a521cb24eac0bf029a) (ReplayFast.packedGroup 6 0x362a3f7c7ef00c61fc27c4c06f12e2273a506ca9514193e1e45d87bc9f0b08fc1ce4a5f951a297c3974f838ed639f27c0c479080d3dfe66288d71efb11a45f94f7b848a0e9277ec0d71dfa3dd2255c1a11c0912a6255807d09513de634a88d89eef3b846624f7581ae18bc30a4e8d9d1a235a7b9c73314be2a3455688d69ee3044408781b7178a00fc61e4f6f8a9217042e4887e84fb09fc13e857c9edb1374265839c9ed706942564f698bba1fec3ae87cb10ad3d9e24880e3073d3d9660c8433185d3d8e2d085f29ec30ec47abc463070139ae3cc8e6a9ea30ec479ec22d12ba1cb2707c0391c1d3cde415849f11ed3cc601280290c053cbe0ce86549e3f1e2c3934f1d9692020a779c1a10c4925c654a897099b323f447a848d12892a9e0658614953712741d24a619e7e183a518cf1f1722199c5bc8a61171228c447f891f16d2225444b8b7d16ba1e2c6bf4a3194c22e2479a878b146235ec5ca4a3194c22e2432b8f1f1bca2a6c3338b791e6a1e2c5c086091de62db42948627012a024c048808f00e601d4469868319b2221443f89370ff221145b48e5b0de62ab4553871f151a2aa42fe8a31148a185c36780cb036e3cc266cc6830fc22e144068cd91cb53bce3cb8f3c9cf708843984cd386422182530cb9112b63c7c54d8b8114c239ec4018b9519a601cc49680710ff62e1445d87f911fa129c02c805b08b6225c5ae8895068a3c745be4a619bca2a6c5c88f1f0cce2de45c086571236225444b8b7d16ba34e47758b6d16aa189c2ee85290eba1cb452d8a61155229fc5228a131466158c30a80ff0da939ee3fc87fb10062e145ca88bb11e9390e5608b0d1c852a6e54d86f91e3e22ec4ad8b91112e2d7444683471ead39ce45d87ba9a4320b447a4a9b95361dec79a4a9b9bca3c7c32b8b91115623fc54d8935125224dc5bc8b9516d21a0c6908aa71552291444b8b5d1dd62d543158ea29a4324d45bc8929172a1a0c49b8b6911fe373c6908e7b08d22d843788b65117e38f61a6888c95372e145c88b890f963c7c4ad865711fe199c5bc88b1074e3bcc45b8cd3125a2d945b4843311a22a6c54e89fb1e6e3d845b08e7307c22d645aa83211c793bce5c88ec71285295e5468a569db3199c78f4ec5955a264654689909d1b3bcc5574a1b9d1a286a6f2cb711da62e3478f895b00e22c345c8861f1d8a23fc6f28905123e2e545b488b71db222bc1f88f5101e13b165c88f2f1d893d86230846311f224b45b44f5d925a22ba7a7c9371c113cbe78f866716f23b4c5c6895b16e2187c7978071161a3bac6778b5501e238843018f4f172a22dc7a84f4f96c23d3c23c8f5316c93d3e30f80cb0c3a2e447a78f5d1ebf24dc7014f5d96c22da40db83b31ea62d9421984c11bc20e0a7a9c8bf08e13d3e5c88b891e9e235c5538aa913f23d4c1d383e707d62da45ac81b7064213127a9c8b106e6225438d8b7c9e9f2e2440187fd1e9e2e045c2854511763d0a797cf1f0cce2e445b88ed3171a3c7c4ad861f0c3a03b47978f5d172a22dc44a889716fa2d747a985011e893d765c888d3112a225c5be8b5d1b520f544a18f5b8f1622c2797c3db115e24dc5c48ed9172a22c47618895112e2df45ae877b1a723cba50bca8d142d3d6674c838293cb28144f24f579e9619527aac51f019618927a9cac1161a005c6a08cec9ea3029c32a4f4f90061ff45c086f917093d3610982849e9701c402c8f498156053a6a0cac1161a35027a3c6f11e8b0d144464f4395822c34721888c9e8317f40934f3f99ce28ca79ec095011e2c3403a857b0afa14342a84f3b9e3227fa771c5dd1dc53ce650f87b29e6f0e9c26084bf036e0c845aa83f316b13a7e3138e9e9e3f3c7c79ace5716f93cc60938b549e3f256c04a809100b201745c886750dda39fc02c805d0cea2e4478f895b1e623b3a799c7f90f753cc604a80910dda23fc0398071161a24d449c861f17122da430e80cb112e2d747758d391e5e1bc43bd88b11aba0e9c1ea8b6101e211bc1c1801113ca0924502874915661fe446b4f2f96da147c0398071161a01d45c0854b10061d7400980150e5a03c452f83d5068a2a344588aad0f26235c1258f2d88c20e72795c3471e531bcc793c8bd11193c963bd87489e4718e44534f1f92b60254048805900ba19d43768b911e3e39fe73f8b949e3f2dd45b8895b012a024402c805d0cea1bb45c8868b11fe223c44b8b8d16ba24d449c8eeb17122da45aa8f1f1e432db469cc7911a713c7e3178eff16c20f54458877b1e062e0278ec3d511620dbc388888c9d0b3a144534f1b8dee33b40f187249a7302540478d389e3329fc53e4f178eba275a78ac5291e2717742ad4f118de61eea787cebd1d96183a786c34b11193c2e3c68e269e13147c30e4f078de2084c3bf87229e0b11a446b4f03900614a4780ccd911a93bfe06b83b31d0611bc77ece8f070525d64ba806e9df714a430a4ef98ef21c7a65ecaa7197a229a77bc5291deb183c5198ef394fe29843964ef18eee229a776ce130d9d3b960db89250d9e2a2e54588a6949b293c5264cef80e22c3406280bf01e1334e02e80591722334c73f867499a7334c45c895b19de3b364468dab88321952677c8b91722256c2388b0d158222546778b7c99a722e44ad805d00b236ac4b1892912562e4447e86751d9a222c66984229d9b))) (q (q (ReplayFast.packedGroup 6 0x329e433886f0f752d4637f888c969b068c0794b499d1e0e125a2cb45169218cc31c8ba6969330f431b8ba0968b31dc5d88635188d2d0628a8574960b14342ba4afd960a2bf259ec1a301f12ce637d8746966b33dc6394b318ed61dcc6414b2d869222340f2836e8093023c0244b29964a2ee41d98b96964b0f1c1d88b9a96431f2c3eb8c7e963b1bcc28986050f762b2432987e7194d2c66637865b18c12c565d280d717f12c165828c4f0c622e9a588c1ed0f892c3630181770bfd2b964ad866d15c92c2e076839e960b18a431b8ba29603273432d8a7095e314445784ae180220d2c5704afd98ee31643158bb095f30d5c01b803907452bd601d80390e9d2bc63dd8ac90fed2bb63928ac183c22b02574cb9907c22f52572c66f15920192570c0bf15bb0dcc1b882df04312b663c388b095ab118c1d884be95a32fd41a7835114752b363798dbc95931eec16b87c4958b06dc1e384c695830b4c10b4abf88c60ec411683811573378425f4ab78da229f44304aa98df637a254ec75b1aad2a5e4828e5a802f2be400b4a9595c22a72546cad9152d2a165688a9494ff2c045464a7195d22a12527cafd14fd290e5828a70947f2bd45274a3b95ba290a51ccacd147d28d65628a3a94432bc451c4a0595da28d24fbcac9144127a656a8a04939b2b944fb49cb958227a201acabf1399008e011803480572ae401540198032272a041c2fd1ec501260118048808b008c02240478046011a020c087005a0102007c00f0105003600680828017002c0414017968a005a54ecb2d002d2a5e5928016952b2c7400b4a8d969a005a542cb35002d29fe5a4801694e32d4400b4a4f9682005a521cb29002d28fe58c801694772c4400b4a39967a005a51acb39002d288658a8016940b2c8400b49f79662005a4f4cb0d002d2736585801680f301e400b407780ee005a01dc03b002d00e601c8016806b00d400b402b8056005a4e5cab7002d01ee03d8016806f00dc00b405793ee015a003c9f7000d01be521806e92a7290c4a9496d94e225b24aaca7112a9253e542894e935f2a144d7498b950a262a4c3ca85130d2596542896493932a5c51049c5952e27124d6ca971359261654b898493872a544e149b1952a26c24c4ca95131125de546897683bb2a740ee409f953a027a4d4ca9d1475269e54e89e893032aa44c0497f955225fa4b7caa912dd267e5548a3885f7281417d4191940a06424cbca05132d26765278a3e9337293c51a42cf94fe0b3a17dc9cd05f526664e582fa859f272416741dd935207724c0c9a703b906464cf819092ff26640c8497d933606424bcc99d0321027e4bf809e92ef260404f496f92fa027a037c97900dd25b64bb806e80af25bc02b496b92d6015a4aac96d00ad001e4aa800692a7254c003494f929e001a7d4c75b17122be43a88763179a084c3b08c450a321c8c37a8b450dee005c05f860511160dd40bc872705c6169c0324d018e0222f46804f6f920a3ea275dc6fb1d753a2e37d8e8a9bd3003c6f44ceb805e33aa672c03119c93ab601d8f6e9bdf02ac7564cb1807637ba012c02519613da648d8f689f931bcc7e44fe3921a38ba7bdc34f1ef53d9e1ec8f669be71bf46f94d038076340a193c08b064d0c960458324837302240dc41bd811206f20ddc089037502ce00e80b28647022c1914201803e08020ffc01f03fd037601780dc846700c41194235806208d2299c0330a6514c601985308a17008428545df811a177a67fc6fd19fd010600d8040816b007405a45e3811a178a2f0c08d0bc13f8645a8cdc9fb71e444584f8b87ce255a7b1c0931fb538861f18f8a9b9302547b14d27916a349a297c03b0a5d34264908dc899fb00dc71045f9812a17e22a8c03b0aa1152601d85488a9b00ec2a6454f8076153a2a5c03b0a95012601a804899c722e467145fb812a17ea2f9c0950be517de04a85f68beb02542fa40c9804a032219ec09306790cee049833a8683024c1a0434381260d0a0e6c0910399074e04881d2808b00d40224047806a011a66ac2bb1a11073e04881ce867f00ec67e40f1806e03c2079c03701e503de01b80f681eb00dc07a424d80720932124c039049103e601b80f8843f024c19f4027804e087a0e8c09103a1093e01c824e849700e4125451d91763352014c0290a390876013821c8433009c10c421b804e086a10bc027042d3e4e0488f929fbf1e4c4584fdd8c623a0a7edc2d1067d3f660db83bf09813f5e76f88d69fab21f42e288849fa71be441787ba9fa31be43a74fcf875a3382536ca7f14d93f36110851f0e953f2e1f78f8e94d32a745344fc98fce1eea7e3c19f08453f163f187e500c925c64b8806e9f870b5c1584fc18d4a23ea7dfc6a111f13ef62b1856509ee142a7ddc2f905ee0e027dcc68711b13ede345860e9f6b14142ad4ee1920617747708e5a9f670c4c1474a7d94fa29fc5254fb181ae0eb41c28e8f0c2d252e4a58006929b0c8c02b894d13a13ebe17682eb0701282654b8a089f5b07a40f384209f57147c3a34fa99cb63e9e76f88589f4b34b47414fa385a610827d0c22107093e7e117872e9f3b203446a4f9b855a10827ccc5370c413e5e29b861c9f2b1aac47e4f938326059c0e74f918f3222b27c7c79311593b7642b8a5b9dba296a7c6c79b11613e2e10989569b17364453c47f18fda) (ReplayFast.packedGroup 6 0x3cb284cc6f9213146661ea839c8b7700cc4b485baa32f296c42c5195996218728c9c9331f7d46460cd80f0a31f1bec37e8a3e8b7716ec8c6c18f197d462e1c182f5070914862908614a31308fc1ef828a934724dc4d14da38c02180c0bc8da29a17404c6854ff99112222c7fc5187801a003c01b518590361d228c1c6210b8e14ba8c0c6390c5e31628bfc77919193be628d8ef8a2fb0234043856516d545ee34788d4a2f31a2c6285177814203228bac337110145ce3338c6a9e0320242928f00a2e31d9c5e3516f927240b28b6c113132e28da8a8c46922a145ae2b384fd005145a63338600a123424484f51678dd21bbc2e185f4a2cb3a544eb516391aa39bc4018c88a2c3289c2ef515f8d461a7c853515d8b9e1bb28adcf1910ad45660168031166e07f41335157811a022c42f515588f6202c46b495ba2aa024404a895b0ddd455604880950dd943d637890f4a2a7416c46c5151885a41ca8a7c66721a945363c088b0a2970f1c87450898c6a422287ec34f21f941e62ee8635211a41e436986632239452618e886085ef0bbc17b8268a28f1dec3905145878e06dc2625143844e1cba8a0d0fb0c0944fe23490e4a1c31df4870513d8a32180a4b2c96512d544ee4b08a50a27344a42ad50b783e642da89bc5210c1d44d637887a492db0bb413441bb92da06ea899cd9113b944c62ee8bbea25f1e2c615512d863a1f7442c5017811a405a895c61722532aec50951278f0e385a892c351069e2a32891c99f148944862349055885a415288fc46911b144760d68972a237180488cd0fb0c9d26964d2864ca22f1f8438f511586a22232883c65d220d444e2349111885a3f62887c62702c3177474f81610da544362ec87cd10ad442e1a791098e022232883c1370c85441601f8560a207067c0565101a1f6194a4d2c19f0ca525b64b689a4a1ff091c3a750fd84820e7287dc1690146032287cc40721ef269c4fd5089807e158c8448564a07300cc0169039164d43d63be8e16a1e7269c20450f184ae1cca877c80b208943b623e847b197d43ae2e885250ac543a623490e7886643960db84c0a1c72d74005800f001a28e2870c6f11c4d2c1e2c48a2500ae2c1c0034a418316060c08946658cca255452050df801a27da86ec00d149d436e5518a4d0d9d41e6330907893471e2c69f41b9934632fc0dc90d98ba21b4a00ec0e7073e18841d1834f06a217fc27e80388003007400d80010221435e28c8726a1ab14642ff4cd183ee3342869c09d0c2516ce34285b2a1a32fa44018be4a19f2f9c3fe8be8a19b1bc439050cb8a3e156a864c80d18e5431e63a87fd18e543163798720a187079c15750c193ba2aac1c1908b11b142fe61b8463181142f685d82450c4a1aa485350bb848a151c85350b9810e022c13550b78a0a1c922d9c5b30d993b0e5b08b551d862dc285ac803185942ce64087fd18fd42c661787fd186142be3c888aa84bf215c12f885ca15b216442b8317202d42ae38082a31f0d42a621681af0981429e007800b007142963f087a4a147164c3d950a18de61fa4392509f807e159284ec6f10ef21c8284dc7d90bb6215a84cc81b0e8d425e3fe8cc4a12b1dec3c5909398e2200c63a50919432264a847cc2b0ef630b2846c5dd0c6a1b32845c6770196187a844c4f70a65421e2ee87fd10ad2dfe5bf8b3b12e5421631a9083807e42060db8112a0ff039c30f507d8456089c660507b8cb241e62eb86cca0ef1c8c38f82e1042d41d66fc85f2a0e70c8425f507181ce0e7a837c26b04d2075c11a506d941a281a835c22d1c9941a664985dd1885419e16a87c2a0cb1dec3c590510bba322a831c9eb147a287c20250618a0a07cc6ee505f8c1e3b2c74f505d9a5a235282dc961156541663c58720a0af11e466f505586420ef425f5053845a30b2828c77b0f223102827c3f11165413623c8382a09717242a450498de21c7a823c5c10be5411618b885ea08711f423d8972a083222c1cf503f8f0222b281ec3e1115d40ee09d8cd0a07317742b150378f0e22aa81ac08d01121b4a819cc6f18a219e46304b7596ea003c005800d139940c61908abea05f27941c0502d87e222ba79cc99f14ce3ce2815c22104d140a61a7824a8a6300cc2da8531204f001c5084a23929e288a1e2cbdf0cf22f721d7c3af07720f145ea43af976e0ebc5dc5025a04a409c62f868b189d409e33e86831899409663d8c5d0cf231b2811c29f0f81408630184fd0c41407e63b865b18d1407635986b5001d406e2e185c70af540662318433097d405e2ed85d512e540564478a4ea027031c22a8370a023035c30b500fa01e2ee41e68b9aa01f0eec1dc8b96a01b30043e88bfca0170f3401f826aa01331ec32d8c6ca00f06640e750058fe20194801c51b0e494006184830d03e13ffe121874e9ffb3f143dd4ffb81023fe63e28ac9055d3fde2e385029feb00ec01b86209fe72ebc5d58f6917413fc60d180f69fdf06dc3684fed98e6196c6324b219efa2c827f5c46908f22fca7bec8d91fca3df27f4cc990fa2321a7f3cfe5180639bc6004b219816347c5f84b1d9642324c3e88c808013002445d86f315ca2c727f2c47911b13d8e2ee803f0ac51ade35b85cb0d7a01f40d188430e7a18826f4c5cb108636f603e86be9aaf1c0435dc34911191ade35d807f0d6d33de03d80770d7d)) (q (ReplayFast.packedGroup 6 0x27ca6b8c5051ae13d2e3fa8651111a0d1c7a55303888212fa980cb6125ff11bc6704cb58efe32d297ec1ad0d9d4bee280854a8aa314042a852f9858e12fa97bc3a504f20e7a3facb910fea3b3a97ac14d084d4bbe3168ef6a5b702fc3024cf999ce2abc54b47f59e6a1fd45c48a310bfe13fc3008887012a0244039807100ea1bc437986f721aa2e042a58b8513962db43ae87fb014602e4050865316aa18845ba8b71256619dc33c92da8feb28c42ff92ef012a024c039807512521fd45be86f10de61c3c38992f68feb28c430087f525ea33e23fac05d146217fc27f870500521e5c97789290c020254049807300b601d497a89cb0e021fd497bc84510fd4bd65c8807300e201d405f92e2a5e71d7472852f1829a194a977c8ab14623cd438785fea5db13fc01452eb8eba4aca974c4ff25054b9e44c90e2a5cb02a444652e3912e438a970c47f1016237296fcabb0a494b76097812d014203e296dc6e716f14b6606286009b2f15ec8d8857c998f121c1e7805f25ae05a40b78cc7083e13a445e82fd1b2e0dba96bc3cf06e14b561a3834517e610cc5f852d38f320f7c45652d1868e1082935c8b524d54b3e48488d4a59b2fc4610906b18314b2e1d0924b073d4b2648e9018a58f118c56a90f7a1ee1012962c8bd055a1f0a95ec37306de05d495e52c3868e0dbc960c44f08a2019295fc3490dee0dcc1b787210e4605d42d292bd85c6019295dc35306aa2a1295cc7891ab94ade1f583ed00894ad618784b100fe2102959c62f1ded4ac637b8724a55f169c0bc8064a55b0d1c8e052ab82ce0542954c64d0c9e22fc0c98167029d17c62f886e4a54f1e14952c23d0e9106fe49b92a309da06fc03252a3926e0cdc27552a1892e23e294fc839092a23da6cdc92d1b354a765b0800d0016003c542529b8dea1bdc54252999986344c0d180f0a52f0d241a58ff4921b4a5461a890d19494a564808919186d29be61a8c1f1eae301a010c349068e3fe200fc021003e1c2a3efc05714de1f7a949c0bf018e0542948cb55001a003c0058a34a51f0ea41c0528d8ff62f9a945c8f9169a0e92944cf3107020e0c11680d717554a1e5db8be517aa2fa45ec8bd717c24a161908927157d3cc666f8c52863f0c7c4b94d0b9e62342a8afcf3122bd461e7989186a38b3cc48e2519f9e62467a6d1cf311b450076798801ca1773cc485d50a79e62429a85ecf3121794016798900480f33cc403c4cf79e6233da7fecf311ff92b967988ae480ef3cc403b40379e6200da57ccf3115f101ee798807a80733cc401c403b9e6200ea57acf3115e91fc679887f09f8b3cc47e24d059e62341266dcf3119b501967988064a507169401452818d1623527facf311fe949fe0b5814ea4fb0adc172527b85a60aba93ccf3124f146360b784ee9e9b0f8c7a645b18b62463293cc7f910062bd4510527786e20dd41f58218a4eb17747bb527391222812938c6830d9949be06b810ea4db170c2f951f3917a1be441891f2a4d720b447b5269833603ca933c68b1cdd499633c860ea4c7152c312526181aa49820c8c13908ce0642930c68d0c251a4e07783a48c171a4c30550cba19618726a1c0cb1a85497e3458612a4bb1a2c46c525b8cf2184a8c4c7892311496632692578b961eea92ac8330d5e23f2929c301043d494647e886711f1493e0e686eca49b3cfc30a524b8616092a924d1b91d7d491e29491bca48b0c3412552439b2227ea91fc931247d49060e186e6a47f124c47b523d85ea0bac25f45af8b5e178a91dc91d14fd48e64948e08a46f14a411688031ee548d619092338bba217a913c0cb244d48c616184be92cb1e143a4404192ca01027acc0cb1eb148be155849f085148b621f8907097d48ae1d4846d01b60e0a668c1f919a148a66eb84c08a4b1a4c292860ea44f06a40934e298752118c71452258ffa235a911c67711e948860ca80f8a43f1e2445846818d02436290ec8af11561e4c1fa521b8222276c1c25219845a14a47d85217999e291290ac9370f2e22ca909c2490e9d20464088970890312044f8c0d3070525564aa89f0a4230dcc2648374a41f13e42c3520d93ca0e12905d1db1471482626786e8a40f0fc46875205912e28e2901cccf070911164aa89f1088948062948f74a3ff225453f50a988ce42a28fec47d1f7147ee33c8e9ea3f313140af84be9e031a4c78051f78d3623e28fac679238d47ce15587bca3e3293c8f7c88f14fd47b649c8e02a3d734bc50051e98e8e1d2c4138248a3cf0a2c14782ff043d47961f988aea3c70c8413151e199fa477e03f854aa32b22243509194a3bb0c8456a51db912e29fa8ecc5291d7d475e097812b23ab06540e851d3913228e28e8cf2f094d473e24691cd925a23e28e5c7d7002d44ee89d84c0a39306640e851c7924e3a7a8e2c7e90fce01928e1c3ed238303141b851bf80c2017c3fa51bd8c2a46ee79f8730a37312d42b144b9845a035c2948765007e3dd45198a371b3a265c4f28269022612e41c351b78a5614b466051b5828a194a8d9c5f10af546c627e8550a35f225c65251ad88460b5421451ab886640c28d4c2130e41469e190877310bd469622181b1098d468e1c1918b08da25c2880c8bb22d2199c88051a1833207328cfc2130fd21f9c1b7837302ea01928cecb79001a002c538519b894a03ca796c8d70442) (ReplayFast.packedGroup 6 0x4cf61a280e707a60e8299dc011019137963048de50bfd4ce639293378f8e4cca99ac68510124b3a999c08f1721488e3c58d2aa10f1dd48434edb8866477212ec5130c09023e4478b8d04ba01d4039807125c6395c5be87930126023c69c4eab818a38ae1f483729973152465c4d39842638aa5b6c3e306dd2d8630080a10c3d166645c888c84bb3b3c5ac859924462e043a88e5716fa34e45b68775171209745b08d8307c24cca12ecb590b32488c5c08e5716fa34e45b6877517123aac5ca802516f224143a883791db61fd499a82210e921fe446a8ab312c2096412e807300e201d46998d83266624dc1f68b6921c611bc91653358b321d445ac92231702395c5be8d3916da1dd45c48eab172a0de476d802516f2241404a8093266e1fe4441893716d24cd468f4edb946200945bc86770d062dc430088b11db6187a99bcb590b32488c5c08e5716fa34e45b6877517123aac5ca802516f2241446a9335955a3a645ac859924462e0472b8b7d1a722db43ba8b891d562e543a8807300e201d46998d83266624dc1f68b6921c64c86237928ea447395c5be87630eca3c845c645998b323b3a763c1e9049135b61108d6c945b02bc4ca8114900b483453245999cae2df45ac85991b062e044028f5b171120160128b791cae2df469c8b6d145a2d5431a8a310bba201450b909f0a0a17fa402c02516f2177448d8a4914f6334c72a885716d20c5c18e87f9004a2de448d8b09010a2af47b48803100a2e145ca9079116a24b4911459996b228b45aa8e5716fa34e45b6802516f22c24042807300e22af403a83a71d8e1e2c3bd88a917122e0448d85dd0b322da41f383db21c62d849908a4914f6395442b8f69062e0c743fc8803100a2e1483c8b95116a488a990c22d004a2de42ee8635007e26ec74c8a1704d2099c1c2909f0ac60c5c0fb84f70a4e4c822ccc02516f2177448d8635007e021455e85989d8f0e9c0128b791cae2df469c8b6d16b228b45aa8635007e021455e93331712246c2ee8ec716d216660db832119a629ec5408a831376285c526896104d209ac84f85630daa1b4c26384c5234a0bd416485990b754cce72b8b7d012a024c03980751af64ccc5b489371a66221444187e110894cce5ca802516f224141d38b591cae2df469c8b6d16aa00fc518807300e201d40db889716ba0f545b09333131a26446a989fd1292347c8748b750cee2d9445f8f4aa66700945bc8e5716fa34e45b68635146204540578600a66324dc827532f925a40b2996cf1919a525560f08218888f2554223532b846e0e72994c48d11ed4c9e3fa87baa64b278c1c25323916e23d2755c9291d554c865848085157a034c0678cc0a63f00945bc891b17214c762498df0a63712c42745319870a37dc1334e7b9d2a39ea98bd02d1c060322989c01301914c2669d902d01e11dbe01287f500e201d4446861d11761af2384c76f007e0f1c0db83210bba1b4c5248a4b1376285c78c826b213e1c24727530181e64b2a968c2c7059a131a8a9c0ed0159436634290d8a28f19f446a4fd7868a4662777c1df04311f6e3ed89669db30ec43ac822d0e5e3b265328ec393ca370a73fc8bf25a1297e3fe8fd71f05256e1168a5e9293244c33e8d1e90ab06dc6da8a450da51b064a188aa80bb1a0c3158ce11d1e4042012c02516da3b4c5c68b911a723b22012cb911d9e2e4498c894916ca10cc4ad93131db20254048892b126a1b9c5ca8b890cee11a43608b710bfe18042828e7f16c23f945568ab31d32285c4b0802520323bbc1c184c10196040c07f86210a3e158442a855c804b2d84259807300e2016c03a805d004a0ea48714e7f8d8225245b2931912b624ac5ca846901223b6404a86e70cee24d45c48b9108664c4c1bc8e7f1d862d64984832122a612fa360c94916ca4c644ad892b172a11a40488ed9012a1b9c33b893517122e44219931311b22acc4b086c11cfe2d641909055097e2d749848f359dd62d5273fc3df1fbe3cd2360c94916ca4c644ad892b172a11a40488ed9012a1b9c33b8b91262623645568e9900ea01c430486c122d201cc9718b610966016c02e8eeb004a4bfc5aa4cefa2ca2ab24a4c95b172239fc98c8b9100e601c403a8ed3171a25241d3930916aa3bac87188b1077a4c5a4a4c0911db202547698b8d0dce19dc469894926324c4c3fa807100ea3bbc6778b710d8222fc46a8aad1d324c044464cef81223b6404a8ed3171a1b9c33b8b9112924c642a9931300e601c403a88d5155e3c6498d92e31db218042ff895b126a1fd402d807500ba0d1c05f8cef111a188445e852f09fa1fcc4e58029041a451a98dc95b126a2e249898b910fea38f445e8b850f96225c5ae83d511621d4442c8321262f2d643c98f349ddf3bbc5c8494992b62e444a488b9117a2e545c287fd171224d4767494992b64c5c5c28ed3171a24ac49a8948a62f4c5c4ad893512c54c061a69300a62f1fe43fa931711194c664ad8b9116d224e47675317917a3b643fa8b1106aa17fc4e58af18a262bc298ac03f1d114c4e47f895aa6230f84458431f86320c7a814c39f20520e8a987c6a10dcd4c3624988f89d57025404988231d554c2e3bd88ac9a7b14a469e8a12a613024c04783a7078e0efc5ac8b5d112a2df41098793051d1a5606a86950c254c1e45f8650a60b1dd44f9c03f078e)))) (q (q (q (ReplayFast.packedGroup 6 0x352c326938b82da469a9c4d389122a245c63a538998ee246c64d5387922a246461853858c3e4e0e05080f0a70322e424f8421061223f27e3c1a51f8d174629385d10ac54dfe445874b16724df61868248a27344e430a537b804a19c43398064a55b249c190914517660fb43b584bf08562e3c5a58aff045a4dec9568c1ea6f7249c71684bf23f20e0421789e11e32339c398872f0b7a201c80b8cbf10c21f644b453799d2e1cba9bbc66d0ca54dd6488846f11b94dce3e187bb06120aba9b8c025001a002c00789e8a6df1eec9b787c09ffb009440e8ffd0f8223dc9b7c70126db0c1c157490d921a32829b5c0250a32435438f8723161a169c1708064a6d30fbc7ef9346a6cf298c4cd86270d06388a9b2c6831e054d8e11687650e613e461f789371f214d86294862f1bbe3cfe79f861684ab09541758232a6bf03b41d2535d840e40029adc35506a628e29acc07d010215249abc01301e54d5641c88fca34f066c8d3535382de07329a8c7cb17cd4d3e3bc8748a69b0514213534b8a7618729a4c80d17cd4d1e5f19345912a2fb29a1ce131b9d4ce64d889aaa66f129425190e2a66720a447a5327892e1254871531f8d3e1a8c871531b81d601da97fc47907114bbe2fa86e4a5d73c6442c52e988d22f626f8c23b1be14b160d79016a54f091c3a4528d8b8e06e2943c80d1db149ee1ed839ca4d3226460a525597b22f5c2199286a45f1954326816d029d46de60d87d71829469e053814ea323009447c8fff11e9463e5ec8bd517322f5c8c3c3b308c63b6a8a5c0250016461a89fcbe9251a2f92889c23b073943c625190c2a1d7125c2508c35085a307a874c6b321cf20cc47a50c3906a23da853c30f107d41f6012800d001e002c53f500b86020a327ffc1a1067d3fee18680949fa703bc30f4095804a025225cc62f09713f461d992fe9da722247694ecf8c6e3b3a7a5c90f26852c2e1a88b0a907b00940b48064907720ec040883c89730ec425c4f43806646da79bc03120f93cd63b092ee9e431fec9754ef99226452a775c913227d3b9648f90e89db7247c8734af189fe2bc2769c88b16212dfe5778b7e9d9f0f2c7724eaf923a3b6a340c6270d013a463f58ef89caf248c8d34e439226444a71dc62721d514c627d85309c1f172c7fd4de58eee402a572c64515c9377e3ae91d89b67209c9534d4f917649526a0c8bd245d16c604685b0972b1bf47ff4b9191723cda5c6c70125892e2645d8fd2970b20b47e84b81860a430a5bec71325d12de60f0927a96e3029c8c84b698df2463a5b2c5790b8215f25b0c025001a002c0078a2096bb0094006800b001e2a325aacdb3139528c6053926893970094005800f001a2bd23facbcf047e32320dcc0251c1d025600690a681270f847ed40858a0a1c9a03ac3cf09260e72039c479070101c628f8730804b2e447678e5716fa0094790405b932226ec0898d4304cd00965c8889716ba3b4c5c68e5716fa009499b87f50f161c841068a31010a144c68689ca80b311bc116928e804b2e440498b951da62e340dc8b811712200c04a802516f201645b4892700e601c403a805b170a22ec45e8b7516ca19f432d88db112e2ac45ae8a4d1dd642345aa41b98126016401289430371258e294855b1996284a3b7c353111906e672b8d3316f902560498b891722016c5c28059004a250c99b888f171a395c5be8d330371024e72b8b7d010a144c5c88093170a01d445a87f500e601c47a192e281274ccc5c44091835e38ea02cd33712c6395c5be8095012601643c58937110901665c4805926662e12047cd5f213d016e3e5808e80b3353c75787f500e6016c03a80591086024444487bd03da272c1aa82ae81230214757855300ea01cc02c8843172a2e045c488030eba14bc0128b791bbe01c499388bb16ea19f446a8aad1d2a275c3b78b7080b3353c7578e5716fa258c3fa807300b61dec3908059002202447948b61055e1fe43df4b6196c22e4202cce5716fa1dec51880591396083430088b107e203225b0c02516f22e242ee8eaf1bbe2e544b18a310fea01cc0388075111a22ec5ba86bd0cb62d845b88627152e384c938409181260244039807100b601647218d4103c6085c4e583ef06aa117498d4d4f9cae2df4289808496b322d44464b09925a380a55ec67d0cb61b322cdcd4f114d06e63fa807300ea3b5a0b0c03f078e09aa042c0851cae2df43fa93370e3d021672b8b7d004a2de43a88de516e2189c7698b8d14621e2c3c9877b17122d645c08529010a2e540b081b90c1e14a40128b790bba189c5198a190ac600fc79a41b9804a2de4039807100ea19dc33c8b75116e3d2a0b0ced3171a37945b88e5716fa1fd499c87511cae2df43c58b890f262d643bd8b81010a2e5429487f50e322b040b08d1123b22e1445a8e750f7905860128b790c4e395c5be877b170214a43a8878b17121e4c5ac8085172a01d403980711d221c6498f8ac10fea0584531899b0c1e19e45ba88b7111905860128b790c4e14a42ee8a130ac629dc0428b950fea47645c288b50f7a1fe4878885e810b14a40128b790bba189c5848085157a243c34188031996291453b8a1302c21b4c42f88570ac6156c18b8321063a166c01f825712d21ccc0dc8ce703062abc46e5333a6661f2c5c853438d0639ba9a0c34d093a0e7299fc6271c45) (ReplayFast.packedGroup 6 0x241c618428386a622fc67682828f3f31643418c76850722fc3298411028a106c1a994d50a2a0194a62835329ae1e7c10182e505064b0c9e254d78dfa2232a6ac79d0f4e1bf411c81f129a708149e294c4a9a31ff477054cf8d0631baa66c91d123630a2a65cbf5180630045ff8f6917f553264478beaa98f4e2464e8ca1124231e2a62d4bf1941530e35794c1917e1932a5fc891190949e693c88030ffa2da451054bd911e4372a5dd3530dcd52e6447907ca96f003ca5ad07d29672254502534d868e22fc3de87e31f8a4b049a654b1861612baa57c19b014e03e26d7c66f0c011f0644387811b5d1efe3e088870f7d52b644b8beea95704bc7ef8048a95307f41de8266a94f22ec32654a588ea11dc65f54a384260f8c1bb54a18f6629a452e549f8de2188430f85c725f552760d686cf031a044aa4dc22b101e1cbaa4cc6a30d3e51260069448a92f16742d186eea92b123c2785493a80a0dd2a48c81f1042452a17ec88110f60bf4168878f06754a5694a8c33120e328a9fec06526724ff2a47c6790c52183aa42c82d290952364468349069600eaa45c88b06e552260758624a90f14147834d719e32286442b8d710ab527d61078376836b187430f854701ca452a020c1b5036e0102242c06f13ea1212a42c8b511f94b1696284c4a9071d3c3a686f10f4d5206378877f0e9140ee09b903aa8ff248c1e49072a8fb330c68986b50d66452aa3dc117270551e607080ac87fb037c1fe5477894a1a9c47e54758de21df49b5547397a251c65d98c9d1ec631e2a37c899140951b601c83a4a8d70d3c03b546981ce0f641d1546784760e92a32c4a3094a003aa31c603161a0322a30c6570bfd517e36c85fea8b74dec300941f019123bea2d940f094623bca18874ea78720dc9e1545d894a038c1d1496590462592a2bc5450075503ea2d83a526be503ca0e9457006d516e2528692a89710fc2605447a88e512a65ac6f1196951664488c86a8af15143a754558dde1a7c2fa545381da5072a28c915193d513e1808880a89b1414281544b834a172c18794498016003c52154478b960694187800ca46348c418d826aa88b03b4312433386660acaa21c49103720d141e7848f22960e82a20c1a9022550fe418882f229550f64128827229550ee441887b05ba0ceaa1ccd9d143209a42b183130b9e220aa1bc7f110fd50d6411893111f550ce1a283d11f0950c62a28547001600eaa17c00f0016003454a53fb868a0f449fd4fc1848e025441b8fc0a5d71f2c975542d813203727cac455039d375e45b8f948ee718dc3b98dd727cd16be2b085af0ac93e5e8a580ed04823e5c01b542b851a0a2c16c821ea85322d441988fca84f0d141e89112a84b4deca0f942380ca508628d85fea83f01840b785f50dcd507637e86fb006d37d61e6803f114e37d40884d1d879a00fc68e88a6a8370b6419e5419848e128c9aa88870e91505e2e08548a82b4dec3005413841a0dcaa08c24709460e72a07c8371072452aa06c94511e9502e10a92bd0e49375e6eb88a6857b127445c88fc83ff075c17882bd03fd502670a86d0a80f07a40f18288a80b0d2c1a48a42a8072224329864d033e1afa409c2ff067920464098810a8030f646d84f35901a3cd29ffcb9111ee20a48a553fd81820dc29fdc23f07414fe643b886f05c94ce622a845300c908ce30085ff02ea169403241ff84664ce40ff53f787c20f7c02253f58f360f7c45853f387a20d1495e53f1a7e22e7c1da8b9aa7e30f2c1dd8bf2a3431bbc8d086e4a7df1e5c6bd53ed85aa0aca9f5cc5127d3225462d53e7924e4f9a754c80d1d5239329f3c32122894f96102836ea7c72f749f0c89718b54f7e44a8c50a0971d24825874aa7bb225c5ee53db855200329ecc3cf20254f5e04090010e9e1d243be8548a7ab20e447b53d3848a08dc3d2487590ea1ba29e8c44d089601929e7c58112e54f361b783f706e94be6294868b18750b3616692f8a4630b2491853cb876208946e153c9854210829e3c88f17d94f1644a83af912e2f8a0dfc3a706e60eba012c025037d4abe01292aea56f009495b52bd804a4af2961c02525854afe01292be9a170094685515f804a457a8e2c025238946560129194a33f00948cf4da3804a368a85dc025217542f601290bca00b0094802400d804a0032005c0250015003e012800e8fe300943f84fc5804a3f12658c0251961340e0128d029a0b00946824045804a0112023c025008d0cfe012833e80cb009403253c38a7a1d329e0cc6b24ba32929dfc025012a002c007800d00761d329dec0250cde19b403253bb8cf2388a9dcc0c5276f05cc30053b5879618c44534efb8c5a3bea9d9c3d3272703149c953b18dea1bdc52753af85c20dd286ec025001e43729d6c5c70b9639a278ec0250d5e1ac478e501d804a407435a86b30015407601286b50d66003480e8a4ea75723dc7fd83a4a75316942d38604a74f009410991a90e46169495e53a5993e11bc61853a39a224d8a9d0cbfb045a31c29cfc32104d226ec4fe8eaea73b11bc1c14e8d90061d74746539b8dd21bb42cf85f4a7333afc6748382a72f009435088b91f7e23d4250833f0c394e5649a8deaa58300949605393804a47041b98d0b27230b7c9c7c17908b54e3617182e106ed437e012800f21bd3ffe01283a10e963ffc3a44d4b8caa)) (q (ReplayFast.packedGroup 6 0x2254ac7cc151856321c5e38c6f17525636aaa911eab1701f4ac4d57b0c9d561eac1874eab0b538ca78953d2a1f543c556558389fa1522ac0cc97101a323aabec8b72afa194aabfc00b296955f60ce957baa421802abcd57728a15336a668c31123e31d2abbd4ef2aeb2254ab9cc3f17fa31fc63e8c511b762ea2ab8cbe9123a2f62ab7c899190955b62b7859d0be555ae45b864ca4e71a64939556984360b92ab3cff519ed55963c49212a4e7003c005927321b9558e1168cd69cbf397c65189031935554e2689552aa43028ca905561993a30d44938c78aabf2ff46288ce11751554e26786eea9b353646528c9d121e31e2aa5d2a90dcd0a0e030806308b5009e1419535001a009caa986f70e36552aaa9c027050654d400688bf0ca610440a2835306020c1c18795052aa6542aaaecca5193a244461a5553a9ae0054aa6955327ca1e8428a80652ab7082417255538f2e22042ce8028aa9b22a45964027850654d400683070372009c38d951ea8a3312464b8c8f18b632745d98dbb180d48666458bcd188a300c5d7921918ad397e48094509b77035c9b0427f912e2faa013c0270e0222eca9d4027aa9a0c1c185807d002214143a88dbb04fe397ca8f81f32a0a1e6c3cb86012aa623fc457836b004e017c98b80c907c212a2aa9d50d0cee118446c8aad155e295c78c9533190a53fc6408bc72a822c7442c848f2a870c8461555338e162254aa15531891e0e4ca97c943115d547e008953329a7221ca974e5faa62193a13fcdbb05065534180830f00fa005400880290a960184031859d029e194c32788872a3e534c72f88ff11021e8413f88ae9cbf534c33b8301061e01f423087512a1a554c46c8aad1d2a543c72f555380221a5c30086212aa61e64102827f115e250c9b495599132555e44b8c84aaa707cc44487510f42009c44080c506d624dc0789553112a305463e8c2b18fe31bc5e38ba91a4a555682d8ef8aaa7312464b8c8f17a230d463c8bb31a4a18d41e381b7007e016c55654d3a9a61e8a6ddc30f1b76159c5ca4dbb8dfa0a0caa6830b061e01f400a801108c214143a8802900c2018c2ce951f029e07cc3278677172a152434b861b0c0236ec3c08789004e346c1b588af11fe5434aa79551963a550c642554f9b0e1c2c60a8c8117fa31fc6378c3f24eb1ff493a5459912a32926ddc1e31b76534c3d34dbb86020c3c23087510f0a220401388ff1282132c94a848f168a36eca2c554d916e01f40089532aa970d4c1859549854e07c2aa3c49f09420032aa2c90329a9550e64b87c9193955065e38c7d18fe2ff4692953f9d2e41aaa9ec8d911ae539440194e6aa770c3c18387bcaa73225c92a553791121932a8fd51f2a6b06940ce864eaa3f00340dc951f060e54be44481f0aa3f00440a7865286671294251800c85070a0ca8f83330a32145403f8081096254bc25655338ca654c6a908600aa5f1804a859529869e544c063820900c954860b4814e866701fc14180812a3e12c41a784ad2a421bdc38d851b2a262e2419986a90d32172c73993ad29931e2ca964333a94e01fc04084b10dee2e24256952929920ccc6dc952da9c6225c5f28bdd17c22fbc5f48bdb26ce546a199c34f0f4a4f4c19983d70742011c08c8600aa5732bc6238c590c4e31daa94c07f010212c483f911a86670d3c3d293d307ae07c41998284a9931e2c9d653c7912e532273bd4f5194639dc65253ada75a225c4498ca0a75b4f1c5f54b89869e020403f80111712091444681f1275a0acc02f814f0c9d548603f82830102547c258834f095a0054008846100520184031859d029e194c3278887117619dc35486990b964eb415995212a52538c3d093c5046e08140f85529aa0624dc457552786e2542aa92cbe1120a2fbaa91cca5192e3aa464755218ea253f4a7a88d92a022ab474a88912a0d547e45b8cc8aa3b296c7b4551b97ca2f745f38ddf17b554663a781e91119545e4478c9caa2b4e845e2540d89265032a89d3392a230f3c1b755098ace187273bc91718f50a0e45f835319da22fc1418353002a54143cb802900c616746648e772a11543e74a88952a0d5436a788ca4aa1322fc32686a90b9619dc5c6865308220d4ca848f8b2a174f14a7655098f021e643cb808108c21d4419d888111fe22a41b794db11b22ab474a93c51cbf312462d8c971cbe323aa83cc7f18a231f472f8c3eaa0b5404a5fc88f297d540e26884cd110153d648594f51941242e480890b18f136ee6dd9500a52b0f948e04dbba01e36ec453490da52a2432a80cc83112a3282a7fcc7f101a31f279acc4918b63cd464b54fd994653ee4478ca4a9f3224c5f65459a8b2328aa7ac90518ed530e44a8c8289a70cec4a0888085070d4c45f8ced117e0d4c14194d70ca610440a2841b29860044a6086a90d322e34a7a85710f36145430080651cee134aa7bc22d1d5153d63d094e3278a4f961f593e4a9c73124a718c9ca9e70fac1b754f1912a321aa77c895190153b6642889917d953ae65294e998b61a0c63c54cfa99e3142a73cc710d06314aa72cc9f18ae1a0c63a44d3810201fc1728341099a134c2438f8b25ba0322a71cca518b6325c63c8c8f26ce377aa70c80d1de9537e64f8c8b1d52324aa6ecc8b0a523112a6dcc8711322fbaa6cd4d9193e241463a54d99206246c63d54d5993e) (ReplayFast.packedGroup 6 0x14143a880290ae254143cb879b0f0e54cc25484d1205a380ca9e44d189520c04183807d08c2132c26b84d105ca4b74a9e820915c201e2a9ed3c518f2316c65286832b6554cea6c8301060e118424789432a1a36a4a9e8457278a2ab41728c8514ae07cca995599810212c207cc027277a17f433786670b46195c45b9599034a23ac47986ab0d5e566c0dc956d2a0a03e4af7c00f2abf002c83e94b3801a52ca07cc8af08c20c1c18084a3092a22040e880f90026005428684ff111a1d3c1ab83eb0f4103e6aa883a7005215c43cd87872bd61c0c70681e501f20b94093842b250a53344688a9f112a3a64aaf5285983e31e46038c35191e32749428bd0abd72234af58f0d015257a2af5c07901f20d24af4c12707e9566645b80272b32237e00988deab3322dc79780270cde168c01495050f0e19546f7814e9d4f0d3c1a8807a8c5331e43148c5a91bf195408cc16d033a053a013d5ef034a566408c88bb11be1c3ca9d95f5004e57ac2e5800f1d4e57a2af9d2c106e9237eafa95992bde57cc9788119004e1d4446f850d23ff47fc50248dfaa6a4bc433b88bb08c257ac32987f90b96511c20d800f0f8628ec37c8b6111be2ab474a89d71fea50baafad5992bde046447995eaabe7566408c830f2bd557c644b8be8abdf529c08c55ed8f2e1e1c42155eb91761efc20d8652abd3002c8f84ea78f163a9aaccc1192a6a22ecacc550391764dbe187902326dd046608c9503117e1c3c32984191119579e5428a7f148628fc00b89f71442240caf2d5632bc33a5c692558b864224743fd87cb232d4bc645f92f0aa07562ca9a81190e36009ca8185130a32146caf0878b0ef65794258808100f217d42a595892bce1afc49c9553115d579e30080a10c4157963bd848f2a2636e4a6495a92b2d578608c851b0a26540cac595350e36009caf084b100f24eb4af1d3391d630d2c75855e18232146cac5871b2bbf4eb4a89c3452a2557066218bcb19123154ae08bacabbb1eb420255db992e301c647906b17a15766a568ca4abaf0dbc1bb88892a42194a966cc17259a2eeaaeac89720f9574e42089ca9cbf123c35495aa9213397c6528ca112123272867d0cf17dd48262689208ab2b187caca861caba3305c4018c1aab9f469c3275503823222dc28c851b0ca654d4a90958b092a124c45b81190e361c3c013864d111a1abc479869b0156272cab6835726720ddca51950307ce1e92798cbf71e622f02ae6cc7518e231cc5fd95631789572e99c8374ab1754d4ac584ad004e0c0418381190e36144c28d80792b931804aa2c0bf017a115c1728064a9ab5354aa2891d186d571e62b94dd0c3157162948e8cab8702ec05655c18a524412adfcca3192a311c62c8c8d1a4a14a4adece971cb900060008ac2a8e751cc62455ad99321f2c64f558baa6a0464387802708c222dc289865302625484ab586af0d362234055814f00f22a3453f8023006e27a45388167094e10cc48f8f450716101c99b8125134e4a444fd8fd8ab0f41f44478f1caafb30946118c2d1bbe30c2aabc42d080d49ce0938393025d332604084a68233009ca9a8119117e194c0a684190c9a3324244848d24e55316aab8cf69993046445f80270ca6053432684192a6a531466484af00f2555e27f888ca96f083ca854cc9917e127c66494b6a98b22fc24c849d24e749cc34c94b6a4e7223427f9566823354d4013957d298a561c93984b1256a0204185958b02321a5cacd950512721804a908653110e1d3c45783ef2aa615bc3d04119aa6a49cc25880810d7e541430095210ca62224ad684b101021afc30094d90cee0c04185955108c214143a895b70f4214bc1f78621115e4e0c08c84cb23860a149b481f32a1a23645568a570e16555aadbd50b25b218049c180bf2b6b515c3105273aa6a123cada95b71b7249caadcc34506e556deada95352b7219dc282950507b6180469d95210996194c44495bd2b7e14343cd95b719ed56fe3d094e3278a567c139836eab7b5364aa884610ea21e1c3c4950d11b22ab45578a571e3256f40f9836f2a1556f638595bb987e31fc5e38c6f210e3202adcc48f2b5156de05092caab6b54d4ac455af879e4eb2ad2c27f1941561ea62957d2a6a1184ad7893b2b4a12c4040830f0616562c33b86972b0e541481691ed2a1a4f14ad95349a6922f92ad9cc97180e2fb462d8c8f176620347e78e9b11bd561eac39598ab630f3c56e55afa98a55f4a9a95a50962020418783012ada220449b9504ab5b159c2868621014201e2ad2d5a5298933be4068cef11bd56ae00594bda97a41f2ad4c6a9001e569e0058ff4ab4b5414ad1c9371a75565e30f861d22965656076854100755316abe9535004e12b4254830f0616562caca95970d2e5314a85959f8c02346c96c80bf01e55316040959b298a567c3ce93c50a1a1804ad0c0bf00f1567e3a788870ca654848b4559b8ace560aacbc08112861afcacb959b0f3a1e84acec3df115d566e2b3850d0c4203b403c55979286564cacb9599aaf6194aacbc8870e9e180427e803b017e4eb2acad5352afa12b4ac58301061e020425484611ee2541449a95939b52542aac3c8870f06561a7b8c6772ada1afc44088ff128218043cb87990f0202bc29786210196039cac88c97186a32946478bd118f22ecc6248d25078e18d47628f70ab23))) (q (q (ReplayFast.packedGroup 6 0x2234b048ea724f9523645d80150cd6383c0d2800ea423397c1c988bb01f21c3ca9d92110962484e46f93aca42322ec7a293aca1d72a5c6074e5f872622ec07c870f2a76009c909866b1cbe1e2c3bd87930cce19bc446948d2ad243ac24b9210a1d7129cacc889721d64a12accd25517d955a646f8b09094d52362528f451d4e0d3c93ec35124e7481483e521391e639ca72fce5f2759484645d960c9cbf009c1c9866b0bfa03e428c88bb0e1e54ec2d18f451cbe48443d2961311be129a908c0f90e1e0e4c45d881d0f75397e7a2877f105a355ca46921291bf22346ab834b00ed19ae45d88de872703e42898392899313243358c75122230a2335c90f122630c2264cc7b193e249c61b43998cd601921c9c393034a009c32280f90e361c3c33385190bfa132472f877b07321afca64959907aa56e21ccc1a50d5222342a58621073233f425483f1205a135ca554e5f8992009c07c86670726069438d85a31cbe1afc04095992bbe12b272fc4c924e6009c33385fd01f214641c9871b0b461aa4ab69623034a55a49d68e5f2bc648441a48079096149ce264802701f2199c1c981a50c8a49cc35f93ad1e8e5662939c0f90ef213240138393034a191438786a90372574c187874f291a4eb2264c027277a17f433780f90a32199c1c981a50c8a1c6c38785a30cae1aac47588f30d5e2234acd81b92ada1d3c9398793115e0124af5849509921334006927cabd722341c581a5239257ac253527391e623ac0d292730f4a58849d696131e1a0d24aaec079094d49ce0d286770ea21e3c8ba944f00924724253800d0016467486e8b5d24e63b3c51a439381f2144c1c954d5a9aa5572a9ecc4918b6323c64e95c519494dbe0bb817906e90e4e07c871b004e168c3a886670a3217f4b0e961f07261dec3c9953d095256649b7854b0c3a5322a9ec77b29b2146438d84612a7a532430e851f2c4e31246478c9d1d1a3292b13d4ad112e58965f48be51d1a2f6aa9ed5132a790e4e2fe85190e36168c1c996238f4a5884b0d84a8ab3301fcacc5621a75a4ad61e895b8872717f438d870f0b460e4c25492b5275a578c908834915e90e4e2fe871b0e1e4eb49de8f47068a56e4324837507220e4c05682d529a65884527561fac3a009c2fe80f90e361c3c2d187510ef21e2c9d6961f0952578c908811911121952b0fd3ad0b46544c3338e770a3217f4230961f0c3a56fc9d69621a77a0d14adc837507220e4c16a8f4529a6192444780ad14fd587e2a5807f0b8255a2b0ec0270cde03e438788b71e5e583ab0dd6132759586660780d71739585ea8d8be8ac2b325c6248c5b191e377c64e5613a672528ab08c52901ae4e62b07c88d2c1b3d2432a536f88c248449b783492bcd582e971907c8ee70f2c3b955fdaa421952a93d5272bf34e1c64d891d1865549e61a8ca112463272a81c3d32b714dbe1a5921081f303e445d9503034a4dbca938cbb2b0b172c007552781f222ec013950326de06949de96090cce549c2d195850d7e12b467b85cb0f7e2de4af1950aab0b0694357957eaa0703e445d80270b4645acac2856f0cde17f49de850d2bf2540ca8295fd00fe01f40d0819d2bda42ac03b80ad0696542aa81c8bb2bf654143cd87872a060c3caf684ad2c123a9c1ed924b0caa469c1d055038b9a540c256907d28864f12afdc8bb221657eab04c8bb2c0f0a8cb00c7010f8557f645d936f096157ee0d0819d00ee0d4405655f9804e03e445d95850a1a4ef42b785a322d657e4afe8497092a57ec419955eabfb4ef445d95fd2a0a1e6c3c39601061e4742b00d3bd0cce22ec85588f51152580403b8ae12c0b54e460f8c3517da580e2169284ac0322ec9b784a6abff10d42198bd8abfb129425195fb10660cccabf55fb8b9a42acabf55f981f222ec40e8cfb2a0956162d188df0051549e07c88bb004e168c8b59527034a1aa49b7914b0c41549e01385a309a345ac30e40f9804e168c8b586670bfa4ef407c84d10c8a0694a8295850d7e02042e185cb095a12c498083db1a76132cafc850d1d4e549aafcd2ed111a0d141cb874f2beb4f14a715585aa0a13440d280270c8a03e49de85fd0cce168c8b586a9037218848a5830f2b0a54c425495f50a1a542c94b83e72bef4ce41b855f5a2d64bb4014874f111a004c00a87a106ae0fbcad8c20f2b3b4ce41bb558589a21aa40d280270b4645aca82862122960c3c333956d0c8a03e49de879726024bb44468399095155a62568941289f0c3ca2744d181f2009c9de85fd0cce168c23087512a0a134428687970f361e1ca85953d07ce4ce4570837706e208241a295e6aa7b12a4a99c9431b511346a8284d1004e168c8b580f90c3a4ef42fe866708c21d4497680290026005408c8655111254cca6c953d2b0a0adc3c49569256a5592ab4cd3b2b6213542659568aa7b12b4254894300fe22bc420839107be1d3c3d05533856e1e643c0924b2a660cdc49b88af1c061324ab45533895a12a40d08d1b2a1515c62b88c79122630d22b8c907120a30a2268c0270b4645ac33780f90c3a4ef42fe8667010201f4187830b060255b42688013002a143427f81190caa22243a795050ae24c043d094e3278a083c9085301926e45d22b8c4a903a215c43d089432b3915c63cc8881009222a4939930089a3009c33385a322d603e430e93bd08c2) (ReplayFast.packedGroup 6 0x53a4a9594fd2c5a5ba64478e6918f2316cb208a870d0636d2b04cc771936582462c54e980fe146428d85f52d79399ea8280272cd65b7428c87a500fe269428d85f500fa210438d870f0ea224fc1a096df1cce53a4356864f0336187ab73c46f181553a6b73879f29fa223ca74479f8f3e328ab73d52b121253f45908aad1566376c4b08e69183a2f3c6508c9b18663abc6024e69911e229c5e883b9180d399e444807f1cce15243a086929ccf222403e8e671cd20adc0a480e92a8a02b2b72cc1d2c8656fab71c19b0c9d5b7e34e96df0c9d5a3eb4788d4adc32694444864f1bda05240c9806500ee13bc16881f0acc339bc60d5015801a405483e42fd85fa3e1a875d6611e0a307c8758c12adb7225cb6d56df83261baab6ec8bb2a0a1c3c44696af275a22ec6ab91f0adb733145ea525991764962b6cc0c30c015b5eb4a800aadab030ca0a56d3853e0cac17252579176495a85ad0b518615a1eb439520ada318043779353024202e408b83a327a600e2b67c34507a20dbab66d33927595b2e1a4834b11be5b2603c94bcad8f22ec03f96870d5a1942b62d6bf11761a74b438650ad871464a8256c1869e0d4490256bf91761a6432656bd8d3a4902b5dcffb07455ae645b8652ad6f31c44eb8c3cad6b314c7418baaad6731145d78c0329ba3dd2163c85f058e215ab41c00b02865a0c03256b1887e302a6a8c5291aa15abe1a593acad5b223447b8f4910d605ac0b384eead5714a454796a999ce4d8a798cc0f17ee30942318f30ad4f2fd47118bfead4b245c83e56a398e6335c638518d82ea4632b50cc1d179e323464d8c3323563012b4fcc3108c6300ab4ec70b10b2550eaa18bc6ad37272c5ca8af4ad33028401b569787c60dcab4ac8bb2d271eec18487c2ad2330546628bfcad1f5a344018c031fca306ab46cc171fca2ffab45c83520455a2610181f0ad0f01f44219658ad0b01f44215683906a0a7c7c3546b86a251aab40c839047a1d3ab3fc20f06dd59f634b861cacf722545fe5679865e13aab3bc89717c159d6b22888907a20e7413982370072028495a56738692535ab27c64d0ca6593c30056719112221c10481f12cdf0b541ba4e69910e39a457a566d910e2bd45ca954b0d3a1a64006566b916e193432986010d625482b34cc0b08de2fc2b33c0c7017e4ce4032955b00ed599631080a11fe9598e38093db1f0d596609f81492cb201921fec3a5073a0ff401b5661986e309472d8c28acbf188444680ed0e0200dab2ec64d2c9e194ab2dc463186559668558076acaf316c6478e23189159562318c06aca7315463995851b9d59461cf839d006e09048a5564f833e5482b26cba30c5a2e82b25c2470749592635486ad0c422c2c8a590fd1fe9591e8d38652ac8b222497b564388f23012b20cc1f08f2301a910c12f15c24884095563f983e31246478ca1180e316c5d9847913ae0eec6748ce0ac7b15bc3725635983e323c64b8c07101a3312b18c64f0dce064cac45623982a11a4615561f8052168c326561d983e11a461a55ed901a3c12ac2cc1908d230baa62c331110152de005814e9cc31c0c0f7800d03d620ac47b8877062136ae2318c2a881b463c5f040279cc2144c01340f981f2200c3fe8c8881f3322c4068c92804f03e445f8e612b0a588c27f84fd002a004cb0e80270b46199c2fe93bd0a1a10342fd8ecd296e003cb158dab1076538c2e694c5068e4f126d5c8bf1c7a559444685cb1b5552de187830b0e9e1e84a5b948d2a15103607c88bf2c3a398427f80271c7a4ef42fe962309fa00543cc95ed2c6212bc225840d2c3e086cb19c3e706e1103601393bd01f222fcb0e8e6109fe38f4b1184fd2bda199cb1884af066e58ac00a8013081a5314b1a56318f320c04446961f081957b645f849f2c6658dc67d85c5001d55fe34c85cc9d9b22fcb1b8ecc9cc303e40138e612afe1c3c93e93bcaaff398401385a32c3a03e48b58029277a15bc152957f24fa1c0445f87bf061e57b42e5962f88e201eaabfc49f094257acabf4e61804e168cb0e963b01f222fc730870f0e361e4c2fe93bd2c465234b1796310ef6199c3c8963d2a5a58ae30e962b0c4158c60138e612c624ef2b1ec8bf0a9a152c3548eccac5f127c24683412c5d398601385a32c3a03e445f80290bfa4ef43c3950b068e52341048e60ac3f0d1cb0f563b8f161e5c0145639860e0c041725635917e195420d841105ca21e4b1a558589fe22fc3e1953b1976106c32a81a52b09248e64e8923186958de24f86af001d58d69fc82e5289e21ac2e6800eac67127c250800f0d5e20a42e656318e361c3c07c88bf060258be206888cac5b32546238c9b18b231dc65096098ffa1f2c770557fac1255fab15c6a9229558a6446835506a63fd2b11c1a51e5d587e1a9821aac3b009c2fe80f90b46541438d95fba91a4eb2af9c6ab2a7a0cfc47a4925abca31e46508925186957ae35788330b995796af28c33123e31daaf2c917123230a2a9ec6ab0c3952361a395f2a4fb22fc20b52118342452a72fcca3192a2f3c6468c9b2bca3012258cc010f96300a20bc2a50f85103620b840d05c90e4e1a3888c81f3009c23080f90e1e0e4c45d953b1cbe5234908878b0ef61e4433385fd277a536493e84b10956237cab488972a7955a65f78be917ca2f6cae28bdca4fb22eca9d95fb1e8a)) (q (ReplayFast.packedGroup 6 0x311c6508c8d18b214a42fd878f179e57ac602969b18665b741fc933904fd5a6e7b096a913c157ae45b9251111a3c741a7835100f13d861168f608bf73234623852918ee328445b87510f4a17ec64d85dd0ab6284c50c8d11149609fc6ef86d52c26325461995eb036e5b2c7158bb09cd3009ca8293870a3254f4a9588b70e1e1d44b4d878f1cd10fe619b893109de13ac17296ab2d7a5b440e083f8adbb24c48ba88fb0b8655b2b68c82b103a20a400682b6ad7b0f64803930cad570f9480392509cd34eb44478f45191e316c5e88c0718925aac73456b1869e0d4453f569b804e0934a8293870a3254f42fe85a30e1e14143a8969b0f4954f6a9e8dd70b92152ab4dd61b2a5622dc9d6888f1e8a30d46038f15076a28646a44f15991e316c64e8c791e2a3122b30d5ff2d622f5ab26c34b149d4e1e333824c92474e1c491563f8d2e1932a9bcce713ad134e88f90b511a90936b3595050ea25b7412684d30f1a1de43c795372c7e4f5c73b94fd2bda58fc9eb8e7729fa59164479635abb63a5cb1a563fa9fa58fc60e8c95188e2f3c6468c0518b214a440684791e7a0eac1db8beb2c874b645d8563fa9fa4eb444792d9191e325c406963eabdb307464a8bcf191a3014406906b1d2e3312a9bd3ad2cd65414b6e824d2a6e1c6c26987790f1e4f5c73b851b0ea2544ca7e95ed183a32545e78ca1191a31dc619880d1e0a2ab45598e9512c2393477c8221267a2ec2af6c7512cd65b74a8284d30f1a1e3ca9b871b049a4f5c28d951329fa39dc96c8b452bda229c4478c3507922f42af6c51b0e36544c3c78779151e2a1c5498ce71aa62584aef95ed2c86305c6478bc9185a3be45d556438ea258864068e5d11aa582628f86770c3957b66388c132bda30a2aefcc19192e31cc6178bcb1df22eb2a9bd66b2a0a134cb6e87510e361e343bc851b2a6e4eb2ac2c39d02360e92a9bd513121a53f4adf92d9111e30d46478c5b1892325c5d993b5101a354285ed64d230218c461c4b8991b22e24ac24ded812a452c1d14b89901a37b2269c24d2dba59aca8284d30a322e2485e93aca7e3171c2a550bda17a146c38d93f116da55ec4448652a7e34f5c85e89090e361d44a7e93f1183a32546238ca11936301463b85dd29f71ff4a9b53f18a36578c9eb92d9168a403c07888a7150e354c6ba8fe6a7af1a5cac450bd92121c6c3a8893f29f61dfca7e93ad01f242f49eb93f1183a32546238ca11936301463b85dd2a6f1f2c7bb53f1a5b24fc45a288a6a7af03e49eb50bda2d2031485e54fb927e24243a88cbd29f64eb496c83fb27e242f45a288a7150e354c59086772a6e4e141b955c58f96216226cc37309b20dd29ebca8f150e3c646a996351efe235cb7394ca97131464484875127ae2e225b6d33916d92e2628c87511712571464a8c471942582465155c5a9fa54ac48496e8971314643d2851b1712242438d870f0ea2571460e8c951942328c64d8c05112e1ff43e58beb1eee578cac485cf149e1a641a4800d2b36572c800966d2cb9571648494fd111e562462d8c490cee18b47f38d551cd13f9e7f3966118314fb621580af06e92e2628c89090ea22e249ebc77f29fa5b944478e5f993a323c62d8c492c8257125c4cb89197b242460e8c95179e32846518c9b186630143fe8f0520b63aba5c4c90929f6223c60f8c9d186a316c5e88c49192e1ff478283c90c5a32f2325cc1d2c86397a269c24d2dba59aca82870f004e192c28c84d30f4a2e240768037069e4fb444650bda2d21a5c9a986e897134bdc1a7835123e1134e38d870f004e134c0768037069e2e24ae990012d36186cac444d389a642f4ae98ea70749192ea8280270e36093432593d727db59d49d653d78ca65484b10464baa0a1c6c28d95df2a0a009c387871b2cd65b7412696c30a361e949f685fb0c964f5c5c49403ad3218029ebc6bf2ba6500c327824727ae572605380368c973dec26983412ba60adc753807b074a2234aa287410e7e02b432585cca7db59aca8280270e1e1c6c12696c30a361e949f695c90d322e2403d80a70c9d4d469a88be8ab9324fc2fa96d0a7db5414013870f0e3659acb6e824d2d86146c3d28f7b09a60d04ae982b72b9201ea6b7cd2f1501134e7bd824700f20d441d243c184820252126d6dd2cd654143a8807f1cce0f043c687790f1e152c6b79645049a134c73b952b29fa5ba4b7244d38d3a24ec0e186e8849b01f4a8283c10f1e1de4b3596dd00fe399c3c6854b1ade1c3c38d9645134a2224422824d0c9e1a74ab684d31282220416d965a849b01f4126814900ee07c49f6965ba79a4eb285fd0bf1841591628d871b2bbe01f43bc878f1cce009c4d28889074a092c008839f074e08843c68751121a596ca9594fd2c8a56fe60e94e92b7d59164538a8f150e339c6a996452ca5596e34e92a910ea1a74aa556459c9a58b64478c8ea9d311a46194ded982e11a461643c1adba01fc733966b2a0a1c3c01387511212146c28c89a50bea22246f6877f0a9659146b794fd07825b94b5e888f29c50f0649f96df1212538c1e094fd01f243aa1e0d52b155a2abc6ed8f190782532c60e965b2b7d399e0d196e29bdb5b7401395052cd6269444485190a361c6c38787a51cce577ca7486ad0c9e37b40a4819b00ca01dc3128dfd0e8224f4b7082d503e153a628c89090ea2) (q (ReplayFast.packedGroup 6 0x72cb6b80c8a7af4f7450788d5155a225c5ed916517c9283e6488bd318962fbc6048bb50a9b08b401f83ab01ae18bc90d411b9dae146c12687910f261dec3c5871b0e1e36ec3a894d5023615345079151ac6a3292507d603112e57fc5f48be5176e2f648188bd48a9b09346dd870f0f161dec3c98ed729aa5b7c444871b0f22146c08d8457004e1804ac290fb0a9a283c4a188af074e193c33b93d7183e32745e88ca5186a2fb48b1905b22a14f5eb01889717de2edc5ec8be1173244fcaaa88d4941f37f407793d68a9b1c3c3c5877b2dbe20ec3c894c90a9a283aac2c0c301720f84ac28065007243f40f396a8941f1804444851b0f221e2c87d954b0c9e55fc34e93530dde22a41cf80a12ca1046e45d92590a965b7c50786012d8e59f4310888d128633f408d88ae941f535445d96df24b2115c3a886012d0e194433b8a0f014a0d5c0f68f870ff2210c18182e500ca030cb7a8c8f193a2f446528c35180e08b45928e9cadeb4f74b768b21155a3a64b7a8c0d22ca305ab7ac89717ca2edc5ec8f6117a95b7e446834f06a25b0453f4ed78a3609343c887930ef61c6c6dd8ed707ce578ca89933906ee0dbc0629405252e0d248f689e9147628844fb8a95150a28d453885292a3f11e402ec3b700b93b5e126877b0f161c6c3878dbb004e5b7c76b87910ef6180496c80c72a3e5bc6ae795e78d5a1aa49c1854b0c41547e3c587910a36552c96c877b29aa1e4c3a8951f2de1552e2fa807f0b865622a8fc51b0c02031c03280bf25b2593c444877b0f1653543c887930e361d44aa591a10cee1a7445494512ce60dbcb768feb1efa10ac16a80f92bce2abca8f8f190442537cb798ea90f962f2473e8c2cade730bc6008c8920622f2a76bc8bb2d26496476b56f19286538c45783a72ddf5bb407c90eb155a2abc5598e991d2a3c644b08f312b9a4b34a6595df1fd633847f956ed9842324464f8bd3186e46ac60456eb8e1e22328fbcf0d1aae47dab6fcda107aa56e406280bf1b52250c73393d701e55b7645483e12341573eae7861e9b77093445b8dbb0ef61e1cb6f4dbb849a36ecb6e96e99eba5b8e1f3950aa4d349a45eb56df8052168cb2756dd9b76009c12696df2dba542ab70c89917c95b7e45b963b12524944030937711ee1ac4357882b296d5b7645b96dd00521e8403085a305060fac54e965d06e15b761fc9015116e1e6cb6e8c1f190a31e46478c9d17a230d4b2785fd2d7a301c7b0846307623a644fe92acadbb1e6c45b94932cd617f4b5e96cd2da3225463e56cda9de2254b65cbc7185646ac5fe56bd868a0f54adc96ab911a079456e5493912a30526ddc24d004e22dc387878b0f222234a49892d265e23e433b86b10d561abc7018d3b2cd64ef4b558dbb28a159ce6068c172ce6306a6ddc92d1c06009c45b88f90d5e1aac3588677265e1c3c44687910f261e2c1fc8d3b2cd64ef4b5595eb1b765ac66228c7518ae2fa43139218ad575a4cb03800b06ad36ee44b8bdb17ba2e645ea8dbb17cd524e12688b70e1e22343c9878b004e0fe480a94932c365aac5f696b119795aaeb609538ad530d041725673981e2e745f88dbb1831586e60f9603912e2f5aaf5c89717c95586005800d06ad524e7a28f0d069247de4fb89e9002e2a145468a21235629fa80ad4cd2ac132f6b018c34953b194c4d28f4887f322dc49591f684b708b49bc8cc4849b09342d195050e361c3c12d87790efa1dfc2fe93bd0cce0fe454e9015188e326c63b85dd1946307465094c70cae30cc234934304fe4a5c1ba8373111a0b5445d961b19794d0e63b952b18b24d0c9384a9d87f2541412d8779049a1df433385fd0efe168c38d870f004e1d4454e93ad298e39a499c95132a565ba4a494a9da75a199c9de877d0ef2195c54e929706ea223416d82d50c8a187c30e87410e7a151c188967115ea03ac4e54a9da98e53f44478c5b193a31e46248c352c3a1a0c9a191c687f3541412d8779049a199c2fe85a30e36009c1fc8a9d202b4e1cad24a9d804e093412d95050ef2199c1fc85a30e364eb445b95e32ce647ba1fcc8b7128a23e447b86b10d5e20e4005901484b709341fc825b0cce39da12dc3f9049a168ca82871b0e1e14143a88a9d0f1a1e3c2fe93bd0cce096c60e8c8d19462f3c9d69387186611a4af5929706ea0dcc16a961b180a08b47b089e119ce1cbc3fc8f871c9a3252b0dd2971e8a191430f80ed072a07c452755eb98ee311c651952b18b21e7c6e78d2d1c454e1eaf195cb0692293a12dc667277a096c9d694fd111e4a5c7348c1f191e2f4463c8c49186a58741ba863307920b544538a871aa63c1469287f91f0e325a734d2972b95096ea9594fd111e323c62d8bd118f2312429486832cae28cc4cd8a1919ce2a442b0873104b6229a54ec3f9049a168ca82871b0a0a1d4454e8c1d194232346518c9b100614643d28c470bfa199c63b85dd1cd24eb4b0992b5252e30cc7bf83731c5610cc55983a7176225847754e69988e54ac4b18c58953b0fe412685a32a0a1c6c28c87a50bfa199cb0d93ad29fa223c95a8c8f193a30d463c8c492c3a301c31983b5153917ee4018f0487f309342d195050e36009c45b93870cde4ef42fd94c7124a1e3cb6e96cd07f117ee013824d2a0a4e1c28c953d2a5615349de85fd0cde22dc2d186570e361c3c2828e69183a) (ReplayFast.packedGroup 6 0x1882943d5bb0a0a046c45f96672cda4b6401386012792587c33b8e61171a5a1c3cc80bf0ea259246d0950d072607947c585712a824a1cae0889517a2323ca7b8c06ab83310c6398bad0c6a310c6448d3d2b8155065fe8c2b08de5502b43c7a107d608144ab952e9cc319dc45f89a50c0202fc96c83472a7a1abc44694d123fe2e347309578aae755cc64053c9817e031cb3393c8acdb046c45f9667068e45a405f966d2ceb535c8ff566dab7645a405f80c7004e4b6408d88bf2cce4f24014961f134a58fc2ce86770d3259246d091ff068e2e3400682a7084211248d089352af14f261a38515258201949e491feaccf0d1cb755653868e112494a55d398561f4461755bb804e046c3009505017e031c1a388bf0a364b040328421054247c2aa4c00d04824f5a943cc531782309462a928717ed53466d083d51cce59429ebd549001949d645f8b8d00f62a76739824dad26210a0e0d6232a81046e08d8dbb049a009c0e093d72a161e1c01480610b461e043c485050ea22a74a6c860125b202fcb2e88871176554493a95cf0d5a1aa47fa86772ba6090c8cc80f10c42147ca868fe7155a534450b8c49193a2f445d98c790bba00fc2af54d1955e3c6444a95baa4eb1804b2e88bb2aa202fc96c94d92a1a59246d094d1183e312464e8c07192e49d463c54d1912a31bc6408c3f18a2534463f56499cce03cab13d55129b2250c6d49627190a32745e88c352c82297c64b5627a9b222546378c510d06563a9ebc1c1049a046c6dd802727ae589ca85454da78a15326dec0811b79589e3cb963b0f323d7c2d1806300c20a0c54e91c30c0202fcb2e96272b9e1ab4354854b0c4203c41ea9648ac4f22ec3a896271b525434abac5712ae9589e45d875111fe22a4a86836f1dde4664abad36521d6594c590880d29cd4f5e0e0811b1b76009c9eb95752a1555fe08b84e8aaeb00a403085a30f42180496c965d117659d4b78950d29c653bc9f595750d06557e44a8c6e953b222454e53d78236542c9eb8515049a1e6c08d83e726722b84aaf85fd277a0ddc10491feaabf4f5c28a9339049a0f9c0e080270c024b64063965d00ca22241b782d305b213a4b3381cea7af046ca858dbb0382093408d94d90f36250c6d4883b2bce55fc9eb955eabcf323c6428c9d17a230d460388031db1557ea6c883b2abe55fea6c894315ce5642aafd4e72d9a524a9ebc6772a1120eeb768ca48383093408d8dbb004e14143a8866710761e1c3c0878900521674b1893d70d32566c0e0950aaaab5b7452bc247073907068b4965d1176221cb1886990d3a574c33b95511112070405f91ed2cda01e4a6a87f9200207cca868b21155a2abc52b8f190e165a74640483b849a45a408d8667107658ec49a80610b3a1bbc45781212dc6468241dc24d22d2046c333883b00521e84b2e859d111258c434c869d2abe542c05f91ed00f20a0c9f2483b823620eca8551f7ad324b2a41dc24d23da09348b480bf018e046c33392d90a2a1e6c2b785671b76009c3a894d5234222a4a8691f71076597407c957f111258c433b869d11aa59449b2caad2c6a3a54966889509cd47de45d96c52d7e355c03c955e8a9b5904ad944e797fa11e4aa041c180c60d141ea919923da3bbc141836e823709343c8879300921dec3c5871b0e1e36ec28287510a36046c2fe93bd0cce53642a691f72aaa576472f959d26ca0fc4816812f0256138c27381c101c20b947fa829b054658ac07c851f1c61567660f8c8f193a2f445f68c072c8208b44018cc50756378a9b2d603112e2fa45f28bb717322f541168803076e11e46f18cc49cbf5364aec8e5f27ba225c9b28bdb0c4e2f82aaac78b0cce1e443c9877b0ea25b7c45d8645299241fc30e851f2bb203e47188c79191e312464e8bd117661cb42ee863514c634bc84f4e31912e2f6c5f48be517c22f9c7188f68a3ef1e2c33387930ef647dcb0252e9912e307a8fbc6670f1653643c8877b2dbe22ec32294c90c3a147caec91f7191e312464e961d1d1947deb019627112e4ba22a6c7510a9a0f9cace454d8cce53644a18da915ce22bc1d3854d141e4a5c44683750c8a10ac30e861f250a147c06596ed01f23b5c5dd8c1718162fc4116846f1ee53b5e07c8f7f155a2abc74c8f19209a532a507d4d92dde538a2a6c8bb23ed046e28d824d0f221e4c3bd878b0e1e36ec01387511dae046c2a686012cba5554507954b27ae5364af380c32b9e19dcaec80f92d5258d2af3d0fb2bce193a9ebc6972c61283e30080af0f221e4c3bd878b0ea253248b790fb141e193c33b921927ae240ca2853d7941e03e49eb9634aaab22243c8877b1b720f6ca64839f161641c407790fb0c9e1aa4b285365a7ba225c5ed8be917ca4d945f0454d91765b7c92c85f50c0202bcb4386510cee555447f94d90dde1a5c0e58a0f2432240c6478c4917a2316c5f68c070a9a2eca90ccc4518ae2fa45d7862f2431283e5078c5caaab22ec92c96870ca219dc2a595552d8e1884b3280cb2cc61fe4b548c8f17a232946039641045a235474d8388ad5352b446a8aad1d2a225c5f29585976e3a845ea555591764964b4386510cee02bc02495550d7e06640d1958507e204b2ac2d6b12d5231e46478c4918b6561465256a9ad624f7444b8a0f17b62f945f095858c4e3c0aaaad2590bea24e4b6286ef0392)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x542c1f5820f256a3d7459e91c91b4a55e28edc025277a009c32386452dd6144c08d8e6102420d548ed935a99ef4d946de80250b4656dc8b58e8703de19142fe93bd19ee005427f96d90f125c1caeb95652d7a542ab83d365004a4ef467b850d03de5b643c4804909fe17f4adb8e870c8a19dc32b80271976147492b87f9054a0b5416886bf0346066409396f721d743ac64f8c7b18ba321c6258c3717a62ed4b7ec6270e1143ae8758ab1149a564463c8c4918b63a7c64e56f789de22a427456d9a6ca00949de8cf70a1a56dc74387511bd25b64b7ad4e3112a5b7463e4cf7804a191c322802719ed5b66012864519761efc152811aab6f4d94aaac0250c8e19140138513277a33de08d8121235a0d5467b53658cce0092743c1ef004a19142d180270f161e5c3cc963b0092004c33785fd0cce55549b286ad2042542cb5e8f5f01e24724743555592525c429b2c02503de1e2c2d187970cce4ef42fe963b00261e643c086470c8a19dc01387512aaa55fca8596bd167a3d7c9b2557fae0a46b2aaac02503de1e2c2d187970cce4ef42fe879900924bb4b1d87810c8a19dc32b80270ea232ec28e9257194e1fe443582a505aa0b4c35f81a30332049c277950b2d7a0ddc1d3950d250f43ac5568ab11d323a545268f3129b64a1ca87d55f18f1536e6068bbf18822fd47b08c22a50f189c4eb86cf250e30b2954c309060a1d3a93fc6af0d624f540074b89824e0fea0f7d6f503dd1a765268e9e83df39849d6412186a60a842144025804e07bc27f96f724b2048401246998d321e82012c0250c9a22dc44480152982193c00992a909fe13f4289850d0c3a14442a6869d0f1257d41f58b89027e01941078b6d2a5d2e260a7952124fe017c93b469d8f42562403f807d1cce210434cd6ad2ac91536aa586e6804b1e043cc878b0c9a22dc44480152982193c00992a909fa1d4430e851110ea0094a86854d00fa399c12583a52ae915363c588890c9e053ca90927f00be49dca8540258f321e2c49b902d004a43ec3004121a9b659aca6d854d03de13fc92c96f7004e1a6403e808109fa005400985130a1a144409086bf2c9e180444486210d3a33bc4a18b892672542a677c8af23ca0f7c0784b8980fa0fbc6f8832f2afe03c234ec07d0f4256dc12391992a15048634c80810a1a14442fa851300fa19dc3a886970c02593c09088ff1272543434e878919de542c96c94272aed1a76a8688892aa219dc3d087292a16031c5c495551566258434e8c9717a2587461a8c8514be327234ec895182a2f1c640908f1d5e2ff2090c1210ddd1a6634c94d90cee13fc27e801500261d44289850d0a22593c44497130d3a5434b6c878929c6543cb6256d99286575c3d09565207a2d34b56cda12a151a76b89869d00ca5ab43c495f5041e2db2b56d7132bae1e84ab283db073e592496c950a8d3b575c34e95652bea1e841f19012abaf172c420469d87b60e7cb6c96488d331a6434e800eaafb31bc48d8c80a9b707bc45f84ff0a265c1a951d57d185d3dc644a8c3e97135b14aaa96fc8a9b5c245c496f703de13fc92c80271ee223fcb88857109fe13f400a80130a2223fc3cc878b004a153445b96b90d625ab22a6c8ff1a761e2c2a694da804b4ce41f392a3004a0864aeb454d91fe1e043c586770c0222bc1f8970b06621534b89c6ad2c555c4645b86af0d6223dc415800ea6cb5434aba8da12e253dc6b7b802703de005427f925917125c24b8887810f321e2c33b87512cd6593ca86888926ca542c6d491991b42219c43b824b1cce02047b89623112a5872b89d50d278a33ba9b2d50d26ca2c82b88c78b2e1f24dca83570d994a0f9ca56525991764962a83d6e3115d15c62b88ca518f6247c61b4b8983de13fc34e8699001e5a5401396f70d2e19dcb848b8907f21e043c589350f2e004c3a8860102421bbc43c970b2a1a33bc4839317912a30aa677cc971892323c62d961d19dd2e2649a869d00262e24090c0130c0222bc0b79317024207325c4c6970cee0fe449a878b0c021bbc43c970b2a1a1e043cc87970f161d445c48aad1d2a541c44a950b1b5258d2b85d18d262d5c260f796f7117e1e2c27f9707911a5c161a3950aae07235440696eeae0322241e8837090eb21d43734df1911237c26d5cdab18292e265c488d4adff4b0421056fd91b25bbc73793a4adf730142378c32adf330ac68f8bfcadef07bcb7ac5132a095bc62e185cb11015bbe6178d1f180149664d292592d26003ab6ecc51187e321ca83936718dd10569b389d683df046c0f788bf0ca6105473096eb2a155b5e4948b9083df046c7308027117e5b5c1a9842103de2232b6bd2f1241534c66988a12ad9b24a440e8e58ad8f242434d94c69f370d4c7cd4fa386a63e8ab62c0f911a95316415893129895afe600846f185d5ac60a58428ad530d4ca6b569d86a61bf49eb968784860032b3ac2a103e138de1168e36acdb32445e98c4b18ba302461b84b91769599e64589031921570678a95bb896a5852a68cc9d0ffa32929d2d3a518054f26616846f17fd4ddeb538bf6a50f06dc5d54fa3855a10a2730c11b117e009c1a38e610b4617f49de92c11f465232730c11b117e599c1a38601017e59d430080bf25b259b408d88bf2b76599c1a38027279200a4b0f93771cc253449438cf6a9a31aa42a594d116e2) (ReplayFast.packedGroup 6 0x14a462d5275905223ea92bc6f30f1e219c5608f869d9308b4764906a953b16a40324a2386aa4bd234cca230de61a64012927524ae2a7293ac6f32afe11c493a557f8a0639cc2e48a9c944753f434c8909004a1d4431d80f9275a55fcac886772d8a2ab45558aaf1d2a29a478c95b115f62d1c6468c9b194232549d880271d521f2c04b87b310ae16b42c684fb0b0e076c51155b18e221bdc37a888f14fe02fca46866d0c095646ac884712761564637b86f5111e11c453f557fa75a00943929575842a537aab6d3bd0c0955566468c471936328464a8ddf1ed2316434b8c76aa9f325c75f8c9ca9bf4ef42ff45358a6a01ea7d6c44b1f5a59d21c7cac1071e085a34cc6990de651161c993aca7fb0f949fe50dd8016437295dd3bd0c994a1e1a692ba873319a41cc5263801e452c9314f35903e39ca34cd4fd250e19dc3c680250ea21a6479a8c8d188e325462c880d13ae339c55788d51cee4c2633385fe9e6b19dcb16888f1e691a6694386770f1a1e3c01287510d2e39dc9d6834719522d149848c8d179e3254754822d180a1a640a680bf22a54c26654867726022a1c6a988d526122034b165309911e325a980c8a7111e2f441e68bb2a50f00949d684710bfe4ef410a872527624ef410a872523df1bd437b91eea1d75114875527fa35a4ef2193c971139e0c9a93ec6670c9943ae0f786249cc33b542138307056135be48095da8d334ec4446438f85be10920f7c6f50dee00da013cc8d1cba3252012c0250b460e3c08d81ef0ef61e1c3c0878922d600a42fe86670c3a005401388890d32542c1f38adc8d3322dc45f88bb2a1a542c4a18ae72c4d009e01285a3023607bc3bd87870052004c8b5838f0c3a199c2fe866f0f1201243c080270a0a1d4432a8e61234e053c0c981270d32521447c88fd2aa223fc454892d0ff21cfc1d1939f21d631e45e88c851892316c5d98c350c4e17747c18d6f213d43ae44a8bc7187e30546378c2b17fa177465dceaf1e76334a34cc11b03de1e1c3c48049004a168c337877b071e195473091a70bfa00a4009814f0326049c03e807f25da00548b5861d0cce4ef43c08657004e1a6465d851d0ff20b5416896f729b243aca758895299e321a34cc7810f121e1c3bd88410d31398608d81ef004a168c3bd8e60a3b7003c0a58654838307046434fe3832a4e6a79fcfeb217d38de60c8c21182e302c7f18bf09b772f046298ea117ed211644b8be682370e3c01280270cde17f49de81ef108a22dc47c925111fa22a408d8e371b76004c32a814f00fe01f441f851d05aa0b4c1bb950a9c6f00942d1811b108a22dc730486ba8de438a08dc38f108a22dc01381ef11fa1fe492880250cce14143a887930f22144cb75953d02360d4c1a683552576005c54a8a3b144229c44fb86270bba14a471b484583de009433393bd0bfa0e3c2d1884510d645ac30e8f3f111222ec45f811b0a1a1e84afa83eb2043083c1b94f3f871e00942d1886b22d6187433388450cde1d4479f811b002613fc2868655029e01fc54e96f49e7f00942d1886b1cc34ef42fe80271e7d21ae0f780250cce21149de838f0e1e1e44289811b1cc249f445f8655029a54b46c383532dd521160f780250cce17f41c785a30ea21e2c3cc963b22d6005430e8845111222ec45f970f2a1a542c56e83d52ae921160f7838f004a168c3c5916b0c3a58ec00987990cce4ef42fe866f004e1d4432a886b1e7e469c0a7807f00fa55b442293012a1a5ab4aba4f3faa16329ea46834705a65bfa435c1ef0f161e5c1c78655004a168c8b5861d0f320124976963b0cce4ef42fe866f0cae009c3a88cbb0a3a5a5420b8ca70ff2207c43582d505a6003c8d381932dee049c2b8950b1b520ddc1d38f3f2b222254a67966c9e7f15c463c8c5b194a1a0c9434e87903a32ea6dec7d11855361e01d80370c4533be6398927185d0e3e1c788ff03de009432285a3004e17f43338d8719de1aac356857129b258ec00993092041361e47f877b0f0e1e04014927f29b133be0128667277a19bc0f7838f11fe191c32285a3004e33bc4578d87202a476c99783ef200e1e84286811b26b64f4416884ee9b0f5c44b1d4cef804a199c9de838f11fe07bc32285a3004e15c4a6c95551b7a0cdc3cb92ed2de255b435f93010332211483384ee967b2f346458c03045a537a1c7cb3d0d561a5c01286470c8a009c9de838f0a1a046c8d6812106aa559a1c7c025277a17f40f78b3d0d5a1aac34b8e870c8e191433b85a3004e14143a88f3f22d600a497697130c42004c44696952aa233bc3c492a9071e22a44a1935b2a165af499c837703e6553c44a870b194a59046c3554f990e30545fe84792a9d4e7ea778c9ca6cb57c464e535ba7a210921c7c8af071e03c41f6950a99df1e8467788a9128656c4a854f3f804a4ef435481ef0c8e1914013877b2dd6144c297811b2e2604841aa807899ef275c2948f3e967b33dc357959b0d62009c0f783f91d0e009432286770b461d4433785fd23b64d6c3c3878900524bb40248013001e49fc4468839125a1d3c87f91c904422cf4093970526ca225463c8c4917a2316c64e8c352dfa2eca9b2cc15178e321461f8c8118562ff45d48b25007e4e7a9adce8719ee476c01293bd0bfa19bc0f786b10d5e009c1fc86470c8a19dcabf8dbb0026143400787a12d16)) (q (ReplayFast.packedGroup 6 0x1944b9dd5210c095ce6b9b86af0be53ff603080631ff95cde40e93229c9b017c72655b1892a56c2b9ac3e9025e0a041bb5733916e1aac47a4ffd916e3ff2b98c4970d6223eab97c0e1006d5cb65568e991fa1280e5018d24ae57053403d572985be0b6c14257278a0a1c2ab92c5f70ae95c8e1a2907f267a41c435486ad03715c8656495bea8f305341aa9478ae3f4e349de571dac8a4ef22fdcc9d186a17ec60f571b82de05c41b84b8d8fc62e329fcc2a104124fe2b3ac3532ce95c661838422adcb0a74210519d801e4672b28d3d1091213ba995c08d01121b528dac34f2655205645d88150fca3f149de91b4ac930fa45d85479817251e2b22c44f041e0d1c1b755ed9176005437f9372ab7f22ec95d45e19452178240acd01149e1bfc739452d902a14b4396555b8912122c86e45e1997e17840d786d0aaab0a8caad4955868e4b044aa4e0799ce381aa8bc0890116131286fc00b21bd255645d8423084205144aa54df8196043a981c3cf068a14ec29b9443161659426b7c6ff0a052556152806490f300cc01887308ee70c6c981469985a62552013c0272a0917c633385f08c972f1c7508bfc804f009ca7e41cb8196044a013c699117e22ec444888702361d440138e77121224343c793ad0ee6192c0e547738f1e046c3a889011ade192e1e788792e2a0e6480987f11539009e34c88bf11762224443811b0ea21dcc6468ca1192a307440695bf1936009c3ca8bcf0c96225c5f592eb29be30ca796c80d11122a7c54c8e951aa63cb439752f781da14dc01d52eb9e0a0c849758aae804f1a643b98ca111763254adf8c9b0f9622fc444888702361d4431d87a52b4a55541098725004e0f44b6792b52a2e5c5422a92af0c9e469ca90849125ed009e6238c8d192a203460e8b4715f6221cb728c05198a3ddc5568aab0ba6176474a8a69004e1cbc7cf87b30a3e148c11082910b0e1894a698503144a00dc04b8006ab7f1a6445f877311762224443811b0ea21e3c3c68bcf2bda4eb4adf83cf2e2a404c9de92db0c0a4014062820d2596293c8d38dbf0c9e186cb2455bf991a22ec64a880d117e30746508c332b7e3c145568ab31d2a2584013872f0a3e088499e8bb11df259f463b47738d322224443811b0ee659149d683e304265c54392836f255e17fab22c7730d3222fc45d8889110e046c3a893ad2c8a537e1e7893bae2a537a43cc93b079e17bc43c85e92672510c2755717a8860e7ab8ac063281536969de864e8ee71a6445f88bb110e046c3a893ad2e2a03e43b9879504261c943e395171b4a2ab45578e951bb63c644478c8f192e30d464e8c49180e3afc42b83b50aaa229aa8bd3f305065b3a3b9c8bf02361e94a8b888f229e32a4b0e8c3517a231e43b98bb2ae2b4eb434c8887023655d439287ed1c9a1fc2b89cc17101a3062b84cc9318e641a442b56fb9d2e3a8271bcc1b198a300a6d2cf7f1c6d1a6634c94fc9aa319540b691c48d33354465086990236225c6d28beaa1d703447a14da59e8a32cc9d846999aa2369464d86991212046c3a890eb0f2a4eb410996fb0de642843928e4d23895bee6238c1d191a200c6028cc5155e3c646508c952dca3da463b963f8cce58fa875cd51180a32346d28c9b10061d4434c8c1d121233145568e951d422f3a6a8c6991b4a242408d8751275a5c241a2888f2e261e5410992b507a23124062919f1766354479183cb186a544c336965c9aa3323c64e8803151e3544b7d8ce70d2e43aab89c88f1b4a5c249d6890902361d443d2914f18f232a431b96fb2e231bcc7a24637976618dc98056fb991e32744018a8f150e339c6a9872d2d8a147c33b96fb29d5467e10986f3233e1c9206fc0df006d5c3e6548afca3ef0d1439283730dea1bdc8fb50eb9e8a381c8755709a75a3694484869902361d444478c8f183e32746038803198a2ab474a8ddb0e5e08b45e88795189232a45d983bb1e455c1e38c87e7257935466478c49193a316c4018d50a28357d49de91409b4b36943f086f30d32046c9d697058e4a08541069372adfb3c3451056f59e1a2a12726c0c72ad906360018a2b2de906160c6818492db08ac4b64da58d324eb47268e77121a3694a7e4185830a044ab7ac5610ac616542f14da58f1e1d44b7a8ca11b4a35be5e88c8f1ade301cb208a65077208b481756f58f1e1d4448081cb1b4b0f3cb7e4389acba18120e5cc1d179e32546468c0520d608b423c8a6513ca0e041c483a7076e032c5d881cb1b49393672694fcac6b06c44b94e4da75a1a643c6878f0ea239346478ca1192e3124b1a96f52df95bfe33392d8adeb0e9c1e783d32c3a2ecc6928d551e4539369d686990f1a1e3c3a896f5111e311c60e8c8d192a20345e78b8b15f61d44b7e8f45074e0f3c1e993b118662ec404b8f05086611a45568ab31d2a25840138e4d0982149c29181ab1e6d5bf61a28f450dea1bdc38891f729155bee8758f44adeb223caf6411b8e2e046a8adc5dd22b55bc646c88d5274a200c9e44699a75a0d1c34c870d11195b6607c88d6ad930b5c21055558cee242464d8ca3192a39bc5568aaf1d2a3c64aaa56ad9e323da2b4acce719ad5a2e74a9615112e585ab36d3bd0ca5589eb7d8ca2abeb4ef432855b7a4a21bdc37a888b2b6e05348d694deab6f1ac435796c8ab6320ac1988310ab231abc99952f59892) (ReplayFast.packedGroup 6 0x5ceca0697798c3e4e2e326938b0ca950365e78c9b192a32843e58c8d0ff6307445b8c592e7a195c33693bd1b1630cc9d68ca9042a544c5d88c0501ae0edc11688052ac5362e2198e7d1b1623421fec2af179e0ad43d297772a0a046c01387512ef250349a583fca81b32546468c9b116e31648a7940d180a08b4ab18a6513ca5694654977d97625dee06b83b707095de665088b72d42453ca065777804e22dc32682af2a0a046c65093bd21425dd610a827e94cf299c53b5773892a125c86e577193ce101abb7c2150e495db660b8c1b18321fec60d8bbb1cfa302abb5cc8b2ed330c46018f6117995d9e6448c2f18023d845e5576198e606dc5d651d9982e306c6068c1923b2303abaec21325695d6e62987fb18ad332603f8cc8ae9701fc009814f0ca95a0e5ae84632539583e7b296f2855f5414b0782af02360ad401388b72d065cec15b57498b92140c03d573b80fe01f441f573992664c32b41d505055e046c01388b711fa59be3339762ac1f0abca8282b5257556de49992a0aa8b2de43e152bb8236009c45b914f25761e926a5c8b70b92352a909c3cf07390abe15782b5242656dc41f807d2a0a009c45b9544abdb009c45b811b2e7a19bc3ca960f116e4bec6a555b7804e22dc03f95052a8b046ca90c6552a42180a909d505055e009c41a88330de6046c45b8d51111e484c83e547799ce3a826a8cd510fd24284169851c9aa3529c6a895eca5774aec2fcc21121410abea82811b056a009c45b8751281a223c6038c9d191e31e41578c970bf21e545e8956319ce4eb45478ca90c6d17e615a888f18f2312431987a5055e323c01388b7281a301ca82811b0ea2135462d96150a52298c67393ad13362a3c2ff8f75114e19b45d983b5018a584c61a44d582360ad401388b711ea375c4a284d509965d24bb184950cde4ef410894450e1a583a157d50502360ad415787a50de65512157c027116e0ad4a82811b0f2a0abc2fc95b70a9e1bcca5e865128ee5cf2b2cc88b0e220dbab1ed6632d0601e2afbc3e3233d56de01388b711ea0ff44a242af8de622dc0408ac90f8a0abc0f6888caa8b4354a5ec66f277a471485082d31f0d51de09f91c5159a16a4b2c43fd9bae0ff430f540da81a23f2a22d0a10e4a5d8417253ed8cce35a4b1e86e903260ada8e5c8f9061e5d2a79ad477094641f2576cc15086630aa096c197034204b24aec00b001a472c502487787c657da437c495092e41f21fec4952e92452a15bc6672e7635a215ad505056a5114a828f35056b54143c6895d188e323401382b70d5631642948f1d10561a6ca9586770f1e2f3c08d82b510de30141fe936290df22dcbad88f6856b24c461988eb10ee21bc3c68c470d5631642948f1d10561a6ca958677183a1e3c5e788b70ea25da4b4d8c05056a0884433c73107fb298c4cd8e22856b0c4415a8f4515d90ad644586f50dee1c449d883fd056a02fcb3747adaeba323215bc95d191a009ca828c1d0f1a311c3c78bcf116e0adc4338c050f5a5d5462c85292d3630cc92b90dd24a3125c92852579056125447d47ad92ba009c45b82b710ce30146469505183a1e34623878f179e24c43d68c3318b248fe294969a90cf219c92884a521b9219e25192508f5b257460e8ca1004e24c4619843310ce0adc6469505023648fc64a878f179e22dc3a88dd708c25d8cba4865721ba128c6028f6113ba27846c889a719ce234420287ad1d410ade01388b72b22009c4ae9505023624c4040807f247e22dc92897630cde19b4b07887710de1bdc38893b1056e5514301523f916e1bcc40e87e127da1c9447d957524ad2576a82895d247e511601386b10d5e51140138b912b555116013811b116e23acadb9444a47f541479a895ca2eb22dc23880769e6b009c45b811b288a56dc79a8471093e1284a5e4ffd8fda1fc40a295f49e6b009c45b8d498dea1bdcb174caf8de63cd24aec02712ba54143c6878f0ea232ba17ec8b70de620743f08ffd2e721ef4b3182fd22ea53141574caf8d361aac65786b10d5e19dc45b888f191e2f44624907d18b614a44159767247e301c9b183b919ce3522bb4c6f3103a2b942ff5767995e2f4461a83c9114e2a1c55d9656aecb3cbcba8495d804e22dc4ae9250a96f064c0b394b6aebf199c6b486050dd65d360c99520886b438c21a9370a7db20743f0975e92bb009c9f6975508c254143c6878f111e323c5e88c4918b614a4ba68c07045a0ee44ae9362ae9b22dcba653ed804e24c449784612a0a1e343c7811b116e1d44bb193bd0cda223c6478c35183e2f446248c79079218cc4538a8715222a4c667899512c23d8460393ed17664eb49d9c34527654fb688881b7007e2fb42608115042a0d149f657638ca218140ce9520aec31bdc15b575f8de654ec3de8b790e49205678e882b093e22dc40a93f9a5e20d5493f45e7889e4fe22e6d0dd0f46179c01388291e3a1732baecf6118095d6e45b84a50946564486e53ff869a4ffabacc69b24f94ffe24e93ff27555d5e006800f14095d563559754a4ff191c93f5745986a31e46038c5b2e8a2ecabaac8b72e66187cac8925110564842ba9c07f010220a425388faaea352dc32a574dab225d32ba7c4a311ed5d3647a925110565d2e252907cae931aacba3c8b71e5d5d160db926eae871ac4b0557419a0201e2b9fc8b72e7b))) (q (q (ReplayFast.packedGroup 6 0x5d2c2a78dbe8d771bdc35d44e9842a522c9c687248383046c8e295ec829f0abc02e81c10f360fac27488b71ea217fc02e893b038213a4157879b07d622dc7a890211c9a56f49de8ca9008e17348e6974b0a9e053c942c88b0a05053e2e6967f2e521954127807d029d473603b807b00f25d422e6c349165a22340f5972889d30abc0e083eb0f3601743a884e90fde009498491cd2ef217fc45788890cda4ef42e68942a39b5b7444a94e289d30abc1f5879b00ba22ec2748f51ac3e009432685110fee17f49c644e9855e1e6c45d977907d639347a884e920434b6c1a580bf20424ef27a8c8bb1ade5d2c2a741c192760abc02e87510f42070445b95bd1ea21fbc0128e4d261232a42ff8603008a195c33680bf16124734215928506ca5534abfc8f911ea33248535285916e5d2c2fb85750aa2223432a81191e925cec47e51cda02a554494288d1153e2a8474c8f192eda4664bb44f51916e1d446ab8f51004a145428687f705c60b8475891fe9ea322dc6ab9309195217fc30180450cda02fc1b2866b1ade23f428f87f9239a40547a89199183e2f445d98c35180e0edc2318f3ca3332254b658c149ea3306c5e68c0318625a7c7a84365807601ecb9241c1855e01743d0893b0ea20d943f78025261217fc30194d9017e07041f3957f29b2454433681c126724ef4443888906de08248ff85030a3e14dc8cc91f70e5a339c55788952d22321a0e0d50d03822254af3557f855e01743d083650fde009430180bf0bfe19b4654804526125364726955112761d44457894326722cb48ff974b0bee15d428f85370caa3e4c08c96f7062646648fb91970e5947de07c87fb19314666a728b3c86cb01743d088bb06ca009428a850d0fee0b8c1708eb109d3355c8ff436580ba0abc6548603017e17fc9de93091176355c8ff86ff16a219acabf836306ca195416e88af1f2613a44a1493b855e0f541a2919902361e4c49d87118e221c348fb5199868a0abc1ea805d2e6e22dcade888d2e9a1fbc70680251c9a5d5c38181eb03ca346c8cc95b9094a03140795757916e5d2ca32938b1b415d3645b83451aae218c5a8879b2c3e180c05f96990072346ab9bc34507aa5cdc3f7802526125d349fa8ca90bfe180c6d48ae10cda250ca9492cb2eae03cc981861caeaf0d1403e849104964662ba6d7370fde009498487a10bfe36a433693bd1286083ca895737868a0f5445d8d5710c62d443cd961f23fe4b6c05f93bd041e56e2b37cbc517f646ac614563fac1e3062a9fcc93179a300ca9f8e36a37346e439655ed8de622ecb8255bd916e5de2ac9d69915b9563e16c82db06e921be49688f911ea20cc437551f80165d5a906c92d261921d60f980af2b710176157878b00ba4fb2438ca65076e139e06b920c80bb0abc3c584e71a4e543427388bb055e349c3cc878b0f2e547c60f8c4910ea5de463c8c5b0a5221c447f85712a162f4445d8863205a301cb20805d176521c62948c7917a2542c4318871180d547e27388bb055e349c3cb879900921e2c43a97792a3e15c444a94cf2a16563c4319220aa4337847b05221818a0fb4910551f855e1e5c27388bb2ef221d43cc878b126e225461f8c15178e31bc62885292a16218c8168bfd2a3e2ea2a7fce9b070d511644c8bd699e314a467848719ac63a5c9b1486387aa355c1a296bd111a4b2c37f969889cf0abc3c593ed055e139c49b88ff10c61e5c3a88871183e329464b8c492b0230d47828aad1d2a39744eb851f0c3a316a438c4e7055e24dc47f88630f161e5c3a894f1288a225461f88710a523142a22c61d0a3e2254438cc7f2b7a5112273c2af0f164fb44388863055e1e2c3cb875109ce307c6528c97189231e4ac094ff29d6316c29486271de953fe652861f0c3a22bc065851f074e397453289e5209a564c60344e78ea20abc3c5879910c621c444a8c87182a31bc482959309cd511663f96231a4950362c685e290e3199c37285ff10e200929f6cc7d2647225464752bb8a960684928c01301e121d63338d6910ea5d34300523f98ba203462a4d4ba6922fba685d4ff190d19a6334864c90c70abc49488b711f2564447a882b10c60094bb1866f2ec90ade74c8e95056d1e7660f8c4917a230d491f8c068acf247c61142b793ae536a157c2b7055e23fc01388b70ace531c95d93ed0f39245624a849710de0034005800f122a005a2b3c2b7055e23fcb9b802689ab207447a43fd91fe23ec49292572e6221bc006800b001e29c448b90dc856f0ff415b84d50f1a52fa26ac027055e0adc26a88ff0f46046c2b3892524ae4eb42ff8e4d0cda4ef43f883371a15159e45b856710d25d7a685d339042a51122e6cd0b2cfd159e45b966f11f513561fe82b70f1e52fa1fec2af11fe009c45b8751191a0adcbaa8c5907fa2f3c26a87a319064fb4492930d180a08b444c8beb0ace1fe44318ea1004a299465489e52ef9159e01382af11fe22dc3d193ed124a495cb9885cd0ace548226ac027055e23fc45b811b264620ac434882921ba5d7c928892487fb1e3ca8242b7855e531c15788ff004e22dc9f6879d023659bc15b973b11f50abe01388b70ea20ad415795052eee326c64a83fd0f2a311ca06963f09aa5cec6a595eca81b328464687fb18b2275c74a8a7b1ed249f463b43fd856a0abcbbb95050236009c45b875107fa) (ReplayFast.packedGroup 6 0x558c5f957a397522ff4bd0ce831d1e3922bcfd6fd10c55e76bcd914b012a346abcdc4a32f255e663ce8c5aaf2f08847eb4f838ea63e0c52d8ea09b93220c6e4887ca1871254861521587e24852bcac4952f2724a4bc8c82b11ed5e3e5fa9031177d5e36005800f001a28ea719c7530ff61f24719578b802600541ab45a18b4217dabc4c34f1119159e2b38c3caf0f2e9c48f8b9eaf0b313c48f8c24886312cc21852ad87624ab2a98c4a32a6153263bd94c8a5d71ff49754f9781de3e5a477c88711dd1c2631a870890df004443747118e1e1c42ad4c6ad2b51010604480409beb18e46fa4d1d8eee3472890c91122415e0e3ab89d6aac71d7cab15419907250628fbc84723ed08ce9578232a1e322d4878535f86a24d7a663c451198d41e648d9078a15b455c856454d8cce1532a64c7912991362e48e8d8a85fb32bc17e52eb923a4baa993c729264d2ae61d48ab899e3189c678436580460d92ac6c9052b193b362508ecc99b322e466c4709924e1c22437c35110dd1c463788710864f022c1934ec9877a3b22730c3471cc13eb61a98facac63199cb18404180360102a8cc6fd2a3137d63bb8df49a3b18e468e541f82ee507aa55cfdb2955421e4879086a2a322d48a8495d801e25729ffc8b927fd52f637994bc922b2454491527f8c8a49fa8edc8bf23b5329e0318ca6af0317f4b2e55f3916e57caaa4c34f2a914f5e1a993d6a6ff00549bf4abd920a2af2b91c3d32e455dfe45d8ac8ae8320d4ba055b78d4e56da8fbc72923ed496637f9258882f22f420b5591916e5642743c8b51d0d19ae33594a6ac6f0694b1b53e586924f92119c2e304655df62d387f2a6bb1bdc9ae53bb8c4e4eea874c8b521d1331e1a28cc6a32b24cc8ca50bb848e42ea79fc3ff1e7d5b2e25996caa4af24c492b4df1891e37c2511c8bf14453e6e45e8f9a9f4722f47d150bd913642f2a4cc6a12931504e1a49412a41f163c9074e918de23a42a23c8f3288d4aae0c992aaa55f0b8c95757778112022c263480f901e5db6118872e995f1f846575763ad821c82b5ad6b517fd4bde30f92f70c3954fe64f8c8b01f254fabafc8851faa17ca52fca5f17d144468888de11f9d5d3649688aaaa4330dc63d8bb5217e30245e995211db5513653d8a17289a427ab9bd7370eca1d745e65737988a1d7c5df5725980e3d845e8571197f63d845e256fd91765c4295fc20d257d5bb649688acadbf225c5cc56dd87e622cab65ceeb07662e6269cc463036e035c1d98e4913c63a644ca89fd02264f9c262803d17a20c4c69c56c1ad265512b48c3ed1fb546c62bd857d23621724b42ccc911f959be79788fcac2f2e7c2318b9aab7b078c3905337912e4cdaaddcedb2a973784724504f9272413aa6ec3d5115939261d98e489077535441d540b8dda1b940b99255832a07327f5c22d23793bae1d483ad173d332eb378c748baf0fcc45845b397a641345dc4431836e3fac4fe8a49155a3bac26285b30daa47f47bf842f08620bbc2eb897299771d945e34a5f97b2249c5f0486f81da4b2a157cccb14ee217a0e0c7c914bd053e0a78c8f2bd621bc157814f02364c246389065191e0174645891b0f262f240e088b7182e1d4492a8c890f96502c5ff8b09197630b2a05c79307aa1c447a252558d76354437996fc8383053c64795eb10de0abc0a7811b261231c4832879300ba323cb338c91182e322c3a881c1191203e43e58f7717fe17fc1ea83450e2219b4a0593bc838321bc08d8e4d0381397eaa5963090df4fb40a7c05d055e1d440a794dd02361e443c98e5f116e56f4984968524aa31245e88c5b17da31e42948627197a4cbc43795bb28e149560a782af29ba046c984805d0f22397c92a95bd112e4c9e5f48be117b6585ca8e8be6a4ab017415794dd1cbe5a140a7811b261222dc3c9889717d2495449688f911ea20cc9935685855e537408d930900ba1e4472f95bd116e1e4c0a78751241a4054b428c1f193a31245e88c5b17da31e461a85dd0a52189c21683212bce17fc30193bd01725a44b0a8c971d2a1fec53d885ead233544850820b14fd5a1615794dd02364c2402e8e5f116e1e44ade814f0ea257b444b8bdb17ba44fc2948e30abdb1bcc6a896c1111955c61d583c317354c9e5eb8bb717aa4c9caff957120622f6255ccab9251d579e64e832118f22ecca3891eba3d62b128a8c8f51066472a72fc2af29ba1e4c3c8811b029e01743a88e5f2612187c30e977929b2180c28f88bb0142518c83f9151295a03e47184e5f855e53743c8811b029e017498494c91cbe22ec3798d512dbd55fe01285fe997b32f460f554d80162812a6ec14f2a154086185824e9ea332744018ca4941f32044018c86927701fcb4244e98b4e1fda0a7c14f023617fc50788b7029e046c49d82af00ba4ef410a90a109d222a41f3957e89d34ef40a7811b055e1e4450788b72ef21aec72684e8856f3a5415b8dba9daf306c62b8bcd188a5374601969b1861283e0a7811b0bfe1d4449d82af029e1e4c02e811b261253647a888bb22a222244438791277a0854b8a8725074e0f9c1f687c72dda283c07c861f0c3a54fc065851f2c7e3b5c75f8a5b2ed93d46157814f02364c2472687930f2224ec02e87512ef207047a883a707ce0fb45074f518c9a0abc0a786bb023639343c89779277a13a627480bf239a)) (q (ReplayFast.packedGroup 6 0x1bf41a9800d2a8e20e4b5858bd893e4f52c5dc83900f214e459c58b9ae360742c5bc49f26a9579e61a8bd12bce3122c5ac59f0bed62ce41b85430e8d62c649b8d3eb15f4abc43f58ad9d32602ac55c07d00ee0d54bed58a99be60032c53cc3508de301ac52cbed264230d2c51c5c70b961d1abedd7db0851628618182ff0e91627e36e88aab13b0c141848748b1371b644555899848a59d2152c2a50fca1ef2c49cca53126301ac4bcc450ffa310ac4ad0b3190d624e61a846f038162461508426a0e730dc8398bd2b11f62040dc833f0e9162361878840b11700e401d874ab113515c28158878e961d1c1868840b10b14e49bf50c7a18e31eab58c8bf0e92090c0f396b1277d62063a58ffb0e8d33fe3c4854919fe6202c41c7490b921d2ac40c54900721d2ac3fc4a1093e551cbda8a9b001e547c0058b6120fa437c00b87d7123a3e0ac3ec3ed1a1d61ee32a814d083261bc4464ab98942127c23090e32a8e5ed454d800f00162d8483e90df002e10fc190822d123a2ae2c3cc5c10dd95b7649a87992db9444e1ef9112a92352447e287beb0ef615c5d94d9f917e367a5c6d4d517195b261a392c12d921fcac3ac75f1cf96146a6a8c8f194a327461a8bd1180e325cc288e972ac50706a6a8ca5190a327461a8bd10382325ac39cc91193e30dc6048bef17a610fc190822d157151de6478ca5193a301c02c8bd11ea227843af9476b0e31bd437b8078b0df1bd437b807ab0db5fdc22f4d9f86aa367ac35c6f30f89374611688031bc532ee6e88cbb187d61a66288c3f18fa2ff4bf78bc6997732ec63e5867946210a2c32cc2b120e55026ded00d2d7e11bc6de5863a5ce547ac30c01520ed594645f92f128d90cae1959650acf30fbcb3c585f8de60a948e287c2b0bb4794c2dc7a111556166023828eb0af22545d458558eba603aa36d835069a38f437a81ef28d9614e39182e10e3d614607c8d44b09f316c6478c4917662f4425c8c069f47613c0a58f531f4601dac27c07d00fe476ac26c21506e9612e1f98fdeb09360f49fa9341008a22a42be5847891a23e2c22cbe5112e323abdcc07f19c61284bdc973ab08701fcbdb57ff8662123cbff5841991e2f44603822d2a452bce5798b3f170625cac1fcaeb166e2dec4b9583d81ce0f84c019070b07708b45de5839994a5c9474d8b20aa435484610571198265c446145725983e5c9461a58378f32175ac1ac6f70edd5c66b8c842680b3323c5f68c3517a2016460358338c3e1874070853703de1dbc7fa4885910a21ec181833aabc3323c61a8bd11892560464b8c070eca3a8423795e0b0631f445f3582f81de452a7cccff501e23e62c16cc8f18f22ecc61a8c07192e06dc1d9846f140544261a99108b0575c0c9e488d8b05308846f158279732225c5d958258fe21c7ac11cc073043225c5ea581f8af615e42ce85f6aed75dac60d581d98562ff47b08bc6adcf0e0c82696e6b0371e4c1f597a8b02f605c68d5819981a48d45dd581783723682c0ac09528555cdeb9b8c8b17921dd4620581388de378a7c7c3df1f1d072e0e58624a0d331ccbb090690da5604635486ad001a56a2889c34d0932444ac07d5e11cb960361d483b1176d602e1d48382b013296cab154f7985a2ef4a7b8c2eb00f187cc02cb710ca90a36181828c88bf0b8c22f580383720e82c00c03700720e82bffc4f109d605c40e74de39bc6235abfecc87141e2a5abfdd6d712525644be6942ea9e7084ca7957cd917e5f3276ccca52b023b62ad6c9291cd54d3661a8c97180e2f443fd8f82971b56b4648482198fa32046438bc70ebe550240fc347117e1c041568821269a207c006814b084e2e3496057f5893603a46d04ed9991e30d46428ca517a23b64603482190420aac9a657eb8d32086416f8a22a2eb1ac48ba529b8ff65faa546c6f70dea4a6c00b8a3f14fe27dc54697f514415fde03097f6aff3327462497bf192d5fde02f87f2afeb1fec3e597eaafe75efc61157f180be085468257ef8a524d8abf6c7651ded56b661b8ca5193e32646048bd32b5a47dcbf5c75f2ac65fa652d8e7cafcf37841c357e587da5f82bf1c79307d64e9abf0c34725824b0c1b8821501820192befc725004a1c82851cd411a9e5ee4a1742998532428a919c75d24654a1e6a08d4f2f722d8254dc095001e452c94e928715355f1e45f96d712525644bda97c716b95f766a08d4f2f722d72bedd1ad05615f5e2ee97d6afb317746b857d7863e217abeac52b0e593d8e2948f62afa722fc5d796d712525644be69290af9f22fcbe757d18f16445abe7cbe92dae24a4ac890e32f9b1ac4be5c4a111f15f2642c8f3b098d5f1e35888f8af8b0bb44298cbf03061b4abe1c1b30d9d5f060d786d2af7f1fec2ee8ddf0eba3b72bdece0d22295eee019802f006246f2ba0c4a12f715536aa697b92a3e3506ba08355029a3502bdcc14b1f465edaaa6c49f2a8e1284007954caf6f01f435891db22e95ed624f84a116b95ece3cd85d6ae8322fc41a82ab2e821bfc3e257b18f2e22c2a59c00b001e52cabd7d67b180d5eb6a498c1eaf571e4c8d457918f263572b26c2130f2a1c8c95f93a70a1e5932bb9c931116e5eacac88f1d2ee65e42bd5c8b7126223e4ac89772af53084c95f828f05160bfc12749db836e0ecc72489db24dd445e3799116af4f3a546dd57a5977a) (q (ReplayFast.packedGroup 6 0x42bc455879b30fd0c0e39b914b0372129c83e8d1b266d01760918847289e0c0c5738d7b0f160174be697cf1132547a02ed44f060635ec57391e5207a4fbc091873700ba474c35892e2a89f5d544554303a7de048c18192d3116e513c47c88f70cee1ac43fc8b6125225e34a1790df0c5e5fb2a27c4a520fa5e749714303a7de211c09183032f9a2a6cbfd97d316c241f4bc6887121be56b444b97cea8970e0c6f0944a8607048c1818737116e159ca278799115a0e9cb3c88f90d622d74948919d20fa50bc94e937108c656eab3cc8b7094e23cc797544f82464fbc45b944f0d623cbc47c544f96c24a44bc6942f253a49ee43890de8acf22dc67d88f70d62129a091c303116e048c9f7882b2f260c046e4878b0ace2b9ca8545678e6e0c0c09193ef172222dcbcd882b2e665e4c1808dc90f321e2c03e927b111a55dc5948567289e46fc7a496b8ac7331bc5d48bfd182a276c628544f9b9200941c44567a3a6118432b866d0ace17cc3e3944eaaef30b45cf8c2518464a865de887117e549ee3cc878b23a611844458d9f2a160e2432b93bd0cda17cca2787c7255e0b841b783a70acf49ec2b397852f0e4a2c29488951dfa2ff2945cc71123e30b293dcaed153e3a54904c89530d12bb6468889515d9474ebcc8c8e9b3f2df40124303916e5d62091c737116e048c47a88f72e66127c251830323ca2b9cb0243038602128c24f84610e6e22dc8e9888d060622ac45798db0f360d8c1fa43038cee0c0c39b901528a24a846cf9672a3a719dc230849f09460c0c39b88b730e21fbc93d88ab115e636c3cd964f07ea0da41b5963927790c0e39b88b70606223405298da8607405470690af28a259cc1818d9fa05e332c59a960f0f961fecbad8ed717562ffc59495ba8607011cc0d920c82471cdc45b830f11f21aac18198db017222bc091903d15ce22ac8f28d9f111a474c857950aa3a7153c3d08dbf00f20d4cb024d9f8aa261c43f792090f410c0e184807d061e1fe445b8d9f23a6223418190af115622bc3f7802528c60d8c3014303916e474c03e87f9061e0c0c1848d9f11f21aac5a6854f25165e246d080792ae7542c993c51328c54a2e45b888d11f21aac33b873728a24a2c950834724194a86355867728a2011cabb87933036501c1ab528b8cee40bc1a383532ae636fc03c51d3916e01f43fc830f1ff60c246cf88f90d561cdc445928b23a64a7c45b807d0ff20c3c7fd83091b3e23e4355888b251649ee355867728a261c4abb51d38aa240540228a8d0fde474cc0f9209804a15d4c5a85fea3a719dc80a9451151a55da6cfc8b711f21aac33b87371b3e474c786911524f6482494fc79b11553fce7f98ba6a4f70fd445751d3916e23e435586771c1a42bc02391d31f1e606c904d20d28a1474e70690af11161cdc45b88f90d5619dc81793ab014222ac08d8602a05f4054b3994511996583c3e58ed708662ca415b4ed7985a30a4bf98c2499973b5c64542b7ae6e583c3e582b717562f246388c2d064206dcbe442b7ac1e5cdc66582b714f63da4bc78c228e6f24b48178737239f22dc3578e188e6f22dc496902f253e4a84007800b001a41f401d87371b1e52ca39bc00b001a003c83e873731161deca594737801a002c00786f10e6e547c6bf91d2a05f24b445b902f0d5e473c8c6c14f115540be817918d11164824bca92a1265e24b445b800b092a430c47c88f71c1a19dc3558ffb215e49eca2893271afe4832993d45131b202fc906d5eb112e4c9a817d2a1116e5d34b70918d24125e54950932f125a22dc906902f092a59e447c88f7008a19dc35583030aa2630c03c86f731a2607cb8598d8b1a31e84c6a58c3a31a24b445b932f25425e54b70920d205e125447c86ab0aa219dc90496790dea630cc6898d59afe55ca817c00d125a003c3818fcb205d5b868c686f30e021bfc8ff52098cce1a6c1fc92091a1d463695088b7111a5b840088353231a0034357922ea31b24b495096e131aa22dc446834900225e54997849511ee0c0cc6d918d0191635645b90c3001a1abc87356e1925a4a84b7088b7111a02acc6a80a52f2a636e45598d98c06046cc6bc7ef0049635645b90c30016634e3578654adc34a8445b96e12e9b1abc8e7922eadc322dc950932f125a4834b7090c3001e2d84ba698d313ed5d3694e932f2522003c7fa8a952e9a6354438978cb1ab1e44b5dd51f16124b9a7b1c62b0ebe3d8a906d2a1125a22dc906849307b61aac47b8b4d2d755b86b7098d387de3d72b3cc3ef125a1254b3c832f11f213c40b89006adc322dcbca92a1265e24b4817849500f20fe447c86770d56630c2a798d11afe55cc2899076aae75144ab996e111324c9ac68cdbf0f41630e997850d1612518a817d0df001e4a445b0883f253a005c51f956311ee08b41db8a6508c240babcad2a1265e24b445b959127de5e547c8800d21be452c007800b2f1a4a4401d962b152a630c5b098d110e22a12c68c49307b640a2438c52910e1630e3c098c290e34d8c1168870a54324b445b86b125414a9641892a4b19f1524c4058cd847e0f7c7ff8f84b197303460d8775177563263e3871f2aa1631e41887c4b18b00ec01c807931161d3437c8840ae971954326816d2e95630e41193beb18330d45e88c4918f21c245d94b95802a00342a48839172962fe1f68ad8ad63) (ReplayFast.packedGroup 6 0x17360a783eb1c6601f40ce942b2bea17341274e339992129c0dc900a937b0174494892b11fe1cdc45b86ab0d5e1ac447588e7137a4a7c8888bed191e327463c8c5b20fa32f41f9984b2f6622c46428c490bba14a47198c972c9e19bc9de91c9065209ec96e4329853e0ca4188529fa2224a7ca85879123314a7e8889263250e1bcc4468ae50c0202e40618357238a598a943d1112a15498e9069111a5b203141f6971f07da32a401288b09997300c25897bf180126f602e88e70d5619dc494892b0e6e332c88886f315ca435402389bd185a30c45cf8c29184a30d45f98c230c5614a48088a3314323d8c5de9217b03625724dec73700ba23fc49589290cee1aac4738ccb22221bcc57290d5137a307c64e8c79180e2ecc62d8c49036e18ac72485dd242e1b4a4dec73700ba24ac33b86ab11ce332c88886f315ca43544de8c71189e2fec6098ba7187a118c1d991d18a523bf24dec05d125624a435590a30e6e23fc33b88e7199644443798ae521aa26f402e892b12521aac851873711fe19dc4738ccb22221bcc57290d50866011c8e88bab173640c45cb981b2dbd47468e89187076627f474c8e49112e3cc4c0d8bdca3a306dc5fa8bf70bba18bc3698a4915ee4dda888d111231b4c5c61a5111a222307c63c8c071766316c31597a0a223524c888955e937b303c60b8bf1181a26f45ce5111b0ae59ec8c389fd1d3239249ef4ccb8d5e1aac33b805d125224ac47f8737231a332c3c991992222514276bcc31185e1f2c76b5199a1aa14649b5866d0aa217dc2b9511180ba24ac49486ab0e6e23fc33b86af222248328c6c73700ba23fc49589290cee1aac35791112a15459660f8c0708c62ae2888d111199640be6e68d97808e606a665c0451b2e59cca288ccb205e583c3fd88df1859365e3c890d51b2e19b42fb51119b4e3734abc50a3975e300c63a8c5718363f3eaa591869b4f2df417e8c2d18622e7c6178c25177a2fcc06b83b72f4a08b44024b7daaa24d3464742fd85fa466446fcbab1792314c60b8bff2a963aba17ecbaf180631d460d82afaed637848c3405d80ba0abc17e88df21e23e3c1ef88ad029e0fe635786b12bdd0bf615791e5253e0bf402e8737116e5f346a0910916fa0fe447c88f71a9e5f749439015233a19dc35587f900164a44bc6800f036e18d4a1780170eba17748b28a490da52df645b805d22123504be682af23ca4a7c17e873708c22df447a95bf0ff220cc9b08a9b16c2002c948978d001e498c8718a95002e1d747e7953713c12df633b86ab0d5e1a6cb1b97b515362d840059291285e5e348ce9015002e26f631581b70a5217748088ecb0da5237e02e8737116e237c47c88f5106a474246fc9bd055e479494f82fd00ba1cdc45b86af0d621a6c46f88f70ff220d49b8907d253a2d745b0800b001e4a44a17978d233a00348c380170eba45944fe48df8e6e1ac402e88b711e6129c46f830730d52ae660f8c3518f2301c5d98bed2222316a46fc8df2a15276e31389da92bb225c5ec48df855e106e1f588ae855f0174157837921e2106cbe6849d1a9e2a6a20dc8b700ba0abcbcf90f1083623e46a79742883722dcbcf90f1094a106c47a8833001648ba20dc4a50d5e582a157c2fd00ba1cdc45b841b2f9a350488488df11561d444ae83f911f223dc6a797dd250e405435587f90016467486f800f21c6428c00b832111325534857978d0a521774157495d91be017420d82fd0e6e22dc4ae88f510662ae24aec6af1571237e45b805d083644246a097cd05fa1cdc1a38b511e522b9c46f83f911ee353cbee9287202a1fe454d907d0016437caa6895d1f06005a46fcd412f9a22dc5be88f50d36405446f4b7d8ff220ccc3f48df88c21aac35797b515364a44a178b610016467486f8b29036e035c00b8321045a5f9c262441b88361a6c8c6441b8e6e106c17e960488371cdc17e9015137a017445b8d5711be106c95b88ae937b22dc355977891bf22dc47c88f71a9e1ac441a907d16ba2d8400590df001e4dc494e91ab002d106e45b805d1aae0bf439b8cc9083622ac0a786b111e6129c18388df0bfe180457895a091bf4ef43368ae50bee1efc44585510aea4abc17089bc88371cdc66488b700ba355c2a7841b0de62b34786856791be557220dd85b05fb0bf43cc8d7a85fb22dc02e881d11ee118469386b1289e4fbcac8873700920bf4b6b93ff2ff65f1c54d978d16c2437c294822d0eca1064871928f1b4e278220cd0df068e3ca4910841190e24a4217ec8b700ba207447b8d270d361ac49f7959105fa104425195ee88230174693869b0d624fbc17e88b7103a23dc39b8567060e1efc7e2821b1c9a542a181cc0f17e22eec60688711739086e5be87c480bb1cdc45b805d00fe0204357959111f223d419f87f90b8a58ac3268655277a199c181849d30f61064208841b111a086ca85936187d6591210dc7ef06820b940f2821b0e062b9c0228b0527da4054aa88ed7266e4d3664e934d19094cdeb9b933727bd3b5e6188ed7185d4cde9b0955f1c6a2ebc99b8c92a6c331145fa8c3f1f062efa99bd7bf1806296e4388bcc86070174357918c8247296c91a405d8e6e22dc091805d107e23d447b97330cee1ac4007800b001a50bc51f8303266e47945738ab8a66f2a6c5b0800f0016003400b87fb0e6e4a4406b93611476))))) (q (q (q (ReplayFast.packedGroup 6 0x5948858c1f06525bf437989d517da44542168a7f2bce144c6a883df07450ca6004805d0716059460f892b18f2316c6248627191e14a4020892911fe1cdc45b8329086a0f7c5664435993a323c624875d186a218caf3842d17d90e2e02e892b001231e44948c9d18921774647875d18b6189c2948737186a010447f88b7192e5854bfc95c10ff63a54aa88505237229ec4ea803d246a48cc5e883130f260f7c1d1828f04262ae2004c04106f20174494892b11fe1cdc45b85cd0d02442c4de96fd0de62754446911500120f7c454838b2e6e4c9c83b8d4f00f251ac8928ad1002e27dc51a8a71152a141421a86270bba0c848f5909e801326f445b80410b9a1bcc88a888d2dfa442c02e86811a9a23ac473800915f1353645b86f300824454b7e910b0d0257b42899204937b26f40208d4987aa542a69cc8632a1526f602e8929008226f42e64ced894623f2566c05d125201044dec681065222c43d083a3029d0ca602e80410d0224a445b83e111621e840a786af0d6223ac4738ded2c9e08ec19493bc8d030de445b849d1a8244246a789bc8b9b010439b88b70b9a1a0451c8acd068a0f547a286f5300202fcadc8371042a1c54726845a99970ef45cb4acd80ba24ac494920c95734504108828f05ba1c9a546ce9523b128e61a78cec8d03010445b849d069a1a047a9927f2ca12756020805d116e0f84458811b0c0602e4340814f0d5e1ac4475854f1bda36fc87e80788d031274a3645cd80ba24ac4949263027e542a1d1c6af0d6223ac6f6823b07460e741a88b4c856f3da45e5413f808222dc1a283d5111a383409f81eb00720adc11d84ff1c9a0c0cbab971d0c990c0e35786b1001d0ade125830d24964b2c5a688fc827f0f541a28d1b23360e72020c05d125224ac47f8737116e04fc15b8c3518f2059402086ab0c3a147c18198072f6660cc5be4303993a323c64b87fb1892601c3ae85dd1d7e3a5453d8857246a5544c258bd08083017409f82b702ca24a449588ff0e6e22dc02089d506062df20b2c8b71a824424c218a6720f9010602e892b056e31e44948c9d18921774647875d18b6189c2948c070e6e30d45a58b8f15fe23fcb0a97f9192e298c5328e952aa21f343e787fb132a29344f28a7b0b9a46e491a8bed00822f441d4922b0daa1a04c25974502ca5f5a15bc13f116e0adc3558a39300e60cc9434a39827e0adc355861f00ba24a4bdc8a390c3a147c49588b7300e4444a3c950b306a612c0f78ff52e6e3b346eb87f91c6128e645b8d412212299c8a548e989fa587a15bc13f00ba24a449588b7056e23a44eac79126d646643578d4891d304fc45b82b7306a23a47948347112e28e2474c2b700ba24a4495920d0b9b04fc45b983500ba24a447f8737068e444444680470dea606c8ba8a8d01ee275215bc737262e0adc09f805d125222dc47491090b9a28e453388992a99299e45b8a668b9b017409f88b712520adc4749109068e2d442e688952a9923a6a8595511b9a4e7c47496d094b7110480b48e991fe59ec44a8c7f25362f1a15bc13f00ba24a449588ff0e6e22dc15b8ed722125f7447588e914b65ed2533c6af1066296eb9086550dfe5caa15bd287056d28e6c218d41116e28e487186ff0d5e20ccb9048df8016003c011441983a205bc9db42b7827e01744948737116e011c15b84191a82442412788df2a1528e66a088b722ea28e4871814d31a526f6bdb8a9a91bf0d1c9b083eb111a4ef4a158d9f0bfd1066b68950b00ba23fc495892908320adc09f94ef2abe3dc4494955111fe4f7cbdf8bad0c6a4d849de8929125623fc29497bf11be19dca6048dfa0d23b2c808441997f62fd46658bf6856f542c023813f116e0d1c15b8d4122122d448ba85cd08322d822e6c6af1ea601ea20cca9b285e1064bc642b780ba24a415b9737165224acaa885cd17562f246388c5318822ffc0db862f064200fc06b8e4f1a9a044a2e6d551056e23fc2e687fb266d17365d68c0118aa310c4388bca8acf299c3d942b799162ebc6018c5714b6311209fc05d125224ac39b89bd029e04fc88888b107e6581209fc9bd116e5de409f428d8de64daa09fc9bd029e0174494892b11fe1cdc45b813f183e323c64e8c3518f2301c5d98c5b08c606dc1d9862b1c92035c55c89e31d3234e44ca89fd190a044c956803d17a21734146413f827e0adc4de814f00ba24a449588b70a324664301807f2bf90ade09f82b706073734a8542fdad064dc215bc9bd029e0174494892b11fe1cdc45b80451b4e46c4326866d0bee33246a7413f8e6e011c09f88951856485cabb413f808e26f40a7805d12521cdc45b82fd056e0c0c2b388fd11be5cec379888d027e195246fc9bd116e1cdc02e814f008e0bf4181856711fa0adc494892b241a1bcc6a788352ac222322b3cf2f1992129c0dc830105120844afa93bd2af50c0e15b805d125624a439b9538827f1bcc09f8149238a56f41ab42b780ba24ac49490a3008e23fc39b88b730361aec46f82b70de63c341818d4f0a9e2b34b7a89f7235627a2181c6f31e1a1aec664854f159a159a15bd0a311be2ca4b1f87fb060610cc15b42fd80ba24ac4948047137a23fc39b88b705fa38cca85828d916e23f40a783eb051a01f4b9d942b1aae093a146c8b711fa053c1468d4f0caa37bc917428db02a3fec1464e33aa16) (ReplayFast.packedGroup 6 0x191c14e935b128915a645b85690e6e23a455c47378de2144cc1a873711192ae645b8ae091d315a400486af0d62560cc4086f12a0915a600488b70ad262dc474882311fa12849df8ab92a0a60d4b174ab98df662ca474c56900821bc438f98532efa530239bc355311515a635786b12d6204fc020453d992a320c3e88ca084ef4ef43368647053a0cb42f998af084904fe35886af0de2614c3918ad1310255d410b83031a06017611e948080830024a8240399e3a2244a8f40098012010401c86ab198500e602080090f0e51d445b805d0df220b47f087470e9214e40f480391e1a542a02ec05d0012010456c87870e6e22dc29e813f106e27549e1839111f904fe29e8041001251d43c388ab27de554402e892b11fe2b6439b88b704ee5e0432a938b0c0204c432b813f0292002c20c883928324d5423081b90e9a15a4093869d2a1637348c687bd15da524c54c84332ee11ef663c8c0718b62f4460f8bb3064239246f09144827f1e1ca3a813f29ae0d24a85453d80820024a3a878711564fbc02e892b15b21cdc45b86af0d62239c9df82770a1a14f403c86fd29ae07a43a4453d8f0e2b64a3a82772f02180432384190a7a19ae6ad950a8a7b51d43c38ad90a7a222c0568ff1317e542a29ed3bf111a62043a48f0d015215a411e95e884ef17fc33685f70afa4adca85421ba2ca30d202ec04100121e1c455892b27de2b6445b96a900ba62dc10d807f106e14f49e18b55057a2ce4124888b298201ecbd98277029a03dc2bc85fd0159086e7a9813f827e1434011803b303d04fe2ff866d06ca17dc29c857280bb22dc00496a900821e1c45586af0d6223ac47393bf27f262ea020c8b700821aac30f938b00121aac30e8545116e5aa47a98ff48083002439b88b700ba010437c882d027e19ac35786b111d2272cac192a904361ef2335c82d0df222dca4289d50cd615245c287472a320c2cab248e9808204fc004882d0df222dc5728388827f00247f0882d0df222dc8848d4106aa299c57a830323b5010602e80090e6e22dc09f80410de21dec44688e91572144c56889d50caa560cc6780ab0e9601f467f8ec695a31abc35898ce9573614c39193bd06c2078c30280a506ad23a645b80090de222343bd96a907260d54c45851330a61c8c38f9077277a09bcc25860512ca5fdc0644041801248e45688041027e017400488b731ae2ae4474961f0026005437d888d26fe0fac1ab4ab980822b4400488b70d5e1ac4ac18ab92c9d2b4600492390082002445b98d715a22b86c5b961f0df662cc8ed4ad18082635c45b80092d521abc358958315724bc4455988111ce1bec01c874c957319b497687ef004a6202020c00924722ae409f805d00121cdc45b85ff0c061fbc9de804122220fcc05c845715a2535c0f681e305ca0d04040807d17292b461ab888d0df6482a020c603161a2ae409f8009116e010456890fb0ca92b461b180bf111a535c37d91cc808317fc32b8ab9261204fc02e80090e6e19dc35786b100821e241f588ab28c6239c009800b0a9208f43a640418d3a4054aa88dd300812ae694386030e6e04fc02e8009116e2ae41f5950a95735aa41fa8393017e1bec8ff4a35912a41f239dc35524fd0e8e1a3948d089e0b4c213413f8012360c1d18009137a04fa1d1c009116e0e8c39d86f10ef6614c4edd3bd07111cee004921f001226f439d92870746343c02e8737115e17fc30188ff2aa21a7432b80af231a28d463c8c0718b6312460f89db176528d639b8aed15422a9478c8961001226f46e9873700ba343caaf8897081a2b8455c8a35159b22dcb374ab9916e48ba51ac7f910ae39f489849d5906e5a124dec929207d1cee39b8009250e487c33b83a31a1e01746e988af0bfe23fcaa8865700821a7664e90a3186101063408aed00822a8c6148c250d3a308a020caed2abe2a845518aa51e3229344b080410642393c5fa8eaf18191a06c608c84874700246c183a28b9b208c67d43a3801222dc90f950b07260e3657086fb0dfa47fa1c5c41925b9017600488b7086a017437c882d1fc2445471e8af51ff22b24bcd93bd15e20e2202ec8b7001210d402e83e107aa0e2c378877b222a4c9cc45438b80ba002445b838b07460e3435795830b9a19b4b2745cd80524bb4181883921fd0e3645b88e92c3e1becba59465111a23e41c688a90e950e8e45b8009086a0de471e86fb25da587c33686af0d624bc403c8a9a87170f541f080090c06518c87d83510142364c35786b10016128cb25405d916e002421a85cd008e0174378877b1e8e4454c4588ad0a2641dc1d18ab880bb002402e914d027f635c458405d916e00242e6805d001222dc4588603071604fc35786b1169a605ca3145cd8012360c9434435869e535a1c5c009116e22c45868603027e518c1a2975729ae600209fc351222a028439d83a080bb127471e834d0dfa0e7ca088a312fb501065e28bc1238e2efa004c8b700820024355861f00ba4d2c97b83331f2e28e47eb950a80bb0024355861d008222dcbbc849d1c7a1404a9e400980820174494892b116e00249fa838b1a7204fa1c5cfdb0f2214649fb8b65233104fe0208d4900ba24a43f788b1004a4a1c45b80412f7a04fca314329869a49fa004c04100ba24a449588ff0e6e22dc0048c8f193a30d463c8c5b189214a4313875d0716)) (q (ReplayFast.packedGroup 6 0x52e23d1ca191f6a17fa09fc88f1891021609f88b724fa04fc04288ff00122494a63803903a2053c3d1866f277a19b419b8cb92ebd074647f8009124a22dcc234085827e22dc93e8084814f1d6c3b08c44810b04fc01c8009116e02146238c9518ee323465080a703a25dcc64d87fb0eba3da453d8e95112a320c32693bd0cda4eb439686bb042a147caf18dbf1b0d0746053813f116e0744bbc483f842a1fb439341d19536029e00480850072029cbb980390012021405382b5188e323462c85292a56328463b813f116e30cc0e88c1d11d21e8c33793bd0cda54143f897f1042a1c9c44585052f020dcc1d38d0313fa20fc60293b3256a2ec45e78edb0eca00fc230856111fa284c3fc8ccc907f5a6c8c3883e9a07307464685291d32285c5c493b3256a2ec45e7876522092e2660287ad1c9220feb248bce891b26b465f4085827e22dc042848d2ef1072e28f85570395123647480850f4619b49de813f007222dc1a392c127022e2424689cb2ca6375c65384212f7220fc150959527092e260428a9b91d222dc1a3888d0f4619b49de813f007200245c482b51536340c9768ca9300d340ec1a8f531b0e1bd466cc51330a52a6e24e8a9a9713002445b89452f7257cc47c4085911e02125b6c335041e0a3a578ceb12399021600480390f464ef40e8813f029e23a4042952b0cde22dc6478c5b189214a43b094bf0fe25fc410a86f70dea222c3938a7f0a0a5e04758837305b60e9c4538a8f1432339c2ad89d70b9e39e2042d52b111e323c64e8c7918b65fe43ad94bf0f8e570410a808483a300243d1866d277a04fc01c88b703a2123422589cb11d25b241a38ca7084217f41698b6d0f4a1c9ca8249cb891a22dc49888f883a31e8c33693bd0cde002445b89cb0bfa23a41a392c1194e0e8ca46837109421274a57820f03a201245c449cb801204fc01c88b713960ad447495051ffa55d43934a9b916e0de41a682bd235a20ac414814b1535272e004813f007222dc4a289cb275a0d1c2388cd9111a429cc379504939704fc45b88f88f4704fcab5438f93962fb213bc6f704161c8209fc03900121abc358869b027e0e3c33793bd0cda17cc13b88ff124a2bb419b8acd092a531495787f105ae13ac3d182792b6109de34d86af071e19b42f993bd0cde195c09f800900721aac35882b515e243746238c59194232344158acd065a09dc2948c331b9221fc60e843311d61f1c3f882d711a2320c1888a9f0eae39ea578c13f0072002415a869b0d5e0e3c33685f3277a19bc578882b065a21fc65cc7f12a0909de34d86af116e20ac24f8276871f0e3cb354af9959a52e2576cf1d15a35a948ce438f8012541435880090d5e2a5486e88b7306a17fc289838e959b20ac49883311b912a5600486b10d5e22dca5f93ad111e0d1c83e888d25e261c2538cc8918aa310cbf78bca94770d4c00682a72a8e108209fc0090d561a6ca9580390cee04fc32b96c7014e28864478c8f18b631242948af888bf0fa49d3413f916e593c020869b0d621abc3558039001222dcb6385ff0236144c28d865325e20514032813f06a6082c00682a72a8e1bdc7d6872108425b2422f413f947e005c5388a951476288453f87cb2f7d029e64a8c9b19421f2c6238c59192a31dc64d97bf191900e601c86ab00821bc405388230ef2375c6be8acd311d029e02080390d5622dc053883710725de445b86f1111a1aacc1a835523b6361a053c8b700821bc444680390d56029c09f866f1b250e5ea188746814f029c1cb44a7829219521cbc6ab00123362053c6ab116e37f46b4967d014e066c2a385451a0600ec9c595471bad04fe45b86ab0c9902ae41686f92efe4ef201cc039116e04fc57680410de222341cb927d01550e5e45b882311ea23f4566874912620e5c25340ab916e0104378888d15da04fc01c800915a2193432a866f277a02ac7a4985300fe144cac1946b19723b1c3a549d58ee230fa253c8fd13aa129c37d988e894f23f425389d5061615243a64d518ed2320a65ccd51197201da6a8c6fb0dfa01da576c13f0072002445b80410de21de44468b6515da19bc3338ad11aa2364c41b873d2ea219b49d695750d76578c28180769b2722dc47e97472c1935460048aed0cce01043bc88b7027e2b443378039128a473cbb288f89a9f30746c58c32972b32745e88e7d18692d9638b802495a320e49aa88f5092a251209fcb6500821de435786b1172a1bc409f851315a1353679d91dc9a93308c5fa91dd177d34e65fd8f5718512d9600486af0d62561c00486770d362bb432b96c72a0a1bc435786b1172a22dc4468b652d5e01e25b2d5052a5636fc28f8b65188e316463b905f19352d96a95888f15f3327463c8c5b1e1e3122578c6af0d6252e2576c0392cd5272e60f9557186900e645b80390df220b46a097210d5e1ac44e54ae1817e0e8a39dd51f112243722b4c49f0e7601e21c7d2f100f100e601c85690ef2010201cc569001222dc01c98b700821bc4c1a877f111a0d54ab593bd0cda199c66c883723e222dc4468347306a0024289800f2f9a12840a58945071e4d6c16b8724807322dc01c86f1111a0d1c474c009275900e6357856900121e9c01c959b004a367c9419681060500e600486b10d5e00e4004869b116e127c9ea88e90bfd2ae65f08be91c9e2f6a474d3bd0cda) (ReplayFast.packedGroup 6 0xac22f8c42d08ca0a5487b9054832747e40c94577900241122b4c23f2901129e3e7831d10b1117660c846318010ff66d58bfc87f31bf411c988286072cc48b88bce83a3074464d8c810eda31120e8c1d11aa2311a15ac6f1269d07463b389d48327545c18f8969085e12fa090c77b0de2620208cc42b28fd029e37c8789254900e627584f127a24ce4171817108b9002601c80a700121a6c49785f0808310640934009814e00e400488b7008223fc49288e90326495c0e881210a2a4ce432686550cde4ef419b830302310486053804103260744004892511fe22dc92b88e91c9a0fe4414864d277a0cdc22981208327010415a81928607029c01c83031b890ad635886af014e002415a892487f301040e880a70012249492b88ff07fa0fe4181d1cf029d0ad64158ad12ee5064e35886af014e002449288ff116e5dcc47b849515a1046618194b7023213ba090d751092e13bc0c98654808300e4090804082cb30745c48c32808305949de866f11d2002401c80a7056a01043f8865082cb0594ab540438086049a1fcc0a7126200e445b97312e7e19bc9de83371b8a5d42181c4a72ea1059601c812102c90ad63c182b482cb0594053803900821e34474834b25b602fc9de85990ca1059601c812111d21ac435780a700720024726816506060254006803b11be15a415a85770bda019441f83f88ca308543934569904634520b2c8e91c9a029c01c804130e21fc4785414b894609041a783a4814f22dcbac8039014e048628c8040815732046378ba9178e550c5628c2a814f048400480a702ca4ef4055814b1ea615a22ccd2af275d052e4748121014e059405593bd0012052c2b4c14f102a54121fbc72d191d052e09080091a821e8cba0814b0e750596ab580a7824205940538041277a19bc45b86f3297a471485088352a890ca62519466814f029c0b2c6b10d5e04840048d412b0d048600488b702425b1c0b24121916e5d6400480392d8623a41948121008200e445b8569029e393445b86bb07ee4ef410a98530e4e1bd49578af087ef22dc32883f72e7915a63be86f10d760214786988a8a6b58e461544718efa1bc4c2943f7ae76067447e436586260b92194c121116e23a402084710c9a052e01c8519068e22dc9de866d089e052c1c583291476003c1b2438b893e5b92194c0390a3222dcc37876f0a69052e45b84a1029646b2090c039001222dc33b86ab008214641fb8c95193631dc090838b2e1e32a45d883290cae4ef4336821519421f2c2b493b12bc63ac4619842b036e436c468456998b23d14c298c050f2a1df406b8bcf191a558c11683b71009135674a9562871700241fb95a4865300e428c80a6824300241fb8f1d0072010428c88b702420e2c1a392db09a90a96740898c824300241fb8f1d093e00e40208519116e0a949de866d0c8e0ca493f829d06aa4d6c090946287ef00e402085190d621abc3558677001222dc2b493bd0c8e23a4b878ca9042a0fdc44591ef017e002c75880ad255e032c7f887270946509c3a89301150e2aec447861318b50fde7a298530ea21e549808a87157614721c5c6470cda4ef401c88b7068e2b8422797190d621abc181800d06c90ca624e8328824300e428c860301721ac43558009093e61c4090936b1b7e1e542b683f7071515a601c80410a3222dc3028a952cb914764478c5b17663f7460344d5b0e222321c4c6f10b310a9602090d5007104fe0d690168243191c9de88b7024215a2053c8b70711021629c85028073002405382a5007204fc0a78085116e0104379864d0cde4ef48e28ca12eea1c82152c0a7010a00246a087a32e824372053c13f010a22dc05388ff09aa04fc0538009116e059693e94c6814f04fc45b927d027e021401c8009116e029c40e82b502ca23a415280410de61f8465791172fe23f243908f871d0e57d4b1e8b78854b01fc326866f277a19b47e290ab0be621fc16882db05b21474758807682cb00e400482b5010a04fc40e88b72b7e1e8c15e80630fca0a944e585f310fe222c16d82d9066a596a053c13f116e223c0b29779014d0dee10a90a0814f23a401c813f111e05940a78085001222dca9594bf0de63d146038a211892327463c85dd191e316c29480a71e2a44e45098a191a222a3c398837b114d05960b2808494431414aba8722902b1bccc2947a390663404533413f80121abc358869b027e2bb4042813f102a23fc45b90c2827f205434d86af0072002409f8f1d0f46326c15a8acc8f47002409f8c47007232343558c590a52021478e88350d3631dca9586770eba1774a828e230de628cc57287a2827f2054004869b00721ac4357813f056a2be240ac69b0012249400486ab0d3654ac33b8085007222dc51082b5149e311c40a8c8d18b230cc60e93ad2a0a388c37987e1235228dc7a28bcf13ca1eb254dd07510fd293e0428a210072002415a86ab116e23a452794bf111e1bcc3f091a9191e316c7a2879c949f1ac43578a9a94430024355869b2a5600e4357854f0cee021445b813f188e3c7463b8c8d18b2326c6a088350a521d742ee8d3d0ab614146b78945194243c4b5093ad0bfe4ef45729023041e1c049578eb1149d04fe00486ab0d3654ac33b8039027e195c510413f80720024355869b2a5658b409f87610cee17fc282888f2cae44a478a4a9b9a82))) (q (q (ReplayFast.packedGroup 6 0x409e65294eb1be53ff6b968e6c9be75cb468f40018f0235ec0004db58cb640d229ad1a312cd095e5d98bd118f230d46038c6b1892316c0db8def007e035c8b640018cae34643c08d2b0ae245341d383ed1ffa00045d98bd1186a301c65281b704ae2aa494b8601015e02fc0638ff525321bf46f994d7189235f483e8635007e409c08a8c6b131a354c4a44257994a06dc23794eb18b636d431580d71b9e27e44c68aad098a044c74c8257070d00067fe914d07da1e046958d190ae2196c8698001204a31b45fc8c4d174a309c834972d11b1000632b8ffd0cc6198432d90d3000245341f687811a56346407586010bfe02bc05f83630a1a436ca6b88bf112a2ea4628862b0a69436eab3807729825622000cffd229a0fb41d387811a5634642b88359000218042ff90dd017e436cc4595672982221cbc050db8df6436a86ec601015e45341f68d1901d61e0469583490dfa223445f8895175230fc628862f0a6900066368bf9189a2e94613862b0001434e32b8ffd0cb61e040758aa9252e180405f80c71fea1bf4a6b8d7d3152409c81ac89518c1409e45f86ad2b9d3ff63c080eb1ff902d601f81b713223a6450b81132796158c84f9089019e13dc813400188de39b43418aad15622acc4c88e9915ee29344b08001206a3f445cb8b0f17424f2c3b9913712d6261c4a780b501b2434c4bb50db89fa47a2776ceed129142fe3c090990df222ec6ab8f0d00753cfe85f8f3f2cd140368068c069fd33fa465250ab98c231ac3e88c64a1472c54626506997f211bc61340eb81d608343c086f11a0a0d249b79011818e1802075c0eb0de21e04bf88e910a26402e58680648a932e8c6278ea31849052662d8907184903de79f838081d71e0445586f10f02622c78680eb0de21e04c45834b2fc603dc03f807d0292402c07482490e9632bc2a4414981ee01f403f892901d61bc43c0988b06965f8cbf887f100ca1c7c28b854921321d2c12497f50292230207bc0eb0de21e04c45834b2fc65fc46958fff202203dc3f880650e3e145cac18ead208b020419d50118e92620c413800a9fff1d9c412812081ef1e04378988b017624a4075834b2fc61d146c183d507da092407b989d015a05040a188c115371f843df40eb8f021bc4c458d7d1e1a2a6c07598810016623c7fd853f314262747ff87f10fc2345c6e489290f02345c05d90bb15be0d2c8088b71208a36bc460505f88662342822c451083d4046056861f02861af27ffc87f10fa24d483a40eb8f021bc46be834b2fc65fc4695807d01d60cec7ff8d85201643d483a943695371e04378988b0e921d2c413943101d6361480587f11535402e1a5813d2b852a6e3c08a9b22993ffe0758745049252240d28da082930d1407481491b4202b4a9a80bb0b4601927fec8ab126a543a54dd2970de242746be820d06d6622c7f89881001614fc41398a115353fc607591030c3d3f263cc8d5c9f871a843724fad9cf614bc03f9382803b0f8483f801d01ce32dc1a785c70956600a505cca51ea223522deca07141625c402b85bd058d3e1e3fc87fb11fa22d464b4f8584764c727bfd2c10a2a32a27a4cd1f08de62b45564f2f97f619f45fc4e43994a31e45d98c0717da30d460f8f0f1c853c760788f1583461872787c9f91aa627f474c8b2121165b9a76bce7927053b4e0d193829d9b3dfcb3488d69d0f0d4cc484e81acfe019273dd1830c3d39e603f81a31c6714bc30e4e0d8c06518c05080130c3e4fc43104def81ae18ac92d47db825e04ac303817323a91f663ec87da9bdb2bdc90044d79d82135c8384dd78fe209dc0324dc594262aec9dd4dab842a01926d3c51f1b1d149e29185271981364e2cf90d48adb24dc6f542818cba5f0a139c56d009104b61a283e1238640f40628eab116209cc140839d1eda04bc09698b89b0f39f476f8f7e9adf12fc26083152c6935a60d186b88d7f031409546b98d72002435f4d519936323466b8c94804f00240134d41861a093a69ed33913ea019268ac889110e3e1411f8ffe99eb0c54232914499db17142e586ec9487031c89e80c700be312c5c48bb519ea30dc6768d0318120ecc68a837529e608345e9803f0c02195c9bd93bd02da31ec2b88635036e2c3428987150e361c7452188ab015a250c0658113131a264452486cf0daa19dc81285cf0c3a03ac28f93a3192250f4a1898a110fd3456063805f1b45340e06383d51ab656e41b8871b02f2181a67ac3e7202633b6a028ccd8a262c3265cc3e7202532be28c8b0c9713612c0248b31818e0fb49dc812e95f30ec41168cf51d412bc62ff88b11b06046a576c34706e24b0c06382e100c92b960048c1095c3225c5ef4ad183d2222444598830e9220c44d2800c959b187431086b30d6a02a401b914b106a3b4a54ac833105a152a533c6f3238a5c12527cb650bfd28fe378888c944308843a649d5b13a3f0a0c1c18303020e0a4e5cc1f1836247460548e9842a1c820ddc83519d905fe3bf91a882af05fc0ab81ba91bf084468248b7893a23e241fc00f0016003451f4815907223d23dec82b2e9d1e8e4ae8c348f0710cc757924311a11dbe60f96550f79048e0918ea08edb1fb443f47678de21de43a3473b985a310491a8bc88d6308844b24193832632fa357d71118e11aae403976c8d3732743ad872e8ca347e496242d385a6) (ReplayFast.packedGroup 6 0x2d7421e929d285e4fbc2bc944910aa273420c90db001e00340058023229617f40938ffd25212156007800d001628d4bc68797004600ec2bc8519140a10c48ce89cf16ba4fbca24942f10aa10f494e8949155a2bdc6f78d6725212156006800f001600ec0118a352f1a10c48ce8797139e2d7421e929d02564fbc7fa857b289250bc2e7846f12261a0cbd98855252128d6007800d001628d4a8f8e4325223494c2589f69a4b390c948800b001a003c7fa942f007628d4a8f8fff16c214a421e929d139e2d74692944908de08b4b4d936313d229944f2928f21c632a428d97e49c870034007800b007628d4a8f8fff16c23fd4a17843d253a49ec007800d001629fc3cc8d252892273c5ae843d253a3ff48ce893511660fac9714d67a4424b9a692c00f001a002c53f88952a3e33363c58d7a9967003c00695a693a31ae432649cf812a003c006800b0046273c3cc8d66939f437c21e929d126e003c006800b1fea40b4a1792910ada5e34704887116c11a0668d9272887b452c04a8d1b2c1504ae005800d001e3fd4a17843d2f1a1a04317929120fa003c006800b0046452c09580c525c51a06007800d001629fcad5843d2f1a002c006800f1fea50bc317929107da4b8a2f5c12128dd10f6ad5800d001e002c01d8023087a17ac45485790a3257ba2f5d5ab001e003400590af23fd10f6ad58fdb2bdd10ee3458e9c88631e5c8d942998186071c09340b58bd62d02038c6db1e81016665988ae800331e49318c0700e2016405a8781229a10c40008600816b1ca45e88609186a2ecc1d98ca508de31e45a58aff193a250c9f388ab206e34cc4fe875118921a0431a85dd0d0a02d2038c07107d63f24a974071aa1631e49318c35176606dc60383b3194a11bc2b88b8f15fe2fb4721921d07fe250c423878b11620fd41288f89191e01c474c98a5301608bc11880cb0c3e19dc5118c972b0260b4b8190c1087610f45598a6912c2131419289cf13a2270c14c896894471e2cbe8828d1cf501c66478bed1766301c23789fd155a3f644a48d25085631ac64b8a2300e132ce45887991285288e25586ad1f4501c645e807110ea442483e82ab1446518c7cc80f11cf521d62e3980680e3187431086ad0d522dc48a58cfd2e3101666478bb3180e30d46528bd1045a01c45f683f500b251dc45889e10ea21e5c3c58d9d1892321401f94a880e3323c63c92630ae201c465986f310ea222494b8ccd14cd32ce65298510f1632ccaf048758ae231e43798f29111a60e445d913880e3323c2b88c851db201c41a388bd22122d4443a8a7f017e3ac630185a30c0132ce9b586f50dee14646598a7e80e32f443ac8c07045a60e4b92867713c21874673807090eb4b0445e91091d6229fa218cc7924c622c45d986570ae2329461a8c071f1210c402283f51552180c07585a30052330c75286770b9e21d47f74f898f020e9c5d98c071f220fac61a8bed1f12345c45584311af631e447f86010c06329472181b70cae4a0c624950b0c6a1cdc45f927ea507344c66180cb0cee3d2293fcca518d644e47764f899f221e0493f4431980e1e0400083eb17da3e4461a84311b6609441d38bb3108e2e3c5a58d171afa35ec63c857120fa32940db817d08de390c94188bf18d644e44a48f49155a2ac455980cb1d3229344b08d131fb2131462482c51f5e0c9431a90d91f114a0e4469629014a55ca721c5711c8510c600083eb086149fe6bd8e0924c624d463c4001800202fc93f44318de2542a000c4311af60002218c6fb0dfa29fa000cc07194a2f441d38bb3015e2e3c5a58aff24fe000468c8d2b06c631e42b88c3524c606dc94c888d189218d401f8115131a26446a984311292307c45f8c6aa4ff0fd449b88aaa4c71b0c813cc5b0ae2409a686c1a31a1a03ca79ac8f511ee1a9479a52578cee1a84b2b46eb8b3a168c3754425884a222420f5171868a4e9a6e4cdc922e250ea925c0e501c262a401b52438c36068cc405239b14662040d18620a2931f3c8a4522f88c25e5a78ac345069233f4a2b8f14a4570fb41a28ec120e2065cc5c5217912a31aa906c789068a4feca2998cca4171bc46c79205a6fa1d2a900cd53198947c665a8545047e1dfc37898830ad24d7cc45834f1ef64d74c1751ef9226303c1c08e99155a373a8f5c6e50dda47a60b981cca3b70f7c7ef5067a55e05e437f85a320ce01928ecc5130c0a4abc39251d596e600245c951cf8d0619e4604800917f1473645c9846a38f180430191b18a3619d2533cf0d0d760e4c7fa851314cd3d8e2ff86011cf63eb49c186ad0c3937166e28f62a35b0c843ae85dd007e06dc36a8a49149626ec50b8f191d12158c3959232a357200c3ae8cf8a3371a2c781519996ca4c2267cccf913ad460e598911119524b648bac5a30ce945c62f9806306753a4e45a8e92a2cb3fa400490aa9d630d1c00880bf1d62180c30092770b46450602f867495eb235459096ef0ff20d1c37c88bd1a022d447868af49d635fac75850998f02426289ccca50cfa31aa898d761185d409e8138bb2a25322543098ba901ae2ff243ace131a3d016e01f86cf1492264402d88750229409e61a9027180d44963c08d5b0001440e77c8c14a1ff402465250f7989e316c32d8c4ca17f06847eb40018f0235740005099a132151485f50dd8472412a869c895180d)) (q (ReplayFast.packedGroup 6 0xf8c78387ef067201ec2d380850c0a03141b3985880f73e940108f070fde46fc1a583491116622c1f18d3d00ca03146c48b6c80f301ec03c800c9f4b1dfc3c4950490ef328c5d88c69180a307462c868b1f4a3f92010c87706ce0d2406380c5017e1be41f1988b051600826c4c085008d0a2e2d2850d00ca011c6c440218df24a940108503010a1d14023828a90ef1be47ec92a527520f8c9c6961310ee1fdc40d80209fb31dfc3c283e3271a13a43fb85a50c0903de61b8c09117a329461090191bc203da412c827104a00327e6c68b18d53e8e29f968128f93e6637c91849f13305c6168bff1c922eaa7a1c421083e22fc9554d3f925a34fa7a0cc850ed62f4276cc8b127ee406a759c3d320e13a167e18d6b0d4219cc077924e9cb717fc3008515018e0192721c92f1ad61a84374819528f538fe4438d7d0c3a187c07080e53152515a71dc92f0d4223ea6dbc01328c5359e444971b039934968f486e499ff077c1244cb3819635aa5c2d25d16eb34b492f4b69911e30d25b0c88925b232a42d19392825741ac674812a96bb30dc0048c26960315a48f8823f196a0cfc0d083a10a8a51aa542c8b50f7622d43f4936d0f8929fe35a86b3001929867ef83eb0f4528d674d8ecc940b00bc018838516350be646a82f911b127de3c996ec93d356dc49590c3139f003435290e6939b1a2ca7048558eea367450c8e891f9a1582425c68b24ce2bd241fc7911fb6146485792b70afa1b8486a46bf925622aa340c84b109a131a311c4a5001910c66288c2b2f46305220dccc911ee172c47c441587aa0dc2208c62b1dd10bf61a381512e3212bc76a42d18a7e1e1c6618273a036607a131d1db303505860b090b7213d087e0db86350da907f656f922b267a039c13d82730c4507de33b927c82570ee482b41218ff661d204ac063042d00ee1168a8f19ce1d8c39740358ec23a1477d401985ba087a00bc2d10511003e4908958801b56ac005c00f001a002c2188017003200ec01a9448807700ec0908019001a002c0078431002e41f448d8411233900ee007800d00160064218801724762d7201ac90314fd0066006800b001e006453f402387da1afa00cc019289210545ae914b2baa438cc0b929d08de0034005800f0862005c01d802321be0ec4a598095241600d204ad4b3229657548719817253a10545ae802321be0064a24846f196650bc006800b001e10c400b87510ef61e445b092372f19008eaea90e3082a10c4007800d0016008c1f598150f2647fa01acdd116c100ae1168de2803300ac8ce892b082a003c006800b003227dc01a841b21c500d601a91e5252100d6007800d00162d74659942f0862005c1df88af115600d41ef87510f361e2445c88b5253a5e345b082fd2c2220fa01accb3285e04ac45788ab07be1d443cd8789253a5e345b080d70a5218545198a3719ce27944eb8eb330150066006800b001e452c04a80190d022a1200cc00d0016003c218801702422d843af8cb3285e10545ae832100564674495812b006a00641d8822d10aa035c06c80db25222b9c87181fd1ec24a3c4f4846108d622e472c88f90ff219dc1318f4303ee2be2131ca610e6507f6659942f045a0034005800f0862005c3af892b13c23674673826303fa547c85797ef2f1921560908b61045a10545ae83b1001a002c0078431002e1d7c659942f064200ac8ce892b025621544cd86130cee0e144f08e991e32339c4fe8cd7107e22d447c88f508c21fe4262885f10d706a48ae4855845a0ec49924121801a002c007803b024252d2402c9951336044c30981a90cee4e6a2f5c0d71c925e844f18677132a51049cd44158056467420a8b0921c617ac208cd8d196650bc5b096bb0f221e4c6dc92072f1a437c208929c882b00ac8ce8939115632cca1794490056467449c800d0016003c2188017007647b493c8db7074e0fbc1ed83f121be4a7494880d7082a5e344388b610242618a284d25f0d16417220ac751206e2d8411688050e5d00ae015978d0d8610c4006800f001600ec011981f001e0034005802b2f1a1e44a5a402b996650bc006800b001e10c400b802b16c21d74284944910061052284c00d0016003c218801700562d842ee8cb30d8650bc095800916ea19e49dd8af714921b345808a7e80570034005800f0862005c2ee8553196650bc01d8023012a04845028769005627dc3c48cff318a1d345b480090ff2366c3e48b7510ae605453d83df07e62bdc94e8def252100ae006800b001e10c400b803b024228143b485dd19661b0c35c942f025600d400c802b012a2154284944900122e145ba883f0cf21f243848b5d125a47344f4886b147a292453d91070da641ec42b91490aee06b471f486b80122dd4659942f001a002c007914b15ee22646f790e31c222a12284c855007e0034005800f0862005c01d8121140a1da42ee8cb3285e04ac01a801900561a0c93c886b139a427c2848e5b155e2ac478c8a4d058e217c88786d3062e44724e6c6830ed217745098a19142e354c5258a7b11ba443c163909b10be215c4b497c490d74b7c5098e3a90ab4a44006800f001600ec090825110aa21aa2f5c00f001a002c01d85ea90ab32cc007800d0016008c8a59817244110f633e8e15157910c6007800d00163fd4006800f001600ec0118a352f1a10c48ce8797139e) (q (ReplayFast.packedGroup 6 0xfac109817f051e0b748f35337ad821c928f3c21323cd4c9e139861ca64b1e44752853f21ea1714c0f51ff8eea47fa674c6af19d25732978cc1318162e745dd8c0d165246b2973d6f318314b8e23c980ea5bb1cbc39d4ee9924e3ba296dc1a50d714936294924ca58b14a44e652ad92223c12955c7111e892d2606b8b491bdd4aa66788c5aa53f1bdc10b529d8a3e5a6a94ccaad1d321eb2948c349069601da407c4631ec25a6c4ee89e11d32269c6739063080a203c33f82970a4d4a3e32b8642a50f1f3c14987b2817702ec03b50238d4a408a91ac77524694a0e28f8cb4a4ff0fb46c1527b9e963b7c84352798b961ae2939d1b3036e18f436952639dbe39ba6d6c9030eea0f1c190843308d236b44f9524f91120d1c9b950598de61f8482c51ffa46a44ee76f8f04a21344ec8d950238d4e00325bccb790f7d3a5e4eb8e9725010d561aa80769f17005437e904a9c0b24d449c8c9f260a30da66ec6f32ec521d645e86f322123ca483b83550a2601da354c8b1115e1e5c4a144af8226045404c80b285fb620c3a5904b2b066182156c347084d0aae6748ea0843322f41a3821919ba0ab210cc489117a0d1c1558421061e0bf41ba88bd2212086478a902285fb0d1c45e97190556108424c8b71093e01f4051816905fa2d4430f86972212559a156c8bd068e0ab41b783710d321084213819d0d520032156c489117a0d1c1ea8f8b0d320ab41ba888d0dfe01dcb4c80a3084612bc702800c895f01fc43a84ae9f1722f4210842723fe06745b8800d10eb1acc30f46a9814605a40a886a910c64e12244c8bd068e3e2c22483e70d320dc4210848b084e121c244800d014605a45b8815110ea18825c8c8f511ee2e440d2800c962b183c30a86791629490696083691d6148ee06181790c0148de2a398a30c394886c2594f0a013195c5789008a417211c3618c37099248d2903cf71189147fe2138421033a12ba8f4c8032501479655689489c37386c8f284a1093e00328f2ce1b11f24f5435a800ca39b29f436651b3924e46ca52fcbe917322f8452f8bd923662f6a8dfcc7b186e132464f91b38bba087a8ced14b0c0235648c2c0bd00ed45760509462a2a722fc88898049417282c6474ff7868a0f54965807d0342092c7eb41efa57e0d14adc8ff725960284b4c81ef2007144c3914ff78de2377439085a52579256eb8d81ce90df1dec12887751d2a454c63d909522ba0f9c701895b17f60d14388886f04420e841ce8f6d28860dbc1b8820d0e365a642a08ff70c3921be3bd83e710de1c441a28c7118f64254b5187332e0e147c801820d0e36140c03b5003a006544a4adcc710eea256a8aed15318f642543bd8c710eea3a5442395331d422fea8a9c77b0aa6094402487751376211c5848c2922a62fec91583451b520f543888ba7007e0f1c7448221073a2394446515384a23a5474c83790d5e3cacae650e7985a30dca428c2e8407125c24a800c802f080c00b9688a1c70d24102807b03e2020c14443f99112221c11c968907f2436c3a482a3108120c6006824327b620c418850df8d46490286dc6fd048640043a450bd8df615147f8c61d0d3e3c7220fc06305424b0420f4f1d8c42490c30e4ef3a17a31645d8862f188d372e3788dcb1d221de4bf8806528ea415c5a24dcb9fe22ec43789475168a311c82b918122962db410a88891b96180c3918725017e437a6e5cff1176251d462391811e3a2db44448b4520ae452c10a80630de2144c86d909b216e0b5c16e82e3257a02fc77980771ad607c4122823907f603c44998dcaa1b7144c7f88bb128ea311c8c08f1d16da22245a290572296085403186f10efe2d948734f1d96da2224a3a8b4520ae452c10a80630de222ec45e91c5214205fc78e87209fe31bc486d877d0efe2d1485e8b6d20ae22248a58063042a438c45d88bd21423c762898f1d017e578c7f8837307f6054c8a94f1d80ee0a8c78e514ba6f6508a871d0e321b61df485e8b6d11122d143bf86f100c6085439280250a26439e8738e69291a0dcc1ba88c107f60b546b5839529a623ba873c06311122d1405f85fd00ee3c740f3829b21ce151c2fa911d801a443e351861f032a1b9a873c61d29061a84aeb50e3a1b61df485e8b6d11121bc438b8719216e17fc05f977d21bf0b5c78e988900ed3c760f882450e823c7431050db8de251d45a290bd16da222482b909b238a42dc05f8ef30d4235ac30e94570a8e0834a128ddd00c617f42fa86e70dca065449981cca16f18042cc977ca1371c8438f821520fb146c0325057818e19cc3004ef396da2224a3a8b450de23bcc03b820d257e377428d90570e8e1d242a382450472090c00685f507f61a8c73481c320bb17f43735057a002575c42085c90c393bce37880150a263bca5b6c6f1147e3c345b64fd9976a1ff45d64f1585c208625b6cf1516d92bae6438c6f0cfa318200fc01f15d53e9611c81f08917122c21040c180c2017c22a80c129461fda779d4570e8e5d24c4349a1a8ae1d3c4d081b89d03328c62c850918d136263a4988310812db61a495b493430694779428b8ffa326a03cc8bb2cb901de03b80788043008403d85a50b4e17fa0dec9a1037901ee1f1901326723a02010c3e311160d241a58fa53116008403d85130b4a46fc69e80c506ce0a2a03dcfa500420d2c1a4888b3116) (ReplayFast.packedGroup 6 0x4bceaf587e9277a00243f0839929b21f1c7fd94ac9ec722ec6d78f63221659927fdc80321aa3fec5578f19112e59dc9798bda9ff7235433b911a9f4f1aec03b49dba2aa0c5c7d34143828601da41ed2bf01760dc2417c8bb0a26276a1ccc3990fd21f9c41e916887331fa41cc88bb0ca51bae8e2814511761fa4b3644df8bfa61349de435586a60d52136c00d105e2d52050d41b2672114c1ce8e1109be0bfc4099023261a50cc8da826d11f61bac44388b52e763fecba480a106e5506e1ce84eb05fe0dbc136941aaa23169c27684eb02e60b7403254bd8c121b0c33c94bd29c953ce44583a103d64b2aa77c50f00ed538e180941aa9c300840bf4f27868e3c9aa0ed41d26c9532637486ef0d4a17d2a5fc0c31b5d52f60048c66a83b5074a5c83ed193a22547ef8c80a9730124a5acf4315cd51b60629502a8d3039c73d5467917a38f2a2bc0091256319c32d8c74a83b32749cf88972d222fa27bfc3471efe47029a0c8b92682127449588f91cb21a9c3528ffa9fcf2aac46c4f539d36337a70dc8b91c3503863c38d130b960384a0e4f4387da4b648c18b0b8dc63b42578cd832a15268645f92372c52123e2a28f1c867f0f8483f8cb70a8e123c0d2833f111660f2247cb0b091d0cfe65b854720fe0694c1e833f069e0d444d0448fa8ae186c7bd4263834a623a064c0091fb6098caec88b116ca180c00488af23321e2c4a18fdb1fbe098c47f875101f20324578814f299219dcc088e0d091e32dca34851f044238c4a914af1917e121c6d880a128d90326064844bacee31e2064cb650bfe180c58680c9022f211464b40c980121e2c07c93bd16ca1d44c228af10896339c56082df05b2082c55796c511ae19dc230814f1ea65bdc0648077022e3d0c942861f0a3e38c4a71444b80121e2c07c8b650ea22bc46738e95155e29eca3396c511ae19dc230814f1ea622fc2259835019201dc37a872505ba5bdc08b861f29c630e47b494e495e303e4aed88972b09098e4588b650bfe4ef43018009115e52cc3c589431fbe23fc3a88263017e114c10a80f92cb20dbc72989570e4a0d240a7953f0f8e01dc33b85031fce147c5568aaf1d2a3c64ae688572e1239748324263916222bca599111008e002464c8ca51922312c63d94b51ebe327c7b48a7b1d2a52dc1318af117a64ef43369563042a544c60454b7a2c61e82a5ac009116222bca598ca512861e2ca7854b3a332525449a87a0a9534ef42ff86010ca6145441e5489818a475a685c7290012342ca449458a19343246385495a2c61e6468b50c9a19231ea9a4c89726915226004946328f9520ec1b8fc91c1951f6ac088951a15458ea3180092aa21fbca3e94830ea21e6c01293092a1e4e7ca8583eb2a1a03e49038e5114ee354c8b186770bfe5c740a754839aba542a70ccc991c32327aa3ec00911fe5364a6a930907de0094459547b8cce1a5c2eb8d5d223551e645588b128df0fbc4a154678d065b12775ceeb17362f541df8bf2a8cb2f642378beea39f2fec8e78bf6a8c74ae4a85488387e6487a2e5c5cb1c2d08763c483df1a2a3e3421a80472312387416c821c84eb1d2413a8882a7630d249d851c98c3e4724093545587be487aa29d8a10511513e2a28b389c33312cbdf8c90902b23e470c881509420032a24c6d31d963a0a158c4272e320ac2091c927024551064019812a87b1ca45ec8bb717de4344237802aa86f01fc0e186a3273550beb338c8ea85717ec6475425912e433a692d40519da17146925419a80a50460cb939a999750445cf8ccb17315046a0883c3077e2ef2a08cbd9078e2edaa02d39b25de07329ffc54b0b8201fc8f553338d664cca9fccc9d186a2ecc63c91b318914fc6633867d16794f3ea2a86e882c31774190923514f626ec50b8160a77f1e4cc0d83eb22e13baeb658eeb17b140be3c985d7205d4ee633e8f9ca7630d141a5945724094ebe45e9628a753160c9e753a397322f746a592b2a7272e7431a8c1290cf14a4433538d97861a2c5e9537f90e22f725a6c39f073a2d34008824aa0530034071849120514df623c8ce0815b02b403b4a218a3e2882994c00d0d7220ac67d40e9892e13ba01bc0e9006d47ce629868b18c545e68bc8c6095730c3417f887c8b971e1c29f8cc30b963c723d3c321108e2f6c3ba8ab8891b22e44969328875f1e9c6e987a1187e35ac6428ba918560f1c01f8c81190e4df461583c70642187c6c286210cee171c3a0800d05ce0ebc3e391f3182a588c21984bf13f2354c88f43af807e123468d83ae891b30ac1e3832116f62cdc5fe96f908de2ab45578ab3112e26ec74c8f1912c209ac91893cb10b213141008809035612329becc87185632041908c7f312a571444b8a7b14ee2f8c4dd8d5304d2088468d861f0cee5be2977d39b00c205cc977537780fa5ffa9afcbcb0fa22f1a9a6c33129294c3698695b726993dae7b584ad26b71b9c03f85f488030c840db87fb02425f2453c8a8314d225843d9840127cd4d561a29510a40b48143a3505b88d2398c82d914492bf257c8d95109836e0ecc884524f8692493a774c6791dd1393e8fa8a7d24691f363d58e4e8327118c4f08e991e3227f47278e2d0f9a064a09fc6cf027e1b329a7d03308614d36352800c878b2f741e2868300122fba747c0d7076e3a0c747904ca67b606c5e851e78de2))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x471405e94c718f23284314812522a222d437980c3034e1fe447b849d094a1ae470787c503c2540c9d641a7993a3284647875b034e5d749d641a7986a2f445ca83c90b35049664e8ca1191e1d6c7a885d7155e4eb478c80c32eba2e52071c21b194243c431487e1298e316c05e8c6b191e47140e283d90186038c6528f510a12032c09440e38186071424981bb024a50a400680e31ece069ca35816d04b904960dd88b50de604942e38dbf1d4e2232092c3d90d7235a4814945d1ece0494138827b200651aa0ddc8b5010201f435c81baa1e31fa4b6a91c4941723fc48490f1116a4c32060c0c117a11ede6358c790cf2316a2ebd13914150d2e47f8fcb2029086e00e8793069647143f086f301ea086c2eb8e0d23b6144c73d87b728f219cc3008fad1a1f4e0c351861c8f6f22d444691e11599086e00e984b003a03d43c9834b017a47143f387e104361edc8ed86bf29aa343a10dc01d23b6086a9b3d53f18914b965ef889718d54a8633c85dd23f61b4c32d8166a2cf319c6368c63187646ac626421b803a03d41a580bd0fc2086c1f7936913ee536444b83aa84370d2c22587e1017a0d2c9b29015238a2c34289801d01ea086c774c3551e51086e10d96611dd22fdc87b8c3917463094607846322113ba6b6f895d30423f3c6088ffb173a196c77450b597be2f545ed8be117ba2f645cc865b0c6a3ba26e8c65b2365343e1d595d927ba4b94b788aad15ee4bccb6f862f2a7d0eae64e8ca5191e31ac6248bb318b604be317919a81eb1e4c146401d825e42d43f087e7238a03d41d58d0f0fb61f1c379973728ce00746478f510bf63b7c5ca401d8de61f843f391c5017a03d41d5916728ce42d468787db06961fa49508b591ba20072950d3dd25424b963458ae0803b00443398601003a1874a2d816f0b821b9a6e8c3ab069e1bcc3f087e7238a03d48b394670ce642d468787db069619dc9508dd10bfe1a8c34f871d1cf64f6c1ca81f0a5435cdc9ee84d3155a3a5444b8be521a2275c5ed44d391aa134cae85167a16a1f848e280f526cd42d68e283ab07b637427facc8f18d63d446248ee39d2e316a6e8cb0d0e2e22c2687c8ff29b2535485787b6906750745d747db81ea0d2caec47a79786374463143ab825e1f843f391c507561edc07a834b017a1f1c3d347b7927219cc0e491668f4f5cdca6c87b7193a32946478c6b1ea231243d38c788f6f5364b9b94ad112e2fa45ef90d117b62f843d3c67d1dc50eae07a87e106960eac3578897092d0eaea6a947730e61e9c85a8c2d17b22ef45f983ab00551e9ec10980d112e50f45f246afb14e329224bd46517a9071e5ff8bc9185a477460b400b94fe5f2c0054171916a24b4861817121d21ad40054171916a24b486188f511f220cc24b800a82cf31e461a81b7176503d645a91c50de603d40b3888d069e0d4458685131fe9059e3f081c701ea04bc1a580bd02e21c5c45883e102cd05c607a84b9025e01240e391c502e2030c1f087da82e304bc0b844b9925a34ea0f6ce511cfa308a0b8c7e1038e0d2c05e8167a7c6059cb3b889717d22f7c5f28bb7173237145ed4167993a323c6358bd118f231246e28bb281eb03d4097c791051903d645a91c50de603d44468b0d1cf6144c0548ff5159a07b454a87c481eb0d2c9f186f30fc2471405e834b038e343c47f892d01ea030c02487c702ce54dc09780cb295e22a443a845702e205ec54f95990cae32f40e9d66111a105c657b8e9929b61abc313925b1786318c6088bf91ec2309a0b3c6f30fc2471405e834b038e343c49680f501864eda07ac8b50f8e4f8ca9e80f50972074c0b88167032e066447e87b7084a54e207ad2e501e912e6a9e87a709724a8461144b9a39e54f49b2954b097219e46388bc510e22e9a25ccbc318c612e45d2553db09e30d23d3d2190092552ca9e92f314663c643d392a1985a4a845cf47a7912e1e9c5db554b987a30ec5d08bf51846551e32d95458c563ba2a9fc89717b554f6313862f174e54de0618126aa6b323c603953397a2532662d8bb310e23122979d6b52d4e184c71180d71741343e97991c4838f22d41a591c50fce1f8449589e9106a273c6878673215e0fd40e394c8939f22d487884a5139d2d66339919c86972d641a4834b00ee47140638cacaa5f2ca45cf8bbd076e2fcaa8fcd011e19546645a892b106a128424f89ce9a93352460654e3841a07c241ac92b116a23e447b883520454e4e7578b969e1b3c345a8807696b31bcc5ac9392a8df1a2c5fb846f184950ae3af8cd2a8372bdc58a5393a38a1f9c063939307ce4ce41bb871d16194e4e8e287e120ae4d9e4a192f391561c5c5864fa79916305c6318bc9175630b4638832120b53d8e31797a09c0b2f1433e8bc295a32e9c33e8ba4905f38145da46eb994a307c6038c5b17a23a3c5d944f389e6538c2764357991e5c9474d942a817b1fa437580bd11761bcc4178f0d1f4d02f69d686f31ec61fa4375882f222a4ef445d91c50ef622345688357017a36ba88ac8bb222a442c03b521fa43e51bc6994f638fc24d948e294bf1ec53fee9c98c0c9ec71f841cc87e90f8e4ef47b18ffb3022446a7fdd8450012576486a800929b23fec78bc8031e2e31e27b1c7e90dd620bc9de80090fc20e648e2808121aa152c7b192f3194a31e46478f511e2f316c62493671e2d) (ReplayFast.packedGroup 6 0x22f464a88b91946326c4438c050266089c7378aad1d2a5414a3a936b191a1e54ab18bce853b221c3a8822fa6d65412113c133183a22fc63488b91946326c44386770d1e330c6469501044e1d449b541339936311c0998c8d053a5412099cc1d1172328c6028ca1117a32543e587fd117e31a457d8b4717161d741fc885910ae44342e982271cde3aa45568aab046208bc74a89a914d23afc3d9852319aa0aec4e389c312ce01bc4a9865f0266190a113cc1d117a325445c8ca30ffa32843e583f910ae216460288bf18d22d1c5c588890cee1a4430f861d0196147c72e980f14ba2994b13846f08fe16c46c88a6913ca01bc4e287b313a618f466a82bb0646234411393ad08560e1494a83b717610fe653d8a771d2a354c75f832bac1239ba14ecc47183a22e46518c9b194222f464a87cb0ffa22fc6348e0f11ae2aac5578ab11b223c64526829d18ee407c33e85dd0656234442e86d1097630ca14ecca111722224727829d112e2fac82b914b00c6113c10a93cd291a1dfc1fc8076853b393c71a861d0a8e556c6b7829c9c6b393c443869f0d46556c006829d054e090c13893ac9c1f311c60e88b9194622f464a8c9b08c2589c71a8e6f155e3c641958c771c1e0a74727c5451b7d383e64d8c1d1172328c45e8c95188e0cac63b84611ade1a7c351969d041a4eb2195cca10f96421c5e78e2127590a76707869f0d46003419585ff0c02146c8c280a327a2019414e8424865719c49bd86d90db60caa707c61d0c3e151c7074e35917e31a445c8ca30cee19f463b861d0c3e151c2a28d6f1c1f5724b4c931b0c020034338937b053a4f442124d6f8c3a151c30f8d6f0bfe180428d941f00ca17d41058d87a21e5a726b7c67126f64f4410582a1084a066cb4e4ceb8f264e7a588cc790bba3272566c77b20ca31c254ad30523662f12407c765101d28ae1e38d6e9417249cbeb49f3869a61224a2d3a317c9248e7fd92f0922b0de47874651924e1942403c9111b0d095ea978256807b535401e47e79e2e3292374c92730311ae630492f28d5718aca244629922251022cdc91320b515ce49391088a57249c7274129924e04a220fc75d1c690f6605f965e876b4a44ac943539416531a1a5c34b298d0d46a5b802682571d8c09543299226398a007c633001d051e0a398aa84f7249c91a42718692538a12ec353083d07863a986aa838b0d147594151905a3a4a05fc34f02a101de05f80768283050403b413d827a01da0a3c14700ed03b60768076817302e403b40b7816e01da0a6c14d00ed02960528076815302a403b40a3814601da0a8c35100ed025e04b80768027004c0a8401180220542078c01101e103ce00880f28233327408c8bd083772f4468e8c48834f0f1c8f14129878e46b2092cc9d17a230d408cc9f31891038e5d98bd11bea312201ecca51ea21abc46b4035806a00f410d80bd238a1f9c3f087c70de62c3428c8513023222d44468acd1dd2152c54a80e2823331246508923193a323c3ad8f51127e010c63c85d701833b7c72840438ce618040b793ce807b086c8e2803d20ae4eb201ec0350fc2086c6508043193a323c8e287e70f8e030401e40e382321acca14403d98f232843ad8b0d0a0a146462485dd1ca218cc53d8a171bb6159445380e3007a4eb41d381c51da103063f091c50de63d4445a80c11119046645a86f316222a12060cb0d0a264a5c9d6404391fe2424a6390e9116a24548c940358fc2086c6508125006a242445a87e1124623fc8e280432186408a021c6731246072447f86e8806b049462d821b1942010c5d986310fc2327464791c50fce03045438abb0232301c1dd80d7006a04a208ccc8f0436328462d91c5024a046477d8129989219cc86a411998b6010c10d8ca1017a323c3f391c50fc232740608a9312c22a1c6a9812908c24f0445a8493186a53e41a287e1193a471437980c71e1a5d741068bd102320dd2060cc5b19422ecc318875b276a4c040608c348253032c62d821b1942010c5d987e1193a323c3ad8129276a30d40a5cd73275904a662d804317660354065821b194218c405e8c6b191e348c09286c30fc232743ad8b8f16961f1c5478a871e32339c6a991e9194a22d40a5885710b2069c4eb8128834f0b9c18c90232e7230d2094c003145604a20a5cc8f1a461b0c5c78b4b0ff2201c7c38f35000619dc811925712661b745158e230c1e052c61a851f025250ac5e88795065215cc1a894ee825316342ef412598b6086c6508043176618c405e8c6b0fc23274647875b171e2d2c57f91c502aa1f1ca638c790f6e04944a28c3502ce0f2c9da8ecf151e2a1c54986591e32354c55d89610bae348c92d88b501aa0c7c75b8858824b02f43db8c790fc2086ca638c5b1942010c5d9863118d6327464791c50fce038c5438d531576175c92d8fdd0196301c70893ac81c732843ad930101834eb4063961280871f8464e821b1942323c3ad80bd18d6471487894c718f21edc31480e3024a071402188a7275a0ee4060404398b6323c5c78aff150e2aec9328d2324b6595c29580cb19d62a445268a8f1b3a1d6c06185190086049c094860717a200f41d38657007609a442886cc824b038c10d8ca121e218a405e87b70fc2531c64e8c8f0eb6471461a83b5114e2a1c55d8caf2cad038e60390f104361f8407189450f8e)) (q (ReplayFast.packedGroup 6 0x18563178529142a28bc30a8d2301aa06324e2c91f183d270e1ef805892f7299467389e5155e0e1c8458b208feb0fc43fa8fdb009252d4b0d4953819222ec10d86f310835b04bef47f587e21ee67ef97ac8dcb2b9461045bf8b7e0bbc4b846dd9b9a011481b8ea50f0e14fc99386dd0c391a3e19c893109263844347897b032a3e52347c49307ae13aa2e9c4731ef116c633b868320fe303a2aac68725f90f7681188f8872f49ac45a8cc904c63482191c6fb0dfa5a62181c73925f50afe8e2909a853b37f434b86671cce56220e8c77f110e4a94191839682df221c54f8a991d32354c6628d6d25fd04ce4448887040e3e92042c16f194622d43a880850266221c64d81d10296311c3ba8bcf2b4a09fe78385131112221c8d4845f1e0e42dc023851b00ee08e487141d183a23e8c18141338ea2326c4438c8d053a32aa042d505193605bc6518ca1116a32543e587510266221c1ee8c8d04fe569415f905f1866123c5e78775188e146471398530e460214291d77d041a01dc302448f804246a215fc7511936221c32b90d5188e1dd45e78f070a261804825823900ed09fe1ee8c8d04fe3014a82816f1946328400487510266326c4438a9f057e195c80f90d5188e1dd45e785230c02356486e80b8857f2a7c09983dd191a09fc602950502de328c0048c6918b21d4464d8889110e123c63b9475188e1dd45e782bf0a47311c57b8e9918b2221c5d88ef31c923dd47418c330a3e19dc4998747106e62040e1939a891f2a8c526888723f64dac62343ddaa0a326c3a88887053b1d743af8c47179e146439182132b4909fea828c9b02de328c45a8751110e09fc5e78775188e146471398530e460214bbe86052b4a083403b427f8ea234541e893ac82df234c3a88c9b1112221c14e8c4703a21d743ba8c8d179e09fc2478e1f0fea05bc68a85c920960f74ac18e8b0f6a3624c4693590749123e62c8133193622244438c0508f2123c28f8523192a1ff446b8aad1d3256949d3845f074e4df45d8452398b2222444388bb18d21a2c92e8aad15ee183c15f8ef2891f04cc23c8889110e1d2c3a382210ff2378c1d393a72b4909fe64d829d188e1dd45e7875d191a07444698751110e09fc2478c050a4648e430e4523993632543fe8133198a2ab474c847911a6222444385470a8a148ca40805d044208e4006838126360e9c30f93a7033e2fac05683ad01722ec2291c889110e21049ae95a5235201dc85b448f9936311c3ba8bcf0eba32340e88751110e387c0b791f10b92623213fc7510eba32343ba8bcf0646328444392a511120e5c310861f0a8a50c40cf80ad00ee09fa1cbc887091e50fc1cb448f910e01fc247931a86472224443820704721c843dc81f0845f221c11742ed806e089e09e80ac8297221c9b54133910e089c3a88133045e311a099c2270ea2052c6028c1d117a325464d88bf18d222e4651813318b2499c5568af70d16154c3ba81d1179e0bb45d88ef31d050bb64448887057d089e1138c1d117a325464d88bf18d222e4651813318b2499c5578f190ffa32843e588570d16052c6028aad15ee5414a3a8c4705da2f3c73e8c330a46155474183228a473dd4191cbb12ca64eb2176cc1d117a325464d88bf18d222e4651813318b2499c5578f190ffa089c345950528ea311c65087cb10ae052c6028aad15ee2224443877f06463dd417643238efe51d46238889110e155474182ed97620afe22f93ac844f052c6028c1d117a325464d88bf18d222e4651813318b2499c5568e95110e3234a808ebf0a52558c6238bcf0f2a4daa0a5cc1d117a325464d88bf18d222e4651813318b2499c5578f19155629a44d48d910d1632843e587fd15f62e2c443814b188e5414a3a90d526d6323432b87950f66190c4688bcf0b020afc44b815b30ea11120a5c8bd192a22fc63488b9194631649338aaf1e322ab474a8af70d1632843e587fd0aa6377c646814b1de6089c3a88775179e0f7468a422790ae155430c80cb280230cc73e8897179e4fec5f5414b98b222f464a88bf18d222e46519267155a3a546ef8c8d155e3c6457b868b0ffa183c740851f0196052c0b7cc8d110e1d443ba87f50e95052e0a58bcf196a54120a5cca1117a32543e588b919461ff473e8c33090e052a099cc1d026605bc64d829d188e07443ae87750b6232320b7c13306f2326c60e8ca1117a32543e588b919461ff445f8c69168e2e2c1918c470a4632341fc885910ae174c0b78c33090e089c33b86910c3a147cc0782ed090505be64d8c1d117a325445c8ca30ffa32843e58523191a0fe442b85cf2a0222fc6348323188e12ec63b81330966048449f8bcf0d1e18046ac910f0dca1bbc34f816f039a152c65b468f9172328465188bd192a22fc6348c47097631dc338937b04221a3c2fe95fa8d1f0844443872527e64eb2291cc9b183a328445c8ca3117a325445f8c690646311c25d8c77026654146508e4f0a4609fa2d8c729117a22e44438bcf0fea1dfc8f884991b11148e44390572296018c10a948d313201da25dc7cb0ffa19f49318e5088ff17d42e0869f0c390c8e0998c9b183a541465088bd192a1f2c45c8ca30ffa221c28c947526d6180c5868c8d0f2a0fe45e78859064230cc24382270cee41fc30f861d01de14dc981933b01d9089e4448ea9044256bc1ce4133983a) (ReplayFast.packedGroup 6 0x1fd63fa8022896f12dc846480987aa0d141ce8d1b03424d5a384c3d5068a091438447f59b065eb23dcd30926f6230410482a329a510d61a28435111a1bec03b4709873a346c374c1a101e501e603c961b0cc3307c0118d5b0ef6524a2ecd0bb074901e660f960300f2198449580230cae176482b92d92f5a1dec3788b6d057e1b2614e88c08ccb346436e45d980f2307c2ec883f292517666078bf100f2198449c8c0b00464ae45dd83b11a32306c190892b1e7e308460f88ff0d862b4c5b18c0d2972632c5ce9619007e18bc3648c1122d24c2405785050222264c4c88a1913fa427c8fc87730bb21992364cb75109519865f8802300f2346460d8657206e22ac69988af181a1d443c483a717761984a5c91ed173a302c01f8687181e586431786c90c0e02bc06381112342307c4e589930b9e46dc99646c98a0a00fc82b8601234202bc2e786c7a1220442343d1ed0bfe415c8d0859d08fd19860118d3324d101e603c8c1b183e008c892960280f3304c3438c210d8e01e43308c1e8d8f198c60f4687982600246b78c10867f1dd46694079983e0cfc60588471826195c011865b18221b1c34383f100f11b1e32b802315b24354b714687973a304c4918bbb067e302c4238ad316c62c7c60698cb1ff61a1c5f883b7007e177448786570c0217fc0578505213e284c50e8a191aa6265c0838a4b022a044436392e111aa2364404837d20f20c7413446879826196c60888470cae008c1ed80798c0217fc6c188b1004a01e43f746858f9649ea19fc8d3108e008c259833f181a16c63c386c0888f3eac307435b8ff2235219fc4b31826243c01185530bba1a142d8835b1106012422386e90d0e189c3648c0f067e52d45f8980d12291ba60118553108e632c37487fd18321be448785dd1776334c3e3880b0ff22b4c5b18b1f0f7232fc60a89690ef6360c792872105720fb42dec1df042d111e2a9884700460d6c4418bbb064212cc4698a5112c21c244a1903c86b716c43428c130aa6234c4238023173a3fec3fa85dd0aa6243c4238ad316c62c7c5dd98cb0dd2334c01f880b06b6294450e86870ac61ee42de8fbc86b70f1c01f8321036e265c0838961022a4c1456292d106b6233c22345b18d0a304c2ee8553121e211c32b802315a62d8c58f8a7b15022a0c50b8a4d12c21b24343831f0b622e740db86d30cee19f43418c11181e17fc88d861d0a0a4ae428f98cb0ab516c62a98c130046220c024870907c216c46c186d3182a06a476894448e13008c4418bbb0966234c5f88f3f29720ec45eb922d183d1b262a984b31826243c46980231ff61b243138883181e2eec024833f296a0c845f88f3f301a1312342c553108e304c01186851012248c38498cb0dd2305453b8a811aa629349ba8bf112a63fec1f08d8292a720243428d5326ea2fc4487802325be436460781b7067e2e72384cbbb10121a142a980230ed21ba43848a77173a354c9ba8bf1067e303c31392de9247234c42380230feb1e24a3c46878d0e5f023dcc7690bba0c7c5058861101625c43ec45cb8f0e172a30ad291111910f61e3803f0de2367442a906126090fe6a4d861480475eb460b8923004636e41ed89a318263f6c60d87f5181a3fec2ee84b91a76308447f8c1f1006254c21e8c1086831e447134023983e008cb01409385460b94a6982ff0681008ebd683f90de6024c516892b184223fc4918a2318361ee460b83d5068a20fc6ad8d03181a01248cc8c110046303c7a18a672296018c10a971508fe394cadc85131cf60b542fe807701de534c6b382410dce1a7c9b840238a521a2c8f4812f155a2e7457b8023019618621fccc172f5a024c5118c1b145a24ac6108803183e23fc60587b917760c843af8c192c36571441f8a7b07f22a324e7c9cf106928b64918da92c35288e3c58d168127302c49197ad2c36024c3c58d5a8127248c1ea97ad012625eeb7e80c88127306c6098093183e1ee40248c0d1776305c608865b23062e747fd812890e703b473d45f781da527a049cc13138a248c3dc97ad012642bc28c8791173a01146ad857d0af206dc2e785c10b424fbcbe8887318425c4c71386f70aa2435497b86570cee50222d0c5190b4217dc713872700c64a7a491c7b92f5a305c4bd8c1b2c36288c70789231fb614643c892b70afa15e42e08d930bed248e6058c13138a2eec5f883b10ebe08b460694b912463fec5ce8657007e06dc74489bf145a1802707c97b18361ee45dd8a2318160c845f883b12c36305c3af822d2f5a20fc60694b9173a00fc4388e89181e26dc6a98d1120ae558c60c86f31396299c45a80f710063b32511d61b23da5eb4b0d83e71fb630344bd8c1b182617745118ffb161230844878953183e304433e8abd1c265a3a511c7f52f5925eebd6878b1af6383c47f87b917762fc49748bd71c1e24dc60583b1126a304c79f8c212f5a1e2c60b822d14463f6c28c92b72fa215e48f78c190a3e25ec6f34a238f722eec5f892e917ae383c49b8c0b076224d46098f3f1842305c11697ad181a52e47fd8765173a47bc01f81b712f64b3451180cb1c820e1a707d7ad0f1622aa3dcc7b907d6586a6b7c65b183d348e7ce8aad15ee3a5430b8d431bcd34868b8975d257e335637a80769957196c4e34b2192524b4a572c113022a032c0578e7b0c05271e33c8ee72775))) (q (q (ReplayFast.packedGroup 6 0x14f433593ef1fd119ae447853d1b26574c58e866b201a36f41d98b9d126a2eec0db88cb1b26574c4838cc7140638d2335c05b18162c74447853d0f2e19aa5cec88f0a7a2c7402d8deb181511ce2398fb895a71a7c9a54a8d8d463f4a02dc05b2a0928b62d192ec8fa30f4c8e0405ba78a2c747e4855315a62e744e190ab00b636c43e88c130cae196c30085ff17763eb46878e7a8fa338d4609855319764d7c02d900d138642ac5698b9d1b26574c6638d47163a1f4459b8b7b30ca3fa4005800507fa3d84219969b1d325824831400b92525b5c45c93330015016e9e289c321562b4c5ce85531b26574c6098b1d068a0f546d48fc911fe24a449a935f151a012465d8fe9177648ac33e865b145a06dc31a805a93872b4c5ce85531b26574c6098b1d0f8e00247f4890717e22eec4e194830bfe180c9af8a8d0cae4ef40578d0b1a4635bc45793c52e4628b40db8635007e04544c889fd14923b9436780050cee22fc71e85e70c3a140403b4d6f87c20f547064d239162356c1f08e0c9a17304c5698b9d1386154c58e94831976364c0048fe918232254c3249c38f8e2c746098bf100123fa46c995d3120e270c6088dbd28fa235a608c7c7004a19aa5f8cd171603009498449c3955a2fc44c88ad3173a304c00485531b26574c5dd89c326be2a3458094691cf628b431a8d6e9603364c5698b9d00122ab45f889c3151a4d7c5dd89912ba6180c057889716025c8c51681b70c6a37525f8cb1d17e2364c0048fe91b7a403474a8e99198e2b4c5ce935f151a08b49b18eb9070d2fc67e4950a95a7364cae98cc70a522b4c8068d23215600247f48dbd17e22ab474a936326be52545dd8ffd1a1628b4bc18c1097e3364cae980091fd2241c3e38e6d11b22eec5f89309004a22aa691cad3201a331c691935f10e238265168db1912a3042691cd2317762b4c8068cc70a522c74b6e8a2d1eea2bdc5568db11fd256b49e24db19b26574c6de890724b9348e569900d198e14a46c995d3163a189c48f8e0f24ca225c5198af71602339c55693631a3e4d7cad68fe895a7331c2a98d932ba62c746d8889716020f547048bbb123e348c8558cab036e28b4569812d0091348e7048bbb1c1e364cae9891f112e2c041ea83451b62331c29480091fd2348c71ac89518fd383e341867922c9382644b8b01163a37c649a8da897e32c74494893517e23fa26d8cb1d0c4e18bc5dd8a2d126a40f26c9d3c5163a223c7af853c9acf173ca044d039ebe3832663ccc718272c74447853d0f02340c4118fe9182624144838bbb1b1a574a609c88f0a7a359c60995d29acf4f1468187f9163a208c7f4888f0a7a359c806846f11ae2acc4b0914d1a320e9c1f68bbb119643945164d03911e14f46b3900d163a36c47f48d9311fe24dc49a95d31b7a2eec6818a2d036e0ecc6f890ab12922acc4b088cb098137c658e888f0a7a1e046c98935177624dcae98db11fd2359c8068d03145a3ff45ce88b1289e0ecc0db8dbd11fe518c1fa9291119613044fe89151d3222fc9ce96a9019601dc0a680ac9a07223c29e8b1d0f0222c41f68d029b632c74447853d1252364a5c8c929117220542e18b909b272c744478e090a7935be06580e7210628b26b3cb1d111e14f460c8d03912e2c02349c8890d250f5e1a2807b1be2221c1eb8d73236a03bc076800d0a823702663cc7d0fa23222610c54f010220a42e0943a98330f548a64c13963a1e0469593c49823226c29e8c1107da4f12608c53d163a453445788b12f6223fc49489370ea21e647f4954100922b4ca854c0f8a8a151c9254bbb977631ba5f8c6090d062eeca674a8d951a54125ddc7d118e52e7662a87d118a12a365dd8b9d151a2fc4aa84c0d83ce0d1470894f315712eee9e28bba9817310c3e88c3e9777542c5e88b9d151a55445dd900d077214f45f8d21529712eeeaa88a8d173a2eeca824bd7868a5c5a5ddc93720792e7654683a72aa22e745e88c3507920ec41de853d201a2dd45f64b9d951a0e9caa8935f112a30ac1e483b1077a14f48068b0116eb5ec40248ad3818a40f4598893523ad2a36569935f145a0f1cae98a8d201a2b4c516935f079a14f4ad19550960360c45f14ad3951a4034aa88bd117660f0c1e383cd17da30d429e89371b512ae6460888c951b2a345e883b717652a369af83b7145b2eb43e88ba8890f408c47d42d390461de484e8931056a2ae467f41e788920d1c66383cf090e36c41ce819b084a0c140f382d312ad066e516819b002128b6ae4819b0025282e2a3861c81d3070c07445978fda3c2a048c6cd0d9e165c04849cb8efe009a348c69108e623624e2c3e115b10876906821c92a70f7c58048cfa36610f452547f58df24452011cecb1bdd0016b0d8023000a220c330d8bf2971001601187f507ce001468c89cb0046001468c8c1b0fea0f9c60583eb1776198460f94930ef61bc441f86bf3196308479f80790f8e233c3f48c190ffa4894491cedf1cf9233e3fa80050046307ca4986f10ef601e440587231097146c82b806490170dac10a871d0dcb4dec30340798e42426c10a820d16b100163fa83e718160fac95b83a70cc22fc40118005183603acbd64005973a304c0db89c5177601e4011884706421b9460782d1181a632c7fd803f2366292452889911376258408980051d111b967fe95450dc9) (ReplayFast.packedGroup 6 0x1afc3c8892b1a66288c08c9519106a273c45a821b0de63324a9d90232831046608486bf0f2224ac6998a2302321a841ee84f11b625cec69244f18d42042435f87911256288c546861d280a17048f543dd92564e5a08cc92b021222bc1d386bf0f261e443a88d33144604646298c411912322c5d58c2d17920c8401f862f09e22ffc06b953d123a14f458e87f907ba571229ecbff185a00147c48de1259113c649581091a6622bc1ea98448233042435f87930f221d444958d33144604646188c23184a4a8c6178b9f177a1fec2948a63007e18bc77a899b237219dc7ba85cf17e647ac03e973b094a121a08cc1090d7e1e4c3c8892b115e288c08c8bcd17822efc5e58b971bbe14a4531899b1eea2ee41ea84d5976e114644b8bd08233042435f87930ea224ac6998a230232315462b975b0642316c44b891d17ba57146d497a714f5046608486bf0f221d444958a2308a204646228c490ff60c8444b891d17b657146d48a7b09aa2fd208cc45102121afc3c987910ea224ac6998a23023200142788b1d0ff254f44eb84bd14c6266c68741198a52114408486bf0f261e443a8892b1a66288cb4d853d02322fb46d4953c82331144294969b1256042451186bf0ea21e443c9853d0ad6377c532810714c626543fd8bb302323c8401f862f06ba19dc8dc886b1bb115ae0848a23193914f644b84bd17d236a460144bdab16377a228c1090d7e1e4449588af18862eb44388c0107aa045a1eeca7b150226444028113035233b2084c53d112a24ac08483dd2a1661f422891ed106e346440a8005115e0fac1d38da90ad631245e88c3518b6301c5d9803f0c5e17aa1eed50b125622bc1f586bf1b5247b4228856b021214f43d0882b105221a4811800d0dda065c1ee84bc8adf408c006807f28211146a858451000a24ac35f87510f36382408485e5204620e43fc8e0f0a7911463258e0902121794811830911da23cc29e934512561afcc3e83470842113c228937b0ade46822f2ce090f3624ac81b8deb1c3e04243fc853d1bf261fc25085e523d62b9c44a94ec9bf324ac35f87510f3640dc6f581091c3e1fe429e80051c82273c6fc4e41a14e542c6d48cc89c3f04243fc853d125623e445c86bf206e1e6c00287512a16383e6d48df9912a331e61a8c07191e2f441558f608daf0c3c908456b9ad6331c35f87871256042436b88af0d4237e430e856b0dda04748f58e09a3da542a6fcd73b034220d2663c92b02121afc36b86a1198e20e441b8d6b1fc60032663c92b02121afc36b86a11ad618742e49191198e22d4b9d46d78d4220ac4148869001a1bb40ca861e821324ac58e950b23da61f46d481090dae1a8447d861d1b625d4c30f8d1925752c16928854a8daf14f436b892b2a1636a486946d7aa1647b429e86d7112a30d236bcb0518b6542cc3e8b0512562c740028da9021247b429e88af07d61b5c9918d191b6219dc6eacc491ec62eca582c8950a791b5e39484bd912a474a084d50b125622bc1f583a70d7e36a4c3e91ed163a001429e8deb0f0e375444a8109106a30d46478bd1193a301c2318e08821324aca858da90a7a2254603950b0d7e1e1c29e8895191e24ac6f58895193a24ac58e91ed1b521afc3a888af07d637ac3c3987d1baa0e9c44a8df920460c1c47884610cee4adc7078e1f045a4a244f089e31d323674673899b13fa1cc428f8c3518b62ecc19081a71d12035c0f98613021212f4215856f160a4a443e283750e0201da2b7c6d70ade17fa70fc92b115e0fac5e84e0f97a2382694489e119ce558c64b4df991ea323c5e88c9d180e22d4b92822d192e5a544f04dd592561a8447d861d0c3e15ac0d091ea9b7b2f545ed8b9926fe2eda6d8c8fb1992506258ec8b91cb223d424f9022916f23d4ba790228d4f225464b464b913214f2278c92b117212749a088b71cb23efc1f086a720461a9418484f08a7b32149e2892b23da36a44578c2b17fa0fac5e38c85163a320448e864b102a546463e8c7f0a7a4a6a325cc8523da30ac58e8c81123a192c49588af07d62f1c6d48bfd30fa2ea40028cc908663abc81889fd18fa3a6481b8e4928321a846284b1d925622bc1f58bc71b522ff4c3e8ba923da34646f58c7d187e21c458e8c508c97321449588af07d62f1c35f87511b522ff48f688350a7a192c47c88fb11721fe40028d0b1902346463e82ab3039342e5e38c2b2a8624747578f3b10b1192e642892b115e0fac5e38da917fa61f45d491ed18561afc33b86a118a2192c45c8005086239243178e99187e27f43cb8eaf1901192e4958da92046321441a853d115e0fac35f875123da30ac47b8d0b2f261fe463e8c810c96550c48e91969b271bc43bd882312ca363c13795831bb917d66fc85f49a8f1f2c0904d0fad66315a278c8b9069a619c9d544edaae22e641db8bd4867b070c27684f108a60cf2685c92b1a150f7649588b92dae0f72685d3d507b9331e49588af0d7e1e84c2e92ef27360fbc0e64815925622e440a98bd20451e6e3cd86be98171e2470f4bf19cfa2eee76f928090432f8c68b8d5d1ab620825cecc2b120e0014b1184331e0a2aac6c889a720be18fc20343f9807e0fe258ecd7b27de346449a800b1ad61a84ba9861d0a96494425581951c7621a437643f994ba0fe2335c935116514f6447853d1c12016c6058b1d111e)) (q (ReplayFast.packedGroup 6 0xf5461894d5186e2ef44018bf31e7e00aa278c88b23b24a42272cdf51a86347226dc6f719a913462898724899f2ee45fa827b17e5127e45c9628808303842288d330de2187c35a8a7f11ce238c7928a3f0486029402044519a3201c2226c6bd0332049c3bd8e912a6e375c05c442991ea23dc24f8a7e86230c445f643af8a321e92188d3c706070fd45db8311075e0c0c5f743af97322f6456c8bdb137a2fa41908775137a2fa40088be100122f7c6c18be317da1f5c32d895e86d317743554311976e2f541fa8bd9301a0c449a34357a9fe2522188cbe5045a2e647ed8bdb0eca00fc4388bdd1c1a22c473d878b01962fa4184ce89240626da181c3f506060a647ad950a86070fd4578429997b2234c5f4891105310ac63918727110e1bdc37a87f10fda11340a082b08603082c22b88c1238a024a00bc20b0dee011c078807f0a5e1dec6c1872107ea0b74a038239002d00f6023931b01da02a4775829f2bb2032c01e851f06023ca444b8f3f2c490c0628f889717b62fa424b8be730aa2f9214fc77b0de2360ca1898a107ea08f412ec211051100f664e86af180e0e0c74c8aad007a235c9128c8f0ff2325ca1891c5053e1efa11dd31326765992102c11d0bfe18049a986ef292e11fa0e3d50b003304740088019115622bc3438da907d619c49bd87a1038e45ac39c85450e82180c948807706d62234b3a87b8838f187431086a301074e0c92880290c05006682b811d008e006430e86210d3e1a8c36c945f001a18049c183d5068a356c04187a1048e295c19186d70e9d020e11d942706020a14107820500ca1444076401991fe47b408e80110a3e00646ad88b11aba0e9c041825d0ce2071c18192c104310c0e0088d5b1aba23fc8f6835910422254c4941c7af5e001479f883b06ae4634903939f0866245474681c684bb17fc127cfad0c01020e00c88b1217a151c94880830bfe1804014836b00ee16740b7d0db2239020e85e92911aba374c45883a71ab623fc82b91ed023a004432b86670db219c49bd861f0052032c0cd860306d20dac03b938529ae12ac12e80051e7e1ee4460822101261f1ca86918d273e61dcbd7838702de278482f8d9d18924c545e84019a0ae0474023801111520c24a2f8603261217fc30f937b0336006454680830f42282c39c85450e8210d4006831100ee12643dc4083868a59fcb94823b046e565a00cd30920ae187c0cd80cb26f6004445488ff23da011c9c2807f00fa12ac18183110f4261dc2a59361041e0054002824f050a0ebc421801901061efa1d7d7af2a1a03e48c683b3146a4132188d37b002215143a0929100ee223412e87b886131d4447f91ed023a0044282916b09fa018c338859d0b4a4a443008b0100ee070c33b869f0d46186c181854b001a605c44687890e7a1d041a183091e4e0a9c9eb9551062207cc23083af0e16294c52c8d53020e23641eec011189620bc5e943af875e2f1a184c4a9106223020e1d05723da187c92a86e6823b042457383ed15be4b6465480c50dc61b6433894ab09a10426a858071a83a0044c2581091b1a22c4455931129aa0e9c03886f11fe242f42a385f5023a195c36c937b0c3e0394b97800d04ee082c12187c72d3a3c9400287f903860a965ed8bd9176e2fb43ba8d8a823b004445886f1217a3fc42a383a726223634c258601023a030c05c86a32296003413b820b04861f1cb4e8f25000a1fe40e18bdb17b22edc5f78775100d070e79f8005112e329461a8bd1180e245482a411d8c3e0474373407191620e9c6c680708213612c024810911fe24e445481c301ce1dec0089477112e0a665ec8be517aa6034a1e41c9845a18a20e1c6df0c3d01c60088070821340b4c25877b207a042208cd4d52de22ab474c8385070611bcc1d93c88213004445783a700e35354a3b889717ca50f45ea40119256042451186bf115e1e4408c80111ad604740e44011821224ac08c903d1446507457388af07e21afc3c887931a66070c1ee801100e261143a8879d112e2f6c25e8bb680e300440e181091256046481e8ae7115e0fc435f87930f221c148478bd9112e1e72008c92b02322b9c45783f10f4624ac084811915ce34ccc22810907ba070c5118119283a24ac57386bf0f261e443a8801117b62edc25e8bec8023042435f879308a20424511892b1a660a9458e973b0ff222e40e18119207a507435f87910f26012445783a70ea20024190889718925854603852914c6299474a822d15f23cf44cd810713ca29ec0f984611d120e1447c80cb20461a9492b82990612153c2ac885b0f8e004436d8071024e4ac46df80b8802335641aa84290022028c30043dd925604641528ae7022d0a96084892b023240f445783f10d7e1e446998a232a3220d445a821b0de6106ca9d856e838724ac08c8ae727c50466495810914461afc3c881c30392046425c91ed0f2634cc15241c98d421874c3c939a8387046408484b923da1afc3c98791125622bc69984cf0386072447d82a50c3a187c2e48b04854b14f4a9a41c992560424457811909b613940e481a9097247b41ee83a70d7e1e4c3c88d33144619dc35086db28a248648a585ff0c021c5c38d80af05ca0a442b584f118822eac5ff862f054a49ba2b5cc5518a62f045fb975b0f965284ab1453dabd613c644b8dbc87bb22d44f441198212) (q (ReplayFast.packedGroup 6 0x490437d4a218cf2104237dc4db0c061c541ba4389868e0e222a6cc0318625a7c219918713f636444d395dd11a103e65ae8c9d11a60abc07c90b111620f9ca1240f996ba507407c88d3055e1fe42598897219e22c445589430a9a315ca2786652522415c0e38d8f0de201e48a58547101642dcc2985f502df17f40b780768a9b2d7446984b3112e433c1578d5b274a300c07c88b1074e241c41987f901ae153456b868b24ba2ab474c8af7070e288430c454d91a612cc07c82af1156250c4588897219e45a41b1854d0df6192a2a6c8d309660abc455894326122d7444b90cf1ab64e9460188b1074e241c0028433209a3a6444a89fd155a42cc2608f7d107e146c0d486770a992d763fe8c97112a42cc5ae87fd192e03e4469927f2849174e2e98d2d0d292d7615780f90ffa2d7463988b1074e363485888d31fb2325c3fc8895112e42cc86786f1107e0f541f58f25312e30045e582210eea00fc6e18ceb9bee3a2237dc6fb0dfa01da66ac8bf00092d7646987fd192e50945ae90b1055e2e261f388b08fbb1dd418e87dd1ca92d7636188d316630abc25986c0963b18bc7474b05a2da497a56bcc670ffa319252fcf19067d29666188c2f0ff630b2362cc451916219c62b46a798fa31fc3fd8c80855f0abc3bd86c500126254353889529a11a9e157877b0d8a002435346c5855e1dec36289e894af18bc92f4a0b8c5e2e12362c6c5055e1dec50596e929a1282e3628a0b055e1dec58493c494a7032c7084a0b855e1dec51a46c5855e1dec362801114165344157877b0d8a004451ac8953129282e00886a78d4e6252362c2af0ef61b144f4ce35192d1b16157877b273e1b14a854821984e196c61a46c5855e1dec41087890ea22004a8781fb83f616ee5e88895178d07ee80a95510092257457f8b8f18d632146248c350bba0cfc53d8a8115060af44dd8a17149a2584c608bb3260a4fe49f386c503f6197432c85bb28e525766da9317064220d4c2b895f1ee120d602482bd87da2cc4a4442af90421d4407c881f055e0af441a8793009225ec004801112ba2cd45058c891792318c61687cb0cb60c844af95eb13d22eaa505c0490ff62f2c6178fed139e2eb444b8be713d30fb45c49488939f18d4094497ba3ee32424aec2af103e03e4495c92b19222c24c22492ba3ee2c241a64835855e207c41a96d1103d20deb6888358ff638d215ecc410ff6310a157d39f01f20abc64f84b9106620846228793179a00fc3fc881f01f2327c15782bd000a004463a86350012319c32d8c8b19261d4480a8c31036e0f1c4e38c57106e20d444495f111e64b2c0658113131e36443d5905e91e70834a098e53015e36a4119811511c64ac44c9861d0a0a28646fd4837912e0f545f448358f264aac1a6c897227d0af64198c45002231d431a800918ce196c645849d057a0d3424688b91cb2405461888a9036e271c62b888d14fe444c44b87a10e222fa2157c8331042311407c8c9f002231d431a881f0012319c32d8c8b283a20d480a8c31036e271c62b883704a21e8415788b9306a00f44738392855f30c46018833055e0012476c8b90725239e26d886b8e1e180a41bcceb179920d607c8c9f103e20be44b8b0917d120863c8939f0f221e1c40f8e350f221e1c40f87fb2da1207e6478c9d0ff6325a40ac1e71181201658088b0886b10d4b5e479d91760d345a8879c8f733d44647479d9176442c0a686528f37187431086a324a11d3e3bd90488e7346fc62546df9a0e162210ec95304391a2634f800c853f1a24a93405d8d2225c4408917a807b017401e8d592805017630f86210b8e1b7c28c85130a3639ec023949f0ef634cc131805d0c0246140528065147e238c4a18d85001a592c14f405d8ef6626c33a894300be5fdc53f88e70e42017410b46df8c3e17fc58683111162626c33a80630b4e167c66d8727293e09f410b43118ef61e44706403d807a180c58693132d3100f628980ed007a1e4c44b8310807b144c076921d0152146432b803d128657c442287cb0dbe22e40e98aa3112e1bb65268a5e8dbf211451f96772bd6225c52f8bdb2d5a292a01ec5130a3200449bd8673313600f430e46db89e208546d1860306e21afe289929089e30dcc27883768d4b19e43418b5c8d13535400894cc8d0f1a2434689748b4314643c8857d0af217042d0464b917e22322f5c3d51ab625ec3d0459d917e255440f87e30cda194c92c814c8ad7199ca604559986a156461a856b0b39179683b87230e3e077c4328f248b3b23fc6148635177a00fc07d8c350aa630c44a185dd0012309c2bb87f9105a239c61787cb03da29ec5408a17149a158c950851f0c3a30922bbcc3518520024613865b186217743bd86f10c6a2ef401f80fb16462b5c5b38d8f0a3e158c50c8a17149629ec950908d0daa309433f81b30f464ec47f08c2f229215dc9d4456f86aa0e222b5c0eb12b910561a284148a7b1fe4428902b0e9d00ae0bc92af0a7a1c94015907c8a7b30d429e8559911e30ca29ec6f1185a1bcc61784f106e60e9c89e83eb07da0f545de8bf3045a55dca4f860301961c3c1c288ab13c223fc673853d2f4a30dc6bd8c308a7b30b41ea8bf318460fac5de8765101a41ac6738aaf24823b32015c21509e20dcc1d3844f00c61c140bc92af21365f7c33a8b6918661e2c0088793211e) (ReplayFast.packedGroup 6 0x15340fd8c79189e30a45d38bc50c5e557c6c7843d0a3e28cc44b8be107aa53741a28f4711ca2a9c1cf41fb83261fe4157834d08ba405498880470716002401e854d0bba07ec2238bad172e2e8c5d28bb30c4e4a843e58a5f149507ee0c99015173e15340c98bbd0eea30bc400845d00120d343fc857703f6542a223c6350a9a17743fc82af069a4c44023838b001200f449381b708462f045e186790da6292457b8447110e1bc421a950a888f00245e18679088d108e2a689270c6a17741a682af0ff200fc1e38423091a2a04aa8833e891b0f1c01f8775036e18d42ee89951a5e293408a909f236602bc72244238eea1bc46c787490a3e0884211445d83260abc360438ba312302c11f83df1c3a222c1ce82d924a5064e1a680f9055e064c6cd838b17de0084a8686f123510e2e07c91ae83270abc1a68243007a153407c87f903261bc46c787490a3e08841c583a707b6123422e449d8e46077c83b448d925a34ca22ecc4b218e2ed45e98c5d1812177431a8775007e035c1c28a1b0ac50e2e1a68d830325090e1f888b0832703e415795590326090ca2c432398ba5dec60442439b02542a0c9cc871b022f8a01ec2af007a03e445588b1125a5c32070cc2f188631cc8d98bac807b0abc458803d01c20d3415787f9289e064c37886fd04861d3429f82d100ee542a168c601145a180a121c6fd0de200443a1861d2cca29fc3008603047a168c02282d10051064e15788ab007a03841a687f9289e1d1c3a481930c3e238c35a8a7f111a42ec11e929107e9064e01e834d055e1fe4a27849f000a1d2411091271156004480a800901c215341c587ff10020e9c065839504865a6411c83f5032610fc61a8c2918462ef419187cb0eea257221fc43f17a22f0c5df8bc5177210cc32d845188c615ca21fc32106fe301c5fc84b117f62fd432d877512bd0dfe190846306fe3a644fe92c927ce31e20c9cba716a62e7c5618b0f17422e6c5cb961706421dd40c9837e848700f41a682af0ff2513c24f8005224e1d244558011202a0024070838b0a9a180430186570b4619d401497f70e4207cc137824317662e7c5cd8b9708531f2c3c142438646090c63c8c4917a218d446742438f96090a191cc23177a1dd42ac42438866417c54f8aa3154a26ec5268961152a352201ec0e1069a0abc3fc944f01f23294a6a86c111560c8c0e386f11b1e1d2491b85f50486187c1ca842922d218049bd843f007a02a485b8078887f180c0f48277216e005a214c3952d324e0c0ef819520ba3772121c6d90d46526430090bb047a090c03b83f48647385c6898cc306461b6430044238ac634d474440e584865cba070c3ed069a038407c80e52a1a11444a18d3281cb1fe41a680e107e601241f682af289e542c3788d8f0e92151c02080e52d0e5cba1c5c38b07da045a1c5c117175a153407c8c99002233bc6398c2f069a0f541f58bcb06420e2c8a2845d071227a21c5cbad01f232640088c73001230bc1a6854d0ff228045268c971fda22548d98c7f21ea310a1a6c81f069a153407c897b055e0e2c6c09844869b153407c897b00222cd448d82af0ff60d3424e88b1265e0fcc1f0963e869b0d342a687fb055e108c56f8bac88470d1c3fc80f90a9a25ec2468a59117200243fd8c6500222cd448d843f055e03ec21491b3188637346ad88b1008a30045108c5519c622349938423248214ec9c0800c893b15343fd8bad01f225ec0048011087e10a459a849d14b246cc621891b055e3d9444b913f1b9a356c973449d81f224ac2a644298a9a03e44bd82af085236041a644298a9a03e44bd8011166a00243fd8a471b2222543538a5112c22eb448d843f055e29648988897227e10a4426849d000a3d948c38681158a30041d38d21179512762a682af01f225ec44a86a7112e2b5c89f44299236234456b8f64871729642a680f912f6004459a891b001210fc6448c630f9621145d5838b036e314c31586792a8a1b3c5ff8a471b2226a482f889711a2190c60b913f085604c445c849d1da90e2e1c58a5901f215344bd80090ff61f2c0088b35123610fc2148bc9112e44fc28083d51476417c41b4a3b97fe153407c897b112e44fc55289611d5e20de4768c16885315343fd838b2bd615341f58f8d008e4efc41b438b8a9a1fec157838b1aba57aa1c5c2af085215343fd8bc90a020d3452c854d0f961fec07c897b00222cd448d8009087e0f541c58bff0f060012280c2af11610e2e07c854d12f61fe46718a590ff62eac1e38321055e0f545ff838b0c3a187c28080f115ae1c0a1c5ca590a9a03e44bd8011166a06dc3fd8b3b15de200448d8009087e19dc1c58aa3154a29344b08fef098e38b48d28a5a871715343e580f912f6004459a891b001210fc1c588d08847207c2118845855e10a656f834c88470abc3fc88b9103e004421188b108521acc671804504e62114280924115ae28ec381442987d62112211c6b30ff222e421488eb103e338c15792fb116218842119241069910fe59a8fed0cb61fec6314423911622e400484231476066cae484ff16190e2e3598a7f0ff222e421488eb1116123452c881f19c60024215843f08460e2c51d913f25261bec93b454da6ca0abc6ad82af01f2327c6c08c93193a0a7c0048c67002231d432d88330a9a306c44a8c8115af0d1c45c88b1111a))))) (q (q (q (ReplayFast.packedGroup 6 0xf9c36d44b7aa1a070c63d8c4b176a18d45e9861d0c4219dc0d193830c02180c32b85050ae6327c3ba85dd213e536425b45738c4218740d193830c06146c30080f124a202a45e98bb518120edc0e1963b1ffe329445588b1192224dc1fa952114864b0426f91c68a47068c9c18eb086033d3c68140838c3a18840d180828387005464f8a232a19010e3fc8f24802b3294a568573002a010c49c8c3711fe211c1649459190e1bcc2918c4b17a61dd4180820d06921c84392877b1152504c1b780af085605d428d80c50bfa3ba48a58bb510760a8c01f83c704e208841208e89137e36744ca89ff20e611846d080cb022218bc62e847f2932070a2b9c043108e0b24a2c8c870de657641808a4300f2452c45482150db61c942acc51300ed0c0642382c928b2321c52191c4808732940218da92959010e2918c4b28b2321c6998c91008632945e9877501ee2ed4a5c94ac81ef3174317855880875164643884705923294291811d008603dc8f694ac808722ac8cc88af1a661bcc6dc8d6f1b52519c54685130a3621cc102804322160c049bd40f797a634cc6488c09045a22bc1d3884705921bcc61b94d5243a20ec19080f70725156662e8c0901ae14a47f5454d8a0a4c2229cc34716a2547c1a38701248214d603b83748a4754348d7883f17dd14061ac88972b39126e800884288472eec42f44218842126c24c800c87bb24e47e5434da15e108c22342c9aa1a3294a568c99193e32943e582c9006e290c41f8c4b23da30dc14f979117a60d343ba8e7d0ef61bc46c1927f14f62a0c84d8d5b074e2ed44dd89611016302401f8eaf1bba3a2400285130a3608843f9948d2cea01da1a6c2c9107e312c64f8c910eba32948f6829f186e290c64c87cb006e2f4c5c69875097a356c1ea83451b521c4453d8c5d233226ec08e83dd111a452c0f988c1089e394a164cc7b29b20d345da950d088e57642808c4b193e2f4c3ba85dd007e18d401b8c99194a1f2c7288a7b142e158c28f85650a0a3a54291877b19223a8460483d50e2217ac7a288150591148e01b8c4b1932327c65287cb0eea394453d8e950a46324470c8ea118ba348c60445238de237743a798531b7e148a280c79328f1111e8578fdb12860f9c1f780450b410d361a68447094b0124652845da96a52b2223d50d215e108e3c8824312850d369108ca4864703540688cc0859330dc3ba920b01f31234540403d891a280201bc0f9004600443fc82af069a00f401b82c9112e2fbc45883ed176a35745e98c5d06f2108c3a387490a3e088419189e3133622547ba8c87107e312a211c6f114690e4604095828593008c00880f9181200dc1578189912e356c5f74037804600441644023807a00dc01181890699051e2508146831351d49f54037806e008c1a6818907d609cea3a950a83130d3456c8022806f062401b8023069a03e481b947529e224b498b4037806e0624011834d28ea62fc9e24037806e2cc4004818900460d342a6947504e636d444a8c61175255145fe427383120d3401194752abd00de2598023069a16c4011834d055e00dc25184a5001a4f0c1c88ad8806f0d3401187f9055e062413988870e8e1d249538b550a72091401b8da128ea4f12139c34d00461fe415789c5008a00f447e842304e63b646b4427391160e943a1827288471fe43a38539067f02fc446418980460d3407c81fb03122b649fa83d527ee2fb42d0956e859303e465241fb801232920c4c34d004651d42a68c970ffe00f43db8c6b01f23294157834d0046554481b892d190a301c44c8c35206e23fc56c83a7190a2e3c5a58aff18f22fb4c5f8dcd256e2ecc0b38bd11e8237bcaa286ab064228bc51b865d0cb2173c52a89e512c214042be84c705925c9a011c193055e15341a6803d08ba4054004802318aa30e46278c5b21ee30943e585dd27c22f7456f8047174646cc5258f19112a0cfc62891e71781008e0c987f9055e15341a6803d08ba40540048023031207ec63c8c490f6e2c443138adf29da1bc46c7851f0c1e28cc2118a1910923ed4c64442394663c6419f888317a107ee157802303f6225c56f8be083f7008c1a681fb112e220ca5c8bda83f71fe42a6834d0326117400482af202a062401181fb0c4e19e432d91f51492291c57b89a90c26183c44b88950c86032c28f81310e9a363c3a38b3903d62f8c44580b7015906266138c29184630d441086a50c4e47ec5248af70c1e225428f8d8f1855008e0c9854d007a11740c4901500120da4aa58423184e30a45f98b9f00460e2a211c54d032611740048189007a4054211836998f2312460387b71766059c1b44423808e064c157854d069a00f422e81890012552c44b90b5088e317c5d284231786479c81a44478ff215341a6819308ba062480a80092a96111c31386790716292457b8b151b4e44a2223c189007a153422e800903261fe4157834d2a96225c85a804717f62e9c31784471466557c8f3843d1789140606b83b30a69111e7ba851f1b1e557a1c5c627254107ee44194b915c1062622e8009032600f41a6854d055e1fe49888047071640540fd8c3d1886308c5938adb16d62e8461c8bbf18763124400862b036e0c841e386790f96196c3678a4714a236444d4896111a2190c8a291a5088206249d441fb83261fe4157834d08ba4c44023838b007a) (ReplayFast.packedGroup 6 0x25545c386a5171d25563c08d191a562e3c5bb891f16cd23a641d8b8b0e2223a43e48901970e25745c747c9809a01ac02780690096019c5798847006e1f22474c0c516a602bc41d8b8b009a01ac02780690096019c043808914f6264408a810d074e0edc1e380cb06de2d7c5b38d73099621265c7930b12b11f26045808d10ba455c3e387c90ea243345bd471190922e3c495871117121daa388cb8f0e221dae4478b8a8e232e3c035806900ce013c025804d12b224043b58b8f12562124388895d170e2ddc5b386f904a251d45b5804911be0afc15e806116a60f1c46788e92eee545c32d843308c22dcc4aa8b628ed72e3c495895d170e1dac3ba8b7b28ea2daa4aec06b00d2019c027804b009a03ac4acc895307d24665bb8b67171e211c3b5877512862dec5b588d3264a4754aa38b6e920324ac4248d19170e245c480876b0eea2dec41f8b6a922f0e9c4584901925634645c3801117262d9c4248711171e1be447497772a2e10ac219846108de2d8c7cd92d5117a3c32388cb8f0e222d9c14f8919123e2e2c68c8b768e2323fc6bf8b8b122e2404388492b971e23d644b8b5a91d3212437c808b010e27f44ff89bb1e3209a46b6915691bf2ddc31a918316a52126026804f00ce01a4035804b10922266c1f8895171d1c465c9871116ed2136286860290931dec4214845818a2d4a421cb8b1077223c5c7483798d63edc62d47ff8de623a23fac34525ad0e66948807a840f1c7c390851b040e08445ac806481ef329407b83991aba52b21ccc7f501ed0b263ff9459190e20dc1cc82c8906f03dc3ff8667102a1d0c164ca2305912056103821123391ffe3ed80f728f21fd63c9950c87e70fcc06291c125b24444301923b22e91f6e07b8ca51f9252b23e9c7931a411e163f887ed2da91d3e3f087428e9b1f1c3e987210de632523a1c6f32fbd1ce632b86008e2322d4499882d09291b065a38afb1981125647b88f5092a408a35bc8b50f7e0a4475a84048d6b144c19f46a787de3f7a352c91b12061a065c9801116ed19ee5a880768b5f4ef433788de86ef522c1bb92af2fbd141e2fe86da89931de4013447b8f0a009a18cc50d01d9075e6618d13034603c20c6cca90bfe180c586804500ee019429b84c8830b26944e841638e3e614c3f9415f8efa009a014c6010c06419c0144055952625846ed8319247a119440082951331014e3bb88a7152625845438d53151e367401f899502be34bc02a805302c6235c46c818514560bdc5438ccf151e367401f877700aa014c1938cbf12e2000c037818d1bca09a44d68a27142226d40eb872b0b5e0804837850726fa14ca0b1c777114e2a3c6ce803f08fa11a423d90ed064e26b46f2826903ae2244100415f82be058c08a46598172180a2f6c8d50bda235a287d3eb22f21a2c90b424faa1e2bac44a9138803b1bcc3c883e7257e196400e87210e3e085428b850f249e4ce412780648cb30f9c6c145eda8de41a2126c84316f1089e12687ba83874c6c11340f7838603dca86834d01ee54343c891af17de14647ed8a43256e1fc42be8f1f0bda36aa1aac8bd06aa223230dc345310a4a422fad241043113f63158a4914a22bdc4b0926524c2496c67a90ea8993167c2ba44a58b3e2d020c4c0f3076903de8d78bef17a6070c0c484a509fa54345da8c4b18f6132462e8c910eca03dc4d18c9f05923714b7e8c6c89fb46bc5f784a5176a070c63d8c4b031231743138bd3186e06dc65285712a1a13246488765195603dc63683d514865bf4164878b0fe207bc84d82150e2a136cab644c981d61bc43bd82c914860afa22ec0c50db50626652804908ba062225bc8ff205a15c2127c0bb2c6506265e98c4b176a00fc0e18c7b0c6a093c25b86210c3a032c33b84fd186e06dc2b9899114921324652950d0f160622264cc7b193e13244ac44fd8c3a18840778d3b07b6568c47f88b1194a13f46c1950c89fb070c63d8c4b193e17743a882c90cee18d45e987a10fb61bcc80494670d9a292444b8a1717de427c2f585050d7a1adc392808116f112de1278bd318962ed401f81c318f618d428f84b70a0a13f46488e7b0eca032c2b08a1d132e15cc61b83db2b4622c465287a10a361c6ca8994ac8ae706dc1e3811289fb093c25b84fd0a0a147c5e98bb5038615cc625803f18f618d464f82c90eea1fd42b08a19194a43fc52588950e72321c1ed8d82896f093c0e185ff161a12dc2a285f505921fd46528675112a169c3a78c868beb093c2b9cc192bb112de1278bb51c1a54346b788af11fe0d146258bd319221d9469185ff0cae2c3428f803f038631ec31a8b9316062d3c3c588e72e2a327c16485eb194a01942ee87db18da162c2b187251432285c1068a4b14f63fdc965908d0daa1f7430d867f0cf606cc4b4959705ce32fa127cbb518962f4c60483b72a1a12dc28f85f5192208b41278603161a383426d85730f1660922b9cbd319221d9401f81c318f618d464f82c90bba1f6c2b18725143a07cc4e0424f8bea12dc2b9824e8beb54340e18d331b0615dcaec85b187ce250a2bbcd8301d63d3c1fa4573aa1a146c28984b70a3e2f4c5da8c09076e070c2fe85732c76329445588b1126e0fd40758a431922152c73d91c72a42171c8a945738bfa195c2828c4b176a00fc63d8635193e1dd42b08ca51432292c44b873917de)) (q (ReplayFast.packedGroup 6 0x2352027c0671106013a033c7890df220b46058d9b002223fc80a8397207e2e4413a404f8f121be441680a71b36302c3a4823900ce08843a3851f116a004400481b5009e316c63c8c6b186a1edc603862b02d25e845f683930009013e0da80110f1220b46cd86f918161d1c28f87490442029c11c8067001222d40278c2718be31348518bf91f9e0014035839317bd01ae0db806b03de19dc2309484809f06d40088789105a366c37c8c0b0e8e147c3a480a70472019c004804f239e2fcc5fd8bf70cb606dc31586cf28362922027c1b50f121be441680a71b361d2411c806704421d1c28f8011009e30a4612816925722f62027c011009e06d40088789105a366c37c8749014e08e403388b50cb628840fe820f0a9219dca4285cd18ae46cc61c826d09422a149f5420f8cb628843c48a5112c2225c8c38bdd000a0fac1a393a727bd07f631a92b904e630e20dacbb325725b7a0b4c67900d718ac7d8406998f231ac61a8c071766551462d40678df220b43a38a7f286212aca42404fa572112a026ca7f0369012e9a38dcd240d006e009801b005a25ca009cb8f00262d5c41d8b8b02d220ec5c5801316ae01ac0348067009e012c02688b10f2622620f7c3a9289505a61f588f4828b0514983410b9c861802046c79504260dbc4458d992521022e49984931f0a121a044c0c51d56083ca0a4075868a01d2009c84300262e3a043d07f1d82066420c401380ce01a4026806b0096013c3308b7f00262e1c3af889716b6042c5b780870112225441f8b7a81132e1c5bb808916e6002444a834d16f50226352808b0112023432d8679156e1f1c3e587d7060a2e0a043c10b16de225c5ad8013170e1a940338069009a01ac025804f0cc22dfc3af825101122dac0438b7704c246ac65591d4810f019c034804d00d6012c0278b7f0a52022c043808d00222e4c4019157084629ec5b98a17261214142af410b912e2d6c0098b870d4a019c034804d00d6012c027866116fe1d7c045808703fa26ec0b4810b002247b45c98b67100622548ab8b7b14ee3f6c6a9811d11ae2d4c230846f078e2d7cbcb8268821707f44dd8169142e225c5ad8013170e1a940338069009a01ac025804f0cc22dfc3af8251010e02340858b93100622548ab8b7b14ee3f6c6a98b6b04c22354b04856282172ddc44b8b5b00262e1c352806700d20134035804b009e19845bf875f04a2022c04688d323aa196c21082612656292c78c885f006e042c0f7442183fa26ec0b4806700d20134035804b009e3f6c4ac4169912e2d6c0338069009a01ac025804f0cc22dfc0098b870ebe022c04383a707aa09a41168b5e821707f450b89bb112e2d6c0098b870d4a019c034804d00d6012c027866116fe1d7c128808b010e02343fc80370842292c78c889510c22dec3e386f302d22dac130917d0ac61414395810b0e4905a60fe89bb00262e1c352806700d20134035804b009e19845bf875f1fb61e441d3816903e642e2210c8b516ee234c8ea865b0d4a022c044808d0daa1b4433b88fd08c2098421088611506258444a84c516f60e9c7ed44218f8e1f5c182cb7b0de60d02130cb6b0092237a0fec89716b6004c5c386a500ce01a4026806b0096013c3308b7f0ebe022c044808d13fa292453d885f0ff200dc4018b9323aa004445a817116ee2d9c32d86d10cee23f423093e7098a2d4c1d881fd16bd07be0b88b6682d32e1c045808d10c2217c3e390c5006d004e47a801316ce488c474410b83e60992009c2510966225c5ad8013074e0f1c1d88b5316ea2d7a009c89716b61a04330825102165ddca8b842b086611845b1834700262d7c2378b930016004449488b911f223dc7e3927880270d1c72984151fae36840ef824b1fee5a6404083050842109445f81690025042e44b8b5b0d02019c034804d00d6012c027866116fe022c04389fd13f226ec6a9810b0ea21d645bd8d7b172607bc6ad81f316be08b413041ef80ce01a4026806b0096013c3308b7f04a2416457981ef1c5e2d7a0f7c3d503dd042e4dd899116b6019c034804d00d6012c027866116fe022c0438089217209a40f98221045a2d7c1a283d51a360dcc06580af02162112330c92b04a21c4441d866117151c465c7884911fe1f241a28b5f068e2d8c026806b009e01a402580670e222bcc045808d0ed625745c380370f96217453b879b1aa62d9c662892d1725212642189010f920134035804f00d2012c033871115e60944045808d108e00dc4248b67122e1e6c42d87510eea186c5b5479b8f920d1c5b1834516be118c5a9929114f62a0c74c89611c924f9c5b78b770a8a1e6a48bc7cb171d2126026806b009e01a4025806707ce21223e4c04d009e019c034806b009622643e481f30e2251d45b5883b17161dec48c8b87006e1dd44af89172171257e045808d137629ec42f895591fe34ca48cc83b171603ac49547c9971e1f2447a48e9809a013c033806900d6012c4ac4681923e241c34047c98e2220ec5c5895511d20dcc1ba83a707ce10ac5b3977713fe2e3c78c895d0f922e1a474c83b1716255412880af018a2d4c02288e912320f9c8f688b111be1e1c5b549198e222e3c4ae8b870f922a0c4b08a7b13762644045808701122d9c1e3810b2eee545c21584331ca62d8c5af846f06fa035c5c9826916de004448c8e1a92ab) (ReplayFast.packedGroup 6 0x540098a1e872f004c672438785c24af21bfcc8f18b63124ac08bb301ae33da1adcffd1731050e289814321350d5e6118ffd17410ce63c583338fe2426a184c76513ad05263b2822d1e7a378c2948148860b1124245428f845a2f42143c3a10dd20e72132d37b1cb509865fd8bf3123e301a107c333073907f691294e511b1071694880c51099005600a83a880670854283872480634a4441e402f8ee23942016ca7b1cf900565a5828f002a2cec0169475164d00b60e28b2b002a2cec018802d060a00bc313862f16662c3c8b7833911062c8c5898321006626dc7448265077a0ec40f98b1728da2c6a019c1c5165600bc3178b0f002a2cec3138b3322de2c8c0fe8b4f0062333c019868b165e444458b932116360f846c1820e80672aec0e28261165500be0e28b2b03fa2d3c1828553002a2cec0178033050e2c3c4418b130eea0c245998683225640e2184c305002a2cec1438b0f11062c4c3ba8031005a00bc8b78b23041e1dec6c19311074e0c2458d428783fa2d3c1828847038a2cac00a8b3b005a00bc01980fb050e1a2c3418b2f16664c248b48505015e0ce42b08a1d132e041c088835b074e20146c191010fdd0ce6182877516260ce45a54287838a2cac1828553005e00cc30b8a331b3a28641ab8b1706b62ccc81c8769050e2cda1adc305002a2cec018802d23da2c8c95c8b13078e0d6a1abc033038a2cac0178617146636741828015167600c40168fb116360d5c5998db9164651541df8b1306b71dd474443578066071459581fd169e00bc30b8af7155a28cc50c83050aa6005459d890f20721da43ba8b3716260d6c2b441fd860a154c0e28b2b002a2cec016802f006600240088b2f166607f43138611146628dc50c899720721da43ba8b3716260a1cc258d9b162e2c3c59183bf21010c165a18b4b051e2d2c00a8b3b01d60c120e2c1c516950ce600a8b3b25720c120e2c1c5051f225459b41c5851e0ce41ea81c486732d2c58d8305051e0e9c00a8b3b006200bc07583ed07ce0fac5a1829f161e2c8c5898339169e00441c4837f163d0ce614783eb1626005459d80eb16860f9c591832107da2c3c1d38031005a00bc237838713c23a646ce89fd1d1245143ba8b330cca2c9a147c0151b062cea143c015167600b401980eb16861dd42ee8b13290e1572101cac10f7d00561d48015006200b401788ab115e1d441d3887914ca041c4f2838516360f6c1ea83df16462c5c5898e8922b21e2c5a1411f8d6649d205dc8b5103a43a410188f6816f1c8c393888b0dee1bd43f880bb06e9023610983e306721e3c95f828f050e02dca5196cf011a4084023811f12a102de1f1878f04260ce414792bf267211543f58d050e4e1bd4a458517016e011a00acb4b002a0e5a136c4db0c0500561078015038b09b458b41b599e63a2200acb4b036a2c4c018802d002a2d3c494892d16862c8c3af81c5161e0f1c74489b71a2221e20e2c1b500225a440249182802b06d458988ff002a2cac018802d00660d5c599893512722d0c59188030ebe1ccc5328ce7020e2abc74488d7078e0ec42308b0f038a2c6a1abc72906ae2cbc8888b0f0832293c4548b65277a0dec0644419806200bc01988b11ab60e9c1f38b1b164611bc1c389e11d32339c4fe8de71dca2cfc201cf2b00090d5e47f8031005e19f420188b11ab60e9c1f38b1b164611bc1ab4403806200cc3a8878b1686200c4ef426d912e2d2a0dacb4b0e520c1481783eb0fa50056017803304da2cbc0da8403169e0ea40fe80110c322ccc57b8a49002a23fc4948b4b1686196c74f875f112e2c9c5898dcd162d00561d48403169e06d400a8b370ea61d5c210401584da2cbc0178033075207f430c8a3713ca100c5a781b5002a1064589875f0eca10865a193ef164d106645683a71f1e28121d4c3a9168d100e0da826d165e00c401780330d1618645198ce71bce2cfc2018b470eb61d843aa8b43164e2cdc37987e11e15100e5a5889504da2cbc01780330d1618645198ce7169600c46f38b3f036a1ca459b86f30436225c1a08b17164e5eac3b28b12836b09b45978031005e00cc0da8b4703fa46ec30c41fd8d1619e407b8011166506d6bdd862d0c622c9c58781fd002a14640da936a8753223c5a5426d969609b41cbc88f168d09b60048b4f002a00c4016803304da4c2433385051a2e2d0c4018397161e0ea43998a631a5e2d2c44a8b3721aa2c9c317856087531d4c3ae8b3721aa2c9a1cbc01500624b64988904f162e2c6c59183a90c510c1644b8b1684db00245a78015006200cc599868304da28cc51b8af719ce27945248aad1bce2cfc1828b4316960e5c4828b0f1b9e18ac2308403163662c4591911f036e001436786570f39100e0048b4f006200bc0198fb125fe2c5c2ce8004872f4c4458d93311cda2c8a182c03100661cd2136c009169e2ccc3418261805e00cc30c4015802a083e59b8895169507be48788d4802b07bc5a38751006200cc3c58791168600545998d31041d00560f78b470f162d0c3c98751006200bc0198011002a200c3998a6313364664597868b0c31083e5938627207107be0f78893162d07be3a88031005e00cc8de81ef03fb224459b41ef8c622c3c3168b270a3232a20dac6f70dea19620b4c64308062362053cc51175238e45fe406b9f9a316a033ccc5239e))) (q (q (ReplayFast.packedGroup 6 0x2f464b87c711360024a7e93ad0cce169c33793bd18f2242c3f88c9d29a248945578f1905c200bc624851902be058a170c88b09b616620a1c1450012223c4488c8511364eb41bb81430cce4ef417094eb042a5f7c44386f50dee1954ae4861e82870ddc44d888f112232149d6864d0c9e221cbef820d0bfe2d940a14377828a223c4488c8511364eb433b82e10c02031c26d856085c3226c00494fd111e224464293ad0cce4ef463c890b042a23641d197df155a323c01384db1bb6435c1bb8c49074e18cc3b088a6828b226c00494fd111e224464293ad08c213bc0a282e1029a5874b2083cf2026159c33693bd042a544a2b3c561110e591c8204561949e426a170c46105c222fc32693bd042a329c26d97de85c313bc230961d2c820f3c80982e1110e5f7c6b98215234e3692170c64d27164ef48208032828b223c44d93ad001253f4277814505c113be1a383452c810b86004888f1122321405e8c9711364eb4a7e84ef0fe2534464e87c708c24b3c5558a690f660a441708e7f029a22fc957864c85c3226c00494fd111e224464280bd275a13bc3f8961d2c8214b417085478cda17fa170c7f305c2544a296c5a50e3a544a277c061018e3934289871d25225234296414591360024a7e888f112232149d6867709de018433780c71c9a051438e852dab965872277c67708c2226c00494fd111e224464293ad0fe214b432686550cce4abc26f93bd127a32a416e82d71f2639fc277961c8a5b118400488bf2c3a59041e78d73234e193c33392af127a5442285c58f0a1511f62b395c488e3199c72f441d98923274647875d192e4bd4c07961d2c8236e49d643a38de25f7a11ac037046909563f58726829b095445f828b0ca60534c1a9504851722fc9de866d0c8e113c1d18e8700ed09561a388bf2a0a1bd44464235851632520f7cce7155e326c401823518ee06740f742358e0a2fac6738aaf14c634bc64d880318b2234c394823518d2009c48488d70c1633143088c0514120f3c95f96ff0cce453c6908bb11de65cdc6238bcf0a5200fc88285630a0a1654302850b09ea01da11acc9b11a624248f441c3829a37fa0dcc8890385067663b8c590f3e19e40048c6882a71f2c423808515f6221c20c8487052a054c0ce85dd14f2311cae28617063e2f3c619889717d60f8cb2694c2833b29a43e587b2826b199409a41538f96159c42b41358ad2237455589a70815015ea80884718ee34240428f9d155a3a5475f8ea900ae04d45e78795029504d663b8d091f3a2ab474a87fd108e021462c97d50a5a234c8a1949b026a146430180c5275904d662c8afb17622bf41918e8080af147c46988870a324dac31087950c3a068c5e786bd045a170c6028575196e0112003cd090ffa211c0428221117e015c78c885914da001c3d94057983a222455795a511b63f9446e8c33180a1184909400785d622fc60e85dd188e176c2ea8ca10ffa211c684808515f6076c1498135155a2aac5588e991d2a364452695a5000e13ec72e8c8d00ae4b645d881530cc6158420c89b1046a0954240415397622bec44a88d1190610e46e5813e80af4ef444a8c830a3211c2003cd91117e307431d85db0baa32846848afb000e195c2c388d1144a10e402b41359fca23747ce847d046a26cc2454007917e307431d85db0baa2becad2858725b228944e48bb100ae000c0038611019a02c40d9813512ee25e209ec5470a8a21242a385451112221c0dc819d311e1dec3bf813d01da5cbc36d860307f6146c38d95ca827b15140dc819d111202b420e813d0c0a05b43248152827b06e42a385450a3604f4422419d91124c6c0ce80ac8373151c44381b89093221c03b81b9895600340dc830704e1211603282150a8a222444384f106ea5234ae582d505c605fc84d97df0ef61d0439e96710f7e230447788f107f6210eb97861e827b222444380ad02d604f41ba871b311d20fe06b8c29187a11bc505483b98563ff4637481190063854846480f91fe53643c588b2900b152424547df9f12314a1abc35718711f665ee8bdb10e22e623ebc68b271a30ec4388ba48f930b0c193479b8a2e10623b5c48708311da64888803045a0ec47b992f91ea64dd23adc427000919ae3cc83eb0cd51b064388c3e85330a6444b9476825f2f043608bc317922f345cb812f177d1d5e03594508eab08b49bc88d48d832f344818bd08027004c360405380261f7a00ac0150026014a343c01500261a1a27ec01309f90c8e00a80130645024600a801301210fe600a801307f1017600a801300b91cd60098015275116fe00980150b7d120e00a801309051cce00987d8827f005409f4711802600546684527802a004c29346e9802a004c40746d1802a004c5154157802a004c0ab4651802a1942352c01312990c7e00a8013063d11160098444864f005419345e1802a004c2f0448580260054242468180260054a524665802a004c81d4661802a004c4084659802a004c79c4619802600548d14617802a42b2308c015002643b22b4c013002a410a2b0c015202d001e00a80068abf00544a5455d802600548314549802a253a28bc015128d128600a8013197d122e00a801312e9121e009801512e1000e00a8013000501be00a801300dd015e009805688ab004c4b54421802625a220cc01312cd0efe0098f368753) (ReplayFast.packedGroup 6 0x15654489a70792223c57f889b275a00bca468375183e10ac2ca8055081204dc39a44a7911e327419083c9007631244488c8515fe226c9d6802f0de61bdc37884db192e025c647948d06ea16142c187af183e10ac9638595180e0efca36869b1766339c5478f2286cb1c9489a872681d3223c01d8891190a226c9d680e9192e1bcc1b284a70e4a42848e2937b018e1812253c88f112232143798c4911364eb428d84a70fd21ffc20b87a5183e0544a7e86312a26301c3168d55198918c661a913b1729129e44d93ad111e22444258c8486cb223c0748c97193a2f4401d8c491122321457f889b275a07cc10a820d26f64b645d9863903764c045478f1914322e5442c8857063a173c2c685ad06ca141428d8513220a4ce40328077012e13ec0aa87f5160e089460343658c0a031c8e28a9c81d3223c64e8bd1007631244488c8515fe226c9d6802f0b0a160407481f3042a08349bd92d9176618e40dd930115122a3c5348f190f66129c0ed85ff0457146c2898065012e05543cd40e981d2223c01d8c4906ca2c341154365911e2244642889b275a146c289929106ca18b4603946d176618e49804365951e0d9478c8065172a031cae5462d911e2f441dc889b275a224464285132522146c64e8ef11e4618b45d98c5b018a0dd4734948d085630d45ca8d4d183d0d9664e8a89151e29a478c87b3172a2164148933906c903a601785850f5200ec4478891190a2bfc44d93ad11265fdc318851b0a261c4c032929105720b8c16b8375015e031403b80e3176603a40ea8271180e088406781bb0a2e26ac10046318f525fdc115c88f11364eb401d8c490c163274074822b180d182e31c82e999522eca115c88f17a20ee401785830b0a00ec6248891190a2bfc44d93ad1de22a245478a691e32339c3d98859094e558c1748c8f19522ecc1158c5b0c0602bc72780e300ee034c06781d5100908ae5e88c49176600fc1dc8ef1152226545438abb15fe498406b873501c6057408940e9911e2f446248891190a226c9d6946d176618e41e68ef1151e3c645ca9513016b018c8a5403b911e2244642889b275a00bc28c822b0f8e03a430585db0ea21c643c6877d0f2a32a464e8c8f006a207c5e88bb3008a325c2c185810c8e18c49808a8f00763c646738c07172a3afca89851f0169191e4478891190a226c9d685db0f2a2f4438c851919522ecc1e6878d0efa00d4bfb8c97103e323c64e870d0ea21b0c3e3855318b6180c8a584ef00c60b5c9488077257a09c4110869b14ba299474a8a6913ca29ec3d98b9510b2215c17483cf0bbe301c5138cdf070a062c243460b81d208ac3e3888f1122321428c889b275a00bc31d8c790bb61d4438c878d0efa1e5401a881f192e182c31b80c5038a0dd4303d2af0c0d182e5e88c8f193a2a3c5438f1919ce354c5ca956319ae175c603822100e9176e28c860309b64daa273c21317a103a6115888f1122321428c889b113a228430188ff275a031c3f889092a4e531c06387f1238a03145d984db28ea4dac86a914b191e207c38c87950ce24abc16e951317a203a46039383045a3a846b58a6509ce316a115c88f1122321428c889b275a08ac2ed913d018e136cbb780648bb74eb428c806304da146478594c726f617fa115c88f112232148708c8f11364eb42b48bd10ec61464017822b00c2018c2ed820d031a316c30580c500ee2ecc6df86310a3e4c048a58a8718f22aeca47460b911e224489e8c848bb7223c4488c8511364eb428c872511ce435a115c88f1122321428c889b275a08ac2ed87250bf7222c26d83748bb7223c4488c8511364eb428c8215201508ae447889b275a2244642856917a21464960933904561e3478590d709b64e44302456984261e5486b422b91364eb44478891190a43846478fa9193a4ce461a92c1183e10ac28c855315fe00bc8188c070ad253f42ea8c97103e16142c0859504561b0c2ed85fb13fa27ec4ff8e9514d23c648a19287024219943d784088bf74ce461a832107924b0421584c702ce4ecc86a45db86420f244f589ed134e376c78c89fb114e395c36584c68b2b119c09c90f928fd08ae017888f192e16042c18585103e226c9d68891190a323c7d48c9d15fe08ac53d8a791d2a269c534954f19ae450c943851f04420efc3328dbf012e102437b829104e108ae40f8c97193a0c8464781210b2a1ebc232949b04563a544cc45d58de622d499b4595993a325c40f85830b02395c24391608ad3327461a85fb2c3a2acc4b0947e8acf018c2b0c061229513be29b8dbe8747190420343779afa2094953800c828b248475e86331515050e0db83cb24523c8a017c891111e226c9d68c8518d600240a1802f028a13bc4844145911e226c9d6802f2dfe2ecc4488c85028a050c1bb90d5189218e402387c7001253f41d188d7155a2abc6ed8f190ac232743b893011e46216410989cb074e3eca2b0c88f11364eb44488c8509df415c3f843a3817a325c00483a2805f05140a18377111e224464280bd192e226c00494fd275a242c01783a3a9a21ec43f887eb018e3934289871d252252341ba8c1f085605ac202864f134e19dc7f3402f91360024a7e890b111e0ddc4488c850f8e4eb446b8aaf1e3200bc80887f0805f226c00494fd1216223c63c8891190a327401790d518910dde4478891190a)) (q (ReplayFast.packedGroup 6 0x3140508bb2813f263c04f898c814300fc06b81112436263c4c68225013f333c55d809e8117005447f888f1122321444d93ad068a022c4849527079e124c05084eb08a6158499c408b9136223c4488c850076005444f803917a2022c9d6937b109606060ab860481174eb41a288ff1892018c02f82150fda51b4a89909d17662434647803f0302141404597f104da0c24440958f0bfa4682184cc490b9e17a42b28a13157609e471d88fb0cee595a13cc4a30c4509b65d987f910d23a140dfcc4918b64bd418484b52209022e3f68345110e136c38788b70f7a563c7ea9023239500e647f803b111e2244642889b275a084c01c834507a251b495a8d210efe1e3c484952706a6384498e8f850116124c9e9930d2e7601dc1eb93568073226c9d6888f1122321401d803526f600e494881bf00aa146c8088064837f223c4488c8511364eb4a93942100f500e644788911ab2321201ad3ad042623fc03180350dea36fc289872500aa0b74484952711a601ec1f18889007232c4a238494806b017c03193ad042623fc94883990112549c023878f0fe20cd484e82770512350443e4015911e00ec6248891190a226c9d6802f002a084c01a851b0a260e649488c3501122ecc02386390796229c5448a8f150e269c6738d53199e2aec0df8c5b20ae452c136975d06ea5234ac78c070856307c53784631c8e088420380cb051219046b5877f0f1e5a3ca7e426d8572223c44d93ad073230d49488891190a084c57f802f09b601dc0ea8237180e09b413c82712cea0a441518c1f192e118c2c285810cca102a13cc221047209e464797f1057e207c397426da58659fc53782212e5106fe447889b275a0e6461a8bb3079600ec0238891190a084c0df80af018e01dc03281d5013e08deb6783d1046e5ca204fc609111e00ec6248bb30c722bfc0178c070a3a035c320918b0a42027c2a48686837f084cbae948d180e392460f403591364eb44478891190a00541098035016f09b43924035911e005401d8c490bfe226c9d6888f1122321402a8f07006a325c64e8c8f0426169c9bd82e127e60b5c6038603018a2ecc1dd8f23151e339c66b954f0442147c13884a680ab084c3c781570e4e181c05b4015911e2244642889b275a015400a818182ae180a074c7eb0ce203a20abc0c709b61fc4392821526f60194074c5ef0b51005602a888f17a200ec6248891190a226c9d685050a2603a400a80af018a031c03b80e317664c043f8820d01962a3c84e8a19191e44146b092f4802b0154074889b275a223c4488c850a264a4428d8505108e00ec0248bd10d86312457f889302ae2ecc980803f079a2a3c5488a19132a427c882858d0b5a178c5148181291a572c60f8c35282a0ae43f68421213a00540d88c8f29fa044c65992f48303223c4488c85113606049d64157911e2244642889b275a055c0c0c2152829055e4478bd111364eb4a36948d06ea572c60381bf183e10ac61a8ef108c62a1c5498ccf12c2391c91384c081d3226c9d6888f1122321428992910a362f44361803b1892229431c8bb325b21174062878507a60f949bd8c07186a085484e948d06ea323c60f842b2e4a5a6c2318abf13ba3a642da8315134e27f42038157098101564478bd1007631244488c8511364eb464e80550ff203a40c0851b0a264a442ca863917664b6422e80c528da0f949bd948d06ea301c61a82e3183e10ac16a83210f7e4b1c3d88c968b2b226c9d6888f112232140c085132522146c282803b18922f4464e805501d216e457f802f0b2a02bc062807701c62ecc98081d5019600fc1e68a8f1b3a286417b91050a3e13ec310832318b516564478891190a226c9d684f1291a572c1ba83a7183e30d42158ef10b2a0c845478a931b3a28644b091dd28fe301c232946d09162ecc4d9803f220a41bc3958e888303223c01d8c4917a2327402a80e91122321444d93ad0c1606047789301074e031427841819136223c4488c85007631245e88c9d00aa03a41b293ad0c1600bc0c0860289ef223c01d8c49007e0e9c2dc889b275a224442883210aca158c5b484f70a160f3c5038c07090e29044f84181952226545478a191b3a16e464e8bd11892321457f80af018a031c0718bb3238a032c01f83cd192e0bdc08a858129a21fec0c08d6b0942122c62d8a091366035c7de885120dd03a64478891190a226c9d681f3042a08349bd92d9176618e401f83cd1e462a3c6ce8a191bca21443184055911e32745e8803b18922244642889b275a03a402a81f3042a08349bd92d9176618e401f83cd1e462a3c6ce8a191bca214c318c5650ac6141428f8605094f36fc03b40558f8e00ec4478891190a226c1b2851b11364eb44478891190a00ec3e383650a264a442828bd11892015499c95132b964a54603900f015e2ecc07186391e46032c06b8a8f18b6286431081518a3e441202ac88f193a2f4461a832107922244642889b00761f1c1b2851318924eb425387210f4a01547788dcb018a51b4a468375180e307c21592c715aa1ebc4fc8c971aa6054476694fc80ab1f1c017888f11362a1c6a98055192e0544a7e92811e0a316c9d78c1e80ab2a444ca8a8f1b3a0f242c9888f007631244488c8515fe226c9d688930f9e1ebc02a80af018a01dc5d98dcb03aa00fc9828115040206c4316c9af08a9) (q (ReplayFast.packedGroup 6 0xf8c61a8ecf0cae181428d8513291a4a4460f837508c610ac0a14131911e00ec624801518f218cc01c8099180e03745d983bb114e2a444ca8a87199e2a3c6738a191b3a226c128803f045a337c75083fb0ba206ec1c28269031625b427b84b30f9104ae018888f005e005463c80dd17660264603803b189218cc01c83bb114e2a1c55d8def18b62a4c4b08a91149a26546678a8f19ce28644488c8511364eb431d86770b6e18f433f91390256323c0988bd1045a4d8c7aa83848263011c5d98c791892084c1f18c3502ce4fe410f878f03961cc439682210ff20a2418984c7098a10ac2308375111223f2095cc49275a1bc4476812b17a20f8c9fc86b114dd04ae62d8bb3180e09441fd810b070a0e0406584610c4a50d428f947082171ca463c82210452042a018c88f005e005463c80dd17660264603803b189218cc01c83bb114e2a1c55d8def18b62a445268995151e28646ce8891190a226c9d6863b112613c40f9821303762f44110822d0452379464780310b6e19fc89c810b800628448448b1110460ad2018c4f104262f445d98c7915fe18ec140907b006230d4085831b130e1152018c4f1042604ac302851b0a26022c38d9339006104ae3788c790cae1b345888e910ef219d49d8901281bb223c04c8c071122321444d93ad018a03741d383b909ce13c206ec015005e18ec447803b02561edc62d889b275a031401c8c4918f218cc4488c85114e2a2454389a91576496ca4780dd0196147c5b48dbf07ca4a448099413011602b43028131251d0376447803b1892005463c86330072229c5438abb1aa600bc31d812b0132301c4488c8511362524a7e826d01b904ae44d93ad018a223c4488c850c064b6428d85130db619d494883e926de05cc024820d2e5e049a06ec89b111e005463c802f007631243198039114e2a3c50c93ad018a18ec64e8b1101ba19dc3db86030a0a432a06ec88f002a31e401d8c4911364eb40a2809f8cae4b6204cc039111e00ec62480151122321444d93ad005e027c04c8c9d051e003e61a8c790c662ecc0b383cb114e2a4452691b30c7a003a04cc88f005e00ec00a8039013e30d41bc8c4918f218cc4488c8515fe226c9d6889301c62f441e488a7151e2a1c5488a931b3a286455d8995149a2584095826d0c120a3c5d98167007e15cc08a80af0132037488285650b6a072c2c6867714fe042c14082e71306261c22a8487148248c206ec50509f2142c3028a070cae2624a4e80dc851f03141e986da84db312463c86330c76316c3db9657291e092e411851f0ecd04ae447803b1892005463c8633007200bc04f8c3511364eb44488c8501c62f441e488a7152229344ca8a871576354c31d889329fa44e434882f9065235e446a8c1f08c216e4243898302160f4c1a290712fc23a44b2b410b98f22ecc0b3803f050212ba071c78f01430f44690409f91364eb41a2888f18f2224464283cf202602ec28d80a12eba13c40f980e3013e53f46548bb30c6e06ec54382211aa60e742308d7881c7226c9d6888f112232141a283cf202602ec050851b0c0a195c27881f32eba2f446248c790c7632740719139028a0f3417440e380ea08840dd82e8817736aca8940a1911e2244642889b275a136c06280af18f231242c5851b01422c4405d8e110196038c10996cf0e4a4abc2ff40bb911e32744488c8511364eb426d84b3068a0de431d94fd01763884afb8ab88177223c44d93ad018a2ecc0578c490c662bfc4488bd101c618dc01f8a8f150e3c6450c8d5321de3ef499a8d791412062c30884828143018c447889b275a03145d98891190a136c0578345079e404c3f8900513b207cc2728bd0807300544478891190a226c9d688ff298e39dc4928039068a0f3c03a90130fe2027c06284db26ee1a3c84d8779049608340509528813f0d141e790130fe201d4bae87f52826022c99c86051d22167ca62824a8073005444d8925298e223c01d8c4918f218cc4488c85275a00bc31d8039013e1bdc10683492b960184050c0632009027e60389251cee531c47f8c49275a027c62d87b70142022c30286751d22323c046828f10cd028662d8c07124a39dca638c49275a018402f961317a2180c28992912b964ff438e8bb305a621c4647409f813e180c03085132522572c809871d0e361c54baf888d066213340dc811f0019027e301808b8a36144c99c80652522613201cc88f180e005444d89251cee531c45088ff0076312463c86331122321457f93ad005e02bc06280c709b62ecc3f889d905a62f44647803f10e208b462d921b0176032c06980cf192e16142c1803900ee36fc289851f0e4a4d8c0f98ae2807307542a4848b0c3e0b9c53f4015911e00ec6248891190a226c9d6801511fe227c450803917a2022c60380a10a36144c1368309015e03140638077176601940ea803f013e316c085890d267204aa04fc88f1766301c06b809f0221042e085847f1f8504ae44d93ad111e2244642820d29fa242419b87f12aaa0b9484e8c970542323c0958c1e86131804136d3ad0a264a4428d8c0717a231242fe937b0b320854a4695cb183e243461a9527213a323c8e9969b0d423c22050c0391142227c47f803b111e2244642889b275a028462d86031952055c4849527286e4e0c6b540a1911e226c9d68c0717a200ec6248603015e) (ReplayFast.packedGroup 6 0x2edc6bd87db0a26146c45883a711fe00e484e803b0ff2209416981df0416078c17e806529ae12ac06186930aed0b4e05780b92d322e640db8635007e04544c68d5311aa19dc30f83c484eb1d4445888ab04ea09f45db8bdb00621d945f2427d8c062c3426d833284eb1d44b9b8ddd04da0dac301426d976e2f6c3ba8be881471d4444b85db014603d6a3a8be48147225c3a885db17c22edc3af8be9012a00be44b85db1af62fbc2b68bd9176e146486a936b0c062c349de888711161bd437b80a30fe2195405c90d70cee2e6456082df2b1a1d6a010c751001e32840108c8f005e22ac47f80f517a21d943af8c49193a14649f789350ada445c6528c792b0209b486a936b0c06195c44386f50dee028c32a80b90cee01140b38d670af909b6624800f194222ac49a80958bb6146486a936b161a1bdc3f88675012a435a07ac751116222ac647802f2f22612c8ed86a7180e30d40008c9d0eba312428c80f50c0617fc586936b21f645dc443888b03fe019410890d730da0b5c2138c1f08c60974008914f28be329430f806b2b65097622380090ce907fe28c85a70b3e09f486b4001915624d4000418381c6606a017d50b190a1d4c3ac939f1f922f42010c00f19420084a8587512572356c4588f4107da0f9c9cf8d19000100860078ca10ea20084017984b28aa013e3538015144600066bd8000802b003c6508bed28ea31243538c351b060e9ca2a8c071a6623fcc258bb30de2327400a8ca512861abc0278c5b0306035c3178efd170a3d2428f8c6b22e619dc6df81c301fb159c238404f8de2003c6508bed0d4e34ccc2588ff1b060e9ca3a8c9d002a250c10394550d5e32940238c0717660944382872928f642f48608c6b1c02269c02793af046a5fdc6f1914b04420b7412e404f986a2fb460f8915071e10b42028e290c823d2474e80fd03fe0d7a00acc35001e3284a2a8c07001200440278c6b02ce325c2c28581042e316c91b8f1d0a8a127c60f842d002a38a210bc60906d1010e62d80d7075a1bc465294eb1d0628dc57b89e5155a0e1446a82210085072e02386f11f2206ec8138e71181621b496941bb8de226f449488231b261d9c2e08274830708e47c5402f80422fb437887511a66360c47f802f14463d3c6bd8e9128ea31e461a8ca5009200c4289809902161d9c3a48221208e04ac0c18065048a301c1fa9321297e3a648f28c6a8307329461a8a2318f22fb43008217200a4ef40b68173227204c460383f51e92032ca9b4131817e0e54056412b80be1db416c8d04821734cc018851328ea3a446bd8a231b061bc44328827104a206c84e810b2096077c67f8217067e02fc1ca860100be02b4324867482172b0430084ab0216085c98d805f0c3e1ab433a410b83c609dca6b80651b464ef40b684251181026669980310a2651d46248e911af63d3c51188ff1b062f445f686f10072427401d882501320bf425580dd03c609dca6b80650d26030c1fa40ddad3202e405283a50aed02663fc80af194a31e40ef87452d3202e43108bb302ce53ac31a8dd91d8a235201dd09d0de21d9c3a481df042e5a6416c876d1d5a49b430f40399a661bc43f88865018646143a482450aed00c637885e4805f2f4464e877528ea3122010c75101d6327495c8bd10eea176c624400f9136223c448802f275a321401d8c49001e227445187770ee21d845e88c9d191e084c0718e91213a1fb43f08f07180e1fc40108c970a26031c61a85850b024a44715948d06ea307c2158463002a1304a0a8166802b301c61a8c1f08c62bfc4fe89fb1d32269c5378405080e0a4c0ed8664801f223c01d8c491122321444d93ad005e005401c80dd0062031c26d810b17a202640bf87f10042003c64e4099911e042c5e88031015e00bc00a8c7901ba2ecc04c8c070076312431980390776229c5438abb1bde316c5488995199e354c5478f19008e2244642889b275a18ec647813101a604aa098cc8f176631e41c18385021e11841108167011a3d3464e85d706260cbc53f8f87246504ae4478099180e03745d983bb0076312400a8c790c6600e44538a8f19ce2a1c6678143006222446428aff11364eb40678131025616e439641439f765db2098c88f0132301c06e8bb3019e00c401d8c49002a31e431980390776229c5438d53151e339c50c8891190a2bfc44d93ad005e01bc539812b0e621cb41be83971af2161427c8f13102d04ae28f812a821700c4057888f0076312400a8c790c6600e404c8c0701ba2ecc1dd88a7152226545438ccf151e339c50c8d9d1122321457f889b275a00bc01f8df5028a045406980cf036e042c647936319be147c4b6812b9b7e149c0ea80768217034c4478c79189218cc1dd88a7150e2aec6f78d53151e28644488c8511361ca4095810b06fa35e4a7e412b911e312401f82510c660eec4538a87199e2a3c50c8d9d037609a47d782c300060c9c50885dd211100c6017888f002a31e406e8bb30132301c01d8c490c6600e41dd88a7150e2aec6f78a91149a26546678d53151e28646ce8aff1122226c018812b050241ec0a18bd1007e04c464781450306072c0dd82691f5e0b0c3b54183999e5274520818301a618fc4bf41cb8452088401f8c8515fe042c24394fd140e23547de87f9056a2c420a2c5b50b5a158a0a1c88f1122321444d93ad0426)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19406383450e3a4dbc30040db802e00840b593c6810b008400b93c70ea202140dc85db01b506e606283e9042613c206dc00f002e311c01093c7010a03143a88bcf0eea1d9464d8c8d1d221bc4bf881b9041a505406d871f0a264a449fe82b31282223407a88e310850ace442975f208a17ca06dc0850ea2003c00b8c47179e1dd464d8021278e06e438e827c81b30e041c182250452036406d80128373311c5e78765191a1dd464d8e910ea24f1c37897f100ca3774289929126de4b62042c00f002e00849e38751010a2f3c0b58c470eea1d9464d8c8d1d221bc4bf88065018e06c46ee84f10a264e1c1fd41b1a78e3a4437897f100ca031c300820d04fa144c948871d1d221bc4bf88065018e141c339816d07f602b407a8d7d263648142f99431104a0cc443f416b8ea2176a042c021002e4f1c3a885db010904ce9b78674810b008400b93c70426003c5d88c050ea2011c0d886f11e0e372c247851b0a2630cc948813318b2021412a97f11a0a52341ba938f02d6307421584632f42392433b89dd0c9e269c1d18c68810b005c010800f053e02149e39291147d04ce9e38f070a264a443a886f1091e28fc099829f010904ce7838513252228fc28d86f102fe084c12a8db32fe234143f08d7d291a0acc0068133037106c60078017188e00849e382130ea23234bd4875d07c6326c12a81b12bca00d4a0a41b1801e4f1c1098c9b04aa1ce4051c00f278e5ea41f18c330426326c0518255291a30742198c0508c60e9c57d8895064a4064260831303620a24110838113ba36444d3905f080a1d3416687af00a50c9660e93c707c630cc1d38c0513fa27ec74c8d9102ca391c82f8c5901961f1ca4f89d884ab031c26d8d048147146c12a40178146612c00b92b907d637343e98d96802f008405186a70ea201bc00b42ef923e3ff42088bef0cb600245ef406fb096225c5cc8bd914462f840db891f108e2b2c12888b123b635ec1d38bd5092e1f6c7fe8bdd00de3a649ce80cb0c3e19dc68f8ab1156629344b084c509823ebc2208443119a06dc7f786cf0b1a16b431a84210bc101be48f89fd155a1314260847311ae371c177844100de274c19240178146612c010889717321a9c5ec8751001e0a7c5f48353002203dc45891db074e2f5424b836917ba0df4339937b3136187c30e80cb22ee0e0c89e86031d322f6c00b8513155a1d7405488d717ca28fc0e8823486fb2fa4c25875121aa2054300804717b61d745f286f1246e0df498f823d28a50df630f941f22ed0da60078fd11d322ab468f925d11ae19dc5ef82350cce529a1a9c29f3096225c5cc8bd90ea22f841a98bef00122f7c32d836917ba18ac1af4369912e1d441a98bef17d2612c45891db06d22f6c28c85ff195e07fc12e4369912e2f840048bdf0cb62e645ec87510eba46cc5f28a510de248dc4b08f1d081a15142b7435fb0962e640db8bdd078a28843678bd514924fd457b8bdb2776183c9418be486a7234ca3c427597c22f745f483c50bba3a0c57b8a49155a2af454b8bdf0ff2008c05e8e7284db0f9c37887f900461d2415f8f2700be404c5c088890f89096669598b1176e2f845ee8b9917aa13b46de83c501ae3a0c5f28a370de20bf44f28fa082632eac6318bff0cb6288207ac6f10e3e1c84289820d209648141c88cfe8147008444b87510146288c09885db176e2fa43af80f48263028c00880f714461d446c688b1074e22ac47f8021112e003c13a973704da146c28986f11ab60fb49488079101604c412c8bbd177211bc1a982350fe6378c17182d704420dd4138807686a71bc41a942598ea222c437880791016356c00880f7144636341d388ab11fe003c3ba93a51862300c16f800504b208d41a9d057057d09666018e371bc62acc12c8961203104c65d08bbf188a2fd4611832108de04c416fd48d018e01dc15f8065046a60a4b3a41319846001480c89fd122a3a647248c3881471d4445883a7115623fc0108897014609d428981312e6e09b46ad83ed07ce4a444a1800905be0d241a98bbf18762fd4611865b071200147f087830f96310a1a9c0090eea17745de8b9717862ee40db86350cb61b5452889610712461c0024349801223fc5d78c671862300ca2b8a2118ae0e245b6800511c6118c8c3861f1eb227f216fcc3d178a1dd463a41318042028c44b813101d60b7c61e8bc50eca31c216fc021112e028c13a851302624a443a888b107da356c0758d7b0fb622ac49b851b074e23fc16f86f309b61c54300948d06ea195c0028f3f08560cd474c833329b6032c73d8f3119e21f7a19ac9eb13fa2a7c20295df0f5e234216fc751115623fc49b8d7b1ab622c41f6929101d61f6c1d38339018e18049b7866f02da083405680cb06662ab416f93c91aee318a16fc75111620e9c6ad83ed06662ab445588ff05be278c4ca832f066a381468f8bbc866b1d941168c3b05a6308a16fc7511ab622c41d388ab11fe0b7c1848f271e5e60aa199c9911d320ba4184832f97362fd45f9908517710c261c2939d30750ba69e4838317fd0b7e00294db2dce16cc3b28bfe82631d446bd87db115624dc13a85130a3622c45db8be117b62f643b28be50de2077c08587670e92411c095806504420e9c300866f02da2f7c1698bd5048a04c2169c9491d36370a0efc6f1115624dc5ec8bdb17c2) (ReplayFast.packedGroup 6 0x90c0528c491766301c31a91051abe3312052c8972dbe5b6c5ed8aaf0c6a5f62039d50b0772001472786f1044207a43a280a902562b2430f80370cee0e3c5568e9900e6608a042d50b0de2013c972888d00121b0c19d8185014a021490f40a5a8ea1bc424e8513014a0cfc7634085aa1651d4361984b1f2208fc0dd81cb01ee225c0424185aa161bc419d8f25030a51d417e904b035a223475d978b10ca3e3a0c2d50b0de21d2cc41804f0d860cec0cc8015112e2f7c0048185069a4ef4ac1985283331bc41dd404faa161bc40d9804f0776013c0d9950b0de20376a3a849d0a26029419f8ec729ae0922052c08100fa633a027c33b009e2bdc0d980dd0c761b0ca8586f1147e393c19f819903d23b1c052989d238e631c02f97f70b7a1c820ccd50b1c9e1bc419d833f246e28fc455804f15ee06cc06e863b0d863c940cc807d10721af44a1861f048633f20ccd50b06761bc479287f9115623fc1dc936b009e2bdc0d980dd26ca005c1c880f71b1219f446a8cdd155e1f1c78c8e5126cd037631d86c32a161bc4a3a804904be22ac4588a3f1c9e48dc1dc8929126e3c7419f83f50952303c30f86bd00fa066476381272a6e03740f18d0484bf542ca3a863b0d861bc417e849d03f2312462d87b70c4e183c28f8d8f061a1ad4763888c83f351d402486c3112e196c7a78bdb17b20f145ee8627123e183c309851f0196363c3fc882301ee23545588a4d0d9e06a40db8b9903be049a0d9c6c32a160cecc2581b3000a097ca3a8f9104de06ec0e58571112e196c0fc8b9884df542c4a9826380de000212fd50b30961b0c378801506964d9444b865b173207e44a9936b0d4e2f545ed95ff08a22f620fccbdd0c560d7c3538bd88367542c19d984b009e2bdc37883b9035a005444b8bdd173237bc71e8bd4835b542cc2586c30de251d47c881bb039603dc44b8e3d0109013ea8586f106760b1402781ad0e6e1c8c1378fde835b542c37887370939013ea85833b058a2ab452489fd0de20014027849d09aa06b444b81b326ca3d3c5ec832901ee24a46ca85cd0d6a332413141b3a8ea225c5ed865b0de21274289863b0d86246c8fd8bdd115628fc91b833f1d8e07a45ea807d01523abc30f8bd9125a1af20d6d50b0de20cec16289fd009e127428284d5000a2ab453d86c317da0ec49b281ad17664c441218c07202a30d42319054835b1b0ca3a8c4916222bfc11086f1002e0f0c01f8635213e28744cb810704ce09a40f9835d03f20c5c3908dd90f8e06b40d98735192e1fa45c087c50ff220b4a6c825e876300147a78c35065235ec07b404faa16612c11f804f0747612c44b86a7231d0b1619d83a3058a13540028aad2a161bc479283b10ff22a7c53d8a6b0d86005c1e4801506964d9444b865b15962f9c9a8905f11a2160494387b32b8a10e414a86a487931b0c7c889650ae2451c07b42c5aa160cec3788f250ff22ab431d86c307fe0ee41e482c51f2225942b880f71c7a17b2162d50b30962ab43788f2507621fe454f8a7b14921b0c00b801506964d9444b865b15962e641e28be726a22f74468862b05021604ae282c506be11121d1c33b155a542c3788f25076209441e483a287631fe43618f99105a0ec21e4c6f107720eeea3a82fc87731bc472796288747542c19d86f11e4a1fe455683a326ca208c07b88ab0cfa39921d1d50b06761bc479287f9155a18ec361884707460ec607b83a58cfa0e3a1d1c84704a2542c19d86f11e4a1fe400b883907220bf428c90af319224b447f884704a22a7c53d8b951cfa20840e94391915622c451f8e4f009a24b405f83f4871f03dca6c88d4871320ec5d4437d8bba47347284367921e3dda1b0d52f18ea30f469c8ba718522f1401f8cea86b74df41c08ac3173e2e945cb8221045247741908749085e1fe43288422810b02145ec433b86764eb21a9cf1914650ceea8286f1111a4a44289872306c20d9c36d43318e3e144c30a42ed818a50543398599213503661d8800f188e316463b819d268639b42d68aad1d322bdc89b80d8853f34dc82f408597aa0d6c5ee402198de30ac41d8927036e03dc35580092065005e3a88021002e5414a858d5d0109036e47f82cd1286002458c4085912a02145fe95052a161d445e380db07ce0fb45d482ed1902374c14f875f18fa22ac36e93eb064a00240088b1905990c969f5829f112a32046158bfd2a0a321c4a18fd11d3227f45568eaf2df2001433b856b22f10bb644a950b2a0a036c1f68ba907ce30ac1d38bc7010a2ff43a881d718fa32ec116939527de31bc6438571107611bc6e18de318a23a64a3e89fd0bea440a0ebc89507da2ea41f38c2b256e2f1c5fe91251a3231bc48f82cd18a222ac5548929190e0bb4661853f1a26075c33b81a320365994ac686bd0c020a2c00242ed912a0f9c1f68ba9224a34646158c6f123e0b3462888ab1252321c1d3846f218236440db8c3f0c6a0bb41928c6115d63bb2192d125185642644e189a120be3052176c6fd00ee0b42166cc6f185620ec51080f70012318206dc75111610216a82950b0ea2356a00bc0210ea2005c9e380850142008400b93c7010a1d440078bcf01b6311c3ba87651936323474886f12fe20194063834504fa144c0b5909d041a0bb41bb98cf104a02043b394171d5a21ec19d84e10fe905ae74886f12fe2)) (q (ReplayFast.packedGroup 6 0x99c4dc89b71b22344446887ab1d4105e6007804f191a22341c99291183a4a746df4163801e0214634804f191a1bcc15f87bb0e4a084c5e787a5045a20741698ca28253003c61980a319522ec460286571942058c64a86f306f64dec0328c77018e04a41098723291a1e3c60e8c9b08661142094c0a3001e058c64a837b1952154c9bd8b4518ee1bcc6028bb118660ecc32b808518d2013c6468bcf045a04a41698c9b29fa0e4c3f085d482c7003c61980a319522ec42a98c05009e058c5e783fb02f2055e9bd860309b6055c3d2985282f300fc007804f191a08b43d483b30cae32840428c6915f6005c63b867500be031c0b6817909e2504c73081f3183a4c6421980cf0dd1058e3d480a3010a084c0b1867500be4dbc44587230e4a1e3cbbe41638426003c60280a319522ec461983b3008e195c650805526f600d464d86030f96136c39292af05ba058c5768285183a0884231905f22660e020b1c4db06c62232051c657001e3284042804f191a005c28285190a36144c2fe8507188e4a441d3816326de52349c3837500ca19d460e8c3305b6185437986f70e1e32541248c0503d23164a4f80cb2e5e391c5d8804707f62784144803519ce088466b80a28493003c3798c950dee311c1e9975d17622f3c12485f718b109260078ca1010a31a40278c8d002e14a431784bd220a273464d8a1329fa24bc6888e75116d08fe4068e9683d314a423191d12d362ec40dc8bce82c7144c948871511190216007804f191a00240138ca319424eb4a8280850cce19bc9de866d18ee085411f81e90caa092412987f1255e0b840b186bf09bd094e10a8017001e435c393909b04ee311c28995c919f2527c62c4249817a1d0a11fc0091946200c4068c9b0e9e32520f4c6772a0a4eb404293bd001e0024651866729ea19b4337804f004e323400b88d5155a3a54396851f1b7e0a2c0a68c950bb6541400b8677001e002465194f511aa2ab474a872d0a3e36fc5578f19275a085463b8ca1188e33e47b48c591936604412a87f1065a4e1c4a0975e810b4eb4042964e829b1bcc05e8840810b0534326404f810a013c9d641e386421f3413d404f810a013c3bd950a83af118c60e40d18c26183c06885308397085438d86e481b311bc06c41bb87d227d20c7c98f131a269c55d84090c82184a054c00f076e035c088921b131a08a455d8e8324c219044b78012810b003c042804f2a0a1df4623877f179e02a45d8803f1b961de437880171e8e2db46028c59076e035c0d980af018e044490d8993131a088411482251432333c55d814519c23a0c2908f75031e19dc0ce851f0026452c6df809712de018c10a96750c8211c463441b38db6180430183fb0b46144c38d938681530214a8286f100e61172042c04f0ef61e1c3c48781010a52e41c680a9086a22349488545250a144404140a9915e23fc1c693eb086a06cc00891ed01ee02a4357952f1766301c61a8c49111a0e4c77e80d70c5e4a4428f8b851dfe4a1463586770a2211c20d9c435273e22bc47f838d0366036c1c9876f186906ce21a838d161206cc1a3864b0892255c1b88699055a0c1494941b381ee4fac00281b3112a2ecc62494eb0c5e1baa0d9cba9178e2ff461f94cf163906b631780d7035a30a46138e5106a6496a0d6ce4913c23c647288e7d178900865fe802118a102161f683d507ce013c3c087890f0e1dec00b939f030a021444a8ba917fa30ac61f810927d618bc010801101ee3bfc33b91790ad619a4238402198de17740104109912a30fc6158bc71752071c0844085809e1e041f381850ef64e7c1f687890f0e005c6428bb3186a2f446248085038e04aa042c04f07ce1e040428185a9aa004480a408587da2ecc027878718921dec9f5862f07aa301c06b878917a20f9c61a8c850f024e7c00b812b002203dc35798931dfe2e1437c8f2700d645ccb27404f802e0cec0278085115622c46ad92b911fe0e9c1f392b707da03749cf810b1766061436e861b00d2223400486f9312506165e88c35180e32149cf8c49025600440e386af31264fac77e86f91aae147c902412b98f22c442468a81137e334c383930482174e7c47f889517522f1c61580db0dba071c61f810998de12342ee8a811402334c46580aa81b722545fe8ba927d602a400880da80d34fac6428bb3180e30d45e88069002203dc0358df280d32ecc60380d7186a31ac57f801718f201a43db81670c5637bc32e86ab145e28dc2e785ad14aa265c4f2857d0ae60e1430c850504a61ccc38540dd87da0f9c95c8d5b03ae0002054c89517520c945e340a5912a4d3a042c33b009e1bc44588073911a4a441b18cac809f0ceca8586f1009e112c0398d19014a225c00a827301090296a859475067601cca8586f1014a476c19f82fd0a261272052c33b009e112c6c68bd900e62f7468c801129aa03dca8586f117aa125c1b48b993096021606e82fc80e70cec027844b002203dc6c6950b0de222ac458936b1c9e0ee447f83a7067e001468c8109053a3cfc1fa92e5040e298400a87c70866225c5ea90c11b22269c0e9863f1f01013ea8586f10676005c361804f25ca002444680850b960b2445588b11c9e48dc1dc964f1e3a0e9c19f9075277a147cc2985050bfa01cc79287f9014a16bc08540a5800a23fc361950b0de24d9490f894309aa) (ReplayFast.packedGroup 6 0x2400880bd0f8658043df888b0dfe01dc3fc86010c062be42d181f3026502f61bc8b25045a18a407b80090022542c12887c7017a32147c187f90f8a222c37f870100ee3c541ba80c1a55e180205ec7c72a1612cc128889516322ea43c182cd000a4fac119821880e302e401a80bd00e20b5c3fb84e90b4a17fa05ec2510d320a449cf83212a1612cc0c2888b0dfe1c0403b837515ba10ac9639241000901c605c950b006a12cc0c2825106f200a402780170f760e4c3fc800500e2331a05cc035096606140148379164a013c00b86f304361eec1a087c30ff201c45d98c8f193a31241168ea1007e06d2038c291096609441bc889706060e4c0028285064210cc9634029806a013c00b80fb0052612c02d84d500e20f841f880b9017a333480a941d0182225c5ec8ae92b320c84c1a81230de6086c1aa84170a26336a091cbe517ce44fcc0495c4818300d400b804f005202f4666941d0012016cc25807107c20fc405c844b09aa30d46478c07018200dc091832118922be428c879121aa07cc39381572ef9048ea0e80370245030601a807107c2301c0278c8f07e230d405e80170052016cc2580b908961354379821b0f760d043fc881d1892048ca0e40bd809e00d400b80293096016c03883e107e202e422584d501f603dc2b880810f1602f444b8c35191e301c7648c970de6416410d88752d8102f607b83a717b22f945748497045a05e46f192e50ff2352c05e8f10817300445118080810b225c9a84081853203da038c035002e013c01480c10376195c458878b283a22bc47f8fdb00b6612c0bb80110dc601c407b94ab053228e404280b9111a38f46df80050a9e02042e48ff9083a00dc44b9351054906ee0608017009e00d401488b10f16016cc258d590c0202e437b81bb002203dc19f8298853f3b8c64741bb802e013c01a80291ab2180405c80c111621e2cc25805b0375071601b81ed2d1629ea0ddc6f7067e60d4b0240c3912e196c9a88d8b17b1030601a8017009e00a40dd8601002e013c01a80290376030ca118017009e00d401481bb1ab202e437b932f01ee016c4578939089622c43c5941d11fe3f6cc2585ff067e60d45b287172b3a4b94b03850126a200dc5f38be501822f6a0ddc8af127205de0dd81770bfa071403185a71e36016c05c86f519b5071633a80650192617c0a641bb916252ac301817316ca46c202dc3ed08b900a6a8583ed018a22c40e286010c06168c0149339058634f2014d50b018a0714bd986010c06168c976888d068e00141a2865707da22c43cc8ae711fe44441ac82c500224dec00c80f7009606ec2878ff52de24634014805b053d0b160ab8675271e0b0e0b99734838b542c1f68ae7038a4e7c49a8f5f2f6220d20e2d50b07da22c406288470f420714b5583728313062468d41db8c561ae2028c017155a2aac74a89a70e5e1cb420284070b6a13ec17881db027604e425089c90abe01442c442ad927612b2145cc3b0cf230f2142cc8b18062f34155976884ef318c6328bc308022e920c4cfd7101206840c44273ad6e313a138c6bd1c6509a613485131add09be854873484d335bc51c887284bf133c6014035806a4eb2129c139026e1574232873484930bac35240c181824ee201ac0352a0907a62ee927283bb1acc9a54179845a0b4a01ac0350c0200d426d8d590c29050e26d80c70426003c96c8bb1180a43546238c8d002e14a406b862f1eea46f45198a370442339c4f281430a360194289807707324a4413882a105aa05941b7414389b6031c00781810e4a47140a18c9a81bf4354302818109b61e9438f40b78e4a1c8c3f893f30f49028e1a2936f016d021637a80df29e500d601a808509b63d12042c0a30c0500d6051800f010a013c6468c05006a311c02a8bcf045a034c10a820d26f60634301800f18b2005c062807717622bf46df80d70a3e46f2069c00f191a01545e7822d18d2005c30180c5018e136c5d88725076e1f1c8e287f1192a354464d85850b061fec52e8a6514d227943d9838519be0bcc06980d7019e004c62c81d509de01da02ac7950ad2084c39192af0bf500d60078c05014602140278c8d006a14a40948bcf0372084c5d88f751466339c02a8b0d016f19d42d380b682af018c8a04055801e01549bd8c9b0bf2050e6ef8c94825321c46548bb0806b154c0078c05014602140278c8d15f6005c62c8ca9176204a401a8bcf076e08b401f81570de605e40f9931904ce034c06789b71a22333c9b18ea102861fe429387c5052226020bcc6f30e4a42943914157809e028c2a98157001e32a45d88bcf007e02146348c8d15f6005c64a858302c607cc0bc888b0e4a169c586867482f307cc11683b709664dbc33a85a70b3e1c941b284db2916211c1ba84d909ba22043fc8ea114ca041c4f28269070a3ebc16180d3064d058e01f822d076e005c98c826701a6033c4dc89b71a22333c9b18ea102861ec40ee8526806b003c6028c8d002e084c71083e3011a307427880c709b61c948e285a7257a32543f983990cea36fc8ca80350a3e4b8c6514129801e028c6548bb10aa6301432b8ca1009e323461983b30252018433885a718ee24940b18c9502f2084c393878f19363da453e91b282f3003c6028bb118660ecc650804f191a005c5e783fb045a00fc0bc888b09b6522c1b881f30856))) (q (q (ReplayFast.packedGroup 6 0x2ecc61a8c8f076e08b407f8c5b01ae21c41c28c4913c2339c75087b900222c2405e950a81ff0de40b880f70f72048c6f1950b0912590200ec01b001609441bc8029006a013c44a8897003a30ac5ec86f304360d0407f9576803b225c44a801f003609441bc8029006a013c00e817101ee041411681232a162ea450783b71bc611e4244800482471bcc10d87bb111a089c49d8cfd0b921882082d3ed17ca1bcc10d80ff8d76299c793805f26e5007644b801f003609440148035009e03fc6458bab27da2f9462986f3003a47b46208c71072605346318def0cb63b2c8fd40ff912e007c00d802904a201141bc8035009e005c07f8939125a03dc08286f3043602f43dd8dbd0ff237a41c983310eaa053c8124105912a543c9f58a0f2df65ff207fc0fb215e541a07dce031b79007e00d8029006a013c47f818501f6225400f891b120603dc008817118e22e9c6378c4f215e21c461e40fb806a061447f801b04a200a40278e03191e061447f83792a161bcc10d90af0f761f0ca998ac102e21c94446893b19fa39ea00dc029006a013c00b8037003623fc0c280fb1766323c1db822d1d4229944f283850196035c62d88ab1c06542c8578e7b062103ee0c288ff112e007c48d890301ee00447018be0803f061447f8e0326c9006e01a800b04a20de4027801700364e7c9b28c9d186247b41f38c75105e03249f880f68037005c01a803700363a8474a8a7b19ce2abc53289e514ba364452a822d001600a407d950b2aa2007c42c8313063a03fc44a8ba918560edc8f683e719be0e1463784610196062c06b86170cc64fac0aa88d10c3e22c4803842b2ded03fe5d98c35076e47b41c280cb01ae316c30f8b090cee0e3a07dc017006a00dc00d8ea114ca2794116800b00520944022804f01f62ecc61a83b7070a032c06b8c5b0c3e19dca918011161202f473d8e0c81f7005c01a803700363a8474a8a7b001600a41288045009e225c0388b9f175a2e648f680bd1fe501c600b80371d423a5453d912d14ca2794116800f076e337c1c28ac7031603ec61787cb2b8a215c18b858d0b5a121c4d58a2700e2106207dc22d002e00dc7508a6513ca0edc1c280d70196225c5318a4d04a203ec46487cb26a231548f6861f017a31cc33b908d188503ee00b80371d4229944f283b719be08b41c2818b001e2b1c74a8a7b225a225c128885710b216342d68317090e26ac513841900e22f9c8f680bd2e1101c62d6858d045a005c7508a6513ca0edc1c280d7001e2b1c06588970e0a041c5318a4d14ba29a412887b300ce058c133810501fe177c3618071017a19dc30f8c3880e3198c367406783b2080200dc035006e002c0148251008a013c00b8c8f185a32246458bab27da225444b87cb17ca47b405e8c711882177401f86351ca229ec50b8af70ac615940a284fb0a16281c5068459211237bc907400b805209440228035009e005c25980710016061401b80670036323c6448c8b17561f2c73e8a771502354c52680fb1a8a03da07dcc8b0012004463180bd18e23744620401b802e013c038800b006a12cc0c2803700ce00a41bc8b2504a201141168ea114c629944cd89e51ec2337c1c28dc3000a11b423580cb01ee004405e801b26ca343c1a3949f1119006e7508e9514f62994083822d06f22c941908e891cfa2be442f8593059616b400d80fb1622312207dce9514f629944b095c5234a2eb205ec7910bb61682033d39f27da5544bf48ea0801701c40148379164a00d4027801700ce02f49f793ed045a0de459284b304a203ec53289e51ec20e14002800b27d654f406b985681f724a49f6822d06f2094405c8ea10e621fe428f8cfb11ee069407d92092a7903ee041800b0c42018c14180f1270633f493b40bda7da08b407b947d0556370a033c04f006a00a41bc8251096602e40388b2514461e2c2ed8067115622c40008d7b04fa01cc47f80f70a361c5473d888b09b61bec237948d0196180421580050706195c74c833480cf00d4027802906f2094425980b90f16176c5118071164a005ca9e80670dea1bdc05e80f70ae211bc0608dc31bc63a648648aad1b9e48fc62940c186f208b49d08bab1ffa314a05ec4b304a202f4b6b80c11052051c99440c1925233ec6e485c3287502f6494800906f22c942598251000a106c2319329251201f44f08dc919ce1fe475082731b764a2c0984067806a013c014837904a212cc05c878b0bb6288c1c98067125230846df861480cf00d407b846f096615c4128804f06f200a4a9e8071164a0014944843313ba278474c89a719ce2ab42028a710f62019a05cd50b07ea3d6a038c251006a013c03880b90de6086c3c590590f860cc456040b980e200a41bc8b250966094401a804f002e542c9f6822d017227744f089a719ce3a8439887f90a3e02f43f287e31f8a031c07d80c1002224a469393ef11ee106c04192da8183542c07d800509660de407b846f0182222c94887c5250a0a442868405010610cca9e40c1aa16030493b837503ca1a643e240fb868e34049609276817b1eec3df888b0dfe1c04148869900ee0dd456e842b017a03dc23784050a72001205ec42b0f7e24a435b88f7081e001205cc22d1ec2337c6e1800508c25b3407b407180520de459284b3006a013c00b81850172542c9cf832100e24fb4116862901ee) (ReplayFast.packedGroup 6 0x11401290af1fb614643c888ff07b615f42bc801b0b9e14dc2ff81771472195c37092f718f2059c05e80950cee07ecac09408804b00d40058021180e4fd4014804f2a160f541a28da9004a22349658add076a029c27f92f728be00ba012c03500160084603950b1ab61e5c6d4834507aa4fd4014804f004a3f5c68d8461034203cc4318b2d1eda07040ee820e804b002c0108c072a160d140f5888c804300d40058029009e2254010950b17fa373401280a682e30abc76e872e814f0d141ea888d2d7a53cc053810f80ee3fdc9ab40a781e607ac85f4025aa16356c3cb8da9068a0f546e6889510c62234b5e82af0fde5544a7980c7014e143428a9509004a1c0c0328c61165a54a40f5844f1fae2e7447580f6814f03bca858d5b0f2e55443f78895055e3734b5e8da907aa17fc01780111b722c0436c8ad301ee318497b800d173a126487e402f8bfe03bc0638345111a37340228da907aa256c017867502ae167c0c68575165a07ac981853b271e27cc354402f9ab61e5c6d48009295219b44a184532a52544c97b95a905b254c4b7b4021912e42bc7ed810f0a321e445ea91db27ee15f42ff8b0d0dc2167c05e844b005e19d200dc5190af215f42e0855126d5002e0148035009e0de4005801b0042542c26a8793014e42bc7ed828d0a324dac35390d511fe00dc586860311161e8c32b81ff00ca43ec8bb825d042200448a7989b21ae03dc972861f0f8e61b416b846f27c64a043458427155656cc6c881d2814f006c01093652a1600a401a804f002e05c444b8be517322f6c0c58bdd0a523dd45198ce7014e546a0c5c02102e2225c5ed8029173200d4a85800b09aa1e4c00d936506f2013c00b8e0d115622c435385131cf6060c47f83a702ee032c9c1803726a2180432b818b0a3e187433b989b089618d41be418b912e2f9c01b8be51c624e64008946482e300d4010950b001613543c9801b26ca0de4014804f002e2ecc6478bed075a05c470686a70a2639ec0658177192e062c30e851f0a5e4e642e4846111fa1aba0c5c03502e20de402780210052383473d81832706180432b80f12a16002c26a87930a2605dc64b801b006e032c3538c35115623fc6248bed191e2ecc57f9365002e19dcc4d8f4918f24fe40fd863506fa292463581570b261f3c74a85851f3e08aa0c1ce791cf505de379821b1dd25d8a0b8cc49009e323c0148bb30042542c00d8035002e316c97a8f751466339cb0a80a793ae1bcc10d8f328043002c1bc8029006a013c010810f008e029c99e410f8f22176a053c021006a006c053818500160de4014804f008e606c5cb8bc92a5e2ef45df8bcd021e2f046f691d1149211bc07b800900222f0c1c58bc4821f002c00d804f00420de401a8029008e606c5e68bbf014e2ef4a978bc9172e061400b810f178a004407b812308de2f2cb6c980f155a147c74c862101964e72087c5dd036e18d407d91b303d21b4c32b8e4b178503ee5258a511e3225847b4918708062f2a010c0350036029c0c2800b06f200a4027939f27da16ec1f58dcd021e22546158ba9187e0ecc01088b1038e01646378009036e18d463081e91492292c52889911e32258407d8f69230e053463f80050c06355c1a3867a804330ac1d9837900424fac00891d108de03da087c035001616ec6e683eb009e4fb4053801b06f200a45d98c3518920ecc087801100321abc8e893ea821f30d40148bb30766312400585bb009e4fb400d939f006a06141bc801718f2059c31a8059001231ac10b81e91162316c52489911d2a03ec0ab84e9029a180c057810f0196188430f851f0b8e4bec53f96932a9d05362d1916b010503ee30085ff015e537c73d40a78036002c1bc8029006a013c00b84b323da0f9c07d939f27da16ec6e680a7176631e4624814d01ee53643f38171300e1ab433b88110cae18042ff93831cf505c6027801b0f72536401a80f7273e31e42ee8c8500522ecc57f93ed0016005c635824f0bae20445568aaf0b22197474a8f1903c248cc16386a4829b3d7401a40a7a7da4e7c8f688952afa2ea46378c3f0c6a05349f585292356029c07b8af7001229248198b192119053644a8c3f23da31bc5d4957d161203dc5078147300e19dc46a8811155e23248ad4147912a31bc5758b19102104c661f8c7f06a212ec63040fb806a0f9c8f683590036002c1bc8029009e005c7ed804730362f445df8bcd178a246c2ee80fb11622c2447380f702460e4c5e594fb000903ee5e68bbf17920de45e091ab01ee24b407d401b801600d400d8f9109aa488c2dd406f912e2f645cc8bdd078a0bba015c02b0f16288c2ed804703062e5c5e88bc9177a2f045e28bbf123e3ff40db862b01ee32ac0048bc280570de4a8593eb0b7619acad680f7204e22541c4401b801600d400d950b1f9216ea00dc03500160de4014804f14461e2c6668001116203dc2b8801b00de135200dc3a706f240bc0398b9717922ef45e2888b0de61bec23781b7179610ac501400b805200d4027800b0036007c44a8897020a30ac5ec878b116209f403987151116136c37d802b0c0104162b6801d01fe488c9f68ba90d824faa07fc7d917c9007649b856d0039007e5d98c35191e15b449b8c4910e2316c00ecf5f060222aca85851b0a2658ea00dc00b005209440228035009e005c00d801f003a)) (q (ReplayFast.packedGroup 6 0x43f2053c00d0932029c1ea90fd00ed029e006849921f600d48c28175054e109201ac889047645dc2ec854a8067002c00c8035144636e40c2801101ee04748ed8889110e005c32b937b0ce61b6433386710c3e066c01988c1012613549b28ccb22ee180c28980ed041659d41508221048a0e541cd84250856045c0538c491766323c01f8cd714ca041c7448c34814f002c00b889726a223447968be481270f5410a92c106dd00ce8ed88870fd2024c1ea803281271fa445e917708ae180c28980ed0416024a01aca8d1b72288c08e8011110e34cc6d488ab115e0814706919926f6144c38d8e7b10e60e54b3a94d30546230200cc00b2a160f546ad8da9004a03bc01a939f0032029c62480bd27da1e8407388e311ca46d4a13959681cf36a447f800b1112221c07b894300f60f5c23084cb1d1a5c049f2851f1b8201da05ed50b004a039c5d98c790c6a32149cf8da911fe005c10e85bb025630d425c80f7017a554401b8c971ca229ec53b8a171aa60caca3840bd802e002ca85802501ce2ecc6428da911fe4e7c10e85bb025630d425c8c790c6a2c4430487a9117a22ec0028c6b227202f45568ab1142e293484f908d0a0a518205ec0f70b761ca431a939f2a160f5400b838f22aa47f446c85b90942000c23089c914223f5c844824514320ed452584f520f61622053d50b006a00649cf800b004a039c6d488ff1ab6005c44a8ba9187e31bc31a85dd00e608742dd8109007e12e407b80a7117a22ec0028c6115d62af45248a471496291450b89a91e32354c0a2909f220e43bc3ee91fd0b1e60fa053c5dd182631fc01b8e5114f629dc50b8d530656158a039c895187e4e7c63785dd11fe542c005801727da013c45a88e52aa23f5c1108170809f22546378c3f0016005c07b8147117604c201ac00b2a1600940658da911fe356c00b87811be23d7c7e4892927da16ec02480f7010e006c44a8ba9187e31bc615803f0c6a0f1c2b98993131a26446738d5313fa58847728c7f005322f400240258c3e346c6d08621034a4a3200dcbb3189231e461a8167007e18d41e38ae50016005c4c9898d19ce354cb108c97117a22ec002832918d5002e00b804f006a00a4005801b004a542c9f697af07aa0d140398bb3189206ec63c8635017a029c4578f5f1f92223447f8929186a16ec43196bd29e603dc01f83c7192e02bc06581770221029e6248bb318f218d4a8583d527da4fac05380f729d6219c1108fd71a3620240428461076a33c447f8e6a814f542c59080a6817b006c0398c4900522ecc0dd8c790c6a0094a85800b2f5e0d1401a83d5009e4fb400b939f0386002463581b527d602f49dd822115ee01d45248185071506d60398017009e00d400d80252a16002cbd783d5068a00a45d981bb03860024635939f189231e431a88af111a2c2447f82d1186a07a45248a4b1d2a3c640e281b5004507169cf950b068a0fdc728851f2aa22d441ec41c398922c449cf8c79190a2bfc9f6950b01ee1ee4a6c88b1115e22343d0894304a212cc03d858b0386093c63585d710222ab4557865d1d2a3c6471282c7049248ca0e1cd9f0a8d06ee0128073190a006c624800b2f5e013c9f6950b006a005c00891ed1be203dc3dc8d5b030a00649f48e970f423fd48b9916322d21e74b2e4073804a542c00597af068a00d41ea804f27da006c0148017112a2ea461f8073037631bc008801923da03dc50793eb030a3a5c95981f718c106ee9cf93ed2a1606ec361889500122c6461f888d16120b4461591b314963c647b481b518fd06ee9cf891b112a542c07b888d11620b4409881b59aae19ea039c8951752542c1a283d527da01cc07b8df118de18d4482809527d63d7c7e48863111a5af461585bb18fe53cc05781b7007e032c0868177932626346738176812b24143418cf1245e219a039d50b07aa24a445740258052006c023800b006a013c0128b9b180e2ffc44b8bd530360254511922317f654bc5f981b7199a288c44b8bd5244609845f9878b01ee22c413e80730a361c5444586f309b61bec600948d08563cfc5014123912e2f546788cf91956118479f880d17f2167460040958016009402780290036011c01a8c07112e2f54c0d8bb917ea2ffc5cd8c03012a03dc481812317ee18bc8d58f0323362fec33b927d17f1048e005804f004a2ffc601803500522e6c603801b17ea225c5ea804730362ee404a80f71006240c00b8123180212c40c694cb1cfa47b45f9418d94f629dc74a81779aa6588204ac00900222fe45fd865b139e2c245f9402594720092042c34f050d00be01b889709aa2f6c5ee8be526ca14a40c68db91c61009600d8029006a013c00b8025012a0f541ed83df09aa05dc01786f5010a00445119365030a06341d5930922d25e0433381c2831b225c5ed8be717ba2f9425e8bd8810b112c0798009199a00dc9b28185038a02140c5cbb3191e312462d87b7256503ce22580f701e6225c5d98c8f1892316cac094eb256500be017833e82ef1bcc10d833f0f7636fc2e4854e812b00d48ed809481e72f6c1e28944817f225c32d835f17b102f66478c4918b61edc4334095809e00d401488b1005e02fc19f96eb2596239c8ae886a805f1bd42898f451b6d009613491db00421bd42898f451c19008605f80ed2595006e0058029006a013c0108c0727ea) (q (ReplayFast.packedGroup 6 0x543c027807b102219b489c403b8076171c9c240418c020534301403b8a9614bc92885ff0c3e238c32286bc807300c4023801b0032002c443950b0f261a9c01c801128f6081c119803b11825fdc8a5821130a60b5c16e82890a26010473d818316e252c42124041a46e08e411e915f001a4c6c30f403b8f26221c10391c504361fa43da8b590472520201cc01b0016542c35381850f2622ac9b38031304e4d9400c8887002e112ca3c86350bba002445a88b911c64b9401b861d0a3e35c44ff8a4b074607a461a40318036002c444811d0062612c1f9950a806352e4a8580192972006ca0e811d0016005c018932f07e24d9c22580f729b2360c01a88bf117a4b9408b867d0976610201ac4d5000a14045ea90d104b62f92018c0192972012400d811d001600d40408031117254e201ac00b110e393c699894311c2013402080e51e4900c65f69477117232f200dc0190016005c00d9837009252e4a8584d514461e2c666844b1162090c07b83a70062301c61a8bed006a323c0bc8ec925ca22ec64b4035aa161e2c1218a23306e221c71f8d7d0132490c300812702e64722018c01b003260dca5c950b0f1622c41d38ccd01ee22ac0058243144612dc22584d50092221c44b8bd517b2125c00e8e4f006238fc6be81df24861134a5f91c8803b2f9411681791bc64b9445d8d4a8037006400e801b1f921e64131950a8037007400c952f0036542c016851f006645343c080dc806716ecbd7800b002e4fb4116873114ca27941c08033117222f407b8c110d5d00ceb92889507f900b631080830a46187200dc019003a54bc0058889110e288c3c58ccd0aee15c407b80b9067209f40638daf0a0a144c73d81830c0209c406580f10cae4dbc2d5809703e6006c5dc8bc5177a38141998aad1a3d006ea97802d00362fd461e8c3b184605e4620402d973e2e9c5cd8bab02f22e9200dd52f002e00fc00d8bfb2a2a4c6200dc03f2a5e005c19986351492155400d8993131a367450c8ccf04ce441417484fb077e0c24567401baa5e0cbc2b990532631006600588890032476c0248033005a006c4d1878b199a15c46ad88b109aa332c2259367304e00fc31a80350a0a00e473d80cb007615cc3d1403b807e333407b878b0016221c00b8993131a367450c8d53220a159428f85cf0c3a19dc46a87f90076086c9a49580807721fc390831303e609aa01cc78b116200d4289851b1ab6476c444888706ee35f407784ab0d263c7430f8f7b0e8a067c0568039007500d63c588ab1ab6476c0188d6e805b021c81683e109ad006e019801923b6002c00b801b09720f6c07b880f1b0622c4016803509aa4d9cc138e0d0a0a046c97280bd0bba4d9205ec635213e284c50c8d5314962af42eb403580160f6c4588887004a1b6c06380ef039e02ec28d85ff0b4e1c94106836d01da36fc2a09443001a3f5c17f96f6805b0f6c4588d830972203c07b91db110e30f42258c75178a424c43780250db6031c55680ef039e02ec46b80630a3611842ff8fd70b4e204c392836d2ded006e01980190016061400d8657005a00d463c8c3d089630a463a83d51ab636a46c1886f128631c45248a7b116a351c070403580160064019801b0cae00b400b8035006e02f49b28833186231141ea8da9004a1b6c0db803f0c6a360c4a180cb015e043464588e31326381c30e40358066006400588b5117a22ec07b89431a6636a4972867d006902f600580190066006c32b802d23b6005c01b80bd26ce609c08b863501ce1dec46787a281cf18d42ee81851c1a141484f8a19142e292c53d93f91ed21cea05ec03700160064019801b0cae00b40c291db1112221c1ea8d5b1b52360c28389430bd65c5447188b92efa1874002851f017900b68ed84d517a22e5c5df8bc5179a2ef41ea8da92366360c4a18a4b179222d478c82b6803700cc00c91db0016005c00d83d51b52360c4a188b511c6187428f802d17a22efc5e28bcd17962f24a8e8ebe805b002c019801b1b52250c45a80371ab6061400c801701ce31e461e8c73185231d43e5886f0059039e005801b1b5200cc4a188e30c3a147c45a803707aa00642ff851b1ab61c6c96180050e2e360c08d86011ab201dc0c28017017a20cc6188c45036e0f1c01f863511e502f600b80bd173e2ecc5d28bad0f96196c6c540bd802e02f46248c2320a2310c3e583c7080102f60058887002e177401f8635014e46e4616401b8bfe141430080af006600648ed801709aa4d94665844b0036187c06593670bba609c01f86350d8d006e019844b0032476c9b284d50bfe06140058887002e19dc00d8009116a238c45c92e5006e22ac002871701861e8c6248bb3014f18d40b0401b8066112c9b2801923b613546ac85ff030a002c4448887002e03dc4a18d33115622bc4398e7b02361c6c1ca81f1052200d445e8037022e5b145558aaf14d23c643d9873b0f96006a01ad2e50066112c00c91db09aa06147d384d300362ac444b865b0dd900ce00c91db0016221c0088a23023a36e454680f7030a00cc30085ff1ab24d4c28d847f0dce19dc34f8697001a029c00288c1017a00d41858307061e3c9410d87be806b4d9426a800d001622244438017006a017c8c2834304820aa441881f109a607cc55689bb01ce225cb6f8bd91b5a2f6a073c125176502f61ea80771092) (ReplayFast.packedGroup 6 0x8841218d3311fe22c41d388d30d5e316c61a8de307021fe474c8d8f155a505cac18e6d2782628c63c8023917e58c200ed3672a16234c00c800b0046288c3c5844b005a612c12188b109aa15c41d3801d112e1abc9548c8e803b234c24b801d17b100b6a858a2308964d9c00c800b002e609c00d80f30c6a135445d8f9125ca409c2b880be80474d9ca8588d30032002c9b280233096609c016800508f200c45f689032ad100c644b83ad191e474462d402daa16612c9b288d3117e22f43ab952d112e240c1ee84972ad1008e46980190016005c26a8081003645bca6c952d117a00d200dc0ff112e53246474019802e006400d80310072008c26a9365304e542c9b384ed304600b47068e7b0306141428980cb270603c404b803b000a013c47f88ab0236020c07b942f209a240c7a882aa81074b94a85800b002222d422591c7022e246c0aa85810b0a2bfc5f68c8f0e22058a027d82309aa00fc9b2800b002e00d407b8011116a112c01b86350bba15945098d111d42611201dd82309aa002c00b88b9117e22f407b92e5022e160c2c2803b13c2339caed906b2bd500ee240918b070a1284116822515de157a016d82309aa609c01f84ed2a164d940058887002e1dec6c18d33246e0fd447f8f1d1b1a24b428f844b01ee18d42ee85631426354c667804f000a22fc45e92e5006e0e92011c01b004623fc7018184804700e4018801b0032002c00b802301ee002400888b511722c2401b8005005a33a4142803b00b201f412f822d17a20adc5df407daa5e29ec53c8e991d2a3644bb397250f965e9482f865b04ed016600b8bab1792310461680f90e7500eea97801700762784a6d8a6f2ece1f2c7288a7b15023a543978bab17921234616403b9e32339c96e402d803200c401c802301ee2c24a97800b1172001400d88b5006e0044004802d110e005c3948d3311c2238c4728f250c3e0884065836100760e144f08e991e3227f402c83491939016601d952f00b210fc9c98bb280b32ef461a90e70f9607b201dd52f1736300c21f8bf2804700b43828359007200c400d801900162224443801700462e6c6038bf51772300c01f803b20ae47b48a5952f17e60ae4031821508fe01645ff8e4f0ef648dc03c82bf30a61f1c85b8037100e17f403b8d87000901665f98c03159e002c00b8803009a3b3446b88bd2d7e12c40c68120809b0c845568aaf156626ec74a8f1912c24c148a18e7d234a08042c9862c8077300c5cd88d3002e2fec2ee863501062ffc40191b90a3e188430e8677034620449c187388047234c01680390062006c00c800b004600ec0418bc5179a2efc5cb88d31112221c5e4804d07ce22c403e85ff2e2a195c9de8e05102101365e48bbf179a2f142ee8b9717a222244a18bbd115603ec03e9461043d00ee00d803900462f345df88d3005a00c400c800b20ae47b48a5952f009a2ef4031846f08fe026401d8bc911523a3402c8d60804700b401c8031003600640118833010e47b4a978b9f08de02640e48baa8133002c82b914b042a018c4698887001e393c3bd82bf05be1b22043c8d300e22eac041cd830b6234ca038c83311a6002c00b88031d42339c5578cc5071e001445f8ad08047234c0168031003600640058889110e008c0268071128634cc455807d161a17fc301836b0e4a169c33a88bf0c8a053a03ec11b0e3639ec0c193830c024dbc8e34071805a006c0058889110e415c8a58063042a11fc0388e4f0ef648dc03c82bf30a605bc85b40718036002c01690572296018c23f8215003200c44698023009a0edc01c8887002e00ec45480590c3e39ec33b837b0e4a2cf4a7b96f1006e1f1c491405991a6032c08c8677281500ee82b914b1112221c03c82bf30a600ec85b404d9112221c6c188af0db6250c063914b2e2a00ee76b8e7a80470edc469802d007200c4023801b0032182400b84b323da0f9c7018d8311621b6c057804d007e00ec0118c790f72323c5888635045a46e475c921a807700fc005802d0db602bc4588d83076e00e4018801b00322224443801718ea322c31a822d2436032c30f8e7b0c4219dc2e3803b167a01f445e9707049a1c92011c00b002e008c00288bf117a01c46448c710976318a011c3b700160ffc23c80590046200c84988bb159a18d43d3867d157a384cb46405988f200fc1db80171bc63314a8a822d04522ab483286351d32285c2408145211234a4245404d876e00c4023801b00163124622905100e208b440188bd1bc6010623c8004805b00e4018801b003200b40e3851f009a22bc47f804101ee16ecbd79877240e543c9cf800b002e012c1db803f0c6a158c5098a171aa6333c53d804f000a22f4aa8803710ad013e7f2908b2099012e9cf8b110bba557a020c04d115e23fc020801b038e00e40188019002e2c242dd939f0216012a026c01b038e00e4018801707ce16ec9cf81850212012e6248c85176604ac61a4041803200c4016851f003600e43d088b1074e0f9c01940398062006c00c800b1112221c00b80392fc64ae41f58d5d005a071c9f688af0a3e23fc0208fad0bfe195c02588b511722c24aa88037000a1cb452e8a631b2229349fc889520be30aa025c00b0062006401c92b9110e2224bf1802d1aba01047d685ff0cae0fac45788ff27da006c0e3939f06b203dc025805930ee))))) (q (q (q (ReplayFast.packedGroup 6 0x284c55d860f106e53ac017c8bf0cce5622015c50500162224443950b0ef6633426a9827002e00ac62d8bed0c5e00bc6dc8a23186a32740c2843d13fe2abc89088d5000a22fc035402f98b618bc46994eb005e268c588808f071d00be1e1803f11a6059c2b888d5155a26444dd8dd906ba099a015c50500162224443950b0ef6633426a9827002e225c5ee862f0056112c54b8aad1566285c57b8961213e17749b289a303f22f649728ef919a900aec13862f1112221ca85877b319a135401f8db914462f64665818517d2215455792ad2502001445f92e48047542c9b3801f304e00744698019002e008c01588ff1f1e13540178897120e54946dc8bd8805f234c62d8c8f0c5e4acc0df806b0a9a53aa015c02326ce007cc1388d30032005c0158c5b191e0a7c95992e50cee53ac8b48667223100ae011950b26ce007cc1380190016005c44b8bdd17ca33e474b92b308964b9433b8a23117e03f2011d50b26ce007cc13801d11a60064005802b112e43446a58a231176549401192e480571fe4a8588d30f7256043f0905923b6080a011c7f92a16234c44b8bdd21a2352c3178a230fc241644d187bf089602fc560401f803a234c00c800b002e40f498888ff26ce542c3c5877b003e22ec972802321a2225c3dc4023853e225c9ee8e9717c9007e00e93112a161dec3c591db26ce40f447f83e10032005c01b80c9005e0a7c972401d8046007c005801d005322241f994b88047007c00588890046007600e982280470224a5c401f8032002c4448887002e008c0148bf7189e007c45d88bf26124fac00e8035000a2d94bf18a2323da01e45e08c57184a1f1c403401f803200a40158023189e2fdc005888727d60074511801f20ae47b462b85ed006a200c15f877b18a500ae01180190052313c61c8bf71746002c4448887002e2ab455989bb1d32285c4b08c5b27d6007444a88972fc6288c00f905723da2f04a978c572296309401f832109020ae42379305098a4e749e58dc30402040c11489ab028a121a014c039006200ac46980190016007400f802923da00f455685ed006a22f479f803b112a4f0201ec0d71d322bdc7e88c2314ae309a01dd1ed01ae234c460803b22f210c43178c3e807747b482b88d31112221cbf18a23057e54bc3bd81190fae47ca014c02b004600a201cc0310056008c00c800b117622fc00e801f007200a60148c78807300148f680351d9a2ab474c937d074e54bc4588793292900d6469803714463464a3e40318056008c0058889110e005c5d3801d176661dc82b91ed2fc6288c8a58b9f172e54bc4198031117622fc5d692eb000900c623780190016221c00b8ba50ed210ec5d582210ef63364825402d9fa23a6c956402b804600645fa8bfb173618bc0058889110e301cbd798232fc6288c82b91ed1772300c8a5818517e654bc15c802b17fe1dec21e82bf155e00dc2f688bf1d9900ae5f98897112a2b3c00580171006013425e85ed11763002011c8d30016005c011802b17362fd43158c072f5e608c482802d1806488c0758bf317fe06dc091402d910e2224bf18bb90d0646ac3428bff18021dec45e82bf000a32e4ac68bf2805700ac01186c300523122015c0230d061b0c46980190016005c313801d003e00a45d990271d060f9c57b8aad1ac6235400288bd06fe453401b402380322fdc00e801918b6006461c8bf717461b0c0058889110e008c9f58c252fc62ca42378bc10056314c0758c57007a4f9a015cc2508de234c0a48179247e22ec62640298032008c005801d003e225401483571112221c34183892fc600b4a9780eb006255dc01580c11d8628da016c00b1112221c00b97e32a5e00b45cb8b9f10661a14038846f1cda2eb45d58aad156622f445d877b1d3225841ad8004805b189c34188d301ae3ff4741811918622ef457b8685155a2bd2014c8d31112221c6378ba7187a313c41f8c292fc6035c3178c5f165211bc9ce8eff1176474474c94e718e62ab407581fc804722540058019003a007c444888707ce008c01697e300522e9c61e8c4f178a035c31783b710e231c43bd92bf04da4814284851f18be3bf445f80408053002c44388892fc6225400c8029174630e462b8bc10c6a177401a8a49155a2af462688bb117e00dc6628004806b00fc1db80171d32285c74a8481213e158c0a284f90b1e142c5038a0d08b2121c299949b0b1100a600583e70d0600a45568af71b0600c60ed86b90c4e2e82014ca971ac600a40c9402d912a4e7cc3b93eb2a1e533c61f85dd0c5e44a457b8a49155a2af454b8c611176064a011c3e706b23e44911914d020a16ea00fc8d3003e22544828907004653642b8922318dd008e47f91ed115644bc0c2401f91fe007c8f688ab186a06143c08799309d007e47f88d329b231e42b88e6b122634ac5e88781003d0076a85801d12aa008cc13950b003a1dec9b388d3003200b45f68c5b0c5e010c5118af11b1a00541fa402d8046609ca85801d0ef64d9c00c800b110e225c5ee862f005a112c13a806f1f220962016c8d31446363424b836917b1008ea85801d0ef6234c00c800b110e612c12188b11a660bf41d388ff04421274289802d112e2f7424b8bd91bc60e043fc8e991b1e2ab4a0b95831cda4974c51844b00464b92016d50b003a1dec00588873096006417e849d0a26) (ReplayFast.packedGroup 6 0x1e5c0c2800b00324e7c3c3950b1b9a005c45a88b903ba00dcaa88005004a00a6bd78b7d112a342a012cda9004a09e44718f971fad007e00a80010f2e06140058019273e1e1c9f6950b1b9a16ec444801701ee46341e381c92f5e0f5401286a901de0994569800d00c600741108fd70dae1264183829d11820e1c3df401d90061cbc5328ce7020e2abc0d38f0503e64b0c00240018016005400c950b1b9a221c4558d5b11620e9c1f692b707ce00042e580330a3e188430e857b2036238c0d1989f0d7a4e0c32286008003002c00a80192a1622c41f392b707da0e9c45588ff1ab6373400d8001273e01a400488bb3125006e9f597af112a036c9ca93ef071203da00cc8870f224daa00ac00b002e006400e80f70012004445a801f25ca112c9b3950b002a00ac99798270c6a006c44b865b078a00bc9b2803726a200a2017c78b04b1006e005801d01ee007c00a84d526ce00ac9979827007e00442258635125a542c00492e50032221c00b8c5b17da0f0c01789a30f16608c00d8def0f82208c17e8a330a3e0884a1c402f8016007407b801f002a1354015932f304e2fb41e1801918b6542c008844b00124b9445a8017006e062c3bd81991a7e08845a498228057002c00e80f7003e005426a88b5022e4d9c008844b00124b9445c80050032005c0159365006e06140618aff18b62fb461a83bd0be209ec2958a79150619745348961250e09ba015c01d01ee007c666950a802b002c00e80f7003e542c008844b117200140048019309600ac00a8b21304601bc62d87b71baa30d200ac00b003a03dc00f950b0056004422593673096609c31a879300124b9445a8019006e0d2c05f801480570fbc4fb4015aa16005c00a818a8053246c1be4023a49a275a00fc00b003a03dc45c8005116a004400480191612007c0148023005633340c2869d0062085c017954a80632fdc6128c5b1782315487b8428805f002c00e80f7003222e4008801f00522c2400488b5004600ac666869d030a00dc0028017042e00bc5d38bfb18e61f2c0d6402f803a03dc584800b0022007c0148009003222e445a8023005633340c2869d042e00dc0028017005e55dc02c843300fa3da4973402f8c4e002c00e80f7003222e4008801f00522c2400488b5004600ac666869d030a00dc44380170ef634cc07a88e10f8e1d1c728851f283629ea015d50f27d6481c31380a504ad008e0148889110e3f24bf192b9006e061434e93ed2a1e4fac9039551083d007e005801d01ee22d400880090032221c00b83d51ab636a449488e1006e007c605812d0fa6062c0399876803f002c44483d5003a03dc6d488e5073e032c7eb8221116a24a401b88ff1ab62c2445c80050022002400c801700920af400f877b0db6062c063810f03aa0834729845b05c6008c56d8ba1187230f41458c41177e308c61d84fd0c5606dc70540238016221c00b80231746313c6128bc1014e315a011c0170046189c015924700b100aea5e86c480472e9c638862f248d007e0058887002e1e84a8793eb273e481c2dd955130ee09143a085dd0c4e07b4a2683b4803b00ac017877b001600740118049003e30641ea80191112221c90380311b7222bc01c870915ba01dc40487410a0617f4288803b007a0e7c9ab8d0d26b500f6005801d003e0f5400c802b00460124017877b240e00c46dc88af007222243848add007601dc44388090e82140c28885fd048e30640c285bb273e4fac469801708c23dac45f88bd006e0704aa8889518c22fc4615403b91124d4c0cb8195073d00e658592d880631dec9f583d511a6002c444950f0d0600c481e87d1057a138c76840318ef64faca8786271832012ca6c800b004616ec1ea8889110e005c384987715ba00fc03b880904421d0428185050a22427c4578a13143a28644a18abb020e292ca8986130da607cc0808266805f00746ad801e8057007400f8d5b003a007c1ea8019002e00ac017878b27d6543c9f68683240e4cfc3138af710ce2ab41108fd708c2236447f88ae805f007400f83d5001600bc45d80c906a100be01588d329b2007c00e8019001622244438017005e1c1402d97e3075604bc01885b9006e42543d49167006a00e46228803188100e602d88d329b200e431a80bd159a177404a8c5680732e8c41991ab175500d627c858f0dbe142a018c8d3003200aca6c801f002e00bc02d83ab204a0e3c5568ab11d2a293413991670cb600c46298c4120ca189c9384031955636445568e9515ee007400f83d50032002c00b872f04423f5c68d8809010a118406596992b8e1054215841311a200143e58050805f234ca6c93eb2a1e4e7c9f692071fea200c67c402b803a007c1ea8019001636e46f888af030a00bc015939f27da200c018402b803e002c444888700b65f8c015403191a6002c444801727d61e849f692071fea143c04492b330ad00be45d94b28057002c00f9057003a37c46dc83d511a6006444488870f4217ac36d914b00c6024c10a97151182394c95e85130a0e0b5403b87bf200224ec24d85c5055a2d34a5d402387be1e2468a401f803e007400c800b1112221c00b982726ce542c011877b319a135417e8221093a141401587f91b1e147cac1807f314600c444b8bdd0c5e44145098abb0c1e3edc34192e5005e112a018c8d30016005c62d862f220a)) (q (ReplayFast.packedGroup 6 0xe00780011936002c002846108ce118c2328469180a328c9d69505003624bc00e800318b238ec08f882b151a003200ec8870b2e0992001c6090002003c0029505275a118c6028c4700060a3c7794003801e0004002846919460024634858308ce11942438a270b02326c231801b0d86178c4978585194222542508a090a16118400b80030cee23ec3fc882312c63232001c00f000200142348ca3001231a42c1846708ca121c51385811936118c00d86c30bc61614650889509422824285800314ea4eb4602950501c62f3c1ff84b3002e00a474c8a1715ee3a5484f8e231762206400e4029801e000464d800508d2328c9d68463180a54140718bcf08ce11940048c690b06128465084330b022bec4f58a3d14d600a4015865f0c7e108414984088057003c0008ca3001231a42c1800314ea161457d80170752190c3d9813b10320efc433402993d610cc007800115f61f543d788c904a6102200dc00f0002002463485830916262ca8293ad194212cc57d8c77124a407c00d86090cf200c4623952b005628bc57b8d91149200a43ea809080630004a82802f803e002a00dc00f000230140718bcf00160a3c00d801f8f1a052a00dc001001e31dc5d881b7203e12cc492843318d2311c5a2803f0036263c4c88d91134e292401486cf0f5e1904204401b836e0f1c2b9942d02290016007800119360014651800918d232849d69505086600644f58e99003606e45e7828f003e208c3d6402b80025414007800918d219e499f8627191a092c307401d8002002ca8293ad1112221c007801d25b2316422e867127660bb43bc8164805312cc492901f20bd007e00780012a0a4eb40dc8bcf07fe002c1478b61180a1eb41d38d650569006e0078001000a328c0048c69001632842198019134e27eca8293ad0966326c4438bb1003e31dc497801b0ff200a462c86a11c76415c30e87f1229604f4785821509a24ffa014c00f0002326c0028ca3003632849d69505001231a42198019134e27ec00f89eb1d2a3a644dd8e49180a038c5e783c7005e00a434681ab027203544be40298002003c63b8ca3001231a42c193ad002e000c0158a75057220641328028805f000400b800f29360bdc646803f28ea311a015c00f0002328c0048c690b06002ca828c9b15f6221c00b87350006055453a87f110323c2c014c3f9188d006e000800f19424eb4a82800918d210cc00c89a713f6007c63b89ef133a27b453689eb1d2a2bdc74c85810b0a160c57d801d0036316446188c50f660a5414982970752199419186870d1a152439a8025816225da00fcedb230e0f1c60280e3179d006e0009505275a003c650800918d2007400d8c470f1a176a00ec001001654149d68887002e003c35090570c3a452c28f97f10e5a45fa00dc433001e000457d8c59230239249308c0501c62f3c1e387730da100161ff84b3001e000464d8afb0016221c46980050d86006c14e866719424eb4a82890d18b210cc96c81810992453cbf8851b176214146238ef300ca174c0aa801d1e0a2ab45558af71b22269c2928405052a1ebc14984a120be1644210401d801e000464d80170ff216e440687b10cc232342028a270ece27ac28f8a17281a156a00cc00f00022bec2038405026e04e414a801585261cd2002c00f0002326c00d800f000200145e784b3124a31dc00c8ca10866005200dc00b11a60ffc3d488c0803300040058889110e003c23d8ca1275a541422f93a717620e9c76d4005800212cc0058925001e31dc443800518d232849d6950508661324bf893bd002a3be4b21401593f627e44d38d53080a1ec446b4011851e3012002c001096624940078c7715f6160c2c285810cfa0ca45558ab3134e26a44b09107000a2ec4008801500320a4c2178404803310642438661052a0bec1118134802b0004259800b124a003c63b8889035e04e426284c32aae0e9c21591c117d5004633e8329155626a488389a7001e000457d831506361cd409c95570c86027c5f540058002003c63b867d06522aac4d49107156625844d385810b0a12cc4928afb0b3606dc67a831b0e6a106409c81910816033414b85168003002c00a8019002e542c6e685bb00021e1c3cb93ed273e001458491ed01ee200c008824f00360e3cb7d97ae802322ec45f80108037002c00a801900021e5c9cf878727da542c0028b0901ee200c1f38889202647b47018dcd002e093c1c78aad1d2a1cbc39682210a3e3db494a9355008a006c25286748037346c7eb81a11cb617fcacf82090631004646087ef029e1914abf4005802a00043cb878700160064a858dcd1112005c0c2801d0012004445a88b9006e001400f83d500364b648e18157271d007eaa88029273d006e005801d117222d400f801500021e5c0c287870032542c6e68889115e23940128e5b271e0dbc7778fd700362df2012c00b002a00640008797003a22d4aa88037002200240c2878727da542c6e68889110e005c0ab85ff0c02143403b820906de10ac16a81f104421cbc5328e9512c229ec05588951729007600f801500021e5c0c2800b00324e7c3c393ed2a1637342dd801701ee46340129877078e0724bd783d50d520994031801d04420622012c88923862b9c06283ed12862ad4a0a401f8016005400c950b004a007cc3b83ed1efe2d82012c0150002) (ReplayFast.packedGroup 6 0x23443218c8d02b63c1c2228bf1179d00360078001001a311c001801f18ee1774014801b108e1ea40058887002e4eb40138c3300421c8c38f985319520834109977d17622d145e78605007e01dc7278dbf191a147c92440278006003c0008ca10f964eb4005801f18ee3424014801b001a311c42387a9002e009c65180091172407c60e905f15423c647b481e3191a09fc5e740278f9634243fe84bb1ca231a453b88bf1aa64ab460e40218052144c28d85050006003c0008ca10f964eb40068c47003e31dc2ee800b1a121c143048889002e4ce41cc9295179e2ec45a2909f142e29ec7b48e51210e16e46518009117231a480f8c1d0b02008200fc0290036003400188470f5200040058889110e4eb482b914b2136018c10a985305ae42dc171847f06de17f4062910f003e14b4aa993831bfa35ac46092930849007e8d081cd261e24fa00dc0012a0a003c000800d188e000c57d800b1112221c00d8c8d1c9e1dfc5e7801f001222e46348ca1275a30742c185850b021f2c01390571ad61a848a580cb0c3a0ae410a813d0e7a1d0447d8933186610cc0158bb11b9600fc1e3802f015e01dc08881d503e2263c332829121e500be000800b275a1dfc444800f036659c4a07402b818a59c4b97402780024eb40078ca118d232343bf8bcf0e0a1824423800b1112531c80f802119524b6428d871b026500860078001188e31dc2ee8afb002e2ec45a28021142a286450b8d91149629ec468908d0fba215c72a84390cfe16fc20c4021807e42248368fbc803f000c000800f19461ff400d8c8d0efe2f3c0068c47108e002c00b801f18d222fc14e8b6519424eb44848c1d18ee2c342ff87cb23fe17743368c3306ce02ec602401f8002003c651801b191a393c0068c470006211c3d4800b110e005c31d8ca1275a230448484bb18ee415c8a58063042a523406280772cea1d049e986211da6187200dc001001a000c42387290f4a009c007800118d216042c180030ff6003462388470016005c65093ad0f9606e400d8c772712407c5a28f6909760df453c8ca30cfe364445c88d1183a10e421b81528037003c00093ad03722ec4109800319421f2c394800d188e211c0058889002e415c8a5806300f630ccafc801b180a0ecc00f80cb00424e0c03f86a3032a18749cd851f127e4e6445c81d680430004007948d0e72307482f91331c8d007e000800f1ad6188465196270a3e3a3200dc0630372011c10980010016221cbae80b7046e1562006c003108e1ea4000800b1112221c007800d00521464277947521aa057c30193ad00ee08340698725180a5df416b80a303e22b4c54683c0801b0004117800a80070004005800f1936000c00f80288007003c0008c470036000c6198c9b0f522bec0058887275a541400e8c8d011a2f3c015806100c61fac28d9005213632a407481f3041a009c5d88163180a0f3c60681e7004203bc4608dbf0a82073c498934d001900ae0009505275a003c0018c3300162224017800f0002000c61993ad0016222499c92951762326ca82801d011a2f3c6468c4700361ea457d8887180a058c0f995cb018e09543f88065004e1c9419b851305ca01dc150829b1182407430e91df270900760009505275a003c650800b1112221c748877900f64ce4bf8929500ca031cae587f50361006e0078001000630cc64d87a9001622244438c590036007401493ad00563234748877900f64ce4bf8929500ca4f64002402b80024eb40078c5900162224394808d00564ce494a8005005f0f3c80980ba8057003c00093ad0e5202345e78c4718b2002c443801700c21fac28d909b01d2009ca95819d1182219c094822100ea3012014c0012a0900760009505001e00040178c9a803700040078c59000630cc64d87a90016222444388b9117e4eb4a828ca318d2594c0f384491c422ec460280d7000a1e3428c8e27003a0ac43f894f515fa08340638509170a1814406846102da32344ea8424800b003c0008bcf180a2ec4a8293ad1942002c4448c4710e23234748877903620954ae54003801e000464d800b002e12cc0018c1d117222fca82890d194631a40028c590062311c00d8779047e323200dc00f000231640188c47001622fc63488b919461a2ca8293ad1112221cbf8801b26f64b640c08bb11de6146c2898eff00ca4b0441e8c05018e5c041ba83a7179e083401f8141015a05ec06581a91609006e2598001001e00c400588bf18d222e4651890d2a0a4eb46508941203e54ac00d81b9179e0364008401b800254ac0078c770016221cbf88c4718b212cc5d881b71ffa09f44e38c050a363234071816b05650016000800b2a0a007c000800f001622e465188bf18d212cc0028c770cfa328480f85810b0a225c4869505275a00ac147801b0052384c17c402b8002003c00588b9194622fc6348c770cfa328480f84b3121a54149d68afb180a589c4a48aad15622acc74c8a4d12c200a40dc80c51952117496c8bcf0b460e9c0ab93cb0ee65234106822a805331dc5d88b451d45006e0078001188e31dc33e80e3051e2f3c5d88b45078e06dc01f86cf1492291c52289911352354c08a864300ba026c0ac898301650016000800b2a0a4eb4444888720ae1fc48a5909b13b2018c10a844f291a1c949e687d10bfa144c5468077039a55242f385e90ddd))) (q (q (ReplayFast.packedGroup 6 0x1c000800f001a3164001800b1112221c00b807b042653843389697191a050c3fd8a530045004e0078001001231a42c188d3003e001c0068c590006211c00b8251007e009400c8013180a12140168e1105ea32340659246802700642c1801f0002003c0068c5901ae0edc3408475130a004c204818f027604dc0598110802716142c1801f0002003c0068c5915f60a4c14b8735002602c40544025807e16042c1801f0006003c0008afb002e27ac4f689ef142e29b44ce802b094228247de884f250e1ecc39a83a9026e0092015c801052a1eca012c9ed14da27ac50b803f0b0216142c1801f0002003c0068c5900062bec00b84a11412142c7de9105109e183494387b30e6a0a5c0128012802b003c000800918d216142c180030f96007c003800d18b22bec0058887002e00ac6468015186624cca708bcf007e00c4017863d0cbe233431f80330e6a0a4c18e840913d627b457b82cf0c2607d41914033801e00040048c69003e001c0068c59001622240be9261145e28dc4d38997003211845208477074e30147e0839c805f003c000800918d2007c0068c59005e1a3409c92610c8626a4517402f802e000c0078001179e00c40048c690b02160c57d802f094210e421b842080631f2c4008317052a11f2017c00f00022f3c0048c690b06000c3e5801f000e1b0c0068c59108e234454f8a9913223a644f38019005a035c1db918b0222044c243815d037900b62308c331266234c6028485079e01d4173833d1f8100560078001191a160c00187cb003e003462c80170866005482f8a9f153226ec74c8af713ce39249308019180a1184232943309162f3c4d9803f06420f1c8374015886616042c180030f96007c000800f001a316457d800b110e005c31e865f0c7e5e84602801513d627b44dd8af71e324984307831f0a3e57144308cb50aae2f3c1e3853c802b003c0008afb003210242338465002900ae0078001001231a400187cb003e003462c80170ff63bdc6ef80230c7a297406580d71b22301482f8e11186500a600780011762009c60e8021188e328444b9505001a31640018847194624240148c8d1bbe14a40f794e91d1900a600387a90016003c0008bb1004e2304333863b0006211c4848021188e007c0068c5919463c043fe8c1d19421f2ca8293ad110e005c0148c3329c22f3c4ed802d180a00ac99c858b005e2ab49128e6f08c219dc6b98a310c9d00be50b8af70d2a12844e4920f0b0e13ec882402d876e4df474d909680570004a8293ad26aa0f3c3fa820d00ee36fc2a18bd71cce4d5a014c0030ffa003c0008027183a54149d68ca1001a316400b92eb005a2f3c602877f0141009e00780010042311c0018ca10f964eb400f800d18b2211c3d4800b002e22e445f8ca3121231a43fe92c50a12323406580d7180a4fec0f38bcf17e230ca010c003001e000465087cb2a0a4eb4003800d18b2211c0058887002e51d401082650a324dac86a9057191a31a403182150f2a195c3fd80d3179e301405d8c332bf22fc46c58ca31172307200fc0070002003c0068c590006211c0058887002e007c64687fb004e307445c88bf275a54144848029194631a482b92811de61a2c8a58aad0a323aa410a8e950c06088475f96750a3e129a013c0270053007c0038003108e00040058889110e4eb4a8292d9018a06e417683af0c05009e001800f0002007c64687fb000e003400b8ef3004232849d695050f96415c13290d50a32018c10a865700aa034c5e78c051b1602ec61940218002453ca82401f803e001c0018001002e003c65093ad2a0a1f2c82b8dcb229606e406292d900c608545e786030116195ca468d4e803f001c00188470f520004005800f046a1eac65188b919424eb4a828c1d20ae372c0dc80c525b211745e786030116195c1e9801b986657e43c18c04800f00340018001001e541400387fb191a006ca3a952a8037003c000800b0f52000c4238007046a328c45c8c1d1942002480f87cb275a31dc684888900362ec400f8a9920be2344619842b2529007e00f800f0002002c3d48003108e001c11a8ca3117230746508009203e31a4400800d033a31dc62c8afb1576267c92d8643220e061c39a401f801e0004a8293ad00362ec40dc8bcf00161ea40018847000e08d465188b9183a3284004901f18d21ec43fd87cb18ee3424006819d18b22bec21b831d11a22a7c5508a9915ee3c6416789e724b6183c3ee81f508120274298401b801e000400587a90006211c0038235194622e460e8ca10012407c63488010b721f2c63b8d09001a067462c8afb003e006c21b88d1153e2a645518af713ce29349308def00321b3c0db8484803f441c891828080371cd409f8ecb24c1001e001800f000232843e593ad001631dc684800d033a2bec4448007001222e4634901f183a160c2c086591532291482f88d1186610ac21c8437252a054c5d88afd00da04fa003c003001e000465087cb2a0a4eb40058c771a1200340ce8c5915f6005c6518f4b1dc22ab45558aaf188e2bdc74a8a691e3214643d98857003622fc6548007183a2ec457e8cd7052e034200dc003001e000465087cb001631dc6848017001a31646518f4b155e3c6442b858d1ede2aac53487b3057654147708c470a3226a46c88897275a06743d48afb18d2230480f805707fe) (ReplayFast.packedGroup 5 0x40058003192a22f460e8ca1000a30cc21988b5194611a448688bb18d2277474c89a700132ab42038641223d00160078001000e2ec40058003192a22ec63488bd183a22d46519505275a32844448887002e00445e78013191a00246028479045a00344ee89e11d32269c4d48ce7155a3a8439887f91006147c64d87e11e1600143df8c59052218742028677119a231c0b44009802600240058889001e00040018c95275a541400883cf2026471405d851b0ce2037a009c0090016222400093ad2a0a004c1e79013016a02ea009c00b001e00040018c95116a54140049475003a24249d680071b96222400888bb117a221c43b905722960afc8e28063042a0dec22981b308fe5b4c2fe90df0d124e12004c00f0002002c4448003192a4eb4a828011179e001c5d888bb18d222f460e88b51946328463b8e77203e19f40048c0508f23f945568ab11d322bdc5268def18b20edc0068383191a032c6898c47003a423464d4011abee146c03d400d876e337a004c001001e002c0018c95116a328c45d8c6918ee19f473b8007117a3074a8293ad1112221c1e79013057e471405d80630a36467c392820d00120e741d0846109224db446c81cf29221efc49e87f9287e13cc646842b00a100265c087bf0e7e4912003c0012a0a4eb4004800f0002001c0058003192a54140068779191a1f849d681b9179e031445e8c1d116a328c4448c33121a11a400892d9282a072c338845d27660dd41d38c0505aa08b43df87f91bc5004600780010016000c64a88bd183a22d46518c33000e54140068779275a06e45e788bb18d231dc194828f2531003600588870002003c0018c952a0a001c3f08f0b275a06e406288b511120afcbf88061282a4ff44a082b2800f003c000800b000632549d6950503722f3c06288bb18d222f460e88b51946328444488871936001c15f806100be50549fe8c7718660ca455989611d5e0042003c00f00024eb4a828007186600261f2845c800f002c00780010006325445a890919364eb4a8281b9179e22ec63488bd183a328c650846908660c840038c7706522acc4b084bf074e1172003c00f0002002c0018c95117a30746508433116a328c23493ad018a541444492d9282a072c22e859906ea51b41d382d5180a12fc3df89f90ff24802001c00100162224443800f0006211c0038009001a4b6406280891942541432b82ed0ce2072c5e787cb291a4eccae5801b1839003600093ac8013003c0008bb1001a3164001884719424eb4a828895112e1f2c0108c47004e3074014800918d2005447f9527118a231c48e8019179e00fc009868d00663c846464019803e)) (q (ReplayFast.packedGroup 3 0x4eb44448887191a0034602801106523c1488f925d18ee200c33b8c5919362a346ba9057229618743f08f0b292208541bd82d5054614bc2a085348023003c000800b0006325445e8c1d194200146198433116a328c23488bb18d254145558051134e1fe4401840519360a4454d400d801a003c000800b0006325445e8c1d194200146198433116a328c234890d000e2ec445d8c6915f60ecc7248f572dce120462c82310196033c6ba911f15562acc02889a712c216e42038405097e0e5c2508137057615fc2104009801e00040058003192a22f460e8ca1000a30cc21988b5194611a448688bb18d227ac004400d801e) (q (ReplayFast.packedGroup 2 0x243423484330012285c0068dcb0022447c5558d91134e101c20281370c7e417c3e38593058243840bf845500a6311c5e789af00ce36b2008cc95117631a445a8ca30cee16dc345803518b235d466181d1188e18740a88bce801b003c000800b0006325445e8c1d116a328c0028c3308d2243445d8c692a0a) (ReplayFast.packedGroup 1 0x780170016221c0008afb0006325445a88bd117632849d69505194630746348895112e001c5d880051866))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1544199 : (runProg 6 (evenMask 217) (s1544199,get4 s1544199 0) p1544199).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1289 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  intro h37 h58 h105 h106 h108 h123 h126
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u101 := (R u37 Z1852 37)
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1544199 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2810,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z870,Z3618,Z870,Z870⟩,⟨Z1430,Z4072,Z1430,Z1430⟩,(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u122 122)⟩,⟨⟨(R u71 Z313 71),Z2909,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z993,Z3831,Z993,Z993⟩,⟨Z1553,Z4149,Z1553,Z1553⟩,Z2387⟩,⟨⟨Z533,Z3265,Z533,Z533⟩,⟨(R u71 Z1144 71),(R Z3936 u126 126),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u65 Z1682 65),(R u121 Z2532 121)⟩,⟨⟨(R u7 Z691 7),Z3405,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R (R Z1344 u25 25) u59 59),Z4004,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R u37 Z1860 37),Z2678⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2836,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z898,Z3663,Z898,Z898⟩,⟨Z1476,Z4089,Z1476,Z1476⟩,(R (R (R Z2220 u105 105) u108 108) u123 123)⟩,⟨⟨(R u65 Z396 65),(R u58 Z3065 58),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1035,Z3877,Z1035,Z1035⟩,⟨Z1576,(R Z4165 u126 126),Z1576,Z1576⟩,Z2414⟩,⟨⟨Z565,Z3281,Z565,Z565⟩,⟨Z1181,Z3952,Z1181,Z1181⟩,Z1748,(R Z2589 u122 122)⟩,⟨⟨(R u71 Z729 71),Z3469,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R Z1372 u123 123),Z4020,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u70 Z1947 70),Z2696⟩⟩,⟨⟨⟨Z162,Z2856,Z162,Z162⟩,⟨Z935,Z3746,Z935,Z935⟩,⟨Z1496,Z4107,Z1496,Z1496⟩,(R u37 Z2291 37)⟩,⟨⟨Z459,(R Z3155 u126 126),Z459,Z459⟩,⟨(R u6 Z1067 6),Z3902,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1610,Z2434⟩,⟨⟨Z612,(R Z3313 u126 126),Z612,Z612⟩,⟨Z1214,Z3970,Z1214,Z1214⟩,Z1783,Z2630⟩,⟨⟨Z771,Z3515,Z771,Z771⟩,⟨Z1388,Z4038,Z1388,Z1388⟩,(R u71 Z1991 71),(R Z2750 u101 101)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2885,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z972,Z3789,Z972,Z972⟩,⟨Z1534,Z4133,Z1534,Z1534⟩,Z2343⟩,⟨⟨Z504,Z3239,Z504,Z504⟩,⟨(R u70 Z1102 70),Z3920,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1628,Z2475⟩,⟨⟨(R u6 Z648 6),Z3339,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1297,Z3986,Z1297,Z1297⟩,Z1823,Z2655⟩,⟨⟨(R u65 Z824 65),Z3577,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1411,Z4055,Z1411,Z1411⟩,Z2034,Z2780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2814,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z876,Z3633,Z876,Z876⟩,⟨(R (R Z1453 u25 25) u61 61),Z4076,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,Z2170⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u121 Z2941 121),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1000,Z3859,Z1000,Z1000⟩,⟨Z1562,Z4153,Z1562,Z1562⟩,Z2393⟩,⟨⟨Z545,Z3269,Z545,Z545⟩,⟨(R u71 Z1152 71),Z3940,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1705,Z2560⟩,⟨⟨(R u7 Z700 7),Z3422,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R (R Z1348 u25 25) u59 59),Z4008,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,(R u37 (R Z1875 u5 5) 37),Z2682⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2840,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z903,Z3690,Z903,Z903⟩,⟨Z1480,Z4094,Z1480,Z1480⟩,Z2229⟩,⟨⟨(R u65 Z408 65),Z3096,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1043,Z3881,Z1043,Z1043⟩,Z1582,Z2419⟩,⟨⟨(R Z576 u108 108),Z3295,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨Z1190,Z3956,Z1190,Z1190⟩,Z1754,Z2594⟩,⟨⟨Z739,Z3479,Z739,Z739⟩,⟨Z1376,Z4025,Z1376,Z1376⟩,(R Z1952 u101 101),Z2700⟩⟩,⟨⟨⟨Z190,Z2860,Z190,Z190⟩,⟨Z945,Z3760,Z945,Z945⟩,⟨Z1508,(R Z4111 u126 126),Z1508,Z1508⟩,Z2312⟩,⟨⟨Z468,(R u58 Z3175 58),Z468,Z468⟩,⟨(R u6 Z1074 6),Z3906,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1614,Z2448⟩,⟨⟨Z619,Z3318,Z619,Z619⟩,⟨(R u121 Z1251 121),Z3974,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1794,(R Z2642 u123 123)⟩,⟨⟨Z781,Z3531,Z781,Z781⟩,⟨Z1393,Z4042,Z1393,Z1393⟩,(R u71 Z2003 71),Z2754⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2891,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z976,Z3803,Z976,Z976⟩,⟨Z1538,Z4137,Z1538,Z1538⟩,Z2357⟩,⟨⟨Z512,Z3246,Z512,Z512⟩,⟨(R u7 Z1113 7),Z3924,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1634,(R Z2484 u108 108)⟩,⟨⟨(R u70 Z664 70),Z3373,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1307,Z3990,Z1307,Z1307⟩,Z1829,Z2659⟩,⟨⟨(R u65 Z832 65),Z3591,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1415,Z4059,Z1415,Z1415⟩,Z2045,Z2786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2820,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z884,Z3651,Z884,Z884⟩,⟨Z1457,Z4081,Z1457,Z1457⟩,(R Z2192 u41 41)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u58 (R u57 Z2948 57) 58),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1004,Z3863,Z1004,Z1004⟩,⟨Z1566,Z4157,Z1566,Z1566⟩,Z2398⟩,⟨⟨Z551,Z3273,Z551,Z551⟩,⟨Z1158,Z3944,Z1158,Z1158⟩,(R u106 Z1724 106),Z2571⟩,⟨⟨Z709,Z3434,Z709,Z709⟩,⟨Z1353,(R Z4012 u126 126),Z1353,Z1353⟩,(R u37 (R u6 Z1914 6) 37),Z2687⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2845,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z916,Z3719,Z916,Z916⟩,⟨Z1484,Z4098,Z1484,Z1484⟩,Z2233⟩,⟨⟨Z422,(R (R (R Z3102 u108 108) u122 122) u123 123),Z422,Z422⟩,⟨(R Z1053 u69 69),Z3885,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1586,Z2424⟩,⟨⟨Z580,Z3299,Z580,Z580⟩,⟨Z1198,Z3962,Z1198,Z1198⟩,Z1769,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨Z751,Z3498,Z751,Z751⟩,⟨Z1380,Z4029,Z1380,Z1380⟩,(R u7 Z1967 7),(R u37 Z2716 37)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z2869,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z951,Z3764,Z951,Z951⟩,⟨Z1513,Z4125,Z1513,Z1513⟩,(R Z2325 u105 105)⟩,⟨⟨Z478,(R Z3182 u61 61),Z478,Z478⟩,⟨(R u70 Z1086 70),Z3910,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1620,Z2459⟩,⟨⟨(R Z628 u69 69),Z3322,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u121 Z1258 121),Z3978,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1798,Z2647⟩,⟨⟨Z789,Z3546,Z789,Z789⟩,⟨Z1403,(R Z4046 u126 126),Z1403,Z1403⟩,Z2016,Z2758⟩⟩,⟨⟨⟨(R u71 Z301 71),Z2897,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z980,Z3823,Z980,Z980⟩,⟨Z1543,Z4141,Z1543,Z1543⟩,(R u106 Z2366 106)⟩,⟨⟨Z521,Z3253,Z521,Z521⟩,⟨(R u7 Z1122 7),Z3928,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1638,(R u121 Z2516 121)⟩,⟨⟨(R u70 Z673 70),Z3382,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1318 u122 122),Z3996,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1841,Z2664⟩,⟨⟨Z840,Z3602,Z840,Z840⟩,⟨Z1420,Z4063,Z1420,Z1420⟩,Z2054,(R Z2801 u126 126)⟩⟩⟩,⟨⟨⟨⟨Z35,Z2831,Z35,Z35⟩,⟨Z894,Z3656,Z894,Z894⟩,⟨Z1466,Z4085,Z1466,Z1466⟩,(R (R Z2196 u41 41) u59 59)⟩,⟨⟨(R u1 Z370 1),(R u58 (R u57 Z2955 57) 58),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1025 u5 5),Z3873,(R Z1025 u5 5),(R Z1025 u5 5)⟩,⟨Z1571,Z4161,Z1571,Z1571⟩,Z2410⟩,⟨⟨Z555,Z3277,Z555,Z555⟩,⟨Z1172,Z3948,Z1172,Z1172⟩,(R u106 Z1733 106),Z2580⟩,⟨⟨(R u71 Z721 71),Z3460,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1360,Z4016,Z1360,Z1360⟩,(R u6 Z1923 6),Z2691⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2850,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z928,Z3733,Z928,Z928⟩,⟨Z1491,Z4103,Z1491,Z1491⟩,Z2243⟩,⟨⟨(R u106 Z451 106),(R u121 Z3144 121),(R u106 Z451 106),(R u106 Z451 106)⟩,⟨Z1057,Z3897,Z1057,Z1057⟩,Z1595,Z2430⟩,⟨⟨Z596,Z3309,Z596,Z596⟩,⟨Z1207,Z3966,Z1207,Z1207⟩,Z1775,Z2623⟩,⟨⟨Z760,Z3509,Z760,Z760⟩,⟨Z1384,Z4033,Z1384,Z1384⟩,(R u37 (R u7 Z1974 7) 37),Z2735⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2881,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z958,Z3783,Z958,Z958⟩,⟨(R Z1530 u126 126),Z4129,(R Z1530 u126 126),(R Z1530 u126 126)⟩,Z2331⟩,⟨⟨Z490,(R (R Z3234 u59 59) u61 61),Z490,Z490⟩,⟨(R u70 Z1095 70),Z3914,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1624,Z2464⟩,⟨⟨(R u6 Z638 6),Z3331,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1269,Z3982,Z1269,Z1269⟩,Z1817,Z2651⟩,⟨⟨(R u1 Z798 1),Z3568,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1407,Z4050,Z1407,Z1407⟩,Z2023,Z2765⟩⟩,⟨⟨⟨(R u71 Z309 71),Z2904,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z986,Z3827,Z986,Z986⟩,⟨Z1547,(R Z4145 u126 126),Z1547,Z1547⟩,Z2383⟩,⟨⟨Z526,(R Z3260 u123 123),Z526,Z526⟩,⟨(R u7 Z1130 7),Z3932,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u37 (R u1 Z1647 1) 37),(R u121 Z2525 121)⟩,⟨⟨(R u70 Z679 70),Z3388,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1322,Z4000,Z1322,Z1322⟩,(R Z1849 u108 108),Z2674⟩,⟨⟨Z856,Z3614,Z856,Z856⟩,⟨Z1425,Z4068,Z1425,Z1425⟩,Z2062,Z2806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2811,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z872,Z3619,Z872,Z872⟩,⟨Z1431,Z4073,Z1431,Z1431⟩,(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2910,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z995,Z3832,Z995,Z995⟩,⟨Z1555,Z4150,Z1555,Z1555⟩,Z2388⟩,⟨⟨Z534,Z3266,Z534,Z534⟩,⟨(R u71 Z1146 71),Z3937,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R (R Z1687 u101 101) u105 105),Z2537⟩,⟨⟨(R u7 Z694 7),Z3412,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R (R Z1345 u25 25) u59 59),Z4005,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u37 Z1866 37),Z2679⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2837,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z899,Z3665,Z899,Z899⟩,⟨Z1477,Z4090,Z1477,Z1477⟩,(R (R Z2221 u108 108) u123 123)⟩,⟨⟨(R u65 Z399 65),(R u58 Z3067 58),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1037,Z3878,Z1037,Z1037⟩,⟨Z1578,Z4166,Z1578,Z1578⟩,Z2415⟩,⟨⟨Z567,Z3282,Z567,Z567⟩,⟨Z1184,Z3953,Z1184,Z1184⟩,Z1749,(R Z2591 u122 122)⟩,⟨⟨(R u71 Z730 71),Z3470,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R Z1373 u123 123),Z4022,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u70 Z1949 70),Z2697⟩⟩,⟨⟨⟨Z187,Z2857,Z187,Z187⟩,⟨Z937,Z3756,Z937,Z937⟩,⟨Z1497,Z4108,Z1497,Z1497⟩,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨(R u106 Z460 106),(R u58 Z3169 58),(R u106 Z460 106),(R u106 Z460 106)⟩,⟨(R u6 Z1069 6),Z3903,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1611,Z2435⟩,⟨⟨Z613,(R Z3314 u126 126),Z613,Z613⟩,⟨Z1215,Z3971,Z1215,Z1215⟩,Z1784,Z2636⟩,⟨⟨Z775,Z3517,Z775,Z775⟩,⟨Z1389,Z4039,Z1389,Z1389⟩,(R u71 Z1993 71),(R Z2751 u101 101)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2886,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z973,Z3791,Z973,Z973⟩,⟨Z1535,Z4134,Z1535,Z1535⟩,Z2345⟩,⟨⟨Z506,Z3240,Z506,Z506⟩,⟨(R u70 Z1103 70),Z3921,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1629,Z2477⟩,⟨⟨(R u6 Z650 6),Z3341,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1298,Z3987,Z1298,Z1298⟩,Z1824,Z2656⟩,⟨⟨(R u65 Z826 65),Z3578,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1412,Z4056,Z1412,Z1412⟩,Z2035,Z2782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2815,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z878,Z3641,Z878,Z878⟩,⟨(R (R Z1454 u25 25) u61 61),Z4077,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,Z2177⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u121 Z2943 121),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1001,Z3860,Z1001,Z1001⟩,⟨Z1563,Z4154,Z1563,Z1563⟩,Z2394⟩,⟨⟨Z548,Z3270,Z548,Z548⟩,⟨(R u71 Z1153 71),Z3941,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1718 u42 42),(R Z2564 u49 49)⟩,⟨⟨(R u7 Z703 7),Z3425,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1349,Z4009,Z1349,Z1349⟩,Z1905,Z2684⟩⟩,⟨⟨⟨Z88,Z2841,Z88,Z88⟩,⟨Z905,Z3696,Z905,Z905⟩,⟨Z1481,Z4095,Z1481,Z1481⟩,Z2230⟩,⟨⟨(R u65 Z411 65),(R (R (R Z3099 u108 108) u122 122) u123 123),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1045,Z3882,Z1045,Z1045⟩,Z1583,Z2420⟩,⟨⟨(R Z577 u108 108),Z3296,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨Z1191,Z3959,Z1191,Z1191⟩,Z1760,Z2613⟩,⟨⟨Z745,Z3488,Z745,Z745⟩,⟨Z1377,Z4026,Z1377,Z1377⟩,Z1958,(R u37 Z2703 37)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2861,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z947,Z3761,Z947,Z947⟩,⟨Z1509,Z4112,Z1509,Z1509⟩,Z2318⟩,⟨⟨Z474,(R u58 Z3176 58),Z474,Z474⟩,⟨(R u6 Z1076 6),Z3907,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1617,Z2453⟩,⟨⟨Z622,Z3319,Z622,Z622⟩,⟨(R u121 Z1252 121),(R Z3975 u126 126),(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1795,(R Z2644 u123 123)⟩,⟨⟨Z784,Z3539,Z784,Z784⟩,⟨Z1394,Z4043,Z1394,Z1394⟩,(R u71 Z2004 71),Z2755⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2892,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z977,Z3805,Z977,Z977⟩,⟨Z1539,(R Z4138 u126 126),Z1539,Z1539⟩,Z2359⟩,⟨⟨Z513,Z3247,Z513,Z513⟩,⟨(R u7 Z1116 7),Z3925,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1635,Z2485⟩,⟨⟨(R u70 Z667 70),Z3375,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1309,Z3991,Z1309,Z1309⟩,Z1831,Z2660⟩,⟨⟨(R u65 Z834 65),Z3593,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1416,Z4060,Z1416,Z1416⟩,Z2048,Z2791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2821,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z886,Z3652,Z886,Z886⟩,⟨Z1458,Z4082,Z1458,Z1458⟩,(R (R Z2193 u41 41) u59 59)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u58 (R u57 Z2950 57) 58),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1013,Z3864,Z1013,Z1013⟩,⟨Z1567,Z4158,Z1567,Z1567⟩,Z2399⟩,⟨⟨Z552,Z3274,Z552,Z552⟩,⟨Z1163,Z3945,Z1163,Z1163⟩,(R u106 Z1727 106),Z2573⟩,⟨⟨(R u71 Z714 71),Z3436,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1354,Z4013,Z1354,Z1354⟩,(R u37 (R u6 Z1915 6) 37),Z2688⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2846,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z921,Z3721,Z921,Z921⟩,⟨Z1485,Z4099,Z1485,Z1485⟩,Z2240⟩,⟨⟨(R Z446 u42 42),(R (R Z3104 u108 108) u122 122),(R Z446 u42 42),(R Z446 u42 42)⟩,⟨(R Z1054 u69 69),Z3886,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1587,Z2425⟩,⟨⟨Z581,Z3300,Z581,Z581⟩,⟨Z1200,Z3963,Z1200,Z1200⟩,Z1772,(R Z2619 u59 59)⟩,⟨⟨Z752,Z3501,Z752,Z752⟩,⟨Z1381,(R Z4030 u126 126),Z1381,Z1381⟩,(R u7 Z1968 7),(R (R Z2722 u49 49) u61 61)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2875,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z954,Z3775,Z954,Z954⟩,⟨Z1518,Z4126,Z1518,Z1518⟩,(R (R Z2327 u101 101) u105 105)⟩,⟨⟨Z480,Z3211,Z480,Z480⟩,⟨(R u70 Z1089 70),Z3911,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1621,Z2460⟩,⟨⟨(R Z630 u69 69),Z3325,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u121 Z1260 121),Z3979,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1799,Z2648⟩,⟨⟨Z790,Z3550,Z790,Z790⟩,⟨Z1404,Z4047,Z1404,Z1404⟩,Z2017,Z2761⟩⟩,⟨⟨⟨(R u71 Z302 71),Z2899,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z981,Z3824,Z981,Z981⟩,⟨Z1544,Z4142,Z1544,Z1544⟩,(R u106 Z2368 106)⟩,⟨⟨Z522,Z3257,Z522,Z522⟩,⟨(R u7 Z1124 7),Z3929,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1639,(R u121 Z2519 121)⟩,⟨⟨(R u70 Z674 70),Z3384,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1319 u122 122),Z3997,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R Z1846 u108 108),Z2665⟩,⟨⟨Z845,Z3610,Z845,Z845⟩,⟨Z1421,Z4064,Z1421,Z1421⟩,Z2059,(R Z2803 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2833,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z895,Z3658,Z895,Z895⟩,⟨Z1468,Z4086,Z1468,Z1468⟩,Z2214⟩,⟨⟨(R u1 Z373 1),Z3052,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1031,Z3874,Z1031,Z1031⟩,⟨Z1572,Z4162,Z1572,Z1572⟩,Z2411⟩,⟨⟨Z556,Z3278,Z556,Z556⟩,⟨Z1174,Z3949,Z1174,Z1174⟩,(R u106 Z1736 106),Z2583⟩,⟨⟨(R u71 Z723 71),Z3462,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1365,Z4017,Z1365,Z1365⟩,(R u6 Z1924 6),Z2693⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2853,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z929,Z3735,Z929,Z929⟩,⟨Z1492,Z4104,Z1492,Z1492⟩,Z2276⟩,⟨⟨Z453,(R u121 Z3148 121),Z453,Z453⟩,⟨(R u6 Z1060 6),Z3899,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1601,Z2431⟩,⟨⟨Z599,Z3310,Z599,Z599⟩,⟨Z1210,Z3967,Z1210,Z1210⟩,Z1777,Z2624⟩,⟨⟨Z761,Z3510,Z761,Z761⟩,⟨Z1385,Z4034,Z1385,Z1385⟩,(R u7 Z1976 7),(R Z2747 u101 101)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2882,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z959,Z3784,Z959,Z959⟩,⟨(R Z1531 u126 126),(R Z4130 u126 126),(R Z1531 u126 126),(R Z1531 u126 126)⟩,Z2332⟩,⟨⟨Z493,(R Z3235 u61 61),Z493,Z493⟩,⟨(R u70 Z1097 70),Z3915,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1625,Z2465⟩,⟨⟨(R u6 Z641 6),Z3333,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1286,Z3983,Z1286,Z1286⟩,Z1820,Z2652⟩,⟨⟨(R u1 Z804 1),Z3572,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1408,Z4051,Z1408,Z1408⟩,Z2025,Z2766⟩⟩,⟨⟨⟨(R u71 Z310 71),Z2906,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z987,Z3828,Z987,Z987⟩,⟨Z1549,Z4146,Z1549,Z1549⟩,Z2384⟩,⟨⟨Z527,(R Z3262 u123 123),Z527,Z527⟩,⟨Z1132,Z3933,Z1132,Z1132⟩,(R u37 (R u1 Z1653 1) 37),(R u121 Z2528 121)⟩,⟨⟨Z682,Z3390,Z682,Z682⟩,⟨Z1330,Z4001,Z1330,Z1330⟩,(R Z1850 u108 108),Z2675⟩,⟨⟨Z858,Z3615,Z858,Z858⟩,⟨Z1426,Z4069,Z1426,Z1426⟩,Z2063,Z2807⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2812,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z873,Z3620,Z873,Z873⟩,⟨(R (R Z1450 u25 25) u61 61),Z4074,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,(R (R u106 (R Z2168 u105 105) 106) u122 122)⟩,⟨⟨Z315,Z2911,Z315,Z315⟩,⟨Z998,Z3854,Z998,Z998⟩,⟨Z1559,(R Z4151 u126 126),Z1559,Z1559⟩,Z2390⟩,⟨⟨Z536,Z3267,Z536,Z536⟩,⟨(R u71 Z1148 71),Z3938,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1693,Z2541⟩,⟨⟨(R u7 Z695 7),Z3413,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R (R Z1346 u25 25) u59 59),Z4006,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u37 Z1869 37),Z2680⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2838,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z900,Z3670,Z900,Z900⟩,⟨Z1478,Z4092,Z1478,Z1478⟩,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R u65 Z402 65),(R u58 Z3068 58),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1039,Z3879,Z1039,Z1039⟩,⟨Z1579,(R Z4167 u126 126),Z1579,Z1579⟩,Z2416⟩,⟨⟨Z574,Z3283,Z574,Z574⟩,⟨Z1186,Z3954,Z1186,Z1186⟩,Z1751,(R Z2592 u122 122)⟩,⟨⟨(R u71 Z732 71),Z3472,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R Z1374 u123 123),Z4023,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u70 Z1950 70),Z2698⟩⟩,⟨⟨⟨Z188,Z2858,Z188,Z188⟩,⟨Z939,Z3758,Z939,Z939⟩,⟨Z1502,Z4109,Z1502,Z1502⟩,Z2305⟩,⟨⟨(R u106 Z463 106),(R u58 Z3170 58),(R u106 Z463 106),(R u106 Z463 106)⟩,⟨(R u6 Z1071 6),Z3904,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1612,Z2436⟩,⟨⟨Z616,(R Z3316 u126 126),Z616,Z616⟩,⟨(R u121 Z1246 121),Z3972,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1786,Z2639⟩,⟨⟨Z777,Z3519,Z777,Z777⟩,⟨Z1390,Z4040,Z1390,Z1390⟩,(R u71 Z1994 71),(R Z2752 u101 101)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2887,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z974,Z3792,Z974,Z974⟩,⟨Z1536,Z4135,Z1536,Z1536⟩,(R Z2351 u42 42)⟩,⟨⟨Z507,Z3241,Z507,Z507⟩,⟨Z1105,Z3922,Z1105,Z1105⟩,Z1630,(R Z2482 u108 108)⟩,⟨⟨(R u6 Z651 6),Z3353,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1301,Z3988,Z1301,Z1301⟩,Z1825,Z2657⟩,⟨⟨(R u65 Z828 65),Z3579,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1413,Z4057,Z1413,Z1413⟩,Z2042,Z2783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2817,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z880,Z3642,Z880,Z880⟩,⟨Z1455,Z4078,Z1455,Z1455⟩,Z2188⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1002,Z3861,Z1002,Z1002⟩,⟨Z1564,Z4155,Z1564,Z1564⟩,Z2395⟩,⟨⟨Z549,Z3271,Z549,Z549⟩,⟨(R u71 Z1155 71),Z3942,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u106 Z1721 106),Z2568⟩,⟨⟨(R u7 Z704 7),Z3432,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1350,Z4010,Z1350,Z1350⟩,(R u37 (R u6 Z1909 6) 37),Z2685⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2843,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z907,Z3716,Z907,Z907⟩,⟨Z1482,Z4096,Z1482,Z1482⟩,Z2231⟩,⟨⟨(R Z417 u105 105),(R (R Z3100 u122 122) u123 123),(R Z417 u105 105),(R Z417 u105 105)⟩,⟨Z1048,Z3883,Z1048,Z1048⟩,Z1584,Z2421⟩,⟨⟨(R Z578 u108 108),Z3297,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨Z1193,Z3960,Z1193,Z1193⟩,Z1763,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨Z746,Z3489,Z746,Z746⟩,⟨Z1378,Z4027,Z1378,Z1378⟩,(R u37 (R u7 Z1962 7) 37),Z2704⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2863,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z949,Z3762,Z949,Z949⟩,⟨Z1510,Z4123,Z1510,Z1510⟩,(R (R Z2323 u101 101) u105 105)⟩,⟨⟨Z475,(R u58 Z3177 58),Z475,Z475⟩,⟨(R u6 Z1077 6),Z3908,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1618,Z2456⟩,⟨⟨Z625,Z3320,Z625,Z625⟩,⟨(R u121 Z1255 121),(R Z3976 u126 126),(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1796,(R Z2645 u123 123)⟩,⟨⟨Z786,Z3543,Z786,Z786⟩,⟨Z1395,Z4044,Z1395,Z1395⟩,(R Z2005 u101 101),Z2756⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2894,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z978,Z3806,Z978,Z978⟩,⟨Z1540,Z4139,Z1540,Z1540⟩,(R u106 Z2360 106)⟩,⟨⟨Z516,Z3251,Z516,Z516⟩,⟨(R u7 Z1118 7),Z3926,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1636,(R Z2486 u108 108)⟩,⟨⟨(R u70 Z668 70),Z3376,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1312,Z3992,Z1312,Z1312⟩,Z1835,Z2661⟩,⟨⟨(R u65 Z835 65),Z3594,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1417,(R Z4061 u126 126),Z1417,Z1417⟩,Z2049,Z2792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2823,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z889,Z3653,Z889,Z889⟩,⟨Z1460,Z4083,Z1460,Z1460⟩,(R (R Z2194 u41 41) u59 59)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u58 (R u57 Z2951 57) 58),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1019,Z3866,Z1019,Z1019⟩,⟨Z1569,Z4159,Z1569,Z1569⟩,Z2401⟩,⟨⟨Z553,Z3275,Z553,Z553⟩,⟨Z1168,Z3946,Z1168,Z1168⟩,(R u106 Z1730 106),Z2577⟩,⟨⟨(R u71 Z717 71),Z3437,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1356,Z4014,Z1356,Z1356⟩,(R u6 Z1918 6),Z2689⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2847,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z924,Z3722,Z924,Z924⟩,⟨Z1488,(R Z4100 u126 126),Z1488,Z1488⟩,Z2241⟩,⟨⟨(R Z447 u42 42),(R u121 Z3142 121),(R Z447 u42 42),(R Z447 u42 42)⟩,⟨(R Z1055 u69 69),Z3895,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1589,Z2427⟩,⟨⟨Z583,Z3307,Z583,Z583⟩,⟨Z1202,Z3964,Z1202,Z1202⟩,Z1773,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z755,Z3505,Z755,Z755⟩,⟨Z1382,Z4031,Z1382,Z1382⟩,(R u37 (R u7 Z1971 7) 37),Z2728⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2878,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z956,Z3776,Z956,Z956⟩,⟨Z1519,Z4127,Z1519,Z1519⟩,(R (R Z2328 u101 101) u105 105)⟩,⟨⟨Z481,(R (R Z3232 u59 59) u61 61),Z481,Z481⟩,⟨(R u70 Z1091 70),Z3912,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1622,Z2461⟩,⟨⟨Z633,Z3327,Z633,Z633⟩,⟨(R u121 Z1261 121),Z3980,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1804,Z2649⟩,⟨⟨Z792,Z3563,Z792,Z792⟩,⟨Z1405,Z4048,Z1405,Z1405⟩,Z2019,Z2762⟩⟩,⟨⟨⟨(R u71 Z303 71),Z2902,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z982,Z3825,Z982,Z982⟩,⟨Z1545,Z4143,Z1545,Z1545⟩,(R Z2379 u126 126)⟩,⟨⟨Z524,(R Z3258 u123 123),Z524,Z524⟩,⟨(R u7 Z1127 7),Z3930,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1640,(R u121 Z2522 121)⟩,⟨⟨(R u70 Z676 70),Z3385,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1320 u122 122),Z3998,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R Z1847 u108 108),Z2666⟩,⟨⟨Z846,Z3611,Z846,Z846⟩,⟨Z1422,Z4065,Z1422,Z1422⟩,Z2060,(R Z2804 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2834,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z896,Z3660,Z896,Z896⟩,⟨Z1470,Z4087,Z1470,Z1470⟩,(R (R (R Z2217 u105 105) u108 108) u123 123)⟩,⟨⟨(R u1 Z379 1),(R u58 Z3063 58),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1032,Z3875,Z1032,Z1032⟩,⟨Z1573,(R Z4163 u126 126),Z1573,Z1573⟩,Z2412⟩,⟨⟨Z559,Z3279,Z559,Z559⟩,⟨Z1176,Z3950,Z1176,Z1176⟩,Z1742,Z2586⟩,⟨⟨(R u71 Z726 71),Z3463,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R Z1370 u123 123),Z4018,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u70 Z1944 70),Z2694⟩⟩,⟨⟨⟨Z141,Z2854,Z141,Z141⟩,⟨Z931,Z3737,Z931,Z931⟩,⟨Z1493,Z4105,Z1493,Z1493⟩,(R u37 Z2278 37)⟩,⟨⟨(R u106 Z454 106),(R u121 Z3149 121),(R u106 Z454 106),(R u106 Z454 106)⟩,⟨(R u6 Z1063 6),Z3900,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1608,Z2432⟩,⟨⟨Z607,(R Z3311 u126 126),Z607,Z607⟩,⟨Z1212,Z3968,Z1212,Z1212⟩,Z1778,Z2626⟩,⟨⟨Z763,Z3512,Z763,Z763⟩,⟨Z1386,Z4035,Z1386,Z1386⟩,(R u7 Z1977 7),Z2748⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2883,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z960,Z3786,Z960,Z960⟩,⟨(R Z1532 u126 126),Z4131,(R Z1532 u126 126),(R Z1532 u126 126)⟩,Z2333⟩,⟨⟨Z500,(R Z3236 u59 59),Z500,Z500⟩,⟨(R u70 Z1099 70),Z3916,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1626,Z2469⟩,⟨⟨(R u6 Z644 6),Z3335,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u58 Z1289 58),Z3984,(R u58 Z1289 58),(R u58 Z1289 58)⟩,Z1821,Z2653⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3574,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨Z1409,Z4053,Z1409,Z1409⟩,Z2028,Z2768⟩⟩,⟨⟨⟨(R u71 Z311 71),Z2907,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z991,Z3829,Z991,Z991⟩,⟨Z1550,Z4147,Z1550,Z1550⟩,Z2385⟩,⟨⟨Z528,(R Z3263 u123 123),Z528,Z528⟩,⟨(R u71 Z1139 71),Z3934,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u65 Z1670 65),(R u121 Z2529 121)⟩,⟨⟨Z686,Z3401,Z686,Z686⟩,⟨Z1339,Z4002,Z1339,Z1339⟩,(R Z1851 u108 108),Z2676⟩,⟨⟨Z860,Z3616,Z860,Z860⟩,⟨Z1427,Z4070,Z1427,Z1427⟩,(R u106 Z2161 106),Z2808⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2813,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z875,Z3632,Z875,Z875⟩,⟨(R (R Z1451 u25 25) u61 61),(R Z4075 u126 126),(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,(R (R (R u106 Z2169 106) u108 108) u122 122)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u121 Z2939 121),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z999,Z3858,Z999,Z999⟩,⟨Z1561,Z4152,Z1561,Z1561⟩,Z2392⟩,⟨⟨Z537,Z3268,Z537,Z537⟩,⟨(R u71 Z1150 71),Z3939,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1696,(R u58 Z2559 58)⟩,⟨⟨(R u7 Z697 7),Z3415,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R Z1347 u59 59),Z4007,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u37 (R Z1874 u5 5) 37),Z2681⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2839,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z902,Z3689,Z902,Z902⟩,⟨Z1479,Z4093,Z1479,Z1479⟩,Z2228⟩,⟨⟨(R u65 Z405 65),(R Z3077 u59 59),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1041,Z3880,Z1041,Z1041⟩,Z1581,Z2418⟩,⟨⟨(R Z575 u108 108),Z3284,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨Z1187,Z3955,Z1187,Z1187⟩,Z1752,(R Z2593 u122 122)⟩,⟨⟨Z735,Z3477,Z735,Z735⟩,⟨Z1375,Z4024,Z1375,Z1375⟩,(R u70 Z1951 70),Z2699⟩⟩,⟨⟨⟨Z189,Z2859,Z189,Z189⟩,⟨Z942,Z3759,Z942,Z942⟩,⟨Z1506,Z4110,Z1506,Z1506⟩,Z2306⟩,⟨⟨(R u106 Z466 106),(R u58 Z3171 58),(R u106 Z466 106),(R u106 Z466 106)⟩,⟨(R u6 Z1073 6),Z3905,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1613,Z2439⟩,⟨⟨Z618,Z3317,Z618,Z618⟩,⟨(R u121 Z1249 121),Z3973,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1789,(R Z2641 u123 123)⟩,⟨⟨Z778,Z3524,Z778,Z778⟩,⟨Z1392,Z4041,Z1392,Z1392⟩,(R u71 Z2002 71),Z2753⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2890,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z975,Z3801,Z975,Z975⟩,⟨Z1537,Z4136,Z1537,Z1537⟩,(R u106 Z2356 106)⟩,⟨⟨Z510,Z3245,Z510,Z510⟩,⟨Z1110,Z3923,Z1110,Z1110⟩,Z1633,(R Z2483 u108 108)⟩,⟨⟨(R u70 Z661 70),Z3372,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1303,Z3989,Z1303,Z1303⟩,Z1828,Z2658⟩,⟨⟨(R u65 Z830 65),Z3589,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1414,Z4058,Z1414,Z1414⟩,Z2043,Z2785⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2819,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z882,Z3645,Z882,Z882⟩,⟨Z1456,Z4080,Z1456,Z1456⟩,(R (R Z2191 u41 41) u59 59)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u58 (R u57 Z2947 57) 58),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1003,Z3862,Z1003,Z1003⟩,⟨Z1565,(R Z4156 u126 126),Z1565,Z1565⟩,Z2396⟩,⟨⟨Z550,Z3272,Z550,Z550⟩,⟨(R u71 Z1156 71),Z3943,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1722,Z2570⟩,⟨⟨(R u7 Z706 7),Z3433,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1351,(R Z4011 u126 126),Z1351,Z1351⟩,(R u37 (R u6 Z1912 6) 37),Z2686⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2844,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z913,Z3718,Z913,Z913⟩,⟨Z1483,Z4097,Z1483,Z1483⟩,Z2232⟩,⟨⟨Z421,(R (R (R Z3101 u108 108) u122 122) u123 123),Z421,Z421⟩,⟨(R Z1051 u69 69),Z3884,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1585,Z2422⟩,⟨⟨(R Z579 u108 108),Z3298,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨Z1194,Z3961,Z1194,Z1194⟩,Z1768,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨Z749,Z3491,Z749,Z749⟩,⟨Z1379,Z4028,Z1379,Z1379⟩,(R u7 Z1965 7),(R u37 Z2710 37)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2867,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z950,Z3763,Z950,Z950⟩,⟨Z1512,Z4124,Z1512,Z1512⟩,(R (R Z2324 u101 101) u105 105)⟩,⟨⟨Z477,Z3178,Z477,Z477⟩,⟨Z1079,Z3909,Z1079,Z1079⟩,Z1619,Z2458⟩,⟨⟨(R Z627 u69 69),Z3321,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u121 Z1257 121),Z3977,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1797,(R Z2646 u123 123)⟩,⟨⟨Z787,Z3545,Z787,Z787⟩,⟨Z1402,Z4045,Z1402,Z1402⟩,Z2011,Z2757⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2896,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z979,Z3817,Z979,Z979⟩,⟨Z1541,Z4140,Z1541,Z1541⟩,(R u106 Z2362 106)⟩,⟨⟨Z519,Z3252,Z519,Z519⟩,⟨(R u7 Z1120 7),Z3927,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1637,(R Z2487 u108 108)⟩,⟨⟨(R u70 Z670 70),Z3380,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1317 u122 122),Z3995,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1837,Z2663⟩,⟨⟨(R u65 Z837 65),Z3595,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1419,Z4062,Z1419,Z1419⟩,Z2051,(R Z2800 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2830,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z892,Z3654,Z892,Z892⟩,⟨Z1465,Z4084,Z1465,Z1465⟩,(R Z2195 u59 59)⟩,⟨⟨Z368,(R u58 (R u57 Z2953 57) 58),Z368,Z368⟩,⟨Z1022,Z3868,Z1022,Z1022⟩,⟨Z1570,(R Z4160 u126 126),Z1570,Z1570⟩,Z2409⟩,⟨⟨Z554,Z3276,Z554,Z554⟩,⟨Z1170,Z3947,Z1170,Z1170⟩,Z1731,Z2579⟩,⟨⟨(R u71 Z720 71),Z3439,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1359,Z4015,Z1359,Z1359⟩,(R u6 Z1921 6),Z2690⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2849,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z926,Z3724,Z926,Z926⟩,⟨Z1490,Z4101,Z1490,Z1490⟩,Z2242⟩,⟨⟨Z450,(R u121 Z3143 121),Z450,Z450⟩,⟨(R Z1056 u69 69),Z3896,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1590,Z2429⟩,⟨⟨Z590,Z3308,Z590,Z590⟩,⟨Z1204,Z3965,Z1204,Z1204⟩,Z1774,Z2621⟩,⟨⟨Z758,Z3508,Z758,Z758⟩,⟨Z1383,Z4032,Z1383,Z1383⟩,(R u37 (R u7 Z1973 7) 37),Z2730⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2880,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z957,Z3778,Z957,Z957⟩,⟨(R Z1529 u126 126),Z4128,(R Z1529 u126 126),(R Z1529 u126 126)⟩,Z2329⟩,⟨⟨Z484,(R (R Z3233 u59 59) u61 61),Z484,Z484⟩,⟨(R u70 Z1093 70),Z3913,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1623,Z2463⟩,⟨⟨(R u6 Z635 6),Z3328,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1263,Z3981,Z1263,Z1263⟩,Z1806,Z2650⟩,⟨⟨(R u1 Z795 1),Z3564,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1406,Z4049,Z1406,Z1406⟩,Z2022,Z2764⟩⟩,⟨⟨⟨(R u71 Z308 71),Z2903,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z985,Z3826,Z985,Z985⟩,⟨Z1546,Z4144,Z1546,Z1546⟩,Z2382⟩,⟨⟨Z525,(R Z3259 u123 123),Z525,Z525⟩,⟨(R u7 Z1129 7),Z3931,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u1 Z1644 1),(R u121 Z2523 121)⟩,⟨⟨(R u70 Z677 70),Z3386,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1321 u122 122),Z3999,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1848,Z2667⟩,⟨⟨Z847,Z3613,Z847,Z847⟩,⟨Z1423,Z4067,Z1423,Z1423⟩,Z2061,(R Z2805 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2835,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z897,Z3661,Z897,Z897⟩,⟨Z1475,(R Z4088 u126 126),Z1475,Z1475⟩,(R (R (R Z2219 u105 105) u108 108) u123 123)⟩,⟨⟨(R (R Z391 u25 25) u41 41),(R u58 Z3064 58),(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨Z1034,Z3876,Z1034,Z1034⟩,⟨Z1575,Z4164,Z1575,Z1575⟩,Z2413⟩,⟨⟨Z564,Z3280,Z564,Z564⟩,⟨Z1178,Z3951,Z1178,Z1178⟩,Z1746,(R Z2588 u122 122)⟩,⟨⟨(R u71 Z727 71),Z3467,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R Z1371 u123 123),Z4019,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u70 Z1946 70),Z2695⟩⟩,⟨⟨⟨Z161,Z2855,Z161,Z161⟩,⟨Z933,Z3739,Z933,Z933⟩,⟨Z1494,Z4106,Z1494,Z1494⟩,(R u37 Z2285 37)⟩,⟨⟨(R u106 Z457 106),(R u121 Z3150 121),(R u106 Z457 106),(R u106 Z457 106)⟩,⟨(R u6 Z1065 6),Z3901,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1609,Z2433⟩,⟨⟨Z610,(R Z3312 u126 126),Z610,Z610⟩,⟨Z1213,Z3969,Z1213,Z1213⟩,Z1780,Z2627⟩,⟨⟨Z768,Z3514,Z768,Z768⟩,⟨Z1387,Z4036,Z1387,Z1387⟩,(R u7 Z1978 7),(R Z2749 u101 101)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2884,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z964,Z3787,Z964,Z964⟩,⟨(R Z1533 u126 126),Z4132,(R Z1533 u126 126),(R Z1533 u126 126)⟩,Z2339⟩,⟨⟨Z503,(R (R Z3237 u59 59) u61 61),Z503,Z503⟩,⟨(R u70 Z1100 70),Z3919,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1627,Z2471⟩,⟨⟨(R u6 Z647 6),Z3337,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1290 u25 25),Z3985,(R Z1290 u25 25),(R Z1290 u25 25)⟩,Z1822,Z2654⟩,⟨⟨(R u65 Z821 65),Z3575,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1410,Z4054,Z1410,Z1410⟩,Z2033,Z2776⟩⟩,⟨⟨⟨(R u71 Z312 71),Z2908,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z992,Z3830,Z992,Z992⟩,⟨Z1552,Z4148,Z1552,Z1552⟩,Z2386⟩,⟨⟨Z532,Z3264,Z532,Z532⟩,⟨(R u71 Z1142 71),(R Z3935 u126 126),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u65 Z1676 65),(R u121 Z2531 121)⟩,⟨⟨(R u7 Z688 7),Z3403,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1343 u25 25),Z4003,(R Z1343 u25 25),(R Z1343 u25 25)⟩,(R u37 Z1857 37),Z2677⟩,⟨⟨Z868,Z3617,Z868,Z868⟩,⟨Z1428,Z4071,Z1428,Z1428⟩,(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u122 122),Z2809⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1544199 ok1544199)
