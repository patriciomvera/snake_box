import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2448729 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3244301) (lf 286739) (lf 286739)) (node (lf 10994520702001000833058) (lf 126458199326806) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115691421881) (lf 13134568226422340206660)) (node (node (lf 47832446984211) (lf 3309885) (lf 47832446984211) (lf 47832446984211)) (lf 106114751783085) (lf 4899528773) (lf 136905372803241)) (node (node (lf 12684894365) (lf 3408249) (lf 12684894365) (lf 12684894365)) (lf 66524816023605) (lf 14966972619) (lf 69826572574823)) (node (node (lf 125905692565667) (lf 138550545711156) (lf 125905692565667) (lf 125905692565667)) (lf 106115557187741) (lf 52232909905947) (lf 16712016057))) (node (node (node (lf 147339658756124) (lf 3227927) (lf 147339658756124) (lf 147339658756124)) (node (lf 3020251173) (lf 2031736) (lf 3020251173) (lf 3020251173)) (lf 5570601027) (lf 61029808365607)) (node (node (lf 1253401) (lf 3227975) (lf 1253401) (lf 1253401)) (lf 3959873587) (lf 12175256455500821782594) (lf 131407546245323)) (node (node (lf 10805829787) (lf 3441023) (lf 10805829787) (lf 10805829787)) (lf 106115288703145) (lf 5839167571) (lf 132507192090799)) (node (node (lf 56628540153895) (lf 105565599039546) (lf 56628540153895) (lf 56628540153895)) (lf 9298023808194401697948) (lf 68725718605909) (lf 210015244501054))) (node (node (node (lf 1812127763) (lf 3375401) (lf 1812127763) (lf 1812127763)) (node (lf 12684992677) (lf 138554169589866) (lf 12684992677) (lf 12684992677)) (lf 125907840311491) (lf 57731273498665)) (node (node (lf 50031738707987) (lf 3342687) (lf 50031738707987) (lf 50031738707987)) (lf 103366442524820) (lf 7315497035) (lf 68727060930661)) (node (node (lf 105563922088092) (lf 131951596797976) (lf 105563922088092) (lf 105563922088092)) (lf 11584834534455804051498) (lf 14765695172) (lf 13577312605488510992432)) (node (node (lf 1035923583082487970) (lf 119859653066816) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 69823216672799) (lf 1135028616763637916) (lf 17114800321))) (node (node (node (lf 99516071190675) (lf 3375413) (lf 99516071190675) (lf 99516071190675)) (lf 12819243183) (lf 56630687948871) (lf 132506789404901)) (node (node (lf 1286173) (lf 3309933) (lf 1286173) (lf 1286173)) (lf 12819292327) (lf 8707854109071898132676) (lf 139104127639725)) (node (node (lf 1351717) (lf 136350717116456) (lf 1351717) (lf 1351717)) (lf 33539064504365) (lf 122609976533143) (lf 203416228479026)) (node (node (lf 101716705222823) (lf 136352864600136) (lf 101716705222823) (lf 101716705222823)) (lf 140200551866527) (lf 1004422578034032798) (lf 3227907)))) (node (node (node (node (lf 1335443) (lf 3162383) (lf 1335443) (lf 1335443)) (node (lf 102815948431523) (lf 138552827412566) (lf 102815948431523) (lf 102815948431523)) (lf 12953575609) (lf 13134568226422339960868)) (node (node (lf 87421443301523) (lf 3350935) (lf 87421443301523) (lf 87421443301523)) (lf 132504104607919) (lf 114912455614601) (lf 9150666052579048063144)) (node (node (lf 14832607389) (lf 3539321) (lf 14832607389) (lf 14832607389)) (lf 35737953443865) (lf 16040845519) (lf 69826572574767)) (node (node (lf 125906229469349) (lf 109963377180726) (lf 125906229469349) (lf 125906229469349)) (lf 139100906021045) (lf 12765570287405265141786) (lf 208915598770236))) (node (node (node (lf 13691617436) (lf 3244315) (lf 13691617436) (lf 13691617436)) (node (lf 4094042157) (lf 128658162139236) (lf 4094042157) (lf 4094042157)) (lf 13624713411) (lf 13208337187768711561254)) (node (node (lf 101715094462613) (lf 3293515) (lf 101715094462613) (lf 101715094462613)) (lf 92484965266054652776169490) (lf 120410282221763) (lf 130857723322538)) (node (node (lf 10671579287) (lf 98966247473176) (lf 10671579287) (lf 10671579287)) (lf 136901614280873) (lf 6107619411) (lf 140203907735759)) (node (node (lf 10846928735012546469922) (lf 119859250413626) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 1564735) (lf 68725718556701) (lf 2089199))) (node (node (node (lf 10134659219) (lf 3162411) (lf 10134659219) (lf 10134659219)) (node (lf 3288719403) (lf 139654083887216) (lf 3288719403) (lf 3288719403)) (lf 125908377215173) (lf 66527500755017)) (node (node (lf 120407194837147) (lf 3424613) (lf 120407194837147) (lf 120407194837147)) (lf 1499191) (lf 7315497029) (lf 68726792429645)) (node (node (lf 2617548835) (lf 98967321215016) (lf 2617548835) (lf 2617548835)) (lf 105016045559979) (lf 120960574849172) (lf 132507192074417)) (node (node (lf 1384489) (lf 128655746220096) (lf 1384489) (lf 1384489)) (lf 106115691405487) (lf 69825364451407) (lf 16980517057))) (node (node (node (lf 117110136283283) (lf 3522869) (lf 117110136283283) (lf 117110136283283)) (lf 12819226791) (lf 127007083520195) (lf 136905372803303)) (node (node (lf 6241361947) (lf 3375473) (lf 6241361947) (lf 6241361947)) (lf 35737953558581) (lf 6376005711) (lf 139104396091597)) (node (node (lf 55528894275619) (lf 102266661453876) (lf 55528894275619) (lf 55528894275619)) (lf 68723570860061) (lf 8120885333) (lf 2039991)) (node (node (lf 128105521160357) (lf 119860995244116) (lf 128105521160357) (lf 128105521160357)) (lf 9371810785588751548590) (lf 6913040483) (lf 3350935)))) (node (node (node (node (lf 40134926082057) (lf 3293455) (lf 40134926082057) (lf 40134926082057)) (node (lf 129204361715875) (lf 126458467762266) (lf 129204361715875) (lf 129204361715875)) (lf 12953559225) (lf 130307497435301)) (node (node (lf 118208171548823) (lf 3522881) (lf 118208171548823) (lf 118208171548823)) (lf 132504104607913) (lf 128106595131529) (lf 1925227)) (node (node (lf 4228128799) (lf 3391869) (lf 4228128799) (lf 4228128799)) (lf 94300641436780481776779288) (lf 62127843418185) (lf 69826438324303)) (node (node (lf 1026919682362613922) (lf 1490998) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 106115557138589) (lf 122610245001371) (lf 16980484317))) (node (node (node (lf 1433759) (lf 3359011) (lf 1433759) (lf 1433759)) (node (lf 7315365933) (lf 139653278580836) (lf 7315365933) (lf 7315365933)) (lf 55531042021443) (lf 15638257831)) (node (node (lf 6789122479188201341064) (lf 3277139) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 33538661834789) (lf 129206509461699) (lf 1941613)) (node (node (lf 14966579351) (lf 109961363914776) (lf 14966579351) (lf 14966579351)) (lf 136901614182553) (lf 102157552558725185994768402) (lf 131407411994799)) (node (node (lf 127004935774371) (lf 128655343566906) (lf 127004935774371) (lf 127004935774371)) (lf 69823350956079) (lf 121510733455517) (lf 17114718399))) (node (node (node (lf 1220629) (lf 3309867) (lf 1220629) (lf 1220629)) (lf 3154468903) (lf 1026937276696404162) (lf 62129454227529)) (node (node (lf 102815008776339) (lf 3408231) (lf 102815008776339) (lf 102815008776339)) (lf 11437233557518980268054) (lf 14832738507) (lf 132507057873125)) (node (node (lf 2886000675) (lf 109962437656616) (lf 2886000675) (lf 2886000675)) (lf 104466222637226) (lf 6376054855) (lf 16175177905)) (node (node (lf 31339370061861) (lf 139650862661696) (lf 31339370061861) (lf 31339370061861)) (lf 106115691372703) (lf 12913148743045081579550) (lf 139654890193088))) (node (node (node (lf 117110136348821) (lf 3473719) (lf 117110136348821) (lf 117110136348821)) (lf 1450033) (lf 118211393151171) (lf 128108608430249)) (node (node (lf 4093878293) (lf 3482023) (lf 4093878293) (lf 4093878293)) (lf 35737953558569) (lf 6375989319) (lf 9298240007368016167116)) (node (node (lf 55528894341157) (lf 117659824472116) (lf 55528894341157) (lf 55528894341157)) (lf 68723839311917) (lf 8120885273) (lf 1892567)) (node (node (lf 8560118009301034123428) (lf 128657088397396) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9371806279240076607646) (lf 7181492323) (lf 3547567)))) (node (node (node (node (lf 13423018121) (lf 3195157) (lf 13423018121) (lf 13423018121)) (node (lf 1053937981860438178) (lf 1867876) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 7121298999747529801888) (lf 129757741613220)) (node (node (lf 819742003801809042) (lf 3293509) (lf 819742003801809042) (lf 819742003801809042)) (lf 3691421747) (lf 1044945627757707400) (lf 13355938164705535475786)) (node (node (lf 6375596059) (lf 3539325) (lf 6375596059) (lf 6375596059)) (lf 106115288719529) (lf 132505178579145) (lf 110620845065368920025317422)) (node (node (lf 30239321546787) (lf 131953610063926) (lf 30239321546787) (lf 30239321546787)) (lf 139100905971885) (lf 999920078253801626) (lf 2089087))) (node (node (node (lf 1204243) (lf 3309861) (lf 1204243) (lf 1204243)) (node (lf 15906218155) (lf 138553901154406) (lf 15906218155) (lf 15906218155)) (lf 112713432342723) (lf 1908841)) (node (node (lf 828750302635278472) (lf 3178845) (lf 828750302635278472) (lf 828750302635278472)) (lf 11363464594523139899412) (lf 1053955576194228418) (lf 59930565189709)) (node (node (lf 1297054836638056472) (lf 1245208) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 1531963) (lf 6241820741) (lf 9372026984762366017710)) (node (node (lf 100617059360931) (lf 139650460008506) (lf 100617059360931) (lf 100617059360931)) (lf 69823216705591) (lf 139103053717661) (lf 17114833145))) (node (node (node (lf 46732801155093) (lf 3260721) (lf 46732801155093) (lf 46732801155093)) (lf 7449468967) (lf 56629748359235) (lf 66528037642313)) (node (node (lf 837756402579759250) (lf 3391851) (lf 837756402579759250) (lf 837756402579759250)) (lf 12819308727) (lf 15906513101) (lf 139104127639781)) (node (node (lf 11208532131) (lf 125355600674856) (lf 11208532131) (lf 11208532131)) (lf 104466155389082) (lf 47834326425623) (lf 8892402629997261095088)) (node (node (lf 89464347826477860678582280) (lf 125357748158536) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 105015911309487) (lf 140202699612367) (lf 3162371))) (node (node (node (lf 1237015) (lf 3440955) (lf 1237015) (lf 1237015)) (lf 11216124826914795126824) (lf 1035945575865450695) (lf 136904835899593)) (node (node (lf 10537361557) (lf 3473779) (lf 10537361557) (lf 10537361557)) (lf 66524279136297) (lf 14027448519) (lf 9298240007367613317292)) (node (node (lf 95119098552483) (lf 126455917625396) (lf 95119098552483) (lf 95119098552483)) (lf 95507501207548606221221916) (lf 1794139) (lf 2039929)) (node (node (lf 8560118009301034107016) (lf 139652204838996) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 11806208975238779568176) (lf 106993846205060452603936802) (lf 3227913))))) (node (node (node (node (node (lf 548883) (lf 3260685) (lf 548883) (lf 548883)) (node (lf 10994736874783114616866) (lf 128657222615126) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115691421857) (lf 13134568226422340206628)) (node (node (lf 47832447049751) (lf 3162431) (lf 47832447049751) (lf 47832447049751)) (lf 132503030849709) (lf 5436416071) (lf 132506789159081)) (node (node (lf 14832378013) (lf 3424633) (lf 14832378013) (lf 14832378013)) (lf 31339638497305) (lf 16040714443) (lf 62129856897103)) (node (node (lf 125906229436579) (lf 139650057355316) (lf 125906229436579) (lf 125906229436579)) (lf 139101174472891) (lf 12765570287955625001034) (lf 16712016057))) (node (node (node (lf 1417373) (lf 3277079) (lf 1417373) (lf 1417373)) (node (lf 4094009387) (lf 2064508) (lf 4094009387) (lf 4094009387)) (lf 5033746499) (lf 56631493189671)) (node (node (lf 3825410069) (lf 3342663) (lf 3825410069) (lf 3825410069)) (lf 3691405347) (lf 12175328513094859710530) (lf 130307900137643)) (node (node (lf 10805829783) (lf 3473791) (lf 10805829783) (lf 10805829783)) (lf 106115288703129) (lf 6107603027) (lf 140203907735783)) (node (node (lf 56628003266595) (lf 109963645616186) (lf 56628003266595) (lf 56628003266595)) (lf 9298023808194401632412) (lf 68725718605901) (lf 1720444884026638398))) (node (node (node (lf 5570224147) (lf 3408169) (lf 5570224147) (lf 5570224147)) (node (lf 15906218149) (lf 139653681234026) (lf 15906218149) (lf 15906218149)) (lf 125908377182403) (lf 66528037642343)) (node (node (lf 10404368998033204142098) (lf 3260771) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101167217803412) (lf 5436448837) (lf 62129722662989)) (node (node (lf 105563922088088) (lf 136349643374616) (lf 105563922088088) (lf 105563922088088)) (lf 11584834534455804051482) (lf 120960574849172) (lf 13577312605488242360368)) (node (node (lf 1035927981128999074) (lf 1572928) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 96111964126363120197550110) (lf 1135028616360984732) (lf 17114734785))) (node (node (node (lf 117108257235091) (lf 3391797) (lf 117108257235091) (lf 117108257235091)) (lf 11745452199) (lf 12027664488512367419458) (lf 136904835916005)) (node (node (lf 2214830107) (lf 3342701) (lf 2214830107) (lf 2214830107)) (lf 12819292311) (lf 1695823) (lf 139104396091621)) (node (node (lf 24741763391523) (lf 138549740404776) (lf 24741763391523) (lf 24741763391523)) (lf 33539064504349) (lf 14967038103) (lf 2089209)) (node (node (lf 128104984289447) (lf 138551887888456) (lf 128104984289447) (lf 128104984289447)) (lf 140200551833775) (lf 1144036915530088606) (lf 3260675)))) (node (node (node (node (lf 1597587) (lf 3211535) (lf 1597587) (lf 1597587)) (node (lf 129204227498147) (lf 139652339056726) (lf 129204227498147) (lf 129204227498147)) (lf 106115691323553) (lf 130307766132933)) (node (node (lf 100615582834835) (lf 3375425) (lf 100615582834835) (lf 100615582834835)) (lf 106114751766697) (lf 128106595147913) (lf 9150634525732254580904)) (node (node (lf 8117414157133615939732) (lf 3187075) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 66524816023593) (lf 8781650092566125297862) (lf 69826438324327)) (node (node (lf 125906229502117) (lf 116560447045686) (lf 125906229502117) (lf 125906229502117)) (lf 139100906021037) (lf 122610379350219) (lf 208915598639164))) (node (node (node (lf 385055) (lf 3277083) (lf 385055) (lf 385055)) (node (lf 7315267629) (lf 131956697071716) (lf 7315267629) (lf 7315267629)) (lf 13624729795) (lf 13208364209916567142438)) (node (node (lf 88520954929289) (lf 3342667) (lf 88520954929289) (lf 88520954929289)) (lf 1482805) (lf 129206375243971) (lf 1071986469458493610)) (node (node (lf 12819095707) (lf 100065759117336) (lf 12819095707) (lf 12819095707)) (lf 136901614280857) (lf 5839151123) (lf 140203907735727)) (node (node (lf 10847144907794660253730) (lf 1523770) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 35738356244535) (lf 12839352759550854397980) (lf 2089183))) (node (node (node (lf 10403094675) (lf 3195179) (lf 10403094675) (lf 10403094675)) (node (lf 3288719399) (lf 138555109113976) (lf 3288719399) (lf 3288719399)) (lf 125908377247941) (lf 66527500754985)) (node (node (lf 102814874558611) (lf 3457381) (lf 102814874558611) (lf 102814874558611)) (lf 34638441930791) (lf 7315628109) (lf 68726792429613)) (node (node (lf 2885984291) (lf 100066832859176) (lf 2885984291) (lf 2885984291)) (lf 105016045559963) (lf 120960574849172) (lf 16175194321)) (node (node (lf 26940786663461) (lf 131954281152576) (lf 26940786663461) (lf 26940786663461)) (lf 106115691405471) (lf 69825364451359) (lf 16712081601))) (node (node (node (lf 99516339658901) (lf 3359031) (lf 99516339658901) (lf 99516339658901)) (lf 16040452263) (lf 118211393167559) (lf 132506789404873)) (node (node (lf 2214830101) (lf 3408241) (lf 2214830101) (lf 2214830101)) (lf 31339772813353) (lf 7449747535) (lf 139104396091565)) (node (node (lf 29140078370853) (lf 105565196386356) (lf 29140078370853) (lf 29140078370853)) (lf 35738221977645) (lf 5839167513) (lf 2089191)) (node (node (lf 128104447385737) (lf 1736788) (lf 128104447385737) (lf 128104447385737)) (lf 9371810785588751548574) (lf 7181475939) (lf 3416479)))) (node (node (node (node (lf 145140366901257) (lf 3326223) (lf 145140366901257) (lf 145140366901257)) (node (lf 129205167055019) (lf 136354072559706) (lf 129205167055019) (lf 129205167055019)) (lf 12953559217) (lf 129757943210180)) (node (node (lf 118209782161559) (lf 3547567) (lf 118209782161559) (lf 118209782161559)) (lf 1080961229026328744) (lf 1044949476249747652) (lf 61030211084331)) (node (node (lf 6375612447) (lf 3416479) (lf 6375612447) (lf 6375612447)) (lf 106115288719541) (lf 1513254010252525640) (lf 69826438324271)) (node (node (lf 1026919682631049378) (lf 125356540198966) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 139101174472885) (lf 122060556427466) (lf 16980484285))) (node (node (node (lf 1695903) (lf 3178789) (lf 1695903) (lf 1695903)) (node (lf 11879686315) (lf 128658296356966) (lf 11879686315) (lf 11879686315)) (lf 55530505183301) (lf 128108608413863)) (node (node (lf 720660063086346376) (lf 3359063) (lf 720660063086346376) (lf 720660063086346376)) (lf 11363464596172608782372) (lf 129207314800843) (lf 62129722712165)) (node (node (lf 14966841503) (lf 116558433779736) (lf 14966841503) (lf 14966841503)) (lf 9150449853405433594024) (lf 1744981) (lf 140203773485263)) (node (node (lf 100617059377319) (lf 131953878499386) (lf 100617059377319) (lf 100617059377319)) (lf 69823350956063) (lf 139103053766861) (lf 17114587327))) (node (node (node (lf 29138736029715) (lf 3326251) (lf 29138736029715) (lf 29138736029715)) (lf 4228243499) (lf 1026937276964839618) (lf 62129454227497)) (node (node (lf 120407194820755) (lf 3424615) (lf 120407194820755) (lf 120407194820755)) (lf 11437260579666835849238) (lf 15906480331) (lf 139104396091627)) (node (node (lf 3422871587) (lf 116559507521576) (lf 3422871587) (lf 3422871587)) (lf 104466222637210) (lf 6376054807) (lf 16175145169)) (node (node (lf 57727649128485) (lf 117661166649416) (lf 57727649128485) (lf 57727649128485)) (lf 140200686117047) (lf 122610245099727) (lf 139654890127552))) (node (node (node (lf 810733705035423890) (lf 3211577) (lf 810733705035423890) (lf 810733705035423890)) (lf 62125695672361) (lf 963883583378350274) (lf 136905372803301)) (node (node (lf 6241361941) (lf 3359091) (lf 6241361941) (lf 6241361941)) (lf 35737953558553) (lf 7449731143) (lf 9298240007368016167084)) (node (node (lf 10773132750418941878306) (lf 119858847760436) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 68723839311901) (lf 8120868937) (lf 1892535)) (node (node (lf 8560081976655523119240) (lf 131955623329876) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1581121) (lf 6913024067) (lf 3383707)))) (node (node (node (node (lf 13423149193) (lf 3227925) (lf 13423149193) (lf 13423149193)) (node (lf 1053944579064430763) (lf 1884262) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1597507) (lf 1062977070777794724)) (node (node (lf 963857191877664914) (lf 3342661) (lf 963857191877664914) (lf 963857191877664914)) (lf 3959857203) (lf 1044949476249747592) (lf 13355938164705535475754)) (node (node (lf 4228112407) (lf 3359103) (lf 4228112407) (lf 4228112407)) (lf 106115288719513) (lf 114912791199944) (lf 132507192090855)) (node (node (lf 56627600613411) (lf 136351656640566) (lf 56627600613411) (lf 56627600613411)) (lf 139100905971869) (lf 120960977551514) (lf 69826438225983))) (node (node (node (lf 1543675923) (lf 3162407) (lf 1543675923) (lf 1543675923)) (node (lf 11879686309) (lf 139653412798566) (lf 11879686309) (lf 11879686309)) (lf 117111478853827) (lf 62129454243941)) (node (node (lf 828750302635262088) (lf 3277149) (lf 828750302635262088) (lf 828750302635262088)) (lf 11363464596172608667668) (lf 1053962173398221003) (lf 59930565189677)) (node (node (lf 106113677910169) (lf 125354526933016) (lf 106113677910169) (lf 106113677910169)) (lf 34638710399019) (lf 6241820693) (lf 9372026984762097385646)) (node (node (lf 127005338427555) (lf 109964048269376) (lf 127005338427555) (lf 127005338427555)) (lf 69823216705583) (lf 1135028616763703500) (lf 17114833137))) (node (node (node (lf 46732801187861) (lf 3309873) (lf 46732801187861) (lf 46732801187861)) (lf 7449600047) (lf 56630151028807) (lf 66528037642281)) (node (node (lf 981871590655615122) (lf 3441003) (lf 981871590655615122) (lf 981871590655615122)) (lf 12416639143) (lf 14832738501) (lf 130307900350669)) (node (node (lf 11476967587) (lf 126455112319016) (lf 11476967587) (lf 11476967587)) (lf 1548349) (lf 52232641372183) (lf 811091)) (node (node (lf 89464347826477860678565896) (lf 126457259802696) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 105015911309471) (lf 140202699612319) (lf 3187075))) (node (node (node (lf 30238247673875) (lf 3522875) (lf 30238247673875) (lf 30238247673875)) (lf 11216124835161333678124) (lf 1035945575865442498) (lf 136904835899561)) (node (node (lf 12684861595) (lf 3539315) (lf 12684861595) (lf 12684861595)) (lf 66524279136281) (lf 14966989007) (lf 1957999)) (node (node (lf 99517145063587) (lf 128654940913716) (lf 99517145063587) (lf 99517145063587)) (lf 95509714830349899919622172) (lf 52233044189259) (lf 206716307046456)) (node (node (lf 1400875) (lf 119861129461846) (lf 1400875) (lf 1400875)) (lf 11806208975238779568160) (lf 1876069) (lf 3260681))))) (node (node (node (node (node (lf 548899) (lf 3293453) (lf 548899) (lf 548899)) (node (lf 102816082665643) (lf 131955757547606) (lf 102816082665643) (lf 102816082665643)) (lf 12953575613) (lf 13134550210374361710628)) (node (node (lf 10256777031044749778962) (lf 3277119) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 106114751783081) (lf 128106595147973) (lf 136904835670185)) (node (node (lf 12684861589) (lf 3449251) (lf 12684861589) (lf 12684861589)) (lf 66524279119913) (lf 14966972615) (lf 62129856897071)) (node (node (lf 99517413531813) (lf 102266795671606) (lf 99517413531813) (lf 99517413531813)) (lf 103916399665325) (lf 12765570287955625000986) (lf 2072701))) (node (node (node (lf 1679517) (lf 3162395) (lf 1679517) (lf 1679517)) (node (lf 7315234859) (lf 2080894) (lf 7315234859) (lf 7315234859)) (lf 5570617411) (lf 13208364209916567371846)) (node (node (lf 88520954929301) (lf 3162443) (lf 88520954929301) (lf 88520954929301)) (lf 3691405331) (lf 113813212455107) (lf 131407411765419)) (node (node (lf 12819112095) (lf 3539327) (lf 12819112095) (lf 12819112095)) (lf 136902151184565) (lf 5704933443) (lf 132507192058063)) (node (node (lf 56628540137507) (lf 116560715481146) (lf 56628540137507) (lf 56628540137507)) (lf 9298010295745849426076) (lf 68725718605853) (lf 1720444884026638398))) (node (node (node (lf 5570256915) (lf 3457321) (lf 5570256915) (lf 5570256915)) (node (lf 15906349229) (lf 136355548954736) (lf 15906349229) (lf 15906349229)) (lf 117111747322053) (lf 62129454243913)) (node (node (lf 87421711769747) (lf 3375461) (lf 87421711769747) (lf 87421711769747)) (lf 103366241058964) (lf 6241787981) (lf 68727060930637)) (node (node (lf 105563922071704) (lf 138548666662936) (lf 105563922071704) (lf 105563922071704)) (lf 11584825526706189451290) (lf 14765695124) (lf 16175194349)) (node (node (lf 1035927981531660455) (lf 125357211287616) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 96114251527134608856825886) (lf 1826911) (lf 16980582641))) (node (node (node (lf 99516339626131) (lf 3424565) (lf 99516339626131) (lf 99516339626131)) (lf 12819226795) (lf 113812943986883) (lf 128108608659657)) (node (node (lf 1946378261) (lf 3285391) (lf 1946378261) (lf 1946378261)) (lf 855785096552431766) (lf 5436465227) (lf 132507057823949)) (node (node (lf 29139809902627) (lf 139649252048936) (lf 29139809902627) (lf 29139809902627)) (lf 68723570860085) (lf 122060220711062) (lf 2040039)) (node (node (lf 128105521160359) (lf 139651399532616) (lf 128105521160359) (lf 128105521160359)) (lf 140200551833759) (lf 1144036915530023070) (lf 3293443)))) (node (node (node (node (lf 1597603) (lf 3244303) (lf 1597603) (lf 1597603)) (node (lf 129205167038635) (lf 1785946) (lf 129205167038635) (lf 129205167038635)) (lf 12953575601) (lf 130307766132901)) (node (node (lf 118207768879251) (lf 3408193) (lf 118207768879251) (lf 118207768879251)) (lf 132503030833321) (lf 128107132035269) (lf 9150666052579047833768)) (node (node (lf 1302559) (lf 3219847) (lf 1302559) (lf 1302559)) (lf 66524816023577) (lf 1712209) (lf 61030076833871)) (node (node (lf 810742502202319010) (lf 117659958689846) (lf 810742502202319010) (lf 810742502202319010)) (lf 139100906021021) (lf 122610379350171) (lf 1711436585126035516))) (node (node (node (lf 647215) (lf 3178785) (lf 647215) (lf 647215)) (node (lf 4094009381) (lf 136354743648356) (lf 4094009381) (lf 4094009381)) (lf 111063963566275) (lf 13208364209366475784230)) (node (node (lf 88520954912905) (lf 3178833) (lf 88520954912905) (lf 88520954912905)) (lf 33538930286643) (lf 129207314784459) (lf 129758144315562)) (node (node (lf 14966579355) (lf 102264782405656) (lf 14966579355) (lf 14966579355)) (lf 106115288604825) (lf 6107586627) (lf 140203773485287)) (node (node (lf 96218610196643) (lf 125356808634426) (lf 96218610196643) (lf 96218610196643)) (lf 69823350956091) (lf 121510733455565) (lf 2089151))) (node (node (node (lf 10403111059) (lf 3244331) (lf 10403111059) (lf 10403111059)) (node (lf 4228259887) (lf 139654620758136) (lf 4228259887) (lf 4228259887)) (lf 954875284611965122) (lf 57731273269289)) (node (node (lf 120407060603027) (lf 3539301) (lf 120407060603027) (lf 120407060603027)) (lf 11437260579666835947558) (lf 14027432139) (lf 110016382146554406048989228)) (node (node (lf 3422855203) (lf 102265856147496) (lf 3422855203) (lf 3422855203)) (lf 103916399583387) (lf 1761367) (lf 16175177961)) (node (node (lf 31338833174565) (lf 136352327729216) (lf 31338833174565) (lf 31338833174565)) (lf 140200686117051) (lf 69825364418639) (lf 139654890193136))) (node (node (node (lf 117108525703317) (lf 3408183) (lf 117108525703317) (lf 117108525703317)) (lf 16040583343) (lf 127007486189767) (lf 132506789404841)) (node (node (lf 4093911069) (lf 3441009) (lf 4093911069) (lf 4093911069)) (lf 31339772813337) (lf 5302214727) (lf 139104127590605)) (node (node (lf 55528357437477) (lf 109963242962996) (lf 55528357437477) (lf 55528357437477)) (lf 35738221977629) (lf 8120885321) (lf 2089175)) (node (node (lf 128105521225897) (lf 125358553464916) (lf 128105521225897) (lf 128105521225897)) (lf 9371810785588751483038) (lf 6778806339) (lf 3449251)))) (node (node (node (node (lf 110512261243017) (lf 3522835) (lf 110512261243017) (lf 110512261243017)) (node (lf 129205167022243) (lf 138553095848026) (lf 129205167022243) (lf 129205167022243)) (lf 12953559201) (lf 129757943210148)) (node (node (lf 100615985488019) (lf 3178821) (lf 100615985488019) (lf 100615985488019)) (lf 1080969475564880044) (lf 936859236700815496) (lf 59930565173291)) (node (node (lf 2080595991) (lf 3441021) (lf 2080595991) (lf 2080595991)) (lf 101717107974297) (lf 114912858317001) (lf 69826438291535)) (node (node (lf 1026919682631073957) (lf 126456051843126) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 139101174472877) (lf 999920078253801626) (lf 16980353213))) (node (node (node (lf 1695919) (lf 3195173) (lf 1695919) (lf 1695919)) (node (lf 11611234469) (lf 131956831289446) (lf 11611234469) (lf 11611234469)) (lf 55531042086981) (lf 131407143297191)) (node (node (lf 828750302635278484) (lf 3424599) (lf 828750302635278484) (lf 828750302635278484)) (lf 11363464596172608782356) (lf 129207314768067) (lf 68727060930667)) (node (node (lf 8191210140627843104918) (lf 117657945423896) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9150449853405433594008) (lf 6241820755) (lf 140203773485231)) (node (node (lf 127005338443943) (lf 136351925076026) (lf 127005338443943) (lf 127005338443943)) (lf 34638576148527) (lf 139103053766813) (lf 17114718431))) (node (node (node (lf 46732801122323) (lf 3178801) (lf 46732801122323) (lf 46732801122323)) (lf 7449468971) (lf 1026937276964864197) (lf 66527500738633)) (node (node (lf 120409073901723) (lf 3457383) (lf 120409073901723) (lf 120409073901723)) (lf 11437260579116744491030) (lf 14027432133) (lf 132507057873101)) (node (node (lf 6644129827) (lf 117659019165736) (lf 6644129827) (lf 6644129827)) (lf 855787295844155546) (lf 5839052823) (lf 16175145137)) (node (node (lf 89464347826477860678582308) (lf 119860189937736) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 140200686117039) (lf 140202699612375) (lf 139654621692096))) (node (node (node (lf 954848893111279762) (lf 3359035) (lf 954848893111279762) (lf 954848893111279762)) (lf 62126769446953) (lf 1035941177416278210) (lf 132506789388489)) (node (node (lf 6241624093) (lf 3391859) (lf 6241624093) (lf 6241624093)) (lf 66524816023607) (lf 7449862223) (lf 8855504637150434525356)) (node (node (lf 10773348923201055662114) (lf 1474612) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 68723570810925) (lf 8120868889) (lf 1761463)) (node (node (lf 8560118005452542083208) (lf 136353669906516) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 35738356260913) (lf 6913024035) (lf 3178761)))) (node (node (node (node (lf 368669) (lf 3277077) (lf 368669) (lf 368669)) (node (lf 1053944578930204834) (lf 1917034) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 4765294659) (lf 1892455)) (node (node (lf 963870386017198226) (lf 3162439) (lf 963870386017198226) (lf 963870386017198226)) (lf 3557187619) (lf 1044949476249731208) (lf 13355929156955920744490)) (node (node (lf 6375596055) (lf 3383707) (lf 6375596055) (lf 6375596055)) (lf 136902151184567) (lf 131955422773452) (lf 140203907735787)) (node (node (lf 30239724216359) (lf 138550679928886) (lf 30239724216359) (lf 30239724216359)) (lf 7084401006900703232156) (lf 122060489179290) (lf 210015244632158))) (node (node (node (lf 1812111379) (lf 3227943) (lf 1812111379) (lf 1812111379)) (node (lf 12685025453) (lf 131957099724906) (lf 12685025453) (lf 12685025453)) (lf 125907571876035) (lf 66527500755045)) (node (node (lf 1269787) (lf 3342685) (lf 1269787) (lf 1269787)) (lf 103915996881045) (lf 5167996997) (lf 68726792478797)) (node (node (lf 106113677893785) (lf 126454038577176) (lf 106113677893785) (lf 106113677893785)) (lf 33539064487979) (lf 51132995510293) (lf 1974385)) (node (node (lf 127005875298467) (lf 116561118134336) (lf 127005875298467) (lf 127005875298467)) (lf 69823216705567) (lf 995415378645057692) (lf 17114833089))) (node (node (node (lf 10182981046451145187346) (lf 3326257) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 11879702699) (lf 56630687899719) (lf 62129453998121)) (node (node (lf 981886983952629915) (lf 3457387) (lf 981886983952629915) (lf 981886983952629915)) (lf 12416639127) (lf 15906480325) (lf 130307900350637)) (node (node (lf 11476983971) (lf 128654135607336) (lf 11476983971) (lf 11476983971)) (lf 35738222026805) (lf 12617996332616565440534) (lf 811059)) (node (node (lf 101716168335525) (lf 128656283091016) (lf 101716168335525) (lf 101716168335525)) (lf 140200551866551) (lf 140202699579599) (lf 3195139))) (node (node (node (lf 30238650343447) (lf 3178813) (lf 30238650343447) (lf 30238650343447)) (lf 11216124835161333661736) (lf 1646665) (lf 128108474212521)) (node (node (lf 14832345243) (lf 3252619) (lf 14832345243) (lf 14832345243)) (lf 35737953542185) (lf 16040730831) (lf 62129856929895)) (node (node (lf 125905424130211) (lf 131953475846196) (lf 125905424130211) (lf 125905424130211)) (lf 106115557187765) (lf 52233044189211) (lf 2040041)) (node (node (lf 58827831894059) (lf 1753174) (lf 58827831894059) (lf 58827831894059)) (lf 11806208975238511067168) (lf 57731139264549) (lf 3178765))))) (node (node (node (node (node (lf 141841429446674) (lf 3326221) (lf 141841429446674) (lf 141841429446674)) (node (lf 129204361732267) (lf 136353804124246) (lf 129204361732267) (lf 129204361732267)) (lf 106115691389105) (lf 13134568224772871192612)) (node (node (lf 10256777044239291973655) (lf 3309887) (lf 10256777044239291973655) (lf 10256777044239291973655)) (lf 132503030849705) (lf 110514274869385) (lf 9150666052579048063176)) (node (node (lf 14832345237) (lf 3473785) (lf 14832345237) (lf 14832345237)) (lf 66524279119897) (lf 16040714439) (lf 69826572574799)) (node (node (lf 125905692598437) (lf 105565330604086) (lf 125905692598437) (lf 125905692598437)) (lf 103916399665309) (lf 12765561280206010400794) (lf 208915598770268))) (node (node (node (lf 1679533) (lf 3195163) (lf 1679533) (lf 1679533)) (node (lf 3288703013) (lf 126459138850916) (lf 3288703013) (lf 3288703013)) (lf 13356277955) (lf 13208364209916567371814)) (node (node (lf 84122774184073) (lf 3195211) (lf 84122774184073) (lf 84122774184073)) (lf 3959840787) (lf 120410416455883) (lf 130857723322570)) (node (node (lf 14966595743) (lf 92369177608216) (lf 14966595743) (lf 14966595743)) (lf 101716973658265) (lf 5704933395) (lf 132507192058031)) (node (node (lf 56628540203047) (lf 117660227125306) (lf 56628540203047) (lf 56628540203047)) (lf 9298023808193998979228) (lf 68725718556749) (lf 1720444884026638398))) (node (node (node (lf 82814444134824463330082835) (lf 3522857) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8707709976289488486564) (lf 138554572243056) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 125907840344261) (lf 62129454243881)) (node (node (lf 102815008792731) (lf 3391845) (lf 102815008792731) (lf 102815008792731)) (lf 846777897163456660) (lf 6241755205) (lf 68727060930605)) (node (node (lf 1335331) (lf 139648178307096) (lf 1335331) (lf 1335331)) (lf 11584834533905444192282) (lf 14295793812) (lf 16175194345)) (node (node (lf 1035927981531652258) (lf 126456722931776) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 106115691405495) (lf 69825364451415) (lf 16980582593))) (node (node (node (lf 117108525670547) (lf 3473717) (lf 117108525670547) (lf 117108525670547)) (lf 16040452267) (lf 118210990497987) (lf 128108608659625)) (node (node (lf 4093878299) (lf 3309935) (lf 4093878299) (lf 4093878299)) (lf 1515577) (lf 5436465223) (lf 132507057823917)) (node (node (lf 55528088969251) (lf 100067638165556) (lf 55528088969251) (lf 55528088969251)) (lf 68723570860077) (lf 5839167561) (lf 2040023)) (node (node (lf 128104984289445) (lf 117661971955796) (lf 128104984289445) (lf 128104984289445)) (lf 7084410014100092207262) (lf 1144036915261587614) (lf 3326211)))) (node (node (node (node (lf 13020446866) (lf 3260687) (lf 13020446866) (lf 13020446866)) (node (lf 102816082649251) (lf 125358956118106) (lf 102816082649251) (lf 102816082649251)) (lf 12953575585) (lf 128108474179749)) (node (node (lf 100615985504407) (lf 3440961) (lf 100615985504407) (lf 100615985504407)) (lf 132504104607917) (lf 114912455598217) (lf 9150666052578913616040)) (node (node (lf 2214846491) (lf 3375485) (lf 2214846491) (lf 2214846491)) (lf 66524279021593) (lf 62127843434569) (lf 61030076833839)) (node (node (lf 1026915284316102818) (lf 119858981978166) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 106115557138605) (lf 121510733373595) (lf 1711436585126035516))) (node (node (node (lf 148439304618014) (lf 3277089) (lf 148439304618014) (lf 148439304618014)) (node (lf 7315234853) (lf 138553766936676) (lf 7315234853) (lf 7315234853)) (lf 1613893) (lf 16040927463)) (node (node (lf 101715094446217) (lf 3342673) (lf 101715094446217) (lf 101715094446217)) (lf 31339638579237) (lf 120410416439491) (lf 130857655943338)) (node (node (lf 12819095703) (lf 105563317338136) (lf 12819095703) (lf 12819095703)) (lf 136902151184553) (lf 6107586579) (lf 131407411994831)) (node (node (lf 100616656707747) (lf 126456320278586) (lf 100616656707747) (lf 100616656707747)) (lf 69823350956087) (lf 139103053766869) (lf 17114718431))) (node (node (node (lf 84672462880915) (lf 3260715) (lf 84672462880915) (lf 84672462880915)) (node (lf 7449485359) (lf 139654889193596) (lf 7449485359) (lf 7449485359)) (lf 1026932878649893058) (lf 66528037642341)) (node (node (lf 120409073885339) (lf 3359079) (lf 120409073885339) (lf 120409073885339)) (lf 11437260579666835947542) (lf 13758980293) (lf 110016824881924623630434348)) (node (node (lf 6644080675) (lf 105564391079976) (lf 6644080675) (lf 6644080675)) (lf 105015911211163) (lf 5839151127) (lf 16175177937)) (node (node (lf 31339370061863) (lf 138551351017536) (lf 31339370061863) (lf 31339370061863)) (lf 106115691372719) (lf 69825364418591) (lf 1144052860462170304))) (node (node (node (lf 117110136316053) (lf 3424567) (lf 117110136316053) (lf 117110136316053)) (lf 8781505959783715651750) (lf 127008023060679) (lf 136904835915977)) (node (node (lf 6241394717) (lf 3457393) (lf 6241394717) (lf 6241394717)) (lf 66524279136309) (lf 7449731147) (lf 139104127590573)) (node (node (lf 55528894308389) (lf 116560312827956) (lf 55528894308389) (lf 55528894308389)) (lf 68723839311925) (lf 5839069209) (lf 2089143)) (node (node (lf 6789194545579406164104) (lf 126458065109076) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9371810785588483047582) (lf 6778806307) (lf 3482023)))) (node (node (node (node (lf 11275534473) (lf 3178773) (lf 11275534473) (lf 11275534473)) (node (lf 837765199746654370) (lf 139652607492186) (lf 837765199746654370) (lf 837765199746654370)) (lf 12953460897) (lf 127558718357668)) (node (node (lf 118208171532435) (lf 3195205) (lf 118208171532435) (lf 118208171532435)) (lf 1080969475564880040) (lf 8560226109437932765320) (lf 61030076801067)) (node (node (lf 4228112411) (lf 3473789) (lf 4228112411) (lf 4228112411)) (lf 136901614297269) (lf 132505178595529) (lf 69826438291503)) (node (node (lf 1368103) (lf 128655075131446) (lf 1368103) (lf 1368103)) (lf 139101174472861) (lf 122060556427418) (lf 139104060407996))) (node (node (node (lf 13825851550) (lf 3227941) (lf 13825851550) (lf 13825851550)) (node (lf 12684992683) (lf 136354877866086) (lf 12684992683) (lf 12684992683)) (lf 11953868503918762827842) (lf 1071984270166769830)) (node (node (lf 828746454143238280) (lf 3391835) (lf 828746454143238280) (lf 828746454143238280)) (lf 11363446580124630417428) (lf 981897982156300482) (lf 68726792478821)) (node (node (lf 1318945) (lf 119856968712216) (lf 1318945) (lf 1318945)) (lf 9150449853405433495704) (lf 51132995624981) (lf 9372026984762366017742)) (node (node (lf 127005875314855) (lf 138550948364346) (lf 127005875314855) (lf 127005875314855)) (lf 34638576148511) (lf 139103053717709) (lf 140203773386943))) (node (node (node (lf 29139004497941) (lf 3211569) (lf 29139004497941) (lf 29139004497941)) (lf 4228243495) (lf 1630279) (lf 66527500738601)) (node (node (lf 120409073868947) (lf 3359083) (lf 120409073868947) (lf 120409073868947)) (lf 105015777091735) (lf 14832771277) (lf 132507057873069)) (node (node (lf 87650737709102135901454371) (lf 1376296) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 103366643761306) (lf 52232641470535) (lf 16174948529)) (node (node (lf 89464347826474012186542088) (lf 1638472) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 140200686117023) (lf 122610245099679) (lf 138555110064320))) (node (node (node (lf 954862087519248530) (lf 3391803) (lf 954862087519248530) (lf 954862087519248530)) (lf 11215908654132681343016) (lf 1035945575462789314) (lf 132506789388457)) (node (node (lf 10805813403) (lf 3424627) (lf 10805813403) (lf 10805813403)) (lf 31339772715033) (lf 14027448523) (lf 9298226494919463764140)) (node (node (lf 10773348927599370608674) (lf 125356405981236) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 68723570810909) (lf 8120770585) (lf 1144050660230742198)) (node (node (lf 8560118009301034123400) (lf 138552693194836) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 35738222010417) (lf 7181459523) (lf 3211529)))) (node (node (node (node (lf 630829) (lf 3211543) (lf 630829) (lf 630829)) (node (lf 1417261) (lf 1966192) (lf 1417261) (lf 1417261)) (lf 5033730115) (lf 61029942616103)) (node (node (lf 963870386419851410) (lf 3211591) (lf 963870386419851410) (lf 963870386419851410)) (lf 3557187603) (lf 1663051) (lf 13355938164155175485482)) (node (node (lf 6375858207) (lf 3408255) (lf 6375858207) (lf 6375858207)) (lf 101717107875993) (lf 131955422757064) (lf 132507192090831)) (node (node (lf 56628003282983) (lf 139650191573046) (lf 56628003282983) (lf 56628003282983)) (lf 9298023808194401697964) (lf 1810525) (lf 210015244632126))) (node (node (node (lf 5570207763) (lf 3309863) (lf 5570207763) (lf 5570207763)) (node (lf 15906250925) (lf 136355146301546) (lf 15906250925) (lf 15906250925)) (lf 117111747289283) (lf 57731273498697)) (node (node (lf 50031738724379) (lf 3318163) (lf 50031738724379) (lf 50031738724379)) (lf 103366442524836) (lf 6241755211) (lf 68726792478765)) (node (node (lf 88521290514584) (lf 128653061865496) (lf 88521290514584) (lf 88521290514584)) (lf 34638576115755) (lf 121510330671253) (lf 13577312605488510992464)) (node (node (lf 819750800968704162) (lf 117660629778496) (lf 819750800968704162) (lf 819750800968704162)) (lf 69823216672815) (lf 1135028616763703452) (lf 17114800369))) (node (node (node (lf 86321931657363) (lf 3195187) (lf 86321931657363) (lf 86321931657363)) (lf 11879702695) (lf 56630687883331) (lf 66527500509225)) (node (node (lf 981886983818403986) (lf 3178861) (lf 981886983818403986) (lf 981886983818403986)) (lf 105015642742935) (lf 15906611405) (lf 139104127639757)) (node (node (lf 93469629776035) (lf 131952670539816) (lf 93469629776035) (lf 93469629776035)) (lf 68723839311931) (lf 14967038151) (lf 679987)) (node (node (lf 128104447402149) (lf 131954818023496) (lf 128104447402149) (lf 128104447402149)) (lf 140200551866543) (lf 1144036915530088654) (lf 3219847))) (node (node (node (lf 47832447000599) (lf 3277117) (lf 47832447000599) (lf 47832447000599)) (lf 97318524526761) (lf 44535120453701) (lf 136905372803273)) (node (node (lf 10805813397) (lf 3375481) (lf 10805813397) (lf 10805813397)) (lf 35737953542169) (lf 13893198023) (lf 69826572574827)) (node (node (lf 99517413499043) (lf 136351522422836) (lf 99517413499043) (lf 99517413499043)) (lf 106115557187757) (lf 51133398278171) (lf 2039993)) (node (node (lf 58827831861283) (lf 125358687682646) (lf 58827831861283) (lf 58827831861283)) (lf 11806208974138999439392) (lf 59930162520101) (lf 3195149))))))
set_option maxRecDepth 524288 in
private def p2448729 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x304e01280270739304631e877b15e618a2607c2c3057e041403a4c0d93620d7c4e44c0b85e2302615083ab059923d647a8760980f05f430a4c0585360a644c24c0182de30045d24c038bd217ac519480992162022600c86705652ffe21484b896a718945a9860097fb0f343eb4bfb85360aca5fcc299157529de35b87869193180453b88c897ef18ec3004bf5920a23225f7cbef12452fc61d7829916d60ba45f84ba38bd219045d14bbf8d822ccc5df878697e717c43858b9c97e3245443782ce97df23543124891801601344484bed8ef21f325f5c32d08312fa657b879c97cf2f7c3d04be58c762ccc5ca87a097c72e543ce4be1908a2c0c3bd4bdf95ee1dea477c8f111dd2f763b2873a97b719945924bd98cea2c925ebc3ad0f3d2f563598bd097a70d7414d82b497a317ac3014083859e020c166480d901a00ba5e7c6610c252f3635a87869797002c06b8890979316bc52a4bc78d6218525e2c3650f152f0e2c587b58f6a1a9a5e0c7010f39240e53686c112052dd62f48b74977f2b944874bbd8e7e246e48d8bbb923a23a25dcc73b0d4d2ede5ac878a976b2d643ce4bb392061dea5d8c53f09292ebe37e8bad8be218925d5c29905652e2e22b8b8a955301445544ba980d20b125d3c33300de0cda5d2c16f15c52e8e0b786048397072c3a04ba18d621802576c46315da00ba5cfc059056d2e760d086268fd706843b086270fd623d25cdc3af16ae2e661668b97924221be482886e972b24845c9c90511a52e462f481a50c4d2e3e22b8494971b09d43a04b8b8df618925c4c6ff0f392e1e5668602912312e42ce47f18fe222425c2c45d17071c2c3124a7594ea23225c0c70b0c4d2dfe16681cb07f12df62e2859296f701fc5bcc3ab059d2dde35b878896eb06843144b738bd61ae421a8600954f17ac359864f0c011f7648687dc90a72a9c01747e990a612843f488aa96e30a641674b6f8d6e2a0a5aec70b16b92db61ae83fa95430c0414d835d05651ff63fe8020920729dc48147db8fb62a825b5c36f0f15239e02c82b48e3300bc38c8811117e239a3d1c3ad0f45229648588a4874310a42678452873f0e84011839e8fe71e2c48787f312362a1a5b4c1b703ed2bf61cb8afc96cf136426a861296cb136c2264b6389b6114a558c5b515612d861c982c0969701bc05a486990d22d2c3bd4b5f835a07d25aec3af0f3d1e9e46287010fe6246c3d34b5b8f0e2d6657a890e96af0ebc3d048b5920a22d2459c91d11652d5612082c296a72b944624b51805e0f0c442c80f11ca22125a7c1890cee18525a6c45d0c4913ae27484ea96971fc44844b4986fa0afa5a3c321052210625a2c8c1102700bc3f4881296870d941a14b418e2a1e7259fc6e50051211e3f88846967b2bd44624b3b86de0aec59ccb350f152cde4628604964b112430946e98dd22c9259aca7510c92cce3808b318bd21892597c5e90c512cb62f487010c76189a595c3dd06a5210e4638842965309a401b4b2790c62232275c4eb0f3921f643e837a90c7244c43148c79226231a592c6eb0051210654b8840964729bc3808af89643112430b4b1f8e1618b258ec4450a8121ae435891d11151fb63f6890296372154412c90b10492c6609983ee904f1e8427a879e901700bc061880b121a209a58bc38306a52c56360863b15c52c4e57b87a096231fcc48d87a0961f0e241a94b0d920e23543134b0b889600a2422c35f0f151fbe3f788449613174c259859c960f1bbc0144b058f162c0e480891192262442580c405057d1fae3f588d095ff1fc44344afd872a00a257dc9011226218c15b48679196219a57cc79f15ef23fc57ac91d12352bce57288fe95e3240c48288ec907b23f441e4aef868221d63f9887495db2034450c8fd11412bae22b862495d3167c2c14acb9596218a427c82b11ca213a573c29b06ca0aca572c91d119d2b8e2f48602871f0e3c0144ae1914a242c44a4adf8c2e185426e86e700512b662838ad895bb17ac359869a95b717ac35b869891af247446b4ad984da00da56bc5eb0d3d2b5637e8a1a95a7134c2cd4ad1840a0d52567c76d14a92b364638acb92262402041c083010229f2438c87111ab23c446a4ac9869e1672563c1610c312b161a98ac38266165a560c0d70b2d2afe1e58352957b159c4eb48cb8fde232a55dc07f059d2ae60d082cc956f137c3534ab58f521a9a559c6190c2619ec0c64ab18b6600a2557c3df06b12ab635486af048a2aae2698028955310bc2a34aa790161ffe01087df8fbe1ffa552c6fd0c4d2a8e3ed805515431f640034a9f896a1ab254ec00700421f6448587fc95370b3454cc8ff152f24744354a958c9e180a549c23906a12a4621f8540951f1b8436f8028951b12cc545c5d90b252a261be8352950f0ee43cf4a858d822a0e1b7878895030c044e14a7f88ca12bc21645dd8bba295253ec1a5034e29ee003802f0fba24344054a79901600ba53bc78714eb1fb448a4a738ec229b4479891d11fd29c621486a694df190c3bd4a6d8c9e1dea535c44913ad29a6037854694cf0c044c34a65930e298e185894a94c329542a0844914bf27f42b689d694bb26242b6898c94b729644c3830112cd296617782f512d5295e52b8a2d146e18ec5224a5794ae289c3218a2a94af18f43278a3494ab28844f58a538ad227f2528c0f90051) (ReplayFast.packedGroup 6 0x2f42cb4259849e09640ea4b7f91fe242454b87f116fd334e167825b19a60212695c775133534a638089c6909f030c42782029a4f082c3544d2585360d8c02d82b49a4700440ec4d218d36130434f4d1f8dba186268ec6610c29346e2f586b90d3521a60b7865710d22fea68cc16f0c11345e4328d15856a344e02885449a23291c3808a389a1f14045ff4d079a0e0d0a686c9571a17192c684c7711435341e40a89249a0b198c3398d0394361c0450f4d01860a0d8614d836099ff1c045434cfd8a4a149c3ed452f8a5e1f825f3c3ad06162f9a67dc16f1553231c431860515520ada678c61519e2270a67cc5f719ef14b443b4cf5833e066c53d4cf386ba0ad2678c16115412fa65f4877a99df185c3098243031933b613a83f886c30d84675c16b056533a645287fc957b2af44f54ce78ce6185255cc3b91571339613a82fd07f1338e1758ab899c30ee41674cdf8be21c2c43b8cdd923e1e7266dc3bd0776214a660c305198133660608a9c90d709d44354cd7800e226a66ac29b10ed334e410880c99a33264667c877123d33362f488769997332c18583011291332e4a7830512d5332666482f9060a259a664c94905de252a472c35d11c9331e5128a0d0b8e27f2662c2a10599330e10386aa8a0b13ec282849a967f085459f4cc18ef6286432b8956997f01c41c882c0997b32f44a5830f125532f617d82f9124d32ee4cb86b7132532e6187801103b532de37980290896186265ac26704d6057a659c21518ca1aa2658cc650d4d32be01a85010d5e22fc10b4cad8a0a14042164b818be22e0264ecc21193932ae1d683b9130d30863d08c991841328e6518ca994861adc5184ca78dfa1a62652c12d01b1328e5218c9b146132866018c9f8d6e180264ec9a116ae261264dc5eb0c01321e6438a3d0d6e28aa64cc3b90f41325e4d7899505420ee41a04b759462259451d8b75133d3256284873b0bc700c42f345df8bc600cc2ef4c938e8e1d34353409b8262026a648ca21191f275c2bb8938991b320c5104c8b8262027a56acad514393226329865b14590c26184894b05e6249a184c30905e224aa643c6b50d8228a2642c99311f6259a641c9fd0ae224e2599cb33135530062a381070a8123e62d688f896671e241b2897491ef002447b4b17978a1e1c3608976923b0d9436088fb166a1e22489c02501b124362f4890b834221dc314855905a1241635388bf0df122de0ad88b691fb196c3bd48fb82de2b9a47cc58b0b6222fc01448f780d223d616182c10482063a479c4b5095a162c227854091cb0a6c17e816f0565230e25a842c917f1a9c11c86ae916f08d40c6486b85420eac17881a1059a21ac1fc48b182da2b8a454c6411801229e31d8b3291130f1c58b429584ba0a52010c8890041001e444800690bb222442e402f917e00ba3f2c8bf0fc9224e45f88a88bf323942fc480391ca200a3f3c8e50fcd1f8e47287e290b3239442c47fb91ca1fea3f0c8fd0fc120de47e8836904323f4410481b91fa206a3fcc8fd0ff10aa648682a891072434453484b921a212a41ac90d10692066486881890f7242c44148499216212241dc90b10752046482881090ef244c47a485f922622da418c91310ed203e48e880e82af24740ab40479126011a40ac89310f51d8647d8760902323dc3b0480f91e61d82403c8f90ec117e646185f88a6322c429842a990be0aa20abc83102ad011e40a8046805f20440174803901e00ba010c8070041200640080208fcf200c01040078fce001a3f2c7e5000d1f8e3f180068fc31f840034bbf8c762efa1e2c70107892d4e2f48b5294c31de45304c118bd2304258fc5f1163d32061988c44974b19045d24c4d846a313263fc325169130e61908c3897ff133c5ff47d98bd217cc2fa800702ea1f644858832852b08cc14a4c7d8212170c01383a698f712cc2c94c7989661ab263bc5150929246e48d879e98eb12cc353447f88fe1cfa639c4b30e5e1a9a638c015093523c6259850a91bb23c446e4c6f802a02ea636c77114a931ae351859a90cb241443248d992262362634c6db0d4e133c3094c67825a0d4a632c6d50dae00a2631c20d06a12026404802e98c308e410c4bad88ba2eb212dc25b04b20b3202bc05706ee0ad262fc0f30569317628384ff0d4d201601088bf1009316e068800e98b31ac430c4c578d6a1e22615cc2b0e7d1f763ee8006913322fc44c4c5584ee1f7e01087df10ad314e109835098a30d6c1a84897921a225a627c04b01f201da626c15b0325312e00a80b0989305741a84c4792361d02622c0150171310e3428a549883048c04f4c3f846a0d42442c1a50bea189a1e2c7030e0a00bc44283c4987b1c2c3ce4c3b842a0d4261cc189169104fe09080f7027d30de2b88932986b1da4619c77514a92eee217850d0929233e5dd88ce986312c42164c2f8a5227a2616c74118571e24614c91111d5309e2238612967f0d641a880fb15591bce3738b3e8de31bc401386f2913b242c44e48d3920a234c3134b8d8ca62e32612c2a107720d0a611ca870f3e30861d6898687d7009401186f487d30fac01883e8983f0f042e787a0977b2ef45434bef8eba2fbc3cf4c1d8c56306e469890512421e7a60cc957143e28944d58275075a0fe2239c47309f2141c3ac4ad987b62b6260bcacb056530562dc85b70051)) (q (ReplayFast.packedGroup 6 0x16842d385a90d621ad436081fb141a1f9c4028a1d143220ac4288a9f0d5a12b46b081610572015429b80c3102200ac0aac1551a9d00b601682eb04a900b6016853301cb0394331c5791a79162643282b4805b14cc1b2829b0f42248448f8865122220c45e2878919c20d0c1a086b10d8a1ad436080e90b562004402802114321ff4060857f10362144455881102aa080c3ed802d0be6286c331861502c22b9c181858886c3011c1dc82558ed226420b2c95705360ce43e387c51386287c1d6835d05fa3064447888d111621944188af506c22fec1a183410f42209c3cf81650232095453c86ff1a151a5e14d890f10ea0d0412a8343122a2194017880314f2214441586970a4e149406181651a71358630a86190cf21132473c30311cd2cd659a82b49ab709cc36387409177248448f8865122222ea69fc197165933961ae8ce49a7b1d9c6634cf1875a1e82434c4f90a39202e2e285968bf3356c2c94047808e28822fbc2370d51011e0238957060a202c2bc85f913d634f469f83bd077617da405c80b10d117e629983050af203941de85f8808f011c49088650fda288c4ab8a21060a1dec31c86570cb6286450f86e30f9233c26afc619116e1ab25bfc8b70c292ae633086e30c29021e51f85eb1459011e0238a2312ae288418280871abe255c5118579157215345bf4ab994462ae44ab4cc18f92270a55cc5af0af20c145308ab91981357e663877513220ee43b88d0d143535766ac85448b130a6c431885f0572017400180c1094616226adc12d0b3520be401882e9ab303e402580729aa7261c3e489989a1b192c0d0877b153233125bfc5c5060a2ae43bd864b0cb62dfc6868d53198d343614d83390b5e35642cb854510c202f407c8a9710ea0d0c1ad87970dd234325bfc3ad16fd2ae62e2829b0672240447f8863152e356466387750ee2263c55c8a109ab316bc2a085450b2e164c02880f90096036421484cf056a00cc1ad84b91aaf2a3c3cb4b7f87722dfc3e489bf0eea32aa1b1c29b06c534365bf8a05198a1dc40d08a3496ff26643ba8a04808f288c5108047010f32643d0879d075a270c3e48a1f0e0226443b98a1a808f27ac2ba89eb16fe283466385c90b96171c4ab8523060a0a6c686877b120223fc4848877152e355c3cf877114361c5c2fa86210be629e440682cd0fba20840608055010e011a6abc3b91aab1dd44c84b7f93d615e4529877513222a1c5bf89c30f92287c3808d0896ff0ee44ab830505360d740718aa116fe34343bd4c5f8db21e5a1b1c36318bd351626587fe9a17212c1014ce186ce1e24112834096431b2c4584a6b8542338228dc4cd0a3521a6506829b06ca28844348d0b178a2c84430887514d5342e48a890f0fda2bd43bd87a10c9634246634b2186ca0a6c45dc2b500a222ec5e24a6b95ea0d0c2be87a090d328844f585a1178a24543f68d0a90170d9419c8a2110d228646aa880b15fe24644848b330ef61ac431c865f164a275a405c365144221a450c8d5517f6058440589150fda1dec31c865f1642275a405c36517f605940b0829b056a0d845108869143228341dd83bd06722ccc5e286b1099616943ff880514f2214447085c914d6202c6a28cf90d9a196c3838be894d72404535877a901720c44054d55877230cc4c84d538ee2284268bc4490a8d2bbe08180ba94d718e430a48bd99d2128a08ac1150082030a45dc59f0a8922e62f486410c09202e01e803f068a21dc1298d4e81cb0a6c1b288b9144222ec48a890f10ca21d457a82b506861e7c3d0882701ca00f45e38119101522ee14d8365178a1e242658aef0b5603a40798343056a219443c48b993d60a6c1b285f91172243c43a8af5068604643d048b985360d945e287890b3e132c5778d170b5621e407483428b5716ac3f388ba8bf327ac14d836510d228642fc891510ca1fb415a877b00a2197c53585468bf327ac1b2886914320a6c5e287890b3e345c43c85f901e60ad457f89090ef6197c6a389d68bf3132c14d83650b5622e445e88bb104a00841b082250d7e218457f83451212030c3bd80010006011432585f9101d2bbe14d8aee9aa329d43c44d139a260ae26a7c69504053536224861a9a9715144fa4d498ee628da6a3c4490a8135165fd836102ca2a726a1c4430a81350614d8361056a1f9c01e882b018514c600080050a612f1e14d83650e121c5c12a8a1f14360d043348879102a219448c8bfb11f61e240b08bc714311a5e14d8915121e2194408887506860d040aa8697040600740b580c300aa0ae2680c29b06ca200c404882b1a022f143c485a70b521ff4577c361044a2bbc4304d0185362454487886510ea34041a14d3f92ae0a6c1b28a21060a34f448088ff122220c457a878906821e7c358869303f61bec3548a1c9a7b28844ab85331a171dec6858a549a771a5c1014d3980b60ae2680c29b1a4a0ad402a80c28bef0c1414d8365120223fc488886310622f143c48d0117f6349415a84cb02ca015429b87fd10021f844078825109217dc0618203068934de4be870112f123062f785ed0fb920b63858a1c81c70bf41ae83ad05362184431887515ea22341a183410f3e1e841fd811904aa13d40718809102620b446081390ad6174269aca1f0dfe2872292c5250a4e1f72699c15d042d34c62908a0a9a5f27441d5899e9a5b) (ReplayFast.packedGroup 6 0x2a3a722c38906a1390e35986989c8326144dc8bf3136138fe0838b65001601d271ec2150d5938d616182bf020a38d271dc2bf1c730e141c380289c6f0b0c15f86150c2e041426e8e35848a00a26b2c24d1ac938ce3c3878b0d8a0da43fe4e3186a60d640848237005114be26f8109005114b6296852e9c5f152430882c49c5b2fd44328d990c0921ee1b28375078621ec3fe4e2b8f3e209c088824f14f1238e01088e30d9938a62ff8d989c4f29b45668aa69b6736cc2cb4e2585320ba41664e23940222ac4d343c585d60f12710c4dd089d387e2e3879c9c3b133c25b4e1b81f603625d8c107176216f270cc235042d385e11a82c49c2b03f406d4e1385de0a6460bcc170ef5362e2748d8a9c230b041628329031d383e1b7878e916317a470888b104b2384a458cae31162383a709ccf514f2075411587fe84b3067c12c86269c2305b4707c167153938360b4829d056d382e3988dc09c13171c5f34e078b8e2e22454c35d053622a2702c5cb0f41380e20c87550f993806385879e9bff1bec3544dfd8be617d43f04dfb8b26044e28486a68223044408987a09bf309d41b78c2c9bef0a7c43b4df5823e2d426f9c15302920aca293c2a50a4e21da01dc03b153937c60cb82d29bdf0e241624ded8b421e2a675c36b19d537ae1ef83509bd30dac159822707f1379e10983588ac3158424a4de5906e05d26f1c4f10c49378613683ee955f084c5574ddf86de0fe26eec21906ad2db617483ab16d9376e37f879e9bb31e8441385d09baf2cd43c447118e2220226eac3c1059e374e08e87a09ba3131c3c348e786ea239a03ec3c100fa0b3a6e7c77b1202244462c878688030b0c20082c489df13bc43fc41f09410de63f3887f06f137362ed85929b9723544838a6e9b93203c47f4b0d83420be458688fc9b8f1cfc24186248fd71bf42f887ea81db0ff407683f89b8b06cc1e782e49b870efc12d879e9b83084c3544dbf875e0b325c3c65702de2e1c3bd4dbd826604b41aa4dbb8bda17bc3ed4db98e0230b26dbc45d175d048e05d80b702460502434c49910d212726dac80f121d36ce280859a9b63049c0a04bd182e22f426d7c6dd0db600a26d6c32b1b5701bc1604da988be118453d4da787320e6c0144da5819e166a6d1c42708f52e961a9823706b10f1614c863b0bd22e9445481a1118a0dbc5728a970c4e0b44166811b078921ae1af886a95e31cfc578877a9b4309440a8820098c30d4c1ab826518c1367e0c486149b3b194c2f586ff0c02366e5c688c711d536663ae82b29b2f0c5c18a8c8c9acf0f741a84bbf897a10da467cd670c01225e0c486dd0db60afc16184eb820a00a223fc3750d961e22219c5ef053a21da0e5c6c10bd218ec38081cb0f3e1e7408f88cf086618945a98bbf11a22e4c26388c7122223b457187890e7e03d411687fd09d62022219c70103961e7431d85e90d8210cc278847f11da23ac5fa89110c021e1c20e8897113e15442314897898e225c29c843688ff1c040e5879d09e210cc3cf88cf023e18ec2f486c10e7e2024456847f0c02232c48b878711d31314289447f89e2130c28941cb8e0218ec2f486c11242247c4918bf5172624444778ae30c022cb40e587870f121d041168149098e092c07a87ff100a215c41c8277150605ca219c7010c7617a436084330f3a24844918bf511de11fc30044338e0218ec360843309061cfa219c7010c7617a436088ed11d623a45fa891115ea2b8c30087870f121e7c116843301ea233c6cac7ff1b19364e2cf8540919f1c0431d86c104ae093459688cf0e8136461918b489b1f04a404c4d8d89e2362e08f8a789b130b3c12b82d0961715142a381091615361e65f838e9b0b19f46c1c015093136065218a3b154b17c45524d7f8c1a183c2704d7d8cae1dea6bdc5c9168135e632f877a9aef10bc2a04bcf88962f3a6bac7c913792b2e56582b49ae7052c11082029ae315a44a94d6f8c9e25620a7c14f02e91a4e43c892106821a4c3cf4919902a24625eac485084e113a5a2c65317a917465a285d097ab05bc5ea4d6d8f3a2e243808a329ad72a9c6b4cb3d1711359e46588069acb1c243cf4b078dda2c1a6b1c7f50025353e0098d4183b6075c125827a9a7317c443b4d258a2600844574aa395461ff2685c4350d863462680c6b30c01339e18282fd139930662b489bc8cc7198c4ba4bc786d21e2a5bfc36711cf1b1c3c441cb965a1b040e58ae291771dc44bc48ab83423312446c5f50336189a417c5410d2f10a4267844e8cc700b4512436180a215220b2c24d03b103962d7854481c716bc6a3404780da1512016c29b008e255c0b28a2306ca00b43e589c3075a0bf407289eb06c21e84413879f178e22ac0718915121e246443288750fe234941a183fb023204e6417813881c70bf41b28bc50f12168435880e311ca2b9c50c816119cd0d8617e83650536248448f892510ca244441887f11a4a2f141a183fb0b42169c0878d4081cb0bf41d6853301ca0bf41d68365053622ec3d0402d808e0594511836512ae0a6c50f8361005a27ac44687a1104e1e7c473890f10ea0d0c08c86630d2d239e37f8a1d0df60d943c486b10d8228643548d0516fd22ae1b2829b0606239c4308aff10ea24641a18bc502321684680488d93d60d9414d8921123e21944888831178a1e241a1834119c2))) (q (q (ReplayFast.packedGroup 6 0x3e260c282c699b329a44c540bf817e3362676c30b19d93e1e3328f189b372d143598d9a8cb7255c32d8a1e92330d94756891906853e161b28c5680e7151c60080729f070a140f74f81878e0d4a7bfc83710013df625a8216985b09d46164f7b8cb6256a696c8450686167c6964f79889615027bbc18305853dd658188449aff0b0c16088f51afe0e3a6efc18b1c6a1862128c46b0ac9088600d80b683570524128822103551c4638987109a8b01ac160483b8eaa1d34123438f87220e3a310c5970b26033c2568028835706ac41d817480770ebc31085f3007508ae1b7888f122a24846ef83fb15062dac1158e2b01de3512041c86f102217cc0414b2787f22c9c1594c638716318a6f9cdf3125e0bd44954df3861a0bec4c3403b86de0ba414c879f1242247c492886510de24443f882cd059e2dac5418de9056a37cc07984cb0075219e43388fa9ee708dc10d4be38e162f8c5c04f7182f60afa19ec921123e2364408833d0d35084610880369edf1ef43314f6d92021dea6e4c5f11b913dae0de81af0d193da61ab812b01b53d9e1c0837f00513d963cb8f63871a3d861c580289ebf0c9c6464f5d857e2e9c1624e61802a323238cc79f104e1c62118c2311cc13d6e06d802902560e2c10483509eb30b9c1618cc89eaf1c7c7aac721006d3d4e35386ad04ce3d4638f80369e9f018c2a24f4d9e9a25643258a269e9b18f432b895a86f308c41bc4e1586ae0d440958e149537192c0d08a9b0ef53d2e31e817115c608c41594f498bd218f43004f478da61aaa7a2c5b10b5a00a27a1c30114dd3d0614d83011b9337245374f3f862a3cf60378f2c9cb717ac72d4f3b84860b1279cc5d90bb600da79bc1891b3e185c26e8e349e6b15a45054f3394920ebc4e54f3195ca2a5c78a875d05a13cbe4c881a114353cb66d582c31b0e3cae1208f2982120e8a793c06b1e4b0c8c1604c67951e1aa2614c38d07160d2c0148ab1095a166243ecda70dc6309a423cc290e7d13ce07e8ed287eb04cc633422985d6068432085e902de181446288cd15ca2a5c4238aff1d1218a416682d104b2075415982b709e6046c11483f501e2202443e4f23972a3a22790c5ad0b35085e35686a704ce085a78fc2f501053c7613282169e37041c1604f198892351c30986171802137c78bc24300513c560d0864d0c513c4e27f842b096d3b4e0948ed29e231ad44bd4f0f82663c3609585969e17033c1ab4f09841a1aa2783c70b12f539363418e4c9e0b00547294f0386be37b241dc83b10653c060d081a502e53bfe0fd82469dfb04bc027451b89ee146a77dc91f150d3be61dc82a105a93bde044800e976b2ed43c34ef58cc625a2779c78716b22d5a778c1b103e93bbe5da8a769ddb09041a84eeb8ffa21241004b538e162d4a774ce6b1dcf2d646784ee58e16306a64fc5eb193d3b8e4b482a112cd3b8626884b896f30ba45bc4edf9b6a1e1a76ec9ad02de2532642cc8512953b6e17482fd12953b662ce859301fa036276bc0230b853b564d986c113593b4e02680d88c7717a431d4bf78bd22fda31dc6250c8218ec4af4ed193d616845064489890e12242704ecf9d9a16742c980fd09ae170a766c4f7099a1472765c3a10b3a164c07e84db0b852e8e2178ba2826f04dc6404ec98282050c07f8015016d3b1e08283a69d8b11ec761c499093613542294ec1802a07e2726c01503ed2436320890c90f70dbc43d43c58d820f126cec2ab1d7d1fae32387ea994307247264bf98d663672016c2ab00592aee1798aba97a31a44650473985da2fe239bc6bb17a116fe39b80350e7116ee2dd80250b7d21ee1bb887a9d7f07243314e4d8f32198a721c6c118592c363258b0c805b1e6401644a5894a39325c3c305170d342e2f58e4291530bf44544ceb85fa33aa5e7c6e5179d194e3298d0a995f14246574cb98cbe32e25c1c5f117052c863208b209b6f19146db4dc5863237125dfc41f177d055611281549a67098c6994e1982b638626c7c04d1b1d3af624c84f9093906de4b081b7146d3aee031804e9d730ee46624c0f8012060c6074bab85d22eaa75bc00900e53ad600580d89d671eac2c94eb186ca375a757c06f064e0b0a756c3650f113aae19082be9d530ebc7124ea78ee22982752c15b031d3a8e1c487968feb1fd400981d895d72bac24a4ea1842a1aa274fc06f05893a764658e9b920e1dea74cc00900ed0ffe193806f18dd09361fd83ff049a09e274bc00d08a53a5614c82d09d271c5c3cf82571d11226644c885a9d23231c300484185a221040eb4e8f801601ca746cbb70f3d3a2e11482789d1317a43134e87832a057a742c6b70bd62ddc301835b02c20afa741c30b1af9306e1d785e90c82068460d862692371bfc48d8b8c9d031df43e848d38342234a73fc1c703dd39f607783fa9cf7239c4294e7986e639de2d4878a9ceb0bd41694e738c2618640f4868c9ce31c241df879e9cdf1c5c3cf4e6d92421e72735c35f0f1139a603a82c489d313a427a873e95770ebc55d4e67896a164a732c3ad1625398e32c877a9cc308ac1fc4e5f959a181272ec0d706ad396e35b860291931b044644e5986b60aea72bc0d70b3539560db831f03ed394e05d80b90092027a728c06f0a89393e24d8da30939393636d84410d4e141c2164e4b878e392407c8a889c930c4c1604e47872e) (ReplayFast.packedGroup 6 0x113401284cf202b405480bc1330256165280ac00901b2166a809c02d136e25344d68fed13614046803900f8cc626e44d689af039626ca806c0f901b1402e33d90098cc626aa803c663136d401652f8a209b67198c4da41bd82f6057a04cc1bd013200cc0048db301b203e42a25003945e400c5234b4385362d0a801caa7148134666438ead129a34644d64db792f225c44bd8db712d9078e0af876f038906f604c8035006600340f1860f037a129c6b08acf18660fc2800c0b7017203fc03b49f38be2189a201c9f30a4228121e9c5f116190e96797895684370f4c3eb41bd83c6183c04c8035006600340048a8b07e20fb40de8d61063a009401380d90b32174c28486a70436057c16f87c7004a19e433d801b00120e9415f8077016e198c4d189a70ade24b20dec099151606f47e684029fff2bf43cb4ffd871e19a618982be880700cc004859901b203ec3cb87cc837b00cc04c81e3001a002433a81bd08990e961d284030172303a0f1c099006a00cc0068009075210bc31c84530742114401280d903c60fb4334867f0cde16642e285090d4e2ff43e38a23190e3fee51287a112422fd45c2c601143119a604c8033074200240068453037b009406c81bc85c310143cb41e38bb216620decfcd0b31026601a81bd1b660d3c04c860f0cee1984170409983c636cc1a58797037a00341d4842f0c72026433f86810cd2113c01384cf1c7a2a2c2c985c50ba62e140b081951b5a1da47988ffb17fa3fc65fa8b930c0a3fc2798c9e512ca290c5278a31141628ec4cf894708ba2f440d0807f05ee3cc44624b858b26174c2e28e3d1b660d2c3cb8b849ff724843d04ff997ea2e4c7fb8ff0970b19a45fe86810cfe0ea431c8783057e28943d0892117ea2e4c7f88ff713c628245208b8514713fde5fe86329fe328a44ff8a2713b211745c146338c0a2f444bd816f12b902660f18db306961e5c0de83a9085e18e431980990ba6140471e8a251fe21a0c3368a5f1fd53fc60f18db30696026431c81bd0c66174c51285c507523fc41e384090f4224843f68a21191a36ac7faccc90ef53fce51f8a2d193e292a7f8c7970fa13fbe1918daa813306f40f18db3069618cc1a7800d0c72164c25384ff0966113c335868301313fb635b8b8681331e5c21780990f2e1f441e387769fd728fc5168a371496380459e8bd09fd32b34651409997fa00d40198009075215942a2877501320714037815f195205847f48a3f145a28dc3028b3d1c013fa65fe8cc90ef6240447f88c715ea18147f3c79f1f9f28a43858a268c6736cc0678033001a2a2c253844f09221a0c3b683dd00520f340a08632974f02cc64646338a8a2e9c7298d5902fe38ea0f1c1bd001a078c33f867308a1078e7e681bd1f9e19d40f187470c653f961be87d09fc728fc7f0cbe3146d32a65278a4d12ca28c46548b8713053f7e0d08be29fbb0ca47b84fd993fe289c6db89d89f6f0ca415f4b53990e292451a8a3d145628147db8b52837b1df40de4229945e28e44b1899d13020a6411443c5943e288c1e28fd59436072c50c43c592ca28c451d8983078a267a7d3cfa714153f4e5248a3517c628f27dbca3508ba277a7d3c9e50ade251a601c1c502bd2ff66018a290be2289a170c15f05c207120decbfd006606f43078fb71b661124225834f0696033c0af80290c623dac7d3824705161a327dbcfcd037a29540f1c60f006a00343ba85930b2e1dc4253834f089a057c33e81c4837b36cc1a7834b037a0034253844f019e00a42598797085e3edc3448179048e078c0af4fb78ce23f6c7db8a4714962904517898112c61acc0f64fb7990e101c3b98a21081733247e24407947a257c5158a4512fa07b62f58b86837b3f3c6d9834b0f2e033c1a78bfd006a0ea42178e3d0b2617142e98fd3092211140148fc907523f4c2e28639190e3f640de868902f2091c13881ed051638ec7db84070ef625d45128a190602072c4e34407920223fc4638af51ada328a0decc870b8a0ea431c8671191a06f40b08a250f4224845fa8fd4837b00240af8247037a0a5c203840b191602e27edc17f0c62057a7ecca49147a28ac2f587a11faf2cf43004fd38c721a1c34781b102be05847e98a5f14953f4e50f8fd7118a2bd452f8fd29faf321c7eac60914313f4e51f8ddb14993f463cb83830fa93f3e1d085931f9b174c52a4fcb857e0b1419380749f93291c5278a4b148235ac5174fc793da27e44f889f31ad627d27e2ca19143a389c5104fc1940e27fc5028aa714052ff62ec8fc10ec62ff27e1c9fd13d615ac49c4fc19f82129c7b24fc18b320d2c3cb4fbf85322a6a319c60f001a113426784d50b32142c1a784770c66057a7deca8313853ee67dc897e9f77291c4e78a41145e0c047134fb992ce25f44bd897714b2389a7dbc97f146e28fc5168a45149627341b786fd1c853ed61c680289f67033c08283569f63175c01b4faf80523eb62568cb09f571aa436a8c651f5338e47854fa784d20fba7d2c129009a027a7d1c64f0d6617ac4674fa19472168450843a5804a009c1d24f9f8c7a3a24579877a9f3b0ed41db8a789f37062419082c69f33067c38786269f2f0a4433681f69f2b36cc5ff859a9f2710e424b84cd08593e46014838f1a893bc60bd8ef09f1f136c1c74f8d827631ba7c5ca6900de151426d8c151b4e)) (q (ReplayFast.packedGroup 6 0x426648088ff12222bd43d089b92132293a856c639215725d451287a112421fb451090a98ef6429e1778990a06340c43318c0512d139064d78e411299428e26784290899427648088ff12222bd43cf89b92133290c5248f851305388e4c68e2312a9407650f8a1b143a2644533895698270e3c1624b11a1220c7430783a90c722c441f483ed006a2ffc84c85c5213a1e5c2cd835b01f602f483780d900161dd43be82d905860394609901d089a1e8433e8921123e1fb441890a3214b332c3bd50a3936a25fc14d8342a143091c014509d96220c7484e86730fa5427e4d3802d12e1427658887d0a13701940275099a1222c441f6803517fe164a84bca4d147e27845038a371c02117484acb951705424e52186b514912c463d98b10a12300cc5ff9016a11f0a6c1ae8342a03b40744fc508d81660b5c05d508b92ea00b44d550558cc626e280ac9c91c02271a807c9f9128e15d45264b118ede165c2c9812b17fe00d41f3431d81320c74787900f1f2a035c843859316220f247f8877d21153fc62e9803696230c7480780991f2a035c843859306961e5c067834f1e1e0ea4217908d202a0fbc130800f087610fc0148247211e1df40b085c50c723fc4588868f030a3ee448988149623171431c866d16213fc67f8901e962305840c88e5116224154525508f8ece1f42846c7690eea422e007908988764012843c429001d421650589e50ada293276ecedd12d12e165fe8a25206624845fa906b190e2e1283bc2e70626198c83b4f079e0e25e2841c99f05de260a840c54520de3e5283fcbff20fb3fcc2ca507b948241e63858a38a0ef26c44d689b51c4e26ca823c3270581403e18e8f9502563fce83785449f8f10242078fa381763232740c191048d0c7618e877d0742405c2c98d7f9f9a00da533c1a115490c7618e83a107920f7c2cd834b0f2e3a02489c91313360ba44e6491394b2299a40ad01b20ca1e8449087ed0ef63fca18ec3a1202e02642178815063a35fc1f69079122641bc01b85930b8a174c3e4840916c21f1c680c3a90c723f1c6808671208d34061d48d010cc61d6c3ae89b1135a26d47d189b29aff0e8480b9074863b0e8480b906120ee0fc41f69079122641bc01b85931f9a0c7433f866f0d0a288c6bf900ea0f30e842cd5077874241d65458036a0e3198c4d24815902a0b8483850739c361e5a838c0310742164c3d983e920bf00d468c504797fa340680e87a112422fd47e08569145a28fc6808a44a03b282c2b48a4c9ff728c45218a49154e293268cc7750bcd205601883a10132166c48985930b8a0ea4217863920be1ecc40a83cf1a3219bc34290469a3300c448984910b8a098413483a9085e18e47fd84091a321a2480e816103dd346601889130ce210bc7e483cf20de0ea431c88f520a21e84490891f17ea1fb44888ff51a3225fa828ca4d20a2260a837c04b20193fee2e28fc9190e1dc45fe8ffa902b0e842c987b30fa51d8640a8760a0db14843f5505f8062244c1d4842f0c721ecc33586830cfe2ff480f906d079e101482f8ca90cc6404c4b4506d8f661f42835ca2f148234045235069990e1e22833c9dd0ae627c2832cca3149d418e4db8981139e23944b1491388a211540058912a0c3123426a8454a0bf2ff41d4842f0c72102415f8161207e409481e4bf9804a009c1d1409981323c3c01b902917f14176307904897f31df45fc505b938a0dbc4bb505982fe091a5fccbf91f2a0d2c3cb80991e1e00dc1ef83c90fa12f7e17a8bde96232c4482b8a4e962337cc80c901b11fe2c446515055a0aa3fa482bcb13203141565168a4d147e1e8459e8e5a97f302647878bf9006d414e2b68a0897f340a45fc5027879e1f4a721ce43079e409a828ca31148629244cf904f85de389a7f8cbfd209a1e847f88920a09b27942b68a0a97f300c45fc80090a8a40347ca5045990e4114517504b9fde324280ac7b30b252fe604c800d202a2fe43078e87209200dc06a81330b2a2ffc2568215089a1aa433286750e7541261349043841e057a743c3df07c200da5fcd015013200341d4842f0c72114c1d08451004e38f42c98133006e2ca410783c907be0f645fc90430d0a19fc8248ea31d0d41262e2904797fa409c81e87a112422fd43008c87208b29043598a46a08704cc01b83df0792083c59487d11d46057c0ca86830fa941062b58942a03337cc3bd4fe9949e28c47f4901897f3083c2e286390cd619bc3388fc70ee2057c0b0903f0f4224845fa8fc10ad229145168961147e2fe44e6503f9462290c2f59024a07b25645138a29132640ee7008b9517e540e651a8a3317f2271a813c965149e28ec5218a49133e328c0d088c515ca2a9280cc9651d06274280ac09920321214813860f0cf240545ff9029006e04cc8148037206f04bc2b28a54a06b198c7fa89b4a067340c3cf502b936a26942ba892ca05309b413286a8a02b40548158133205140c681787a112421fb47fa8961194226d2817c965149a260c18289651476293454d899ea05b175452a502b8b2a0324814c037165209940af5027801a114c1d080252029390e4b28a4f146228ec4dc8a4313a2292413a86fd06be390a80ecbfd203a40962e28605118a408e57a90218f42289280fcfeb149940764f689ff146215a47f5501b918a232c57a89070f421dec5265019801a) (q (ReplayFast.packedGroup 6 0x7bc80847b78f6e23e21f3c13307a219fc3d983f1001e013c0458c8c87c72d8c00690c2879f2e14170809909b62f548138491091a435429f85af1e8a10ec1f183cf07ce2e9c2028033006204bc09590c71a4e0f925d3c405025e2e9a1f3c7690f990f461058c79006d0f3e7a285af0cfe0f3c7e383e8879f0f3c390871f0fa20f4401b43cf91e2349c86f87d1079e00da1f1c09905c2409c86a843b0a7e123426d8bd507c60f5c1ea908c87c70f8c3d88f451a4e0f9c86fc12f02560f921f3d02907cd43761b2835f12d50f96027800e87c70f941f1908da11a43663998036a11b23c401b50778bd223225d3c125174d34364db899d1472292c6868962a03726b442289c4915721bc3f6877b136a258451b88ab13352e163b682e101322e14099858b063a1dd41f84b8585c2026426d8bd50eea15940978405a0520fc2170c7ad170a04cc17084051fcf179c01a876907e110163b382e1970a04cc2e287ad01320b842d7853f0b3e0ea421786391fce10142f38035191a40141f683f10922103c8464fe7a08a3f243c38915121e2fd457a87a120c910165c2809905c216bc3d685c50a7e136c2cf83a9085e18e43e88771102a0b9c202868321a63f9a202c639085e0ea43d6809905c216bc5c285c50266174c3b8881505ce407c5fe87d11e8a14fc34580370eea0994202840f107605840c281eb0176406a5c2c7ad01320b842d7853f09b6167c1d4842f0c722e1483b867f0d0a19bc7f387d3064a434e1c782c0a0ef0264813c4db0d2e434c2274fe78cc626c44d689b70d6e3f9a5c2d0270132136c17087ad0b5e14fc1d4842f0c72436486e8b85135619c433190e1071e437c83b82c0a1c334041f650dd85c243643d680990c7210bc2d78a25204e14fc1d4866b0d062ff480f90130fa225d486e90df9a020fc286ec4db071e392286cc7ad0132136c5ea82e10b62435e85f9004a04f026401a8bff21a6026417084db17aa16c43d690bf1e8a16bc227849121ae19fc342866f204e0fa41308265080a1024123901102fe23dc00750d78062435c86c83e8a1b73fbc64650d98812103c7298c8ca1af0f3c3e850bfa0be1dd42b28bff025e41ae01a83f0a0bf1594769859ca07f002c21490ca9e1b1dac5fe4e43a08a286430088cb122e1e1c5114d01806604ac5ff859c8f4f28b452588c914890b8604c84db085e0e845b184550016124417087a70b3a04cc3d98d010ece179c01a87c707d934063d981330b8a16d40058e43006e0fb41f885d315fa1f2468083130582103c03a82e30171390e55886390b8a04cc01a85e70ee22ff413082650752390c1f48afd048e058481f87a112422fd43028a189c8704cc82f47a78132136c22a849116c60e842cf83a9085e18e478690d702661e9c01b8fcd0cfe19bc51190451fcd1e9e2e2859f075218e4812867f0d0a19bc7218bfd217e291c83587a7147142fe82290bea073256c81c8a26a04b17141d4863921b228bc5208a4f1f9217ac33586831472258c5f18815039a409286cc0350266179c2e2859f075218e43b885c3020e040c7f3901f102a321c173868301761f441e78cbca1af026486ac3a116c6434e00590cb85c2167285fc3a91fcf2ff47f3501793ee28242b48a4a9fcf1e1c48a890f17ea2bd483286011fcd3c3600582e10f661672170c0fd0256036204cc09905c242fc80b90291e1a110c78790d321993c361709017205242fc04c8f0d02662c0486590d1887a003a865cf0d02660b8481490a32195424671c82c4a02f405c78790bf1e1a4244170809921a210ec869cb01001d434634b859b069e1ab2867ca0b0ae2251a866cac1001d431617a877aa02f42fc17080990742405c72b8593218a432e35390c98a1200da863c67f0cde1cea862c26d14e2003a861ccaf006d430648f879ea17f0b8481480991e1a42f66578133006d3c3617090291e1a42ee63d80369623428c588844ca16b3fcc2cb5091a0520b8280dd09112421e8480d509197ea1fb4302877b20fb264c17d893aa03728c4841901b0c092c460138216863b09b435342e181320c741708b11088641d67ca8c8b81ae003a588c099063a183c1708b11212241f433d86790036428c72b90750ed20fbc63f80372062166c2e98c8b189e1e0405b8fc2a167299c850cb951c0141f604c831d0c1e0b84588909114aa3fc4818cac1210e164a588c03504ca09845ff8e570b36003c1a580cf08824282580c0370a02395a170cb1105c22c44848831d0c1e1eb4580844b206242cc1f8803517fe41f43b385e6a167361c8055031863a2c04225844908861eb458890910c1e02641d48639206242cc1f8826904c2003c85c90b50b8a426481a90b70f42247c4888f850ef60b9c2a281ef00c600627c2c9b5147e292c5228f8512fd323e7a78c8ea16f2934841877aa16b0c743078b111602112c04c84430f5a424485983f1001e00d45ff826104ca165406690b7005141fe37f909ca0630c74580844b08861eb4588860f01320ea431c86770cc242d4007907f0b8a40c485cc38f175141fe84883f1006a41fa6c3c3131b0e0afa85bc405048d42d618e8b0121671124857c77520092c063d68b11063a183c857867b20120c9458050b19482267451c8bf312c5246614d8918a15f1eb48488c3507e200d45ff8b11063a183c1d485930b36171483784012159) (ReplayFast.packedGroup 6 0x16741a7824702c2289481d89210f3e3f3c78386051196241c854503b97ea1fb4302877b206f264c1778976a04b0264171808705ae10a421385af03d21f421eec2e3010e10ec80841e98ea607a2171c08708520b5c04c82e315620f747a8c20d0d590f7617182d701322ac426d84550d0619ac8308087084e10a421787c9071607a431c8f5107ba29527a8c3a904ca09841ec824702c23d445168a4d147e258451b899b1dca27327a8cbfd144a40f430288c511962bd448390151d06255a171c2e31d952e9e285803685c70b5c0438429084e41840f4809909b61154248842f02660b8c8148f5114e10b8e0998fcd204a00da0f4c3df07c200dc2ec87290a15021e04c84db05c616bc0f480870f9a0f4633b8683089d021e17183d1010e1124808868c810f0b5c5d383c701320b8c7a2837f07960f241e885af0b3e10bc31c86890ee2021c6398036810f390c50f90db0816021a5d3c3d103d202641718f4505ae136c5d3903708921a343b8903b20ba42661f78d018266340282ec035006241742f38bcb001d40de04c84db05ae0b8c29f8f4507a22e9c817842f0d1240dc81dc20d0c5e1aa281bcfb9143e244c7e2502f9c72424411a817f1f47322c1ab4ba7974e11243b9868c974f1dcc34443d181320b8c0f48f450a7e0b5c26d83a90c720f44307866121222e9c1e3837f051e091c1068fa3205e28fc4b08a372076266a817ccc91fea23fc57a879f1e0e3efc7008a1a9f7f28cc4ae8fbf132d3e8e4cf8983053240ba1e8c09905c616bc0f48f450a7e0b5c26d83a9085e18e45ea844f0cd62e9c1e483cb078e0dfc14783d11b1e436a1e8c33904523e8c10683d11d013e8e5fe901f19523fd481e8901118e3fda6c7cf4506fe42447f7823506ae16346c78564974f02640f48ba705c50f763ba83ef025e04cc2b241e981320b8c2d782d7079a07a41ee86770fad0f7616b83dd01320b8c1f081e90892006c1e685b1028214fc26d860f21220ccc05d8c90959328244c0899d0e7225120f4c09905c60b5c1e685b107c205041ee8f450b5e14fc26d859f085e113c248876d206e090411a8ac9185207a47d14ac98d062b241608357066e3e9405950378eda424481b48f18bb21ccc478503787c20f341ee83df0c722b2461486711ac2083486c86a89ac32ff47214c298ed61a22564c68306663e8a171c09905ae18e45b18b650c1e1214332867d0cea2b3c1714401a052083435486ad09661cea16cc2d914950b8e26d8d61185240a483582e3080212cc56486ac880340a43bb8565025e00da171c3c7052e0b8c20085c318fa033c0838357009e3f9e10a800e98530ea46148df91fea241c46a901c9bf3293451f8961146e2914859899a9b6f265c35a89989ac3136c71d8d1988121f52614c3c70fa910065588c29041a091a16cca3f12c228dc52289cd12fe1ad437e8df885af026426d82d70c1e0b648148db71fce346433d8d610a7e1da41f4840120113f9e00690bd0f65346604c8db705b240a47f39037026623e41f885091a313f9e04c8db705b20b5c8148b650cca19d48358fe6a0ff15a484f8a0aa0d7162c35385090e7540de6db82d905ae40a404c8fe7089214fc2d790af07e204bc09290370cee1f3281bc01b01663242813c775134d3f9e5b28485186640dc1f84db78ec61db416b87b7159d31e617c8a9a8f67002c25a90ca85b30b643d98c790ece04cc7f34c7985ae31e421e900505ae0b6409980990c1e174c01b826504c236dc5588795048d36de16c87b30b8a0ea46db8775215936de04c82d718f2110c26d85c30212041c3d9860f058e10243e84c7985b204cc04c82d70c1e36dc29f87b318f21d9c2f3900b1f8e0c5c1614c799b6e0b5c22490050f66409c04c8db70b5e3d1429f82d708920b6409985c50c1e136c2cf83a90c7231e4346877507d20fc41f1828b04ca426412390b706b61e8448f903f92221e2c5114c79875219dc3e8840118f1409e6db82d7089240463b890048f671ecc16c4db785b204cc04c82d70c1e136c5b28d610cfa19d43d98db7156230cc1f483f115fa103413282469b6f17141d486391b6e42648388db3206a15a45128775213d36de23a85c285b3026481f82d89af32f144be8bcd12f52e1616282bf062a01d223ac10702120b1216cc2d70c1e026426d82d90a7e16bc5c28d7908ea36dc1f48401201536de307900b1b0e1f4a23ac5b1089236dc8578fc708ea435a7e3c03320d536de2d7853f0c1e0ea431c86670ee60fa42008663206a26c44db89b320fe26e26bccb8501320b6429f82d70892183c1d486770cc219cc63c8d7908020fa26bcc3a9089231e426d8d87174d31e633189b1135e26d44a689b912d2268c38583050f3e2bdc6bc4ba78b5e1f425c2c2d90eda1d8c16b87b7889240123d8cbcd13610fb66db897c87c70e3c7cd42d985ae183c04c84db16ca358424884850cfa19d41f182d90b6a42fc52a42d985b2136c2e180fd14aa1594097859d07e200d45ff42d989b60b6408385c285b31dd43e782d905c6100405b8db320e20f9e2ba856912690f8e26d8d61159d0f3e18a82c285c31ec428542d781320b841e781330b160c7416b90c914e10b5e1708099079e162c18e813307c63d141e885af0a7e16345c284db089e12441f387b70bce0fc41f6800f18e61424355804f1c3208cc16b82df2172))))) (q (q (q (ReplayFast.packedGroup 6 0x1f327e2d05f14a91d2621786390e92167c26d844f0ce235823a4c749159d30a604d842f0c7230a48718c0d0b3e14fc7a28fc50cc6401c4d689b1136617ac4644fc58d123f6c00788f705ce3f127edcfdb02fe43aa606cc0d1f2a404c2a250f18a062ffa875c23705893f167e28a1ea1c71a24217863916c6114c1d08025004e164c2cd90c70b8a32940048773031e28945fc8f59081930a604d8c288e9330347ca85450bb641ba04dc7491a02026c1e88683099e114486380e48137026c85987491a021f243cb874721c611140728da7020a0e7411b8c66a1b326841d78984a15b308c6559059915624823a4c42f0c7242b486c874909b6113c1e8866b20b2435a04bc0971919416604d874709b62d8c7a2853f0d5208d46094749a1b242b404d842f0c7243ac2fc84ad07421a5c1e8866b21e21d2435290d70a8a01c4034838f0052416400750f1813643ac2fc86970cd612b41e883a1215a10bc31c854521ae01c4034905ca1af198c4da89ad129a3b744b489af060a435a875d0eb07a21a0c267845121df431c2a250ed86ca0d12875c09b1eae026c85990e3088a1aa42a290c70966439486590e9840e00da873c3b91535439610886a8a1c70e8435350e182fe057c16182db0389437e10586aca1b70324069905da0ba00a286cd0ad0fa1435e3bd8acd1171432e01490c980ce003a863c5932026166a859c6970d161c6c35350ada15a026c26d8bd5089e1234478876d0e3a2d8c7a28d270a7e324c354858f040e00dc007804f01123232856c09b0e3a1a9c25683a10a8a1eac83cc59714a2012c82ecd27001d3b8e83782c4980b301477150358d2e324a79fc323017129c61dc898a8137026c6808c8f1e7e406c22980270742166c0128ca5001208743358683010e40d40e18a55025a174c01b874714e140d66808c3320373e540729013825a41ba79fc09b1a02323c34b844f08a2166c0128ca5193f012c0724c8f8b2630341d04815902a0b9c1638cca902b20543bd9081215a240447f88c715ea2f4483c879c97f326d45168a3f1496266c35b8c99167a326a206c8150ef632ec48088c7193d026e82e85c5081a021c217863917f212443358683013643546478445144a406c86490350ef63944796c06f05ce3cb2647c42f0b8a43545b1845307422894012859b203643246528ed30ef6012c17380b681372ff42e2842f191e11145129013013642cc79f8e50a027404c4da901f0626198a809cbfd2026431a04dca250eea42cc47b800f01360b940ac82c30a7e01c46528f94a18f0b9c40a877b120223fc4638af50f3a3f3c783831321964202647cbfd16c6114c1d0859b004a3294769812d00121dd42f3803503821f441728313218d2fe621786390d2e113c2288a25004a136c7908ca500962fe433690050eea323c80d4bf98012009c0c78c91201223dc162832317f14356512901b219232f43bd50cb8e162f4451c4a5994b2244c4b350c9920223fc4638af5217a327c3d050c38772266a65dc9b70772267264fccbb0772327a82ec40d20ba42ac335868317fa42ac248842f0c723b2c8618c0d0b3e14fc832901b219242cc6468323188302ec47b8c41016d432631c842f0b3e419429f8445090a159403c90c905ce32f47968cc8a1931dec480890711fe231c46a8a971c8242c45358cbaa0cb28c45218a4f20ca29d453b50c7a16632a2861d0ab1d96111451290b3071e0c4c606853f058142fe7288c8ca17b26dc51c8a41133a42de3858a86993f327c4d64cbb9976264a12dc2a1077230945438dd519c2209c1b4825b10a5327e64f89b09977265c65d8c9aa16725d43319013136942b64d683ad138942ae34b844f09b6164a854c9b7075a273a84fc70b17ad407e4da89cd075a407a840c9b1075a272282ec40d0fa1406e4da899b0772407a6eec16f130110363dd840c9a0316bc5b1440d881a1dbc3b686830f861dac31c8ddd0bb634342178a551a0242026eecd0d085e18e47658c0d1a03167c29f8d009a1b26dc5258963133a273c17c83ab1a1934065fe82e3122a2fd43f68a1917a2181451f895d02c23d646be4c0d8b2642d40198bfe94e31d54137440d8d2e113c26d8593069f175480242e3a0361e2c53b8c0c85c3277c502856f12810b5e16b87010dfe28ca16bca350e1628f20f4c3250581021e3be808681332ff448a891717ea23743008a291456329c513408785ae026426d80870852109c5388d0103d2183c21e8ddd15620e2c130803720ba147c17087d5081a091c1a790250b390b8617182e0a0bb021c16b8a711a0207a430780991bba2ac41c58261006e10f4214902520b9377604381e90886183c16b8a711a0210a404c84db0c723772130c26504c2091a6eec00d0752170c01180cf020e04242ce90911bba171417190aaa0bb16741a7834b107540ee01b90258ba640126eec3d91bb91e9e2ce80fd0b8507a616b808714e207a43d3843b1b1f40443434a7188521ab48148a71069e167409990c88f4f41840f48087084e10a416b8d0118da1e9c2df8a550faa0f2401b85d30a151e9e1ef80370bb20b821eeca2d147e17ac3d342e387be176401b41e9810e10a416b809905c63d147a8808705c610ec04c8f450a7e109c21482d709b610bc31c8d0103d20f74345828d204a0f1c3bb8f4506fe0f1c1e483a90b5e407c5fe8d8f1fe2) (ReplayFast.packedGroup 6 0x281e4eb89fd0ade24e2108cabd13f9026e16282bf065601d2024c6390136183c1088b110b5e2d9424286650cfa19d487d80491b6629145268a370e0225844da8ab109b60e643ea8ffd133637e40d083b905422a1c885892120d621bc5c982d50c5601e42aa8565140d012680485b5156216bc26d83990faa295460982bf05ce0c8c03a80490aca174c2eb858b006e099c2e29121144941663329010962343ec10884db0136183c31c8b110cea19dc5b2853f20b22882773cee71089416680290591826402282cc59f20b2198c7ba89b71202244468050598b3e0b14161835b05ce40fe3bd903f120140ae4228b5917ad409e3808bd69eeb1dec3ba8a5884433dd41104f55a0b22692110c77b061608826b8d07f20e1302e0d08c0a9a031e2c86e896916d62682579d0dd21fa25a2110cd7112a9084604d863921f63d543cb82110442198433387d51ffe0e4c2678db320aa198c88f911d129a25a437f830516fa2fa2110ca2121f6084404d8f550f2e449c31c82210896369c57e87d50cee332c82a8af30cc61dec478c9b1134626bc483870b0be223545a690268443449c31c90a3089a00941108677144a40142c985c50b2b1dd447842218faa104420a859b218e3b4c05a8c9084230844639809b0cce198487d8f550f2e449c3ea8fff07260e541cb8411099e112c10b8d010cc600242ca8077044240aa88bc8ff12122bd43f88c23129a26cc4d08985075e33b2108c09b21f63d543cb9127225e19dc108844b222d44be3cb91270c1e1a343a38c930d52428c11b8cb7020a0392893c4470cea445e57e87d4a0b315a44d34f55a1f6026c31c8f55162219d43308677222e41645129127225144b68588b952179449e8938af38cc62bcc7fa512b80fe29aa82cd11701362c4433b86610cea3d5487d8639144a4164894c9b5147e258451b899b0e162fcc5ca8a86a0b328948518b7d11e344a44d7899512b623c41dc82f920b144a687383a517c5439e4d8895d21ce265a893ce511921427e4d5909f1385446650e870b143542063d090810e164462892cead12f1448e62b8998a1871ad43a04eab871e3aaa6fcc9b5218637e2890c2d717d1306660c89bea23f26cc016897ca23b26c4016897aa23701340074f119e2225f2579caf31c8134be69789b8a23326bc1d689c68b2b04c409485949a6334c44fc510f97861e727aad119221e3d5458851198136443c2258b110cea1d1c86d859721f3175c8024f559bf63d542a290f9006d445e04d8b11222b19d4857511393862f5c4d551118e8e436a887c09b162219d48518c92a21b0d9454389669bf712cc6fd510b840e44261408246a1cf0a8417c90e6822712cc0894d299a52272a588d0fb0f99096e4d5825b13210846851844d16221a9c3568267004a002410880330e75441e2cb859b0bb22ffa61bc341022e030a398ca1b169a275a19ac019066a07ba1f3c73107ce30dc4f34203868a0d0c1298202a20b032401451038f52436a880c037019a43fe83c8028a1fb0dbc4d050fb81362b3c87ac4490eda4012711c9a7131a26fc1d58e22a08328745528a1a9c2f03340074d01a1461a3e13380368a1321bc43c41739efe05ca04dc68f1a02026c28480330bf22ffc256879715fa1f543478d010a1217e41d080e500662ffc25685db1c2d406e0408da895972b2c3bd4731940e41044fa45098a121a3c680809b20361a1c3988445216a3ffc3d587d4a0a3012400747319a020e843988592a03714243478d0118e643d485a87710ed6179a2ccc33711e914263478d01191e026c043842f0c72166480d845307420094013859b01b2002410e850914aa16fc05e8bfd0b8a174c3ba80370f2e1f541ad8413072609bc828819705ae43ec3ce8921123e2e4c4188627184a26ba553caa7143916663478d01181a166287dc993132e266c6b589988b3316643478d010136114433887970faa0e4c80445998d1e340464785098bb217545ff90c701ca2952108c0d9042214242cc50f984ce12b487286a9040e432a133c6a704ce1ab282ec2ef060e24aa76ac9ad150e264a347c09b0d1e1f325e1c8f10e02266464c89b291e326bc64c89948e9305e40f7473196c6114c1d08025004e166c6528009042d1a3e3a48ed51786026c3a4868f0e621a1c242848d11e21db476a85db14aa11142a2905d005232347a7800f042205e401b81ad02bd42364c9897705de0ad282ec06d19193b5604d8ed50f993e360bc815e9ebf02cc05b832d02813b5604d87490d1e1cc43438ecb091a121421786390eda3b542cf853f1e8a1dbc83c908d1ebe288c82e8c8d143225d487c89010ef60b9c7c68912a1f3231c48890f7178a1b047a489ae9ebf06147af82c2a1ef26cc5e2897ca0f31cd410386a8a0ef034c007505d945a292c51b907714893c863608eac9dab1d24347873101361a1c76584450a8a385e3d490788e6319c463990f50d2e113c85586a71e421cc409680368d1f1d2404d842f0d1243d4347853f1e8a1dac34486391daa18bc35482371c2d1a3e3a4809b0d1e1a2487a8445085e18e43b58ed50a8a01a4038862f20b93b5680386631b6626b44a68edd12d226cc76a8609060a2b3656688fca1eb31cc5b184530742009c35685f90422085a614ca751d591d2604d8749185143ce0c282bea1c7264c0e589989fb7072c4e547498e92)) (q (ReplayFast.packedGroup 6 0xfb40248631010e35b4104835107163daa776d0a51202231c5fe91410c6636c66ee860499473644114914322a12a2e024808703760b6431883ed1516343c2cd80cf0d0e18e42fc8fd10b8a10bc7e48ca320d20d6c1a88209041e00a401b8d81888a3f32651c915121e2fd457a8ca316270b5c3ce4a8ba29635b21f6c63105b20124043910701aa2c4c1f686830d2e2a2c01b872b041e06b4143826e87db18c40dd87ab07d931ce54b8e9487db01240438d6d04123bb41f64b13809218c416c81bb08a2021c31c86890d0e1db488380d51626176401b81ad019e2954222802902f238b2627ca3f1496450c5164b13885e164c6b6849f0ede08240bc8e2d06a2065c1ad838b06fe41147dc8c731f76026483442d98376012422886390c1e18c400482d90cee19d400d83ed189e1f243cb838b071a32dc6b68db1214601dc2cd85f9069a057c0cb90250b8a44fc19980bb201e3f8c7fa8907162623548898b81228e27c2627c1bb0c1e18c416c867707da19d40248451010e18e46c08d0f0b3617e4627820906a23dae1bf87d0989f033c65b85c5204a410c0cb8c49189e28fc7f08a4c989f313c067801b074e42bc7acc5c50eee3d642b18415082202e47b5911917d13dae4fc8575128d36060a383390b2635b424f8bff043e0824716803509c60d440cb81c506fe1dd47b5904d1b023f4c501856d13b93f4e5f191369ed728fc52689cd146e425c2f883b307622e04385802f11a2214446c82010d3d3606665877b120e1fb446a904d1b0225ec5198a03148227744e4845d04561e6c3154d8199961dec48388d5170244da1f6c0490f56164c6b68bff041200d40f142d9809218c40dd8451010e0fb47e8860f05b219f452e8d6d1a1e17e46c09025208536067b581ad1fe21dda6b6c5930b2e133c067802894bb18e41048e2d06a2065c7b5835b06fe31cc52c8a5d0ef63f4c48388ff11aa2bd46b68d8098e731cc4cd4a5d94b21dec480890711fe1fb448888d515ea297416b879f222627cc759c997075e272252eca3b1306290c527913d13e50b6631c868d088e29742e28d0f0b36033c014820906a20d6c1bf909305ae0b6468acccb17d129762cb80cf005208248a4835087db012431881bb08a2021c7599107019e1db43b7860f0c72133c5ff8029006a082471681e306a2065c33e835b07160dfc8518a5d18e629643bd8901120e218c46a83ed05323452639ca3f148a44bc5254631a0ea0122317c66b0cda42ca0ddc1bb0092021c318862f167d18c60dd80491c1631cc04386312156133c2c8835306b208dc0148105006e04c41f250ab9cae003a318d0cd009106ee3188049229a19ac85586970bf211443368e57001e113c0138195204a06ea8a8ca3f145225ec4ae899702de384a8a7c3051d3b3a74302514d80921dac7e887cc988f2e2437f8c46a29708241a8838b22930dfc3e751478aea24fa0ddd043037600da318c0490c1e31b47ca844b01ae033c01486311c5a003a736c38b0f2d38b6104815e8fd70a643f54ce782de339c3858e2d1cd9077e0ef826e9bbb37744b15145945e258c4c081ed148144f689e8a49207a274289ec6ff0f3608ac4e54f339e662662889c9c7075e2652843c8d90d3540f61b78c568cdf08541ac44518092021c228866f09b614fc7a28fe99c7230fc848466f8efa19ba6c8c993138a0ebc81e4b8d86fa3fba337c04908a2021c2a28e5100e201a43378c9096c71124648466f888a38e4014910b06a11146024808708a2136c5b18e390c1e0d441a982c501ae444a228c049010e421c72b8ea3085e18e46c8845308a200947f4867f0d0a19bc0078e3d227a0d6c1be8bfd208a286430088cb118e245c475906912c628e45238a41139e1bf45c6513d86a2056c04d4fe99b2211440248ea31fd219ac56787cc9fd336440248ea308a2021c8438e57085e18e489e8683001e38f45678a550b2617e42e285d3006e083c1a8835b06fa3fa48a08a1d1cd2450e5e88a7516ed39a652589631472273c3858e68a28328b44ac89c51f9e39a289fc0370372410a89ecd910092021c8438e570d12003c0bd8a550b2617e42e9913c9fd727347f583af13353fa67f48a4ca27b410c0d68036a27727b42b489fe9b230124751860f1b2219cc33c8c7f0fa61db4108512797262a9260ec9c913ba28cc501899708ba3072849ca4f147629244b289d11486424c616c6fd185936463078049010e421c72b8ea3224e3474332844d004a36443eb51398dfe2662821d043006d449e3078049010e421c72b8ea3224e19d422680251b222b3c3e8513793b615b45004e6986162fa26c8c37d1b2239a289ac71d1f5d449e0248ea3010e421c72b91270d1a30e456787cea2671a9c133873aa26327dc2b989e2a25f315c48a8b930fda2a9451b90c5138d297652e899aa24f183c2238e3921220d441a9911394a2442e104800ea10f133c1d08e390c1e0d441a9909101ae294410490868bc700d42f15071a0e243f688c91129fab28945118fd516a543ee51c8a2f148e258c4e7899d20ff1c0460d5071a25a24845fa8b931c8228745e88ffc90d721ac5274ffd93260ee481e40498efa012260ec3af183937e64a48b9d12cd304e8638f9517fe2ee6019906e96cb099c6fd8bb890d726e451d8a4912ca2744435899e9623289c4ad89c711ca25e255eca750c01) (q (ReplayFast.packedGroup 6 0x110c0248bf90b3a035c007820910ce1f425fcc58f1c611ede8448bf901ee16bc3db8f4509b6021c2178639009211441e88ad117fa2e9406b800f04120d441ad8c4f214a286448088c71fee36c2568cf45041a2b425fcd08901ee3d1426d808700923d9c1a9835101ae442a568cf450d5a29962c78ba490cf0a3c7b38246902b3d9c1aa459594ee272210ec77d0439103633c821085b7288c4d58ee71385087670d8a650baa380c10e840d085e18e416d85c50b2a35a452645958b8a289450c8a1f1ad6287216dc43d1dda288210ece1b05b6021c07b858d043a2ac45328ca9102a1cf420684db0c72165422a866b0d061f244338a3f149a28dc5168961139a1c2c60d8d2a90cf17145128d7f12421fb43bd86310eea354c4a58be7130916565108661043a19dc70d808701ee16345588a65195220542e286390b2a0b6c512481587162b4216dc7bb043b103410e8a550baa1f3210ec0f709b610342e181090206041c0118e1b1c0600342c685c50b3e021c217863914ca175410e845520ca19ac341818f1c62219c40a421d94ca386c2ea8e03195203dc26d840d0b8604240818107004600342c685c5010e18e4307843d0cee19845fc821d05b52fe62ea85c506aa1dd412e87d108320b9c5fc8a3f149a266c51b8fdf12c12fe62e28a2520ce2fa438589db0ae627ba532ca55081b380c221843b1b1e299407b85af1e8a14fc701843b0886386c2e284db0b3e10bc771876d1ea61dd431c8a2517f210341738f590cda3eee4ab8fb185f226427acc68b030a0b1c1c78d7f123e24441718a229ea7171421786390eea28945fc840d0ee240dc4d58a231ea63c1c777897a9ea70d941779143132d299604380f70b1a3d1426d85af1dc61db4654820514ca0d52771d0891c05386e07b858b04ce32a452a80f70b16099c08980370bb616bc3e680f70b16324a701c0f70b1a136c0438e310091360610483589953174c7d841bb9ece360401440f78efa06ec21480f70b253296148831908311ed670d8ee281ef06ec214800b0f6a03dc2cd85f920e503de07b8f53037503de07b87cc902b205480f40f7885e021c0dd87b5085217e416c859b0016386c65280f71eb2219c3e84c9b9372293c654835f13a1219e2e286391c06219c335868321ae0c4c19190d490cf380c17386391f7619b45128fc9136a292c51f8a2d12c22fe435b83131936219c4bf4fc9944a0b9c206831320113eee31c868b052210641738319144a10345fc4f598f9a10f4307800d001610a42cd8ca50046087407b85f91c36431c2e286390cc219dc812803705b70b6c5128a211afe24843f682c5214935fe840879c85b719dc330828908321d1c13782db03851ed60dd84290b36033c3da8f61205a06ec214859b019e1ed47b085f91eb235fc01a87710bcd35a651f8a2d148a1acc6b44f618f2e10fc7b04f59837610a43da8ea305b217e431c8f59087210fc7dd83831f9a179c51087750b8a289452c8fb920cd3eee3cb87b49f731dec47f8af517d21e8438591129eb306ec214859b019e1ed47b087968f6b06ec3da8f538baa422452a47b58f6a1f326b4ca3f145a29146b48c9a9b03081488447b5837610a416c85f90b361ed4624c66b20211ed606787b51b023f9431c842f06b632a43e88f67087210fc8128c489b031104532cf670fa11ed60438a65144a0d440fd87b517fa10bc31c8d81149628fc51b8a2d17a21adc38588c511ae1a6a6c0c3510f6a360421c843f1ddb27ac755c57313ad36060148205046a00dc2e987d11b0210ec52a4d819d561a2a532c7b50eaa1d1c043842f0c7229943419025006e077c014843f144a31262e289eb0bce1dd45108c4912ea0bbc2b9898898931dec5f489011f9e231c83d8bd120cd077e10281df048d29963da800d0d16064421c843b005220ec1028d7e8f6b183c21e8441204a00a401b820510751a3e532863185ea0be44a7434d93922d5c4cb42d98bf237ec34741bb8efa0b6402480870c6231240dd834d05b218c46fd8d810f6a44ca6c0c08700923604318434d9dda021c02482d90c620d3471e85910cdd0d361a684cf1ec63d4c1a6859106b2083401483810fa13bb631882d90092021c7764f539516003a624c34d099e0d342c8866f06b208341098029020a003c6248b009ddb36042fc8f529b0316441a94ce7820a013a65ac1050a890d362cd834d0d593126098804e9517176c06b8aaf160118c616c80490c4208342cb80d50b2612cc0438351158209040078b3f196a00da1f6c71d0d510b6654586310092021c7dc8d0f0b3617e462482d90d061e5c1a687470eaa40ec0d6826e85b331240248fb903760fb416c84510c721e5c2e2842f06b60e0c5128d8112fe28fc4b08a2d19ce28da6c0d0a51202231c5fe8d1522823c1c302816f12b61c2c4ae4c4980923ee468785f9151618c40438c490d0636041a8820f207536065458c4907a2009c341845100923ee4687859b019e17e43188087069a0e9c14890050ba600dc0d6874704dd32a65188a432286293a624c3ed05b211440248fb91a1e166c06785f9037618c404386390d1612446548351189222dc10490431b0200a2654cbfd19521714217835b1eb245047768a3f2286292a7accd0f0b360d341ad8bfd1952033c2e2800906fe0654014844500ee057c0cb8a550eea3d647f091509f73) (ReplayFast.packedGroup 6 0x23fc46a8af51c82386c4bd897912ce2fcc4a44e1b9c3636744ad4e1ba1ce1c2c5438d9d1295380e18289569b63256c4bc8d9d135d35ae6b587cc9b1f1e843ce8f330e02444a6c0c2d70f3d2a4e1bf8a929aff0bbc5f44d7191b21a626b5c74d069535864808907122223543c390b09a573d142cb4b0196022b025fcc7ab0b2d0f46120840117f2317a1a5c3d1009218641a58d2b030e3582695c3d1009218641a5868d1a5606046b0cab11fa134ae30c8c9b0faa22dc0c682411cba1f3c6298c6d87960f2401b456399963ee47598c6c869728941a58a20894f06845f9829910e236fa1a5c67700920f4430c8c9b116e1f2433a801b0c7234ac004818102b22ac43cb87530e8e1d541c6802909c2129c6b083a90696165c09985c50bce1dd42b183330a82400482b4d6995ea286c7008a1c9ac30d641378ad09a5719dc1e880490c32326c33a818d04821e5c651c5af1dd9326e751818b156131b67df897a98a7063412088b706a1141e25a842d0d4e141c8994c4f9c7a08540af84b30d5209ac39d4c4996b61e7a1f3c08b07cd30767a285489833119c2164ba78b2e164c06784a900510f461e887cc970b29045d78a4694ff167c24f859294cb035c5608ba506a616747a2810909a2170a3e7ca7f001d0f463e783d10cea29925a9c50b006d2d361918f9094cb43e428587b7006d1f3e1e887b70a1619dc024803701aa299430c818b0306165c2ce8f45095a12d471885c3001e04bc3e74a658a161edc01b861901aa22dc3568a65095a188445b8a65005204241ab4a6584820d5a52ecf451dd91f3e083804e8f6f1c846e047a7a052314a285c4b30e3e1a9a1e8ca250cea0f44802421d8012035c5608069043a16b40c5909087a319d4285804907a218be5348c9087a3288433b863914361dd47fa890711aa0f42307cba51e8916fe404885504f5147e1208f448a17288422ac6751dd9102e257803687bb009c76b43d192ae28745f9899081ef332c85288ff0fda2bd407b421d8b3a134471c81df86a60d5c132821881ef40543cf8f0701ee38041158a3881ef08ac520404983721d940dc876b0091021e01b80d50b39012607b80490b5e31b40dc40498372087407b81df010e01241e8862f0f990f4626d84290b3a03f4769800b01b21dc4090859f211210bc31c8455092219ac33883dd0f9e35c479f83e6810f03dc04383d11e8a29941e881b901ee136c0ef8771010e3d1429f8fe90b3e10bc28586390ee63d4482283dd200a19c420584068a1731240dc43d18a3e077e82c81b98efa06e456781b907a20e8407b84db043a183c2da8bd51f8a06e41e883a101ee136c10e860f0b3a2ac48308bd5010e0e2c7a880d50f4e1a242df850b006e09fc0ef47a783720f441d080f709b60874307859d01aa2ac41c5906117aa021c3a38c4f06a1183e0dc83d10a3f08747654427939a0dbc4bf43d183720f44024843d084e1d9c10844278372109c52a44779b4e2e12213c0f707a2012421484770b6a0874213905e891b32ac6974485936226e44d789a116ba261223bc3d1009210a40dc821d01ee136c3d34221a02e3d541108c1887a306e410e80f709b60f4423b867921461ee43d3447787a206e456743d18efa0f42226c9eb12ae2874836899087a30f4430781b9043a03dc26d808708ee2ac42da87d503761134242848d17f216fc52e843d17961eda226d0a3089a147c7a884270b7e16742858ad181aa00da23bc0f709b6021c23b8029019e38c252eca650a151ede01b80d51b02003a23bc1b901ee136c76b43d18c1e06e410e80f709b619d4851844d084e167407e80d500520f441c587530e8e313c41d43d1837203dc26d8675214608743d343c592f62dac4e441b987a21d8c1e8821d01ee11dc3b387b70b5e16c42cf842f0c7206e4024800b085210ec2ce80d9006644cc5fe8a2316a6232450c41b987a2087407b84db08ee2f543b387b70b5e3d1429f8087085e18e419c8fe915a216fc7ea8ba5091a10ec34280d70b1e0354007850b041200dc1e28351037208f4137447787a203dc3db85af1e8a16c410e84db0b3e021c31c860f0cf619e4221851f00922fe43b485bf174a035c2c780d50ece11dc5118a5d0a16003c0dd820520860d440cb835b1436424c3c582d7143e24548938c1c94bb16fc23b8ba68f6f0f4410e80f709b619cc3b3867f0d021a5c2d78f450a7e16c42cf8087085e18e42ce87b714ba1f2c64d876920e1297600d83390ed203547d287cb028202cc7f48f311b2208a47fc891514ee28723dbc3d10ce619fc81a44518bd22d321e8c0f70b5e3d1426d808708a20f44343843b00922e9406b800f04120d447b387d687a30f443b687b688a343d41e8c0f70b5e167c043842f0c720f442288687087601245688d6088a30f4407b85af1e8a021c3078449088601242288bf914ba322c5d24bf994ca3d421e8c0f70b5e3d1429f85b1043a136c2cf8087085e18e43db8bf917aa1dd41e884290876167482f8f510d1603546518d2b030a4242695d0651fd63dd448088ff12222bd469587871aa7287435b8a189a57273c51c8a4116ba2672651cf6706a21d4c3a38c4f840a2e9a1e8c7b701ee136c5fc87750b5e3d142cf8087085e18e4024845107a20ce471880d70b1e003c7a8820920ca0d441ad8f6719452fe607b85af1e8a087426d80870c1e)))) (q (q (ReplayFast.packedGroup 6 0x18e40bb847d0cfa0cf419d89910c7220cc3bd44c580d60b1a19dc33b11fe2bd42628a39148e33fc4ce44c591fe2bd42628bc309ea1e6c38689990e022652386c6fb11fe2a5c57a8901106224441508ce10e1a1ac46d786dd0f0e038452e87110e021c244ad89ef05f2169c6ea88528e23257c63c8a348e1b0a8447f8a97120220c43f685070c321aa4353870d0316060c0fd84ad06b60d1c0078029017a019402782c100f20b9c53544c591fe2bd448388d511de24044888a870f3e1e744a58999132a0eec6ad888d0e221e243c3873f09d20da42628cda8e2326544cc86b10d8a141c30c818b0306085c00784ad007200a407088011b2a1f8429ac5f30c490cf64d789b3129a26143888701161a1dec3ae890711fe235457a8a9711550cee2bc82d7225a0f8c19d877b197a29a4478891f122225943c487871312265c4ca898b0be214d419e498985420be44ad895d12a614d469c49659b6e0be44af86b512b923c616b8b131b022a1c1dd83bd132e26644ca8db713161a3444bc5690ba11a3627484f111da2e4c5c1433b85ae240448388ff122223644778af5162636045438997133226546db85f118ae13a419d43e3935e26cc4a689b107a626120bbc1d71ad6055c76b86390d1a06244788d1f0c3236bc52e81772262062468f861907c61dec173889687c71b6c358890111fe244457a87871cd6167c4b28bc307c634a24b2c79d18460f8e2e28bad07c505de0bb89a291e331644b282d711e228e452089e3148e42f44ce8bbd12422e4c2418b8291e3259416b88f1150e247c48887870b3e150477648f193121c4c4784965934615cc2bb89a514d224b20ebcd6b03ae19f480448ab935e25344c28701161a06847388dd50f3a17cc168862b0ab613c457641d79972075a287c0fd0b390b7643189111d5a2b9c3588ac683af055c34681d71ad63b5c31c82dd180a0f9c48088ff12222bd42878cbb077226644ca89670e023ab45e2879d0d62167c2e285070c32164c2cb817d030e12b400780cd0051143e47f8af50f3e34dc688890112221fb41b28ead0d621c3216ecd6b180a268c4c2856d134e055c31c8d6b12d20bbc3bd890110c626bc4d9870117d2171434681d71dae0b744d2850f0c32347c36d8f451a56210652885488a1f05840c382b71e8a0d8216ec54d1ad626bc0ab89b30e0218e44b482ef0ef623fc57a8a971baa39c448388ef17d2075c2bc82dd0d6213a42e842dd82ae18e4177877b1202218c3468d6b1dae141c739861902c205f40f582b7173e003c028892d011a02da0ebcd6b02ae075c33e8a5f1ad6055c0eb86390cfa1dd42bc82dd07ce0b5c48088ff12222bd485e910d150e448c4cb43e78ef60ede853897485bb0b5c4db89a3135e26cc4d88969130a15b435a82ef14de2bc45f4909d0a1e0f041df85d083af18e48038e1b0592198c88e911f0d6a0b5c4d7894d12d217c41828a6f15e22fa44808907213a244446a811f18ae2f347cc84c510f5055e6b58ed70c7219dc33a81570da2075c52689b912ca279416e861902c2062c0c18217095a12d4014800f14ba033403289f9009e0edc3ba8f34876f01e45268a3b133e1ddc15081a105f202344208011128d0b7652789b90cee1b4476b898305360d9430c8a4d12ca260c182863902c2305a0ebc1570da219d433b8d6b1dae18e41db861902c2062c0c18217095a12d40148a5d03ae25844f089b5001e0334032804f05ba1dd41f342dd80f228dc4cd877705420684046894300220bdc42041d79dae0edc0ab86d10c32062c6b581830cea19dc0eb818b03061b4410b84ad005212d40078065019a013c16e82c107221f420ebc639042e12b40148a5d03ae254c2b9895083af085c25681d705ce32f417c830b1f22261a0ebc217095a00a425a816103ae2a6c4554a5d80e23072455c217095a00a425a88ab12421e842e28e1714ba165a54dc02919560ee41c78989001e0194160832311e315dc49541d7934626bc4a6800f130a1c44066806503421dec02789070eee1fbc04681d7002224b2386c87912420d043cf81fb1bfd0ede6b583b58cee402213dc36505360d020bbc573134905960cf816482c72a1c4a58d9d12cd055e6b586750cee1cf431c8177149a26e40ab87752099055e51d8a430be227944b28a4d210a267c2a682a105f2068454d877b076e0ed41d58901120e23fc69c87ef11aa2a5c4f98f1505a21c3422c80431f3a00bc40687dd10b620840ff815702c6021413d8d2282ef35ac33a86770c7205dc52589e3225a1dd4829417791e235ac33a86770e7a3b5c2fd8639222a05da19dc36706d20cec6908cda99731dd452f4bad94a2165a0bbd12902ee1dec65e871310670be44ab4713931215cc66c4711929a0be44c24177855615e4480890711fe1fb4488883111aa2bd454b8e411c062eb44ed8a33132a0a8417c83b91baa2a1c1668ce10e22066441981770e261a4c3c44713946623fc57a8995150e0a8470182f9152e375438888550e26240441889110772338448387ef06be0da413d8db30ffa32e46b085a7127a167c72889ee975b439c5f9870b0be22e0c7008989175a1e747cc845b077a174276bc60b0371380e4ad895d216e252a6d9ca33132a1af41508dd5150e1c443fe48f18c7235ac33b867520aa36cc77a88f11c061dea478ce1b0cc623c270dcff5120e) (ReplayFast.packedGroup 6 0x1a2c31c805b003e255a12cc79d123e2364488892117ea3bbc72d8bd116ee2b6c263822d01ea13b4674887e839b240448388ff118e244446a8af51cb62f4453b8b7717063a4c700822d098e03d46ca401f97fa11f400f830b19820964385879d17c624840e68bf51cb6288a12cc2f906161c2c5fe847d0af20f14468891f1706380412c88c51196235c19f43c58af2231c4888a2317a22c8453b8b77098e14e407a85aa867f13c42a8833f04a62b5c690842308c61284441889e867f13c408f802f101a221c45083c30552118c4038423067e1a7a12ccb81170607342a88e5b14121dd48584257918e2444742401f8e160aac2bc877b1f3e2fa4480890711fe235457a8b831c02047c27888d9033606840cf870b1b1a203412b884b11422f5c154801f10ed095e08f84f111b206840cf802f101a221c45083c30552096443b401f84ae007c1008d1a855313c42ab842508c50966153833f19ea108c56b42579106212c154405b82ae2862010c15717fa1cf431c80210f0a016c5148a3312f625745c3816f060a1ac43bd80491202218c12b89f1003a1f244e4401d82de0c143bd8901118e18142188b870992241c46a87ef04b224243f888ff15ea218c1e28715003a0ecc292401d860a202446f86cf003a3d2c14f88b08a4b08c436788df11c22024402811106da0fea1e2c16f060a1dec48088c70c0a10c448388d50fde0964182877b120e235444686250c4e23fc57a890117d21e7c278811f1b1a33d42928df680b7016c50d42578b5e15243cb80511cb1016e01087c90042055c31c805b0b5e1d3407bc0490a81016e852890711aa2e0447f8af51c02095c3858d15170613c448088d910c6231c6658bfd0af203dc02d894912d625bc6c68bf3111a0eb45b9884b1106149443b82a98552000c25086990d3e1aec6d0405b84ae047c2788737078a253c4a98809005e0ebc5b987fd107e016c70681a8878b1cdc12b84f11b3a2e1c0b783c481ef36443ba913a8043055c31c80f707e6008451c8a2f1482258c83d8981060a1dec5f48f9f120e23fc0cf81a111aa2bd443d8b82804303dc1f981570d1618e435c80211439052644d843680432ff44198149059214cc5fe847d0e1622ac35b802111a2247c3ba8b830f3a15444aa8b8712e10086463891111b218cc72d8a7716ee2b6c263822d01ea2efc010889a91571c2c4ac8977060a1dec5f4890711fe235457a8b831f3221ee70084f1023e36745a846b98d722872419c95b12f23fb451346b99866052229ec3c706a105267fa8901118e05244ad8979144e10760b78e5a82933fd448388d5120233245fe870b17d217140a98959173a264a07bc15717fa18e42bc80f7214a240448388c711b223540a48a39145e290485489cf12c639a483d898117022e0c6ee833907621cdc5c384f1078b363430286b91096220c20e8da109422b5a0a4c63902ae429448088631222231c6658bfd029214f451489c912f625741e2863306de05bc2cf842f06c20aea29ec63902ae429448089110fd21c2c68a85c51432054e46c891114ee29fc56d41498c72055c66590a51202231c48888630a7a15e40a480f717fa0b240a9453d97fa28a44e4897b12ba27c41e2863306de05bc29e82ba82a74294480891102a61fa64bc89c716de289a0a9d0a5120e235448088d9122215e43858b811706345412b84f10b8a047c2e8855710ee054c3f4859f0b26127c56d8977053e36a23f4c7870f1629dc35e887b12ed158e3a681b88293429447f8af5120e235448088d91222231c07b8bfd1b22158c6558eb3222642c43198e931cb61e6c35b8b81170629dc5bb841d098e08b40a48adb0d3613c43f4820087c7119c00743b5804e377a1a5c30b061a249a19ec189057d085e034854882af055c5124163876a0f8a0abced702ae058c36c8619067a0d2c419817d030e085c55884ad11133ffc3ea48339dae055c0b186d90c320cf41a587d520120e4c1f1c18b1562317a1dac2410db2060c6d384ad042d058e510816302ae0ed41f1831307260afc306880b831618c65588796876b055c76b83b50cfa3bb4262c5af0a810f8e19e87d4876b0d2c80441639442055c76b8163076a19f41f18b070dde297477643e3831218621dac163067a0d2c0ab8ed70c720ed4583860d0736131416b83e30ef62bdc31844c585ce131465e463185ae0f9e5438990876b0b5c405879706b60e4c88b83b507ce32ac49287f1106618c43bd48339332252c676898690172ac4389c18b0c3112164d98a871331058e0ab833d0696058c33e8ca31dae150433e8eec87cf308c242416385ae18e47fa83e311fe2bd40b1434b867a055c1a58b070dda183406783e71c76346458743e782ae0d2c58385b5019e0cf436c863907ce22243ea43e787ce2882388c49f0d310f9e38889210fda0f9a388c80b16251c3646e8922867b055c76b86e306960cf438686190316060c558821718be12b46d3470d8e1a055c371834b0f9219d433b8a37136a25844e68a3f075a3804490886f181642bc4cd470d82ae1b8c1a5833d0f9219d433b8ed70c7242bc1da8a1b21ce1c2c8568cbd0c621c4a1dace41172a121219ec1570dc60d2c1da415782ae289219dc5a90b4e1ff20ebc59d01fa36ba0abca2103ae055c76b877502ed022e045800e82ef29545348c8c82af075c6b581571dae)) (q (ReplayFast.packedGroup 6 0x1e5c36f8a8f0dc22dbc03290c716e712d40074b6f819e31ac4034b5186420e4c8798ab0964300143ea4af7830a00a2576c8bf003d2b5e00287cc958f072c50f4a9b94d239447c78fee951306b47c14a7f842a057a53aca47139e409c4db49e38daa219a46bc18f02b620fa002c0051449225e104817f10751e6e0a58eea8e2331944b7462f84ca0d4a2b1c20506a1156e46b8710890331943908cc284b30c840c281ee800b00143cd85af0ac61502126c35d06020fe20e6c9ab053625d2002c1571432288c50d85790c72001434181cd0ab60964317892117ea2e4c50e8bd109022e0a077c0ef049909664ee870b0f3a096484a462f905a1e722adca2102ae28643cd80050d06156c44b8921123e2fd44888a23143617a419f862f1b2623da44bc55b039a001434189ab193242bc4c8455b800a1a0c31c89e3112e156a52cc975149f0bbc6aa455b8f36073400286830f3a1e8437d83a90ab5210625688408ab72cfc802855b001e12d435788bf042632a400f49e38f36001434181570c523d142a081b90d2e3694632489792421fb4478462f97ea0cfc317479b912e288237bc327128507360e68a208c531b5c31441cd82ae286451188970f36055c0028683039a293c4f181b909ba1bda527c15717fa17140028683004e008c52781b91c422f5419f86970d62003446589170f0e167c818905f2009293e34189e38c7218bc47849e1870a43ca1b3c6cb06ce1e220e6c639039921063a984e0839b286c0e68a1c8f371d343cd80490b8a225c7a28d2b0b2612b442049b188fe1ff24b7c50b12dd268e0068f7c9313003c4b7c0370e4243923cdc79b1445237e25a842d171632c23cdc5c50f36225c02488df0b2e25bc025854892df165c7338023004e444406c48df8f36225c00286830c72167c46f896591e2240448888f793562f144ba48f18ef642bc1db48df809222c6341862e915705e41058246913712d445f479b8e9a055c3cd8a1890cf12b471e4833820e00a23cdc005112e286c2e2801f0c520834013883302f2349c7c688670f3520ce2e2801f041a20cc0078f6b1cb9225e00288878d063bb243dca651dfa00da41fc807095a1ab2419c4b50a161edc04348079f5200a23cdc6fb032e06bc52c8f9e8c530e14146820d030a091a2b4c20d1a4e2a7c7d1455b81ae299458483590bae084c01b4005800a288229cc3cb006d0f0e71e8c8a86272c8453a8434800b055c0028a18803f3d14310401d896a3062002c01f000a00742d786d301ed00763a6801c85533d140cfc0710a89007650d89570c72055c345801f000a008400e819f05521dec18289748553198c01082a911fe2bd43d083a90625076e00981da862726ac7b386b8833f18e402482a914d20c4c0cf877a8627288c47f8af50f422d0448088c7023a2c841d485391356326466d899101c20c4c6c3802911ee0aee11a817f0c510aa64ab82a9214a332c68a890111fe1c5438b8af513861e841d98a791446218c48888c7023a2c843ff837312ea1e2c0b780f305750aa61548e8313850aa647f8af50f420ea415389c317ce26aa153ce390d71096e5288544803b055c345801f000a008400e8a1a80431b542568519088a16b4270401d8e9a255c02480050c72007449087ed0ef60c1412d8974803b01240ab801f000a18e40108e830ef60c144e1801d1dea096e534819f82ee1dd465e401d80921d1c00e4021809217a40ab868b003e001423e86390af2241c47f88d5033e1f441f9802104b61e6c4468625173a13c408f802f101a221c45083c30552203c2e882a71b51096e804879f0df6241c46a819f120223fc54b85c514d2156c2cf8f45043e288c4138831122204743c58939061e26ac1b487ff14f2173c08c89fd0eea096a010cf67003a1bec3cf83a90d7100767b385c500420074310828f041a349c740401d9ece00722adc5971cce085c2a490db2019008671c8541003b3d1410688070d55001650d802102ae007c34580051432255c36980490c72156c00e85691ae9201e2c783568ad33a0c5f388ff134a2bd43d083a90ad100766608e8311fe2bd400e455b8da612b428c85b309c100763d085e90da61e14348873d003a156a367c4ad0a3213822b4c6b918c63ed202dcda70f2d00160ab8a1912ae27ac02d863900422fa437d801f000a00947d6455780960b12002c63902ae1a2c23e80210aae270c3bd8be90e2a15a400f8a2311fe2bd43d083a91202231c488811d164200144ba85391356336c2d48bc68a730e3c29c8a888d730d4c29cc351019e14e2314ca9f001d156e4ba83a9075a26ac7518c631561008650d802112ad10d636583710f11008631c80210ef6016e52a82f91aa9008602d802105f2156c4f5402193d618e448388d5033e17a447f8a9715ea15e421a88270042156e2b489910eea27f22abc3f30fa1067e0cf87171d11154626586008a730834014452592121fc4480891106e639f43c5411d9222231c3648dd11e9100162f48901118e0474590890711aa24440b783c50c0a1ffc3fe88010862227c0028cfd1bee1f8221ac5e911fe2bd448388d51d261e6c08f84350c49128625684e0886b13c444b43c586ee39da00fc01f14390cfe31c842f174206e20cdc2351d490016002819b08c618a208ec4350d921802010c1a10c520b4c2ad811d0ba1007e50d802102ae) (q (ReplayFast.packedGroup 6 0x221c46d88ed122a1e1c5238a2f136e290437e869b0e82342c0fe827711322efa443c28b00662fd43f6877b1432320c173854715c60054420806302c207bc20a87cf02ba091a420cf05190520ee0b880050e6612cc41d890509be164a41dc4b3000a1ccc35345438a8628da0b8c17114411fa61f08a65001d1e6e37386f3019e34aa387c121006d05c6002876d02e219d452f46cf89a216722fbc5f70b2d0cd6463891111b20cd2287c4b30c1e143c546469d89662bb2319c385112d183e632850a8a87302c4cd4171944200143e1817089df0a8443b433594ee2f445bb86b71cb6131c1ad80f5045a0d443fe81fb114a1a6c277869c832316343074171800a1eac00283350d9e1a0c00281910f7605c431c876f1076429447f8a97120e23544808ccb06722ff43b68543144e25644ff897713260a6448545438a86429447f8a97120e23544808ccb1082167c2c9849f214a240446c8911118e2ff431987e916ee1adc72d8153098e03d434e822d0e1e1e6a2a1d0a511fe2a5c48388d5120224446658543122229dc420ca39130228244ce89630532243241dca4112f61d4e4e4836f22a11b3e34590048a87150c517468b8eda00122a1c9c516d625da250c40b09710fb6513834f92b227146058992832300140c883358e9a0124110c76d02ed064600287bb02e208844808911144626ac50c81910d6e2872110c639214a1a0c47841718e9a05c20f5c3df167e003a0c8d0dd0f1105c600287c3000a06441a781eb0ea6088402480050e3a05c4733859709421b3a0b8c63903d606440b8800511e2241c46a890110c61a2c3dd87550442012438e85b11e8a16b469383ed16a6150c51c8a2f139e26dc4c085e906ba0c0414d8aa111be0ad40b0800f21b6014419a456981862c6c13c45438c7205c40f581910b3e259219ac76f009e071c044833487db08847a28005040e0fb20c8c0050f7605c40f5839f0442012438e86830ad217642ed896f032223e416c80370042003c41d802900ce150a41dc207107515a6110802103d60124002871d0ad2399c2cb86cfa1b617de83785488ad318e40b88683214a240448881eb000a1eec2cf876f11ee34322abc04b0a8d07ae110800503d63d143108a8b05b22a342ed898885b312d416c4221910e00143e180050f7600140b8868b0ad208842ab80490d9e00a44d1871d108108862b48639000a167c3b682208ad300143dd81710aae00142fb8569019e2fe22fbcc7d000a1c7428586a71d0e134435c4557800a1eec00283dd03d60e7c38e8d270322009c41d82070e3a1eac2858e670b2e436c01b41eb800a1c7478441718e9a05c402488b103d50aa60118a5c83d705c4002868b00420aa43e181ea85530aa401441eb800a05c438e85f70ede1aa411a8f5c82e31d342ab8023000a1c740f589a3004a05c4420c84112de176c86d85969083385c81685968aaf221c002871d009205c434586cf0052349c28586a90d4e41e411b8235096a003c2ab80370bb6165a0f5c171000a1c740f580250046033c1538807155e0f84353821516022dca0f5c1710ad218a40f545698092210401441eb82e20124002871d0d161b3c0148e390ad105c600287bb0f863bb40f589bd13ee27b41ee859f000a1a0c4a98e831202244442289a511ae11d40b841eb83d63aaa273c08d001d07ae34181eb0009130e4e18845135507ae1ee871d02e2041c08486a91d4a0b120b8c3dd226900160028a2482af431c2a4400582ae001450c401d9126216a002ca2114362b5c0f5801d15d6001457285450a8235647ca40058c72055c002868708fa2b5c0f5801d16121ac454780e112ea2df40b8877b19061dd482e41718e02240448388c711de23545718f490e7e229c0b884c309ce3492584c01d00922c242a08ae49613007456b8aeb8b5e2b964f58a598aea24e2527c57513d51586766851d09fa1a9a270c20d1cb9007600e8a2084c7098c0ae81c687d7335466e401d9436055c00286890d0e07ac5908b7d003a15841f585e9065a00542708a550a82111419f86f5118a0a2c1218ae51a7e07ba2b0c00502ae1a2434381eb16fa00741f5804909c2150452a44e197922b5a1f5c0150c7228744ba86b315d6293c3bd401d82ae00143438ad7164213840ab80050d121a1c56b8b21065a005400e83eb0dbe2a3c09e80bb017201b407c8a55161214742cd8597074215821f5c01d0f2e2b5a00ec157000a1a2456b8b210b5e16cc55885b50dc20a2c455804914aa2df40ab80050d121a1c00a81eb0c7200741f58a590ef50fae4808907118e235445383eb08ae3b3428e84fb0b3a322c82f4b7d800a287a270cafd1c8e16cc256804909c214548994b51848208f40f74aeb8e0218e44808907118e23bc46a873f0a1a0fae31c85e90e020cfc575427f8dc20a5413f8c670d5a140c39d41eb95ae055c00286890c7207ac590839306422d443cb83eb06420e4c5c582be87d70fac15f86b1146e17a40b081850c0600a446284d315ea2df458941eb95ae055c00286870d122c841c98b9d175a2d443cb83eb19060c8415f81eb173d2eb61c9832116a21e5c1f58bad057e061401484dd02ed2eb61f5801506420afc5cfc1850052136426e84d3092a157c2c94b9d95ae2c840ab80050d120c845ce8b9e974310bc3044b9f87260afa5cecb5117170c840bd8b610726) (ReplayFast.packedGroup 6 0x289416b84a70356121410889ab1846248448f886f11b20cac2c98f37093e154444b86b1184e016a242c0f7158e129c10881fd8b263b3456b41ab936628f424285f103fa247a09bc9ab158e2a7408a87c7144a0b5c6028b1b1642123461185fb1242247c492886510de20c43f881ab13d6084457689bf131a25c46058b7916da04dc4aa4aed8a422bb450e41ab938e25e44ca835d194238945d581ab192d04de03c813693db134c37a44a7822a1f1c5638a9d01ee2ac43ca8791094e2c6c3b4876713da2dee0c5861493db26ac51282d717fa308c49089eb13da28044ca8521054220424f6c32b057e0614556496989fe126a253c769022a2ac43c887c7158e2a7407b8b7b16fa41544f6911d0cc636c44d08969130a253476d8647094d2df60c3861496f71d9c51289ab16430b5c5fe8c051846248440889eb0a4227f258dc7671f852b1e3e28114934f26944d3856b12592a763dc81158ece0452326ca9d0c9a19144af4a9d93be191c4a8450996e606240fc81f5050a071a0ebc99d1816258a08cc9911816255a08aca2313fa1da44d58a1b01ee04642848115064a2b1c4f58b21143e3f0c2908b730e020f9c490891f12222dfc4c882a11a72204450e85f30bea075c58d800f0b52169c01c8a9c96e7060c71b4b538c460b52590c5090f82289258dc78b06b60b0415f80610306003a08ac76902292c263858d392181045651189ab13fa286c5638b090af228944f585211322287c4ba870107721e7c48f8831122224841b287f30b52169c08a4b098f821422563c7cb0a1104564738ead0ffa2094424811492530bb417989288a13288c50d850904212296851869384ce38643564509935603dc08c87630d263f0c19587691e6e229405e89c3144a26444ab835f184a142460548a5958e165a349c76313561f4c3b1811901ee198c7e18331002a1da44f586930da2075c285861508f6061c24d874b0eae1aa46998e4c8d27301486e88a50f1227f44c88a1d0a42270c51283ab0be2204434948a5922a243c57a88a51a62290c576c5f11021045643782a1184a20441a0811502aa069c77c4aeb85420bcc5bd4ad78742124c21584ff08f50bb617482ed125d2b1e2ce83dd09a23ca478d85c2956f26fc2b5892e82331d8c08c88ed9446286450d8ac7144921d64768a248ec3204411541198ece04622c4c5890455046608c89ab144a288c50d8a190bd21f2c4e1835f13d627f429087690b2e264405e82a10ec2309216dc04b01f201d208cc7cb0b3e15e450d8a23143227ac4d58a2513860b6c26185e906be0eb481584f5122a243c38b887502320a8412a41198686204408c85210ba12ab650c8a2512ae270c50e8ee513212a2e005868b0b3929c65fa8ae294c328645128957132241fc4e14a5d85420684519c2f117352476175891c93db447c52449c994561c0451849a3989a081c14a8e7e9313137c37c49659daa28c2486c2d70dfa290a485c23b047a0b12423c8470f0d23de40888f185422642476cac71431237e037832b188122c60ac800e81ef1df407b48a5a13e287244cca711349224627f84f2909f282c3858a0290833f3c51844f38b2613cc2ce483b85ee0b423d8ce6720ee165a07bc0f714411a2e28184b88aa328cc4e489971816257207bc0f70aa21a2c53045518aa2001407b8c8f0a822b3a07bc0f70b5e20ea257c033001612bc06c859c81f7317c2cb824101f600a23d4c3f907f60924087884e8aa300143d487b0898f131c2a847b1800a1ec407b427185362a841ae824d02c20d041388efe8f631ec456741bd835a06f23d8c5af0b2e42d47338593019212b454790da8d431ccc63a404d809a22442ce84d10b2d03de07b87a9000917de1ee859683af399c1ee84b51cce075c4d140f79446001456780f7000a05c43b78ed70c721db43d8867d0d4224044888ed7108217dc6a348978be2329a2fbc59f0bee3d12420cd470b623d146d78d1f046a1aa23d8c0050eda297a350c1771fe917de3c386b10c32062c277cd790f6243da210c4b3117d100e259890487472ab411b83a287af049409780b8803b007413b421b8642434a07bc0f7107507f620184ef133107962568ab681ef05c407b86f100922ff4299868708fa001431c81fd147226dc5208a470dfa41143b68a090ede26740f282a11202241c46388d910ee23548018699084214ac4428cd7177d07f60b880f70de2012482280050c721db43b781e5120224446c9878683cb1dec0bb83b681ef288c00281710d121a1c0fe87d70eda086c07b8a1a83730a2c20c40f78eda06e439a803703ca373435080f683cb06e439a80371e8a16b4145851d19060cb400a813b0176106429f8245046e125454f847a837306e41eb8e670b2e17e409080d3019212b4007802921b6082c7c6828b048a079420c43d78b3e3d142d688bf0a3a12d423d83d7122a2fd450c8c830bd2005419f849487af17dc3c5835b051600c445586a9001e386485c88f6837342d42cf8f45117e12d423d83d7085e06e43588841122a2fd4449cf49143121060dc85f78d621e1a1ebc5ad0a3a17da10dc7d707ae086c204840f1081221e00a8b8e83fb07f441dc68b14a907f60b8883b0de201243438689000a18e40fe45f7892a005464141fd8eda00cc5fe876f0bee286c3eb83f30a664114378847d0392167c7a28e43043e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21a153c21506923eac38f803701aa0d5c4f18e38810f03ec08981150ed2021c1a48400810f021c08a80fb02260d243b487c50d42003c25a82a70bf20f740c784751f5e1bec5128a1b138628644c88c1b12ad021e08a80fb02260d243b480870803035c20083f51f85100606b83ef006e2c041a984a70a150fd60308089009d021e08a80fb02260d243b48087001d0d2639082131f55021e25a80fb0226045415380330bf2021c1fa8e3909b6230c5058478854f00dc1f7860f004a0a9a089c763022507961c489bb09c2003a089c6a1022a03ec08987d3042a00241c48e451fba0d5c0678a8f0136100446b4113822a03ec3b48a330692044c15f82c506560b6c1ab8353041a084c1f785070066003c787873b00ca079401441139c720e142568507001e035c310859d022644ca1a4c1150692063c0cd8243048210041a84349822a0ca40c28507001e035c310883f0692044c2f3913307ea12b471c46218df22624569434981ae1884532859d069212b441982c08a0f12d428386f91312137473385f9155f32b42f34507896a2d94283826720d63b2a519c389146629763bf82be946728cc0c782430802318a519c18513772ac475186df16dd21ee3728c268d431d8c3508fc2900f008c0c58ade8ddb38e401480cf03bd1a86350811501f6129437286730c26111c10846a181f6045435087d2894b0cac37643c38db612b4133913316ca41ac25283c30b391d8633d83291e6d1bb671c8e3b0582062c03580288d430e243dc83d10ed21a843c885b30b6a2ac464d809b1c76035c72e8783161e081484c861a8d430e247518b070dda1bbc0678807161e31841078ac307dd0f4636c8c9b04ff1864024861481f727f450d8a33022a03ec1e8827f0c631d8c512427f8df61c04682870b143e2874368827f0c2a1edc35386a9006e08d406a89bb1f5e21ec1fa813119cd0f4637d87c50f7218c452482d70db20f42318c7b90f8a1bec2fd86fd0e0224345fc83d187a21a9c35490a3041a085455940fb81f6270a1e8c6d90f7219e415d8613088e0f447b1863081f703ec490891512ea04543b08a250f72288c54186a1155d1d865d6879e81f7270c07d897489f300546c2849d09f22d9c28e40fb93d61d8439e876310de289407d876912ae0bf44c883a514b903ee2b38a2510de14844eb876913220a6401d8abb144624e407d8aec8a6b117c29a46a18d621ad450e81eb0d422f9e3f480368ec325d43b1886f13d614845128a1f0f8a288c12a803b85320ba401d8760955f1efc50f4a5d853236fa519c9751432270c4fe8a1b13d628cc52e8a25155e24848198bad875e0952557c5e90a42204414c825481f71a1409380fa94bb1ee45198bc88fd30f843f441eb83d6035c55747e981aa19bc01885db0fd2290e25a808683d71cd410981eb096a1aba519c7c512ea288c4fe87bf144a27ac50c8a1b0a4217a44e182550ec30a641d782e90ec121ee01880d50b2e16742688c7d07ba170c1ab810710f626ec25c800d043126ee25a8fe691ef438c4ce48f19fb6271208ac11514a921d61508cd0881b06245b981aa84bf3b344b441ab83f207d412f81c6822b286c0d587c714462eb40d5840d12ea23c43e085f110ea27f44f58115192a0c9450e856713ae19e47e18c69071e0afc0c58b4c91e31f2c0d5440d943626ac3b489fd0f8204543e585c513d614845128a1f0e021e7447b89208357286c4d588f10be217a45d689bb0ec625d43e98a19081a06ac50e4a0b824e3f0a4ddc1150b8a1efc4ba87c50ed2270c2f48a190ce617c44dd8d9f144a264452e895693771ac43688a411dd2290a478ca1b13561da44f588f10ec604542e289bb141626fc4c68d8f124221bc6058be712a926ee3b181150b8a26ec51289c31322255c1d282a1146526ee08a89eb0ec617144c88fc30542049c4dd48f1822a1efc3b485c5091a23c44fe8521102224848104bad975a29525fcca310db2290a066c0cd021500ee01d8dbe9377148443b891f0ace26ec67889e4975b2eb44d587630556198c5f3cbe71f8506960d381a520352f9e1088127802a1a1428285e70262049c6404bd585d20bfc4954bc98ec61f4a5e3c4d90a392ef6145818709092eb608a8a54973f2dfc7194b9d802a3d7a48dc6b312352de60698b7896db00245b6487d8cea21f25c7c3911e4d114631f845094cf191c5334b8b864e3e2a486c73d12190e1e1c38e4a96df2dbc014487b81ae21ea04ccc8701312de6350910096db3d6c06f4b218bf63fda56bc63d1d252b1e1558ca0834717d40d1450f8bb2143a54ec0271fd128f629f8c12934717c47cc492985363ac2489c5b1008d1206011848083d71cd40f5425985160962486c61d1219229614d90ec8f671ecc733448d8672123243fc3f312511c161558912897b12f443f45518a7e38fa297c4291c39129e122852e890b0cb476042bb8db218520d1c7050346189a13fc6d10a1507f601e8202822b1d9c08a8210826f1b6430988a50c29045609b8ac7022a03dc13f81ab1f860cac0fe8ab10f2a1e4416082bf00c20aea13fca9d022a04dc56380f71f8603ec80441ab8db2058c30a40fb83561b643098615088e061c55880fa83570cc43b480150f8e07f42d985b515621e543c8827f115615844d1849d07421ab209bc7670ed2286c56380f7022a2a743e38b1b026e) (ReplayFast.packedGroup 6 0xcc3b68407002a2e747d2825f0b39101e2038ff51202231c4888601179a28a20ddc035006206ec3678915001e1bdc3c7450d9482291c5178981209e26721bfc37f024e16bc3d580730f5a29921bfc54700c61dac326876f0ec62dbc09385af0a1a295c8228f450b3e102c3e78a1912ea08241bf83cd14b61dec48089111c1e16521bfc35106fe1f5a205c1270b5a1eac568859d11ae0e9c1f0840a8a1b295c3b78a471472290437e8981208a181c4ce850d05de2bc2326c76b0ede2dbc093859f0b6216b42d7876314ae00d428e8f45040a0f7c5fe90450de2181c0dd891518a21e3a0ddcbf50fda1dec81b8a5b0376180a303ca471302267451c860705de372a0ddc1610375181e5fe9045173228e44438b848a6b2604709899c824f1eac2c98ecd16de1d8c2a0842f206235b45ff8209006a1db427f876f0ed6295c29a86f10092049c6388c8c824f41147868b991fea078c4808161024e231c3038351079a193229ac7630b262dbc2a0903117fe1dac52b8f0d0ede1db42718d6d041210bc58e87bd1ec6296c1a887970ef60ea43588901120e23fc46388d5152e18047e08a29145626644c98a27138a3c7c37e8534977f016c60b86f495c32efc57084bc9857411446389110f0e400a60ed0451992101c4819144982f016c6d38f3a9827304c51c4411882210547294c13946a25e44d78f21144d12be6938035096612bc00786ab00d238648754c0b9cce164c2cb84ad0192319486d4c099416007a5fcc18b1a3d2f167568bc50d62167c3538e670b2e12b486d4bad8b5e1b8473649df8c8619244ef46f786b62eb22a1c99b0a862bac37b896096df1db45b74bef93b2286a5f5c28d030a07e25e5cf450b3e201c1714a8b81ae1b3c545859d09ee1d64119823d1cb92f0e0c0861493b318f432489d8976f2c1c0148797048218525d6c037041e3a1c1a84ba7864e3cda5ccca2f13022e1c4b141dd851610640ee824696e3218c48882e320c628ba48eca2d149625844da899b123a25fa4bdc9911812270a3a9c75314ee25ea3a9ca770ea52dbe3b1900496cf04ec5f54b59947e28b435b8a4a966b28bc82d908c884f266c525897f054a109c6eb4b11990a2612580cf950a812bb627984b9074e00947694ad3a1220e1411a8356956f0a641b78ab681ff03fc7294ac39b461132326d05b0c991a762ec87330d3903fe0a080ff0206151255bcb351c1d2ace37e8c2a955f34ac7a28d5c955b15bc4eb4aab80c6151a530c32913c1297658889ae949312d476c44af8b3a164c07e84ae9487135c28e4a33976e1e72505c20d0dae1aa24f1c76501051b3e06b86cf158126f631a87588e1b08241ab46cf8d9e2f2a0efd13903bd1a6634c870d0f3d26ee01a80330816164a4ccc9770532264a4cbcd351449262655b89bc929713fc24949459066251234dc5f10d35246e0d0808691ef0a6466748f18f422d643c448d79c62165a08ac239022a0d5a310cac1041e081431041cb935a26bc4dc89b3039626da433c20d1b5e1ab241fc6171556184a419c93d1282072c49d47bf91e2271a3d2c11107f5185e30b82430c251a864cf88f71329197632e80d514ca19bc007465d806200cc521464da08a20cc515462f9ffa26b22e6ca490d8228c22b5c1c703ed159e14381b3836607da08cc9ab0232270a0ebc9b703ae273a27cc62f06ad0d361a691130f410d3661e834c89531bcc309444d8936126426a851c88832f0c61090d90f490f0e3268a3512b619744ed43a78b3a3b842cb432fa1422e0a152c2e905e225220efc967132e261c4cc8d9b129506561748b70824f09040ca4115848a0e9a041c7670105044e22086128107020c4fe408797321e7a041c0870f96021c3e080870f8e23b404387cb010e1f0404387c7022a020c61c8c7f0306062c1be811303be035c51186ed1436287c5128ad5143a255c3b4800f0d6a3cbc3238991089a106c254844117c60a9415187e1085a173c346880d08ae0efc5f74113878603ee5a68fc28107021c3e580870f82286c4f580870f8e020c4ba8a1f144a287451182550d6a17c429082991612337c4088edf07820efc2e689150b4e16a473d4083810e1f044f58a1b022a021c1e18f670d72289408a808707920f2c1d480fb0a421da481989751322255c01b892105320bac271808281f704540438127042a05f408980fb189d049e0438769065e19ec3e385670ad6275c49c8015024e13e40d58ecf0c22126c62e8da282271b6c43340fb9b5e3d9c785408793fa044c3df80fb0d42021c3b48435955a286a07dc1130f7e27ac50d80fb02261f1404387690a421a845fe8115138628645128a1d1322288c1d7870b0d6e1e7c584891f054a0a8c48888d90f0e1e2473c84350d32167c2d3835b1002127c72b8fdd0fc2106c0074833944e27144ac8a2f1452191c61641138ec6044a328cac10c432e9c0074401854a1f82089c7d30d42044c07d811507123f74200811301f604541c48fdd010e1a8418b82bf02b61882089c1130fa5188672283a9144a270c285ca19143e287448d89568a0f19444ed4113822a03ec1c480870226035c72e81df09c308d452e411381f6021c35081130ed2100650d8a61143d0d265138a2b146225643238d90822704541c48fb7030a2ac437681df1d46137426980d50b262abc0074087822a03ec08982a70f7e)) (q (ReplayFast.packedGroup 6 0x3de3b6876f043a1d8c03981ad0ed610bc5b78449067e02640bb8491080e03dc52b84210df61ccc01b80d30b2e167c5618e611fea240448388c7122223541108c128843087419f876300e605dc6468b6f088a244c7a7802916de111422480990842241401b858f0943022475d421d8ec6087464643ed96f241e4695421d96de01cc22480990e6a111419f8763035a24143b780350a3a10bc3b581770922101c07b8a570012244c7a780631c9e00a42c78015040e41e402781c31fea08fc03c826f11fe08741ea8a9707da26b2248c1eb09410cfe0d681770b5e327c2cb421d885e101c52b8975143617a419f8e4f002a0e9410e433f80920cfc35888cb120e245c3bd82ef133a3ab44c2421d8a1a332410e877b1432193c172c65712bd0876602890111fe218c54b82d1162226720d6c5d50ec6323404c85d902ee176c01b873511f23d3a0bbc09902ee06b40e0c69d038106b63b181bb01322dbc039843b043a003c3b781ad0fd205dc3b587630eda0b92203ca45145a292c3608406870b441469542e581ee112452b8445085e244c5618029002a14347fa8901120e231c48888d518260b9437d838500a215142cf8221844217a46fc860502de3b746ee8b1712bd0e167fa890110c630141c284ef12ed0e167fa890711aa24044638cc9180a17a46fc860515963b741b28ddc85cb349c3588f4912ee26b45e28a2e843b1db410e8763191908763b68b6f00e6111448980290ec611240d681770ed6295c2178099043a03dc5618015006e1dbc28690791fea1ac448088c71222224c609421d83d600da0d6cb6f00e605dc222843b013216bc2cb81ad01922a3c88141ad82ee16bc2cb807316de111404c81ad0046244c55741ad80522eb406c417781320e1410e8763013201cc2178b6f08921dac0bb82e514ae176c2ec85d5088a244c2a2802900a206b45618015006e1dbc28690791fea33243588901118e24446098f4912ee26b44948a2e835b2dbc0398445122600a43b18099085e112421d876b02ee0b942ed85d90092124434486b1048608fc0d68407948a25fc4da8a2d149628dc6148bf6835b295c50c800f143600dc0d68f4903de232c1738e9a85cb07ac79c41778ec617540398c8d16de026421d85db0bb2244c54787af21ca003a057c4a71e7501ce3b680730ec605da039c76d0ec601cc5558c8c80e702bc0394221945626b458b8a2e815f08842a0840701321dac2d785ad1e8a2dbc3b1854709a603dc78c81c10eda02ba0e0c03309663b62057ca5701ee14747278493014e0054057845708f6003425a87b3038222fc17286fb0a1a3fd44838a1b1432235431d450d923a2912277c9ad145e0d9484644d38132128634e8be6880f02643b585ad16de00d40f5851d01ee101c005876d0799101e04c8035006207ac03980f716de151c249806314921db423d43cd88f6124a110c2210a810e163b185d519190dfe3828a5b12fd088604c821d9e721cd447c4127815a125204ccb6f0ec61eac093809906fe28fc522821d085e1124222876b145a2ff452b8221146e1acc52586fd11922f442cf88c50ab6164a1bfc76316de0874224812701321dac52b8445044210bc3b690bf0b3e30ac480877b1e5a3232110ca3d0b5e2efa10ec2210133049c5b78763043a10bc2248099147e291451685eb0d660dfc7c2891517ea18043b58a5681332dbc10e8449085e049c3b1837f0132167c3b58bfd14ae1dbc61589010ef641142869037157a13ba04cc12706fe2dbc10e8449208a10bc3d587630b26127c3b7850d0ed6295c04c8b3286ff08740938297947a039210ec7ab16de08742a08f45024e0a5c07b8616852f199430b421d824e2dbc23e87630a6615e42a0859f0b5e411410e8a3f148a28b44bf8a4b136a3e141b2891711ba1dac52b8a370dfa225c55984e506fd08762a081270f562dbc3b580f7043a3b342c7849304bf13fc21583a6843b1eac2ce8557024e1eac279859d0ec615042d7859f16de3b64090876f043a1f5c0f08072843b307450c41e1865a3112093c7ab024e078410e876b052e3d141c2825f0816165401b42978f5607840938b6f08921dac10e85930b2e152406a8297004e0e14205859509410a5e52884d30ca2060c30c41e1824e1eac5b785630876111431086f103c23d1429f902e83c32dbc2228e39206235b4203820902fe0d441238e3b079a078414b4621824e1d8c2d786079ca206ea2b1c12704431d8c110440b87be158a0f0c1e11f19101e3108dea824f2dbc3b18127089215042cf8f450b5e1dac3b7840b147e29145258a3713362f3448a8b9314ce101c4b0440b8f56049c3b58b6f089215047a285470816165406b80630b3a3b3427f8493092a19f400b440b96de049c224854700a215042058f450c0e1ac46db8f1105de0a6430b86f78c3218e40b0864d95f61dea303c12716de11242a0840b1e8a167c78c825f0c7219f47fa8e87120224443c7835b06a2081401b4595806a2dbc22487cf0c2e0604104867d03c5102e3b585af1e8a2dbc2248a41148e28e42f886fd080e258c586876f1339101e33e8616824f1d8c0938a2086ff17ac5e688c9122e23745708ada84bf0f8406a8ba4824f1d8c3b7812703771db464641278ec61eac09385af06fe1bc4024876b14ae2ff429f8b6f087610bc82285ad0b62167c28681bb0816) (q (ReplayFast.packedGroup 6 0x71a257c03500620a140fb8b2908311286196801518de126c24c813d09aa0e3c7c480288923003c04f817b035e07d2247c32d18de0cb420ac41505811206044813b1895109e4638e5b02d21cdc48885eb14ee2ddc26382b106ee21dc400852d0b5510863328612881b0c9465f440b8cf23c62203c523142d0fd61608e3b00e23c5a1d5c2ff075e2aec113c86f0455076e1d78af9218907460538564803b288450f81d1003a076c52a81c18ee207020edc9910b8a008411383ed14aa1dc40029121149e3bb417382f91272076c4ab42278b8a00841f689971afe25d20e8ca23003a0eac1f685c5044e0744321865901c6276a0e8c99100420742113c5af1d4d07464cb8be905de0bec17c89751272255c1c9806f1f35007651083ab143e0fd450c83ed07e617142bc8a1d0dfe2e241ef85eb0d662fa4490891f1246311c5fa88d911de180c6858add0e7e074411384e5097a092400e43f58c9e28621f6c02114490f7e2f586b31fae2e221d5c0210fa90e9e179894286e327644ca433f929e0c3c497433b8a2609dc42e88ae813711d404d433781aa0e9a19ac6e70eb1046608c8a1a86672dfc19d8b9e85cb1214171c159038d0a0e061834484bf08d410c4229845229141728a2a845332246b7896080431d8c01042218e9e25ba10eca1b1322270c50c863d218907ae1af8d2c83c726ac4c883ab138500860108ace83b7005420641c19436190c50f41bb95be061c014414385ea298a08ac7bd138503de13a81da81b30dc442940d3943619244eb40cd93b6025e32a8a2680e725ec4d5404f943a28644ba8b4512ad01364ef89db0cb228d2010c0731e8a013c026871d0b623194693889b0ec62dbc0108097001e436c3b684a11919025e0268097009e143c01b4073809a2a3404b8073009e1c746058036812f2dbc027804d004203342d88096819b01cc2cb804d03d600c47f94073809a013c79c80731e8a162c240409798ca43fa039c04f16de01cc21d85db0baa01343b18c8d1e9e244c388800e80e7013c02685411e8a162c2408f38809b013c3e1876f0ec606ec3d5804d00e63d142d68b6f012e10ec29f902f0ec6013c3dd844902e2033439190f10e561ca42ce84f30e1e2d2c1ff82e71a1a1db45e5891510de1fb471180d301af3d343bd40d3936a150c4e640cd809a01cc7a28b6f012e14fc3b1804f02e2033428b80af12161d62066c7ab009a01cc7a285ad16de025c21d853f205e1d8c0278171074e0334018876b01a6048400783ff02fe43847b982c4819b10ec576853f1e8a16c40a08037016602bc141848f0eb1025e0268a69013101ce3b18607009b013c3e18099012e01342d8859f00e628f45b7843b08921eac3b1804f02e21eec3b5876f019a005406b80330a2e03dc448849a81af0e9c57680f7024202ca04bc04d181a01ce5b7804d088a1d8c02787ab02e21dbc03985b11e8a14fc0e081430ede013c3dd876d1f4a027c08a8a8a80e71eac3b7833916de0134224842f0ec6013c3dd81710b26165c5ff84ff0ed6035406785170eda3e9464680f70936014400a8229012e25fc5ac899b053201ca04bca5b1e9a1dec48088c710c62c8404b404d809e1f0c02680998ec606ea026c5411e8a1d8c5b7804f02e2185c3b78b6f0a82167c06b804d0f561d8c02781710f760264019876b019a360c00a804f0a823d143b187bb0b3e035c066828d180a01345b781710eda11ec0068547038e01440fb81f305ce058451182e3122a219415b897481332dbc027803701322aac76c40d78f56013c06c87c301ad03663b1804f16de05c43cd8b2481af1d8c0dd804d0f561d8c5b7804f02e203642d680d70382078a06bc6cf01ae02642ce41e38f56013c5b7876302e2013406c876f0b62167c3dd80370a2e1db424e8493013e25d450c801508da03dc382805103c6288c7a6877b16061d4a0e0c0d507c238c206cc5930b2e035401b80998a2e252a026c763009e1eac5b7803500621f0c2a085b101321dbc06c800b009a0e9c8378143837603de0a080f681b302642a085b100621eac3b18b6f009e05c476c883f0ec62dbc02781710a8200c43d580991db216c406c825f0ed6167c3e187bb019a360c0dd40cd8286070204cc04f0a823d14141859f0f861cac3b18b6f02e21eec2bc876b07be1dbc102876d04de065c30b840b06b632342a3805103c6296c04c80151432033424c41e392fe292c5ac89cd13361c1455b40cd88ae03320e0cb59038105c63358170838325fc4da8a2d139a28dc4548960835b1bcc5ec41778cea3c620a1cf4d214a2dc448040f7973a0ccc05a40cd9822286a04ccf4d214a24044318bfd22a2025c19a8ddd0a69025e4cc8b3480e7109c4e6404f81322dbc3b180730892111407b87ab02ee01a40668491028606b40e080d307ea025c02741c1806e42ec39984af1e8906b65b780730892111407b817701321eac06683ed0287050c37c40cd801216bc3d880cc82ef1d8c5b780730f561dac07b8445087602640bb81ad001e0e14105817f0eda078c7578c8c835b01cc07b87ab02ee02640e0803682ef02645b7843b088a05dc0e08449006207ac39a800f21ca1be412282430f6a0b1429f859682ef1d8c2d787bd00b6369c7288a8f001e01c43b782c5058205ec19b4143848a090c5d440cd80d216bc3de805b1b4e3d3c0a180cd151d) (ReplayFast.packedGroup 6 0xd5a2cac5f319ed162621d84928ae325042b88a048adb15ac7c38c908ad72b94510453987960d42132cf1d04ca14e22b1c94705f6267a2adc4dd09be1502142c321197e0e3c14245578192166a2a1c0710a9114d64fa85a1142514863938725006d143e0d08c108a1b3d14728450b9ca2151c26d81090b8113fe5f9887105f10c5e33e8ba682af3d140ab42178cfa2c9204dc99f1c3e263203ac03507dd01863b3809b00c201d41c480691752062c068cc150a8901860308fc281371ee40f280750f8a1f1c03083890a1a03441d4809b1449079603a800b0012278c10c8ac11cae085c0f28d0e81a301d40048389161e012c54e8e1081373f0c005800900d22ea41608e1106520c5c0138243046a2b4c22c80d107de00d425b86ab0a1501d60308b1b00ea3a8c04d8b0700e237bc308854a8137026c03a8ea30f8a143c27f86f48a1f067c54744e180e22a3a1fac5410a8a1374528409b80ea3a8c1c480270efe0fd203ac06107121e4410c8e1500ea138460a40758136056c11a8075020e1dfc160407580ea00a41608e1109b61e0c30942198b5e278a030c38906560b040358dab13c6018428482bf02b608d43e387b90ed2143c0188219151e003c01480330f8a12ac5ee86a68a1f036c27c83ef06a514261c485088a1b1f1c4e145099ed2391227fc4dd0a8113ce282844c883b195c20e42f985f2068475c44f196821c54278862a82cb1b646af40bf817e080a08dc8ff152e068417c890711aa192c313875d05a20b3408d85f30c5622343f7856d00fe02046d487db1ac60592277c1690a5a21da272c1a10f3e021c490875d11a513664238bbb11910eae2e28c9886d70a641d541ab875e0ba414c81aa85c7008c1068c6681ff005419880ff006600c472787571c9a0b8c0fc427585fa09d40b783af16ae0a645cd8921164e06645fa886510220dac1b68653056e17b455144d580e238ba25ec4db058a11d429f85bc89432c143bd449786422782246c0230b8112064e1899112722bac4d5445986ae0d440958de085bf116416f89e688ef34bc24690d888b7263c1d789c088b30b7c6174441818a426a210c1a108b61c0c3154411974a3b1c1a94259888224845c982e5091a286c12c897717ca25f2172c9b3135a229c4d7425985ca11044908865180a123450d8259138a2f944e543ff984643643cf43e392ea270c4c883af03290b964a3893d12762504496848d17c90a16879802884b30bfc67941e788b2116c53d41dd943e286c5e08a2483673b4451141ab86de16220c9c1310125027e0148b07184d023600a832d036a0a447cb8485006e04ec0468243046a09041eb81dc811b00540028291065a3e5c24281b1011a00a40c9809f116211a421e84970e9e108204fc32d00be1202046c025004e14640c984470de626f424b4089865a005417281f6800b02241968015016e13640f0806f00c204ec002809f03ce096404681ab013e02240f0813b002a0cb433881b5006d06ae6218e4f0932113426a8beb005102360448015065a02dc030800503c204ec04f81e704b201bc621808903c2005419680b700c21364037808d000a027c09d81e704b2003c23480371b8a393c0d58509030a00a428c81b284b30f8c2b2409f800a0224128809f09b20054338846d0936145401481850516121204fc0350112078409d832d002a027c34287690822105c7ee856a813f022400a832d016e01bc52a4005811a022400a832d016e01bc00285050cfa1a0c33886850bba23b2002c08903c204ec00a832d016e018404981e707c60054196808903c204ec0f384d9000a027a0f3c17b151200da04fc015065a022405b808f80c2003a002c093001a00dc6e287710eda1d9c2f2800503563e4c57b408d8112078409d8015065a02dc030806f09b20e4c04f800f011e079c0468029030a0a2c24284770ce21a1412c848f0f7a17920f3c46708ca024e2f080210bcd023e0478089002a0cb405b806100de136404f800f08ce1f1c52a408f802a0cb404480b700c201bc26c809f001e0e4c2b2808d005206141458c430909023621c8499092a1a0c28a8bc709ae1e5a044c32d002a0224047867d0d0a123c1ff8a9b011a13642508393013e003c2338b61057e02940c281e70052106421c8093097a125212cc03509f6071c24a8259087200a2049c3ff01220234044808f0d0a123c26c80db01260cb400a876d09ca0a1413481ef04b205ec014800f087212ac60c44e5806e0fc4235837d06ae083410a8029001e10e463b44d9865a01ac269c13d18dd12f6830842d099a13dc25d44a187fe023c342868309231db43e643ff87fe086e03785471ca2136c10d448f804200121ffcc43011d0b7e291852113f5027e0bd83931f95023e044832d002a027c0198091011e04ec28483ff05be003476242df865a027c09d8c6f00d60ffc0488089011e005428480331c9e04bc0d58185057a00a45a384d709b21e5c0d9ca550f8223b204fc48f01120cb400a806f00c201ac052849120a20b7c24c846508ce00dc04f828503651246006817b16e62d7c01b849108d63b0a16fd05108720e3c014828b05bd022619680150ce206d4044803708da128403087730ee2027a044c671065a00547788089025e04ec0078c6f08d201ac24d849909aa0e3c0dc8028836b06d414281f685bf12bc0fb841905be)))) (q (q (ReplayFast.packedGroup 6 0x28944cb8a868f071c6c3544735906224441af88450afe0d1238ac71509f2165c2cd8501006d1c5606a8ac48e0f19c45b446db8586062c58582c083fb017400081fc8d7f179c5ca8b2c8c8f1c1c2e48be8897b30541cc84bc89cb110c30c44bd982a16bc3c8818b097a1862152c97912921e644be864712d625e44b382a509c91ace2d288008c470c9c359458988ce1622306c3b30f490c5618a8daa8a87018c05b45218d7e30f47008d95170514462908b290c6d13fe28b849a89bf00647cb409793b2025a26ac4450a8d129e50186b713fd129625281290011129688d812901b5075e3b280830ece1d8c51d8a3903ae0b5c1c48bb488eb2d0438a8de288cb19c4247442185de0a646ea4361885e0d821cec5cb07661e82158c5e9118e244443b8b1505621e220efc70108410126489833101521e0c2d784c501ca43bc54781df073a012411e82bb03f2005434b44418eba188c168442185fa0a641d7891a881b16bc444424f89ea093c40443098e2e0c221d8c11d15ae214a184c3b10f3d01de04a807707c909663cc8258844f0ba411340ff8f9603fa139c7991b1d03160108b6480d3192c27f400f80d2003a03bc0c5001d017e02f800e80c7018c007404b8096003a01cc039001d002e005807681bf002c06f40db8016036a04ec00b0139002600480da81971ac436886d90f1e032c3b38bc903661f045118787198e243c57a81dc81971d9c3c78daf0db21b44065806d0ec61da42a28cc70fa6288c2cf86b1144a1e1c4878af5221e40cc1d484de81970194503867b1e3101963b487630196019451282730f4224844378975143626444ab829919c509ce3c78d3c819709cc1d483090ec6019433c90091b5e1b6c7b38c3b06a633bc06590d084e71b446d7876300ca1e3c07086d90d62288c512897512ae0f0c50f8a0d143626444eb8701077e0f0420685a304e61ffc53c8d7b172a1082139c27306ea36e2206c3bf0f0e211c5da89170a22362c4778d5b0ffd0c2636886d9179109962b7893680cb1d8c032412f861224bc4a782f7130d01963b4806481f70ebc4df40658db603ec2528e390ece36bc032835301fa13547e1406581f6019436d84a50db238e4132876714461b443b080170f1e36bc35883a900ea2f1c20682130d460fbc0978441001e11948488e3b00e21e043d58e4f1f4d1196308860d085a11e478c8fc2881b019403a83a90db603ec25286d91c721d9c51186d10ec2005c3c786dd1b5e1ac41ab845901fa294435784d521223c4c3d5860d089a3e9a132c215030630ec824860680cb03ec36d84a51c721b746d7840d064a31fc60782c10c220194528800f06ae0d4c35182650ece10b4232821083af3e844f740fb8db21e3c6d786d10d621d9c3b4876101f6167c253810708ea0b04308832508ee21ac6008a1f03ae1cd46248701071103ee3c786dd1b5e1b6c36c86d10d621dfc71a86110a861d843b380fb0f351eae81981b316b51e6e3b4876708ee21ac0eb8cc70e6b1da43b3910f11e2247c1ad89110dfa269c735898883af28e40eb8b970e691e3e6d7878f0f361eac04185dd033d1eae3b2879a80cf003c03385448f1f1eac3c7876514411eae01086d90da22fb23c7c0210db21b445f686d1143e36bc3c789130f5d1e3e01086d90da21e3c36e86b10f5e3d145578d470b8a32443b38a250ed2443c490891f10de24444d587ab0f6332ec56447ab8f5644923d7c08314411eb61dc89188f571c043d5891f12222cca3d5ca8704a91e3e3cd878f13c51e6e01086d90da21f323c7cdaf019e1b747a2859b0d460d5c7d98b0a8a13041c60a85af00d208d42844641853217a4175864119f505660ac81c283cb1e140f24227844e38922a9c5530f411e0e05485af01ca01b46ab475796720aca3a9cf450a8215147ca844514a11ace03781228a3f286c283c82d14490fb6194806f1ca2411c28f82c287bf27f43988975084e23421a4c69717fe13dc00a896885db3544304429785da24ac4b382ff130d079601087d2815302a44f141df820a090415e839c815302a414b84c481531f1c4e18a1d0ea60fb42d787c703ca1f14010854101ca10bc7ca80cf01aa35640a087570eca02a43b481df0ece320434b85930b8a2c4c4908bf517263f6435983df17ee141a0efc3490d66077c81c83af17ee2cf46c040a981ca07942d785411f2a356405380a901aa1f1c06781410ed21d9c729475788962c1c7b2426984d207123a9c7c5143d139630e896b1292260c69b83af09c91d3e3df89ce8e6b29d451c472b928a251a394c99112ae28743f58a1e8e4f286450e86b3143d0bb643f82ed12d51c8e331894c8e3b28045f18a028e2322644fc4095812a003a203c40713f10e2650085c7142103e61c48def06ae012c07c85088bb719d443d44df89be129c2ed429388320a4c119835085270a4c12e83508e1f3d4417185030a5d1be60358aee873719e437786f907361bf2382c133012512f625e87968e07019400746ef8dde2dea37ec32b1a891be633c809e8de314bc28186a880eb00cc03a46cf8d52140c356469d91ee2d5a329c4db0a8d19461ec8de68c771e5458e8da68c43005434290011902002c764803308f61132303c35706a204ac1f745ed9486393a2f3c7011c3d17863b28a1a8bbb16c404145db86a62a4c07e80288bb30e0c1a845d5842a) (ReplayFast.packedGroup 6 0x14e431829b06ca0ae4488878b01e63ab42658bfb03d621dc0aa830700a628b46dd89b082ab0a6c43b89111d5a354c348886306ca0ae43c580f309962fec02a80bf03d620c415581fd145a28c44719037044a33843b98345144e00f42fa85f30fc61f94415881d10a20554141cded00b907f648883650f1603cc75684cb10620a6c23f84330fce2014415881d10a207f410185a105fd053e50f80559062218c488836505363ab43c58c5711ce132c02a8533050616940a78bfb05721f9c402881d10a2028c0fe414f850620c44888365017e315c473878b1d5a132c2d2880510a213bc2bf8839053621dc6ce814e850702fc1558ebf06660a0c4888ead0d820d943c588e718ae20c439a4333922207ac75686b10d820d943c5859f00aa14cc431829b142628b43fc8d4a80ab24440f5867b017e27d41998849104a0f14526837b06ca1e2c756883110c60a6c5638535057214dc02a82ff10ee05541a1467b86f6244405f8ead0d82239c1b28c570f1620c4141867b13f22b1c39ac53501d22294277814b1bca213229ac9111d5a1b041b2878b0996239c62b883105361f9c40282fd105620e4428887702ea13bc02285348cf70a0c4888ead0d820d943c584cb11ce315c418886305360f141998805104a212441c84ef05fe0ad41828175000214d60a58c3685ff24441e283650f163ab4418829b0a6e015443b80c3022e0bfa141c91106ca02fc3c58ead0996239c62b883110c60a6c1558bfb05720c1c07987e7100a2004415881d10a207f429b805510ee0bfc0aa90830ee637f451d415587760ef40aa828285ff09ec5a182ff02a90dee488836503d602fc3c58ead0996239c62b883110c60a6c2bc8ded0b4a14d44fc87e7100a200440e8851158e07fc5fd82b9060e07f20ffc91106ca1e2c2d28ead099620c414d81ff06f518c66b9827a89df0d9414d8343114a094c6b9437b85fa21da18ccd39146d0b7633b8291063207e20ffc57f0a5a052c45240bf92220d943c5837b14323ab426586b110c60a6c27785a5017e2b9c0b0822f10020b7450f88e31a3a1f0c50d89c31a721cd40ff852c85bb0d9448884ef0f163ab426585a510c602fc573822f1002206c402885105360ad43c2802103660dec50c853303d620c462b81fd01422d8c16e40bf86ca2444277878b0b4a07ac5108ead099620c414d82ef060226444e1876b0f861dd450d8a1f13fa165462b86c70a52201443b88510bea02fa277c02114190dee0108a0d06f607ac48883651d5a1e2c23f84cb1442169440084ef0f86270a277c86306ca0a6c1808aa11c5213ba1bdc91106f515f63608a1885fb08bc7bf814e83d718c40f582fd0f96270a17ec91105fa0dee7908a1e85ff00ac06142fd92220d943c5859f1d5a1ac417e886305362864016867b0c2a058468942fd93c624441b2878503661e2a0f5c83112220a6c54183ad16d61ac413d8b4303f60bf417f85fb1aa60dec3b281eb13de020c2f4882d13d107ae17f886311ca1e6415583390e460eb4418891115060bfc2fd8d530f460a6c0f58b43017a2dac2cf859b05fa1d9443186810bf60d9414d87690ece1514479805101fe15f23d1c91116d62a0c3588831075a09ec0fd82fd05fe17ec6a9859f0d521ab438f852f0a8115f65ea82b486f724441b285331bda28343c1808285ff2444541829b10620eb46708b6b09962d0c074886305fe2014573827b1072052c563817485ff0ba412a42fd92222dac41883ad168603a454184cb04f60a6c670886306ca0bf401e880510021ff441c88511036209450f8a8506f62fec17f805d1e0614dc061802b02aa21da1bdc14b02ea2dac07483ad05560ce40e4911f207a33946b9888b00561c2457a80c30afa1e8a17ec2b505720bf40a58a1f100a2a141bd482d8afe21da3fcc0510572058413f414f8bfe053a3f5c5a509410fb634083ed00322faa3f4c3dd13751f5e06a8abe8cdb19b424747cf892a1274237848e8f6b29a42a085471802005c007802908ce1ed23e0cf7709cd07a60f4827e8f7f17e404985928de3199424746bd80e22c1a1bdc83902e903de402880111021fe407b837a8aaf04240828557096a0f9233cc0630a8d148600683d889d716bc3cb439b8d7a1482103c24109d507a60be81870052385c695409b8e421aa41038fae80cb1f4c03287c70eca23b2032c39b0136278c39486f10cf20c945b9876500ca1854309818b088e10f41c781e900511bc63b2867900ca185437886128e530e6c3e94487890e02ca378c8b7088e10f41ec439b93c619e41cd86f112ae27ac39489748de30aec36c88b70c261bc4356439b87362c6a3dcc2bb0db21a4c309852f088e10f401a8e1907b1143619580830a1a01bc5aa8daa8f6b135c24a47038a8a15040368a8f1ec11b6e03786da83d31c0c0f4473b8f4e1cea3d9c0630a8904ae095800887b31aa43568503096d075e1a883db07b200da04dc1d7013614cc3b280831419075e20589ea813714cc2918a25143e1e943b48a1d0f66288c35a85a1179a243c57a8e070ece075c4b8809b0be20a6440747b3943a287c3b48761144614cc35a85a1179a075c48a8b931322299c4ab47298152072450685230ed21ca42f047af8e52286a3d5c4570ab91e963b28a1f0f4a1d8c48647a585ae1d8c51d42e5920e23fc46a8af516ea2a1c172479b9322)) (q (ReplayFast.packedGroup 6 0x1de40b880210a9a02842ed804308ae124c26784db218d010e7a6877b1202241c47f88d515ea2a5c5ba804305422a1c64c83b90082375427a80018002334a021c9af135a143c4a6404190620a845438c99077229ac6e18dd509ea334c01780430082214443b8c25068e088c69d40ab803a1de401082b913220b740028323027a04ec0ac817101560b9422b846f08ce11ac01b828905fa02b40478b731e9a1dec48388ff11aa2bd45ba83110a321f3c26e896f0eb20b247204311871e0c0e014817f057d0bf6191841485cb05c4055832305ca146424d80ad08290b9609e8a9b06460e3c2e18029058202b424c88070742431a107c565014a0b02055c13b04a2083c65480370a2e02aa107c37d06460f2427c8351040a084c10786ed0582322c0568f9284a30df4233846b006e0f2427c8351041e322a055c7710aca123c055849a82b300845f6801d8572264416e800506461de41c9831100421f2400e813d02762d8405680a50ee2123c18182510aca0afc01b845705fa0564207841703363d341a882e48607157c279401d86462d843e482b907260b74191877900d6007415f82fd06321e5c1818593048627b218cc39306460afc002806b05fa066c3e480210ef22ac43c8823b02fe106404783a908ce2a7c3b88565091e3d3405384990ef610bc48088ff118e2bd46c08ffa803b1f241c98785064600746548303151e2ac42c58281063a1062188c7c906210b96137877b0df60b92188c311000a0c8c3c883030d620ae41c982dd16c20afc0358b070ee205847a68bfd0ef62404463860314310c4600282b915361ef41c9899106461de43cb8b61057e01ac2de84d709b6134418887712266255c50d8a1f143a265c1e9431188d6124c24a80a704a20c443b886888623060c656808e860f35f450c430387262e3c6ab42b98ef20ae452a425d87920d4412e841885ff05fc04742fd960e202a16ecfb1000a255a164c6fb150d0ae60378fef09aa0e3a151c321067a19dc0c4839115bd0a0e6a68187182909ee1518400845f385c1f242258e160cbc2118698840726944db8ded1351031e1f0835306a2080c0638a8f1569080e10a820d18b6031c255802883ff00c401981d70c0d07f64078b36836f04ec77b81e082eb26ac1f38921123e21bc0f587b082c712f42a4844b1b4e0b120aac291065a39320a7c67d1e31045e14581af0e9103a6325877a818710ec2a040bf857602fc37786d90c261a4c3dc84cf2146305402d40bf87a2058a051cd6504ed025601583051ed90166007854480af0c845a440558f1e1bc45924053819e1c52022c8c5121e180c3c4816106b63eda01fc4f70a5d00ae05f8a25005a00ac488836500a61e2c43181c9007e2a041b1403f92223ab41b2878b099600fc117883105361f9c17e882b008900ae48881eb00a63ab41b2878b099600fc117805510620a6c4e683ad04f62d0c0a580e9100a238402b88770afe2b1c0154057845e17fc34a86cc80a7016402b803f02c207ac431891106ca1e2c0a780530b4a0d8c56389570522429c506866d0eea121452f405392223ab41b2878b099600fc117883105361f9c415802d03920bf4022c87700a600ac000814b06820d141de80c2805700fc4888ead045e0d943c584cb100a214440088370fce20ac418829b02ea2ddc1018045018600ac08b863080af00b40e4805700a6283202bc57900b2025452c80571265025629980590af224e402bc9111d5a0d943c584cb007e08bc431829b060e015c2d5405983d62882029c03f12223ab411783650f16132c0ff86b2807f218c14d836505722fec02a883112223ab43c584cb01e6014c2fd803f012a1f9c471882b103a016418388770d2a0d041a28117007a0a0c061405980aa24441b2878b1d5a132c431829b0572014c2fd80f3012a238c01f80bf03d620c45268059133621dc1dc815480b30a6c0f5803f00aa24441b2878b1d5a132c43182b900a617ec079809511c60c6430e86b1029e2fec17381fd139a028c4a18059060627d44b081b717b6137a0fec0bf03d6293402a891106ca1e2c75684cb10c60a6c15c80530bf603cc04a88e3007e0eb45848d488147028416480bf03d6293448883650f163ab4265886305360ae407980950ffe21cc0518bfa82ab1a5413d409590c60a6c1b282b912221e2c29d886305360d9415c883112223ab41128345007a02f4670811700a61e2c07986b1029e01445fd8785012a0c14177830712ae017440b8825018615e44c881b30cee1854309817d08860f940458938812b218c14d8365057220c44888ead044a0d1401e8ce10f1603cc5fd80bf03d629344fa83b9075a025402e881910e6028e5638310812b053c4888ead0d62014c0f58bd9053620c467080bf149a0eb44e683b913360eec4318365057208941a2803d017a045c01f805117f60b9c05083030032258416e86770ee605f43098567146e110c43b85f50be629ec1f284e3012a00da01fc86305360d9415c89110f1603cc2cf8ead00a22fec0f588310a6e00fc0aa822519c20d1408b857f018620a440d80a282ab00fc29b80f30b3e132c02887e7103a028e02e83071a95014e431829b06ca0ae4488878b01e62fec0298537007e0554051805c82ab24441b2878b1d5a132c05f88310536205c40e88250fce11fc1128ce114620d141de857f0185) (q (ReplayFast.packedGroup 6 0x151200fc01b001a1d940418f450a823e54225825a803700343b3876501061e3c13f801b1e8a0b646fd87bf095a00a400f8071030608bc70b81931a55007e3b38765010600343c7801b1e8a37ec3df84ad05b209fc05580290ec60634804801f019e1c14337401b801a1e3c13f8763030e062c11a818104822a7c7d19008801b1d9c3b280830ec61da40a38045001a1c7c23c81530dae03143df8f510d5a437c4d5869304c608dc11981570036198c46f82c50aa2230c00741578d021dfc0f840c5828e01140068f570df603143b18a250d4a055c06a835906ae0ea4099835b0b2e167c0afce8d1445055e022800d0d4a1a5c25a814702a61c8437d80c50eca020c12a8763144a26ac543891f122215042a3859f02ae1f2c6808a2282af1d940418769001e05fc0af81c506520fb20a9c147008a00347ab86fb018a1d9c3b2808304aa1d8c51287691e8a17e425686970d4a15140148385055201b47d985c5135605d464c897112da25e40b88920801b01140a387670eca020c07d81531e8a05f43df85930d4e055c0068cae82fb01140a381531f5e1d9404186971801054e36b88bf0d52146c119877d0eb103ee3b280831812282c47c8faf019e32d438a4045818a1d9c3b280830a6609543b18a2517fa01145118a1b13ae286428f8a1d08ba18fc228832f07be23441d78257064a270a022c147018a1d9c3b282550ec628945008a0313fe282442780450b8a054c48f879f0f9603ea022c7650ece28044ff89d30c7e031450484a70ec6213c5018bfd028e095451287690e3a30f40d0891f15ea255448888d902a61f2c0228b770d36178c1ad8af303f6181a0b8cb930ade114449d41599ab21c520a3c0c50eca1d8c47640c58eca020c3e280a90b5e131434b80c50b361b841fa413b871a08640294127975a00a2085c6ad0e8a1aba006c00d1c4102ae0f4818702fa064c2c8802921920f92053c00f147a01ae3b187690c0e41241a8401d86fa14e2004ca9b05ba0074055800906b6029c004838f000a0b744c882b915360074055837d00d6176c0e082b8815b192c51a406b86b601aa053c1b3207d01ae3b881b31e9a1dec48089110f16080c50a89f7147228bc15085231999002619182bf00d6009c00e82b9000a1de4004818f0bb61242004c16100d60ae454d801d01560b7400283230306056c0048f250ee2157c7a685c503661de43b6877b11fe2bd405380ad0d1205c428c8126815b124c28c8bec814f1dec48088c7085e137426786ad17fa4194302884117d1010e09d80910169002619182c102b6060c15c876d028e0034035802501560ae454d854d13220b740028323014202b43b8800906ae029c0218457041d029e3bc854d01420c6402184570aca029c761868902b21b5420240ad8a9a028404885390aca115c237804280d702ac15c832304421db4130806b0276179428280ad058101ae13082b901561db4191810b016a01ac15f8029047608d40bf841905fa04cc06d826f0bc9042e130825d057202ac110876d003a2a6c2dd8005064602442f2850509f6029c24982c7050200a4128810b16e610f488d428186460b1c0558023047608d4252841904df0d5c7e3426184ba007415c80ab04421db454d81b305ba0014191820f0ee2159404882c1057e2d3403580a702c208d4121818b0476129424c8f4d08320d5c21783a10ef60fc418e890117fa419446386050c5d097615c82210eda00744c882dd000a0c8c22b846f08ce11ac12e813d00520b0417f82be84bb1de42a6832301420bf45b9804304ba024401b83c908320a243e6425d816a01ac18142519d2e063a110c2b9044204f4014876d003a1de43e6828f0cea19ac16e82b9153618e43bd88ff15ea241c46a8901015604ec4c88005064602843a6840f0e8e094410785c50bca140415f82350d562ff412e83511c8109761508c99080e21da128c7470cea19ac2a6845708d6010c01b8633040a070c1374221803a0ae419187790442119c235848b05fa02e405d809100d600dc014828102fe106413083d50e9a1f32110c6390156007415c899105ba001419187790ef6241c47f88d515ea2a5c110876d0ee2159403c82c1057e2d3403582350486062c11d84a50d1210641ab83a90e8e0b3c35482a11c81088619185c50eda05c65f68159075240820acc755083102ae3bc80ab02e20562055c32301560b241c782b9003a094419e822105fa0c4401b825d15360b7400283330b8a05643b8828908320ea413683451a8a00a21a2c02100460f7444d8eb50b362ffc1da8f4d0ef6408c47f4333867a0e3c19182c1169a41bc2fb43119536174c3f48b4c84430ae400e802101560b241c78251067a2a6c2a6899105ba001419180a1001a051c5b9877108a6124c18883190666088219ec0910bae1592199c51709fa100a110c2210a390c667a6877b11fe2a5c57a890711aa2404720804114490c463eb825d195200dc28b8ece84a3008415c854d13220b74002832301421de422b846f08ce123c17e8b7300861f5c12842c9815600743bc802105921f3217ec08f05cb139c05a42c9804e0ae4191877902e21464164837d0fae09741288ca90926136c6b642c985721dc428c877902e2008415c854d13220b74002832301420b2405a82e50926115c23387c100850b960128ed3099e136c2cd42c98a32) (ReplayFast.packedGroup 6 0x1842cf85450a82286c4e18071087611142f483af16ae0bcc007802910ea24840bf89ab10de37c4716406180fe14a450d89c314322d5c77986b70d921b2c490891f116a244442f855d0f16160c230845f06e622f2022c76713f9007e6d6806f0a15006e3b389fd0092288c3b1800d0bc201842948a2504aa006c14c8767198e337c00f8045010201942f387cb143d0196490891f1022244442f85950bea1e1c3c585830fc20ddc1ba84c1100101163b18767001a331c2f080610a52019402487650f9623b40ee840b1242275c45a845d0ab9007e02280650ec6003402487650b3e28742a28541127201b400f8a190196350c22583d900c6082c014401f8bf6007a022c0650ec601243b2856f008a275a032c7cb0eca286c00d8763144a00343b38a1f009206cc030852904aa0a646638cdf0e02179c5da8a33123e1b1c362835b06ca0ddc42f8595135616142c180bd06a613e41e5803709c622f2030c00d1419006e4ba804914461d8c02487cb0ece1d94030801b0ade23b420589d680c308447e1800500c9006e0248763064a28943b28061106624f43b0801a80c339445c6806f0ca63cf2024c25500920a844d5806100d70a644ba40498f8a1d8c3b3800d198e095451287690eca1f1c139892101360b7c40880a71f8628946638273124221bc16f83e300f220441088a1f144a02a439482a5009217a403540a986621882053c76514361f140308763144a00343b48767198e1d94139892110de17a450c87610231026e3b487c50f8e1d8c3b3800d198e28943b28273124221bc04d8061014e12044fe40a79ca21e546d6409b8f8a1f1c3b389fd0ec6289412a809b075e270a04dc7690ec61d9c0068cc7144a1d94139892104aa026c4088533124a1fc44378865143e286c4ba89c307c6029c39c82e903be020440b8de90fb22eac15b836d00b9029e45a886f0bea17cc3ed808116a6157204dc273124221bc04d89fd0a52270422d854f0329026e4b8852912e5020e174822b10de00ea035c2df071227bc4e3827512b5012651389c512b2077c4bb401b88161d941e18763001a28943b3806b0092006a035c955124e15bc4a840498b8e09944ea401b881609543b18a250ece006c38082e0803706843ce892110de2e4c31388850c561d7400d89d3126a0bdc043807d08820efc03d81e68037068422e89310aaa20ea006c76501061d8c3b4800d0816006c0538049015202ac476806b0b3e15042a2843b00e2003c0148c65041605fc04d8c0280d71d9c4fe876500d601244e1850d1272095403f87650ec62894041800d081601ac024850d0036029c05488ed0ed202ac0978a23075e286c50c8957074a306c16986fb10da03ec48884c281571d9c3b28083001a006c0538049015201ac3b1868506521f4c05585dd1e8a183c6328a6121e606141d1823705861d2c54f853f079902ae3b3876501060034024876300d6006c05380a90fa628943b4850d081609542a08545087601c4007802918ca082c1538fdd1a4e3e344d5847706b61bec0cb82a107ce021c490891f10de2e4c41882d5068602f42cb85c513860bcc49a893b127a17a4316855910e902a62d7805b09c20392024c06b0ece1d94041800d014e006c20582550ec628943b480a9018a1f142d780e5015601446028477218e012481984b3052e3564490859710de171404982cf059a286c4fe8259021a0692062c06b0ec61f4c3b287690ece020c006806b015225d434280ff1446270c12a8763144a1d9c4fe836b127102a60358765010600342058763144a1da405485af018a079487d40c58eca020c0548f4500361d8c2d78663135608342cf806b144a1da4505810b0df63d5c22c858b06b619741d4815e815301ac3b28083001a029c00d840b0ec628943b480a911da02ac23b9033054a26ac12a87630ed21d94490891f10ca21bc52e834f0c821c8a055c765010604ec09340a98eca020c2a2806b00361d8c3e28663135603ec7ab80d51e1e1042053c5ad163901ae3b187c70eca020c00680458816007e3e588ec8037006c3e5800d0eca0114041840b003e354c3a98763144a1da4035859f086a0ca453090f306b61e344878af50a3e0ffa035c76501061d4c01385410a8a3e5421d8a3d009638e4104817f00d501163b3876501060034205801b0cfe1d8c3b4804501fe1f2c21a404580361f2c3b28083001a102c00f8d5304aa1d8c5128045121e2bd450d89c3075e141c3cf40458f0e1e242cf835b15e605642a2401f8152288a00dc7630eca02a4041800d081623b2006c7650106003400d80a9003e011435886e7048a08e41218a2301560afc1628781064a185c22180a681571e9412a8763144a25d4055835713562a1c0f5891e81571d8c4ba8255144a02f405587ad135502ae4ba835107521d8c51287650ece36044908b9310de1e94624859f04aa0a6450f85451a86012c716819705aa287450d8aa516122c7c322855913a5011600f801b015200343b2808304aa1d8c512827f02c2061c0c58235048201142cf80ab0c2619cc3d2900b12ea288c2a38351053201441d48a1f1ad2312443086b5056e0bac4ae40ab803e003413f8187048208d40c58763144a02ac1ab908a81571d94041800d0886007c13f81870302062c3b18c8b2011011600f800d04fe060400d8765010615047ca84430096))))) (q (q (q (ReplayFast.packedGroup 6 0x297c0478a19015e25d414c89c305ce02a443c888f0172203c47f8a6d143e1eec5128cc70d3902e60118027138600542f485eb143628743388a8f0172287c4348a6d08761c3c48083d91356078c431823704e102e63388015024e1c6c658852f1e26360a054c29910ca1fb440890c514da17a42f585fd143e286c50e8aa10e36282c4d5408b93fa270c2cf80af12ea288c054802116d6289448783af17e22bd42a940798ef202bc4ba89fd191a00cc18f899105320cb44e182e70b3e295452f8f45182a2834511852906de2dac2508757122a18e440885fd1e322862019c59f0ef2323452f8015015e25d44fe8a55021200cc7a28c1500522834511844509ae14a424e86390cfa1a0c3388a19143e286c2f489030d821e1c76f8915055e29c2019c03314be1de452a8c8d021202bc4ba89fd0516022c50f8079143602e433e846514322834054852901fe031c4c840ff872a27f450685290bd2287c1458779191a297c00a80af12ea1ef45128cc70e021afc1f58197135607bc1e38c3e818f286c2f4829905de29ca05cc0150bda00d407f808880f3287c1458027002a19c47c38707036a121408588691432264411a81790486065c217843b0a7e0a6417781b7016e00dc03c846d05a2126c43684f709fa231c3558aa6811700cc3bc8c8d14be0054341808b024e0232045c03314be1de46468683177a286400a8131048608d40b08155032e295408480af12ea286c2f4863d0f92288c05480b9085e10ec29f8605011602dc4628991214e01e463940b99436286400a8d831d7a115c23d8b2f11a2231c5718a9f1aa500ce52f877914aa32340848015015e25d44fe89c30602048c028853f025204bc05c8141024a045c01986830262360c0c3823502f2090450c83550cf207344d5846906ba286c31e8aca806700cc0138779143e21a428e86390cfa19c423284950ef6286450d8a0d0152115c48089070bd214a460888d510ee065c59888a7039a2d4456a80c7144904be3bc8c8d14be005452a8109024614fc094802700a202bc4ba89fd13860c042cf8079025e04c450f88690c7219f433884650ef6286450d8a0d094a02a4480890711fe17a429488d5152e21dc09d81cd047a0a541ab413b860207e40f78671032e286c5968e950bd23d04512899113563d8c59541318d060a340fc412f80f21de40578975060227f46468a5514be05840c382350486090450c812f144613ac2528131056e0d5c0e6413189d62834294886110c622cc4808a6d143e1a0c3dd8d83198e1eaa097c301167504a63bc80af12ea270c180859f14aa297c60a80291446135c1b784a10c721272084c06d020631ba057c779191a295452f80af12ae0054193800502523942057c77914aa323452f81c902121de452a8c8d1ca21de46468a5500de151c2cf8779191a297c00481c90d1e2954037842f0892111421d8a190cae04bc5118da701ca305416280af046a058474e85eb07b22872097ca190cae0724183890309422ecc4808a1f06b61ac46a988c7058a05840cd88b90f06286a094c6f90c45049e23684fe8233195c0b7864c822f048409480b8821339446cb86db00de36ac1e788f50a8e04240bf8445005104366318c1481170c7c05b8123022e022a07fc015063e03fc0148ebd0876042c0d7808b0a85042e0fa823b03ed03fe2228515093903ee791879e819710ac2389132818b093c3fe40b39b7a1792047c67d011d02ae33e808f1a8d02a6013848c814f0c9c7c4409b8e5e1aba023c791008e2a3a047c7910505019622580648107139c059408180e21c4c014407f8892085c0b2401f8c8602042f8870100fe020c5c4801f11b623645c988eb1b8d020e321892112462e4c4778dc6810317c4380868d0f3a248448f8b9311b21894276889680ff190c380807f01062e2400f88dd11b2245c475878711d21cfa00fc643003e020408f880d107a29e438088970d36023c48a891717261fb44778b810ef61d041658151039e06a2047c7890f0e03d411184bf0ffd020e321891f1246244446c88ef0f0e225c39f84bf0a2501fe0408643003e1c0445688af00fe202442e879d17d22f8c62383b3123e073c48888d904ee1e24111869a8103190c00f85f10e021e7c624832f16461a64490891f124612fc2768b93122223644778b810f121a6c3a0873f04460fdc0e78483067501fe2f8889d1012047c2e7832f044a118a00fc5f10e0201fc4918ddb1aca094c00f90c280ff1c0447788d50e82092c5c040658dca186a030c16b06ea384a024c17b00ad01167b186eb0f2d00ee7a68bb2801b035401d85970b5e34ac0108ba5079600343e8403b808a04cc0988191007617e2022c033066e04cc0c880d5160100ee06a8353174a12b433785570051007e84388ea8037012451180450036003412a8763144a1d945068a1b138614a41d7803b003e020c4ba403b8ec61d9c0068cc70092006c512825513862d5c48f885f122224844378045141a14a43b28a1b00c21da40d985bb04223bcc01d84c30f1616142c186b112ea0d6c05e849f06561bf41a984f906ae0b0415f83ef046a056c04783d7005210e4244842c803f0184024800d003d01863b38fc30ec6006c0248a23008a0954512893900c225d41b589c280c3011455680450ec60954006801b141a14a403f8767198e28943b2840b1432) (ReplayFast.packedGroup 6 0x287c00681c90cb602bc4ba8305144602543bd89ab120223fc4888af500f20a644c88d470b3e013c2508bcd1f0e22dc1ad8a1d1ace015401f40798892151c028877b1202218c15b81611a8e013e2cf8dce800f004c50f800d0392196c3bc80af12ea0c1452a816f011e001c0278a230d82240c05486090b3e0d82027c007001a072405785fb12ea0c140b783071202218c159804f13560d7408a8662809f27f43bc80af12ea003418285fb060e24040038a55015201440728a0d011617a450d816f10c60acc07888ff15ea241c3f787850026287c0e48c8d011e013c32d80a114be11f419c80790f7a1cb44e182e319d6305407b854b0d862e8203cc9fd0ef229540728a0d144a387c37d82e301a1001e0098a1f001a072405785fb0ef229544ba8305011e05bc32d8a5f08fa294c3ae875f039a180c30286b10d821b0c2178a23000e131420f8a0d060e240442f8079198e2ba47e84079815e25d414c8078811f2b3450f40138ef202bc4ba800d14be11f45298a550026106c21d808f17b228642a380510171001e3ae829d053e18140038148817305bc32b8305060e02a4480875d053a0a7c4638b870c0a1f6c2648895086d023e3bc8a550026297c21d8c010d62003405789750de6319450c81ed1439004e3bc8a55011e004c063859f14be05dc05c40c78b721ba2009c08f0b3e1de40578975001a0c146468a5514be004c3ae81cd17b2286432b816f017216e402e8679060e10bc72f40b9801a1de40578975143205bc32b873d060a32340508a5f08fa288c2508bb3060e0ddc1ba836f0d92241c40287ff0fde216c3fb8d4e80bb16dc60a85af1ec62db43864013811e1cf40068779015e25d44fe8c8d0142297c23e8a5314aa02e402e8a1d018e288c0098bd91431004e2f5841d118a23344078aff0a56004a063c5af141a14a42a3842f0892286432b816f0bd607f202ec08f001a1de44fe8c8d14aa297c02e8c150b5e1f2404d89c30cf2112450c8657141a1c3c4d58e090f76289202ec08f001a1de40578975191a294c52a8a5f144603fc02e81771431017601c873d060a028423e80c7002705bc32b8305056e0acc078837506de017440b881d1b7621643fd87e700261b246a088430c0503fe1828bd9143205bc06382b311f60d6c4d585d5187638f407e858f0255031e43189011af902e63bc80af12ea00346468a5514be014403680b8813716dc60a85af04161482047c08f0ef2323452a806d00a20034057897514be026c4c88299017302a40d68a1881530c1408c409b8ef202bc4ba800d060a295452f87731436192c3bd8901118e351c2a08ba31431023e3bc80af12ea00341828a5514be152c2178449088a286432b816f011e1d742f485eb14362874183890111fe231c4318af5152e18246cc86b106b61e0c3b98a5f001a07244fe8a1b143a19ac38d873d015e25d418289910ed628943318c1f1b8626ac38c8e0b042a0ea40df86a70d723c4c31b408f801a1de4057897514aa297c2a58449143205bc32b842f229d022e2948876808b389c50f403f998e0772019c32d09a500363bc8a5512ae00cc2a08779191a29540068a5f088a00a4036808b12ad00364fe8957008a288c013821f14be1de452a80331a8e28646468015015e25d4529800d141a14a401f8a1d1aa617ac047809b0152287c434864f085e233c71382af055a0bb2054c5eb002a0a34093808d13860dbc5bb891510220a6472a89908137351c6a98a1d004e286400a809b051a351c50c8a1b0c7a287421388d112021dec17382ef1c9a26440cb8e890ede147a04dca1b0c7a17ac50f8869085e233c71382ad2285023e50e85eb12ae18e43418671143e286c56a842711a223ac4808baf13e6430c7a18457049609dc26c88570b4616943ff403f93fa00345068529008a288c52f877914aa00cc6a38a19015e25d401f86390d0619c450f8a1b11da1b0415889010ef60bbc03cc76f132100fe00680270ef2323452f801500f23c4c6c1803f093501e652f877914aa00cc0618a5f0ef2323400a8a550066011403c809b00c6023a04dc023004e05e486f88bf18ca08fc434844d158618d40f9408f8ef22954045c0330a8901e66a380151d7a10ec3d980230416437c45f809b18ca1ccc476400d804e00cc3bc8c8d14be005452a846500f200342828c7a801b297c3bc8a55191a00cc013846500f201140108a251446351c05789750f7e12d404588ed051a1b5c2a2806302f222ac4b78485001a0e7a045c77908ca00542a2805100c605e40d8877303e6264414581ab138501e66a380790f7e12e45ff842b1b0501e600a8ebd0a0a0d242c9404594be1de452a80331a8e323400a804508ca1314072843b00c601e41a487bf0a0a164a03cc0210046009c547820b1a4e103430787830e96393a022c77900f2270c52f8a550066351c50c8c8d0116011450e408b8046009c6ab8a8f046e14842a085450876018a022c779015e25d418089fd141a14a452a85eb008a24840458a1f1aee389a045c0270dd61eec3cb8a25198e3d8c67889aa808b009c3f6881114da07340228a1e80f327f450687790066008c6468a5f002a0cb43e4828b072a287c6ab8a1d0f7a2894703892117261e5c5838243143212140f7864f0ce2065c820403393fa1de452a8c8d00660cb418f899100f2022c2d78a0d0a52)) (q (ReplayFast.packedGroup 6 0x74210ccf71001d071606781a7196607120d3c1a90d4d03ee1df8717034e03ea031c67700c508460158efa80171a0c0c88177005204f4005420f834a44ca0dcc20d1ea231b40dc8814841322140f385f30fc1079e44286270c4a069c0f342059ce21e746c5879e80c7080c603806305c90786006800681771a9c50581a50051024630086090bde08b40b940558de604f41c08054801700540f08091017600dc0058105095d024604881e083f70edc09741d9834a07420aac397013d002e74c800a811b0554341829104d60224392808c836b033c0e94113838a073a008c01105ee0762085c76d025503e630a8613116e136c3ca80f903c502be21e809f027a02ba021c5f10f32057433b8c07008617140d58c3d050e247c46c8113036a06ec0d887950052061c102810a836b1e5c0e98f63093e133434f875903f609b41ac4113836a07143cb81131ec5010e33b8c070412033c0e280430c26065c26d81d0841319dc0e78183037606c402184b90d1600a427b828d066900fe129803e8407110c30942019f0e1dc40b841ff8cce2df20fac4bd03e907f67c38130822f06ec08b41f98eea05aa0fac0a91a8e04c20f9cbd90261045e0d88028806300c408b819483e31dc409541ab835e06ac01b412d825a03720f6c54503de07b42a041ef83a2404c0e941ed9a1e2ffc5dc81ce8347118c44f88a30fba068c40941eb8c26186433e88b682c7148c6da8dec8287050c0ad82f102c5028e051827c833b0f1c0ce401f8d6a007a0f4c02310cd07962bc85c083c715e42de40df8af2037a06dc57901b5077e2bc84ba83bb15e425b40dd8af203720ebc5790bbd074e2cd8a0c83a3164c50641cf8b2e28320e2cc8b1419070e70b8a0c838316b450641bf8b6228320ddc5b5141906e62c78a0c836f164450640c9819228320dac58d1419033e0678a0c81ab035450641b38b5e28320d8c5b3141906be2eb8a0c835b12cc50641ab8ba628320d4c4b5141906962568a0c822b034c08a40e385de038a023c3bf008d067618d82928333062c80e41978cee06ea020c4bd0081065629c81fe811b19c40464193804e2b4a0c8c67d1779063e2db8b1c831b1b745bd409788fa025a069c0d3025d062e32d812e803702c400d41838b3a28320a8c1510f5106063ac828902ad049e27381268037006c1bf417d803608a20bdc01b0b3105e600d856c82eb006c7ae4171803640120b7c01b1fa105ae00d8c8c82c7006c4b0415f803627320aec01b0fa9056e00d899a82b3006c3e6415780361f420a9c01b12fd052600d8776828f006c52b41418ef604fe31e8a1a8277001c09741238246394209cc01b1be6266c1d389cc826702d4097413180363242097c01b144104ae00d8a54825310bc748412780be0f92092c30d128d048e53484db01fe3abc5c58e391e550466028806d160e1e5c29f86f70c2503b6447892101da0ff4413839d0271045e0ad825e807f00fc1004115943a286c4fe85f10e61029660a80a481d703ac2a2410f8f4e1ab435486070a06075a085c28d048d04263cb8f791ec501062a481630896184402d4001904e0a84000804081ff01bc82340f981fa0d5a07bc6270c5617cc23140f1877e39ba061c37d058a0b04190818e80bb16e402e40a58186029202cc0c300b103ae381806281cb39943bd407d94d601f403d8a7c81c70a646e140d18c96268c2f8847517e638046fa8c3c81970b6c7c040c79522016205cc13f194902de2f48475076102d63b6800681671dc400340b18eea001a01ec35d05360c04490891f124a21943f688310fe22a8415a877b0682423c1fd8de907f2074c0758249021e00f42b44021941e008451840af865a017c05840a9803615aa052c5410a8a111486540958a8a1504036844b176d023e1a5833e81170c2c32581a10ef62a6473a40878532362203cc8ff152e2bd44808eb90332010202ac7510831014e1d782268017002c273404f83860714134826b167d011e384819d010d010e2148612807f212c53c401380260e4c3e3904a80670e4c3de87c70f9200cc01f8fd1182a083463180f9081214245b0403f8db22a3c36f8cbf00e20a142048def03363912019c5af00a6355a009c7c70f923244802800d8f7a011c0098033182a16dc2d78795001a08347a882e307b212c43b8873a8027011c3de87c700263f441c18c150b6e16bc04d820d007e018c2738351081e102405a403f8876119c01f85470ac202cc0e884948027004c4d54033808e1ef43e38fd1001b402419687c7001a1e5c2a0854508262bf421f844b099e018c356869302ba07c43b88686801b0cb400687bd0f8e16e460a85b701361e5414580330a7e018c01f8043006e1794814826703723c4c0528564808702445b381330aca1dc4065403f88e230c2019c28b065a151c02180dd0066110c21487750d5a1a4c3b8868704c607c2019c4e707c9004e19c800d1ede0cb400a8013151e00cc6ab8b1d15f900ce2db809b0ac200cc2a380b70876139a019c06308ce2ec2009c06d006500362d7891321de355c2568afc800f1de452f8a55191a27f40578975001a072418280130cb6287c0038a19089200fc2a3877b120223fc4318af501c62834028806d160e2f6c50d85e7144a11246a38c150c3209040b088b7056e0a640e68d67132100fe3bc8a5514be001c50c84490026) (q (ReplayFast.packedGroup 6 0x1ec0e78083837600a2035c00f025628942a687711322270c17a83af010626ac1508a19143618f486280fb00d623fa041c991144a0ebc021800f02ba04ac3b88a251432264450d80830c7a2f7a041c6d30f3e1e8437d85c5034e3a8408981bb017501ae57a8a9700d337546ec4043825e003c61a80430106003c0548eed0256289450e877113d6148c4e189910a3e286c1d781db0f3e17c4325892112ae204418b806a8087003c0958775001e289450e815d010602a40958eed0ee21cf402189ab08ee270c4c88a1b16ba01a401e8957062e25d2021c15d01061b8c007812b0ee2270c4c8851f1436076c021864b12ad020e041812e814f17ac35d816d0c0502963b889fc813b2d744c940839432001c05980a480f706c40ec4075986a2642033c30b01d1014657a8a97073a370c38c404b802a020a01fc3fd1d160fea018c5eb152900965838793019e0d4a00dcb891bb61bfc274811f007d003e09780b5138600c40ae86e317b20094025815d00a228940078031003607344d580d306ba00b43bd8677120223fc4318af5056643f40b082ba804b00c40ae86e317b2019c025815d0e7a0144007801b144a286c069877b1202241c47f89090fda218c46a8af5152e1fc46bd839d061200bc42d80750d22001c3ba8991004a0a641d78c7901da37a413c40759436289450e851f022a2d746aa40678062057437181b302110146007803102ba1b8c5e78661040601444d5866303fe301c0cb8c1500cd014601886610dc6080c55c8bcf1f0e003c3b98f630f2e305402e81ff047608d43b88c53032a11cc03a85108097003c4ba40318266289409780a7001e006c003804b006201444e2807b12421fb405e877a80a3003c0538007009600c400d8a1913560304678403180361dc40e689c3143226ac4ba8031143618f42f4877b120220c443b8581211d012e025800703661514007801b014e027449088650fda1dec02889c5017b18f43b889c680a3003c00d877b00a2029c05e8bd3135a18f43b889ae817b25dc31e88ba813b171403dc7751939012e03d80070366150421d8545014e07b40c7800f039e02f4837804b14a203243ba820b013a301423b8c6706b61bec4d58d071845029e053812e818324843f6877b0c7a3422053c07b000e063c7b18771014e05743698227041a0b8c0ca8f56814f2864052ca1b0c7a1dd40c2407b944a01ec09740978eea07ea03dc00f00f6029400d8097003607344e18a19135625d401880db06ba1dec48088ff121220c457a87f1068609341fd80c10b0238ac4608cd4814b01ec0d985450a821a5c0f74097938626ac06d80e480f7289409780a702ba1b4c0528171001e006c098807b012e27643b880cc81b7286432a89d6812f1dec5f488ff0df62bd475087a101d60ea4086407b93ae17242e587750ee228644ba80971322286c3bd82990bd203ec48088ff1552203c40681690a5900964ba89c307c6264403d8299075e038c75480250e31029e0978a1913ae19540b887750ee20612052ca2502e206cc11181af0356029c052812e814f06cc109815d04661b4c0d28f64814b003c00d81710366088c2e28975026215140368051013a0d6c3b88775069a248443287ed056a1dec14c8370806300c44e1409b93862d5c4c8409989561a9a04ac1a503a601e60e280d51ead01ce34b86ac80df150404a844b0c163d92011c5451ab2008c082838b1d6e0292011cd570baa008c05240458d9e077201fc03f15b9003e0078da70b6e08aa018ca25075a26aa012c59514f9003e09780b5001e00c4012806f058a0c5409780a7036630542dc85b702ba05fc2a380790876001c27383e5025a03742b28121090d003e0fc80db097a30540bd8099004a036c3c8809b001e106c25e812f028605740228771046e286409f877b11fe2bd454b807281b7067c01240a7804a1e5c369815c804b04bc05a812f014e0c5407f8025000e1dc47a68184814f029c01280db182a05ac3ba817a81b71514053c13b0eea00c4012813b014e0574097814301b628943b890fd12421fb43bd80df827e286206dc53f0366063c02e850902ea003c34184670b12145c0ef842c814f01c404ec22f0f2d0096012815c80632dbc11c8c1500621b8425e85b70b7206cc0ae813100de0c5403c8a690d2e1a4c74f407998c608340c9819500ea036c0ee823280e711dc5128939132226ac0398a1b104e0a8403e40458366075c60a85b902ba01140a284bd046e02741f480df026901167ab8cb118ce12c48744031847212f4097814300621eec0988a69085e0112018c239097a16dc2dc8c15036604bc0a18131014201bc18a80a702e21534534844f006228944e18a191322255c4d580791d0500c68488031032505ee162817f02f5061651289c30a3e076c4c8417b858a06140bd40418d7a010211cce510261067e0cf8d568457394411c81310c7608aa11cc09902b908de369809b0f2a305431481750a1205ea115c797033e1ba2012c6e3097a016c0208797004a009c15e8cb6828708ac0a1818f026108ce7ab8f46845f1ba40ae422b828616dc7284143825e050c1738da7062a0b0415f80710052061404740318062036a0a1c1391716050a053c399014d050e0a1868f02bd011650e8045143108a637a8227805230542a281050f2d08961c98fee844720bc0e84221835a) (ReplayFast.packedGroup 6 0x17614c8d54809700541a984f918da011e0d581ad030500fe0598a1a805f18f43bd88ff15ea241c46a8e93120204742f488c71222011448487f1005e04441d985250fbe00fa017c63d0bd211d474980b7005e0dcc42d80ef094101163658789045a180a021c63d0ef623fc57a890711aa240402183690fd5010e48883670c7a17a423a811d0762336c70240418d8a168c5d9403d801a055a019c1bf00ed00c60068a22805b00340ac402581723e02011c377094203cc5654015819e319403c401383a206a4089400f804602a2006c00f0f9204bc00787bd144a02c40068013002a00c4007802380123bb200ac0b1143e008c01681fb002a003450e8957211623f448388ff11aa2bd40cc8ddb004a0ea40b78117006619945e18c530c29008e01681fb00460054009800d001e28740198191022e00f447f8af5008600940b7403d94de342409540259bb60ea4012403380463bb2016c00d002a00cc0118013005a4022019c6d9001e017c08b81b1008100b60078eed032219f40224023802a06cc0068023002607b40d9806e804706cc007803318be2bf422581a502c9005650f802d0026003400a8663007a3bb44d5800f07060674011813d116e2c1c0b78619088e078a01ec1fb007a02c40fd800d0db200b400a8663132225d44ab818b13560a6402388fd0c8e05bc48388ff01f2235457a8a971baa20344508eed08fa199450d83a51a06046c07b4015805a30d40fd8015007b00b44c88a1d12ea0a6400387710079005600686d9001e004c02581910cfa00546038613015e10f4273800680973bb4016ca1f016200b4025818b000e3fd448388d50ee20662025c04b002500b6058800d0066053c0fd802d008624843f68e6313ad00b6007838303f60034019814f002602844c88a1d132e25d44eb8007053219642a6877b0c8e2fa408c806f0a8e240448388ff0b9601742218cf911aa2a5c3b88039005a286c2fa81e6808b045c03d40138162287c00980a8808306e40d681e8802700340fa8012806312f4007839300821e5a009c045002600c416b89751322255c3d78a1b0eb62c32022c1fd0019004e00686d9001e004c6a384491a2e063c03f81b30b7207ac747804480f7055462f40338db2003c10b8012806302a400680ab0261008e00783c70bb100360588a1f1432003c011800d00123bb4112800e801b003401180a103f63014536890111fe2bd454b89911356001c6ea83b9150e1534000400d943e2864011800f001a002400dcb8d1dd9003600681fb067229b448088c711b2241c47788ff15ea193c50e89970e4e25d439b8add0062052c00d400d9432003c011800d006607ea006c00d132101de0d5806a80970784007400d801e008c0068033801200cc776400d8046001c53688ff152e2bd44ba84210532241c46a89010c9e003c2a6800d13d615cc3b88a1b0bd2229c43b852708ea10940d14023943e28644c8804b197a29b447f8023152e2bd449c89ab00ee44ac0524023943e28640258cbd14da23fc57a890711de240446c88c700460ce40be8957143a1c9c01880a702ce006a011c0a9000e003c019804b197a008c009404b809602a203bc991135633fc50d406b8442073c06a803680bf003c1c187971aae06d40d686a318da1762025c007143204c402581fb00be287c53688ff15ea010c0c78229043e0ce40fd8771028e0b5c0a08901120e287c4c88a1d0e4e286c46c88ef11aa2e4400d405f8262001c02581fb14321dc40a088ff15ea07ec0118051932226ac6818a868097003c0c782848047008c60a877118c6286c50f83a91645010e3cd89aa807b287c4f58a1b0a463722016c7dd103e29e40428086801f00b4007810a805b03040978a25138600f4021802d02ba1b4c00780a91dda04ac4c889750ee219d42ed83af0532184c21e8a1b18f2255c603819700be012c080810318bd00f6097803d02ba010c016800f0672115405f403d808600b40ae86d3001e02a4776812b135619d443e8ea3021e0634309809f042a10f407e8126805b00b40ae8043001e00f4028405b93220bd44e14051825e289403581fb0d221cf42e389c313d628644c8897513fa148c14c80510ee2016a028c3af120223fc43b85e900a100f60978a25007a003c035c12b0ee2026c49087ed0439016e06f90c4807b2894155802d001e17242e385cb138627ac50c899113fa148c17a83af0ee2286c31e85e90ef603ec48088ff121229e440688c70a4e21dc54b87f1106a208413d8431149e3d24302808504623c0473a402d80860574007806b005a02ec02d90090eea02ec3698677180e04dc15d86130bb61a4c0c3843d032e06b40dd81c30f2e01ec1038077012500b6021806b02ba1b4c00780bd00b600f40a981fb02be28940ad89ab06ba00b433b8c07026e0aec30985db02c2061c21e819717f6070c430807b15ea0eaa01ec9c3001e057402186d300d602f402d89ab0cc619dc15d8c07030e04dc309843d0bb6065c0e1807b0b8a11dc512873d184200f44ba405b8da602fc33a8c93034a428c02d8bf9010502f60ae80430da602f4021815d0da601e406480cd20522c62066cf6306aa0834041879681931b4c03c8f6300f608341ab406b825e01ac060c00f186902ee3698079017602f60d88094817719447b1835306ae0f6c1068037005206b40dd81b480f7)))) (q (q (ReplayFast.packedGroup 6 0x1b1c39e8d530d62072400480010eea1db403c80550b9a272459183af0782271401986470005005e0998a1f1aa61ac400b8007001200643ba8138802f286c02e80171386002486781c9005e286200bcd53000201a435880090086005c024805300fe021421f84ab013210b40a48ad9004901766a986b1007a006600080690012010c00b82910092014c03f80850eea1edc21f84ab085a071c2338019192607da019c043002e0124029807100fe0704042820f0f4e01ac21f8cac802b01a402e801500c200a427c803280bf0ebc591404180be010201cc0390121002e5a7800a810b08640054083837a002a040c0c7001501fe061800a80930124005407d9c92002a03dc7b50015015e02b800a80eb19a4005401d803a002a038c497001501b601c817280d318a40054067a122002a031c03906f1018671c800a80b70e1c005404b9872002a023c0710015010e1be800a8037062400540178642002a004c0070eda002401e400f91fe2bd448388d500020ce44f2895113b603444ee4009802e002c00d8000800b002c1be804a80030004002800900c204e2004c0090002001402d8c35008e0016002800980121dbc7dd8000800b001400780a8800b002c0028eed001f003c000804300c31dbc004404f809e01ec186807e80bf190c7bd405992a60c3c4994009801200b202ac07905f601fa029c2850015014649d830d1389013e09289d08013002401e40478246002a004c0310012001a021c99105f624e2007c21b001500264d580010eea3eec005800f0002002454d81308013002c14882e700121a0c2b182850a3211142ad85890eb215042a386fb0b3e08641ad87f3132100ae2be8570800302cc05a8000802f002c0588008800300f40188a25000e00b400580170c72000415180111e3200aa020c0ad12bd004600889db0cbe256a00bc0170057002c3ba800e802f1dec01588ff15ea005c3ba8050802f002c00080410546005a015c001008200ac098404180160c8c36d402b801611246a38d17009e02042cf802a806b01640054001800e28643ba803100a611dc0238001147627e44dc89d1133e17a431e835f0542058c3bd890111fe242429288c7122220c42938a970fe201145bb834106860544662400194361dd40188053008211dc023854d0c7a1dec480890711fe235457a8a9715ae000402a8043006a261a020c477135e26844c2863d00821dec189808b1202241c47f852511aa2bd46e980b680870ee41508af5152e32646e18827008501564c58711054201a2029c00b0eea011c00740439baa174201ac35f0ef62f8448088ff121214942d3891115ea1fc41b38cf117ae183406283f8800300d40218d7b1326259415083b91d7200042ca807c808f1dd401880471356289406b88ff152e286c4ab82f91321011e0e480470082037c1af877507e611dc3bd8be1120223fc484852512222bd43f88e6b07f20fec11884cb0ffe38ac51240479356270c0238a19144a010c50d40478016011c5f78285009f070458e404780160c843bd8901008e0a1401381c1034a013c0e983f504cd011e0238a18809f07040d581d8808f002c12b8a1c8083020c4d789b9135a1cf401740398556002e005812e806b0ef470240038ef623fc57a80f1101222b442a8a791106203448388d5110a14b402088ef1202217c00f8035014616943a184a10a26039c10485870006128a01ac6430e0239c401a400b816a002a01ac7ff18aa08143a1400b805a04bc0038097025e002c0034017802e04c433a8d170892351c083849d0a320032005c76d001500ae3588bb28047254c4f8864b00710046325864912a1002e00880230402002a008c1f1001704bc51280350016198c00889eb143625d401889ab1386255c1b78067009e192c2508901120e23fc4c885a90b42244446a8af51f7a0c241cd8a1d14a600543288047005500d6512800b00221cf44f58a1b12ea255c325877b120e23fc3f788d515ea2a5c50d89570c9600c41f9812b0aea15cc3ba8991074a03c4210806109e200d201bc0d1124d00d640485bf0fe9002e0978a25001600f2015c65100ee00dc02f83db06a5002e008812b002200ac14880230cee00d449087ed0ef6034c054800b0eea0f24044403580560044029851f00461e7c1d4800b852219dc77680a90eea0cb4044808d00aa00d404385190015014e01186770da20a4477680a90eea02240468dc08057004450d8975006226ac01589010ef6024c03a404f8342014a008c12f007a001c4ba8a2500c6198c01883f3004626ac0bb80111436034c50e895700731dec48388ff11aa2bd40684011804605dc2a683f30e7a1b443ba804f1436034c4eb899112ae0e943bd829900c2241c47f8c790fde235457a8a97077e0f0427882d10b7e200c0ea8011104605840428a7f09ca00e2031c03d0062001c04a80230136112c0988197065a01b409e854500c6167c35880d31765026e0118677180212a204ac0230cee3c62011c023025d024e015886d0422187c75c400d801a0792043c00d0301020e00681ca80ff0034395407b801a1d3a03cc00d0d4101be00688ec80bf003463e403f8ef62fa45d989010af635c2011ca19016a00c401f89750046289202ec1c10daa0252011c63d0ef6241c46a88ff15ea24042f488c71222011454b800700ba008c05b84211aa9) (ReplayFast.packedGroup 4 0xec25086b11432003436480e100c5003600480010262003401384d109b638f403d4017808614f40cd8074802b00042a08545008e319400a8cb3042a00747ab4015810200d4014820d00e5000e0018013801202a2001c0070eda000c004801500262ff400b804f005628ac5138a31003e28a200bc01500060024000804900a61dd402a801880270054001800900021dd403c80551766167c00b80131456289c518805f1389004e0008003001200543ba80551766167c3bd890112221e2400b80f5118e072400985a30049004e488878906b6167c000807709f2084c22c86af010606dc00940178092020402940158006002400b801517fa00840178775027200aa017cbfd001228c45148fcf00a200fa015cbb30ef6167c48081290a8100865fe80170a9a000c29981c900121dd480c8139120223fc5d98af50056289c01089c5013a28a2015c9110f1203d44638603008a131c03687e70a62053443b4015802e000c0e4800900021dd400a90190272240447f8bb3118e244457a85a30b4a1e240158a27146227146bd839d06120362015cbb30b4a168c2cf80259aee00e200bc00300120004024805300ae058400b8bfd0eea006483e86031196020448b859f0f0d00665d9859f0101005e02986d50031000e00480170e7a00ac00b86c1144e)) (q (ReplayFast.packedGroup 3 0xb40028003001200040058cbd011e016c37981f2800b000c0048179005a001401e400b803619dc00580650de6011c03340058ef60fcc00180010096001400685750029003e00080430012032c03e400d801a000a002c0030ef6000402583f3001a001400a857702ee003a00ac8ff15ea241c46a800900020ce44a3893d006e24fa006c00901521b4400481f2800700c405980b50006004a002c00900020ce402c89f9004627ba001c00517fa354c0018009002a023c0064015800200145fe8d530006002400b8cbd001b00ac50c400580de004c01e80030002005c0a48001000a000c0048017197a0fcc19c80150b3e) (q (ReplayFast.packedGroup 1 0xc000804d029e0102000c005000618e4000800b1e320042002c0df0007001c3b6800d000a000c0078009186a04e2007c0090002012c0078cbc801b) (ReplayFast.packedGroup 0 0x4bc0598013000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2448729 : (runProg 6 (evenMask 217) (s2448729,get4 s2448729 0) p2448729).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  intro h44 h48 h58 h59 h61 h112 h122 h123 h128
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have good : Claims4 f s2448729 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3375,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1025 u5 5),Z4126,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1614,(R Z2562 u58 58)⟩,⟨⟨Z490,Z3603,Z490,Z490⟩,Z1191,(R u44 Z1801 44),Z2691⟩,⟨⟨(R u70 Z673 70),Z3859,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1388,(R u71 Z1999 71),Z2811⟩,⟨⟨Z878,Z4061,Z878,Z878⟩,Z1510,Z2289,(R u123 Z3087 123)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3425,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u6 Z1063 6),(R (R Z4144 u48 48) u112 112),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1649 1),Z2607⟩,⟨⟨Z527,Z3645,Z527,Z527⟩,(R u57 Z1229 57),(R Z1874 u5 5),Z2729⟩,⟨⟨(R u71 Z714 71),Z3883,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1412,(R u57 Z2067 57),Z2836⟩,⟨⟨Z907,Z4077,Z907,Z907⟩,Z1530,Z2335,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3508,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1100 70),Z4160,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1725,Z2651⟩,⟨⟨Z599,Z3757,Z599,Z599⟩,(R (R Z1318 u89 89) u122 122),(R u6 Z1915 6),Z2764⟩,⟨⟨(R (R Z789 u72 72) u112 112),Z4028,(R (R Z789 u72 72) u112 112),(R (R Z789 u72 72) u112 112)⟩,(R Z1450 u61 61),(R (R (R Z2164 u105 105) u108 108) u122 122),(R Z2881 u64 64)⟩,⟨⟨(R Z947 u67 67),Z4093,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1553,(R Z2379 u112 112),(R u128 Z3297 128)⟩⟩,⟨⟨⟨Z450,Z3563,Z450,Z450⟩,(R u71 Z1144 71),Z1763,Z2674⟩,⟨⟨Z633,Z3816,Z633,Z633⟩,(R u123 Z1366 123),Z1952,Z2788⟩,⟨⟨Z845,Z4045,Z845,Z845⟩,Z1486,Z2214,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z982,Z4110,Z982,Z982⟩,Z1576,(R Z2430 u112 112),Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3382,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1035,Z4130,Z1035,Z1035⟩,(R u128 Z1620 128),(R Z2567 u58 58)⟩,⟨⟨Z501,Z3613,Z501,Z501⟩,Z1198,Z1832,Z2695⟩,⟨⟨(R u70 Z679 70),Z3864,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1392,(R u71 Z2004 71),Z2815⟩,⟨⟨Z886,Z4065,Z886,Z886⟩,Z1514,(R Z2302 u61 61),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3445,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u6 Z1071 6),Z4148,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1673 65),(R Z2618 u59 59)⟩,⟨⟨Z556,Z3668,Z556,Z556⟩,Z1237,Z1883,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u71 Z723 71),Z4016,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1416,(R u57 Z2076 57),Z2840⟩,⟨⟨(R Z919 u3 3),Z4081,(R Z919 u3 3),(R Z919 u3 3)⟩,Z1534,Z2348,(R u128 (R u123 Z3242 123) 128)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3517,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1113 7),Z4164,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1733,Z2655⟩,⟨⟨Z610,Z3778,Z610,Z610⟩,Z1322,(R u6 Z1924 6),Z2770⟩,⟨⟨(R u1 Z795 1),Z4032,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1456,(R (R Z2168 u105 105) u122 122),Z2892⟩,⟨⟨Z951,Z4097,Z951,Z951⟩,Z1562,Z2396,(R u128 Z3305 128)⟩⟩,⟨⟨⟨Z457,Z3570,Z457,Z457⟩,(R u71 Z1153 71),Z1775,Z2678⟩,⟨⟨(R u6 Z642 6),Z3826,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1376,(R u7 Z1967 7),Z2793⟩,⟨⟨Z854,Z4049,Z854,Z854⟩,Z1491,(R u44 Z2226 44),(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨Z992,Z4114,Z992,Z992⟩,Z1582,(R u57 Z2490 57),Z3328⟩⟩⟩,⟨⟨⟨⟨Z161,Z3388,Z161,Z161⟩,⟨Z1043,Z4134,Z1043,Z1043⟩,(R u128 Z1626 128),Z2586⟩,⟨⟨Z507,Z3619,Z507,Z507⟩,Z1207,Z1841,Z2700⟩,⟨⟨(R u7 Z694 7),Z3874,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1400,Z2023,Z2820⟩,⟨⟨(R Z895 u66 66),(R (R Z4069 u48 48) u112 112),(R Z895 u66 66),(R Z895 u66 66)⟩,Z1519,Z2317,(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3477,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1077 6),Z4152,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1701,(R u123 Z2629 123)⟩,⟨⟨Z574,Z3703,Z574,Z574⟩,Z1274,Z1890,Z2753⟩,⟨⟨(R u71 Z730 71),Z4020,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1421,Z2086,Z2845⟩,⟨⟨Z928,Z4085,Z928,Z928⟩,Z1543,Z2362,(R u128 Z3246 128)⟩⟩,⟨⟨⟨Z421,Z3524,Z421,Z421⟩,(R u7 Z1122 7),(R Z1743 u66 66),Z2659⟩,⟨⟨Z618,Z3786,Z618,Z618⟩,(R Z1346 u59 59),(R u70 Z1940 70),Z2780⟩,⟨⟨(R u1 Z804 1),Z4036,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R Z1476 u89 89) u125 125),(R u44 Z2175 44),(R u128 Z2900 128)⟩,⟨⟨Z962,Z4101,Z962,Z962⟩,Z1566,(R Z2404 u48 48),(R u128 (R Z3313 u112 112) 128)⟩⟩,⟨⟨⟨Z466,Z3577,Z466,Z466⟩,Z1163,Z1783,Z2683⟩,⟨⟨(R u6 Z650 6),Z3830,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1380,(R u7 Z1976 7),Z2800⟩,⟨⟨Z863,Z4053,Z863,Z863⟩,Z1496,(R u44 Z2233 44),(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨Z999,Z4118,Z999,Z999⟩,Z1586,(R u57 Z2499 57),Z3339⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3413,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R Z1053 u69 69),(R (R Z4140 u48 48) u112 112),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1634,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R Z521 u67 67),Z3639,(R Z521 u67 67),(R Z521 u67 67)⟩,(R u57 Z1220 57),(R Z1849 u108 108),(R Z2721 u61 61)⟩,⟨⟨(R u7 Z701 7),Z3879,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1406,Z2049,Z2829⟩,⟨⟨Z900,Z4073,Z900,Z900⟩,Z1525,(R Z2326 u125 125),Z3211⟩⟩,⟨⟨⟨Z368,Z3495,Z368,Z368⟩,⟨(R u70 Z1093 70),Z4156,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1720,Z2647⟩,⟨⟨(R Z578 u108 108),Z3742,(R Z578 u108 108),(R Z578 u108 108)⟩,(R Z1294 u58 58),(R Z1901 u69 69),Z2759⟩,⟨⟨(R (R Z761 u8 8) u48 48),(R (R Z4024 u48 48) u112 112),(R (R Z761 u8 8) u48 48),(R (R Z761 u8 8) u48 48)⟩,Z1428,(R u44 Z2128 44),Z2854⟩,⟨⟨Z935,Z4089,Z935,Z935⟩,Z1547,Z2374,(R u128 Z3291 128)⟩⟩,⟨⟨⟨Z437,Z3548,Z437,Z437⟩,(R u7 Z1129 7),Z1749,Z2664⟩,⟨⟨(R Z627 u69 69),Z3803,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u123 Z1355 123),(R u70 Z1947 70),Z2784⟩,⟨⟨(R u65 Z821 65),Z4041,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R Z1480 u89 89) u125 125),Z2185,Z2908⟩,⟨⟨Z976,Z4106,Z976,Z976⟩,Z1571,Z2422,Z3317⟩⟩,⟨⟨⟨Z474,Z3593,Z474,Z474⟩,(R Z1186 u8 8),(R Z1797 u67 67),Z2687⟩,⟨⟨(R u70 Z664 70),Z3839,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1384,(R u71 Z1991 71),Z2805⟩,⟨⟨Z872,Z4057,Z872,Z872⟩,Z1502,Z2276,Z3052⟩,⟨⟨Z1003,Z4122,Z1003,Z1003⟩,(R Z1609 u64 64),Z2511,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3376,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1027 u5 5),Z4127,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1616,(R Z2563 u58 58)⟩,⟨⟨Z493,Z3606,Z493,Z493⟩,Z1193,(R u44 Z1804 44),Z2692⟩,⟨⟨(R u70 Z674 70),Z3860,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1389,(R u71 Z2000 71),Z2812⟩,⟨⟨Z880,Z4062,Z880,Z880⟩,Z1511,(R Z2297 u61 61),(R u128 Z3096 128)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3427,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1065 6),(R (R Z4145 u48 48) u112 112),(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u1 Z1653 1),Z2610⟩,⟨⟨(R u44 Z543 44),Z3651,(R u44 Z543 44),(R u44 Z543 44)⟩,(R u57 Z1231 57),(R Z1875 u5 5),Z2736⟩,⟨⟨(R u71 Z717 71),Z3884,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1413,(R u57 Z2070 57),Z2837⟩,⟨⟨Z911,Z4078,Z911,Z911⟩,Z1531,Z2337,(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3509,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1102 70),Z4161,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1727,Z2652⟩,⟨⟨(R Z602 u5 5),Z3771,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1319 u89 89) u122 122),(R u6 Z1918 6),Z2765⟩,⟨⟨(R (R Z790 u72 72) u112 112),Z4029,(R (R Z790 u72 72) u112 112),(R (R Z790 u72 72) u112 112)⟩,(R Z1451 u61 61),(R (R Z2165 u105 105) u108 108),(R Z2884 u64 64)⟩,⟨⟨(R Z948 u67 67),(R (R Z4094 u48 48) u112 112),(R Z948 u67 67),(R Z948 u67 67)⟩,Z1555,(R Z2381 u112 112),(R u128 Z3299 128)⟩⟩,⟨⟨⟨Z451,Z3564,Z451,Z451⟩,(R u71 Z1148 71),(R Z1768 u3 3),Z2675⟩,⟨⟨(R u6 Z635 6),Z3817,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u123 Z1367 123),Z1958,Z2790⟩,⟨⟨Z846,Z4046,Z846,Z846⟩,Z1487,(R u123 Z2215 123),(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨Z984,Z4111,Z984,Z984⟩,Z1578,(R Z2431 u112 112),Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3384,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1037,Z4131,Z1037,Z1037⟩,Z1621,Z2579⟩,⟨⟨Z503,Z3614,Z503,Z503⟩,Z1200,Z1835,Z2697⟩,⟨⟨Z682,Z3866,Z682,Z682⟩,Z1393,Z2005,Z2817⟩,⟨⟨Z889,Z4066,Z889,Z889⟩,Z1516,Z2304,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3446,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1073 6),Z4149,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1679 65),(R Z2619 u59 59)⟩,⟨⟨Z558,Z3670,Z558,Z558⟩,Z1269,Z1884,(R Z2750 u125 125)⟩,⟨⟨(R u71 Z726 71),Z4017,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1417,(R u57 Z2080 57),Z2841⟩,⟨⟨(R Z921 u3 3),(R (R Z4082 u48 48) u112 112),(R Z921 u3 3),(R Z921 u3 3)⟩,Z1535,(R Z2351 u48 48),(R u128 (R u123 Z3243 123) 128)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3519,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1116 7),Z4165,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1736,Z2656⟩,⟨⟨Z612,Z3780,Z612,Z612⟩,Z1327,(R u6 Z1925 6),Z2771⟩,⟨⟨(R u1 Z798 1),Z4033,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1457,(R (R Z2169 u108 108) u122 122),(R u128 Z2893 128)⟩,⟨⟨Z952,Z4098,Z952,Z952⟩,Z1563,Z2398,(R u128 Z3308 128)⟩⟩,⟨⟨⟨Z459,Z3572,Z459,Z459⟩,(R u71 Z1155 71),Z1777,Z2679⟩,⟨⟨(R u6 Z644 6),Z3827,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1377,(R u7 Z1968 7),Z2794⟩,⟨⟨Z856,Z4050,Z856,Z856⟩,Z1492,(R u44 Z2227 44),(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨Z993,(R (R Z4115 u48 48) u112 112),Z993,Z993⟩,Z1583,(R u57 Z2493 57),Z3331⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3390,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z1045,Z4137,Z1045,Z1045⟩,(R u128 Z1628 128),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z510,Z3620,Z510,Z510⟩,(R Z1212 u72 72),(R Z1846 u108 108),Z2704⟩,⟨⟨(R u7 Z695 7),Z3875,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1402,(R (R Z2033 u8 8) u48 48),Z2821⟩,⟨⟨(R Z896 u66 66),Z4070,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1520,(R (R Z2323 u105 105) u125 125),(R u128 Z3199 128)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3488,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1086 70),Z4153,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1705,Z2630⟩,⟨⟨(R Z575 u108 108),Z3716,(R Z575 u108 108),(R Z575 u108 108)⟩,(R Z1291 u58 58),Z1892,Z2754⟩,⟨⟨(R u71 Z732 71),Z4021,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1423,Z2117,Z2846⟩,⟨⟨Z929,Z4086,Z929,Z929⟩,Z1544,Z2363,(R u128 Z3247 128)⟩⟩,⟨⟨⟨Z424,Z3525,Z424,Z424⟩,(R u7 Z1124 7),(R Z1744 u66 66),Z2660⟩,⟨⟨Z619,Z3787,Z619,Z619⟩,(R Z1347 u59 59),(R u70 Z1941 70),Z2781⟩,⟨⟨(R u1 Z806 1),Z4037,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R Z1477 u89 89) u125 125),(R u44 Z2177 44),(R u128 Z2902 128)⟩,⟨⟨Z964,Z4103,Z964,Z964⟩,Z1567,Z2419,(R u128 (R Z3314 u112 112) 128)⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3582,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1176,(R Z1794 u67 67),Z2684⟩,⟨⟨(R u6 Z651 6),Z3833,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1381,(R u7 Z1977 7),Z2801⟩,⟨⟨(R Z866 u2 2),Z4054,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1497,(R u44 Z2237 44),(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨Z1000,Z4119,Z1000,Z1000⟩,Z1587,(R u57 Z2502 57),Z3341⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3415,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R Z1054 u69 69),(R (R Z4141 u48 48) u112 112),(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1640,(R Z2593 u122 122)⟩,⟨⟨(R Z522 u67 67),Z3641,(R Z522 u67 67),(R Z522 u67 67)⟩,(R u57 Z1223 57),(R Z1850 u108 108),(R Z2722 u61 61)⟩,⟨⟨(R u7 Z703 7),Z3880,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1407,(R (R Z2059 u72 72) u112 112),Z2833⟩,⟨⟨Z902,Z4074,Z902,Z902⟩,Z1526,(R (R Z2327 u105 105) u125 125),Z3231⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3498,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1095 70),Z4157,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1721,Z2648⟩,⟨⟨(R Z579 u108 108),Z3746,(R Z579 u108 108),(R Z579 u108 108)⟩,(R Z1295 u58 58),(R Z1902 u69 69),Z2760⟩,⟨⟨Z771,Z4025,Z771,Z771⟩,Z1430,(R u44 Z2130 44),Z2857⟩,⟨⟨Z937,Z4090,Z937,Z937⟩,Z1549,(R Z2376 u112 112),(R u128 Z3292 128)⟩⟩,⟨⟨⟨Z440,Z3550,Z440,Z440⟩,(R u7 Z1130 7),Z1752,Z2665⟩,⟨⟨(R Z628 u69 69),Z3805,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u123 Z1357 123),(R u70 Z1949 70),Z2785⟩,⟨⟨(R u65 Z824 65),Z4042,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1481,Z2188,(R u57 Z2926 57)⟩,⟨⟨Z977,Z4107,Z977,Z977⟩,Z1572,Z2424,Z3318⟩⟩,⟨⟨⟨Z477,Z3596,Z477,Z477⟩,(R Z1187 u8 8),(R Z1798 u67 67),Z2688⟩,⟨⟨(R u70 Z667 70),Z3841,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1385,(R u71 Z1993 71),Z2806⟩,⟨⟨Z873,Z4058,Z873,Z873⟩,Z1505,Z2278,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z1004,Z4123,Z1004,Z1004⟩,(R Z1610 u64 64),Z2541,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3378,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1032,Z4128,Z1032,Z1032⟩,(R u128 Z1617 128),(R Z2565 u58 58)⟩,⟨⟨(R Z496 u3 3),Z3610,(R Z496 u3 3),(R Z496 u3 3)⟩,Z1194,Z1828,Z2693⟩,⟨⟨(R u70 Z676 70),Z3861,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1390,(R u71 Z2002 71),Z2813⟩,⟨⟨Z882,Z4063,Z882,Z882⟩,Z1512,(R Z2299 u61 61),Z3158⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3441,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1067 6),(R (R Z4146 u48 48) u112 112),(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1655 1),(R Z2615 u59 59)⟩,⟨⟨Z554,Z3661,Z554,Z554⟩,(R u57 Z1232 57),Z1879,Z2742⟩,⟨⟨(R u71 Z720 71),Z3886,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1414,(R u57 Z2072 57),Z2838⟩,⟨⟨Z913,Z4079,Z913,Z913⟩,Z1532,Z2339,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3512,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1103 70),Z4162,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1730,Z2653⟩,⟨⟨Z607,Z3775,Z607,Z607⟩,(R (R Z1320 u89 89) u122 122),(R u6 Z1920 6),Z2767⟩,⟨⟨(R (R Z791 u72 72) u112 112),Z4030,(R (R Z791 u72 72) u112 112),(R (R Z791 u72 72) u112 112)⟩,(R Z1453 u61 61),(R (R (R Z2166 u105 105) u108 108) u122 122),(R u128 Z2887 128)⟩,⟨⟨(R Z949 u67 67),Z4095,(R Z949 u67 67),(R Z949 u67 67)⟩,Z1558,Z2382,(R u128 Z3301 128)⟩⟩,⟨⟨⟨Z453,Z3566,Z453,Z453⟩,(R u71 Z1150 71),Z1773,Z2676⟩,⟨⟨(R u6 Z638 6),Z3823,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1369 u89 89),(R u7 Z1962 7),Z2791⟩,⟨⟨Z847,Z4047,Z847,Z847⟩,Z1488,(R (R Z2218 u105 105) u108 108),(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨Z986,Z4112,Z986,Z986⟩,Z1579,(R Z2432 u112 112),Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3385,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1039,(R (R Z4132 u48 48) u112 112),Z1039,Z1039⟩,(R u128 Z1622 128),Z2580⟩,⟨⟨Z504,Z3615,Z504,Z504⟩,Z1202,Z1837,Z2698⟩,⟨⟨Z686,Z3868,Z686,Z686⟩,Z1394,Z2011,Z2818⟩,⟨⟨(R Z892 u66 66),Z4067,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1517,Z2306,(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3469,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1074 6),Z4150,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R (R Z1687 u105 105) u113 113),(R Z2620 u59 59)⟩,⟨⟨Z564,Z3689,Z564,Z564⟩,Z1270,Z1886,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u71 Z727 71),Z4018,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1418,(R u57 Z2081 57),Z2843⟩,⟨⟨Z925,Z4083,Z925,Z925⟩,Z1538,Z2360,(R u128 (R u123 Z3244 123) 128)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3521,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1118 7),Z4166,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1741 u66 66),Z2657⟩,⟨⟨Z613,Z3783,Z613,Z613⟩,(R Z1344 u59 59),(R u70 Z1935 70),Z2776⟩,⟨⟨(R u1 Z800 1),Z4034,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1462,Z2170,(R u128 Z2896 128)⟩,⟨⟨Z953,Z4099,Z953,Z953⟩,Z1564,Z2399,(R u128 (R Z3311 u112 112) 128)⟩⟩,⟨⟨⟨Z460,Z3574,Z460,Z460⟩,(R u71 Z1156 71),Z1778,Z2680⟩,⟨⟨(R u6 Z647 6),Z3828,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1378,(R u7 Z1971 7),Z2796⟩,⟨⟨Z858,Z4051,Z858,Z858⟩,Z1493,(R u44 Z2231 44),(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨Z995,Z4116,Z995,Z995⟩,Z1584,(R u57 Z2496 57),Z3333⟩⟩⟩,⟨⟨⟨⟨Z187,Z3410,Z187,Z187⟩,⟨Z1048,Z4138,Z1048,Z1048⟩,(R u128 Z1629 128),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z512,Z3632,Z512,Z512⟩,(R Z1213 u72 72),(R Z1847 u108 108),Z2707⟩,⟨⟨(R u7 Z697 7),Z3876,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1404,Z2038,Z2823⟩,⟨⟨(R Z897 u66 66),Z4071,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1522,(R Z2324 u105 105),(R u128 Z3200 128)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3489,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1089 70),Z4154,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1710,Z2639⟩,⟨⟨(R Z576 u108 108),Z3719,(R Z576 u108 108),(R Z576 u108 108)⟩,(R Z1292 u58 58),Z1895,Z2755⟩,⟨⟨Z735,Z4022,Z735,Z735⟩,Z1424,(R u44 Z2118 44),Z2847⟩,⟨⟨Z931,Z4087,Z931,Z931⟩,Z1545,Z2365,(R u123 Z3254 123)⟩⟩,⟨⟨⟨Z431,Z3545,Z431,Z431⟩,(R u7 Z1126 7),(R Z1745 u66 66),Z2661⟩,⟨⟨Z622,Z3789,Z622,Z622⟩,(R Z1348 u59 59),(R u70 Z1944 70),Z2782⟩,⟨⟨(R u1 Z811 1),Z4038,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1478 u125 125),(R u44 Z2179 44),(R u128 Z2903 128)⟩,⟨⟨Z973,Z4104,Z973,Z973⟩,Z1569,Z2420,(R u128 (R Z3315 u112 112) 128)⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3589,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1181,(R Z1795 u67 67),Z2685⟩,⟨⟨(R u6 Z653 6),Z3835,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1382,(R u7 Z1978 7),Z2802⟩,⟨⟨(R Z868 u2 2),(R (R Z4055 u48 48) u112 112),(R Z868 u2 2),(R Z868 u2 2)⟩,Z1499,(R u44 Z2239 44),(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨Z1001,Z4120,Z1001,Z1001⟩,Z1589,(R u57 Z2503 57),Z3351⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3417,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z1055 u69 69),(R (R Z4142 u48 48) u112 112),(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u1 Z1644 1),Z2594⟩,⟨⟨(R Z524 u67 67),Z3642,(R Z524 u67 67),(R Z524 u67 67)⟩,(R u57 Z1225 57),(R Z1851 u108 108),(R Z2725 u61 61)⟩,⟨⟨(R u7 Z704 7),Z3881,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1408,(R (R Z2061 u72 72) u112 112),Z2834⟩,⟨⟨Z903,Z4075,Z903,Z903⟩,Z1528,(R (R Z2328 u105 105) u125 125),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3501,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1097 70),Z4158,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1722,Z2649⟩,⟨⟨Z580,Z3749,Z580,Z580⟩,Z1312,(R u6 Z1912 6),Z2761⟩,⟨⟨Z777,Z4026,Z777,Z777⟩,Z1433,Z2135,Z2859⟩,⟨⟨Z939,Z4091,Z939,Z939⟩,Z1550,(R Z2377 u112 112),(R u128 Z3294 128)⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3551,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u71 Z1139 71),Z1754,Z2666⟩,⟨⟨(R Z630 u69 69),Z3806,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u123 Z1358 123),(R u70 Z1950 70),Z2786⟩,⟨⟨(R u65 Z830 65),Z4043,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1482,(R Z2196 u59 59),(R u57 Z2927 57)⟩,⟨⟨Z979,Z4108,Z979,Z979⟩,Z1573,Z2425,Z3319⟩⟩,⟨⟨⟨Z480,Z3598,Z480,Z480⟩,(R Z1189 u8 8),Z1799,Z2689⟩,⟨⟨(R u70 Z668 70),Z3854,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1386,(R u71 Z1994 71),Z2807⟩,⟨⟨Z875,Z4059,Z875,Z875⟩,Z1508,Z2280,(R u128 (R u123 Z3083 123) 128)⟩,⟨⟨Z1019,(R (R Z4124 u48 48) u112 112),Z1019,Z1019⟩,(R Z1612 u64 64),Z2545,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3380,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z1034,Z4129,Z1034,Z1034⟩,Z1618,(R Z2566 u58 58)⟩,⟨⟨(R Z499 u3 3),Z3611,(R Z499 u3 3),(R Z499 u3 3)⟩,Z1196,Z1829,Z2694⟩,⟨⟨(R u70 Z677 70),Z3862,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1391,(R u71 Z2003 71),Z2814⟩,⟨⟨Z884,Z4064,Z884,Z884⟩,Z1513,(R Z2301 u61 61),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3443,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1069 6),Z4147,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1670 65),(R Z2616 u59 59)⟩,⟨⟨Z555,Z3663,Z555,Z555⟩,(R u57 Z1235 57),Z1880,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u71 Z721 71),Z4015,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1415,(R u57 Z2074 57),Z2839⟩,⟨⟨Z916,Z4080,Z916,Z916⟩,Z1533,Z2346,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨Z391,Z3515,Z391,Z391⟩,⟨Z1105,Z4163,Z1105,Z1105⟩,Z1731,Z2654⟩,⟨⟨Z609,Z3776,Z609,Z609⟩,(R Z1321 u122 122),(R u6 Z1923 6),Z2768⟩,⟨⟨Z792,Z4031,Z792,Z792⟩,(R Z1454 u61 61),(R (R (R Z2167 u105 105) u108 108) u122 122),(R u128 Z2890 128)⟩,⟨⟨(R Z950 u67 67),Z4096,(R Z950 u67 67),(R Z950 u67 67)⟩,Z1561,Z2394,(R u128 Z3303 128)⟩⟩,⟨⟨⟨Z454,Z3568,Z454,Z454⟩,(R u71 Z1152 71),Z1774,Z2677⟩,⟨⟨(R u6 Z641 6),Z3824,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1375,(R u7 Z1965 7),Z2792⟩,⟨⟨Z849,Z4048,Z849,Z849⟩,Z1490,(R u44 Z2225 44),(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨Z990,Z4113,Z990,Z990⟩,Z1581,(R Z2433 u112 112),Z3327⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3386,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z1041,Z4133,Z1041,Z1041⟩,(R u128 Z1623 128),Z2583⟩,⟨⟨Z506,Z3616,Z506,Z506⟩,Z1204,Z1838,Z2699⟩,⟨⟨(R u7 Z688 7),Z3873,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1395,Z2017,Z2819⟩,⟨⟨(R Z894 u66 66),Z4068,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1518,Z2311,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3472,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u6 Z1076 6),Z4151,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1693,(R u123 Z2625 123)⟩,⟨⟨Z567,Z3696,Z567,Z567⟩,Z1271,Z1889,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u71 Z729 71),Z4019,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1419,(R u57 Z2083 57),Z2844⟩,⟨⟨Z926,Z4084,Z926,Z926⟩,Z1541,Z2361,(R u128 Z3245 128)⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3522,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z1120 7),Z4167,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1742 u66 66),Z2658⟩,⟨⟨Z616,Z3784,Z616,Z616⟩,(R Z1345 u59 59),(R u70 Z1938 70),Z2777⟩,⟨⟨(R u1 Z802 1),Z4035,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1468,(R u44 Z2174 44),(R u128 Z2899 128)⟩,⟨⟨Z956,Z4100,Z956,Z956⟩,Z1565,Z2401,(R u128 Z3312 128)⟩⟩,⟨⟨⟨Z463,Z3575,Z463,Z463⟩,Z1158,Z1780,Z2681⟩,⟨⟨(R u6 Z648 6),Z3829,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1379,(R u7 Z1974 7),Z2797⟩,⟨⟨Z860,Z4052,Z860,Z860⟩,Z1494,(R u44 Z2232 44),(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨Z998,Z4117,Z998,Z998⟩,Z1585,(R u57 Z2497 57),Z3335⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3412,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R Z1051 u69 69),Z4139,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u128 Z1633 128),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z513,Z3633,Z513,Z513⟩,(R Z1214 u72 72),Z1848,Z2713⟩,⟨⟨(R u7 Z700 7),Z3877,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1405,Z2043,Z2824⟩,⟨⟨Z898,Z4072,Z898,Z898⟩,Z1523,(R (R Z2325 u105 105) u125 125),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3491,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u70 Z1091 70),Z4155,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1715 u2 2),(R Z2643 u113 113)⟩,⟨⟨(R Z577 u108 108),Z3735,(R Z577 u108 108),(R Z577 u108 108)⟩,(R Z1293 u58 58),(R Z1900 u69 69),Z2758⟩,⟨⟨Z739,Z4023,Z739,Z739⟩,Z1426,Z2124,Z2853⟩,⟨⟨Z933,Z4088,Z933,Z933⟩,Z1546,Z2372,Z3257⟩⟩,⟨⟨⟨Z433,Z3546,Z433,Z433⟩,(R u7 Z1127 7),Z1746,Z2662⟩,⟨⟨Z625,Z3801,Z625,Z625⟩,Z1354,(R u70 Z1946 70),Z2783⟩,⟨⟨Z814,(R (R Z4040 u48 48) u112 112),Z814,Z814⟩,(R (R Z1479 u89 89) u125 125),Z2181,(R u128 Z2905 128)⟩,⟨⟨Z975,(R (R Z4105 u48 48) u112 112),Z975,Z975⟩,Z1570,Z2421,(R u128 (R Z3316 u112 112) 128)⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3591,(R Z472 u66 66),(R Z472 u66 66)⟩,(R Z1184 u8 8),(R Z1796 u67 67),Z2686⟩,⟨⟨(R u70 Z661 70),Z3837,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1383,(R u71 Z1988 71),Z2804⟩,⟨⟨(R Z870 u2 2),Z4056,(R Z870 u2 2),(R Z870 u2 2)⟩,Z1500,(R u44 Z2243 44),(R u123 Z3050 123)⟩,⟨⟨Z1002,Z4121,Z1002,Z1002⟩,Z1598,(R u57 Z2505 57),Z3352⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3424,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1057,(R (R Z4143 u48 48) u112 112),Z1057,Z1057⟩,(R u1 Z1647 1),Z2601⟩,⟨⟨(R Z526 u67 67),Z3644,(R Z526 u67 67),(R Z526 u67 67)⟩,(R u57 Z1226 57),Z1852,(R Z2726 u61 61)⟩,⟨⟨(R u7 Z706 7),Z3882,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1409,(R (R Z2063 u72 72) u112 112),Z2835⟩,⟨⟨Z905,Z4076,Z905,Z905⟩,Z1529,Z2329,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3505,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1099 70),Z4159,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1724,Z2650⟩,⟨⟨Z590,Z3756,Z590,Z590⟩,(R (R Z1317 u89 89) u122 122),(R u6 Z1914 6),Z2762⟩,⟨⟨(R (R Z787 u72 72) u112 112),Z4027,(R (R Z787 u72 72) u112 112),(R (R Z787 u72 72) u112 112)⟩,Z1439,Z2161,(R Z2880 u64 64)⟩,⟨⟨(R Z945 u67 67),Z4092,(R Z945 u67 67),(R Z945 u67 67)⟩,Z1552,(R Z2378 u112 112),(R u128 Z3295 128)⟩⟩,⟨⟨⟨Z448,Z3555,Z448,Z448⟩,(R u71 Z1142 71),Z1760,Z2667⟩,⟨⟨(R Z631 u69 69),Z3810,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1365,(R u70 Z1951 70),Z2787⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4044,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1485,(R u123 Z2213 123),(R u57 Z2928 57)⟩,⟨⟨Z981,Z4109,Z981,Z981⟩,Z1575,(R Z2429 u112 112),Z3320⟩⟩,⟨⟨⟨Z484,Z3602,Z484,Z484⟩,Z1190,Z1800,Z2690⟩,⟨⟨(R u70 Z670 70),Z3858,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1387,(R u71 Z1997 71),Z2808⟩,⟨⟨Z876,Z4060,Z876,Z876⟩,Z1509,Z2283,(R u128 (R u123 Z3085 123) 128)⟩,⟨⟨Z1022,Z4125,Z1022,Z1022⟩,(R Z1613 u64 64),Z2548,Z3373⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2448729 ok2448729)
