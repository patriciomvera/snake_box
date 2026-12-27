import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2438425 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 8523849851) (lf 286739) (lf 286739)) (node (lf 128104984289445) (lf 123156577386536) (lf 128104984289445) (lf 128104984289445)) (lf 106115691421873) (lf 53332690001999)) (node (node (lf 118207768879251) (lf 3326211) (lf 118207768879251) (lf 118207768879251)) (node (lf 62126769446959) (lf 138551887888456) (lf 62126769446959) (lf 62126769446959)) (lf 57730333745161) (lf 6913024067)) (node (node (lf 10537361557) (lf 3473717) (lf 10537361557) (lf 10537361557)) (lf 31339638497305) (lf 14027448523) (lf 136905372803301)) (node (node (lf 29139809902627) (lf 3391845) (lf 29139809902627) (lf 29139809902627)) (lf 106115557187757) (lf 66526963769417) (lf 16040911055))) (node (node (node (lf 13423149193) (lf 16980484317) (lf 13423149193) (lf 13423149193)) (node (lf 11611234467) (lf 126455917625396) (lf 11611234467) (lf 11611234467)) (lf 9445602264933327044768) (lf 123710025162959)) (node (node (lf 31338296188951) (lf 3162383) (lf 31338296188951) (lf 31338296188951)) (node (lf 864788446912544936) (lf 136353804124246) (lf 864788446912544936) (lf 864788446912544936)) (lf 8560262142083443769540) (lf 1892455)) (node (node (lf 4228112411) (lf 3277117) (lf 4228112411) (lf 4228112411)) (lf 101717107875993) (lf 62127843418185) (lf 15906463915)) (node (node (lf 810742502202319010) (lf 3457393) (lf 810742502202319010) (lf 810742502202319010)) (lf 9298023808193998979228) (lf 1117015867454570696) (lf 13577312605488510795824))) (node (node (node (lf 1812111379) (lf 140754602934462) (lf 1812111379) (lf 1812111379)) (node (lf 7315365933) (lf 138550679928886) (lf 7315365933) (lf 7315365933)) (lf 125907571876035) (lf 1843297)) (node (node (lf 7969822190145161560200) (lf 3162395) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11363464596172608667668) (lf 131956697071716) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 13893198019) (lf 127558852591782)) (node (node (lf 1318945) (lf 3424585) (lf 1318945) (lf 1318945)) (lf 33539064487963) (lf 1080987069898670284) (lf 16980517101)) (node (node (lf 100617059377319) (lf 3506557) (lf 100617059377319) (lf 100617059377319)) (lf 96114251527134608856825886) (lf 122610379350171) (lf 8892402629997261095088))) (node (node (node (lf 99516339626131) (lf 141304224686273) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228243499) (lf 117660629778496) (lf 4228243499) (lf 4228243499)) (lf 118211393167559) (lf 141302345474265)) (node (node (lf 120409073868947) (lf 3375401) (lf 120409073868947) (lf 120409073868947)) (lf 855785096552431766) (lf 14027432133) (lf 66527500738601)) (node (node (lf 864779649745649816) (lf 3359067) (lf 864779649745649816) (lf 864779649745649816)) (lf 35738222026805) (lf 12617996332616565440534) (lf 62129856897071)) (node (node (lf 89462576903014139050622984) (lf 117657945423896) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 140200551833759) (lf 123709890977997) (lf 138555109966004)))) (node (node (node (node (lf 1335443) (lf 8523833403) (lf 1335443) (lf 1335443)) (node (lf 6789194545579406164104) (lf 136350717116456) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197744817) (lf 52232909938767)) (node (node (lf 100615985488019) (lf 3482023) (lf 100615985488019) (lf 100615985488019)) (node (lf 11215908654132681343016) (lf 1835104) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 119311039013063) (lf 59930430972003)) (node (node (lf 12684894365) (lf 3408183) (lf 12684894365) (lf 12684894365)) (lf 66524816023593) (lf 13893198023) (lf 128108474212521)) (node (node (lf 55528357437477) (lf 3359079) (lf 55528357437477) (lf 55528357437477)) (lf 103916399665309) (lf 12691792317210438467608) (lf 140203773452495))) (node (node (node (lf 147339658756124) (lf 1720444884832075870) (lf 147339658756124) (lf 147339658756124)) (node (lf 12550791339) (lf 139650057355316) (lf 12550791339) (lf 12550791339)) (lf 5570601027) (lf 140202833862815)) (node (node (lf 88520954929301) (lf 3293455) (lf 88520954929301) (lf 88520954929301)) (node (lf 3959857203) (lf 125358956118106) (lf 3959857203) (lf 3959857203)) (lf 8560262142083443769480) (lf 61029808365639)) (node (node (lf 6375858207) (lf 3408193) (lf 6375858207) (lf 6375858207)) (lf 106115288703129) (lf 12396716465226540220488) (lf 130857723052202)) (node (node (lf 1368103) (lf 3424627) (lf 1368103) (lf 1368103)) (lf 69823350956091) (lf 1117015867454455960) (lf 141303419363561))) (node (node (node (lf 5570256915) (lf 141304359002361) (lf 5570256915) (lf 5570256915)) (node (lf 15906218155) (lf 1523770) (lf 15906218155) (lf 15906218155)) (lf 125358017388738) (lf 53332690018385)) (node (node (lf 50031738707987) (lf 3178785) (lf 50031738707987) (lf 50031738707987)) (node (lf 1499191) (lf 131956831289446) (lf 1499191) (lf 1499191)) (lf 5436448843) (lf 66527500755045)) (node (node (lf 53330676293661) (lf 3244369) (lf 53330676293661) (lf 53330676293661)) (lf 94905178124558541550600218) (lf 5839151123) (lf 15906676941)) (node (node (lf 127005338427555) (lf 3408255) (lf 127005338427555) (lf 127005338427555)) (lf 140200686117051) (lf 122060556427418) (lf 1007699))) (node (node (node (lf 98966516727957) (lf 141303956119745) (lf 98966516727957) (lf 98966516727957)) (node (lf 7449600047) (lf 126456722931776) (lf 7449600047) (lf 7449600047)) (lf 127007486173379) (lf 123709622460577)) (node (node (lf 981886983952621714) (lf 3522857) (lf 981886983952621714) (lf 981886983952621714)) (lf 31339772813353) (lf 15906480325) (lf 66527500509225)) (node (node (lf 2617548835) (lf 3318163) (lf 2617548835) (lf 2617548835)) (lf 68723570860085) (lf 122060287959238) (lf 69826438291503)) (node (node (lf 89464347826477860678565896) (lf 126454038577176) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 9371810785588751483038) (lf 139103053766813) (lf 8120893496)))) (node (node (node (node (lf 1122313) (lf 1711436586065690684) (lf 1122313) (lf 1122313)) (node (lf 8560118009301034123400) (lf 102266661453876) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197728433) (lf 69825364451359)) (node (node (lf 819742003801809042) (lf 3227913) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 132503030849709) (lf 2031736) (lf 132503030849709) (lf 132503030849709)) (lf 119310502125705) (lf 13134550210374361710628)) (node (node (lf 14832607389) (lf 3522871) (lf 14832607389) (lf 14832607389)) (lf 94300641436780481776779288) (lf 16040714439) (lf 136904835670185)) (node (node (lf 10773348923201055662114) (lf 3178857) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 106115557138605) (lf 123709622509721) (lf 62129856946281))) (node (node (node (lf 13691617436) (lf 1720444884026638398) (lf 13691617436) (lf 13691617436)) (node (lf 3288703019) (lf 1490998) (lf 3288703019) (lf 3288703019)) (lf 13624713411) (lf 140202699612367)) (node (node (lf 88520954912905) (lf 3227925) (lf 88520954912905) (lf 88520954912905)) (node (lf 3959840787) (lf 139652607492186) (lf 3959840787) (lf 3959840787)) (lf 1486230763086635074) (lf 13208337187768711561254)) (node (node (lf 14966595743) (lf 3178821) (lf 14966595743) (lf 14966595743)) (lf 106115288604825) (lf 132505178595529) (lf 1941613)) (node (node (lf 56628540137507) (lf 3449251) (lf 56628540137507) (lf 56628540137507)) (lf 69823350956079) (lf 51133398278171) (lf 141303419347177))) (node (node (node (lf 84672462880915) (lf 141304358969585) (lf 84672462880915) (lf 84672462880915)) (node (lf 12684992677) (lf 125356808634426) (lf 12684992677) (lf 12684992677)) (lf 56630687899719) (lf 12986944728738600517664)) (node (node (lf 102815008792731) (lf 3178789) (lf 102815008792731) (lf 102815008792731)) (node (lf 11437260579666835947558) (lf 136355548954736) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 7315529805) (lf 62129454243913)) (node (node (lf 106113677910173) (lf 3359063) (lf 106113677910173) (lf 106113677910173)) (lf 103916399583387) (lf 1761367) (lf 132507057823949)) (node (node (lf 1035923583082487970) (lf 3539327) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 140200686117039) (lf 1810525) (lf 679987))) (node (node (node (lf 47832447000599) (lf 9482770506746634698944) (lf 47832447000599) (lf 47832447000599)) (node (lf 16040468655) (lf 139650862661696) (lf 16040468655) (lf 16040468655)) (lf 1035941177416278210) (lf 8302034753247350751392)) (node (node (lf 6241361947) (lf 3309867) (lf 6241361947) (lf 6241361947)) (lf 35737953558553) (lf 5436465227) (lf 128108608659657)) (node (node (lf 6644097059) (lf 3440993) (lf 6644097059) (lf 6644097059)) (lf 35738221977629) (lf 122060220711062) (lf 16175194319)) (node (node (lf 128104447402149) (lf 139648178307096) (lf 128104447402149) (lf 128104447402149)) (lf 35738356228129) (lf 1135030266232520860) (lf 17249018073)))) (node (node (node (node (lf 145140367032329) (lf 1711436585126035516) (lf 145140367032329) (lf 145140367032329)) (node (lf 1342104577880981547) (lf 117659824472116) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 7121298999747529801888) (lf 123710025195735)) (node (node (lf 963870386419851410) (lf 3244301) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 106114751766697) (lf 123159664394326) (lf 106114751766697) (lf 106114751766697)) (lf 128107668906181) (lf 15638241477)) (node (node (lf 2214846487) (lf 3391803) (lf 2214846487) (lf 2214846487)) (lf 136901614297269) (lf 53331750412365) (lf 9150634525732254580904)) (node (node (lf 99517413499043) (lf 3309935) (lf 99517413499043) (lf 99517413499043)) (lf 139101174472861) (lf 136904298930377) (lf 62129856716849))) (node (node (node (lf 1695903) (lf 141304358756543) (lf 1695903) (lf 1695903)) (node (lf 4094042157) (lf 125356540198966) (lf 4094042157) (lf 4094042157)) (lf 55530236715075) (lf 8265145767599913156766)) (node (node (lf 7969714099905612644488) (lf 3277079) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11363464596172608782372) (lf 136354475212896) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 120410282221763) (lf 131407143297191)) (node (node (lf 12819095703) (lf 3342661) (lf 12819095703) (lf 12819095703)) (lf 9150449853405433594024) (lf 132506252353741) (lf 68726792429645)) (node (node (lf 10847144912193109418018) (lf 3391869) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 69823216705567) (lf 104576584825608357357895706) (lf 141303419314385))) (node (node (node (lf 29139004497941) (lf 141304358904001) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288719403) (lf 138550948364346) (lf 3288719403) (lf 3288719403)) (lf 12027736546106405347394) (lf 141302345490649)) (node (node (lf 120409073885339) (lf 3211559) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015642742935) (lf 139654620758136) (lf 105015642742935) (lf 105015642742935)) (lf 14027432139) (lf 66528037642341)) (node (node (lf 106113677893785) (lf 3490135) (lf 106113677893785) (lf 106113677893785)) (lf 855787295844155546) (lf 12617996333166656897094) (lf 9298240007367613317292)) (node (node (lf 26940786663461) (lf 102264782405656) (lf 26940786663461) (lf 26940786663461)) (lf 140200551866551) (lf 68725718605853) (lf 2039989))) (node (node (node (lf 10256777031044749778962) (lf 3195139) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 12819226791) (lf 125357748158536) (lf 12819226791) (lf 12819226791)) (lf 44535120453701) (lf 9445746396616225063072)) (node (node (lf 4093878293) (lf 3309873) (lf 4093878293) (lf 4093878293)) (lf 66524279136281) (lf 7449731147) (lf 132506789404841)) (node (node (lf 11476967587) (lf 3195235) (lf 11476967587) (lf 11476967587)) (lf 68723570810925) (lf 53332287348761) (lf 132507192058031)) (node (node (lf 101716168335497) (lf 105564391079976) (lf 101716168335497) (lf 101716168335497)) (lf 11806208975238779568176) (lf 53332690034775) (lf 16711884985))))) (node (node (node (node (node (lf 548883) (lf 8389615707) (lf 548883) (lf 548883)) (node (lf 101716705222793) (lf 125355600674856) (lf 101716705222793) (lf 101716705222793)) (lf 106115691389089) (lf 69825498701911)) (node (node (lf 100615985504407) (lf 3350935) (lf 100615985504407) (lf 100615985504407)) (node (lf 62125695672361) (lf 139651399532616) (lf 62125695672361) (lf 62125695672361)) (lf 99135754527527676485877768) (lf 6913024035)) (node (node (lf 12684861595) (lf 3506485) (lf 12684861595) (lf 12684861595)) (lf 66524279119913) (lf 14027448519) (lf 132506789388489)) (node (node (lf 29140078338083) (lf 3424613) (lf 29140078338083) (lf 29140078338083)) (lf 106115557187741) (lf 53332287234073) (lf 16040911023))) (node (node (node (lf 368669) (lf 1153060608667254972) (lf 368669) (lf 368669)) (node (lf 12550774955) (lf 131953475846196) (lf 12550774955) (lf 12550774955)) (lf 9445602263833815416992) (lf 140202833862871)) (node (node (lf 48930482233365) (lf 3211535) (lf 48930482233365) (lf 48930482233365)) (node (lf 1080961229026328744) (lf 138552827412566) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 7969930299079227113608) (lf 61029942616163)) (node (node (lf 6375596059) (lf 3277119) (lf 6375596059) (lf 6375596059)) (lf 136901614297257) (lf 62128917192781) (lf 16040681643)) (node (node (lf 1026915284316102818) (lf 3482023) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 1564735) (lf 1008925627905540248) (lf 13577312605488242360368))) (node (node (node (lf 3422724115) (lf 1153061708313116862) (lf 3422724115) (lf 3422724115)) (node (lf 11879686315) (lf 139650191573046) (lf 11879686315) (lf 11879686315)) (lf 125907840344261) (lf 53332690051161)) (node (node (lf 1269787) (lf 3195163) (lf 1269787) (lf 1269787)) (node (lf 103915996881045) (lf 136354743648356) (lf 103915996881045) (lf 103915996881045)) (lf 14698537163) (lf 130857387475110)) (node (node (lf 53330676293663) (lf 3195211) (lf 53330676293663) (lf 53330676293663)) (lf 34638576115739) (lf 1080987069898670280) (lf 16175177933)) (node (node (lf 127005338443943) (lf 3539325) (lf 127005338443943) (lf 127005338443943)) (lf 106115691405495) (lf 121510733373595) (lf 9445818464107209818288))) (node (node (node (lf 99516339658901) (lf 141304224555201) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449468971) (lf 119859653066816) (lf 7449468971) (lf 7449468971)) (lf 127007486189767) (lf 123709890961569)) (node (node (lf 837756402579759250) (lf 3408169) (lf 837756402579759250) (lf 837756402579759250)) (lf 104465886920854) (lf 14832771277) (lf 57731139051561)) (node (node (lf 1008894837821505688) (lf 3391835) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 68723839311931) (lf 122610110881943) (lf 69826572574799)) (node (node (lf 89464347826477860678582308) (lf 119856968712216) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 7084410014100092207262) (lf 139103322218715) (lf 2039929)))) (node (node (node (node (lf 1597587) (lf 8255135803) (lf 1597587) (lf 1597587)) (node (lf 8560118009301034123428) (lf 138549740404776) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115557171377) (lf 69825364451415)) (node (node (lf 118208171532435) (lf 3547567) (lf 118208171532435) (lf 118208171532435)) (node (lf 11216124826914795126824) (lf 1867876) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 128107132035271) (lf 59930162520101)) (node (node (lf 14832378013) (lf 3424567) (lf 14832378013) (lf 14832378013)) (lf 66524816023577) (lf 14966972619) (lf 136905372803273)) (node (node (lf 55528894308389) (lf 3408231) (lf 55528894308389) (lf 55528894308389)) (lf 139100906021045) (lf 12691900403601495359512) (lf 140203773452463))) (node (node (node (lf 1417373) (lf 1720444884832075838) (lf 1417373) (lf 1417373)) (node (lf 12550758563) (lf 102266795671606) (lf 12550758563) (lf 12550758563)) (lf 5570617411) (lf 122610245099727)) (node (node (lf 119307280507029) (lf 3326223) (lf 119307280507029) (lf 119307280507029)) (node (lf 3557187619) (lf 131956025983066) (lf 3557187619) (lf 3557187619)) (lf 8560262142083443753096) (lf 61029808365607)) (node (node (lf 10805829787) (lf 3440961) (lf 10805829787) (lf 10805829787)) (lf 136902151184565) (lf 114912858317001) (lf 130857723052202)) (node (node (lf 56627600613411) (lf 3506547) (lf 56627600613411) (lf 56627600613411)) (lf 35738356211759) (lf 1794139) (lf 132507192074449))) (node (node (node (lf 10134659219) (lf 141304359002353) (lf 10134659219) (lf 10134659219)) (node (lf 11879686309) (lf 117660227125306) (lf 11879686309) (lf 11879686309)) (lf 125358017413317) (lf 53332555800609)) (node (node (lf 10404224882845128286226) (lf 3211553) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 34638441930791) (lf 136354877866086) (lf 34638441930791) (lf 34638441930791)) (lf 6241755211) (lf 57731273498697)) (node (node (lf 53330676293657) (lf 3227987) (lf 53330676293657) (lf 53330676293657)) (lf 94905178115550791936065562) (lf 6107586627) (lf 15906676909)) (node (node (lf 127005875298467) (lf 3441023) (lf 127005875298467) (lf 127005875298467)) (lf 106115691372719) (lf 999920078253801626) (lf 1007667))) (node (node (node (lf 1237015) (lf 141303419248833) (lf 1237015) (lf 1237015)) (node (lf 11879702699) (lf 131954281152576) (lf 11879702699) (lf 11879702699)) (lf 127008023044291) (lf 141302345441441)) (node (node (lf 1286173) (lf 3162411) (lf 1286173) (lf 1286173)) (lf 31339772813337) (lf 15906611405) (lf 108807751456828358694338600)) (node (node (lf 2885984291) (lf 3342687) (lf 2885984291) (lf 2885984291)) (lf 68723570860077) (lf 122060287959190) (lf 13503521126143398363182)) (node (node (lf 97318121824421) (lf 131951596797976) (lf 97318121824421) (lf 97318121824421)) (lf 9371810785588483047582) (lf 139103322218701) (lf 66527433523256)))) (node (node (node (node (lf 40134926082057) (lf 1711436586065559612) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560118009301034107016) (lf 105565196386356) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197728417) (lf 69825364418639)) (node (node (lf 963857191877664914) (lf 3293449) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 106114751783081) (lf 2064508) (lf 106114751783081) (lf 106114751783081)) (lf 128106595147913) (lf 13134568226422339960868)) (node (node (lf 8117414157133615939732) (lf 3178809) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115288719541) (lf 16040845519) (lf 9150666052579048063176)) (node (node (lf 95119098552483) (lf 3309933) (lf 95119098552483) (lf 95119098552483)) (lf 106115557138589) (lf 136903762043081) (lf 62129856946257))) (node (node (node (lf 385055) (lf 14093884496544365527102) (lf 385055) (lf 385055)) (node (lf 3020251173) (lf 117659958689846) (lf 3020251173) (lf 3020251173)) (lf 13624729795) (lf 140202699612319)) (node (node (lf 101715094446217) (lf 3277077) (lf 101715094446217) (lf 101715094446217)) (node (lf 1482805) (lf 125359358771296) (lf 1482805) (lf 1482805)) (lf 113813212455107) (lf 13208364209916567142438)) (node (node (lf 10671579287) (lf 3195205) (lf 10671579287) (lf 10671579287)) (lf 136902151184553) (lf 132506252353743) (lf 68727060930661)) (node (node (lf 56628540203047) (lf 3187075) (lf 56628540203047) (lf 56628540203047)) (lf 69823350956063) (lf 52232909905947) (lf 132507057856721))) (node (node (node (lf 1220629) (lf 141304358969569) (lf 1220629) (lf 1220629)) (node (lf 15906218149) (lf 126456320278586) (lf 15906218149) (lf 15906218149)) (lf 56630687883331) (lf 12986944728738600452128)) (node (node (lf 120407194837147) (lf 3227941) (lf 120407194837147) (lf 120407194837147)) (node (lf 11437260579666835947542) (lf 138554572243056) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 6241755205) (lf 66527500755017)) (node (node (lf 106113677910169) (lf 3408215) (lf 106113677910169) (lf 106113677910169)) (lf 105015911211163) (lf 52232775721031) (lf 132507057823917)) (node (node (lf 1035927981531660455) (lf 92369177608216) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 140200686117023) (lf 68725987057755) (lf 1666398938913718322))) (node (node (node (lf 47832446984211) (lf 9482761497348356702400) (lf 47832446984211) (lf 47832446984211)) (node (lf 11745452199) (lf 1638472) (lf 11745452199) (lf 11745452199)) (lf 1035945575865450695) (lf 9445746397716005191840)) (node (node (lf 2214830101) (lf 3178801) (lf 2214830101) (lf 2214830101)) (lf 66524816023607) (lf 5436465223) (lf 128108608659625)) (node (node (lf 6644129827) (lf 3473761) (lf 6644129827) (lf 6644129827)) (lf 68723839311925) (lf 1777753) (lf 16175194287)) (node (node (lf 101716705222823) (lf 98967321215016) (lf 101716705222823) (lf 101716705222823)) (lf 35738356162593) (lf 1135028616763637916) (lf 17249018041)))) (node (node (node (node (lf 110512261243017) (lf 17249050861) (lf 110512261243017) (lf 110512261243017)) (node (lf 102816082665643) (lf 119858847760436) (lf 102816082665643) (lf 102816082665643)) (lf 9445602264933595545776) (lf 123710025195727)) (node (node (lf 1253401) (lf 3260685) (lf 1253401) (lf 1253401)) (node (lf 132503030833321) (lf 125358687682646) (lf 132503030833321) (lf 132503030833321)) (lf 128106595131529) (lf 15638241445)) (node (node (lf 4228128799) (lf 3440955) (lf 4228128799) (lf 4228128799)) (lf 106115288719529) (lf 53331750412361) (lf 9150666052578913616040)) (node (node (lf 99517413531813) (lf 3375473) (lf 99517413531813) (lf 99517413531813)) (lf 9298023808194401697964) (lf 123709622395033) (lf 62129454063665))) (node (node (node (lf 1695919) (lf 140203773386943) (lf 1695919) (lf 1695919)) (node (lf 7315267629) (lf 126456051843126) (lf 7315267629) (lf 7315267629)) (lf 55530505183301) (lf 9371954918371161129118)) (node (node (lf 7969822190145161576596) (lf 3375385) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11363464596172608782356) (lf 138553498501216) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 13758980291) (lf 130857454854342)) (node (node (lf 14966579351) (lf 3162439) (lf 14966579351) (lf 14966579351)) (lf 9150418326558640242840) (lf 132506252353737) (lf 68726792429613)) (node (node (lf 96218610196643) (lf 3416479) (lf 96218610196643) (lf 96218610196643)) (lf 69823216672815) (lf 104576584816600607743361050) (lf 132506789224625))) (node (node (node (lf 1243008891927830546) (lf 141304358772929) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 3288719399) (lf 139650460008506) (lf 3288719399) (lf 3288719399)) (lf 113812943986883) (lf 141302345490641)) (node (node (lf 102815008776339) (lf 3227943) (lf 102815008776339) (lf 102815008776339)) (node (lf 104465954168998) (lf 139654889193596) (lf 104465954168998) (lf 104465954168998)) (lf 13758980293) (lf 62129454227529)) (node (node (lf 123705863938201) (lf 3539287) (lf 123705863938201) (lf 123705863938201)) (lf 103366643761306) (lf 12617996333166656897046) (lf 1957999)) (node (node (lf 31339370061861) (lf 105563317338136) (lf 31339370061861) (lf 31339370061861)) (lf 140200551866543) (lf 68725987057741) (lf 2072805))) (node (node (node (lf 10256777044239291965458) (lf 3219847) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 16040452263) (lf 126457259802696) (lf 16040452263) (lf 16040452263)) (lf 48933703852103) (lf 6913040483)) (node (node (lf 6241361941) (lf 3375413) (lf 6241361941) (lf 6241361941)) (lf 35737953542185) (lf 6375989319) (lf 136904835915977)) (node (node (lf 11476983971) (lf 3309923) (lf 11476983971) (lf 11476983971)) (lf 68723570810909) (lf 66526426882121) (lf 140203907735759)) (node (node (lf 128105521160359) (lf 109962437656616) (lf 128105521160359) (lf 128105521160359)) (lf 11806208975238779568160) (lf 53332690034767) (lf 141303956185305))))) (node (node (node (node (node (lf 548899) (lf 8389615675) (lf 548899) (lf 548899)) (node (lf 128105521225897) (lf 126455112319016) (lf 128105521225897) (lf 128105521225897)) (lf 141300197744825) (lf 69825498701903)) (node (node (lf 118208171548823) (lf 3416479) (lf 118208171548823) (lf 118208171548823)) (node (lf 62126769446957) (lf 1753174) (lf 62126769446957) (lf 62126769446957)) (lf 119310502125765) (lf 13060754226330580041762)) (node (node (lf 14832345243) (lf 3522869) (lf 14832345243) (lf 14832345243)) (lf 66524279119897) (lf 14966989007) (lf 132506789388457)) (node (node (lf 55528894275619) (lf 3457381) (lf 55528894275619) (lf 55528894275619)) (lf 139101174472891) (lf 66526963769369) (lf 17114718415))) (node (node (node (lf 630813) (lf 2089087) (lf 630813) (lf 630813)) (node (lf 102816082649251) (lf 136351522422836) (lf 102816082649251) (lf 102816082649251)) (lf 4765294659) (lf 123710025162911)) (node (node (lf 84628054252200188107210772) (lf 3244303) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1080969475564880044) (lf 139652339056726) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 8560226109437932765320) (lf 57731273482279)) (node (node (lf 4228112407) (lf 3350935) (lf 4228112407) (lf 4228112407)) (lf 136901614297241) (lf 62128917192777) (lf 15973843146)) (node (node (lf 1026919682631049378) (lf 3359091) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 35738356244535) (lf 1117015867454570648) (lf 13577312604388730732592))) (node (node (node (lf 5570207763) (lf 1153061708313116862) (lf 5570207763) (lf 5570207763)) (node (lf 11611234469) (lf 105565599039546) (lf 11611234469) (lf 11611234469)) (lf 112163609419970) (lf 53332690051153)) (node (node (lf 50031738724379) (lf 3244315) (lf 50031738724379) (lf 50031738724379)) (node (lf 12148056213) (lf 138553766936676) (lf 12148056213) (lf 12148056213)) (lf 14698504387) (lf 1908841)) (node (node (lf 35736342732825) (lf 3178833) (lf 35736342732825) (lf 35736342732825)) (lf 94905178124558541550665770) (lf 6107619411) (lf 16175177901)) (node (node (lf 127005875314855) (lf 3359103) (lf 127005875314855) (lf 127005875314855)) (lf 106115691405487) (lf 122610245001371) (lf 9445818464106941382832))) (node (node (node (lf 98966248267922) (lf 141303956250849) (lf 98966248267922) (lf 98966248267922)) (node (lf 4228243495) (lf 123158187999296) (lf 4228243495) (lf 4228243495)) (lf 127008023060679) (lf 141302345474257)) (node (node (lf 981871590655615122) (lf 3424553) (lf 981871590655615122) (lf 981871590655615122)) (lf 1515577) (lf 15906513101) (lf 66528037642313)) (node (node (lf 1008911880453079196) (lf 3490139) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 33539064504365) (lf 119311441649815) (lf 69826572574767)) (node (node (lf 89464347790445215167578120) (lf 123155503644696) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 9371810785588751548590) (lf 123709890977949) (lf 8121024600)))) (node (node (node (node (lf 1597603) (lf 2072701) (lf 1597603) (lf 1597603)) (node (lf 8560081976655523119240) (lf 139649252048936) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197728441) (lf 52232909938719)) (node (node (lf 118209782145171) (lf 3383707) (lf 118209782145171) (lf 118209782145171)) (node (lf 11216124835161333678124) (lf 1884262) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 114912455614601) (lf 13134568226422340206660)) (node (node (lf 12684861589) (lf 3473719) (lf 12684861589) (lf 12684861589)) (lf 66524279021593) (lf 16040714443) (lf 136905372803241)) (node (node (lf 55528894341157) (lf 3424615) (lf 55528894341157) (lf 55528894341157)) (lf 139100906021037) (lf 123709622509769) (lf 9372026984762097385646))) (node (node (node (lf 1679517) (lf 1720444884831944766) (lf 1679517) (lf 1679517)) (node (lf 837765199746654370) (lf 105565330604086) (lf 837765199746654370) (lf 837765199746654370)) (lf 6644392003) (lf 140202699612375)) (node (node (lf 119307817394327) (lf 3178773) (lf 119307817394327) (lf 119307817394327)) (node (lf 3557187603) (lf 136354072559706) (lf 3557187603) (lf 3557187603)) (lf 1663051) (lf 13208364209916567371846)) (node (node (lf 10805829783) (lf 3522881) (lf 10805829783) (lf 10805829783)) (lf 101716973658265) (lf 123709085573325) (lf 15839346858)) (node (node (lf 56628003282983) (lf 3539315) (lf 56628003282983) (lf 56628003282983)) (lf 35738356211743) (lf 52233044189267) (lf 132507192074417))) (node (node (node (lf 10403094675) (lf 141304359002337) (lf 10403094675) (lf 10403094675)) (node (lf 12685025453) (lf 119859250413626) (lf 12685025453) (lf 12685025453)) (lf 1630279) (lf 53332555735073)) (node (node (lf 10404368998033204142098) (lf 3277089) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 31339772698647) (lf 138553901154406) (lf 31339772698647) (lf 31339772698647)) (lf 5436448837) (lf 57731273498665)) (node (node (lf 10625612834976808796184) (lf 3277139) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 105016045559979) (lf 6107586579) (lf 16980484301)) (node (node (lf 127005875364007) (lf 3473791) (lf 127005875364007) (lf 127005875364007)) (lf 106115691372703) (lf 120960977551514) (lf 811091))) (node (node (node (lf 30238650343447) (lf 9482770506747171700960) (lf 30238650343447) (lf 30238650343447)) (node (lf 11879702695) (lf 136352327729216) (lf 11879702695) (lf 11879702695)) (lf 127008023109831) (lf 141302345375905)) (node (node (lf 2214830107) (lf 3195179) (lf 2214830107) (lf 2214830107)) (lf 66524279136309) (lf 8707854109071898132676) (lf 132506789404901)) (node (node (lf 6644080675) (lf 3375457) (lf 6644080675) (lf 6644080675)) (lf 68723570860061) (lf 118761685827734) (lf 16175194343)) (node (node (lf 101716168335525) (lf 136349643374616) (lf 101716168335525) (lf 101716168335525)) (lf 9371806279240076607646) (lf 139103322218653) (lf 66527433523256)))) (node (node (node (node (lf 145138219417609) (lf 14020088513050138345532) (lf 145138219417609) (lf 145138219417609)) (node (lf 1400875) (lf 109963242962996) (lf 1400875) (lf 1400875)) (lf 141300197695649) (lf 69825364418591)) (node (node (lf 963870386017198226) (lf 3178765) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 132503030849705) (lf 2080894) (lf 132503030849705) (lf 132503030849705)) (lf 119311039013061) (lf 15906709733)) (node (node (lf 1302559) (lf 3277113) (lf 1302559) (lf 1302559)) (lf 101717107974313) (lf 8781650092566125297862) (lf 9150666052579048063144)) (node (node (lf 99517145063587) (lf 3342701) (lf 99517145063587) (lf 99517145063587)) (lf 139101174472885) (lf 119311441666201) (lf 62129856913489))) (node (node (node (lf 148439304618014) (lf 141304358887647) (lf 148439304618014) (lf 148439304618014)) (node (lf 7315234859) (lf 119858981978166) (lf 7315234859) (lf 7315234859)) (lf 111063963566275) (lf 140202699579599)) (node (node (lf 101715631349897) (lf 3162391) (lf 101715631349897) (lf 101715631349897)) (node (lf 33538930286629) (lf 126458870415456) (lf 33538930286629) (lf 33538930286629)) (lf 120410416455883) (lf 13208364209366475784230)) (node (node (lf 12819095707) (lf 3227973) (lf 12819095707) (lf 12819095707)) (lf 136902151184537) (lf 123709085556937) (lf 68727060930637)) (node (node (lf 10846928735012546469922) (lf 3219847) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 69823216705591) (lf 104576584825608357357961290) (lf 141303419347153))) (node (node (node (lf 29138736029715) (lf 141304358969537) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906349229) (lf 131953878499386) (lf 15906349229) (lf 15906349229)) (lf 56630687948871) (lf 12986944728738332016672)) (node (node (lf 102814874558611) (lf 3309861) (lf 102814874558611) (lf 102814874558611)) (node (lf 11437233557518980268054) (lf 139654083887216) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 7315497029) (lf 66527500754985)) (node (node (lf 123705863954585) (lf 3424599) (lf 123705863954585) (lf 123705863954585)) (lf 104466222637226) (lf 52232641470535) (lf 139104396091597)) (node (node (lf 1035927981531652258) (lf 98966247473176) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 105015911309487) (lf 53332555816989) (lf 2072825))) (node (node (node (lf 47832447049751) (lf 3162371) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819226795) (lf 117661166649416) (lf 12819226795) (lf 12819226795)) (lf 1035945575865442498) (lf 9445746397716005126304)) (node (node (lf 4093911069) (lf 3211569) (lf 4093911069) (lf 4093911069)) (lf 31339772715033) (lf 6376005711) (lf 136905372803303)) (node (node (lf 87650737709102135901454371) (lf 3490145) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 68723839311917) (lf 53332287348809) (lf 140203907735783)) (node (node (lf 97318121824393) (lf 100066832859176) (lf 97318121824393) (lf 97318121824393)) (lf 35738221944865) (lf 1135030266232406172) (lf 16712016089)))) (node (node (node (node (lf 11275534473) (lf 17249050845) (lf 11275534473) (lf 11275534473)) (node (lf 11745468587) (lf 123157382692916) (lf 11745468587) (lf 11745468587)) (lf 9445602264933595545760) (lf 140202833862875)) (node (node (lf 18143619768341) (lf 3293453) (lf 18143619768341) (lf 18143619768341)) (node (lf 132504104607917) (lf 126458199326806) (lf 132504104607917) (lf 132504104607917)) (lf 128107668971721) (lf 15906676933)) (node (node (lf 6375612447) (lf 3506491) (lf 6375612447) (lf 6375612447)) (lf 106115288719513) (lf 62128917192783) (lf 16040960203)) (node (node (lf 125905692598437) (lf 3408241) (lf 125905692598437) (lf 125905692598437)) (lf 9298023808194401697948) (lf 136904298930329) (lf 13577312605488510992464))) (node (node (node (lf 13825851550) (lf 140754603065566) (lf 13825851550) (lf 13825851550)) (node (lf 4094009381) (lf 131953610063926) (lf 4094009381) (lf 4094009381)) (lf 1459208065542299714) (lf 9371954918370892693662)) (node (node (lf 7969822186296669536392) (lf 3424537) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11363446580124630417428) (lf 139653010145376) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14698520779) (lf 130857454854310)) (node (node (lf 14966841503) (lf 3227975) (lf 14966841503) (lf 14966841503)) (lf 9150449853405299277976) (lf 1008921229322191048) (lf 13429734148748914294828)) (node (node (lf 100616656707747) (lf 3441021) (lf 100616656707747) (lf 100616656707747)) (lf 69823216672799) (lf 104576584825607806998102042) (lf 9445818464107210014928))) (node (node (node (lf 86321931657363) (lf 141304224751809) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228259887) (lf 109964048269376) (lf 4228259887) (lf 4228259887)) (lf 118210990497987) (lf 123710025113761)) (node (node (lf 120407194820755) (lf 3309863) (lf 120407194820755) (lf 120407194820755)) (lf 104465954168982) (lf 14832738507) (lf 62129454227497)) (node (node (lf 123708011454621) (lf 3211609) (lf 123708011454621) (lf 123708011454621)) (lf 104466155389082) (lf 12617969311018801217558) (lf 69826572574823)) (node (node (lf 57727649128485) (lf 109961363914776) (lf 57727649128485) (lf 57727649128485)) (lf 140200551866527) (lf 68725987057693) (lf 2072757))) (node (node (node (lf 87421443301523) (lf 3227907) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040583343) (lf 131954818023496) (lf 16040583343) (lf 16040583343)) (lf 48933703852101) (lf 6778806339)) (node (node (lf 6241624093) (lf 3391797) (lf 6241624093) (lf 6241624093)) (lf 35737953542169) (lf 7449731143) (lf 136904835915945)) (node (node (lf 93469629776035) (lf 3342691) (lf 93469629776035) (lf 93469629776035)) (lf 95507501207548606221221916) (lf 48934106505241) (lf 140203907735727)) (node (node (lf 128104447402121) (lf 1376296) (lf 128104447402121) (lf 128104447402121)) (lf 11806208975238511067168) (lf 69825498701915) (lf 141303956185273))))) (node (node (node (node (node (lf 141841429446674) (lf 8523833435) (lf 141841429446674) (lf 141841429446674)) (node (lf 128104984289417) (lf 131952670539816) (lf 128104984289417) (lf 128104984289417)) (lf 106115691323553) (lf 69825498701855)) (node (node (lf 118209782161559) (lf 3449251) (lf 118209782161559) (lf 118209782161559)) (node (lf 62126769446953) (lf 1785946) (lf 62126769446953) (lf 62126769446953)) (lf 128106595147973) (lf 1876069)) (node (node (lf 10805813397) (lf 3359031) (lf 10805813397) (lf 10805813397)) (lf 35737953443865) (lf 16040730831) (lf 136904835899561)) (node (node (lf 29140078370853) (lf 3539301) (lf 29140078370853) (lf 29140078370853)) (lf 103916399665325) (lf 66526426767385) (lf 17114718383))) (node (node (node (lf 630829) (lf 69826438225983) (lf 630829) (lf 630829)) (node (lf 11745452195) (lf 138550545711156) (lf 11745452195) (lf 11745452195)) (lf 5033730115) (lf 140202833862863)) (node (node (lf 84628054252200188107210760) (lf 3260687) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 3691421747) (lf 123159932829786) (lf 3691421747) (lf 3691421747)) (lf 8560262138234951729288) (lf 61029942616103)) (node (node (lf 6375596055) (lf 3375425) (lf 6375596055) (lf 6375596055)) (lf 106115288703145) (lf 12396644407632502292552) (lf 15973843114)) (node (node (lf 1026919682631073957) (lf 3391859) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 35738356244511) (lf 1117012018962432152) (lf 141303419363565))) (node (node (node (lf 1812127763) (lf 140203706269886) (lf 1812127763) (lf 1812127763)) (node (lf 12684992683) (lf 109963645616186) (lf 12684992683) (lf 12684992683)) (lf 1026932878649893058) (lf 53332690051105)) (node (node (lf 50031738740763) (lf 3277083) (lf 50031738740763) (lf 50031738740763)) (node (lf 846777897163456660) (lf 139653278580836) (lf 846777897163456660) (lf 846777897163456660)) (lf 981897982156300482) (lf 62129454243941)) (node (node (lf 53328528777241) (lf 3211601) (lf 53328528777241) (lf 53328528777241)) (lf 94905178124558541550665754) (lf 5839151171) (lf 16980484325)) (node (node (lf 100617059360931) (lf 3383707) (lf 100617059360931) (lf 100617059360931)) (lf 106115691405471) (lf 122060556427466) (lf 9445818463007429755056))) (node (node (node (lf 98966516703378) (lf 141303956250817) (lf 98966516703378) (lf 98966516703378)) (node (lf 7449468967) (lf 125357211287616) (lf 7449468967) (lf 7449468967)) (lf 118211393151171) (lf 141302345474209)) (node (node (lf 981886983952629915) (lf 3457321) (lf 981886983952629915) (lf 981886983952629915)) (lf 35737953558581) (lf 14832738501) (lf 66528037642281)) (node (node (lf 1008911880453079192) (lf 3277149) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 33539064504349) (lf 122609976533143) (lf 69826438291535)) (node (node (lf 89464347826474012186542088) (lf 125354526933016) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 9371810785588751548574) (lf 139103053766861) (lf 8121024568)))) (node (node (node (node (lf 13020446866) (lf 1711436586065690716) (lf 13020446866) (lf 13020446866)) (node (lf 8560118005452542083208) (lf 100067638165556) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115557105825) (lf 69825364451407)) (node (node (lf 118209782210711) (lf 3178761) (lf 118209782210711) (lf 118209782210711)) (node (lf 11216124835161333661736) (lf 1966192) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 128107668906183) (lf 13134568226422340206628)) (node (node (lf 14832345237) (lf 3506487) (lf 14832345237) (lf 14832345237)) (lf 94298575369917379513745432) (lf 14966972615) (lf 132506789159081)) (node (node (lf 10773132750418941878306) (lf 3457383) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 139100906021021) (lf 136904298930391) (lf 1974385))) (node (node (node (lf 1679533) (lf 14093884496544365527102) (lf 1679533) (lf 1679533)) (node (lf 1417261) (lf 109963377180726) (lf 1417261) (lf 1417261)) (lf 13356277955) (lf 122610245099679)) (node (node (lf 101715094462601) (lf 3195157) (lf 101715094462601) (lf 101715094462601)) (node (lf 3959873587) (lf 138553095848026) (lf 3959873587) (lf 3959873587)) (lf 50033081294923) (lf 13208364209916567371814)) (node (node (lf 12819112095) (lf 3547567) (lf 12819112095) (lf 12819112095)) (lf 136901614280857) (lf 123709085573321) (lf 15973564586)) (node (node (lf 56628540153895) (lf 3252619) (lf 56628540153895) (lf 56628540153895)) (lf 69823350956087) (lf 52233044189211) (lf 141303419363537))) (node (node (node (lf 10403111059) (lf 141304359002305) (lf 10403111059) (lf 10403111059)) (node (lf 15906250925) (lf 123157785346106) (lf 15906250925) (lf 15906250925)) (lf 56630151028807) (lf 12986944728738600517712)) (node (node (lf 87421711769747) (lf 3391779) (lf 87421711769747) (lf 87421711769747)) (node (lf 34638307581975) (lf 139653412798566) (lf 34638307581975) (lf 34638307581975)) (lf 6241787981) (lf 66528037642343)) (node (node (lf 10625756950164884652056) (lf 3342675) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 105016045559963) (lf 12470404365078690807826) (lf 16980484269)) (node (node (lf 819750800968704162) (lf 3506559) (lf 819750800968704162) (lf 819750800968704162)) (lf 140200686117047) (lf 122060489179290) (lf 811059))) (node (node (node (lf 47830836387863) (lf 9482770506747171700928) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819243183) (lf 138551351017536) (lf 12819243183) (lf 12819243183)) (lf 963883583378350274) (lf 9445746397716005191888)) (node (node (lf 1946378261) (lf 3244331) (lf 1946378261) (lf 1946378261)) (lf 35737953558569) (lf 1695823) (lf 136904835916005)) (node (node (lf 3422871587) (lf 3408225) (lf 3422871587) (lf 3422871587)) (lf 35738221977645) (lf 999917878962077846) (lf 17114734831)) (node (node (lf 92919941079177) (lf 138548666662936) (lf 92919941079177) (lf 92919941079177)) (lf 1581121) (lf 1135030266232520908) (lf 17249018089)))) (node (node (node (node (lf 145140366901257) (lf 14020088513050138345532) (lf 145140366901257) (lf 145140366901257)) (node (lf 1342097980676988962) (lf 1474612) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 141300197630113) (lf 105784551419033653416149022)) (node (node (lf 963870386419859607) (lf 3195149) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 132504104607919) (lf 119861129461846) (lf 132504104607919) (lf 132504104607919)) (lf 128107132035269) (lf 130307766132933)) (node (node (lf 2214846491) (lf 3359035) (lf 2214846491) (lf 2214846491)) (lf 101717107974297) (lf 1712209) (lf 8855486620552901755048)) (node (node (lf 125905424130211) (lf 3285391) (lf 125905424130211) (lf 125905424130211)) (lf 139101174472877) (lf 136903762043033) (lf 62129856913457))) (node (node (node (lf 1433759) (lf 141304358887615) (lf 1433759) (lf 1433759)) (node (lf 3288703013) (lf 123157516910646) (lf 3288703013) (lf 3288703013)) (lf 1613893) (lf 140202699579551)) (node (node (lf 6789122479188201341064) (lf 3211543) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 33538661720085) (lf 131956428636256) (lf 33538661720085) (lf 33538661720085)) (lf 13893214411) (lf 131407277777095)) (node (node (lf 14966579355) (lf 3293509) (lf 14966579355) (lf 14966579355)) (lf 136901614182553) (lf 132505178579145) (lf 68727060930605)) (node (node (lf 10847144907794660253730) (lf 3375485) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 69823216705583) (lf 104576584825608357357961242) (lf 141303419347121))) (node (node (node (lf 29139004465171) (lf 141304358904033) (lf 29139004465171) (lf 29139004465171)) (node (lf 8707709976289488486564) (lf 136351925076026) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 12027664488512367419458) (lf 12986944727638820388896)) (node (node (lf 120407060603027) (lf 3162407) (lf 120407060603027) (lf 120407060603027)) (node (lf 11437260579116744491030) (lf 138555109113976) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 7315628109) (lf 57731273269289)) (node (node (lf 123708011454623) (lf 3473751) (lf 123708011454623) (lf 123708011454623)) (lf 104466222637210) (lf 52232641470487) (lf 139104396091565)) (node (node (lf 1384489) (lf 100065759117336) (lf 1384489) (lf 1384489)) (lf 105015911309471) (lf 68725718605901) (lf 2040037))) (node (node (node (lf 10256632915856673923090) (lf 3187075) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 16040452267) (lf 123158724870216) (lf 16040452267) (lf 16040452267)) (lf 1646665) (lf 9445746397715736690848)) (node (node (lf 6241394717) (lf 3244337) (lf 6241394717) (lf 6241394717)) (lf 66524279136297) (lf 7449747535) (lf 132506789404873)) (node (node (lf 11208532131) (lf 3514795) (lf 11208532131) (lf 11208532131)) (lf 68723839311901) (lf 66526963769431) (lf 132507192058063)) (node (node (lf 128104984289447) (lf 102265856147496) (lf 128104984289447) (lf 128104984289447)) (lf 96716463925156082222497824) (lf 1826911) (lf 16712016057)))) (node (node (node (node (lf 13423018121) (lf 141304224653533) (lf 13423018121) (lf 13423018121)) (node (lf 102815948431523) (lf 125356405981236) (lf 102815948431523) (lf 102815948431523)) (lf 9445602264933595480224) (lf 123710025195679)) (node (node (lf 13745439023113) (lf 3326221) (lf 13745439023113) (lf 13745439023113)) (node (lf 132504104607913) (lf 131955757547606) (lf 132504104607913) (lf 132504104607913)) (lf 128107132035209) (lf 1062977070777794724)) (node (node (lf 2080595991) (lf 3522875) (lf 2080595991) (lf 2080595991)) (lf 136902151184567) (lf 53331750395977) (lf 16040960171)) (node (node (lf 125906229469349) (lf 3441009) (lf 125906229469349) (lf 125906229469349)) (lf 9298010295745849426076) (lf 136903761928345) (lf 13577312605488510992432))) (node (node (node (lf 1543675923) (lf 140754603065534) (lf 1543675923) (lf 1543675923)) (node (lf 7315234853) (lf 136351656640566) (lf 7315234853) (lf 7315234853)) (lf 112713432342723) (lf 9371950412022486253726)) (node (node (lf 7969822190145161576584) (lf 3490073) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11363464594523139899412) (lf 126459138850916) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 120410416439491) (lf 1071984270166769830)) (node (node (lf 8191210140627843104918) (lf 3342663) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1531963) (lf 1080978823360118984) (lf 16175177957)) (node (node (lf 127004935774371) (lf 3473789) (lf 127004935774371) (lf 127004935774371)) (lf 96111964126363120197550110) (lf 122610379350219) (lf 9445818464107210014896))) (node (node (node (lf 99516071190675) (lf 141304224686305) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449485359) (lf 1572928) (lf 7449485359) (lf 7449485359)) (lf 127007083520195) (lf 141302345490593)) (node (node (lf 120409073901723) (lf 3326247) (lf 120409073901723) (lf 120409073901723)) (lf 101167352037526) (lf 15906480331) (lf 66527500738633)) (node (node (lf 123708011454617) (lf 3277145) (lf 123708011454617) (lf 123708011454617)) (lf 1548349) (lf 12617996333166656798742) (lf 62129856897103)) (node (node (lf 57728186064937) (lf 1245208) (lf 57728186064937) (lf 57728186064937)) (lf 140200551833775) (lf 12839366271999406604316) (lf 1876149))) (node (node (node (lf 100615582834835) (lf 3260675) (lf 100615582834835) (lf 100615582834835)) (node (lf 1450033) (lf 136352864600136) (lf 1450033) (lf 1450033)) (lf 44535120437257) (lf 6778806307)) (node (node (lf 10805813403) (lf 3424565) (lf 10805813403) (lf 10805813403)) (lf 66524816023605) (lf 7449862223) (lf 128108608430249)) (node (node (lf 1351717) (lf 3375461) (lf 1351717) (lf 1351717)) (lf 106115557187765) (lf 66526426882073) (lf 17114718439)) (node (node (lf 97318121808009) (lf 117659019165736) (lf 97318121808009) (lf 97318121808009)) (lf 11806208974138999439392) (lf 53332690034719) (lf 1153058409375531192))))))
set_option maxRecDepth 524288 in
private def p2438425 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f1e41f8841178b18dc59e4bc38e661b1c5b84bc18ec620a25dfc29f08410e2e1c58356977b0c8c16e4bbb8c4e2ee63c2883c91cf0d8c40948899112239a5dbc7d311f6271c4d24bb58c562ece26185ce97630e141ab4baf8bee20a25d6c775107d2eae235857097532cf44234ba7937626e2442c8851372204a5d2c1c505bd2e8e59488fa97430f2458f4b9f8bfa20b25cec5f70ad52e6e18982dc973318bc2b84b97853e108a5cac75b0d792e4e3b7883c972313142e74b8f911624125c6c333053e08425c5c39700612e2618a82de970f26144804b85938e27125c1c62d0ae12e062e9881291b726bc46d4b7f8eda1af25bec345122f223448b4b7b92aa26c44e54b7988ca1b0249ec9af127921ee01a887b11452dde22686c090f721ec476821696eb0aa41b482b896e7271c4c44b718cf61a3a5b7c7350e6e00a2443c2a7138a272c446888711f6249c48582bb07f6027416944b98a2212e25b6c51100792dae115872e96d306fc37e86c096cf1ddc01e4b658eda1cba5b1c50d097309f401e421f90a220f210dc0d901c2037c10d800f043e089401884b50079086e06c80df097212fc018821b00792d8626f85cc96b70f741ed803c96831dec580c84b1079263e03a807316211c8648685e79346263a1c7c0d106ad0d3e5b08abb0e422af41a785e716020e3c54c4b018e4608a4115822315f600f428484c10a1615c40078847107a02041e484b70096013c1a68167103a044c0184afb87ba18dc423472196c22aec2f3834f045208ac111880716822a9c26284c3097a003c01e803101c217a45b1438f869e179c1118b6115761c841c7803109ba0e145328afb16b51c865b08abb069e179c3908b0116c22aec1a785e70e4608a45b283c907ba299401e850b107a2bee4248afb15712d961a785e704461374018810506ad2d862f3834f045208ac111880110062af455384c5098612f4007803d00622d8407083dd02220d5a5b1c357027a17225b0c5e7069e08a4115880110062af455384c516b2003c5afc0e10b912d761e3835696b70d3c2f387230e4208a45ad8abb10460d345a0883f15792d6e4008803157a2a9c5ac883c930b22244c24b4980e20b4a3a3c1af05a1179e1a7822904461d1c5a48abd1002201c55d8aa701be036401e8b2500621c942f38b578a26171a5a4c747069e08a41118b491576200c55380df01b22d6459e80310b8e2d36275872496930d3c3a38353169a2d2441f4b4d96ae0d3c5a6871f16032c044114b57869e1d1c1a98b57167a04dc5894b57820a2c943924747969a1d1c2e78aa7100e2af44018abb06ae0f7459e883d1693206c3924747969a0d3c114822316922a9c4038803157a2aec41d87250e8e1d045598ab716ae0f641e48a3714ca1f743ea8a1d15720b9c57e4b57969a0d5a41dc83b06ad2d262e68b59157a200455d8b490bd200c25a6c34f04520d445a68abd16ae2aec4018aa70b9e2d66319863100792d5e5a68abd069e0d341c2838b14ca28745a98ab70fb61f545598ab90db22d5617f87e696a7212c5a8c76f107d2cae003818d16552d361a78351044620044038abb154e0e3c0188b498bce17325a1c5e700610d3e1a7835b16862af45a68b3d0e5e1c9c1a78b491576200c55384c3007a2d3e1ed835c969b2d0c55e834f07ba0d725a4c38f16492d0e1a7880115762d0c1ad8b4190022aec1c78b4096871cb4592838f06b50d3e5a18103069e037c5998b3d157a20045a08abb164a1cb2599c7270e5e095426f8030869f2d0c0818aa7069e200c5994b439692038406a8aa706aa200c5a18abb16972c943934b499696037c06c835516861c9c3978b2509862aec01e880116912d2e5a58ab9154e201c4018abd15760d545a183d907921c9c51b8a650e821d1c1798ab715fa2aca5a5c355026a2d0c393872f09be2d2c0078b4d01b2130c018803d04a609e40be4b4d954e200c3ea8aba969713142608aa7007a201c5a4c3db15792d0e09a827d007a1e142868abd0e5a20044038abb154e0364592434f954e200c55d8807157a1cb41a78103070a0e341c58a650062287425b8b43026e1c9c3b7877f156e2ad45a28ab9168f21244204b4585fe2c0a5a1caa7100e2af401e87870e4d2d06400880715762a9c1c68b3f897a00c259ec78716771e1401e4b3991462cde0148b3590f6225a599cb2515752cc643a8006965f13143964b2d800e2cae014887513662252594c9c7120d2c9e45089b312892c963a7874d00612c8e2618b218c62171a58fc37f06ad2c761da882a96371ccc58cc37310212c5e232856896031f7450e87d51572213c58082ff14c92c5625f8434962720744204b11836206cc587c007006a21e44da88a2961b21ec585c8a300692c2644389bc960f10c43924b01909a212c55b8b03156a21244278a6515f62c0454c4b05810e15b2581c6cf0fcd2c063f387e90d8a1b942b98a7708ca15a441a86ba95ff07143604afd8db21f9a57dcafb05fe1f7450e4afb8aa22be656f87e895ef0bcc3f44af58d9e1f92579ca210d9e288a578c2ff14592bbe5168aed861227d2575ca8d0d9e2a3a574cae91532160453a4ae98aee15ec53b4ae7945e15ec5194ae595c628b417f8a0e95c70bb41798a1295c32b845618acb0d8e2b42570cae1157e1b3c5604ae18d921b645644adf95222b7654285771511) (ReplayFast.packedGroup 6 0x2b7c2bd857f14e6277c03f801b1a96057c00780c1007a116c29784a903ee10646cfc37f0706019a6cec573010e023c04689df007a003c2c28467151218842b44d9b811e023401e800f0c6a119c2b44d999826285a6cbc67b151611046cac4c10869364e41f88411b23144c6c7c13b007936362a28a869b17304c4ef4d8990d614ec3e24d8786360b6c0e28a8d037a07045f987e50d8a2bac36486d3151629cc3ef8a171826277c03f801b1a96003c01e845b088214c42524d858ea21f1a6c1c31b00fe006c6a5800f007a116c22084a69b031e7c6bfc8111afb2e9c4ce4d7b86ba0d540818b329af30b941768a1706fe10626bbc0351a6e223a3a8c7530ea135d63ea8a929ae70bfc1768a5f078628c26b8c77f151935be34786930cfa10f26b6c67b0eba1aba6b5c86710ba21a442a8a8f15262a2454a88011a562fb43ae83a3151a35a60e282da9acf26c44c686ae9acb0abc1da83469ac72c744158d61875228b26afc1cb05c50f9e23186c087cb0f9c01b83e49abb1b4c3f24d5b937a25c42ee881301ea19426acc3bd1aaf18544164d5580e215f42ae4d5387ae12e22f6c5eb0bda00c26a8c6010caa13cc2ac4d4f827a0fa26a6c6c90fcd352e1e6808305b93526272853c9a8f0bbc1578d45874a0b424d3c9a70fa5350e3be83db107d35061f088409a7f0aa41538a2a983330643574d3b807a2d6c69d4d3d87c234ee31b8840970f062c5c38cbc9a7304e42b84d37936622825c3cb87057134d63568c1998321a3264dc7d319361562699c847107a0f244394d3185520ae2697c849107934b64de88169a5720046434d299002203a693c6c70d1934964248cee9a4726c44c14d139a262732690c3af1a330a9c4cc82e71a31347e400873317f2335c4074d1d890626f468dc9b1128134664de8d17995a0b4a68ac92f1221344e2f386ac9a2315cc3f24c8f991e1c92687c75b0e4d343619884189a170244684c04f06ad341e22685689a0b1144681c5590d5a255e2f38956996b15d465a4d01995620a267fc76d0f8133f60df86bc99f7268c4d04cf999ba156267bc3a9105533d638187c6931f0b4c4c782d0914b229401a4cf38ede210a678c5730fd133be3bf883c99db212c5c94ceb8d8a1f92674c75b0f8525d64bb897499cf08ac1ae4ce58b9e1c8c1ae4ce38ede21ca670c80506d2204a473c80511cd337e1ec883e99bb306c4b64cdb8afe1fa266cc6c50fcd335e5b989b699ab2e3c15c4cd38f3a33464e28ccf938e266a666cc271025332e4078cc9984e20a2663c651102633165d3896e99871b943f24cc1854e0ae265fc44d191d2ff62c28bfc997b062c5b84cbb8db21f9265cc1d90f3d32de0d786ae996b14943274cb3875e3084658c2d1195f272c656c9b1121532ae4e58ca993622632653c7410f8d3296043831d017d328e3ad87249943021c05f4c9f92b225dc4874c9d80d2014264dc9531376269a64cc35f102525460c582c0911b01c40a5855b12a222344b68650992f052c3284c958efe20fa649c0710ab532463ad87c0991f1d6c3564c8d8eb620f2645c6c90fd532260e586c2925b0fec445c88b1259321e3018828990b0abc1694b099612260a641c5250f49320636487e498ff0b943f44c7d88761a3263dc07118f30e941694879936a21e259ccb39006931de03882d498eb0a9c1694c7380b20aea638c36107f52cc617f82a906c20ae244ac89500512c36586889690ef21dc5984c6f88a21562636c3cf084126661b988128ed700d43b588a912d22662417c3a9105d0e7621884db08910e6e1ce802b0735300629c8c0098d70c6c634c1c504212e2e1cc8b8a98cf1de40e486bc98cb0c6c16d4c6382ba17b43394c2d88da30b2630c4e7088931762358c5d0d7615c43bc877718bf023c01e4c5d801a11ac62dc6bb0d821de40e74c5989ce112262bc7790f8931566298a7b0dc62812629c6cb0d9a27ea628c56b091215c2627c12d0272107a5a1c5e91685313628685010f8921161e8877d1089312e3bd85310f8931261e78840988f0cc40af80be988b166c33b4c4388c61aea620c6210cdd30fe3b686ba96cf1de45b34c3d8dee1af261dc2ff0fd130e63e382710f7930de0ca8c358376083a619c4610ad930c60de82de985f11842b74c2d8eee1aea615c3b517d930a60d486bc984f2e144db4c258ede087a611cc1b11c130861d7882c983f2dec2ac4c1d9362255260dc9c712a130665b9897e877f00d41df8923914e265c4914c1788a21ab260ac731042a1c9a609c3050fd12f7e27a8bde972f0c9c5df496b864e2e5a455c96b110700d444188aa98230e8c5f64c0f86d20d1a606c0e106b91d463a8803098171b543f348e9911623a2604c767105123964d888e4980f2fec4094c0588ca15b2601c7550f8d30063a887c68eaf1d543ab4bff879e2e6a5fec30b0fd12fee58488fe97f31d7433d86ac97ef19ec3584bf58cf61d7436386ae97e70f0c16e4bf1838a1af25f7c3d906ad2fb6301882c97d718d45f4c78910792f9e23286ba971307145c44be584f200f25f1c8fd12512f8632a8bdf89ee20a247ec9bb11f92f762c6856a97b718642b54bd9937626023abc75700612f5e59488e097ab25dc45f4bd38c4621025e8c907138e249a5e7c6a70fcd2f3647988c1936623025e5c82d09fe20aa5e4c035019a228c461c9b51185)) (q (ReplayFast.packedGroup 6 0x19262b18a311b9219226ecc1b10d061aba6c9c7090b2a006c0ac8d930955375e3ef8dba9247110c34f43c18ebe1d8401a892307811ca62ca801b017a02fc0298417057a05fc10946498ac628c4542864913be1ca449d8db59b6a2a426eacd9706ad24ee38885930ffd1ca63248a8b0e52158c518893b1b6e2a42593c529164e00d26e7c22b06a93716289803c9b830dfc3f04daf86ae365c20c493b950a11dc2c9885510ce217454a8a8f15261d7440087330ad624ec5d7464995161ca454284770b2a006c05f81531b5e37045498d9d152237142b18a31150a192454a88410c6a2bf469d82ed0526285c1bf841a9b5f165400d80bf0ac61a8420b84131b5e1c3c108821302ee075413983549b5f165400d80bd017e041c2098dcf1522361c2b18a31151e36bc4368afd05da374e3ee8a169ba313942514daf817e054c05e856314622bf41768a17163e017c6d7856a9b9f1f640338dcd809a0d5a394c563146237243944dcb82fe0ae26e4c7df142e1f5c6dc8a909b8f34240488dbf82660d5a6d6c35f082236fa394c56314622a2c6d68a910e5236da5d4c75d10021ccc3cf881104fe0d7c20d47298e522a2c5d48a950ac628c46d68a91150a11dc042801b1b822a4c3248dc5951e0a7c387841b042608441bf83811b8705dc0d24dc1803616541c2841b083a0a4c14c8159007a00c4230852b094610fc62c84e9104519262b18a3110021ccc3248afd15120bb40af8a1706fe1072394c56314622a2c6d68a910e5236da6dfc2b902fe082a685c12d0826342a6cdca8706aa0d5c10d85c6983317dc2b447298ac61a8454285950036020460c8a8f053e1c3c109821102ee003c0ea845d04e609ec25384a9073a1ed439446498eba24ec415882915fa1f9416586491b3530665458ba90ac628c46d68a9118322a4c6dec7dd1b77285c6dcc2ed0fcd306654a8a850b2a20043998c1897532a145e38563146236b45488a85175236de4ef8db585f21f9a5d4c859151e158c518808501022bf41768a17163e2ea46d7c62d1b5e05640724db38c5a211a6d8c27f035208226d7c859151e158c5188635007a0a4c6bc8afc9b5b01ac542847703ae1c442c987ff0fb2219c42a885d10d2285c5478a9515262a243ae88010e6630644ef82eb127620ac41483bd077617dc30280350ad2228422689b317f2347c44789890c8e190c00c89c71176029a49dc75d0cf6272c4e68dab1362268c4988983131a26844d9868d17f21e7449d842509e6115a60cc75d0cf6021400d8081183220a42fb8569089a118422e8bf9007a003c0dd898098331d7433d89cb139a26c44d18983131a26843468bf90f3a10dc2268c189b571d7433d89cb139a26c44d18983131a26843468bf90f3a1334212843c9b4f14ec0ae8d849b2f04ac07f81629b27110c0184d878036057c2cd80be9b072a44542857315be15fc4ef801b188d359e33d875d15222a142b98adf0af615fc4318a7313be2a4c00d88010e6626045fc844d0aa620a44e589cd1362268c4c189a10d1a1e7421b8c198a2e128a4c0c98b131226ec4e3898113361a3c3cf817f04fe08222b1c31b05b607145468d871522369c2b186c518321f5c3ff8a8b0d961b1c5398a8f0b32167c14f8d829833158c18d82db038a2a346c38da91521158e6d38563150a0c6c5f98d8715220b6c0e08d93152a359c0e28a8d037a06a40358c191b2e1f5c6d58a8f0e1a0a7c3ff841b015a1f64084838102c606942cc801f042536ae6cb831b17e601ac16d81a9038a2a346c38a910382364c54a8d670ac62a1460c8da7151635b44c589bb137236ac3ff80ad0faa024c549804f10021ccc1ab835f102136ae545831b17e60b6c0e08d871522364c54a81f708360d7c1c28a9310021ccc4084da786362fcc6c38a9105b60714546812d1b2e36a4210829f1b4d36a64338da7951e368e3638d009b2f158c542831b17e6361c54882db0382364c54a8d67038a2a340d4806b1832108420e827f053e0d7c54783850eba2a4c3eb8801151635ae3998d8098330c6c43388691ad62a3c54489cb0eba180c4d88955131a156c3e686ae8ac70c6c5f982db0382361c5488d93152a071454681bd0352023c046803d001e306453985630d9634063eb8a8a8ac70c6c5f9808705b606a40e28a8d1b0e2a440e08d93152a06f4047803d011a003c60c801f08ce34042c785631512365c3f887d70faa1f645458a930cf620046d186af131a26c44e588290bfa2a1c25f85c7086a3696273844a9b471d6c3ae8a8f053e1efc10987450349366e6b6879d199f333c4c44d978ff607dc6c1c421083604240b14d018ad217dc3158a87100e360c3ff88670fae34026c1c7070e1a34065458a8f0eba34046b64c1988ce1c442c98d970ffe15a4433885d0fae142c5478a93086a2a2c3ae86c70e6610dc60c4d6786360b6c0e28a8d037a07040d485731b362a146d089df1ace29cc2ba8a8910d2057c3ff81f70841359e18d8d9b150a36844ef85730e22360c3ff8a8b10ce19ec6b58a8f13961d743638d669b4315cc2bc857d151229cc4348d9d8e221ffa6c9c8551b25366e2b9831b010e023c0468d9b13be00f40078a9508ce15a431085051512160c53987111b2e1ffc250886710ba1f5c21b8a8f15262a2c3ae87330d8e30626c3c31b05b606f40e08bf30fc6361c2b98d9d150a) (q (ReplayFast.packedGroup 6 0x1ffc20d84210b1e165c3ec83811b2e0b3e00f835d120e084a15bc3331b361f5c54587d51526327400c8a73178e2a5440087331bc60adc3ff858f15121934292835f1afd0ade00c8563146229cc64e8d9b178e2a5419987d515261f5c5458de3003e277c39988010dfa1f645468a170cf60adc544858f18320b3c1af8811137a22f64d88983131a1a3423c8bf8859f19ec20d841d052607dc0ab803d130218846838bf8856f14942c182eb0cf62004399879d133e26744cd89b11376271c4c188bd131a26e44e2868f1ada2044407882b10520adc32382cf0149378e19987d71516165c3ff86fd0faa2a345498c1910021ccc2928a8902be108420e827f06be36025e3cd9b178d35fe6bf879c9b37327400c8a7310aa219c42e8869152a2a3c5498a890a4a20043eb8a8b0e661e744ce899b1376271c4dc89c51022203c414835f0ba2174c2fb8d9a9833340440087330f3a267c4cd89b1138e26344e28bf9089a306264ec3330eb6378c2b28a8f0e1a0a7c3df841b0f8a0e0c1c084e5006115963ad883f152a0ccc3ae8a8d0dfa1ffc3ec86bb0d7a163c2cb85651af611ac0df864d06a2003c1c18c9c9bc71d6c00c8a730ac628c41f781d710aa219c42e8869152a2a3c5498a890eca1d743b188010a4a2a3437e86bb0d7a11b423581c3037e00f400781150116036c3ec803500a21f5c1ab8a171142014c545835f054e26cc39988f3102226f44df89b1134623fc4d082bf0f4a06341444de1900220426dbc67b1515306660c8828926f109449b4da18b0a1f9243cc879000d367e6ea841e926f1e7c3ce8289099a23e421e8969126d006600c833315220b943f3438f8eb61cfc39382230f8208a429b853100620e3c01e4b35851200a459a88f49b0f26bc49a4b598eb61d74499cbe7151922fe12e825b05a1192611483548033158c51880190fbe285c6db89df05d6192445f87d71521243e4da89328c9b375420e40958036367c6c340199516158c51886491b6e277c4878019152215fc17c87ea80330a7c547829304fe158c518864900e2025423b87111b421ffc3ea859915262a243998019152a20fc420875b0bee2d643cf8a87133e15144d889550ab5006614f8a8f04fe0064326875b0eba1af4546490f8ac628c43248db713be025420d837f142e0bac0538a91117f15fc3f540a78ac628c44ef841b06fe285c17582a7084205041c0835f00e21c446f787ff1aee16640088d97014e0d7445f890712ee082c4878de09b6f025432485511bd636dc04a8deb003619246f18d9f8b36057c0608d9f083937ae3888dbf8b3e1ffa080c7111bd90136026810100cd241e0bc81a49177006c05b4095812a19242a8890711762a2a5cac17b06a9241e48380950ac628c432485511b7e2e546db4dcd9b9a003a668c7e515212e5614f8a8f082e09fc23b81d710aa21744348a9515262a246f58733151a37ec4ef8019172a19366958cd10f3d0066038857910020a7c547827f03ae06a43ec8a17054e0bac16a8909121a00644dd89a313722684407864d0f4937ee00d859f017d372640185d3101d35de1538213042205fc0d482b917460b52483cdc9012a19242a888bb8fae36da00cc0710c0620044838911138e24bc4b688bb13a219540538d2b1ab2147400c87651aed372604a86490aa236fc6e4835f06fe0e1450b8a931b6e37e62b18a31054e2a2c42a88671bda2a5454789df10021ccc03882eb102226f44d888ff12160ae46fbc2d502fe06a41054dc9812a19242a88dc91b6d37d62318de98f021aea6e4cdbf10d237b46d74dbf812a19242a887111b6f2a446c187e49acf006c25540958ac628c46e48095082219242a885631a1236fc04c40959516359c32485511b6e2a5404a86491bd22a3c4358de29bd32a442b186490aa237d43c7886d1bd2006c2cd815f018210646cfc04b1b3d37d61c28df3883234240968098812b2a2c03585631462219c42e8a8f152620043998ded13be025404b8009009e04b458f8419142e0d7c1c082a705d620440d289bd041637c64d881a912160b526f6c01b042608443ec8dec9bdf36843ec89df0036084c1088ded82ee0694128824506a937ae3ae83ef10ba21a45498a8910021ccc69589cb139227346d589b11376268c49a8983131a26e44d089af16e235b4408879f11ee06cc11e82889b6f19242a888551b6d379e3bf88469acf19242a886ff0e221c3c5468a8f1bce07dc6b38db71529359e54885511ace1f926dbcdb71521379e3888a910c92378c6f38de993be15fc3f24de78e222a442b18a3102be37966bc87e69bc72a442a88db49b6f216c6dacadf0fc919262b18a311b922a143248a8d08ca36d449d8a911b6e378a6eec41b08420e0c09881629b6f2a146da893b1522192454686ff0ac628c42328de5052637746db4de588ca1bfc20d84211bb60dfc1c18381025a02440b180090b1a06942b4820b0c42070c01e4db5950a192454684651b6a377c5488de39a2215b26e3c75b0d7536d66da841105262a143248a8d0dfe11942b18ddd1b8d37860d482d49bbb165400d8085095200f428285689b6b2a143248a8d08ca158c5188ddb13be37746da8ddf8b2615b26eeca850c922a346ed89df0ac628c46da8d918dfe11942c986c10d7615a40e18d909bb71bfc23285950036084425481c30ada15a404285050079) (ReplayFast.packedGroup 6 0x27161aa822913210e3e3758a8f10ce2a4414f80150d8a1b241c78a8a8dd71d6c00a86c50dd60a4c2088dd7152a1d74546892315221b94539899186aa08ac45086ba92471b1435e86bb172a37c4450c46308be2622375c0150f221d6c36285631462362c1af837f070a0e0c2098381142e2a4c01882a71bda2a544008811137a26c447f86eb0dca1b646bc82b914e62a2c0bf874912451bae6c58385152600543c8837f142e0d7c3ad84131bda2a544008811136e271c4e287630eca158c518840d152221a45448dc1006a22844d989911bde1d7454880150d8a075c53986eb16b21a1c6f9cdf9150937b63c780150d8a158c518885510b62a4457586e51af229cc35d846515f1362e3ad80150d8a375c54a875d151a37b406d8869150a2a446c58331064e277c50b857f1825362e00a875b1bae2a543ae8a8d1bda21a454886d915161b9453986c501b6158c20c87df1be6057c50b8d831b1537b66eb878f002a37b4548886d0db237f63ed8a8a9bdb0054362833308321af435d81c31bda37c65398def8db634026f6c463007a04ac1ab4dd78f1e0054362885515222bac3728a73108e1af435d81c308c600f46ddc13706ad35fe2a28a848a5b015405240198e861d140184015802a2a4400c8a731afe14b25b7c22306a92c3640087630eca2dbc6e08b0d1bad14b600a8a910ac628c46dd8ded15120054548852d003229cc1bf841d02be277c2c387e49bdb005454880191bcb198c5394d379a6e00d25b7c8011b82378c5b748a38c3a2102296c015152214b4547801914e621ac4514de38bba0dec4094dd79022203c1bd83790bb600a26e6c26904ce0b426e0c3bd1b37181c416452d802a2a4400c8a730a5a35fe198832713be285c2c38c1296df2c345b74d0780b20dec15d452d802a2a4400c8a730a5a341a685c0fb057514b600a8a91003229cc2968d0a9313342401e42cb933e266c4d889c7131a27143f3882b05da0b2c50b8d6d0fbe2a2a296c0151522158c518852d0e66375c545465f8b8e2a1a296c52d13122a543c78015101a21b406d88011522158c518865f04fe0a4c3cf899f133626c44e3898d138a1f9c3f2882b10520bb417c82cb0ae617dc50b89df0fbe2a2c6b68a8d1ae315a42b5846d1a3b021401e40db8eb61d7454686bb0d7a11b423581c3037e00f4007862502ae036c045813e8a5b0054548801914e614b4685ca9310c6228a684c66b06ad22760148969113914b600a8a91003229cc2968d07950a340e2bd87e4993b20443cf823905112ea62a285588a5b00544c48a95101a1e3c4368ba910022a442b18a31193a09fc1498299082e081c68186f315161ccc3cf899d133626ec4e389b9138a2bf43f2880f10520bb417c85730ba217dc50b89df188e03043388063010a00c4296803c9a070054548878f0ac628c400c8dd70e2533e60878670993b00544c4880d0f1e21b454885630cbf28c432f84131bc92ea62b1875b0eba2a343798dc10cbe0a4c0fb86c308da11ac01e8d7b06ae08ac335c0db001d197e20c865f0cd6057c685856a93130054548801914e6216c451ca890cc716043f242b78ba62a1a00ac01906660adc00a87d5152626245d48a9511462a3c14f841b08420d7c1c1838100620a7c4b98801150a0ccc3ff8663139226ec4dc88110e621f1c3b987710cd200f40a985a28cc725cc3ad8801105234ac2fb860b15122a1c33186690b8e137c3e34c198cd21f1a4b9c7bf09ca1f124a0c7df142d228e19980150faa2a4c5d48a95100226242b18a31056e2a1400c8a730fae1ffc54587d90e66285c15388a312822a242ce89df003e01c4175897306be360413f8d7692e7106c1aa827f05321e7c483899f1be2083a4a0c52519a634aa451c5631462262419980150fb2285c15387d515261f5c54587330ffe15cc5d48a9510020adc542801914e61d6c3b2875d0ec62a3435d86bd1af611340d481bf044606944a08a890b3a277c00f807105d6260410982d50c2a09fc484890d006a26ec4d188a3137226844da88110f4a225c1bd83790a4200a24a0c8010a4a180c4b9835f102226f44df89b1134625044d084831906004413f821292e7106c20e827f02821e9432a89a1134625ca5d4c015056e2a1400c8a73107e1f5c5458ba90ede2a3a5e3c13108412ea641f8bc71ae1262619980150faa2a4c15b8a85003229cc38386fd0e1a2a2c5468a8f08a22f1c54a8bf9131626244dd89c71372266c5d44bc788a219ec3ea8a930e6620fc420875b1a6a1ab44c489c713361e742fb84510a4a11f45448d030c3a363200ac2b7150a0064539885510ce21744348a95151e2a4c5448525002a34ac4e689a313421e74447c7331a01005642a8a95056e2a144348a890c060064539857510ce2a3c2b18a310666075c3ad87650eba1d8c54686fd0d761af422681a9038606fc3ec8a171302277c447801493030a9c03882eb05aa327c2af488f90aa2a544348a8910ce2a3c292857510ba2a4c400833306be0e0420887d71516069439982131022004468e464d974e254a00ac44d10aa2a544348a890c06219c54785250aea00540078dcd06ae342407087f101762a1c0a0854519f2195200ac09b089a11a4219803d0e4a04540a98731006a1064450827f13661e94447899f002a26c44a08482856f0ccc00c8d9b0fae0adc547870d053e)))) (q (q (ReplayFast.packedGroup 6 0x29c548809519b62a2a04ac1010cb2029c2068381070600c41bf8a17002a1b142b18443012a0cc44ef8a3115220bb40fc84651c0107e622186c103da07e43d3c69f09ca129204ac101014e10843d3840d06fe285c2b18a3115220bb41c083830062040432c80150d8a02540ab8535124611942c684a08f4f04042108659014e10341bf8a170ac628c454882ed070626442328ddb02c63774096857088272004549440d8aca196408080150d8a10343b688a0881b0ccc20e87ff1bd616646ea41018cb2159400a86c50ac628c408083850706104c1c08411006227145488d791aee2a2c221840d1b061ebc3d3869f1322119436081ef094910360808383070200c400a80db0aca19641af840d08220e1454989c50ac628c454884131af235dc545844306fe285c15386c510b614d454a8d85125e24146d686b919e212826c2c8011386274440987e9105217442b985f70ce1360e3bf886c9aef2a4466dc6d916ef1db454749c582020e14549837f142e1044206835f0cb20054362838f0fae37ca080c6590aca1db408088a18ac628c45488015151e1b6454589410aca27141ab88a106a9248e04b8922914319642b28781045600f44508137026615c449149c584ee0d52491ca911b061fa210dc6590efe1592080c85510ce21744348a930fae2a5406d8a890cb20e3c5428d2b139226ec4dc8a8f10021594545873302020a4c40785d10ba62a1c1ab83550436037c6e285c68dd7006c0604669854e15cc2c9859f150a277c3018d2b00e20bac4e589b11216255416a855f03522dda080c333020236ba32cc0150d8a2a3432c866907060e0401886eb15222bac364829f0a6e361454546eb8d8a368c547829f0a6e1d0c3e346698cb22a3400a86c50cd22a4457586c9053e2a2c20f8da708360cc46cf46698666271420d46598ac628c4546856501b60054362865915222bac364885910c221ac3d38a8b152a2a4c5448941100219a41af837f07060e0450b8031054e110c34f817f0572241449789c313a2204c3f48643105119a600a865915222bac435856314622a343648a8b128226442b287af053e158c5188941151200543628df1083236bc00d8d93033a084a32cca8d1b5200522b2c0150d8a158c51885650cb229cc3758a8d0cd22a4437286df151e2a2c14f87bf12821f143a88383083e05744c88c2d1a9119a653986c506661f5c3ff8a8b0d761b6c547829f0f7e1f1421086690a063522375c0150d8a1b4436986cb151e2a44545829f0f7e0ccc3a88383083519662b280150d8a158c518892306fe285c6bb829f0816196441f8a950dd62a441768be7150a264404a8cdb13bd1bae49d87ff1bd62a142b9859913be1af435d8a89035211343754d7792460dfc50b856314620e041c180310aca00543628973151e19640538a910db20bb45458be71322110c35e86bb0386118c01e8157084207b43a4869e93232be454840a7866624ec0534923802a1b14491829f1c0e1962491c565002a1b1420d8333152226446f74565802a159414f829308222a3c6bb8d9114e61b944918a909b2300543628d770aca10444c84d778aca271614f8659951e00545468aeb0d8e372a2b2c0150ac628c42b28a910cb229cc37286df151e2a2c4358a890b021fa44a0c2ed128119662b18a310aca2a4400a86c51b2227141bf8385070610342098381142e35e40188e091aee1962705c2b91b1726c447f4d77952221ac29b87c109d21fa42b98d8b15bd19665488e090d8a2a3c43686d91516110c29a835f166608a43a483510e4a1a7c35e86bb0a1207bc01e8d77095601ac32c813e9c131b145468aeb0d9214dc5458dd78ea21f024c8c6bd038626424e2c0151bae1b144e24df98c162a1a6ebc56515220054575886b1512375c1728df1866237b64ef8ddf8b0a1fa26ebc015151a1b24545841915d61b1439f83550e4a1f0411482230a0214dc01e81510061364642c8a8f1bae104c6f64565802a219c5478df110ce2a3c42e8a93066621a400a86c50fae2a2c3638a8d020236bc1af837f142e37e4542838f9b2211946ef40db802a1b143ad838f01b60a7c14c8a8f0aca2a4457586e50db229cc5458e07070600c422187490d3e07ac35e4e0785262642702c0ff083915963ad80150d8a158c51883330aca20fc5428a950eba2a343eb87ff0d7a1aec3ec8a8b0ae606a42268a170db629cc6f5859913be2a24375c6031301036e1c7875b002a1b1406d8383070200c44b98a8f0dd629cc701c6e50db6372e6808a908dd700541c7875b0d8a036c1c18381006225cc547879106fe285c1c28a930ac628c4153835f0dd62a4417686d91516110c41f8a95100220444de874913621a7c47f8dca8dd70ccc2b280a7950a1f5c6f580a681b70e3c3ad80150d8a106c1998a9101b629cc37286df0dd62a3a06dc0150d8a1d6c1c7841b0662036c6cf8d89151d036e00a838f08360ccc548875b066220fc54a89df05ca1b146cf80db1c03336c5424dff8eb637be3628a8d15d61b24375c7bf0e7e2a2a1c7c0150d8a158c51886eb151e0a7c433886b15222a241c7838308260e046bc80311bde29cc2c087e89bdf1d6c29b80190f81362e23284a0871f1bac5478867152221ac14f875b002a1b141c784770dbe2a2c39f8b958e4a1f045acc50109b214f21c7ca730eb60054362838f151a) (ReplayFast.packedGroup 6 0x1bf43ea87d915161ffc5498a17056a200415381f9151216742c789df150a0bac03882d3121224444dd892f13722744407882b105a17446e385f70c16142432f41f9952620045458a8f074619a41c789b114e6255436d85250815025604a8a8d01b600541e18a3107922a541e283c7007a0e8c0fc8a890a6623fc5488923120a0cc4201832713be285c1538935106224de48582d30fd201c42b98a850c4219da49ac29f1bfe1f9a482c923002a0f141e3803d053e24143f386c50d92225c3a88a8a924700541e18a311ae60be450b89df06fe057c4b549058706057421148ff853e0ccc3eb870d0ffe225c3ec859d0b32007c109821104a6370a0fcc1f905ca0ccc1988ded152107e65468015078628c40fc8a930fb61f543ee8a8b1522285c3648db8881f130c39241f9812a0a7c54680db002a0f0c51883c5078e00f40fc8a91081e2a2c4a087050fd2225c2c2875113be0e0c45fc1590845103e5488641081e32042c08a7283f300541e48a951002025414f80db078a0f1c01e83a30fae1c3462687d903f220ac4e489bb1372225c398880f0ba2174c54385c7117b144c28287c4912f1efc28387c683f30a7c00a83c5078e00f462683c30eb61efc3a28b6b034a07541054095951a2a3c06d88971522025454481f905ca2c0a418c9b1139620ac40082cb152507e65758a8d002a2a3c0fc8a93160635cc6e942cb905620c440385f7150e130c2f185c683f300541e48a950eba0f0c518880105962c0c6b982f91282285c4ef8a8b06fe057c399842304fe1e7a04aca8d151e225c5488aeb002a0f0c5188095152622f40fc8a8a917b00541e18a311282158a04ac01507922a543ae83c314620e8c1f781d7100220ac16589cb139226c44dd8983131a26e4581809512822a2a44bc0db002a0f0c51883c9152a0e8c199889714e624ec6f58711150a277c3ff80710faa1f642cc8a93142e2a24153866905d6345a44bc7d715160ad46ba867b0d8e00541e48a950eba0e8c400882b139627344d889a3130626344d0868d17f2102623c879c856b1ccc6ba40db81b6225c54540db802a102443580db0df20ad454883c5078e00f41e18a31128230b457c4897802a102443580db0df20f1c5b382b515220f1401e8c2d0d762b7c2318a730dbe1f92204c015056a2a4406d83c5078e00f41e18a3108121bcc4a088971bd122866e3889788c611b442eca73150a15ec3f44409951e2a2c2048a89067e0fbc00a83a3078628c41e283c7007a0f2454a80db056a2a44545886315261ca60808a730db22bf43f282f90ae615ec4ef8a850c4235c2080c73310021b640eb847708c61bfc6e3882b139627244e689b11376268c4c1890b137226844078101099e1e72204c2b515222a3c36c8015080a036c20483c314621ca46f247a789861e0439247298c822a4436c8afd0fca0be456f8ddb13bd0ad63eb82b48cd320044de89cb161a20aa1c7c4631b8e19a215ac869151200541e48a9510ce2a3c42e8a931002036c37e83c5078e00f41d18a8b0e660ad453986db0a4a0e3c4d889550817102c669882a88171d6c6e3844d0a1211b42878a850e5e1c942ba860306a6088c3ac855909d615142e58a86871f267c4e5879d17da371c2368a84856b200437e83a3071e118c5428bed139226ec4dc880f0ba2174c54386bb16c62d5a080c733101e204407e879f047200a444d88971132265c4da89af124223d449a837d193a35bc15382b5117d036e00a8405078628c41e48a95078a0f1c01e83a3151a036c548810115161f7c4a08a170ac61c14205865994e6159636987e688172184549880110d62a241538a910a62102c4e589b111fe242c16987e900d62b7c2c2872913bd158e57587e68203005406d8a91151a0f141e3803d0d9204044358a891bca103e5448a910e1e14c4640857315be161423089df081b006c254440b90562fb4416875b150a17dc2fe8461059f2a1c10dc4c30a290406546867b01b62a443648015078628c41e48a9507462a3c3ae810114e6086c544886315262004399882b0596272c45e879c84371b243314101951a005406d8a91078628c423b8101152607e63648dbc820300541e48a95151e1d7433d8a910d920f0c51883c5078e00f427783a3101a2004399886d10560b2c3ce8dab0c82272c4e48935136226ec4d7898313722524346880f09a6149a06dca8d002a0f0c51883c9152a0e8c1f781d710ce21744348a8f15262a243ae88011056272c4e489cd136226ec4d18983131a26e44d080951a01029e1758b48812b20043ae86c71ada19ec3998b7117f206cc3ce868d102208f42928936802b005404a8a73014e0a7c7018a8e814f025453980a7151a159400a810101b6025453980a7151a159400a86c50666106c21087d70fb20e0454586db151e2d9c0958153059d036e04a8a73014e2a342b2801501b6040654886e516ed036e04a8a73002a340436f86db1522219c54740a7802a1b4c3658dca812b103404a840f06fe285c1c28a930ac628c41538381070600c41af865901b6005436280a715161f5c2218a9104360bb454a810108ca26443a485350d3e36140bf8cd48203110c36081f503d61e9a053c095053e2a3c206840b06fe285c1c28a93020219642b280db002a1b142b18a310db22a443ff8599151219a43bf8a94812b040432c8565002a)) (q (ReplayFast.packedGroup 6 0x3012717c46d007938b606185c89c572f7c3274e29866a0c7c4eb4e278b2612aa712c2210e4d388e1b0814307f53886098841e9c3f0aec07783469c3b230c47682170696010406644d5831619ec482876909a9386e0a686529c33062c3494dd593a2222c4e489191396362c15483a906c2375270bc2631791384e5f68e13068d383e7078a169c2b119437b8c3e9c27247c4e84e11956a1d7455b4e0f9c22383a6f4c2a91bd138464fe8dfd86062a4c3f386e11bf9383e7068a9297472e8c4c14e0d8faa2a42704c5250b06193a703c54d10f9380e1818e018dc21f9a26ac6911616135459b4dff93ea1f9a6fdc6e914f137ce043856a9be3152c4b04def835a06ac587451f8a3e193a6f6c31d1bd7021c16e4de986ca061c15c4de59512377e2ba8a729bbb222c4e84ddb850e0bec1fc4dd585760d1c15a83fb01da010408b80cd00b622c44624dcb8dde1aea6e3c5030a79370e1dc83b7167136f602d887f116536e60648b2c9b5f22c444c4dad95662a6c2fc8aa89b57202c5434d719ae22a424bbc28712ed36a6404880b1561369e58e89611391368e0a688811199367e50d85f91431364e5448a870bf22a126c8c8cb0299360e33e8d829b0b0c0c50b4d838cfe2c3a6bcc5450ab535de3f48d739ae60c2417f89f29ae727e41818a1293eb27d417b8303141d27d64f982ed13e935c618187e893070d844c14d6d9ada35c4553860b153135c62fe8603152d35b655e8aa50bf22ac26b0c2af05a1352e55c85d3155934d631a86370079347e282850f0951345e1d2836307f1336e1158d7a99ab148c28e8b3899a7320454e4495892a12643e04cbd997a27d418689d6997b0be417b89d2993b09dc13d817c98c707243614c4d80321c92615c03b0a161cbc4bc822c97f31bdc35d40978276025a5d8c14b0ca52dde287847496af2ddc5ab4b8787520ed45164b77905a2c746b04b63826e038a5abca45184228aa58ec3b510592c36289878d149b00dc31e49c78f521ec439249c5900a200452d49bb8f921f2c2ad89b9993e0b524d3c9a7137216042c389e4937329dc2c289dc934f2ae44f6858314fd268e4d389a2936b1b743738ac285df0bbc4fa82f113a50bbe18382ef13ad26ce559858513cd26c64f180711469269e4d38a990afe27924d7c08d05b926b64018805149926ae151824f1353090c39349a78aee16144f049a58e66287a4d1cab9154215e44f649a186d22014399898d17f620424cbc72512f21d620d0c1790341264637387e6931b062c5ba498385520bec0c582b892fb0e9417783f892f7131421a49798e4a092439741a1848a06824bbc2af074a0bbc0d782d117a20fe24b4c18916e125963668b8692c71b1c5fc492587862ec21c7c26b071d00a64928028800f249400348df924a237a01ac9690069224e4b488929137265c44d4881932e220243fc99710fd227e4d7889e90fb26bc43e48d3935e234a458c9af116122464d788908d0b26d43424943936a250a476c9b511d922be4da88ae91d726cc47548d79366235a45ac9b31169252e4d8894a92c326ec4d34175937605d24acc9bb12c524664dd89189293271c4a4492f938e258248fc92f123d25564bb8964929f25dc4ac47d3935a1f4a4a6c9ab0fa5252e4d487d2929326943e9468592f21a12467c97d0d0922a64bd86848a9f25342a748a7929e153a44fc94b0a9d05d64678174806b22a401a489b914e00d2014c89f0051226644c80289103226c01440079102001a43fc87f000d21f643e800692831b1c68f488785d6221a1e0c75d078124de2bd8d5c926b19ec69a482f901220ba491c8091855244619b8dea92170cdc6fd4907863a352a482c6cd1979211642c884491ff218c63148a190122c7243ac801163120c6400882a88270914483440b8b1e15a21f3c67b0d021a0c003819110ea26cc468438f84860a9215ac14b05fa0fea0fcc1110bea040601783a081b7006c05f40958a56128a00ac015078a0f1c01e80db012a040414f8b670df21f1428186ba82032a3c04a80db002a0f0c51883c9152a0f141e3803d0746040417283330662100c1938a9113be285c1538ddf151207e41c789b1139620ac15a8412871f24dc3f3852f05971b9453941f995220b943ad88a10dfe07ec361850308da143c2d3867682032a3c04a8015078628c41e48a95078a0f1c01e83a303f22a440808a8908161f7450b82a705da0e3c1f382ca8e5311b4361440b9522025406d8015078628c41e48a95078a0f1c01e83a315262004205882b139227344dd89a3137226843948a8b0de625043f386e51bd2118c53947298db21ccc57e87e5101e1e7417c85730ba2145c4ef815f0cf1102e00a8a91012a0f0c51883c5078e00f42058095002a0f2454a8a9315220f0c51883c5078e00f41d183ef067e1f7c3948a8a8cd319d4337815f0b4d04060fc8a91151e025400a83c314620f2454a83c5078e00f41d18101152619a43ee8a17054e0bb415a83e7939626c448582d10fce06a436286e507ce29ca15ac3a31056201c5438781056919a63ee840b942e0bb41c7ccd911410ad626187250e5e2c941a985e90b9904063208a91012a00541e18a3107922a541e283c7007a0e8c1f7833f02022a2c3798941132211b46f441018db204046f241f9951e025406d8015078628c41e48a95078a0f1c01e83a30fae) (q (ReplayFast.packedGroup 6 0x24646708de310220d1c2ed8647112a220444c88c11166005c2b98ddf1a021ffc399870b151d005e00b805b019a0afc08f81810abe156c215887c89e70aa41b484f31462147c43dcde3137a26dc6c589171c3d147e2d582a906d2147c41689cb1392362c6568ba712320b4c6708347023e176c0f0451f8b560aa4301851f0a5a2a145d389df0b2e2e72279c5ab055221ec5f6882d09e61a8c296487b8902272a351cde317f6341a296c6050c0e0aa41b4851f137a26dc6c58917170a0aec1a383451056015470b451f8c0a181c154836919c220442ed851f166e227458589930a5a20ac4e589c91b1624640f083468a5b0aa41b482630eca0d1439e891b1b16263228fc2a916f913f66d7805a89e7277c16485ab0a9e2a142fb8e39105a375452f423395220c0c3f487e70b0a160456f86c50daa1b9c4ef8a73151a392c5474005800a27f20c3c9c112ea194203bc5db0a3d011e0b58233042d001619f8e0f138a011c002830105ca0ea41da83691462297c4ef8e39150a01dc2b98ddf0ffe3404362870b0df6062c5478a8d0e662dc4584881080ef180c1d48a5f076a0edc1dc83a305520da4406833f09e626f44db89c11b1630745c28975105213dc2ed85dd0a5a061c15f868900b622b445a8d3700ee13f42af4689807e15242ad452d966e1a8c58544f38c060ea41da83b707720da46708de31022176c3988647166e22dc4658e4f1616053460e852d139e25d432a8d5109e6152403b855e8a5b14b441446478e763402023ce0f067e271402380048a33226c34488b30002016a03dc187057d011e1818a90800b0014023807b0903362c4c68d0080f716ac48d89bd13961464670890111f6190c4448646808f16ac023807b06d20aa46c582bb1a0e34c40c08de9076e0ee443d89b71382245c5c2897509020edc1dc82a906d2176c448487b86d20aa46c58d07131a37a469883b70772338440885db03c2225444e8d371326181443d834b123e274441487630e7921ee6c58d070bb6225447586858302085a03dcd8b06d20aa415d83b50b5601ec4e089750d0a177407986510bee180c2a7468580f627044ba89b7170a245c6c58de907520edc1dc86850d4718147158bdf0bb6368c32a468586d2362c698818105520aec6f4868880f70da46c58d3103020aa46f483a9076e0ee46708de30bb6078444a8b3711d6232c0a68d370c0a085c1a5891d123e25d44e88be0808f16ac48d89bd1396146448088fb120622245ea804719c2176c1b488111bc616ac03d864790520da4408873107520ed42d586470a5b28c452f831f0a59191e1db83b911362c2c46386848a5b1d6c2778c090ec62a3454786f50d761ef439287ff09b2122429e407b876e0ed41dc82a90c0a180c323889b1616231c45c8b37046a0d2c066807b0a59011e4de8ce10bb60da44088de3008d1a1667085db06d220446f183b905522cdc0c382350e7608ec1a580cd0092000400189490d0a1a8c35581e2808f0ea41da85ab1462297c4ef80471c722a122a7ca3113be39245424519937a153a002c369055200144de8d8b057634c40c08de9138225d44db8b85122e0edc1dc85ab1ca62a443f385190dce00942ee80f301de0d2c2c0887b0ca6227e5ef8b2690f7181443d451986d226f46c58d3103020aa415d8de9138225d44db8b85122e0edc1dc85190bb6120228cc58507520edc1dc8519166e232c585814d0c0a2f7c32945198b0a0ea41db83b905520da444986890a32194c70e8d9091270edc1dc82a906d2181434448919c561a2670e8b0a800b0aa41b48ce11bc6176c0028d8b1a6237a415d898d0302227444088b31ca62a442c2805b000601144a587e70daa22a2240c1e1090100160028e530b0a2a422a7c91b19c2176c6f183b707720aa41b48d311bd207840c08481913a39341a54005800a154467085db06d220446f185ab15be011e301891b07520edc1dc82a91ca2393c59b8de9046a23ec1a58c1b019a005e2a480470ab500164e5891b19c2176c1b488111bc60edc1dc85ab0552001472986431052005c1a58235166e227458588f113261d8c10b873d02e62edc4c6401790520ea41db83b507720aa41b481e1120223ec44489490902061c39d823b0a9e033400080030d12302445488cf1126237c0dc80168d1300d445288a911221aac00b454f918a231c44888db1136302400b81710371120659b889d1102236447a8b0b1326231c6048763019a0a3439e800103161a240dc81e283c30aa46f482bb1102010446380cc800b394c4e5891b19c2176c1b488111bc60edc154864303c20d2c11a889d110223c410b8001000a153a0f0c3b7076a0ee402480cd118a231c44888db113e226c44080051812061c6f4823b03722404444801783c6078424080169c9f272c4b888cb1c9e2c2a729c7e9152139464e58971118e230444d88c90c0a393e5ef814d0ca93936478821696fb37a411a8b7d11f5392e6028c2d17ce02143bc803c9c93165c6f94e478fae2aca722c70b0ffd390e3098c1f181113de32888290c9e050427b841d084234dc12688c9073e03ac0a64e2b8c0a38aa720c6f717cd38fe33f867d10f138f638187be80f7011c03d4e3b82f608b25cec90913920b4c416806b173938e619a85971c6f241c043856b05ba18ac71ac3cb007938ce53883a5148538c60438c058b2a) (ReplayFast.packedGroup 6 0x1aa434ec86b101214ec38184ab0d3a110c3de87c70eb60a74018815d0cf219dc2e885f719923382455ce0f1461223e2998c408f43161c2be8aa08d530c045488a730b0e1fa2258cd750961146629c8678896337f4548447f853a1f0a141c05713f906e636c8a0282e705b40c84057920208cc46681b9151e015c1b488090552190414189c91c362f2c680818b0dba1ccc40889bd136e348c6c589170d1e0afc1a2834702e619f40918041161d0a0e1b4880905522e9c48c8ce110221e543d083470e6a077e078801680af2a3c0dc847f104e0da440482a91a02062c36e8733102236044de89bf136e0a0c6918d8b19f62e143478e19057e077c5ef84cd11962cdc02b8e3e88ff392c54741e58602277a0dcc36910122a3c0dc882d13922e9c44741b9951e393440489b7170a20a43b1875d1c960c041db83b507720da46808733137a348c36e818b0d1e19f43e68e191b160aa415f89b7125e245c4df8cfb161606e445789430d5222ac26984b08373348c36e818b0d1e19f433f8e191b160aa415f88e5161622944878e3f11b6015c0dc8519004e0a0c21e87a508fe0792726c80906d2223e44788109c97268468047a18c22183c1b48809055233843ca85af0bae17641a38b37123e2c2c4e88e1a83bf1e740ef87a09bbf22746ef48cd919a2a3a724c9b7125e16d2723c91f138522ae06480c500b5111e243842f088d185e45586169c7310cc284846e920335d44804e358dca340a480c90113f938a63128e1f8c4200f270ec18b03cd386e40483b71c2f1d944154e0f93be37a60af831d0839376e0af859119493756263899683d307a40f3825b0519240646689009b07178c30c8672919b2334548490195a224045694d1382ae107a65cc5911be52df618182fb14d924061818e010fb62b02476c58d162d23361818990918b15d422888938d5a1f342ac487b8bba0db4409479586d61e4e39b88108d472fd43998cb916e11a2663f82dc8d0b0f3471a42338466285a296c43109b6111a28fc90f166e06260c48d6e8467000c54a41e1830e338208fcd8b0575000e0018a8880f71ccc7234003800627f2002cba71211000e6ed8233000a000c03d8867023e20244628a5f150e0bec6ea887b105a2fb428f85f70a9d047e1808809118a297c08f8dd5105901ee03d81e10c0617dc40488c5150e153c174887b0a3d07861b48809105a27245d3868480f72024462807b023e20b20c0cbfb19c1047e180880905521a8c462852c80f70c0415486a306d2272c4e48d8b174e24645ba8de919c20d1c1a281810bb6047a001c3a914be0ed443380030bee180c03d854e81db2fec15d407b90120aa418086a30bfa0da403d8ce1137a26dc6c5891716ea0aec6f4889280f7202415483010d46209c30285db0c8a24045474003876a07847148d13101226dc5c28829137a30746c580ed004601ec1db83b507720e8c5188a8f13be1d8c3ae88cb110622bc49f8deb00b62a142a480030aea1a22076cd13138225d440489b7170a20a41b489bd1b16245c6918d83101220a41d483b7076a0ee41d18a31151e277c3b188cb113623b448788cd1bd62a145be8cb5004a03b432987950f261f5c545818b1add360e2ee85db1b861d8c5474d1386d22024342c8110903223c54741e18602120440482a906021a8c1db836919c220442ed85d3151e1cdc6e1889d0ec623c441489cb1392362c48c8b7503c21a12227c767089e344c60449019196370c6c182830e6e240467d87a0912706044494de3913a062c6efc9930e7903b601182a901e603b434282be9bb735d41194daf8e4a207c2e34da38b262c5a6c8c92f12d9360e18088d91bd22cda6a8c3611bb50d961d4882c80f70aa41b2807a97c32f842e3423384662a22685c30313f908ce11989fc899717542654c73875216f61b082b4899703142db44598b6e132c2de400380b6000c01f84590ac112c625885bc97c304dc2e64b7d99aa386a0a6c14d11362332593c1cd0d8525a6256872492cf071c16d49338d762a721b3c2a906cd1a16342834a923b1bc45f3436786ce342a46fc4d7166d2366154836718e500160028a16919f0dac40882350689232e1dc83b7161522e639d8968869320b41db83b91026203c3278e2b06d6134459c42b1868a0d2415880cc915301ac2b546a9937a26dc49785b70b6a03241a184f91b06252a27bc36302960fea002ca9513fa22a40028e0f05d20c0c18084f715120cfc4e288c5146a2ab44f188cb056e22e227bca8911520c0417d830305d20b940028e0f076e0ee41d182a9067e27144068a91056e33844de89b7138230745c28975150e17f44148a3114be277c27b85730ffe0b740358087150a15146ef856112961bec3548a8c919717dc7248d6c915327f45448005067e383c4e288a8918b174c2fe88b999c222d6613882c915322a454385d319c2120624089bc91532a1c54885d30bfa33844db8b850fd21f9c414858115be1b1436a875b126629ca002c0051529180609486011615224633d86cd0d21078609081e09113098410b4005800a2a222efcd8b1235005e2ef888112cd0016707800513fa0cfc4e28016823f227408f487b85520da443d44f38b0a304a08fc1e111e200cc10b40178b560aa41b4823309e60b9417482fb060228c452f89df1c722a143018bed139627246c58c1d174e))))) (q (q (q (ReplayFast.packedGroup 6 0x3c561e78c64987b1dd461e4f138ed220c41328f0e97af0b545eb81e6814f0a9c0534f11999a20aa787c67b0d5d38061848e009e1b10cc2384ed18a8a182c637479f85023b4239bc737050a1e7a785c5f710793c262568f0480df01bc30a855a9e0f0c6c6b44f058e621c92781c80506c6204227ac4f509fe1e72780c4c50b8d2bfe3798afe83f70b8c0fd82dc9dff03841ad4ef78e663bdc3464efd9d060fea77dc0e10b993be6655882a9def26144df880e9deb0ba44b24ef392c224245a44ef1818202fc0258098910712a444184aa9ddf11d421987249ddb0a7c3df4eeb87322c9270bc2df1d0a0b7260dc22b0e590e261c3838900612cae1ed8787108d224e12e8e168abf2dcc60d88930ab2157c3b387cd0a8e1524595489396e6306c4494ee98d161cf2682c57d1a093b9e27581110061381e2a58e068d2303fc07244cf9a46362c267869098fb1be428dc1c30d7903d639c8c7c80ef01dc32786510a3603d459c4ee588be1b02771c6371dc30f4c4204edf909e3b763c583d1107d3b6e430829f0f8d190e32187e89db320ac5e5811d04be2c2a6a2ca6f14b235145204ed78a7621ac33c4ed58d16133a769c2a705ce0b42768c2851671049617481249d9f201c30588289d9b136c2634ecb848a08b2764c107083d3b1e1b988189d8b061415582bc9d870c8c760c70d0ffd06060c08b749c1f1e0c7074ebf909620fa75ec76d0e493aee09980929d731be45f84eb78c5e15aa732c61d1cc93ad60438df30ae216542384eb386c20aa44b24eb18c2220b2757c08f05c5243e1e7890e9d4f15147534ead84fe1f02755c4390cfa1a42754c1a9041d3a9e305855a9d4b050445d4ea3900e182c4164ea19096210274fc5450bf2156a74ec4c30ee21c9274dc6e10fc93a662e38e978a261c9274ac7850c62211a08ec11b023a20b2749c77f0d853a4616c85709d1f09bc1524e6f83a209ec7374e8d908e1ea44204e8b863a021c5f94e89810e16445ed4e8787b2211a742c27903a13a0e5d389289d0321641e7883e84b7099412d4e7f82de05a415c425b84b60fe273ec03f165939ee29287a2846f0dbc15c823707f139e637c86bc9cef200c4cc4e7591a60642739c4fb0d5939c64948ba7133139be13987269cdb09f41f54b4f84522d3a659c8070c1632ca735c37307f139a615382e7075a01d41694e678c4e399642b883c98e30b9c1d28c709cc726f44094e61905a2f2c30b4e5f84520d7272ec58f0ad539164338e449cb703b44084e59839e1af272bc1cf0d85049e1de82d3024e20b270cc7391c32134c407479386f21e4a72ac3bd00da0b4a490c5fd100e20b42db83a301860d5a472c59d11c90df6440892106f9339606f8ce49ca70e141aa4e2386fe0d521d3c3a71c45366e40483b91b353946426883c9c9f16542b54cb58bf232d2726c1c107960b82725c3bb1b9a20aa707c2290e4d37f613a872e9bd30ebc1684cf7901233da6c0c801133135c63138b40999f19f433f887692fb0a1c4be4cc98d761b043c181ce998b062c36e82870a4224ac1fc4c418e821c925fac6fb08dd2f7e1b98657198a20625b8c3c910aa2102595c6b100de37ba4cfc949136d266e09985c892af04d41f149458f0e20fa4a1c74b0e9200c24a0c9570d6124fe38584aa926b114c22a8b0e91eb34543e948cd8a7612a2441c42f08e91a8e29d867887830d5c123835c824b0a9c363867b120a25940d7897f06e62dcc59486af05aa0b4409283c08c8b0d8c4bb452786e60bec0c585208a3f149c28f89468a43348c6c5868f099f1f3c15c44cd8262058223cc3d906a90d3e402834f149d10262e485cf022213740184239830a2caa094c3790e76204207ec8010e6619ec363875d081220ac4148129128608e435689351282262c65484d317b22e9c4cf8b7110221e7407e823d112a2f7c69b42398eba2004204882b128620a4363867b0e6608e44cf899d1a462e9c5b8868d101e204426980fd047a11e211cc8010eba102441484fb047220ac4a181290d8e19ec399879d1a6e220c4a2893f099a1a344c289bf101e133c3228526899b13ec21284cd08ae180c29344098eba1b1c33d88010e66272c4e489cd1a4632a45d38cfb16e21a345fa86a3101e20443cf823d02d2134c12d80fd166e227447a88d5051221d40c742398eba1b1c33d88010e6608e441489cb139a348c67d84090d1908e611c875d0d8e19ec4008733133e26744cd8d23174e2e145b8868d101e2044415823d087603f44a18479966e233211cc75d0d8e19ec40087330f3a1e7c29084790d1a25fc4c28b85137e20ac40788111286233407e8239166d250e3ae86c70e66099412e8bf5199e1e7a487c85b17a524060998090919b13ec0948b0a9197015415682ba91570dcc17e8d8b1a460b0415c805900aa1f3c155868f0d221ce439d843916591aa6384801b094d12c646584b08d3b166c4ef44b18962380c54844b195161a741418233067e12c440688ab073621ac1da83a30d52008446648e582be0302466c39b1462277c18e815f08420304126810d073d1aa61418233067e20341cd886b0a7628c44ef831d02be108433c824d02220e7a307c60f18111a7619f84b1101a22ac1cd86a901360074141869d046522ae45588cb8ae635c2455c3a914be12c4406828304661f8443583b5074628c44558de9003a) (ReplayFast.packedGroup 6 0x280c36a8abe86fb1b243708a04848309041be5017a02e2b143ea8ac2a02f1f6c3eb8ad6a02b0d541ab822301b200c2809c6f70eee1afe23186bea02319ec364868c99430c84650500f84a20692806c2fd1195402e319803c812f159c04b500985e61f9a803c6730cee138c29f500584aa094c16350039d063c0a800c5690ae216540484f5185be1b047a886bc9fff15cc57a878f0fc629a43f482ff0fca2bcc3ef8ae09ffb35f43ce4ffb8a1a3fe62e78b830b8e3fde0828d189feb012c0484dbb827a36ea7f9c57518dd2ac67f98adb10062ac27f9c801100e2aba7f8c72d0e4a09dc11648b7915e22da7f7c27504593fb60d786d70d613b0619988671d813fae2848433098d3fa625e80310bca034c2e44fe78dfa1af25bcc6ff16f13f9604682e29fc7065c64e4fe18016024a7efc78b108d34660998d189fbb19cc3da86709fb709f413a87269fb31bb435e4fd781b20d6a7eac27d1fa704f401e4c33810e30ca7e8c6211eb13d263878f489f9f136427287249f9b04e401e4fcb80a2003a7e4c13d026a17227e3c86b1dd9235e57087e491a3235c468428586ea0a141fc4fc582be19da7e1c8eb11293f06230803c9f7f1dec41e4fbd8e1e1f1a7ddc01b09453ee61e98fb787a200f27dac29d08453ece045800e9f6304e40284203840600727d7cb590f793eb64e488a09f570ed415782d69f5301f40074fa78fea1fbc3374fa5864635a27d1c7d9142d332e4008cca9f430c7c7cd4f9f846628427cec0fd14453e6e09d813d05b93e6612182a09f2f07046324f9599ee309c7814f93837e083a7c8c08b01ba01427c7c1cd0d7937de2c98df69f1b04f435e86bb0a1e2f927c5cf031f13309c1b24f87974e3c0a7c2cb85125e20b441485b504d213e43b54f8397ea1af27c0c4c31eff13142374f7b8ee200f27bcc70b0a761664722866f066a0ccc00e893f095210bc62c4f738e163dca7bac3d316753dce2cc84a09cef28441578a0e9bef2c5c2404c7985ce31e2660c99f101d2db609c83e28be3173c2e3810501c512063eb87d50fb215a42b58c8f0fde12047b68f7116da14247658433095617c4423813917ca3d3c01e827504de3304040801b001e05f40d382531ee933062b484330a1215ac64787f30fde1f5c3ea87d91ee600744808009041617240d284dd134b00ac2fa45f18faa1f5c2b4856b191e12047b687ef1ee22db476584ab0a121fcc42a806b0aa235d43ec88371cee00dc0478085026600742e484bd0e4617442fa835d00560a946fb85f1134a288a2f8c7d71eee34fc2f88ce1137a3304680873314d53dde52a873314a137de6fb89bd101e20145088ec7148937de50b8d3f0be2297c660ccad1b160dcc1738df7198139de3c3803c9a33013c0714c8f90823d4441e44819aea15a43eb87d50fb2215468c8481191d346615b8e771386222c4de8ca90ad601ac2b4844d0aa2142421984c7005a00bc26f83a11eea1d6c41b87230f0e3ddc1aa803d011e021468c8a13141e275450882f1074a13da7bac8470e4e04e413a803c9cef3de47ba8733143e299c73b8aa89eeb288c5358e77155512062408d749bfb1ccc5474c8f9aea2db415b87f30fde215422687d70fb23de44de8d231952323c6808dfd1eea00f42888f5b0e5e104c1c78a17151a24147bd8f7d8d961b1c53e4f7b8cf61ac40d4820b13f93dd6654856b00d6154409c8133108e1d6c38f835d1a32288c7ba8a209a3326b415b85f114be34641d28a489bfb1e1c6fe8846991f34043ec8d7510aa2db415b8f79137a32a42268a8d191e2a3a7bcc80f1006286c7638a62991f19ec3638c8e9a4f19ec6934f439e86297a7bbcab515662adc7bac67b0d8e1ab215bc2b715113dce01e800f01223d3c4b34b6d8ad61f542e785c70266013c08285f501c613ac3928b2b16d93dc67b785cf0b8e041427185f49edf140426c85409edb0e742e785c7020a139c2fa4f6b810a15aa7b4c1c105b505960b28167020e006c05e4f67845235ea7b2c10d07413d8e191835d02f607427b0c13b1e8d3d7e1ef89449ebb18d45dc4f5b8c6a3d6623085689eaf11d47aac4a7095213842244f5390a62f4c2c786230ad620f42b48f51827212e27a7c3e11e9b0f7c01e4f4b8036084a7a4c01b04213d1e13d803c9e5f023c2b545f1950a15ac0478a3089630acc258405783ae015a141c8250505000e15980028bdf17bc01685f08963075c2584cc585f6331202bc82500ad0a0e1598282919f20144674003904a000a6b1c8091ac50d9640483649d670bec759487b900a21ea3cac8050f29132e40584ca9857144c6154f0d900a3cba45cc6cd117131f63bc8c7c8c1f201c3074b1d90122c726b2c8091ac9393618d8e4c9c7709cc71d4ecb8a123c320bcc1791d95240602789009e8b142c3974f439a0227f45248a8f05f62682621cc4300793aee0278eba9e8329043ea8a3e9e7f0ed46b04cc185ce330279ec5fd0ba6193a79dc2b905820ab402d4f3987b20b6a79bc087062e0b7a79ac80506d2396a799c88718413cc63028c089e5f0da44084f2d875e3b4a795c17903453ca611587269e4f06f416d4f258012019a642c3a51909049639981249e4717141ab425d87f60ffc12e828a9e431dbc42c8f1f879220fa78ec71109553c6e2c28c809e33003422442d5854e0b5278bc3cf1e0d05a633f81690d1d)) (q (ReplayFast.packedGroup 6 0x239a8a7c9c5102545364e2881321be296c5088d811489452e3f39149861227f26a3c1af1a8d451e40990df142226645225145a1be44b45085143810600f28a0c2e5017d44fe30c85c6a1f71eec21047a1a1f61e842bf8a74a27b29541418a22a1cf013c0074e339c66296a851ca53075229a22e5c13b0b952b668518ad88b9704cc2e55085a10a1c9a643cc8719ee29648738a4e9d33130c74c513b844e05f289cc24d073d44de261861b0b8d44d61a28121019944ce54e8c9313d108ee3d1823b0f3944c6548912f950a15fc4ef4889869622241a35105900a441288ac03d01ae4452896c373148938160818e04a25728bc6378a3a9fe72a345428a891fe629ca764c10d1d9144a606b800e831f41340c75123a24628c2893c2af147d449685b8a908097012c0074b6398b20e745b185c6a2470e9452f51218e4a09dc396511f84e61b0a88ec2ed060a275a88ad1150061446e5298b1d1475446657187e696c73164224839d005a00bc5b15117832605f27bbc0370f19206640c8813100a3dda88ac78722270874393511181ba003a77bca5715862b5c5658ef715a1443e3998f0ca17f070416d82e3064242fa886c0fd14d5442e7868a1ca21329141d78a2aa20f055c76b510586d20d2a881c2270e4d4406110872c96c717345b180091fe143fe06980dd21fe00c275ecd730fcd321e5388a6114ca42d4643452d8a5a3af438c50ff9c4a003a73bcd3f1ced071e16d800f038e00f287ec3b5146143ee4f0857b13b92b8e5718af1141d43e652c83b5148143de52c83a914dd436e0c58a26a1630a5c3e150af95ae282c52082f721b5371685890af08621cb47ed8b0706a6173c09e8dc4a1eb28e41768a1ea1e7088c39650f18c5a43b425c883ca1df2a8c5138a41014e27ba876c62d0ad142be857869918b143ae7ed82230e4e1cb4261878ca1631a6485850e98b7e1c94289878ca1cf34ac5254bb3976600f2869c00b098a434a872c5e50061438e5248a950506285a86ec9b7170a1f944158ad8a1af00e486b50b384fa20f2202cadf0fca42ca201c403080a19da7e2c85b1f8942c685790dd0b7e42c409e8c59001a30ac01e50dda1ba42ba870c139026a3f2a86fc36906c6284a77bc8050cf63bda86ec39d18b2002c86950db959a2b5c6058a0aa1b329444738a66a0af09f482b50d780760fb2869d0d30b9d43563f28ac2a1a7041409a80e2a1a328e417c89e6a19f00f42858efa9cff39fc0ec50cd855241ba865c5710ad2165c48050b394ae2b648598a08a19329cc2bd8a84a18f15ec539444589b610c422250c585520d841a350c380760f8a860c62b007942fe02780929caf1bf472b4af195e228fc1738a6c95e32b8c57850bd90c21f0a4c2c68d130a29244df8f02892f125c270844aa177299c1b98a1e8333066412b50afa15e3f247ed803c844b08940be50b987ba00f285bd0270fcd42d64e2880914b142ce02b8a24a16309f439250af89861c947ea85c6a15b142c74b457595d229fc5508575157142ae1548c0ea15312642438568a14f2b6c5518603157542868508a9aa14b2b5454f8603156d428e5508603157142863018ab2a13f2a144ef85791511427658c8a5ea13700c425e8c4ca1331c9c3a1801907123f5a84bc13902660d7284ac133009e0262849c02d005e0e7a848c86b1f89423e0cf8327058d14664358518a11b13842738678a1170a4c844c3cb0841421e14f86f9042142163e187bd04d6090c38282a0a10710fc252908189b210d283fc1951f25311629d8c44a0fb1aec36186f3039d41ee3bf891ca0f3066c1634f099e1216d283bc6f30d7936e60628db8a0eb09e40e75073873a1292833c3e10c52211a631c1cd05c6419c2b38c62a0e30b64361506f86d23c34723ce47068d3afe3be8ebea0db0f8401e506b8526082235fc7890d7d2de60e28b7885c3020c1704e798eea39e2834c46b001d419e7578fe52066419682e800e9d5f0f84757506386e60fea830cf470d81417e1e683cb1c5d417623586c2a0b70f0c1ab5059838a0c6c37c8f511e0d415e13787c29fab144c7ea4f0589823c1282ac6c320a71e0c3c0803ca0a31f143de824f0541413e28b87c4a09b234c44c504b8c6e023c35c8570a09313147f85047862a35a2822c77b1e8d12ce259851509c210d20b1c39302c5410e31a903ca083239c1a385d11c5940961b184f7204a24a281fc211041e092c152503d8f0a211a81dc3151ed140e65d38dc8a06f1af40e68c42a06b07341ef82daa0671e243c5803c9fd3187c7f450318ee640be14a87c0a05b09b41514e7d87a620fa59fcd43107e1dec01e48d187260e44018425b8b92171c06c8b3e83b30dcc12d83f9057208dc0ec81b711a20642355c801075e1aac3408e7c91bf0dcc400892b137a272c73583fb10ea266411d8ed901ee237a815ccad12961a044c7502992f238ea5f1c3f917c60ae25b7c38d16dd409e81389db05e6275a813c30b05f228b2266c679099a19ba73ec37305ce0a9c41589cb139227446c58cad174e222c16882d313322c6411b82bb1cfe03ec26b8e7c9afb320c6be8f02a04b2e9c5c04bb7930619ec5db4227844e00f2811c3a51da540863dc8672a03f0e0c1c08030a03b1bc4621501b87860b6a3b5c82b17961daa80cc7710ee600f27bdc7250e5a09dc7bd4b818b5626b45c0437d86fa) (q (ReplayFast.packedGroup 6 0x3642e74f2b8bee229c34e87e1070e37124a3c5391e550e1e1c3829b128d46ce86487e4928f088c0cd82568287251c0a151b181c243745da835d0c5e46be114803ca35b362c46f4b098ece1154356469d8d3a2a42294c31305b5050e58585290286194a1bac8b916120dd20ccc221033146ae2629124a3533a2c50851a7a03e405271bc4bd0a6e13b234ec8a7151627f4700869d0d8a297c66c82e505ee0c3451889df0fca15cc71b8adea34b21ec6e1469d914e1c6429d91a319b20b941848303061a297c50b89df0d3a21ac468815f1dae108c14e8d848a5b00642964b4396de2d0a8d1c743080a3caa1bac73b06ea37820e3c31308c2117434281c6835b06b43b48f0ea023088c0184f2b8e8612f42f084ec89a72e9c5ec87392022134c69445559686096a22bc2451e5510ae27d85550856115a8d0c86b02be31128cfc53b0b1a19ba26ac76709a946761e18354a3371174007458793be161c53951998d0a0b728cbc86b0ae643a4339866f02ba465629c8030a3270c2418589d2a31f16043f248a7914e2a420e3c9af038d3bde2e781051285269603f800e914f1f7c4d24007800e229a4d2cef7134a463c38490e2891f15c4247856aa31f3bdc362918f0fca160486491918c3245fa8c7c6c5230b458c3f3517f8ae615a46f9856b1d96269c2e385cf0bca34628b1ca1705da28c28b0c0d70b91457e1b482a906891a5e181830d13a9126e34b849a9def1a5477b4381870209241aa514190da108a326c64d1331433e8678b5ea1d718c47df4ef78fb63bda791c3d707aa00f277bc9a51dee42b47918fdb1fa53c8e8569161098a16fc25e915f1e453bde4d2840522823bdc34d878d001d3bde07090dd16be173c8758fdb097a130c0188ef70079450626284350e4a14448b0478d983608ac0be84c30e4e09ec3c6512588ba10d2874cd850b0143960af8670a1bb03845af83c106ae173c6c2811109ba17d286ac3c108120d5a77dc675093a19ca4d2c9a515213bde09c8ef6934b1f7c4d24ef7821e01424d2c7050d8a26926e2cd8504b519267ed86489b0b17848724b638b2242425a3cfdb16192c4e7658570961b1dcc7b34a4d878a45fa4d2c9fd1b0a1f9a437c37910251a663b48d36851b34dc479828c8bd300bc4d2452d88fe00c224ccacd14162b5c53784978612302a202c49b080a3bec27390e8880b126c5268dc51bce1012223c03d01be173a202c49b1df6111c273869908961bfc37b85e3092e2d8c21785e9149a10c42e78d190016038c5cc86c50809125e77d84471686464477d84471686126c3789184888f126c5268efb09ce17446e28699088e464c5b1800b0862173c0828d1901c600c40958b99160e2cbc296875b048e090c362849708963db454984990dfe19dc4e290e310de2e6c20c82e5065244c454a918f21aa1f9c3998a3f14ae34a41da90dc893729346e2849b16262d1c24d8b13149a3bec273869908922c341ce85cf0bd2002c77b916296273bec526849b1b8a2c4c34c839d1df6139c2248a4d0936173c2f4800b1dee038c01c91610d320e7477d84e70892293424d85cf001617a477b80e3025600dc68c8b43001a37145838b2f0f5a091c8924ef78d320e7477d849b21e62d0a24dc699149a371424d919511463db224dc6991df6139c224800b0896126c24c8497073a111c52685d11b8a10dc3628f6d0b9e17948ca918b23263464071812b0cee215c77b87e50fce450489851959df6139c34c8449149a3db42f2839d0b9e002c2258499092e464c0718039025619dc4e39160a3273bec2738699149a3db42f2803123230e748794b87970e38ca8c7c7e515a14636544852514e5462e5e9866121d9461622290f2a2e327f40d78a30a2c7038c01c9160982f19ec60b50e98dde1bec2254b0d8e024632526d18b1df616fc8c78a4d0c5a18ac58686fb22c12c36526862b0c5a462c8c78efb0b7e139c22586ef22c10d6680f8358949b293431986311df616fc8b84a4da31e462c77d84e7161a458c526844b0df643a28b1cefb0b7e44848c24b0da31e462c77d85bf0dde458c5868724a2c7462c377918f1df616fc8b1518f9df6462c38084e7231b1c2c225511f84ee447a293c5271379462e77d85bf0d8a44848c29187231110163ee8404a24b3fc401586c5138e1db43ed87dd083e112c033849909361c3c05c81d105c644928c4cadf19a1461e315862f0079461630d91838c3e00f28c0c35504d6106a8bfc297083d40868108670a2fb0bdc518458194e616045444efb9df610c474c4c77946231dc4ef517b942e45e60c589fca2ef2bbc8bac2f305ee27e28b9c57b14c13a665f08e9922e3448401e516f90a2350a8afd15f0b8a339c1ae8223045200c4086800f22de433a791cf2322c1457e8af85cca2df04ec02850b18efa2164858516d807a037c1ae452d8dee14b28b5c2e9002601c45eb51658a1e144c361515d844a072401e50dba1b6282a334c86b0cd114b637c852c9df72d8c8ae8efb22c90896112803ca2d329ec2bd8a9ca2cf1dbc84d51659836003a8b1c61b22c31c94890878ca2bf0d44396515d8d320e728adce3b0e4d293601d8a4ca2b303f45285157839a0b6a8aacabf140a29a44c18a20a2a7001447351519406299c3228a389d6727f452f8a170e663aca6f2cde51509228e42988a296c71a645b14f899f12) (ReplayFast.packedGroup 6 0x1f943f3857322620b9400d8f4d0cce19b478085c708ea0e747dd4f4da1523d3477850a9825e04e405f4493893a1c4c38a80dd0d8a42a42c691ab226e43b45f2803d092609bc1ef87e7216e0b9457191c5032a08228f2c49d16561c4c06e91e50f0e1b143f28e8d15be347424751e7864e065416351e5893a2cac8f24b4d897a2d328f2c87301ba3ee442351e387a600f28edc2990831433609682dca1630f4489b803c9f7715cc7dd91309657127406e878509862cac64c8996a10b20148664c9989d6171a595c4c301ba1e14392449d893a2a42574d1db15951c862288d470e423fb224ec49d0e06037436287db165618b430e8ae90fc92cae24e8c9901ba1dbc39f8b2b23721c9c74e822b007a38de1ee90dd001d326606e91e50c3a127438186330c62478c23fc76f0e7e326471b87272206421423f90b10459479606e91e3172531de546917118ed478e24e870301ba1b1442b918ea2bf20148af51e18e823f6a8efc77d107d3bd615783691de9477600c8e9c893b127454851db9a8e28fa60ac363100a2e9c48c8f03182a0d128ecc3a310852636181898c967f0f6459f51d7930627f28eaca8d150a305c53951cb87be20fa8b3c57315be43b43168c8f0ad544de3168139026a173c2478b129f6f0cc42104e9987b6399666d800e979b03345e6828a81c744a40714e37972618c429e4c99805a00bc8b3452d898a3a6224ec49d0e1e037464c884b0d8a463c3b7861d1079127606e849d0ede216429690eb1f6e20fa24ec49d0d8a3af264cc7e1093b03743b786c51cca12743d885bf1b692c7e4028a488b7f18b441e449d9cca03743b786c523ae2164296913719321272296c3d30c66210a24ec0dd1cca475c20285bf0e3238dc468849d0a5a0074790802b20921dbc58f87268a5b00ac194806302b2476224ed1d7080a16fc38c8e3701ba2164732876f0d8a14b4245849d21da36d258fcfef163d3a362c287e4963f0374746883f1b662ddc3dc91ca8b832a2c8ea8a5e8b7f399406e87dd0ede475c2f488590b821c9c39285bf10862c7c7f751d990b225ac163841d03462c7e1e991368b830f2442185c1163d475e73286c5231e297c545870f23ab38044fe51d38102003a8e5c5a509454716316800f0102123a732c0dd0ede3992655c6c52389037606e8a908b0b277c2c28a8881bb03748e586c5142e32ac3f351a386161f9a6c1c4c3007932ae18289de96ab28742c289d492c7088c77f48a793d613cc55b40dd81ba2a421c3ccab12c503763628d11114e037438a871323462d546c186c51b6a229c06e87150e262d5400d91cb0d8a1f9c1c39162a3a303840074d838662006c2f1886302be166c77d8d830c36187c778908b00792d565aa8a90a38708a41ad4b55a39603743628b552386472c5a2ca17168a297a5aac6c516a9473e53482ff1441473616d9118a3971f748d151c98b360cb4031815b0dd5468e8d18a94870f37cc0438ca502620e1a8e3c0fd156d471618287e6a0d700f40ddc1bb20d52d565358b551445470e5108b5514d146968cb8a8aa3472a344538a8b01ba465e54780fd152545fe54f80fd154543a6022805aa1831cc45a340dd81ba2a52710c743237932fe09e8e2090f73f5c06c827506ad1a7680f83c5083d181e193819b0411037654880dd0d3a181c38786c5231e1b143a087dd0c36187c3f3803d05ca458c7ed8f688c0f037434e86c50e1e181c8c747ab86363c9c4d7800e8f530d8417f83f88d33293c1548a1c8c0f1d042f1885f0d32208c74e85c9020600c41238b330f561dcc33a8391825600f21c3ce4d2181037654888a70fc2229c5458a8d0d3a1c3c362918f070e0374453869d0e1e1b1434c844b10f619ec01587450536181c4e58ca90fca46cc2b985870c3245fc65f8a31237e40243d4839114bd181e85a882d0746181c5248e8986ca297a303c29b0c0d21ee8d986191d111ece14f832710d6234420d46998a72468a303c327072221ac20d43878d3a1c3c3628387231e1b1430c91b2870f1a741c387b28bb7176c39c8d2881bb037454843878e8a0e1a302c8010c0a181c43d91a5112a1a64415436b8e760dac6f04e898fca46cc2c08587232e3a244a3ca312012297a3d9c70f0d8a1f948d985730b0243a489f8ecb0ad1037606e80190e8a1ecc3d8869d0e1e1b142fb918f1b0a19d407f85c881bb037420285f70d3a1c3c36287e50ae616042c390e92042251c0ad8030a32304a444a51379d3a44dc01e5049801a412289bc77322053896435896a997f131421a8cbf1899037606e86c50d3a3266387918e81bb326406e47a98326088412b40dd8bee3c0436280dd001e1f9471285730f521eac33740dd8b9244dc06e803d2032444a64cc8a70ba232643f04f2b8662057c2114c999e5617dc34e870f0d8a32644db8b850fca46cc2b98a490b0e464451888a10eb638948df91c1898a25e28dfc00f010215aa64cc6c50d3a1c3c79590b51526066c14d802b0bee32648df8257098a087474e89c70b9e313401e87ab0256344433b51bf83360a6c85a85f71932095c110821d001e46fc2e784c31d9600f43f291b30ae6022c2b751bf81ba3a7401e4f2b8bee1a7438786c51e561d146e2918ea37b12f460d51bb821e00c2795c6c50d3a1c3c795918e9f6343747d8803ca373131474e8b47088d46de08782c6a36b)))) (q (q (ReplayFast.packedGroup 6 0x437c33d86c716360aa42f18011137a27044e18bd31a46362c4a589751116427c4ef8bc30a8e152417e82b511b2052c0c6818510f20e9c66a86010ca9365e15788f51a8d360e2c9803d026a04e458985ce9a3730943024c0f9b622a3255ecabb15662ad48e38abc8c0b2a3454a860523492f8e0458597106e2f4e2cf801b1eda3dc42554ba39296237a302c6051511047e08f88de8c0b18145464b9d85ce2e72302ca93152a1f645e98ba3138a29245458a5f142e0aa41d485c90186303c8378919123e1ce439d89c9138618141b24bd38fb2346c5448ba317a6022c43387ff0b2617242e38f771d9615c40478d191c0a0f2c6c14bd38116219c3ff8ba30fb23e8c2e485c701862a145e9859f1b2e2a4c52482a9138a0da454a8e47053e10841d18e1297a7391c14f84bd098614f43e3871d0f892e8e5448be310ce17445d187d90fe21fcc41b856b0e2a13742fa810f0216292411986eb17a52e8e5f188670ba22e8a6a2c1790e592f8e5f187d91a8a022c3ff85d115122924723833717a535163ec85d11a8a165c5448bd3149135162e88a8917472e8c5244be38fb2022c5f18d1b8666391a5f1c903053e39425e9ca93152a277c52f8a17229a3a0c6394ba395262a545428a5f0c063e22390ca4915162a1433d8720902f13ac40b4903920604440858422920700642fa881789c61f1a36bc6d71405029644585bc8117022c3ea80a48e2f3774639469b8466294a11cc28717c50296546808b0fae0292003c185000d02965e987171cee419c052808b04721c4434d8a59158a282c5208a2705d206bc52a8a6f1746351234dc08b0e221a6c5608a551a351a6e0458711151e1ccc21dca49142e27f477a8a3084732a4c545871717a602943628817151e292433d880521be1ccc73b8a1714be28c45398b1b05ce1a6c4de89850a423cd402080ef087210ec11c4817a0ce295404547fd900a285c8ea836913162e9c40b4717a0ce022c5e980a512061ff438b88a310a620f4647c3e107be2cea3fec08b216a123c2c9808d011e15a4230845d191e00f400787fd07be259a85ac08b106e1fec4208f5f1eba41b238bc717152642c654587111d672a3c7598a488e2f1b1438b8323152600465458de5150a00445244bd597aa2a3a833c0a51b613fee5ea8a8a9eef17242e38ecb21953dd601c8f769dc313ac3ac4db1a34a2a5268dd15114a123166548c1d15122a1430188c499af1ccc5248a5f23aa335c7814c838d2a00f25eac0fd15291c067fe880e89071c0452d401195122a3c5398a5f0a4a1ccc2288f03137a26fc6918d1b195233ec5e1848317ee320c0bf80111b61295642a8841107a0f447ba490390aa3122380d15914a90296546808b184a2a54549808b0e022a2c0458ee1184a42d40528bd314921c342abc9fd142e297c4c182fb075246b2052ca4901161c2c4c787d914e6029473b8557150a1c34362855f93fa28c48b88a1722f645ac4ef455790ca1c2c3868021066a057c2ce80bf0cee3bc409c90fa814b19042d58ffb150a1c3436284511fee016633d89fd142e45ec4ef82a906d20c044b28d310302191c39c88fb1206005c2af894917aa016407b855701493fee18f870b0e1a00840af859d017e0304810807f0bca019a7fbc57d13bd3fa60bb800e9df71f641194837906e15aa770c08b184a1c34728c7d91c8f08cc5244bd38fb2022a571c9bd1bc1266e87e8a48931f163c5ed88378ad23b2c38a44b58bc212d42e3472194be29cc518872113f91c8e1748a248cc344fc33087158b8e3fdc2e74713909e2102045c08b15211a6e157880506c63c0c1d28e468bc70a043b08d6a89372a34542898f14610e4601c90c283f70f7c42340e386162752045c08b093a038c3ed871481c7022c3ed808b093a037438980e3109a178c77d8e510f0a1e1c1c885c881c7022c06e86c501c6213c41b40e381ba038c3c3878501161f7424d85c903f62b8c66c41fb807a3f2409981fa8937022c06e86c5103a20da249c84f1079038e04580dd107a211c40e881b1b5e17247808b231f9212f488a910301c5081642d8c488117022c24980dd0d8a081424d87df1fd21e1c01e8ebd0d2b216c770449b8f0a130c239c6671b0a171a102cfe901ba124c34a86c501161c243ef840f0f0e00f477b849b133611cc4bd8ffb0e461a6c5e9884110b60e6c12b820503ee47327fdc5cf220244425e9c3d307c244624cdd13717a6266c76585cf0b8e04cc330c66117b5266e2b8918b13353fa606e84930d2a103c3ef808b108e3f6c06e883d10b61b1401e90672231103e3c2840e9def36147f485c6843714447fd408b8436124c24d80dd0d8a1e143c38f4d0e121a6c6da91ab091e00f4099808b011e003c2e781d30e4605f2595c5e9098a3c0477b904884373d3424e86c51b6a2cac2308f7104353d36362918e9657037441e8873216236ca333c4c312f1124e06e849d0e26124c59587150d8a459c33387850fca1f9c2b9913105ca006c8e2884104fa42a47a6815f07c5199e3338840a38b210413e906ca2cf124c41e80dca1db130c4cb4b2b892603743628837a2ce1f92333c27d226e12e47fd803c892703748f2885b1656127438a86c509261e1c41b87e50ae6199c89889470cdb00f404181fa8ccf15ac01e808f010a42da249c0dd23ca216c595849d0e2a1c4c36288470926) (ReplayFast.packedGroup 6 0x38f423f46ab86663672351c6ab1bd100460088a8c83bf1c34465401194921f5400840598b321a8a008cf850022187430d861f0bee0acc02c81de963f00744414059807a2a4c54a80590fae469202cc5ab1a020a5c4348b1f00b218040af83350b3a1c34210802107963bc202cc6870c82007c02c870d169101665398a851fee01625a4c33317a63b0258fc2970e161dcc6c441df8c8216ac0ef498590ca1c2c29d8c3883bf0aa452f8a9515260d844048f8907523e2c1b284d713922e9c48c81de80230044390c721151922f64338333053e22f431e813d178d25163eb8a9a918b1f146a487be8e4319ec6804011951a3e140088a85128a1c842fb82b314922a3c54a88090eba20a44e589c9118a2e9c53987d5163e438c31e843b13092c7e5498f0d0e6242b24c2c13d02761f541598a9321c62ef45a449458c6218cc42a803d106b0f444a2472194920acc390883491b30cd42cf8e448e430cd4433872104660a7c38688bd0c7a04f47be483585661c844338a85163e08cc14f870d117a3e8431e47218c6218cc01e83d10cab21448ef443b8b3e006c3888d1f0c7a04ec098890a88071cfc7ed401180223e12052d1e11d7d00466ba8a49087618c420182b3151e19543eb8a8f14be02945458eb30e661b1c00889852162167c488801b086e20d425384ab1dde13942a0465594be0acc86f85f71a02277c17e880516361ccc36385e3137a27044e185211b1625d4445818d1512427c4ef82fd029623641d38cd50ca9100e52484030877201415485f70b56297c54a8a8515123e241b28f8b0752174426b85dd139627244a58ba7123215246d888cf018622542e688c10a16033408a863c880718c431982b310a21dbc41f8ff908060f8c13787d7151610ec386870b0e4110ee3df87c50e623524488843a9ff33d7c01e44538a8e114c64d4fb18532067466b440d8b3614ec2064f85800e2a42601c53718053df60a9842089ab1b3426a4f73867e4092336d03b0cd9318e1ef8c62982f1b2c60b4beb8efe16fc64a8beb107a18dc7b94f798efe214c41e861d0c4e20fc09e8f7397ca1b0c01e82750e5e3f6c26f8fea9e97201c7c24bd390d62f4a23fcc7b08fd390e0708fb0990f209464344b1904a12c222ac4551c85178e36385e29e870f148c04f35806e42fa631c78b18c53c4e4338f7889033d4c2404ef59e863e8a773c6c91e25015e1598056835b1b340d64b9f900e2e7a6fbcf531bed3b363168ff89d970aa479a4e998f0e3a6234ac6290d29181e14c86069d530aa48824e13a1a63c026d8c8052155356618d908a986716546194d458a763dca5c3c1cd1c5d2bc619f8b86910b0fbc44247a185662bc2348c7e30f4104ae0958690886310c47664d1b84aa3b9a66bc3311e9532be3af8b0a99072bd45114c7b8e7e3a7263cc0411111267e4cf9146800f1f540034c53a26628ea60cca8514be277c2af8a30912f1f1c44b853c800f1f5c0034be3907a2104875877d1b052f567a38210918b1d7436888c4969327145468a95142e28c4547899b13be1d740538caf10552c7e54a8a89142e28c44cd89df124632bc053498f8b3a232a197c59d065e1ffa465c3370ffd221630282f113a91ff68908d448aaf0e4442344f7821604fa201d1231462297c4ef82f115122a1452f8a3113be13dc5e8855e800f001c549432b8fb2289a003ca8b151a100c003832b1ea6465c54a44038656155c2018abf158229547fd44039492100c546460190d2167419a87fe8807001c2ab832b08063df44348a8f01fa1ccc54a88a3107a0f443ad8c830a1a171c2e887d90ff9100e00385570656022c5ea88690b321ffc451869507a2100c297803c8abf0abc1788c7a8aaf0cac003808b14922a345458a8f232e297c40286c70cf61ccc54a836310a620f4408875b137a26fc66b8d23195233ec2cc868d0d5a1e7421b844d0a2e1282195c007119621945468a8b0aae0c7c7bc832b06660cd473b8a7318a6157c4c78a848aaf2a2c52482e514be3064300856b00d61f647d18f5305522a541d4855711be0c8c6568c79146118065248a8b17c62a145248c1914be0d8c40282e510ca19045189123055e2c7c300853b0cde17444424b1f951629241978337163d22164ef8b49110a242260cca8b0c8216642c7859d0c022f8e18c8323163f155c58f46018b561802465ca49000e022c43287ff0b1e232c612859d0b32007c32085ab0fb22f4c5468a8b0fb215cc02ccc53100a29cc5428a9508a201625e9c29f0422084c0bb900f034a108c1298c18961319ec484890d195a25842f389cb0a8e15245848bf71ab22c42465c8cb000d2c7e6128a949197022c43287ff0b3a163c2cc87d91f4630946808a8d003e297c4ef8a73150a2a5417e84510d96155c1d488df195222ac5fb817f1d51181617382eb13b518064028a8d1516297c4ef9123146229cc542867b06c60abc17886cb169224245ec8ba7123203d447381df919e077c1a344299516285c54789a113f9001e3028a551aea1f6468d8007151a02965248a8b1512297c50b8a8f1d66201458d8323066e270c89180a513bd001e54686010aa2346c2d58a491516297c50b8a8f1d66437c40287330cf61b1c58d82a917c626f44ef8d231b16252c17e88cb17861a3421480068c032a245468b1f1a36022c5248a8b150a297c50b8a8f1d66)) (q (ReplayFast.packedGroup 6 0x120477b85c90746088c3a285d115260d6c3938a9506be1d6c74c4e6d864632c212dc02f0bc2096a58fc8690b321aac3008b1e97ab2f544f74d499cda35241f54f778c3e120236bcc550dae29e25a4c8650e1a2d244c7801e8daf1b5c55f4f1186be20044168c271bc13a664008f109b830a84121824d06a9360e12981a49a9309bc3e24cd59356106a63bc33502be335261cc22312861cb25f1cd4915392f564f489eb01fa279a5b8cc3914d1289e08e83fa90f70a9c173840e89030ef406f90dd19ce003a1dec03700723a62112c3bd044a18b40038b710faa1f642408a2710a22f8c87888408b7f0f2442044818c5a1f542408bd50fe216fc42083db07b212e443d8d8297ab00e471b4a2780723aca43dc50d211508961de887b044a1f64513859320ce3b047234a278fb20ef411280070c5e18ac43d90671c8e219c1998ec1053e1c342cb88c5003e2f5245aca211452289c7ce8a1e8c930bac2274409805a00ac3ac438184f61cba112c7d5116a21ec1de84090b26089446c8f770ad63d6463b89011f16435400483c7012108961de84090faa3fb443d83810c5618bc6e087d90fae00f41e282291ece469c7a3802f097a069c396822509d246ac00743818b2615a42b5846108ba3e2c11590970fb21f5c01e83c50c923d9c1c081a719393e2e007804b23620f1472144098faa3fb445a887b077a1f5c83384091eef18ac317803d078a2c326e0c62f0c5646c43b9c3c5007910261de8f770bd23e2c6e0800d04561dcc7be81a708e205f486581d30812470a6e0cdc10e8646e40074dc1877a37047bb4fed802a21ea7c5d1b101c20f1c1e28bb5007937062fa8c1b81b2173c5abc4c5001d22d643d83c3077a0c7c5f9808f05b622d4315803d1e8e3d9a45ac87b078622d418f82db234e00bc25e825b09d6306c73748b5877a21ec18f8bf3011e0f0c4d78dc119623c9c01e800f097e119c2e785c701b21f542fa84e712f521ee1de887b000e17dc3ea88b51f4618bc8338a93138a3e2c4e48b5715293e2e4e28ba7123242743988a4915e2457c10a90190e4d22d63ec887b116a391a24dc087064a126a45ac7d51f460ef443d80070c5e18ac2fb8323007a070416d83a3007a2a5454988b51fb50a5614a8eef8382084224dc49b1bd521ee7f69067077a1f547d187d90fae42ac549887b0bee18ac3178f8b1dde00f2855d0670fb21f541de887b230e0f5458650998f8e1ef413882a09fdb2a543ec8feca117432c2e7506f852a08427f6cfed20ce1f541de8fa310f617dc315862f1f17297c5188a93007a0ebc5a388b58e6222d243dc87b1f153fb683383bd064632c43ea87d91b823e2e7be8eb3007937061918cb1230d36760bf820c9a8f29cc2c189de8a8312a425384e10a8134ae5338a391a8e280a65bca5f13be0bc45184c7594be31d450b493b864624ea658c3d51ed131d61738c74833b067434f4c778ad215ac21989010b9d1e363ea8c0e8c931e343248c3184a2069a584c253034d243612a83a0920709545b048b9810e30c22f3c4e90895126e5f282de88a71f6450c43bd877a2a12227ccb11055103e0768812877b3e2c3f188cb1b3a1f5c2078f8b0faa1f8c465906f151a3e8c22783bd1511113e3ea8867053e1c3419988bd12063df412d85c90e8a037c5a3803c877b2a2c54989fd152a28c433d86cd05d2200430182a7077a236484f8c77121224346568bd90bce272c6ad88b9196e370426a43bd94620a9c544860310020ba4366867b1bca29cc2298451089e2c247f6849b1316179c65483bd17b227346ad88b909aa34aa837c40f0fc6232c1e1831f05b6469c016802f0e8646f484d8e6f20321c3445e8ce49f171f5c20787e311961f5483388550a92369c7c550678faa38863eb8c0e8ee708ac3b990990ee200f406f835b1c420e22812c05f00fa01423b9c77304524262807cda7201738dc01e4e7b969a00c25b0c7591dc22d82207c7d9081d0ff63688e7a85030eac14083fc8d470a9c17386a317453fee1ee88409ff30a9c4a5440f8fae103a6f4c9fd05f628c48b882a71bd13e2e5ad803d0c6621020a3c1470ca1103e3ea840e9c6f0f7471b4da79b4e03845a74e3781be339c01b86331c6e3a6626284469b4f1e1c1148e99098a1cba2a4c6311d2a130c3c28b210b9e17a477083530e55103e6d38c0f1b4e1f8c465875f0a922c8c2078f858bd23b822a4c54900791d7e1ed87871ecd15263198eb28a8f32a465682a71cd2252c2a38549126a21f4356875f11493d8e6dd83c11eca014274ec2dd1ec60b8a71ec82d10520e8c3ad8cda9747200415383af05ce2e8a6d3c7d51f46369c7c28e3d152a142c2fb87e31196477474e80d90e6217340fc835707462a4c45ac801116a42727c2ce3d0fc6232c7bec4c3236a477271ecda70faa1f8c4658f7d0c7a36ec09b813b027a07e41ae83c10b9a0e8408680511c793df63f188cb0faa3acc01e887b968e1d1400c825b03f221ea777ca7114860b9c1538373158e2b3c50690c112c93ace01b80df0b92173c26e81f90bea0d6c0878e431c7b1314115800e9b4f1f8c4658d9da2de2144875900b184935268bf8a9a99ab16747784adb900a202456d4c39a21a299a5e9c809055e369a5e3c213041e09b40ea48cb9522232c7d141878296061a5dec3df0ca9232e0088a9088ff1e1c42c82970e7e) (q (ReplayFast.packedGroup 6 0x171c2e484bd01a6006487f4f419b6620f41e988729e233c042e4847102662e0a6e5cdcb14753a0e1358726850b1e5474182849def1cc47ed4edd862e0b72763c6cf0da629f2648c29b0336084a28bc51719213ace3648e598da629e2721c29b0426094c3e04dcb95ee29a2686c41d22721082505ce031415271e3bf89c7098a11bc7498be504e632543d88726938f096c4e382751929336e81387e8999b1b9453c42578db62b0a0f6c299083207b412b4cc58f163f7c633c83d07a221ca60dc8591db930368858a4e97d3054c6864be18dbe1b844fd4bdb88be12825e8c14907f5155e3c4855697671dd410f4b5f838a40fa43dc37310f503b61b98ec7054e0b9c0764b5785a62f448314b15a2aa294a584c63117d12b5620288a30b9d146e3c1851a93571e04876490d838a0c8c485cf511ad122f626285f084b71e0c3974005800e001412d863307ba379a240c8550792325212dc00504b618c46d3803c84b700140038903121622f424080070dde096c4858007000a240c01e8005000e1e240078b151a5e3db2485c007000a240c0708bb292070f6c7ef48bd917a00f47888006917b0014003800f0cba1de67328fdf007919763c484690d75096e00281f99ef2001a002c0050cba187c003825b0dea07e431788bd027a037c01b8fa10eda339c72c465d800e001412d86f5080a197435bcc67007919760fc800704b61bd44338005080a2c3432e863d08d639944868ad5001d197620291830ef20a5c62b89730cba1a7212dc7d7000a096c0fc813d01be1f542fb8dbb234e0f041af84bd16c22f8439285d10eb62a4c54a835190023334414425b8faa0014003825b0dde240c1a884819e2200f21a8c007000a07e43ea825b0dde240c01e87d50dde240c37e91650a16144c3d38667039e1cbc4d58b6107860c7c1a88f9c84b710143eb86b683f30014003825b0dea10140fc8c67121600f20fcc007000a096c37a84050faa1f643b6823921360364240861f03f11206732848100792b5613b8c0c880b143c28986ba84b71f54003800504b610143eb86b71217037c09e8ce68d6f240c01e4405800e1f6412d800512161bbc5848903007a037c56a800f098a2f847c28725080a1adc4bd4b09800e242c377825b000a460c481ce0f0f0608a439785c51206470a485c90b04b600140038b090c7a2c3473291b120d12c2648587d9000a037c0fcc13d15aa003c2628be103f20d5a56ac13b027a3d8a4b1c8130e6642ea486c63d1c5e2c32485c00704b6001430f8e65230612063c182290e5e30345ab447384e209b435e427784e609dc35e425b8faa001c7888007000a143c2898dcb0a16186c01d80390f4e265c7c284e9219e2c540074005800e2c2412d8004881711b420543bd8c0221a42cc84a90d56007212dc4c30f0211ca002cb09000e00143b68dc50473088c3a28726800b2c24003800504721bec3ea825b1b8a1fbc3fa9007025e00f48ae82531c1d096e2408cda847300141158b090faa001c3f18dc50fb200ac7d187d704b60e8c73283d7078e037c2e4835b0ba20d7c59982510eb605f40df823884b712047c5825322b9001600380050df61bbc58487d504b6371429f83bd121a3bdc485490d96be258c01e8d1b1c1d242e00784c5132d0ef66e2802b0fb21f5401b83bd1eee003c721812f00d21fbc2ce8676800b2c243ea800704b637143ec802b121600dc1de8f77001e390c09c83c700d200142cb8bda9217399486e8f8b001e1d2c262803d0f06265a002c00716121f5412d87d91b8a00ac48682230fc600dc1de8f77001e3f2472183a3027204bc4b185d100d20d7c5998fa30fae1d6c00286c108de242c11cc2391d322b545388a0d158e1ccc6624239a02e2b4c7a08a0b14de436c15382e7047100163eb8fa303522a4c74c8ad514e2290c56387331da60014763490d983639947c5890d2029306e1eb8f76968f1ae43e04101805a0402584cc1b1d661f5400386f5168e1db41158f110d7a1c9c73281bf0e7e0f1c5844c1b9d662d1c3ea80070dea3df40038e65078e306a788c4c30f022daa759ceb30faa001c3eb87a709863e142e34eb3968e3acc3b9c3c70ee53ace0038fd70dde1bf478887d51613001c3ec8eb3007a45745848e0e9faf2d1c3ea80071cca0f1c759c7d91d653c465a380071e220f1c7eb8e649e233c447ebc0070dde1f545a38fd701c20d4c0078f011f0a2cba7ebc0070dde1f545a385cf0b9213742628f850bea3f6c0878e43001d3c463ea8b47000e399460dc0df183539965868be509721af260dc7d90b92173c0fc84dd098a17d4007810f2386390a5a3cf110faa437400386f5168e1ddc35d84691cc92d1e00386f518361db45a34c1b8faa001c86e8f8b183600627cec7ef08352c562348b149e233c443eb80071f3a1e9c5a18f849f3b3c440038b5f0f023c047324f118faa1f5c7ce87d51e213e767c280071f171204707803c9e23437400384811e02003c66dccdb1def1e0c01e4b478d7a07240bd916c961b1b047a386ba9147143428486ba80231af428886c0800f0044112861d10a620f400388a30f0a2d6a008c2250fc63e8c58680110c32001a586c2251dee187c30d85f720ce1f5401e8b0d168e08a41d1873100322a4c54a8f111fad3bde83387d5044a37143a28b471ded263e432870d131d3bde7be803d01be) (ReplayFast.packedGroup 6 0x1fbc35d4557800a001c58488550aad16a6219846e8aab2a4c5478a8b202e29cc36d87008927035c00380a51a490e364a7855c81af035c548421ba0963aba070c7530f81035e052838d0926038410d8555176a2c8c7c580d7158103862aa838d014a03843c28c7b1a65152637686ba81c315541c684930f0a130c5da8e950a922dac06c80e106a6003c00c8b2e8aab1f6c1c68493014a2d04261881f1d9a1184236858111ad105663a8a30871b124c0e680a5007a0e3471b8555011619541f0808f10822fd45ff8b830ad61f8433385a9090a0b74171831b082a074409f817701a6250c34f46558aaa0e3405281cd092600f438986670b0a02940e6803d0aaa338c32a46679c6e02143338b831e222cac23847138aaa0e3405281cd092600f432a83d318361c4c2c280a5039a00f42aa865507a6319a2d4c5a9106d1c4e71b80850cce2e0c78884710bd23b8482446558aaa02940e68493007a0e3471b8bf51c2604e45c1856b08e215cc3338cda8aab02940e68493007a0e346f3877f027204bc09a8f411c822e0c2b585cf0b9216a425e85f5021e3e4483485550b02008463f80b68aab06fc73c438d814a124c0e6803d071a1954709855502722e0c23886670ad615cc1f083d319b519563ed8493014a155467681cd007a2b8432a808f1a2215aa32ac555014a33b457084930e26073401e8655216e199e0428e4e8cab155424980a51082073401e881d1e21155605281cd092600f46f38b2117d50e362aa874f04460e3477f8b2f2172373c00744939522029445e84930f0a3a5426186670e5e3fbc0048f8a89270734052865516c2124c1e78c1b15be3332249c0a5039a124c32ac0a5039a2b7c32a8cc519cb00f4671c3d31836333657587e4998b478c6f349c795ee290232acadf0caa1f7c5724655839a02944e38b61198a0f3c60d8654998b02940e689c70927124c8368bf5908e338c42049c7839a2fd44e391e317ea271c56f80a518cf235c60dc85919e5271e56f89c697eb2b7c0e680a51bce00f41e990aa95cb2b943f44aef82f6073a249c4930f0a02942618daf107916f65448a5f142e16f44ef44938fb6124c05281cd15de2d868368de689271f6c249877f014a2bbe676865489272bbc0528493039a22f41f1883d164320747e44aef814a211a45ec1cd014a22f4577900a917b207c01e83dd19ca22f2577c78509862c842e785e901b239ea560cb4d0be9207e3c2883d09862c842aa881f04461caa4daccd702ee07524bec77510b220f2465cab519022aca45ec3dd108d21160e290768ef3020c76e449d8dca1b9c4fd41b983722b447ce8ac0837326d40dc8a088633087c568825795821b7c53e421f92fa095c53f41cd814a073400380051fbe1e2c13a821f1a5e20f418c87791fb61cbc37787fb1f0a137c3ac856b0b9200ac68c4319814a00dc0e680070f1600147ef8279063200ec3bc8bf51d2507360e68a9083f7002c46541cd839a02943c381fb093a211445e8db3107a2bbc2018b4b951a297c5188a8b0d9240224e3c9c71b952bbe3bc87b11fb522f656f90b0893b02943c3849d18cd206e1b19040893b02946d38787107a127401b803b1036440a24ec8bd0f0e211c41e8275093a3f6a45ec037117a003a576ca4f146e0e94532497d8db23332465c45d200107362a8897d039a369c46541cd814a154456f81cd0efa21140fd90aa938f32043f48a3913430bcc53341cd839a02943c38c6692fb07342a880a5198a3f7c13c803700761de461e89c68c630bcc57641cd8fb6154456f81cd1b4e232c052863111ad195656f88d68c631df4580462d9ede41ca2f8c78703f50c6600583190d8512765a5881f22c10c6621985f0839b15440528fdf07be3b7c56f90ab152102963198631007a029400385c5093a325442488550caa1e1c6d38a49151e297c54989fd0c5a073418c86bd142e1bbc17d89a1151518b60528007093a325442a8a5f0caa2a3c2e289fd1b4e29244248a9306c61e1c5189123055e25f460a89288b8b1bf428d449d800e1e1c31986310c5a09e413a8e651d261cbc37d8f7e88ff320454d40a59b4e18b424e88cb15be2a340528af5151d02966d380a5093a2a3431688cb15be18cc23f8c8115151276548862d15be1e1c24e81cd19d61af224ec0a5183612743168adf0f0e1f943f486c505ca146c13b86bd13ea32f4393872f039213142e2800f0fbe017c8028b60893b213c41a40a58c5a2b7c6d38aef119602946da849d0c5a369c46590ab07be2a343f286d30daa29cc4fe8fd7207636644ef50b194c242b657b8a32a157297c845caf7146136d656f88731ebe2bac84540a5814a2bbc6da87db15c136d66d3862d15de36d4465508b94be28c417987ec95df18b456f908b152231f43c387e50fd21b148ba86bd039a2bba845c62d15be18cc318908b10e63254732909b8d8a3342845ca910c5a2b7c3f286c50a361f746bb42558836108480f88d104aa04241cf5067956a1b4c53b50359d6629ec36f8abe9c07380c4fe4319863240d280bd18d151d3b1e7638a7b0dca2b223bcc03700761de2741c7b71d0540561be87e69fdb071435f4fd78642006c14a4d2b9a5629427d0c01b11053e763708a069f1700e426185f098cf319c42340db8662036a7bec45f0869260e4c18a089eef0f443c388429ec71ccc8424f019e02)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc4007843f0129067e1e88f5b007902b6198806302b21baa054c099010a020405583310036067c0dd845d09464204055833101521bac0ac881c81530cc403180a9015906ee0078195037600f423084a30a0a3d620cfc099010a020403e807f0e1e1c2405583310036067c0548159073a00f440e843f001e06540dd43d38c0e00c21cecf5b181d067e04c807f0e1201f4042870f01560cc400d86eb00c602b421f804b032a06ec01e9043181d026619880990106067c03180a9073a0f4c2978535007a0f2c05643d3815601fc04c87dd073a1c3c384807d181e3f141e786270cd90e7603f838b8e220b663629188833f01fc38886c501560cc40cf86ea83ab2a2c5488cbb151d026603f87110d8a02ac198801b01323bc40cfc15f2311037605280dc813301fc3888709212a1c3c03e80ab0662006c01c80370272054c09d86eb00c602b40178099090e122c23a8433033e13ac0ea85ed1f8a303a0eac00d1fe2111c1c585ee833f04e4056813b006e00e433884ed15be2c940cf8c0e813304e405687110d8a0264025843f094614d48c44099827202b409d87110e121b1400680992311067e6728a90813314d42518c590ce101fe03e80ab003601fc01c80850fbe02640068f56813301fc055833102a61bac00d807d01060b145e3407f80fa02ac198801b01321bac40f87df033e00f42308d1f08b614443a9800900fe1f740ea8211053e105c2038843181d067e055881f00fa0cc400d829319ae08440ca81c10e2602048cd409980fa02ac198801b00be018c05482d90096067c253845b08ba00f404c82931ddd0b6600681950fbe30d401e875308c23d520cfc04b087e2344018829905b101f6055833100361bfc426807d007a118c40f84a900be141c5f88be7013101f637f8331003641fc055807d0272054c00786eb08be018c25484a709c202b646891db006102ae198801b033e1bfc83f80ab0072125435f88d08157006c198819f0dfe21341e980ab015a16542cd859f007a118c1ce88d1117a121416348bd91a21bfc426803d08c61f7c635809900161f742248423094a14c4436439d833e1bfc00d839d080121360e1829304211afe03e800f08be420a24ac0ab033e1bfc198801b20fe02b41638837007a01f409c800f0832117c242c1eb0d811006231852b09490e76055819f0fbe0f4c37f8331003641fc05685950b36167c21f848509d2139c007866100fe013c3ee839d058e20dc01e80110d7607ac3bb9140873b0e7437f857306be0dfc200821103860fb4210886d16ce1252200c06b053e173435f43d3833e1bfc055833107a60b1c66b84010822325235fc84d158a2b4c65d8ad687a7067c37f8331003641fc1e9829303d61afa1e9c6ff0422070c40c83d30276379a426c395137a307442688bd19762ab45508e9f157122f65558ab71d3e2a7a426caa915663a7c54d4819a066310a35fc6bf007a01f4772800e833f067c19887df015a167c2b9909b0ff60a7c42c8c4b1e922e5c1e98be48ff72b846684395856e20620cfc33101561f7c3fd819f058e0e54607419f8ff6067c3ee8c0e8ff702b4198801b053e1c3c7a48cd702ee0b644688195033e213400787dd087e303c00d870f0a6e1fec252484d833e0cc400d807f0fba303c38785370ff606540cf84a509d21f74607829f0f82084413d81d485b320dc108841905b2075241bc03b006e0a4c1088be50831207e198801b0dd612a4253815909c22076468907900611fee198801b0ff60204230845d010a003c61b803c8ff70cc400d87fb0422335c0bb8713120e01fc0e0803d08b61d4a389c1d5007600dc38947fb853e1f743ef8c0e8efb2f8c5524753801e02643a7c195037a083a389c47500160262380c13907d9198603e8153117519566b481c51ea1187628385130ced12d6040906483f334742b541cd86e60a1c73883f8823732b446f41198236046416940a5814a07e454880a50c3a12d45dc84b5039a029430e8b93151d155e3a289a90f7d073625a80a50c3a1e3c6778655039a155c41a87008cab0fbc052861d19de1e3c2ab81cd9ebe073225ac0a510ae2a3c38984c30e9e029432a885b096a297a32ac0a50c3a198225ac0a5109a1c4c42d88570caa1d4c367874f014a18740458e951c2612d457a8fff168a452c89787df089243242978d668ea71c4c052885710b62134546865580761d3c01c80a50c3a1e1474a83e30caa211480e849d22951d3e2618785014a18745b58dc50b9e47048e84713814a215c54780a510b6297c389874f014a18742f8803d07c22c0c17f830b142e1de44ef474f814a18745468de707be2d82389c713014a215c42d85578aae297a389ca31014a216c426900f14be1d3c1798753014a18746f383a30efe1c4c5244753814a2134549474f855e2922389cc15201224243628c291ac107360e6803c8e0300f434a8a5e8db7409c645466787b22102319c9f9061a276a2abca3115d64022249c1531f6d07363198d4081af1df48e540a581ae1f5c06b80a5000e1dfc41e88551bce2ecc2498005039a19544ab8b6d0aae17242b586670ff61af22abc0d7000a073405280071bce1dfc41e885509262ecc32a89570aae1bec35e86670b9110a62148a488ccf17a47c2915a8cab2d8426187a7193226aa2abc0d7014a001c3bf883d000a379c709855708de) (ReplayFast.packedGroup 6 0x1f43ee8c371286179c38e871f00be0b1421a800f037e05f2028c3c706a9004619382c70022054c028905303e10146008815302be0c9c3ee8c37103a137c4a1900500fa01442368de50fb2312a028d1e7064e00f462b87830526070c2e2825b0452106c43680a51bce039c03f9069096a0142008c3270fba30dc40e84df058e250c8028ee100fa179c39884b9052608040f581ff0d7a004405b80c10eb61dfc01e85cb0ae6312c4728c4698b7266c54a44b9864e479c20c84b918b6315c3c0872f002a3fba0f8c6bb03e21b0a62bcc5704b600f262dc135204912e6193841923ce01f400787d9086a11a462b872f097204e405d85731895315e7f78275078e00f2625c21f1521311e55882510aa930de016802b0726018c8478758843f087c3f240b1883202c410441f7838607dc5f4803c986b27c417c8a42985f28f460dc2f913d526ce4d98c1a985304f469c4c1f9976306e86887e8965f151459742578df20a7c105421f843e095a60ac6910fc92f8e38e86ba978f1db43a187c109b21c925dfc7430a721ef220fd01f078e107a5ddc15f0b36036a5dcc1c50df22dfa5dbc3350b2e1ffa5dac6750ce614ec2d34b939c5215c25c7c863171610722e3cbb5098618ac2e381050f021e9c4bc91dd164a3b825c6c77710b233bc790850b22ca40a45b24b8388c62fe25b6c6f9039d061e5598ac51b5a061a5b0ca8b0db22a3a5a3c24305452d1652582af14652d0618b8dea911b166c00d888c965f182c60f8ea289fb055433840f9830a000476282b901f213f2595ca71014a298a1efc3df07c23fb401e4b29925e26da0b2c01b1be6021c650813102c92c8e422866d038a2bfc25c813905bd1d2e36f86628e9302943a487270e4a3fbc0178fea8e9302943a4874b1fd63fbc3974269905209a44164b2186622efa2bbc5770ca12c2634a8853106a2bc65dd803c95d7290c7678a3295c721a43ff4ac185660d8415c917b15152aa6656894b0cf634aa4dac391107e144c42049ab80363c724d4c855130f20d47ae8ee30079255e3998dc88caf052c2c18656921b17f41b244fb98121d9c27d86b291d31f3c15582ad10fa37bc45287690d5d235e5cd8232919b06147038960917b093c152425d85fe237a0a2c14504b90836121820c911b14ec38784a8909b0a7c3878d8890870aa45db48338bf2223240fc70d171920562cc870b11991fee29d84a28f5f04442f94081810a020435b800e8ea7159c09d8b0c8e27164c23286fb0d7f15a42028b0d027615b235cd0031a2d19b657f846b038a1bcc00888451fca003c6af8fe318bd19864e5883282c3220c01c8d1f0cde19dc08581608c7b21a42cc86aa8c73180c2fc8a43014a28d2290c52115c5181e2fe8f88830f299c4f3818721b11756809803c8a832a6455185d3152d14ae2178c5a89c32a5405284a4894f1db43df44a59b1a2a1224ace3315e24422249c9b1152d122e51a83af14c5121e4f08a99192e2982242c47318ad11fe1b18814888f189472e441783823c52203cecb225a396a200c3c11eca0d5a1ceca370bfa28d21c0cd63221220aa129c18b0dba1ccc290409f854e25fc4c38b2911d22e3c16a81e7013e0af20a3c5d5028d094615b8a92848b37cc16f82dd0c4a18845f2411f86e6047a0f6c6fd121906ee71d8380833f04ec03f40ad97e22bfc1e684b88153117c22084a4812b006c198884d053e421c66b803d02a60254129824504a207b48548c3f0d7212247214095803601f414f8331210e335c0df809502a631ac4268031034a02a47f4845f088212940568493084604e408680b6815b1ebc83e40a9866201743304095805a00bc29b81a508861d445a384a480fb0cc400d807d015a06ec37f884d20fe067c0188095053e421c66b839d007a054c05b805f0152117c7f4439d8a6e10043bb84e90f81025600d81bb0dfe0cc4426809500be198404ccdf500790256056819f006206ec198801b0dfe41fc04c809508be003a04ac1bb0662006c37f907f001e025400d81bb0dfe166c3ef862d1ef9067e0dd86ff033d0e2e54586c9151906ee04a859f0ae61f7c0dd42d988fe2a720ddca9103372a2c6408a8c815b01f4198806302b222ea055c331003626d410840a98662006c6488031003614dc2528099887e003a04ac07d0662006c05e8c47015a036c02f8153012a02ac04c81bb033602a4055807d01b6054c00d83310dfe213401e40a98152220c253854109c2324401840a98e121c3c38880a8833701f400d8331017a017c04a80db02a602ac04c81bb188e0e2c03e80db00360cc405e805f015a02540558153013206ec007845f086600f4726829311062f1c108819b1e8e09cc01884e50e5506ee8cd856e8157025403e8c2f015602b400d86ff08c612a42958031033f066c14c8cd681570acc7d1807d00360cc405e805f188e0b6405587df015102ae198801b053e14c41088cd7095205dc22d800e81532b7c3fd40958fba01f400d8c47012a347c36287090e1e1bfc3888c0f0c6a462204ac07d01b6054c00d8331017a017c623807f0132466c00d807d01b6054c62380948133065483540958ada01fe31c80a50c7901f63ee80a901320214040807d00fe1c4406e80ab015a039404383310036067c04a829304f2082430381950062003c21f84bb2249025601e83ed08c20dfc1ad82230456)) (q (ReplayFast.packedGroup 6 0x91258bcbe708ca32d458b4da78a7621ac2428b671885368e0e28f0706363d42571c31f15c5312e2858c4a9b3f06a45bf48338a8a20ca049c13901252f063098bc095e32bc469c4d9990ca1ffa293c52716312d4e0af831d0841035e06b876f0e822d4c7ed8cdd07c513fe27f825f1a6d2e5e79b8cb9038238a20b1c29f10b20f3c5ff8d99172e04b40b14d99879e0c6c20d4ca7853e14ec3878ca69b2b411c0e286f91ea1363e2698ee71671355e1d98d568c770c9424d8597010e37ac003856d1be6143c09e863a9b1b32045284d899d02241c8228f1482cb0c842ca816496bf006c19086ff0a362d7a5abca390db228f24a0c849107d206e33d8940869320041a44645900a206a08dc2e702350bd61f78644813f0bd404f455b854e2d5a295c5510ab5087e3f1821e839b0bec0e6447f801a14aa1dbc809076d09c6402847e81ab09c474140cf8efe1c92007c0d5001d0236067800e80cb0234007405d80ba003a02fc05f001d002e005806480cf002c03340e580160392074c00b01d1002600480e48127002404943e187c22f922b7c4610b2a15ba6b8cb030fce1b5450348bd864e22f26b3c03b006e01fc2f84d6390b63d7c6244d619526200c5434d5f955e2aec2fc8aa29a83351c5444c539ff600f2419c5791065156e629912b0ab631bc03889dc95e33d7c1f08af08c8b2a7c5198aa3153a292c4ff864514c134f64298d3907ba0f6c5784d3990a6210441f8d338f0e18a2695ca93150e29244ef8a5f1ee62a22603c9ad101d2f6e3058a33075e29825a1c51b01312cb67d18a2495b72ad427989e8938b43e48774925814a2a523a6cadb138a2962238c56b0ae21634238452d88822f6a095c15f0b3619c2027c3c31ca624941c28f43083610747028b47048600c45f98f27009e003c095874d168614b2136c2db04da3122555c4eb083a106c085824f006110062a886410bf2100485244fb93323e8a122c087048910060528aaa851b174c20041e38d9a06bc4718909131627240f18127035a13ec1464a0f835e0ba43668e1c8237046c76944278b6e16d4077842716590a0e1418fa2935f301c15c456791be0dcc705449b864a165c6f98b05093626bc2b3449b8b2e2c142368df3027a126a45ec3930831159e83485671abd225e09e8e648b8f1f5c0038d2b0b8e171401e462d8426083c1c7826d054a22f4017872d1fd618b20d2cd83034a00bc44b46058c0a275c50782fd145918e651b8639146534ae2cb80851d6d33166628be69a4b11ac35d41d384f2074a68ec6231079094e17d8b1b06e6094c4de4b7196e229ba68cc12f200d2f565ea89f09a2f18d47df4885935a451a302c8850c0a284a593c275164e16a412d49b5992a1dfc677813d00fe26d4615850f191133ce154894c928311444a08c6e8bd717ac5c540e781ce2a1a676ca330a8a28d2671ca871016338a672ca29158e296c5388a0d159e36a44214ce3951629244fe8a8d142e210c52f40d79ae2338c06b906c99c73afc3148ea099bb20fc09e883c99a3296c1548a28811302240074b1588921282554ce771b162aa458a4ccb84f609b43df4cc58b261bec2328da3196b144c1004ca190aa3c7a64ec15f10d6108a64cc0d7189110463e084110f79325e61b883e98ff106463d824306a931ee81682da872f17b41cb8fb498cf0a5c8444c4998921a546334c7582be166c33c4c6b90c6208a633c6270079315e7ae8f5f1a7a00f250cca191b3e180c0528a2892ef25dc5004c4b827a01fa623c2a10f810186030800e8c53189c3144c378a2601fa151c41d084609bc15146298c5200f25f1c50f1b1d0e361c6894c9217071437c890a85c30c8417049b19c92203a4a1c57309411d4e15788f51ac11ca6393850d0e591c7e3c087288e3b1c9c39784df098d1afe41e883f1a863f4a348c5590aba17e44d8465786362fca1eac3d51cbd179e01c803b07d107de0fb8a888b9729f45408a7901fa29ea1f5c35b06aa04d41f545878eba3b3a2c2ca73150e2a2454284a51bca32d466e8c6e8afb149432b44e592ea3822200c5fd19950136026840089732a545448a87202e3cf21dbc769076e20aa106c6811be1064e0c9820d222d07260e48c9d0d7912d623582c58ad21884100c56d0ea615a20ffc691154227b42be8a7e8123092489881ff0ae615b42b4813b0c321884100803d01221e0c59342498b0a2a42100c1f1058a1bfc898857303fe15b404685690276092410080090946447c8298726894700f40e79164858b15cc0ff86bf2261092637b8206844f1bc41034201a26215cc0ff856d0ad204ec0f88201003a081c378822709d23742113c00b027611243ee84a30a0a414c6ea4207880a2c32100d1310ae607fc2b685690276414c35d86c30dfe070c71489a683ff44c423281f18b0e2a420eac4df1fd62f8a073c5fd151102c653b85fd150500463ee8c37128601f4193801100be039c0f8800f0fb206fc0ca817d04921c7c35e87591dc213940ff846d044e02c42b981d4816302140a9856b017e04f410380b083ff11bc2878c4b0ae643942ba41fd82763bc20fbd0170c9d07c6073846b0fba30dc4a1807d0fb22a44864821e83d7005471d40e78022017c03e87dd186e250c2f380e70f021b0c0df8d95001d039e19380e70d761b0c36286fd038607f40fb803d215215cc66840e78022) (q (ReplayFast.packedGroup 6 0x36bc3978bbf1fd520be40681e584a23382088cd01151a14344128805055203f433d896114be2a1c5d38a8f19c2219c252891911fa20141b4880d05520acc19f82510b62338c1a38ec1074645ec4fe811103ca34c2286c919174e2014154887507523604398915f1b6208542868d0118f22a34003867b1a5e2a1a286cba71b0224641d48db101e221d426b915f0552233c47e880506d21434020889d1132225446a88f1116223045478b1b105e34c417e805a905f05ac0c88d8101e20ea4159833f03ae44f46a88047124e00cc3b28b85019a16bc417450d85760afc17d816b151e227458d850c9a5f16c44b04ce58d2a40645edc83506ed1a2e37c8eec82e71a2c0b94ab1852e21ac0af8c9d0842346c82b4aa9805e00ac2f94a439e6e3a146f5493f9772001a40ac1ed000d1ebe0348067134a0b723a6c907203119f652182f71419198637c80dc8c3b14742fd864e8a1b23540c8420b838a082a257d15722860b72245c67d019236e471f84af16150ec6414848b105506b60d6876907623be2266c9c9174e2a245498a8712ae2a2a24fcab1000a1d32245cbdb0915110e29a8443095511fe6fc8a84885f2bc4393432f800a29220ddca490e9a0da420741a78df6166402c853b11b21f5c1de801d1b4e117c2558c59220d0446300833502be108420e9093049a00c4088810d0cf2239424f8020816b1c9c396850d098d02ce3ea8ab0815f166425584a9085e34ba02cc70b10ca14ec0598059005e13a484c4059816613342cc870b10ca1ffc29d80af00b219bc05a815502b6347c40a803d085e26143a88448815f02cc2cc870b10ca1ffc2668325065e14ec3ea83d10fae316423f842f000e205455887af015e02d42b686770cc200ec30e905081671c2c432853b016612143b6905081671c2c432853b0b321ffc266893f016a19e455487d71a8a19dc28780af01660c9419787d507a2001c5588feb0f5e17cc0158105034e198422e86251f9600f46a48ce7037644ea330c5f7094a18fc01b8dbb20a233943ad8660955300bc27590988cc312545548660899b14ec432870b0b32007440a84ab085e1334697c7d70891240e01d803700fe240a1efc3df208d25066978897128134b642a8d19907e3e3441e4b7b8a1e34ba486c6bb08da15ac42381391cc91c5e38b890c80df355c5bd806e813b02748314d1597e63aec82d44e58ba634a42fe84e5138133ce0438deb1c2e08ac791856f1faa3d1225cc9c112ea12e2671c58f18f60adc0028e5098f70adc11285d118f632be37e85c5185a461c01e876d1e0131ee2e882b7000a292454a822503da28c41da8a8f0b8a461c2e487d71f46030c7b18a8a98f31db43934c718dfe31a2629c3cf063a057c5a9841d049a31ea595c5f90c062caa602c05b000231e2578c2771f321f02437c5d310dd26b6602859508ca247437880850ad2144c83043db907a20fc1ed8d3490a70e8c6f348438c52314a3b0c5d911310f463eb83d08a571d8465743d187a234cc42183d10a56214c420827d184a2cec01c8d1890870f44699884286ab0d7c1b483551491210e52a8d3d1f4629244128f5309c21f641e88d3904fa34042958853014a2bc47bc876f07c635d409789ad228a19cc2e888431222398c7a98cad1831210e8a2884315521ccc6964a7984fa3f321e8c7d907a1253e3998f0287a3214c6388d011ef2345453c8fa31ea635d441f883d0bee18a41e8894f19c619ec5464ce387a202944d68a49104a13844b0890919c6214c4888c18929f02944d6882509c23404546867b129626f45398a85149226b433d8cf3129e31bc7fb8ce314be263c58d8a8e908729ac5038843159134564298c7114f239da638c83f107a0f6c3144c17907a472c3144b0985d23e8a142c1570079085e17382850ea625844a58949036606c4494891b137a23ec638834516320aec07982170e6a3f0a295cf790b1e14ac5424a7990a62bc2295c85315e21f5c295495b8fb2284a295c58f1a7a292441284e10b3216742958a79157e28e44f384511aaa256c68a855f1612299a295ca8d014a163c41284e11a7a292433d8a31055e14ac6d589608a57214c2b9858f0b3a166441284e11bb614ac2fb898b14e6323460b4ddb8cf628c44ad8d1512a634f452488250b1e13842ce80a5055e25844058b0913c6157c53148b5943e288c4f986dd104a22d47d18a250fce37fc75e82330d2e2fc60438ddb180a00823a7c82504650a0e1418a4884071bf45f841618e1614ec2cc87c70ffe080c0b0440d80361d3c29d859b081a12ac217805f134a02f2705c6251e5d289e1d98a269beb3bf44094d3b90a245bc68bcd171a751336016853909ce1332652c59500363f5c65281531be6347c01e4df190d60a7c29d8fbc925b215c6a183778c5220f207bc37710623a644e880f7125919362a285d30c9a15626f7c10f0be9095e0ca8256974b0c845d242078ada15a40428206810311ac2368080974b021c5d24dd58b363b5a6e8c6851681373e43588d1083a106c0ae8dcb853a00c26e2c8590eea3c7a099cdc5026600226e2d0e702660392636c85b18d9302660487671ce536d67a882da848b16441224db385da0a9c0934daf8eda36a65bf85571c7532d637c829f1dda1f044358b5884bb0ebc12e4c498c220ecc4164be790b6105c6244b2182be21ac5904245863a) (ReplayFast.packedGroup 6 0x1dec42141e5853e0cc47a4400f801e00c2095c15f0636166c3848bbb00361bac7d88083088600c4086810f106e00f42978d1f0255069618a81c5208e1bfc7a841778ba213ac6748e9882e71c14600416b9c0a04ca07dc73f18f103c63b687410e4e1c943df87bd0aae09ac28084d9054200f45c58031104604145ae8dae81d7224c14440dd86523272066c299006101261998867053e1c3440f87d9042605dc0d2404582e62a54019c04500662e9c4028369019a204c47e82b31ae6000c3b08874808b00cc5d3880506d2033440988fd03ae01146728366808b2e9c786880506d2204c26b8045047e2464154888103ca231c0244033974e04440668f0d100a0da440984d7008a08fc1308919055229b41d4915f1b6205ac078889d132603744b085b10065037611f8ee8819b09840668057008a24645d3880506d23c34409823f09ae0374075915f02d6378c5d38f0d100a0da440984d7008a08fc44c82a903ca1434019896081d701145d38f0d100a0da440984d7047e015c06680dd11022454459811101360fbc47e82a9076a12c40f28311057643a44b040dd82220984568891911fa20141b4880d05520acc19f80eb0bba03c41b38ab9068e0b94435815f07463432066c05707de01140bf8111123223f45d3880506d20aa4409873d019a17742ec80f106ce1d841a382e513fa0e8c14f82ed0d022a9c3308deb19ae03ec54c8a7720ce340a066cba71e1a20141b4881309ae011411f89190552220446380dd0006075c0f2804992c208d4019800102d60d141a583b9019900ce0228ba71e1a08fc40283691026135c44e88f11102231c48c82a91112012406680330242085206ec7610f4d015e130811101ba2b444f58057046a082a06ec0dd106a000c0eb82bf046a082c4f142bf906a16ac4ef820b974e3c3440283691026135c022823f11fa0aa41828d0709e6005a07dc31b0415037641a82bf01ba23f45d3880506d2203419f88130ec203ec43ac3670f4d03ee43582b305ca447407d89fc8f4f20140228ba706d2204c78684d7047e190411a80168ec301145d38f0d047e20141b4881309ae098447e8760857f011413088fd174e20141b488351e1a204c26b823f057e1d864c6830306ce377a15fc1111956274c11a866113c508d60228ba71e1a08fc40283691026135c286876081bb21ac2998235057e044401c804504c22e9c40283691e1a204c39884d7047e037455685d91bbe40640c587c3053e282215fc04504c204445d3880506d23c3440984d7047e037465589e30bb2377c44c818b0a19037639887a701b908d6299886b174e3c3439887710f7903ee14f86850842249c0ab8df1007a007c14a404591fa0aa41b482bf04c22e9c4028f0d1026135c07d80450d0e08d46ef42ed860627f417688b0846b23f41548369057e201448c8ba71e1a08d41a58041119e04841d1881301f61cf4698880d067e20d41818b3105da0c144fe805b115a230406685ab170221d4458ca37145a2c8488e487593be297c128829f0d0321ac5a94129811200f2022c8fd05520da415f8ba7100a204c07d8d3102221a04022812900b60c145484129974e20141b488131e1a135c0b98919055222b445988c1110204a411a88cf158e0d2c1dc85b101991a0647e82a906d20afc5d38805102603ec78684d71a6204444b08681060a01545618ccf23211a0640282a912c22e9c78688fd06d20afc40980fb09ae1cf469882610222246415988751586377c18190f5046a27f45dc834b157e010434186811b7921d65d3880506d2204c07d8f0d09ae2464154812910e91cf6547826182222a4439e8ba702e61e3c7868733100a1e4c1b48813123222c454a805711aa03c4754826102d639d447748d5974e3c34399880506d2204c26b879312320aa4440889d03ca231c46a88f112c20644130804902d644d2458cba7100a0da44098f0d09ae1e4c48c88fd055234c415f830501f621d6440889d116623c4602473d974e20141b4811102e61e3c4098f0d09ae1e4c48c88fd055217645488a951102227444c88b311e2015c2868d31057e0c14602450d974e20141b488130bb23c3426b8919055222c46704215808e457a0b9c8fd174e21d410a8b3b106a3394402836910260d9c78684d716ea08fc01489951132190400b817314d6143439e4173974e20141b48b3b102623f443a883519ca0d9c1548f0d09ae2dd411f8641002e227447888d5123209842d88961132205ca130c80506d20aa41a38ea904c2011a672c2ff14bd33860f28960906b0444548469590b620d434a46238c46216c7bb8ce497b7216c3bf8bda967721d4670869590b62f6c34a8b3a99cb216c7ae86950079338643a885b106908565d3880506d23c34398887510ae2464154876f0e4e085467091d90689338643a8857174e3c343b786291dee20fa493c41b21260952492c76f0e4d233642b8ce4916316c4703816b1d5121d65d38805014a20341b482511025143647e880506d20aa417f8b311daa23320f2c23f209a05ca088c111152a14345d3880d07a20792286c111124910162028896822314340888007174e0cfc78687311a02443c547876d10ce1bd46d48726905f277c43a830113f914362868a5e8223143452f8ba7022220ba43ad17916e904465d3811110d20cfc3eb8a8b221e2a3c37a876d187e)))) (q (q (ReplayFast.packedGroup 6 0x1bf435e808d03d61c9a083c0a7011a0ccc37e876d1c8a219c61f829f09121f12053c08d0fb21f5c37e80a70eda219c61f829f1692231428187c4814f1bf404681070c0201c40f680ed0faa3e8c54a819314922a4c02b890913be2a14518899b014d064e00a808c820f03b40f68fa30faa1f5c0388a950dfa041c3ad86bb032617dc85090a7104e35b48528733000a292484280c317222b54237419380e22a540f6808d037628c458e8192837702343ea8fa313920bb40c9c0151491041e3ea849f1f46041c0028a49025a0bb44e4412d914218e441441079bca127c6b682511052273c4ba81f681db023419987d500e2127c3ec85c50dfa33140768bb70c02165c4338a8f040e171c235846d04a200f404281530ad602fc05d8897020e1d6c35e81bf03ea01745f48b33048e00541cf40ed8dfa331404687d90faa1f5c0388a950b8a007c076846b08da00f4024812d0c5e064c0dd82010eb61af40df91110b9e17247e584bd1bdd08063ea8a93151e1f5424f8c7b020d06ee03887d70fb2023437e8cc5003e0124076846d0b8a00f454a81ed025a18bc0c98a8f0faa11ac24f89011f6617240df85d11fce1d6c083419382ae064a024cb49009104b609681570c4a064e2c78869200d04b63ea8a8f13be2a4c5448a8714e6340439984e4820f1f543eb8a931a021ccc2aa40ed8dfa331404687d500e2127c0f68fa30fae2a542e28b69187e1b0435d81a90eb61e0401e82010b1e03b45478015149234fc083836921f2290432489ee820f04b4083806b136e15c45c28bae825b09445248107137a270465689751f56275c5178a37073a3822083cd3f13be0e5487c8649148103b65cc862f12022e447d9408d8faa01c424f87d90fae2a542e286fd011a30fc35d8a8f0f0200f40768cc50402163c2cb81bb020e18bc7b6897a81db1bf404686bb0eb61b040d481ed00e21f5461f8a8f093e2a5410189c9174e0caa046c7d500e2127c0f687d91f461f5c54a86fd01da02340968b7f0352064c0028a93094a28c452f82a70c0a0dcc7968909174e23f44b08de11daa2a2a096c49f152a2a3c096875b0d7a06a40c9800506960a220c9ca49152604444848c18825b2a3c24f82be811b03b42e286fd08d611b4662803d003e023408386250b1e111c7d9812d037e401c3f9903e820f07b403887d50fb22a3c37e8cc5003e181424f8fa30fae2a542e281bb000a041c69f8a93228a06fc0c98c7b135e0a946ce41bb9a82094454984b904c1041e7d98605093e00148888d3f152645147e58c7b00a6103a046c5c5007a07b43ea80710dfa1db45bf81bf1f66111c04680050c5e32bc88883e5169a13dc2fa408d8faa3ecc223876d198a1f64302849f1f46094454981bb0ad61fc4083808d189a00647d74107918a09fc7e58069005a041c29e813f0f7a0e8c398909d1386222c7358a5e83771f647d187d51f1a04dc7e58053009a34fc0dd40ed83da01c42e286fd066e0c4435e81a901da263c3ea8a951526297c7d1836712123cb451843679f462e9c0888d811492001415b40ed9f462a5454780ed06560d2e4de8cad14623cb452f432b8faa127c7d187d705120014524849515260444887890914ce3b4c51c428985122abc5378a4115460a9c1738cb281db03b471743118faa127c7d187d7152a1d6c3b68781151e00f407682bf840627245d382be85db044454942bf95260a2652f8b1b151509864b18d2884070ec4002838081db1f542cb80850ffe111c43840718b8a1bf405283d10efe34b410186bb0d7a11340d481bf057e0d2c038833704c203b43eb8fa30fb20bb414482f18826360c39342ed9492209427080a507a209446f28a9302222a1448482f10c72408c52f40ed80e21bf43bf833704c22a3c1a585c51a5a080c35e81bf057e0f4405287d71f461f6468c87f105da2a4c6f28a85104a138405282510efe1af40d486bb089a0bc42fb86391b5a379c153873307460f7401e88a30cba1cbc1a980ed00a63f2c035855d193e0b5a076c0ed16562a22178c559183a25c40fb42ed8036026414490a9082635ea130c8511a3101c637e877f0696171410186bd057e06a435d844d07a20294176807115462aec5578a4106ce0caa038c2ed07a21bf43bf8d2d04061aec22686bd0352171415f80a500e2298c5538a97092628d413087d9143509860a5831104c217dc429407185da0f4437e877f1a5a080c35d844d0d7a06a42e282bf0696029403882f119da18e45168a371466174c0a585790ca225bc5d389590b6a12b46e48731019d0bc617686fd0efe171469686bd057e06a435d844d07a20bc45328a6106ce256a178c3d115120bb417883d10dfa1dfc69682030d76113435e81a90b8a0afc1a580a500e2174c419909f076a121c2fb8de717660e8c54f857d14ea02641ee8f7314910ed62e9883312de2e9c4cc845285db0f4437e877f1a5a080c35d844d0d7a06a42e282bf0696029403889db13c227944f189ef0bf21f644ea909f0c9901c603889e3100627ba038c07110060bb453182f1146901c65518abb14de357c52080710af20bc44dd43678bf20c421a5c6bb16f62502188c57913010bb63e587c910060d3c54b8493146a278c2bc89b90d210afe3bf8d3517d61fc44864289803618b2130c2e70ab508fe42882358eea346210ac85f01ae082e42b892d1a86) (ReplayFast.packedGroup 6 0x1d6c64389c9174e246432242878bee30946b687d9127e08ca045c3e500f617dc6128a951ada022c31c87d9012e0b9c003833f16fe155c0d48e3b1e7e31e448487311f0d0a0e7df8f4f108109c655a84931539085e500849313fd01ee2fb807b042e33bc6b6421780f60a1c0528a95005a0a0a03dc07b000e35b203dc4b109262a7420083e5050e29241b1880500f620342fb80a5108213945438541074618e45a282710fb226f44e18a191b1632b444582e7080e42144d78237008216cc1f3821689630f941438a49100a01ec2fb8a9909e62a540528841107a33bc54383a30f0e12c455a85450c1218e415787d9143a3034173902b137913ce3eb828700f60f94524880d1f2a1d6c708808b0d7a3c0c4db8917075215f44128d6d0bee38b4279457d9f0a17a471d8d0e89e736c47d14287800a17dc143407b89e601ec55b44f388021ccc4a284938c0617e41a7ca9505eb029454342878b5e35b2045c34f05ea2a54249840101161ccc3eb90a08117100454a86031ada1b141f285f70b8a292404586fd0df627fc53a82871af9124e17a8d6d0dea001a17ac5f7184a0f941a785b11492029454385d30bf21b142fb8401092629d42928c8d0afa1ccc6d684f30e0e0bd22becffd04e10bd640682f48927203437d871105eb139417a434f87ca17dc2be834f0b8a210441e83dd0ef6124a2e2c0051ad90d3e4068ab7069e16c43eb8abc8b6317dc2d7c841107a0f743c28492869f0d3c37e86ef1402156c559457d8bee29242be8d6d01161bf477d457d87ca29241b1834f153217dc0528a870a8a15f42d887d90d32267c3e985af123e0d1c2728aec8b632ad41f285f70cf62acc61284e50e0e2adc4bb86388afb02941a786c50bee1bd437e86ef156e28046d68287191a35aa1c6c6fb18850b361c6898b059a2fda2bcca6b05e628f229bc70f0a6e12aa07fc0b901fe3f2a2aec321134a0b7a231c4630a6212a2108c20f04960842206c70f0819156e1298fa28207040c1ea455983160a9c17482b912ca23f439d81e2894f1bd4253416b863e2fcc1e1816b20b5015618087cf0cfe01522aac763161514f67cd8c368a1b052c66344f787b22ef459f813b026e3a72272c667184a1392279c6ef080b101467744f1907e312c3924405880a3252272cf5f107a12c442044d7807600dc03f41b5914a236c0da44cb82aa3ea405c4147899636440a344cd971631aa264cc67007912c664784b08973019470b44b19eea0fa2250c03b0ef6311a200c401153d124e03f803d216621020a1c14b1762194426484f10b062cdc0a14491985a2d9c7c7803c891327a42bf8a9c890f32044d9445386fa1f9221dd11d0fd10eee55c8aa115b217e40528aac85d727d45048723147d01de2c182eb054e272c4e489cf195a2e9c4ba8e5510de204c03b83bb1b9a06cc2274413885a21fc46343e78e8e0f9a1b8c37117a110466db8a8c854721a419a815f1e560a8a15ec2e711be32b4351405583162f645d388fd1c320af444c805510f90f965328b2b14c10ed64c788d900b10ec65f08dfb14050e7e31887e687030e04565409385be024c16d439d8ede305a1c0ca5714da28246cb8a3e86cf449c52b435ba2362b3a1a5c6ff16850bb65188a4901ce2c7215fc2bf0b2a0bb403e87df202a336458b41a39e32068a19bc05f23a602ea195c26b168d0afe15f82ed05e31f8c57c42bf85da01f415f886b06210afe176807d06220ca419587dd066e14d417882bf18ea1374275859b02be423433b802f06961044250876d16ee00347f8434b86521f7419b853518ea057c2cd867709ba13ac39290190f5a04f421042f186520bc43ee83370a6a057c2cd867718ea1374275837f083a0f1c74b803c866f166c468832b02be0bb403e8329062214ec76b82bf0be61f7c031834a86570cdc8d0832a86970b1c05d8457212a0d6a19bc3290c36187c01e82f106570bb403e83118fce27f43738a8e85e3166c0af853b15623b5a176d17d05d90a8e211824f05450afe2cd815f10d63b5c8488ab1083a0afc31490d7027a18fa176c07d13f90afe29d9091156238a2152c15f1ba90a2618d8b2284c3241c123cb67206d084e232891d0de21e24360904b1619080e37f84650b2a081a0fbc85b1932314a0f5c83f107a3f6c69a41bb863a0f3c6f5412d8da6198a083c76f1eba3ee441f40ed8c4232e2053c321117102662f383e904fa2c9a04bca191439023611582230cd6034425d803080d30b8c16e83211cdd015e3878eec805b01c42e286fd0fae1f547d187d903da023407680a70c7a026408380570fe204b43ad86bb0d7a117c0df81f7005a01a404b8201005e06ec0ea81ea84033fac4cb4097800a44447e580970e2a172425e85f4805b023405380570fe201c43eb87d51f461f640f680ed020e04b43ad802d00561d640dd41f782a63ea406d412d8c7a127c54a81f7000a04b421d8f6d1ee226aa0fbc63d093e080454a40578faa0234053863d00e207b4076849f0fb23e8c54a86fd1222015c35d875b002a04b6524812d1396272465681111389015e37e808d06661ffc05389110faa18f4038810703da03b424f8fa30fae2a5424881f70eb608040028a49152604b402b89c8840335b454784cd105107de04687d5020e1bf419987d90fae1af40df82f104260a640dd875909be07ae0f5872e8377)) (q (ReplayFast.packedGroup 6 0xfd44618b3704620ac227acb411e9e021c31a856e87a7212c1e944f39dbe34d2274c84f19dd13460e2871f0d0a3c1a258c385109e0f242df883f186e04dc41d410790b2041a23cc4791d0e08a469a439d90ae0e7222ac7bf0cb61f0208dc37302360a9c73f40b5a02202d221cd12f0fd105ce14f8172857714ec38187bc811b1c94007c2290446023401e84b70982003a066c86317162e3c20d815d0199098e39c8b3684b330cc6e841dd9c5232e20dbc29f193905a63148872824705a40db411786c20aa449589291b16246415d8345218a098c091804101de2f22079c36105520bfc4e589c913a2362c48c888b16620aec3f38345218a0fec11b83f903ba03cc12c811700822f3205bc33100ba02da1a5ca911876297a160c6f10efe0d2c83b86bb07ba06fc3a4419796ce3f620c0c1970de63e4a0b7c80713322fec1b989af03020b043e882ab0b6e16d41a880ef09f205ba1a4ca3b0fbe121a120c80112e226f44e58d5b0c9e203c409834909a209021eac7cd174e25647848c0687a7124c3a0876f09e220f21d5d1930c650b460d983ab05a10ed6299853910d61ecc468896b025e05745f283d2876703ec3b68af086eb057c18b837f078610744358c7e85730bcc1d782710c863082138c9d111161fa432583fa84cf27a40b28a7a83a701bc6ba41ad8bf215da0c6c331117d061618985390a661a146e74183853e3caa0a1c4190f6e1072065c80104e222bc4618d81138225d44db892f137a362c41683b304d20dcc0b780010556032c15d82b90b72016c0c1814282df36044db892f100220b41d9826906e609c445288c31c0e16dc1f2840f055a032a0b0c1d710020dcc680828715122a344ef80fd056e039c0a582fd1b020d446fa8cc7136e27044e187690ece0ecc2c18b8512ea222c01a8bb107fe23e444f8027051501be3eb806e828b28c48b8809d875e046a037c09d07a22a545468007150e297c1b98801101a2a2c607867b028a263c4ef806f14622e8c1d785ad1e6501be4c789df03ae219433d83d1152a0b2476185730b32163c5398a85094a11fc365806f08aa114440d8d051936099c0b781b4828b20341e88c0f1516001c543809d0bae176454a8a8d14be0dcc40082b313fa45ec02c8c5505f606b41ba8a731102225445981451396362c4558f3a828b31243078d36813b0f4454a8a8d000e2a1c52f837310020acc4068d81137a26dc5d38d23183a32a45c28c490c1e05143988d010d0e303c432816114e61b2c0c2809d1d8627f48bd82fb135e3aac474409d87a22a546c089c3111626f46568801146237a4690887b075e0b9c4c7809d13bd05864328a5f07a22a542cc83b502c20f540e88a30830b0f440c28a94828b0f4454a8d81028a34020c2c5730b1e3b445424145937a32b46918ba707a22a5454680071002203434380fd120a303c4fe8865131e1c344ef814514e616643ff832314621a8c0e884a4828b0dcc4de8d8b201a0bf469189050cf6270c44586cb0d1a22ac07a8439031a061443b88f3028a2252033c59d000e008419a88e50c02057c05f84b10276074c0338e1e89cb228c2d444c98eda1bd418f8b7f01161c9c00c815d0e8a00146c2832f0ff218647ee42d3807e0b4a258c0c1204219dc554810f2329127e0aa8083017d074e432859d0c02057c19a80bf03a6127c854813b08421eec848449f866a057c43284c918ed074e2ce815f066a02fc4728865007214cc63b90910cf2142c2878da5021e10d479289a4821b00f4299862116c5019e0af8087052e32742108c31021a074c13a817d00ce474a205c62108150cbe3b68b7f187e155c71d8f8116c902be385853b076a18f4789832f003a188431280af1c4d0ef631e88690b322b8c37d8132865f1c2c29d832f1e260ef42878b1e815f02bc01e84e913090f562cc870b10ca1ffc49d831f00b1074615383af173904ce18f83c302d60b7416d83830266339c1ea81d08927350c68b442590a22eb2203cc631a69086e10d8407108d086e3c4878b043600f2203cf4f08da1006838857087cf21047cd8c9687c30c942cb80871be637ac16f863507c10efe42884f70ccd04865c2892f105a20a413485b50b6e048427c83be819324bc7d182a90fb2127c54a82331b36252440a8a870bfa16d42db8f4b04d210b40648f310d062c3a1f2c04101de032a1c3cca110aa0c7c333901b17e6144c7b0432f8c7a069a143c02d000d09c66248269161508966f98b050bee11341c38828842f143c16f813d17c9025e02085b6811709cc577407b80f617dc52a8a951ada00143ec8225005a1d3c524407b8fae022c6b683e50222085c03d885104e22a1c4018dad04a61f6404b427188022ada088c08b02221f5c6d64111822209c40eb808b150e200c03d8d6d10a20f9433d87d9151e025c39986c716360dcc4de89bf136e178c6918ca919f6349c5e184f5030a0a1c54c85ff114a2c2c703832f1ff209c40da86b0865f200c2128879055a2522143cca90a8a18342a3894b036a0ab449a86b08223022c0388d6c811701ec1f2880d014a21c454a80051492022c31c82870e1a001c3ec8097022224246cf8f2c850f00141438a4881170014524808b050f029477d408b814a01ec40688711772089203dc5f700f630946b6832f00f617dc6128d6d152a0f94406833f07520a1c31c808b055e) (q (ReplayFast.packedGroup 6 0xbec680917b0acd001647b81e880031f5c0008d75000a005401f8193000b00046ba8a8b07a20014059804d13fa00a4546805b151e0144434855b14bd01465458029151a01543c0878300da1f6401e80011aea27f4026800500b62a3c36e873307a22a540598a31142e45ec17482530a42297c1af805080db00046ba8029151a01543c18781007a2a2c4fe804d000a016c54786dd0e660f4454a80b314620cac3ec8a1722f60ba4129852114be0d7c3b98d1280ab0134002800100522a3402d87d500aa08ac11182290116032c35e82011f9e01b43928ee10fea3e9c33c8131094501b625b84bb007a04847d9844680ab00046ba8a8b13fa01340028029151a016c54786dd0e660f4454a8a3101661f54393872f0812137c0ea8feb16661d6437d86c3045e093c53981a91f460ba4129818b14be1484151837b13be004c04f81e71d561a3c02a88e280b71db443286f5177e1aec02d86bc805300046ba86a1005200fe0378fa2805300046ba87d507a22a548d28865151603f44fe86cd009a45c43508a31000a02cc1f787d9015e285c033917b14e60a9c174855913be0dec1bc8013013e283c5eb88e100da2dcc26a8f0e80030014543804d14620cfc3ea8a9304a2200c544800107de00544fe803f22e21f5c54587d90cf6285c8bd82a705d204945478f21152a039c2ac837b06f2078c5ec8ba711fa08344b088910bb6153444a802911d621dc49c817501f210f410c807704d100fe3eb803e80b7022c7f5872e807f00143ea8a9300022a342408a9501ce2a2454388031516016c01f8f291c7a1cc403cd039139100fe0268a31000a2a1c3ea8a9315122a340008481152a2a2c02d825110061f6450b82a7002a27f4174917b135e0d7c01f83550452022c35e87ef0fee1bd466a405b8eb61db46fe828c808308a470781d504b500fe0008015000a2a1c02683a3078a0f243b983c720ea2a543c0838d0e3e1b0c5428de5021100063ec87d5152604cc0208d3b151e154452f8a89000a2a1c4018251009a28c419f87e3142e0a9c4cc837305ce21ec4de89bf136e27044e189af195a32a467d892f12ea222c0b08a8d05a2046402183a300b617dc2fd8847114a2c2c3ad88d3127a230c1f28001007e1f342a58e071622376435a86d1085500fe4a585bb02da10b443e4001995a0b9c15388030002153401f894b05aa19ec35281af0e6e064202dc05b0a9a025a02dc2e701de016c5d8814b0a461474140405b80f2016a077c14901de194c1ff85b70a3a1e643cd87cd0a962c443574079915a22bc69b895d0a56187428e858b0ca60fcc1fe404394be285c173841506e2010c15a805b116e01e208cc119075a37d20b0c07122f63402020c7d51526297c0028a87100609440268a31067e129403d8a850fb2285c153899906e60b9c43d89bd136e26bc656894b125e39a40b685b70b6a010420983e482671f545498a5f000a2a1c4018251009a28c454a80e7184227245d384fa82433e0c23a4109889a2cba065ce570d75016628985070ce101360028a87009a1f543ec8fa313fa34048bd80cb00b2297c18f83c3070e406c5f99157152a06a40e5806b02122a1409083bd10d20084539816b0dc60e0c3d788e513be3fdc18080131d4e308c0f34121800a1f54549805914be0e1c54a8fa3009a27f468087d922f6032c18f8bf30786455c80d81a90396042423f84a5150e200c164833f04a22a2409089b712ae204c547835f10ce05aa084ca93150e126c389808f00ca277c539803d0602004c371840b03ce2a244718ba71b92414c782405981961f6402687d5152634048bd89fd000a2a1c4018fa304a62a3c08486f502c2277c02c8cc5092229cc04786e31156111c4de8251133101665498a95000a2a1c40189fd04a62a3c17d837307de1a84252847f0266219402c8a730dc622ac29088df0e620e8c7078dc1094d058654a8a93151e1bd4350849b064a129423f81330b3a3662099ca87100609444cc89b7170a31247a540cb8fb201343ea8a931a0245ec4fe8005150e200c7d18a8d0d9a04cc52f806f06e6094c1288a8f1332149c4de89b70e721cec6c5892f01960bec4d783bf099e254431d87d1055a0aac6b6842681971f54549813314be001454388031f4601bc1288999136e24bc5c2804d13fa34041298a8f0fb245ec4ef8301019634ec54a80e702dd04ce3ea87d7009a00141c38c0f10ce04ca065c7d51526340402689fd000a2a1c4018fa3067e094c54780cb077e2a52065ca93151a0fbc23f8a8700de0944544909f019504261ec8425077d01363ea832306de242c02640cb90060dcc4cc8351198e26dc3b38149170a032c1f8882c809b0014549801506de0fd41df8a9501ce2a241288a5f150e200c19187d91f460dcc4cc816106a226f44db863b0eb630745c2892f094a3fcc11c882d1242167c1d183a10212013437543f58fb2285c0f681d286df1f5c1b783d107e90dbe54987d715162a3c3998005150e200c128880f137a348c60e8ca906de0fd60f68c0e86df2a4c00282510fae2a2c39983d91f4a2a3433d86c71a4e10dc19183d905ba01ac7d28a8d1e7206a45448e6d000a2a1c35786b10eb6113474385f71a6a067c2c28a850a0a1c444a18e9e85031e7c17383ff05020dbc59c42d395f61d7c01e4271905609c474c404380860b4a158c3a91db2) (ReplayFast.packedGroup 6 0x131c018839b001603a408940af8002269c5ac8ceb0f81027e38180a5020e165404f84d90a023fac21886a90d3e1f7c0d0409f8b2a1f0413582430542006c25484ab08c210c204bc001014a2a1c55085450776012456b8d4b0b690236260850923a615c2045c73f124901de0008a9080e318a4102406f9b8a37043e04067811a1c9a02dc05d1f9501260248d6080a3000441f8169108d01360008c9502d2379a024c0a51526200454a403f861627c2016cadd0fc900a600d870f014a14ec2cd86290cee19bc255810b09ce17ca009c00114da276c813857f1915001e5248a87000e1fa400980e31425004e17f8c1313b5001e0008ab914da27b45128ad705fa3dca001c2af11ea3212000c7d90002004c1e88007000600b48714013800e000c01480010faa1f5c7d1802d13fa01dc17282e921c6013403d8a30800f000c014800114921e3c3ea88670dea2a4c50b804506d227240288a8700262a2415b8235152a001c5c082ed176e26dc25280c880271f5c3ea8a930052000c37a860113be00fc02489fd0026285c1808001149201144718a8b22f61b8c6cf81e6809300fc23b802900061bd4300801f0fae0122028c2870052000c37a800110ce00fc23b832f00a2000c37a802910ce00fc23b858f09921ffa028c0a5050e016a003c7d51526000c0148867142e2a5400387d715161bd43ff800114920da4154803f08ee01bc00f89df0092168c671917b13fa0c044d74007805200040288a48800b13cc2744003800e00143208a1700ce00a43eb87d5135200045248a17152601144e480050c82019c01f847700522a54607800305da012431d801e80cf000452482a9151a00fc23b806f094a2a146f28d9318de254c3908960800b01c45448a8d1aea20342c7802910d200fc23b808b151e1f5c76080670dae0012045cd75101a0f443c78e20800b277c0008a491aea285c02288e306d20aa40148a87007e0fbc0378a8f0fae3b042088a8b13fa20bc8bd8013060223ec0f38965129206ac3238e07000901c654487d51f462a3454383d1152a2a143058545000229246ba804512a600fc23b802908a23b442b9856100d63fdc0af8335017e1f5c0108b49234900fe539802900e20f4442a803f14620c7c03dc3cf07ce210404582db04f634d201fc7d900e21f5c01f870b0e2201ec3ea807680f72c244fe4077800210a4549403f8052215400087d900ee00fc2c987ff0d560b946ba8107085101de01483351b7d00fe1e8882509c21f646ba909f0002292403d8a8513be285c01f8c9280e31f5c0148001149201c403b809f000e129404b863d0faa09447d18a93181e01141b4878f13922a248a780c9136d025e3ec8001149202bc04b8232815f027c385878c813f1f6401487d515261bec04b8a8900e22a1454a806f0002292450b8233008a07144e48c1118c9025e014859915c501de0388029000228c403b87d51526025c31e81a70fb2438a04bca85152a00045248a89124627240228fa280ef28c43c68071000e129454a8029000229240578d6d08222f4a038c029000229242c980711d821f64057823280e31c4c3c640518666000a026c029000229244348855046500fe02289528053297c01f8a85005201440268a95014a2a1c2a280770fb2000473b806f0fae10444a54029809a2a54038802880a3013454a800100a23e8c5248361014a2a1c4de8b811ae9013601f8a8500ee28c47d1800114920144491804d139101be0008a49101620241a740438cfe122a014c029101a35d2014c029014a025c543403f8fae1f540008a49013e1a840038a87101601dc518855100de1f64028803f152609448a283952246285c52f89bd13860b9c43d8cad11160e9c021409f951a027c014809f014a2a1c5f58849012f2a4c04b8a5e813f01c46ba807714622a540008a49101212542a887d91cee01448a28a1714be0b9c022811f121224a44e481270085025e03b8a31000229241d2880b00de1f6402885d3151e285c0e689fc811720f48e58d3480ef022c03b8a8c811701bc54787d9142e297c028808b012e11dc04f83e113be052c6a38525014a1f5c54587d500a200fc54982510e662f7a04fc08b0fb21a8403780510002292454a8809151e285c52f80070eba2a1c38b89df0fae165c1128a8a812f1a84045806f00021f543eb8a731526303c77a8df7064624ec41c8f691a69022e037800114923e8c1548077000e2a1c252880b151e297c3eb84111516252c4de87d516362a4a03bc06f000207b43ea8ef5152500a60008029149101be03786f5047e000452487d9007e08cc01f8a950faa2a4c0008a49100a1f640288a1714be01141d48929139216f4639836517da17dc088854f0b2e0742037c7d515261f64028803f0002292450b800704a2297c47382a9150e26f46c58607152a214403b806f13be0bf404587d71d862b02045c7d51526297c028803f0fb2285c00382510002292447389bd1b162a1c3038a9500ee277c0a5806f10a245144028573198e17dc1414077800229243ea8a93008a254c00380770b2e167c2528d931fe501de428800114921f5c0ef91d7151501be65b803f000229248918d2a80db101c10d405b8002391a02acbeb1369014601f8a88809b01146ba403f9f4600fc01681d2807f000452483d100532a546ba8a5f075227f43ec8a170552))))) (q (q (q (ReplayFast.packedGroup 6 0x23403a80690002023403a89a307de174c0c38bfd190227a203ac0011346012456b8a571a9627b41dd83630a1901ae0528a87000e000c039800f0e62004c045801900ee2b740578075137a270460e89750fca1fa416c837d15ba0fbc06482e5156a2afc8e785d30e963a7c03181ad14f601ac75240c98d922a2a057cadd00d1022e00080130e8a1d0c0398003001e001c3b780af1522029404585730166021c2b68feb0e5e38ec2c084611e9e0b8a059c3ef1695022e04580b3016b00043f040b3810e315c0528b411e6e20e471d872f1fd615c2057c0070006003c046807700022ff44f489e704923202046c00115722acc55a89e50d92468a03fc00115722b5c52b8f7313d901d67818dc9149d004e3a18019001e000c003876f014a01dc03a8afb0926004c3d887b50082022c03f8afb0c6a15cc2c0846103f62c5203fc76f05a501d603b800315ba003c003807500fe022e57b8a39190228ea03fc07500ee000c56e873100e6001c3b780a5150e3a1c1ec8cdf1ace17dc3d8807f015e022c4de8c1d0fd20b9416e806b1af20232057c073000601dc56e800700d1023654d8c811265022e0248251101d01fe1ec8be30d1101d603b800315ba1d0c3988073001e0fbc3b780a5150e240c03a86bb089a01fc5ad803d108e04dc2fb808b17de2ee41c48d7681172b74128808b175242b2045c04912a62e9c40789c680ff1dbc001890300ea1aec03b800f0a1e3a1c56e908a80eb1dbc37c87b119be20f435f883f027a142c5b584a280830104616803c80273a1c23c81031a69003e000800700e60124001876f014a2a1c0098a6d15ae2b0c7408107001e2a8456585450cf601d43988f210002352c1b38cc080eb01d4000807300263c8453640758002001c0398013158629b40078acb0cf602945438107154215143b78e810092000c1b3894d12aa25a404b40738e82212c001876f160207ac278401394be3c84003800314be041c56e800f1196297c0078003020e2b7400380131b1a294a009c00f0006041c56e8007014a2a1c009854505b1004e0078003020e2b7400380a5150e01a40098dad0bf2334a034cacd19022b12009c00f0006041c56e876f10b2001c02480a5150e174c00987e512de1b141be864f053e413a009c9590b6e2e9c1ea8b8106822582007c10710b2000c3b7897d171a39f403f400b9c2a2b72001c76f10ae002c001883e8017233410a40038416000c4668857073a1dbc1c8800b14d20004001876f10ae3474466839d0722002c51d8acb001e18a401e812f15ee00045658489188a45a2007c76f10ae3c2c00080030ede215c466839d0722002c5658a3b05e6000413a80a5150e000c3b788571a3a2a742a28acb159a01247ed872f0e6212b43f489b1091245a42e8806880170294677813d0c522f9413a8e9304b610cc38e400380020e8c466876f10ae34741ce8007014a2a1c350800b16b6035c02480030a76003c51f8367154229b452b8ac30a8a19ec4b083811212157c02389ec801f1dbc003839d10ae23341d1800b16b6035c001853b001e1b1436487bd0f8a2b145288a3914ce1cc413f82f30d71003e1ce88cd00162d6c0078a2b20122912007c76f073a215c4668d1d0026003c51940138ede001c1ce8857119a0e8c0058b5b01ae000c68e80a5150e151400940698a76215c2cd86790cde056c314801920ad004e29d80490d4201a4157900914ce19ec4b089090026166c03991770e8e27e2039c70f1f4101a629d8a2d0fce0e7c65b80478e1e006c2cd888280073474001400fa0122982001c001014a2a1c007809b00921904034808b011a0d9c5508a7f14da295c56b8ac30a8a1b2c1b1867b0ea6000c4b08949129606cc0d8807500e624a44bf891b01ea0d141a380c5008e232444a814f04620fda023c8eb10ee011c755408d9d661f9a045c001147e2b9c75987ea80d300040348a3f145e28cc7598d0280d301240528a8700ee3acc1798a4514ce297453082af0cf611442a2857b12c20b32007ccb7011601245188001001e01a472c8ac2811700040ff854515423acc81387ea80d300040ff800f0fd62b0a007c00103fe19ec36d836715423bcc4f6400b8ede399a003c00710ae1dbc005840306ed002e003885716a1001e3b7873f0e4a022c0528077000e2b7400583d31e52003c790808d0fbe02bc42383570a16067c0808feb0a9201a457240af95ba0f64572408d8ede1cfc00583d3000e01dc0468724813f044c05a408d80922b7425680a5150e20942708251011a17dc285807f1b7616d41af89551382204c549408d9d0e336a005c001001601dc0038add0ede1f7c41e8a1710b20d2a005c00700ee1dbc39f87250116029428584d7086205e434f86c50e06463a003c0770ede1cfc392808b03d6001c04f8b59001603547a687c080171dbc39f808b0e4a002c04f80a51a6a05e4423808d086200f434f81390dda2c4a046c76f108e1cfc04587250016041c2848391010e15c2005cafb1e5208a401e8d350119001e39f876f03d6212c08387250116029400588470806001c1ec83dd06a60d3401e81670982142425b85710bde02d47fa8112800f1dbc005884707461cfc0f5884b020e029400087df0492001a005c73f0ede07ac425810700ee1c9404580a50c6e34d431a81670452035410e80af0e061f042f784d90fbe) (ReplayFast.packedGroup 6 0xb362c884b4857b07ac32f41fd817e07f4339427b95ba2bd2055c1f30e4902560f2870f053e09ec055877701290ade06c822482c31f940b08c13056e27a2045c08b060a278215bc30515ea27aa150d15718be0b7210cc2190439092e01d80390eee1bb480e8549108a1f0423482a10496318434f402b805e00ac11742b588d610d2156c6ed09210aae0fa81fb00610a8e254851111050a560ab8b6682e721ac0b9428f81be081410e42878a66080433a424384860a441f54283949a00f2140c53b19e909e6382886b053e055c600841e84ef15cc7b5810684eb234429c8b6281cb00f435b827701c9079e0f38c5d0416124205bc159016d039610c835c80130394004805e84e715cc6f9807e83e3082c0f8803c81df2cb407780e71d7227f2138c49d140e1ba453e404d8a360132136c14915f909ae56e87ec84d304446ff42678caa27ca130c305149201144f7419797ca065a12dc6f71b69094e0e58db484a305e401e424f9e6e09e45a0424982b607ec338423f840207cc32f40eb936e3c32063c0eb051d010e0638042846b0c4c13641d58dda0752033cf2900cd08c60158c38845f16ac2f940098b560022072c5ab01c908ae2d584c6844b1734543421d8b922a1a10dd111150d08668e88a86842b44a45434211897e2a1a106c5c3150d034e0698a8681b3036454340df81be2a1a105c62f150d081630f8a868403186c54341ff8c322a1a0fdc5e5150d07d62f08a8683e7130c54341f18c562a1a0f6c4c5150d07ae25e8a8683d32034024899883cf00342358cc882ef138c0bb41e3900209c20efc3af0579075639f83b283a7200c4d841d18dee09820e7cb4b00ed015602a807e839b0c5c52141c1862e10320c5c70f1949010656d804082c7062c0b141b990c60e5a04ac6ff012906ce1e58f9683631bdc23141af8dfe0f7a0d6c6ff1b4506ae1899198834f346c555419f8de214b20c9c863194d06463bb8b828317216464c41878e123ec20bdc327103902a637880a8815b1bcc05641798b1a3f42052c579014905d62448040815f2d5c057416f80062a520b6cb6100ed05ae5aa8b2c82d3458c03b4167a2d201020b0caf31659053e22086a88263006c2cd849f0261052e5b38eb88263071400d81308293339450b41318dfe04c414a85d4826f173c543413387ae0b72098c1c518e208447478d68824f32e471481c1024d04be0968a1480531c3c7eb88570051049e043832105bd0496404882c8243160410f405ba3a6016a08cc4870fd20d2417c89e880672c7401989c8800300041754111800206e2085c001176904260008318812300040484107800207c2081c001049104060008bf481fb00047dd40f98002126207ac0010cd103be00087a081d3000489840e780022df2071c0010b41035e000833c819f000453640cb80021692064c001067102ce000833a815f000451f40a580022b4204fc00110d9025e000887281170004550407f80022b7a039c0010b4d01ae00089ec80830004565401380021c6a007c00115c1001e72683cb11ad000e0008007000601040078a9100022b7c0cd400f800e000c0078041002601dc03580b280df1d2c517406b95160fbc02a87e50fd2320436f830b04cd0156000824902ca1602009c76f00aa004c7b38013014a001c0018073001e0104035807f01162d040378076811700041f7808b011a2892045c00107de022c44289bd1b160234561898314ad02361be8ebc8117000456b8a0b158901fe0018073014a0942035c00107de42bc03580751a9501ae1f7806b00eb45dc80a406b8002295c504915315d1004e02a80131fb501560008041000e1dbc69a884700aa01ac01e813900ea123c38c40758ede0154009800f07de029403a8feb005e136462340758ede004c392406b80020104009800f07de001c3b784610a12140c38c872b0f82090c25040558ede34d4423805500d62d6c009800f07de1dbc392823900fd01ae3b78d35108e003c1f7806b0ede211c02080730006003c00380a5150e01d42b8407f8a02128203ac3a3010e01d422985730ad101be8c9901480ab00043b78d35108e0e8c41e8041002601cc001800f07de001c0528a870d8a1ee438c80551e5201bc247808704921f9403ac001141227b4183807e80df34d4423806b98520f8a02ac0010e321b1469a884707460fbc052848f0ad230a42b9859502ce00f412885ef0a2a130403290e700960f8c3f2800105de130425b804915722b5c4f6814b1bea0d7c04f404180261dbc05280551e52383c0358afb1a6a38bc0208e8716da3a4a035c00100261dbc02a8f2900ce383c06784ad00e6000c02480a500d601a471c86f91d26073c5f7835f00de2b5c6a580971652204a037c76f0026033c03580690d8a000c016406b8002004c02a8e0f0ede3ca4067800f07de01cc00180a5170630f437b8bf91032117c5ad84311fd634244238bc7020213640378be3026207d40f985370b4a017c45d406989ca1aea02ac0010026033c256876f0e4e01cc001800f014a015471d827302f600bc7f58c3f17f21b1437c81cf00d215d43f28001014a2b5c52b8d4b012e2ca447340699a6a3a4442340558002000c61e8b7f0d8a463c5484013801e0fbc00180a50e8a004c03480550f6207545bf8e3b16c901a6000801300e6000c0078007014a2a1c045806b1346)) (q (ReplayFast.packedGroup 6 0x1245378a5921ee0aa41b080f319ee0d945e581170f52085c1fd825f09fe23cc1458023004e08dc2ef82b082370ebc08d433182121f9a18fc3b10fcd0c6e37c84b50eda30fc28d8cfd1c5e38a47d9856a85db1cc417642e78df21cc43b68fc684e71db470a87e904e62b7215ac76d04e714ec37b842e84d70a5c01e42178092289a0eec2e502d20cd468541b98206062c03f41ad90d6057c63381dc81b3021c72681dc80cf036400c806683271db437c851b05cd053e19081ad026102d600280b4829707b415a40db83fe23b204ac86b053e0c6c1a1814a811b037c14783c10555012602480058fb600144fe8e0d011a2a2c70686e10fce3832046c0051a16374a03dc103057e160202bc573020609cc5828087063a085c6f640058fb6015c002807b1519015e02b808d000a1f740b4807b1c1a053c04a819301b606e204ac00500ae02343ee8e0d029e2b740b4807b0e8221841358095090d09ae56e81b9a06a1faa02bc005011a0c6c14f886100ae40641e690cd0841015e1a28741011a0a7c43087c300ae2d64620414f8fba1f6c002826b029e06e47069035231d06e6046829f0e1e21846018b8b0e82015c76d9019189e32fc628414f800a0c7c046815f029e0cc42c881b90a32133218fc005011a064c135831f068b02343a0829f10c20c6c0d98343203200f429990bc8687055c1e68420863f383481a8107068d09ae03d8004829b0c6c5d2801f18d101ee04688610eda1d04345404f8b1a0d3a002ce0d0fba1f6c50b80051a1604440a64005811a013c0028be7011a213c18d807a829b013c046884f130e0c7c1354005800a053218fc695011905360079184800b013c04684e9000a3b7c5ed884f0efe10142588cdd0dfe00f4287831f1855013e3ed804e804b38ac3278651113e00940a642318d0a0a82106c20d03e608c2027ca8f0fba013a11ec685095d013e5458343047a013c0468345046632ec03f858105b7021c1a982db1c9a3f021a2c04f047a0d0c36c834514910d4e2ca8b04868b0234745802c86872a2c0278323820632ea134c9df060a285a11eca8f0fba0c8c1348a51009e08f40b4823316062afc1788203024109a63ee8269002a0232191c32315f90b163f28c1f0fd2306c057423d8fba013c068c103068503360f68136809f1f6c1628345011a1f74066804f048a041c0bc80d121c50336046857303660d4c0af8245219208f441080cc86a715cc0748107069f382c128404f868a023443180e9063a1f7402790e2869b1a5c4fe40cd811a0c6c43186730cf214d4282868501990b1616281110fba4612162c3450fba05a406d82c50fcd034604688630ee62dbc72985ed01a1036e0468573219203a400d823d0662036a1a2c7db06890d2e6618af50fd229ec095816080970cc402540d181a246ba162c2c502110d161a28349801e1f921a3c1690fd50d161a287dd0fd20b945478cbb143e342c19a821e868b1f741a1c1690fd103460468385078e208c1ab80d116490d063058a748457136c11542d18c4e18a47a7903a84db087c078c2d10fc9023603b87dd068609b407883410b0201fc70a87db00aa02321a1c7db04da03c43ee834285e728c41798a5e868701dc0b487e90b0201fc70a8b4a86831f740a487e883f30bcc5fe874b1c021fa44ef8a7313fa080c03f40f180ee09b40fc80f0867f428c5298a210ed620ac12f87a883f31f6c3ee8149151607e4151cd4d151907e63ed8a8b0fba285c5dc8e0281e338343ed81cf04da1f7407887db02d21fa43f385730d8a2c5c6168107076231f40fc40f18fb609b43ee81690e82217c07887e9202a1f9c2b980e921921b1429d801b05461ef2078c26d0fba05a442f87e90fce432419f86c501e10cfe37b853b10be15cc074833f003622345b384ab08be1ef43aa8448867f1bdc29d857301d2006c44681550956117c62c867885fb0bcc51786df147109b63ed826c81cf2d7c18840cf819e0bf4073806b024e27f219ec9f7024e276219dc1ff0ad10ce60ff856a858b1634362800f08ca0b1219ac6ff0ca909b61368076866707ac276426d951e1f741368a8a865f432410f4327840a00f2192c9fb024e28ba04cd047171204e404c43238fba05a218fce930efe06fc00986ba86332acc36f8a7685a304440d7800e84df17e42fe8aa484230844168420f958e32045674195832a09ba104c20f04121c3c1c74093837a024a137c1bd1e4e0b7c104813904de0fa2038cd5900e10c1e3e883430b6d0bfe71a8a4685f707ac39642ef83da1c92176cc3f178e371c67f42eb808a3eb216dc15305b508f6431823d0bd631d429a8b8a841b088c8798773041a0d62173c6bd037e0b9a174c59103f10b9e2c88e29059a46fa11fc1f3046208fa171ce0f1e521c940f981ed03d61dcc01e901f1a110b763b2855485ab2d9c35d40ab8f0202aa025c15f0b36012a11ec8631e56208c14c85ec84731c9411c81eb006107f665a872483f338a40fc406781be40640334095812a015a0c7c8290a2e193a0c0c68d0d2619fc11e818e829f0a7c3ab886105a9036e0af8863164a3bac0c6882111fe0a4c71481fc8097006c37580db0302012c22f814e840f020410342db810a165406d42d980361c24297859b0dd6347c67c42d587320632169cc7d007908fe155823e85a3080432f40598ce214fc28080590e55) (q (ReplayFast.packedGroup 6 0x2145b18673027e14e4082822e811b01a402981b9016a081c435815f021a0a5c34e8cd9180101a60dc80b500a6023454681b9016a09e40f1405380ee2a541a38a171492014c0518115004606e405a86870fd201142b989c90fce01a406d8e0b01e6059a06dc0451252125406d8a691476237c6c5811a81b7049c3f34069808a27243f486410f1e11dc03480df01b6182c74440df808a2724494830714d1036e02289c90fd20edc307889b12be1622029ca9500a6285a054c15710d614ec06d4053814606e452483470fd2014c08380a92191014e2b983690552055c435853b220e036c33b85d101d217dc09d83890066014c518831d0175036e312858d0ced028e03b80a301be028c1dd80a301ca028c42e80a301b5049e36983a081470d1c50b8a95037202d4381853b011a028a06ac1b901aa02d2034c09b00d10356381853b0e7e406415d87c102f2035401e40f381e60d943698340822f294c5258937148d039656785651505037e19c85650669036e0dc8a490fd2041c054ca8d0fce1b4c36a82eb0649028e05a83a51492297c49483a91cd61cfc80c8eac811b1c0c11b4069808a24a41548a5f13be0ea4051402380ee02d401186ed0372049c06d8069040a037c0f380b5011a14ec14781fb05561d4415a86ed053633fa034c15d0dda2d9c054806903f60aac3a8819d033e00f2034c0a916ce01a408b40e1838641ba034c0db0dda080403440a996ce0234376853b01520aac0708291053637040c88196815314ec0c1801d015203920c1c2d32026080410881bf0431057604680db0dda057410280df0306079e09b8e39187d060e0aa80df040a1bb429d859b049219c43a882ab07820f5c0c18cfe82bb1bb45b3815d033a00f408b81fb05561d440cfc2910f7e19943e0411796ce1bb401e80db00d2045c376875108e611520cec08d01b61bb4299820100d207ec155875101c2092c0c1c24d048501a6034865e82bb14ec2cd819f01cb0644072408d82ba0f1c046415d90d61bb45b3818302ba06720c1c86b0dda2d9c0c1819d8ea21ef43df85391b95060e43581fb07060a1c141417390d605cc80f818281b71bb461680db03ce039414781fb0eda1cfc11c40e58dda065c07240db8dda30b40ff80db18fa00f406f828f026e07ec15584450ea20672093c1270372008c07c80b508722174376853b0b361cfc05582b519fe31f414d803d0556081427e41278372008c05a86ed024e036c103c1070fd1049e2c8820681f302d4033c86b0dda36bc07d402380ee2a340dc80b5004603e4033823f14be2a143f4849701d2431c4fe80478a76011a033c73f047e019c0ff821d026e07ec15581ed0472088c80c909708e103e601181b9016a1cfc11f87730452406414781f5041a0aaa011ca95004601da027c86b0e0a0a7c1a182368047008c42e8023037202d429d8703009e0d1c50b9145016a2924022892913921fa42b980e914be0ea41b28cf707f217dc3ad827f0492375a027c0b510d61c0c29d873f046e0a040ab8205053a0aac33a4023942e1e3c0dc82770046013c8a283ad0aa21904524804513921f9c3f48107024e12541cc821706b5008e50b802303ae03e2027c04f142d085e02289c912120aa424a839914760d9c1ce839b0c2d013e13b91450f1e1f9c02783bd008a24a44e483bf14d2085c18343bf8daa27f21deca4514a6125c4fb404f84ee1f9c05a914503721544320878f1492011448489291392013c24a8399147629a41cd8306873301144e4892905d60edc51682170731013e29d87030e7e40c402743bb9442159450a4277816a06e439f83bb03fe336411b82770fd10eee43581ff233e0a0414e82aa85c71b5436989fa846f1cfc11b41b9837201da115c6ed0eda03ec39f82e30e4a0684451869f160e08aa0dcc1b900ff02d43f4807f0b0226b408141b9837201da1d9c49713f906e60dc83ad951a078e60589fc837301dc54a8a8903721fa452f8055142e0d1c546837314620ebc04e8bcf03c50e9e1a383a5808a29220dcc015037108a60338ce70e4e1c9411c82ef045207cc1c189888373285c5248347151a1f9c3f482eb0b0206e451843a185d628ba19fc611024904067ae83db16b62f1408042eb808a242417586a71e7d012632b81b318bd00960248024860f012419f418f80920c1a015c049031d0016002802a80530014014404d800a0132117c005045d0986002826080a3001402842b980920ae21cfc0491781031e02480c6873b0124725439b809236ca1ccc0491cc10e5e00288b4872b00145ea4391800a2dc21c7c0050b950e36002877c84ab001412a4101800a04021c4c049081d0e1e024844e870b00146074381800a2af207cc00501f10dee00285e886f30124660411d809204721bbc0490f250dc6024845886df012458c436780922f2a1b1c04912910d860248c2086bb01244144359809220aa1abc0490b6d0d5602485b486a70124416409f800a027a1a7c0051481025e0028096868f00145494345800a2b4a19cc00515990cd60028a80856f001455142b1800a17d2131c0491021047e39d82628147047c05190628517019c1ab91c30ee607c40f9813684d70f6479a8b4e84bf01245d3836b0d9219ec60484d31b1e370c758423790d640643de87bf0a6609aa103c2070671045e03482b681e745cc52e4023800a) (ReplayFast.packedGroup 6 0x2b417090528083001c015800100ce05a40358d0b069a28a47458041072e2842035c001051202d2033c023000202d4015806705961f9a033c8ed08ca1894113404185122fc2015c0410056034202ecdc9151101060158169008201162c087e8808300040158169016a26b4178402b8056285c00380011e2e342c188402b800e0114511804102d20b940158add00021f9436286e704cd01261828007011627ac71a89dc808b01040b480011a1600ac56e87e50d8a368a020c2f1005700ac119804102d2342c8d4834c8083010408187e88083000405a802b000e1f9c4d682708057000401584d102d100ae03f8001800e00ac1a28339142e00044ef830516050006003802b068a285c0008d0b00810006003802b068a0ce436791850056011415b80b5000e0d14000812b1c6a0cd2022c001000e00ac1a2833901b205a4581402b8056000402381691442342c18289e901b2008c003805d016900ae50b804702d200ac68580230d9e000402280b5009204ac8d9404981d22bd2022c04702d20f0c00080490f5618842338d110ad100ae02383051a16008c367816900020114033802b17ce27c4552812b1a062a0a015c0010046011c0b4804500ce00ac685800700d615145f38a5b19a22b1c33d873306c603aa035cd0b071a022c42d815f00e1019e68580d9060a243c4f840458056011c18283031a16008c3678169059200041f7875d016a019c022898b133a27243f2835d0b0e183c308808b149604ac1db8a751a6e23cc035847b012901ae11d80c70f450116685804504c204ac08b40678eba1b3c164833d008a262c4e487e506ba0edc30785730bee18442b4844d012900ae023802b002a342a015c2f5152a0bd4023830300461b3c0b482c90002001c3ae806b00562a1403386150c261f942a9809d1316272435986ad10620994046409d9a1605a4022826102560bfa033c75d06ba019c4e4402b8eba1b3c241838d008a262c4e487e506ba0edc015839f0aa6025635986ad011b05c40da406b9a1605a4000800703fe32e40b0857306760094083405d8696059c0958174808326445818a04805718541dc81248047001c54740018002001c0118a2102d6320a011c0070002008c18289eb13d2040c57a40238046000458180408047000400388a6800300ac011800100ba01ac4c88a0480d700040038d7080bb00040038d711591008e0158023142e342c0dd82f0804700ac00382330046342c5108a2314223a2c13d40238046001c54a802b227a2c0c34d402b805605a4023c0070ac500ae003802b15ba3332015c2db000e3b1c8c740239d160bc2003c007004600ac0a4876d01dd00ae0158023000e05a482c89fd165a0c0403580b5000e1bb4011816920b21db407d822b16fe1cfc0d08e3b0d3e25e40e884448057001c011816920b2342c50b4007800601dc50b80070046342c0a4816905ca011a003c077142e001c1348022800f02d439f8007004605a40a48d0b0e0a0a7c3a68b94800f008c0b48007029202d454a83471a16005439f8d0b03ca06f4382829f19ae006c0c38add1c762924022896f13920174544826f0ba600aa02ec2fb0ffa00c40f689a5016d013e81a87e4800f008c0b48007009e2cb40678b2d004605a417281ad00d60c0402389fc809f001c011816905ca05240d6834d008f013c05a403786da17648a7400780ee008c0038268804b117423086850f55001e011814902d23a2c0038a1d14423e7c0c5812e800f008c0b481491d16021c003809b016a0b94685818b006e2a242c080250672357419a40258b02008c0a483ef0f1e2a342e98047008a27240968a83076e02c402289c912de078408e8024808f04b45234037814e0a7c382808703e215c46f586850a22119c28187c10ea2085402d4007829205a472680071a162842011c003004500ce2e98a8880472a5403b803300ba00dc0238023068e1a8405a868700d335fc50b8a8514be28c404682a70c1602745d183af1b160d840b88ddd03b100ce01b80690066011c0dc80b502e608aa019c05d006e008c54a83470066182c54240339462285c0198a4880bb00dc02e806981d201a202ec03700ba217403b405d80ba06e4023814f016a14ec0ea4067874e285a02ec0b50372011c04a822b016a06e4033804680a72bac76788a1149500de05a81b9008e014c02e80370c4a23b408380698fd201da01bc0370dda30b4174405d816a1bb46168b67007a0ab458686b7123a31f423980210192017450b8107087601da02ec6ed1a4a164404080bd0ad601743a8845480a706e402380b500a603e413c822a80a721ac3768c2d16ce00f41568b0d1cca1adc48e8d250d7a121414b8c7d199614e4010875104aa3b240598591010203fa023c07700a621740298069004606e405a8a17152a0d1c5468a5f008e0ecc52f40479afe077c51884390e0614ec2cd8047111a006c19085110886390c018815b05b1014e54a8a8d0cb22a341a38a17037202d406a806900a6008c52f80b901b6035c05180df811e04ca06dc62501b502e62c687030a7602e470587e706e6277c518809d075e1a9c4438830817316343128155010a006c33880050171036e0428bdc8173110c8dd80b881ab2a3406a86588147051452f408d94be0974518406980d221740348053004606e404683c7040e18940ab886b0b22)))) (q (q (ReplayFast.packedGroup 6 0x960128a5e8093279c1858a66807f00fc538401793d20c2c534400d8082007400b800d005a27f418486d514d100360008041075607341278b41001a179c6a78eb4802f000400b8add0fca1f7c1c54017800200743ef805500821f9481a8165002e009618589de803b0d1c0008041003a015c05f8057017a015c00e8049015200740128057152a0a942e8804702be21ac62285f700820b946bf80c71a52074c4db84ad170a0d4c1d1841d034e0322063c5d110d60b940af8731018e1374064841d079a3dea064c35f19460d42063c00111a2373c117868500c61ca422b82c68153000402b801d008202a405fccbd057e012602491b28153010402b82e5004a02a405ec01d008e03a422940b994060c344f340a980020614435815f18ce028433a81f50556234414e80dc81430804193409381d21f92047c00111a21ecc71290d704fa0a1202bc01d00ae00043ef80e90335015e00087df003a01f4015d03523650076000802510d60104172802b003a32f433e82bf0b22057c0108023817e02140868297084610841af88d1074605dc28c401d8056009402082e5048a008c0238057000b0004122801d0b1a02a40e387fb011e001427388d1045e068c8db408f8002163405481c7048a00743fd886b233e223c714868512ce373c21f84b88047011c122802300af041c229402b804a0104172802b005e013e518803385f2277a017c0010b22057c59081b7005e04f41f688d10a722ac428c402f800209d40db402b80020094122804105ca0a7c43583430366094408387df00561f92012c001005e009456e87df0066023a017c025005e011c03c402f8002009456e87df041e00040038025005e1f7c0278add07de0104049826f0ba6090405c8d7f13be015c60e8ca9028e3a9c050857712de25b45458a8d170a097a049cadd119500be023802f004a01e656e8452805f000401287df009e0104172807903d600bc3a180931fe102e654e8a9b1e36278203cc001004a1f7c027804105ca01e40f681f3000206cc0498129035501e6000809300f2089432f8ebb185606aa03cc1b306f60ac4082822d026e14f4397405794a6294478d89d8809f000456e807d009d0096000802500ae1f7c03c808f8232000203cc0010fbe009402b8033857e013a012c00100ae00943ef8452804b000402b80410fbe013c00081b3018a1f7c14f82e50e1e0b6c01280330172232c05e873100f2023a062c00118be06aa05ec5310ee21f02047c0010e6200646e48393138225d40628b9f0bfa0e8c32881410285009601281b303e215c4047803d0a6202f2062cacf1e362b1a05ec771059d02e64f48c8113cd015e02b807b000102de0008315038a2e245d2905d003e06540324041808e0102059c00106260b7c5cd8571079a2e1a055ca5d0dbe299a038d05f080101060388041066101164a78a8a808301c442e8071063e01040228cf1063501160388044813302640004059815602dc0ff82e90b22057c10e82bd0f0602cc02c40b780020bd404f85430666234405a818d02b2018c149811301a600f205ac00111a200c40bd82990332017a059c2ef016600c48898221043600f2059c2ef01a6440c10a40b180022d0479b81cb17ca017c87040ad8eda07f203fc001062601fc055823c80e300043ef8071012b05b43f34089834a000203fc001062602ac34281ab0a52455c1508ebb039600f4044813b019901c604a807100fe1cfc2e04095808201c403f827280e300040568071008200648e48094814f000429d86f70b360cb400d888d20fe06c422f80a700be132a056c0710a76010437b8cff05361db43938e3b16fd029e5b3902f0079020e123825302aa020c05d805f0147117c61f409d8002071418a825a80ff0004020807f057e025604887e8811b21ac0ab82050215022e000884d052a389203fc06d008101c61788e15008101b600086f70626094c61f8191048e117c04481aa80d300040af832910b60f3c11a8c6c80cf13d4000404180021f7c020404d83ea0af2025c00102be0ca42c880be80930b8c53d86e91409011e3ef800080830a8c545402b801e0df481a81b301520942011c0010b1a382c0e3833a802f29a45338a651e36276a003c2b3000301dc50b83470002052405a802b000e012c00b80410d8a2a543f4831121920b0402640178092011c00081490046010400b8929139228c41d788310f2e39aa00bc0410096008c02480470002052405a868700561a845d381e906de0ddc39a879100d20dcc51883af057203dc00b404b8046019c02580b5005641ec54a404b8046012c033c2cb0081012e0158049008e00040a480b50de22474232875b0d8206a451882a7075e0e1a024c0490002052401580070fd210e407390c8809300040a480b50056001c01180670fce1b9c024804b04e2084c5064049804600040a487e70dca00ac036804880cf008c05a802b104a010437386e5009227f4025c84515fe354c33640498056001c8718b7914e5011e0008a5e808300040a487e6805701dc0008149008d000603b804100562f6c00040418082285a021c0430bb203141ab4027804e0622021cb370bae0dc40c7837900860d52020c04b02d2010400081dd1a16012403380b480d70ee419f404b8096001c188404b8096010421c404b8082000405a802b00962172033c1c5108a) (q (ReplayFast.packedGroup 6 0x2e5c00390c9003a087a003c3470002001c0068029035e003c3f28001000e003401481af001e000c52f8a8f149201144de8d2319522a2c0008003000e06bc5468029151e010417287330cf62f0c693817f086e000400d859b093e2e5c16885f1007a14bc07e844d08b61ac40d4855d041205f2006c00d003a0482006c001000e019c56e801d01e1000e00087df000e00340208027197a358c020800d004e02e400380030646004a013c0010fbe00340038041004e07dc0084027801a01040088001000e2ffc0438add003a09b2006c0010fbe001c020800d004e4344015801d185e32ec31180e880570104013800d21a2001c0818cbb000630ba013c0010fbe000403e801d000e1a54090401d8006001a006c0010fbe0004006801d01d2001c78b81630691007600383cf082e34d481e80c4801b00040038bff1e2e01f40438d8900d23b1c01640078082001c00b80010fbe00040208007003a32dc0068027038a411c5c480890bce29e409c80b71fc211bc82a4027807e0e4418583948047029405786d913410076020800705e6001c006802f174a2d7c04c800780021f7c0034011a2fa27f2003c0110082001c00e401393d60c3450340078002003400382bf065e00040068011000e0afc009802100820b94015802302be1644166804b01820cdc0428027000200f4732847303920b0c20c4027802611b482986ba800f2a541a3800d002204443f2800700560104172823d09de008c12282c90022057c04d800d02220fbc8648a8f149211dc01889bd136e348c5c2892f1c3600cc0358d371616244c498830f1afe386c5458a850e66009c30580431d4500ce864852f0ae600ec050867105561e040f98978806300ac02082e5047a008c12290c90a5e11dc524800d151e15cc277803b02be190400881110f2a00c401b8033139627346918cfb13fa2a2c3998d290bae226428f8d870f4a076c6b74033806e386c0358b0b1516047c0194031814219c42e88d290e6201fa011c00d00220444746800d00220444016800d0242000412c82be80230004006802f00620044048804705890046000800d00fa011c197834700021f7c54a8001001a01f408487e50002003403e8109004600bc0eb83ef14922a3c01a89cb139227346918ba719f60044003879514e62a2c3998d2904c60db42eb818108fa1e743d28765166900460ff8010806b000401780230b22003454780311492386c03e81090d42075c62d8a31151604941ac8367055e1ccc2fb801100d60b7401a88dd006626f46918cad024622a416b403386d634a401b85d7166d0046000807d009a0042018c001005e00343ef80310122022410f403180021f7c011800d00fa0914197402f80021f7c015c00d0709008e00087df001a008c09040118002234422580110296016405a810f020a479c02d40238002008c00682bf00f60b12011c001004600343ef8089021200ac6a087e48057000400680230fbe02240848ba50059008e00087df0046003400783811b420e52011c0010fbe0004006807d1d8e2a541c08663071d0036020800d00560bca00fc2fd0155006600091c90032029a006c0010fbe0004011802b0082003465e82bf00c9003600080230056003402082e50df20a7c017886b007230d40198031003e0ed43e287c716ce023c275815700e61462018c00105ce022c6f8884d06be2344275875b16ce098c018808c80730004435829f0df201f459081b711a214e44b9881716ce04f407a402f808200ac027802b00460034017804105ca038c000829f0df202b400c806302b222f405d851b0e0100c66138052805f000400680230056010417282bf01961db437c802f0146000414f86f9178e23440248bf916fe12340f787c1058e018400c402f80020a7c37c8bc711a2011c84380e1192206c471d803d006205444b5802f08be1c9c22487b5095500be25487b518f1008e000802b00820b940178cbd0cfa0afc010803900ba21ac0af8591004501760238001008200ac0178cbd057e0ec403d87e4807327f417b834e805f0104015802f009d00ce019834e805f0004006802b00820b94017807b02de1be401c808501020b5201cc04105ca012401c8346809300040df825680730004023829f00fa1be417680390092146c01e4049809211ac69285710eb6082c1468a888093000403e805f1f96030c09a821b17d201741af89b7122e29243f28d65063201bc51c40398df230b2015c0010fbe010401582e5001a00e448580490756019400082e50dee166c041404980021f7c01c8add008200ac172800d121627f41848e9b14cd00e6000802b001a01041728039075637ac12785e71a9e021c5d580b08073000404e9047171202dc2f38a78805700043ef8001001a4164015809100da0122015c00d00820b94015803920b20744032c3b1236500e600082310eee11b43108c89016601c403284b31b9d00ae023800d0056416401c806d0762305201cc00d0056416456e81d1009100ae006804105ca08c401c82ad0002003401580a90122012470a800c815300ac0e880578b0201261d887e480571be45bc829f029900764fe830d13bd003600e800d05e60102006c01d0082003400bd14914bd0036000801d0082015c006801701261b243ef8048801b000402b800d0382011c0154057800200740068b970082) (ReplayFast.packedGroup 4 0x2014cf370001009e1898000804b0dfc0004021862a000200dc3170001006619680008017011c00c800900360ec400591770fcd002e00d800b00320ec4010801f0fca000418b85732192127c79b8087049e2e1c5c9401b8032006c00ec00922ee00743f3401b8032000c00d801f8012005c80a401d93fa1b84545401b80360002005c01900ae002400c801d22ee007c00587e8803f002403a401d8002000c00e801b8dee006a00ec37d0fca000418b800319e62b7200dc24707ae1de200cc01b0032002400e9035002a007c3f48193219100760068001172e46ca00cc01b003200040e0800c8037006c008c0110019006e00480550036066a00cc0190715006e000832d1b290056000832d0d8a195481a40118012297c5458a89071607e4518400d928e002600087df00060034009801100020ca41bf82f517420f24711845706560b1c20c806302a60022008c001001a004c001801506ea2a3c545801115f90056000800d0026000c04f8015057e048200ac00106520dfc1e1841b06564672006c013002a00841d8800d0fc90056000800300260afc74581d106ea01e2009c01500050036000800306fe1604864815f10d6012c52680850219001e000837f0515000e0208003004a00043ef80030082005c003804100060bca003c001001a))) (q (ReplayFast.packedGroup 3 0x2485b87e50006008465880df0012040c128810680130034004800b002e0c42006c0090016011c0078023001a003e0078019008e004400d8009026200548d9400f808e007c0078009128e006c0058009000600741ec826b00562cf4028401d808e00b2007c00b008e003a00dc04700360074014801b0012002c1018109128d00a600d8009039d006e0088003003600a46f580df01da2f92011c023012900460238011008e00bc018803300162b7408887e48067002c7188271231d00c601780090016011c5af8120805f011c0178add00160d22017c0470012002c04b8003020200b6005838480030244000402b8ef2) (q (ReplayFast.packedGroup 2 0xb12005c0130012001c0008bb919b5001e023838b000b011c00240038006009400480271a290016004800500021f92002c005001600240068006800b0e14004809300160024002800787564052002c003000e002c0078009202a114c1728cbd000a041a007c0091d19003600486951d19002e00480930026) (ReplayFast.packedGroup 1 0x77008e002c00380090002000c1d587e88007002c0028009000e000408883b11c2a000c65e87e88017011c00580050212001c00480890002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438425 : (runProg 6 (evenMask 217) (s2438425,get4 s2438425 0) p2438425).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1819 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h42 h58 h59 h64 h106 h117 h122 h188
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3917 u42 42) u106 106)
  have u66 := (R (R Z3918 u42 42) u106 106)
  have u3 := (R (R Z3957 u42 42) u106 106)
  have u67 := (R (R Z3958 u42 42) u106 106)
  have u8 := (R (R Z3993 u42 42) u106 106)
  have u72 := (R (R Z3994 u42 42) u106 106)
  have good : Claims4 f s2438425 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z3106 57),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z990,Z4040,Z990,Z990⟩,Z1615,Z2387⟩,⟨⟨Z504,Z3327,Z504,Z504⟩,⟨Z1172,Z4111,Z1172,Z1172⟩,Z1819,(R u57 Z2502 57)⟩,⟨⟨(R u70 Z664 70),Z3568,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1389,(R u71 Z1988 71),Z2684⟩,⟨⟨Z847,Z3776,Z847,Z847⟩,Z1509,Z2240,(R u117 Z2844 117)⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u122 Z3201 122),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R u117 Z1037 117),Z4057,(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1638,Z2413⟩,⟨⟨Z533,Z3382,Z533,Z533⟩,⟨(R Z1210 u72 72),Z4129,(R Z1210 u72 72),(R Z1210 u72 72)⟩,Z1846,Z2594⟩,⟨⟨(R u7 Z700 7),Z3602,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1409,Z2023,(R u117 Z2736 117)⟩,⟨⟨(R Z892 u66 66),Z3829,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1533,(R Z2270 u106 106),(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u1 Z373 1),(R (R Z3260 u123 123) u125 125),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1077 6),Z4075,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1722,Z2435⟩,⟨⟨Z579,Z3441,Z579,Z579⟩,⟨(R Z1295 u58 58),Z4149,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u117 Z1890 117),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z739,Z3654,Z739,Z739⟩,Z1434,(R Z2061 u72 72),(R u117 Z2781 117)⟩,⟨⟨Z929,Z3878,Z929,Z929⟩,Z1558,Z2306,Z2908⟩⟩,⟨⟨⟨Z453,Z3305,Z453,Z453⟩,⟨(R u7 Z1124 7),Z4092,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1777,Z2473⟩,⟨⟨Z625,Z3508,Z625,Z625⟩,(R Z1373 u123 123),(R u70 Z1944 70),Z2662⟩,⟨⟨(R Z786 u72 72),Z3733,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1482,(R Z2196 u59 59),Z2813⟩,⟨⟨Z972,Z4022,Z972,Z972⟩,Z1579,Z2357,(R u122 (R Z2998 u106 106) 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z3118 57),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z998,Z4045,Z998,Z998⟩,Z1622,Z2393⟩,⟨⟨Z512,Z3335,Z512,Z512⟩,⟨(R Z1184 u8 8),(R (R Z4115 u42 42) u106 106),(R Z1184 u8 8),(R Z1184 u8 8)⟩,Z1830,Z2542⟩,⟨⟨(R u70 Z673 70),Z3574,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1393,(R u71 Z1997 71),Z2689⟩,⟨⟨Z858,Z3784,Z858,Z858⟩,Z1513,(R Z2245 u42 42),Z2849⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R Z3232 u59 59) u64 64),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u117 Z1045 117),Z4062,(R u117 Z1045 117),(R u117 Z1045 117)⟩,(R u1 Z1649 1),Z2418⟩,⟨⟨Z554,Z3388,Z554,Z554⟩,⟨(R u57 Z1223 57),Z4133,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1850,Z2606⟩,⟨⟨(R u7 Z706 7),Z3615,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1413,(R Z2034 u8 8),(R u117 (R Z2749 u113 113) 117)⟩,⟨⟨Z898,Z3837,Z898,Z898⟩,Z1538,(R Z2275 u106 106),Z2890⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3291,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1093 70),(R (R Z4079 u42 42) u106 106),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R (R Z1744 u66 66) u106 106),Z2440⟩,⟨⟨Z599,Z3469,Z599,Z599⟩,⟨Z1322,Z4154,Z1322,Z1322⟩,(R u6 Z1909 6),Z2649⟩,⟨⟨Z755,Z3691,Z755,Z755⟩,Z1452,(R u57 Z2080 57),(R u117 Z2785 117)⟩,⟨⟨Z937,Z3882,Z937,Z937⟩,Z1564,(R (R Z2325 u105 105) u125 125),(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u106 106),Z3309,(R (R Z473 u66 66) u106 106),(R (R Z473 u66 66) u106 106)⟩,⟨(R u7 Z1130 7),Z4096,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1784,Z2479⟩,⟨⟨(R Z632 u69 69),Z3515,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1377,(R u70 Z1950 70),Z2667⟩,⟨⟨(R u1 Z795 1),Z3756,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1488,(R (R Z2217 u105 105) u123 123),Z2824⟩,⟨⟨Z977,Z4026,Z977,Z977⟩,Z1584,Z2365,(R (R (R (R Z3075 u58 58) u59 59) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R Z3180 u58 58) u64 64),Z141,Z141⟩,⟨Z1002,Z4049,Z1002,Z1002⟩,Z1628,Z2398⟩,⟨⟨(R Z521 u67 67),Z3353,(R Z521 u67 67),(R Z521 u67 67)⟩,⟨Z1193,(R (R Z4120 u42 42) u106 106),Z1193,Z1193⟩,Z1834,(R Z2565 u58 58)⟩,⟨⟨(R u70 Z679 70),Z3579,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1400,(R u71 Z2003 71),Z2693⟩,⟨⟨(R Z868 u2 2),Z3793,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1518,Z2256,Z2860⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R Z3236 u59 59) u64 64),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u6 Z1060 6),(R (R Z4066 u42 42) u106 106),(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1673 65),Z2422⟩,⟨⟨Z564,Z3415,Z564,Z564⟩,⟨(R u57 Z1235 57),Z4139,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R (R Z1875 u5 5) u53 53),(R Z2618 u59 59)⟩,⟨⟨(R u71 Z721 71),Z3632,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1418,Z2043,Z2753⟩,⟨⟨Z913,Z3861,Z913,Z913⟩,Z1543,Z2283,Z2896⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3295,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1100 70),Z4083,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1754,(R Z2458 u64 64)⟩,⟨⟨Z609,Z3488,Z609,Z609⟩,⟨(R Z1344 u59 59),Z4162,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u6 Z1921 6),Z2653⟩,⟨⟨Z768,Z3716,Z768,Z768⟩,Z1462,Z2170,Z2791⟩,⟨⟨(R Z947 u67 67),Z3886,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1569,Z2329,(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z484,Z3314,Z484,Z484⟩,⟨(R u71 Z1146 71),Z4101,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1795 u67 67),Z2483⟩,⟨⟨(R u6 Z642 6),Z3524,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1381,(R u7 Z1962 7),Z2676⟩,⟨⟨(R u1 Z808 1),Z3760,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1493,(R (R Z2222 u105 105) u123 123),(R u117 Z2835 117)⟩,⟨⟨Z981,Z4031,Z981,Z981⟩,Z1593,(R Z2378 u106 106),(R u122 Z3090 122)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R (R Z3184 u58 58) u64 64),(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨(R (R Z1028 u5 5) u53 53),Z4053,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1634,Z2409⟩,⟨⟨(R Z526 u67 67),Z3375,(R Z526 u67 67),(R Z526 u67 67)⟩,⟨Z1200,Z4124,Z1200,Z1200⟩,Z1839,(R u122 Z2581 122)⟩,⟨⟨(R u7 Z691 7),Z3591,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1405,Z2013,Z2697⟩,⟨⟨Z876,Z3824,Z876,Z876⟩,Z1523,Z2266,Z2869⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3247,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1071 6),Z4070,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1696,Z2430⟩,⟨⟨Z575,Z3427,Z575,Z575⟩,⟨(R Z1291 u58 58),Z4144,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1883,Z2639⟩,⟨⟨(R u71 Z729 71),Z3641,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1423,Z2051,Z2770⟩,⟨⟨(R Z924 u3 3),Z3874,(R Z924 u3 3),(R Z924 u3 3)⟩,Z1550,Z2300,Z2902⟩⟩,⟨⟨⟨Z433,Z3299,Z433,Z433⟩,⟨(R u7 Z1113 7),Z4088,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1769 u3 3),Z2467⟩,⟨⟨Z616,Z3500,Z616,Z616⟩,⟨Z1365,Z4166,Z1365,Z1365⟩,(R u70 Z1935 70),Z2658⟩,⟨⟨Z777,Z3722,Z777,Z777⟩,(R Z1478 u125 125),(R Z2191 u59 59),Z2805⟩,⟨⟨Z952,Z4018,Z952,Z952⟩,Z1573,Z2339,(R u122 (R u121 Z2976 121) 122)⟩⟩,⟨⟨⟨(R Z496 u3 3),Z3319,(R Z496 u3 3),(R Z496 u3 3)⟩,⟨(R u71 Z1153 71),Z4106,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1800,Z2487⟩,⟨⟨(R u6 Z650 6),Z3550,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1385,(R u7 Z1974 7),Z2680⟩,⟨⟨(R u65 Z824 65),Z3767,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1499,Z2230,Z2839⟩,⟨⟨Z985,Z4035,Z985,Z985⟩,(R Z1609 u64 64),Z2383,(R u122 Z3094 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z3111 57),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z994,Z4041,Z994,Z994⟩,Z1619,Z2388⟩,⟨⟨Z506,Z3328,Z506,Z506⟩,⟨Z1176,Z4112,Z1176,Z1176⟩,Z1824,(R u57 Z2503 57)⟩,⟨⟨(R u70 Z667 70),Z3569,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1390,(R u71 Z1991 71),Z2685⟩,⟨⟨Z850,Z3778,Z850,Z850⟩,Z1510,Z2241,(R u117 Z2845 117)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3208 u125 125),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u117 Z1039 117),Z4059,(R u117 Z1039 117),(R u117 Z1039 117)⟩,Z1639,Z2414⟩,⟨⟨Z540,Z3384,Z540,Z540⟩,⟨(R Z1212 u72 72),Z4130,(R Z1212 u72 72),(R Z1212 u72 72)⟩,Z1847,Z2595⟩,⟨⟨(R u7 Z701 7),Z3610,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1410,Z2025,(R u117 Z2742 117)⟩,⟨⟨(R Z894 u66 66),Z3830,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1534,(R Z2271 u106 106),(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u1 Z376 1),(R Z3261 u125 125),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1086 70),Z4076,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1731,Z2436⟩,⟨⟨Z580,Z3443,Z580,Z580⟩,⟨Z1312,Z4150,Z1312,Z1312⟩,(R u117 Z1892 117),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z749,Z3663,Z749,Z749⟩,Z1440,(R Z2062 u72 72),(R u117 Z2782 117)⟩,⟨⟨Z931,Z3879,Z931,Z931⟩,Z1561,Z2311,Z2909⟩⟩,⟨⟨⟨Z459,Z3306,Z459,Z459⟩,⟨(R u7 Z1126 7),Z4093,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1778,Z2474⟩,⟨⟨(R Z627 u69 69),Z3509,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1374 u89 89) u123 123),(R u70 Z1946 70),Z2663⟩,⟨⟨(R Z787 u72 72),Z3735,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1485,Z2203,Z2814⟩,⟨⟨Z973,Z4023,Z973,Z973⟩,Z1581,Z2358,Z3052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u57 Z3124 57),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z999,Z4046,Z999,Z999⟩,Z1624,Z2394⟩,⟨⟨Z513,Z3339,Z513,Z513⟩,⟨(R Z1186 u8 8),(R (R Z4116 u42 42) u106 106),(R Z1186 u8 8),(R Z1186 u8 8)⟩,Z1831,Z2548⟩,⟨⟨(R u70 Z674 70),Z3575,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1394,(R u71 Z1999 71),Z2690⟩,⟨⟨Z860,Z3786,Z860,Z860⟩,Z1514,(R Z2247 u42 42),Z2850⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3233 u59 59) u64 64),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u117 Z1048 117),Z4063,(R u117 Z1048 117),(R u117 Z1048 117)⟩,(R u1 Z1655 1),Z2419⟩,⟨⟨Z557,Z3390,Z557,Z557⟩,⟨(R u57 Z1225 57),Z4136,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1851,Z2607⟩,⟨⟨(R u71 Z714 71),Z3616,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1414,Z2038,(R (R u117 Z2750 117) u125 125)⟩,⟨⟨Z902,Z3840,Z902,Z902⟩,Z1539,Z2276,Z2891⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3292,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1095 70),Z4080,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R (R Z1745 u66 66) u106 106),Z2448⟩,⟨⟨(R Z601 u5 5),Z3470,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1327,Z4155,Z1327,Z1327⟩,(R u6 Z1914 6),Z2650⟩,⟨⟨Z758,Z3701,Z758,Z758⟩,Z1453,(R u57 Z2081 57),(R u117 Z2786 117)⟩,⟨⟨Z939,Z3883,Z939,Z939⟩,Z1565,(R Z2326 u125 125),(R u57 Z2925 57)⟩⟩,⟨⟨⟨Z474,Z3310,Z474,Z474⟩,⟨(R u71 Z1139 71),Z4098,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1786,Z2480⟩,⟨⟨Z633,Z3517,Z633,Z633⟩,Z1378,(R u70 Z1951 70),Z2671⟩,⟨⟨(R u1 Z798 1),Z3757,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1490,(R (R Z2219 u105 105) u123 123),(R Z2829 u53 53)⟩,⟨⟨Z978,Z4028,Z978,Z978⟩,Z1585,Z2369,(R (R (R Z3076 u58 58) u59 59) u188 188)⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R Z3181 u58 58) u64 64),Z161,Z161⟩,⟨Z1003,Z4050,Z1003,Z1003⟩,Z1629,Z2399⟩,⟨⟨(R Z522 u67 67),Z3357,(R Z522 u67 67),(R Z522 u67 67)⟩,⟨Z1194,(R (R Z4121 u42 42) u106 106),Z1194,Z1194⟩,Z1835,(R Z2567 u58 58)⟩,⟨⟨Z682,Z3581,Z682,Z682⟩,Z1402,(R u71 Z2004 71),Z2694⟩,⟨⟨Z872,Z3816,Z872,Z872⟩,Z1519,Z2257,Z2862⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z3237 u59 59),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1063 6),Z4067,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1679 65),Z2424⟩,⟨⟨Z567,Z3417,Z567,Z567⟩,⟨Z1269,Z4140,Z1269,Z1269⟩,Z1879,(R Z2619 u59 59)⟩,⟨⟨(R u71 Z723 71),Z3633,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1419,Z2045,Z2764⟩,⟨⟨Z916,Z3866,Z916,Z916⟩,Z1544,Z2289,Z2897⟩⟩,⟨⟨⟨Z421,Z3296,Z421,Z421⟩,⟨(R u70 Z1102 70),Z4084,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1760,(R Z2459 u64 64)⟩,⟨⟨Z610,Z3491,Z610,Z610⟩,⟨(R Z1345 u59 59),Z4163,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u6 Z1923 6),Z2655⟩,⟨⟨Z771,Z3718,Z771,Z771⟩,Z1468,Z2175,Z2792⟩,⟨⟨(R Z949 u67 67),Z4015,(R Z949 u67 67),(R Z949 u67 67)⟩,Z1570,Z2332,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨⟨Z490,Z3316,Z490,Z490⟩,⟨(R u71 Z1148 71),(R (R Z4102 u42 42) u106 106),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1797 u67 67),Z2484⟩,⟨⟨(R u6 Z644 6),Z3545,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1382,(R u7 Z1965 7),Z2677⟩,⟨⟨(R u1 Z811 1),Z3761,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1494,Z2223,(R u117 Z2836 117)⟩,⟨⟨Z982,Z4032,Z982,Z982⟩,Z1595,(R Z2380 u106 106),(R u122 Z3091 122)⟩⟩⟩,⟨⟨⟨⟨Z187,(R u122 Z3195 122),Z187,Z187⟩,⟨Z1032,Z4054,Z1032,Z1032⟩,Z1635,Z2410⟩,⟨⟨Z527,Z3376,Z527,Z527⟩,⟨Z1202,Z4125,Z1202,Z1202⟩,Z1841,(R u122 Z2582 122)⟩,⟨⟨(R u7 Z694 7),Z3593,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1406,Z2016,Z2699⟩,⟨⟨Z882,Z3826,Z882,Z882⟩,Z1529,Z2267,Z2878⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3257,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1073 6),Z4071,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1705,Z2432⟩,⟨⟨Z576,Z3432,Z576,Z576⟩,⟨(R Z1292 u58 58),Z4145,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u117 Z1884 117),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u71 Z730 71),Z3642,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1425,Z2054,Z2771⟩,⟨⟨Z925,Z3875,Z925,Z925⟩,Z1552,Z2301,Z2904⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u42 42),Z3300,(R (R Z443 u2 2) u42 42),(R (R Z443 u2 2) u42 42)⟩,⟨(R u7 Z1116 7),Z4089,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1773,Z2469⟩,⟨⟨Z618,Z3501,Z618,Z618⟩,⟨(R (R Z1370 u89 89) u123 123),Z4167,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u70 Z1938 70),Z2659⟩,⟨⟨Z778,Z3724,Z778,Z778⟩,(R (R Z1479 u89 89) u125 125),(R Z2193 u59 59),Z2806⟩,⟨⟨Z962,Z4019,Z962,Z962⟩,Z1575,Z2343,(R u122 (R u121 Z2977 121) 122)⟩⟩,⟨⟨⟨(R Z500 u3 3),Z3320,(R Z500 u3 3),(R Z500 u3 3)⟩,⟨(R u71 Z1155 71),Z4107,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1804,(R u57 Z2490 57)⟩,⟨⟨(R u6 Z651 6),Z3563,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1386,(R u7 Z1976 7),Z2681⟩,⟨⟨(R u65 Z830 65),Z3773,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1500,Z2231,Z2840⟩,⟨⟨Z986,Z4036,Z986,Z986⟩,(R Z1610 u64 64),Z2384,Z3095⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u57 Z3112 57),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z995,Z4042,Z995,Z995⟩,Z1620,Z2390⟩,⟨⟨Z507,Z3331,Z507,Z507⟩,⟨Z1178,(R (R Z4113 u42 42) u106 106),Z1178,Z1178⟩,Z1827,(R Z2511 u53 53)⟩,⟨⟨(R u70 Z668 70),Z3570,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1391,(R u71 Z1993 71),Z2686⟩,⟨⟨Z854,Z3780,Z854,Z854⟩,Z1511,Z2242,(R u117 Z2846 117)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3211,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1041,Z4060,Z1041,Z1041⟩,(R u1 Z1644 1),Z2415⟩,⟨⟨Z550,Z3385,Z550,Z550⟩,⟨(R Z1213 u72 72),Z4131,(R Z1213 u72 72),(R Z1213 u72 72)⟩,Z1848,Z2598⟩,⟨⟨(R u7 Z703 7),Z3613,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1411,Z2028,(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩,⟨⟨(R Z896 u66 66),Z3833,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1535,(R Z2272 u106 106),(R Z2885 u64 64)⟩⟩,⟨⟨⟨(R u1 Z377 1),(R Z3262 u123 123),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1089 70),Z4077,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R (R Z1741 u66 66) u106 106),Z2437⟩,⟨⟨Z590,Z3445,Z590,Z590⟩,⟨(R u122 Z1315 122),Z4151,(R u122 Z1315 122),(R u122 Z1315 122)⟩,(R u117 Z1895 117),Z2647⟩,⟨⟨Z751,Z3689,Z751,Z751⟩,Z1450,(R u57 Z2076 57),(R u117 Z2783 117)⟩,⟨⟨Z933,Z3880,Z933,Z933⟩,Z1562,Z2317,Z2910⟩⟩,⟨⟨⟨(R (R Z471 u66 66) u106 106),Z3307,(R (R Z471 u66 66) u106 106),(R (R Z471 u66 66) u106 106)⟩,⟨(R u7 Z1127 7),Z4094,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1780,Z2475⟩,⟨⟨(R Z628 u69 69),Z3510,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1375,(R u70 Z1947 70),Z2664⟩,⟨⟨(R Z789 u72 72),Z3739,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1486,Z2205,Z2815⟩,⟨⟨Z974,Z4024,Z974,Z974⟩,Z1582,Z2359,(R (R (R (R Z3073 u58 58) u59 59) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3158,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1000,Z4047,Z1000,Z1000⟩,Z1626,Z2395⟩,⟨⟨Z516,Z3341,Z516,Z516⟩,⟨(R Z1187 u8 8),(R (R Z4117 u42 42) u106 106),(R Z1187 u8 8),(R Z1187 u8 8)⟩,Z1832,(R Z2562 u58 58)⟩,⟨⟨(R u70 Z676 70),Z3577,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1395,(R u71 Z2000 71),Z2691⟩,⟨⟨Z863,Z3787,Z863,Z863⟩,Z1516,Z2254,Z2857⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3234 u59 59) u64 64),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1051 u69 69),Z4064,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1659 1),Z2420⟩,⟨⟨Z560,Z3412,Z560,Z560⟩,⟨(R u57 Z1226 57),Z4137,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1852,(R Z2615 u59 59)⟩,⟨⟨(R u71 Z717 71),Z3619,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1415,Z2039,(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩,⟨⟨Z905,Z3841,Z905,Z905⟩,Z1540,Z2277,Z2892⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3293,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1097 70),Z4081,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1746,Z2450⟩,⟨⟨(R Z602 u5 5),Z3472,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1330,Z4156,Z1330,Z1330⟩,(R u6 Z1918 6),Z2651⟩,⟨⟨(R Z760 u8 8),Z3703,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1456,(R u57 Z2083 57),(R u117 Z2787 117)⟩,⟨⟨Z942,Z3884,Z942,Z942⟩,Z1566,(R (R Z2327 u105 105) u125 125),(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z480,Z3311,Z480,Z480⟩,⟨(R u71 Z1142 71),Z4099,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1789,Z2481⟩,⟨⟨(R u6 Z635 6),Z3519,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1379,Z1952,Z2674⟩,⟨⟨(R u1 Z802 1),Z3758,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1491,(R (R Z2220 u105 105) u123 123),(R u117 Z2833 117)⟩,⟨⟨Z979,Z4029,Z979,Z979⟩,Z1586,Z2371,(R (R (R Z3078 u58 58) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R Z3182 u64 64),(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z1004,Z4051,Z1004,Z1004⟩,Z1632,Z2401⟩,⟨⟨(R Z524 u67 67),Z3372,(R Z524 u67 67),(R Z524 u67 67)⟩,⟨Z1196,(R (R Z4122 u42 42) u106 106),Z1196,Z1196⟩,Z1836,(R u122 Z2578 122)⟩,⟨⟨Z686,Z3585,Z686,Z686⟩,Z1403,Z2005,Z2695⟩,⟨⟨Z873,Z3817,Z873,Z873⟩,Z1520,Z2258,Z2865⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3245,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u6 Z1067 6),Z4068,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R (R Z1687 u105 105) u113 113),Z2425⟩,⟨⟨Z570,Z3422,Z570,Z570⟩,⟨Z1280,Z4141,Z1280,Z1280⟩,Z1880,(R Z2620 u59 59)⟩,⟨⟨(R u71 Z726 71),Z3635,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1420,Z2048,Z2767⟩,⟨⟨(R Z919 u3 3),Z3868,(R Z919 u3 3),(R Z919 u3 3)⟩,Z1547,Z2297,Z2899⟩⟩,⟨⟨⟨Z424,Z3297,Z424,Z424⟩,⟨(R u70 Z1103 70),Z4086,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1763,(R Z2460 u64 64)⟩,⟨⟨Z612,Z3495,Z612,Z612⟩,⟨(R Z1346 u59 59),Z4164,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u6 Z1924 6),Z2656⟩,⟨⟨Z772,Z3719,Z772,Z772⟩,(R (R Z1476 u89 89) u125 125),Z2181,Z2793⟩,⟨⟨(R Z950 u67 67),Z4016,(R Z950 u67 67),(R Z950 u67 67)⟩,Z1571,Z2333,(R u122 (R u121 Z2973 121) 122)⟩⟩,⟨⟨⟨Z493,Z3317,Z493,Z493⟩,⟨(R u71 Z1150 71),Z4103,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1798 u67 67),Z2485⟩,⟨⟨(R u6 Z647 6),Z3546,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1383,(R u7 Z1967 7),Z2678⟩,⟨⟨Z814,Z3762,Z814,Z814⟩,Z1496,Z2228,Z2837⟩,⟨⟨Z983,Z4033,Z983,Z983⟩,Z1601,(R Z2381 u106 106),(R u122 Z3092 122)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u122 Z3196 122),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R u117 Z1034 117),Z4055,(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1636,Z2411⟩,⟨⟨Z528,Z3378,Z528,Z528⟩,⟨Z1204,Z4126,Z1204,Z1204⟩,Z1842,(R u122 Z2584 122)⟩,⟨⟨(R u7 Z695 7),Z3595,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1407,Z2019,(R u117 Z2729 117)⟩,⟨⟨Z884,Z3827,Z884,Z884⟩,Z1530,Z2268,(R Z2880 u64 64)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R Z3258 u123 123) u125 125),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u6 Z1074 6),Z4073,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R (R Z1715 u2 2) u42 42),Z2433⟩,⟨⟨Z577,Z3434,Z577,Z577⟩,⟨(R Z1293 u58 58),Z4146,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u117 Z1886 117),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u71 Z732 71),Z3645,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1427,(R Z2059 u72 72),(R Z2776 u53 53)⟩,⟨⟨Z926,Z3876,Z926,Z926⟩,Z1553,Z2302,Z2906⟩⟩,⟨⟨⟨Z448,Z3303,Z448,Z448⟩,⟨(R u7 Z1118 7),Z4090,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1774,Z2470⟩,⟨⟨Z619,Z3505,Z619,Z619⟩,(R (R Z1371 u89 89) u123 123),(R u70 Z1940 70),Z2660⟩,⟨⟨Z781,Z3726,Z781,Z781⟩,(R (R Z1480 u89 89) u125 125),(R Z2194 u59 59),Z2811⟩,⟨⟨Z964,Z4020,Z964,Z964⟩,Z1576,Z2345,(R u122 (R u121 Z2979 121) 122)⟩⟩,⟨⟨⟨Z501,Z3321,Z501,Z501⟩,⟨(R u71 Z1156 71),Z4109,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1810,(R u57 Z2496 57)⟩,⟨⟨(R u6 Z653 6),Z3564,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1387,(R u7 Z1977 7),Z2682⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3774,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1502,Z2232,Z2841⟩,⟨⟨Z987,(R (R Z4037 u42 42) u106 106),Z987,Z987⟩,(R Z1612 u64 64),Z2385,Z3096⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u57 Z3117 57),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z996,Z4044,Z996,Z996⟩,Z1621,Z2392⟩,⟨⟨Z510,Z3333,Z510,Z510⟩,⟨Z1181,(R (R Z4114 u42 42) u106 106),Z1181,Z1181⟩,Z1828,Z2541⟩,⟨⟨(R u70 Z670 70),Z3572,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1392,(R u71 Z1994 71),Z2688⟩,⟨⟨Z856,Z3783,Z856,Z856⟩,Z1512,Z2243,(R u117 Z2847 117)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3231,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u117 Z1043 117),Z4061,(R u117 Z1043 117),(R u117 Z1043 117)⟩,(R u1 Z1647 1),Z2416⟩,⟨⟨Z552,Z3386,Z552,Z552⟩,⟨(R u57 Z1220 57),Z4132,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1849,Z2601⟩,⟨⟨(R u7 Z704 7),Z3614,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1412,(R Z2033 u8 8),(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩,⟨⟨(R Z897 u66 66),Z3835,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1537,(R Z2273 u106 106),Z2887⟩⟩,⟨⟨⟨(R u1 Z379 1),(R (R Z3263 u123 123) u125 125),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1091 70),Z4078,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1742 u66 66),Z2439⟩,⟨⟨Z596,Z3446,Z596,Z596⟩,⟨(R Z1316 u89 89),Z4152,(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R Z1900 u69 69),Z2648⟩,⟨⟨Z752,Z3690,Z752,Z752⟩,Z1451,(R u57 Z2078 57),(R u117 Z2784 117)⟩,⟨⟨Z935,Z3881,Z935,Z935⟩,Z1563,(R (R Z2323 u105 105) u125 125),Z2911⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u106 106),Z3308,(R (R Z472 u66 66) u106 106),(R (R Z472 u66 66) u106 106)⟩,⟨(R u7 Z1129 7),Z4095,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1783,Z2477⟩,⟨⟨(R Z630 u69 69),Z3512,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1376,(R u70 Z1949 70),Z2665⟩,⟨⟨(R Z790 u72 72),Z3746,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1487,Z2214,Z2823⟩,⟨⟨Z975,Z4025,Z975,Z975⟩,Z1583,Z2363,(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R Z3179 u58 58) u64 64),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z1001,Z4048,Z1001,Z1001⟩,Z1627,Z2396⟩,⟨⟨Z519,Z3351,Z519,Z519⟩,⟨(R Z1189 u8 8),(R (R Z4119 u42 42) u106 106),(R Z1189 u8 8),(R Z1189 u8 8)⟩,Z1833,(R Z2563 u58 58)⟩,⟨⟨(R u70 Z677 70),Z3578,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1396,(R u71 Z2002 71),Z2692⟩,⟨⟨(R Z866 u2 2),Z3789,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1517,Z2255,Z2859⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3235 u64 64),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1057,Z4065,Z1057,Z1057⟩,(R u65 Z1670 65),Z2421⟩,⟨⟨Z561,Z3413,Z561,Z561⟩,⟨(R u57 Z1229 57),Z4138,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1854,(R Z2616 u59 59)⟩,⟨⟨(R u71 Z720 71),Z3620,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1417,Z2042,(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨Z907,Z3854,Z907,Z907⟩,Z1541,Z2280,Z2893⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3294,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1099 70),Z4082,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1752,(R Z2456 u64 64)⟩,⟨⟨Z607,Z3479,Z607,Z607⟩,⟨Z1339,Z4157,Z1339,Z1339⟩,(R u6 Z1920 6),Z2652⟩,⟨⟨(R Z761 u8 8),Z3706,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1457,(R Z2086 u42 42),(R u117 Z2788 117)⟩,⟨⟨(R Z945 u67 67),Z3885,(R Z945 u67 67),(R Z945 u67 67)⟩,Z1567,(R (R Z2328 u105 105) u125 125),(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z481,Z3312,Z481,Z481⟩,⟨(R u71 Z1144 71),Z4100,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1794 u67 67),Z2482⟩,⟨⟨(R u6 Z638 6),Z3521,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1380,Z1958,Z2675⟩,⟨⟨(R u1 Z806 1),Z3759,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1492,(R Z2221 u123 123),(R u117 Z2834 117)⟩,⟨⟨Z980,Z4030,Z980,Z980⟩,Z1587,(R Z2376 u106 106),(R u122 Z3089 122)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R Z3183 u58 58),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨(R (R Z1027 u5 5) u53 53),(R (R Z4052 u42 42) u106 106),(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1633,Z2404⟩,⟨⟨(R Z525 u67 67),Z3373,(R Z525 u67 67),(R Z525 u67 67)⟩,⟨Z1198,Z4123,Z1198,Z1198⟩,Z1837,Z2579⟩,⟨⟨(R u7 Z688 7),Z3589,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1404,Z2011,Z2696⟩,⟨⟨Z875,Z3823,Z875,Z875⟩,Z1522,Z2259,Z2866⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3246,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1069 6),Z4069,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1693,Z2427⟩,⟨⟨Z574,Z3424,Z574,Z574⟩,⟨Z1286,Z4143,Z1286,Z1286⟩,(R u117 Z1881 117),Z2626⟩,⟨⟨(R u71 Z727 71),Z3639,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1421,Z2049,Z2768⟩,⟨⟨(R Z921 u3 3),Z3873,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1549,Z2299,Z2900⟩⟩,⟨⟨⟨Z427,Z3298,Z427,Z427⟩,⟨Z1105,Z4087,Z1105,Z1105⟩,(R Z1768 u3 3),(R Z2461 u64 64)⟩,⟨⟨Z613,Z3498,Z613,Z613⟩,⟨(R Z1348 u59 59),Z4165,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u6 Z1925 6),Z2657⟩,⟨⟨Z775,Z3721,Z775,Z775⟩,(R (R Z1477 u89 89) u125 125),Z2183,Z2794⟩,⟨⟨Z951,Z4017,Z951,Z951⟩,Z1572,Z2337,(R u122 (R u121 Z2974 121) 122)⟩⟩,⟨⟨⟨(R Z495 u3 3),Z3318,(R Z495 u3 3),(R Z495 u3 3)⟩,⟨(R u71 Z1152 71),Z4105,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1799,Z2486⟩,⟨⟨(R u6 Z648 6),Z3547,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1384,(R u7 Z1968 7),Z2679⟩,⟨⟨(R u65 Z821 65),Z3763,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1497,Z2229,Z2838⟩,⟨⟨Z984,Z4034,Z984,Z984⟩,Z1608,Z2382,(R u122 Z3093 122)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3198,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z1035,Z4056,Z1035,Z1035⟩,Z1637,Z2412⟩,⟨⟨Z529,Z3380,Z529,Z529⟩,⟨Z1207,Z4128,Z1207,Z1207⟩,Z1844,(R Z2590 u113 113)⟩,⟨⟨(R u7 Z697 7),Z3596,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1408,Z2022,(R u117 Z2730 117)⟩,⟨⟨Z886,Z3828,Z886,Z886⟩,Z1532,Z2269,(R Z2881 u64 64)⟩⟩,⟨⟨⟨(R u1 Z370 1),(R (R Z3259 u123 123) u125 125),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1076 6),Z4074,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1720,Z2434⟩,⟨⟨Z578,Z3437,Z578,Z578⟩,⟨(R Z1294 u58 58),Z4147,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1889,(R Z2643 u113 113)⟩,⟨⟨Z735,Z3651,Z735,Z735⟩,Z1428,(R Z2060 u72 72),(R u117 Z2780 117)⟩,⟨⟨Z928,Z3877,Z928,Z928⟩,Z1555,Z2304,Z2907⟩⟩,⟨⟨⟨Z450,Z3304,Z450,Z450⟩,⟨(R u7 Z1120 7),(R (R Z4091 u42 42) u106 106),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1775,Z2471⟩,⟨⟨Z622,Z3506,Z622,Z622⟩,(R (R Z1372 u89 89) u123 123),(R u70 Z1941 70),Z2661⟩,⟨⟨Z784,Z3729,Z784,Z784⟩,Z1481,(R Z2195 u59 59),Z2812⟩,⟨⟨Z969,(R (R Z4021 u42 42) u106 106),Z969,Z969⟩,Z1578,(R Z2351 u42 42),(R u122 (R u121 Z2981 121) 122)⟩⟩,⟨⟨⟨Z503,Z3323,Z503,Z503⟩,⟨Z1163,Z4110,Z1163,Z1163⟩,Z1812,(R u57 Z2497 57)⟩,⟨⟨(R u70 Z661 70),Z3566,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1388,(R u7 Z1978 7),Z2683⟩,⟨⟨Z845,Z3775,Z845,Z845⟩,Z1508,Z2233,(R u117 Z2843 117)⟩,⟨⟨Z989,Z4038,Z989,Z989⟩,(R Z1613 u64 64),Z2386,(R Z3103 u123 123)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438425 ok2438425)
