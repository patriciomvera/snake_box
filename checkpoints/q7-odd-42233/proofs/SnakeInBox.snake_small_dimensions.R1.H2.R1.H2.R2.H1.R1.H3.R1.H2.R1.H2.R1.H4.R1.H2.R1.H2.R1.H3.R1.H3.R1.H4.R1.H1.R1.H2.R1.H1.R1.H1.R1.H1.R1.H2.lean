import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2223612 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3440993) (lf 155653) (lf 155653)) (lf 10920724719606218129416) (lf 5167996997) (lf 59930565173323)) (node (node (lf 1433759) (lf 14630821978) (lf 1433759) (lf 1433759)) (lf 3557187619) (lf 14698586323) (lf 141303419314353)) (node (node (lf 13745439023113) (lf 16912621692) (lf 13745439023113) (lf 13745439023113)) (lf 35738221977645) (lf 104575551798932480008470554) (lf 17249050817)) (node (node (lf 14966579351) (lf 125358956118106) (lf 14966579351) (lf 14966579351)) (lf 97926090784102505085681668) (lf 6778806339) (lf 3424553))) (node (node (node (lf 303109) (lf 3285391) (lf 303109) (lf 303109)) (lf 1417261) (lf 14832738501) (lf 68726792478765)) (node (node (lf 3422724115) (lf 11275395112) (lf 3422724115) (lf 3422724115)) (lf 846777897163456660) (lf 1531274456545656852) (lf 679987)) (node (node (lf 6789122479188201341064) (lf 116559507521576) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 16980091061) (lf 6241869901) (lf 3285391)) (node (lf 11208532131) (lf 47833655337027) (lf 1603340847750348836) (lf 3244351))) (node (node (node (lf 79790579942186610048679940) (lf 3539321) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 15906218149) (lf 16040730831) (lf 1135039063399366860)) (node (node (lf 46731190542357) (lf 1106026) (lf 46731190542357) (lf 46731190542357)) (lf 66524279119897) (lf 12618104422856248672278) (lf 140754200363192)) (node (node (lf 2214830101) (lf 136351522422836) (lf 2214830101) (lf 2214830101)) (lf 11806208975238779568160) (lf 139103053766813) (lf 3293453)) (node (lf 88255274378863047984037892) (lf 44535120437257) (lf 15638225063) (lf 3227975))) (node (node (node (lf 1417349) (lf 1187973) (lf 1417349) (lf 1417349)) (lf 1450033) (lf 132505178595529) (lf 1974385)) (node (node (lf 1237015) (lf 13422960712) (lf 1237015) (lf 1237015)) (lf 106115288703129) (lf 119311441764505) (lf 141304224653501)) (node (node (lf 14832607389) (lf 131954818023496) (lf 14832607389) (lf 14832607389)) (lf 13624713411) (lf 14967070879) (lf 3408153)) (node (lf 11342766243) (lf 8560262138234951729288) (lf 16712081641) (lf 3473749)))) (node (node (node (node (lf 1335429) (lf 3539297) (lf 1335429) (lf 1335429)) (lf 6789194545579406164104) (lf 7315529805) (lf 109412288176133265261412394)) (node (node (lf 1187857) (lf 1089642) (lf 1187857) (lf 1187857)) (lf 33538661834789) (lf 14430134467) (lf 9445818464107209818288)) (node (node (lf 10330320810210796666888) (lf 109961363914776) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 68723839311901) (lf 122610379350227) (lf 141304224751857)) (node (node (lf 35736342732825) (lf 138553095848026) (lf 35736342732825) (lf 35736342732825)) (lf 125907571876035) (lf 1876195) (lf 3195179))) (node (node (node (lf 1351813) (lf 3457393) (lf 1351813) (lf 1351813)) (lf 7315267629) (lf 5436465227) (lf 68727060930605)) (node (node (lf 10134659219) (lf 12886007872) (lf 10134659219) (lf 10134659219)) (lf 103366241058964) (lf 121510330785941) (lf 8121147479)) (node (node (lf 7969822190145161560200) (lf 11275157544) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106115557138589) (lf 68725718605909) (lf 3449251)) (node (lf 15235080355) (lf 118210990497987) (lf 125909316706469) (lf 3440961))) (node (node (node (lf 6198790635083801870468) (lf 3391869) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3288719399) (lf 16040714439) (lf 1135037413527748780)) (node (node (lf 83418980840616371454885892) (lf 16644104312) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 66524279021593) (lf 122610110881991) (lf 8389615723)) (node (node (lf 6241361941) (lf 117660629778496) (lf 6241361941) (lf 6241361941)) (lf 141300197728441) (lf 995415378645057692) (lf 3244303)) (node (lf 125905692565667) (lf 1477224663142137864) (lf 16040878247) (lf 3424585))) (node (node (node (lf 1679533) (lf 11275378728) (lf 1679533) (lf 1679533)) (lf 35737416605737) (lf 1080978823360086160) (lf 1657386792662171728)) (node (node (lf 10256777031044682629126) (lf 14362484822) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 136901614280857) (lf 136903762026697) (lf 140754468831420)) (node (node (lf 2214846487) (lf 119860995244116) (lf 2214846487) (lf 2214846487)) (lf 14161600707) (lf 6376104017) (lf 3522841)) (node (lf 1384615) (lf 58829979623499) (lf 16712016041) (lf 3408215)))) (node (node (node (node (lf 1597575) (lf 3457381) (lf 1597575) (lf 1597575)) (lf 8560118009301034123400) (lf 100344827939109294114947140) (lf 62129722712165)) (node (node (lf 663569) (lf 16644087928) (lf 663569) (lf 663569)) (lf 11363464596172608782372) (lf 8043744303020015894674) (lf 974947)) (node (node (lf 10330428900450345582600) (lf 125354526933016) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 11658900736126696652828) (lf 122610245001371) (lf 1157563659344281792)) (node (node (lf 87045020344130017658339344) (lf 138553766936676) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 125908377215173) (lf 1859747) (lf 3391797))) (node (node (node (lf 319495) (lf 3391859) (lf 319495) (lf 319495)) (lf 11879686315) (lf 7449731147) (lf 110016824868412175078228012)) (node (node (lf 14161207443) (lf 14228185172) (lf 14161207443) (lf 14161207443)) (lf 12349390998) (lf 990910679573217476) (lf 206716307161144)) (node (node (lf 14698127515) (lf 105565196386356) (lf 14698127515) (lf 14698127515)) (lf 139100905971885) (lf 6241820701) (lf 3383707)) (node (lf 29139809902627) (lf 13893165251) (lf 130307497435301) (lf 3547567))) (node (node (node (lf 368657) (lf 3506557) (lf 368657) (lf 368657)) (lf 7449600047) (lf 5436465225) (lf 1648378493627121710)) (node (node (lf 117110136283283) (lf 10201735192) (lf 117110136283283) (lf 117110136283283)) (lf 16711622837) (lf 122609976533143) (lf 68726792364093)) (node (node (lf 10537361557) (lf 131954281152576) (lf 10537361557) (lf 10537361557)) (lf 1153027620096835744) (lf 1826911) (lf 3227925)) (node (lf 125906229502117) (lf 110514274869385) (lf 130857454813350) (lf 3162443))) (node (node (node (lf 647185) (lf 12885991488) (lf 647185) (lf 647185)) (lf 132503030849709) (lf 5704933443) (lf 1657386792661942320)) (node (node (lf 118208171548823) (lf 15302008932) (lf 118208171548823) (lf 118208171548823)) (lf 9150449853405299277976) (lf 1117012018962530504) (lf 17248936159)) (node (node (lf 4228112407) (lf 136353669906516) (lf 4228112407) (lf 4228112407)) (lf 42336097181763) (lf 193520355475536) (lf 3440925)) (node (lf 1433767) (lf 12175328513094859710530) (lf 136904835899593) (lf 3539287)))) (node (node (node (node (lf 873787397950718084) (lf 3391851) (lf 873787397950718084) (lf 873787397950718084)) (lf 11745468587) (lf 15906480331) (lf 68726792478821)) (node (node (lf 1712273) (lf 1187975) (lf 1712273) (lf 1712273)) (lf 11363464596172608667668) (lf 51132995510293) (lf 1007699)) (node (node (lf 101715094462601) (lf 138548666662936) (lf 101715094462601) (lf 101715094462601)) (lf 12953559197) (lf 990912328639266970) (lf 3219847)) (node (node (lf 725166411895472272) (lf 136355548954736) (lf 725166411895472272) (lf 725166411895472272)) (lf 8412670170696942895236) (lf 1603340847750594628) (lf 3522869))) (node (node (node (lf 1368199) (lf 3424633) (lf 1368199) (lf 1368199)) (lf 11879686309) (lf 100949364644900102929465414) (lf 139104396091597)) (node (node (lf 29138736029715) (lf 14630838362) (lf 29138736029715) (lf 29138736029715)) (lf 35737953542169) (lf 990910679573102740) (lf 141303956185273)) (node (node (lf 981871590655615122) (lf 119858847760436) (lf 981871590655615122) (lf 981871590655615122)) (lf 1581121) (lf 121510733455565) (lf 3178765)) (node (lf 55528357437477) (lf 1646665) (lf 1062975421309026468) (lf 3260741))) (node (node (node (lf 1286289) (lf 1089543) (lf 1286289) (lf 1286289)) (lf 11745452199) (lf 7583965261) (lf 16175194319)) (node (node (lf 117110136348821) (lf 12080783412) (lf 117110136348821) (lf 117110136348821)) (lf 12416524441) (lf 999917878962077846) (lf 14020088513050138345532)) (node (node (lf 12684894365) (lf 117661166649416) (lf 12684894365) (lf 12684894365)) (lf 4765294659) (lf 6376054863) (lf 3211543)) (node (lf 8412526040113556504708) (lf 119310502109321) (lf 16175145189) (lf 3211601))) (node (node (node (lf 1695889) (lf 14228168788) (lf 1695889) (lf 1695889)) (lf 132504104607917) (lf 5839151123) (lf 141303419363561)) (node (node (lf 14429708439) (lf 16107315312) (lf 14429708439) (lf 14429708439)) (lf 12617859226) (lf 1117012018828214424) (lf 17181819102)) (node (node (lf 10805829783) (lf 14362165334) (lf 10805829783) (lf 10805829783)) (lf 46734412161093) (lf 193520355377184) (lf 3211559)) (node (lf 10920724719606218145828) (lf 113263389532354) (lf 136905372803241) (lf 3490139))))) (node (node (node (node (node (lf 548883) (lf 3473761) (lf 548883) (lf 548883)) (lf 97318121824421) (lf 6241755211) (lf 109412288176133265261609034)) (node (node (lf 1695903) (lf 15301640197) (lf 1695903) (lf 1695903)) (lf 3557187603) (lf 14295916739) (lf 9445818464107210014928)) (node (node (lf 18143619768329) (lf 92369177608216) (lf 18143619768329) (lf 18143619768329)) (lf 35738221977629) (lf 104576584825608357357961242) (lf 17249018097)) (node (node (lf 1318945) (lf 14630600794) (lf 1318945) (lf 1318945)) (lf 97926681079912863791333380) (lf 6778806307) (lf 3457321))) (node (node (node (lf 565253) (lf 3342703) (lf 565253) (lf 565253)) (lf 3020251173) (lf 15906480325) (lf 68727060930661)) (node (node (lf 1812127763) (lf 12080021511) (lf 1812127763) (lf 1812127763)) (lf 103366442524836) (lf 119311307530437) (lf 13651140118577370775602)) (node (node (lf 7969714099905612644488) (lf 117659019165736) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 16980091053) (lf 8389369947) (lf 3326211)) (node (lf 11476967587) (lf 47834058006599) (lf 130307766132963) (lf 3309887))) (node (node (node (lf 79791760533807327459983364) (lf 3187075) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 15906349229) (lf 14966972619) (lf 1135039063399366828)) (node (node (lf 46732801155093) (lf 16107044871) (lf 46732801155093) (lf 46732801155093)) (lf 35737953443865) (lf 12618104419007622332438) (lf 140754200232120)) (node (node (lf 4093911069) (lf 138550545711156) (lf 4093911069) (lf 4093911069)) (lf 11806208975238511067168) (lf 139103053717709) (lf 3326221)) (node (lf 99517145063587) (lf 1477224663142154308) (lf 16040927431) (lf 3342663))) (node (node (node (lf 1679493) (lf 10200743941) (lf 1679493) (lf 1679493)) (lf 35737416622121) (lf 132505178579145) (lf 62129856946257)) (node (node (lf 47830433718291) (lf 14227767313) (lf 47830433718291) (lf 47830433718291)) (lf 136902151184565) (lf 136903762043081) (lf 141304224522429)) (node (node (lf 8117414157133615939732) (lf 136352864600136) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 14161584323) (lf 14967038159) (lf 3424537)) (node (lf 11342766243) (lf 8560262142083443769480) (lf 16175145161) (lf 3490133)))) (node (node (node (node (lf 1597573) (lf 3375461) (lf 1597573) (lf 1597573)) (lf 8560118009301034123428) (lf 6241755205) (lf 109412288167125515646877738)) (node (node (lf 139273) (lf 16107044869) (lf 139273) (lf 139273)) (lf 33538661834773) (lf 14430134419) (lf 9445818464106941382832)) (node (node (lf 10330428900450345598996) (lf 116558433779736) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 68723570810925) (lf 122610379350171) (lf 141304224751809)) (node (node (lf 2214830105) (lf 15301689444) (lf 2214830105) (lf 2214830105)) (lf 125908377182403) (lf 15369789635) (lf 3309867))) (node (node (node (lf 1613957) (lf 3482023) (lf 1613957) (lf 1613957)) (lf 4094009381) (lf 5436465223) (lf 68726792429645)) (node (node (lf 10403094675) (lf 13422362631) (lf 10403094675) (lf 10403094675)) (lf 1507494) (lf 121510599237781) (lf 2039929)) (node (node (lf 1269787) (lf 131952670539816) (lf 1269787) (lf 1269787)) (lf 139101174472885) (lf 51133398294557) (lf 3482023)) (node (lf 15235113123) (lf 13490512067) (lf 130307766132933) (lf 3473729))) (node (node (node (lf 7379382255801213173892) (lf 3416479) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 4228259887) (lf 16040845519) (lf 1957999)) (node (node (lf 99516071190675) (lf 16912449543) (lf 99516071190675) (lf 99516071190675)) (lf 12953526453) (lf 122610110881943) (lf 8389615707)) (node (node (lf 6241624093) (lf 119859653066816) (lf 6241624093) (lf 6241624093)) (lf 869298094524989600) (lf 1135028616763703452) (lf 3293455)) (node (lf 125906229436579) (lf 114912455614661) (lf 15235342503) (lf 3457353))) (node (node (node (lf 918828892453732484) (lf 12080021509) (lf 918828892453732484) (lf 918828892453732484)) (lf 62125695672361) (lf 1728595) (lf 1657386792662171696)) (node (node (lf 10268893331) (lf 14630469649) (lf 10268893331) (lf 10268893331)) (lf 136902151184553) (lf 119311307448473) (lf 140754468700348)) (node (node (lf 4228128799) (lf 125358553464916) (lf 4228128799) (lf 4228128799)) (lf 14161633475) (lf 6376103969) (lf 3162395)) (node (lf 11745419427) (lf 58829979639883) (lf 15638012073) (lf 3424599)))) (node (node (node (node (lf 1335443) (lf 3506533) (lf 1335443) (lf 1335443)) (lf 8560118009301034107016) (lf 14027432139) (lf 68727060930667)) (node (node (lf 1187977) (lf 16912449541) (lf 1187977) (lf 1187977)) (lf 11363464596172608782356) (lf 1744981) (lf 974931)) (node (node (lf 101715094462613) (lf 10201415704) (lf 101715094462613) (lf 101715094462613)) (lf 11658900734476825231388) (lf 999920078253867210) (lf 3162371)) (node (node (lf 106113677910173) (lf 16107044970) (lf 106113677910173) (lf 106113677910173)) (lf 125908377247941) (lf 1876069) (lf 3424565))) (node (node (node (lf 581639) (lf 3252619) (lf 581639) (lf 581639)) (lf 11611234469) (lf 6375989319) (lf 139104396091621)) (node (node (lf 14161240211) (lf 14362001415) (lf 14161240211) (lf 14161240211)) (lf 1360022) (lf 990910679573217428) (lf 206716307161144)) (node (node (lf 10671579283) (lf 109963242962996) (lf 10671579283) (lf 10671579283)) (lf 139100905971869) (lf 8389369933) (lf 3178761)) (node (lf 55528088969251) (lf 14430036163) (lf 1062977070778040516) (lf 3178821))) (node (node (node (lf 630801) (lf 3539325) (lf 630801) (lf 630801)) (lf 11879702699) (lf 7583965263) (lf 1974511)) (node (node (lf 99516339658901) (lf 11274616849) (lf 99516339658901) (lf 99516339658901)) (lf 12953526441) (lf 999917878962176198) (lf 1711436586065690716)) (node (node (lf 12684861595) (lf 136352327729216) (lf 12684861595) (lf 12684861595)) (lf 1153027619828400288) (lf 6376087639) (lf 3277077)) (node (lf 6641602578041397330052) (lf 119311039013063) (lf 127558517047462) (lf 3195211))) (node (node (node (lf 9961593105864873607174) (lf 13422362629) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 106114751783081) (lf 5704933395) (lf 1657386792527724592)) (node (node (lf 14429659287) (lf 868369) (lf 14429659287) (lf 14429659287)) (lf 12684976283) (lf 977398781112287384) (lf 17181819102)) (node (node (lf 6375596055) (lf 138552693194836) (lf 6375596055) (lf 6375596055)) (lf 46734143692867) (lf 1585318752055590944) (lf 3277089)) (node (lf 1384489) (lf 120410416455883) (lf 136904835899561) (lf 3359067)))) (node (node (node (node (lf 1089541) (lf 3441003) (lf 1089541) (lf 1089541)) (lf 11611234467) (lf 14027432133) (lf 59930565189709)) (node (node (lf 1204243) (lf 10200743943) (lf 1204243) (lf 1204243)) (lf 103916265447589) (lf 1531274456545771588) (lf 1007667)) (node (node (lf 119307280507017) (lf 98967321215016) (lf 119307280507017) (lf 119307280507017)) (lf 16980123837) (lf 999919527894007962) (lf 3227907)) (node (node (lf 864779649745649808) (lf 138554572243056) (lf 864779649745649808) (lf 864779649745649808)) (lf 8412670172895966150788) (lf 1603340847750594596) (lf 3178813))) (node (node (node (lf 1630343) (lf 3449251) (lf 1630343) (lf 1630343)) (lf 12685025453) (lf 14027448523) (lf 139104396091565)) (node (node (lf 46730922074131) (lf 15301640199) (lf 46730922074131) (lf 46730922074131)) (lf 66524816023605) (lf 1761367) (lf 141303956054201)) (node (node (lf 1286173) (lf 125356405981236) (lf 1286173) (lf 1286173)) (lf 35738222010417) (lf 139103053766869) (lf 3195149)) (node (lf 55528894308389) (lf 44535120453701) (lf 1062977070777794724) (lf 3342661))) (node (node (node (lf 1417361) (lf 1106053) (lf 1417361) (lf 1417361)) (lf 16040452267) (lf 7583965257) (lf 16175194287)) (node (node (lf 6641530511650192507012) (lf 12885426193) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16711622825) (lf 999917328870719638) (lf 14020088513050138345532)) (node (node (lf 14832378013) (lf 119860189937736) (lf 14832378013) (lf 14832378013)) (lf 5033730115) (lf 6376054815) (lf 3227927)) (node (lf 8412526040113757855876) (lf 8560262142083443769540) (lf 16712016101) (lf 3375445))) (node (node (node (lf 1302663) (lf 14362001413) (lf 1302663) (lf 1302663)) (lf 7084346957107568115856) (lf 6107586627) (lf 141303419347177)) (node (node (lf 7895918115861830975622) (lf 16643981329) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12617859226) (lf 1794139) (lf 1949918)) (node (node (lf 14966595743) (lf 131955757547606) (lf 14966595743) (lf 14966595743)) (lf 55530505183301) (lf 193520221159456) (lf 3227943)) (node (lf 10920688686960707141640) (lf 119860593516738) (lf 136904835670185) (lf 3318163))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3490145) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 101716168335525) (lf 5436448837) (lf 109412288176133265261609002)) (node (node (lf 1695919) (lf 15301910628) (lf 1695919) (lf 1695919)) (lf 1378130076700524562) (lf 14295916691) (lf 9445818464107210014896)) (node (node (lf 31338296188951) (lf 98966247473176) (lf 31338296188951) (lf 31338296188951)) (lf 68723839311925) (lf 104576584816600607743361050) (lf 17249018049)) (node (node (lf 2214846489) (lf 131956025983066) (lf 2214846489) (lf 2214846489)) (lf 97926681115943859833552900) (lf 7181459523) (lf 3506473))) (node (node (node (lf 1122437) (lf 3408241) (lf 1122437) (lf 1122437)) (lf 3288703013) (lf 15906611405) (lf 62129722662989)) (node (node (lf 3422740499) (lf 12080701492) (lf 3422740499) (lf 3422740499)) (lf 103366442524820) (lf 119311307530389) (lf 1859795)) (node (node (lf 7969822186296669536392) (lf 119858042454056) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 16980091037) (lf 6241869853) (lf 3350935)) (node (lf 15235063971) (lf 12027628456416746422278) (lf 128108474425541) (lf 3350935))) (node (node (node (lf 79791760605864921497911300) (lf 3219847) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1433647) (lf 16040714443) (lf 1080994217999302828)) (node (node (lf 46732801187861) (lf 16107233392) (lf 46732801187861) (lf 46732801187861)) (lf 66524816023593) (lf 12618104422856248573974) (lf 136904768684216)) (node (node (lf 6241394717) (lf 109964048269376) (lf 6241394717) (lf 6241394717)) (lf 11806208974138999439392) (lf 139103053717661) (lf 3162383)) (node (lf 125905424130211) (lf 1477220814650114056) (lf 16040927399) (lf 3375433))) (node (node (node (lf 1417373) (lf 10201636888) (lf 1417373) (lf 1417373)) (lf 62125695688745) (lf 941365585509941392) (lf 62129856946225)) (node (node (lf 47830836387863) (lf 14228267092) (lf 47830836387863) (lf 47830836387863)) (lf 101716973658265) (lf 119311441666201) (lf 139104127525053)) (node (node (lf 1302559) (lf 138551887888456) (lf 1302559) (lf 1302559)) (lf 15235326147) (lf 14967038111) (lf 3473689)) (node (lf 11745435815) (lf 8560262142083443753096) (lf 16175145129) (lf 3539285)))) (node (node (node (node (lf 1204359) (lf 3391845) (lf 1204359) (lf 1204359)) (lf 8560081976655523119240) (lf 7315497029) (lf 109412288176132714901618730)) (node (node (lf 270353) (lf 16107217008) (lf 270353) (lf 270353)) (lf 29140480991253) (lf 14698569923) (lf 9445818463007429755056)) (node (node (lf 10330428896601853558792) (lf 117657945423896) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 68723570810909) (lf 121510733439131) (lf 141304224686273)) (node (node (lf 4362346525) (lf 131956697071716) (lf 4362346525) (lf 4362346525)) (lf 117111747322053) (lf 15369789603) (lf 3162419))) (node (node (node (lf 73735) (lf 3506545) (lf 73735) (lf 73735)) (lf 7315234853) (lf 6376005711) (lf 68726792429613)) (node (node (lf 14161191059) (lf 13422878792) (lf 14161191059) (lf 14161191059)) (lf 1507478) (lf 119311307415701) (lf 25233924214)) (node (node (lf 1270031589472165906) (lf 136350717116456) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 139101174472877) (lf 6241820749) (lf 3514795)) (node (lf 1017906985415508131) (lf 13893181639) (lf 130307766132901) (lf 3506497))) (node (node (node (lf 7379454313395251101828) (lf 3441021) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7449485359) (lf 8781650092566125297862) (lf 62129856929871)) (node (node (lf 117108257235091) (lf 16912539772) (lf 117108257235091) (lf 117108257235091)) (lf 12416622761) (lf 122609976631495) (lf 8255266907)) (node (node (lf 85837127663781805736280084) (lf 125357211287616) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1153027620096901296) (lf 1135028616763637916) (lf 3326223)) (node (lf 99517413531813) (lf 119310502125765) (lf 16040648871) (lf 3490121))) (node (node (node (lf 253969) (lf 12080685108) (lf 253969) (lf 253969)) (lf 62126769446957) (lf 5839167571) (lf 13577312605488510795824)) (node (node (lf 118207768879251) (lf 14630920282) (lf 118207768879251) (lf 118207768879251)) (lf 136902151184537) (lf 136903762026649) (lf 1153060608667254972)) (node (node (lf 2080595991) (lf 14227947604) (lf 2080595991) (lf 2080595991)) (lf 8338874188302428700867) (lf 6376005665) (lf 3195163)) (node (lf 11745419427) (lf 58829979607107) (lf 136905372803301) (lf 3473751)))) (node (node (node (node (lf 1597587) (lf 3539301) (lf 1597587) (lf 1597587)) (lf 1400875) (lf 13758980293) (lf 62129722712141)) (node (node (lf 1319057) (lf 16912523388) (lf 1319057) (lf 1319057)) (lf 11363446580124630417428) (lf 51132995625029) (lf 974899)) (node (node (lf 119307280507029) (lf 131951596797976) (lf 119307280507029) (lf 119307280507029)) (lf 12953559221) (lf 999920078253867162) (lf 3187075)) (node (node (lf 106113677910169) (lf 16643981418) (lf 106113677910169) (lf 106113677910169)) (lf 7822338331541218279556) (lf 59930162520133) (lf 3473717))) (node (node (node (lf 1122439) (lf 3375481) (lf 1122439) (lf 1122439)) (lf 12684992683) (lf 7449731143) (lf 132507057823949)) (node (node (lf 945840594210685075) (lf 14362402902) (lf 945840594210685075) (lf 945840594210685075)) (lf 1515577) (lf 972894631594852500) (lf 25233924152)) (node (node (lf 14698143899) (lf 116560312827956) (lf 14698143899) (lf 14698143899)) (lf 9298023808193998979228) (lf 8389369885) (lf 3211529)) (node (lf 55528894275619) (lf 14430101703) (lf 1062977070778040484) (lf 3195205))) (node (node (node (lf 237573) (lf 3383707) (lf 237573) (lf 237573)) (lf 11879702695) (lf 5436448841) (lf 16175194319)) (node (node (lf 117108525703317) (lf 11275477032) (lf 117108525703317) (lf 117108525703317)) (lf 12953526425) (lf 999917878962176150) (lf 1711436586065690684)) (node (node (lf 14832345243) (lf 138551351017536) (lf 14832345243) (lf 14832345243)) (lf 9445602263833815416992) (lf 6376087631) (lf 3326229)) (node (lf 8412490009117514285188) (lf 114912455614601) (lf 130857454583974) (lf 3490125))) (node (node (node (lf 1302673) (lf 13422862408) (lf 1302673) (lf 1302673)) (lf 132504104607919) (lf 6107619411) (lf 132507192107241)) (node (node (lf 10671546515) (lf 1187946) (lf 10671546515) (lf 10671546515)) (lf 1540266) (lf 1117012018962530456) (lf 2097390)) (node (node (lf 6375858207) (lf 119861129461846) (lf 6375858207) (lf 6375858207)) (lf 55530236715075) (lf 193520355475488) (lf 3178789)) (node (lf 26940786647049) (lf 120410282221763) (lf 128108474212521) (lf 3391835)))) (node (node (node (node (lf 73733) (lf 3457387) (lf 73733) (lf 73733)) (lf 11745452195) (lf 14832771277) (lf 59930565189677)) (node (node (lf 1543675923) (lf 10201653272) (lf 1543675923) (lf 1543675923)) (lf 103916265447573) (lf 1531274456545771540) (lf 811091)) (node (node (lf 119309428007063) (lf 105564391079976) (lf 119309428007063) (lf 119309428007063)) (lf 12685058221) (lf 1810525) (lf 3252619)) (node (node (lf 1335331) (lf 138555109113976) (lf 1335331) (lf 1335331)) (lf 8412670172896167501956) (lf 1603336999258325028) (lf 3277117))) (node (node (node (lf 1122313) (lf 3473785) (lf 1122313) (lf 1122313)) (lf 15906250925) (lf 14027448519) (lf 139104127590605)) (node (node (lf 46732801122323) (lf 15301927012) (lf 46732801122323) (lf 46732801122323)) (lf 31339638497305) (lf 12618104422856248672326) (lf 136904835801273)) (node (node (lf 1946378261) (lf 12080463924) (lf 1946378261) (lf 1946378261)) (lf 35737953509409) (lf 121510733455517) (lf 3244301)) (node (lf 55528894341157) (lf 40136939708425) (lf 16040927459) (lf 3162439))) (node (node (node (lf 1679505) (lf 1187845) (lf 1679505) (lf 1679505)) (lf 16040452263) (lf 101553901283135817486237712) (lf 1958095)) (node (node (lf 7822122132367603810436) (lf 12886089792) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16711622809) (lf 119311441764553) (lf 1711436585126035516)) (node (node (lf 12684861589) (lf 125357748158536) (lf 12684861589) (lf 12684861589)) (lf 5033746499) (lf 14967070935) (lf 3326231)) (node (lf 1368103) (lf 7969930299079227113608) (lf 15638241481) (lf 3391829))) (node (node (node (lf 1433735) (lf 14362386518) (lf 1433735) (lf 1433735)) (lf 8855234388183685070992) (lf 6107586579) (lf 141303419347121)) (node (node (lf 1253401) (lf 16644186232) (lf 1253401) (lf 1253401)) (lf 1392794) (lf 52233044189259) (lf 17249050873)) (node (node (lf 10671579287) (lf 136353804124246) (lf 10671579287) (lf 10671579287)) (lf 55531042054213) (lf 1859683) (lf 3375401)) (node (lf 10920724715757726105608) (lf 1679437) (lf 9150666052578913616040) (lf 3375457))))) (node (node (node (node (node (lf 1204357) (lf 3514795) (lf 1204357) (lf 1204357)) (lf 101716705222823) (lf 6241787981) (lf 109411845445267746617638954)) (node (node (lf 927837191354318982) (lf 868357) (lf 927837191354318982) (lf 927837191354318982)) (lf 1482805) (lf 14698602707) (lf 8892402629997261095088)) (node (node (lf 31338296188949) (lf 105563317338136) (lf 31338296188949) (lf 31338296188949)) (lf 68723839311917) (lf 104576584825607806998102042) (lf 17248952513)) (node (node (lf 4362346527) (lf 136354072559706) (lf 4362346527) (lf 4362346527)) (lf 117111478853827) (lf 7181459491) (lf 3522857))) (node (node (node (lf 1220741) (lf 3441009) (lf 1220741) (lf 1220741)) (lf 4094042157) (lf 8707854109071898132676) (lf 62129722662957)) (node (node (lf 3422773267) (lf 12885426183) (lf 3422773267) (lf 3422773267)) (lf 101167217803412) (lf 121510330785989) (lf 1851602)) (node (node (lf 7969822190145161576584) (lf 125355600674856) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 106115557138605) (lf 51133398294605) (lf 3416479)) (node (lf 11476983971) (lf 12027664488512300269574) (lf 130307497681093) (lf 3408193))) (node (node (node (lf 110512261243017) (lf 3375485) (lf 110512261243017) (lf 110512261243017)) (lf 3288719403) (lf 14966972615) (lf 1135039063399170220)) (node (node (lf 83417800140907063963435012) (lf 16643981319) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 66524816023577) (lf 119311441748167) (lf 1153058409375531192)) (node (node (lf 4093878293) (lf 116561118134336) (lf 4093878293) (lf 4093878293)) (lf 106115557171377) (lf 1135028616763703500) (lf 3211535)) (node (lf 99517413499043) (lf 1477224663142154248) (lf 15637995687) (lf 3408201))) (node (node (node (lf 1679517) (lf 11274616837) (lf 1679517) (lf 1679517)) (lf 62126769446959) (lf 1080978823360118928) (lf 62129856716849)) (node (node (lf 10256524826167014998022) (lf 14362001425) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 136901614280873) (lf 136903762043033) (lf 140754468831452)) (node (node (lf 2214846491) (lf 117661971955796) (lf 2214846491) (lf 2214846491)) (lf 13624729795) (lf 1004422578034032798) (lf 3490073)) (node (lf 11745435815) (lf 1663051) (lf 16712016073) (lf 3359063)))) (node (node (node (node (lf 1335431) (lf 3424613) (lf 1335431) (lf 1335431)) (lf 8560118005452542083208) (lf 7315628109) (lf 1941613)) (node (node (lf 401425) (lf 16643981317) (lf 401425) (lf 401425)) (lf 33538661720085) (lf 14698569875) (lf 1007735)) (node (node (lf 10330428900450345598984) (lf 119856968712216) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 11658630518499183001628) (lf 122610245066907) (lf 141303956250817)) (node (node (lf 4362346521) (lf 136354743648356) (lf 4362346521) (lf 4362346521)) (lf 125907840344261) (lf 1859779) (lf 3277107))) (node (node (node (lf 188423) (lf 3539313) (lf 188423) (lf 188423)) (lf 7315365933) (lf 5302214727) (lf 110016382146554406048989228)) (node (node (lf 10403111059) (lf 14227767303) (lf 10403111059) (lf 10403111059)) (lf 12349390998) (lf 121510330671253) (lf 206716307161144)) (node (node (lf 10671595675) (lf 138549740404776) (lf 10671595675) (lf 10671595675)) (lf 139101174472861) (lf 8389369941) (lf 3547567)) (node (lf 1351717) (lf 14430052551) (lf 128108474179749) (lf 3522881))) (node (node (node (lf 237585) (lf 3473789) (lf 237585) (lf 237585)) (lf 4228243495) (lf 1712209) (lf 62129856929839)) (node (node (lf 99516339626131) (lf 10200743953) (lf 99516339626131) (lf 99516339626131)) (lf 12416622745) (lf 122609976631447) (lf 2072701)) (node (node (lf 10805813403) (lf 12885770304) (lf 10805813403) (lf 10805813403)) (lf 1153027620096901280) (lf 1135028616360984732) (lf 3178773)) (node (lf 125906229469349) (lf 128106595147973) (lf 130857454813382) (lf 3539273))) (node (node (node (lf 385041) (lf 12885426181) (lf 385041) (lf 385041)) (lf 62126769446953) (lf 6107603027) (lf 13577312605488510795824)) (node (node (lf 10671562903) (lf 15301640209) (lf 10671562903) (lf 10671562903)) (lf 136901614182553) (lf 136903761928345) (lf 139104060407996)) (node (node (lf 4228112411) (lf 131955623329876) (lf 4228112411) (lf 4228112411)) (lf 1613893) (lf 6241787937) (lf 3244315)) (node (lf 1368227) (lf 12175256455500821782594) (lf 132506789388489) (lf 3490135)))) (node (node (node (node (lf 1597603) (lf 3359083) (lf 1597603) (lf 1597603)) (lf 1342097980676988962) (lf 14832738507) (lf 62129722712109)) (node (node (lf 1450129) (lf 1187847) (lf 1450129) (lf 1450129)) (lf 11363464594523139899412) (lf 51132995624981) (lf 1007715)) (node (node (lf 119307817394327) (lf 136349643374616) (lf 119307817394327) (lf 119307817394327)) (lf 12953559213) (lf 999920078253801626) (lf 3195139)) (node (node (lf 106113677893785) (lf 16912449642) (lf 106113677893785) (lf 106113677893785)) (lf 8412634141899923931268) (lf 59930162274341) (lf 3506485))) (node (node (node (lf 1237127) (lf 3408249) (lf 1237127) (lf 1237127)) (lf 15906218155) (lf 7449862223) (lf 132507057823917)) (node (node (lf 1220629) (lf 14630469639) (lf 1220629) (lf 1220629)) (lf 35737953542185) (lf 990909030104334484) (lf 141303956185305)) (node (node (lf 14698111123) (lf 117659824472116) (lf 14698111123) (lf 14698111123)) (lf 174826577051678) (lf 68725718556749) (lf 3227913)) (node (lf 29140078370853) (lf 7896134315035445444742) (lf 1044961022799544484) (lf 3227973))) (node (node (node (lf 9887797121271134814212) (lf 57349) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 16040468655) (lf 62127843418185) (lf 16175194287)) (node (node (lf 117110136316053) (lf 12080021521) (lf 117110136316053) (lf 117110136316053)) (lf 16711688377) (lf 972895731106496662) (lf 1711436586065559612)) (node (node (lf 10805813397) (lf 116561655005256) (lf 10805813397) (lf 10805813397)) (lf 1597507) (lf 6376087583) (lf 3162391)) (node (lf 8412526037914533249156) (lf 128107668906181) (lf 130857051930790) (lf 3440975))) (node (node (node (lf 1433745) (lf 14227767301) (lf 1433745) (lf 1433745)) (lf 106114751766697) (lf 5839151171) (lf 141303419363565)) (node (node (lf 14429642899) (lf 16107044881) (lf 14429642899) (lf 14429642899)) (lf 1540250) (lf 1117012018962432152) (lf 2097374)) (node (node (lf 10805829787) (lf 125358687682646) (lf 10805829787) (lf 10805829787)) (lf 55531042021443) (lf 1585318752055590944) (lf 3227941)) (node (lf 89462576903014139050622984) (lf 120410416439491) (lf 136905372803273) (lf 3440987)))) (node (node (node (node (lf 172037) (lf 3342701) (lf 172037) (lf 172037)) (lf 95669055742114) (lf 15906513101) (lf 68726792478797)) (node (node (lf 1812111379) (lf 11274616839) (lf 1812111379) (lf 1812111379)) (lf 103915996881045) (lf 1531270608053633044) (lf 811059)) (node (node (lf 119307280490633) (lf 109962437656616) (lf 119307280490633) (lf 119307280490633)) (lf 12685058205) (lf 6241869909) (lf 3260675)) (node (lf 3422855203) (lf 1630279) (lf 13134568224772871192612) (lf 3162431))) (node (node (node (lf 40134926082057) (lf 3506553) (lf 40134926082057) (lf 40134926082057)) (lf 12684992677) (lf 14966989007) (lf 139104127590573)) (node (node (lf 29139004497941) (lf 868359) (lf 29139004497941) (lf 29139004497941)) (lf 66524279119913) (lf 12617996332616565440534) (lf 140754200363224)) (node (node (lf 4093878299) (lf 131953475846196) (lf 4093878299) (lf 4093878299)) (lf 11806208975238779568176) (lf 139103053766861) (lf 3260685)) (node (lf 88253503491431971867082756) (lf 44535120453641) (lf 15638225095) (lf 3211591))) (node (node (node (lf 1286277) (lf 1089553) (lf 1286277) (lf 1286277)) (lf 1071953480082866342) (lf 114912858317001) (lf 1958063)) (node (node (lf 7822230220957683957892) (lf 13422362641) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 106115288703145) (lf 136903762043093) (lf 141304224653533)) (node (node (lf 14832345237) (lf 13422641224) (lf 14832345237) (lf 14832345237)) (lf 13356277955) (lf 14967070927) (lf 3375385)) (node (lf 1324083581899038726) (lf 8560226109437932765320) (lf 15638241449) (lf 3424597))) (node (node (node (lf 1695879) (lf 14630469637) (lf 1695879) (lf 1695879)) (lf 8855301943827497320592) (lf 14430150867) (lf 141303419314385)) (node (node (lf 18143619768341) (lf 16912449553) (lf 18143619768341) (lf 18143619768341)) (lf 1548349) (lf 104576584825608357357961290) (lf 17249050865)) (node (node (lf 14966579355) (lf 138552827412566) (lf 14966579355) (lf 14966579355)) (lf 55531042086981) (lf 7181475939) (lf 3408169)) (node (lf 10920724719606218145800) (lf 5436448843) (lf 61030211084363) (lf 3408225))))))
set_option maxRecDepth 524288 in
private def p2223612 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b4e16982aa94430ed45104ad188420e52567c42107352afe02d805d01321924346432d865a18f431f8abe959b16242db463b865a18ec31c8abf8a8201ac19786ea865b1b9c374832d0a81271615e803f022115062a089c495670cac152486f875a173a3c1c78310de000443180e1152b0b5415648678ca61a0a3c1ca95156621ac55f8867058a2afc3c14acb8bc61742564c2bb14a52b1e4e986ac957f038455f82ac958b154437b4ac394c61ab23e5c82b0f95288632a85ce8f07219c54a8021003e1ad441b87830e4e1a545104ac18c1e16ca55fc00105b2218a3c1ca9501c2008400e87830d5d2af60f782ae9577154c2ba4ab98d6a2ade50a883695672acc5514ab5847e01aa559c001059e218a558c2dd0d852abe17486c0955b1cc43f384bc955716943534a95911e2a54551c0e105592a865088298952b000416e88628fd720ec3f54a8f90aa1f9a53dc2e90d8528ce13782009453038452540018002223c0708a7b058228cc4378021003e28a434a8295150b1e443938a51906e1ad2514c2ad05a60acc43381dd145128ce1608a510042007c00e869514652946160801f003a29445534a7b81c221ac53d8a948f0720f4395878302da07f253dc001111e0b1c00f801d15222a9a528c7670e5a20fc3584a3580460074550474d862a0a8a392c0730e4a1d32000c0e100022a3c525886b0d36008400f801d052a1e443938761146a0442519c2950f221c9c3b08aa6800303845478000944f116c2bc4001944e00040708a851466063c011801f003a04443af87610eca1cc4393872b0fe61f743c18a5110d629ec55182ff11261bac28e84a110ee14ec43f8aa588ea154c2814aa3860a29ea542caa3031e2a12551ca85149621ac53d83051549289e0708a8f144d2a2e3ee884b0ffd289e43d80e10046007c00e8aa31516137c43b8a31144e21ba554c31b0dd52a2e0708a33154621ec0708023003e00745458877144f063c08887610e4e1f74250851f144e21fa545c01f003a2a2c3958765154f063c0884a8b88fe135c1cf8023003a1f2c1e28a8a954b1bf44494aa3950a21ec0708023003e007437e8893031e04443b087630e4e1ca43ee8801154627ac43b852f09412a8e2a8855d0aea148c43f4aa188b60f2254fc2d10d892a7609b82fc953718d40354a9986561baa54bc84103fa1e1e39787868f0320ec3c04a8b950621ca544ca1d13d9000600080e115122a2c4474a95945621ba549c3910b652a2e549886f152a2a4c437812b14562a2a535c63914d52a561608a2b10d52a4e00f801d058e0444548c7670e5a20fc35a4a8980020384525886b146604ac15c8a88951f0ad41564a8d934e1f7a545c86b1513041453d4a8783d21742528c021003a27c40ee81fd14a12a16382886e9507179c35f4a8194da1dfa53fc65d0de529f61d785ce94f7008400f801d02220a64538876094f31ca44004a778bc21afa53ac2d10d8529ce17186c294e3212c3c84a6f8f8e29b6425880c94d718ec0354a69907e299e403876694cb0e442db4a638e5220e23b5c8430ed5295e41c883b0f511db62fd8a12820b0bfc17b400181c204143b68001031e060c4378a571462223a52bc86f0042007c00e86a90d6220dc41e87270e561e443c18a63145621ac14c82ff069e0d44169826114ad298e437812b14c30ab452fc34905ed297618d82f694b71c543b5812c94b30cac165834e94af07dc4334a5586420bda529c6a90d612936011801f149929460f48866949f0e4c0354a4d88da127a525c2d1055929263958782948f18fc0354a458bd20bac3604a438ca61bd2520c1e9056528fe2a186e6947b20dc51dc84b109128e626f86c4946f137c3614a35831e28ce4378a3185ae0ab2517c1e9055d27e6011801f13f128b638282e30d8128ae16582ac9453008400e81fd0d66281e50387828f331cbc3cc4a278aba1bda512c6530de5288e196806a94431e4414a4a1f859a0aba3f1c72d0fc5287624f8a1b902220ac3f04a19852a285e3f188070f2d285642587dc94270b9c3624a1193921e52507c1cf0545283641c883b104d282e29186d694131f2c503c82b10791dee419877a90af0b5c360476d83ba1c6607082b282db077415940558e021b9a000c16d00aa000442b80e90eb21c643b6812c940b0b5c3614a03875e27da500c39107c927fe3c287cd8e5a1f324fec3af0ba527ee3a487c190661f024fcc46f093d27de23f84dd09ad27d6329868a93a327443c849f386560d524f8c2d1055d27be210806a93db0df42ce49eb88fe137c26a47d18fa2210c3d949e98b6e16d4211863700d5279e2db85b508460e524f2c65f0892021a4f1c57f0c2218124f0c57f0c32180a4efc847102f215440b49dd8e061bca4edc5910031276610e82fc93af086417c49d58b1a1a9a4e9c80d13a3212c41b49ab935600124e7c0b7093927362b286fa939704dc28a49c98e5620424e3c4c1093a1f9c39887da937700140de89ba938b14fc03549c38dfa1bda3a3c7470e77015c38c873a93831c5405e89bf8e2600124dec0051377015c38988430e7126e610d82f4936f1bf437a49b5846e0bd24d9c21b06460bd24d8c31505ed26be18286d4935b0ebc26943f787ee0db24d5c0730e2e21143a349a98e8e01ca4d3c729109926960f185d2934703cc26b49a183d2174a4cfc0d70969) (ReplayFast.packedGroup 6 0x1bf417f8b4d0976164c02e805b169e179c27984ab0bc22d4632286e6969f02ec47a857f0b36204439587950d820bfc05b82b5053a0a6446c4b4d817623d42bf89010c322cfc5a5c84d0e52203c2cd4b4988da14bc24e8a8d0db52d1e16888d8968b063c0854b4385b6235205dc28511fa06bc04b8095012602ec46e8b2511b206ec46a82eb04261adc1a94b2585c61e3a4d3c9a7101d1e3e04b80950e0a0d4a05dc28511fa02ec39388250f4e06bc47a878f11f21844592876711aa06ec1378aff11b2238427788d1031e0b0c1a28b3b85fe2cce16882a2964b18442f388e115fe2c8e2f488d4960b116c3344aff84de1e6e22d86728f1f0a1447e878d8b262ca23b3c09701262c12142c0bb0e4e20dc14288dd035e1c8635a871f856a0b141bac8d50413025c04981e904110d561658354850b06bc08188e9050a23540dd88d9145603cc468835785921ad2142c097012607a4169820882071aa435640e98a3a12da05dc8f510920dd446a80bb0376236417f8b3f167502ee1ba88d5164606ec46c80bb059e234205dc37511aa06ec46c81af05522bfc47e80bb0d520dd446a8b23056a1acc41f872d0ece06ec46c80b705962374553837511aa06ec46c8b23017623d457f88fd01d21aa415a86b3107e1cb43b380b716660b2c46e80e301a2129425588390e5220040d981b9109220c4406857f0b26225c42e808902062c94142835712021b245a186a30e7211dc4df435790ba022436783570aea15e40a584070627015c39f87210f3a0c4a1abc05d00b6154437b86ef0dfe1912142c8f5112e2174044807900ea017402c869b050a1e343c787150e421ce43cd871f000a0d5c1fc8b430626052c17b8575027215442894b438afe186418485990da6102c02b4b33856a042c0c78b32968323d44808b3f8d920522074caff01760dd446a81bb11b21f740744b3d8a3223b259dc321120103a6472846d097606bc27a80e9093a2cae05b875b859e0a9a074c52f12020b3c59540bb86ea23540dd88d916460b3c5918aff06ea23540dd8849035e23d407488e5017624043a7c6c90c321c4e29786d2817706bc406837511aa06ec0dc81b315fe23a459180e911ca234446c87dd11ea01e402e805910c21d3c05b829d01ba005404d80ad01560fe4598889710ba022405d8377000a1c4c38a873900ae14c424e846f11da157428d40bb8afe166405d860f0a3a1bba3a7c37511aa06ec46c81af167103a646888e911aa23f424984dd11c22cec41c883f0e521cb43d488010ece03a238ec51d06de12da0a4c6190da903a601f82b511b2225c42e8089059623740c78111021e02dc04e82a905fe0d041a2817104c603a43ab875b0e2a1c743a78749019201cc0a484510af52cee15a86b496730c841544b3385962372591c37511aa06ec46c8849035e23d459989010d92186459186d4966f139427088e115e6239259ac47108e626f2599c37511aa06ec46c81af16552cc62bf861b06fe1662592c2c9031e1ad441c883f0e521cb43d48767068a07d408840bb8afe1664250849b0c3602ea57fc37511aa06ec46c81b3037220343ee81af11ea15fc57f82d1166223a427384df11a223942cc860f0c32186c308890111f22c9428e84a1093602ee23880ba96632cc447288f50afe166430786190c22240447c8b2509560a9a598c46d093e2cbe05b82a695e3026404b860f0c222bc257fc37511aa06ec46c81b303721f740d7889710ba022402c8861077a23a457f88e109d213bc47288d106fe0ddc23680bb093a14c402b87390e2a1c4c002809b01ba0b4415340bb912e217404480bb018226f2596c3210dd52cae19082a29653178458b4b278a6a1b4a592c7090dcd2bfe1ba88d506fa23941de81bb11b206bc57f4b2385fe0a8a57fc4ed00ea22641688afe96431bf43734b198dce240257fc2a701a203ec5254375835e025c049837511fa17a457f43bd89c6137c470837d11c90dd640681af11ea025c0498375077a2bfa4d5c57f0c2216621dec57f0bca166430888f886eb20340d788f50afe225c42e8097012602241b78597163223e40f4820d041217ac15a82d3059a0b6447086b511ba23644688af306f60dd441a8839107e06d40de88e50e621ca439687e71002209c3b389ab11d21aa438c8b1f00ae1ce438a8713000a11e405c84c3077a043258fc189017e042a4d5c8d1112e2174044805910c211fc22d818f0ce619a42bd857904ce193428e84b7016e036c085809b02e626aa38bc8450e2d2c7604c80930bd60ebc1ef4b1b831a1d1e3a38072963306bc04b80930bca2bfa58bc099012e017402d865313ea19243434b15845608941a24b1386361ba2588c6f30dce2c3e29d8566961b157437d4b0b85ce084a576c097012a2bb2584c18f0af12c1e32586f4960b0b6c1094b03898223a24fac099012e1bfc4fa4b018a3e126a57fc1e904192bf639c805695f707a45694af988da2bde061849c95eb17ac16488d495e70df42cc49bf8e2a26fa577caef107d2bc634688f895df1f8c24e4aed85760d4c46e4aeb860a1b5a574c5991436126a573c69103762b8c572ca110b352b8e34a80c303760af414a4ae186c210541cd4adf8902145251fc70d15ba288c31c8a3e95bb1bac374854514d52b6e1698ad983d20842511c32f14452b5e20f841b0b652b5632b81ed0ba1)) (q (ReplayFast.packedGroup 6 0xdbc25a4b8786de0f720a4c05d00b205242ae8548970b178434549fb93f601ca5c1c09901260ebc2f384e307c52e0627186c496ff030c14a4b7d88b615c2508c1bb052228444f64b7b81862afe57786b2938f03cc468414980ba01640a4854e8e5b1e6c396882c82932afc03a80790ace142c4e385510a3a05225bcc70116ef025c04a835282931a9c47488e516ee23f437e858913b623c41de8173016a0524360811d11a2030c5a347dd8fba1c9c3ff857496ef239447486a90d5a1aa42368835106e1cc439387e70fba130419d80e1016e02d44edc89910c2163c4ed4b758b121a9a53ac09501260ad4163812711a1271e5bc88e511d229d447e89c70aa214745bb88dd16ea23445bd8a53106e1c9c3ee833b018628ac46c4b7b812e025415a835296eb1aa404a809316e92dde354809501262dda5bcc8e511d229d447e86a9138e154428e80950126017402c854f0e0223745bbcb7311a22dd60938123056a02dc3588ab706752dce163818f0d6215d453cca79107129d602e805914ea1bf42a74a7594ea1b0a5b8c03f037628ca5b6c26f03fd29d647485510a3a017402c854f0dfa2db453a88d896db23945b68b6f85ba23425b6c0c306761f7439387ff05ae23745b5c18f0ae9271e47488e50aa2147402e805901c2153c4e388fd0dfa2dac36188d916e20ad446880c305ae0cec46e87dd031e1c9c3b0810a938f23a4070846d012a024c35489c7098202dc3f38b6f0e62236441a80c311a22db40944b71812a024c02c886101d60b7406f812896d72dac5b78a7511f92dbe07088e908da1aa426087e70e621f6c41a849b06de23a43548b2701d623445b68b6f11c20df447882a7039e235416486b296df23a4354809901260f9457a86b296db0ad43594b27812a024c03a8899164e03ea5b5c0e111d202dc53a88fd138f11b435489c696d32a3c41a4b6780ea016405981389653087c17e4b27859e04a2578c05910c202b406f4abf8a12017402c85489023164c58b480d84de19aa389c37d0935052605d88f50afe2bc448086c90c32166c4078729109a052447084e90e2623920a4c8f50afe02ec57889010c32166c408872b0fc20524472846d06fa14bc24d41498d6e23d42bf80bb120218642cd880f0e5221344068727104a1ffc36484ed11a22c9c0a486d30a662afa578c0bb11ea15fc578859b0c222ca447c4af18bc22bc25b2c46d09352bc635b805b0b26017432286e70a3a23e440687270ffe2bc447284e90a7623844768b6388b62d862a9857095e31474408872b0fc211b424d837d0957179c4704173817623d42bf859300ba016c25584e911ca05cc35b85f711f21914308859b10221cac3f0833b0a3a14bc58c4173895613bc46888f515e21bf4480861902e52bc625584e911ca02ec47a857f0b26017402d8af10b36204439587e10676147429789010dce2c5c3224ad9812e024c16d8ad896bf2c844804b5d873e0f7a255c4ab11c12c461b286a6895723d405d84ab11ca15fc2c9805d00b62ca447c86450c22116c2cd880d0e4e20945884b5b91ba2d6616b878e962323d430884ed11a212ec03c807502e619a437e864b16212ca65948b4d8e0617843604b378aa2192c3794b298b261af458b459f85ae2372255c57f16510ef605d88f50afe02dc1de88d1095623942cf84e709de23a44708b2988da0df4544459f91fa23d405d83bd11a212ac47280b70afe167c47484e511c20df44f6880d10221c9c39588370fc2127c39cc6930d59167e47e88f501760ef446884ab016e167c48088e50d5215fc35688370e4e1f74406833b0b36147439c44ab816e167c480857f09da138425588fd11d21aa435688370e4e20342cd87398c1e184439088f88e2b0bfc377459f8afe1b2430c859f11ca13b427088fd11d21aa45ab459f8a5e1b4c42687290fbe203c19d8b3711d10ef605b80bb077a167c5948b4d02e623f219dc46d093905ce47a857f01762404364859b101a203c39387290ec21ffc412884d02921b4c0a5852f0a66239427488e1157e05cc113c70311f105ce44b885d0112116c3cd8669049a089c32680570e721c1438a88dd0e8a063c19d8073021605cc2bc4abf91ea225c42e8089157e23e422d879b0cd20934113864b0c9a015c39c87150de61d142a88073030a15e255fc593012e178455f4b57958e166a5aac09701260ad456c4b4d91ea15fc04b80950b36203439388370d6a0ad4163834b11b92ca62cf83bd017623d42bf8593165223f45a6870111ba0b1c5a9c6b5169f274c2cd4b4d81fa0ef403b805b00b2218437584ab01ba004c055821f05f52ca602e805b0dfa1ba45948644968307bc2eb4b3d83de174a572c18f144d167e1de88f50c1e186430889010b3e23e23d7c3f90a35167e37f86e8877b23d42cf861912020c841de47218dfe1b9a1dec3bd11fa0bfc05b80bb11b20b0454282988b3f0ef447e82ff016e02ec47a857f0b3e23641608ae50531167e17f88f50afe0a7c2cd880d101e1c9c3948837109a2d04195872111b90ef607e80b7017623d42bf807900ba01644308b4d11d2137c1de88e501ba005405680ab07f21ebc2cf88110e561f8424f84a108de147459e47af91ea026404b860f0c3218443d78900969b0bfc47a8099012e2d345a7860f0c221ebe47c87090bc21a32397c72f0f5d2d3e17f8b4d01fa) (ReplayFast.packedGroup 6 0xe6a1cbc02b072d0e76015839c83b300a40ec41d5805207520ebc02903ad074e01481d2829f02540a74bed882a2fb2570c02b15c1314e2f986c498a308c413f4c4f831e0ae41a04c4d82c2153c625c069066920ae1da85d688831a14220868c903b20ac40e484990921ac2624c1dd10770e7c2e9479390761e4a623c8371033212c40c4c458432097a424c849106d310e0bf82f68e8b1d140394c41846e087a1c2c3c707920d641c2430d8a6a0c3436b474180ae1fec3a04c3f8d3a166261ec6c90c261b5261dc52312d120a6414882b10051c5e38b80048f6f20cc3db4c3985fe0bd23dac7d9108a1ed261bc61112d930d62fd84ef0d8d30ce0d181d89863069c17a4c2f873e173a616c6cb1857148c36948499096212436a4c2984660bd20a7c177029e0662534ca69021d309e2f986c0984b11d44b44c238cd61b54610ca3b1049307e1c785b2983b0c541a54a9b8c1e19ca321c6371535190632080690c85306e36489e28f7b210c3de4c1983d20aaa60bc1ef0565305603380650c89304e42688010a6a1b5c0a18574967b164459e4c1184b6087a4e8c68f0d361ac44e88290981f15142a1806a981b15642bc842b0979302e1a482aa98131c0c35f4c07854e0a8c0ae80dc980b03bc15649e793ce00ac2db4ae9883e1192418c46f15d11a8e41886a2980707142da45f98bf2300616d86c097ff196c37a4bfd804e00ac25a4bfb88de1c4a5fcc47f09be12ca5fbc6530e061bd25fac5650ded2fce464808697e3145428b836b07f12fbe2cd8a8103f91d16421874497db0d841fc4beb930e13a44ad4be9804e05745354be7804e00ac25b4be5977e1b4a5f1ca2511f12f86091839f17c12de615a8b7897c303842614bdf91ea2f7636486190da52f6e1378672940313a45004bd98c460df45ebc6d3151a126a3efc83b0fbd286e50d859896972d2c369480f9076203a5eac32105491d8e41d876297a71c1436147c990761f223d7c4dd0f5d2f4604c80970c1e1a342ec88f50c3223c25e7c58b0d4d2f3632986fa9797121c3534bc994120f0a5e3c73111e92f163258668978702bc17b4bc18c961bea512c6ff14492efe30c88f4977b298c35a4bbb947a1ad25dcc5db0ba128062f88099012628025dbc6fd0de52ed641588289767116c1e14bb18d5a2ebe55b849a975b11fc3534ba98c66026404b87090bda1a325d3c47f09a52e962c481cf0bbe16da081c1030de52e8e3088b9e93e7025c04a82e313e51246009801709210a1647a8611050a2e7e2bf859a8e931d240394b89974a1cc25aac5d90b652c3e16086b094f3063c2ba89df94f21ad241cc2c916aa2352402c7010ded1436081850d0ded1f9e40388048f5f11fc4d647318d92184c36947278c22166a371c9df0c091436371807700ea016c02c82f505ee143409c8013043d1436286813717111b8e371810300f2017402c854f0a9a120435389db0b3f005409b87ae8293194c38841038a3a01d444c85510292167c5d388f9020623f43f388dd161e0b445308a4b107203ec3ff80d10e4e0a944248730961f1f9c587807500b6016419a82f70a1604e4009807716e7016c593c21f05e9298604a809305d213b45ce4839812a024c2b8857508b6063c47088d109d20ba45ce47e782061e465ac88fc8e630bfc58789010a3a2e8a394c2d706a5040e2cf807511322c9c46e81030e5228ac07d80af13611ca60818b2711ba167c47486a9174e23e40a485510a3a025404980d705c204a42758b9e82072c9c46e851d161e040c41b872710922dcc41c872910021e4441a87310fce167c47486a90aa201e403a85670aea142c48088d914c20b5446882f705fe1b5c34c869b098203fc1494a619202025c04a835314c20d2a5b9c8d9020620dc3938849106a1cc43f38b2711ba2c3c480859f11d21aa42a8851d012e025403c8075056a2bb42b3834b0a16298617f86d714c21a6407084c08207167c0814b278b3e23a43548ba910921c9c41b8b2711b20aec3574b279752212439388370b3e23a43548ba711f205242a8851d0e562dcc52988e111a213ac1638a7511a203ac06b8b2697532c3c4808ba711f214745d486d31757184c47a4ba9961e2e844804ba78aa22c3c521870311fa1c1c46e851d0b3e23a43548b7311a201d403c85670a1605245d3805b00b20b3c5d44ba79202237447486a916e6234402d8059020620d441b87310e4e1f9c4248ba717530cd417b4ba781ae0ab415280e105fe130434c86d68207040c4744ba590921c9c41b86ac97471b5c5d0c6c911e92c3e2cf814900f201d45874b9f8e5623825cec0d702512e6e2ba86d7173328ec3ff4b8b812a024c07989f785ba049a2cfc14908fe147404a809300ba01642ae854d1716167c46884e101e6048c0668b888b3f23e42a8859f11fa27dc4708b7d10021ca441c86b5056a0b1c5cbcb7911b927de23f83af13ee03dc5c4c9db0d4d1cae5be8a790d59167e37e84df0d862d0c37e84df0d7e1b0c47c85511706176c395859e96df02dc5c4472b91c2116c47886fd0d8609bc5cb88290e56200c2bb818f16dd2e5e3398b958c2223d2396c72d10092e4e3c0880097230c8417a4b8f812a024c15a82c711a203cc27081269717016402e855d0a9a026404b86ff1716016402e855d0a9a1bfc4fa86758cea1bd25c6c099012e2e2e32986889713))) (q (q (ReplayFast.packedGroup 6 0x2e642bd47378e6e1cf268bc46f09350e861d084769a2b11fc26e84b090c313bc430447788ee12f2689c09118d9344623a86a29a1f139c3624d0d88da12f2440c4ef110127de07984e713ed342e36f8512935b138c4d647fd8ed21ff2684c1850e8d341e21e84669a0b13a46704cfd99fa144a681c48f0d4d1dce2ec85890c6616d20c8c5750ae205a40c884590ee5340622d8b7d028a15e222bc4570c2a19a2201c5030806141a67fc03f078933f60bf851899f715e4203857499f307c42eb4cf782a202ac06d4ca7807e0f1c65383c8990300cc0168c81115533d62ee8a7c99e71c34446445188a20e8c1e34cf191b20034008800f0fe52cd6667837d0c5606cc59a849a99df03fc2ba4c3b8a5e30ea676c589152533ae0b8816b021d33a600787d499cf003c3fd4ce590a21f9c2ba44558a66115223cc09d08f2130200fc4510af1000600f801d00020432671c0f3024933861c884b0814711e405184c099bf11cc05e849c886b10d425e4cdd8afe24f266dc5830b021c5a657ccaf15ee11c423987168adf1e5c53387e30f2a1f2c4e480c3007e0df466789c50ade0f2266cc58919160ecc4f34cc589de3312558c4e71561335e0798cd589ca0ebc26b4cd383de0ed465d4cd18116023c1004ccf86fa126c34e89ec999b11cc05e8abe971723445c588e88b430df42d04ccb89c62a0a664c57f12f1331e1be84a0998b17c435f4cb185da32c2661c4ef15053306335866904ca31b265fc46d098132f60628292997700440068038997300fc1e44cb78b1217642da4cb583761682659c44317d932c627386c2995f14c4296873a995b06c40db8b349433030c50c8af69957176c5664ca988e211cc4df4ca786b20e92652c4df0d7d328e0c7810e99430eec2b84b6f94da29c42ce8b6f0529327e23f84e1193b03cc26a447b8b0a11ec3514c9b8a42115622a857099330afc3584c978b6e16cc12081d295af2b5c2324c9581e60ab23dec7bd0f65324e137885a9923264c22d895e991f007c0108294955b2ab441a476f86de06bc56647518ea21dba646c449076d322e2c485db0b9d32262c485b2990f09943384c8589da2ac263ec4ed18f9320e3a8873c9903116c1e34c7f812202342bc48ed91da0044006800f0fa531f617686c298f70b7436047738e461dca217c033085e0e0c00287c298f314b41bf849a98ef24e42a9893698eb11d42604c7398e60b1415d891a98e7247415f893098e3158c2b2801098df10fc22383e298db1164229874698d7036419482a498d305fc09c4c67859200fc1004c658c8601ac631c3930b71318612d825d0359317e0f685d698bb178c2e74c5b80f601fc2b34c59807600dc26b4c57887e11a2628c6cb0d92260a61ac523130530ce1de88f0919b1fe43eb88c98afe166245ac8b5132618644c648c588b600fc1e348c18052009c15348bd830203ea45cc58f0b9d0136049804c916b184c311898a916312d40af84b0915b121435348a981ee0ab2452c5230fa52276009889c914300ec01c85d690ab068c42a489d81a2226615382a5047e075244ac4e91103179c36248618be21b1242dc18f05860d1242ac23303a500664468018908721f4421483390f220ca410c8711041201e44a88068ff722443fd47f991121fe23fac8750fe91fce43687f28fdf21943f747d7910a1f5a3eac8690fa91f4e44087d2810f218404347a590c21e9201ac0250069212e0148c32908b094c628404d804a0132024c0250091012e012804a8087022c021404181160102022c08b0089010e0168042808300b40204045805a0112043c85b010d00460088086801f003c043400d801a021a00cc8c50031210e45a8018906722c400c482191520062403c8cd00311fee46480188ff3230400c47f5915a00623f9c8a500311fbe44e80188faf22f400c47d5914200623e9c8b900311e9644c801880fb01f400c407b80f6006201dc03b003100e601c8018806b00d400c407f80fe006201bc0370031015e3d28056800b1e94002475d8f4a1d723aac7a50ea901ce3fd80728e47208439147b990421ee238dc8330e351dde41987768ea320cc3a8473790661cda3d8c8450fa51e2642287888f3f210c3cf475790861d5a351c84b0d451dc642587f48ed321543f9474b8f621da2208c80708211d0e40387f88e7f201c3f744398fae10e2208c7d5082105363b8814c80e71d2c03940578e86015a39ec73d00ad1c8e39f8056800b1c8c002471b8e3600125a5c62316952dee1608b7a8b3f123c2cf463b8e1a18ea58fc2b9163d30161778c3495db0b546024ad58b222b524f2c2b515d90e9e01d89e4832302340c840c9803e03220dfc021037d070601081c081cf00bc07341df8062077a1d2c033074d0e0e01983a48047008c1c1438180460e02021c01d0085010600e804088bb024422e4045803a0112063c01f018d278636489e098ab17c45c04c33846630ca589c70b1625314604b8c5093e71c2c4f94ae981322ba25c5c4e717152b460158ad095b317a456c4acf80562b3a234c09908d10ede01d83b6873300ac1cc404d806a0132232c09908c9119e04c846681b7009c06d40dd804e037206fc02701bd09f604b827c84f7025c13d4049806a0122025c0350095066604a819881f700dc07d439580560e5213fc09704fd076e01481da833702540cd439b8056) (ReplayFast.packedGroup 6 0x1c0c4464be78016001c00487fb055a001c00580091182381c702884308fe1fbc438818f1c1a20fc3f38e0b100e2ff45f384dd0996147443a857b08b628944464e0b8012001c00587f31c1621c2706cded0d69382e1828cab110a002c00480071c1320dc51d8dcc9c0b038465588850012001c00587f310e237b43548a53106e20d451d8a8f1c09381e65588850012001c00588c10fe621c401380251bde138443e8ac90d5220dc41a8a3b151e045c09080e11c0b380c3e98db1100e0c146e64e0388ea154c2604117822e0ab26f7c05f004e00946c24ded856a002c00480071bda20cc70187fb118237ba701c2b50016002400388c10fe637cc3f782bd1c0537f6502870b1b6937ce02f8027004a32142768129024a05e46da870b033537b66f6884d14c637cc4488dfd1c0537ee2738ce29bdb0024003800b056a37b444888c10fe638144108705055a37ec3f782bd10d2381c0c086f69bf70ad4004800b000e38146fd88209b430654156870500c21b1c08b86f506a6361c6d04e07856a002400580071c0a2084155870503ca1bdc37a844b010d3816004800700160ad446087f3056e380e6a388689c0314bc5b24dff856a30626fec2b50012001c00588c10fe60adc15e882110ca37ee0ca87051bf3365437a4df58c221fe26a3c025005217a46a34ded9be637b441b4df3856a002c004800718320ab43ea82c90d5a219435480f3108537b615a8027005237b46f98df49bef362c6c84df5856a0024003800b0052009c1508def8fe60afc6f74df3801600240038d110636201a688c2ff1956221429786d70dba1a3c34d8623111a1c1c6884df188da130a6f7cc1910d137b643882bb1bd70a9c4364de990da379e18a82a09bcb175c26886fa9b471c1c5214cab9b46224401580291955378e0058009000e328c01f87f509d221e46f0c18f0186042a6edc26f060a308a6d6c6d514761e9a6d1c02b005216242dc860f159a177443a800b0012001c2ec80191b5a1f546ed864b1b46377e35a883d1bbb2ed45824ddb9bba00ac01485890b722b342ee85d91b5a1aac030800b0012018c17e82f70c8e087c18d8321010a09642eb8ddb076d37762c486a70df6017c003850f18d1376e15582b301e60bc26ecc7070de9368e15a82bf1b45375e1278249067d375616682aa9b5b00ac0148dac9ba70df4579869d093d374601380291671373e17f800b0012001c6e6cb3f0ff1344637a86f71b36361c68888889b9714a436586d69b931c2453b4dc788de14a424e4dc584de116c3384dc38dea1bdc6ca8061001202040bf8b289b830c040db82909b7f17942e847378e6e01020e0c7770381365632e8d94997b0c0c65e4dbd94a6295c1a04dbb8bd21b126c9c305018614bc14987970f261f8c426849d0d322baa452c00b0012001c6c988a4803f156400f4db989be36aa6dbc6230db915be061856e969706ec5a54db580be00ac0138063096a3504240854c9b671c3c2fb86c69a6b06ec69a462b8c5632d420586d28c530c2c3144db18056009c6d7c53b0f3b120425b43118186217c00d8b7b093e052c20583110e461e726d6c5df159936ae23f8bfc9b27002c00480070a5e364c240883287df0d6c1f7430f8e461e741874da986360bd26d3c0270052369619582a89b4723044364da184ae09f26c8c0e101e636426cfc34302860cfa203c405080e2d926cec14b028e0cea6cdc00b0012001c6ccc57f0ff1365e38086e884e709cc12f4d958cbe021a6c9c00b0012001c28e852f17ce20ca688c00b0012001c2b2856110fa1f4c3668d108b2b28ec3698a150d46165424d4b4f83762d3c3574d91997e21f26c3c65b0cb2021a693c1bb10be216400d8d271b0e27b26c7c5810b0626fa2b7c1bb0ade0a526c6c061004a00a4239c20f0426095413f447188e611c44dd4d8b8aa2201269ac37d13da0a5434e8d349b1309bc0fc4ce3804e00946714d878b02160c4de4d85825204940bc819a9b0700ac01280631a0f0f8468383e49b03063c3ee8af89aff1c1437b4d7d8bf61b126bdc37f06ee26f26bcc4430a3106560138025032a03bc0904b9f837a2e7a6bbc06700ca19226bac2ff055135ce198833300d527be37486e706620ccc4f74ab58dd21b9c2da8161156935c617b823505f935be0e785b49adb09bc3384d6b860a0adc0dd8d649ad320346b3ca6d10490c2618481890689359640787931ac7166c6b0c69f0521357e2008380937706d44dd4d5d83ba0aaa6adc30b0c5a1b526acc5831aaf0a043514d5585a20aaa6a5c0330e76352a6a9c2e10e9935462b18d4f8cba1bea6a6c58f0b221fe26a5c4331a9305d44d44d4783d20b6c1074a4f896612d40b08a4e9a8b16b42d784269a87003c00880369a83009c01584b896ab0e4c5aa4d3f8122022c1e488de9a7b11bc2814d3b8152036a69cc23b04f934de423876909fd2e8e0dd8ba29a6b285c24f4d3386de02dc24f4d31976a19a2697c02d006222ec0dd81fc9a5b02440478670948f18f45234d2b99a206ec477432d90fa23a419689749a5300cc01784c29383270457e4d2786fe189465a4cf58b1233d2692c527093534262f086c488ab116c5be84550af214d468446298c521b52691c7eb0fbe32fc07f833a9a432e6436947158a3a1c5268fc5db0b693476161818f0685346e1b08415072d33b62ee8cec9a33)) (q (ReplayFast.packedGroup 6 0x6240dd88690ec20ce4030828701fa07cc178885f10b2002c004801b000e0dfc1be83770fea19d414a8795139200ac43e8af90a3a14c457e8ca90d7622940c788070216038c4df86e70b06183c2cd4ca9818632ac4428ded031206ec19c8061050e03f40f982f106fe0ddc0058007001219d414a8795139232a44468be71b92201a654ccab110a002c00480071b6900ae2f3802b004a0ebc27183e08ceb217c00d86a10cea12742988afc90d332ac442885f00362854538829505321a84181849f010f0dfc04341899bda21a45538837107e299c0c44aa780160024003806105b638343fd4189818632ac442885f003628545388189052a32f40da8aa7142a29b46558885093e32a461f4aa786fe0df439d8735008a2a9a0c4c0c31956221442f801b0d42127c1bf837d06ee19d43998afd008a06240884bfd860206f414c487988ea154c25e40e98056009c074419584d206e40fc4117818611bc28f849c810f0ddc33a8afc80c703e41594061822e002c004800700c20ab41558c19032a1fec7068835151e2ff403186f50dee06046ca40638e0e360c015802500c607c404386fb0b9a197423383de810f03840058009000e06042658879010d2ff608b800b0012001c0308c19032a1fec7068835151e0ab407082ab03e2171437d8181010e354443cc55f10fa1f4c238c6a91c05118615585c50de906562f38705055a001c6d08bfd0d8d018608b8ded19562214013802500160024003887500c21fec35a8837106a2854547819510f20df4230887d0d522d9427884710a5e21944038df70249118643a819510f237b40058009000e01843fd86b5106e045c2308ce3198d11c6655888506fa37b435a8837142a29b408b885f10b2002c004801b000e32d44038da70fe6030c6e984a1093e103c298869d08e227b2663c00b000e00243f782ad01f232d440387011bf132d651d8a1519562214013800b0012001c014852f1a22331c15080c30fe511860ca8061055a03cc27c419588c206546d582ad09960d4c15548c18c321fe20cacaa3022e23040ca800b0012001c03087fb10fa1aa46f684610d6a20d454782ab1c061f4c1a9855f03e2021a460c00708c20aac15688bd06a7171437d406188c221d408b8ded0016002400388c1106636e46f98dfd0d6e351c1568061000e03ec040817906a6178413e48c1995622140048007001623043f9837d1a8e1f546c68cb510261f8c24d851d0a5e201c3858aa8996b32ac442837d0016002400385e11b0e32d400c80c5017a189c6934d87837634d434f89ec88c311846c388909b1b32ac4428009000e002c46087f30d4211b42b788431bf621926c3c117199f1c143604461804a00a46c88117004e00a46f484611bda32ac44286b5107a292441b8a6d022e06ec6c38ccf0b35361e65588850376002c00480070c1e222430c88070e1a0ab415581dd03e207e4130844106a605e40434ccf9956366c44249c1995622140dd800b0012001c6cc859c8ceb216400d8283050226fa230c00b0012001c6558885003237b435a883714da23046da87f2822f009c014811710ea27046f5411790e2002c00480071b261fec66781171b1a1f546f686b5107a2ed441a8a8f0cea21e46e1887d0d5211b4230800b0012001c00c826f1956221401580251b0d370e0058009000e00641378cab110a00ac01283af1b0f0f7c2278df50ce5045e013800b0012001c0148d8705421fcc08b8843001600240038d930ff619d443c88711bda3834156883f14ce37ba4e0cccf001600240038d930ff619d443c88711bda009401486b5106e29b450a8a711381045e6c38009000e002c014802705421fcc6678d930ff619d443c88711bda0094529883714da2854538811710ea27064e08d9190d207a410741178cea21e40058009000e364c3fd8ded14a620d4547846d0d52333c08b8461873e2a8c26141178016002400387fb0d5212ec43c802b004e00941ef83e108c213d408b812101de364404385510cb61bea6c3cdc30dfe0ab437a86f70302361a6f7c00b0012001c07080f31bc21fba6e7c6191111370e00380090016201c6c987fb1956221470688371476373a667c027005237ac6f6800b0012001c6c987fb0d6a20dc5388a1514da19d443c88711b86223466785e510d132a65388a1510be216400d849f09421a84654840f197a2bf2667c00b0012001c4e085e30fe9270665588850376217c42c801b06fa27b46678cb50d3a1a7c2c18581081e127c65e8dc11381370e6f6800b0012001c6c987fb0d6a20dc5368cab110a30643ea8db597461fe26c9c009000e002c46087f31956221433a887910e2009c0128d9310ca37ec6f784ef022e21f443a812106fa03bc6da8807060a14bc5b287df109a36dc44687031b0e1bd26dac6fd1b85364e0048007001623043f9867510f221c46f680fd0186063c15680e102161d8450a8be7100e1bf46c986c30dee132c2794be78a5e2f9a6c9c6c317fb138c45e86f697cf364c3508af68ceb002c003800917ce37cc3f78db910fa23043f988711bda063c5fe88070dfa36c436186c10fa613a42a988751b6a20042ba85790a3a116c3738675111936d665588850016002400387811a8e17843ea8b7100312ff665588850016002400386cf060a22946da84e910ea37340c788510fce15d42bd845b158a) (ReplayFast.packedGroup 6 0xa8c0ae8822980f0a8c5fec31d063e01125b8c58d054e0a8c2da85b702ba108c411c24300891c96392882295bb18445794ab588fe137c2584aa7884a05840224a6b86461ba2527c6eb0dce0c9431d41938e1e293c1a781930089293e3878a4784f20d3251fc7011447197c37a4a1d8e0a29124f7c0d7054927a61d5803a938b1abc4e989aa9383034406c8138937b12046bc8ade937703144528a8b0675230605888bc914b063429885749143057406d489184da1d1a071c1bd01c50ef625b83bd096111de1ac8476911b01dc03a807908d6120425e855311d9001e00389ee9113001c6b94885800e350a43ec007148d21d60038ab490e3001c527486d800e334a434c007197521960038c6480fb001c03e485f800e316a03dc00700f500de003803680ff001c03f4039800e00e242cc00718b100ee003803a8fa7001c4504795800e303a321c0070c851b460038c068ceb001c56e463b800e29aa315c007147d160e0038a228b03001c31d4541800e1502035c00713d10116003806a804f030c0c7802717fa04446578735008910ce3d980228623108c1cb430b9a6220f20d9c4eb01b5062611d827e82ef10b46a44101854a0aa417381d481d30c1436e40e586fe0ddc4dd4087898610cc2604061837206cc4de405f88da127c0dd802706ee0a5414c869f050636742cd871b045e1cf2015c007007200dc1594027836a0a0414a401b8e32380a005cab7093d00260618674800f001c005800919562214030801b10ca0b3c3f982d90faa06ec16a887105ba1fec6f686b5106e28ec5368027111a290c37f8807060a373c00f4027800e002c0048cab110a018400d8865059e1fcc16c87d505ba1fec6f686b5106e29b46da401b803621b46e8802680531bfc37a4027803621b401380291aea001c004800b100e37b4030801b10da0b443fd8cab110a382435a401f8daa1a5c2cd401b9bda32ac442800b0012001c0158833003606f400f87a9109a017c4388301111215fc30e808716a61fea043c00b0012001c6a3808680bf32ac44281bd00c237b40058009000e0b5c16987fb0faa1ad441e8a4900be201c071cd5b0616274202fc05f000e36c418d8a5d027205f40bb82b303ba07e4130826b19e60d4200fc0611bda002c004800714c6007c41082d70b01007e53187eb0f261e046558885003606f4003800b001200ac4198ded03120c045fe8807052236c434a87d30d6222446a38db90faa21f41348e030202080200dc007001600240158ded01c60624403801f101e1d8c3c087c914c61604003800b001220cc65588851a8e1f5400d801916e21fd427485e71b05006e0c78cab110a002c00480071a8e1f540dd8db910fa217c42c801b1b9213a46f1887501ca00fc4e289c108a207f410080bf06f609243a3401f800e002c004802b1066038c0c488071b621f4c65588851002222400f86110c1e22340748db90e1221f40c785530aea147437340e986220bfc074424b82fa03ea00fc801000e002c004802b1066038c0c488071b621f4c030801f05fe03a46dc887d0aa6063c2ba851d1a821aec37540e9800e002400580fd005620cc0c488071b620ce4143806100be0bc40f482f7056600960be8138803f32ac44288890afe1ea4003800b001203f40718339050e01846f6801f0032092c3fd82f10d6a20dc41f8a6d14ce26ac0f488010f52001c0058009005620cc19c82871bda0094014818f068a0984159820d01c238142f5810f108621d41e0847f01d215ea125c00b0012001c6a38c930fa9007e40087a9000e002c004802b1066038c0c488071b621f4c65588851bda217c42c801b0622351c6dc8dc90faa21f427481bb031e313c42d855310ea092c64d8575007e007c2cd852510262bf45338ceb0e890c463d480fd06720a1c0308ded004a00a417881e90bca0834130818f068906266558885001600240038305031221346e64189862237b40058009000e298c0c485818d6a1fea0c4ccab110a002c00480071a8e35ac3ea40e3800e002c0048cab110a01846f6882105ae0b4c3fd87d503761ad441b8a6d147629c40c482910d3e166c3078dcd0012002c0038821100e0c6c07141899bda002c004800700c2208416b87fb1956221416987d50d6a20dc53881bb03120a5405f80b905fe37b40058009000e018441082d70ff60b4c3ea86b5106e29b42c088070b06183c6cb4583800e002c0048cab110a06ec6cc859a8b0337b40058009000e018416b87fb1956221416987d50d6a20dc51d8a6d0376217c42c801b0622166c34b85830b0218ac4de4311800e002c0048cab118222120c4c2ff1bda002c004800700c2208416b87fb1956221416987d50d6a20dc53681bb0d3e166c30788c101c7002400580071042365c403402b995622140308ded0016002400380c30056208416b82d30ff61f540dd86b5106e29b450a8a7115c60a5414c869f0d42166c24e822f0da20c42015c0c3195622146f6800b0012001c015830117fa29c43d38837154e021e3ea826910b500ae0618cab110a37b442f801b031206ec01587e10fca27243cc829505321a7c181808719561674442402b9bda030c0c4833900c20a1c07e81f305e200ac071849e8ceb0df450e8d86805732ac44281bb0016002400386a108da0a5442187950056272469a887481c737b40618cab110a)))) (q (q (q (ReplayFast.packedGroup 6 0x41e1de88e50b1223c45ae88e106fa089c47e8107120214342be833d11f213e435a883714da351a27cc4f913b6089c47e8a1111ba29d416380eb11a128460838b7912010cf611388fd077a23942c488f116ba238450888f5020e24042be861115e6116c40989c914da1f9c41e88250af21ad419e8b5f856a2e5a19ec33d0f352d7627c805d0b120ef46a14a1189f2017403c858f07f2276c28686a500ee01d42a8851311da154c47480f709a913e6083890109f22844468855116be2f8a550c37d17c928462c48c33077a2394478822711fa1a942be8095012601dc03a807909f223445508b8d02422d7434a86a911d20b641678cd711aa33c44708cbb14212d7627c88d10b1230cc5508b8d11e202ec1de88e5044e23f4352857d0d6220dc5368b5d19aa27b44704b5d844e23f42c48c3309f223445af88f915421ac441a8a8f00ba0ef46a088e50132024c47484f108da178c5ae84bc95432a844ed4b5f8b1223c405d8c3311ea089c47e857d012a024c142861113922d5c41e86a90d6a23a415a8b1d81e6048227cc05d0b120ef46a088f1044e23f404c809301fa13d427c83af163a0f7c46a85e3059223e45af86b499570a9c05486d08ccb183c33286ef05fe0cfa1deccab0d4a16242868d35096601741de8d11044e23f435488e913b602a45014d478b32183c3904cab91ea32ac2c488f1044e23f402e83bd1a220dbc35685e3106e23e453689aa9957089c47e8d350b120ef41b2836f11e2041c48089f51956271447c4d3580ba16241de8d1106de089c47e88f10afa137447486a901762f9635689d30b390ef62c4850d11e21a941de4bd78132024c1c883de820f14340834649826e0bea083c05d0d4a19245eb88e50962089c47e81070b1234445f289c9107a1ab435487af11d12f96352864917ae2394258858911e20dbc2be8d3497af16242978bd7016e089c47e88f11a8e21346b9849d142a20dc356868f17c935ce11388fd17ae02dc29788f11a8e213434c8be49a8f1f7c53187398e7212725ebc22711fa2f5c4688d47056a0b0416388d911ba0c541524d5b8c32166a6a3c6490d4a12cc472852f044e23f46a388e908da294c41b8a151476126c5e388f90b121924472836f0132024c478837d11c2178c1f24d47820e192435284d501ee276a5ebc0950c92024c0918b8d81d6276a324c5890c912a8604a8093056a03ac090478d8c4623e2324c8f10afa23d405d86190b3627244278cbb167d041e367810700b601742c486488b47033427b4107844e23f42d1810711f22a843c68b8d0e0e23742c485e511ea23c446a86c90c320b145a1cbbb0da51e363c685a30d4a2d0c29788e5096212dc11383b917ae13da3c6c5a3020e23e455085e311c10a5e14b84b08b7f1f6422e41078d4a02640498107096223943c685bf11c11e36297878c820f041c470878d1686089c35284f109ee12dc5ebc0cd13b52d0e03b807500f2157429188ec8f1b15445e38b4310a1041e03c805d020e2f5c478858b0b1a0fe43c64bd7844e23f408388e90d521ab45afc83714da0a12083c551044e23f403b807500f234542ae84e511ca23b4468852f0d96162447886230da6213442887df14c61f9c6e386b5020e15d22d1c07700ea01e45af855d11da2f5c47c85230d960dbc2be85a3168f188c5a3859897af0d9402e8aa10b4a178c1cb4b5f86ca01745af88f1072e2f5c47c85e3154134d65df859897af089c47e88e90d520dbc2be8623158e16625afc36500f216345f6878d8f4a1a9403a80790f192a8604c80970d0e1bc4346478d9a62159a393c61317ad089e11385a38b1223c2113c2270f1a23e214bcc33096d089e14b88d90cc2164c113850d0afa016c02e859111ea191461985a30202272417f884f167e2d7a14bc2270afa0a5c2d1c8f501761c9a14bc593044e143402e85a31542239414b88e109c613bc47488d1018605ca14bc05d0a1a089c2c985a31542239440987e30cc2016c1be829711a2139c4748b650a5e24043228b20852f017428682270b26168c55088e506fa20543cc88130fc6030c24f86a1197602ec14b4aa18d4a13a468884b68b47164c61982278a1a1a9404c8097012601dc03a805b00f2017411388e5096212cc1b280b70b4623e42c488f1072e16444ed85e7112a23d406883e3056a33c40ec85cb1976083446a8ba303762a822d1c7030b45089e2d182270b1223c42d1857d1a6a351c470837d0b32272442788f50dfa24046a4c52f0e61351e02e84930b12350e6a08099012616fe1f285bf07b935061b2839a9a6b16245ca88f09a6304dc28c4d278dfa2402679ca3b0e61338e22d837d0cd2359c2cc45a38b4629dc47c4b479392213c36945a38b12168a5a1c7e716f9168e3618b4711e2338c2d189010d860ad46798b429a230d941cb4cf38c4615f40dd859b102a27243cc884f19d6237418289af0d360a42675c097012a0d42671c5a30d86016c02c82d116b20cd22d1c6610d7e143402d805d0dce168c3224cd386ca0c42663c79111b932ee02d859100ee087c61c4cb5812e024c0f482d9042132be35384850f4932ae04b8095012601dc03a8079056a20e44688127025202a406b87a503de33c410882bf11a932a606b84b298cb078c1064c1d812e025460e4c5b85960a9262cc6110c05313e34c8712981f005406e4823854e) (ReplayFast.packedGroup 6 0x82446a82c5166e1ad25a8ca3b059e2c5a59bc0bb11a20b3c5df883714762e8458b4209977e02ec46882e5166e20dc51d8b170d1e1a5c6ce8208966f02ec46886ad0d5223a40f480f3055d2c5e05d88d10daa1b4c17f852f13de23924f2c901177e02ec468807700ea01e467889e5162e23741828b3511aa1ad441b8a6d1476007c0d782d904112cd618281bb1ad6213400f89af13921a3c41e86ae962f02ec46882d516ed2bd65d188f4852f2854536829695e707841554ae396d2380a54cc5930a1a016c521805d16a1223616286b490bf11fc53a47258e4a1b4a41cc07700ea01e429785231b1a23923d0c31519d50a4e08282928e4b01dc03a80790a5e148c47288ed090229d2359c7011531131628682278e022aa20bac719021505ce19086ee817702ec470817311fa05d42f585e311aa0b2435a883714da131447c82270d65131605d88e102ea171c26246b391fa0264049828507b90dee24584890f490a5e61f849a844f23e41b789ab11e905d60b988fd02ea02ec47080fd0b2602640498839052e194c47c88f50d6a20dc53682851b5626aa0b9cad9017623840ba8173016e089c46c8593098a07bc1688898852f041c04c809300ba173c53e83ab09ea0e6c1f2422782ea239406180bb11c2164c04c809311ea15fc0b988fd0582089c46a85eb162e23e435a8611106e29b42cc82851b5505ce2c98099012601745c185e711d205cc6cc83e4844f0af40ba88e501762384113881513921e6441e8ae30d6505d605d88e10a1a13140f78174844f06ec2bf8099012e2e8c2cd88f90c1e194c2f1868682eb164c0838caf09060e1c14b40bb82ea02ec47c822711fa1c9446e837b0f232b6446a477b86fa14bc5a3437b831e116c044885d058600fc137859703fe1e14524878114ce1f343d58827022232e41e3885b1a3a19cc338814706f608bc1288d4a8e4b1e44113c0bb11f2116c113872511ba2de438086b5107a2ed45ca8b070cd11c9605d88f9172a02ec47c845b031e0b1c35a883f0fce15e42a8883d176a2f043344227817623e4355845b1202188c11388dd0e22063c16386b5107a20fc5da87e70cd22cdc2bc42278b261aac1dc80bb044e2bec2fe4227817623e4480862308b6041c41c86b5107a2ed43e586690c96173c1cf83c7007e2a1c46a40bb8b2602ec46a85e5162d06561838b15003d02ee05d865111fa1c1c46e82c70d6a20fc533883d149220dc51d8a1514da063c37f890102ea00fc0ca810f022207f404e81bb044e2f7c044885d0a6614d439187530191089e44b808910ba03042978c4f166a1b4a05dc65111fa194c0838099012e1a2c34485e511aa0b2439285d70ef6025c04c86530d12183c0f782270b361664579836f11ca02ec23f8481090a120c42f86f28ef727243bcc83d0d691c9601f82c90c1e05d41cf8725078a1f1c3e58a6d107a166434886b28e4b0e7c307836f06fa239439286910d5223a423f8bef0177143405d84b08e4b041c35983c1906a2a3c1e086a68ca31c0c5c243c188fe223447441df8e4a19420bacaf511c2164c286805d02ea23f45ac8ad911ba23540c782c3007e077c325865311f223d422d826f0afe19c4413880f0ec61e0456e81110402239405b80bb1b35077e57a88e102ea23f456c88d5007e2d6446e81dd020e175c2e8839f0bc223e422d8597078e15443e48bb7104e24043118bda82eb276c528817500f201dc03a81df11ba077415582cb19e206ec4ed80fd14da29c41e082ff06920c6c6b08a4312021e342cd43c18566041c03a805905ee2f0c09c8bcb01f5077e57a88e102ea00fc4ed81dd031e1ad441f8a670e32043a0bac8d503ba05d456988dc82eb01e403b807511aa2e1c67889db15ea23840ee889710ba063c35a8837107e21045368a670fce1cbc15980e10216043c58f80b91b62093c0ef87790ef6336c3d083c102ea0cda1e0c08910ba15e467d83c10e7a06f42ce4db1831e03f403a805906820bfc17b8bc3027203ec2438a74970f07746ea49db856a0b244ed4af583ba13166da88fd15ea36d447e86b5106e20d45368a8f170e1c642624b87820e2b2c47c8099012623d41428b8713551316286807700ea01e402e839f075e0eac47486a9098a380c6d8855111da11ac1fc85129b6b041c56588f900ee01d403c8b5915b2179c46e88d50ba209bc32588f50c2219ac413880f05560b445d18cf09b630e7c1d784c311d136ae1b783e49b4f15fc3088b569597194c5654da1859630726cec1af16ad366e25c84b309060e5a6ccc3e306be0e6a2cbc03f0586063c137845b0af2200440187810f922ed41008cb90b2e1e6a6cbc229045e0d12204c40f081215ea6cac73b0e6a010a6c9c0e101e637844684d9185722f9a6c6c48111d9360e30c857f167e35e62cd82ff035e0a8a6bac1a103a935ce3138afc9a8f1a9c6a1c48f091a1e9257acaf51071350605b829301ae236269ac46d176132ee04a809300b204a409380a901bd30ce44b808910ba22461338890970b026404b865317092f8e2ed86c0886f069c17e4435886e10d24e5c48f13952e5e247848d01ba1e945c6c1cb055128ce01f82c314652d761b785b295831b4c1b78ac094eb041c3534a1181ba0aa2216c42d086e19a24edcc1911a926862ef89a089f309bc1a243bd853616dc4f3833d86c61a9a113c57f11e9)) (q (ReplayFast.packedGroup 6 0x1d403c8177039609a4474846d093a1a9c6a188ed0d96154c45285751a7a063c0c3809f0dbb031c3a8812c84d3041c131c37b0d4d05de25588d511ba239408388970112217459982ff0d4e11ac36e82a705d223440c7885b093a126c2bd85750682098c13480c1080a1cec0bb46dd88d6273c47240598ca21c9405d88e50a5e016400f88f1020e01dc03a80790da630b436e868f0d3223b417f87910f1e23f41748b970d4d1e3e17f852f003e23c40838abf016e1e3c1544791803e23c408387908ca31c9405d88e50a5e007c478810700ee01d403c82b50ca230b436e88ed05fe1e46151878f8396351a328c8dd003e23c432888fd058a1c7e46a81cf0e3d194642887e7109a1f7c15a88dd003e23c4083807700ea01e425588d5058623445c5833b016e218415388e103961a9c6a188ed0ca2154c5be88f88e4b1c9403c807700ea33c400f88f1012e024c3c788fd057e0aec46a88dd0bbe2b6a3c7c07900ee01d4678878f11a20ae45ad478f80f201dc03a8cf10f1e237415b87908e4b01e403b807519e202ec472852f134a23f453089e50d1e1a4c34a8af711a21c9442687930f1e23741828291035e1a4c00f88f1020e126c1b785db0b6d1e3e176878e93cb269447e89e514c301e403b807519e202ec472852f0fbe21340748b5a93cb269447e807900ee01d467880bb11ca14bc08389e5109a03a446e87050d4e2ddc23582ed15ee23424f2c9a511fa01e403b807519e202ec472852f020e1fac4f288e915f20cec5b288d1016e0dbc53086a70d9e016c02c8d4305ba2d6419a8c3105552986474801f11e2041c04a809300ee01d403c88ed1c060384090812305de1af464b84910d4d279603c807700ea33c405d88e50a5e041c4f28af7143711ac35349e5897626945c588fc934b02ec472852f17422d0a255c01f11e217cc04b8093095520e606b881185ca0a9a252c2cd0545128e25186a68177041c05d829789061a9a05dc297017607a43c687a511c2007c47885df0d9e041c04b809300b601e402e82110ba2174c15a8653073e0edc47c864708b616cc286836f094a23f45e486b4894b12943788ca48f1b007c47885df012e024c0e28c648bdb007c47885df020e01e4242847f0f4a0edc4d244ab839e2c2a252cbf9015227aa1bac4ed05de1b1214bc0bb003e23c42ef810707222f5c2db83ab038a32ba05dc0bb11fa2e8453a883908fe1b4c474884d03eb1aa456140bb91aa007c4788a0111c202ec468865116b223e446e82c303e9093e2ed86c483eb116c01f808910ba063c1378bdb104e20b441787810f921f9c39781ff040232e41e3857b0af20d141a18309049e08ac2058d4a8177007c47884ed017623e42f68c08817701e403b807514c233c4276801f11e22804470850d08b602ec46e816d8e0a31f205dc305056e2f6c41388250f2628ec4d780e90d3620e46a084b2803f01dc03a80790176234400f816d03ea1bf4382890111ba12945308cf1095621341ba801f03ea1bf4480870311f20a5c05d88d10b430bbc6dd44ab80f201dc03a80bb11a2007c2528a6119e207d438288dd0dfa204448044a5803e07d437e89010e0623e414b80bb11a2129417486c51646007c0fa86fd1202239429784ab1392213c5ef44ab803e12940fa86fd12021c0c47c80bb11a20ba4472852f02da12ac4128a3b0da636dc34b8d788957007c0fa870511ba1c0c47c826f0dfa240414b80bb11a20ba4362816d0f3612aa252c01f03ea1bf448088e50a5e1c0c47c82970e0a23740b680bb11a201dc03a807919e232ec07482ef109a0dd66b588d483eb007c328801f017623446428a99120223e400f829700f201dc03a81f519e205b405d88d111ca32ec29782b505da0bbc46e88d5060a03a40dd8d6510990a5e0b6801f0176234427684e709de239447488e10a5e11b41be8bd909361a5c50d41f5953224040b6801f017623445308aaf14f6239427384ef0a5e23a4470846d06fa0a5c24d86510bd21f1c41287e111f223544e4879b08b616840fa83c8850b2354104cbb517b505b6286860f02da2efc58c416d803e1bf4381878d1201007e05d88d111fa0a1435488e901e6082400f870111ba1bfc47c807700ea01e41ba82b5059e0b6435a8cf111aa20f40dd826f149205b40fc43758176234447e8b17050b0dd447e8209003e1ab441b8a6d0dfe23e405d88d1012a024c25282850251129647e807900ee01d44f283750d5a20d454780bb11a2041c04a80930d4e2bc4252848108fe049c47688e901c2380a252c4a515e1279600f8321003e082437f85930a1a016c02e86450ddd19e60d181d486eb23f4104801f0d5a20dc53686ff11f202ec468807700ea01e416782d919e22bd446a401f841202ec46886790cc21c4416a807900ee01d44f28cf1041219e433087111202188c47e80bb11a2025c04a834b05fe2c5c581883714da28ec00f81af03760dd258bc6a9192a23a2581c6ad11f9279610486790cc21c4405d88d105c2307233cc8f912022efc104870711ba23f44f286ad106e28ec03b807500f219e46788811860a2cfc47a4679841223f44f286ad106e28ec41a8a8f102219e405d88d1059e1bec58b82ad0aa21a6407080f31605279640882090e0e237447e80bb11a21a3c2f288d5058a2cd435a88d916a220da104c8fd153224044f287a111ba) (ReplayFast.packedGroup 6 0x23840bb82b5095623542f888810d822344161870511b905de0bb872487870b2c155428580ba238408389fc84d302dc152417782ee007c478805d11c20e4408386a7115a120c3d281cb0bba16da0bbc17712020164307801f11e2041c13482850ca216d2142c05d11c2007c47885ef0ea223e2134c8e5050a23f44748a53106e28541bd826882ef007c478805d11c217740bb437b803e23c402e85dd11c105de0bb826391d201744708107075e1a9c59e837a82ef0a1447e88e514a620fc3f38835151e20f45da8837142a11b435484bb003e23c402e88e1020e02640498263059e0b3446884f511aa063c1f283e302ee0dbc1cf81cb13ea126c25e85b511f215a43078bda84c7239447e8a53106e285441a8a8f08da1aa402e88e1003e23c404c80950126098c1e181cb098a12f465f839f01c20f7c69981208787007c47881070b6e34cc153426391fa2394529883f0fce007c47888d104c6063c0bb4285803e23c402e88e1140217c416888e50d82315443088e911a2063c131817710021f7c6938269803e23c408380590a5e183c5ae8b6484c7004c0e586d082ef041c03b807500f213142ba851f1a8e23b202ec05d0c66007c4788099012e05dc2ec868682ef194c02e410386c611fc1ca405d91ea017447c89db1202040c28686ee820723e402e89db12020a1447e81030c2a185c00f88f104c6237422d817706de041c03b807500f20bfc13488e9080e23542ef8d6f19e22b2441e87cb03d220ec1e14407912e022442e826f058a1ad441e8841176a1cbc2518d6c84d30bfc46e889701122174203883d10822ed4397826911aa09bc6b682c509470d14327864d030e2c6a134c78d04d10a162868b20820723e44ed890104c6237422d801f11e2040c20389a50bbe0a1441e410391f2276c480801f11e201dc03a807910be23a42f686a90bbe040c46a879119e1017613188dd11f2116c0bb836f003e23c4083805b00ba183c2d58647094623f44f285ed080e2e3c41e89cf0f96192c4e845ed803e23c40bb838b077201e447483b713e5040e00f88f102ee0e2c1dc810702061a9c2f688d493e71aa422d81070d5a20f42e78bb51789279647e801f11e205dc2d5860f134b05dc02e83b9072a0d7c22d89a5107a2ed4334864b1171128e02d805d0c8e1bf400f88f102ee16ac08386bf094605dc1dc810700ba0cf41ca49db8c260162131cb5911fa098c480801f11e205dc1b7810716f2143402a86330b56273c47c864b08b61ad441e87cb13a330bc1e149cf8c1e18cc6ef88f8938f19a446cca0d0d69098e02c875111f21c1c5e841f585760c144e88aea82ef07d44748107003e23c40bb85b30c6623e446c88fd08b6016c02e86470c1e16dc4d2883d176a19a432585d10342098a4d2c40716be1ad246cc1f511d205dc46c8ad900b60174083801f11e216cc31986470b6e325c0d085d30dfa1a9c26386be91b3016c02e8107003e23c40bb85b30c66191c47c860f0b6e06bc0fa88e9174a27cc46a88dd04de1e6c41387810e7223443d0c4e705d21b1239cc03f058608020fac1770772007c478810700b6017425d85b30c66191c0fa87a10dfa1ce435f8aaf09e51e861dc81770976041c00f88f10b6e07d43d08ad9192d1e860838079002e06841db85d283eb041c00f88f102ee16cc31988f908b612ec1dc81f50e73041c00f88f10b6e1a9c0838079090a120c1db87a50d6706842e941f58c6623e447e86a900b60174323860f0976041c03b807500f2239423686ad107a20d45da8a8f0cd2192c2e7839f076e12f41b483670aa2154c3798d0b11d905de00f88f102ee07d2262c07700ea01e439c417782ee007c47885df0bb223e43d088f511aa116c47486a90772041c03b807500b601e43598cf103a6326400b81a1107a0edc5da85d70c9635b433488dd0c26131448046b391d21aa400f88f100ee01d403c81cb0206185c30a861312021ab441e883f176a1f9c35987398aa61ce447646b388b6225c044885d16fa34042bc851d15fa1acc46e81871ada193c32687448207016408189008f4305dc00f88f10bbe23542ec88f911d21aa4083805b00ba16e430786470f222364081c1031586209a081c45b0cd22f6c32588dd0d661c04081479188b61aa464c883d176a2f6c3c7c4c511b91d465d580588e73041c6a347259b4223720bbc17711f2007c2ec88f08e3f004c06d4633803e23c430786330e4905de00f88f102ee07d62ed88fc82ef007c478807700ea01e40fa8a630d6a1c7c67882bf02ed1c9602c89008e3f101c46e86b513b6271c51544078d6a007c47882bb058a1c7c46c41f583ea183c00f88f1020e16e453a848706f62d9c0d182fc83eb209c22d80590ce62404262801f11e2237413781778bbe235205dc83d149220dc50a808910ba09bc5ed879b0402101c6ca405981762394297817711d21ce447e805911f207d44268bc680b3016439287070f411ce63928b2500b105de0bb88fd0e4a0164171874d003e23c439281070ca3072c13141778e4a02ec472852f02ee21343ef8a630d6a194405b87388ca30ad400f88f1012a024c15381cf11aa0b2458e88d082ef041c03b807500f230b45e588ec80b3194402c884d14c605dc35a88fc82ef0164429872f10a21f9c4238769109a1f7c32888dd0e4a0a1c05d88e50a5e007c478810700ee))) (q (q (ReplayFast.packedGroup 6 0x1e5600f87948c87007c32149d1803e2fa233ac01f0ce918ee00f863a8c57007c3154583803e160a2c0c01f0b01150600f8540874f007c1d3406b803e01aa024c01f0091012e00f804a808b007c02249cf803e01640068011001e00ec2ea453d803e14f429c8044934b11fc27084b4920305644f748fd8afe356a148c2b7052123e617e8153027123d616c8c9491e316442c787fa91db007c44486e911d3090415448e5803e004467348e1803e157c2b08bf28e2f1c5c39d828102ed237600f87950c8d23563528423084a12da468c01f039e35bc2db8423104522b600f8bfc912f090c12082a090df007c2f383df07b613bc0244869803e0044674485f8e221bd412e82b290bb3084334483b85ea096c37d47e58a7214623eec9770f4b154c125479f803e0e4467085b30b6e22c4212824100891e5e2f589fc8f2303dc159478f838a31823c6c081010a0edc3b3c01501f51d4632f86fa8e4f17642e847258bba1742379c04709e91ac632c86f28ca3061c6894633842a18122f6c1f10ba116ae04d89be84e7068413981da8b4f08fc17a456f80ca153a2b5c37d17650f5600f800d11090f461e883d5084d15a620b83f88877087417a44138876104c233454b95c2146c28981550842153a2a3c18f0fba2bda0f2c1e50555143606182b9168913960ae83348957060412e44a3803e003c008800d100d12861f083e308360e6a12ec25d00b3007c02c44978c3225e223dc01f0aca31c4007800d005510be61d86d2880f0af42b743c1858a29e2131c5db04c50dee30e8b9e8533007c0a88044851f151c033854a832331fc0c8428d8d921c9a030c02100c1039601080e485130afc5a7426399ea3362125c2c714f107062bf8c5882ef0adc6e041718c6a2d52091c35d085d0486366847a823b15fc56e41078d5232fa05dc59118bd02661ad8d5e812f169c669409590de01da049c0af0495022617b82b302fa2f0c07d4079842a30e203bc01f001a004400787d280eb07a4496405d85ba0b6449186a9125901660078868803f007c478805d11c2177402c405b83a616e202cc37b00f201dc03a817719e2016415d82b911fa15a4468405980b623f402c89010dfa0dec00f88f100b2240402d88fd175223e403c807700ea05dc678805d11c22804472856911a2030c28680890d821bac16d82ff11aa0a641378a710945016e1bd807900ee01d40bb8cf100ba238400f88f1020e016c4728bd710be0e7c47486a907822b2202dc37b00f201dc03a817719e2022402e80950126016c05d86a10d2a1ac441b883d106a20fc4208a7114922a3c533872f02e223e404b8299016e030c468812311d2026408e812105b22354137820103f20d1419f80431bae061c399879f066d0476083807700ea01e4070811d1c0623b415586a70342350a04cc05d11c2026404a809317c20f8a091c37b00f201dc03a817719e2017447080950126364c272812282e301644fa8900817701e403b807502ee33c40448097150a0a4204bc2ff00b6025c03b82ff16e5025e0d182f480b70dec03c807700ea05dc6788089003e23c408380970126016c2da828f04c6183c319883d11f22ed40b88cbd05222dfc17f830105ea0bdc353821f034e2d9c1068bcb11aa02ec474417180f201dc03a817719e20dec13188410e5e20fc3f38835151e20dc50a801f11e2041c2db85b50c6623e41b786a10d2a127c24d80c50516147c29688ed179623a43538d43092e36f4250855b02e232fa044c07900ee01d40bb8cf100ba238400f88f1020e06bc2da85b70c660dbc1c888f911ca0a3c04486a10d2a0a34144840711fa07042988abe880f0dec2b4876711a22354137840709471e9c42d428f80f201dc03a817719e2007c478805d11c2041c2db839111ca0dbc3cb8a710fc620dc13188fd0ad223440618a1b093d098e03c807700ea05dc678837b1592098a044c01f11e201744708107035e16dc1c888e50b6a23d431988f906de183c1bd807900ee01d40bb8cf1197a022447e81c10d52098a044c07900ee01d40bb8cf106f632f40d78897011221742b4876711a223540c780c31b8209bc20387610f4e20940858d1d02e233045ed864f18d9070600f88f100ba238408381af0b6e0e44472836f0d6220dc50a84a300f201dc03a817719e2007c478805d11c2041c0d785b7072223943588837142a0dbc28f88ed179623a4236849f051e041c00f88f1035e16dc03c807700ea0174470839111ca0dec2da863311f21ac428f88ed0a5a20d4420872f151e022442e86a71a86067424b8b15068a1cf413781c0892f125c2b584bd073e2cf2250c37b181a30cc1a242858e961f9202cc0590c1e12844728107003e23c42da81af095623442b488fd050a32d446a456980ba238400f88f1098b0b7443044ab86f601e403b807502ee33c418282b901860a6450b8be686f7331c46e837b15f623521bdc37b0f1e2404142c0590c1e1284472852f02ee07cc00f88f1020e016c2da85b303a60dbc0d08285106e2854251ca1b09350a1603c807700ea05dc67882bf14a60a1447444a180ba238400f88f1020e2a4a203ca71142a01e403b807502ee33c444b808910ba127c25086a10a5a14c4656829482ef05dc20388fd094623546d082c511b9128e0bb82b500ba238400f88f1012e024c0e785f50425101e00f88f100ba) (ReplayFast.packedGroup 6 0x2d144998691164a24fc58c86b5105620dc32f8a6d150e177c49d8add12790a4e6ff8292969f03d41594b458bd607a41d78b3d16150a4e0f486a90d2a2c8c5a282b302fa03bc48680c305252d1659186a903d207cc34a82b30556017448680fb018602bc149c6b5106e29c41494b37888e1bea594c0ef05612c963298dbe96472c640f480631056197c2c885d7056613443a84b1d876600ea58dc0f913b52c660f48b0b80c60acc3c889db113a2c2c01b49a18b12268258bc3a5078d2c2e1d985d696070dbc4d54af981ee122c26d431d8d161a0c11e827a8217042c57c831c8eef1ddc39e4af981f20acc2b286fb0c67159407c8081182e17344da84db091601ea18ec10b063a1aa457a8049124618cc4bf8af912922c0c1598b0b02fe2952585c90d05921aac51286fb12f6192c2e485cd0b8a1a9c35a8025107a13d45da8d6d089e116c1f18958960705f452a4af994560604402463382161aa457a8633129228ac165817905560c5457c4aff8ca61c1c37c4af9869e0d2c383870b04720a8a319c6a902162bd4491831d121a1a3c31986fb0aa205fc2b08975031e148c2ba87ff1476041436b46338d521a44347864b0ca625e44bd861304de308c33582ff104a206431982f495eb0b3460c482b83de1644007865d10551b46008800d001e210a085c10b055a0b3415a82b314560c7414386a90da215440ee81f100b219742b1855f121a21ec4738949124625d40c786f515ea1b3c37f897b04de1ad4125883d108214942908a490e5e07e41a28b1506252bd64a4897f0a46092a368c10b056607c46a7805884ff0844107823904fd042e08580f713b61b4444e8de495e325744b28b3f12bd22762c8858f006d1b4608580f703e2354444243c18da2037403281d482170c74354890d15ea2524578855101f602c405780a913b6038444e82cd1246042c4bf855104961474291852f12ea259c2af851917da12da085c90d058e1bd45ba89790dfe25dc4bd83c10d6a063c28e8837107e29b453389ab02160dbc24c84b712cd22762a880b1157230641ea855f12ea092c28f896716ea227257acaf10aa20c7407d80a90d5224343478afb05962acc4918ab912fe0b241ea855f12ea148c35a8837107e28ec3f386d70aea0bfc0c182a10696368c13ec23904f92bc64ed86fa95b7072c1534ab983e20aaa4edc65d0cbe0f524dac9db0912136a18fc51f1572126a18ec2cf05560ab407780eb03e207bc02c865d0df6157c4da831d063e04e459449b585ea0bdc09c8065043d1c2e12a827c86a310943858adb06a2056c4da804495b7109411e804515b3055417b4ac38a521412557c329064e0112553c4df174d29962fd84e905b61b12527c913058e253a31cc6750c72293a2fbc4e90bee3022527c6e90dce150c4444a0b838a16da432c26f1a3918e631c88888b5b174464685d283c317ac1db41c7838e0cc415440bf817e0cc41998a4e817f282c43e84a6804b16b423f80bf12ee078441b8771090a120c421848112ea11ac01288651372011417a82f7043a04ac0aa812f12f2286c00786cd12fe196437d85510a46140a505c0d90551219617f847f017e25dc2d6802503c220dc51d8485090612044ba8865064a25fc3658a0a90cb210c3218045039232da012c47f090a120c42184810d4a019c03488650342068c159802505f916b6240847f03c220dc2d6897f12ea25ec51d8a64862f0c6418b804494cb25e429187308b5b11fc4bd80bf12ee0784420872f107a2ed42428483108612043528a651b52252455381a1038a0724491879504de16b437782ff064a216c48682fd056603bc09c45ad8c1e16b4335864b0ba12a9e53284a710fa0c9417a4a998bba0252253c6a50b720e4c25386ef150b0c94191804494f31bac373832510f9299623f84850906210c35281a30436069c3ca8a4f064a1bbc375860f0e022524532864b0ba2177c2ee892314eb2bfc4ac4a6588fe1a94334866b08b609bc4ac89230bea2992530c3e90e8d293e352804510fa318a05fc47f149e25fc05f8a178dfe286c33a83230f2902fe23f897b017e05363088978817f11fc4bd8a17149e25fc6d4894903c220f45da8a63090225d4459887b090a0bd417e8b9105fe0c94191812b126e011463481390f2a1bec0b2864b0cd219ac22d826d04ce2564689838d031a14940a680b7017e12e4275890c949f285c0f08837147611fc4bc8c39167d285e0f08837147611fc240897512f2285c4bf86191859285e23f848112ea1214241884312f21b3410d821503c220dc40c8795143625ec50b89e294371bfc4f94a1788fe1214241884303c2069c41b8a6d0c96285c49182ab0df60acc16c88bc942f11fc2428483108625e40d3821d0c961a9437d86f50dfe25ec5d18937140229540bf80769383270415446e38afe2cfc30c86e283c3078435a4a018d4a197437d84470bad078615a847f090a120c42181e1126e0afc579892283c30ad423f84850906210c15582b5034207843a68923058a25224d9c9b30089064e37a86f704b6112c006401f803e064a4fec01f154d208e00f882293eb007c60349f3803e293a4f2c01f16e1001e00f80069113007c4444885803e221243ec01f10f921d600f887490e3007c438486d803e21b2432c01f10c9003e00f800e801b007c0064011803e00424edc01f18e1)) (q (ReplayFast.packedGroup 6 0x2e142e18b0c989f03bc1ea4c3f92e634d44bf41138556044c1594c39932e25e4700896c9867184c33540af815e00da617c7cd1059308e37d84450a2d3076647886a981314bc4b347778eee06fa5c7cb8f124d301e03b80bb0fa52ff6054803697db197c0f385d697071bec2228512824b049c1b78ba70d2626ac356883714da04945c1859911921a744c98b6712d911162228bec97e7135c0548858828b0acc1558145006d2fbe15982ab059e23025f4c6a70b820aca5f3c1f105652216006888500b20aca5f0cd1b072e10842894bdf8376250a5e1c53b159d1a2613a86889783157c2b08bc693572f045e1896b12de26ac4b64bc397822d7c5e18d35132a26ac4cc4bd7999225da5c2c55d17092f4649f873112792f3616780dc9793057c0b082a896b724b44cc894116b6254a5e3c4a311c22b1e008807b001e00343fc87d70c322b1c4644bc58afa175a5e1c96b1a6a263a5e0c81313921f8c41e86ad12e22d944be4bbf915a0aa25b9c9cb1776144a431c48f1a610d8620a8361072900060008862918b23144b24b5988d6123424788070ff220cc5ac80188d271a4c03d8b7313392eee5f6836100fd29be5378cb897670b2c44c4a058e1e28121e7c3cf17570d7c1db4ba9891a123c03f4ba792e226744be846d16e52e86246848f00f92e7e45a86d4972f0f3c1af8398972b2534182893a899313241db4b8f84de2532093c8b5024e26425c5c21d0359049e4cb8611133504964c8899b1356265a005c00b0d59037e092812702ae037a5c3c96f08da25ea5b3c52f16cd2e1624384d2955f2abc16582a2970714bc4b54b798abe145a5bbc2e113dd11362af865908992dce4cc899516b225c25b8c57f17c92d9e5d8828d13292d7e4bb897b135625e25acc52f05191136289848107360e6420d83cf08992cd620d8394855f0ad41574a9982ba0bea53ac17d05f9280e0948c53009926f603d862316ad269624089bd17da146246ccb65093611bc4ba47a38b12177c0e289e68e6f0b1413786a88e27134c26a83b501e20f52368c18d031e1cda19bc7a3066d194606b89a4868719441a146a991b21e6a347c5d70baa16242fe46398b12177c2e8463195c20f7a085c5650215125e3d78a030aca158c1ea431f8d261c4a149c6ff0c71042e2b1805880f71aa4347810b05262d4449b8923057e01ec329831f1bb2252431886f50dfe25fc24b89770bb217442e781f1088e1b442b089750a462ca224bc6a902162d4449b807b0ca637644a4829312461bd437f897f057e125c59a46318d52042c5a889370526248c2c4897712f201ec32982bf14ea2cd43184a758c3218c6014897e863f2f3403dc31f00f61bea196c589153101ee5a886a912f60cb403d814d829a25da0a2c0eb05e101ee19686a916a225ec03d8b5f12fd01ee2c48593063e05142ee85d103e207bc03d8a98828b1b3c196860f0aa21aa45a88293124625ec0858937057e22cc473887b0d2a256422d86b5106e20fc4208a710fce1cbc5be85790a3a051420780550dde252417f826f16b205dc0c3833f15fa015c128881f0e8a1934318432d8d522d4418f8293124625ec0858937057e2ddc4138b6712fe1ad441b8a6d16e225dc2c4832d03e228fc2e889490bba29d2196cb510d52042c49b8293124625ec15f855116ce25fc35a883714da2dc44bb858916ee209c400831f16e600944b3832d12b22a642b0849100f52dce5a886a9021624dc1498923057e1ad441b8a6d16e22dd44bb432d88b62df45ed851f12921c041964b718d222dca5b3cb77109a1aa45a88b6716e12dde354829316a2248c0858937057e2ef25b9c1bb0b352dc634786d5185a0bfc4ba8c430abe1b425b3c6cf063e1aa41498b511246042c49b82bf0d561a3c042808103e2159c37a87110d6a20dc51d86d505fe0aac17b82b305aa04dc07d4b5f8c2625e25adc6131bb50c7e5a886a912f62d6c32f865d0da205944bc864b0526248c0858937057e22cc473887b0d1e0c7c402897f0c260c3435a46298b1217743cf430d906e20f451d8bb5061a18a4660431f8d522d4432f865d0da225ec4bc864b0526248c0858937057e1aac4a48b5916ba25dc03d81ef182e0aac07782f080f717742c48b510526042c354831f192e25d41c48d0300f52d765d186111ad10c7e2c4831e96b71aa45a8865f0cba1b440c08c1704690c7e2ee831e96b3256422d86b5141a35b211ac17f05fa310c11a821e96ab05fc52e431f8d522d441498923021624dc15f8693192e0dbc1c8831f12cd23164978919118a266a5a8c5cd169f158c4da86f108f62be60f882b31616134405d49b58dea17342b1865f08f517364da8af90df617343c849b58df61d4458d8c17163a26d401c82b296532eec5754a5b94b62bf2197c0550dd60cbc43e4b2384b20aca58cc65b00512c0e25a88b101b52b7625b8115096120ae16c8b2885271aa4149882b1646259c0f48add15a6252458c858f0b1225e44218977169e0aec3548025056603ac05489db121a1bec37a855116a225fc37f897b0d6a092c41b851d14da2c0c25b4b5185760c145a2cbbb167d2c661498b230d52259c01286a695bb0a4c59186a912ce0094543c5910d4d20ae08586a9126e0a4c49a81e9150e2eb2149c10b0d520a4c49b81e910562a1e2c88b0a90571aa40858293126e306415a81e900c6) (ReplayFast.packedGroup 6 0x16445a047258b121c9246ec42511b91e3e2c6878e8fcb12043f2486d83e221b2587c07b161d1abe03d86ae839316340e44ab38a762e0a4fec2cb1565132622384c887df10041f741718b1205c2460c4cf118115b612189fc844b08941168b150ada19ca65ac0c50a620cea657c08d011e0d122adc55b195b061c2ba4ca98832191264cc94f128a323e3088ce288831a34220846493cb072c4f246d197b61b42646c787105d1b4613686d098fb0ba44304c7185a21b02004c2bd00110376055815101b931b6212841d0d1931a649d8c658c2224f2617cc2f078d2f4e1718bd297cb00ec03f8be498c72ff444c485d90ba1b4a611c00d18452cbe0d78b2e95130df415282a3016e06bc5444c6194da28ec6c1474f8e9e269c4644c5f81de0aca5f4c0c517d1072631f81c90b7131660c78912962325bc4a8893f0a1a2452207cb1117050c3e205840e845708ac1874c3f8d921b4a3eac48f0fa930e60e8853d0739105e20b851a9853259c3a7897e9847003c00887d6961b2c344cb46ad80f61ab25f4c0bd01c92cb629d8b2c97cb119c1ee4bdf82ae05641524bcd89d632a25e1c13105ed274610c82f48ceb14ec33a86e70c7627440a98b97934a1e725c1c48109612d9e048808d0af52d6629788328fb315c439d842b0fb22d62508c1351ae228425acc9a908ba061c2bb4869801a21a2590c8890ddd103e20785988cf308cc33c4b118f3a13ac67b4adf837623f2563c2c5058e240a555c0d10f39267e275899e94df03ac01b499f8902267a508c53d15bd275e1fc8862937304c419a48e58abe1ac2410c2fd04be04d400747d5826e272c6b882f70a3614f40b084170a9d169e240853d096e06cc258456f801a2392222c5a703a50e7625884b701ae13da1cdc0690add0a662c5858d006d036e06d84210532176c2f3839d09021f5214cc39b01b61d4437d865d088a0a64410848d178520861cd829901b614ec37d84450cba1d442ee848d15a10a661cd86fb088a19743a880db053210841b7859f091a2b3c240851b026a2084251429987361bec222865d0ea2036c2ee848d05322b42246c48d002204d428d48cd88b6255a410cac711c90e762ed85e70739201e18b82f88fdf24844b6896b128e2d7449a47d59a221a9a1cdc0db0faa15041cd850b0abe158400886938646275a092cba70d2630fc09286ad106e285451d873118711f5606d84210faa153c0b0850b05ed1f563e980da8a1335ac426439b81b6108428487d315560e6a3e9c50b1ae214f2344c21b05f910ee4a1896512e624bc4c8840712310f5e17a825306990d4e1c385fc83b724d40dd8920835b24f44b6894f0a1a244a06dc0db091a2c42092c96f06a634d44bd40db835a049406d81db1396144c5b98aab17c22b841eb84b30d4e22840d4811283b7076c59080db035a0bfc0ed8a87087511363818bfe887732cc431836f0ff2201c36485e10032176c5cf8613134e233206dc1db035a049437780db16e626e422640db86de32cc431851919fa04c42af80db029f10ec00740db8ff21fcc40386c90bc2006430985db0fae23342bf8b47139214bc4278833135e2084382816d01b6053c25986bd069d13e632d87070d1111362898515082a04c402242af806e00e41574361826a0bf20edc1ad09f2076c2f18be10bc6346c431836f14861134329855d0dfe0f3c5e080bb00f9076e27c81ad03b6269409a813706c11696223844b0bad0d861b78b830aba157c1e783610b22003c32f8c0683b713e40d6812506de0e6c1cc8ae1172e01a42f5886319fa144c0ed85a48c0b16445c581ed001d16962af83610b222e2c2e28c0686c31fec01c80370fae00643fc807b06c113e655581ad835a12042ed85e707310d8615789c486372f7c49741ad86c213e4377831b09020e6c0348125073217ac0ed85e315c2123c35281ad0fe61f5c3e980190faa1fe4410864b16b913e61b0812509020e6c03483990bd6076c2f18ae1091e11ac1b781ad1066201c00c869316cd0d86247802b090217741b085af03590d4e62c896e835b1a9450881ad18620bce5008b8a835b1a9417982fd035a143c1a944ad903218120d2c993129e13e44944125824a069421084af0a7a07564568c29177d069609284810b4a2aac3f783d7095a1af41cb82a70d4e01a40d285e903a91fbe09284810b4a2aac0b9836f096632a406885e70bc217a454380190faa1fd43eb88070fde188c22d8a6f1199169609284810b4a0f5c2568b591a36218c5e6803717d12f362408a8697970c545bb4bbb80f62f925bcc94d0c32253a5acc5af07262efa2d2c173024a12041b784b301b203445ba8b591a3633f4353859111e201f42d24b5986de0e34456804505ea0bdc10d8219026a1fec2d2c80700fe2b1a14cc481155504960928421159e22b42d782f705520a8c5e481371799049609283d7073216945e585af09e213cc35e82a7022a292a092c2990732179c0924b0d8a5e25b2508c1350ac2308a092c2990732178c0b98b0d02490a662ed829885e70bcc10e8c2316f22eea14cc5af0b4a0a64431817306de32dc2ee839500ce28445ac4b8b9716003a5acc6a70e221bd437b8a2316b219745ddc561001d284618a8d5314210a6620a8ae1115a16bc17a82f7177e04dc14c821b17753026604897e98b314bc4cd4b8585520a8c17480dc961b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x273c45c8d1100fa04dc3f2448d8ea22f8468d839509190ec6066836f006a157c2b08cb303da2eac6a0858f0b12025c3ea886300fa273c37886e71781033606682ae872b163c1d842af8ea21bec32e8a111109089e611856f0946278462386ac819b00d4240855f0ac207b411380cd0ca6273c157879d096213dc0f8811285f326544c7861913390abe29e85390a160864138846513ae0be2113c5610abe00d42c482410b6e0e546a08b7103a600441d381e70c7103362b0855f006a0334442865f144607c438885d10baa132455940cd8fa6089c3e9855f0ac207b40938035090215842af879d096213dc066884311c2004460089cf0032116c32582af138d210e03e872b8b1e1a9a2fbc999131a264c49f892b0afe0a221dac9950e56257a0adc1bb128100d60ad84e90bce17dc2408a87076a353c240841710860e1c01a803b07c5210e24084b10a722be423383ab07b50ed62408a8702b613a42f386bf0abe158437889cf07e604dc3e989a50961056e0ad855d154e0ecc1da84df09022a1c20b8858872b157c2b083948fab14e429d8d110c82036c6a046bd83ce17521a0c18d068116f62c783b68993163c264439b8ca627720adc481150e056c16e82db05a20e6c2c485db1a061af4693439b82b60e6c68d8481150e1a9c2c78d1117c214e42af856110c601f4442439b85a20b742de86bb0736332451188848b7b120455984b116061f4c3ea415b890216f4276824f02b516f63538591055a2ae40cdc0930a9d056e24084ed190a342436286fd0c82036c25884810d4e1f4c2de86fa8023157c2b0801082af066c0ab815b096520ce274876c8feb025c06d46bd8716325c35e8b028783228417c439b8abe29fa1cac3b71a810bee4f38c9703a601a41ca41938782226201cc0390106158409a8cc91afe1bf403f82f705fa0e6c0d38d5480ff04d4625403980721784381844d11ca194c4e740398fea01fc01c8015026e0bec54e82f70abe064c44286fd15720b44250407f8b22305c0f789db0556174435c86f4807300e403f855f110a2ae435c8a22807300e42af88850cbe01f40f8858f0ba11fd63828d7f14461f5e2af88848a97255449789650b2e246228dc017001e0edc32f80ba891f0ba444041ed8b22003c32f81ec87e7197c03e83ab11710d865ef819a80ff179c2ed82fb0ea20fcc352858f0b7a35341b08019106601fc3eb87f5176e210c1be84a308da2d6414643f385f61d441f9801100ee2f946118c010032192c3fc83f78afe323a1f9c65d175201fc1fb8bb70a950bee3a88013091e04dc4e5800d0a3619741f98bb705f5144e6108bda807334042be86a50b1e16246a68019007600e401a883300fa01fc61185d50c96323c3fa8513159e0f7c20e84669a03349c1d8875100210ec632e83b10b9d3136387885693af15b434344a180ce31344eb41198b121a941d784e30942135c3628119009133a612c8a9c989702042a74bf195aa003a1fac51107ea201a324c4470896173a2cfc97b170e12f22a7cce905f914fe12c825b0ba1145e6808990882f04dc20b89ca873731345f8806780ce312a17dc39b0a9e087c0b086488437145c29f8541150a086c17d4417882e167a693c0390076174a1fbc3b107ed2dce008800f1a4d0d862c785911a4d07b62e881ed034e0d844e745139396144c5b9803b006a104c1ef4d4385b6306264cc94d129e15fc64c4d418ba609742e744498ba211242e949b981260ab2410c2db03c908ee41082f505fa08ec4dc4d3d87ea109a69ac58b0b1a01f2699c647069908c613d823104760bd2479c9d10089221e00b8c96848316dc12085b28e8f221c45f88f30e8d34c644188bb11de1d1a693c03b006e136a346c4e31af9095e346868304ae09ea21dc973123210ec4a18991125e2594004c6a10011346630c893c9a1703e41ea441b85de343a1f1c3e307c2106c2334c919922253a613c2db184d15a628d85690a2934064cb894312aa266c5ae892e9923316464885788fdf1fbc4b744a187c20d942504cfd9326257c4898597125132664a88c9912992aa6634893e869b090c19a4159869a05640cc43518e0a0d4455441a5929e31640d24cf18e0631c231ac635183d191e03380650c8d33ae4568bc3008927d64fa82a503a2034c0224ce99ae2087a673c3051925338e16d8c5299b7116c448867099b31ccc57e8043036e08022fcc7030bf1334e68c80e8999b28ec0744cc98ac21bda663c18b0ae933063ef87630f26009a335c2670cd52b062978a1514762b047004ae98d162ba43424c3985da13bc6d94be5801a00445f24c01801a004400787f497cb003c41945fb8bf6300220fc41f08cd2c4e062853109392b0e062849c84e709cc0ec435186a22c4a368c46f1585009e15c802680bf293402f462d803a1b420cac62d03290c6618c8bc296e3120461c4af9806a2f92139c84b04e5103e29d840e940701ec5b848618cbe2be2005c07b001508d604082348dcb218450143518dca0d42476c06911d911ee2b1847a937714c44dd4b5780f62d5a424c07b10912afe03d8abe997b01ec6664bb180f62ec20eac06903a91e8e00b87a28dc71b243714ac38d962b0a5b0c51f16c132ee03d8da6938b01ec4e24aa180f62a825c4c07b17110a2603d82888e5701ec3954b7b80f62dea5c1c2cf192921e603d88789683) (ReplayFast.packedGroup 6 0x197c2b0855f02ba07b41f9809b153a09642ea839f03d634345af41eb80f6125425e823a83cb1ab441a8a8f106e29b403d865f077221dc457896712da251c49a896b057615fc4e28ba3061e32ec0da847712420e0434085ab0f6501de00685510aba1ab441f87e718fe20d454788371032285403d865f0dea1c44023800f0ac2157c4d581e503da0fcc04d8a9d10c6085429f825907ce15f42ea839f03d615d42b880771a1a25e203bc07b00ee1a6424e84bd028208ee459893712ee039465d41eb907e1f9c41a8a8f106e20644b3896d0ae212f434c807683cb003c0aec03b0bd619fc3538013002a17040a240778c16198c306406792c232842cf4059919a25ba007c65f0dea1c4400780478a82142c349403b8a1e27645d0401986ca0e62007c00f0abe157400c8015153a0edc12c85d48033003c33a85ec801f0fd42b0855f0aba146c62b800d0aba157c2a88ba1001e036c00c83fd084e34f428883b705fa096435385890d1e00ec47d8963132a26644a9898f12e2116c08e861106fa204c53687cd0fce20941e485790c5a19ca01dc6ad106e20d441f8a6d151e299c3f381e505660b640708c91162200ec0838959023a25da01dc947121623345844019950a169a007c6f50dc2003c09b82f6801f2e8433f400d801e14f400685390031004611c8686801f120400685150032132437d800d80ee00642f1800f0abe158400680111966218c00c853d04e201dc32d81f10baa097c1e582370d0d00d60f380470419004600c855f0ac2003c006865b00ee12040088aab01a214f425a824104e2178c0f88035047500463e9855f0ac2003c008800c806b0f4c3434011802a00641888077026e218c17b83f908c6106427c8066801f15842af8019062201dc01a800f06de0e445e38077001e0e341c3815d0ac2157c2de400f8ac2157c00c807703d6004402c800f007608ee32985e30ba907ae3e9815d0f3a01dc4cf855d117a0ab4159829d04b20bd20aec5610abe00641888077006a05741b78391178e006432d8dd902ba01dc1c3807d0032196c2af8311043a07ac11d415d8fa60572105c20b1096097a0aec15d00ed090e4c68911124e2e3c42d894c848315b447442278bea282a10cc5dd0b1209020d9c1cd094904c609a8d7080330abc3e98019090204c42b0807707222aac2af88851a6a1a9a098c01900ee0e443ce848119c213ac67b89d50262153a0bac93f122a254458782c1031e20fc5338174826301dc00c8391026209643ce81b301520aca0d9c01900ee0e440ae418b87621822098ca9d0781006601a8019132a26644c7857f03160dbc1138131031706cc01a801911c209144c78999132a231c447855100ee267c48b82190a3a14f429d8221133a2f7442887e70ae215d40c58185830a344a10cc1b3003200d42408aab11e21a9a0d9c035003226544c789990afe06cc1b78219044f147429d899d0d922d1a10cc1b3026332cc03b838d070e00d400c89a50ac2157c43181310ff601140a7823f0c0906ce3e980350032265447082190cbe00d44cc899d048600d44c78611044e06cc03b4243806a0fd20d9c3190365089e364857f153a218c09b821507ce0bdc30582ff103a213c59f4219806a238403b8481156636bc20784eb0a321a4c65486ef11422a740548b22803315842af8077077200d424984fb0432192c37882430e560044006800f184600643fc80cd044e2f0422980990fa20fba395c65f043116f603e88ad029d0f0624084b10f3a13ac67b83c0848714ec59686e70dd616f4121864484331f4c10c440b8b460a22202c40b080a15c2340c5eb03ce0fcc2c885d08b47265c2bf899084e715f435342198ac2157c44282730b4622b417a821919d5168e01a855d090201dc5e685a30ac2157c1c68aab117a28ac42f467f8d4e19d62c7859100f9169e5e188f282bb1e740ae81b287eb1c4437a41b3890212c40d9879c84e7168c2b0855f00ee00d437a871107ea09cc1fc83170ce909ce388806904e6181403e83cf826e2a741e782f687eb12041c383ab0b1e175c1b6825907e9168e33f807702e61bbc5428323064a0e342d385a31b5e004c54e8bfd164519fe2ae80770902190460a867f179a2e4452a8093164519fe2b0855f00ee168c2de83f9150a19d6431814f00f916f6240838d0832103c28c45a3802a0e1c2d3840f0d2515be16782ac8a731bec6b884c98cb6196409a8884894721f402286ef047e16d2246c18711210576098815d05ed0b9617288d0879f0d2412c82aa851326444a18289125d01de03b855d055d0ec634b860686cf1c1c51143118dfe19d2185c65f03ce17442de85d4819b184418586ac80ef0abc3e985610abe146c06683110bca176432980350902286c1b383b707622384006805900ee308c43484a30ff22f143fa861905120e743f943b1943600d42408bff00fa1c1c33d813710c6036c17b83f9073a019a1b3c311019a194c240858f0022290c340867b0cfe0ec4288836705fa09642eb43b181b6163c1b68519084e171c0988c4500890c46157848116ea157c06680350bfa0ec41e780db0fea0c445f68010876315842af8885006a15842af851b0902288c1d8848d00fa04dc5cb85a309611236240872a876314f429c853b0a1608644038710819b12040668b751a3612342af856107622fc45d586531a82)) (q (ReplayFast.packedGroup 6 0xc2c02f8311143a36ec0f48a2f0bd2046c13f4311891e0b74026848f12c2148c2a984bb185a15d442681830fbe0c7c1608b9d12dd0c2e3f48a291c050b0627d84ef09da25844b7837d0a3e236213bcb2f093d08460c0825283b30844107827703b10abe1d5838907bd0a56022887d183d08ae231822b0caa108c343427192e625fc4c4851f1575094e0068566848b10942a4424196d2041a10dc23304361272119c46f08da25d2115c3ad08be0f7a10dcc3b0a3e262205cc2c1050602e414a420b8b1217742d941ed81b20ba427689010251036e06d897083cb177c6b741ad8f16085a01ac613166200d4464400f923a0b24483400d801a00e4007413597922e1203fc63300c5009e31b8686803316242ec85ce801f003c6a88026801f009c2438019001e105c5b9813500fe005c2b44027804e006400786f70df619744428135035a153c0f78c0a8293164444c4027804e003c37d81490ded06b609a82f68317367c1a141758466087a013c00f100a009a0a0c64f190d04de4d081e9026220ac1d3413183d218e205dc0ef0add011e019802f1be222ca013c00f144a003400c86fb0c96197437b888502ca04d40988a5505ee0bf42a78541150a1b8410a81a3034e164460b821b0a2a0ff420a82ab01c203bc23585b9056a0bc4013896f133224fc48a80c302e9009e0f983e701760ee42f58047073e009c44788c711f625c44ca8953131e250448b86111982206c0c5402780f61abc41b8835107e28545388a8f14ce130c00088e71166259c4a48977126e009c48640bb8176050405d8c990d6a20dc41e883f14c629b450a8819176a1f2c53381ad1902062c09b8b13155106460c78908828326544b183f7131d04de696813712ee220c4ae845b19b615641d18438826f04dc4af857f0c22181a09bcd2d146a0df42b58cdb07462d7a06dc96306fa263a05dc97112da2334066896a80fb1624393404795c2104c02386f307b5019e22b8cda808f104c31840198ea2003e00785610fad003e00780190e0a288a00cc00d0aba003c1b38a3f003225f44bc897b008e0514426403586ee018447e4019801a003c51f865f14460d9c2ae85610abe154400c8035132a26645d3899d0c261b2429786d3109a214440787df0fce0cec202857516fa05044b1806703da0f3c1f9406786de23ec46385eb0bba24b44c78ba311fa0ddc4a081af00c201f4302809b13d100d601a8a53056a2ae201ac07b003200340078a3f0cbe0d9c2ae8551106a2a3c686839f0176019c01a83f319d2175201ac55100f620d45478d0d073e08ec0838837142a293441f87e7147611b419c85dd0c82049c06d807d0bee102c01a893d0a5e262c4948cb5057e038c5bd819080fb02ec4d8813700f9019e0338993161a0ed2033c83f0fce01ec41a8a8f106e28ec50a865f03ca14bc700873100cd079603d8835151e34341cf883714da266c4b2811d1322162467c4019801a003c51f8367067209142b0855f0aa225c443b88e312da25bc57d897312421b24356883714c629b451d8c130e6230f429982ff029e00640f2896b0b12177429f8a9d07e5079665d8ba3045500663568837147630f417f883f0fce20f45da8613115e238c43b8957119a1e6c2bc866904c209ac0c1864d0696115416a890a801f003c226801882ef0aec594414594c61ab200cc00f0cb600642ec85890bd9006600781450032178c56a83f30cb604dc54e82f704a622b423186870ada10644314019828a00342ae800f0aa22c640f88be705560ad4167809305ee0bfc0f58019131e25344c889110a5e092a00cc00d0aba003c58c81f105560ad40a28be7059e024c17b82ff03d6196c3c68cf90032157c2b0851b04161abc0f2883702ee25e2105c963133a0be41be874f1329079603d81e483d725c44b6896b168a25ca0f2c46d174215443568837106a28ec54781071a1a03841cf807d026e02d417b80b705fe002c1be8af080fb2e8433a807d0bae0db412c851105f90516007855f028a178c56a83f3002a003409b8b1909420bda0a2c55d001e15842af851b174207940f886a70b1e05120f2c5e50615003e0068039001d05de51d8c2882bb359c3cd40779746253202fc2d11571011e604873112fd00d62978c3e801f00d4007403b88b60e8c3cd848d0af100d632f86f500761c4452a81370cfd003e32f800f077200342ae85510dea1c44023807700be26544cc894112fa254c4c78971137605744cc898f0c2200344b88953128223ec463888f0cbe0ee449685eb0d02079c09b8a9d10c60bdc10a884510960f9c17f820b006a0ad448b8cc1031e1ea4400881b0af20d14333818a82bb184423688fb111e2e8c0dd82b704de202c4098815151e1f8c3c3879918f207e410081dd02ba1a5457381771b29057638c8cbe80ef00ec5ba405f801a01ec32f800f0772157412285510d5a20dc41a883f14da28545388a8f0fce31fc03b896f1186222c5c3897b1326254449f898d0b3e31e458982bb06f60e7c3ec805f047624aa02fc1bb00be12645014077801a15442ae86ad107e1f9c63f8835151e20f4524883714e22854536807b0cbe003c03b81e50a5a057445f8979129e24f44c5846d097a0e7c0f58929047717ac35e41eb857606ec137805f03f212640ee8bc51775057600685510aba079429886ad106a2a3c41b8a6d00f6) (ReplayFast.packedGroup 6 0x2452303cc210f3518164aa818f1231121e24389508beb11b45568a528bdf11b45d78a528b431a8424e44618aa611820a5c0d713f9050e0a1814b0ae9109e31e83930a86109a145c64b0b3d037e07982dd009a22a414580de8a73035c3ad44ef85da1c1415586f70dea2bb4225825c88c300344c2405f80be0b742308c7a87ab13bc2f386c681d713b4361405f801a2614268897b0e0a1bf44a8899b0d96148c07582dd0556093c0f4898d1256017c49f8aeb116a1422075c6bb0d6e0aac0f882ad01d603bc4ed83d5113a0bbe59b85ce81db179c66a82ef01da227226cc4d914f9134616e80f309a22af428544d185ba139c64e89a311522c742688c16884b0b744404119875e046459e850b05dd0fbe28f837d10610f6e0c6857883b314440ec43b389da1682177c3db14f9081e2e882070d150a461d988b8823700342f180f50bde046c4c18d430c09046e2f186fd0d9a0a440f9842502350a462f181010d9a24f41a8894f0522244c15c86fd0dee154407a869b125214e44c581bb19fa0fbc54184e912d90a462f186fd01ea17bc1a886cd0b4e25e44a78101127a1bd4325869b1986257c17789290a7217d42ac898b104e14740dd87930dd60bfc14842ef85de046a302c925020224e429c898106a2252c37e8b0716b914e62d386fd0202176c2fd85890a72325c51183f308710576137861102ba2e8a300c5db18f5178e62885e3132d17ee53c87950c7e29aa2fac95f1b8a24a220bcaf70936105c48845ef930a1b344c945638ac61ac22f1c6cd131116f64a38af7120d13364cd8955123204544b244578d96115a031c50b136a35442668751110a07bc03144cd8916122435284cd0aca1bc46034595927e165449d45a98b5225b22d5c2db0d1916a64898983022e24f22d3c6fd136915b61f58a60868f35fc6ec8a310cb2084212bc95b08de255a07ac5e10e1203d44f940b5816a00aa085ccdd127503d6085863b02aa15b417b403781ea00da085c7090dce1ba454287090d8201a46368543083a0d1c0858256887310e437343db89c6179c1d789ad08960f6a26cc4e319960ebc3788b1b09b1167e38286f48b2b24cc08e89348b0f17bc31a4585855a29640bc81988ad324a430c89268acf1c044028aed0ac3146c37a455f84220ab220bc4171215157639681148ab32d8c4148dc4830b15d40c28570881f2c8c10f42458dd6091437443338666103a239c00d18ed07962c482e7039e0794109823d039e11ca0c8c191128904d60758299026a00aa2a0c58d03a514fe06982cf0549033e067802a8a7b0f2c59a453989222752298c2f701ba0a9228dc44b04a5146608a818f09fa15e228ac44703022212288c0170b2216b2064c5a9096d02760878111013a0322224c4490ba616b45d588868a1f2dd4285c48b091200aa27cca811b110a3e34c869d08de26144c4895b0ef62602085c039051e1bf416d84f910421bdc08582aa89f317ec2f4811b0d7e0bbc27944e590021fac5518e0289af1244543440f982a1ba208ac45b081d02a64f282a7055a04540548bfd19560a641c585b68847162456685b50846208a0cccbdf0331132669b8c2c844f1214241802b0d4a0e4411343db89ae0f6c26944c388fe2dd202cc0590ae112a64c089831976261216fc31505be0a5e15282a301a2070c015858f052d12965b486ae894325c429489868933195c32a8884892b2a5c357448d8e0a215a243c98512f624fc48a899b0aa6063c29186cb19ca2baa240c5630aca0ebc11d888488cb00344a544638c0213fa22fc5f3199d115e22d852310b9115652487cb16da31241e24439884221d2212c2db1251071e3ca84a9038d040637e8100882f0df4484433d951612720afc2d1054904d619e85b2820304d419086e90dd6109420b80130202011417b80ab11d90406032815f020104d619086e90dd6109420b82f5046e1e54022813502be068c080441989be0ebc2f387af07c731bc1f1441786421ba43758ad910f910562d683690ba5104e3118c2c881f063c2bd440b92ba18444af43f9986e25aa1f9c87d0c7e0c9459343ef8a3e11bc50c43e783762dba120c24114a50f7e1da8d17131109ee574827b06390f6e26881811a81064e1718d55145607bc0c9428b85d23252140c9a1076607a42ef8589089204c43c88d27182e1e3c685427f8d5e274c47e4147801a23aa001ca3b142a1b2c2378dcb0da6126c1178147081a2bf439180570ea61eec40f83db0006031c145827f05021a8a001c0030142165401143db942a11bc24d840d0d961dc41be83730c5e09fc06380a1013e1a8c30086d084ff285424d840d19be09fc4df42fb88fe2fe425a83930a9904fe0c6813f0689098e64583b319ea16242ed82630342081417d427b88ca01a413d43d380ca15321e7cc59129d064e44c80a903250ec60068233876208cc4b343c19302262430c8982876f371c24f83b592ca0df44c843b1846630921ccc90d16d625221c4c5e119e10dee6b884e505ed0d9e54282f6868718946b9431f83a2011218cc1e90f2d0c4620e86a51a090c2e2928cc6858330ec4c4851f12e50a066c785850c5d09fe6ac82810c5e161c351411b8bd21b0202fc99305ba12ec02f8a6d142a28ec1608a7b1b061bf44cd405f8afe0b7423a805f0dfa330c642896112de0c84544405f8ffe0b742c981271336))) (q (q (ReplayFast.packedGroup 6 0x11fc26f8bf9089a12d209cc5910b1211fc26f85cb09a604e423d8bf9096a079c210804908320e5a303c3c713fe2db2265c4d1020a192c08d82d1099626dc4cb44cb9226003461a84ca8a130b74284459d89d22a7a2aeccf30ffd132e49e894f15d60ae442888530fce1cbc3258305031e0d1433386fb0aa215da082c64b023618240068985136e266c2918105127e167c4a8818f15d621443f386fb0aa215d2082c00d130a046c32581b9132626dc4cd85230c1228b44a8818f099625ec2a984750aea1ffc51d877109fe140c2ff812b020a1b62265c1b9153e192c37d84cb1495152e32b87fe8a27163c2c8802a84ef29b450a82770b390ede32589b68373192c4db800d0371095e0b6892f1322203c5d1894317a6137c12b41b98c96167c0dc425785c61c14515863b0df206043b38c628373176c09385e90bce06e44c989971316257c4948983076e253a0dcc5db024e17a42f3811b04ae06e4277c4ef125e249448f891d0a4630b442887e7022a2d8c48184d1124513be289855d0a9613bc291898102ba24e22aec94b0a462552289c513129a2554498857f1695144e13785130a9726444b2815d1285144e27783ef8c0e1cc212bc60913362584495898d130a2544161818f007e15fc1f78c2d0a4625bc42688510ec61f9c087857501c2154423089eb12f506e62ed85e70bd219343278195809a046c0ca892f124a247c493891d0a4615fc3bd8413124221440f687e7022a240a0cac127009a046c0ca889311fe26244c885a312ca25541f7845b17b625cc413882d105e07b43c087c90fce1cbc2a589191466133443281b90a4a14846a588c4832b0a1c02682571876148c29a85330a5e07b4475887f1296256c4c0890f08b62f6c161818f007e209c412882f101e1d8c51d872f032a320c04e4257809a095c4a6894b128a236c453857f07de104c22d8947109a21440f687c90fce241c5b18b7d194e155c4fd425784de095c289855d12b62574209884d10a6203c39788fd10b606bc59d45139222243c48483b78826116c289425784de01340f6842f109a213c40787df176a2f6c3cd88cd12b6257412b88fd035e2cac1db41ed85d207b233ac5db19110dee67b837a88cb0b2401f8494883f0a9c0e8887105490f962a9846487c30e442f884e907ca0f8421e841e81db179c53e86a501d918de006894b12a2116c48e803f01fa322c1cf83c70f96200c306894900c62dd2064c0c903931e5419881c8895f163431b41c98f2a0744154879503a2151443e84af0b72072431b40c9817e05cc43e863d01b22efc06486a68cc701ec2a98cef1c05016e034863d00b5188628f824a82a3054432d42058b12176c3298b25191608145d58acc8c33163c07b4347940a137c1a3456388960842277c95d123e25142168932800714a4001444d88423442117c2cf13dd02962a98523106e20d441f8a3b151e1f9c36b822f0ee201ec23a84c1028615d45b386a30a0605a40528a5a863711342b18bf5110909d62768a7682ef1c1c3318274803f22d45fb86210aa21b3c00683c10bc6186418d84ef116a0be403d8dd916f2148c12581770d021a0c1678af5055a007c0708ae30d69188627786fa8c3313bc5a786fa8ad317940f485d489df194c45a4499815e153a1dac03705650d561298750864f1c1c43342758932221413a868484bb188430c8d30803f097400f431b92f218644bb401f8636007c19385690d060afc27782f886370c9c00f82b5024e168c4c8892f04ba250c18d82bf05f230e4387896501d625cc1da89ed10261f8c658897312fe2d9400682c084bb0c9c0938707024e0ad400f832714562bb41558b8304ba19646ec425d84ba084437c4327856a049c1aa892f064e25521aac2b5024e15a41aa832712990d562b482b5024e18644a78327858a2d3417c41ed81ae13b40f68d84803f19fc2b4868105862de433f86810ad20af434182c905f20ad4093867500d20c9c00f83548ceb19fc2b48681057a19d4341cd1912750d56387832704f206641aa467f923224bc1618955024e0b2417c870f057a250c15a867f064e291a33fc92f12320af44a182c312aa19d618a867f0ad219d4340c9130c32244233fc92f123219d616482f91aaa35d459946638e0e194c341843f15fd196e32d817d0025196e057817d0029195e2c48ac08cab045422a88028c770b4431cc1ef055515062748a82893f06840e94455858600fc2c48a4908aa1dbc5194285893e0a1408640df89ce037a233ca8d15d5107e1c8841f08ce2a4c2dd80690a810c461f283e1087a107c2338311152518de2c5802a8a1313b4362442d8a1226ba126c45b160a19cc216824d0e8918d627185e7153d117601187b508b902fe05f81cb01a1189e3138301037a358a001ca150006371a318c4dd0f3d0eee1dd849a8c5f17040f785f581a21a9a245c45b1335086e249821a890b01ec2fa41338266312a09cc50b17e503462418138805703440154133826600aa07bc0f70055032e065802a816702cc01540ad815a00aa09cc485005502ae055802a816302c4015409b813600aa00ac0150271004e009813881f7004c07d429989160ab445482990d4d18b61618d8889170ab4285848b001a03e415581a711f230c2312c51f1959121e4c4855312fd017e02f84868c1b154c22d8b630af2148c302460980be) (ReplayFast.packedGroup 6 0x144038805300de013c036874703e6023c045809105420d1c47b82e10b12177446f86af107a2ed452487cb03fe07741e38d3f073e0dbc2dc860f0cda192c34742a1854223dc1a3c2bf00a201c4029806f009e01b43b98d3103761132150c2bf00a201c4029806f009e01b43a382a105c301c4037806d00a6013c0288d311a562a045d142a18b12120212ec05100e2014c037804f00da1d1c04780910bb619b42658d308207097447f80f511ee003447580d311ae0144038805300de013c03687470542209c416880f0fce2e8c47785890bb62b342da810311ce154c63f41038c7a162408186fd1995040e08186a684bb034c028807100a601bc027806d0e8e097417085e10bce10cc46f42e18236235c028807100a601bc027806d0e8e097417088db0846238c0478091099234c41a388f7006a19bc265cd671745132646b811b00a201c4029806f009e01b43a3825d05c2236c21188e3159a0e4446f8c4d086723dc01a8457028d108e2978d2116cd0b8618282b71b5a32ba12ec07100de01b4029804f0c1e0974084c5891a3d034e06988fb02120a9c15482b505c60bfc46d8caf0f562ed4170410981a623ec08482e185420e2447b42a18cc200d469641098542233c05b808b011a209c3b1811102120b0c0708a2b11b50a8606988fb00a201c4029806f009e01b43a3808f01220ba444080d7169a237c47188f7006a19c4413880f023a23bc2ed842281a70144029806d00de01c402780d31a620b8447f82a10e8e1ab4265883f05fe299c15180b70116023415a8111059e233a069c2e111fe0a8405b805100e2014c037804f00da1d1c045808d0b120f8c21182b50d5e120441f88f714ce01ac08880d3119d0f8e04780910bb223dc30983e285c30b8415080b701160234356883f1082299c3978111119e10cc16782a288670bfc1958caf11b50b8615a82c505460cac46d42a18542233c16482e111fe369415488db05fe10ca170c2a1119e0b24357883714760144038805300de013c03687470d920aa417f8849187a183c264801e85430b8446d82c50d5e21043978caf05fe0b3c15042e185c2379a265c6ad147a2cfa264ccb711ed131e1b78d3e8903023c048844d0d5e06bc41e85b5176a2a6a1eec3dd0d5d11363578a0719a110ce3578a57195d05160a28800883f003445b441d8a16335a20bc6ad106e285466f8bb1162635ea203c2d901250fbe22985550ae10c1e06884dd0ca2345425a88b1009200ac02283a9060d0f8e35683dd941a19ca1dbc3830f7a0e021cbc5570c490336229864d01990d562bf87410e7a1e2c38d835b0382182c3278216866708d437b43099572313c156424586660912183c41d07b90a360f384488517035c20f40098012101a138c0b702bd06e60c782c3021d066e1738c52806b350c01a4105820a1c9204ac08501020d5201ac0350c9606e4212804900c61bd437d80950b2209c4108808500c6066a138c2b3055a172c35d83e2812b192c2e885ed012a07bc11a4195884a24642438973058209c46c088011012250c3ef872f067602dc0af82ff19262bd4497410589d218a41c880d103422b3201ac64b136e06e4031828b032a350c1d8800d020a0b0401a894f129225144aa83e50aba2df201ac2c1023600d4146896d1306265c4bc8bd916c6152c4c5428d85820a344908923124a24bc6a48b9916c50a3622d826f04c625fc4c4848716c61ffc4018771176a13fc2ff8bda84c7184c1f7403592be22ac46f895712b2247c4ad89650c9e193414685530c263524264884d108e21441f683e9101e1f7c3b487e70676140c4528625013e1d1401a8432832b00341458063020a06e4325811b0a12350c4db819512be2514455887311be24244ac891f12b62594327818f04de0b0c2a984750c26148c2ba87ff101228ec3b8872f0db2140c27f8d1d06120c1c0b7856c832b0a2c32581b9136e14246a1800d00c6041422d819504c6244c481890d121e246430686130413082440141958516241c082828b129e1934327800d0c96046c31b8195024e13ba131c10508b6192c6a1800d00c6046c0c782631252248c49285530af21ffc51d800d124a0a3c4db892e851f184c6154263820a116c0dc864b007e0b0c14782630d4a0a444168bdb136e049a148c2c3007e063c22d8a670f9a1f9c0888cb9022a02dc38e426384c6173a147c5891916098e2e8839f03ba181a0f3c5b70342325a09cc5910b1e00ac0a4406380c60b5c0dc8ccf00c7018c0f381b90c9604e45ba41e7823606e40318a3904c6343c36086c509c6003437e812705821204082829103ce15f4147896d1316257c3bd8996851f0b0414789731216251c4b5895718c21ffc08a428f89021644147849d016e350c44c41e7824e079c2ca85a88523049c160841684c706e432585cf0ba21bec2b2886c82731a942e784c70d89018e03181390372192c16882910b12098c2e8429185a20edc00681390582134426581050c96046c09381e705220e5c2ca8417890211341478416890328543ef87ff109a1b4c266444d92e6242c4a388cd031e334a1cbc48113590a4608d84d1076e00341688127099604140dc804909de0ebc27183e31359079e160881313921f8c42786d31312250c48c811712e504e626881b90c960a445d685890b2204e42ea83af03ce2ff45a789ea83cf)) (q (ReplayFast.packedGroup 6 0x22bc23683b9005a00bc0198063114e02a445d837d050a030c45182e3028f0f143e387c5151e34a43488276815303f445780091166176c05488a305c60446279824e80c70ee407e804b001222cc457802d005e0ce403188bb0bb602a4451838903ca230c44f84550eca06e2054c46d005a00bc061810d050a1d843af836f14e22a3c5668d29035e1a545bf406381fa002445988af08da0ee4016802f06fa0a1406188a300c6227c2f484f31425018e457837d006200b401983c50f9e1e1c5b6838911850026016802f006602a445d8063199622ac268889b0012229c6a1889f022222bc1be83c50f9e1d2c0dc41118012229c268889b1a86227c1618063199622ac018802d09be11fc53b88c316da03b614887848013018c52284d11136018c66588ab015222ec0168033113e03b426f88af06fa00241e288a30f8e0b8c5a68a6d1186047445f40ed80c6332c45580a91176134444d8a7311460af4697877f14da0b5c51b88af0186361a031c6fd028a03b444f800d116e018c2d588aa80c7232c05488bb0c461984031845681db03b438288a681db02a445d88cb0c4600c4016826f001a22dc616884d109e1e045da8b6d101a1e6c161864b115603b444d40a98152044416b88a709a2226c140889f0bb6162426c88ab005a00bc0dc876508aa051638188c282230444054c41f18aa02a46408b4d118502a6140889f0bb628e44578d0f113600b401787c70f9e28543a580a88223309c44f8ab11136003445b802d005e0b4416b88a3114e06e43b08a15022e22bc2ed8ca4820b00b4017818f14d21aba081c3b901e71ab45048c8081d70c5437b83d708f5034e05b810d1135033e17382988153045c0dc88a3145a229a029c47b0e25004602988fb0022350c46940918d4a1052046c611138d022e1558407056501be57980d080a701bc46d80cf11ae024400888d30116023435780a9107e21042a880d314ce1f9c39788e716ce32bc029851d05fe23fc17b88f519ee233c087811101c2030c471847f096e12cc37786a709b60f3404b40d38aa6051a067c01115ea234a048c2b500f602340488147019e239c2a984e50af1033e03788db0576235c1638b83119d01be03780cf11fd01be0378146819f362c054c08d012205142bc408f88f6146a037c52300de1ab2038c83903860342037c83f0fce2d9a036c47f09da327c4fb817b02ad014e1828cae80a30b440548a9e809f0e1c258401180a201c4029806f009e01b43a3808f0122034c0d780111a6215fc06788f70c22166c53688250ce5033e07588fb01a606bc06788d7057e1132067c0cf11fe03ac47d80d3035e113416282c911b6233c4fe8581016e035c47588e30d5a147c2378aee819f0144029806d00de01c402780111a62034c0d78747011e022c47e88150f0e033a075c05100a601b40378071009e004469880d3035e03ac028807100a601bc027806d0e8e023c0488cd10efe1e04536882711fa23fc07a88f7006a184433640eb80a201c4029806f009e01b43a380111a6215fc06981af011e024415a80f30bc2179c47b803511be184412e866d11ae209c407878111fa27b447f88e30dfa03ac46787390b0a236a079c2b500a2014c036806f00e2013c0088d3101a606bc3a386c101e61dfc53688fd0dfa23fa079c2b50022034c0d781f3011e022c0fd81dd01e616442c781d718c627c2079c2b500a2014c036806f00e2013c0088d3101a606bc3a381f3011602442e985d1073e192c07983c711be225444088cf057a0b0c46b819311b503ce04780910f8e1f24536882711fa19c447f80f511ed004606981af011e022c04885890022237c07988fb0bb6040c47b8035020a07ec0ee85d3073e30bc69641058bb6162404780910f0a1e043e688270cda183c26385b2820703cc47d80d3035e03d447f8589011e022c04680910ca62d340a38bb9056a148c0ee81050af503ce06981af089a034c028807100a601bc027806d0e8e0ad415f82c50592235c46d88cf039628ac55c8aed01e629bc442839507c6159c47f401181a60044081858907b9040e0d78102820b2e4c0fb410391ee17742c4808f0116174c2e781dd0c9607ec6468d2c8023034c0d783af0022041415088fb0d5a20f452481028543238c47b88e7011e02340488035001a051c28f85530ae6200440187df176a23641b7820b0c1e19ba082cced0c1e004447b80d3035e023c04881030f02209c3394103811e022c067ccd103f60ad46ae401187561774069858903e6033c47d83890206194c2e881e7034216c429e801103a5040e2ee8541020a19dc67640cf8b12034c2c383ab035e023c045810311ae07440e58045019e0b8435a883d149207dc0ee82a085c30ad416282a50652236a150c5891595040e2c480d3035e023c04582bf079220f452481f703ba2b2a069c05100e2014c037804f00da1d1c06988d7020623ec15088ff068e0b8447743dd8ca6317203ec65300f90f2615f86b4868f0afc0dd8adf15023342170c05100e2014c037804f00da1d1c08188fb01a6235c15f82a111fe0b8447b85d9159a040c47d80d311ae0afc3bc836f0b120144038805300de013c0368747020623ec06988d7057e0a8447f82e111ee023c0458a490f9607fc0ee83471596237a1a3c08b01220f22170c08f0122184c1ee42a181a6235c08188fb057e) (ReplayFast.packedGroup 6 0x9642a7427b8e06277413d843f06390a2e27682e905150c9e37f85fa80cf06340c38066863f116c28c41c7838e034218cc06907a50c5e4608c1680371fac00d4313805612ca186c2b505550a2e06b828b15b60342181c46112f50bae486894915ca2562172c6a70123034423f81ef01210b8603580d085bf137c671423985d6117a103c0d116e908162c48b4d0e06194c1028019087a081a035c1e30a21009e0328027047201aa169c31518b50ae618f8aae854316242dc429985961d32142c1dd07850a0641a8a8f10f1015638080550dd2150c2c1427987d624f20b1c8271002289c12e879a81ab03540b1427793be2df213ac2f505ee024c1598c3104b2310212ec18702f5093e1c68d14849b25f42a9800d130d0916087810283ff0c0c1a041fd8a861e542c1863f0dd107ee08680628023034c03140098012004420b41f7802200241aa40038012004400141f38012004412641df802200242b641d980220d0a0c2c0090309075e008800903bd070e0088776831700240c5403b8022002401d40678012004403341978012004466d4193802233620bdc009002222420bbc01100122fa20b8c0091b1d055e00480110619052e0088312828f0044004871680c30024008806081cb002400880e482230024689400580120012087c0090e35043600489be820b002400889a882070024008874881a70044004874480e70024008807281530044391408380221d0202bc01100ad01c6008873a80c7004457e405387ca2522023c01f168500ce4c788fd132900c60bf851a805f00341958701048900b6237851f157d0026017802d0012231c018889b05922bd444f4031805e011c0298bcb114d00be0168053114e002446388a3057e2bec44f402d828e00bc0168103006100be03188cb005e20dc51d8c2d083d00c6031801f119500be00486af118d00b600488c7005a1abc00488c70106014c45380470066228c16f889f020a230c15a82c91136035c29c889718d6190c6ba83c2805b0024463808300a6229c023803311460b7c44f81051186018c465883714da00b415a82c9113614e463581af0c8622ec47e88be805b20fc533883d1492014c45380470066228c16f889f006200b40fe81af008e00cc4518053114e00b401782cb0a72034c1534033806601c444f40338012231c15f86af0066226c00488c7057e0414461808300a6229c0238031005a20f452481ff1a5e09840b8864305aa0c5c0cb834a8067002446388ab020a230c018803306ae119441e81af03761f2c45d8cff0b120442041c8ab0152230c0418009118e018c46586ad106e28ec00688b70187007c616408380a6229c2ec81770b1217640418ad700a60c9c453406380a6229c0238063018633b408688c30e1a05c42ec858308821bb413c8794821b018c02380c319da041605488aa8187014c45387010185040e00488c7008e009445985890bba18c2061c063008e18fc3ca8a7880c7014c45380470012231c0318071113e0b2415f889b0296228a038c05315f6229a031c8bb00c6228c00488c7006200b4038889f03761252038c009118e014c453804700f618ac46186af015220d44558a8f0206030c45940638012231c016802f00c6226c03880b715220432038c05313fa229a031c053114e0cac5bb804680a70024463804700a6009403d802d005e030c3f8874b00c6226c1638ca280c70024463804700a6009403d80c30e7e20fc56488a301a2035c167807115b6227c162810e80a7011c00488c7020a226c02982b5058a0aec44f88a303d214e450f882b1572070c4428a6f00c60e52029c0531166051e00488c700f61294061414583d20b6415541058012041446340538012231c029889b020b0b1c0824053808e138464f886100a504461b785d90b6d043e0238009118e00c401686af107a292469781fd114606bc29c4103875e17ac1698319145e2cf430c40f3875e162467a85dd0cba174c3198d40808f011c5a888b28153002408188c680c7002446385e50bd603cc4614047897622bc00488c700f6011c39f883f00121ab4463400980c62a3c00488b3005e00cc00688b708ea154c25f40638152229c3ed80631156179c0068a2d0e0a22dc4518541115e045c44d82ed07a9030e0178e03083d02a63af8063115600b401780a91146123c44d81b91a86227a054c0a9115e1d7c03188ab005e1434212889a81531d7c03188ab0bce00b40178a650a12227c0dc889a80c7018c1dc8009116600bc019800d116e11d42a984bf0fda1f2c640406380c60024459802d005e00cc461800d0e062d3445b8275056a11d42a9889b097e1fc43a5810f031e368c4534063915e018c45d837d001222cc236802f006602a446180f5119638043ed8a8f097e154c20f40a98066116c088856a80c7018c44d85db0152229c1768cce8153018c44d8601028a02a445180c3113e018c09b889a82231f2c4018b61083d030e1dc8031005a09bc15b81108153018c44d82e9018602a4453411183fe27fc64040c38bb6333a054c06311360e2446185db077200c401680a9113e09bc64080510f9e06bc3c381fa8153176c2c482e480c70ee400480fd00c60ad40888063056a0ee407e804b001222ec05488a305720af4453889f0bd207a40ec40a9915e0df403182b5001222cc236802d0066051a031c0091166)))) (q (q (q (ReplayFast.packedGroup 6 0x57e1cf8d4310dd04b60af812c82cf372c17f89b905ed04b6365846f0a5e372c5cd884d108e21443ef87690fce127424d84ff0a0610145be835b02ce008c09687b282bf0bfc08d800d009611bc297816d16fa057c08b8305120e13144a2415f82be2dac24e82711261057e0ca833b016e057c49984c51209065648684c512b105b63048b6b12a104b63b5812c826f0b5c38280ec825b027c09e812c819f167c38282d70dee0aac156844b095500c60188425026e00c4067859d006205b438180cf0c6a25fc382860512aa266c0068194819f05b4382891912aa04dc0188943019e06e40f2811883730ebc3818aa7092e1064378823b0091033e4bf800d02da1c1430289550e06266c0188d43032a01241f080ce82db04dc018800d0a82332c1608973090e25fc0dc891918e2250c6c0816d12a906e60188c05198a0f5424786f505da194c067416d85ae167c32e855f0ded04de2f38030819f00d428b4031806217e409b80cf189a00c2067c137019e00c4329839b010a09ea09bc5e10061037e01f81b8819f04440184051801a178a018c00d0bc604dc067899b12ca014406f89911232122c006804b006225544cb8035024e19a40acc825105a20643f3831f038100c64cb8919143a24bc01f8705001a012c29085251336264424588930c2200d401889e3103620643e48257104a197432f811d0cda22144bf826b04ca0562018c9910c22246450e892f007e1c14006804b0a42149444980310382206c40c87c904ae209432e865f023a19b4442897f04d6091c0acc16508a20042018c6110e0a00340258525112600c453688250cda0984135824703be059416b81590e5100c65d18030826f266c4b2805101be00d40938ddd019e2594028848b001a200c2668705143a167c32f811d090e15cc0c182d70e5234e41a7411d8cbe329423d85c3154d033e4cd896500a2037c4c8800d0582033c4b9405193362594006805112aa1c140b682ed058225cc5f18991019f0f7c3f089c9023a265a028c99b0672259406783b300a224bc026899103da250c0ae8996819f266c4b28973026e24bc0678991132e00d41fb413792ca25cc00682c11336122c025813716c613444bf4137809611bc40088030fbe2ed424d83df17b60dbc307867481bf266c067892f12ca003448c832912aa176c02882c10ca900c6018894280a3033c49789651336122c02889430bb61624261844903ba079c1b780df123200fc15e8cb90f9e1e1c5b6848d12a9037e2ed850880a3176c067892f12ca28b41c489551336037c14580511231037e1c4899b0bb628b44aa80cf125e2594006804b0582195448c87a112fe00d42ac40cf8be6037c20d8919039e25cc00682c10472012c0678943022e28543ff85f90999037e00684870096073c4b9846f058208e44aa85f3040a037c4a18547026e24620e7c5f305be07ec5d282050cea191c0e741fb87160b7c2c485f303d216b20f2c00d00960b044b9846f0a8e16ac24341cf840e00343d1806b06ea137c38f82fa8337021437d411f8b161224353411b823615446bf411b958a1c0c181800d0096148c08f80531a86046c1378ac50e0600d4398884f176a30ca0c4c1530cb505460af82f702a2292a06fc1cf0bd2284c0f28acd07b2037a062c17b068902f605e80c503f5046e08d8922823f25e408dc553001a012a080c16115b103d62a189b281db1bdc15685630de903ae32d82ac80f31a942594005800a1eea025c0791312260c07a8985009626046a1892501d6252c01a8b5d020224e2075c07901da262203cc0f5130a012c4c086231a8624944c1803500f224e4075894b101a20941688c6081d701e449c803185c61c144d886f701d600c42cf407981ea00d44c18985009626046a189251746202c4e48817109e306c03c8c3c81eb350c492804b130203d44c483891272368c4a5811b078210b2088c703063503b6355831c80db07fc088404b8656012c382894a80970cac355870300da24e4025895b0be231f40768049023e2fac1c88310823f01b449c82d10b12012c4ad85f1170225d4036893918fa243c4b4832b0dfa0b0407689250e0626144c4811b13062b0439887a7109a324c3ef82ff04d2086a076c06d1272012c4ad85f106561bf44c4870306721db417381cf1066138c507896912ea062417f83d90b760a9c307811b016e2d22028c2d100a227940d780d101da28ca025c06d1272047c145890f0772012c1958703130a0ce42ed81e5124a00fc22a8765145206e208fc32b0e06261419c86fd00da24e41dc80df124a09bc4c482c104c6260a06fc1cf03360624025811f102101b608d832b0dfa262419c821312ea01b448780df12d20b042338d9081bf0ce4036890f050e0cac38189850dfa262423f84df19c624940248ce707c21eb4148895a80db13142738ce3009a01b406f4213842625a412a83910b12176c1724255842625a41958703130a1bf44c485db0cea1424307890f135e214c3978ce71a862492109c4bb06561bf44c482870e0626142978aeb109a21443ef87e71b222d9410d890f06de02dc26282dd12b6116c2bd81830dca1adc2628589026e0a32107c855088906260e785f305ce083c109825503122cca195c6f70b12176c32486f5136a146c1088c1706650ca62ed848c863b0d444c34085810a020412942e985fa) (ReplayFast.packedGroup 6 0x146a07ac03909ad03ae1b485c701620aca074c5e71a860462071c9310192251a062c64f0cd502f603885be81730b3c44489f48123047c0574087859e14fc07582f6810710141c040819ae2153c608819a80ff1c040fe8701065d012e04181ac807b151407a402b82a6004a005c04b007a2d3c042800b00fe2bec6d18087058200ac48782d5152a02041558515088607bc0688a6f16ea163c1ca835306d900ae0058989010e14cc29a82c100fe368c4c2802b12722bec492804b02da261c01e887f01fa02444c08b75062e0342048c6af106e29c451d80e30376018c05c81711379021e025898700fe368c4c2800b131205b435788371476059a03fc03d0aa22d3c4ba804b130e002c4a5807f127226240b686af106a2a3c41b8a3b00f6021c07084c10d3211ac4d78b750781021e01e8551169e25d402589870016252c03f8939010e2624182816d0d5e20dc51d8c1701a22dd40af8980810f012c4c4898702da1abc41f87e7106a2a3c41b8a3b142a21fc4b482c1196a36440898107197a03a40fa855b01ce08b43ab806280ff252c0258987007a2d3c005898902da1abc41a8a8f12ea154403f89690582041c12580e10ade243a03fc98315ea24944a5804b130e00f4005898902da1abc41b8a3b00fe1c440438981167e09fc17f81af1886270417b40878b121a9c07d85d9012101fe0258987001626240b686af107a2ed437a8a430c962614309880c8057012c005898902da00f45a789750aa2261c5158afb01c200ac1208968801700f45a7800b12961c045aa812c801700f45a7808500160acc0c0851513b62d042eb854f0b1e02ba005c08700160b3c487818f050e07a449281dd00fe1b3c01e855110fe05444c2816b04de20f441f884114921f9c397862d19f60d1458a81430295002e0f4892503de0774025898700fe00f45a7808512ea154403d887f12722b2441b883d106a28545248a8f041e03144b4823302a2261413781f9036206ec0db89810b120fcc2dc85b506de17745b2800b12b614b41d080bc82a31bfc52140c58096261c0688b750d4e26042e481bb0dea1bfc254408783de012c4c3807f007a2d3c04289750aa20ab407081810a2a09044ed89690c5e22e424c407f807a2d3c15a807f1832249203fc04b130e0b14164894b0ace243a01ec04b130e01ec43f87510dee1bec32e8653110a26140b2807f12ea00f415582b3056a03840be80ef05ee312c48782ff069216444a58711031e0c8454289390d4e0ff4357846b106a20fc4208a8f14ce1cbc0438b1f018900f602589870df61d4432e88850ca626144c1864b03ba07a40f785c5124a153c099817d055a0ad435a883d176a29240a889391456252c406803d0c2226020a8c04b130e1bec329898503d224943a8865d110a07bc2a7817d055a0ad435a883d14922ed441b8a6d026617140ee81651306192c43f8ba3130200f44a588051312178c3098156807b35b45b68dc5089e00f4157895a809f0344027815083331a94068848303c617442eb85a503c106561678a5501ba2ce20c4c2f502f3062417e408185aa0c22015c339032a012c4c3816d124a00ac4ad803f053206bc142849480570b2c3a682d303720a7c07e82cb18d600ac1c38199095e0ae40e88587060e05e413e870b01021d9c1584199835e012c4c3816d038226020bcc2cb069606640bc82ac838309fc4c141b983420f0a0cac94b1796243a0b6c04b130e37fc49282c51296065418a81950096261c6ff89250592243c15a86cf054a08bc05b8969192a086c55b816c832b24e40258987057e249415d8afb129505b602586ad130d05ae02586af130d059e398898282bf2cfc4c141138a6e0aec2f786af081a333441b40fb8b121a9c113839104321774566815f093e162456585dd044e0e4410c8acd02be127c42a847f01a2044c1598a7501f5044e0898391043217742c48a9309d6237425c4113844e0e4410c85dd159a057c24f81130bba089c1c88acd02be2154068871f19ee2a620afc39101a2072c566415181a20c4a0a4c435027b193c08241378a462e22052c8370ee228ec3668523185a118c052412d8ac21bda084c51b042205fc11a84370565040636d800d0941003e563800e81ff0cfc0b58344803b0074010820080e701cc19b40ed87d2149c27f40cb86f612cc25a84210202153204fc5910b1e032c0a440619a8601842688493084a03fc381809f01da046c16e800d00961b2c237852f009a0aac18482ad03de111c5378c8b117222d435b842f109a21443ef87e7093a15d405b8183025103fe030809f0dea03b626882dd0de203b204fc06105ba1bec32e830880c301845a785cd00c3003402580611b960bfc0a8852f026e01845fb800d00961b2c369860f1b960bfc367805f02ce104c16d82f5172a2154084406190a21f9c09b811b001a012c29786cf07320184306809e80c304dc03085930a5e21443f3811b001a012c365846f108e1da427f8571085221343ef849b06b6100422e866102590186297811b10a21f9c030809f97ee05b2030c52f10a21f9c08d83990ae2113c2ba800d009611bc42687df093a1b2c42387690a0604f427f849b06b610041b7809f0fd6203c22d81950d2201840c780ff128a057c25f40619222188c6a1890300c2166a0cac00d009611bc3ef849b06de1fac6918d0d1212)) (q (ReplayFast.packedGroup 6 0x285c4a180c309860182010c6a10d3605b4023814301ea1554010893f127a0fac0c888370ee213fc0a8802a83231ad4023402182da011c0a1802103222ef43fb4021804224ec2c4804701ea147c49a86a701f6009449986ad07460a020c8c0f50aaa1a8434d827909fd008622980f50aaa1a8434f869b02da011c0a189310d5e20dc41e8a6d0ee22ed46328b530ce62f6c334819f04da10c427f830f00410626137826704da011c357883f0fce20dc5368b530b32067c0df877501a6061c2ab84050aea008629280208303116c513817507b6061c06981d90f3505fe2bd840902f714940bd417981d215ea0bac45b0af2326c0744061808e21ac49b847300c105b600a80a58e021bd437b844b14ba288c0bf888480c311d441b80a50c3e018204fc589013d054e0a981a481db1b34076416b89f61522009c4fb0025059e27d849082cb13ec1fd400b8a76002a00ec01d0325021e15d8626801b003404340ed88de03b20b0c359076d008601081c282bf11fc0cc415b88fe0b8209cc5890271055e28f8bfa82ab150c1274153949e04020a1cdff18e500c6018824c826700c417c412780620e72092c0311355047e018868e80eb00c403a411d806213c208cc03105e1044e018892c822300c444741098062254a080c031132903e6018899881ef00c44ce40db8062258a047c03109ed0146018897c809300c44b840478062250201cc031122d00d6018898e806700c42fe402b8a46250a00fca211109005600a8be7002a00340c48259043a2c2c00a800d0312096c0cd4015802a007c37a86f70302023a00fc031008e0bdc17f8015001a00e408e81ab0d4e00ac10a803501ee014400f899d131e0be449680db0daa192c42686fb101e11ec0198bef02b5007e0068015007200d4155804705ee0d2417f82b5023a06ac353802b042a038407b800b00a201ec08082cf11821bec024888501f21244012801f125e2554571888c8093192c32c8048820300c40068015007200d4155804705ee0d2408e81ab0d4e00ac0d182f101de0bca023c00d002a00e401a811d03561a9c0d1817d05e500ae015804705ed00ae57982d911821bdc37d864b056a003401a8ad3023a06ac10a81a301ee014417f802b01f2036c00f81090093049c024401f803e212206dc031133a2654371898e809301443578849106e265c2d184ac805700c4015404780622bcc16c88c10dee1bec006803515a604740d581a302fa00ae5c586590e21005615981e9056603dc00680470c8200540d3802b05fa05fc37d86770ded005601880f7008e19046bb860f055a0ad4006800b00a2153c620812b002a194c5218da305ea1a9c37d867b0cfa0d3417f8551046a11ec12982cf053a22b402488d504560ec416081eb0a061fdc3a187df14c621441ef86af0201011e01882ad056a0acc07b800d0016005413986a70352153c2e0858f0b9204cc05586fb139e10fc023812702222ecc2fb80db0d5e0a24030883681b700c4028899d132a263c4968941051e269c56f40479b4608c4343401580620ab40068c170a9e142c06880b306c6011c10f82f502a6005411a86fb0dee194c08940478062305c15682b5056603dc006800b00a201a40328015046a1bec32586530b8a047c08c8a95058213d402481251a0e036c023843a8233049c02881190a2d047e03282cf181e075208cc7ef028614a45a140f781ee0acc08c8c3105ea0bdc12c8c410126162435385b906c602ca08cc11901ee047c15682b30b8a1bd41a48110823f00c407b82b3023e04641568c1703e2221411a81130ded047e32e858905dd046607b811f182e046208fc0f717cd046632980190bb21bec2238235139d03de00681890232003408f825b0df6021407b84cf179d050e0188b5b132904b62c583630b71047e2a7821f00ca196a08cc00d023a087408c411d94ea00aa08dc2f701ba2e3208cc00d006a0aac08c86fb0dee00c432989db0e2205f452f4119830211ec28a851b168100ae17a802b05f9044e1a48710822300c41fa41098062267448c8955058e25fc006800b0d5e20d45478879073e194c2b44107926e25644a4892312f225ec0ae897681fb102c4b040f5801a002a074c18d04b9033e5198956819715e42ba851f1199024e0d1817480ef247403b894e810315c42ba845b0321017e28f89468063003401882db10422bcc15680398a9e196c0328153164d00c601c805f006202044db89c30f2a112c11a832313a22212040c03100be033c18c809302c202046aa8a4b0cb60ba2049c2f505ee055432d840e8103058419a405f807200c42fa805f010203dc1b28ab48103034404080af01260d9456e408181020bf202fc0390bea034407480cf14960ab416e837b01962fe425b86bb06ca1bdc37a81330a3500c60748030806b069c0bc8c3080632fdc01a800b00621b2c0678039182e16440f78a87175a0aac6aa8a0100be084415a82dd03121bdc044821503461ae417f8d330b6a007c5cf8061109e1e9c40e81a513c6090a074c0390dfa26dc4e1811d0cba0422030ca3b185900e607e803100c200e416080e901ea2fdc4b740f5823600e4119806112da002c365828f108e1da4281812b012a03d42a740e980c2033c4a3896d1a86248401c800b0d9604444b78035051e213c5da8dc501d2255a07ec5a701ea1bf437a89c3046a) (ReplayFast.packedGroup 6 0xdc1d880f5005e00fa020c3b115ea03d40b38151005e00dc01fc51f006e1ab441f87e7106a2a3c41b8771142a01ec092849d016e2264167803f029a01ec2a9866318ea21e45b18abb16c211dc4838187003d00fe4bd8663122900de1fc896e800f000c5a88af5002a183c07a8b7508d602fc0b380070dfe1c0401b80b9059e02ec55c82ad06c2276c53781350df60cb41b5812d0aa2315c026811d1a8a04a428e80b7007e1ab441b883f142a1f9c24e8058807f03e4028804901b60cf45b14037802a000c30780070e022d445ba80bf01ea059c235803704160e3c1b7836316422224056851d054a0ad401f810900720144024803116ca2a2c5b5403f8d5e20dc50a849b01c6242c3d28966806f0054001860f000e1c0437f8b5116ea02fc07a816708d6162457a8041006e03ac37d811f0aa223040ee82ad056a00fc357883f0fce3244023894512c224240c780ca808f00fc357883f14ce00043f38835151e20f45da8047122a2544310896e808f01ec1758b7d144e12f402f81870746019a01fc109022603e401c804901b600fc28f8b7d17262db201bc0030c1e00545ba858916a203d405f81670082001c38086ff08d62bd4325865f0cba22142e282ab05660ad40708037025a06bc14d86ef0a3a011c084811301f201442ac80da808f1abc41e8835107e29245478a670fce00040238abf00c2030402b896112b2154c0404057907e1f9c02b891d022a24aa02bc83f0fce20f4524846518ce015c124822912a2014c0c2406188e2243202bc83f14ce037a023c0e312162484067896e808302fc2d9836315a202c437783bd0559001e2c48b7516a2001c37b86f50b6617145f7402b8b22163c1678a6f145e027a011c1010c2603e2010c15b16e9000e0b68047028629440018021008e01ec07a893d02161b34351847516a224da00fc42b08ea0e0c3df87c30f621d7407380a30a06140436683ff07e1000e001893302da011c0a1893100f603d407d893508de00b428f86b5106e20d441f8a15151e1f9c24d801f0ae203cc49b887908f211dc2158022803f000c49980f308e5000e001860f01ea24f4023816d028624c443586af106e20f441f8a6314762ed43f38c2d1286007c64d809908b60f6c053401f808e05b449880f50006183c0a186af106e28ec6168943107e1f9c41e87cb176a24f403d8021024221ac2a885570aaa154c512893f08b61aa439b80c503e602840818733022a1f040208b16800703d4023816d0286015c49f8653000615442398a2512861abc41b8a3b018627343a885d90b12007a001c04702da050c4ef8057127e00ac07a893d008e05b40a1893100f621ac2ba818f018e250c3578061106e28ec00180c3098624d2063c0570133054449f402b81ea1474390802a80af24f4023816d028624c443580f508b61ad441e883f14c62ed43e587e70132326c13b8a2707b6147c0c3818f014e184430b806700e2015c32687350f7637140208384814f058c3268b048133011c35a883f0fce20f43e58bb508b621ac2ab85550aa60264354873703e6031439981030f82028408a817900820fa420883c706e20e92050c52102f502662aa8557008e1ad4420872f107e1f9c41e8bb5026e250c22d886b00ce15ec0bf87150689019e30b8615031a019c038813c80971ad441f87e7144e061c13b851d08b60f6c07a8c9b10821cbc41a8a8f107a2ed443c83a30076065c0eb82510cc900860b680470286064c07a80210056250c35a8a3d17a100860b680470286064401088368047147c023802d126e11cc2428663114a0e0c06387550f85008649e8193127e0084350816d008e050c49880f5142a1dc440c804b0b121a9c011860f0c2a185c04c80a1126603ec105893506de2c02050c04700f621ac22d82770d5a1474292851f107a20d441f88410dde01c449a8bb5151e1f9c39782ff004a05d407f81490ce102662c48193127e0084350816d008e050c43580f50aae11cc5d6850f126a0674016851f0d6a126c050883d06de2ed410589330f46116c1b9891b021e05040814023832624fc01086a10d3e1a6c0b68047028624c407a8099014e24d401686b5093620fc3f3802301da0fa41bc84730c0624cc3258cf480470dbc2c48593008e21ac0bc89330bba086414a8acd020a04ec2398022820b17742c483af0d66143a011c0a10d421a6c12584ff018e0fb43a987b90045029e2c48193127e05b4023814301f62eb4499847304ed02662c48193127e00840b68931008e21ac07a85210a4a147c49a80fb175a24cc23986ad14c6058a025c81914da24f449f869f0d36011c435893b18d21abc4e2859b107a20d441f836f176a2a3c3f380c50132147429085250a3e24d4025860b09fa060449981611a2a21e449b404b833e088c0254099808e1abc41e8bb5018a2104397883f0fce29b434f859b033e271440c87710d421a6c4358189020604143db8789014e066404c84ff0c16089410b40a78ee22854350869b014e02842d0850501330fa404c817988b605e43544189808e1abc420872f107e1f9c350869f0d3621ac0c38557162a15dc281818902de062a0ccc377072e09120c9c6a10d3605b40238143126203d40c88837107e1dc43f38193126a00b428f80a1072e005451285510496140c45286dc832705b40238143032220dc51d893d01ea))) (q (q (ReplayFast.packedGroup 6 0x3c003832701f2036c22d810910fa1b7c3708b7508fe03440188011022600bc0c1818f00720354097814f03de2802007cb51002600040a186af106a2a3c0028949001e2dd2009c0050002000c5ba80d1004a006456440118bbe01aa002c00508fe025407a80110202285c07c80350212004c068803d002e0004001801b075a059444281ef182e0aac28a80ef02fa29d437d86f7011204641b3884b108a170c37083d10419006e5a08b3d0c9617ac5ae8112803320d4547800a8027001423f8a1701a2000400180f500220444084803500a203e401880db000e040422d815d0226078c00980390032006c4008827193615e43cd8b050c9a03a200dc01b01e9006602e8af2802703d4011864b02be1bea008c00102861abc41a8a8f000a0094007c0d1001701ec07a8e0301c2305a002cb51000200140848027000a285c07c803502120004001809502021a9c2c8858f0a9e02bc52082b3022607740dd84f91745001600983b9142e000400180f50926050c3578837107a20fc5da87e7001e00644a4897b12ee29c4536808710f620644bc8b5f029a1b3465d80cd080a031400281b500220a0c00581f6800b25ec4bb887b14da01ec5eb897916be1a8c65d8121010611f40da8004803303d400c86cd0d361a5c00081430d5e20d45478003002611c40708837131629041568119125213ac1f3401980f600040a186af106a2a3c07a8475001e12f4001801308e2038441b8771077202543c1801904e6355a00cc0f50d4e305c2c7854f013604ac0918506801f00040a18a17000603d42a880530606154c2ab855512ee1abc41b8a7114da021c43d88410e5e20f45da8979029a0314039806d001d004e00080030026042400c80da804f000c15a82b700ea0aaa00cca1701f200d404a86a7020216442c7815d0a9e02bc03a82b2802703d400986cd129e009c00081430d5e20dc53880130d36307407a86cd12f2285c4c9801912bd009e00980f50d9a154c4bc40138002050c50b86af106a2a3c41b8a6d000603d4009894912a211c407082b303d201da009c0010286285c0098029110625744bb898d003303d4357883f0fce009c41a8a8f08e221e441e8bb5003100a60008a1702861abc41b8835151e004c41f87e7107a2ed43b8807b000603d404a86a70b22163c04d854f015e04ac05582b303d2041c23a887908e2009c5528d590806141c3c1851d06ba048c25b810d00320dbc0318993037a280a013c18d0a4a2aea00cc0f51936289c02583a3007605a403340138002050c50b830301ea154c4ac845b12ee1544007c6fb12f2192c046400b8a4a15d2000c321045e032407a800b050e004c00082a9035e003c28e81c704e62d445ab89110fba2532009c027001f03241498013045e00640e48293038e1474005800f050e1ad441f87e70052000413982a9035e2d5c488894d12ba04544c640298032009e0e385130d4d00663778b510526032400c80d10d4a0b940f78dd5006500663538097024d002e0848111001e040400380270a3a002c3ca86cd04420cc40d9822f022600e40c7829301f209bc5a88051006211d42ba80190ffe200c4048771176a1cbc28180c510ca05bc09f81de804f00a4190802705260324009c6eb0dde004c13a402f841215e2009c155175a13743228079009e08dc11e801303521bc412f847a804f0c8406d829301f200e408480c9006a2d44018859702260b3414b40238d9a0564582400f856a008c01785430052003c03786a716a2144c013808f096500be01182b5111208bc15282a301b201140e6800e804f0a9425b838d1111008e01180750619008e08482c30072035c15a8bd48027137423f84d509a60ea45fe815500262eb444481ab05e9004e26e847f09aa134c1d48bfd00ca03d469d80f100261a2200cc4ff0ffa15d2003c007006a1624307804d0046176465b807d0ca616cc00c8027087a011a013c0270d0e080c24f4023809a001c01a860f004603dc02b85890c1e16e402080f50d4e2d44017816700b6074c032823f02d61bba017c5890d4e183c03f802f006d015e07c858901ea015c2ee85af0d4e01645a884a702cd01662c486a708d6036c1b780f50a1e034402880490a3e126c50a87ff16c5015e02085890b6a10e4380858901ea1a9c02b81a1167a18e42e883a718be046202bc1d301a201a4032816b094501062c485df008204c40f489a10b660d7c1da83a680ab11a40b28426809b0a1c000404787962b5a020c58d180500fe06483210a6100de06884a70342071408c82aa805f03d42c486a701a2129c01e81a103461bbc15982fd064a03bc009402b86422e4452a80dd054a0aa4166867880530c841174011831a061c00840078b2604cc01580290b26194c0154001802a001c0a880010057040407c8611006900060038003002a183c0178001150e071c0b94001802a183c0018007005e01542498b5115ea054407a80d10d4e163c01581390a260ad435a8835107e2a3c53387e7006e053423a86b5107e299c00088410e5e1f9c41a8a8f106e1dc4068807b0d9e154c70180e1016a04ac01f83cf129e244c0a98cfb1b2e0c2c0a5403f8d9e1b3430886170c2a140c1218525029500de000807b132625ec4c689510606245423a88790c3a186c0c7830b015215e46068753017a0efc04e402f82a22d4457a8041150e) (ReplayFast.packedGroup 4 0x2d440288031137603e428f83ef02120e5c088805100622d8c6c08b610aea00e422c80e9028a044c0dd8201003a07e402180d31bae1cd41808070800f03e407a851f08de00d40848111142a29c40078007022e055c66f849b007203941bb8145022609bc0a387350eb21efc5a8804300a200c4100877d0f0a2a3c3f3839707de039c1c184be800b00340a180f5000200440058005129a1ad441b8835107e28543b88a8f0fce0e5c0098b5112ed00160058001001a05440a180030d5e20dc50a8a6d002203d4002805f12a201dc0a285bc800b03d43578837142a003c00389f9107e1f9c41a8a8f0ee229c45368017010e018c28f8117005a0e5c65e849b001205dc0098171033a32ec0028979083a244a00bca8f01ea0e5c5a8801312f5002e000800b12d500465a883b0801700040068143001605444b7400b8d5e20d4547896d1976076c5a881e912ce0254045800b0a9d003600880010642003417a82f7023600fc0ca80931076096404280910565004e28f849b093a01ec2a9887908e22d8433184770776007a008c00106420034015400f88de14ac561400788de0dfc69240058b362a8407e4001800a03ec00283270002001c007803d040d003e007858901ea1bbc542839300b60a8400b89d50342280402a400f8bbe0082003c0050bf6)) (q (ReplayFast.packedGroup 1 0x2d44001800d01ea00045ba809502ce0fcc2a780410166083c0964003800a04240068027000a0004006800302a203d402480350212001c3bf87a70ffe) (ReplayFast.packedGroup 0 0x15014a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223612 : (runProg 6 (evenMask 217) (s2223612,get4 s2223612 0) p2223612).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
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
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h44 h48 h52 h58 h64 h91 h93 h115 h117 h122 h127
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u29 := (R u93 Z1428 93)
  have u95 := (R u127 (R u93 (R u91 Z1573 91) 93) 127)
  have u112 := (R u48 Z2435 48)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u127 (R u121 (R u115 Z3036 115) 121) 127)
  have u125 := (R u127 (R u121 (R u93 Z3144 93) 121) 127)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u93 (R u91 Z1255 91) 93) 121)
  have good : Claims4 f s2223612 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3760,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z977 u52 52),(R u6 Z1912 6),Z2706⟩,⟨⟨(R u71 Z311 71),Z3922,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u57 Z1225 57),(R u121 Z2096 121),Z2903⟩,⟨⟨Z529,Z4012,Z529,Z529⟩,Z1492,Z2298,(R u127 Z3294 127)⟩,⟨⟨(R u71 Z730 71),Z4133,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1715,(R u57 Z2496 57),Z3510⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3823,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1057,(R u70 Z1949 70),Z2762⟩,⟨⟨(R u1 Z376 1),Z3946,(R u1 Z376 1),(R u1 Z376 1)⟩,(R Z1316 u89 89),(R (R Z2143 u44 44) u58 58),(R u57 Z2928 57)⟩,⟨⟨Z574,Z4037,Z574,Z574⟩,(R u93 Z1514 93),(R u48 Z2331 48),Z3324⟩,⟨(R u65 Z821 65),Z1748,(R (R Z2567 u52 52) u58 58),Z3609⟩⟩,⟨⟨⟨Z162,Z3864,Z162,Z162⟩,(R u70 Z1102 70),(R u71 Z1994 71),(R Z2800 u117 117)⟩,⟨⟨Z434,(R Z3970 u117 117),Z434,Z434⟩,Z1391,(R Z2193 u44 44),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u6 Z644 6),Z4060,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1610 u64 64),Z2365,Z3378⟩,⟨Z868,Z1812,(R u115 Z2624 115),Z3645⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3902,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1163,Z2043,Z2859⟩,⟨⟨Z474,Z3992,Z474,Z474⟩,Z1413,Z2253,Z3199⟩,⟨⟨(R u70 Z679 70),Z4109,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u65 Z1673 65),(R u127 Z2424 127),Z3433⟩,⟨(R u91 Z926 91),Z1849,(R u115 Z2678 115),Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3764,(R u65 Z22 65),(R u65 Z22 65)⟩,Z998,(R u6 Z1921 6),Z2724⟩,⟨⟨Z315,(R Z3930 u117 117),Z315,Z315⟩,Z1274,(R u121 Z2104 121),Z2909⟩,⟨⟨(R Z549 u44 44),Z4020,(R Z549 u44 44),(R Z549 u44 44)⟩,Z1497,Z2303,Z3301⟩,⟨⟨Z751,Z4138,Z751,Z751⟩,Z1722,(R u121 (R u115 Z2516 115) 121),Z3519⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3829,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u6 Z1073 6),(R u7 Z1962 7),Z2768⟩,⟨⟨(R u65 Z396 65),Z3954,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1320 u89 89) u122 122),Z2150,(R u57 Z3002 57)⟩,⟨⟨Z579,(R Z4043 u117 117),Z579,Z579⟩,Z1519,Z2335,Z3333⟩,⟨(R u65 Z834 65),Z1774,Z2577,Z3616⟩⟩,⟨⟨⟨Z188,Z3874,Z188,Z188⟩,(R u7 Z1116 7),(R u71 Z2003 71),(R Z2804 u117 117)⟩,⟨⟨Z446,Z3974,Z446,Z446⟩,Z1395,Z2201,(R u57 Z3110 57)⟩,⟨⟨(R u6 Z651 6),Z4092,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1626,(R Z2377 u112 112),Z3385⟩,⟨Z878,(R (R Z1825 u44 44) u52 52),(R u115 Z2633 115),Z3654⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3906,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1174,(R Z2062 u112 112),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R Z500 u27 27),Z3996,(R Z500 u27 27),(R Z500 u27 27)⟩,Z1417,Z2263,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u7 Z691 7),Z4114,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u65 Z1681 65),(R u48 Z2437 48),Z3439⟩,⟨(R u115 (R u91 Z933 91) 115),Z1860,(R u115 Z2682 115),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3780,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1002,Z1926,Z2754⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3934,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1291 u58 58),Z2112,(R u57 Z2920 57)⟩,⟨⟨(R Z553 u44 44),Z4025,(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1505 u29 29),Z2317,(R Z3316 u112 112)⟩,⟨⟨Z760,Z4151,Z760,Z760⟩,Z1733,(R u121 (R u115 Z2529 115) 121),Z3564⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3835,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1086 70),(R u7 Z1974 7),Z2778⟩,⟨⟨(R u65 Z409 65),Z3958,(R u65 Z409 65),(R u65 Z409 65)⟩,(R (R (R u91 Z1373 91) u95 95) u123 123),(R Z2164 u122 122),(R (R (R Z3075 u44 44) u58 58) u64 64)⟩,⟨⟨(R u93 Z616 93),Z4050,(R u93 Z616 93),(R u93 Z616 93)⟩,Z1525,(R u48 Z2342 48),Z3341⟩,⟨Z847,(R u115 Z1784 115),Z2586,Z3620⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3878,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u7 Z1130 7),(R u48 Z2016 48),(R (R Z2832 u51 51) u63 63)⟩,⟨⟨Z457,Z3980,Z457,Z457⟩,(R u91 Z1405 91),Z2214,Z3178⟩,⟨⟨(R u70 Z664 70),Z4098,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1637 u95 95),Z2382,Z3415⟩,⟨Z889,Z1829,(R (R u115 Z2642 115) u123 123),Z3661⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3914,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1193,(R u57 Z2072 57),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z507,Z4002,Z507,Z507⟩,Z1427,(R Z2270 u112 112),(R u127 Z3245 127)⟩,⟨⟨(R u7 Z703 7),Z4120,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1694,(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3454⟩,⟨(R u115 (R u91 Z942 91) 115),(R Z1875 u5 5),Z2687,Z3724⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3803,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u93 Z1032 93),(R u70 Z1941 70),Z2758⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3942,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1295 u58 58),Z2135,(R u57 Z2924 57)⟩,⟨⟨Z561,Z4030,Z561,Z561⟩,(R u93 Z1510 93),(R Z2327 u125 125),Z3320⟩,⟨⟨(R Z787 u112 112),Z4162,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1743,(R (R Z2562 u52 52) u58 58),Z3570⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3860,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1095 70),Z1979,Z2793⟩,⟨⟨Z424,Z3962,Z424,Z424⟩,Z1387,(R Z2169 u122 122),Z3096⟩,⟨⟨(R Z628 u69 69),Z4054,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1587,Z2360,Z3372⟩,⟨Z858,Z1799,(R Z2592 u122 122),Z3637⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3897,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1148 71),(R u48 Z2025 48),(R u127 Z2840 127)⟩,⟨⟨Z466,Z3984,Z466,Z466⟩,(R u91 Z1409 91),(R Z2221 u123 123),(R Z3182 u64 64)⟩,⟨⟨(R u70 Z673 70),Z4103,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u1 Z1644 1),(R u48 Z2387 48),Z3424⟩,⟨Z896,Z1840,(R u115 Z2674 115),Z3690⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3918,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1204,(R u57 Z2080 57),Z2890⟩,⟨⟨(R u91 Z519 91),Z4008,(R u91 Z519 91),(R u91 Z519 91)⟩,(R (R (R u93 Z1478 93) u95 95) u125 125),(R Z2275 u112 112),(R u127 (R (R Z3261 u95 95) u125 125) 127)⟩,⟨⟨(R u71 Z717 71),(R Z4127 u117 117),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1704,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3500⟩,⟨(R Z973 u52 52),(R (R Z1901 u69 69) u117 117),Z2691,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3761,(R u1 Z16 1),(R u1 Z16 1)⟩,Z978,(R u6 Z1914 6),Z2721⟩,⟨⟨(R u71 Z312 71),Z3925,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u57 Z1226 57),(R u121 Z2098 121),Z2906⟩,⟨⟨Z532,Z4015,Z532,Z532⟩,Z1493,Z2299,(R u127 Z3295 127)⟩,⟨⟨Z739,(R Z4135 u117 117),Z739,Z739⟩,Z1716,(R u57 Z2497 57),Z3512⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3825,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u6 Z1063 6),(R u70 Z1950 70),Z2764⟩,⟨⟨(R u1 Z379 1),Z3947,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R Z1317 u89 89) u122 122),Z2145,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z575,Z4038,Z575,Z575⟩,(R u93 Z1516 93),(R u48 Z2332 48),Z3327⟩,⟨(R u65 Z824 65),Z1751,Z2568,Z3611⟩⟩,⟨⟨⟨Z163,Z3866,Z163,Z163⟩,(R u70 Z1103 70),(R u71 Z1999 71),(R Z2801 u117 117)⟩,⟨⟨Z437,Z3971,Z437,Z437⟩,Z1392,(R Z2194 u44 44),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u6 Z647 6),Z4061,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1612 u64 64),Z2372,Z3380⟩,⟨Z873,(R (R Z1820 u44 44) u52 52),(R u115 Z2626 115),Z3651⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3903,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1168,Z2049,Z2862⟩,⟨⟨Z478,Z3993,Z478,Z478⟩,Z1414,Z2257,Z3200⟩,⟨⟨Z682,Z4110,Z682,Z682⟩,(R u65 Z1675 65),(R u127 Z2425 127),Z3434⟩,⟨(R u115 Z928 115),Z1850,(R u115 Z2679 115),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3775,(R u65 Z23 65),(R u65 Z23 65)⟩,Z999,(R u6 Z1923 6),Z2725⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3931,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1275,(R u121 Z2106 121),Z2910⟩,⟨⟨(R Z550 u44 44),Z4021,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1499,Z2306,Z3303⟩,⟨⟨(R u48 Z752 48),(R Z4148 u117 117),(R u48 Z752 48),(R u48 Z752 48)⟩,Z1727,(R u121 Z2522 121),Z3524⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3830,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u6 Z1074 6),(R u7 Z1965 7),Z2770⟩,⟨⟨(R u65 Z399 65),Z3955,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R (R u91 (R Z1370 u89 89) 91) u95 95) u123 123),Z2156,Z3052⟩,⟨⟨Z580,Z4044,Z580,Z580⟩,Z1520,Z2336,Z3335⟩,⟨(R u65 Z837 65),(R u115 Z1775 115),Z2579,Z3617⟩⟩,⟨⟨⟨Z189,Z3875,Z189,Z189⟩,(R u7 Z1118 7),(R u71 Z2004 71),Z2806⟩,⟨⟨Z450,Z3975,Z450,Z450⟩,(R u91 Z1402 91),Z2203,(R u57 Z3111 57)⟩,⟨⟨(R u6 Z653 6),Z4093,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1634 u95 95),(R Z2378 u112 112),Z3388⟩,⟨Z880,Z1826,(R u115 Z2636 115),Z3656⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3907,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1176,Z2064,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u91 Z503 91),Z3997,(R u91 Z503 91),(R u91 Z503 91)⟩,Z1419,Z2264,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u7 Z694 7),Z4116,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u65 Z1684 65),(R u48 Z2439 48),Z3441⟩,⟨(R u91 Z935 91),Z1866,(R u115 Z2683 115),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3782,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1003,(R u70 Z1935 70),Z2755⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3935,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1292 u58 58),Z2117,(R u57 Z2921 57)⟩,⟨⟨Z556,(R Z4027 u117 117),Z556,Z556⟩,(R Z1506 u29 29),(R Z2323 u125 125),Z3317⟩,⟨⟨Z768,(R Z4158 u117 117),Z768,Z768⟩,Z1736,Z2541,Z3566⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3854,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1089 70),(R u7 Z1976 7),Z2790⟩,⟨⟨(R u65 Z412 65),Z3959,(R u65 Z412 65),(R u65 Z412 65)⟩,(R (R (R u91 (R Z1374 u89 89) 91) u95 95) u123 123),(R Z2166 u122 122),(R (R (R Z3076 u44 44) u52 52) u58 58)⟩,⟨⟨(R u93 Z618 93),Z4051,(R u93 Z618 93),(R u93 Z618 93)⟩,Z1526,(R u48 Z2343 48),Z3351⟩,⟨Z849,(R u115 Z1786 115),(R Z2588 u122 122),Z3632⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3879,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1139 71),(R u48 Z2019 48),(R u127 (R u115 Z2837 115) 127)⟩,⟨⟨Z459,Z3981,Z459,Z459⟩,(R u91 Z1406 91),(R Z2217 u123 123),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u70 Z667 70),Z4099,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1638 u95 95),(R u48 Z2383 48),Z3417⟩,⟨Z892,Z1830,(R (R u115 Z2644 115) u123 123),Z3663⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3915,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1194,(R u57 Z2074 57),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u91 Z510 91),(R Z4005 u117 117),(R u91 Z510 91),(R u91 Z510 91)⟩,(R u93 Z1462 93),(R Z2271 u112 112),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩,⟨⟨(R u7 Z704 7),Z4121,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1695,(R u48 (R Z2457 u44 44) 48),Z3472⟩,⟨Z951,Z1880,Z2688,Z3733⟩⟩⟩,⟨⟨⟨⟨Z35,Z3805,Z35,Z35⟩,(R u93 Z1035 93),(R u70 Z1944 70),Z2759⟩,⟨⟨Z368,Z3943,Z368,Z368⟩,Z1306,(R (R Z2138 u44 44) u58 58),(R u57 Z2925 57)⟩,⟨⟨Z562,Z4032,Z562,Z562⟩,(R u93 Z1511 93),(R Z2328 u125 125),Z3321⟩,⟨⟨(R Z789 u112 112),Z4163,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1744,(R (R Z2563 u52 52) u58 58),Z3598⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3861,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1097 70),(R u71 Z1988 71),Z2794⟩,⟨⟨Z425,Z3965,Z425,Z425⟩,Z1388,Z2170,Z3097⟩,⟨⟨Z633,Z4056,Z633,Z633⟩,Z1598,Z2361,Z3373⟩,⟨Z860,Z1800,(R Z2593 u122 122),Z3641⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3898,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1152 71),(R u48 Z2028 48),(R u127 Z2841 127)⟩,⟨⟨Z468,Z3989,Z468,Z468⟩,(R u91 Z1410 91),(R Z2222 u123 123),(R Z3183 u58 58)⟩,⟨⟨(R u70 Z674 70),Z4104,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u1 Z1647 1),(R u48 Z2389 48),Z3425⟩,⟨Z897,Z1846,(R u115 Z2675 115),Z3707⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3919,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1210,(R u57 Z2081 57),Z2896⟩,⟨⟨Z522,Z4009,Z522,Z522⟩,(R (R u93 (R Z1479 u89 89) 93) u125 125),Z2276,(R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127)⟩,⟨⟨(R u71 Z721 71),Z4128,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1705,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3501⟩,⟨(R Z974 u52 52),(R (R Z1904 u69 69) u117 117),Z2693,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3762,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z979,(R u6 Z1918 6),Z2722⟩,⟨⟨(R u71 Z313 71),Z3926,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R Z1237 u27 27) u29 29),(R u121 Z2100 121),Z2907⟩,⟨⟨Z533,Z4016,Z533,Z533⟩,Z1494,Z2301,(R u127 Z3297 127)⟩,⟨⟨(R u48 Z746 48),Z4136,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1718,(R u57 Z2505 57),Z3514⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3827,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u6 Z1069 6),(R u70 Z1951 70),Z2765⟩,⟨⟨(R u1 Z382 1),Z3948,(R u1 Z382 1),(R u1 Z382 1)⟩,(R (R Z1318 u89 89) u122 122),Z2147,(R u121 Z2942 121)⟩,⟨⟨Z577,Z4039,Z577,Z577⟩,(R u93 Z1517 93),(R u48 Z2333 48),Z3328⟩,⟨(R u65 Z828 65),(R Z1769 u51 51),Z2570,Z3613⟩⟩,⟨⟨⟨Z164,Z3868,Z164,Z164⟩,Z1110,(R u71 Z2000 71),(R Z2802 u117 117)⟩,⟨⟨Z440,Z3972,Z440,Z440⟩,Z1393,(R Z2195 u44 44),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u6 Z648 6),Z4090,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1613 u64 64),Z2374,Z3382⟩,⟨Z875,(R (R Z1823 u44 44) u52 52),(R u115 Z2627 115),Z3652⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3904,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1170,(R Z2059 u112 112),Z2863⟩,⟨⟨Z481,Z3994,Z481,Z481⟩,Z1415,Z2258,Z3204⟩,⟨⟨Z686,Z4111,Z686,Z686⟩,(R u65 Z1676 65),(R u127 Z2427 127),Z3436⟩,⟨(R u91 Z929 91),Z1851,(R u115 Z2680 115),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3776,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1000,(R u6 Z1924 6),Z2726⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3932,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1277,(R u121 Z2107 121),Z2911⟩,⟨⟨(R Z551 u44 44),Z4022,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1500,Z2309,Z3305⟩,⟨⟨(R u48 Z755 48),Z4149,(R u48 Z755 48),(R u48 Z755 48)⟩,Z1730,(R u121 Z2523 121),Z3553⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3831,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u6 Z1076 6),(R u7 Z1967 7),Z2771⟩,⟨⟨(R u65 Z403 65),Z3956,(R u65 Z403 65),(R u65 Z403 65)⟩,(R (R (R u91 (R Z1371 u89 89) 91) u95 95) u123 123),Z2158,(R (R (R (R Z3073 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R (R Z601 u5 5) u29 29),Z4045,(R (R Z601 u5 5) u29 29),(R (R Z601 u5 5) u29 29)⟩,Z1522,(R u48 Z2340 48),Z3337⟩,⟨(R Z840 u89 89),(R u115 Z1778 115),Z2580,Z3618⟩⟩,⟨⟨⟨Z190,Z3876,Z190,Z190⟩,(R u7 Z1120 7),Z2005,Z2809⟩,⟨⟨Z451,Z3976,Z451,Z451⟩,(R u91 Z1403 91),Z2207,(R u57 Z3122 57)⟩,⟨⟨Z656,Z4095,Z656,Z656⟩,(R Z1635 u95 95),(R Z2379 u112 112),Z3390⟩,⟨Z882,Z1827,(R u115 Z2639 115),Z3658⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3908,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1178,(R u57 Z2067 57),(R Z2882 u52 52)⟩,⟨⟨Z504,Z3998,Z504,Z504⟩,Z1420,Z2265,(R Z3208 u125 125)⟩,⟨⟨(R u7 Z697 7),(R Z4118 u117 117),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1687,(R u48 Z2444 48),Z3443⟩,⟨(R u115 Z937 115),Z1869,Z2684,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3783,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1004,(R u70 Z1938 70),Z2756⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3936,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1293 u58 58),Z2122,(R u57 Z2922 57)⟩,⟨⟨Z557,Z4028,Z557,Z557⟩,(R u93 Z1508 93),(R Z2325 u125 125),Z3318⟩,⟨⟨Z771,(R Z4159 u117 117),Z771,Z771⟩,Z1741,Z2547,Z3568⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3858,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1091 70),(R u7 Z1977 7),Z2791⟩,⟨⟨(R Z417 u89 89),Z3960,(R Z417 u89 89),(R Z417 u89 89)⟩,Z1375,(R Z2167 u122 122),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u93 Z622 93),Z4052,(R u93 Z622 93),(R u93 Z622 93)⟩,Z1533,(R u48 Z2345 48),Z3352⟩,⟨Z854,(R u115 Z1789 115),(R Z2589 u122 122),Z3633⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3881,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u71 Z1142 71),(R u48 Z2022 48),(R u115 Z2838 115)⟩,⟨⟨Z460,Z3982,Z460,Z460⟩,(R u91 Z1407 91),(R Z2219 u123 123),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u70 Z668 70),Z4100,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1639,(R u48 Z2384 48),Z3420⟩,⟨Z894,Z1832,(R (R u115 Z2645 115) u123 123),Z3677⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3916,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1198,(R u57 Z2076 57),Z2886⟩,⟨⟨(R u91 Z512 91),(R Z4006 u117 117),(R u91 Z512 91),(R u91 Z512 91)⟩,(R (R (R u93 (R Z1476 u89 89) 93) u95 95) u125 125),(R Z2272 u112 112),(R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127)⟩,⟨⟨(R u7 Z706 7),Z4123,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1696,(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3488⟩,⟨Z963,Z1883,Z2689,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3806,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u93 Z1041 93),(R u70 Z1946 70),Z2760⟩,⟨⟨(R u1 Z370 1),Z3944,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1307,(R (R Z2140 u44 44) u58 58),(R u57 Z2926 57)⟩,⟨⟨Z563,Z4035,Z563,Z563⟩,(R u93 Z1512 93),Z2329,Z3322⟩,⟨⟨Z792,Z4165,Z792,Z792⟩,Z1745,(R (R Z2565 u52 52) u58 58),Z3602⟩⟩,⟨⟨⟨Z141,Z3862,Z141,Z141⟩,(R u70 Z1099 70),(R u71 Z1991 71),Z2796⟩,⟨⟨Z431,Z3966,Z431,Z431⟩,Z1389,(R Z2191 u44 44),Z3098⟩,⟨⟨(R u6 Z638 6),(R Z4058 u117 117),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1604,Z2362,Z3375⟩,⟨Z863,Z1803,(R u115 Z2621 115),Z3642⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3900,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1155 71),Z2034,(R u127 (R u115 Z2849 115) 127)⟩,⟨⟨Z469,Z3990,Z469,Z469⟩,(R u91 Z1411 91),Z2251,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u70 Z676 70),Z4106,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u1 Z1653 1),(R u127 Z2420 127),Z3430⟩,⟨Z898,Z1847,(R u115 Z2676 115),Z3708⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3920,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1212,(R u57 Z2083 57),Z2900⟩,⟨⟨Z527,Z4010,Z527,Z527⟩,(R (R (R u93 (R Z1480 u89 89) 93) u95 95) u125 125),Z2278,(R u127 Z3291 127)⟩,⟨⟨(R u71 Z723 71),Z4129,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1707,Z2488,Z3508⟩,⟨(R Z975 u52 52),Z1905,Z2699,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R u65 Z21 65),(R u65 Z21 65)⟩,Z982,(R u6 Z1920 6),Z2723⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z3929 u117 117),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1269,(R u121 Z2102 121),Z2908⟩,⟨⟨Z539,Z4019,Z539,Z539⟩,Z1496,Z2302,(R u127 Z3299 127)⟩,⟨⟨(R u48 Z749 48),Z4137,(R u48 Z749 48),(R u48 Z749 48)⟩,Z1721,(R u57 Z2506 57),Z3515⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3828,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u6 Z1071 6),Z1952,Z2766⟩,⟨⟨(R u1 Z385 1),Z3953,(R u1 Z385 1),(R u1 Z385 1)⟩,(R (R Z1319 u89 89) u122 122),Z2148,(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z578,Z4041,Z578,Z578⟩,Z1518,Z2334,Z3331⟩,⟨(R u65 Z830 65),(R Z1772 u51 51),Z2573,Z3615⟩⟩,⟨⟨⟨Z187,Z3873,Z187,Z187⟩,(R u7 Z1113 7),(R u71 Z2002 71),(R Z2803 u117 117)⟩,⟨⟨Z442,Z3973,Z442,Z442⟩,Z1394,Z2198,(R Z3103 u123 123)⟩,⟨⟨(R u6 Z650 6),Z4091,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1624,(R Z2376 u112 112),Z3384⟩,⟨Z876,(R (R Z1824 u44 44) u52 52),(R u115 Z2630 115),Z3653⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3905,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1172,(R Z2061 u112 112),Z2869⟩,⟨⟨(R Z495 u27 27),Z3995,(R Z495 u27 27),(R Z495 u27 27)⟩,Z1416,Z2259,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u7 Z688 7),Z4113,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u65 Z1679 65),(R Z2430 u112 112),Z3437⟩,⟨(R u115 Z931 115),Z1852,(R u115 Z2681 115),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3778,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1001,(R u6 Z1925 6),Z2753⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3933,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1286,(R u121 Z2109 121),(R u57 Z2919 57)⟩,⟨⟨(R Z552 u44 44),Z4023,(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1502 u29 29),Z2315,Z3308⟩,⟨⟨(R u48 Z758 48),Z4150,(R u48 Z758 48),(R u48 Z758 48)⟩,Z1731,(R u121 (R u115 Z2528 115) 121),Z3559⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3832,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1077 6),(R u7 Z1971 7),Z2776⟩,⟨⟨(R u65 Z405 65),Z3957,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),Z2161,(R (R (R Z3074 u52 52) u58 58) u64 64)⟩,⟨⟨(R u93 Z609 93),Z4046,(R u93 Z609 93),(R u93 Z609 93)⟩,Z1523,(R u48 Z2341 48),Z3339⟩,⟨Z845,(R u115 Z1780 115),Z2583,Z3619⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3877,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u7 Z1127 7),Z2011,Z2810⟩,⟨⟨Z453,Z3979,Z453,Z453⟩,(R u91 Z1404 91),Z2209,Z3158⟩,⟨⟨(R u70 Z661 70),(R Z4097 u117 117),(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1636 u95 95),(R Z2381 u112 112),Z3412⟩,⟨Z886,Z1828,(R (R u115 Z2641 115) u123 123),Z3660⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3913,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1181,(R u57 Z2070 57),(R Z2883 u64 64)⟩,⟨⟨(R u91 Z506 91),Z4001,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1421,Z2269,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u7 Z700 7),Z4119,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1693,(R u48 Z2450 48),Z3445⟩,⟨(R u115 (R u91 Z939 91) 115),(R Z1874 u5 5),Z2685,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3801,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z1025 u5 5) u29 29),(R u70 Z1940 70),Z2757⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3940,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1294 u58 58),Z2124,(R u57 Z2923 57)⟩,⟨⟨Z560,Z4029,Z560,Z560⟩,(R u93 Z1509 93),(R Z2326 u125 125),Z3319⟩,⟨⟨Z777,(R Z4160 u117 117),Z777,Z777⟩,Z1742,Z2560,Z3569⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3859,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1093 70),(R u7 Z1978 7),Z2792⟩,⟨⟨Z421,Z3961,Z421,Z421⟩,Z1386,(R Z2168 u122 122),Z3095⟩,⟨⟨(R u93 Z625 93),Z4053,(R u93 Z625 93),(R u93 Z625 93)⟩,(R (R (R Z1560 u27 27) u29 29) u63 63),Z2346,Z3353⟩,⟨Z856,Z1794,(R Z2591 u122 122),Z3635⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3895,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1146 71),Z2023,(R u115 Z2839 115)⟩,⟨⟨Z463,Z3983,Z463,Z463⟩,(R u91 Z1408 91),(R Z2220 u123 123),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u70 Z670 70),Z4102,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1640,(R u48 Z2386 48),Z3422⟩,⟨Z895,Z1839,(R (R u115 Z2646 115) u123 123),Z3683⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3917,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1200,(R u57 Z2078 57),Z2887⟩,⟨⟨(R u91 Z516 91),Z4007,(R u91 Z516 91),(R u91 Z516 91)⟩,(R (R (R u93 (R Z1477 u89 89) 93) u95 95) u125 125),(R Z2274 u112 112),(R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127)⟩,⟨⟨(R u71 Z714 71),Z4125,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1701,(R (R u48 Z2459 48) u64 64),Z3491⟩,⟨Z972,Z1889,Z2690,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3817,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R (R Z1053 u69 69) u117 117),(R u70 Z1947 70),Z2761⟩,⟨⟨(R u1 Z373 1),Z3945,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1312,(R (R Z2141 u44 44) u58 58),(R u57 Z2927 57)⟩,⟨⟨Z568,Z4036,Z568,Z568⟩,(R u93 Z1513 93),(R u48 Z2330 48),Z3323⟩,⟨(R u1 Z800 1),Z1746,(R Z2566 u58 58),Z3606⟩⟩,⟨⟨⟨Z161,Z3863,Z161,Z161⟩,(R u70 Z1100 70),(R u71 Z1993 71),Z2797⟩,⟨⟨Z433,(R Z3969 u117 117),Z433,Z433⟩,Z1390,(R Z2192 u44 44),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u6 Z641 6),Z4059,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1609 u64 64),Z2363,Z3376⟩,⟨Z866,Z1806,(R u115 Z2623 115),Z3644⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3901,(R u70 Z274 70),(R u70 Z274 70)⟩,(R Z1158 u95 95),Z2038,(R u127 (R u115 Z2850 115) 127)⟩,⟨⟨Z472,Z3991,Z472,Z472⟩,Z1412,Z2252,Z3198⟩,⟨⟨(R u70 Z677 70),(R Z4108 u117 117),(R u70 Z677 70),(R u70 Z677 70)⟩,(R u65 Z1670 65),(R u127 Z2422 127),Z3432⟩,⟨(R (R Z923 u27 27) u51 51),Z1848,(R u115 Z2677 115),Z3710⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3921,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1213,(R u121 Z2093 121),Z2902⟩,⟨⟨Z528,Z4011,Z528,Z528⟩,Z1481,Z2297,(R u127 Z3292 127)⟩,⟨⟨(R u71 Z727 71),Z4130,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1710,(R u57 Z2493 57),Z3509⟩,⟨(R Z976 u52 52),(R u6 Z1909 6),Z2703,Z3759⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223612 ok2223612)
