import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1822003 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 9372026984762366017710) (lf 286739) (lf 286739)) (node (lf 1384489) (lf 3228003) (lf 1384489) (lf 1384489)) (lf 125907571876035) (lf 68725718556701)) (node (node (lf 954862087250813074) (lf 8523833451) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 11879686315) (lf 128653061865496) (lf 11879686315) (lf 11879686315)) (lf 7969930299079227113608) (lf 70925010329633)) (node (node (lf 120409073901723) (lf 3162383) (lf 120409073901723) (lf 120409073901723)) (node (lf 93091568025196665124454420) (lf 1884262) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 8781650092566125297862) (lf 130857454854342)) (node (node (lf 1335331) (lf 3522871) (lf 1335331) (lf 1335331)) (lf 68723570810925) (lf 14967038151) (lf 68727060930661))) (node (node (node (lf 630813) (lf 111225898279995991998988336) (lf 630813) (lf 630813)) (node (lf 128104447402149) (lf 3441003) (lf 128104447402149) (lf 128104447402149)) (lf 56630687883331) (lf 9298167940976811344076)) (node (node (lf 118208171548823) (lf 139104127525053) (lf 118208171548823) (lf 118208171548823)) (node (lf 3154468903) (lf 131952670539816) (lf 3154468903) (lf 3154468903)) (lf 129206509461699) (lf 8302034753247350751392)) (node (node (lf 6241624093) (lf 3326231) (lf 6241624093) (lf 6241624093)) (node (lf 105015777091751) (lf 119860995244116) (lf 105015777091751) (lf 105015777091751)) (lf 132506252353743) (lf 132506789404901)) (node (node (lf 55528088969251) (lf 3211591) (lf 55528088969251) (lf 55528088969251)) (lf 1564735) (lf 12691792317210438467608) (lf 139104127639725))) (node (node (node (lf 1543675923) (lf 1007733) (lf 1543675923) (lf 1543675923)) (node (lf 32438747504683) (lf 3506547) (lf 32438747504683) (lf 32438747504683)) (lf 1035945575462789314) (lf 52232909938767)) (node (node (lf 84628054252196339615170568) (lf 115457101795695841518534718) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 16040583343) (lf 139650057355316) (lf 16040583343) (lf 16040583343)) (lf 13758980293) (lf 59930162520133)) (node (node (lf 4228128799) (lf 3522851) (lf 4228128799) (lf 4228128799)) (node (lf 12416639145) (lf 123159932829786) (lf 12416639145) (lf 12416639145)) (lf 1761427) (lf 16175145129)) (node (node (lf 125905692598437) (lf 3244369) (lf 125905692598437) (lf 125905692598437)) (lf 140200551833759) (lf 52233044189259) (lf 69826572574827))) (node (node (node (lf 29139004465171) (lf 8523800679) (lf 29139004465171) (lf 29139004465171)) (node (lf 129205167055019) (lf 3441023) (lf 129205167055019) (lf 129205167055019)) (lf 119310502125765) (lf 140202833862815)) (node (node (lf 1269787) (lf 3260675) (lf 1269787) (lf 1269787)) (node (lf 3557187619) (lf 116560715481146) (lf 3557187619) (lf 3557187619)) (lf 6375989323) (lf 129757741613220)) (node (node (lf 14966579351) (lf 3522863) (lf 14966579351) (lf 14966579351)) (node (lf 94905178115550791936065562) (lf 138553766936676) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 121510599237829) (lf 131407411765419)) (node (node (lf 10847144912193109418018) (lf 3391835) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 13624729795) (lf 1810525) (lf 140203907735787)))) (node (node (node (node (lf 1597587) (lf 9372022478413690945710) (lf 1597587) (lf 1597587)) (node (lf 31339370061861) (lf 3424613) (lf 31339370061861) (lf 31339370061861)) (lf 125908377215173) (lf 139103322218715)) (node (node (lf 30238247673875) (lf 8255266875) (lf 30238247673875) (lf 30238247673875)) (node (lf 11879686309) (lf 98967321215016) (lf 11879686309) (lf 11879686309)) (lf 8560262142083443753096) (lf 106390194929471084095537184)) (node (node (lf 981886983818403986) (lf 3293455) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 101716973625493) (lf 2080894) (lf 101716973625493) (lf 101716973625493)) (lf 62128917192783) (lf 130857387475110)) (node (node (lf 6644080675) (lf 3522875) (lf 6644080675) (lf 6644080675)) (lf 103916399665325) (lf 999917878962077846) (lf 68727060930605))) (node (node (node (lf 1679517) (lf 132507192107217) (lf 1679517) (lf 1679517)) (node (lf 128104447402121) (lf 3309935) (lf 128104447402121) (lf 128104447402121)) (lf 12027736550504854511682) (lf 9298154428528259072156)) (node (node (lf 118209782210711) (lf 139104060407996) (lf 118209782210711) (lf 118209782210711)) (node (lf 7449468967) (lf 102266661453876) (lf 7449468967) (lf 7449468967)) (lf 1053955576194228418) (lf 1013430876934635680)) (node (node (lf 12684861595) (lf 3490073) (lf 12684861595) (lf 12684861595)) (node (lf 104465954168998) (lf 128657088397396) (lf 104465954168998) (lf 104465954168998)) (lf 132506252353737) (lf 16175145191)) (node (node (lf 55528357437477) (lf 3408201) (lf 55528357437477) (lf 55528357437477)) (lf 69823216705583) (lf 14564384969) (lf 139104396091597))) (node (node (node (lf 3422740499) (lf 974947) (lf 3422740499) (lf 3422740499)) (node (lf 58827026554915) (lf 3187075) (lf 58827026554915) (lf 58827026554915)) (lf 48933166964805) (lf 69825364451359)) (node (node (lf 101715631349911) (lf 17114579134) (lf 101715631349911) (lf 101715631349911)) (node (lf 62125695688745) (lf 116560447045686) (lf 62125695688745) (lf 62125695688745)) (lf 14832771277) (lf 107598678076773038304280612)) (node (node (lf 6375596059) (lf 3211559) (lf 6375596059) (lf 6375596059)) (node (lf 12416622745) (lf 131956025983066) (lf 12416622745) (lf 12416622745)) (lf 1744981) (lf 61030211084387)) (node (node (lf 1026915284316102818) (lf 3424597) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 1144019321196232862) (lf 104576584825608357357895706) (lf 62129856897103))) (node (node (node (lf 46731190542357) (lf 7986798647) (lf 46731190542357) (lf 46731190542357)) (node (lf 1053944579064430763) (lf 92369177608216) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 128107132035271) (lf 140202699612367)) (node (node (lf 50031738724379) (lf 3449251) (lf 50031738724379) (lf 50031738724379)) (node (lf 3691405331) (lf 125356808634426) (lf 3691405331) (lf 3691405331)) (lf 7449862223) (lf 61029942616135)) (node (node (lf 53328528793625) (lf 3277107) (lf 53328528793625) (lf 53328528793625)) (node (lf 105015911211163) (lf 138553901154406) (lf 105015911211163) (lf 105015911211163)) (lf 48934106488855) (lf 129758144315562)) (node (node (lf 100617059377319) (lf 3342685) (lf 100617059377319) (lf 100617059377319)) (lf 46734143692867) (lf 53332555816989) (lf 132507192058063)))) (node (node (node (node (lf 40134926082057) (lf 62129856946257) (lf 40134926082057) (lf 40134926082057)) (node (lf 89462576903014139050622984) (lf 3359079) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1026937276964839618) (lf 139103053766813)) (node (node (lf 47832447000599) (lf 70926889492541) (lf 47832447000599) (lf 47832447000599)) (node (lf 15906218149) (lf 109962437656616) (lf 15906218149) (lf 15906218149)) (lf 50033081278531) (lf 123710025212121)) (node (node (lf 1946378261) (lf 3178773) (lf 1946378261) (lf 1946378261)) (node (lf 103366241058964) (lf 123158724870216) (lf 103366241058964) (lf 103366241058964)) (lf 62128917192777) (lf 57731273498665)) (node (node (lf 6644129827) (lf 3277119) (lf 6644129827) (lf 6644129827)) (lf 139100906021021) (lf 48934106603545) (lf 132507057873125))) (node (node (node (lf 647199) (lf 132507057856721) (lf 647199) (lf 647199)) (node (lf 128104447385737) (lf 3441009) (lf 128104447385737) (lf 128104447385737)) (lf 118211393167559) (lf 53332690034767)) (node (node (lf 963870386419859607) (lf 70927023726655) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 11879702695) (lf 117659824472116) (lf 11879702695) (lf 11879702695)) (lf 7315497035) (lf 6778806307)) (node (node (lf 14832378013) (lf 3244315) (lf 14832378013) (lf 14832378013)) (node (lf 1515577) (lf 119861129461846) (lf 1515577) (lf 1515577)) (lf 1080987069898670280) (lf 15638257833)) (node (node (lf 10773348923201055662114) (lf 3162443) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 11732412989545260630046) (lf 14564368585) (lf 9298240007368016167116))) (node (node (node (lf 10403094675) (lf 811059) (lf 10403094675) (lf 10403094675)) (node (lf 10994736874783114616866) (lf 3416479) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 57729796874309) (lf 123710025195735)) (node (node (lf 119307280490633) (lf 70927023841377) (lf 119307280490633) (lf 119307280490633)) (node (lf 132503030849709) (lf 125356540198966) (lf 132503030849709) (lf 132503030849709)) (lf 15906611405) (lf 107598678076773038304034852)) (node (node (lf 10805829787) (lf 3408169) (lf 10805829787) (lf 10805829787)) (node (lf 34638710399019) (lf 126458870415456) (lf 34638710399019) (lf 34638710399019)) (lf 12544308438262711230484) (lf 61030076801067)) (node (node (lf 56627600613411) (lf 3359063) (lf 56627600613411) (lf 56627600613411)) (lf 5033730115) (lf 122610379350171) (lf 69826438324327))) (node (node (node (lf 10182981046451145187346) (lf 1900728) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 4094009387) (lf 1245208) (lf 4094009387) (lf 4094009387)) (lf 128107132035269) (lf 9371954918371161194702)) (node (node (lf 10404368998033204142098) (lf 3383707) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1482805) (lf 138550948364346) (lf 1482805) (lf 1482805)) (lf 14966989007) (lf 108203214782563847118798918)) (node (node (lf 88521357631641) (lf 3473717) (lf 88521357631641) (lf 88521357631641)) (node (lf 103366643761306) (lf 139653681234026) (lf 103366643761306) (lf 103366643761306)) (lf 12618104422856315822102) (lf 68727060930667)) (node (node (lf 127005338427555) (lf 3375457) (lf 127005338427555) (lf 127005338427555)) (lf 46734412161093) (lf 68725718605901) (lf 140203773485287)))) (node (node (node (node (lf 11275534473) (lf 62129722499121) (lf 11275534473) (lf 11275534473)) (node (lf 89464347826477860678582280) (lf 3506535) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 56629748359235) (lf 139103322218701)) (node (node (lf 10256632915856673923090) (lf 114852675792889672658288700) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 3288719403) (lf 123156577386536) (lf 3288719403) (lf 3288719403)) (lf 12175328513094859710530) (lf 123709890961617)) (node (node (lf 4093911069) (lf 3162391) (lf 4093911069) (lf 4093911069)) (node (lf 93696104730989123407855638) (lf 131954818023496) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 114912858317001) (lf 62129454227529)) (node (node (lf 11476983971) (lf 3195205) (lf 11476983971) (lf 11476983971)) (lf 1135011022429913260) (lf 53332287332425) (lf 139104127639781))) (node (node (node (lf 1695903) (lf 1085498367919390896) (lf 1695903) (lf 1695903)) (node (lf 8560118005452542083208) (lf 3359091) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 127008023044291) (lf 69825498701911)) (node (node (lf 13745439023113) (lf 115457138711704186634747966) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819226795) (lf 126455917625396) (lf 12819226795) (lf 12819226795)) (lf 6241755205) (lf 7181459523)) (node (node (lf 8117414157133615939732) (lf 3211553) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 31339638497305) (lf 128657222615126) (lf 31339638497305) (lf 31339638497305)) (lf 1745091) (lf 15638241481)) (node (node (lf 125905424130211) (lf 3342667) (lf 125905424130211) (lf 125905424130211)) (lf 140200551866551) (lf 15101272217) (lf 9298226494919463764140))) (node (node (node (lf 1269907) (lf 8389566517) (lf 1269907) (lf 1269907)) (node (lf 129204227498147) (lf 3539325) (lf 129204227498147) (lf 129204227498147)) (lf 99135754527523827993837576) (lf 123710025162959)) (node (node (lf 7969822190145161576596) (lf 3187075) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 131953275027628) (lf 138550679928886) (lf 131953275027628) (lf 131953275027628)) (lf 5436465223) (lf 130307497435301)) (node (node (lf 10671579287) (lf 3162411) (lf 10671579287) (lf 10671579287)) (node (lf 34638576115739) (lf 139653010145376) (lf 34638576115739) (lf 34638576115739)) (lf 14564368533) (lf 109412288176132714901618730)) (node (node (lf 56628003266595) (lf 3490135) (lf 56628003266595) (lf 56628003266595)) (lf 6644392003) (lf 14967070923) (lf 69826438291535))) (node (node (node (lf 117108525703317) (lf 8523849851) (lf 117108525703317) (lf 117108525703317)) (node (lf 7315267629) (lf 119856968712216) (lf 7315267629) (lf 7315267629)) (lf 128107668971721) (lf 9371954918370892693662)) (node (node (lf 102814874558611) (lf 3244301) (lf 102814874558611) (lf 102814874558611)) (node (lf 93089501971846011145191444) (lf 1753174) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 16040714443) (lf 131407277777095)) (node (node (lf 88521290514584) (lf 3408183) (lf 88521290514584) (lf 88521290514584)) (lf 33539064504349) (lf 14967054551) (lf 59930565189709)) (node (node (lf 1035923583082487970) (lf 3490145) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 11953868503918762827842) (lf 53332555767837) (lf 140203773485231))))) (node (node (node (node (node (lf 548883) (lf 8855513644349823500462) (lf 548883) (lf 548883)) (node (lf 26940786663461) (lf 3342691) (lf 26940786663461) (lf 26940786663461)) (lf 125907840311491) (lf 105180088500219139439820828)) (node (node (lf 954862087519248530) (lf 8523833435) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 11611234469) (lf 131951596797976) (lf 11611234469) (lf 11611234469)) (lf 8560226109437932765320) (lf 70925010313297)) (node (node (lf 120409073868947) (lf 3211535) (lf 120409073868947) (lf 120409073868947)) (node (lf 93091568025198314593222676) (lf 1917034) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 1712209) (lf 130857454854310)) (node (node (lf 2617548835) (lf 3359035) (lf 2617548835) (lf 2617548835)) (lf 68723570810909) (lf 14967038103) (lf 62129722662989))) (node (node (node (lf 630829) (lf 111225898279995991730552880) (lf 630829) (lf 630829)) (node (lf 101716705222823) (lf 3457387) (lf 101716705222823) (lf 101716705222823)) (lf 56630687948871) (lf 8265136760400524181660)) (node (node (lf 118209782161559) (lf 16980476124) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228243499) (lf 138549740404776) (lf 4228243499) (lf 4228243499)) (lf 129207314800843) (lf 1013431976714764448)) (node (node (lf 85837127663781805736280084) (lf 3375385) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 105015777091735) (lf 123159530176596) (lf 105015777091735) (lf 105015777091735)) (lf 123709085556937) (lf 15638257893)) (node (node (lf 55528357404707) (lf 3227975) (lf 55528357404707) (lf 55528357404707)) (lf 34638576148527) (lf 14564384981) (lf 139104396091621))) (node (node (node (lf 1812111379) (lf 958563) (lf 1812111379) (lf 1812111379)) (node (lf 58827026571307) (lf 3539315) (lf 58827026571307) (lf 58827026571307)) (lf 1035945575865442498) (lf 69825364451415)) (node (node (lf 84628054252200188107210760) (lf 140203773386943) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8781505959783715651750) (lf 102266795671606) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14832738507) (lf 59930162520101)) (node (node (lf 6375612447) (lf 3178789) (lf 6375612447) (lf 6375612447)) (node (lf 12416639129) (lf 125358956118106) (lf 12416639129) (lf 12416639129)) (lf 1794243) (lf 15638012073)) (node (node (lf 125906229469349) (lf 3342673) (lf 125906229469349) (lf 125906229469349)) (lf 860289795624386718) (lf 52233044189211) (lf 62129856929871))) (node (node (node (lf 46731190509587) (lf 8523800663) (lf 46731190509587) (lf 46731190509587)) (node (lf 129205167022243) (lf 3473791) (lf 129205167022243) (lf 129205167022243)) (lf 128106595147973) (lf 122610245099727)) (node (node (lf 50029859676187) (lf 3326211) (lf 50029859676187) (lf 50029859676187)) (node (lf 3557187603) (lf 117660227125306) (lf 3557187603) (lf 3557187603)) (lf 7449731147) (lf 1062977070777794724)) (node (node (lf 14966841503) (lf 3178801) (lf 14966841503) (lf 14966841503)) (node (lf 105016045559979) (lf 139653278580836) (lf 105016045559979) (lf 105016045559979)) (lf 119311307415701) (lf 130857723322570)) (node (node (lf 96218610196643) (lf 3440987) (lf 96218610196643) (lf 96218610196643)) (lf 1630403) (lf 53332555817045) (lf 132507192090831)))) (node (node (node (node (lf 1597603) (lf 1974385) (lf 1597603) (lf 1597603)) (node (lf 57727649128485) (lf 3457381) (lf 57727649128485) (lf 57727649128485)) (lf 125908377247941) (lf 123709890977949)) (node (node (lf 47830433718291) (lf 8255135803) (lf 47830433718291) (lf 47830433718291)) (node (lf 12685025453) (lf 100066832859176) (lf 12685025453) (lf 12685025453)) (lf 1663051) (lf 106390194929471084095471648)) (node (node (lf 981886983952621714) (lf 3326223) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 103366442524836) (lf 116561655005256) (lf 103366442524836) (lf 103366442524836)) (lf 53331750395977) (lf 1908841)) (node (node (lf 2886000675) (lf 3178813) (lf 2886000675) (lf 2886000675)) (lf 103916399665309) (lf 1777753) (lf 68726792429645))) (node (node (node (lf 1679533) (lf 132507192107185) (lf 1679533) (lf 1679533)) (node (lf 101716705222821) (lf 3342703) (lf 101716705222821) (lf 101716705222821)) (lf 113812943986883) (lf 9298167940976408625308)) (node (node (lf 819742003801809042) (lf 139104060407996) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 7449600047) (lf 1474612) (lf 7449600047) (lf 7449600047)) (lf 1679437) (lf 6913040483)) (node (node (lf 14832345243) (lf 3522841) (lf 14832345243) (lf 14832345243)) (node (lf 104465954168982) (lf 131955623329876) (lf 104465954168982) (lf 104465954168982)) (lf 1008921229322191048) (lf 132506789404873)) (node (node (lf 55528894308389) (lf 3424585) (lf 55528894308389) (lf 55528894308389)) (lf 69823216705567) (lf 119311441666201) (lf 139104396091565))) (node (node (node (lf 3422773267) (lf 974899) (lf 3422773267) (lf 3422773267)) (node (lf 58827831894059) (lf 3219847) (lf 58827831894059) (lf 58827831894059)) (lf 57729259987013) (lf 69825364418639)) (node (node (lf 101715094462601) (lf 140203706269886) (lf 101715094462601) (lf 101715094462601)) (node (lf 62125695672361) (lf 117659958689846) (lf 62125695672361) (lf 62125695672361)) (lf 15906513101) (lf 107598382910851810972958756)) (node (node (lf 4228112407) (lf 3227943) (lf 4228112407) (lf 4228112407)) (node (lf 12416524441) (lf 138553095848026) (lf 12416524441) (lf 12416524441)) (lf 51133264076821) (lf 59930565173323)) (node (node (lf 1026919682631049378) (lf 3473749) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 1144019320927797406) (lf 12765696388745191309338) (lf 62129856897071))) (node (node (node (lf 46732801155093) (lf 7986667575) (lf 46732801155093) (lf 46732801155093)) (node (lf 1417261) (lf 98966247473176) (lf 1417261) (lf 1417261)) (lf 119310502125705) (lf 140202699612319)) (node (node (lf 50031738740763) (lf 3482023) (lf 50031738740763) (lf 50031738740763)) (node (lf 3959840803) (lf 126456320278586) (lf 3959840803) (lf 3959840803)) (lf 100949364644900102929465414) (lf 61029808365639)) (node (node (lf 53328528777241) (lf 3375413) (lf 53328528777241) (lf 53328528777241)) (node (lf 104466222637226) (lf 139653412798566) (lf 104466222637226) (lf 104466222637226)) (lf 52232641372183) (lf 130857655943338)) (node (node (lf 127005338443943) (lf 3277151) (lf 127005338443943) (lf 127005338443943)) (lf 55530236715075) (lf 51133398294605) (lf 132507192058031)))) (node (node (node (node (lf 145138219417609) (lf 62129856946225) (lf 145138219417609) (lf 145138219417609)) (node (lf 89464347826477860678582308) (lf 3408231) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1026937276964864197) (lf 123709890928845)) (node (node (lf 47830836371475) (lf 68726792364093) (lf 47830836371475) (lf 47830836371475)) (node (lf 15906349229) (lf 116559507521576) (lf 15906349229) (lf 15906349229)) (lf 58829979639883) (lf 123710025212113)) (node (node (lf 4093878299) (lf 3195157) (lf 4093878299) (lf 4093878299)) (node (lf 1499191) (lf 125357748158536) (lf 1499191) (lf 1499191)) (lf 12396644407632502292552) (lf 62129454243913)) (node (node (lf 87650737709102135901454371) (lf 3350935) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139100905971885) (lf 53332287348809) (lf 139104396091627))) (node (node (node (lf 647215) (lf 1085498367919587536) (lf 647215) (lf 647215)) (node (lf 101716705222793) (lf 3457393) (lf 101716705222793) (lf 101716705222793)) (lf 127007486189767) (lf 69825498701915)) (node (node (lf 963870386419851410) (lf 69826975227999) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12819243183) (lf 119858847760436) (lf 12819243183) (lf 12819243183)) (lf 5436448837) (lf 7181492323)) (node (node (lf 12684861589) (lf 3277083) (lf 12684861589) (lf 12684861589)) (node (lf 31339772813353) (lf 123159664394326) (lf 31339772813353) (lf 31339772813353)) (lf 1080987069898653896) (lf 128108608430249)) (node (node (lf 10773348927599370608674) (lf 3195211) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 11732696719070832476190) (lf 14564368537) (lf 9298240007368016167084))) (node (node (node (lf 1220755) (lf 13651140118578578866226) (lf 1220755) (lf 1220755)) (node (lf 96218878664867) (lf 3441021) (lf 96218878664867) (lf 96218878664867)) (lf 44535120437257) (lf 123710025195727)) (node (node (lf 101715631349897) (lf 70927023743073) (lf 101715631349897) (lf 101715631349897)) (node (lf 132503030849705) (lf 126456051843126) (lf 132503030849705) (lf 132503030849705)) (lf 8707854109071898132676) (lf 130307766132933)) (node (node (lf 10805829783) (lf 3424553) (lf 10805829783) (lf 10805829783)) (node (lf 34638710399003) (lf 128657893703776) (lf 34638710399003) (lf 34638710399003)) (lf 12544308436063486509076) (lf 61030076604459)) (node (node (lf 30239724216359) (lf 3408215) (lf 30239724216359) (lf 30239724216359)) (lf 6644342851) (lf 14832853195) (lf 61030076833839))) (node (node (node (lf 99516339626131) (lf 1769656) (lf 99516339626131) (lf 99516339626131)) (node (lf 7315234859) (lf 109961363914776) (lf 7315234859) (lf 7315234859)) (lf 128107668906181) (lf 8265145767599913156766)) (node (node (lf 87421711769747) (lf 3227913) (lf 87421711769747) (lf 87421711769747)) (node (lf 33538661834789) (lf 139650460008506) (lf 33538661834789) (lf 33538661834789)) (lf 16040730831) (lf 108203214782563847118798886)) (node (node (lf 123705863954589) (lf 3506485) (lf 123705863954589) (lf 123705863954589)) (node (lf 104466155389082) (lf 138554572243056) (lf 104466155389082) (lf 104466155389082)) (lf 12618104419557713690646) (lf 62129722712141)) (node (node (lf 127005875298467) (lf 3408225) (lf 127005875298467) (lf 127005875298467)) (lf 55530505183301) (lf 68725718605853) (lf 131407411994831)))) (node (node (node (node (lf 13423018121) (lf 111225898279995991999184976) (lf 13423018121) (lf 13423018121)) (node (lf 89464347826477860678565896) (lf 3539303) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 47834058006599) (lf 139103322218653)) (node (node (lf 10256777031044749778962) (lf 114852675792889672121417788) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 3288719399) (lf 125355600674856) (lf 3288719399) (lf 3288719399)) (lf 120410416455883) (lf 123709890961569)) (node (node (lf 6241394717) (lf 3211543) (lf 6241394717) (lf 6241394717)) (node (lf 93696104703966975552176150) (lf 138551887888456) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 123709085573325) (lf 62129454227497)) (node (node (lf 93469629776035) (lf 3227973) (lf 93469629776035) (lf 93469629776035)) (lf 1135011022429913244) (lf 53332287332377) (lf 130307900350669))) (node (node (node (lf 1695919) (lf 1085498367650955440) (lf 1695919) (lf 1695919)) (node (lf 8560118009301034123400) (lf 3391859) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 127008023109831) (lf 53332690001951)) (node (node (lf 48930482233365) (lf 115457138711704186634616894) (lf 48930482233365) (lf 48930482233365)) (node (lf 16040452267) (lf 128654940913716) (lf 16040452267) (lf 16040452267)) (lf 7315497029) (lf 7181459491)) (node (node (lf 1302559) (lf 3277089) (lf 1302559) (lf 1302559)) (node (lf 101717107974313) (lf 131955757547606) (lf 101717107974313) (lf 101717107974313)) (lf 1745043) (lf 15638241449)) (node (node (lf 99517413499043) (lf 3457359) (lf 99517413499043) (lf 99517413499043)) (lf 140200551866543) (lf 14564270233) (lf 9298240007367613317292))) (node (node (node (lf 1220629) (lf 7852564565) (lf 1220629) (lf 1220629)) (node (lf 129205167038635) (lf 3359103) (lf 129205167038635) (lf 129205167038635)) (lf 99135754527527676485877768) (lf 140202833862871)) (node (node (lf 7969822186296669536392) (lf 3195139) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 131953275011240) (lf 139650191573046) (lf 131953275011240) (lf 131953275011240)) (lf 6376005711) (lf 129757943210180)) (node (node (lf 12819095707) (lf 3195179) (lf 12819095707) (lf 12819095707)) (node (lf 94905178124558541550665770) (lf 126459138850916) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 14832804037) (lf 131407546245323)) (node (node (lf 56628540137507) (lf 3539287) (lf 56628540137507) (lf 56628540137507)) (lf 13356277955) (lf 14967070875) (lf 69826438291503))) (node (node (node (lf 117110136316053) (lf 8389615723) (lf 117110136316053) (lf 117110136316053)) (node (lf 4094009381) (lf 123155503644696) (lf 4094009381) (lf 4094009381)) (lf 119311039013001) (lf 9371950412022486253726)) (node (node (lf 120409073885339) (lf 3260685) (lf 120409073885339) (lf 120409073885339)) (node (lf 93091568025198314593337380) (lf 1785946) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 14966972615) (lf 131407277777063)) (node (node (lf 123156108132508) (lf 3424567) (lf 123156108132508) (lf 123156108132508)) (lf 68723570860085) (lf 14564384967) (lf 59930565189677)) (node (node (lf 1035927981128999074) (lf 3514795) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 11953940561512800755778) (lf 68725987057741) (lf 140203773452495))))) (node (node (node (node (node (lf 141841429446674) (lf 9372026984762365821102) (lf 141841429446674) (lf 141841429446674)) (node (lf 31338833174565) (lf 3375461) (lf 31338833174565) (lf 31338833174565)) (lf 125908377182403) (lf 105181121531399715726917660)) (node (node (lf 954862087519273109) (lf 8523833403) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12684992683) (lf 138548666662936) (lf 12684992683) (lf 12684992683)) (lf 8560262138234951729288) (lf 53332555735073)) (node (node (lf 837756402579759250) (lf 3244303) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103916265447589) (lf 1966192) (lf 103916265447589) (lf 103916265447589)) (lf 53331750412361) (lf 127558852591782)) (node (node (lf 2885984291) (lf 3391803) (lf 2885984291) (lf 2885984291)) (lf 11658617006051033448476) (lf 14430036119) (lf 62129722662957))) (node (node (node (lf 147339658756124) (lf 111225898279994892218925104) (lf 147339658756124) (lf 147339658756124)) (node (lf 101716168335497) (lf 3342701) (lf 101716168335497) (lf 101716168335497)) (lf 12027664488512367419458) (lf 9298167940976811344028)) (node (node (lf 100615985488019) (lf 16980476092) (lf 100615985488019) (lf 100615985488019)) (node (lf 7449468971) (lf 139649252048936) (lf 7449468971) (lf 7449468971)) (lf 129207314768067) (lf 1013431976714698912)) (node (node (lf 10805813403) (lf 3408153) (lf 10805813403) (lf 10805813403)) (node (lf 101717107859607) (lf 125358553464916) (lf 101717107859607) (lf 101717107859607)) (lf 132505178579145) (lf 128108608659657)) (node (node (lf 55528894275619) (lf 3342663) (lf 55528894275619) (lf 55528894275619)) (lf 34638576148511) (lf 123709622509769) (lf 132507057823949))) (node (node (node (lf 3422724115) (lf 958515) (lf 3422724115) (lf 3422724115)) (node (lf 58827831877675) (lf 3252619) (lf 58827831877675) (lf 58827831877675)) (lf 1646665) (lf 52232909938719)) (node (node (lf 84628054252200188107194376) (lf 17114710238) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1450033) (lf 1490998) (lf 1450033) (lf 1450033)) (lf 15906480331) (lf 55531981545509)) (node (node (lf 2080595991) (lf 3195173) (lf 2080595991) (lf 2080595991)) (node (lf 101716973658265) (lf 126458467762266) (lf 101716973658265) (lf 101716973658265)) (lf 1794195) (lf 8855486620552901755048)) (node (node (lf 125906229502117) (lf 3375445) (lf 125906229502117) (lf 125906229502117)) (lf 1144019321196298414) (lf 12765696389844770185290) (lf 62129856929839))) (node (node (node (lf 46732801122323) (lf 8523800631) (lf 46732801122323) (lf 46732801122323)) (node (lf 837765199746654370) (lf 3506559) (lf 837765199746654370) (lf 837765199746654370)) (lf 110514274869385) (lf 140202699612375)) (node (node (lf 32437539397651) (lf 3350935) (lf 32437539397651) (lf 32437539397651)) (node (lf 3959873587) (lf 119859250413626) (lf 3959873587) (lf 3959873587)) (lf 6375989319) (lf 1892455)) (node (node (lf 8191210140627843104918) (lf 3211569) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105016045559963) (lf 128658296356966) (lf 105016045559963) (lf 105016045559963)) (lf 990910679573102740) (lf 130857723322538)) (node (node (lf 100616656707747) (lf 3490139) (lf 100616656707747) (lf 100616656707747)) (lf 1663171) (lf 53332555817037) (lf 132507192090799)))) (node (node (node (node (lf 13020446866) (lf 62129856946281) (lf 13020446866) (lf 13020446866)) (node (lf 57728185999397) (lf 3506533) (lf 57728185999397) (lf 57728185999397)) (lf 954875284611965122) (lf 139103053766869)) (node (node (lf 30238650343447) (lf 2072701) (lf 30238650343447) (lf 30238650343447)) (node (lf 15906250925) (lf 102265856147496) (lf 15906250925) (lf 15906250925)) (lf 50032947060803) (lf 106390194929471083827036192)) (node (node (lf 1286173) (lf 3490067) (lf 1286173) (lf 1286173)) (node (lf 103366442524820) (lf 117661166649416) (lf 103366442524820) (lf 103366442524820)) (lf 62127843418185) (lf 62129454243941)) (node (node (lf 3422871587) (lf 3277117) (lf 3422871587) (lf 3422871587)) (lf 139100906021045) (lf 53332287348821) (lf 68726792429613))) (node (node (node (lf 13691617436) (lf 132507192074449) (lf 13691617436) (lf 13691617436)) (node (lf 101716168319113) (lf 3375473) (lf 101716168319113) (lf 101716168319113)) (lf 118210990497987) (lf 1826911)) (node (node (lf 963857191877664914) (lf 2089087) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 91277957943850287122169894) (lf 109963242962996) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 5436448843) (lf 7181475939)) (node (node (lf 10805813397) (lf 3162395) (lf 10805813397) (lf 10805813397)) (node (lf 101167352037526) (lf 138552693194836) (lf 101167352037526) (lf 101167352037526)) (lf 1080978823360118984) (lf 132506789404841)) (node (node (lf 55528894341157) (lf 3457353) (lf 55528894341157) (lf 55528894341157)) (lf 69823216672815) (lf 14564384921) (lf 139104127590605))) (node (node (node (lf 10109040946669330530323) (lf 1007715) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 58827831861283) (lf 3375485) (lf 58827831861283) (lf 58827831861283)) (lf 40136939708425) (lf 69825364418591)) (node (node (lf 101715631349909) (lf 140203706269886) (lf 101715631349909) (lf 101715631349909)) (node (lf 1369121227842879528) (lf 119858981978166) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 14832738501) (lf 107598678058756990325784612)) (node (node (lf 6375596055) (lf 3309863) (lf 6375596055) (lf 6375596055)) (node (lf 833265998702641304) (lf 139652607492186) (lf 833265998702641304) (lf 833265998702641304)) (lf 12544308438262711230532) (lf 59930565173291)) (node (node (lf 1026919682631073957) (lf 3490133) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 1597507) (lf 12765696389844702937114) (lf 69826572574799))) (node (node (node (lf 46732801187861) (lf 15638143161) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288703019) (lf 100065759117336) (lf 3288703019) (lf 3288703019)) (lf 128106595147913) (lf 140202699579599)) (node (node (lf 50031738707987) (lf 3514795) (lf 50031738707987) (lf 50031738707987)) (node (lf 3959840787) (lf 128655343566906) (lf 3959840787) (lf 3959840787)) (lf 14027448523) (lf 56631493189671)) (node (node (lf 1297054836638056472) (lf 3391797) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 104466222637210) (lf 131957099724906) (lf 104466222637210) (lf 104466222637210)) (lf 12618104422856315822150) (lf 1941613)) (node (node (lf 127005875314855) (lf 3318163) (lf 127005875314855) (lf 127005875314855)) (lf 46734412128323) (lf 68725718605909) (lf 140203907735759)))) (node (node (node (node (lf 145140367032329) (lf 70926084202545) (lf 145140367032329) (lf 145140367032329)) (node (lf 89464347790445215167578120) (lf 3424615) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 1630279) (lf 139103322218709)) (node (node (lf 47832446984211) (lf 114852675792889672658419804) (lf 47832446984211) (lf 47832446984211)) (node (lf 8707709976289488486564) (lf 117659019165736) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 58829979607107) (lf 123710025179345)) (node (node (lf 6241361947) (lf 3227925) (lf 6241361947) (lf 6241361947)) (node (lf 30239992635415) (lf 126457259802696) (lf 30239992635415) (lf 30239992635415)) (lf 12396716465226540220488) (lf 62129454243881)) (node (node (lf 11208532131) (lf 3547567) (lf 11208532131) (lf 11208532131)) (lf 139100905971869) (lf 53332287348761) (lf 132507057873101))) (node (node (node (lf 148439304618014) (lf 1085498367919587504) (lf 148439304618014) (lf 148439304618014)) (node (lf 8560118009301034123428) (lf 3482023) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 127008023060679) (lf 53332690034719)) (node (node (lf 1253401) (lf 69826438225983) (lf 1253401) (lf 1253401)) (node (lf 16040468655) (lf 123157382692916) (lf 16040468655) (lf 16040468655)) (lf 6241787981) (lf 6913024067)) (node (node (lf 14832345237) (lf 3490077) (lf 14832345237) (lf 14832345237)) (node (lf 31339772813337) (lf 125358687682646) (lf 31339772813337) (lf 31339772813337)) (lf 1761493) (lf 16175145189)) (node (node (lf 95119098552483) (lf 3244363) (lf 95119098552483) (lf 95119098552483)) (lf 105015911309487) (lf 15101272265) (lf 8855504637150434525356))) (node (node (node (lf 10403111059) (lf 8389566565) (lf 10403111059) (lf 10403111059)) (node (lf 102816082665643) (lf 3473789) (lf 102816082665643) (lf 102816082665643)) (lf 48933703852041) (lf 140202833862875)) (node (node (lf 6789122479188201341064) (lf 70926889525345) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 132503030833321) (lf 128655075131446) (lf 132503030833321) (lf 132503030833321)) (lf 1695823) (lf 130307766132901)) (node (node (lf 12819112095) (lf 3457321) (lf 12819112095) (lf 12819112095)) (node (lf 33539064487979) (lf 131956428636256) (lf 33539064487979) (lf 33539064487979)) (lf 12544308438262509764628) (lf 109412288176133265261609034)) (node (node (lf 56628003282983) (lf 3424599) (lf 56628003282983) (lf 56628003282983)) (lf 5033746499) (lf 14832853147) (lf 69826438324303))) (node (node (node (lf 117110136283283) (lf 15571026104) (lf 117110136283283) (lf 117110136283283)) (node (lf 3288703013) (lf 116558433779736) (lf 3288703013) (lf 3288703013)) (lf 119310502109321) (lf 9371954918371161194654)) (node (node (lf 102815008792731) (lf 3178765) (lf 102815008792731) (lf 102815008792731)) (node (lf 33538661834773) (lf 1638472) (lf 33538661834773) (lf 33538661834773)) (lf 13893198023) (lf 108203214755541699262988326)) (node (node (lf 123705863954585) (lf 3522869) (lf 123705863954585) (lf 123705863954585)) (node (lf 1548349) (lf 139654083887216) (lf 1548349) (lf 1548349)) (lf 103367511432038939215052822) (lf 62129722712109)) (node (node (lf 127005875364007) (lf 3440993) (lf 127005875364007) (lf 127005875364007)) (lf 55531042054213) (lf 53332555767885) (lf 131407411994799)))) (node (node (node (node (lf 13423149193) (lf 111225898279995991999184944) (lf 13423149193) (lf 13423149193)) (node (lf 97318121824421) (lf 3359083) (lf 97318121824421) (lf 97318121824421)) (lf 56630151028807) (lf 139103053717709)) (node (node (lf 100615582834835) (lf 114852565098911132447113276) (lf 100615582834835) (lf 100615582834835)) (node (lf 4228259887) (lf 126455112319016) (lf 4228259887) (lf 4228259887)) (lf 120410282221763) (lf 123709622460577)) (node (node (lf 4093878293) (lf 3277079) (lf 4093878293) (lf 4093878293)) (node (lf 93696104730989123407757334) (lf 139651399532616) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 123709085573321) (lf 57731139051561)) (node (node (lf 1351717) (lf 3342661) (lf 1351717) (lf 1351717)) (lf 1135011022429847708) (lf 48933972287513) (lf 130307900350637))) (node (node (node (lf 13825851550) (lf 1085497268139327664) (lf 13825851550) (lf 13825851550)) (node (lf 8560118009301034107016) (lf 3424627) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 963883583378350274) (lf 69825498701903)) (node (node (lf 48929945329673) (lf 115457138711704186097745982) (lf 48929945329673) (lf 48929945329673)) (node (lf 12819226791) (lf 131953475846196) (lf 12819226791) (lf 12819226791)) (lf 7315628109) (lf 106993846205060452603936802)) (node (node (lf 2214846491) (lf 3391779) (lf 2214846491) (lf 2214846491)) (node (lf 101717107974297) (lf 138552827412566) (lf 101717107974297) (lf 101717107974297)) (lf 1794263) (lf 128108474212521)) (node (node (lf 125905692565667) (lf 3178833) (lf 125905692565667) (lf 125905692565667)) (lf 140200551866527) (lf 8265118743802991411352) (lf 1957999))) (node (node (node (lf 29138736029715) (lf 7852564533) (lf 29138736029715) (lf 29138736029715)) (node (lf 102816082649251) (lf 3383707) (lf 102816082649251) (lf 102816082649251)) (lf 99135754527527676485861384) (lf 123710025162911)) (node (node (lf 7969822190145161576584) (lf 3219847) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3691421747) (lf 1523770) (lf 3691421747) (lf 3691421747)) (lf 7449747535) (lf 129757943210148)) (node (node (lf 14966579355) (lf 3244331) (lf 14966579355) (lf 14966579355)) (node (lf 94905178124558541550665754) (lf 128658162139236) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 14832803989) (lf 131407546245291)) (node (node (lf 56628540203047) (lf 3178841) (lf 56628540203047) (lf 56628540203047)) (lf 13624713411) (lf 14698504347) (lf 110620845065368920025317422))) (node (node (node (lf 117110136348821) (lf 8389615707) (lf 117110136348821) (lf 117110136348821)) (node (lf 7315234853) (lf 125354526933016) (lf 7315234853) (lf 7315234853)) (lf 128107132035209) (lf 1843297)) (node (node (lf 102815008776339) (lf 3293453) (lf 102815008776339) (lf 102815008776339)) (node (lf 93091568025198314593337364) (lf 1835104) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 16040714439) (lf 128108608413863)) (node (node (lf 123156108132504) (lf 3473719) (lf 123156108132504) (lf 123156108132504)) (lf 68723570860077) (lf 14564384919) (lf 68726792478797)) (node (node (lf 1035927981531660455) (lf 3162467) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 11953940565911115702338) (lf 68725987057693) (lf 140203773452463))))) (node (node (node (node (node (lf 1335443) (lf 9372026984762097385646) (lf 1335443) (lf 1335443)) (node (lf 22542605918217) (lf 3391845) (lf 22542605918217) (lf 22542605918217)) (lf 125907840344261) (lf 123709890977997)) (node (node (lf 1237015) (lf 8255266907) (lf 1237015) (lf 1237015)) (node (lf 15906218155) (lf 139648178307096) (lf 15906218155) (lf 15906218155)) (lf 8560262142083443769480) (lf 106390194929471084095537232)) (node (node (lf 981871590655615122) (lf 3260687) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103916265447573) (lf 2064508) (lf 103916265447573) (lf 103916265447573)) (lf 62127843434569) (lf 1071984270166769830)) (node (node (lf 3422855203) (lf 3440955) (lf 3422855203) (lf 3422855203)) (lf 11658900734477227884572) (lf 122609976533143) (lf 68727060930637))) (node (node (node (lf 1417373) (lf 132507192107241) (lf 1417373) (lf 1417373)) (node (lf 128105521160359) (lf 3285391) (lf 128105521160359) (lf 128105521160359)) (lf 12027736546106405347394) (lf 9298167940976811278492)) (node (node (lf 118209782145171) (lf 16980345020) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228243495) (lf 100067638165556) (lf 4228243495) (lf 4228243495)) (lf 981897982156300482) (lf 1013431976446263456)) (node (node (lf 10537361557) (lf 3424537) (lf 10537361557) (lf 10537361557)) (node (lf 105015642742935) (lf 126458065109076) (lf 105015642742935) (lf 105015642742935)) (lf 132506252353741) (lf 128108608659625)) (node (node (lf 29140078370853) (lf 3375433) (lf 29140078370853) (lf 29140078370853)) (lf 69823216705591) (lf 15101272279) (lf 132507057823917))) (node (node (node (lf 1812127763) (lf 1007735) (lf 1812127763) (lf 1812127763)) (node (lf 32438747488291) (lf 3449251) (lf 32438747488291) (lf 32438747488291)) (lf 44535120453701) (lf 69825364451407)) (node (node (lf 119307280507029) (lf 17114710206) (lf 119307280507029) (lf 119307280507029)) (node (lf 62125695688749) (lf 109963377180726) (lf 62125695688749) (lf 62125695688749)) (lf 14027432133) (lf 107598678076773038304280644)) (node (node (lf 4228112411) (lf 3227941) (lf 4228112411) (lf 4228112411)) (node (lf 12416622761) (lf 128657491050586) (lf 12416622761) (lf 12416622761)) (lf 981902380739608722) (lf 1925227)) (node (node (lf 810742502202319010) (lf 3391829) (lf 810742502202319010) (lf 810742502202319010)) (lf 1144019321196298398) (lf 12765696389844770185242) (lf 69826572574823))) (node (node (node (lf 29139004497941) (lf 7986798679) (lf 29139004497941) (lf 29139004497941)) (node (lf 1053937981860438178) (lf 3539327) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 119311039013063) (lf 122610245099679)) (node (node (lf 50029725442067) (lf 3416479) (lf 50029725442067) (lf 50029725442067)) (node (lf 3691405347) (lf 123157785346106) (lf 3691405347) (lf 3691405347)) (lf 7449731143) (lf 61029942616163)) (node (node (lf 1318945) (lf 3244337) (lf 1318945) (lf 1318945)) (node (lf 103916399583387) (lf 131956831289446) (lf 103916399583387) (lf 103916399583387)) (lf 1761367) (lf 1071986469458493610)) (node (node (lf 127004935774371) (lf 3277149) (lf 127004935774371) (lf 127004935774371)) (lf 1613893) (lf 68725987057755) (lf 140203907735783)))) (node (node (node (node (lf 1122313) (lf 70926084202605) (lf 1122313) (lf 1122313)) (node (lf 57728186064937) (lf 3539301) (lf 57728186064937) (lf 57728186064937)) (lf 1026937276696404162) (lf 139103053766861)) (node (node (lf 47830836387863) (lf 70926889492573) (lf 47830836387863) (lf 47830836387863)) (node (lf 12684992677) (lf 1376296) (lf 12684992677) (lf 12684992677)) (lf 58829979623499) (lf 106390194929469984315408416)) (node (node (lf 2214830107) (lf 3522835) (lf 2214830107) (lf 2214830107)) (node (lf 101167217803412) (lf 119860189937736) (lf 101167217803412) (lf 101167217803412)) (lf 62128917192781) (lf 57731273498697)) (node (node (lf 3422904355) (lf 3309885) (lf 3422904355) (lf 3422904355)) (lf 139100906021037) (lf 48934106603593) (lf 110016382146554406048989228))) (node (node (node (lf 385055) (lf 132507192074417) (lf 385055) (lf 385055)) (node (lf 128105521160357) (lf 3408241) (lf 128105521160357) (lf 128105521160357)) (lf 127007083520195) (lf 53332690034775)) (node (node (lf 963870386017198226) (lf 70927023726687) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 11879702699) (lf 116560312827956) (lf 11879702699) (lf 11879702699)) (lf 5167996997) (lf 6778806339)) (node (node (lf 12684894365) (lf 3195163) (lf 12684894365) (lf 12684894365)) (node (lf 104465886920854) (lf 139652204838996) (lf 104465886920854) (lf 104465886920854)) (lf 1080987069898670284) (lf 15638257865)) (node (node (lf 10773132750418941878306) (lf 3490121) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 69823216672799) (lf 15101272277) (lf 139104127590573))) (node (node (node (lf 10134659219) (lf 1007667) (lf 10134659219) (lf 10134659219)) (node (lf 10994520702001000833058) (lf 3391869) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 48933703852103) (lf 105784551419033653416149022)) (node (node (lf 101715094446217) (lf 70927023841393) (lf 101715094446217) (lf 101715094446217)) (node (lf 1369155862660497452) (lf 123157516910646) (lf 1369155862660497452) (lf 1369155862660497452)) (lf 15906480325) (lf 107598678076771388835266596)) (node (node (lf 6375858207) (lf 3375401) (lf 6375858207) (lf 6375858207)) (node (lf 1531963) (lf 125359358771296) (lf 1531963) (lf 1531963)) (lf 12544200349672429617172) (lf 61030076801099)) (node (node (lf 1368103) (lf 3539285) (lf 1368103) (lf 1368103)) (lf 4765294659) (lf 122610379350219) (lf 69826572574767))) (node (node (node (lf 10182836931263069331474) (lf 1900760) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 3020251173) (lf 102264782405656) (lf 3020251173) (lf 3020251173)) (lf 119311039013061) (lf 140202699579551)) (node (node (lf 10404224882845128286226) (lf 3547567) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 92484965266054652776169490) (lf 131953878499386) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 14027448519) (lf 65427854647335)) (node (node (lf 1297089471455674396) (lf 3424565) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 855787295844155546) (lf 138554169589866) (lf 855787295844155546) (lf 855787295844155546)) (lf 12617996333166656798742) (lf 62129722712165)) (node (node (lf 100617059360931) (lf 3342687) (lf 100617059360931) (lf 100617059360931)) (lf 55531042021443) (lf 51133398294557) (lf 140203907735727)))) (node (node (node (node (lf 110512261243017) (lf 62129722695761) (lf 110512261243017) (lf 110512261243017)) (node (lf 89464347826474012186542088) (lf 3457383) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 47833655337027) (lf 123709890928797)) (node (node (lf 47832447049751) (lf 114852675792889672658419772) (lf 47832447049751) (lf 47832447049751)) (node (lf 1433647) (lf 119858042454056) (lf 1433647) (lf 1433647)) (lf 12175256455500821782594) (lf 123710025179297)) (node (node (lf 2214830101) (lf 3277077) (lf 2214830101) (lf 2214830101)) (node (lf 93696104730989123407855654) (lf 128656283091016) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 12396716473473078771788) (lf 57731273269289)) (node (node (lf 11476967587) (lf 3178821) (lf 11476967587) (lf 11476967587)) (lf 851282596235411612) (lf 48934106505241) (lf 132507057873069))) (node (node (node (lf 1433759) (lf 8892402629997261095088) (lf 1433759) (lf 1433759)) (node (lf 8560081976655523119240) (lf 3506545) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 127007486173379) (lf 53332690001999)) (node (node (lf 18143619768341) (lf 115457138711704186634747998) (lf 18143619768341) (lf 18143619768341)) (node (lf 11745452199) (lf 125356405981236) (lf 11745452199) (lf 11745452199)) (lf 7315529805) (lf 6913024035)) (node (node (lf 14832607389) (lf 3178785) (lf 14832607389) (lf 14832607389)) (node (lf 31339772715033) (lf 126458199326806) (lf 31339772715033) (lf 31339772715033)) (lf 1794261) (lf 132506789388489)) (node (node (lf 99517145063587) (lf 3260747) (lf 99517145063587) (lf 99517145063587)) (lf 105015911309471) (lf 123709622395033) (lf 9298240007368015970476))) (node (node (node (lf 1237139) (lf 8389566549) (lf 1237139) (lf 1237139)) (node (lf 102815948431523) (lf 3506557) (lf 102815948431523) (lf 102815948431523)) (lf 99135754527527676485877828) (lf 123710025195679)) (node (node (lf 7969714099905612644488) (lf 3162371) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 97318457409704) (lf 131953610063926) (lf 97318457409704) (lf 97318457409704)) (lf 5436465227) (lf 128108474179749)) (node (node (lf 14966595743) (lf 3522857) (lf 14966595743) (lf 14966595743)) (node (lf 33539064487963) (lf 138553498501216) (lf 33539064487963) (lf 33539064487963)) (lf 14564368581) (lf 109412288176133265261609002)) (node (node (lf 56628540153895) (lf 3473751) (lf 56628540153895) (lf 56628540153895)) (lf 6644359235) (lf 121510733373595) (lf 69826438324271))) (node (node (node (lf 99516339658901) (lf 15571026104) (lf 99516339658901) (lf 99516339658901)) (node (lf 4094042157) (lf 117657945423896) (lf 4094042157) (lf 4094042157)) (lf 128106595131529) (lf 9371954918371161129118)) (node (node (lf 120407194837147) (lf 3195149) (lf 120407194837147) (lf 120407194837147)) (node (lf 29140480991253) (lf 1736788) (lf 29140480991253) (lf 29140480991253)) (lf 14966972619) (lf 108203214782563847118569510)) (node (node (lf 123705863938201) (lf 3359031) (lf 123705863938201) (lf 123705863938201)) (node (lf 33539064504365) (lf 139654889193596) (lf 33539064504365) (lf 33539064504365)) (lf 12618104422856248573974) (lf 68726792478821)) (node (node (lf 819750800968704162) (lf 3473761) (lf 819750800968704162) (lf 819750800968704162)) (lf 55531042086981) (lf 68725987057749) (lf 140203773485263)))) (node (node (node (node (lf 368669) (lf 111225344864161882050265136) (lf 368669) (lf 368669)) (node (lf 101716168335525) (lf 3391851) (lf 101716168335525) (lf 101716168335525)) (lf 56630687899719) (lf 139103053717661)) (node (node (lf 100615985504407) (lf 114852675792886373586534460) (lf 100615985504407) (lf 100615985504407)) (node (lf 7449485359) (lf 128654135607336) (lf 7449485359) (lf 7449485359)) (lf 129207314784459) (lf 1013431976714764496)) (node (node (lf 6241361941) (lf 3293463) (lf 6241361941) (lf 6241361941)) (node (lf 93696104730988573316399126) (lf 117661971955796) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 132505178595529) (lf 62129453998121)) (node (node (lf 29139809902627) (lf 3162439) (lf 29139809902627) (lf 29139809902627)) (lf 1135011022027194524) (lf 53332287234073) (lf 139104127639757))) (node (node (node (lf 1204243) (lf 974965) (lf 1204243) (lf 1204243)) (node (lf 1400875) (lf 3473779) (lf 1400875) (lf 1400875)) (lf 1035941177416278210) (lf 69825498701855)) (node (node (lf 84628054252200188107210772) (lf 115457138711701987074490430) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16040452263) (lf 138550545711156) (lf 16040452263) (lf 16040452263)) (lf 14027432139) (lf 1876069)) (node (node (lf 2214846487) (lf 3457315) (lf 2214846487) (lf 2214846487)) (node (lf 12416639157) (lf 139652339056726) (lf 12416639157) (lf 12416639157)) (lf 1761475) (lf 16175145161)) (node (node (lf 125906229436579) (lf 3211601) (lf 125906229436579) (lf 125906229436579)) (lf 140200551833775) (lf 1794139) (lf 62129856929895))) (node (node (node (lf 46730922074131) (lf 7852433461) (lf 46730922074131) (lf 46730922074131)) (node (lf 129204361715875) (lf 3408255) (lf 129204361715875) (lf 129204361715875)) (lf 114912455614661) (lf 140202833862863)) (node (node (lf 7969822190145161560200) (lf 3227907) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3959857203) (lf 109963645616186) (lf 3959857203) (lf 3959857203)) (lf 5302214727) (lf 127558718357668)) (node (node (lf 12819095703) (lf 3309867) (lf 12819095703) (lf 12819095703)) (node (lf 94905178124558541550600218) (lf 131956697071716) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 14295802005) (lf 130307900137643)) (node (node (lf 10847144907794660253730) (lf 3359067) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 1614019) (lf 999920078253801626) (lf 132507192090855))) (node (node (node (lf 954848893111279762) (lf 8389615675) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 7315365933) (lf 126454038577176) (lf 7315365933) (lf 7315365933)) (lf 8560262142083443769540) (lf 53332690051153)) (node (node (lf 120407194820755) (lf 3326221) (lf 120407194820755) (lf 120407194820755)) (node (lf 93091568007182266614972436) (lf 1867876) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 16040845519) (lf 131407143297191)) (node (node (lf 123156108116120) (lf 3506487) (lf 123156108116120) (lf 123156108116120)) (lf 68723570860061) (lf 122610110881991) (lf 68726792478765)) (node (node (lf 1035927981531652258) (lf 3195235) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 112713432342723) (lf 68725718556749) (lf 9372026984762366017742))))))
set_option maxRecDepth 524288 in
private def p1822003 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x357e3de88c49abb0d041964d5b868e21c26acc1f30e11355e0f987049aab18244534d538fa21bc26a8c639116d353e2fb8551190e22725decbbd1471353628888d5104923a64748a089a970cfc1854d498a22206a6a3c41f0de935163e886f29a870fcc3634d418eee227269fc777112d34f60eb86f49a771ca44384d3992ee248e52e89229a6f016c1874d3591120b944294d33882a120c2de4bbf8ae6113406048db9496236a46ec8dd07de2efa5d1cba3006934c603382fc9a5f01ac2a94d2d80ba2f42695c1cf0de534a60ce876d180923d647a80249a4f18b43524d2593a615ca691c06b0aa134861fa86c69a3f30e436348d987ce120a46bc8d911ad347620f856c9a3701ac17e4d1987ea345e3638c370a99345601a87dd121227b45144d13848a09342e385c501d234460768495091e2e6a4d8ca4913610e6e1ee84c108210e661cd80270731343e0ca8325061d343645388a50c3e3182685c879113229344788a5b171d322e2938c8a9a1307b411d4d078996131c36d4d058a7a14d43144d038fd607c43814d0197be129a67fc4d1005a186c3dc4cfd899a103267dc0a9007933e63808cf78e0a1fac0fb4cf5969e169c59a4cf399e62c442d38b0c99e716a42da8b3299e313342084ce599ca33bc548871b162533be38f8719153533b63f5883a99d72cd43868b36996732cc5508a91007a1c4c3fd8a9c996733ac38f871719662d9a675cb19007a1c543fd8b1499d32c7438e8b6299cb33945af4ce7867200440624ce596321c745504ce399c22c5438e8a9c99c31c3c3888a90976b18445da4cdf89f213b441d4cdd913a336e5268cd991e228e44294cd78fda147c41d4cd588661c02659c7fb007925b6659896c99a71cac3814cd1907a333e15a8832999b0a440164ccb83ca0cb24d6ca35135933263b686da998f07cc1964cc58fce1c0a661c3a718fd3306147802c997f0d244394cbd869221c265dc1cf065932e644a8cb7984a293265ac7e1118932ce5288950996329745024caf8c7231fc656cc150ad932ae52389d499532f0c2b64ca794ba2742652cc0b14090ec601a83b11323241c51389909947146c2694c9d872a0e4c64e4ca1883e1bc264fc919149224da26ec4db09b932763d4802c921727bc472c03511ca242a64dca1114ba269a64cc94f042d271e4e38a5113e5325e43087d9116d325619f887492af1e9401648ef91de255a4a9ca4712a5324e6128a049923058c15e83c8991f30e46034c8d88121b6a645c7a5107931863d48c60991323a44b74c1f983e2862643c8e9139132163e38c838d561bc2368c6ab0de91b2e36588430da132061dc836c98ff18e443188ba98fb281c4a84c7b89fa20ea63cc66d18ef1fec4624c75886a1c02639c8b7184a27c2638cc65124930f64638c3d119131be15e803c98db2ef452d4c6b8e5221ba634c85f17fd319e19f887289bb137445b498b93160e1a632ca5112d9318e4d48a0794a2281a630c7ab0059317e5ca894e925327ec4944c5d8e7e21ba496ca491259316e3a18c2898b322ec27488b8920700d40788903125f292c4974c578ada139c45b4c55881600b2629c33f065525564b8821711d723ac4aa4c5190a6313e4b58a5d147131363d7802c98971f9c4634a4f94a2293a624c5a310e9311e2d18872988b169c32d86a70b1214fc277886f08d210fa621c5a910dd31065ca896a91cf239c5094c3f91de25d261ec66f0fde00f261dc55311db23b44e64c398aa630de5058a35139530d617f8c33939a30c64fd8972985f26a4616ca51138d30ae61289a698530d1c43a4c27979225c2612ca5d14b5252e2f38898860729144a542f985f221141814c2386b6260e478898298431c8c4374c1f88b226be47689ae983b1e644524c1b8b6221ba60cc4230ada13a43784c178ada230460ac9d5148e29824d1c905148a268a320c8670c82108c2b64c13878230461df803c981f0cfc1964c0d85be0dec17d4c0b94ba2842604c4cd0059301e42d83f50d99301635586c8980704dc31384c309a21da2600c5b910e52ffe443885297bf130c5ef424f8532093a5fec6df0dba133c3d3802c97f71b7c36e84cf08192fe627e8bea97ef1ff427e803c97eb098c3b54bf38d5a1dbc3ab4bf183ce1cc43824bef8d5a1ddc3aa4bed949a287652e8a1c97d70b0401e4be9898a0a1c0164be784ba0dca5f2c7bf16a12f8e5088be194ba253a5efc4c511452f761de83bb00792f6e3f688c497b3025c04a8bd097af29ec0358ab497ab25f45e9ca35142d2f460ed81dd17132e240024bcf80b615425e6c19d0dc12f2e0bf8164979323ac5054bc781220c625e2c1d7062d2f0e5de89d0978319ac334803c977f236c0024bbd91e227125ddc6e10db61cec0e34b99800a06b45cc4bb98a8a2ede2a1800c976b183c0164bb387222e425d8c391071e00b25d7c7650ed60a4c5d6c4c500592eae07d8b90975306740cd4ba78ff22e963fb803c9747240c5d0c02511ef237447b4b9f8f7e1bca46bc8d700092e76032806d173700145ccc02511ae292447a4b979492235a5caca5d12ed2e4e50886f097231e843cf802c971f21941d388b8971b0fd45884b8b90ce1bc25c4c03511b6292c4814b87920600d2474c8e914a52e161ee8762970714fc5c0c54100192dfe0f3870496fb07b43824b7b836e0c3a5bcc1270059) (ReplayFast.packedGroup 6 0x19b43378e2b10e221bc2d685a91c620d041e182b31c6720d441d87a90a5538c61788c11069938ae46388c50cda19bc32d86650e161ca439a873f0e823894608837507860acc41c876d0f2614d47168e2b1c5f0b7c16e8ac29c5b217c42e8b249c572bfc5d48e291c560ccc5624e299c522a2a715ce1d164e35fc58a4e2997522a745488a97153e2a4c4348e2787ea2ffc3638bc9147d38964188e218a5613244514e199c3234b601e8bdd1a5938665618e17807a0f04696c66f1191285e451882710e20cc4437882b0eda1f9c3f08ba910be0dd44ba870f07ea35fc3638a051416297451a897105fa0bec035819d14d2006c1a0823714da073c434897692eb162c45187a910be0dd43f787ed0fc233cc5398c6100d604a417e8e1912ea2c3c4ca85e3139e1542473c9230fce385c4738d2d1146209c43785a3166e1f9c3f687ef11ce248c70b8d2d1146209c43785a318c20e4457182df007a04ec2d88b0d0b6629dc3f08b3910e20cc43b68ba906ea1ef43878e1d152a0d0450b8aca9c3b06ac7108d9e9a5b1f9c3f08ba906ea1fbc3f687bd163e2ca4593803d114604ec337876d104e3184464887110de0e441e083310b5a16a45708ac914ea2c2c16f8a1790d234d43878869147e28e451a8a5d1416285c4b586c70de21bcc17e83eb083a34b2473c7e70fc2385c5d489230fde1fb43de88e716522c9c01e8867114604ec3b688270f523184437810d072204a42c58ae105be222470c8e29164138665e08d7b8bbe0f9425448e78fce1f845d4853711cd2ea635586ad16c9239e3de87e70fc2248c4518e19104e0a4c3b687ef1c56159429c853b0b16239c5b28b4510e216cc2d885af001a31841988a7f162a2d441c8862f04d22bac63e8ad30682338c5d44c7d90d634d46bd89d097530bc40e68a9d033606ac00881cf0d9231f410b48e790e216bc2d885b310ce162c149876d18c20e441348ba9168e2b9470e888905be107c387885311ce1bc25d4c8671752389c20f870f1bce18bc5a98e2515cd2ea64338a3f147628d45288a0b142e274c71686f3039e00345d48c049c5b1c3c6718a7316220d0431789d1158d38a64298a3f147628d45288a2313a61d543ab8641091e09147144e2b9146209c7114e2984962e8a480ca491201389e58b8adf1c4b221c16f88529c47155c4374e21984e0bea70fc3dd095138762d88b0e9c371bc465286c69c3304cc6304e1792461f843f38b5b16ba2c9435988a3104e318443783910b16168c2d885af15d22cd45898b4f11120b7c433841f1c2e384e4298d7b0ad9248e4918e1310ba2bfa70bc62f0a6e2d0a709c8a71146210c70c885b1c2a385c7094e19993a2ada70bc8a3104e229c3f387bd10de162c2d885af193a2ae455b8aad156a107c3878de70c5e14dc559492390861f9c3de8b6916c2216c42e8b2d1c2e2afc29b8b4b1246162c2d885af16362d5c20f870f183f18bc6f34923908a210c41f887310de319c65f8c1f06620d1c385873f15b22a141f38aa3163602442cb856503ae004402d89771246030260fc843107e21cc4378c67197e0d1c385873f15b22a145518b1b0b2e075c008841f183e1bca70bce15167a14d45964e159146229c7098535193a2ac2709cc9d155d247601a8099120e289c48e4e1185be0bea707c54d186e1b326f3c8671bcd38366f2856c9c171c341fa8457185e1532704c2dd178d381e43d87771129381643c8d509c0721e444a4e018e1a1b1a6ffc37511392e4e52e8b929bfb215c3c083f51bf722546fccc870a99272652389c89bef1fc4462456b8ad6116a6fac85511aa1c6444a88e90d9128265238a08924f291c4934def9bde298a6cec6ab0e2236726f9c8790f0232146dc88949357291c4d54df192f60c624c0c995130137be5e986f09bdb220445c4deb8d561e046904de98fce23126f3c56d0de237965e989d69b17164c6c54de39b0222da6f0c7230e05377e20a856c9bbb298c4118ddb946a28ca6ecc41f1baf144422b4c3183861c9c36f49cd939a30c417e4dd58ede37326e9c7c7083e374665688b69b9f001c00585469b9b1ab43644dcb86322f6418b4905920a00d26e4c7bd107127e64fd89f89b8f21ec3b8889497db2fb43ab4dc59b7e1a226e1c3751131370643f837b113136fe65389f0972f00145cb893697c3214c10b8be1147136f63e388b69b77360437b4db9981629326dbca59187e0bea6dac81b14b7296c6d9ca5d145936c603d80de9b5f32dc44c4dad996e22da6d5c689113236a652789f29b4f0d0c06e4da58f7e368e35986f092ef25dc50883170de60e846d0c7bd118d367e42e81ab180932c665889769b3b06ac3664d9b8b5a32fa6b3c8811acd080e101881c9b331db43634d97981627124d1c9a30069365621a872f0b52121a6c9c5a910e9364603582fe9b1f075c3794d8d8b32362e28886869b13075c4298d878de6239e4738a3a9b0b0c5c6c1ca6112f7291c4bd4d8194c228565238a149aff216c0d582fb184e301a6bec9d913f625fa6bdc9d314a228ea6bcc867083e0fd46bbc56d178615326bacca90aa1274643589d09ae7217c69149d1812215c2478c8f1010e27426b8c9c510d6024447889d193a215c26b4cd6905f935be1fa854c9adb0dd417d4d6b91aa22526b4cca712d5359e3e088b69acb15140824d63882a120a6b0cc930d91)) (q (ReplayFast.packedGroup 6 0x291c4b74a1f94a2287a757c79b0ec6130436d4ead82560db2755c15d06d93aa63ca879700593a9e12d836a9203240401a4ea5850e099a751c65b1191368e20f8da29d4313043704e9f88b611741e783fc9d3b17f41c188989d370aac15483169d330ebc74bc63f1175019e033838305f93a5608f82fc91fb00944f688fc9d27190c2b64e9190f63a3e3b888969d1b179c5904e8b906a132c41d4db5919e14446da8e04946728cc51a89f69d130b744358091066a0c6c6be85749d0f26b422d4e85949e274a72fce5f10353a0e65b8dc69d03021c18d4e7f90f2225a4b2c6ab1649236e46d800491ef0b3401288f712c9266e522899a9cfb26fc4ccca4b1331275652389d50ae139ee3b78b289cf31d0c73bc5bb10ed39d60cc836a9ce71ef420a87009ce3296c40e4e6f802e16ec06e4e6d90fa39ae2f388949cd3024453a499185060daa0edc86903b61adc37943b38f921f2c01a89910765399e3e888b69ccb098c1b54e638e7621c26d9c81b142336cc5084e61903a397e44b8e5d949e28ba72dc4070db539661b9836b02522eba4abc7990ec91ece3d389568f631ec401587b29caf21ec5f9499f9492267a72ac6ab10c21f1c3794e5383da0ca2728c2e5074e0d72727cb8f15893936726886510d62cfa726cacb10c62b6a725cb6b10c62cda724c1f3065d0f1e01480270f690f161e380370789391e52989f50bfa226408c86889c8b0ebc32688ba9c8736d45c74e398122165c2b94e33909e2144715cdef117138a621e84ef09fa20da712c3b717f1388630f861d0059385630c861b00593466117822d0911345e014802b072d32660b183c8988b14443df87130ee2206a61ec58d0a992ffe187830b026601fa5dec4cb0a5528e63558d1892ef1d046ad48e79c7630f471d8975177a1fbc15988c50cb638cc3a08bbd05661fbc462865b1c7625d47198e2510721e4c3b6870b11ce39046c38ba912ee2ae45a88b1518c20e544538d0d0bc22c9c42d8a3892ef25d471d8e4111ce2ef43f782b3077e231432d8e331b0e389441c879317521db43858977107e21a45538ac7159e31841ca88a71a1a17845648a3987ea282e2cc8d1692ef25d471d8e4111ce14f45ee8bbd0fde0acc1df88c50cb638cc6c38e2510721e4c3858977154e2b1c5678c61072a229c68685e114162b224bbc9751c763904473853d17ba2ef43f782b3077e231432d8e331b0e389441c87930e1625dc56f8ae7155231841ca88a71a1a17845708a0b8b3228e24bbc9751c76390429e8bbd0fde0acc1df88c50cb638cc6c38e2510721e4c1728a0b12ee2c0a51dca3b10a5282e3c9876d0a6a282a4bbc97706620cdc43985ad14e125de0eb8e41177a0acc3f788c50cb638ec4ba8e331c4a20e43c98ba90eda1c2c1d0853d11ce159c18b897712f229745288a0514762ffc70a88a11a1a2bda5ffc85b17fe1b1c1fa8b0e977b38ec5ee8e4112ea00f433783c102aa057c4628c451c4214fc21f85890b5a2ef464c8d878e6a2bfa64cce4111ce361c0fe8e3b007a19bc65a897510e20cc41a68e390f461eac5688b5b16262d745748a7d153609a45c182e510d2075c00886b30e2e066c4bb819d14ba32626c3c74110e20d1c55b8b830f4634d60dc86dc977b38ec01e815f0cde25d4720853f087e16242c5853502aa311465a83c117ba14f44738ba91b0e1d04438834715722aec5568aa9154e2acc55a8aaf07ea21a42f1885b0a9a2ef469a4d879c7600f43378e4102be25d429f843f0b1216b42c5853502aa31141e08bdd15ee25d4720853d1c7600f433788c5196a38a47158ce303fa2ea471087bd10b6390c41388a5026e188c0158b8304d2066c0ce8e0f07ea2c5458b8adf15222b1c43481d71b0e34d2721cce310e20d3451c8e39914a20f41c982d69473216c5d4876d11421ea431181350622067470786c907ea281458a8b1715be2b1c52e8869147234d2715c5e11c53228c453882710e232741a64c698a9a30bc22c4a0b99c62a4c42d8e2891cf14f471d8c3d1c8238ac71c8e3b12ea2f7450588e70b16168c2d688a7114a17843d18b5b16862d745748e2d164a29f435982df00d615444e28a5d147231a44348c1315a1390671d87e71bd231ac39488c70cde38fe2bf8c6f0e0d38ae71d87930fc222944638bdd1c5538e671d8e390b4638fc5054e399c7625d471c876d114a38fc4734e399c7638e471fcd2d1c7b1fbc1dd88c69c7321744ba8a0b11ce162c45385e11c7138ee3368bda9c732bdc71c8af50e1e2c0271ccba91a2e38de1fa8af49c6b0b4c3f7883a9c6319bc336803c941725d447388a50f461e4c3b688a70bc231ac437870b0e82209c46288c70cca196c336866f1a1a00f471683bf1c5e2bfc5d48e2903561b245058a3513962bdc57e8c4f15e938665708adf15ce313e2cc8d6e92eb16a462e48e78a7a239c09b8e2b0fda1fbc3f38975005600f433788c902aa057c62285350c4525d6473813705e20e5a491c7350dc5239e71587ed0fde25d4446856711461e8c413892310e221bc19885ad0b4e14f470b88e6942f0f04464497585be0b7470c48e7911a239c2c587e10fce0dd44ba8e31142e2d6c5a18a7d16ba21a403586b317fe313c17e4a178fce0dd41fa8a17168a2d4453f85e300d627342a64e31911a239c3f38ad1142e2b4a710c8291c4138ae46288c70cb6) (ReplayFast.packedGroup 6 0x3d7e5708ae70b1a218c5728f0d0bc6274c4f98a5f0ada15c43438689117622dc26c813f0556239447d89a5138624cc7b085c713c6272470c854d1ebe11141fb87c70a293d8609f8047021e03ba7afcae115ca2b9c2f18e190a9a11141f784269e873d6c7a14f5d965e218c58f4f5b95f2218c5844f59868621c27a1cf531e862aaa7abca0709be3d544ec82eb11be3ce44da88f90e2212643bd8a269eab1aac3588f389ea722144458b4c9e873d0c57b4f5189be3ce424c871d07e612c43654f439e862bfa7a7c4df133f0fec4cb899f11ae1adc2134f4d8ada15c426f84470d0e27c461288bb1d963d2e1d4891c9e872bec5478f4315f23d262c68afc9e8f3b2c7a2c9d914bd3d0e7838af9193e2bf278cc2df140e30b463289d90d561abc3588b511e320cc4438870b0e5e2c441fa854d1e831b2c2f08f3b8eda228a78cc2df05fe3844036806506ea0ddc46f88a711f217847964c9f85be178c79d89d313e615b42b886870d12136409f8f1906660ce464f85c713c6272479b893e993f04fc07480ed02da327c04c4f1989b206ac7a086af0d623cdc4e289cf132a30fc2e385c51c2203a407684ad1e313cde35886af0d5615342a883f500ca3cda7a0c1ab05be24fc4a0885313c623b461f85c70b8a154470880e9095a01ac1bb8f3f82da3cf6471893a9e77178c16f8c2d137627642a685510b8e171435586af0d621ab41fa83f700da01ac03280eb1e7215b465389f10d0e1a2426b89b782da12644db893a9e73137c79bc4271e6b00144d24f3385be30b44ec8f310a9a1aac19883f5166e2c3439788709e630b7c6168c6513b20bfc70886af0d6201b4032837711ae23d4797c5f51e5b0fdc2a64f2b89323ca646f89b49e4f2ad4792cab30c5e2ac2791cb23164218bc58f4f218d561ab478e862f1e3f2d443f88b529e3b2ce43f88b369e231abc7884f1b94f63c5453c4f1986ee2e6a78bc93702d93c562f186870d12137447d893b02da043c08b85c70aa227244f14f13925e2e1a788c6b117113c3e76c8f0d910a220c5724f0b910a3b62783cf071e122d043218b329e1318cc31c8b309e0f2d6459f862f16993c1617283169e0719bc01e4f0189e213ec2434eff951e1c6c5824efd84c6396277dc50f0a122e8a77cc46f08e620da77bc0910ae93bd656a877715a13bce0ae81069de3102c3704eef85760afc0cd4eed83e21c22775c2631d521d92774c03b09ee1dac51c82649dcf1cac3804ee590fe21ec5764ee382c202c2770ca6f1d9629b276fc4fb0885351635988611a893b765a985e7168d3b6676c8adc9db70e9c5624ed99d962b12768ced11daf2dc43bb8b629dab3b2c56b8d6715a93b4e3df87549da32dc47668b629d9f2ea43bb86c69d9b1ab43634deb9bd62db43bb8b5e9d9721941d388ba9d931444008845a9d8f13fc4038675806e19e2338c675007219c2762c87f10f22bca713c1610159387642785711c0b35f418d4df382c202ca5f2cbe516a537ae3b8878116b935e65a785e71685353e53c8091159934fe43e887f15c929160038a44990b0dec43f87811496322444b4a5d8d562762528c76314721eea51ac1971469292e0d58c0c94931c3454e4a4795a20d0c53e4a4580ea290e187830d051e0722520c5b1147f1cbc43a4a3d8b6228ee39c887494731d8c143876a946b0a0c0e34a2783523012501c8cf1be5280642d8e2693ff1c4470e49fd90b628e24fdc58d1a9d27b642b8dea93cb163c6bc49e191a238124efc70d1909264e43d8d3e804b264c012400593260012490c993124100d64f68034923f27b448f48fb944e23ea471ca2711c5238651388e0936f289c4db490d948a243246fca4511bd251e5228946922b291448a48f3948a23ca35eca4b0d7926ce52589b292b7292c4ad494594962512489ca4b122524d6524893492b329244ac49199492246249fca47127d27665288a3a9213294448449bb94a227824c2ca511309265652e89de855b26541564907932a241a026c995009926264ca898892572654495412393f6048a47fc9fb11fd25a64fd89e492c327ec4ec44eb946a13aa0c9ca350325214e521885292832904429493f947a214a49eca3f10a51af64ff86bc926b27f435e490f94061af2486ca010d7913ae4dd84ea85df25a417742ad92c20ab20c9c93f0325242649e8192920f25040c94123926a048a026c90f009923fe486804c806b242401a48fb920e00d2012c8ff004923e647c802491c723ec012400591c60012470c8e10009237e46f80049b9721a46e54cdd90f63372689c8891a25382e42d8e0a9be71c346f94e278d5a389a1d9c7c7076536d64318db49d87219c2b94d7f8e3a35fa6fac7811be9387642e8e1c9c1f216c7074e1b8d56386a51cc70f1471353e42b8d4e9833219c60c4e33909638ca6f5c7131bd535e642d8d7880cf21640334e9990ca3a62722c8651c893a7642c8e9c988b23546224e3990d638e2702c8631c0932164308c849a7f215469f4cc3910a330a73cc34b1cf139563868e549cdf0d2c7374dc190b237026cfc7111b3d303642c8c0c971f22145c74bef90f62fba136c7391b25093e136824e9c3f130470f4ec18e7621d275fc1370c563af6015839e9d7713fc278883a9d7320d4279883c9d6f111c40d4eb589461fcc3b14eb387b61c12511ca3514453ac600b80de92df))) (q (q (ReplayFast.packedGroup 6 0x2be42c585930b2a0b7c7b58f5714c225ec5478af51db62b147938333062e075c5804f798e461ce458a45e59e0e2be47a985e515f53dc61d383188bcb17945474f5f8d661f444ec8e1994be22da2f2ce190bca1acc35c86bb1ef21c8c43788710b6616c47af87a31ee21b6c202856111560a3c1a681c7032a355c3818f7f89fa10f27afc7471ebe15b44b08a651ef7359c5824f5f8e46152420a8f730e0a1ef415f88b7100a298453284d512de32ac4fc85390ae23dec7af8b049efb274456b4f7b807e0254045800d03e629b27bcce191d0f1acc58045e58bca2c143d187350db63a1c635856111453a1e39a87a30db60f9c5808f79083e1c5c2b689d712c226b45328457116e140c3de88328bcb3a1c5308a6314ca32ac6ed89f90ada15c420a8f790e3e144420d841f1b161a3458085e90bca04fc7b987bd10460b241658ba29ef32bd458184090e721e6436d4e87917622dc76d87bd0f8e2c043918f7310e221bc20a83430b6215b457a8a7113ae1c7c28880111d0d386616f85491c26276466c8941082a274c4f98a5f12d625a42b888bb116e38643de819d1ee63dc47bbcb011eeb1f1c5824f738e461c027b8c7a31edf1cd436e4f5f800a235c4d28911084e362c2f485e51ebe069c47a4a298f461b6a0c9caff0ce20d3c51481929edb0eac1d48ba294533c1c57c8afb1452162c7b68ab50b2616545568a6b1e4e2ae43558f5115823d4c5538f5705ca3d127b6c58b15fa164c2ca8b0905be3d4c7b58f5714c224fc3558b011e4e2bd27b5c873068629c2514ca2915f93da65388f678b663d461a18872945328a45554f2981da2e6a514ca8f1ea628a47b382df1ed606ac7b486ad0d621abc3558a6114be282465589bb0ada171c2e280ed1e523d427b3c2df1ece3dae4ec8a5f1ed322ec5844f678bc22c1c58486b10d5e06ac16f8c7f14c2297c4b78cab130a15c44538375060238441ae804106660ce407588db12360262514c1ab05be15247a98a2919b225044ec8e1313e225ac4b0896914be15c45848e1982960ea445b84e711f6240448b893b1ebe171c34480e91c313d7e16f85e90bca23d41bb83011c22010419c807094532c1c35886af03560b7c2a48f53145231944dd8f5f0b8e03a407683530602384419c807111ae24427afc5e10356229c1ba8e1106620ce443985b314e138661a9816d06723842514c6ad0d5e1aac7a989d313e6297c2b685710296386434384d916120ea445b8f13006a362c51487dc9c33274c2b8856d1ea617a470c4f57869e3c3a70cc14b14be1abc3558e191e262dac58e8f338b623c9e397886e9e270ea445b84e71346109a70cc41514be27cc20d8b090d621abc35583a9116e1ef4580814b0e021ca458288fb170e144449d88db0d1a022c0b641939e260e8470c819315b93c864dd85c71ec61712124c3c10079064e0c98f231e3e3cac1244f1f969e2cd43178b4284933c9c16f83a104923d5c54a8b31166623140d585e31e423ccc66c8979138a3c7a7abcafd0c5e2bea0c9c1931e57222c57d4f1993f215b464fc99f0d0d064e1d08193193e2c945a7858d1669327e57b824995f2162c2c7858d0b222c4454c8ab514f6231416f887310de3c6419883430e5e27645678b5112f22f120c9cc9f164a2a6c5a78ab7166a2d0c46285e305be064c61689bb13b215442a685c507b2019425782490ada329c4f8868709ae3d5c7958b5a9eaf37a43f88b5f16ba363478ec6bb12330fec002899c8493178c2a684af0aa201941ec8f1d133e137c4fb8ddb1e560f643de8b5b1bd21fc45af8b5d0d761d2c79c844b1035064e16f85e313a627cc2b685710d0e1a2426c813f1e3a33644a0893d138a25a42a8854d0b8a01ac03283cf088e12cc1fd8997123226c448088d7013212640e9819f0492064a78ec5e30d0e13641eb899f138a26542e385c501da12b478e8f2b8d6e1acc7954f1d87ae2d6c6f487f116be2d746c686bb1e71267e1eb84d90aa2153403284470966267a64fcaf70742327c54a8b3115622ccc46281ab05be178c79989791e3e271466c86ab0d5a3c7278fc5510a9a01ac1fa8a77161a16ec439886f06620d0c3978acb178a2cda64fcafb07422bf455585e305be327c4628f5713b22504709897913e623b434384d91e3d3d5e35586ad153a1fc454f4f1f8aa2153403583f507de29a454885bb10e621bc19883430e5e2a2c6e58a9c9e331aac3568f1e9c333c6470c4f4f85be276270ccf0715ce2b845798ae915522b9457185e30b1a3c3445d8f5f14c230b44dd8cab1c3230f42a885c70b8a11141f7806d00ca3d8a78ccaf71e0e2be47a98afb1e322d3c55b8b630bc6163416f88bb14c2297c53289c9195624fc4dd89f90a9a15442b683d70b8a1a1c257844700ca3d3a78ccf491e322b045448ab51176178c5308a5f14ca272465589bb13f215342a8856d0ae2171434483f507ee0fbc08b80411ead3c6678c88bb16b2327c5524f1985be298452f89c9195624fc4dd856d1e32178c2e284df1e6d3c665ab8a9903563c62789c8c91e253d964ca8a1d1e87344c3ab4f139e0e3d0c5738ae115e62ba45548ae515c6178c78688630b1a3d7c61689bb1c3215342a885c70b8a11141f7806d00ca3d8c4b08ca714ca27c445d88b70d12050427182ab1e2603ba7b1c56d0ae23d540a289d901de3d8617088df1261) (ReplayFast.packedGroup 6 0x1844789901715fd3c4e45383751c2225ac653897117922a3c7f98a6111760eac3b682df13fe2c0429e8af90b1a15b466c84150d5e1c04789870b20470fd4365502195ea407e2d48f26a03b31845c8900e9fe728244b78e1106ea3fcc45350138f7a0d3c45288a306ea17843088e11072e25ac4b9826b0516309447689f91db222ec1d583a9202629c47fe8f6b068616ec57c887115ea30f41fa9014a027166c344868702d6140c77d88391609400680081ab202618e480e901f0f321e8c29e8b3b0f822ce280fc53d166940760d5819d20372bfc80a86dca0331f1c580501385be0d3c76c8aff202a21c41a18a712026405e3cc87a31ef73dec5815013914a228c1ba85e12025405657f8f870e6a3dd2809c06b05fa25cc4768fcea0232d7c3e08b5ca00340140d58aff20021e643d1900f96061f04582500183562bfc0ce82df20023e1436e500d8d5a2ce2805c3f50a9d402639c886ea00f073c6a24fd79fae401631c8ffb8a7a2be27fcca711ff62b127ebca8f116e2984504896f20063f5c7fc83ab116e067c0d58a6112de400c7f482df14ca27e452f898514122bfc8028ff30f321e8c4538b03160a0dd47f782fd06ba019409e88df11f217d4287868aa00b297c4c28a6112f60b7c452900106ea2b141ae81450631400e1bb81a71c213f5e5478fd7075222dc530896f1fd2282416f8edb20063fe670883751ff1400e5318ddb03562bfc800876d0f462c1477d820b9036082c410500194c225bc45288a306ea178417e8f1900d63ffe57c8ffd94e23fee2d68f6a9faf16fc54788b714c2297c4c2896f1fd20b7c7fd83751c220bf41ae81ab00ca01ac0788933125a24dc0b68a6513f2238c2fa86890b163f5a7fdca8f116e29845048ff9914e3fcc4524ff78b763c9a7fac5a909113fce3b68611176a2e4463087af16062c1457f86ad03561c6c3644ff18e6a21c27f7c6b9127d3fb66ed89ca9fd702445344fe985be0de403682fc8eb31d5c25887589fcf24bc4ad825106c2010c0784fe5802211727f1c7210db93f860d586ca9fbf064c7eec53715ed240e15289029b9b37345944fd9972222927d8c35306b9064e0c98aaa9f370fd45564f8b8d6a1adc5c44f318fbe1c020c9c19315f90d4e4c48a6683272c247d8819306a62a3a78dc5f90bea2e821a9cb071ea63cc47e48afb1ea622dc3de88bb07520eac16f834f15ee178c7c583531fae162c2d68a7d1e363e6c4fa89f3150224fc4dd874f0b890d4e2f182df067201ac7e789c5139e265461f85c706a60bf27c5c1ab1f16162c2d685a91fb23c6c53989f507ea3f6e4e4854c9fb30ce461a4f8b90e60cc461a8f0f9ed63c3a61ac06b186a3f3a798cfc915f629944fc8a6113923cc47c58af70bc63f3c7eb858b0b5a16a43438a8114fa29cc2888f8f0e6a2a0a7ebc86f1ed63e167c38f8515893f566c68a829f1729844e48fd50b16297c16f8fc114ca27e44dd8af70bc624fc2e38fcf0d121aec07480ed1f152e5e5cb816c9fab0b7c4378f5f1f0f3eac57f4f3194c227247988331067221cc2c585ad0b5229d453985e31add3cc60d58a5f05be276453089c91e62162c2d68f869e63297c57b86ab16023cc47938fd38b322bd27e8c5110b3e1a1a7e7c59b1a453f365818fcb914a229c30f8b909f9318cc57d4fc7879e10a27e2c5110f82206a7e1c5a310dd112622484470d0d3f0635c89d89f7f0b7c7dec6b313b13eee0ea81d11711142e28586869f731b7c36d8291038d3ede683852a9f6b028c1954fb3843608640c181e09f6314d40c94faf95f618cc57e4fa58f323e9471088a29f5b075c6a24fab8e462c027d4c68715ea14445824fa796da144458b4fa58f5e229414782850dc21d943b4840509f234027d1c4991f4326c447a4c9f8e461cd47bc851116cd17967bb88b68327064c2f28c9f160d3c662c68a6114ca27246558f19127d3e7e4e3854c9f3b27e43434f9b8f321d8c7ccc8a31f2f22945ef8f8c993f327c5844f95930e278c689835a993f327c57c4f8b91c203ac49d816c98e71f1c6398d8c993f3c1c7a98c9f15563e3c7838f5305be3e2c2c58f4d1e4e3e542c68b531ebe2d427cacb271ebe2ca27c5cafb1f162bf27c9c55305fe3e461f3819d0dbd3e2e16f8f8f1e0e3d4c7c58f5f16053e3e3cc88a3114a1b6c2668f8d826e188a7c5cf071ea63e2c5808f270b763e344e98c2d1f0d3e36580856d082a3dcc3de88b714c227247c3ca711f0e2bda7c5c34f1f162584532886f10e216f41a18f0e9f1715b420a8b011ee61c144378871057e16f41a181f71f03002c0ca8bfa993f1cd439c8f4d193e2abc55a8ab31f022af455685e30ada3e266df8d8a9e9b3d34591858f16213d362c685931615327e39c87230e6a327c5878b491ba62d1278acc15116d327e39c87230e6a327c5aa8b511ba62c4264fc2df0e721cd435f8f4d1e2a327c2b64f1593a625846168a65116e1f1c78a8b2b1f0f01ac2f18550993f107c5858b190bc61f1c45b8a6114ca272449f89f9193d3c564b08ca714ca27c445d88b707560ea43e38f1516553d363918735164e3de45b385e31b1a27d44f989c9195626ec2a8854d0b8e1714035806501d63d322f2c1930bca2c1a7c2cecb074e0ccc7c1c1d71f05179658485e515553e0e6c18f049f031c8c39c8ab9083e2ab27abc41f1bcd179657e8f070bca)) (q (ReplayFast.packedGroup 6 0x225a6eecddd117143060eb8f0483a31adc0e886f2a17f27e434550bd883e115a85dc8f311f142e608b8456a16f143c25d881aa16b105c2b6474d83221d32859c3ab075224044de85ff0c023db4850878905961c7c2898820a16306ac8239028a15f16ec51d4c2391fa257c1bd82df184541261bd888512d630fc6128a59116e370444b87cd0bfe18043c48f6c854b293461288b9006b0b7c526898306b60a9401a88fb12be24cc82450ad8dba1b8439c840c991332246e04ffb9ff62bea68dc3391a35426e64482fc98473034611909aa15714d429b8f06a1531cd45fe4def8fb210746f78c96a14f14dc57d50a59602399c58140018002010c82d8250a147082441150a185961e2440e509f8e1621d284ecdc11b521a1a08bcca7134d007e00f82df022e043c180909b86c2067c12850998e4621d284bc5110f8e206a84ac72f18e928fe2dd8a3e9b4f028c2d68da6a12715140065091932a27c2847c3391a62400c5d04ddf9bbe1c12846c1f3211714e429d800ca0b70b7c1bb905aa1131e4436d50878dc2421651a8768a0f7144483d507f8bd241fa841c6890d0e04fc0b6850f1e7942062c985111b16046c34647738a1a1dcc40d507f81d2171a83ec4990b9941ee38f8fe4a0f3004422c507783ea1c2283ac3e71fc941ce0f783289f8f004422d8fc708b93a5616f8e94a0e31c9463a490385be0bf41ae835b00ca0524481506f8f3222a274ac3791d2941b678d8b86a0d72e1c4ad82509a630b7c1bc8d30a0c30df444b827306b540d61d583a9170d02ee05d8aaa9fff1e345134f7185ca3dc27b4c8bb07520eac44c88950d0e3c4c1be84b717453c5e5298a4d132a171c2e280ed06b2138c81a49b7897e14aa05dc0bb1611123605b8688832712342e240bb951e02ec7ff834f03263b141998339136e41845a08acf14f63d9c78b8b23117617b47b45061869e3b148368acd14f2418478b8e8d20d53da665b8dc0936f2bf405d833906623ffc0c98f69136d41865668f6714f126de1a78ec51d1a37045298a4d14ae265461289f915f618cc45b8af70c6627241d582df127e17142e384e30e9e0f6407489b720b3162c43949b78a9a1a2434384b3136d3c5e7f98f069d1b17dc74640bb951e02ec57e49e7930a279a05dcfff069e064c76280bb20da2bea05dc0bb187e29646e08f0f8bce2bea05dc3a907560b7c1bd900305fa2bec2f386331b82293452b8995184a27e4787906120de16542cf80bb20b13c3e6e08a5713f22934612834f1e2e162c7874f179e261a2448081171e2d41be3198f130d0e2e1c5d084ad0b8941b62f3863320d7370465b88baa0d305b44808936a0cf051402380f0a0cb075c37b4c718d561c443664c23828e412a4f3c04306c22764151874c92db0b7c1bd8dc1112e12f46118603022a047c1ae82fd12de261a033c2df06f6370444b84bd12da180c08d811f00ce31c406246038c06238c4f3496d834e400c13c896d0435418e82680f1028a15c2830ce9d1912019a611c2df1845142e2fd850a9fff3ffc7ee4f699ed23b6a82fc8e9112d417602085708ea323ec3a88917000201c282dc1a7060141663458efb15f22bd44ba8b04a0af2bdc82ac53515f11d363a68250a0a71024371475191f62e1c48b8fe700e2010c49f875106c141467089003209f067c5cd504d808e15c2825c2df20060bf44718043126603c27ffcfff1611410e0a086889fff064c1a78ec51ffe410c57e504985be294c526896f127e260c1ae835b03221d44128801f034e03c4823c065060140f616f837b208a31645308a5f12de293c4c28fe9200637041ae85ff207a24b447a504585be0dec47d8901126641146e088970bfe180447a8c23a00609cc611896aa08b0b7c5298a4d12de260c81e835ca08717dc6e08a4d184a31fc7fd504180da154281fc06d060140f616f8fe905fa0194078503b80ca15427ffc34f03263b147ff8afca0732f4c49e503790e61ce42de4c578c96315a656c64b195a325a7ffca8f0bee370452b89f9149a3094529896f07520eac16f837b1ffe0cc419c8edb14e240dc0d5830100ca40e42c5859919b221dc57a86ab0e5e2c0281ccf13206b40d45c350379fe63d6457c901513c140d6814893e9fff17dc6e08a5713f229346128a5312de27241d483ab05be0dec7088fe920060bf40cf806500d640d42c68fff1db540d61f68f138c7a3c4a1f6c90107da2e1a0c9c193155540ce3568abaa0632af43e38ab8a05f2aec3e08abca05b17841ba88a6a057229c45287af17690fb647a83ed11b523768148cd90d9a0bac46e50298d621abc46d50278c7215c20c9c19315f940963e88b529fbf2d543e08b528327064c583468592e624a44768971135a01ac2cd801107ea35bc673868508b93d2e0cc826491e30eac7a541939fbe064c4789017910a2c22478c8f11611404e2dd9008a00327342a84ffd99b228143644ff38b5a3d427ebc29f0552084a1f6c3ed0a993c4e26e868691e30b7c5478f1306620ccc19c88f09e8327cc6c648f1958a29c47fe8f6b0b7621c457c858b003a2bd438586391e8227d453088b7202a06ac1fa8fd70bc2229c451876d203a1b2c099812f140a23c406a4fd793ca3634580872916093d063858a09139232ac49f856d0836107c7c381ab07ea3d0479b4f139fae401454790010f7a404c7f98a61203a) (ReplayFast.packedGroup 6 0xeac1bd80bd0f02294c504871b03561b243578fe112de0b7c1808a4d132a260c52a8ddb170e018448989b31e2e246c25c907c80c3282438d81ab0d921abc3588fe112de0b7c1808953170e24144cc9029060601840f0875100460b2c1fc882508a608520c9c07106620ea41bd888505be370444b90c90f0e1e043b881930be637c447e88f50f9a257c45b909f017a298452f8a15130a07441288361040b03b446b86b5127d064e442837b112e1e043b887872192370403883a90756064c3008f832092238c47e893312be22143e688b714c6376c52f898514c2285419882df213e02f40e8825106c203c40328301040a082437b84d91045064e198888505be19f4301811f022a427c05e87c7116e298452f896f142a261418081d106c2064c83540bd866202f20c9c209040a083419888850f9a22dc5308a63142a376c41184d90dee02f67c3887480e30ea41d5837b110a0b7c0388a53149a25bc4c18995184a303417e9003116e359c0cf87cd170e256c12883610222010c5d08fe711b617c40c94071910a0dec44b87710f0e370486483a707520b7c4068f6d11c623e447e87cd122e0c0c4af88b714c2297c531895312de32ac4c28c0d05fa308c0cf89e70bda237c0388491127e0f5c35a84eb03c2205c40c8219017a02e42b9905686a70dec6e08885112e43243b8880d0f0e0ea47c190490f9a308c1a988b6901b0ea41d5888505be3a5408a897112d623ac4c18c2506c222dc3e68813101a41ac0cf818b04250a96152837b110a0b7c6e08897219218042ff87810ee2238c47c8ba112662e1c86d8a6114be32ac49f898506b60d7412380f120ce000c2b9841f121943b6324864706f6221416f8dc12192170c2f885f306ba2e844c48b8714ce436a7d8c37b110a0b7c81e904b1f62436a822c37b110a0b7c4c18c2506ba436c62c81492089428e7b6903f041a428a875c3a9075624044de8f6d0a2601b42c78550a1d324bc16f8021096615540328fe701e206441b0420f9036083c41050e58f02206a7f6c8f114c2297c6558a4f0ada106c82d48f1a0920e9c44288b71ace1f1c3e68fed20b6019452988f113a9416e4428dc121923e0a7f6d03506f6221416f905b0602067c0d58f831b82294c4e4893f0aaa0f4c35e4f838c0217fc7b64df18be217cc7b6493b949a26542e2491b81da03a4038411b82362a3a3b9c8ed1281086e30a85650d521a8c27884c710de11c4296411b8176086c583862d069e046c2d385b50ee623768738af88ee7182445188a71a2e0a4c1cb8129025e177c35284ed0a59046e582862d110a0b7c1a790e521ce246c3b9897112d625cc5e48995184a436c57d8af90236191c3248aff170e06ac38d8dd513662c0c29a8af7219e237466c800321aa03b43558499010e2c042e585891e4e10ec2f0869f11461e7c296411b98420d3c31690e521ce246c3b9896b184a436c4b9892911da221433e8afb15f22c0432386490f8e23ec4378e4f12761ce47b58af50a6a2bdc035859d19ce046c2a8491b866221ca3b9d0e715f6191c324877320aa2bdc16f888515fe06ac38d8fed05fe246c5c3903500d6019404d90db1ed629846f88ac48ee71924323867d20aa2bdc610888516021f1c437873915ea1dcc7b58edb158a3e0c72747738f8e0b7c4428d1b06ea307458186b30ee624fc53090daa1cf190c57d50e58c121a8c45188a721c704bc6eec293072d05be4428b87206a377208dc11b02dd438638d8dd49217242c3274f8586ea384210dc0bb160e2214582821b0b1616e42d785a70b6a29c457b8af915ea0ce4035871f2012298445d88b71f0a1f3457f903507ea30cc7f65009802201ac19c82df1392249c4b7893f0aa6030417f8d3120060fc41e9808b209d3e1645b8d670f7a1f1c5818b010f323dcc3b183e109ea10f210dcb05110a0d3c7c28aff03561c6c10d8f6b1db22b145308333141225bc6ea8e1116060dd47dfcfd90c36229a10dcb051f0a2bfc38d81ab110a0b7c1a7833904362984504896f1baa384417f837500d63f3457b421b86721c6c0d588b71ace1f1c5808f2715ea00447df8af700d60fd417f8971179223ac7f0881304353efe30a8fcd1146345c80e812f0d461aa4278852c9f0b1afc7df88851f0a21ba7dfd0090d7e438452f8a6112de221416f886f1ed63e1c57a90e315f214d457b8d1b06ea30747df8b02a1c732ac2cb8d1ca1c3221445b901510dd37560d58dd4986730cc2a950df916e359c3e38b64a1bb324c6b3508f86a222e27f6c1ab05be400c7f482ff17420194867902913d72f2449e47738b3a2e1c38f90031fd2423c4f58fed0ee5436e44283a90f9e22e2626c7ad189943664d78972a1af0fc422b50d585be019407688fea1a71f0445c50d1804a270a81fc2df06f240fa867c3f70f063f82866c76f0d8d243e002890e93d723ec5c389eb0c9e2e841f885eb0a9915ae24f852c818734c40089003110a193432590cd11721f3c47d8b871276423c0b7850d0ad6030a866c8b51eda143440d84bb1fc9432e2c98d1c9f8f167c7e34ddd8f9e0b246ee45fba19217f447a85fb0f0e22522fec5fd06fe22621fec3fd133623e2864c37d218f1e2444b50c5995627242b880b70aa1080e72a878104063012861ca6114ca12364e48cab13f2154424685709f672404482896306063ecc167827906fa)))) (q (q (q (ReplayFast.packedGroup 6 0x22e40f0814f0e1a1aac3c088551036240447289bd134a08243638bc914aa225425a867f0a25082627283cf0966109431c851284071f1c38686ab119e21e43c0885514c2297c5318a09142a293c6ed8c050d8e39541018895112e207413d84b90536048447b42058f8e218438686ab119e21e43c08855040a22dc5308a631412376c75b86c6840b08143e388610e1a1aac46788790f0221545188a2f145a28245278c25180a1b1c44a8897117209ec1f9812103c206465d08190840b1f1c430870d0d56233c43c878110aa206c40e850d088e1b1c5028bc9184a295445c8895112e07840c8812104ee2e820f0c7c70e1a233c3c082a7053a3954508881c836321a45ca8cd906320c5c35a8089011a2f420c9c85f06f617b4800419189ca05be0a78b8682470c64153831a8237105c2b9411583da0d0411c40c380ba0b8c17e40718e7a005c24240678d662e7a030c647192d00d63ef870280671db43c98dcc8063190c59a400180022a3a011c7cd0836374200fc1890361000608d80bb0cfa0004582801f006216e42d785a70b6a0b7c1bd858b110a008c19c8a7514ee29cc030864d0c860a92011c2df06f6162c442802300c200cc5298a4d12de260c6128d1b06ba22e453b81490c8600d2019c37b05be370403885ed0bfe18044b58d1b14ee19347d8403180620cc4019837b110a0b7c03381ab0e361e0444b8a53149a28244b78983184a1b241ae90db18b205248588b8680cf00c41988339066600cc1bd888505be19f40338a5314aa29344e489531bb6260c612835b06ba436c45c8c5902921f043e38035170e240448286430b86256c4ee8303127e064435e825103c20f4c0d38789059615342d0871f042a1154412406780620cc4019837b110a0b7c33e8dc1112e432487685ff0c021dc44718025174223d449989c31ff619343258b870f9e0b2486d8a6114be298c50a893f130a376c1ad835d03260a840788003126a1c5441186f7083e144a019c37b110a0b7c33e806714be436c45c8c59006606ac38d8781112e294c5268a0912de260c364830106b60d740c886af0292010c5c4406786f6221416f8a4f130a370444b90c921da0d743c381150c0500ce80a88748063019c1bd888505be00c4061806700e225ac01940719b8217b4822403380ce37043008885190a17fc1bd88970eda17b416f8c0d033a3ec4442814906ba2624533901b117100c644280310066191c81e406786f6221416f867d00ce01c4061ca53149a25bc4c18c25181a400c1ad835d21b622e40cf81490f8241aa038c88521da25b2033c8850c8e316465b896c80c3162c32584e509b633cc53b871f0022346c86c845a8047221453a8b1f1616190c38f801100ce294c52a8a4d124e25bc4d58ddb184a030a00fc001160a01841bd816f14a625bc5268c25130629546ed8a57040a0ea4442867d04121e1c3c4877100e2008c32390351eda256c036801f01d2048a011c67d040a05bc5298a551bb629344c18c2504121e243c3896f116a3fec3258023214501c645a867d0bda01c4859420986f625bc4e48339116a0ea41d58885041e137481a90b3120226f44ee80230c86082c289871f1cc24284104903f1741082e259850d0b421532011c3ab075223944f7890505be0dec45a90b3206a2724442864f127e082c25980230aaa3fbc35d806511bd082e1d483ab120226f485985130e3e42848754023804643a2102c8b507520dec44282df0cfa05bc5298a55149a25bc6ed8983184a346c7f48c0d05fa400c0cf8065040a083410587870ee23db43238c22841b27241d483ab110a137481a89011eda0fb446d89dd0a1a3fbc2d086431fcd081616f837b12de0bf403290031fd217b42ff8c231fde41420b7cdc120b617b4038c64b1ff501860008af70a6e2bec017c64320a900061bd888505be00042c585b90b5e169c2da806100e222ec5308a5f12de32ac52789851b82225c864835b06ba1e1c3b8811511c624cc017833914ea29dc2f69062805f0b7c1bd811511fa257c47c8c0d05fa067c0218251005e412c46f85ed163e42d4585407180e20ce453a8a771fda29ca038c2df06f601c45298a4d12de309457b8d1b11e229da038c88506f6225c3b8878721923704642880d00e237042f68352817b24ac4ed4071910a29d458588f91eda1c7c008899b0f9a141c45b8c2b1d3d01861bd888505be2a0c5958b3b16320ce468d806b201200444b8896b12e633645298a6111d6329c47688bb1d9622dc2b6855307560ea437584e708963eca000c37b110a0b7c33e8b0500c222ec5308a5f14c627244b78a15149e26146ed8dc1112e43241ad835d0eda1e1c3c08771022a238c47e8ba111ea01c4499895f137e02f42f680010326094401787cf054224fc078800300ca24d438a86f702de144c223844f0aa5064e0c8893e800300c4019800101e102f608a88f5142a221416f867d017a180c38a87c703a20812038c96f05be0dec17e8c0d033e067408a89530cfa238c47e8ba1122e257c4df8251005e00cc3e782c90542412c2f6891b00e21c2c41182190022144a038c6dd15fd0186582819300c222145268c25116e1f3416f837b14a625bc50483a907562e1c03881ab0e361e0485886c880e3064c4428a4d184a22dc3e380bd00e101864428a4d184a22dc3e687c71ace01c419c83a9074e) (ReplayFast.packedGroup 6 0x211c69e5111865a4444195518d90c237b28c5c00900fd46261318768a3030c3c18581332301461e185918587120e2c0165183861e0c2c36e86df0266133c8c0c293005945fe0b1803ca2fb1cc4614517b912a22643c3837f11e945e6653856ca2ef0d1c1a48018a2eb16f400c84829ae716446b951738b2e3d5a8b8c76f1a4145be2688137005924ce092810691f726ec42d88830b8a171c45d84e3028e010c08882ab11f624145c3893311be40a407782eb13b145b68b4861b1c2a31848b5c38f114945a645388a3072231827ffcb91072a229a1ebca0912de0f5c36641eb83d61c0a6a1c8550f16350a285c8551ffd141628586870d12141408c8ba29ecb221c7b251678e061c0421781f3001945960128a250f1d458e02b8e26a0b70b74435885d20b5458628785f52285457e194832d02be02b2478c48911e212128aec05301010f5e42183d6a2b72ab455e8ab10e26107c6f387bf157545664648e27065d4306860886b062e0c640eb809114fd430659b8ae310d243028abc30f00a62ffa1e7c3cf0ad945561ba8300a2a704dc095836e87670ccc1d951519106190c45b514f8982129a16cc28b05b145360948104a2971e046025149850609928a3c12b020d05be26d816ea28b0c3418883470391450e31c868684070fdc1f78202a27f05e435242798d5645045138d2704f13f5e2b984e50ae1289e6028a27227d09e67dd8b87042609e45d04d2783aa3f5c37940bf8ae2349c05f5141835244fe0d08b9aa27b1cfc897513b8b6a3c9a61cc06b187132266448c0ca2731fd47d951378fe2231a89ac159015944ce3218d66a26320a43524c3990ba1c741fa8c39186544be2da886ea25b021c1974645811e19142b8512b8e22107c1fa9078a2470044891512981520cba893c64b192d43ee0fc82bf21f530ce0d58c3310a2301a892c6430ae1448e20c8458a243220c32188baa23f18bc2b8511d883e249a88dc5f70a9944662da8484a04f218c81341158e6204520a1c141028622ea88bc2b305b144566f28572a227218405d5111857a07e24b3c87f112d0c0e1818966a21f136428b510d87d22e6a693c1671a4d442e2f0869ea21321ec7de51078b222742882c8570bda21f444c51038bda1542880c065009943fe3968702a1fb09841b950fb856e1d9287cc2c1079543de13083bb06e5413e0d3904e8837192c20d856ca1eb059c06b50f38f8237b2878c153016543be3988874a1db0fbc46f50eb910e1acc4a050e985760dca5dfc59100d6217c2d082fd12d625cc6538929177d43663a0834c939b01ac2c889cd1a45431e439886f0e760d32805c59d201535c642f85911a46190c6b8468580d6217c3424df5835637d269cc0c11a720c6a248c1d7092142ce0eb8e89883e3a22858c73f10ed30ce0d58c32a147216484d88969caf1f0472b509f83ee1c2283ec865075e0c640a688baa0d70e04863506381c20db282dc6ab1c25415e2ff88949883310417e449787a2125a825c981063537366e6897ea08718ec821498d812e15c21c2c8e3131a0e12824c41f1c710fe638d83f8a08b01ac0c9503d97aa3c1280dc7bf20131acc6c44e97910a0eac74b4ffb8c5e362a25ac4b3096a1532090c121023a15427f6c1a511bd008e32580229fcf19544644fb384c21d927d8ca4f112a30b44ec86c10a993e0e32f8bda9e2f021c0b380d49b931aac0eb88691e0a25e44be8a0711d626b45e986c704321174379876d058a140c6e44eb78d5e1ac446b468583561a1417f4e9f847208f415882d898670fd442f8c3305fd3a562d68df1869621ca05ec0bd0181375620f80110e1601ac2c8897112d625cc4d68ca711da24a422d89dd0aa2339c281862d0bc2059c3524dd1928237364b08e389ad3107c4ccc6b31331347642f859100d635a44e84cf390d62f1a64dc0df01b632160a9817a985727746df8d8c98470fd40d58e0e98131cbc21e4b9f8e8621d25ccc3f707de2e6a5c5c58d13a22f0c7e74a038d66379a4f7c15b07851a5e0bf81790d2e055446449e782ae05ea4eec8671a3926663df8b8a92db1e743cd802c92b701ec18649358052009c3dc492790ce15cc48dcde50de9243664d845a822f107c2cb80111c72045c22d48f187c613bc22148198842108c5c4480d87260e540164751914a228c1c9839518111af645288a30dba04dc660464f871e0e44327467f9302214a327ce21005a180e26788a28b87164469745a18b2201ac4e685528a1b0f6c22144eb8a521aa2248ca130de511561b6828506e50ece16e870d0d56367c0eb8a0518162e54379831b062e052c1d9445386da0dc415c8ea4889f070c36e444b940e28ba1fcc85d0d5a27ac6ea43ed941225bc36483d790a20bea10dc6151146229c149821b005a132c1a9c69f0d52055c0bc421b825e04cc10d42a7867e303c194804f076e02b2152c3b906d509ee42d821587ea083e4f586c6841b130c016420b8d620816170893e840706945cc41e18d620b844ec4191919e21e43c088550d561c3443087c7040622e445b814f03c206443788e1b1406284c50a84b9140e293c5188c05112e206c090827b11ea13744804191919e1f1c4308879040622e40f088b70e1a1aac3c08855040a28c45178a09149e30143638895112e12e4090827b0321082619f8328840b21e446787c710c2080c45b84e5040a)) (q (ReplayFast.packedGroup 6 0x39402652b3814e0cba958c1b91ddd4abe00480aca55b1ff4466525d82b24972955c77115754aa62f68e02a54f03ec1b852a58fa22aea951c95911e94a863b6850310654a7e0f8803ca1a317dc31c89e50b1a218443c8a6114be29944e48cab149e27e42a685510ada380c44c914307ee0474211878d21a108ce1198018a53b04340164eb186963ac218fc3a705ca0c7a94dc58f1bf94a66296869ea52f21e470188651b594a560c88abca52720d4948c28105ad4a3e8628688a51b46f4556528b83ea1c0a944c9d914be2302943c87b1b5a381a942c18f04a14a0e0698018a503194c01e4d15984a265445d88b70b8a0aac2718d14a4ff3024381527d8ffa00f293dc3f50b1e1aac4ee927513a549e6252843ca4ef0fd42c788630d56107c387927513a6284c4ee88af0de149d65038c2d0d8e223c2a6527387ea107c3878e1aa4e3163c4fe526f95520b94553526d8b1a18bc343526b96022bf45828aff15ee1aac2fb878124d3336c44a526795d206ac546526582be0f0a931c0270c5549863c08b04a4bf21fc56e525d80aa041292dcb0524b31e0457f52578e320fd42cc8dd6a4ab1c3c3868b18a4a72af45578ab913da2ab2927c6ab249d49463558e00a49f1bc4388870d15413a367468b230bda2d02162c19d039e0b1411a4fbb8c763eea926c4ed097e14ba925c8871b4b40e46d241e983d20ca2924c17b02fa04b400b80daa48f0d041b9819903f149162c68e1310a6108c21089811b9548fe1df923ea48719b4920c7f7118948fe3fc88c6a47b1634386841f07ea144485c89dca4770b0440140bf85ba02440358591066a33cc4bc897f185a24a44b085510bc202fa620cc4119e548e62428487098e104291bc15f17f148d60ce8d52a46706ac61a5213802e08ea8f5c2bf007935ae7468d6a9e43217479043b38f020eca225c85b0895406e38a901a8bf721fc2fd51bd91aa47aa342c3390d09000645680009ebf21847af514b8a6a46f268ec2dd1a393b3e3a38ecea1c3234c9094e09866a38226a9c70d2295200642e90e08fff21846a946258ffe00ec40046218c4200a43124f63a09a3d8a4cfc843133d3cde4218f369f63216c7d84dd590be3752225c7190895406e434901a8bf723542fd51ff90ba47fa6fdc87b1bf5469642a91a4a3d71c648f54c338e3a30ca342c71d0d09432e43390ca83270b7c0c950c58b224312000c2f10001418643f9060986b217c61a523190b635ba7afc8811ebd3b564428ed4a3731efc8dc517990ce45e28fbc85b23ed315e4318c56a2571644895504585be41124e6c85f13990fb642e83ec8b43217c2d04b8b90be2e2a68ec3351a3938764358e1c9d9f21547674f0b869e3c2a727c8851c9d484e4319212a31f1ab48c751c790c6471a6c8c85f1b2138264358e088837218c20d506b90b241aa8a5c8552295082e42e820a8bfb21fc2fe50cf8e36433a864c87f2191078642e81e09f9f217c7e7507f911641fa68dc85f1a353ce61ea8f389eab0f647aa4ee989fe3ba26a9c6b31aa5480e43f92028a171c442854e0790aa381a6b4c7131ad145c63569170a31b1f448c6512190c64482881c85722054496431912480c3220c030503b90be40ea7f4c85f1fd13b2e4428eca9ca32214728474d8fe21c22139c2730e993d2e15b8f4aa293065c8a4522f90ce2c0266accd5007948b63fd8bf718de1c1289ac055226948ae49589cea4530d0c857522785ca4422912c3a71e09488e1ba805b061948862fb8c3ca43f001c0df8bfe9d673acc206521d8c66179c343521b8af621ba90cccbd0b79485e0ca8704a42b0f9425352138c72359a908c3b90651483e051833d0659255642f801112aa3642836c7cb20d948365ff91b7000e4442246ca53091a295a7e2c71f1f89482e4688e02a41321fc1bd90a2a40f01ac19a82fca40b01ec1a2c345061d480e42c837b112d48068258a1aa3ff0ccc0d58fe1184e38428fec197039147ee1c688a8a3f3098c3b251f7985a15328fac1e5065147ce0038082a3e30f8c22151ef800e06545ff51ed85ba0c6a8f5c85507ea17dc8d24cd38fce334a62fc31b18be085a8f4cd81117d479e6d788b8a3cb17dc7014e8590c618e42fb856d1d0a380a8f1c6ab0de547860e6819aa3bf0d0c05650278b1a409a8eec8550eee1ab44c986c906ea06741854ef78f26228a5e3c8650c7216545e38d7d1ded476e32189dc9d87107c76151d99176052c2b851d790ae17fc1f8854ca3ab0f9c2aa51d3868621d28e8c05b01a9473e3918870a39b107c8bc89a6a397021c62951c9879606641b951c7811e19342b84c57994e309462b51c5837e0c428e1c85714c2297c4e48a4f0a9a470644a91bf87ce33228dec54100fe0c428ddc4db09d2206a5bec72716f946e638986b322e546de187804f17fd089e1978227065546d60e888d6a367040c1b851b18eee1b22868d0d10a2946963c091a50d8d37ee3b888571bf546be5e98a6313c146b62fb8dc6a2e3216c38c9170a357215c62285f7145e46a65278dc6889714441fa881b08961b1a8d3c5f70b3227f28d2cbc914aa22521d9c8690765468e50389d2a3430b9481c519f93b225e45e348e19e8a4482177c8e105dd46760e78704a337037c06e804f016546663b68836a32f121c2868488a32b1d048c9c34110e146461c6836aa31f1dbc3aa4d3d909a) (ReplayFast.packedGroup 6 0x4f7498990df244222ec5308a09142a1b1c5ae8b5b15363eb456850df87424f5496590df18ce2ae45608191156d4efe46a8b58a1bf4f7c9df92cb27ba297c98990df2443488459f53df90f221ec5b853dda7b64f22965d2cb165548865ac9221165d4f6e4338e4aa7b3462431285008dfb14f436b8f8b0016103437e84c12312177c31283690df6066a9e8c639169d4ede2fb8b4ea5972dd45b38b5f25962cec5aa886321a222ea989c9c5139630945e48ed110f222ea7c5c03b00160ee43348f8b0e721b5c391873b03fa14dc0cd840d06d213042ef4f8b8a6e002c3349313077200ec1f3870b08220e6c207802b098e46242ef93b708e61cbc3a1853d06d23e2c0fe819b033a07349a18b0727a64f2c9e893d791aa2bf29eac85510ae2c929e9d3d327aa29d42ca8b22a7ab16342c88a7aa7a72ccc58f859b14ed4f469e58af7279f4ee49e6cdfb16054f2e5b38b5f16562d5435585f71c1d4f265998b1f16762ce49e3c5f71bf54f169e2886b10d22cda9e2cacb10ce2b4a989d3c309364c4a9e1c5df06ca22a29e0cac715ae2b545698c45159d1bf636b800b081a130426385df0a020da422086fd03354efe6f58e2d140e293c9de884d10f61b1c5ae53bd912a4eee57b93b98bee2bf29dbc5370822103c26384630a014ed61c8802c9f172fac34f41b1836233641d68f8aa76713443b153b18eca1e5475492a7a30a4a9a9d7c15f02b20dca9d6c2bd07950c7e432831ea7571dbc9d4c6ad041d4e9e5b485ed16894e9620f8457135e25029d1c0df1d8200729d0c3a3074a2e1a3e9c1d50fa61bca6d2c6b31b494e7e1c987ab1149347e42d8d1ea73b274c4e84d058a7a15040958d05021213442619188a7370bb466c53998fe223329cbc7010e121c9c0fb539580d62a9a9c9c727272306e45fd538f9bb626b440d91bf08ad4e3639387029e5303a4794538b857a07da9c4c39b09054e1e41f8d6ea70b212441f81ab0d9144a60ae837313160a14133458783ea0cbc89485871dd94e0e2f18fcea7031fbc463537f8e664bea9bec65f11894dee1e080a5065d4bee3fd92faa1ff1f9c87f537980d6428a0c9c06b15ba064c5835375815249f2894d129256649f49ba800ca2530f048945377876a0edc01e537588721c229b9c6a90cb214b29b8c2b310712fae27f816317d54dbe3fa87f300794db63f487eb8fd600f29b5c83b10660a3416b4947928e23e29b4ce4917054d9e0978178a21f1164887845ca6cb1fdc4665363867607a29b0c029025a14b4350535f97fe01fc9aec02703914d6e277843ca6b306fc187535783ea0efc194527d8ff649f29aac4310b114d4e1dc88cca1af218c70944b5896a435a9a8ce3d118e1fb401e534d91424d329a7c07706194d36186807718c14d2e0f6832ca69317b42e54dcb92f624fc35a8dcaa68f0e3c4528287228e01641b853458ed628e47a55343997a32fc2dd8744a6830d0c1a080189d4f0e3c753533f8c2a229a99ec7430b620d0443a533b9112221c5725339a2be07940065337989a1b4c0998564993b343464e9332a66b16c462e5333914a228c998c61d10193e7e2f183f51f3e49b2997c801184e292a996c28504d14cae0dc86de9bc71f446f18d44a6531e6c3918f730e0603940cc876aa64f06dc1855325914e32744514f7f8e063dfc382435594c2297c50f893f06aa1d5a991c01909014c8612f803ca63f1854451531d850e229298dc1bb07260c4298cc7090e061c9421e4ef18ffa231a2aec55d07260e54778455d86224c5c2ae8c4d11514c5e03e8310a62b1c9466a5313976222a2988c8a711460e44626530f891e2e8a778c02d189a3bc2986cbf50eca2ecc14984c50f754c2e1c78e20a6131ab44c9877717d94c1e3fd88cd09f61c22982c107005a056c1c7825706d5375e1fa8dd6a607215442c8ab6a6031f8c3f2803c929716fc69f894aa5ff09fc1c2514786e20dac0ad9146a5fb0dac1b6825b01f600b297dc4330e0d4be63c98766a5ef18bc4ee495b825e256a8d8c6ad23614bd60948106a5e7203445292f185220c42977c85900ba0bf2976c62d11914bae3bb89fca5d3231c8f5832ea5cf070c22786df099e4602972cacf03ae2d42715c843107e21043e387131c554b8e42c8000a5c31a8c35384c90a5911a632d8ea3118a0b041e1926502aa162423486a6a5bf196c75188c5077a2fe42c492dd8a8202aa96dc28f026e0e7296cc5f71c0d4b5e397848308fe16ec00c52d587220e3c1b2802d176a127c2ef523790ae23448f24eab865a1c1491b87029a4f397440d498b82c63aaa477c33303ae21a438886ab10ba06ac3668a05141e302c5ca88ef187e478c37a83170636349c10982fb05fe139c0a58277023a24044c552d3857e07da85cd0b90ae5184e309861700594b4643088bf1b02478a8f4c8610f8e47a472a52cfa59e2ddc43e8b4ca59f21e44418b4aa5972dcc43c8b74a58f3ffc965879911422e443d0812b026a4b1c1b8826322894b1e9638adca59b1da43b182bb04c94b2e96388a5071a2b72964c2b904c94b1e7ff92c11e554b1619f830ca5872bbc4458b48a583183c308880d1fb13ffe7ff88a2a57f1e8c95ece5b0d794aee50c89610b2618e44ee52b98c72374a95bc1d70e2e1bd295ac41f0b2e219c6b485759bca15d2072c4f507c2129a031c7310e0501365d088db00c6))) (q (q (ReplayFast.packedGroup 6 0x2a62a2ec58f15e9516e57192e31561516658e858f167d515e5b88b1d16ea2cfc5b5841f0d661efc6f35079883e41e29e5cb29163e2b245858b2714ea4f2c5955455a3562bf2a29caf915ea2c046b48b04a8a3217c05d544f957a2ae45568ab5157646ac557544d96ee21845b4544b96064634580544980760f0aa23c7d1118151161ee800ca88702eca1dd3032875499e9338aa8a8832c4c5ae8a9b169e3f145af4c6398c63f92952d2a5157150fe6c188c0a87b107c70d543b96c2217455f407580ea0032a1cc3db087950de5b787d116d14f5e9eb8b04a86b2c4c5688b5d16b62cd49e58a7ca13f1cc484f54338b322ccaa18c1d700cd50be5b88b7508e22cfc5b58b1d140a302c6b4542d96c62cbc5b88b1d16ee2dd45ac86ad237950ae20f90d68ca319445dc5429a85222144408aeca8532bcc4448b70a84f3b94578888916dd5096172901aa7c34f845bb8b7311a62d5a866cb6116de43345b954239bd6225aa10c0bb15b9507e4258861164e2a745ad8b1515722d443428a7e88e33b445bb441388e2131c209541d805200ac1ce446388c60f6c207541b960e4f3c584541994121b1c57f540da8222b6c4348b6a8ca314dc32853fd96362dbc5b48b3d16e62a149e58ad8a1672d9c5508b1915ae2a0c8598b3aa797024495a53c38afe10f28d8c86116011cde6f593c316c1198e42a91b08ca3198c00593cb0ca21b5c5ee93eb007a04040b185df1c3e127c131840d0eca1c9439b8806a7d70af49e8c25d0335324e1de803c8ca34f2c331800b07420f9c38584110736103c01584c7231211cc2318c9302c600f4637825d07760ed439787430e7e19448fd91e08ca318b49ea865127d64ff458393cf919e2c12328d3df0c5a39349e7865127a14ff69ef8ba927d6506445d8a6114121b1c6f593c396de1dbc5b94c93a3120e8438593c30bbe4f5408083690a7a00f463782c107760ed40cd8eed27b606745d487430e7e4fac366869f27c2324a366cba928321b34a068a0516de4ff45b4541995362d6c5ae8ad1231a505e6c08faca81b1b345028c25160206448c68b6ca7d72a945bb8b6b16e22dd456d8ed103ae28146058066a7bf4f7c9f553cb8cc6503439c93caa82b3b144428af0a82722ec45c86fd0f8e2f42a04c2c105721d929e5c663281a11c4231847300160f9c208839b281600a4a04802b007a0b043b193cb0e86073463383c4a7d74fac5bb53cfa79e5046430886515a54f3e4258aa516d62dc480d8adaa797001c08285df007a0acc1608c130caa199441c8eed11464f2c3a181cca7974f545d493c5033a1c2c0db934327a64f3ca0893d727954f569ea8b6110b62cb29e7cba9278a4f3ca08caf116c22dcc5b788890ede50429e7d3d317524f146f58ee527964f3ca088adca79f4f3c5925411841e503e1728ac4a81b002c207840d0dae1304a04d4092817058c0ad85dea81300f463782b90335501e01c803b0791501698180bb15e62ba4575819115dd500e0138268a8034f6c38587350e763eac9f093ff10b202ec56f8af315c62bac5768ae7083e4aec3ff53ff95722ac455a8ac1157a2ab495d93f4a7fb30948c64d47a7b62cfc5b58d471639198e29b8662942335a45088c44a7eb2ae45588abb1ad22ab2331c00b27ea1b5c331849b21594fee06d80dd025a020a9fcc6b30de54fde59486b3164d4b969728a988cc7198c01d803907924fd436b86630072002c00393f3020a00a485653f58cc600ec01c800b000e10441cd8029020a4fcc1e453b7a76e2c929f9c6690bbd198e29b8662a7e32ea498193eca7df2d7459a8b5b1626107c3ff53ed8d9a3b3c55d81ab153d4f6e9ed8e4b167d4fae43c888116dd4fa65ae87d116b5198e331800b0e7e1cd420746638a6e198a993c347264d3eae58d8fab16e54f8e1a3830aa7bb2d845b48aa315b22afc477c2dd11dd4f465ba8b6716da2dcc5508b5f16aa2b5c3e881d711a24b4286fcb77167a18e45ab4f8ba7a22cd25e8cb510c722cda1d9caa516c62dac56083b315b51bf65ba8b3b0c722d52331cf8b00160f9c86f87390dae103437e80290982198c329918911462f429dfc41f16714c4e9f18b3e97a318b439c87230e164fa4989858b10da327c5e88b1b1f572ddc59e8b6f16ae2da495d8d6897a31c2c39c8723193e4efc5e84c9f94062cea5e8d3df0e721cec00e872309aa001c1d0870b27924f747d5819b06c60c2c0418a0327da22ec5308a6314ca32ac50a8ddb13f215c42b68087065a03549e08167012e025464f841f08422f446a28b16993f1c8c5a88c9f0d19280e5ba8b6716da4f943e88a029f574f7c391873907421c2c0e793eb27da22ec5308cab0ada3eac20f8de3162d4fb65ac8b1d165e2dac2fb8c2aa7d72dd45b38de316d94fa69f593e127d14fae58d8b73167a2dbc5b491b915094fa69e983a127be4f249ee93e311762984655856d16024f9e20f8af4a7cb2d9c20f8b18a7c72c745ba8b7116d646e454350df9f16002c1f3870b08220e6c20784c7231211cc231872f0e864f6433186531752437c4518c929c9721847254c9396e62ddc59e8b6f16c22cb45ab876f10b61b1c64990e0a1bf2ea4316888d21be4c4c9e94ba997522d743598b5aa1bf437c9f0d3bf16ea23445aa53bf919e4efa989c03b00723d441e552cb96b22cbc2c68b3ea1bf4f7c9ea8deb0742) (ReplayFast.packedGroup 6 0x7240cb876917522c24a3986cd28323b6ca8a54e1a802103c39787430e7e11cc20990cd0ca233c41cd8411005600a4a0e82db2a6207240cb8195000e1da4a7794e10c4a194c161803ca80314dca00548983ae2a3aa00d4010e7233f4451545f93562854a2f93bf0ffe3514a4493e51675522650a89ab217a52240eb841f1529551e9338b06a1672c6459d8abd1506165c8595545aa8a51cc5bb5545a81a2c24a9f8adcaa8746c45845541a4ce02eaa9fd2e3155551de9718b08a80314dc39c87230e6a1b5c8668651215a33f4a3b9400aa6f37541bd8d1aaa6b0d0c1a95401898e1ce4a318cfd0dae00a439a941b283a54c4a3687350e461894a1387390e761c2c29e854528021104a5d95372a7e5384a779534aa7f21b4a8694caaa6f4f6ca359516aa6b532ca81834322c554c62a2952ea19b54c486687230e5e14dc20755318a6e228c45284cd19e22ed4a45c28f2159522658b94311521433629b90cca4cf216455550cd8ca20f9c38595370822103c1cd873f0e8614f47f39535219a5224574926715ce2bac5708ae30d5654faa44d43327aa52245928b2d164e522c595548995fa50cca448b6116d22a8c59e8abf0d5606aca9f548990fe54a452989c9187a2cd459b948916754336a9a8fe7286600ac9ea85452a6206740e48197032a1da4a138ba9219a284c10493c528be50645b08b3d165a54fe2c68e0eaa7b2bf4a9dc5f7160d54de38583e70ca23f9c39a87390dae42b429e85452a6251b461795372a7530be7a68adf15e22b9c5758ae115de30bc571553ba8663d34a9d5433a7ae2c1a7a6cf4d161a50cc58f553ba8da54244e589c9135a294c6ec887f2a5154e6a768b26aa6f1944a9acfe7277553d6a7a8b3ca7774eec583553396e617dc5aa54eda9da2da2a98c029283a54be188830b069201fa2b4c5690a9954b621f8588aa573b14a94d527113137665b48b3d16e62d5c6ec8b1aaa4f523456e5525813e00f2a91c895296a2c0aa62c8850bc951cea398d812989545e5798b7116d62a9456d82e503ae1acca8b893caa432dbc5a9911b1651543e3b8881c9dab3b54a878aecaa3f1514a81551d9b6a2b9aa8dcaef00022af2a8cc05500194aae9558abcaa2f2f4c6a3551595e22b9c2fb8ae0aa230584a88551393c22b9aa88c1590bbd543632b950d0bbd543e6b38aeeaa1b0544352550b8c722b8a19dc33b061551dea31840d28ee1d8c3b494eb0052001c0828039100d542657b8b0722362bf29dfcb65162e3e9c9df8456aa0f2cdc4e88a7eaa0b2ce44e88a80aa0700f4a7e800ca9ab2334a6a85deaa032c645418ad727ca38e23b0cb23156a34bc53d425186c20d74151825084b31d8412c85df01ee00b2617c511083e446c6178456a17b2b1c5678acb0a2242f2a7fcac713ba2b4a85ecac7217a2b4aa7ec1ef065d53ee5938b1f1646432c58554f996a6019c5a854f79dde2ee2a7acb330bee2c7aa79c03d1dda0032a78c889150153be32b94e0a9db17dc5a84105820a4c8427f85dea9af2c94a6b8b2ca9d71d8c15d8768a9d353a43e38ad71d962bbaa74caeb1d962b4aa73cb2d157e34bc54241b5836a066aa72c037100d03fe07f800ca9c71e0490154e18bbe1a840a88104a9bf2b440c88ad6a9bb2c04a6dcaff160e53660c88b04a9af2cac0c88b26a9ab13e470f52818cae4a02a69c04f0019534612c87689aa32c2457c8afd282a3542a67caff151e292c555526f9c5e49baa66c32f06520cf48b154cb865200340f7803ca99306ac54554c79b022302878caf1074e2b62522c0df148a43c406d447196c62dc45bb847111d2381aa62caf116d22dbc56c87d1171d530e3068cf0a9832bfc7038b02a97f52fc3e387c116c952fe5b387d116d952f66c68af4a977194c28054b9876a00f2a5bc2b905660a52a5ac771160952ce12d8768a01b403459a54b1967a2afc56c8e09150952bea04825b0eca1da42518806a95b057c01e54ab95aa1dc456b4e8995ce2b0c5468af315522b7c5758ae314de075c31c85931d11516ea2d8b3ea953173c4618762a94f2c2457e94a591a62c12a28caf3165e514456054a38c1600b2328c5430ca152865708b2f00022aba715cb0b16562c7c5978b27083e38aaa4ecb29293a2cbaa4fcdc1157a371c55d549da31a2c9aa4dc135026e0c42328c5370ca15266571809114dd525e9fa8abca92b2dbc58d8b3d16d235a45b9548185822312328d4810dae194426690aca927066c0065491867a0c3aa02c0bb280a2bc2a47c639252d52361bd8aaaa91721fca44c6ab23494dc61609370a90f2c1c4688afca8331cdca1393d7112a5064529548581ae0d32a41c7091751520629b9480a19b1cdc86654818ca251fe2a18cf0a8fb0b9410750cd940e293c44a90cca8f7461418843b387662dd2a3cc73f0e5e201aa3bd463081a00ac96654759b02463283ccb17153e2d9459c9079150151ce5b78ad916d23eb45515471913217dc5948e8f165551be9f08b7116ee2cbc58e8b7516d646ac5ac546da8da2cb442f8abea8db216442b8aaea8d751ac717800115da2b0c5758a8d20362bbaa35cabd15522a9c55d8a89284a2ae2a34d46715e62dc458e8ac116d62cfc16f86b3274914ce2998500a8cf5164597546595e22ddc0008abea05f40bc560546389820f74206546195d61f1c577545f96aa2d445a98acf2862)) (q (ReplayFast.packedGroup 6 0x57060a992e0ab7f3b6c57055bd9db62c22addca95166e2ce456581d727f156e62ea8454ab6f2c8c2888b0aab6b1b5c29b8105099a150c85655b395322d4c80d8aceab634614a975585ab0a294aad7ca9303ae2b22ad6d3f90dee107c58b55ab8a4252eaad4ca1328a5569e3558ca0ab4b18e459c457590ce15d2ad1cb33156a168453d55a1850a1da2a8dcb2b157a217ca8d559f96e621545af559d93ae2f4ca2945759b46107c2ba559b962e2d4c5b28c2b16515666a1095979c5a2abc42d8ab6ab2b2bfcac9d26111295646778803c820b150c082558f86864972ac6d42728e22d4ca1395231d1e54caac5c07f1485557e39b955f16e555f65d4957cab1355ecac3ca612b0b2854a295583969e23545af5453a8a62c0aac0cacf0bee2b22aafcb6f16362cb45b0955f16ad55fe5958b3b15ae3474541557d9412285436393eeaaf74f6ca7655798e6e29845048aff2aeb55d47668abaaaef1dc458155759d9a3f8454f5573962e2a7c59c8abb16522a04ab58c38aae3521c584556f95fe2bdc57c8b0124f62bd2ab6d56b161a167453b556b8b1e1644539556996262c942ce8a7caacf2c4c59a942b16b5559693b8af4aac7107c2c78de6aac31dbcaafc6ad0f82112aaaecaaf03562a4aa33c4f109fe20e2a2bd46728ad556e59a8b1316c64fbc95d8b4eaab32d945b88b1716722d4ca5f92bb1941555e56a8b391a3a2a02a7cc3670ed153b6a5f88b6a9ab04041b9529f866600440488c5e993f359c3e08e708ca313ec27f870888e74a7c9e8441384ae066a082c1050a6e151464f839b288a228c209446385ba2b5c4008a8a882714dcaaa94d5193e10440158473081e1d0c0e6873f0052118c1cd84130a8a0414328800d073e0db4080955ca9ab14dc64f840f0e861cfc208802b2aaa11cc32881cd0a8a555c0064c9f8a6e1514082873928c651144518c9ea8bf217c57b4c9f8a6e1b5c85684c7005600a429e95550e721104a31873b0e6a0414239865107ce1c2c84995592836327a9ecc2dd20354f265b388cf16d5327e31293df0a7a4f6c29b946d2ab63d34a378fab279252fca7c92b929da4f64080836d0bbe0dcc1ba862d047e2fb464f52b9962e2db495c8b52a7b355741ba85370a7a3d347d594f928de52fc9ef94ed27b218b42ed8c9f06e608fc5f653d9a7b64f64a6a93d128be073c5298de31d1e1bf2aaec36d1cea176c9ec93d0aab751cca5d93d1073e39d2aacc7350dae555a5f6c87b0ee22fb474754eda7ee1acc5b394ed16d1555e46488c70cd23bbc40155558e461cbc20753c9a7922cf2a99d5331655553650f8756aa9753fc56554d58bbe4f6408081eea39b098c1b94991a30a2644a3d44738a6e11ca83ccb1716ca473483c5435a86a2d7aa00caff277f1ddc581511d836e079c9e8447388e633c439c8cfc88e74474239840f0e4604143289401223a11cc207853d0a8a103401486d70d7e47ec1f395550b7a1cd439d886d2a5e552c1878375018e2ee462993bf29aa55340cd5555a23a11cc20786d70a8a554e43685b917fd553e01e81e327a144760828651280215148fd83e70e164474208840f0826118c9ea802900561cfc3a1872f2a9e00348c4955506ea2ea439b93d528662bfc3638bc914aa554c583555586d6065ca9755539326227caa8cafd0bee2ca2aa7c54523f63f9c29e9473001a4f6c8c48ba927be1894a5d803d04ba0dac1ba8b0905b6506ca5f8b010586073c3798b071426293ca1154939d9e23a44c941ef807a07bc9e854738202195c2ef511d820a1944a00854523f60f9c38586bf0dae1cd4391873b0e7242b401484c72a5e0dd4a49911d288a319c9dfd4330a7a3d347d593c92a8a3eaca3794bf27be50cca3992e513c232dca38511da3f650cc1f3853d1e9a552c5dc94d50336073caa68c53277e021c421954f16d22cf488e8b1aaa9f210c7a6885727922c9c88e8b0aa9ab0d9c12e94d527e65132aa6c1fd03323bbc1b985db11994efe7a6954d18a60cfc1048087061e073c02d93beaa9b55345b48867167955369e4886729f32d9c5938b6529db53b46fd53bf9e9a4efc5b48b73167a2c6ca7c8b56a77f3d349e493bf164e2c8c5958b0b29f3144420f90b8a77f154c4e289cb1816329c4d6857327ca53e42fb8dfb277d552e2a29444a92715148fd944529265526583954590ae2bdaa70cb7710ae2cbaa49c53d08823f9c31294bb06ea524c32b9473039e4f445dc549386ea3f9c29e85450bbe0d9ca3981cf292551ce38593df27b6506c5818b05160e3a3c7c38a53142a019a9e8d3d100795136335803ca88b462400654198ec653ac403540189820e6c8c286d706d60db4a3d810316f2095ca224105820a5004a6188a2a80b3934a10525daa2202b2866c85515fd1b3657e863915f119d601d8674820b14dc08241f583ea0ca2082d401219a0f9c38593d5081e1cfc3a1872f0d9a04149f09419282a4974424944d10c22d9c5ad8b2729da469292ed3e1280904163669401081e1cbc3a1873f08e6104401580290736104c67890cd0ca20414385941b24ba5512082c763259a1da42a294ef02094976a9a832b2a2249742ef86530a8a532a366d401081e1cbc3a1873f08e61044866870b29c20f9c1cd86cca8334f845b18b7716d62dd45978b590d563b142fb91a48d9b00ac014941d18ce4f849ea9531033a) (q (ReplayFast.packedGroup 6 0xfd46f78e1b16722d4caa88ecf8c72279270dd3d50eee1f44abe943d14a653d49058b329bdf488461b8ed08ef74f6c5d48b23163e2b845858b25165e5adc31c89e111a237bc52f961929391de629b8b010e6a598c39f870b0b7e14f49ea867d17524f6c57b8ecf167a2ddc5b78b1b16c2163c20f943707ea386c37887790ef6284c08fcc2d023e1532767caf515fe2bdc7678b02ad8b294c73f4ecf95f20fd47678a051816107c3ff8b08a7e30fd49f856c3924e073c194411f823e154a8d0ca91162e2b7c56391a11f595b0659f87d1167152762b393db175232845098bd3140e298c45c949d07ea3b42b5fd2a515815aee58b87d116394fa69f48b62ad6f2ca43e88b2eacc714dcb31567b942a5aea5f7cb0317de2bfab31d67b118a14f43a087350e7e1c2cb318f4d0f7a5adca7a96c0ad6f5adc9e28f4d27aa2ea4a1396bf1dea2bb45708af115be2ba4a8a92eaacf714dc462853d1192598c39a93d5105a1fbc3de8ba9284e1d0439f870b278a59ec1e185e102aa1a9c2c596c12d6e5afc56e8ef5a7aa2bdc1728ad915a22b1c77a83f528795ade9e293d51752509c5758b652d6e2da2b60d3c50f7a2c3458f8b352b760fd48fb8a12ad7f4f14b5ec93d17a65aee6508af4ad730b94355893d10a6083c5e983f707de1bc437981db084607745ec804d170d18163d6860f1145047e08f8604ad6f2d6c5938b1515a61ddca3ec3f528f95ad620f8da4ad670b9481c92b6ad630b7c42f8da4ad5f1d740cd56ad942a1bda0dac1e5036a4cb498e56ab976a174c3d094d0aca701b4b2953b38ba64ecc52856a98bee49a2b53c7af037a1b82b52caf71556364453856a389f212a2b50cb3919e62a028a6c609118a5a5c2a28d551192453491d84f90bbd512601c9448ad3f1efc8c7569d91462e443ad85df0252229ab4dcacf15922a9c7e78a6cad332adc3558ab8ad2f00e401b8802ad2b25b43ad860b01ee177ab49c76d12da1d6c44a80f70bc2177ab48d5332bd653d4a9c8d692aa15a3e0df800c9da71acc769568d91925a2e1608248ad13128c5285687884610845ec4227807a027c1135685975e0a141ce568382aa057c06e5681acee2b5a9d9c49f276559fe01484d11ac959f65968b3d1ae62afab3dc82d0fde1a94b3cc155078557d643f95f4a5f30ae497c85cf1ded58d64449634acef0b944ec567587724d42b39d67116250c5637a831519b15546aa88b6eace32d6c4ee8b34acdf2bac57189dd15bd59b65938b1f2b4e2c2ab35c8c52cd3209c4515663abce598ab33c2e506b959961df88c6acc7231446487ef04915986a6093b72aa22bdc96c8afcacbf0eec77e800c92cf52344b3565d84b61d92b2dc68915f9596633288c4acaf2f4c6ed87cb23c60a6c40e5655a10615c2b29c06504053cd679a8424aca327247e7564f97221844b26cbb3114d592e12d91b29c33221470c8f4f910a3d3ab24c53d2671542ea858afca5834b047ff49e983222d52302c02513d2181299cc5430a8a4ce2b23c26303355916096812f0619590e30385230d3d59065958191165958fe59d8191167926de41c89b70ecd4e6e9cd88d6ac7b1e54b0f563b8392065cb0e562190625884630563985ba220435590391f5958de15c836cac6b0b7c66c5633820a134ab18c9c51ae535966b285deac5f30dc6cf562d93020c72733c8811ccd58ae57182df156158a657382df1569589e5868639162158665038a4f1a86589cb0c56138a4e584aae9c8790c7a18fc2fe961911ea574c45c56278f1a0df473f562587ea2bdab11c0fb294657c4b10c12f0d49587e24f9188ac3b4a9c24f8768a54f4a9c016560f8ba652ca942c5272c1d479640688a686bf142c3c6835e92bf1e2c7d0835f91d247920a4ca07130a142c47e8ba112be2e1c0a4835f250a0d7297ed18525f9136626c86f0a76b1a243438143120226f428a83f7096e1b1a753d2fd1d4e4ed2b0dc80d115158662fe8f6cac2f26f428a561586fe3db2b09c795020a583a802d00515f958460ea87db23c5583e3ca849f0c0e134a8fec49f09a50a0e14191fc9f430fdc3c586c6892f3e8424b51dd940e293c8ee560d82a2582e0928178abb306ac331435594be0d54aec560996ce35145b6560595d61f445765603ac065812b03c3e91f7558160e28bb520dd580e1478799037e203424f92cc9f4f2db45a98fa7103558065778b8f15ad57fe01c86571af557f65118a62abf71b3485255f98c0217fc47a4351949e287c1a88e8e813b027400655f78daa1e6c8c051bb8d6a1bc25e6d1bb09ca28c450a87fe938731945279203181a1db45e6451791ca270c28b55f586f60b7c1ad451788b2116c259851686a30df41bf83510eb23db2af9c6d3020957c62ef875f06e157be2f295ed90f22c1aaf5cb1b2bd32c2c2fb8b10abcf19a45ed55e59636107c59e55e3871e2ed2af0d1fb038a2ed2aefd18904c6066c2518765057e201aaeeccb91171576ea518478abb3293c74744798d4a11e43514fb38fca3ecaa51c6072945575e25187e30ec557561c08898aba71f6c48042cf9202258c16755d18fa2379a931c02b24c5573e1b683710572099aae6c33305ba075c4aa55cb851e0e7aae4cb030d5a2bfaae3ca5f149e496444a544194a629545048ddb2aea5102adac85b15ed041608284cd0a6e56d42a18410ab8b537458455c38072) (ReplayFast.packedGroup 6 0x22e489383a106a208245099006809b509c9ed85751b4652fc19f804d2a8a233c33e84b515c62ce43598355075722dc45c90db179a0eac48544b5919e0cfc20f84b515da2b84359858f1b4a5b0c1d08e32896b107c467918d010e3a3c594858f09693a3e46786b31ad2284c5e98a4f143e298c747908f0ead12d64678b29004615cc4e989d7195630b452789ad14c212d48648e7f2c2a22e28c6c0671605013646794bf0eda1e243b887870dc22bb454f8b29167206fc20f858f00464444043857313ae276c6558bd314c2074465088b910a21ad402690349b4752fc19f8b3b16da2cac58c93e50b1e368c50c89610ae6021cb68921f222115d69ed942728de4f847a694bf140654743b88067010e15d45888b0b161a278465b92368aeb1dc435994bf284e386c2ba8857164636d458f4067981e314c0e783a128ea019a2bac771297e3d342ba8dc71a4e294c2888cab1d862cca2bac6b3297e3d34a7a96910aea284c5e9864b06a2298c8c6551da7b64ae459c4a039e9a2cec37e8a028a0f30bc39d87392be6052438596dd281a14f428396d916e62cf458d8aa316ee2b644b687c7083e075c87886f711264aec54293a316ad141e0a48c2f2a3a2c2439c95f32db225b49d196dd281a1cecb6f88cf0e721cecb6e940d2be65b644b693a32dbe1db47628e2b15ea1f1c39c93a30e761c2c2838dcb95c62a345618a6f083e075c71c8de50ded141e3e3873927461cec3858ac5074e0b947218b8f0a0e298457c8a8f14e20cdc6e556df95de2cec5508b1927ca2b5c54181d7074e224a9d1c3490b7201dc0bb93a2aa3b30bc0a493e116125b7439c951d1c57215cadf8e2aaa3b1ce4b6e8ec52dbe1f1c7a695f30e165b643b695e92dc6547457155e9ac4e57a494b8ac6adc75b7457c8edb2ba62bf2b70c1bf17715b7e7a68aef16762c6456b8b55074e574ab6ed5f3067e5b6eafb96d98a8a150cb4786e0985f14f461756d7a9a6290ab65cb2f2bb70fd458e532385120a2c1884c2f985e2c1a08fc86707ea163cad3943d14261e143c1811e985f30bc0a495db0f62041499196cb15fd5b562da8c66a6473f9c462969724762fe42799323068e300499c9448a6471d149a185b5264550be9ea8b2f163a0fd4a1755db95fe30bc9ea81490e161aacaed8743068e5b2c7f38c01118a1ef43fc87f704924f14b678af72da72bd43c083f5287a2be2b67d3c515de2cec58c93e515062b5c43f8e392d02274ab61cc53010e5b0aaedcc2f27aa052438587450b6a5b2c7f38c67118a4f143de87f9078604ec0aa95db04d62b74355887f09221e0457b8af92d722b12693cd2711295b2e0a48b0527370644584506da8120f226eccb57167a163443386ab16e62c6c1fa841f0a2248f46ec8e0b0c6e18ec4d489a7140e302c60386c72b4e09f48364c2f985e2c1a94ec33f1826314c10494cb032a027c90651a7a34e58b4b54449195422b5cb408490985f4f540a4870b253a1d0c9cd8ae115be2ba41fa8c2ea7372bfc1a3939b2c3158b61728ac6ac332cec5998b0d163e1e048d3539ba86621fc9ea8af727365596a1993d5163254cc5aa83f52b26321c61e529d95ba2bfc0a493d5253a50cca9bd3c510fe503c935529d82921c2c19f943315f22bdc2a1854510fe4f5494e939b95fa34de2fb858d2b26294c50489c91aa634dc2a8529d90ce1aac43f93d5154254cc5aa800d2b2616340c08a53149a28244e4850b1f42446c2a883ef00b64e6c187830d11ea06eca0e929c9a6f067469b4e8396be2d745a793b7166a3a0c870549da7aa350ca4e8afe9a870cfc9a18d42a93b22b49f0963f2c8206445aa86fd293a2b5a3bcc3390b4105265808779196a2c2458385370291291603d83490b6629120a4c7350e7e4f5429e814915fe2bdcab28af8a2170b7ca9b41498e6a052457f4dd59baa346a449ce3901220cdcb1689da82931de4b0c853d0e6a4f5465a94152d9e2b7439f8af510c22bdc3558cb50e8e1c2c1fa8af90b1e05249378893127e4e942dc8a530a06442ca9541498d5621843a387410e16107c2c78cad2da25b2c0a48a8eada316e47a856cf95ba1cd43a087792c321cfc29e912b0e162bd457c86ab27aa32d4a0a8861083e2bdc94f96b3151629a46e8c2e51ba15b364b08940ad67163c1fa8a711b922b1294fc5b9197d44ae633833f0b72350e2a285432d664832449c6ab10c21d04385841f2d8e224c1fa8cad2d9633640a489c51a5e2a22449ca93159256bc557955d253e29d20a4c3f50d562184385912b1352269c5038c2d1816329c6a186c70a9a569cb0889dd0c02224c45a8148ad9729ac53482df035633645028c06ad93182c04156c78b1e165c53a4c8f87ea0c34185805b033a323ab59d15f2cc7065400656198e7e361c29e8af52a262bf2ae9c861083e32baa89caf715f217dc767549da1a23b2a910ca9916662b3c20f96b29da3574c7b44d5196061f446a847798a6e1de270dc86115c632845e98a632a2537be8ee8a1314be35148c6877b839e0e8410447798ef2598c39a873f0e164f543bd8b5b16a22dac5b28b27162a2da4468877707ea4b644748ecc8ef71de458387352cc61cfc385853d0ef5372600883a7066e37223bdd3d5284e4f6c3bd8def162e2c745888b132bd25aecb1388d1250d37be7a68ba91bde2d8c59a93e91f163d5a6f7d3db27aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1824b1088a28d0701343a293db08ba1c2c57f8dd528ee4684451876d17262b74a148af713aa4f6c57a83f52ab651a43418b58aab71aac1fa8af9287a083c16f92a4a343468457f547795fe3bdc8d0c5e1172537564ea86ab1e9a4f6ca288dd5017617845718adf15ce3bdc20f86392c0a379a5c9cf4d0d5627546ea8af717263c5e5608b1d18462a925c9caf50d560fd457c854d13ca107c4e288af172537564ea945101762b8c5708adf1d9e2b9a4eac85d10b62aba22ec04d0e164aec6ea91a113aa1d0c1a3853d1e9a42f45758b2716d62d6c5a88ad3162a2cdc442885b17a2234c1d383f50a2231fc5308a65139226ac65589f90aa61174a8390270d1a016c0078f16a17b141c96090bc93ab275458051a19baa0134283870b15de2d9c5958b5f13aa216c35587430a7a468458c4dd59baa2c0295dc6091aaa228c40684c509965434b3f50bdaab6529ca068b090f8e42f45718adf25762b9a85ec7c70d563d344428e4f14c232ac50a966d0de21bcc85e9627161a2b1cb438570a17b216c4d583f5217a0b9449f51a18a0e2b5c1728b75110a503459d9565258252fa6eac9d5068e1d0c02685070e1614f48d08dd528ee5566b689338a8ef30bc5d493db2ab6529caac876f25a22c74597844b16b14b463e38af515f22bf495dd2bb2b4d46864ea853d068e1d0c026850716be1aac02685071656216c58c870b1676163c9f28c8f2d8620341ca860f17be40f6a058d6493ab0134283874513aa40f4a53853d1b9540f62da8d552c862032802c291061527566ea804d0a0e1d14b6a853d294e40f438593db28522c2457c8af715fa2c0c80295fb0b1a019c530808713a940f6026850716093756960804c9b972b7457e870b121b2c2457f8af9158a2a3c7bb8edb0c72075c9684507a73e2ed4992404d809a2c020a4c3a12395013629b814923421ce4a3b853d0e76013438585071fce0e8446287bd121a4f146e58af116362a8c59e8abf15b2107c19981d7207a1bda6e5c14923421ce4a3b853d009a1cec283890d28da38ac39c853d278a3f9c46282c10f7a1cecaf9870b0fee375456f803d1b9605542dc92e09bab1cec7f388c50fee2aac93782c107421ce41e1969502aa1b849708a350b721da424f852d15ee375454a8a8b017e29a26eac37b15ea2be46ea8a70a2170ccc19c8a6c921b5b4458388c50f7a51b48858a11284e2aac57c886715ba1c2c57b82df121a2a4454a9607153d24361bd82df15f22bd43858dd5083e36945404507960e05248d0873928ee141c026926f28da2c1455593d715ba21fc29e8f4d15fa2bdc2fb8dc114a632ac50a8af50e164f1446287bd121a2b12283cb070292468439c873b0a7a1c2c2838a1128ed5496a92832aa8ef14f429b93db23421cec026814928da51dca0d9464a8ef052402694772341581e3599564a217442c55e547795562b74a0d93db0e7651da885caef16762cac5508b1922162a0aab2d0391941468629b853d2341546e6cf8a8ea3430134a1d81492aca4684026943b02921c2c2df951b16e62d845968b1b167a376433e8d5f023d546ea8d8afeaa6702445df551baa364f148d0804d28760524385953315ee57a66af96d2aa6750ec6af9532aa374684026943b02921c2c2df853d2a3619f47f388c5244255963a18b0715fe2c1456e89eb8f021aac43f8af910ce2aac54782df13d548863de943b24420f041df956516be2ba45898ab7166a21fc20f82df10ce36945d28b5caacb1ef457b95652a6549ce4339272aacb1ef4b69954590ce2be2a99c6ab15de2cec58c8abd10fe219cad382df2071546e5838aff286650ec5828add0f02259c43f8a5315f2219c355893f2a2f0b7c55554e595de21fcab249eb93d6367aa70c86116115156a8d8b74a85f50bc5b1541796e62d8458d8b3d023e2dcc3e38b76a7372d7c3e38b62a4a700e4a72522196e62d845968b1b023e2cf28d0c149160e46365829127a7362bfa847d253156d401eb3e8a849d1f13443dd404d8a6e0132719ca152cf656ea715ce2b1191386eb4b88cc985f52fc3df8b709423232446284b5a47e1fdc124404d960e01346178149096a284429e8e1b1fce38ae46294492475386e39d873902921c2c283490b9652242c5854a11896a013461795f314223f9c46287f90a860f0cb4a86e11b471514b474bcd883e075c4494a1182924f5c0268149185e23143de95f3160a1ce43858af715ba2bf457a887f10ae14442fb8d270eda5b62486caf9083e30acb5e86370d6a15cc5ec86f6896b30bc39d873902921c2c19f853d096a141c600921f1771141ea19850716062bd4a2a890b9646284458f4507a8663d34a138aef16762db45958aa1163254cc9f28b5510ce1acc42b952314a627246558a15127e446c4ee8c190dea0bb4b0344b5abe65b6a248c5432d1d013629e804c8757393c56e435596da2a8456b94172c010d4648686f0809b2c1c9ed8507284e30bc39d87392be6052438585bf009a0d441aa94e12a2d0d569ed94bf06aa233c71583ab162e1acc8d043aba7b62b74a5f8355119e19f4abb8491167256ec6c083aa89233a3c581435595de2db459586b310ae12421a8d3db284e51bc9f08f4d140652fc715951d0d661dc4af48e1b24423a3c8d58b1e809b2c242ba93db284e52fc6d188cf009a2c2c56f8b0d162e215c359877106aa) (ReplayFast.packedGroup 6 0x162c93582e50aa2016c187819d1aa659b456b526b92be4f54a19887f24d5350629e8d4125d75514580525f962a16ec53f4d4195fa2c0492f895f28664f546a0885124d53b463898b129a834f544af943315ee17dca948a53139228246a0951715de2b8c5748aa90b1a354c17b85509a834f54a1985f72a25257e583895f119223143f7804d0a7a21c43de8cb51a820cfc1a383c302762bf458093c51752509c9ea8ed115ba2bfc57b8b0315f22b1454785f70eee1c4444e837d2d713b469e28a53149a285466c940f15862a346c7871115d1350657e895f1192579c46287ef0a7a32d4a1393d51a822ea4768824927893506a1393d515ee17dc6a04ed1982649bc66d4d4195ba2bfc581948d1a81257e4af95c493d32d5c5a78b5113d22d625f1d6411649257e5808afd29c22c1c5f1957112be2bdc2fb93f292bf3b1419893d5067e0d1c1a48af715ba2c2476d85f715fe2b145388a8f0d56166c1af871103ae257c782897912fe25ec52789f914c217f47684be395fa2c1c9758be3009a2bdc43a93d50bee16a42d6955aa5d72c049758b06ac0b3d3c52f52eb97c64f6cab893d515ee17dcb024be3960214f45f14d9795ea4bac5814be3960e202c026887517c659b46cb4d51961255c46a8566d8a8a150c8af966317fd2f8e2dd8be2a74b17dc57b52a18d5624f45e483f50e1e569c9d286c70f7a4a82b35c051024e01fab21c34b10e958863888662ac2b338c57f555b95fe556c5555607979e0c32b02cadd15fe1aaca21cb09282a2aac16f9513160d4fce56e957127aa510c1a093f2aab755c457b8b071d8a54a452989c920172bd4538806b2015544e66d9528a7e72bfc3558b092ae25054583926f19b654aa767c6ab07ea3752705caf52a262bfa6cbcadd2ae24f5457b8b0716123b1476d8af918fe434457f4be395fe2c24a898af488bb2b6c5638acb1d9e2b4219dc4d1099220f20dac7171535013629b804d08ba06d439a833b0c0a40ac46488c51146150c3cc8c4d2d4648ec09493f2867706d4026902b2be62ed4450828f0dc106d6026845d067606d43048d5511460a4cb108397229a04a4a8e41b58676013422e88c511920b043de888d0e1616fc5f187430e8214f40da8e2b0786056ca8e85e11c162c0471693c51b2e38b457f8f4d15ee556ca34caf5174a2be26cbcb5516762c645958b5f07ea569c6cb8c3c9c173d3455c8abd155e2adc5588aad156a2e9620f85111c1506d63a0804d118a06d445188a71a2e0a4cb4e87b4836b013446483c1118a0b045da8ba5036a2ee25d2c2c11749468655c8aaf156e2ac49388aac97c70cec026845d118a232416091a10e8a51a49378e2b0786056ca8e85e117c62aac2dd95fb95fe2b1457b8a8f15fa29c40d5833318692f8e026845d234251a471588c9118a0b041e1815b17c6547646288a30eb6177a5f1c04d08ba21cc198833b234251a446287450a7a2324a2487bd0e16183c2a1852f0886530c240800f15564f145808aff158a2a3c35581d70356085c5f18d8ea8d3117402688c523421d1446483c12ab22fe400c8a11247613e4279903d0a86530ca34950b90da1202a78cb0315562c0456e948585be222457f8af9151e219c1fc546995ba013422e88c50f7a0cec8d087452ab22844464923b09f240f42a28ba90a7a4f4c3858b0115f2219ca345477956e1dbc55d546995ee17848af81cf0de6284c6168aab1c5a0b7c2a889d900d653c28d0c33b009a117446288c905821cfc4738bdb003a59ac3088c13078649940aa85450106438c4369484a1c721cc06a85bc8677117402688c9118a141c960923b09f240f43078e33101a438c19d8e2aa1c7013422e850725822314464923b09f240f471993431c560cfc906503d9192228c1e3903c9c67183c5da880d1b970a44452445d809a11746e586091aaa18144518799189a375e094812f1af6177c27686a49b97013422e853d08f1029e053911088f31cd4a53873b0e724f6c23c94551b962c9c55c885f2c09372ea288add1e9a02ec6e58dd71562217c58f4dd7910a374c31c8afc9b972c2c42f8aac88f31ce47a687350e7657cc38584791b962c2458094bf28524f6ca53951d0d6638cc5308f7b1c9e542a6e5c7992db11a0e8158605101911e6af9833f0a8a150c00681bf243e4d64370807718991176026845d0d0618246aa88a32c420a4c68b83970f6a04a409785df0d4a128c23c852c9977529cacc46838a7a1a0a5c9cac1163a2a943428a868d0732ec22e870b0d061d0c3a08b0124de27547a68b9315d22c4c5b18b4f166a2b4444283a711a6574a5c9d40d25a22c224eacaef16ea2d9c5958b5f110a1aac42d94688d0732eca06845d0d061cfc5c995fb13aa5814a538dca97272e4c5b346838d062c0265dd0e3068251dc29e8cba9a8f01ac5384cbb95fe438c3a1834123422c047a693db0e161aac9688b3f163a2cbc5ac841f07ea14446eb90b9134e021c6058cbb1a8d556e588811f1665438e8d0880b08ba01343a2853d2ab618246aa847921c6228aaadd3db2ab657eab02caeb16d62d4446980baabf7202c5748ab716c62d3c71688d30001556e40589d5294e5082aacc5bb1ea146868d08741160951de29e9558a8d32c645aa859916ea2cec37e93e521ad4686580853d172537563b9854c97271a0c39f8b048d0701343a286831aaa)) (q (ReplayFast.packedGroup 6 0x3544659941b28da2b749ed8ec50b7e52345808b0515ee2b145558b091eee3b6c7278d0b14c2297c30085ff149e2614835920311ea24b44ac827299673544a36811712be01347f388c510e221bc16085b51b460f041a08cb316022b745828af915ea2aac01e887f083e0b7c3fb8b0310ce3692a89c6a52c16177a6d1c04d10de16d47f388c5058238ac1e196950db61b74a31967a9aa3045c4af804d1aa244bc6d1919528862be458093db1d8a51b456e8af515562c245818a8f0e2e0b7c35987d12ac9510e3c886db0dba4e3ea3190849b4701346a8912f27b62be4937887110de0cc42dc8add15ee29c457a8ac515565234a994d51809a3f9c43788712bce16d42dc8c13069a15142a193910019045e5838b011b463d3408b95711aa24e3c5708ae72a2a2b8c5798adf15de18e4615538f95fa01344af8da3022e4e3c6e88af72ae23d34a214d51809a257c6d1938f2a26045c57b8afd009a17dcab893db1d8a3d348e18d50aa271e4436d86dd28c607140df92cca71f045cab893db1b460134a36938f0176464c08b95711b464e3c7a6895f009a2bdca218afca71f51b4ab88f4d15ce54545718af32a5618e45298cab2cdd40e63c886db0dba518c0e081b92599045e0268da3022e21bc7ac85bc822f045c56e4f3da43221ba08bd38f15ee368c81c811715fa02d4a198f4d15f217dc43f93c510ae2c1457a8ac5083e30ac288871305ca18dc31d951313ea294c34788950bfa43240b687871e79544e4e48cab142a24fc2a885730d6a1adc0208bd911b61bdc3e58b86822f2bf4026938f1b4616f46149039160a2be45388af5158a2a3c2888713022d40e60268cbd20714e3e56e93c515ee215c6d1895f009a5a4c05a9513286656347a68afd15f221fc42b85f72a52294c4e48a5713f2295488d83e70db625b40868b0515ea362c20f85110e2618dc31d868f271e1f2c834558da866523442b95852b19544ea46887f24de013465a88c50fde1fb4464887107860d2c0ad85450a863edc0068bfb037a0b5c41e876d0f4a35ec2f0951311395a4e6d1895f0b7a431ab48c5450a860034b43c1bf17f559fea31967da9d659ee8a48768a4430d2c4384da395ba01349108da32c8316ecb0cc34910e9386e2c68e1a9b4748846d195e9867e59b2a21cec51c3717dc57c8ac51612470c6614da3a7a601344af8e1b27b6488457b95711d8a368c58493b91db6470ca094da395fa510c3c886db0dba10046d1544390ae29c49e98af916062b1458486b30c7231f2910ce1b2ae24f6ca368add017639e457b957114e22bf42fb952b14a627247e78aaa9bf351b49e98af715fa55c476285f724421e4436d83e71bf14886ab885f729c2510a7edc349215d386e56e922112be3f6caf4948d15ee48a4508946d28660134ac68a53139258641f386df0db60a443db84c509a259fca058e1aac334f4ca36911b0ec157a619f90af2cd937e642b8df92a51564ea2488cca217442c547555b827205540be551394a6539649f94e18d662c0aa01c34b215d3f6e910943312be01344378871119223148098e2b0b160b0457b83c302aa056c7ed834703fa15142a1800d037e5abc36e4fdb90ae21fc1cc834d0a8a150c8ae800d03721b7436f896d2d260f9c09c8a530bc23f6a910c04d10de16ec56e9039919223143f68c131192257c026887110de162c46287ef196a0f0c0aa815b15ee463442b9038a31b013446287ef196a25dc0fe85450a8600340df8bfd2806066a81cd427073252341a685450a86457400681b917fa1b7436f81390eda0f9c2f08ef59bf222724afc95f160d33862c788670d5640e24f5c3f52925257e4f5895f0b4e3bd24f5c9eb15fd09ce4bd82e51ca224fc1ad906704e6077418f49eb95ba2c04a708ce113d64954670918d009a37444af867d0b7e3f9c91088c49ba30cfc43849eba9c22bdc670895f27aa01346e885b913d537469e286ab10fe5b3c0c8870d2bd237424f5c87706960d244f58b04a9c3257c2da8ef49a8f351c17e53f3882a140c23f5235966e55ac55c8a9d14fe30e458a4ce192be01346708dd98b4e21ba670c95f1bb22bdc0268ce1067e0d041a1923515d22b8c5548a8d14de164461c912f15bd48d657f804d10de3764670895f0b6a0cfc1a18af7066248d45554ce195ba2c046708afe9b9b16d42dc8b1314fa107c6e68cf299c3338477ac04d10dd33869e2895f1bb22bdc0268af927aa162c2da887f0b724fcc35583311dea374476d92a124de0b941a38ac715163384b594ef586624f547f38cb5118a0e843de92a124de0d1c6708ef4a5431aac4ec8979142633cc9508ac698730ce461c53f394da0b949354dd1963a2cfc5438adb083e3742935c6ab14e629dc81cd039254148d616f948d15f229c457a91bd87ea16826ecc04d10e1350619a8a7092bf257c5834d3796d22dcc38685ad0b7637624afc95f2866350469b833f27aa14f4a9b8adc9a6f2bfc57e8d41009a21d42c5895f286646f42d685bb15ee17dc69b8aeb16ce2cdc58a887f253534de2fb943327aa5864a728ba515be21fc69b51bd96022bdc2fb8d41009a21d42c5895f28664f548de88472b26294c50489c90aa2016c29e8867167648d418751bd95ba1aac57b895f009a21fc9358d93160a46f457a526b92be4f5457b85f7286621fcac98a53139228246a0804d10ea) (ReplayFast.packedGroup 6 0x51fe16f885f0bee21fc66d8dc0a5a33f3c343868f0c7605b285bd0b707f545363cc86dc93ab217c03685f9200107663e581d90de516863e48b8686ab18e473342338f22575a08bc233022e0d5402689d50a7a16824eac609257635544518d17172204a4097886f0bbe1a942da84a30a591686119811706aa1684a3f9507009a57a496094a727b627545808e19a29a565c7a687c725a23e2c5898ab71ba62ba44268e18a5a3495496849d593aa2af2af4c7990db659fc36e5507809a5a04b20968128fe16841198b052bd22b749e994a727b62214ade946b28262f445698a611956541aa35caf715f21f1c7278a61195629c4a358ac4ad03045c1aa804d2d024af63cc92bcad0351fc2d0823327b62c04a538b0515fe565c56e87c70d562aacb0ccafd15f218e470c560b8d562c02afdc7992c061b72ad1c54317f55666a708b00aa3b217c7a7547f8b422c22a35c091204e2bf27bed3d316762a0c37e8f7ca8bf2d7c42d9680a83f541c56950bd898a1ed2768d0bd0e1a3b429ffc1c50db947de38692d0a29b2cdc67592d11669275657782df13a9112e597844b16e9284657e8b0314222bd281ec7a92841375e2d68874974b070436e43558b4250a41198117009a337c1aa8dd11eb221c443794a706822e9445188a70a8a14f41498d17072e4f6c094945128aa35ec01c803b079202b4197903d039e2bac5738ae3151a2bb431c87151bc52e963078611174a375a81ed3db0f5202ea6ebd4a72b324f6c2d48d65a83e2c2266fc6092576355445182931a2e375c1cb43558b425034a148233022e01341aa88a3114e14f41ba887110de162c66f86050d063134a5381291af600ec5dc932d1aca404c1a593ff28a2517ca354d65830249bca538331281a50a41a68add037256f457b86df03362be41f381cf2b462c24a5f8e4f0c72298452f897b1956261418b90270ada0d741ad8b0114da2b5404581450496206266fc117009a21bc43888a3114e0a4c2a1853d04660f1c3da8bdf099e132c6b280390886345c1a4834722e90d5608b804d0c1e18441aa8ba5989a1af23d4caf710be2aaa1aac2330b4201341aa8cbd281a529c910959888972d8c59f8b6b16b22e9458e4355822e183c2f082330b4201343d48d5b101a22943b68ba9294e2bdc66f886f0b1616a46728aff06aa2c24a5f903d1c9e2bd42258ae6a07b297c71b91f686ab2dd45b394bf06a9337ea538b0115fa2b7457f8b05121b1c3448647a98bc21ea25c9cb9316c51ea6acb8ba90b4250a4119853d0f5128463b7844a8f53529c937940d27a62b7457b95bd13b2336452f89c528261544543806b158108ce08b804d0a0e08cc3c98ef7114a1784304903d06ea25d4b3d847b1eb221c41988add15560b7c66f447b9dee182481e8e2b1dee1e4c4528bb50a0e49bc304903d12ea0a2c14783750bc2284441e847b0662337a23dc87708f608f2119c1170a0e08cc3048d551146345c630812f02521a942908d7a8467045c026967b0a7a168408b804d0f523d641198611176a3184452828b106a3ae44048545006e0b0415f80ad065d337e57b8aab15f2273453847a9822e013466f87a91c5640f23d4c8a3114e31843d48543025221c42ef8d7b06965a8c01d84ed26d540f63078611176a3184452828b19c138ae2dd886e99bf14f466f4ce1907a3ae42954cdf822e141c93785a1009a2b74ade8cdf20561e8c4518bb510de0a2c14785bd107a11bc4914cdf8a0e08cc2f08611176a3184452828b051e284441a8eb910120afc11a83312c1508ce45188a718c21ea42a1812910e221bc20885df1af616f466f84f509da08cc2414a11abf62aaa2d0c117009a21c467085a125820cfc71545a1aa3a284408b88c9118a54741e08bf9009a21c49a08f5910de338429e914d247616f4279848307ce40f4815837515f22b74438833115ee2aac16f85a114e140f646284f928fe40f2a8ec117009a21bc670853d0b16231446482c1074258641e1815b2a3a178430786110c123f645c883750d7a5a4c2dd8b052d3b2bdca34cb0115fe51a457e5693ab2e49bc57c8af7158a2aac6208a70ac3338ac670c117118a232416095e718260f0c67081550c1244c445152bfac6a25aa670c1170a0e32d4473804d10de21c446483a1111a59ec67092beac174f1456295971752582c57c961914e1582e5588a6b1576582c6794ce1ab2e0d2c2dd8af719c22bac5748aa915862a3447783f515bd59ee30287a30d7933869378af716022bfc57c8b0315ea2224670566f96ba2c5c6bf8a9ea57f49bc9e285bd257e2ea4acb8add15f229c45558ac52c332c0c704960b911219fa734ce69163d045e29e8116ab1b2f5437b553395fa166c53854e9a9d21c5c3898aa0a9d32c6438a8a90a887131436d5339837e460a8c6c5f7185a293c4ec85510bf61ad435b805f11ad40e66e08c871ae53106035833518813ac62c685f70c72470ca7489e0996716ec7584117822e2c1a4afd039288509ce2dc9642822f257c08b8cb304e5368e2da8c5a996732cc026912f1a162b746a8cdd11a5e2c249ed8edb179b2c0457c8ac514e22bd45e68a8e9a5f070c1a391829a1716e4b0c4cb3809a37448c68da284e709cc56e42f980d616444e4896f1a5e3e4417c427399664f6c026811704e625646a8941b15562c249718341267125662dc91d284e7))) (q (q (ReplayFast.packedGroup 6 0x2c2457f8b050e76374c57a92bd16054be657b86ab0c5a529c97c8b069bf34afc35986ab1092210c6fc967b15fd37e6178957101761d046fc96191c16257e4af8b029c172d845b18e0b169d37e61788aff1bf22c1a95fc66b0cd24afc35986ab007a2c0c57f87990ff2502446352bfa57e2bdc3168add15f250cc58386ab25f32bf44248843109a0bc42c685f72a52427452989c91956267c2b652bf95ee19ac334862d25f22b7435986ab257e00f43f793810566523439a9013177b20ec5de8834a91b1aac57f52f9acf62ea43f08ef70f2652a446352bf807a2c1c9c083bf05e25234aab8aff1a7b3d149c0420384062c02409cd73150d080eaa28add0406045c3168af725f2529c334866b257e2c1457c94a710be0b7c409901322aa3d34a74803d15ea2a3c20f95071bce384c4eb87bd17a6231c69e83bf1589204e57e881300794afe57c81170c5a080c57b92f92866529c582866b0cd2217c16f94cf20560dd495f54cf85e22bf4538803d205a2b1491f8d9929e14be61018af725f2533ab02d605161158662dd80170e863c0433c816102ae39bab02d6052989533e42f8b09160a1f1cb0c52f9822e080c57b94cf0c5a19a433592f915f22c1c57e8b05007a1634409901322aa2bd4a74841f1856379c2f087bf114652163cc8b0290272bfc91e870d15ea16ecaac8e7910e62b145479485066206ac0eb8b030ff2231c1d08f0512f225f450388eb17a6367c109881323c54be608b94cf0cd619a41018af70c5a2c1c97c902b06ea2be442f82df257f2bf4538803d205a2b146cc923f151e2c0c95f8d1aa5f32be457e8a71160a00f48168ac51b3248fca428b02a05b34748168b8aa2ab0d2c7314d99868211ec2de887288f71d0c8c9420395ba045c31682df15ee217c23d8d992ae259ec57c82031c563d3457a8b09083e221486b420395f24f4cab8885f05be2c2457e8a7115fe22147a7806b10a633644e98c3f138a15c482085c31ae6022c2f0820322aa229a7a2c791281111ee08b8af7299e18b46cc885f05be0bc4583967b017646543a0847b28522c247a28ed89b33045ca678d992cf62c1a6ccc117299e2bdcb548e2b15f218b4a6782df15ee217c334866b1e9a366401e8af50fde4e0420f92f91c265abe4448b029b332cf401e8b6116361fbc20f83f50e1e541c4638e1313a60acc15c9427140e36644db56a98cd619a442f862d27a62c1c57c803d14e21fbc9c083bf25f259fe5628c7d160559ee39a967aa4431d049104e2b8e7e38aaa67cadd299e4f5cb3f5695899614bab49c03d182653f2a67cadd05e221fc16f88590c5a2bdc57c8cd913b227144e995072d2629c457a873f0b7639e443b8331202621fc66c896b299d5a4e9dc8d72ad031d0441a567f95ee51fc57e566d8842384a903c85f240d16de2db81750d451b9e41286e71041410642f806d0bf2154278dc85f1e5e588c5d08f1b2081588e3c281ad18093da64688f689207216c48144e990be13a208fc85b023d289e3888a26a1a32154868517ba19245ea8fbc86123ed504e42f9622a6c722b4a094f9f8b1a3e7a05fc85f017d089e9b18226a87b1c3ca1e435f91a20d7aa9ac86d2a6904260038108a4f71c3c93d4e8590ae3a12470c88311c132b64338cac98830b7462056598a7a59b2053c007014d161e1df8586a253058c8944de39102378a8b0c8d322c1569e38795a6aa3f2184a8f54318e2a50c288dc58d2235170e42f85c2a2030b8c8804c2f901630ba7d2c5371f4959563f89659226e31e4462866f2ca9597e9cf8e152649595e3f888c50caa197c46381632cab31bc384803d05721daca0484c501c909e638882789ec721747b1490390d65ae20d8c869036113a62748902ac731634b2a524590d6491268ac8831a293c6642f8f18823f1c6408f544199ca51027cac8871f2955e6a1d9578a1a3234486842f990be0be2234c5a508d145ee43f917aaacb219cab2562390d258e2033c86100cd581e42b96a8a9df51cca775413a7b6504a925c6b3249502fe43580bea4eb215493a4dd390c6374aae9c8452c0d224e4358892ab77164cae9557b915a55eaa1ec86728790d7e42b835eaa474f14add54e7804e588a3b0d3d30ec150b69ef942ca60b51b4a734ee59dca548a084d30502114ef642c93bca4f7215493d495586722552742c8d11d09238643188e08047218c011421b8b5e086a615c599185532b62118cac9c87221472149d58b1a2752620c85f188159063869656ab5b219cad645878ffa161a986c263261944a601b9128a6c304d49b04de390c2378a7e2c8d31f894bce01592f2a4ef215c93b43d790ba0f5a8b0c58d22c1448e38b912286ab218c1aa527390b649cab08c6572d29569e43395a69b1f21a46c7551f8e2258427d0c8551f413cbe42d8f2e932300ac4c8543190d250c288dc85722354cde2a1951e9873167461c48a191424cda9c9c00b27251f4e35987d2abaf219c650530990f64c229a4c87d26914ade43492b6a553215c954521d91a24872936c5e324d94bbe17192eea4130b7c90451ab91aa46aa7c7cfa51f1d40fe42f903e9ccf218473355078b1e2772a0ac7f92cbd30be3728c2ea5ef164c97b4f7190ca3dc29e1c4fb2785458e45694149c9722b4725493382a224ca2c1c58322c5453e1ee914ea2df0a4c8b741d9974223d45c381d911ad) (ReplayFast.packedGroup 6 0x32aca83854b10b62c4c2da8cbf06a5152eade854b11813ac657c81170caa41cca468eb0a0e721fc4428b769d633ac4a6d8ed09e8f536457f4ed1822e19545844eb195ee045c32a93db0c5a3ac48ca912a93d749ec4f54eb1a7aa2c2470d8b0715fe2b1493d8af50e7e342c53885911b0d386e5628dc3910a0b947a34d3d8bee30b452791c1223515d60e1933903ff08f411c82b103fd11e60eb83370122381211aca13256d089e2dd8a7c843b2c0456e821d0d661aac42888491086213408b862d0406089c11a94a7155615d457f84792bf62dc485294e514c115d6a5386ab109a2bdc57c8aff0aea56f457e8b09160e56ec758873915e915d66e8870b0e725b742ba8faa846b089c555823525821a0c5d44235822e19ac334862d15f250cc428884910862134a468af720e62bf45838b05158a16342fb8c2b15ea3f6c53889d1231a274a113c6ab022e089c33a8c991556141c57b8aff0e6a2be411a833f04124ce497381f8846b1aac57f87352ae2213457e8e1b160d089e08b86690cd61acca468b031a7a00f210ecb0115ba080c57b823515f2087411381170cea32645558c5315fa021ca5393db0c5a16342b88cab14c25314584490d94c213ae6559026846b2bf411a8203022e2bdc10e8227155613aca5393db0c5a243423c95fb28522c1458485e514c228546cccb0318232a3ca188ac4921b08d4101811715ee087411394a70c5a2bfc4868c10846b080c57b821d044e2aac2758d99068e045c33a847903864ce40ff823505b20c2a6ccc203022e2bdc10e8227155613aca53862d18223b44b0c946b161130469ed8b75110a1794a2f8a5e89d7087411393db022e18b455591a721620d24b0c85bb161221dc39c949d160d089e10e811709d618b4334866b1b862aac1138683067e4d0cb2c42279ba2366460882269b872be444685bf1b862ad45678b5525821a0c1728b5317ca2d3c444811f10b656cc5889199868e1d0c4384dc395564b043418dc3160a2a3c5628b0315fe0b94444885b2035370e1a388710e862c1457a923d15fd13ae08b866b0cd2087431684eb1b862afc839c03d067e0efc705d0731771370e08b862d043a13ac57c9433022e19ac334862d10ce2aac57e833f10ae21fc2fb858d007a0efc62980870ae2274c4dbcc2d149e27646e195d289d72c1c9e284eb1e9a2be442b887f28664af41728acf15ae56046158ac689d750cc5558af915fa215c9e284eb069242bca9b44eb8b1a2b1442b887f1b0e29c210ec11709d626dc33a8c9927b618b455592bf18a6058401e84f109fe2c1c6298209067e55c49ed8af9043a3d3457a841f2d861c2c38788751c1616f499c80c703f2070ca48421d90ae021c39f88750b1616ec2b891b713a6065452781f9257208748cc52bf8c5a2c1c42b887f2ae22c24785854b8a962982858d5bd2ae242c459e8b5716ee2c6c44295baa16321fc42b8af9281e42c28d3cb0727a621fc42b8a7115f22b146c3c2e52d9a2742275c4eb136f141c55544eb822e19ac334862d155625dc8d384eb1b0e26dc79ec857160d361e6c38f3ca34f00f480bc3bf270113ae42d84eb136e2c1c57c927b15e926de715873f27a621c41988b0715f229c4b3f87e1118e0e8457e887f158a0b9492244eb89d62c1c9e28afd1e9a216c43f85f71b2e1f8446383c305660ae44db876d234d13ae42d8e2b0e7e4f4c438833109d61f8446383a107860acc41a876d202e2cf45ab8aa315b22a1417281d7012238749225017a78a405c95cc87f2772225280bc87f14a6152ea07893e89d72c1ca1393c510b61afcb308a53281e5392101c117040613ac2a58adc99a318243cc88a292bf1aac4268b61166a2d7c58988cf0b1e374a2a5c54b0c12228c58086b3290a52322a5cb010c5a19549ed8af710a2210c426865305e21aac3598cd112be506c58494c500022bfc530873b1956152c59e95071635152e9ed94c514be293c530896f05e20dec6e089670eda1b6c36e9463033a50641808b6d16722c5c2a58dd292bf2bfc39a895e99a31aac316865527b62bdc42186530cae3344a0d8b09298a000453087430b6a21dc73c833115fe2be4583837b05f229c2668c6b3291a33443c88b0299a3334401e44eb89d62c0270cc7412c8513ae2758adc99671f1c95c44eb822e080c32a86530c5a386430488a3114e0a4c1ba93db05e2345c1cb812f026613ac57b8cb30a5a1aa42c58af9202e217c16f93db257b4f9c7094cb38eda405c2da8af710be0b7c66c89d9140a297c659886f0e72546c57f4cb3996611ec58495bd2afe1f1c46052b98e26575a275c609114e0bc44518293072e04bc16f93db2cf61e4c716942915ee13ac57c90b192822584a838af489d716d42754e19822e080c32a86530cae18b4178946d15ee2be49ed8e19283642c458382df10fe25044b0950715fe1cd48978af4a163506c8588b070b720b7c1bd927b007a2bd439f8cd11cf221dc3b68a8f066227fa858d41b160e0b7c1bd887f24f633644b58af514e216d403582fd066242c270cc2df27b60bc4583887f128233644b08a4d2a0e259c01e876d15ea5814668c73f0a5233426fcc2d32d01080e08b820316022b7457c92bf05e2210c4248df9294e02ec42686b30d5618b497c92bd2c323d3470c873b2bd24ae45b84e19a94e2d8c70c8b5ea57b0bc4a5380bb27a6)) (q (ReplayFast.packedGroup 6 0x2d4c0068067018e4d62761c85713c218e42fb8a5f2352566a6d9c00f1b661cd43c896e10db936ce007821d1b662ee2700c3491c0134be39d8d2e9c0346148c3830d038a01dc0164db3837e098caef879d0f364a9a695c7992bc2263e37081050db9003e0078af88baf175c1b742339e9a48a49e9400f801e2c020d6c3cf00e30b8448c400f95fa08740078071035a51b457b8b07155608cc64990f7160a1bae3df8b02846716343de88670d7e2c242fc86390fb621e43e88f77202a2c0c3c88233120e3ecc3b187651a7a00f41f389d30276354488d856d007e2714375881905c23362038caf7001e08740388a5314c22aac57e885f035a2c1c2fb89e1161243dc5818c93160a50cc6e348fd88aa099a2fcd5712cf6529a038c86715ee003c10e89c912f632ac50a8aab15fa217c2c680710bf22a3c38a8717160a2bd4b3d8b072a1217dc1f38d73120e29c458192290d6621ec31bc1d5158917e638585f9088a21bc8aa85bc8bf32aac57a940315fa29c46b985f7035a2c1a038cafd0b1a2aac43386bf1b6617e45848639204e432c2b68af5082a01c454781d10c6e29c49148ac505ba0ccc04b81d7012a0c5c1d688188c6f35cc2e1808b11f901c657a8739010e2bf42c6885f0d7e18dc5388e010b7659ec03883e72a1118de0438db310ce35cc2e18091011617d456289191aba1adc69545f99b662bf42c68aab10be219c0d68b072a1217dc1f38d73207629c47618a8f0bf20744582943311ae24dc4cb898f083e541c37b86371f75263e2c6903b1b66410443386bf131e42dc2878a3713f24b42761cdb30b1a219ca01834b15ea107ca838ec30dee18dc0e78bd924222b12700c34b002e16ec7378071090e492420380390a5d36ce4338421237532ce20f8ec8931f1afc48c81d103b62a449148a8a920f1cd484448fd8bea24622fcc7352bce1b7c36d8a350f662f741c3c0fb06e50a8e33583bd1191075616e893e835b40ac049c6051761003e5558aff15ee32cc00794a727b638044469597043a0d3c5808af916122bf45828f770e1a18e42c681ad151e06ac04989f5146229848b088b7117e213c6d9878503aa01b42fc90410d12273c08c915883ab06ac2c686390d56379c2108423174223f447a898f070e3c6c5c3951f03aa0a8c5098a1b120e319482388d69e37052c0a3902713ae276c5e99101236936ce2c6870d1b3e206c40e8a05141a0a741658ca711da409c820814b1df5024e386858d0c721aac6f38421084628244e48cab142a588c8678f1b2082409ca8f81d111f22e1c04988de835b2be45808cb3160a1c3457b8afd0b1a003c5848f770c721aac6f38421084647dca5393db1c022234acb821d069e08046d989f5146229848b088b7117e213c73c8a7100d609dc0d6881d0f0a23f44c783871a3a2b141a09648835b0a740d688f684ef17e40b5c16b0d1106b638681ad2c4609dc5079159987e0c026d9ccab142a409c72a808717b2073c6ae8ac4801f003c57f49298f7e14446b487131b65003e5558e01043a3cf4b278ba90eda32cc57b8b0115f22bf45828b0310ce1c343df927315ea003c5478801140a302c8f18c11039e0ee4aac854522b1003e5808b0516061efc9398af50b1a1c34433874308f639e44388ac514e20cc416e809100d640b468f862d07ce2314464969717f20e8491d831909e625fc2418929001e030279ec8a32bc62292700caab1966565c10e834f1c023cf45834e01960e380457f50f7a3822f7495f803d248e040c87b52bf820247345dc4e01ab2e32cc57b821d160250cc58287811c02294c9de8afd10f617dc44f8375160647045ee92bd9cca2ee2700c7810d5628244e48d531c022be457e858d0bee594c2a8527b8e86590a923c7f904c25054252876aa383128c3fb8bf517713cf69ed89e91612535c57f94331602064479e963e99b70b7466d51a7a4c63a3a659c21d196646368b4860f0c222ec463088a499672aac5838af9196655c4584959715ee2bfc9ed880b043a0d3c57e8b011e7b16342fb88791e7a434463f9043029613ae27589f4a2570cac923832e9e7b21e42fb858d195a434463f89e105563cf41d85061917622dc1d087bd1df93cf663f863913ca163465686ab05ba416c49f8cd90dd20eb44fa8a05276939de39f8e769daf594c17d4ed1a7be2cbc5ac8b7715b63b5c2fb82dd24d135462528263001932ce10e8c939c7a579ca268e3d192623225f1d63f16691bb6a6f8ad88a972f8c597452995ba2aac2a586831602045c32a93db0c5a41cc7688cb30d6614a4a0d94c514c232ac376833f1d62354457a950722562ce26a8c33f1d622c7c5958b0b27ee374cb6e89592d8d1bb66598529022e3b4432a93db15ee2be432a941b160e56f431694c514be26145278a61195625ec428884320c21adc35a8843158a2c14376809511ae237c8bd85ff0c0223e2376c5770dda0c7a659ced1022e19549ed862d0a52506ca628a61195628546a8833f1d6232cc57a8e1baa0e2be2659cb1f165632cc5854d518a52045c3168ed10caa2bdc9ed941b1e7a386a294c1170caa194c39a8d0b1aa216d4294887722ee465a895d6dd12b25962758c5b51475152e5808aab022e19549ed862d15ee3ac428386091146229c7ff83c7101a2ea4a1484cb161252fc858854b15f142c619f96d12cb1152eade88c114c2) (ReplayFast.packedGroup 6 0x2a1455f8b61154630e458d53e7965a2d8458d83f527b94f8e5268c25208d4ede9ea88991cfe55443bb93b6a0172c0c96c8afe9a8b402c57f4ca596c22c6c5b7870f180e32946a253bf804a26741fd53b5a76a2c2c2cd8a72a76b16642cf8a74898f121c24284c70a5d4ec640d851115f947a6adf8b252b5e47a297cc3491bad4a767b88adca49f0d2c6eb52479e162b728fbc73b068e15d28fac73b2bd147065a78b55162245c45a951bb981e31bc6295113a2262c028dac341173d2e4e5798b2f16b22b0416f8b92a35353a45b38a9d0e3e2c528bacaf523562c0a8acc3411cc544065808de3160507a61da81e8a1ef51d43ff50ed958a433e5808aab151e504c58150b79152134c5d84a11960a284457f509ba8ee2af2844c2dd1555411e5808e67160540de36d88a908062ec25d2c611176a31345d2400f8a7a003a797c28f03993b0e14881cc9d1f16a46f7c74310dd365ea06888d10f236bcaf74d8585260e7a665c0a31995343eb278f3c8baf175ca5949e99b0a22e24ccd09b113124a63b98fce8dd30a0c1b545f996c64e6c4f0444b954a48cc543435585ba3c6210ec21d17710b1607d896c843b1e6cb0f400f801e2be2063c9c9127e153417482e721d9003e57b80c7043a324c68785f9001e031c28393d508960b145809571160e4f7c9ed8ba915fa1634374834915fe17dc9df9607112a294c5268a091392309488d8f2f0aa20fbc0228355154a2a1c0348a2686ab0d5458142c5801e031c283844b27be55c49ed8d0f0bf24f545d4821d069e0cfc1628b5116d62da4a9c858d13d10b169ed9571067e0b14189892916b22d4c5ab8a990e2237ba494d3db2ae20b149ef8ba905e2163449489990bee581c44a8a531392446c2a883ef00b60114521818105dd0b165a7858d0589343e0078977018d1ba69ef9571278a2ea42c682c51a1e1ba45834d0faae2163449449e9936e274c52f9027029231fa374c5f7136e225452f8a53141227242a8805b061e06743648b091d0a1ba44f04999a7be4f6c5bb90df16de50dc7af835514c2297c6558a1f204e15b43ab80490842063c1774929a7b60b149df8b06858b4f7c5d48b4f16c62d849f485f71d862782063caf7160a031c162844b0bf2087400789e928662c049ea8afd160e54ec43dcb031b8e294c50a8c10818f0b1422585f9043a003c4cc89e90f620cfc1dc921118a621ec003800b03320654687929d06e6461c906866909361754063935310ea13ccb19487b801e0b142fc8e8e8dd72d3c5b0887b16b90b164cc800f043a0d1c57b8bb9264e1bac9e282c48dd70ee48fa42c595fa0874007844b0bf227a49ea873706ea2bfca9e8b0516020d1ca1989290e861bac3868b07113e294c52a8a09142a376c6a991e3058a2072494c58d1b2e24a2763c2e911bd27a61c688a5114e0f1c5da8e33050e46cca974999889617e49ed94a7133227a25e8ca5f149e48dc583499997720874007838d17a226645844bd1800e18445da81bb2a5d26662fc8bb9001e08741c6932713322bf431c94a708962bdc2c68aff10b6002c00393db175247ec3b683c72a5e06740dd8197254e42f48c884cf09960e84a0583cb208e00ec5308443141232ac81b86c90e1611fc2dd917493332ee4007821d071a4c9c2258625294e4f6c2fc833f06160c34b2c81bb032e06545da92a723220dc460791fb098a0e849bb85db010e031c2658af710ea14047a4870b082a15cc4eb8cab17a629845e88b6b16ea26645b84bd1a97e3b1c7c5924f17a127a69ea873713d2152c9ef8b070bee22545268c25161218e4af750478c723b1a81bc85b0ada1b249f2870d0e322c52763d4bf117d3a3e19f91110a865b5a225c21d001e112c6a1cbb91a6f098c48593b10fc600f408083712c7a4612602d5712bda22da485c7e504c24ec2225c44b21ee0872225c5f9043a003c5dc800704c6242c60295df0336112c6a181fd057a0afc72c444b8a961db49f1834706ea0c3c5ff805b1cf2112c65f454b8a962c9a225cf4d13d24f5469b85f713f621e42254d379a6e2d82602c21d001e17e45dc890b13d24f5413194a7033a06dc0dd8d432c764a9c3b68e8f098a2fd43de8ec70bbe040487c8e6506ea0c14438870b160e301473f889f0bee2cba602ca53149a282461289e116d630145b1490b84c6001c1c69191264e0dc407d8b912a5e52bcb1d45f9843a17e4649890a9f771e9472d490b843a003c2fc90f70d0615145dc81bf1f661ce4af986e10eda242c7d5952f15fa50cc7dd892916d13eae0148faa9f7717dc42b943306ea561444f492996e62c6c4948b6e9f671b7436f84cf2b623eae01387b692172c9c595890b165936ce4948af490f721ec4fd4a03837e591a2fcc21d001e36cc2fc873514063c6c5dc800b037e2ff4014949b071603ec953836d04ba0f2c01c84a928153c6e01381c517f93b2620f92b69d87297c4dbc857136d280e39a833f26722ee22fccdb30bf2003c3418a0316122bdc57e8ec327a64f6c31c8f7b14c2297c6558a15149e3df4764834716023c6c4e89505286229a278dcad9295648da764d03710e13b0e9ef93db069242bc7a68fab28de3b0c593890b16553b0e57e8857297e278476185f714be2d9c5b686b3136d280e1198c671ba21c2c39c85451f56280ca3785bd0a8652fc7648ec312162c9a764c33f16a2)))) (q (q (q (ReplayFast.packedGroup 6 0x8da847c90728c6150c67e840d0a4e1a7c2dc9512935f1cd40078039006e21bc4d795371012182c34c87b3106526be4838543257e518c67e940a8ba3003cb6885d10ca6195c01e83b512bf160c99b45d1801e12748ac96d10e6a45b4a7485d1007614849b584f92a26182ca5187b3107a0a245fe45d1801e12748b694e92da252e42e7c5450a5302b499b44db967a2da458d8b6f286e00f45518a85083e1acc14b871700221ffc1a88de71432136c32689af0a2d1276007849d0407080c294454b995654e224ec00f093a195c329862d0cfa16fc4af85e10ba21824a51941b0b9e00f49ea854b26c2423c9898d97286b0dd4a355313a6ee11522e7c00f12be1824a51849d0c16173c31694451d43096c4b6876892bf127431693db12be532cac2849d0c5a257ca658ea12626003c451876d234652fc9e5943515ea2be49398b00a34716e46f8874510dd257e24e862d26263a840078d0f0b7e19f49ea854b26c2423c4af8be30dda4f6ca0d95ef14c232ac883929f1775423e5b58b3f28b22c745ba8b6313ba468c4f6495f8dda152c9ea941b27b657bc43c8a611412423c16e893f12be2c02750c49d0c5a4f6c75094cb2a7a5616a0d93df297554f6750849d0c5a532ca5f93131752003c32b8653114e228cb688391071a2ec4265854506a6389c2c5953d23522bd457c8af72b033d5c91ad23516b555fe4278881165259bc55d553d86823574637832aa88b5114a65553996522d94a838b16a9972dac58e8b750e26515aa22d3df28365622a17cc41150d4c4e0078093093a195c3169445299650bc9ef941b27b652ec98954cb893a024c75093df0c5a506c9ed91592352515ca5dd58729d9511600780932836127431685b9288a54148d494572b0e411a049c093114d5116007849d0cae3a84a17c5430a8a176c2ec800d17ea43e48e64ea1801e127432985450a86176c7504bad9bd62eb436d542390f257725f1cbe3166d481e16e9206977729fc541819114f9224e20f81d711250b162a18545288a0b142ef451b838a56c224ec49d001e3cf433e85bf17764f542a593610a36508c7a3942ea84716fc33e93d50a964d842a18545001a098ca1190f907961dac98685dd28d5508e2a28543239a3bf42ee87bd288a1db4abf51df949a30947bb88b88a3716fc007867d1e7a2eec9ea854b26c21274a0d93db2a7a4f7c3128737285e150c2a2800d2a7215148ef85dd0baa146a8efc37304ba066489591df0651146e2a184410a8a52fc2ef80fb299652ec281851b005a095c1b58375051e508c2098a5314aa073c0f28a151bb646a440d9608aa730e84a9c553d8b7e003c33e8f3d17764f542a593610a86151400682632a7a4ddc25194450ed61db43de957f9e8e2dac59f8b1d24e62d8a7a3cf47160154f62a2800d001e473473280fb0bba51146c28209067e0794b2c874512b12eee0078bbb2946181c2a185d51772095c0de837122de42b2a9dd4bf11715426adc94a297772eeca84800f1e7a506c1d093df27b62c24a9cd4bf2b0e22e2a84c543088215145dd8625093a003c79e800d2a1203ec2ee953906d6095c12e802d007a146ca5d553986ea506c5838af7160a2c0c42b95851d2154262ef845506e6518c12e8197007a1b8424d87b6a997532ca81834322692eee0078bbb0c16528c4b6960e977715142a18bbb01f617744b694449777003c10e8543081a151424e93db0bbe128c2968ea117760e849d683cb04c250245dc946b033625b40dc812f0d424ece2dc8bcc9777473497e845506e61d7c5dd4ea1a6ee54ea6f5c6df05221b6a24ec00f1e7a53a4080941b27b619f42df8ea127aa152c3769361276637ac9ef8ba9285e52fcac294231c060dd42f0854528e657fc24e8029001a0db41b88197074254bc45c8a61141224fc16e908ea85f2daca17925516c5505e080950928e54ece7508039006e201c0078f3d257e4ecc2a181010a8a502c8498d51261a0dc22b5c1550072502c2b586a0a6c32da45b0925526c11bb656d86ed15a54d86a0b8b689d43003c79e94e927b64d84750953d2afe0e84a9c8bccaaff04042a280af02ca1a6ca3995ff28c61274262800d06e6065c370553d801e3cf4a74936129e24afc1d093db179954ee8e6800ca9e3150c39d8bfb0372424a750c00f1e7a53a49b093db29e254e475083a117993a8679e94e902021514057816502e6150c1b98455001a528c016819728e6131475055398e7654dca5181c12b4554de08094732bfe518ca2154f1807200dc403821d29e205cc4b6965d00594d8601c800f0b7205d4a789505003a54dcb41815f0692035c9b08545010554de00785b902ea04040b2845529465444a84c6a1097e57faa82c34b1d8153c601c8037100e087429686a10c16528c4b6965ca9d3040401b83b722560dcc22a854506da027ca51854324ba00346a881992bfe0824014839e9e7b18246aa8f3d07222ec42658bdf0d4a1a7ca3985b902f14a5655c8ac1157e4a5455b430180d60c02a72c029004e1eeaa6fc2bf0ed5504e3889412a9b75adc59354d989a21edaa6bc3351b21533e94b86eca967134436d4b9f8b522e7aa54ced9161152766c18ed8a90b1d049275477aa2e2b72a3ad52f01f651aaa37d00b15ed51aeb1b8370a8bf20f441982b505ad513657e8ac515ea29c45478aff15560b74342540f965a) (ReplayFast.packedGroup 6 0x14a4867cb0921632bdc5e6d0ed15fd14a6007854505a600dc01d96d10a5120265048a1527e24fba12ac0371a86528c12a82d1107245bc1b5444185a6096424e800f09221104584880905660af441a8ac5179a3a967528af6979b15145e64ea595fe338c8674bcd806e00ec2a18797001a07349e84809801e1ba4293844122da54dc84980fb005a0b4441a82c31b0a39d40fd47b99dfa2eda374c03710760acc16894a31a85110601b916d2da20ed42a280ad065e0adc158836b06e620d407d8d8485a70964248849d001e4a043dc8441105e2f3441682d3079615146a186070c16461437495b085a720b401c82d31012055469b96130a861a948c2800d2c96528a5e6c00f093a124412c8441105e4a043dc8bcd0a4e1484418803d230a040484783710c160a0ca984bcd979a0f2c2a285d11a8620e4303860b29462fa614895b0979b2f340aa86a50d4e181c30594a30b7221b42a295b10376562a5e6c1010ba20db422a837310720e2ca518be928e520be858800e8d3b0cfcb2c4441801e127494087b90d3a11044168827105e0f2c01c815510121a94b0794a2905f003c24e916d0922096494087b90882209c417882d0f7a1a741d0870b27aa4f6cb6894e9281e00f427c87e32a262ea42f0860b294615140bc80ad0d4e162c436832d222206540cc829506ea4a145978f1716c5110634e83a1001e12742488259250211041e581551d4a0964248849d001e4a043dc84410d3a0f2c0aa815f074200749ed85271062423c30586990a8a020c06b8bcca11f04042a294732bfe35443b24ea5801e4f6c9d986a68883003c8b696d129d200f4290844110720b5c145802705023a92220c52122da53a4b688991126a11046c28ea582f20dc42ea86a48d3b003c24e92810f721a7441682d32a12350a34ec00f093a45b424882590d3a1744752469d84b2040434e82d705160a041b74ea5801e3a94290803c9d4b003c9408839132224d46c2844106d5350e84785b90d3d11067528be9001600f422095aa9323539c754469d84b2127400792811322151408092bf1a860d34057816510e61a7434d950d10721314aff4d43801e04042dc81750d461154a514991801e45b42a296d129d2174401e80ad0a420cbc847883903f245bc73a47b984b2124424e800f22da4a846e88991079600e408087b91a8620223dcd36b0a4e46141b89293050e528caf887b89323003c24e92a11a160964248916d0a8a17449d682d3007a148475c87e3211e24d4a51807f13214eb67458835230a4bf43dc8935052254ba950c2592542516424e800f22da124412c92a1281e53a44388331007a14849b587bd0fc62bfcab9877726c32bdc5808af915ea49cc57f5313967a2cb45b48b6124e62c6a950d361001d4a168f38b0115f22bd457f927715ed479e43c91e68ba30b5c140828b06d50b4e01c92bf1011096624e800f0e8209cc00d82590ca6195c01e82d30ba20d1c43b823b0d2a0afc41d45d1893a003c8ca874104e609643298657007a0b4c00d85d121f237e641d8dcd8d2a21ba2e8c2d30e8245b4437869505aa20ea12cc00f093a1d04139801b04b20b4c2e883470476078c5dc45d1893a09641698037001e1d04139801b232a12448b693db1b9a0e8487c93ad1bf220ec74582370476140c1488331294600b43dc80fb2be20dd42e8886e9b9b127412c800f22da424c07d8dcd1b0a54dc1b5526b812229c26e6c2d3001e1d04139801b1b9942e666c896b2d49424ea9b83729b9b37e416ac03700760aec8f5837306d608dc07d95ca84b312744bb800f093a1d04139919522da09641e5803d0a42423c30594a305aa3ae4143851b9b0a0daa12cc49d0e82003c01c81010a36055412c88091916333c352883310760a34a514ccf8a4e1a64aff4c8b8e8221ba12cc00f093a146c0aa83a102021d041399195092245b49ed82590f2e3aa4a5194e70d4657c4281837510e20cc42e84259801e127428d8543001e12743a08273232a12448b6886f10e20cc412c82d50456088ca51854528e6424c6a8819a84b3003c2a1840f250a0e8408093db106a20f42818699212609641b883750ba317443d3cb2f167e2b6ca178ac08ba34f5456285d115ee2be42c587a705ba29ac5568ab9156e024420f83f50e1e42e23d3c8791602162c6e692a124d5174659e8b2d157e3104542451b820200e43a08273232a151495f80af10120594437869b0d3a5434aff84c510651246007849d0e6a174424886530cae146c989803d2972333c87c82b30572322c41a87a7254d333ea1a80fb2cd61ecc4c8802d0a4e333c645543586da0dcc8c282af19154c4e0079445093926be0058fb88a37003c24886570ca6127439a8273003600f41698c8b262603eca1a849d001e1744248873504e6006c8fb862d04e62bdc5628af914e2347455544918ba2127439a800f135e124401d852107961514a3a9445211e181c30594a30a365162a3ac5210e6a09cc847860b29461ecc16a8eb8a11f1a94b068179025e0db2248c00f093a26bc2e8908f288a532c01e8491227f181c30594a30a8a146a248c545227e1244a3a55378a8a09745db513fa30a0e2c293913ea9975114a5cc73528b30d3443854458e6a4d862dc886ea11f003c847873504e6006c01e82d319164c4c30580fb1af54c4e16987350f6600b46fc81c123d6)) (q (ReplayFast.packedGroup 6 0x24c0078d0f043a0ecc2a591850f76009cb258be88a97181c24f947321f20f2c15c876a843b08741d9879d29464a9c130875f28e60f2a1d9d409295e58741e594a30a8a3544a3941fb83f6040c1d984db071a57121d9c103036a0ecc04944418d661d5a049c7390a8a003c0498bb9037e3eca1d9c21d25f90b16081800f2daa06d20fdc103001e368c0da4103869e06d4007810303f6152c3d384410766182445382c5071e07349f58bb88f4f338c2a5c1fb02060e8400781b50b6a4f6c39c8093283651b43d38b07161221e44178df92a76178452f8b051c16293c1e5803b057255dc44b83752366152c00593eb088651ac0de80fb005a148c203847e905f0e8443c882f28121db44b680fb194a51aa417c879043a0e841e580390cae0404403882f0eda1e74a5195f1194b0dd469a47a7801e024ca36941b036a07ec08183a10b6a4f6c58387a727be2c246fc85e11c1632941e54e0b8cae0554a0b4df9aa76297c5278b03296a380a3d3cca50f4d350e5dc81b92a9d1e9e10e800f02060e840fd8093036a1104583946d28364f6c1e580390cae0404403882f0eda1e74a5195f106ea1e9c43c8d35a3be39fa417d4af2946423a0fdc00f036a07ec41795c5001e06d40fd882f28da506c2da91b50032040c1da83b707424f6c39c8eb1064234d49ef8d4316120064a9d8a5f149e37e470185e1007a194c28e84870d4213d4b0685de9bf329844e492ab007a147424483e71bf21dc45958b3b0b862a0a6fccb291672170c5404d4396d22ddc5b98b6f007a2a8c28e8715090e105487b4d358a861514478803d001a128c131819b0db246220fdd6d1001d040e08181fb19c7003c0da882f2b890e1e53082db9956242a0fdc38702060d3c0da800f03f611041d941fb99c600ec1c38103001e06d42da8609114e228c6878e79071e2ec431282db0a46133ca9b82c303f6002c221847f0e16433a671c38702060d3c0da800f19c620bc69a8743076534d6007912f0369338e1c38103069e06d400782c519c60ece5838f470765338e00784418b6a49ea1c3c00f036a0e1c01b844119c615140564ce3806e00ec99b482f8b6a182445383911762148c1a944418686382a1c3c5b5236a5b4416294e9007a194c28e8545015a44ac19780fb2c1a07e473a839f2b721a82162d2811e79040e00781b50e72024c4178103105e0e1c0078093036a1ce41628ce303fa15142204ce38a8a024ca7485b5015a44ac99b960d0baa176c28e86a0858b0b14007482f905e32962a280370076150c00681e303724f425e6ca6113d732ac4c8caf712172be4562910714e122be9588efc905f06d400780930e720b145dc882f03723eac37486df1cea101c209802c905f34d45dc46e99f563612162d2bf007a194c1624387a02606d2081c3870206424a1c3c54b04ba0dac1b9838701f6361436e454b9f721276200800c8923098472c40938c12024a162c4a3058a182c75094a2888312442a5849d0802101c36c84410019127624e86de8a971b7424eca3506d5124624886df0db63eacae544918802101c00683870dba110620987b6870f28d41c395ca85a71f1c4f441b5801e06d410142d185ba559212ccb3516262d6c5688ec915350956ab98b5c836b1274007916d09224f5412c82d3006e110412a87e505760b0415a8ba906d60dd48c2838b0a4e181c6a1862d036a1c2c2a541b5a7aa4f6c685883d06a61db42c581b50dd10956007849d09220964220882f05a645b49ea825507420acc15c82d10e16242c9ef89910a4e20c48c292a7296e06744f58b0917524f6c57f8af515ee301c5028c2518162f34a2588af1602575c57c4bcdaade22ea4f5cba9165a2da45bb8ad91546075c6524991893a003c8b682d30882124412c825505720acc168890b0e164f549b8876d126a1ba44c8862d16122bfc57a8af707ea55f4530956f208d264615c8809236651aca97829129461a7c352895f8b725832404d18506ca45bc26285de8dd32ddca1b931285a33a2c41a9185254e46cc0138be884ab4f5400784db06ea461429382550c5a0b4438590b11752152e374854b16d62cbc59f8b1d16c627ac5b8454b95fe55bc57a8af707ea2be482394930a962982374cb3d165a2da45bb8b1b286e558a168c00f09b646142938d0b05a1136e1b6836b01f6040c141952e85a32c2401d803727aa003c40593db0cfa1ba441d88330c5a0abc1688ea5126a0daca51837506a6162c26d81b595ea2bdc4048ce3036a2d6a404caff2ade0fd457c949320f111061698259093a003c24884410fca0aec16082bf13222c2457b851bac2a2f32220c2d304b21274007916d09224f541a793db088218b428d83a1076a0acc9f38b0910121c2cab78af710f222ec5308cab15ea386c58048099bf2003a34ac879117632dc73f451b888218b41698259093a003c8b6849127aa0d3c28d869510de1c2c858880905a600dc01d895f001d146e220862d05a6096424e800f22da12449ea834f0a361c2c858928510134f9c584956f15ea2bdc823880914c14a1601b803b12bf5b444af50b184c23a943b2451b907620cc1578ea5126a146a752c3871d512646b68832f0a5344d41b9444185a6096424e800f092211043858529076a0ae4584899110622b143b28ea493230ed45849371132242c2294c4410e16096424885450f72) (ReplayFast.packedGroup 6 0x1bac5998b11159e38e453d46eb8bee3a142a683f516191b169ea8f4d0d8a15442a983f52bd51b163758b3488ab46342a280930e522ee40058d031d1600f43ef810108aa0db41b9819703321c1421e86c5005204dc6bd46c5873e08242a58349015e2f2a2a5ce7717fd14c65a98b3916de5544a478ad488232c345888b1921c22c5a082c53d0a6200ec01c81050126152c397843319aa13cc2088bb900162fc467892d6882314c4049803b0072152c3978cd509e61fcc21981050a8a150c0068ec917e24b5c1f38411099e1b148fd886f0b16529c5818af715fa2c1c9e38b048d8b3934acb85d716122bfc5628b030d5a22048448eff041d175e57f8b030ede2c122a5cf4d0a620414a5380930a9617842eb882f0a8a4f549ef8737285a557c7018e8314aa29345118c250d8a10dc00685d506da0dcc75f823f033208247268f7b0dfa589c6fe8e5716511b16082882f27aa024c2eb94a7285a557c39b85e11c0629546ed85450a8600345f885d519ca0db41b98375047e066438487bd26123e9a2ebceb50bae469a2a5c531020a024c2a2854b0a8600342078be70f621b1470d935b09ea134c8c2901c9c37529ca16955f0f621cdc9ef809317e23b2467284db1c9a0dd48c293b70936134c52a8a4d0a06376c6128f7b0dfa206c70d87c12b491b1608293d5012614c42a5942d294e557c74187b10e6e4f7c2a1840f0a8a0034362935b09ea134c2ef80fb005a095c1b583752b964edc2098a4d03ce07cc61294411c9a3decb1296268d8b4f54a1694a72abe3a0c39b93df01262fc47648ce51c9a2b14649902f05ba4ef45299441141224fc35686c51652408c58b4be7812614c42a58105081e2f9c9ad84f51f6642da80ed32709b53f7e55b82dd15a13ece58483c7294e40746494be78a8a0034082809317e22f9c1c684da97cf14c42a28093001a2f9c5f881051f661bec27c85df114e0e3c1b391e09f6714c42a28093001a1c2473a8bb10936140426588a29e2f2cbc58e8ac1154a2a1c61c8b629d9307cc6ac8e49065213e4ac74be7812614c4082854b294e338c38047b9909a55fa2a5c5450fe61ee2231c463160514c62a58545020a024c29891a717ce1cbc7648f8b085e003474585d521d220125f3c1050a9614c48d385451f663c5c0498543001a37e42ea8be710093ece0498ec9a57e44e401e45318a9615140498ec90a621cbc4388f8b085e0034745880529ee424ca9b80fb06d60c14ae54f8b8e0a1c0415f88048a6314c478bc543087914c6298854b020a3b243d885450a863306049800d081e37e440290932a6e53dc07d85dd06d6134c6604ec98a8a024c95f8543001a3a967528efc9d8710f4753d4f31d4b1fd401e454b905e152a750c7c11651386e7ef8b589aa31ab478b454b8a96041404985451aa2386c3978543001a3a2c402953729ee0dac1c7919103993a2e38181f10332535401e4e1b812635442a2854b020a14c42a1843d081e00346fc8805212654dca7b85dd216e46447614df98e1253cc0cc94d49777513457b454b905e152a2ebc60f17622ed43088b9104b6175a2a5c0931a6a2eec39885451aa2150c00681e70e06201401b9537056a44741b5854b06ea368e57b8af915fa2c245558ac514e218e468e423b90ea11ac11d4d519d4e1e7c24f88a929f2177a6a1c7a1115134d61a08e5297772eec0494ce38f7a324e57b8a1195fe2c0c3568a1097d32cd45b18f8b0ad92eee2a285430b9d22be38291eb0e01173e21e8bf10019041629e80930e4604142a288710b9e00e401d87a7115e10cc8098bb919aa2fc40f981950fe63ecc1a648af81261c8c5f445cf81261c8c08288710a8a324c80988af0b9e0d342a18ca525fa2eec20394b2994b1c8cb478fb297774bf4203879b1a0e47f22e7c5450e46173c8b38037257e2012457c105012615146498723233222bc9318ebf257a536436e86db03721272457c0930e462eec2a292bf0a8600f4457800c9927024c39185430c1710f43058bfa820b024c3918105007200ec3d38be908664c542798c9325ae101c5dc8bb11ce9324e0f38bb898bb13e427a870097d315142a196632b451e9e38184fd0e09041604981051a1e1c8c417811701f6313436d87a711512eee08b81011a851e9e2038bb0820b024c39194f1105e1e9c6958104905f56e45da47a78a8a045c07d8c4d0dba1b6c81b94390c17598c38241178bbe35ec2609442820b1e648a6938f0db5024e049800f0caa045c7f383bd118a2fe479e87a70b6a21bc43987390e7e2f7428e87f70d3e1a9c3d8860b020a05e406984808f4f003c0498655022e324c00780930caa045c79e87a71fce14f432a88c50f7a2f743fb873726c11e9e00780930caa045c7f3882f0f4e579c5ee482f8126003c32a81171fce0ef41dd88c5253e00f427c84f3227e544a3d3c00f0126195408b8f3d1fce0ef446287a70b722f743fb84f909e6544ca5185431772175467e81bd04ae1b8437483708f4f19547f383b907762314437873b03fa2f74279869f29462ee40de84128a971d0c1a592128767107c82d42c5ad762c5210ed1350655080e3a0827283d30d040f440938a7a024a0fdc1bb001906d60da8b088127003c0498202836b2eec5424093801e06d42da8c5d0125040e0aa86a68127003c08180932b8a18241c688a6812706d408182c503f6))) (q (q (ReplayFast.packedGroup 6 0x117e672845e90272bdc5828af910132bfc94d8af48d9b16d4219851d10ea48e494186a08c572cac2ebcb5f15062a8461c8b1888e73a84595445f8c562bda1cdcb2f10262cfa1b2c39b177108b60828093045a1ca41b28bb9000e002c681803d020214f4438886f0b6a16e466785cf087a1c146ab819906e20dcc0aa834d0d4a181c8c243658e523cc42a1853d10de16d421e422d8a7a2ee40058365012608b4397843d0bae117c2398037020220141b881990e11117e0ca819708be1c222ebc53d1772002c049822d0e5e10f41b281051e7a1c8c39b93d50e621c2ca0d800727be0dd42eb8473006e20146fc8d590742393457b8b07112e294c504862b230a554c3038e0a8c5718ac2b5900f2bb655d22ebc3750a7a2ee40058093045a1cbc21e81051e7a0d9439187b10e6e4f54385941b000e4f7c0ca828f0e12528c3de85d11982140c583889714aa376c40d8b04845b2ee41b28093045a175c2398037020220141b881990e05175e0ca81970e06117e2e8836a845b024c082853d1772002c1b28f8b087a16d443a80071e7a117c9ea822d230a0e2c18291770c0e148c23994ef1c3e1222116c37500163e2c21e941b000e08b47978473006e2014745916707423934583862b05ab403c584422d83ce018c40282b51dde174411682d488bf04142da800b000e3cf40498ca50dd21b7436d81bd2b96117ca51812f0d41174e45a8f7a8ad740445b1436581262ee4003800b0ba61cbc29e843d1d4e024c0828bb90ba614f439787230e623cf41b2937704c6002c003810106e20dd498687bd0df615ac0cd8809071258ea2e9c093020a3cf45dc836504c614f423883b702020dc41ba85d70f7a174c9ea941b1c9a0e84583862b95fe2c2443c88b914be2c1452787811cfd15ae0aa815f0742024c2e7801d0c5616e42b596c901ad18ae9ea941b1c9a503c58488791172297c5828a4f1cfe1e045928b35156e2b446208a7c8ba7024c1b2847102aa14f400580070c1658442da91890dba1b6c2e981950d42117c38245d784c60d94238810106e2055429e800b17ea1c04381930d0ba610f40ca86df0b6a152e22f86a086cb4afc7524363a1420e12082c09306ca1ca40828bb91a060d8c01c87a703e60f2a1b1c6cd01260d943948bb91a06002c8c68105074211c49bb81010a7a175c5e58415087a152c3158be706c646141c488090a4a0b5c4db86ff106d26de1ba8e4d2ae24f7c38187bd03360c145d58a3f165e2cfc5ac92cb15b62dc45bb8b63150e17dc3568091136e34925f3c00706e2065ca978029293635ea315cfbb022e06fc315813528f5152e0038347036e152a5e5c7290e021c143de819503320dc41ba838b17fa2c245d5ce4d2ae24f7c45c8a5f149e4edc58345d7977204149bb8365231a024c39484710a7a3934ab881010d9a4f7c681800b07422eac1b8823f04ae065c0cc87050e0610f43de8bcb05ae175c3628afd1172297c527957128de2c1a2ebc7290bad2f2e39487030f7a3934ab893df17961b1457f88b916062c1c52f87770d5a55325e5c7290e061c147dd86df215a1194415823697573afc6bd882f80523af2366cbb906ca46340498105074234dc3ef82631dd60e6c3b280fb26ee1db41b883750a7a2c24a368e4d2ae22c1c36686948d8b3934a368ac116e22d8c3568ed08737128c362436586ca4f845dc839b007600e40828093079607cc37587a70e461cbc9ea853d1e9a1b149ef8737285a2bdcaaf8e83277222545298a4d139230942a683f508211b163f98bf486cb04145dc8093073600ec01c83cb0dd61b141b285d5114d1b1636285de8dd713e427a8d588d8b183c5da8bb108ab095c1b8439b88aa024c1cd872327aa1cbc0828bb926ee002c00393e107421b149ef85d10e6e50b4aaf853d1c9a3d3421e8e8315ee53cc384810103320dc41ba93b70d2a294c37e9627141227241fa91712a411b16049839b0e5e1c8c3988bb90016001c08282630a7a3b0c0808371261a1bec0cd828f039a2024b0e439b820a2ee49bb800b08aa4f841d0809308e2040429e886f1c9a0e6c9ef85d11f161c0c21e8461032a066436f837127aa1cdc5838375112e2c145268c251606434c584439b812611c4080803726ee0e84131837105b20e6ca05916f0ed10e6e1ba809310e20cc4437853d1c9a002c926849f230a175c986839b0f7a1b1421e85bb1b451b163828bf1039e4b5c58493e12bda22e4530897b158a0c5c4288fdf05ba2ad455e8aaf251a2afa2ebc87110de002c003860b20260d345f881e7037211ac11b4471915e31bc5fc870288ab041404985451772002c29e84550ba211c4397843d29e61c24080819906e22ec43078bdf0bbd11c60828093177211542e8870318de040423845d185822012238c093020a2ee429e84551f1610549bb83a103320dc41c68bb10c1e045c2ef848b1612565c72694a715ee2bfc2eb8b0311021ab45628471205e1f0416e8b3b0dfa3d2486b447191021d54afe8dec88ab4b54b55826311522eac1b841058a7a04148c6854501261ca422a803900761fa43d38cd50e0210dc00696631dfa079c0f981991cea0dcc07d8375082a1ca4ab885d11c521db43d98d8527aa1b145978b59163a2a945bb8b630bee0fd467484708d8b4f54ab88e4d27be3d3458393b714a627246558be915ee1b1402d830f0692) (ReplayFast.packedGroup 6 0x21bc2a1843d08c249e47758bb5022d49e629b82a30cd2232404988c50fe22fdc29e83c10df231dc2a1843d1fee2bdc1d08add24f22b1270fc8a3114e387ca055279a4f2216c57f527994e25abc57f82e510e20cc492bcaf9160621ac67986ad0cfd1c863908700a3672bf48d98b049daf30b46328ed70a9945ee86495f922f53fbe0cc81f692635b8436f40f1939241044e4903b1fde1aec07888d70a1e24dc96843618db637aca6c40f191ae237c47a8931048a0ddc0788360a44f2f6c124521383da4e3219ec09f067948068d38b02a3fb079c3d351fb87e22e8a5c6cb23171a2d3a4afc53d0cd214dc04992ad057a14dc04987fd006e00ec5dc87030e5e257a8efcb07158a0b9457c91c990d6581a8e0cbd30da146ce57a925715fd469e57a917115fd46465819227158926361728fb08c7718ec4c650bda49a4e225ffc8890d5a384a334c66b0cd22ffc01e48af8e4622ba5ffd0bd0a6e024c33291368e9b1cc45ff46658a6e024c3fc866b0cd2199415e82b908e21d343b5872f24f142f63348537217a1fbc04993810e520af4159918d98d61c1c5de846719d944fe2fb9528a23b2b74b1a8aaaa17b14dc85890bd012607ac77fceff15fd42f685890bd1609435e4358ad6a16314dc04987fd0e4642c438150bd960614dc15180930cca435c88e90bd1e99447629b80930cca0a8c7ee90d7216e18b488e88fd15ba2be457f8ac514e2216c3568c7ca23b42dc56e8af911122bd457f8ac507ea216c356876f21ef0b94435820ea1d3200457f50d783d638a457c90d3a4de2b745558a8f15fe2b1444490cf90d60fe285ec8fd27a542de19f935683d71cc40f550b183e22ee2849c2dd065e2b4a847cb53169e2ad44008a98a0f356dc5954ddd914e3774451503796a22c8c5889507166540be8e08b22a03b00dc01d8471273140460f692fa9f670efca7e4fab95461e045504fa7a2de4bc27a4c73d26553bae3928dea9da35a5c0ad88cc9d4f3a9c5754ec982d23bea25cc4d3230912ce25c84b30d0d3b0e55d8abd1d222afa75fcb332b4e2d3a75ec6b52cd90cf619e832a9d6b007406a41bd837a1b72755cc4d005a22a414786dc9d4f2ae41bd8b689bbb0f1c6ee4e1f852642f2327c64f114d2eb662e8e1f0db63eac5d641eb8ffa07aa752cc6f118a231c33584709d430f843804e8b887a1c0272bc7fb2b25394e01e8e29877e3bc2286c50d098d386e4b38adc9c170efc4664df98b6654126a9ca091aa537b638d91a49b67293c9ce4daf960635ee3df8b009a6f16c462d4d258fee2f72667d26f160252346594cc18b6637c2659cb0114e22be457a8a8f18122b12651cb0519462c0a652c5b11bdd328e5808afd1b662be2637c66918ed306e39c8c1a933321644cc4c418b2a1c546594c09883e219c0eb83370122480495b4bff8fea07aa5f7c43d115d2fa65fd8fb9038e00ac2064be783da0d047558e52979731741f088ae97574d7c5214b7995c22b7c5748aed07ea4ea24dbc76d0db61cda362c7f50ed50a8e08082a30d8922d61de856a8d8b040404986c50cca19a445a872f1772257e005803d087a1ff477648b582021b143348093116a2ee247ec349147d0b6e16d8a52916b00f45ee87fd1d1520de1dd8ef08d8b040404986cd0d89204e63b803c82f759140bd46cd87764ab2362c03d012631dc0804667899214ba315c7fb086e1c022edcc7717b9175622f8b088ba7347453d456b806e104a27ac8791b5e22da082c28306e1040607d862d01260414394918d092e2ee40058d03007a195c333810102c605844c5957106e647347458e4906ea08fc0cb81990f7a1c1420a843d0ad646147dd93d509ea2bfc5b8930916ed15ae72693df2ae251b427a8b2f167e2d649658b770d8a34f44e9856c89eb39349ef9571180a297c5278b07276e225c3b68fe289b72254583449789f613fc380410581f6024c08285451772002c29e85db092e00dc0b191cd100a3a2c6048df889372dd45b187191639125e01e825d06e611c4160872f087a3bb222fc8651589104e47e8372881f16e4a824367856a0ac4381422d856e0aec381410581f6024c328803b00722ee42ed81f3239103ee0828093045a03ec39487e90a42317441d8833051a528c352869f12be177a1b2cb3f15822b6c7048a8684af18ac55e40fb9772002c0498105045a0d9401d80391e7a103c39887232aaa1ec420980fb04ae461426d83cb0dd60cfc2ef830b061a06ec5bc42578936328a07dc093020a08b401c803b1772104c207872f0e461cc4385853d06ca3cf412b86eb0bbe03ec1b383a116122bdc8078af928364f7c584886311722bfc71b957886cf07cc00383291d9213bca9a425781260414116803900762ee42098f3d06ca103c39187b10016555439787310a7a13541e5845f04ae3cbc0cd83670bbe13d427c870884af0dac1b6825701f61774651802c88bf16fc0cc8e7506e603ec22f4413a946175412b95b906e20f2c14781f30825103e29e8bb90016001c0498105045a0d9401d80391e7a16fc3d38c5d03ce07cc0ca819907960dcc73a80fb0baa103c65286e90db9103e26a87b10d9a103c22f8ca32309117e672837528364f5439b93df1c9a2c1c44b8a4d184a294c504839f04d6117c40984970ad6174cb659574892f225c52a8a2314a6282457b8bef0c0217fc57f84972ae9)) (q (ReplayFast.packedGroup 6 0x1a6e32b85df0d36059218ecf0529320c72978d66b00fe04b40b252d58e5221bc2d780071bb2151a968cf0911814b366a78b30a597440c2a98fbb96360fd45b04f098c862be25fec3f51a3d0c1e183831107262034455c52728bd0c1e183807f026a22aa3d2c7e70e5221bc2d78dd901e6597c00389352a5e0a4c1ce81010a8d03ce39480f3001606fc43787a50b6a16bc5fd47a59f761c843f3872901e64ce419f800b037e3f8c965886f0f461e443de87a51f6e2ff43b6834929361b7c57e855717a355c45848bd12cd64b3431685df1e114b367268bcd18092f46a3d8af717a20eaa965cfc312ea2fea7ddc72901e606fc36f8d2f1a06002c437846117f63f0c9ad843d19ef1fa49b540f381e61ca46e88d5b07c633da78dc5c719a72c1c2f68af6945356f478240f38e5234bc5c08dd110de33dc66985b10b6a118451480f299a74d6c21e92cd03ee1e9a079c729001a34bc6e88cf710e221bc2c58cbd17023c6c2de8fbb005a11842198467120e1b7c18292cd007a07dc0798cd327be55c42a295cf1e0e3a3496552cd86ce33b267bccf70e414b2e57b8b09160e470c76c47eb8e061e9c3f540c5a456031295fc865117229844e4854f15ed4af63a08c28a02b482456e464f8c2a193a664ca5313c62aac189887910ca3b6445b8ecb0bce171c2e280e12572215c42a8af715fe405495e8375230a226c2058cc8a57b0c4c4328ed911760e841b652b990f2380c44c84b102264bfa956c88111062d1a953c85d05f92bbe5738adf1fa22bba950d10116114a4e3a08fc2a51b02444358595223d3216967893e81bf16cc06f80db0aca04c46425285914e1e8470a528381464fea4d3c9a7194e4bda940c5af10dd10760ca8f7e8833106420e8b8882d717a40b55279964a2d0c2f18b4e9d1b3a345a58b570bc62cb2931d3b51622167453d446d88da00728efc65926a9463645288a3071e385286bceb70d721e3a869c1e105c21e3c35d89d8a0af1cc44384231868601ec2d9920510ea0884118832920ae037a858c73117cd323e42d8c8ea0af5a0c0bd4fe78bc615327dbcc5d09513bae7a594de9cb70584339442791ca26942b8856d123a000c2134bff97fe2dc233cca61117514662178401090510ae0168c4d1cb50ffe1ff803d08561462339c67301e219e2311c4d10c453ae675c85508a3314642414eb99d1a178c5a54be397c62cfa752c0090165198e5038663149e1ab44c982f313b11c9639286da9caf228c26586a89ca713cc27f86a69c6706fc8454e1f9bf200744adc07d069216cc4ad80de9c170b5c15782b306d533366fd86db00760ad466688329bf71b6c75c883d199b11bc7db4c6f914a228c181c61910190a6e186918700fa33320c1c183053609d40ef8303059927be39187a72631195676c8cb72a5508363fb87f1087d07ae4b686e1038a06fc10692cc822f2cbcaed8b6281e314dc0788655012631bc462968d0a6e024c0788c6f0caa07ac15196571fce27bc6fd8723022d37ee29b80f10caa024c6f48b0501e214dc15186550126595c66f93d515ee14f456e942716062be45628aff10d60b943568cd9140a44ec9004bf7958a2bfc53882e524ad181e1518adc822f308408b85b50c0e528c2a1840d1bd52f063fc8e0a889f1c9c2274a17949e3b92457ca6f240e2aa2335c3b9119119963c390568c2306fc4c74605a9023a8a0f5c7fd118903c629b80f1012644dc3f888c50cca2f02078c53d01e214dc0f5809318de181401e866b1bd250ca302cef10ffa0af415994330e5246320f5c53703d618140498c6f1ca518163358a1683d714dc04981eb0e521f9c75245cf88ce1c1a0f5c537012631bc30781eb119223143fe83c313de181470f85e1176a18442a285cf1c660e4ca9745cf8a6e024c57b8afd12be31bc55595970a86173a334d0d71675173e9378af916062b7457f8b0521a6222435685cf1cf224a453841eb8a6e024c498860f0c5a19ac33483c3216207ac457895f95f221ac56249318b163c9c7a648af95ee2be45818add158a2bfc582885b15fe1ab4172888919b2361c5028a7111fa469a0f5cb0516062be40f590d28cd319ac63795908c1f14dc15140f18a6e19a40498df70a7a14dc049860f1dd61c8c3348de9175a257c93c80f1046615148b387fb115e0f045dc8e492a22178493194d9160a1b6c1f38af7279a2c1a078c5370c1e4eec29b80930c1e19a46f48eeb0e4603c44db83e715ee2be457e8b0716062c142c68dfa81e319a429b80931bd2257c77592791cae22bc09d87230546183ca1385bf15ee2be457e8b0716062b745828ac523be21ac2c6885725720b946fd8d3d14a629341f389f3130624c40788aaa915f1c8c66a8bf7115d49e677592790a6e024c391862b0f4e2fec2a29662a4f314dc0498eeb0e46150c2a2860a9caf14dc1518e5701253bae29e92790c1e14dc15180930cd2232446283c10fce1cdc775502b8e62356a775caf7284e2bf45818add15fe1ab48ef4ce3a93654ba1f0c3e10879183e29b80930cd223144648c770fe249e40ad860f0c0b1c8c8158605022e45bc35e460fa4f23bac29b80930cd223143f88c77119237a42a18545001a2fc470f860f298614bc96b8537012619a446287f11bd2338a93cc537012619a463b895f00793bae29b80930cd223143f88c7711922fdc37c853d02b6) (q (ReplayFast.packedGroup 6 0x14414380f10c1a0402028c38d114a229c26893bb000e22fc7ec802d08a6014497948bf804e04d48a24287871a229445384d12776451c1438e21005a338c09a8197228922f642d85111f3d211e45f88471179271e4e38d8c9b7b392c6de8b36a78f4f1c6c653d19e02131a9e6c85b0bc63f449e3c9c7189d4eee1c688a5114e307462687af0256526c0df95cea7733dfc1f18704a1ef29f453b8a7914ea29b453783f510b6222c87b53b795aa45c4568446d91aa21543c08e6c84534be42d690d3241e028c114846d0b114d2632d86049cf72c4c3b78b16992f39ec59247d9992e1f6427286f69f7b221c7de50878f32421a061c0c323194a1678990690d1123fe2f18c34902b25445098213102a478a061cbb32509017616f80ed0116017406188ff12e538364338e0d0ded3c5643191250c863c526e9c8830c86374a969c9f513924e0a371c6e310e20c1445252b383ae0ccc04890491afa47b2958c07902ee035a8d7c5a5086a162286bc43507be48e2810cb2f0bee2dda295cbbd0a564daa634c3c70c4510a62f18d9b203e4ed4815880b19ca1b942b38c6916262d8c53e8a9b0a22220c469863300223f444fa89f313ee27c44e489ab1376376c6128fe508b617141f883e909be10a44d089b309323f146b38775107e2e84034855098d3178c42d8d9b203e4ed481083f518d215345438c2d11a618cc7a048fb910623ec45b4c698b36178c42d8cef07ea14442a689cb185a26b44f98fe5154a234c3198d8c8a0f34ec283833f18d1318e1fa871d0b3614446319170a1a70d246d38fb502aa05ea84ac4351b2a42542798f8a9f633dcc67dd2d30e091c9e5be843903da1c9c3d392132566003472492b119f5289634f86a70f1f04c40bc474b86823b02022d16f026e1b8426683dd2b4200b2001ca4f185a21f488288950a9a09fc08e84bb11ea238c0128917133a28943a5800300de0bd486990d713b1000e00180451f620fea3a5cc2d0a9a12ec43e89bb07ea0fa43c790d300de011402189d90e964d22869cc2d0a9a12ec81d90d311ad138643e800300864d242e384e109313f8631c862f15b603c456649a7934e31026b7c87911aa164c31c8dd29a0746bcaeb48e99c0623a47f043ed90b20fb4b6247d581f62bf43ea8d030c5a37a4584452b8a5600ac16b4d038faa2c24681850701e61ca40788d6f276e2cc45a196551c0e2d1a9dbc72901e6141c6818d6f10de162c3f38e6d0eda20cc281868713e626ec43e85c509161d8ca604d6f90de162c52989c915f225d47e18aff15ea35bc57b4d039a0634ec1a48a709a071f5469d833f0a0e1ca42ca8b09158a03c43f3886b0122340c57d911f0d0e274c2818a4f10661db47364d0393ea32ac2ca89d08fab22b469d833f068e22343ea8d030b6231aa313c0270c4d4ece45d88b71db22c0c1d087bd273b3bf48454d038e52141c69d833f068e223445687d5273a14dc07d853b2766340c00588ad0a6a42ac7268f7f03324edc01c843d0e021ef43d2837509e94ede0cc83cb1cea0dcc1c58106a76734ec19f8347111a22b43ea853900194eb69468a7ca73b34ec1a3833f111a22b43ea85371a760cfc39483310a0e03ec0798afd1f9221e49ce93a9949a309476c539d90f222b4a608ac50fbe21943818ed9039e29844bd8a2915b94e3e125835aa6bf4d7c2a6538987ea2bfa9afce3715fd3a2e0ca804e98bb3a8462e8e8aa6af2bec9aacafd266f179c583532b96662cf42f38b30a64f150c5dc81f31efd141e2839319867e34ea027ca43009e2eaa98ac3471a754c4e2a18545001a079c7bf450792ee03ec2f08507264a2c1c57e85e7214d4c36530897b1ee14bee0058f7ea5e33c3c583525786ce0b5a283c0fb24ae33243ea850722c54b664d58fe4a2c72bdc2f18afa9993178407893251d1931a666487d518d616a42c580f3020a141c39492f914e22bfc5628a8f16122bdc56e8af510b6219478682e507ea31a46ea8f311a171ab458147d5999203ecab892571a164b3c5838b0901f63a3407993d50e524be45388aff158a2a3c57b8afb10ca166c3198c691e622c0c35692d9250e1f5c5298a4d0faa031c6128e99120931a620a843515ea004438e83f518d1342e29e8cc981f62bf48b18d0b054603cc08280fb2ae23c1c1788b0714e22bfc5628b0915ee2be457d88fd15ea0fd488d89c51392309466451639a160a8c079810501f655c478382f1016a495c5838ac516122bec4c88cab14c23322082d169071a2294630949b02560412685c0fb01e61ca468588fd22c6141c5e3cd3b06622bf453892fd15ba2f1c96ad5b515fd2f1e7a98ac516122be45fb82e51e6210545e3516381f6342c47e916324af03ec57e5163aae24bf457c8b0922c6485e31c8bcd18fd342e3948cbd01f61ca467cc5bd10dd33de59a8a9515962c34806885b0e3a51f207dc7291ba2356c07d800b07c633e23f4cbf715b90c1e538925715fd03ee394886f0b6a356c6ec830701f6485c3948dd11ab6376443785b5060e33e23d2c37106d6056c87c469b87420dac97e4307887a4d6c01d8cf681f71ca46ad8dd119f21ca47988871066221bc2d78d5b1ba237646858007015e1c0438287e70fd247ac0e787a5060e4b5432b80fb078a4bc41888375283a3edc34d80e125f64bf6ade8adca5f7393456293df063a25e44c2966715b9) (ReplayFast.packedGroup 6 0x4012911c9f513e6272452792cb244644129bfcb1916362c4c0c88b14a5a72e7c00d42f790be28244e4893f180e0bdc2aa523d96ce2c549e38b5aa05b2c646278b5e87970dc41b5815b079533c657c8afd160a2e3657a8c2b16011d363e3915082930a8c31080510bc22e340a491950e82089457b874d16822ad45678b3310be0b745e1886b069639e482b8b1116a240dc4f289d3169e3ef435e8b528e9b2bdc15185e10c4201445c68149044a46543a68c7795f22aac5628b8b14e11d369108148844b2bdc4738e95232a2bf45558afb158a29c4584885f05ba4e0c4418865138a273c66c8c3f240e0dd445287930f4657220a4c149044a0d04562422595fa0a8c31082251d2a2bdc7478149171a01442f08e632b2e1d3456281e918ed1d36a538aff0e9a2bd263bce310cd51d363a68afb279a2c123a6d3c7150508960a48af7171a17841128acf166611ec1a091591622415c5a789e516a108960a4874d044a1cc482b886f069616f23a6c47b158908965808f4d0546052457b8b8d0c42178457a8af913ca089457f915915ad08964ee923d13ae2bfc5e9873b0d7a514a0a4caf7171a0a8c31080510bc205241128e791d2a3d345558e791d2a0d2c57a885f1cc62bfc1fa854d138a329c57c89dd160108960a48af70546188402885e1044a3a3ca888afd14e22aac1898fcf139e30fca138375114a1db45808af52a5e27f460e8afe8ad73f3c61689f32979089657b8b8d0546188402885e1178629c48168af882930c4c57b82a30c4201442f0873120ae21bc1a5858b25a616f40a4874d044a231c46487fb0ce605746e7856a8c570f1c4524225877a0eec01e87fb23fa4dfc63b84fb09e218ac9cb822519e2120a3a6c7310fe237dc3a6913702c63352816d02d15552f0e55a8b3314f635cc5e1910682930a8c5848afb02922ad45998d7114f54b4e151862120ae0d2c57b8b8d00a217847478faf294e2bec5828af515562bf453892d31b193ebe63c8bdd1e0731e44648ef11e0528ce5198686971b2bdc31682a30c4201442f08faf118a19ac46482c1077a00f43fd8bdb0fee2e3457e8f2510be54bca9a953714f218bc53b55379cf245547a68f1f0a9a0fd4587862f161954d642f89c511da302c87595319cf2514a5c6ce8f2a223a545c688ed1556217c875952f15f943ae53c8a6d14fe43ac540552f90be2c0457d8ac5160621a435982dd110e24a2a90cb4915ae2d9c5b690eb85ba21a48754b8d95562e34a89cfcf14e13ebe58482a31f5d2e3642f85510a9a01ac5c6915514f55446747858b1be2498aa84caad2a0e2ac2a6bc2dd29ad53e62c880bd0ae14f7e9ef94eca9e332ac4e48f4d206e3ae4a7d54ef95262c9459386ab0e221b22a74cb2f16462c8483c921ca9cf0cfc99c81c329aa444464a857d0159537e9548c872205535619f9111006e057c0fc8208a99707f4b23510d90ae1674881854d23ae01a402f910ca987098c1b854c18bce24ec73654bf8d6a2762a5cc53b0a7200342048f48a96f44d405687f582a604e2161c03d03e24c843fa82c2a96b07c4777870298ab1b7436d81c518a952ce70a869f1ffe228c26587b48d2733c434984808ca300f40fb8650a95f0a440e454a5ac022dd2a4ccd3f112d524e2f68b30a00b40143da472d8bda153201ac1ed0e5a00d2a47c06b0b3a06ac19982dd1b22309c619547d90b63b3aa3ac5b918d551ce442888b167e49160788b309c5b1ab43558a812cae29fa5e3ce2d1e1a22b497e8e2f1e0e2bfc57c8af7178e2b146a08b0115fa1aac9224bc7915a1ca45e3546f94ee2a545868b1f18722cd2a36c8630ada5b1cab58b0aa89b29f438d8a689e0321d49a08f00a8972b8c1728acaa4275104282478f8f1e1a7a808c19503ed3d2e8908c152249299e442888b04ef2c240788afa84970efc1e0901100790526a528af915ee29c431c88631106178c12589f513e227246558c251f9e44944c888bb02922aaa125caf70bc6220ca528b0515f229c4222863910c649b413b868902d2092c52b8a65116e51043de8f77201e204477d872f255209ac3818701160e10542b689d3185a26ec7e785c51556122c02882ad9e961daa125ca7115f218e4a528af70bc61a240b48b0524da142413b91611106218c476896112d23f3c892856d132217145558087016e0f546298c0f220615442a783a1039e2c1c42d83fb18fe01444cb899d14ce2b744d88901004a12643e7824b058e0ab2393d2130e4e07b45be8bf902be0cb2a22c0f1288a1d943b192c900560392a22c0f10f361e7407292c90ed5510e39d8be6a88322dc15588baa86b1ca43988000a85f144446a85e71a4d490601e865f24811816a0b8ea30cb61814a24942dacf24b82a0bd18d189a186c1c888a6a767190cae84eb38c8644cc9d945618dba1b6c10f8561099a3aca35ec79911461b6c26686bc92e7152442e80c31c5e3efc1ba9427187e25cc2da8f2701262b1456e8b0115f61aac434888b10a525ce7df8375284e25cc476806b10ba505c57a5427a40e2b12a0bc3f50b3a154a9f8ca8f27cf0bc4acb8aff035642e29ead449118e13fc46452f382164afe0be8138a28f298450a8d9916093f6601d83ca89a30fd4539445396422cac5648e6911061f1c78a438d94fe2dac5a28b2715a62d44a5f88830b36178c95f42878db21592028c38d114e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2bb44458b4699c3162c2f08507117e16a4a4d819d2c2a2ea457b8aff1c6e383a491c961132122fe6e788be907b22043e888c12bfa11023d1c3a7288d1a6675a85bc86772cdc3218b44806300c45a1428b9146229409b887110de0cec016880d051620f434c8ce10b7616c42338f8d001e2ee45f88d5706990cee09b802b0c321874264945f029225dc1cb422b8e6a1e8c19d88711146229409b828b005a133426489230456517a237c54715c22c7c56493f71b0d0cee3d18735107a21bc45188a50d320cec09b8ce1005a11bc1478922999b37ec66686dc8df3196c46286f90b114a66970802902624a620c6c6b713b2063437a44d189a229d267dccfb0e012f065e08b8329993b263448ec90d0d151e2a392d48c47229c31188a48c570e543155087a41e4012181cfff06063efa838d243247e385a302cdd90b4e54f439c86049d3f2ac4792863901e22b026bec091066e27446be8f70985718b43218cdf1565243648690e08f53421c02245478a8e1ea2227c62f18550a361a381c3089e08f41468e9e8a8f151caa45011837e2e0a74fc1c31d3d131e9e884c70b1200e496e4d958b521ce46ca843520e213cc26345478a8e404443785a92af352ec5c1557583d60144abc88c4a977002cb435011a0221d460df9575072a31343a886e0a42f169c43950119706151a7a1c9f9297936666c78ac4983f18cc63946e39b322c022a3cc1f067e151c90f86e30e461ceca6a911100ae02b2371cdd1183d151e60f8dd1183e48a42a388ad2ae61b8c40594a7107e210439180931e0e07aca5d4c1f983e3f6c2a388ad2ae61b8c40594a715f22bf457a8af70c722104456805125fa31fc53289f90dc636342f1868315f5307e2a388ad2ae60144371880b10822be4a5392fd242e2bf22a3caf9183e1c8c6e88c1f16121c8caaf8c212ae632f42de92d9072a00a44388331205624c40f5868300a23e34453876d0bc2373c7d884150a8e2bf47a187bd0e06231c15e90109e8720fc6a789d3143e26ecabf83a1119218b4421884115ba2c0c7a18afaaaff20fc6a7884513b626045388cf31589307eab980510dc6202c60f81eb161255449ea9457a47623147cac1630ce5307e8ac957304660cfc04980510dc6202c0f58dd10e161ce4a2b95512aea0e846e78375072a444462680871146178460f8845107e2b7c5888b0f162e18bc88f8cab1f29307e4218b0315f62c0457e87bf083e307aa2bcf0728ad55f64228843196555e646482c1003255e419f93d510061c8caaa5579a43e2e0a371cb0525aa1b8caa44e058122381494646e38dc61ea27c6c8a31f1a2292666cccd05120b5a371c7a30e6a1d443715577908621043ba82450ead55d645288a7189a1b54a4d5573aade0e4c1ca8c4d27773854451454781e21b7436f87ad189a0f6c4068bfb183a10d42a34c1d80e60c420f5d3bb0f323ffc60e8751026e07aaab7c8a5114e1ebc70a556b80e60032aafc7af27fd483e32f920ea85b44ec75185a70cb64d247d78c792a7a50b2aadcfb910e20d347fb8fb117d210dca1c5555970614fcb4385a920e210d43fd84c6aaa70d242dc9098aaa3232446396972a9b13fc3395543ada20cfc6e88c6f2daa483436a8744aa7b3a8c2d3865b078221cc462832317f21622a9dc7351ba1296e52d8d66aa731464217852f09e63dca9a7d34f00e603e4aad836ca69f0d249a74f6f8f223dba2bac73b0aea3b0436f8475003501163cc8c1d114604dc016828f008a42b2837c7692cfa28d45d8814920dd502e398924ea10f1e7c4518bdf099a421a96cc7390855483e330803ca327210c41f95d71b0245428b3d2d913e931ee21e935b18f53f6627d816100793ed68a784f90ec93c1613186db2a6e453c8c44da59cca324609491cc935f1e9c3828f7f287226ba114c3431f6a483c648822899630b7c6d24c85800e355c8b384fd1009259e49d8894913f1ccc8c944d98e1a1f2426c881a904f2a0c56b8b3b012216447a547e580723f623f1c33305ba367c6588bc48f2f1f843ef87931d521e5c3c8875b0fca1f8c01e889f104e056c3ae8371078919fe172867f1e09209eaa18827076e2b72413cb0716120edc7628827190a05540b188290f7a1db41d0940b12ce55c489886a70b6a184c2d3936092cf22e465b8966a817209c6e84c859ba250ea44fc15502c6209c3de876d22de502c898889f076e37441cc489f86ea227c1c583c4913f55c4a06943b07422bf45838f0f23ce227c5b18ac116d62b6c52986ab05ba3212a9bc76509f21da29e6d3cd007609841b582c12a6b14fc29e95118eca1dac26284a6a79b5444185830d05064f341b85511867e54441318b82aa230dac1b883cb02b6490c01e53cd8a6a59aa9e3cc39164545fe46288c71c7a45fa924d26312ea4f4a6a7c56d0ae618bc6a750fd876a43f27c4cbb10c3a45a206dc5b3069201ec06d4e6f8bc62d3264fcf8925ed005e2dd80170e864fec7378009249200e422184c693bf1aac1f783f7142a220c4308e550f8e277c49f88b7031a297c4dd8a1f0b8e171402584df11be25744da84990ede327c5f98d13049d4e5e17182ed156a0144573523d96b6216c91e4ecf96462b9c5a88acf10b60b9476751158ace4f145af8b1316b629f45ae8ad1083e35a40489114a00b31bc2dc88c511925a2c3fb84f3078e1a5c352916f0c32) (ReplayFast.packedGroup 6 0x25244a6892f128a247c833809b15ee0ecc9c1826f035d1e8e2a3926f281a024c57e8af715ea250447683f50a9a083c2f1870f16890ece3678e111f350d961458c61014a229c8b4919504d24bf41e28793285221bc2c5887106624884992926f025e04a4115853725262aac78386710a7214ec57f800d015e21740b287a317522b0c1b283b28f4747f45f743659c9a24fc42989410cfe29844c08961039e0d94b5092fb0f46507a134c86f0b1621c41989221014a4c948b4919524de0a2c63088a7025e0dd43c9822b01e2239c9ea8dfb10562364134845d266a1f9c5d48ac307662aac4e883a114e22bfc464885d16062be43168c7c87672aa45718ae915d62b9c5728adf0c5e0eca561d3c5154e2b4c5688acf15962b1c20f885d1fc2384a4e8cdfb17ee22fe57f88af90ba2aaa415c82b22622312415d20f1b9a38d2414d3811033483c464426991ce151c0788dfb27aa49bc11588d908ba1f9c5d493c510a6250461f896115ee09a41d08a711192509c3168ab113a22a9a134cdfb044f151c3f44225958622bc57040a585161eac3c9822b19fe3884052882b044a239c46388c508ba0acc33982d7029246549ea422585161eac7108bb504561e4c67f8225044e05248ca88bf24422062113c22b05161e4c3d58cff176a089471080a522de1db44148269117e17845de886f178e4f6c5d48f07182e2b045a68b71110e089a60bcba90a8e4ab44ec8a13044e2adc55d8a8915722a9c3888fac844f151c4ec89d30b16305c5a78b252ce624a41134c178a8e24f45e48c172aba53ba60bc94111da24f45e4858b1ae637541fa8c171b3e497a60bca690b762a425e3cb3f15622c7c54a8b35166e2b2ca098b38977b382c937426984d220a614587ab24ae0292183d033156d089645f828b0f5638845da822b0f2633fc112886f0b5a22fc43880a505161eac16b834d06ce09a2052c28b0f5638845da822b0f2633fc43888bf014a48840a48341060e089440ccaab178e2c22183c28b0f261eac5da8e21045633fc05281491bf622fc438834124de488419885470bc2239c5bc88d908ba1f9c5d493c513b225044e988ed2d36264431688c907420c1a22ec8c702c62312052c8bf10de162c438822b05161e4c3d58cff014a11744738b79103238ac41488d9807a19cc3f788c490531eac710879317520cc4630812b176a33fc8b785e10eda0d3464083c11bf62324463862d0f7a20a4580883d11b22ef4570483d956e2ba459a886710792ef66fd88d915522a345738ae514de367c61b938291b300642a38af910ce20f455d8a8915661c447b28de7140a105446c8ecc907b0b7c9f8481988ba2de447380a5117e21bc2c5887105161eac710822b0f2633fc8b785e118c21db42de8343177a1fbc01e881915a62b445648acb24e22b1a40cc8e7278a08ac71085e123422ed416e8819107a2c9c59287e3152520f69e28ba90a8e178460b88c9077a37ec41e8dd51c6e3c7a60bc62d02c63ab441e4b799d762f6a41ed3c52c2a2ea42a38dfb13b22de44e98cf715ea541c58048199c420e8446387bd26c111761458793045602945d488bf10de162c3d58e210a8e2ed467f85e10eda09a440c961528b216b47838ce123422bdc956845d05ba43b4ab3445d95a61174567481990de21c42dd834c84d30a2c3c9822b175222fc437858b10e20cc43d58e2118c204ac5da8cff22de17843b68f5904d216a441e92ad155620f457f93db0a8e2c045478f071b3e28146058ca7132a3364a8f82e105c62be42b685711032471c0a285c714f120f65608aa516c62dacb17839a84d335942c58f1704d20db41b883a1047e2bfc41e8bff956a2a6458893c714f520f65ff863310792ffe5a28b0f13fa2c8241ecbff164e20f45944bff95ea27f458047eb94e22a3c61c8af484d3162c2a38dfb15fa2bfc1348aab15ee0b7c61a426995d62b7c4fe8ae0814b22fc43788710516318409587ab1c4208ac8b78c171eb21fac13480a50b522bfc57a8a8f1556173e16f8ae1187229ba052c26910960a2c3c987ab176a45bc630812b10e2305c3f58dfb1eb222fc11581cd10de04c47108cff0b7a119c7838671109a02942de858b07420c842e787bd118229846558ddf15f1213657982df158109a614587930f5645bc630812b10e2305c3f58f59117e0cc443781311c422ed41158cff0bc231ec2de826908cf405c3f38de919ae00f4192c163118d09a62de8dfb039a0cc4783867115fe112c42680a5864a10bc233883b19da4db437f826902ca066c052800c864b3b9c9b68165064a1c12426c58b0a8e0e8419085cf0f7a213420a87048897112c5ac88631665112e7ae844b151e218c558923314ed112e2258ac0909b21345798bff167d213642692888b9f173c41d4c7b8f5638845da822b0f2633fc2f0876d18f51fae1b683b706421faa63dc5a915fa2bd457f8a8f1bf631ec6748aaa98f7151c42486ad18f62ca2674c71d0a8e06ac3648a0f187e5a9260bc8bf10e20a2c3d58e21176a305c1a64c7b986a2aec5448c7b155930d661a8a9f14d21ab44944c35835630d45408a7318f71ab438e827a982f21bc2d68ff718f521364268c17201933865528b63165e2dc46748d5098f731ec00583e319f531ee63d8dcf19f522fe437828b0f5638845da822b0f2645bc630897719c2239c45f4dfba676)) (q (ReplayFast.packedGroup 6 0x20f62a4854707ea3b3c6ea862f1eae2b4c1728aea9057026c39f8af4867b4e7c9928349253e239c233809b0e82405c9a682d71f1a132441c87ed11b25a2c19e47d78cd60d0c1dc832b02c24d42226c09b0e7e2bd42338afb0a92113404d87290e8208ac415883d0fae0cfc633920d014e2eac0ca857d181d1f5e226965f161215244159249089a1f5c1fa80510a8e026c39487410e162a3c5628b0115ba3724538483d905611343eb805108ce026c394883d0a92026c39f8c672cbe16f2415c44d0fae0144233809b0e52366c415883d8a92151c5628b0116122be456e82e50d563c34321858f285520ae04d8729089a366c3eb84670e16319cb68858b1e0e2c2441e85e310562be241ecb5116661aac20f89e5276617847ff8b528faf08ac57f444d8456113457f468595722a7461c8a7e889b026c3a08a8f0a9211343428ff3035d1a16226846701361ca43a0822b0fae1a1458447d78a92151c5a18b31152e2d1455983f5187206ac53c8c712da228145a08f07194e432a342c09b0e52119c39f874104561f5c8b691691e0e178457f85491e9a151c1fa854d138a272c6538bc90d0a20ac59b8d9d156120ae4f28b008faf026c39493db08ce1d04385822b15f2190c57f82071601173e91a8aff040f163c4ee89d717a626b44e98a07083e15242a383f50d56173c3688459180e081c137444d81361ca4580809b0e5250343a0870b0456223457f8a8f158a2aac1fa81d70666113451488ee8f732cdc6f18b388f5756fc59747a3975237ec4ec468595222a544ee8a9c851708ac57f809b0e522c0404d87410e521cfc14588e715ea5034446868515562a3c56281d7066628a456e88ef05425892342caab01361c2c3a0873f15ea113642e897d17a623ac4bc8a070d562a3c56281d7256e06ac1998217089a31c2145c09b0e7e2bd41158aff15f2026c3948b01158a026c3a087290e7e00749e2828b0d0a16cc3d1841f0d564adc54747a39432258420f90cb0aee2bf4043861525623184451468581361ca49e2873f0e821c2c115868522da1e8c58f8b2516162a4c5938ac929f6075c20f91c113ad1e8e04d873f15ea08ac57f868522d2178404d873f22da3d341a785470e521d0444683f50a9a2714653954b0f462774a8488ef15291e8e04d872916011a16233809b0e521cfc1158af715ea2bfc9378547278a2c0457c85cf8b1e1aac20f89e51c26178477b8dfa88cf026c39483b38a6e024a145c09b0e820d34439809b0e7e1ca43a0822b051616f48b68cce86cb1aac659435d954e2a2c5648a6d18722b1a112c22515990a2e04d873f0e521d0411585af054249bc14593d511b21174176c7e1175232ca145c58b05150a867c48d0c85173a245628b09151e2be46be8a70814b403435680a4844b2d0c5878a97156629e4a478b20842b51bc558418b874e33ca052cad515da2a7c6be8a80813708ac1458793014a45a4992809b10e221bc198818b042a16a42dd8225115a50a457f8d0b15f2218c134caab151e2b7416f93e6844b026c052932510e20a2c43782150b760d3489e85a903160cc48b487ab0f2608ac58480f1202e37ec16b8467175208945388afd15562a3c57b8add15f60b7c0d588fe844b20f45ad4215831621bc438809b0516029499291690eda085411285b90b5a0d0c584822b27aa236422e87bd0fce4d82112c22b069a08942de8f171f0620a480b8248844b08ac2d388e7172508560c5886f013602949929169045608542d38afd0b5a2bd457f8a8f14e22aac57b8add05be1a1210ac871066202944538375264a026c14587930456062c3dc91690eda08941a18aff24de342c57a88ad1c9a151c5478af70e3a0852112c22510e20cc405288a706ea4c9404d828b0f2608ac0c587b910de162c8b4876d04aa16f457f833115ea09a43568547109658ac137871d0b9e2abc5548a6b18560fd417582ed0d8e28146128ca71182471c20d90b50fae2e22112c8ad0316026c052932522d208ac97e8f59044909be54682df151109a60d78a6915262a548de8a88844b2bfc57a81af151d077e29e8afa835f29c45558c3915ed062e437887101360a2c05288a706ea4c948b487930456168c0d7809b014a4c94438828b10de16cc1a683130b5e16c42d1853706621eac3c9876d0456062c78f8b3516c6291c589901705ae2de429587bd0fce2ea4b0a917316b5062e29b81df031629a454b8a99154a2a4454a862f202e0b5c5bc852b0f7a1f9cb0a91731539062e29b932503162b045588ab51e4a29ac55690170e3a0b5c5bc852b0f7a1f9c8b98ab8831714dc453837522d221740d5818b1c2225c457a8bc90e3a1b220c5caf315c62b9c5728adf0316405c36482d7140a2de4653852b25ee1f9c57541df97521ab45b890170fce37a424b852a835f0cc45478aab15fe2be40d5885d10c62c0c56e86ad223a25ac708418b951a1c7456f409b851602948b4919504d21e4c437887106624884115809b0b4e16bca1492fd044d026e05288a7232a09a4910886f264a0dd404d85a90b62368a04dc28b18c202944539169232a09a43c9942910de162c438833124424c941008375021a1db411583650b7a159c5848ac510ca572457f87a30dca151c97e926f127e214c4a0893d130e30fc4c088ed17922b1457e822506320c5c1ae835b008e05140c582a103be) (ReplayFast.packedGroup 6 0x21f4a17419395ee29c4555819315f519be4928b830af219bc01e88c710de21cc777822f069925365678a9916a64f645aa494997064c84a9a49258a8214fc464866f0cda160ca81482990523c0a48fcc1308763562414cc7918261d441a688730b4e2bf43a88535069a21c4391867d17751f5e6ee8c6912891d465c1873124362fc230cca79168a2c845878ab3159a573454b42a18c321ebc62687ad10522bf401983f10dde1c2c3918b830a6a1d4430c876d0f5e31343d6882905421784a53853d1602151c3eb886101764c44a5085e315c91f5e7378b2e854314d429e8b01294e2bf457a87d7160a30bc288881b146e27e41508fd0905300cc70a88a7025e4dcc35146198a6a14fc41488a3114a1864a458e149237151c5958a9316522c9c80d8ac891df18cc2b548298a6a14f439186ef00662c0457a8af716062bec44388288faf29d45408a8314f22a1c2f188870fad1bbe1f8853503d707ac3d4440387e214d43cc86db229a57a4a31805121090fc629a873b1bb21bbc1f88d2f0f32453436d840307ba41ba1f8c53515ee1cec6ec8afd0a6a0fc40498afb0e76493c53883f11a5e178c555853501264564a97477394e22aac57d8b01270621a43b9483d9a822aaa415c73b249e47dc1a392d28eeb18cc73346ef8a6a1cec2a0800d03723a3c5fd446794fe2d145a8938315710fc61f88bf117050fc621a853508724e4c5c042af8d7e16b42d185a9118a232423382af16023e1c916887107820d349c98b82855f168c23388c9118a0abc4d48951124a169c57e85ad14e216a457a8af70a8e162c0198b050dca0fc491d8bdd23ea1ea21f8c7130dca03c457d8aab2706273c61f89c500d6178c28884d524862c0ca9786b322b219ac88e8a8f15ba00447f2833919ce400c22d83f11a6205a447a86ef12020b2410c42af80662c142d38afd0b5a29c42d48af50b162bdc2a38c2d1376287c157809316022bec9c185e315561544627805100d22bfc56e8a671052119c0f5862d0cde19b458185c50b8e344c01e87bf01d6110414b8775045520a657e85e3160a2c24a5387d78c66218463944678066169c2d68d2f2ae90abe61685a715fa16a457a85ad14e22bdc2a386e50a7a2bec9c185e31556313c57f8f872af10a8657e8b09051718cc0ef4249960e3b1457b854715fa55c489f422b89264c3a10dc2b920ee0f843624207a26e1fc46fb81630ce64f5477484fb1ab1041610d80338066081c04dc53515ed00ce145820708ce026c39f87290e821c2c115824922da04148b482a116463d345578547164a2c2c5908a93164e2c7c31792f703561aac20f8de713a61ef450380331f1a00ac5ef84c910720b5c15790170ece5ada124cadd040e2bdc2338afb01361ca4975809b0e522c04115809b0e52222c4158c9d15f20a2c7b3870b0fae405c124882911b22f6c316883d13ba258457f86ab1556239e42e82df128120f62c585971ed520a680b8249083e11741e087bd0fc223245d4862d1bce45cc2c98a7a84933e0c12488288faf08ac04d87291056327457c841f05163d9c3858b090fae18542d78ef717523dac2cb93b316051f5e3eb85930b2e29ea3ebd1db13a62bfc35588af1e9e2aaa3c9c41f12362772145c7930a6a0a2c57c4685952e190c552428b88ce2bec3c9809b0e8208ac39f801d0d0a14d4522828b0c5a190c3178b0915fa231430a96688f27081c57b468581361ca45808685193a1a14028820708ce026c39f87410456151c5928b0b16422a4c5648a7515c256bc3558869066e222c1728c090cfe2c7c47387aa8d0b081c233809b0e7e1ca43a0870b04561a143c982a10a8e2c2c5908a93164e2b2453a8aaf2aba56bc35588690672004416e821718be254473489d911ce220c78b47938d0a081c233809b0e7e1ca43c98ab9162a2c9c42e853505160cec41e8b6a8f2749bc342820708ce026c39f87410e161aac3c9854716162c845498ac914ea2abc570955d2b5e21a419c801111162f823c9c09b0e521cfc29a86850d5649bc3a08cb28d0b081c04d873f0e521d041158ab715362c4c5ad8b2515a229f429a886925662cd22e7cb5b0d0a2c52226c32b0652389c00381f8840f15242a3846701361ca4115844d11ce20ac10387930b9e4f149ea883d2cbe3324924891f11b22bfc22e83f50f7a1f842a68dfb138a3754605944b2b4e2c022e7c44d202e23bc22690170f26081c41588e70a92119c04d873f0e521d04385822b0c5a483c2de8c671602085443385ce8f27081c415844d11ce152404d873f0e521d04385822b22da041492485bd123e0854439834d0cd60ee431688c70f7a5602103c44d11ce026c3a0822b040e45b408287d7051618b419ec8c917b60ef446c42079056113447385490a8e119c04d873f0e521d04115833d107a5b447a6891f160225243c98dfb2a8a081a4a4c467128b229468b8f8c840f081c57c491f88ce026c394822b17523bdc3c987e11f2e1d8a103d0170a92151c3858b01083e247c3de88c50c5a384c1038ab705be2ba248fc70b1eae18b4477d227119120f6473846701361ca4385822b051649bc31688c5196a1ef45d48dfb15f25594580433d9056113447385490a8e119c04d873f0e521c2c115929f19920cf47a693c527aa236422e87bd0fc22ea46fd8aff07ea15346ea944b138a20f460595a71689))) (q (q (ReplayFast.packedGroup 6 0x2ba619887e8926719fc57147b5868e2dea262c8a3006614dc04980f1098a24cc39187b50526229a499c9331d423eda4fbc4390e0124ce27c88052d4600dc5e548ef972603c45818881161123a61a590568bb7176c46447a99cf2468a3d2d3111c421ebc8b54055877219ac46384ff2d2e200c97482bb054a0dcc1c88055020d0f5e5188ddb12f63a041eb460595560b743024783857a07f21ebc9cb13ee1544347805b21e908362a3867d01761b94a28945515d22b7c60f8ae483c7078c10683d7290a2c121ebc20d07ae18660198b0487af0f5c30c820d15fa2c140f185ad1bb21cd4547853d0dca1e0c96788690a6a151c57b8af515562bfc16e83f50d5606ac66c8a0518e11e0e29f8f830cb64d2421f803d01421622336c73510dd1866562858583c62e0c1a1861919960072106c1e3041a3a5400e8619158908360f185ad1be20834189853510160f5c37281e30b5a151c29e8afd23461614a0b8dfb24de1816547901b1605161643787a90e8908361eb8afd10161b940f185ad0a7e37c443983310b0a196c46488c5041a48ec72984fd0c09083632d9243041a4b84302c0c90b1116164348b830a6a202c2a3853d0a82506c9678aab05ba2c243e38001151e2b740eb901b13d22c0c1d091cd1cca24cc0948d051de61a8a1ebc1e307ae502c58043d795fa16140198b0503c6007430c8ac5151e2aac16e860503c616b443983311bb21c2c5c181810a6a14f457b8af515f62c247c3886511060fd40d583f91606030c7df8add06ea47fc1eb8d7f0f0a1e0c4c386af1e523942302cdd9006650b430287448b0b2bf45558a8f03c6007430c8ac503c619b45828585160214d42a388ad28362194000833305ba078c00e86190a7a150429f8b8315ee2bd457d8b0715ba17b41918aff1f0e1e945fd8375033a36dc88243238e3e0fd419147a58e462fecb3181970f4a37822c2cb010b0a2c22336d475160118662d685350a820d0c9414585a8ea16b4437865b18021be463c80c925c10c8e3c088e885430b248fd8fe484bb1cec9c841e3955614d4157825d03c6529c150853d16122bdc5388afb160a178c47742a183c62bf212ec1e3055e14d48ae8b830a7a2bf457b803316122c1c7e48033276a2aac7468afb148a00ccab886211d1a4b3c2a389c5185a27244ca89f314a617142e3868915da4ef444c848b01c2059c3b68375231204e41b8900b032e42a2129d3b50a8e3f3c2a684d114f907be0e68f2f1b95078e6ec81ef0cb2197401e85a717060974398873b0e82078c5dd8873045e066caa7932104a638546ee425d83de196432e85830b4e14d429e85410a7e18a412e8033151a540c9bb866e84bb07bc32c865d0b4e0abc191874505420972191c1ef0cb219742c185810a8214fc5c194f317d63924191425d855e1c2c01e85830c5a14d429e85410a7e2e0c3a287730b0a09741a693772a05161629e8541170625245f591cd25ea399212ec77304ba16140cd866d27d639d22c2d41b0ee64b3c0ce9663065a2c24823861914be26ec2c2837506e2038478d4585960e2c24a0d854719a6365a0f7c5a7015216140f7466d905e1ba485645859bb2161405485a70a8214fc3a0866d0b12570c0554bbb855e57122c2cdd90b4e02a439881ee8647169c0f7c34d10e502a62d382af03de37640548bbb26ee10ec19140a98e522e0c2d38e490b0a02a46ac882990521e3e72984f30f1d2eee39485a7280e2eae4148b8182aa4b823b9c66f0c5329c45558339151d07be2d3853f10e60d0433683230b1202a43b98829006614d42d38873068221bc29f866d0b1202a4191877310521cd4198853d170618a401381cd03de19ba314c1790d461a9c293862890534b8494c81788ee7169c43983310a6a14f441486a32c1a4d9c453877295d3151c5978b2710c25282414c5a710e60cc443782af0a6a14f441481790d4e14842648745054218a2414c61b025604dc3b9c36d0cdf2bdc5388af50b3a064a336c43f09de00e451242af8a7e20a433782af0b4e196c9a488c50cda304c27e83228cdb196c96f9265289254b2157c53d0a6a19bc51480330ee6304c1dc90710cda251446284fd15d20abc191c589064621ca574cc691bb91dce29a88290a7a28a40198b010cde2bdc5558b8107e22ba43b98bdd0292490c451876d17762b3c16e8baa977729c457d85e32a5d1dce57b877316012eae5888acf16aa2d3c38988690d5609ea574ca2917020fc429a8af724c620a429e8b010cde2e4c9218bdd128a1db45338ae897272c0c4438afa970328a40198541105219bc5c08bdd077a02ac33688c509fa16241a68871055e1d125c0c535105214f4514866f289225143b68b8115ee2c049318ae914ce1dcea46926f0a8e1dca5c0c033105219bc37790c7247615e44624b7994e609ec53e4ae995ca2b9c5748adf0bc627f23b9cafd0ee62b12514c53d0a6a19bc5148e3b18262f74546858b16f21d04438833103252de61a688710e6a2eea546c86f21b221ca514c53d0a6a3a34414866f0a8e28a41dc8aab148e50cc5298aed160d28a6a1985350a7a3a342a38a8d1452294c9218b0717ba2bb669f952895d736a48824a8d951a2aaa561ca8516ae3f3c5964a8d9d1a291e4e48a4595ee544c57e466f8cde19b44644a299d1a2aac57b8afd2a5e29c2337c66f119127469da8afc924b) (ReplayFast.packedGroup 6 0x2b8c558945b152a2c3438f85111a4e22cc84e4c178a8e4f843d588630c7202eca50951515be34f47a04c0996ee51944318b3c875323a41d942998bee16642888d8d0d1e18fc31e90690f9e0ea441082992be92ede86d82c91ce127beab5830c8f5741cc7628af085a72b845958b2f0f562b24593907305ca0b4a2a5c54715c22abc59787ab0a95195e5588b3f15962b8c1d3854b86f61a5207bc54501ed05ce1cc813881ef2edc0b9860f12da03dc29b80930e46177460487f3268a1e9a0b9c79d294625b429b853d01261c8c32b85df09461d6c62e8de11ee627bc2da8195007a1b7c0b9854a8caf195c32985d9181300f499086c493df002c0f889ee980347345f58bf497ef00f43f98cd48b4b16948ef4be185fe154c1e7904e814f028c1a1801d014e434c9fd4bcb883e08d643486b31f7a08d25e3c6a30d52197c29640db803a036c1a485b31b62054c29d853501651f6603d949084271c440eb895112f2284c52f821320fa547c3ec82ce977b48441dc88c9118e198432f91ea9777171c2e2811107a22e6a5dacd2903352e961ca830c97270b740d58ffc8ca31fc489b96571bee081c22e83bb0ca219cc5bdc4f717e92dc63918f5915d330848aa8723202616cc65e8a0baab63e044d749fb8b6621ca201c40300fd24ce00584391f6121361a180a3198e2e0a41ec16308e1201621a8d5717051bf62f183f50e3a282a365c07b19351a762d888728d072d448128b588c1750dc42a93e88c07168c95e45d58d96215482f444b907a2b12144cacf1fc22b2a0fdc537020107b62d9834b21dd072e1a581ca820304041a590570125072e2dc90ee820314f408041bd984a0eaa080c1bd01261cc4078810111de07ec00d844b068207b408a8d0925f60a240e5444b95564bf42a38ac51a821fa20fdc09301e201fc0fd913b2ae107ee03f81bd093607ec04980f10202112c2da8c6a8ba31c0c111883a8897151c57f8b072cc2293458186ad15f2218c88e439395562bfc57b8a71160a2bd41fa859d0e3201ac6858d1e83f715142a1809300fe1cdc0de873101e223bc00691fd03ce1c0c40285d1006e14f40498731001a079c38187bd01e204042a380ad1c92506c58492fd1c9a22e45308a5f12f6293c70d94b0837b40ac0494117965e2d6459f89fb16ed01fe29b807f176a06f408b839303f506f603f8bb50a6e024c39187af037a2ee208bc537012603c4080844b0e62045c5f3926e893703c458441178a6e01fc304811701e22bfc2f0854711de2c0c57b8a7115fa2aac356853d1eb624a2225c07f0c12045c07880330a6e040457f85e10c5232ec425853d0895045e03f8bb5022e0e4c29b81fa88cb1c8caaf4353961a2cd45998465167107ee2a1854503f6338a08bc07f0c12180c2f080330a6e024c078810111de0d4c29e81170e464c9a08bcb031e9a045ca53849b16091196ab08b3a822f2cbc5b88b75163a21345b19171022e30dc9c343538baa01fc3048603006614dc04980f1020223bc1a9940b0e622e9430580f108c9126e3e08c9286a7529c24d8e4d0b5a42641a988650d062b521a9cb7106a62dd22eac07f0c1203c429b810100660d2c1a183490baa126ea53903c80ff00cc29b809301e2040403f849b0b72308465f8ddc893714dc03f8603093614f41a18033012603c408085430a8a00340f9832d0652027ca03843d0ba253ca24dc53d09350d4e67294a70d3a480464b835315c11a7697e94a7140a3094584868310ca43ca341cad115922b5c5679561158d182e7268b7115e62b6c1728116893701fc29b80930c16180c3989312822f2dd42a3849b022d182e0788e4d00fe180c0198537012604042a394a70c1611943918add2d2202ea232cadd15fe529c57b84651c9a151c5b68ad70dfa1ab46e1460b81e2393403f86030a6e04042a3803311de2dc45ba8af3154a2b6c58e871f05ca182c08bcb63022e4eaa305c0f10202393401994a728a2024c39196908c0700cc29b809301e204042a388fd147e39e4a5383430a7a5012262d0f3160511ce5e68f7a88cb2c0c3e08a1086bb0d04877407f8a8a01fa1a9cb2b165e41e456484731c8508de43280a586ba2b4203fc537012603c4080807f0e4602946268eab11521b74b708d16814b00cc29b809300fe1c8c26280f10202151c0528bb9001608dc24b87a719be177c0f99663294e14f409381291c9a0c44a1042378a7a14dc049807f1772002c11b87230c1600cc29b8093098a01fc5dc80a50e4603c434188a710e204a41a685df0cea321211bc0930e4614f489d860a814b00cc29b809301e22ee4391800b272206e48fe81e717e23d240318465100a0d9c11b407f806614dc07881011bba00cc29b835300fe02943da8bb686a700a41e3961a814b2edc453853700fe024c26280f102024c6c016853d24ba002c2a388ef0c061c2c397869d18de4aec3b684cb0c5a194c32b8353087a46ec01e94f30b16393497e8b0929ee1ef457f819d118202946b0469d8a6e024c0788101263600b4301872f0a7a00642a388ef02fe1a7497e8ae921c5180e30180330a6e024c07881010a7a002c2a388ef1146132c6e8886f10e2393497e8331060a52d4996819b039e24cc5c994a701e214dc08092fd1c9a00644778afd16f62c225c9d13b257654343298bee96f7162c33e8d33195d24ce565900d1265)) (q (ReplayFast.packedGroup 6 0x743c1825f0a6a04d403980f70f321e443b69433160e1b14555952710b252643ad8a528d8b2f743fb88c509ee2fd4845425f92da01e42d9886f0daa1b4c29d85650a7200348b7812b0262066ca6180d704be499209ac54b026a127691f83c1248104d6252854b01ee25b43cd879127aa12740bb85b92026007494c8bc70cb6483c33088c3026a0ae43b580d71d4a129a24ec0730a960e8486385a70b6a0b4a14ccaf91d1a50cc143caf715f62bf43178cf0816729c45478337158901ce039879b1a5e0a1c05980190532461425286c50ebe209c24e88c4904f06fc5018efd27d607f224ec79b230a262c39c80f712da1e645c1908b0ce6188427d84f1269e1274241475f80e60a643cd91850d8a02cc1438d2f118e0e843c18a0317060b4a362c7f90fee1d7401e83bd06d512962a583bd0776490214cc0b3050e34bc039896d0f361e4414c87390daa57dc436949b094a2f1c097812d062112963cd80f727aa48543cc87910eda50cc252875f118e23143b5816326410a6605982871a5e03dc4b687990f221db414c86c528661d7c0df94bb262e14d41ba8b070eb6294cabe94988eb74f146558afd15ea2be458085930eb51d7e5c1908b278a151c74693d3160e34fc44a8a5319562bf457a8af916021d6e20f8d4e894b03dc3cc87910eda1ef43fc875d03fa1c9c84585471d1a50cc8d48b05160e34fc44a84a514a91c9e0df819a8d8b0a64059828700e634bc6ec83670a97232446387f9241d0d9e1d082d396022be45388a8f158a224c57a4299a25e34bc0598019050e01cc07b896d0f361e643c8876d05320b4ca24854b0b1616a42d88dcf0a8e2bdc74683670db247c4241454ba86600643b69197091214d41f385471d1a152c32bcaf72a6615322a5ce8d0a8e27245298b071a7e2252169c79100e621c407b896d0f321db4169886f1836231c2c585a90a8e2bdc3108e8d2a9a373c0ae815706ce0c14184813886cf50cc36f83e70802153400689c9183a294c1ba9499160d0b4e4648072853314bc278944926c902ce14380731a5e03dc4b6879b0f321e443b6929f1c0201dc58283491fb650ccafb964510ea375c70f91a90d32151c7468057160e02cc6f98d3f112a057c52a88cd1bb61ef4251428780e634bc3ce879b067e57dc8c0933929aa444402b94e7001a38041f28287077e3bac5e0428784ca00f43fb876a80e725b43cd82d3230a3804143833f1a9657dc186807329cd0a1e169879b1c02461407b896d0f321e441b38b8305320a1c5848afb1e125034a0d92cf179a17922a2cb0916021f1c45c8a5f149e2c1c57d92a915ed0a1e03e86170b5e0a1ca3d429985a61e6c8c283671706380407b896d0f321e443b685450742422c583941b259e0a622a2cb071e0e19c4a0d92cf0eda0db41b580f901ea09843af875d001a00f429c83e30a8e3a349e98501112a140c52b8f9d15f90a6614c8b0886cf098c0df8e6527d60f2a169c2d301ee25b43cc879106ce0cfcafb887086cf506c58492cf0eda4bf41b38d2f183646a4580853526c62c1453187c7094b376c251d3b115e90d9e97e941b161201f43b686170b5e306c1b393a30aca14d458386d9262e0dd4abe9499149a309457d83a9a2422be21b3c347038615d42dc8ec0863b29ec3198a7885a71e6407b87910eda34bc16995f71a5e0b4c4384301a24a2be2169c547259e0cc419f941b25fa2c24a068b07055a0b0c16985ed15f50b4ea0695af05a50b0e9d38b26855b3ddcaee42998a8e4d8c7468cb885131c5454741179656209c5a440f781ee045c29b800e82e304d406a4117822a14dc2a287230a7a03c43cc80f712da1e6c3b68b7110de37442de8543001a06fca4d86df08c23dcc3de875b17a22bf208ac5370f322c1c3b687910f3203c430780f7022e0ecc9f081150a8e1eac0b8951515c22aa453788952ca2294a0b8c76d01e2183c3cc879101ee4f8408b817105120ecc08a82ad0532294a156d203246e2aba14cc76d01e2183c3cc879101ee4f8408b81710512151c05d8863160a00641d9811512da043452a8a4d14ae376c4c189f9055a29ac53a8a770532365453942ad8eda03c430787990f2203dc9f0811702e20a242a380bb10c60ab429e8ab0855b2724078879101ee1e649f083b30eda183c08b811515ee17dc7e7428995e62cbc5438aa515820ce4035920882e303dc1d98117184205c429e85bc82e31e443cc80f101ee0ecc610860f27c21db408b8115113e16a40b882ad039e0a22156ce4d0f562ddc86f90f11176360ca58428985122bcc8108b2f150e2b0481c8b3e851339343d582890bee53d431c854a851339349e98547112a294c4bd82ad1d3e18e41448ae314ee0e9c19a831c855b151c44a8a5713f229346128a531c9a152c32b928f1dc105c61d987230e0a11847a48bb8822b151c5738ab516ae58a453d8b2324060dec0358a53241225bc1988339066a0c0484c8a99159e06743938b7d022a11ac2de41178a8e0ecc07887990f2203dc9f0860f07523fdc08b8b5915ce02ec4328863159e2134599411787520ecc3cc879101ee183c3ce896d0eda1c8c08b817108e200f411683670d8a0b0c2528be882e3128c3f982ad0f4d045e582801d0a8e03c49f087ab02e214f460488b328a22bcc5608e4d06f60d0c04f91d1022d22ce9f0854718123d343d58c1729ea) (ReplayFast.packedGroup 6 0x5f407b876d1ece306c29a808123522c1457c8f7715ea36d457e410d80f21e643c8941b0f322c1c0398aab02fa010403c8791021a2bdc5808b0501ee1e643b68289029d06f67c88554829f48a400c87c70e7248a42a392cf14e22bec03585ed2552537c6938a530b22140c4e48af923aa3fd2086caf70f2246a400e854702fa01043cc80f700f24b3c039896d0eda04340de8afb0bda4aa45298a55149a32ac6ed8c25050e218458287c7029e45442c28a94829f1f1c0a74287962a29fc1a185b902ee369c06e8b37010e163c892414f862620741648b0100c3218403092e32bba22dc0a783b0837b1db407b817d00d605bca6f8afa82df167457a410d8a8e4b3c746889514a629544e48ddb021a02d403589d1220605bc5a4410d8a8e4b3c746889514ae27e4086813482df2d140b78b40826b29cc53d831d1fa9043674692cf021a3d445828a5713f229346128a531956162c2d693db26c63c1c81b88b7055636f409a8f13208641a20bec079161105be84b8b0e826b295c4fc965a81bf119c593408191362cf2020c07916121e6403c876d0f2203dc039808123520104582941b281a2c0457d87c7151e2b1457a81d70a6a2be48a8841f1b7501068d4941b160a0104584940d160e506c96785471eee2bec66995dc8083151ca0692cf00822c1c5848b0115f61f1c57b8a8f158a2bd466992a903ae349c52984472d5902063c880790f32506c03980f70eda306c04083e7160a037c020cb07155650349678b0916021f1c57d854715ee2a3c5628cd325521c541d682dd03ae0ccc94b92691a4e294c35b86b502de27244bd88db0aaa01048f640df8f221e6403c940d18362c14a0d80f7259e1db42a240818f222c143c8879900e601e44b6876d01ee306c04087391f721b7c0cb80df0742324434d40df8eda1e443cc80f72836503496785448103506ca06945528362c24583952725fa503496785472942225c15693a7149a1f1c0de407981be21bc0be80df01021e6407b813500f201cc4b6810d0f221db439c926f1d1a50cc57b8b0715fa14347e983d682fb020414386d502fa0a621ebcafd160a1ce41eb8b0082fb14fc0be43d7803a151c57d8aab15ee2a3c5628af51cda21f419981d710d21444529926907ae1b9c4e486b70d6a0b2c8eb903b1735143658382afa8663a3457e854715f62aac7368c8714890a661438079026a03dc3cc879128663a3439c8156850f037c4374265966e1c5454a417d8a822e0ca0a94ca82172fa41ef8fb881bf01cc08580df0b5a0aba06fc10b01bd05ce5b48b4b16ae2cf42278b1a82af0a1c57c410b80f216a439c858b0f3203dc09a8e8d0a8e01cc3c8876d2866373c7dc83e715ee15344e48afb15fa294c7368b0681031e6407b813500f21884039896d0102042c91487390b52373c7dc8401001a457402c8057247e07e4197937b077205f40b9410b80e6161406fc079026a03dc3cc8791053102063cc80f7026a01e43c8808101be48a414c40df826a02043c880f700322be458280df16022bec5388afd151e269c57a40df81ee01e40408dcf01be1ce409a80730f3a1e447dc850d00761fdc7748265119a1daca22924d090d037e39c808100f204d403980f70f220ee46e78fb90a1a3c049b2408180f204d403980f712da1e643c88585170648a439c808107723692040c54101020064310876d07324bcc01c969509120f9ca198e8d160e151c3c18a531392195a03cc53502ae04d403980f712da1e643c8876d112601e42d9853b0a72155c00680df021621b44c488c5118e457c056969309ee0ee49a2410b801a04d403980f712da1e6c3cc87910eda1b7c3148af9033a065c085889a81bf50cc57c8b051166226a03cc791026a1e640ab9433112601cc07b896d0eda14ec29c800d00f21b4c2ad855f10ea0d0c57c8b05113622cc06f875b87723bf206fc399296e037c1e092f281bf2334197934509ee453a03cc1571126007409a896d0eb601e41a180de8eb7055c3c88135112601cc07b896d0f321db443786d50a7214ec00694330c522be444d8b051166231c1d083b91a7e549c4398321033608fc3af882710b252645298a4d1956260cafa875b16024bdc572475f956a2b9cb14875e93130f0446348b38f7a1fe43fb8c13007a22cc57e95271a7e46a441388591cbe261e2888af4916703d48e6489f9a922bd2413cabd15662ae45448a6b134e2ab2085d4330ed6129c01c84f702fa4d4c1cc810b104e178409c805b113e179c55a920915cd227e559920915c9226e5b98b6916962a8c5ab8b1b134e2a12413d433113627cc5278826913750cc5838aab19122b945378ae70c5e2bba449d2290e7216c4204801911e1209e58387839a7e549c44d425f80ae02ba0abc13500e603dc4b687990f221db460d8535003a46a412f88c9118e18b43de87f70eba553472d815d02ae1e0c44990b3113e0dcc413489f96662cc455888b31619209e00e8827155a2c445398adf158e21641bd88d50b2a36cca4c4827904e227c55c8b4516a222ce42c8924913f107c8bc8e0d145a4b9446a8d48912701e42d980d6904f162c2c9859714f601e406b478396d22b645518b57167a2c6c20f81d70b2638323afc8592bea0dec4c3898912de296417e889d00b617842b2475b955a57d456f46c5a78a507ca7f857113ba0244539425f9836)))) (q (q (q (ReplayFast.packedGroup 6 0x39225b1cba916b64fa45898b6318e22d3a5fac01114262fd2657c5af10ed32867b38ac4993b1f4468190548de317b400142a98dea0aa43784c9b9c7a38ec6964c9990c20b7464bc1ab13b2084a458c71105ba06ac17d897112d62f4c5ca8d8f11621992628c86905ba31449034c938b6631aa648c34d1a7532362ed84f122fd32262f68d748b0f161c7184c878e5238a43f38de9189620cc1e084f1007931ee6c18cc296ff2dfc5c14c738c9a4762638cd03166931a690788ca82b331a40ac800698d354640ac810693df0d0c51f4207acaa081a232d2290e46119419f92e725b24ce400c8029072a54e44f74c6189ee3e5262ec5991bf9313e2d78c6a986b36fc94646d98b5e0c240e286d90c261592617ce330db930aea2083b0983f0cfc1948c0f02be4aba60ec33f03e60ca46078c1782be02b2604c7232bd103062a48547018130162a485470116017c060c553245603025fac7d30c81029e2d680a697a3163c6e9444f8bc6113a5e3c7391919127624e854a978b5a546464bc18bce18bc6e292f68ceb3f2c9988ffe8c83165c20f88671352274c2b98641011e145a226c675193211324efc6330bc61c3446986d314c227244ef854c97270b74494448d8c5e17b446a848d08d92df6b3e898e96f716cc43a4b778e761b72578caf10f5603c469f4b6b9f7e4eec142876496b31c643c281a920452d362f08ffe967f16a462d80190e5e10d4242853521ad2cbe44a84b325fd14561fd8e7d0a2912ee25d92fe8abb38cc2ae40a18cba02848d74003985a000c8814b1d87ea170a17fc2e300ca0bfa579c6bb0ead2bbe17288df11b624149d0938e94b71dc43e08633124a352441f8a5a95cf151c4e28a4d0aa2227459640c5818a1542150c59d05412b9643c8f688cc72174331438da94e0e32571c8631d6513a67f484e890b7216c76b40c790b6031a237d3c508dd09a6314826895c351cc67b46559d8a1952426c88d299d029e42680a688531524214431590d20c52298c5470a612b7e42b8d3c95b721745c9405581e20152561c54729e12b064698c7291132224b584aa98a923ae240ac70d102924a642f892894df21ac6c34a59915a30124f4d5831d05262642a93ec92430644868410ba116042a362c5670d891e4e433879289b31aac26c48b38066554244dc8ad27bd224e35993b2904f215c8bd481d90ca27a23f1c54728e11bf642d86fc8f3b1524924478382ba3b423b0c8671d791d7e4328dc28e9b151c3b046e790b63e7a36ac5471ad51b4e430874c84bb002c12e418b85ca062a33dc8690fc519964348bc48caf218c899463b90c63a4a30bc85b189d16ae43492b28a8b215c332454190d618ea29dc8572359143638696228a0f163474244ed90c64542229d3150a0d111e687807e87af3cf495d439b8a6e596207ec7f10ec503e6668807e801b03e4006408381fa003202cc0590019014e029800c80af015c006403f807e0032004c0090105041e0048106815f00240574007800e041a055c007015502b600380ac855f29d453c910515090ab654b85ed1525055e6698afa810314d42a08b830a7e0204196832b1f660794b318c131c62055c8ab8289003a485c8694289886216ac2c4415784da1612051c0732a6d02663c788c4810315f45c185350146487c51d858480e703dc3cc87910eda1d1c0398041021a0a2404c829905562c1c39d8081160a25642a38b0916021f1c5628afb15f2334c3219296810302042da874b15562bdc5848ac514e22bec57c8cd31ae102068ac92cf01022cbc5938b1f14ea2c2c2cb8452810355b40ab8081166229dca6f806b1561055e5b58b4d167e17b40ab42ab8eda1e443cc80f700e6010408687470512026439d886f094a16d42dc915904650a663b687910f3203dc0398041021a1d1c14480990e764564139941b10de12942da8233889619ba0b9cabf165a2cf456c80bf1509055e5608adb163a2a1c1cd841f138a329c71c4099a866026457d887d160d026657b8e8d0a8e02640a2889514a627240b9940302ad05ce2a393d30aa22f5c74f8fcf14ee3a7c7e7862f14f105165a58b570c5e2cf204cce8d0a8e136c5828e8d14a627240a28099157e05cca018ac2828b295c4fc8a5319564f140a29229206e363458688671629051652989c92a8a119a04cca53195627245828e8d0a8e0a64119855101322ad481b806b280629ea04cc54704660c4c52b89f90d0e142452989c90a9a295c4fc84b30d121544526899519562bec57c89670b8e447c82e83cf218a12640a28099124226e214cca5319560a64a01899085333a340ab42898f320a245834135826a2a1a144c0410e76493c3b687910f3203dc039810d055e010439d8dd8850f2bd40bed3371ff50436020873b0a7614e400681b91c461b7a07aca71251a2be2040d0e7278a17945308cab0d8a29c42cb8af480f3165c6e940418082043403c8535112501e63cc8b070f221e6c4b680f700f20104086808101ea1e64a0d817d259e01cc3b6853527b6516c143864315664b8c5724287aa4e46a49ed945b029e298452f8a15149e52644218859157240c46508aac829f22dca62946081eb16bc30b85390a6a14ec006812501ea1a8429684ed09e62fd207ac263029e04a407a836b0cf62fac5bd414fa39a300427b9376824b04bc09294c281031e443cc8041021a) (ReplayFast.packedGroup 6 0x3c458a8b45164e29fc56982c311160fd41728dd5031e2ea44e98271996a18b4362411f823e2c020c7cb270a8e30b43d1854d0b8617841618fff1571047e07885a70b7216d42d7854700922b7405f93c50b1619f492a86ab031e1b14316827105ca0b444ec8d3f111623145878b210f7a047a168c04915ba03c42c585a70b5e16e42da8547017e49540c786c50c5a284c57a8d5f2b4d09c6355854715922b1c5668a6d07ea107c445857304e226a4509845708b2569c05c881117f909c61fa86ab140e30b44ec89ed276e15349378b4d15b1063e35585a7278a16bc2a385b50b16274c4eb8a07135a2f4c0908ac9158e0fd420f95a708ae2044363412193a6012456e85af0a8e03c41728f2b13b102fe9e292c316ce2b5c44486ab05ca5b32024c2210b4e16d42dc883707760ef41dc920f007a23143de87ed031e01245af8b3b16ce2c644448de52b4d01262528837031e2ea40248221077a0eec01e920f118a1fb43de84f311de0ee41d085a70b5e151c2da85b90b1603c4090911504e201448c6876d078e1a5c35285e1234202fc5938b0b15921c4c16840bf888229cc05f8ac688830fd438c92731a3e01ac53f42718a8e2cb45b48b1b0e6e3eeca1e418f8092505c58341218b4e4f142da85af0cfa2c345988b1f16722cdc5658b3d0e2601448c6941715621db467a82dd1401012611083bd077600f490788c50fda1ef425288ef077220dc2d385af0b6a16e42c580f10a521a445098a1912c22be452788891602287c61693c50a8e33c43b891091da6110457a818f11121dc49e28547083e15cc02492cd0b821254247889d11be2bdc090827111f12226a808b3a8d2308841de83bb007a483c46287ed094a20dc2da85a728a514a6a298923143108862d385b50b72162c2a58ccb044220dc463881911925a5c316920f0cbe0aec156959d0d890ce6464862d0d8a275c5e989d3185a25849e5854701e20ce4a4b949521d64c4445385c3222a0dd41fa8d1d158d0ce636289d3185a25849e5854701e22c0466f952121d635cc2f692cd168e4ad458742ad8a524ba2110cccb0a9623bc2d385af0a8e16d42dc858b01e22b741568691111a08846678ce111122b9c55c8b15164e29fc1618ea706722fd48ac8a9c95cf23bc2a3886719ba2b9c55d93f5155e29ac6828aac95cf151c4338cdd111a23bc16f837b19622c5c5858a730d661dc42f6806b19b22b9a658c54710ce33744778d03083e492c6588cd70bda45646684cdd91de2acc58782df1a0633fa444c8ef0a8e33746818cf710ce107c658888915660b7c67f4cb18a8e2ca46588aae9113222455d93f514d634163bf8a12911322248228a809a07202c8d487190e2645645ad4ce195ba23bc07893c524de112c66e8ce10e2633de55c8cf71689338666e854719fe338455c8cf7964e411453f4ce18a8e338467b8cf099ff2d14b5a8b4699ef107c9254ce9911a03c4198866e99bb2c3c5568b0b208a29ca66bcb4716522a0455d8a9f06724112110c22119ad240e2f68c3684431a44156880b15ba332c2a588ef0b5e151c2da85b90b1603c4372886704423384362862d11961ef467886b30ee233a45098d6916162c3c5398ac70bda1914a1882e5152233746978d5b06fa4454385890299e32c5c540904915a933a650f8c2d0a8e1acc3b891090eae0b941758245159a2b1c5368ac919c717b48864ce190ce151c4e989d717a633846b4962d221133864eb8bd313a6293c61688670a8e2d1c58b8b29150217b420f8713031a44341be87891139088666588670dca0ab4405854b0b4e16bc2da85b90b1608246e8833f18a6021c8db8221032a07e415f88cb0c5a56742b84691855a202c56e8ccb0a96169c2d785470b6a162c0788ccf19ae219c348949516de2d2c58d8a1314323ef420f896105be0b942b98abf23962b62348cccb19ae219c66782ad1016152c47785a70b5e151c2da85b90b162324316865f0d22229c1ba8ce10d8a4f2c4e98a0719c655cc9004ce3a4de337c4ec86b32aad3386464880b118e5a5c2c192e899bf2aec359915a99af333c5804cd3a05652ec67d42ad855a2c1261bc3f50eee153461b8ecc8eff17b46168a4f1f7a0bac886837d0efe2272156c54b055a2c0a668cb5d280249c2156c2ad18962c025facb5b28020fd477a42ad8066332c2a588ef0b4e16bc2da85b90b1603c46688cd30dca332c43386b30cfa169c2d785b90b6a152c4778cd1055a08040198add01e221c4385873517ea335c1048c531d16483266bd40f15662abc5568ab7280217b49384bf58d660804433854705e20b7cb1a940f13b22814aec8b4314fa2fd458942ad80662b7466585b90b5e162c0788cd3232a00cc2a38aa3152629a41568cd72c6a58c266bca8910e248341048c530e6a3a2a669c331067e064a668c6b310ce00cc56e85470b1603c46688cd71282334c4b0833110da337c6708a6920922a42670c0331ab6064a66fcad914da2b345648a8b208a356c5534cd795ba49bc17289771515334e43386e512822584362862d11961ef4438870b0e8255945484cd195ba080435986e5158a0b9465948199c7a2062667cef11031332e2d38af8906f176c41b920e999316d46f74cc7a87632e265dca0913921b1c2a9805f1d6d32e656e8c71915a2aac7ad80008dd744e4845918904c61bac9bb803d275e)) (q (ReplayFast.packedGroup 6 0x24fa04ccb05160201263028ac48013053446482c10192004c4378873227a3c9c66480d300920ab404c849d07860d340aa85b70d4e186c30a847d01ae00248f980528133004c91d969728925b4404c42ad9192053406980131e4e44f407884a52476147434f93471c29034e009886f0e1633247938873119205343de8aff055a0d3c25283b917ba0ef45d4851d1ca613f451280d3253e12041f393dd131228146058a8f1b322c02156c01310e60cc46648f27227a0534464827115fe0c1c24e82ac860f2b74477923b060e319ca2442ad844e2c1a064c14d01920ab4464430795f20b46a8b82d0855b0b04a5640c9829a004c01c851d1ca62894064887284e30534009865b10e609c418380390a3a16941568e52860f09c432d8dd911922f746098468855b03245124271802605346ec82710cb60ab43fe87fb0df2570401e42ad802605346ec827110e619f43a2834703c509c632d87ef0fda20b401e86a702aa3a8a0a6c307029a004c6338ac504e205340098873068e319c94f82ad15ba2bfc1618b012cae03ec220862d15ea29c457c8b030b2e1ab463e854710aa041458342c395ba0b94372836484e3231c009814d18ce2b14009814d10de1cbc57f8b01227a2c1435582ad0026319c4378873068e44f4397929f05860cc411388c5074218b41388303160d0d860cd908a84e32b7417288ef06c229a454a8aa3020a151c138436191de2b7417290c112fa25fc5e9896128622ce45408b6f220e041448d42c3855a11a2113c0f11a7e215456e822707422c04582854b04ab2a3c56294251605089e9e28d3f10aa2a3c5808ac503ae1aac33f414d829a2c045558aff0586004c437822704aa053415683610e821ea4220865b15ba1aac42e8a6715ea2b145388869128225848248af88883232ca248baa86c32bfc161801310e60cc4437822704aa053415680f10cfa078c355874500662c1c69f93c510ba2b7466c896b14962a3a161c01310de089c12a814d055a03c439f8cc90586231432d93c5160a0d846ee86150a8e1e8c50986e286c3004c4398cc9044e0b0c463845d26fa00f41a688c50cb60ae443780f11f7e2dac5c8916f02ee04cc354847d01ae3a94680876a85873324009886f0e7e21cc1988255029a0ab457f80f12876231432d8b0515560d8454e8aa3152a3eac3558d3f05850d861568add06c22c1c1bd89ff16010d863c08b06860f196c46242d18e6e2ea4a1d8aab160a0b0c5b28b69265e2a72161c86719b22814a8d4255855a095493742ad918e23141dd920e84ab0334a3b414d906e2b74a8b814d044f4df422e966500790536562814d002621bc3988a8e829b053457c913b044b19f40f1414d955621acb2b88ef15fe05340198b0504430fe4581414d90d6595c4778aff002621bc635870b0e6e342c56d40cd87722ef433588c71d460d0c330920f0cbe0aec15640a5976215940668e56809301440098c6727aa31bc019929f241e23145d594b322761e844014013809208940a68013014a03ec11083bf067e421a112c013014a03ec2da902b029a3394b2b85af0a8e162c0788af515ee2bfc5818157186e2c1a024c14d0026595c052902b11de012411083a10b4e16bc2a385b9031f02cc3f441739486455c029935d2315053600980a501f6595c02482210b6a16bc2d391cf0e4655cc19f8cd3289211c441e814d287205541b086a4814b004c11080a5077e0f049078812814b004c0528d3b066200cc02485af0b6a16e4078866e814b05cc024926f0026595c4778add04420e842d385af0b6a16e4078818f20ae095c1128227014a095419b83351511095610a80910a8e0954679827112f225fc18386ad0d7230b46328b25153635cc69894d721aa17ac827427190d6467a0c7c1730092004cb2b82210b4e16bc2dc88ef0662063a113c0132cae01242d385af0b6a16e40788a7314fa38b454087190ede43da0c7c3a1044d05ce009804904420e842d385af0b6a16e48e78723031e51241a68235029a33a40b942358e461f9c87f8f73043e50e436f418f80261c8c8e78049044216d42dc803328920d34238883d02aa05343528e150f5e15820a6cd070a59048635583f51876239a009c5a715f2012456e82210b4e16bc2a385b50b72162c009849d077e23bc9078121006623143de818f22b20d0443890050e1637740a685e115ea08d484d91a0846b2ea416f956516ca2d9c5ad876f0881063e1108013077e483c09088c50f7a00cc24e88ef00922b742d785470b6a550c8d48b0115ea5384a8b9564829b151c5938b0b27ee2abc16f95648243088400983bf078200f4907849d0092169c2d785b50b722f6c56e80f115ee2c1c47785472b522c044338af514e22bec3bf8b0280272b1458085b515ea107c2dc80131c7229c2009c2210026169c2dc83a10b6a276c4c08a711c120b4c08fcd2f1555004e57f85a7278a012456e85af0a8e16d42dc858b01e219f408f8033031e1aac0098c2d029a04845648acd15b20fd439641218cfa162c2d385af0b7216d40248add023e063c00986ab278a151c07882e5024209c43d1414d961e2b1c4459676802700cc40580f11352274c50986c50c5a32d46788af5278a1b143558547083e1c3c2b982a918324b340a689050a2e23cc0098ac912062b62009c41f05ca08d471c8012831f00cc9e28add0a8e) (ReplayFast.packedGroup 6 0x1e4c59c43d796322d9c3c98b3a8787160c6ae4339871e1ef446296651c62002403f833907860f5c582835117ca2c043df8a9f168e2ce44d38a8087af1b947c343c38e5e1ce45ad8b5d0f7e2d7a19cc38f0f7a0ce435f88c508ba599401e84fb118e0ee471887451ab2422c004807f0b7a319c3eb438f871e403c24d43bb8b3a0fd442a929b0bfe18041dd8a53141232ec5ac88f48777218c42a88272192240465d8f6d0c9a19e21c7c38f0737002416a438f96060d843918731067223bc582838f15fa2a3c9788aff160e2bd455586ad1be90e3e1b0872306721cc438587c30f8a2bf454794330e6e2c1c787801d0dca2bfc57d8af50d5a1bf4236851115ee294c52b8365135627e45388ffb1fa23f1c31a89a286cb0d242d9895b0d950d866d78b0486a32c543df8b1686732c14581872f1af50c7e27b876a863b1c8c49943078e461b6a09acafb111a4b3c18f83070b46151c2d385ad0b52162c57a8135150e0c745418a751b1a27d44f989c9149e440c44c805b06ea4b142c24135960a162c2d185a90b5a169c183831f15ea04d444692cf161214442a38633243a27d44f989c91356293c4dd8899112a371c236827f0f0e0dd42e385c502260f441fe85112706440c02d92c515120094008871f1372116c26f849885a3016c16841358a8e04d453a907916562a4ca74871f22cd04d62a689cb185a26b44f9813506722a9483d8b74867318cc7e88b04863f169c57e43078b4e2bf42d193a485a30dd496242c391021f048c742b5943e26ec44384ab091e1d645d88755047e12f41b880e10b950ab62cb91da852b206c4128275053e23da13bc62f0c7209da138c88d283600249eb426f8da6360472a425588121ce42d88489090a13bc5e2422fab4e2bfa113cf5b15f22c24582862d0c72192c3268afd07ae2c1ca0d860f15ba089c5298a6121b624044138fdc844f18e457e8227067e25641cd4227995625ec31c8afd0c1e2b74562822710ea16d42dc8af514e238e40488415233a0c7a113c3310692062c53842218e4614d4aaa417985ca075c40e414d8bce5752093c8c5118e0eec718410397aa1992074d1852799032611285a7197d02fe2a38157015321ec5804013824e0562004c67d00260024437873901524a7c0f180c915ba02fc477800901525b44009866d160a4a7c437873b0d7e3e1c55582550a8e2164583931f11424cfa064c0c915f2002405496d1253e004c437873b0e721afc07894171f0e2bd457d8a8f160e2b145558859019b0b745e540c9960602fe00480a92da2004c4378739184219b4252854b05564f54a0480be81530024009886f0e72308433680a9094a152c24e82ab289250249078baa81530024009886f0e72308433680c90cb6033405484412d2e20a2054c65b0012004c437873910e60cfc05440cd8026033496f40c9802600246108b0101920024009886f0e761ce43858c210cda2c1457a8af928a62c0c5388a8f0f7e107c4338a190022165c6f3896106a218b471c8503158a289401b9697078231a2064c01300123084acc40b18f961682004c14d01921ff490780b1253e002400987fb01f62eac46440d3847e1d5c58140c98162004c439834710de319c94f800904e2053457f87450fde1fb4416920f007a1a9c0aa8819158a0b0c58040b18012053400980b10fce1ff43fd8ccf017f483c01e8039170102c60a6801310de02c446482c1017e1fb44168103007902fe0098009029a468c5d580390f1d02c6009887310de0024138814d0c5a198490788c30ff21fbc15f82bb23461d141a080b1019202fc5568ab9156229ac2cb8cde817f004c439886f00121d141a091a3175223bc3858271029a1ef457f80f101d24f2c05f8add02f20ab4069417987ea13445868591067103a6009887310de00243a2822f06c1034e42e93c50d8e083c5028c0b01a50326004814d241e1fbc8d182710cc2004c439886f0e8a0d0405893c5045e1fe45d488ef05760ad415f88c30c5a1ef457f85e101921cdc3d8943b27fa4d84309829506ea22745298a15292e24fc069c2dd21262b1cad38aca819305343fc88ef05761fbc004827115fe03c40828e15017e2b741c7836a817f4f2c2a393c517520d3c93780bf127a2f24900400981922aac069801310e60cc4664814d0012483c3fc87fd0fde197c330827115fe4a7c6339177044e2c1c0828c6f0c5605e407488a71c2a08848c58fa681d320348b78e5681a7004c439814d0012483c15d87fd1186197c330827101e2034c074929f22ee0dac1b9918507164d9c08385230d520886221869281d3032455540d381920534004920f05760afc4618aab002621cc1b5830506c103261388af901e22bec06980c913c60bc40098873066233240a68009241e1fe43fe88ef0fde0a5c316827115fe09bc56e82df160a0b446ee85e11c2a18542e385c504d603a407582212da20c1c433822b16c90c1e0d5885d175233641fc8af712d63644540422185be4f14110426f81a6004c437870b029a002490787f90ffa2ea447787ef04e22bfc06693c504de0ab63b6918d0e6d09be56d8ac481a7332454740c995fe2174178801310e60cc4437870b19920534004920f0ff21ff45d488ef0fde09c406981ab153a2a5443380c9127e033413740d392de282442e86c90eda1cdc8c688a51f0a2b72064ca0908c6))) (q (q (ReplayFast.packedGroup 6 0x2c1c3498e4d1e0e3dec5308a5f139232ac527869f1efa371c5a941398e72011c6e8820d0032506c58481c5098a365443788710c2218843528add1b9e3ec421784610612016436d86df12da0c14a35836d027205545fb46a5a7a62c1c3528af68c2303dc3088bb88d4b21e47468f0723863c2a184c3092ad625b436e41c580821ce436e86db038a06fc3668407005a10043f286a5230a00341b646a5841a02cc0238093259e506c58486a515b91b36049914f28311a9697e8179951e2b145808f7702f108367ed8ff704190e36a0d828999722c22106c047051206b639c80410126045e36e86db146a101c20085b6808f1a4c5848739022e0e34366900f11de131432086bf088a151c783804727a618a4352916316822a645918a7b16662ad45eb84ed1e2a17ac2f7886314c2022c4e4896f19562f840d685c2808f0e342628739022e1b34222820d0da62bdc58285e3152e2d1c0238ab28da71b4c582420d898a1ce408b838d0d9a2c24582900f088a0834369caf716a62a640238ab48d9b45343cc8a350db63ed43b4420da452393458285bb071a13147838641022e1ce42a38b091ef6298453289c9195628544fc8af70d962ac45988a95041a0992365cc3d0b1a0f9c34393f30ad901c653289f914c232ac4e48c3d0b1a45841e7903b00e23c62352cf0700321a945a08b2314f62ccc55a84ed18da35ca352cf5b116e31b434fd3d30a8e22dc5308a65195627e457c86870ada140c20a848307ce153457b469797862c8a349c7391885131639c912e885b190405d438d822e151c58480f90546190429e8cb8822f1ce402881172bf601fa08bc7392abe4b641ca81171a96014436f840125fa0c44ab5805b07ce2c24348900f1fb60064ab986411b9e36541c691470755045e39c955f25b200a47ed8019037e1314ab99539022e325419f94d5222216a49574117aae61ce402886911fb600642168b090c82045a216c5a9085a131a262c0510e72557c34881bf25b20e547ed956b258a06fc58480512ae619045c18117a5fa045c7838e4d179a1312348d14d0f3219e6b3e86db229e101c200803b229216da330c46d1aa6294a32fd1ef009d196e05696d68c9f1bc44e94641aae200cca53462fa20a0b44881461b80b64b12154c41f12e231945e982a90c81169629c908b04c616dca9b85a48c273e940f54173867e30740b9460f82b6001a2e5d08b04c62ebca6145b78eca1da427c84a68b4b20bc24b4581a27a44bc39c872f15ba00247a983310b02556458088610a8e2bfc5478aab0d5606ac16f90b88b033d4c2a3940d160a2c242c08375158a3efc2d0c605160116065558001158a2bfc5478b010d5622c22b0c8dd116d152e9cd8b5a892f4ddc1b54355998e2c22144c5bb092e15241aa828916963c9c049428996122c1446784970a92151c1aa92290b761ce4a01852911fa42641448afb054632e2294d41b012602fa24bcc1b15ed104616e8f5e86ab15242a38b09160a2c0c58388cf0bda371c5268c250cae0d549148b05119e16ec93d80a886ab16ec39c909905122be215ad22915e908362dd87390bc62c2431982f1040215242a3807f073623bc84c82891c9a22dc5308dcf13923ee41f38c3d04190a2621a90951f16032c24b8288841b407c57c4047840215242a388ef008e2c449148ff7129a2d42023c2f10402152435f807f16120e6c47788d306aa1c2c39c8f79161e21843ba86b30c66178c1068a6114be378c4e48a151376075c3ff85c70b8a2b1c15a83d51fe6011c586435580fe2bec7ac8b0911a61afc1aa886e84cb0994a91404791a615242a3890d187a3c64023807086ab178c584863311de16ec2d68411158e2c3472683548a470d1c760451d811e022c5c4451791fa036a234c59d08d10e6e1cd82d48497092c69a44db807600dc33986cc871f231441e88c686c32c3459e8b1f1bfa2cd216ac7bd071e0d8424284db05a905f65388c3502f9136e46288c702c6125c33944d58ee239aa25ec34316f5129636f81951f71127627d88c4891350cc4e48a5309b512161b0900f071e1ef4584886f118a231c22e8c791c7d11a60358bfc88c716b44374459938a329c892445780b62ff2220c63910c6450c3448811218a294c91b42cb8e3e0b2c3c48d4c814b16bc43986150c9e4cfc0528104871f403c1c7836087fb178c816438f8f7a2c24462820f1c6216047768b8286a32bfc5828a8f16062bf45388c6315ed0ce64008b02841f1cbc391873106720e3c3de8b0908ba2314004870b11de19cc1a883c3041e2c121e1cb19162e2a445898b0d1cf62b1c1e18aac841f2c2400487bd071e1174462867306720d4419c8ac50e462bfc3858b090f7a117446283390e621c8c004867309aa2be447783d7160621ac2c987bd118a18b43e2876f0d5a0ff4544885d05ba250466c820f12c228141f585410ae21b2448280951fd90ff6356876f10d62b6c55543d795322d4c5a78acf156a1dbc1e1c6ad10d62b6a1a8c05127a90ce63de8b09071e2314004807f2cca38c419c9559160a3d9c6d787310e462bf457d8351161a2ce454a900d166a2c7c3b786fc86a3002457e8af51b5e1c8c39883511606203c57b8aff151e1ab437e43518a222bfc3738af686731ef4b3288c51c6218b4385833922b211ec3988341175221cc2c583c3039e0f5c1a88b010f7e) (ReplayFast.packedGroup 6 0x13c49ea919515f64dac2f3870b0e522d3c54c93850f4508fe2bb8189001214c44c28271196a1f8446383a102c657d411f8535063e19ca2bbc1890a62046c4c28a4f24061db4a00857724b5007e13e8947003d15de0048557996a1f8446383a102c657d411f876709ee14d446c453183962c2419a811b130a293c43f837b10b222340048e8d113a37043b694010a621f8446383a12bea08fc3b24531a4c2560a19ac1cb093506260e58b088237072c24d8afb10fe072c2988b090012155c6328859111a0b7c2bb8e8d0bce168c2d885b3159e2ccc53d8b1110d60cd44ec8c0d033a046c5a886b30b563b7454c807316ed046e42c887f05be21ac4ec8c65066a30340c4819d06f64bbc04885310b62168c2c586bf130a1b9439186df080a3dfc0e791ed12fe25847eb864502362bbc48745778a620dec43f81cb1612293c42c889d0eda15dc2ec80090e6a33322ecca4f04e237022bbca4f06f621fc42c889d0eda319439d8e63066215dc606455783962c242988a4f10fe0dec42c888d05e200242ec880b04e2480c44c876d1d1a16cc2ab89c30db61cec31445d980122c1439a919510e23d641988afd18ca30340ce8f6f10b20b7c298858b149e21fc1bd888d05e20d3c54792f11606064c538889d0efa168c69892ef0eda2be48288fe3245e3f02298c53110dd15de0ce86dc8a63072c527887f06f62164446873504e22c2424d889900124d5a17ecb5111aa2d9a128c8690cca075cac641cb84a2072c17e85af18ca293c42c8271160a480c3c0876d15fe14c419890991602218476080008a6309c442c82f1181a067436e85350e7631c2128c1cb05fa09442728afe84a30bf40e58c4f04a113962d7866c85fb2bf452788d110b20dec1a7894b15f614dc0e54249866a4c3476541e18bee23446e041cb83c2024c4568c65149e30b41bd8859111a0b7c178834f04922bdc2728531160a1ca4284887706620bf4525806b151e072c53845098b6a169c2dc8af515f22c7453844e595ee024c3728c65149e0dec42c82df069e2bfc7c384e504e22c149018e910eda2c0c18386dd033a59f4708946306623ac2272cd3b28ea0cc46a341e1915a293c43f837b10b22234178834f0a12055c57d824915ee22746e0827109ca1ca445681e11bb23d6a298c8cf29c5142657d82510a122bda294c19d1edd1426527837b220a09c4272c5ed15fe293c1bd887f10b222743b68c65185a1cd436d86dd07ce06742a68e110b160cc443b425189ca2c020f0c7770f161e344c28c6510fe0dec16f951d03c21abc3618f2904a240fc95144e590fe216416f886114b9007e361801e898b1424318868688e747145c14461985a4102212c3d107f50f1621284df09ca17121c6c6b105d63362184c2af26163f2a157d64d114507d60fa952484bf002c2db402780c22c24013901f29b9009e0308b09004e097c6e8402780c22c24013825f8e5e5372013c061161253740138b04844f16ec36540279c9a009c1578f071d1a506c05480610a8e2c2458381f1044e403c39b89e9250e14c2113cb071c9a3c1c74680a90a8e2c246e782270f7a571c52c42278e021c0c217805903ee51ac130838b175d07c69d49594804f0abc0308b0901260a8c39788fd203e37441e282270f7a403c5dc870304be06640f893450eca2fdc24f85dd0bb21eec0b2802702fd0abe89d82ae85f32be48738990806300c453e8ad1220e2cd2113cb0928360a8c11342af80c25712106cbe300620cec3218191169506b646781910f024e9c70141398f02380c5268c2514a6272445b88bb28821f340a38b87136604e425783ef093104e66f68555008640a205fc2090cbe314a054d2cf05461eaa030c739041a02fc054826d069a018440281ac825f1ce408bc041022d018602380a9017e0834136834d0032506c58488ef201e11cc0498aab160e0c4c5828b0315f62bdc2f685470ee2371c5298a4d142a30945478b0110c21c543e980608153083405f8019008e506c39c8547161202a41c682a3027204bc55e8aaf15622acc9558abb0cae071665b92a882732d2c5b98b2d167a2a145b786570b2229844e48cab200e4c1431d8e8d07ce105488c412f95f22c140ab8afb15ee29c45818d7318da195a054c0a9017e1ce40978093022a1c945dc8d5708c23c9a097c0bf008e506c2a38b091972011c96780a90626083405f862928361ce45848dcf022e3ee43b6807312da0f9c200800d007e015c87e8bf702760edc1b9836d0eba0dd40978f7302ca105431681391096218c7ae8b3d15624de453b41398c52151c57b8139157e29ac5588ab30b2217b46bb41398a8e04e445b9441038a225c5298cab055e29dc54185770f9a2472157c9c900d60be4a498554838b2cf454285911952170a09cc54714c2297c5278897055e2cb417c8b3c815302fc106804728361ce42a38b0915560d34726800115ba0a8c0548117239e01ca054c047017e08341a680190a8e2c240e285b5213202a205fc20d0032011ca0d87391612374409c900f017e024c1518473044f2b747278a611956024c1138990817f04e439c80471ba2083400c8547061211cc054c0bf01522c1c2948b48817f2c1ca0d80bf165502a6583941b0bda02a458244738e724252184cb0911ba04e458480472836083439c8dd11c9a11ca0e2d00f11de506c39c85471d1a)) (q (ReplayFast.packedGroup 6 0x20de2a3853510de16c43f785b301664ee40e7928115fa2b14419c5470a6a14dc422883f14e22bec7028af890272d0c9d68ad089df0e6c58280cf15fa2be45388afb15ea2b146a4928d1bb6275a067c8130a8e033ca5c84ef0e3e033a414c5370a8d2066339803d2902232238fc5470a6a1c2c0198b0515ea1c4c3f78b00819f151c277870b250200cc40980cf0032095440440cf8a8e13bc38592810066204c5828b7b0e3e151c2d980330812095406785651c425a9c8454813917e204c277471b90321c6c524481995421c445b348138a8e00cc57f88130b622bd438c8b0490271c2c0198c291dfd13be58384ef2199203e845853503e64ee23f7c7ef211513be2778d2f2a8d20365868717166d200e067801889df2c1c277880310132c1438fcaf50e3e2a3a401cb0710b213bc3fecaab01e62c04547871715e913be42c870b09dd1c8642c84ef8fda2aaa11acd3b0fce08d439084ef0ba11fbe0f392fa8ac7070c8be83471862158c18741dd908a210c41f8e9b03ba1bca3f6c5470812151c84581bf0dbd1fa6b3e86e08fa700f41db84128ae7500444a429585ba53220d2c861065a0cac0e7829481cf26944d0850d034a009407388da862b0c542b947c393f21b2a3acc5e716022aac42c82dd1ebe02442ca928d0eb23c544e986ab0f8e293c4dd86e68eb3234447089d9127e0ebc4e989f314be4a343ac46859376293c2a38e8d1b8e225444c85c70b8a1e243c3811307aa137c7d1401796123c1c32085e514c232ac57c8685010e151c49f8a6513f22c1400b8f4d29f640dc2b687c30bc63fec2628aad14c2272479b8f188f872d144ee8b0e802f005c030960b15fd1a162b88afd0b1a2bda00bc34b002d19267c7873b03d518464b28b268313062459b4295874218420d8c1d70402151c14a868516622c345588a770bda192416e859d00d6004469c8551011206c44e2477582722d6a342c6430d0a2c3c3aa8a788233075c00883371392254c50a82170432076c13a8ce2818b0cdc5188a5314c2428444c8b8f0eea046403480c48f77278c5298a610b8e171476592b88f6729c43aac7170ea91ebe5af803316c11eae4f28afe8f1f2c148d48b010f8e2be457d8a8f15ea2bdc32181d7083e163c70642ad95622acc53582ad155902f605e91248eab107c0eb80910b2e0cdc71c892713b62144825462b8e820d1c6574191953a064454d4611a98e478a106cbe30c8608345a4457b95fa09dc57c45798b1a277a261c7350f6631521e0d1890986097a1b3c83926e20b5a107c32d07820ca20e9c32d182e0ca20ddcc0f04125b4460b41b78c8635f20cbc1950c82065c0db943303762c020dbc1971602190401980f1037e06dc1b3872f15ea074c6e78d9b2caa0d420e9c0330c820d9c3978af5036e007438580f100a218ac56e88ad032a06fc0ce800b0a6a0d9433a9333041e3074059876d27aa2b1421e82e50e121ff401e813b15fa2c1457d8aff151e2c0c5388af90d5a0044946809110d609dc4e98c5f1376287c0e9907f0eaa281c35686c92aee08aa1b3c0f1032a002c382886f0f4e15ec21e8f331b9d06ee3948cc4832f19040ca81bb032e0cfc908419783760144a1986410dca03c40cb81b71936373c99a80db160e18441b382ed918e0dcc0ae954c8377190437281bb032a06fc0db8add0af214d43c79433266a00741b286af158a0b941b382ed118d1abe607820907830f0405645798c8203c40ca81bf036e373c2bc8c0f0afa319a2bcc64101e218ac56e8579158a52341d088690f5518ae47792c70d5d15e632080f11192231c718857927021fe443994330c560c1431147ab9b3602cc2a38ac5291219fa3d4cacd15a22b3c54586fd158d1e3e0198e21114e0c1443888730b621d123bfc87110e616a43a2477d96022bfc547962116051dde3b584f72a211abe3578af08eeb22642a283848eb351047239284827317b443c878112ce22545268c25132a359c09c85c68e671ccc396c43516fd1c962ce806b18651c3e46388c5281238c237cc82b068e02020e0d05303823882378c073120e20cc290914f0ec51b9e43e88d10bce39b444c85c50b8e09fc258811322c91b8e1738ec685671cac67682b318951b4e19f8173009e4442366cb1f0bc62cca10dd40707920b0410d46af9a7e222c5a54459a076025422c46a590122c1a1f0c7012d120f8452845918b2229c457c8af715f6055c6b84591959629b45648acd00d616443218c888c0f195c52f8a4f0236181c34fc1570cbf496470146578ac20a8c1d5464b8dbe0f6c5fd4647935a46ca322c46d16251276398838f8fe21c0424e838e8c23002446488c504e20ef43f688d88bbb21542ff8f2c802b42ec00a45d983860c2a2e4d205036e422a2d5c01d06c915de035859d19cd155e19f918286f71c8c36e4335a29a0cd4aaf87990db659f434884c128c63884b0d43359a56580a166d36f0e110a563258647166106e636e81b92115038e13a8295059a258c4d889010932038c31a85c8863f1aac3c091c8847f1cec97341898d562cd208dc57704e221fc11f8a4f0312046c1bd8859113a50043b680090a6226142ab423f8aee09c42988535063e22340c48009066a14c429a932b047e3b743f3885905be2c044339108863f06240048335047e15dc447811b140e216416f834f118a231c0b186730076) (q (ReplayFast.packedGroup 6 0x17bc2a881110b8d239e82e8eb691c342c404948d3983e5b5a26ec4dd1202585a465cc7b1ee11e962d887a4916316ec8e941db90d21c345098a2f1906076c26c8f34886703c43f887030e0210cc2179511115f0adc7f748a1967e364c8bb8d948ab70024379833c873b06540fc413381e2352c1878133283a5a141ce91810fee0a1490a87688a5700243f38de90ab614aa447c76d060d128e555811b145e128a427c55b11990f761ee86da908703dc5be48419c9a02ea41fc7230fe24e6480e8f731bc23abc072876314721dac99492c926a607da2b2c4770ac917063b8887d1442294c76985c1112920de09481588ac70aac36e44759666198459d4013a58a0ee4640801318a50a360e1873118520a3436f856308ea03423eac0f3219a1f5224fc49f268920ce2ed8f068c1b569c20f87bd0da21d940e78bb489fb2c4475f8b5088ab039421f84fd0ec5042630e8e210c1a2ec408484548e572cf459a8b3b17c611b492242b38e561f9c159936a903755643a28f58900722941e386228feb096c8a247ed8f9e2eda17dc33f01f6033c94f920c8427218435581ab10aa0b7419982fb13fe22c4632878d04251f0e58488ef259e030c78647b59ece036a2fdc8d3145e28b45278c250bf63a5c480479380a21bac84587a103e61dee13191e08eaf166461142d185a2226209ac13518cd0d164e48cab0f85034612e81c30a4607fc00d80d106890b6639d849d037304340dc40a7a45216b43a58535014d0ac639c85b1047b14d40d94239808216920ffc1c30e760d1c11c823d05620a3416c8d4b03fd1c861f880330a6a0182379c3b9202e59d40b0815d22551926391838e8c73231c63087628abf3e94324455b807600dc3394315908a213c6058ca7062915669fc95ad1671107620e86dc896b1f1c389919287930cdc33243a7907e21041d3943f031505ae83f909102d50e6620f889285931dc442542938b92036a0eec3c90d8a164c53941458b463082091cb5710aa2d3a039c1dd160e01cc86640cf8b5e319a044c8431082234431c95bb0ef61e4a039c089158a1bcc0ee81230916151c3ab8535019e01cc8c494d10ec653ac3b4967d03323dbc370840b0abe156c016814507320a4c19791350fea02b2149c4b50525051619f9358819f151c3ab85350a6e0b2437981dd0246033c0a29267067e4d642ac8872828b2a145b48b1b16de2cf4af28b4b0b2e224c5848009028a1ef416a91950e6a1c823abd08b0a8d05164218a8516d22c6c59e814522e51c8680b852a8593077458382c9219901d603a94d5255d0b2639c87208367102447840898112499c0d9408985920224256c7390fd90226164808906261bcc091801b23ee2a3a164d0cd03670774583408986261bcc0ee81230a8e08040448b0710aa2bfc0598b0109ca075c4198afc81130774583808904020c4c37981230a8e2114421885515fe01cc5e381858a6a32ca044c1dd110e2c140ee888103ba2c1c40186f30402006453880cf0736210c6c78a151462428450d898103ae211441f83370cca0c6c0a58b030ee2543c40d82c909ae24044a189bd09ae12b40eb8843019e363c50d8981108a20fc19b831b0122216435f8a13143e151c4208757030a0224289867d0f6a14d45864185830a06ca401c12316011ed612a85468a57231429584f126d51d4e131908a8de7077444085472a8e196e1a4888e8c2b151c414830309df01ec2d587b5211507762a381dd0cea200a1e4c5950d890e5e3de87c7118e2c22149d2530791040e081943083bb048c1cb84ef0832077414988b3006622fc028944918ce151c2d8858b0736048c57c857b1602033c1158af4872f077414984ef0cb50a4e01985470c2a16bc052933f1146041414983c7197e0e5a32dcb0900fe00cc1cd81dd0246033c2a38843107e21047838753294e55ec5308a15100634dc4148b010de62c1458181cf1612304419f80670412307c0af865a905334dc01993429007077445f475380fe3c1c584803302461d4a3d2c409147a1ce447885652972200a0eec4ef03ba20a42a386271e0e048c41b85470b62189c58480330f4a3e9441f8841114120de2a38fa510de13bc0ee88290a8e189c7838123106d2286a539587029d20de01987390a8e189c58487539082529c39ed5872af5189e30a85af250255bc45088a283bb07740048afc88330024459803328ad07760918b010a8e14d457c80090a8e306c7d2803307362bd42b380cf1086107c2c9857b1bcd070639e861f189a0702046c02b0c4d022600881d7066e033c4228843107e317c10b808d011225444a78c0b172a4adc6c781dd0ea6242420c422b90863d5a091c123106e1b944578f868247151c41b87230e62232c11585a311121ca4397812300a22202091c5470b46220405985470a6e19d4999876d0245232e11585b30a8d223e03d9359211508ae11588729113307484544ef8a6a151a115c8370e521cbc2a38331067e0d2444480510a6e19d4999876d0a6a048e1cd8add0a8e041456284ef0c824f5440c813b14e22c145818afd108a20fc57d857b15f24a3404889d313b626ec50f898120fe55dc091822a911320dc3918880910f506c004943291034334583487b96ae216455a485190a2151a42ec03b006e2fba428cc1b135d212e2888a331a9120de2a388371e66203a41ec59514e1) (ReplayFast.packedGroup 6 0x503446880a904fa2b7476c92fd16020b945308a71151e25ec1e4427d8c6623442fb8857069e09f452f8a4f241644145388a611392166c2f784bb0a9909f682390611705089e57f81f116022bf40ea81f104fa2c242a4809315f618cca0688d1111a02a42fb88570d56089c1788ac514e22a3c3dd859b06be27242ee8551018e01a447c42278d562bf40f88549281a22340548227155509f60c8873f10162c242a4809315f6503444680a925f22c0457f86ab11a2215c555824d220a18dc529424d8d560e045628a8f05ba0ccc64b4191961215240498afb0c665034468888d015217dc42b8061004e1bb494a82dd049a02d45828191066609f43e381d7109a13d445b881d0f121e1c1c18a65075a0ebc79f8efb217d09f642b8774849b223437682dd0c66503446885f7036a442c2cd806b1f9e24a447f94df1332271461686c304fa0e0c61289f3049a2d7a0f8c72f03aa2bf458488d1111a152405485f710ae07c403084530d2615ec7268af90caa163456f82a32386274c57d820b916e39cc31d41f1a03e1cbc37281d5088a2bf458488d1111a152405485f710ae15ec726828b03e2009c1518af915fe2c1457d858d08da1e0452994c11556141c10594de851739343728b0911a222342a480a90bee215c2298af915fe19542c682a315f623c431d84151e6250042b994c11556537c529820b80ca082c79c41d583aa0e4c73c824e83c34f8c2b941d58a920e4c161888d0152215c399940d03c229845808ac515fe1aac0ea41e18e66503457e8b090a9207841518afb0c660e4c16188d1111a57bc44685490152503457f8b010d565214113c5f714e22e4c56241e187262bf458488d1111a15240548add0a62297c0f0828b2951078657e83931612078452989c90a9214c452f89f313a60bc43a188d10bee215c2bd8e4d1d965a6c1138aca87271d0c6ad8aaa86071afc57e8b0911a222342a480a90bee215c127853d15f618cc5388a45158a166c03589c513920b7443294df184a26545298929116e1d24373424f85e22bf42fb824e8587500c57e85f70d264664127c57b18ed0936a208ec8825f03c40974245893a10ca0e8c78110ae298452f8a09139232ac52786c70aa6239c41340f781ee210ca318306823b215c6168a4f1376475c2a688991b8e0fa408e88f911ea237c4d884e0836f2c447a68dd3166505de43e85ed101646a42a489d10b7e2234319817714fe2c5454e85111b1a00444fa89f313561a1422d41778c6617b443e85490a8e1f1c4308ac1116e29cc5488a6114be298c4e48a15149e26ec6ed854d0aa207442a290a100be2eea096c86928f904164e88a7314ea29f453d85e328f903e653a8a7d0d562de2061c745040e377204bc12d02fd01762a382f1286a1cc411b4045960e093c04b8033008a0144061918d282e02943b68392808b2c1c1278add012e2bd4538804501f20ecc03f85371aaa2bfc9608af706ea2aac03582df12e642c43148a8f254e309c3924045812e29c457a8add00122c240198afb008a0c0c581805d15fe34bc2ae8809151e2bdc2ce810501662b1497e88fb0e4637640db8af8820b00245848c671ba2169c7c3839915f101761818b0300660e6c0048afb012e29c45828af51612221435f87190ede1ab402e8af7234e16745fe8a0500be01a450e82c317e61254247824d048a2e6a02ec30316061ab4019839b012e29c457a80091612221429a85af15f221cc63386430b2e0cc456283a714dd011657d809714e200cc5828af5155601141cd8b0300ba05dc38c876f0d5a11a40824177aade2bfa090c9c512d63e4a02ec09714e22bd41ba812115fe01743138af680bb05dc57f8add15560b7c0048b09110a217c2ce82e312d63094653911d0d661ae435d8b011f0e473c6ec833115f20174321841b11b640d446042e3a84e346c8ac8a8e82ef002458488611eb63e1c6ec41219556025c5388033160a2bd438c876f0d5a11a404b8105820a2bda022caab14e200245848add110a3efc68b81050a8e011457b8aff00d6167461c8973151e42c458088610241025e0048b09006616e494f80c92da22c146f888731c9a0cc41718aff02ee2bec3e188bf158a2a3c5558af905ba06ac32183f916063efc061837515ba4bf4708896b184a2e5466c88c1253a1f3c3e68097012a3c420bbc5b9253e00cc304807f088e35544518d17172205dc35186a90ca614b2171c5b910e60cc4b688009006637c4a0b8c210c262422127cb07006644ec2da886f0e721d0c127929f2da22c1457f800916120ecc55588bf151e503443983310f8606ac5628b0103ae0b7472a83f914262c0c6328d6d1f7d093e2da886f0e862a3c5838033160a0b8c486824f16050b8e2da890d2daa21bc3a1887322760ecc0048b09018604142c0424f8b6a5b5443787390e16002489d83b30f862bec2228b090cfa2aac48782e105c60b7c56e918d0eda2bfc3e08801140a281c50e8a2f05862fcc2498495091e236c46f89bf12ba144c127881e921f44ec5808009161216d4437873922760ecc3e1886107f22bfa486c009227616d4439833110de1d0c019834d00a20c0c484cadd12074bf447dcb03160a2b145808a8f05ca040a47bc6ab1b1123ce15188e1004e331a478c86313a632ac6168a610a9a15441f788fa868b29841a28a648bdf297c4dd8a611392)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x215c5308a5f1586293c16841b59c964d8c45b83a10f8e314c58a8b37010e13ac6c640ff80420cfc11f854901262bec58480411c9615ec57e88d10bee215c4468be30b1a03fc73c81b521862bf44468be30b1a15240498afb0af6008458488d1015217dc42b936313c20e846298087204e23c42a540ff91a217dc446937f032248f44f285f88083008457e8b0911a222342a480a90bee010419f80ff01262bec3198205173e03449bf923d10c22b045824205812604d207fc02100822bf458488d1216214f409a404181fe00841028ff3008108160108177a03e1612020cb09111a1524020806129b901062a4809315f62bf458488d102ee010458c40ff80420d045cf858480832bf4584854901262bec31988d1111a02a42fb8b051b1a27d44e4846710c22b02010c0211c9a08140ef40218a922bf41028afb05462b740498b0911a2223405485f710ae008422980bb0caa54a4a938edb0af6294c52691e7290a25bc4c1844b09d22aaa010c5490042010457e820515f603dc15180930e462c2446885f710ae22341cd80ff136e4bf4a1140ff849e15ec2a4802100822bf41028afb01ee0e6c42b80930e460a8c56e8227161223442fb83e701fe02eca4f924f14a629344e48c250a9e2e3c9ca8a6c81ff2bf4584824f0c7a15ec3168549004201041028afb01ee0e6c0498723111a2eb442b82a315ba23440548d2f29760c747d8840d19fa10ec25585df01fe00f414b827d294a2e3c5638ad529562a2c2fd8fc484fb18fc31e88d10bee215c52f8a4f241622642fe827f1745093e2a4802100822bf41028afb01ee215c1518b0911a217dc76a8a1714bd03de04982a301ed089e2c58f4d276a541497c842c840b010457e8b0911a222342a480a90bee081411387232386162c610422795fa17dc5848857040a297c527920b111a152405486331376171425888d1113209fc2e3811314ca27e45308a1500821afc113824f07a200944ce83fb0b323634224921d16ce1b9c22887fe849f5034113820514c228544e48a5f15fa2c2431985bf00820084468888d0a9202a42fb88570a9a162c2cc93b52a0a2b1c58a8b19152246a43e3868520c9089e1028a611392297c020802115fa17dc42b827d0e6a17dc5848857149e46fc905420595fa2c2431980410042234444685f710ae089c1028fd30a9a0f9c1278907208d093e584940d2bdd081657e80210082089c58486330d7e23444468549015217dc42b8723049e22dc3de8f730e0610543258195040a1db418383e704fb3f4c2a64205961218cc446854901522344a2088b7117617dc42b8e6d2982141c5298a4d14ae138c4ca89f90b8e051c4808b87132e24bc1028ecb01de15542a883d1095e16641fd40ef8086044407742058f7a1b9458486330a922b1c56585991b1a27dc2a68ad71a2a00fc1f484530e9e236c1028aa6849f01043918afd161218cc01088d10bee215c2a488651c9a2b1c2cc854d07ce1b6c3b68e6d14ae27e46c68ad708a65a6c2d68c20844f2c2431988d1111a152405485f710ae27144e4899514a6482c44c845f03e309fc2e381130b8a12c445d88b72882051c2718ba283ab2b1c30b8ad0832317dc42b8a6114be29944e48a4f13f20ff46c68644822f0e6c6d685728083008457a8aff15fa17dc58488d10042064457d811714a627242a4888d015231742cc938715fa2c2446885490042064457d82a325fa22340548041117615ec1d585f7022e29344c18a5312de2b740498857158a2c1439484532a4e02ec55584e9249e35020c8c041161223444468549015217dc42b863315fe2bd42cc8617138a30b44e4899513e6294c2e38689241622640c8813d04fe503490941918dca2c24468888d0a9202a42fb846d1c0e2b1431988651d32345457a89c50c2d010658488d10bee297c527811700822bea08bc857111a1524054889901260a8ca9384532b2901064468549015217dc58488d110ae297c52785730e8e2264905827f14ca27e44dd8a61139218cc2e285c70962044c020861715e901065898d8d22c9008657e8b0911a215240f8809315f618cc113804100423c2c57c8b0112422bfa010c04115fa07540f8819110162c242a4809315f618cca06844511a2223405485f710ae2b7408b8a53149a295c612899513f222dc45d944115fe17142e38b0109c6051c3558b87127e24bc02580ef0042043c26e868a822f010457e81d503e20644584854901262bec468888d0152215c8828117101650345848aff1602093455583491ced045e2a481f101262bec57e8b0911a244141ba888d015201042fb88570ae6089c319940d049e0e1c55588bb20c20e8434d836d04b659ac8a24041844e2bf40ea81f103221cfc4058b090a92024c57d8633281a234444680a90bee215c08b8303155609f41c39247116e22ec82387bd0742241c02093ff1cb23be413082d684fb152439f8b0901262bec319940d147609f41a28af884fb491c45d904720c20e844838f6f08020c1402c836c822f064439f8b090a92024c57d8633281a23442fb88570b763f6c57c8345022d089e57e81d503e2064439f880b161215240498afb0c66234411386bf04fa4be41458117822e411a145c63311a2215c52f8a4f13762b145808aab08221b9a13ecac5111a089c0ea8afd03e206444058303161215240498afb0c66) (ReplayFast.packedGroup 6 0x549c57f8c8101c2171c4ca8b05149a11b20ecc37501e22bec1298d4a83230dd400182710af603c457d887d15fa17dc42b81d913e62c140d08d8d138a26542e380e119020644a9341d986ea09c40788afb10fa293c4dd88950b8a171c3b6848b01c23204a938ee5192a352c36b87e883430dd4138857b000603c457d8afd0bee215c5828d8d03424e0c15a8a70834306842cd85510c362aaa0d0c27d0b1a154402d92c5155a48a453540e78286000c04082710af603c457d887d15fa17dc42b910514a6293452b89c9195626544fc85c7160a363407381a119b2012c145819103b10a2e35f857b000603c457d8afd27060b8413e858d22360f3c25989188343039c35f81430006020413880f115f6441452b89f915fa15ec2fb8b051b1a294c65589c910ae06840ec9383044e09f653b92291619089e2c6856d133e49b20eccab1155a1ce436541a1800603c457d8afd0bee02042bd814304e2441452b89f9160a36340c8c33f14762bd2073c143160a039c0c88c672d31064600180f115f621f4040857b15fa17dc0a18271220a29344ca85c710ae336402580e70b8a294c50483130a922aac19f8c950e1606442c68f4d166e2cd48da84750f0249447d08a95035206841e88f2905dd06462fb8271220a294c4e488570aa2016c129830e81cf000c0788afb10fa02042bd8afd0bee050c1389105149a26542e385c514ae27e45298cab13920bc45828d8d03b251fc56e83b90322039a0ecc1890b1a15b4936904d1eaa267a073c87d0bee441452689950b8e17145298a151412215c1958329010e073c0ec85990b1a062459b8b3519d61b447d0866107aa039c1e241d990fa17dc42b91051b56294c5268a57141227246558a15132a27e42a6903b2082447c2e285c7098a12cc1e88189166e2cd4675813d0a1a07620c8c341047d050e00180410006319c0788549111a46544378f510c521cfc3374081800603c47f981430102465443780410e7e319c0c840818006050c7f9808101e22bec57e8549044e46d411f833f241a094e0ce824f960a2bfc3308b00847f000c0788afb15fa2c1457f8b0115562a3c0d58660844f000c138808101e22bec43e8afd040b17dc5828aff18ba2bd20d6c39b142106462a4888d0ee5050e0018143202e38ec70b41438102000c8389401175216a42c58ff301e22bec43e8afd0bee215c2a4888d0736050c244827107fa15442b9944f00b6294c52a833f061e37445048ddb033a1c2c6a486c91625050e00180f115f621f457e85f710ae1524446848904a502060538143000603c457d8afd010209b4138833f06822c145388aab025e4e0c58189c914a614ea040c003111a28a419f8080828f45d45824143800603c42a4888d2a761cd44ba88711fe60cc433780418de619aa001cb0900062184580802100821ca40a388050042051c0a18584828f3d6c001414396120084020800310c24c645804059917622dc1d087bd254a3bf43c889070eca2e1402c826100ae44aa001c04100422bf458488d110ae15240018afb01260a8c2298add11c202ea001c04110162bf458488d1111a152405485f710ae16fc3198003069e050c6128995117622dca208e970b8a171c27180ed06b22e1c66c874f07b2345435b88da8287008457e8b0911a222342a480a90bee215c4e28a4d11322bb41ba814280072bf4584863300420c4c468888d0a9202a42fb885701fe2714526889906ea000c5558143867e0c3402d90590aa1000e57e85f71612215c526920b11a222342a480a9113209fc4f889c50c66010440580212706291474e83431cee2bd42cc91d700061a2452f81431e7d03fe6128995117622dca2085c50b8e051c27183b0813b1c743ab404195fa2c24468888d0a9202a42fb8857008215ec07f809315f602740d68a5f0322293c4dd88990b8e0dd483141ad95fa01042bd80ff0a922c2472588d1111a02a42f2409d9612010407f8e4b0a92024c04e857b15fa234444680a90bee215c1d0936314be299452789f9160a06b46c68205252a01c45f1420590ae2bf42fb8b09111a152405488d1008215ec04e80ff1c960e849b18093160a297c52781ad036a00848ac8060836b29944fc8d8d161a01c4556419194be293c2a480ff01262c2404e8afd11a217dc42b8aec81ff03fc57e8b0911a21cbc39180410af61524010888d0bee02748588cc705462bec0c88f4d0dca0c4c0548857160a081432f8361116e51045298a4d14ae315c65589f918e63634220842681ff152457e85f71612234401080410af642c444680a910ae21bc7ac89310b7a01844798afb160a197c5298a4d14ae2724612899513f22aa42e38689098a2be4088813d10c64314a209068813b03fc815804100422bf458488d1111a152405485f710ae009c7a6809d14c2297c4e48a4f11320dd45e792c4813b01042a4888d004e3d3407f8021067e15ec57e8b0911a202a42fb8857160a06d410288bb116e0e843de900f18a608240fa81f31772027457d8671094210dc2808f730a06488c90e4205961223444468549015217dc42b886306c22c346c689f513e62724527854d24160f9c44741b59e9a0cfc60e85bd2132013c62983a118fe0d8207fc021008215ec57e8b0911a222342a480a90bee03fc0138205036a2c12102c549012615ec0108afd1612234444680a90bee)) (q (ReplayFast.packedGroup 6 0x4f142bd800301e22bec2fb885700da107c6bb83e701ce23548aa8b05120e2c0c56280cd151d01b60368b0501e738ac57a406d8d7e02d400180f115f62bf4032c8d50b1a21f42fb885700ca30b452789bb08c2153483585450b8a0f449df406591aa163443e85f710ae274c4f980650aa227245298e4720d658e2032c8d50b1a17dc4f9868913a6447c09f856d084201b4032963902da0e0449b813d0d6e235a073c58d10ae4bdc227864e817f204c59a408185ba1d84355905b0356276449e885319b23754211895113a6284c5e48c3f138a0fdc2a082ff208209e2021c0f3000603c457d887d15fa010c394872f017d010e07981d90086152407393d30af6004c00180f115f621f442b80810fce21bc2de8ac514e209141598af916062bfc64686ad14de2b72040c0f303b2010c2a480e70af6004c00180f115f621f457e85f710ae09c40d080f10fe2047404040f3800619240018723028603cc021854901ce4f4c2bd801301e22bec43e8afd0bee215c10783e70a9a08764e28ca71321083e44682710a9217dc42b89b7032622520ecc04301ce15ec0098afd0bee076463b80f305190766001849d00861524073857b002603c457d887d15fa17dc42b8143262a09c40d0c573032727ac52941438086039c088c57b00262bf42fb8c7681cf039c57e80030e6604440788afb10fa390405f411181ce1cc439680e70a9209745c140e78006407c0788afb15fa3904073839b03261c8c0d040e78006407c720827101e22bec43e8afd01ce000c3f88013203e15240a189f70e024f0c08893988343050c00180f103b206843f8883f0afe1c020ecc0031c822c120d0c003203e39041cd80f115f62bf442b8b030ee22bd440489248287050c21c843b000603c40d087f12a221c0c0cc8b828343000c00980430032407c7208875069a03c457d8afd073608840c9c88d04e221f42fb8857280233942b9848914aa0ff46ed889e8287004c0218875069a000c80f8e4104e203c457d887d15fa152467d94bb0409010e7fb8042810303c442787031b9e07da021c043000602046258b0481032bf446a880b0086004c00180f115f621f42fb88570a9244dc4748f0325da36847a6808115d232f4a008ce510960f0a08ec7031b9e4e2a088c0f10e021c0c9c58dcf033210eca9a40e78e46081205bc61715350206391839b0ae6397405b404395fa000c7fb88e9010237a458288d51abe176c2fb88570086295452b8ddb13f237dc05b886f0b5a2bd42bd8d8c816f23543858723016d02064748ff700060204394886f0b5a14aa040cafd160a23544748ff70026000c0788afb10fa02047d78ae904090206582816315ba512433985ad2caa366c610940107363394251401380260d0c040800301e22bec43e8afd239e28fc69d80bf84e2081205bd401113d004e04080030026161c0018081002602fc05b88cc817f1fec9ba8c1326d102de48f8b82808703c457d887d1dca20fcaca40138102000c0788afb10fa2bf42fb88570a92010c05b9105112a0dd43b680e7017e42dc6a5801322923b943f88764817f215c57e85f7000602042a48043016e039c0788afb10fa22543b6910506ea2c1405f8aed08da0d041528aff146a0dea073c0f115f621f444a876d190d02de9e980f1111a221c3f38729263221bc69d85bd08f60cc41598c8d0325010e2a4808115fa17dc4468a531392010c4438a4526322aaa021c5490102010c39180b7088a33e205bc5490006020402186bf15fa17dc52b89f927a615ec57c80f115f621f452689950b8a1a1c26b85030d12215c52989c90a9a0f442578515023a202c42481a10279010e57e85f70a924f4c2bd8a5713f21a1c28180810006010c582872910de465415985bc80872bf42fb8a5713f215249e9857b15f21a1c2818689000603c457d885714a627242a8887d149a26542e381110b8a15341e884af07ce010c6558a090102144408e8849028602dc57a80e70add050e53e8a730f021cbc125944d14d24504364411d939215341f38cab218a15b453980e7882a1cbc12592d6817f03c442b910515da0dd41dc821d190102060018081023a152407385bd0b1603c444680bf06620cfc1a08143025e064c1dc80412aa1050e1a0833f01ce0cc4001811d0a92162c078888d047e01040c940bf800602fc1df8081023a152407385bd08f621c439c873f047e48341ce820f0da502fe040811d0a92039c2de847b10e21ce439f80bf047d047607385bb15ea039c2dd858b010215ec00180f115f62bf42fb8857048e04740c68b05028659cc4e98191949e07620c6c5f711aa2bac6c6411d848e039c2dd81910b1602042bd800301e22bec43e8afd0bee215c2a4888d04a62c1446a8d8d13ea27cc6558a151586293cb3886d50d0a456413f856d235204740c68b3684a7202c0a18afe848f0644073858b010215ec00180f115f621f457e85f710ae1afc30b89c51392265452985c708da2c140208add03b20d5ca3e8b0083b303c457d887d113a1db4a008cb50fc218e20c8c08125d5050e1a18ff1160904f643e85f710ae23548828dab14a6293452b89c9132a27e42a8854d0b8a171c26284b31b1a010c1e8813d07f624644cb892d1362240407784990f8a091c5f640e78102050c97580e68287000c04081430af603c457d887d15fa17dc1ba819103b2) (ReplayFast.packedGroup 6 0x49ec3d885731752500443a817b14a649a4a60870b2336272450a848b2a4611dc23e858d09a64614ae940b98092007c001804301e22bec57e85f710ae15249e980650aa2016c05c8347061e06740e1824e8173000c078854927a6215c57e85f7003e01942a8805b0a9a0f9c024888d0086188400c80b8819b15249e9868715f2140c6b1856c81735a5caa8881917f213cc27c848309021ce443687b109720c32032c5490af6004c10e4049803e010c0018977009238ac39f8975003202e419e8e3d00ca262c0b191850712231c176852528be1f8413384cf00163b7c24140b9800601244ba857b0a9238ac9e9804300262b740408cb50fc202de9ea832511b1020642b8af9158a29c45818e8718f9019671e833d0e7e2364aa6851f26d5012600f8549009201943368735243101962a480491e9a004c02193c50af6000c00f897701e22bec57e9615019a01945d494010f5202dc0408adc816f500443e85f710ae2b841728e130ec233644a0841f140a27144b0896916262a447d0855120ba41fc513408180ca012400180f10a920cf471e8081118e55340ae8dcf08250206024800301e215246e7804900060cf4461917f09e2007c1a780650af625dc1788043002603c457d8afd010209ac01580b700b651ec99194af107102dea008ba92c2a15247a6887d0bee215c4468551158627144e589e314a6302c5e485c7113a09647d08113070902060248003067a230c8bf84f102c60e8400f8065280215ec4bb804301e22bec43e8afd0bee22341b38935016e072400f80430026020418740b781e2215c2a4888d00b6014c561810714a637fcae740658092000c00f89770086004c0788549196a1f8446383a102c6236427b80650f2a1dac1418dcf1dd2461c040c34905a5019665a84f109ee1f8446389770ece519c14083668093000c00f89770086004c0788afb1936366c56e8049196a1f840598e31118e0e847a280e7151e2c0443e885710d2075ca46867e8093007c0018d9b0f3a326c56e89771016010c00980f115f621f457e85f710ae15240249615175250043d482e500ca21a449f8cd901f21e8c52989c5129e25e4509889d0aa20df404080b71521020643482e503ae0cdc1e48d8f0dea0c6c1d183a509ce02e4167821880cb2d6c54e86fd162901260218b010e6a007c0018d9b0f3a326c56e8977002603c457d887d15fa17dc42b80e705ca21a4024819d0dbe0f9ca708dd4809302cc42b8065151e012457a406590d20b944a88fbd1605012638b81d7042e0044538401f955602040328013000603c42a4888d003e19b464d89750b5a08ca00fc0cd01de0204032800301e22bec57e888d110e012400f80b50b5a2c14a8280e701e604461998a8e81e721f42fb885701e63a740a6854515ea2a3c5d085990a2224e4088854d0aa20fa45ce8181170504460eb82dd138a30b45ca89f30cca47b4347814b02d903ce16e887d0bee215c5298a55139224fc6ed86b50d6e2bd4547859923ae0b2c5ce8550803f01244468887019a03bc0408013000603c457d8afd08962b1416e801f01e6294a00fc549276a21f42fb88571d3a225457a8b0514e229143b687870a221c4c49488ff1396067400f89ad20ea1b82024c88d110e0334077808100ca010c009800301e22bec43e8afd0bee215c136833100920d341008ac505ba03cc5298e9d112a29c449488ff160a1e1c00f40f395fa17dc2a48a46809303c457d887d160a500c097804881df010c580886901cf004c562408181de039c0328013000603c457d8afd01e603340888aff10fa17dc42b86ab024e294c2368ad716320b740404127939224fc16e81d48223044474780648223033403280e701de03cc57f8013000603c457d8afd0bee215c58286ab10fa23543c08661052a49a2079c043000603c457d887d15fa17dc0798b5b16ce0bf42368c5d0f02294c58a8a091d1e1c6c9c28a9c81e7000c00980f115f621f457e85f710d22b4456b88d518ba198456381ab1d1e2a2a077c00300ca010c073885715fa17dc0798013022203bc56288691601044664d8e2e81e703c457d887d175232d43f0862d1c62049c38788c70572549c3b6876b113a122c49d40ef800603c457d887d15fa17dc42b892919b22714077861715fd03be0798a7081cf01942b380430026000c0788afb10fa2bf42fb8aa715725a6455b886900da2af464d897524de2ab4040c59928f901b6434887d0bee215c46a846d18ba1e04386866114a629545279269234a061c50a8ddb2c820ba41f783f7000a236c26c81db13722e1c3df863509325302032c0430026000c0788afb10fa2bf42fb8857111a15ec9e28111016a01b4040880b11aa039c2c68065154e2ae4b4c8ab708da1e0418f870d14a6295452694c11956031cb20831509be150448240658b1a235443e85f710ae01945298a4d14ae2724655899513f2154488d903b223e17142e38d8b0d120f3c09e813f127e51fc7b080ee827b16342b6903b1eaa089a032c8d508da2d6c227806481cf4f145658ab10e56062466d408195f20444582806d0026010c2bd800301e22bec43e8afd0bee215c07380810f562c02040d3c51602163457a8e79151e2bfc0408ac4823b1634040c3330101039e55c8ab71c562794556406d95f201b4066c043160101b65558afd0b1a044405a80130086))) (q (q (ReplayFast.packedGroup 6 0x235429d8a53142a00140068567003e010c00991ab28620094589882b152100160028afd11aa00342b38049003e010c009800301e22bec42b85a918b62c045628a8f004a21a438a81d715fe3f6c39c8019098e014c20a839b16061bdc50a85c080a740442b1400580a602d4006806f0b52007c62d801915fa000c00285670092010c00980f115f62c04562802515fe1ce413684c708622f740409185060a101c36f40818a920db4b35847280df014c05a801f000a000c57e88d5001a012402180f115f621f42a48b0115ea08140a3818d06ea2e0c239966b2985014e0298a7080db3c145c1406589164622029c01f000a000c00685670092010c00980f115f62bf45808ac5004a2bfc7ed8e0115ea051c014818d17060dd47328263005b183c1b840258d5601b2002cafd11aa012400f82f1000603c457d887d0bee215c56e80050b32166c01287810f121e1c538802d2b2a3f6c57a402d94a629344e489950b8a171c83f80ed11c623e448b899b00de10942aa4025800a2bf42cd8a71000603c457d8add10fa2bf42fb85490daa29344ca85c701d603b483f8a5713f229546ed8a531392235442b94c1000a166c2cc800d003e0bc497c870b00a60194012802d21ca1a2c412829f20d1019642b85f711aa014c257850f0aaa349c412806f053e2454482405389ae138c6934025803e003497c870b0692000c0788afb10fa2bf42a486d514aa288c52989c911aa0bc402185f710ae01942aa806f1222245c489890111c60b1c1be8e61004a02c458a402d800a2bf446a800301e22bec42b887d2982135c2878add0bee152436a8a4d132a171c07580ed20fe166c01688f51df626c475b91a507a212643e28f64805b000c0788afb10fa2bf42a486d514a6282435f89c911aa0034024801f05e2010c2fb885706fa00b4488806f0aaa0f4412782750346398446f8485136a1d1c24c402d9d6e469436483d10346235a002cadd15fa23540068049003e0bc400180f115f621f42fb88570a92001405a92f9005a1c2c6c68687098a143c02986d52982294c52a8a4d1412272451189950aa215342e3907f07a203b4075806f00ca244448b8eb711ae238c0d186c880a72bf42fb88d51b1a007c1a4878115ea00968578afe800b2b7457e88d5001a0124021800301e22bec43e85f710ae00b46c68687098a143c0298a5314aa29344e48a23132a15342e285c720fe0f4407680eb00ca1e0404084850e8e12644dc80050049020643e85f7149a26542e380ed0b8a215c52989c90a9a0f4483f8081173223d435889b11eca1262040c87d0bee29344ca85c701da171442b8a53139215341e8837d000a26e424c8d132611001635f85f710fa29344ca85c510ae294c4e4854d07a200140d1824e80cb0f441fd8919132e26744d88901004a12643e282430f122bca029cafd0a1e140c56e88d5001a012400f80430026000c0788afb10fa17dc42b8b01112a17f4aca90c9158a2bd440b8811174220ac17285a90e724e8400c80b3151e121c20a8250805b21f442b89f513e6272452789bb0a9a225477295950b8a0f9c3b6848b0fd100360248afd160a235457c854900a64f4c42b8afd000603c457d887d0026010c024800d160a2b749e2802d00ca2bfc04b848d05ca0c7c53f4065803e0d1c02980130086070c2ba402d8a92014c9e9802d15fa000c0788afb0026010c024857b001a2c1456e93c500ca020439c82ab0cf2158a029c02d10ae2bf400180f115f621f40098043003e01242bd93c50bee0d242dd90af2b2a2be45298a570b1a272465589f900a500b657e8043009215ec0168b0480cb21f442b809700ca29fc2468b5a812f215c568848d14d90196172831f14fa2a6c23c8812801b0124582800d00922234443857b00862bf4016c5f7171a2be2006c049111a007c0018887069e15ec178801301e22bec43e8afd0bee215c2a4800d005a3f6c9e980650a9a242c4e98cab149e27d47238b2f0fc500b6024839b111a221c0098043278a15ec00f800301e22bec43e8afd0bee215c2b98a5314ae27246558a1513f22c1401685bb069249ec132858d00a7447c2a88689010e016c0b380d8805b21f42fb885705b615ca006c0970092223400f8003110e004c2bd80f115f62bf42fb88570a92373c00680e727a602bc01685510a9a016c1f3830d228a0c448bb802b04b60a443b3924d01ca542c85e402d8092004c00180f115f62bf44e289c9194e294c05f846d160900362a4800301e2007c6e78097009222344438013008615ec3108afb15fa3f6c39c82ab1d5e02bc9ff8763005a0f7490a8053001a00e495f40978092223400f8003110e004c021857b01e22bec57e85490172373c3fc87f7007a0ef404b8fdb0e720aac05786db06da0f7c0414097800602e43fc87f7007a0ef42a480f1003e373c024888d110e004c2bd8afb15fa039c057898b06d6025c3fa40af8a9221f42fb885706ea064c44c4097812e59ac0b280af29a5039e2a4800301e2007c6e780490086004c57d8afd0b762c141a4927b1486016c073858d15962cdc59a818900d9039e024888d003e000c443834f0af60bc40788afb10fa2bf42fb88570a9215444e48a531c8e1b54882854525fd02e63de8049111a007c00188870026010c9e2857b01e22bec43e85490c422bf42fb88572d2e02e42dd8fdb0692) (ReplayFast.packedGroup 6 0x294c882837515fe2bd4b058c8e80632bec2f68005111a1524001800901522c2442b89c9195615442a6803109a21b041fa878d00be01a449f8ac705ce2e62037d2fd05a501762f688570a924aa4a6f8a5314122724655854d006213441f783f707ea017c0348a91144e2c52029d61510ae500457a8aff13fa30dc5b240438eca4a4441c402582ea027c06e401f95fe45c4581401380262bfc5558043003e465401280050fd501261fa871d1d99010e009800500060024584867d0a92223402180490546078c6634049800a2bd457d85ed0086009400980050006002458488570a920124ab4859d14d629a41918b0480932bec2f68043004a004c002888d0a92000c00480a9161201242f68ab71bfa2af2024c8570a9222342eb869f1bfa294c53e89c91a45010e00f801300060024584888d21625372012c01f2da2000a00fc0050a92000c0048b090086007c0248a8d0b4e009457d80930e5234ec3ef8f31069a17442a1935a8093000c00f880b1556004c002888d0a9200240548b0910ae16e4a3a8e1901265034b0a8b0115fe2bec35585ed049a226457a8a5307ea0bda00fcaab002600144468549000600245848857160a01242dc80c91c9a014c1518afb0d3e007c526834b184a43bc10695ee80a7001400180131556012406485b9111a152400480a916122b741aa85310696297c8778ed901260832024c003001215245828b090896014c04982a315ba49bc97e853112f2297c02e8865062e2e3c02492e280bb2b44536878100d64052029c005111a152400180091612215c57d869f0bda294c4e48d4480931ef40e7806280872aac0218013000a22342a48003001202a4584885700920324582900f1c9a181a024c003008616e4009800500122c24a3a8e190a35010e00980050a92000c0048b090086009457d80930546040456e8aab069a01744384043802600140018009161215242d38a8d008617b457d82a302022b7411b953e8087000c0048b051612215c32f8a53141200149004013800a000c33e81e30092004c57d85ed000a22342a48003001202a458488571c9a01bc02180530cda162c2dc80810c861b144e98cab149e26ec530910503e2380a040c0530e6a000c43883310cda16e42a480050092004c57d806f00860024726888d01522c245588acb161a2a5459b8a7705ba075c40681b112aa14a43dc40538092004c57d806f00a62be2037c00300122c24207802480a701bc0248013000a1524021805280df0014a2e8af880a72c140028afb000600245848b011ba62bd2024c0030012012439180530e6a004c57d800516122c14036caf515f22f445804053800a08940014049800a000c33e81e3000625641899159002618a4555800300123d6c57d85ed111a1524001800901522c240248a7115f2190c6b980ff138901260028549111a0d3c3374013800a1524001809305461c8c56e80132a4e01244ac8053135e12941f38a8f15560b7c538877915f1014e001854901261c8c6ec4049800600142a4809300261c8c6ec80438e46282a013c0091bb246547264013800615241518add012600140048b090026465469d80270f7a012472740278e464e347b9821f0c95004e2a482a30006549c56e800501ee024c0048b090736004c52f94430755004e42b8549111a293c2988ec2800b22342a48003001202a458485b5000a28ec3368061236a004c9e7802715f6024c151853d15ba393402186570093297c2988aaa80871ef4807938d022a087c4c74027911a000c2da8009000a19b42a4801300c246d45828b09279e39e439c88570b7e17b401280272a56380c6e3876d00da2c0a013c857000600244468549000a1ce42da866d00c2004c2f68e79155628ec1988a53139225bc01382dd14e25a9403581bc804f000c00485b5000a19b42a48061236a2b12012caab14e217b4006caf91ae22b12002c003227a000c0128009000a2b745848857279e009c006800110ca2184580872f100a2b12006c003004a2234004800d1611009e0018549111a00242da8013155500964468549000600242da8013155622342a48003001216d400980052a4e2c249e78add06aa49ec5388b0505be01ac001800916124f3c44685490152537457f835d0f02112c8514005800600244468549000a44f42da8013160a000c0048b09279e15241518afb0bda223405488570cbe2934612899515f2190c431912109da045c2e285c707421ef424580e10ec60db4a728d84803f215c57c8e4d15fe190c09c8a8e8027316c013400592ea2234001800916120014006c73329b900164468549000600140048b09001a3d1c2da80090e5e10d44028d930a7e3e2c1a692390196477a006c88d0a92000c002800d0e5e10d44028d9318ea1c141a687f3014247aa006cb051602000c0049126800b16d40048c5b12ea009a001c00300922c12001c00d0092007c021800301e22bec43e8afd11aa001400986f90409004e0068003004a001457e88d50092007c021801301e22bec43e8549111a081415580531706002c0df90ad005250748a583490615014e5c1826314061d9415f81fc804b001457e8049008600940a38b64804b01241cd800515fa2354006801f0086004c00180f115f621f42fb88570ee214ec52a8ddb2782009458a8c5d124a2d6c41591a8804b2bf400180f115f6)) (q (ReplayFast.packedGroup 6 0x2bfc5478031068606ba018d4750699009e00180091612004c002888d0a92215c012803121621cc4139905710de4f3c55585a70fbe3cc42e88027082a4d6c2a18590806300940018009000a22342a480a901262bec2f6803106820d2ca068ac515562bd457f804316020b74a3e4031800600245848013000a00c43a08af515fe2c0443b9277199500c6001800916124f3c0094025800600245848013119e0014446834712ee40ac4398b1916be4f242d392772c7d004e00981df000a000c00980c9006e2bfc2f68031000a22342a48003001202a457a8b05008637f2009caf900622c14009803b067e00dc01880050006152402e83a104120cac043805315f6024c15188e103e62bfc0128af519ca2c0c52187810b1e1ab422b40538006002458488630062001442b888d0c86014c2c5858f16264dfc09c835d1521014e00180091612449402989d280bb00dc57f800300122c24431803b0a921e0402e8afb0546238401b8005006233942a480930076004c001802500bd01760e29120804b007419f800900ba05cc2dc802480bf004c19f8031111a1524001800901522c2480788b914be4774581405d84362ee40f98208807700dc0098549000600ec02e85b9069221d4385805f012643bc562888d0a92000c00480a905462b7497e8af91c9a00145848aff10ae1e0457a8a8f07ea163c94d80230fda18042ff806306fa23d44808e450c9a0742031c6950baa19340d48ba280bf2be457d85ed00060024002888d0a9202a4352405d8076000c0048037000a22342a480a92ada017457d85ed0d4a0d8202ec003001200dc44685490152215c15192fd00ba07ec0c7405d8a920a8c56e80052ada00ec00180091c9a00dc44680a91612215c57f8a7115ea2be43c0871907ea008c02e865714c2297c65d8a4f104d017601b8aff000a2bd438c878115f215241518add012600c44468003001202a458487bd0f9e01741dd8a8e80bb1cc4031849f07c100ee0188b04806f00c45828013000a017401d87230a9252ec5c18af90006002402e8e4d000a004c01d95530a92223401880d1016602a45848857006e2bec15180f715ba4bf48078e4f158a298452f82e512f6293c49f929d2d42209c35d86b9012a235a01bc00300ba0014009803b2aa655b439180368077004c00285490062034400180091612024c8d48afb00762c14064878f158e2b4c5e88aca80bb001400985490062000c0048b0900ba554c58280c9012601b457d405d80260cfc8e78031160a15240498afb00260cfc002921f000600245848b8300d9014e0098c2d149e18ba01dc0050076010e0b78a70807715240498afb0bda22340098005006203441788003001202a45848857151e29c457a8ac516023ddc58280110232031201bc003001239342a48013000a52ec446803101a202a458485ed2386195c3de839b1bc207dc15e82b71cb24bf41d44031802622342a48003001202a458480fb01262bec2f680310cda1cd42c585a71ba24f6c8e186570f7a1bc482386432d820cea018c0370006004c94f897701f6152401885a700760bec19f839d181e06ec027403b8006002400980fb0b4e4f6c2c5854901262bec2f6929f12ee00145848857111a014c02e876d00be010c01d806e808700ac455403b92ee15240548b09230a0f2c141825b28f60b5c02d883525961ef44e28c250cad00c601b80050026000c4bb80fb2c2a4a7c42b8c670062149c290803d027601a401d8a09008602040748ba915fe348457a4081800600245848549002603ec0498afb18ce00c429380370a4200f409d886f00d2215c01d8a0900864aa4526897b13921974418940d10e60cc42f6929f12ee001444680a915ba4bf457a809705ca02045d49268812f215c5688a6d15162b4c1c6850b19c502061728319010e14fc22a85888087004c00180fb001250342a4809315f617b494f8977000a2234054940101d22b7457a804314be29c457f8ac50b3a2632021c00300124bf400980fb281a22342a480a9161231641d58013000603ec0048b0900861f6c5804043a8021d1c01d880b120a239451587dd0026000c07d8009281a15240498afb0bda4a7c002888d015229c457f8ac515ea1aac2ce80c68077004c00180fb001250342a4809315f617b494f8977111a02a4584885714a6298495491050ae60dd413f93cd15ba4bf45808aff07560dfc62c878b0fb62e8a018c0370062004c00180fb0012319c2a4809315f617b494f8977000a2c2401d956d00a601743b680428063004c00180fb0012319ca06886f0a92024c57d929f12ee001444680a916121ef4416803b2ada195c02e803114c100ee01d80390cba1a9c0a9853f2a5900ee01e8659144900de0028013000625dc07d96150a92024c57d85ed253e223400480a91612215c01b803b0f7a4c0415f82c10ae608245298a4d281a285461288b709da18b4a9185a71bb220b4512403b8a92004c00180fb01262bec2f6929f000a223400480a91612215c04085a718ce2e0c01b803b001602ac21f8589129218b40f04081806e00ec0018013253e25dc2a48069067e46ec056804e80d300140018013253e55b40018009002603ec002854901262bec2f6929f1612215c57f8af507ea15344e28ca705f1017e0018009002603ec9ed800512ee58542a4809315f64a7c2c5886d0062) (ReplayFast.packedGroup 6 0xcb48f7911081632e0c1319536815f187c08440ab9cca47340ae8129000d02a627f92530ced029e0ae88b4814346142058e330dc1026e24b8097906e0dca040c36b06e60e440ac406f85760afc87e836b106e0cba036caf700062c1a034c7690eca494c27c91ea80c74f5420c405f80320ac202ec88d008a00cc12a40538d66558a024c87913ea294c5308e470d0e225444c8ae5096e4bfa021ce4b014e504201bc48f0bd61712006c031006e003201dd061211500de001933515ed00c6018803515f500c601b8b0910f20004446957100062bdc01885a325d62be42bd85b314e2162c57a8b0115fa0bc497b8bc10eb256ec65689d3195605a408d8a61185500de0018af70062168c9758af9000215ec2d98af5001a2c0457e885905e203c457d887d25ee00ec4e98aff02361cd456e88710ab62b141a682dd05b24424581403195ea00340018af71602000457e885900622a3c01b80f10cda2bec4398aff10fa0cc40d580430efa28145078ca7187e4bdc5258af919362b72021c66d15fe32d4316853500772c043558af925d6107c2c9905b1c262b1416f804115b900de0188a8f15ea00344058b0100022bf442c888d161255c443c803515f64bc431980370e8e009457c859325ee2f04add89d313ae32ac0a08a4f13762f4c4fa814d11321b9ca8f8504806f000457e8b01151e1c5c0018af716061acc64e403580063f72018cc8b001b2c040008afd10b222341388b05001a2c240788afb25e221f401a803115fe093c23686ab0f021c348d281ab14aa29345478ddb132a00dc57a8511124a35341f983eb188a1f2c3e480e2806f2bec43e888d15fa4bc442c91b5158a0b744349268806b000c57b8afd0b62168c57a857b193e2be2018c88d00022bf40068b0901e24bc457d8b0504e22c040018af7004a15ec57c8c9f15ea1e942048739178e37ac08694d8804b000c04d400d960a22340018af71602000457e94dd18362bd46b7905480032164178888d00122c2400285af160221840068025279e2c14a6e874b00022b7429b8afb04722c0c0178c1b0a6a514a017c861111a2f4c50a8a630b82226a012c00d00122c2458080050b5e19f440584e5232a44f457f88731ed62a3c57a961506620044355886110b214d429b908b15f22bec321841f0b2e0aa4449863b22f2292c58189d7140a2b741318bd30c1900360048b0916022184002887910b22b140068a8f0666009440584e5227a2bfcb0a86ab04260e0464c889115b50096562800d151e0ccc58081d705ba00245848861000a21e442c82f1111a4f3ca6e8f770002207456e83a10a6e2bec012810d2116009e1318e65105e097a006cac505ba00142d78009161221644468c8b29ba0034853802596064f3c580802f1ebd004e60a863a801b1cec0dc400595ee000e446854910ae000c0048b0901520014006802728022bd457f8b030d5a0fd40128a8f006e012438e8aab141a2f244768a550026024c580815710c200c2009c00300122c240098027004a00dc5558aff10ae0034581800515ea50045478049141a23b42848c6b279d00c613d855505ea2272012c00300122c24009800515ea009c57f83f5001a2c0c35693cf280222342a480a910ae0404012820302ae2aac0218d4513fa272c4e48b011792294c85886cf08be22741798dd4804f000c0048b09002600ec006800300122c240098005111a15240548857279e2bd45818af91eb619b439a858f0b7221c45388331004e03ec555806b00622a3c1a689af00220c4c0e784a503e60f9c5f485c3018230141e683db138a272c4e7808f1ee63094653899511d624ac3de841b19ce00d41a782a315f6055c32192d10b8a171c1d8848f021e0a748278210806b000c0048b0900264f3c4468857000a2bd40068b0315f23d6c33685b914e2009c07d8aab0e6a00c44d784a507ce170c4e78c3f15ba549c16f82e28063000c0048b0900264f3c33685b914e2223442b800515ea00345818af91eb6009c07d8aab00d61cd443883310b1e15248ac8ac505ba02440908bbf194e549c1518030804f163c2a4809316022bec0ab841f0732190c6ba871700d6047c547400d800a000c0098035253e014cab6802700122c2400691b10a9203dc57d85ed10ae4f3c57a8af91602241c321841f07ce35da029c0270026000c0048b090077169c33693ce806b009c00180091612004c01a8735279d00d60138013001a0a642a4800501ee2bec2f6800310ae21bc36d86dd0b1616e42d383e728c615344e28ca7210a00c60048b0922b20be2006c549000a009c07b8afb0bda000c0048b090026473c61085b90b4e00c49e78aab007629c401a800c80771c8c1a689af03e6042a018c0130006002458480fb279d009e0138031006f000c009929f00122c244678005111a1524054867d10ae4f3c57a8aff151e29c402180fb07ea1c7400880931602055c43086ab1c1e27f46ea9275033a1e2c4d482fb221e448c56286e3138100c6013800300122c2400988cf000a22342a480a910ae2c140189615006e02d45558af515fe2a3c58092770d5606ac4308af9180e281466c82dd1ff100de555800300122c240028027111a215c00988cf160a00c42a4809315f6173c33e87eb162655a453e806b2596271465391db03c60852018cd3b004e000c0048b09002600142a493cf15ea)))) (q (q (q (ReplayFast.packedGroup 6 0x1c457f406f80de201a040c04b0eda1baca0040718d7e012c2d7888d15f62c244398c6710de0cc41a08aab0e162a3c00081ab189e221c582853515f21e047ad864307da0dd4845807116061bac73294c329ca183a038d0dd2bb1015609a8b0680830ee46258040809701b4446804515fa2bdc02580810c3200cc446804505aa23bc02880cd05462bec2a385e3013e015458480cb1e0e4f6c45b8b0115822be42bc8071036a018455b409f8102012c44680450546020c04f83b9118e19ac053954c813f034458440838546373a040c2a3009622340228033019a2bec05480810106373c04f80b1116202fc4638b0901963c1c00c8afd15ee3ddc07140bf819a014400c888d008a0a8c0198afb07420ee458480cb1e0e4f6c44188bb14c2272406f8f7501ca2bda058c88d008a00cc1518afb1e9a02fc1d083b901622c240658f0701ce004c80c93e4817f00cc066888d008a014415188c71612032c78393db017e03a419483432032095a074c0cd092207e205fcafb01ce220c7a68f15116e021c530832b065e32ac1a181cf2ce6095c1378b00813f0a8c0258dcf01060204054888d008a03343de806f03f2027c0588329068633e2058c88d008a3d3401982a315f6151c1d083b91612032c783884701ce29840098cab27ca59cc81b94fb0af22c0204fc2a3013e01be1da806e813f033404088b10032012c446804527a61ef41518dcf0106014457d854703f2027c1d083b70772389401e8b0901963c1c2798847090629841f389c90e9a3f9c57b409f865e0a8c03780cd010222c400c8083009600cc89a91cd06da2ec402b858307fe19ac9294083810202a4151804b111a011457d8dcf01620e3c58480cb0ce2220c04f89ef27a6020c3de80e9111a011404082a30096373c058838f0ce202a4584809f13de020c066832f0dfe0abc0758bb10992133496b4083a5161c0466a842f0106015c1b68165072205fa04fc88d008a3d341518dcf00a200cc0668afb115a032c783867101ce03b40779279013e0d0c05f8bfe813f027c19540ef9f522bf2076c863110627d44f88cab184a082a073cb3b16662cd458f86cd161a271c30b40b18546012c040888d008a2bec1d083b7076a0ee42388bf71612032c3f98f4d0e02105457c801380264482040c0a90546012c446804500a200cc0668afb01021cbc6e7801d055e02c41a180ed076e0ed41dc803d1612032c33887f3013e039c311813102e103b6157832901d61bec07340b1809602a404082af111a01143978f4d054601440668afb0b7a085443980b1226e2c24065888301d6039c3de86fb225a3c52075cead0c45039e5d88bb317be1d8a058c2a3111a011457d83a1076e0ed41dc8321007a2c240658f070fe644843848a61082a32aca36409f9e9a015c1f183e50162027c166936f064e1d8c0fa879f0a6502c60438883042a44d49578f1502be1ef41b68bb30ec5020601980a9019a0a8c025888d008a014457d8dcf010244441a182af01ce0e841dc8b090196220c9b18a611392037c0588b0481cf0cbc87d81f9172209848a940818546012c6e78033015203343a2888d008a015c1f183df01ce02041a1886d26824abc24082af0072199a073c2a30096373c02b80a9006603341db881b255d020606682a301020ca413081f881bb178c57e40b18a8e2bdc57f8af90af22bf2054c88d008a0a8c2af404b80961bbc0548faf00a902a602580510e421612025c567111a011401980cd05462bec2a380e7088a037405488ef05aa2ea402a8b0901962bf43198b8303022bdc2f18b0110c222dc5308a5f142a24fc4dd85c70b8a012c57f871b1906137c1ea8f348153039c2d480dd111a01140288033019a0a8c054803301622e0c13191f926ee0f0403780d3100d02a63d08bb3039a2e0c29f82632c8e39949bb82a5064e10c42c480a90eed0336151806d111a01140a490b101a60abc06640e780a21612069c2af00a903362a38afb1612220c446803300a2032c022862501a61afc3a583f10e76162c6e78f070ce24f6cabd80e715ee29944fc8a5f1376298465589c90b1607a457d88830bc62c142e385c50a9a1a1c0da80e109160f9c2818e790fa60334235850081cf220c019957b14be26ec5308cab13922234022854716aa2ad45a88b53164606dc5998fbd006e111473c856d272e0b843a684211231034e446804515fa151c57b8b0915f618cc019839b019601444418b0110c222dc5308a6513f22c14073858501a5039e58488610bc618cc1a08e79236a1d0c6c9858b0d122be4862857914f903460018b0700660e6c065804515f6152444180d113de1cbc06e8f0727a6039c1a0934b01d3021c78a8af881cf000c58380330736011400c80e595fa038e57c85e30a924f4c2a3886309da298453289c9195627e42a683e701990376397880481a315240018b0701a200cc1cd80cb008a2842069c003160e00cc1cd8051069e01142a4854715f6220c7838f4d06a63c5443184ed14c2297c2f78a09139232ac4dd902f07fa18ec2f181b50ad2185c2e385c507de3d8c55640d180a200cc3918be7008e16146e7810a8197223402286408193164c389822a805b00cc1cd88ef00fe22a43b680d3005a0daa02ac03300a9031e8588792818b0e6c58494a709da2be2060ca631bb62984504889f211d02fe2f18af68173) (ReplayFast.packedGroup 6 0x2c5d98b9117061e640a4812b007a0a8c075946b06e21d7400b865116020e843b68aff155619ec5474017854600b41d08afb0a8e2b145848e4d1e0e220c3f28641117600e452f8041004e2aac16e8b01297e005a020d27f088500f6457938b06dd00e61e68b0915f6151c5628f070072005c16e8fdf155e2ac455a8ab90af22af201cc027082a10bc7a680e70c76275c3238af6802f3c1c57d8b0911062b1443280170bca4f4c2258a61139225ec65580df15f200ec2b88cad17b1009e84f87008017002c5d98b91298604ac157400b800e0a8c13183c11145001e184800b211614dc01380070a6a2c1c2bd853715f621f4005908b239a399409480e106ea02ac01c87bd005a46144648b091c9a296452f8a4f1376010403285cc800f002c84591cd0a6e3994094800702a201c405585af014a1a840139185099612fc8c44027a39a3994094802680770c6c9358af88073002c9ce402bad9a15c2005d08b00160da429b85390c1e00a42db815b005a00eca8887770fca32d4184809a80170e840168ac50a6e2bec01c908b04c6530c29a8071011a097c8c491f9281254dc01584c1097e1ef45f5803d17ba05544178b091c9a012c01988831e0e445c40388c1060e29844bd800b00d2073c55582dd02220c5a005c53500162fc40f38731087a08ecb2385b11a31023684594c317661db41ba853504c6002c01c853715f60e846c2808d012e2f743fb8777196a026ea7282ab05b220fa04bcb070af621f40168b091c9a55c4830869514be02fc43d408da116530c5d980391b0a0494417853700e2098c005802d00121f94253951118021e5c02594e5183614b2038c26322de0f02037cb0700b3003455540398a6e2bec0288b0710fa14e41d0802d211614d43a994c306ea46141c585cb0f7a2fac160803b007205541de8b091c9a4b445308a5f142a293c4dd804107824624050848b098212fc02595710af617142f38d79024639fc3c08b550faa110c27e85b128f211fa025c5af0d410106583876d1d521e6c44388811cfd00ee5d390f8805b012c29b804b211600ec01680410772002402580af011a01c402c806f012e32043c1812b000d025e09b839e80df00b41dc820900de314a038ce6504c6300a01dc02d077200ec03880970eb639948e68263174e04a49d78c53004f36140134097a116012a038c04b211600b402083b900b201c41978fb31cea44ac0948783000d01c601680410772012c0379211068601c429a80ac80e35a5c0b0935280df066404b8e7480b300b400483b9009639240f98535260e396c335403b8772002402588c70cd6034c18485350ff6553472d8e49225100b6025908b00762c1c0658033008a2bec5848883009602bc01690ab0a6a027c3d2805904c6028c037895680b32c1c019873d161100b6025803b160e02bc06580510066011457d802d018e14d48588059160a00cc6728f3b01610166025803b160e00b4063805900661cbc64287a7076a08b404d94fc805b0164025802d0a6a0d047b381d2805b00ec0228b0915f62bf4319802d160101a6b238f2f1a860732016c05900762c1c065805100662bec584888310c201a452f802d140e3cbcb238aff151e2c1419c8aaa805b297c50f804b015e0144454802d0f421dea034d06129d900b65d4804b015e00cc45483c70059016601d8b07019600cc0228afb1612220c02581cf03e606640f290ab0a6a4f6c02c806700e241840348a5f176626ec73294c3064e0c8407085cd09161dac3de8b01034a2bfa038d2a100cf2c1c019871b0f5e2d6c38a8a9a80b300ec0258b07015e4c4201dc071111a2c2402c94dd00b2019c038804b06260d3c01d8ca10a6a029a05fca4f137602fa053d401111a2c24a438afb110615ec0538a5f149e26ec05f8123018102fe2f38e6d015301cc2e240a78af64f6ca00888d1612521c57d8883116e22ec341860b0742179c90580a714a6021c65580a9067e1a7416283010b26167c53b40a995f62c2444193db116e0034b5f40a78af64f6ca00888d1612521c441831318a64c0c0608a4d184a22dc06286828077223402580a70b4a01640539303009622340338b09290e01c457d88830eda03045268c250a6a012c4468b09290e4f6c2bd803a814f012c19f80a70f2a461414d40a780961d4ca9b93770136314a02cc071111a012c02c810d0b4a422c05381bf1edd016644680671612521c0388afb0096016460d915923522bf402a8b6716ca296c58a4055911a2c24a4380bf00aa02a205fc88d1612521c57d8afd0c662184ac3889a80b3019c038804b017e016457e40bf8e6a28f42d8934104790166025873500e201642d18c95015300c4555405980961cd402c833f2672422a02cc07127b62c2457d8633111a019ca43803100961cd425e8afb11062ae402c8c15055901c6054807081031c8c407407195f62c24033808100e24c0c446948701822934189834f017e15ec57e80c59106179c7ad80fe818339b457e40bf8a6a012a058c2d501820312038c04b067e3d9c623888880cf01c40338aff0153012c04fc7231836203a033c88d0002027c555804b0b5e1d2c3368c1b2352221c57d8b09067e196c053908b26b214d41538067039e190c88040679676012c32d833f211614d40e98b371672066403393af0159029e025810d0ea6422c0348726813f)) (q (ReplayFast.packedGroup 6 0x2c0416e886900e22db48048aa080e3151c30240698a6a01a2012c535004a01a61f8806c804b09b40128535005a0d34028806c807713546dc9430804b00ec0128b0700d21eb426688a2807700ec014803900d338042d695050a6a151c00b800711de00b456280330b422c1201dc5ad2a0a14d42a386bf007200cc0288c4d160a1b6c00388ef005a2b143028f8680730094583401f80022aaa00bc0710076005c3b68039003e1c8c0168c1b060e101429a841d135e21740fb40398072005c3b68007280222945834039800e005c01c9401160e1db400f8bb10c3a228a032c097160900e600b876d007601c400f8c1b0e460c1c36e8405051e071c29a841c802f005c391801f007601c460d85352772388c252401780d200e400b8641005a2b1401c80171612219400f8065214d02166498c9080cb021400388ef007600e4019943b160e019444a8a530e5201a401d943b00e2007c00388ef005a2b141a68aab15fe312416e804715f9021601c8729003e16cc437406580d200e40199354807301a401d8071003e001c477802d158a0e6c04d8085013e01fc57d8f3300722bf457c8ce5078601942c9886b013a14445188a37109632ac4fc85e9251a42d42b885410d1a02548458181172d019667283c3013a3524032409f803e14dc57d808500d22c1c01d943b0136001c477802d158a2be4060886b14a62aac16e95c9127d026e034809b1f5e529a04dc071003e3ccc6728007007623bc016809b1589027604e8abc81372aac04d809d96da19a45af809d1541026e16e8b0315fe2a3c8678af880d300b40048007003e313c052803b00e201a460d8723044a26bc45784a5080a422c42e841d0dd20f2a034c01f0a6a026c3858068813b1ab456d406980d200b4562800916122194003801f189e0e6c0528045007623bc443856115562c0c57f866314bd026e940801e812f2a3c8748b028077007c0038051160e025c01d90a6812f1db4a008723185d00ee0168ac5012e0024584886500e2007c28b80b300a2313c4438007073616bc58382f111de0d3c04d8f7b14c2297c4bd8a4f1376027c05085f10be6021404e8723213214e46178f7f0db2073c36f803b081621143db889704d60e1204ec00700a2007c04b8c4f110e0024584802d158a2194477809b1ef6298c6ed8b070736297c4dd80a10be617c452782f100e20d3c5818aff013a264a050c0a9252d027e0038051003e025c627888700122c240168ac510ca23bc04d8f7b14c6376c52f8a4f00e20e6c58382f1069e306c8668117112e17c42f9809d951e2c1477f83628137025c0048b090c86021457c4097803e2bf4853801f00a2025c583802d2ae21f547998ac5161221940388517000e23bc319809b1ef6051452f9401017d025e038802d003e145c0288b0701e22bec00b888715fa025c29a809b8bce001c1cd857b10122bd45818b0514e2167c164409795fa014400b8887000e03c457d8b07005a01c400f851711de2b1460d8b3f280215ec05f89d301e902369468a70810b14d400f4071803e14d40384083930e1a1a038c01f0e623ccc3f740698a6e007a023caf919564a3449f86ad150100e63168832803f00b45628af700062c1c022805100723ebc2ed862d003e052447488a706ea011c55a85d31665011e0018b0700a20a8c57d802d0bc631da00fc03915ee000c58385db0c5a01147d789310106136c003803300a20a8c57d854711de00b456281f70096200c1c889e7008e2c147fb8ce5003a0f0c03285e3003e016c03480d701aa21b4038886b010a105467d40858bc64e246bb407195622cd454a900d013901a62f1862d010e3f640b0927d290601a45588b35013a2a52034c86b211200aa032c3d71665007e2f1855113962f2400f404793ce0d34771808510e221cc3978698807300e40168ac51612219457b8003160e0144019804505462bec00388ef294e2aac5818afd160a2a3c01e82dd0c660fe47bd8aff14ca011c7a14039805a2b145848865000e2bdc0018b0700660e6c028804505462bec47794a700ca0fc432b8f07007a00e2032caf700062c1c0168ac510ca001c019839b00a201141518afb11de2aac5818afd007a284457f82dd1cf21ab44948a7080972dc41a691ce802f1ca43f38de91c7a45fc646936b1a7620ec27d82230e0d002e0028044800f002c00380448017002c58380078006001c57b400b802e002c5c140418e422bfa00bc00705462bec00b803d81ba2bda00bc007002e05241574039805a29944fc8b0515ee2bf463b8d8d004f39e457a4017802e001c151803d004e2c047cc80fc804f001c1518afb1612220c0168e4d158a012c16e803d0072010400b800b0a8e0d3c57b8af915fa2c042c68459227201944e98a5f0c76195c20a87bd004d01962c68883185a276461e904107ce0f4c1838aff246223c4790404b80a22aaa01ec0390082001c151801700a200b455588a506ea00f2020c007054618b478388c51a4a232201ecaf70066157c5828aff158a0b744348547007a02d457c8afd151e163408e81d7066627fc8008e1d13aa1e1442d89f3210500f65628c770d2d00e600382a3002e01440198547005a2b1457b94a71556157c15788a502920dd432893c516022c1457f82dd15f22bf4547858d03ae0ccc0d5900110b6205200bc02d158a001c0198051055e) (ReplayFast.packedGroup 6 0x1e4000809727a6023c57d8547001209dc57b85e3010627d44e4935e812f00cc58288fd011e2bec03c8567001200040038b71012e190457a8af715fe178c10386171606272c5e491a6812f159c5b88033160a23f40478afb00f2002457f8af5117a2bda047c07900da4b0403f407d961200043208009000e2b741988349067e2b1493588ca80f314dc047800915f601f404b8ac500f202643918c1b0d7a221c582817d15e901e6000872900f20e3c320409980fa00040038099040e190204cc07d0cea025c562800715ba2bec445808f00122c1c2f390cd2b2a294c046ccab0119025e0478567111101f6047856700fa21ac4448ac4811f3d9c0f6851680fb002441e807c811729c403dd28d13a62c0c5828a1f00f501f62b3888900fa49ac562407da056159c4448afb0012447c65589f513b626044e98a1f04ee001c56e8ac501660b947b8831916122c0c53883a118962c141cd807b15fe157460d8887050d01ee44586ad231e01cc537407980661f5458340758e5214aa031ca4300ea4442028cc0f0d5e234a022c11b14bd00d62d5865b11fa20a200ec4bd0b660004003836500f61f6400e92c525b61592018c0f115f6000457e8a8f16022bd45558af900624bdc58389d7006626b45828f67188229c2016c001000e2512012c0f115f62c04008800715ba221c57a8aab05be3fcc838862914e20e6c2cf85350a8e2bdc9c1806b0bc627144e7900112560dd458188a5151e1acc3b685770d023d92009c33f188e21cc2be80b8802300cc01c400995fa00060038add008a22340018009110e2bdc62784e5004a44f42d7800116022bfc4398aab0d560d2419f8ac505ca0612004c04500062bdc0038add00122c242d78011189e009443788730662004c067834925fa14d400f897b14c23c2c316804d11b9007e0038add158a0b948608f711fd62be2009c011008a313c00f4011a0aa01144468009161216bc00880130a4645f4a6e4013802216bc0048b09008a001c56e8035005a42c487781ed158a4bf49378331002500d600885af00122c24022800715ba1d2c6fc8ac525fa49bc22580138a6e2bec8908a6114be25ec0e58cf314d5004600886bf006a16bc022800916122bd45828a8f0a6e2bec02888591556196c5389055000e2b7432184b50b2e004a028c03515ea00442d780091612415454786bf000e2b742b3864318e2196c538859700f2004e6be8f87192a2b12008c03500122c24022800715ba14d46728063160a2be457a8a8f15fe3d6c7a388550f0231c43f687b514e200442cb90a70c8635f4562833f002630741d08a4318a6016c04380bc8027165c0038add008a21fc0048b090046190c42a80131e96105c045808f0a3a2e1c028902905d64a22031c0350b5e0cc443a87450a6a001c56e804500122c2457f885518e21ed444480b280a3011442a800715ba21fc0048b090f9a14dc57d8f4b2242147453082eb0d6224fa01ac045111a00245848c1b006a0cc40284035983601144468009161200d4028ca4129b900d601a800715ba011443f800916120cfc1a48ac5160a14d457c8a71031625ec5308ae3214d00d660d8045111a0024003853506a900b6022888d0012000494a40258b5e322a00bc00700c5002e0048007196a1f8429a80b6800f0094028802d158a00d416e800b002e001c57c8b031602003457e8a8f160e0ccc0198b051822040c5e983a114c622cc8708b08804b01440168ac5006a0b74178801700164f1400380250a8e0a8c57d857b16062c040068afd15ee00f47de8b0718ee284c0199530804b00d400b8025001a2c1a012c0250b6216cc028800b002e001c019802b95f215ec5818b01160a29c48dc8af4804b01440168ac5006a0b74178801700164f1400388ef004a2c1c0198af90af62c0c5808afd160a1acc439834b14e2165404891b900562bd403e88be804b009401a4051806a005c0008044806b005c016805100120114584888d00062aac57b8097006a196c149834916f61cfca6e409780a201140018af70b5e2aac44680091612005c315852329b900d65388051008a000c57b80171602002c57c809700122c2401693c5000e2b1454781d7006a2bec321875522022bd43888c1b15fd00d602880350089025e0288009161201144678003002e00b400593c5158a2c1457c8b0115562bdc89e862b253e025a028c017005a002c9e28ac500a200cc583800315f22c045558af712ee4cd406d8097951e1ecc57a40518016005c00388ef005a0264582857b16062c045558afd00a22c1c001877115ee328c69b83b31822025c57d409b8b62018204ccaab00a2221a04bc0bf142502562d88739036501f60e087a4805f01f4261400b8a6a002c010c03300d9002e29a800b05462bec2a38021002e001c477802d158a2c140178b07110e000c5948b27152600ec591402f804200b400b800711de01442a38098804314d40104025802e0032010caf7002e2c040018b07008a052402882a3002e001c0108ba911de00b45628e8f1d2a229c1ba8aab10d22bec2a382dd18a20412010c53505462bec2a38017000e00b4562802500d2008400480450b4e2c24001866d279e2ca459393f715262caca6d91a9005e363a010c069004a14d401680950066326c583802115ed02562a38017000e23bc0168ac5073646a403680511556))) (q (q (ReplayFast.packedGroup 6 0x1242d18c4718ce0cc4481404980920004009803b0052001c583800b003a007c19f80551ba21134026403b80522c040098b070006007401d8af6809f1654539403b960e00240788afb0bce221c82a827700b62bd2009c00b11de00a40038add0066004c56282e50076005c2b38b0120aa151c5818a8f20362c1201dc00715ba004c059800b005200cc481401380260cfc005801d005200cc0008c470055004e00e80290002319c00985bc803b007439c91991ba20074014803b0066017c036403b8092006400e84ad001600a401d805d00c21a4c00b403b958a23bc0048b07110e013c0788afb160a2a3c01d8b02809f306c030404980522c0200ec029160200a40248afb003a152402b833f08f602e402791ef0026074a02bd19900922bec00e85490a8e002c4778ac50052001c56e82e500062c1c019839b00ce01f2024c00b11de00a4000800715ba03c40078b090c8234dc34e8331067e2b1497e82e516061f44a44881c803b007457b85b118cd00762df800b11de00a40008007003a0d1c69b8c5b173e29d42c58f2308dd007654780490a8e4cd40398ac50052002c5d4839b00ae00746c787152b3d015e00588ef1426287c5818b052d3e2bfa024cac5000e2b74172800b11de00a457f8af7266a1c6c1cd807c803b2ea444680330736019c6c7400b8052002c0498afb003a015c024806d00ee00cc446800715ba2b14172888b0a8e46640338b0110d22c1457f8a8f00fa1aac0eb8397074219fa03ec86915fe23dc547401d80ae007402491990165015e0038add00922b1417280290016024c57d888b003a00249da80570bc601e400e801b001600a4024806d23ee07aa03ccb0115ea04b457f405780162bda024c00b0042012419f802900160074000805700f221cc83885bc80f3024c57d8001007a01e202bc33f0052002c00e921f1a5e02e4a6a806d0dde4abc02b40798012024c57d8b090c66000432093b5000e2b74445854715ee48f4430814f14c229944e489f901060ff2024c0290016024c00e806d009201dc23d80931b9e1b4a03bc0070e721a42024c01d00520cfc5cf80128017002c2d88c670052002c00e8d37003214d404a8675001200040038add160e21fc2bd801f01e22bec99a85e7110e2be401a89e314a617140399594806b2b140468008803f00042bd800715ba21fc320801e801719d400e80290002001c29a80350c82221c4bb800b067e54ec0318197026500d629a801d0052001c024803500ee002c19f953b00c601440ca813280ef2c1c0788afb00522c0457c80010af62bd400485e700b7327c5824035960e00240788afb0bce00042bd800715ba21fc01483471a5e25dc439858b0069012629a802916120124697897729b9012658380010af600a49ed8b09000e2b7443f801d05e20024580801f07662bec2f38a8f15f229c457a87170b2a4bdc0448cab0091010e0048afb00522c045308cab007f2be497b8af4803f2c2400392fd0166007a01ccb09000e2b7443f802900020cc41a3833f00224bf42bd801fa93a007a01ad0cd2b2a294c52b8cab13f2020c57c8b6721962c6200ec34913f60d24014801d1cee42bc73c9342803b00740788029000201b40198b051b36157c7ff8f4d0bc25a7200ec01d0cb601b400e865b15ee001c56e800900522c240008641003a3f6c32d80f700662c14442804315f618cc0a78a6513f2178ca5e401d800e2b745848885000219040148009003a0ecc73c8afb0c6600d45628ed914c2299465589f9007200cc30a8b050b921d7c30885e31b1a48f43558b1280730024584802907662bec3198e79069200045838873000616b42d994fa806b00a41d98afb1cf200040038229046200840008f4d0a8e4f6c0048b090c66001c56e88850c822c140a780e714c232aca7d96730bc615e491e401d869200a400080071b3600fc1d9801d006a00e46e78b9121f653548368208803b2c1c00e8004807f0d2401f8b070006016c73b80db15ed016e0149342807f001c97e8ac50052366c56e8b09110a00043208349001200cc30a8035160a4d8c0498a6114ca2bec78389c913f21d7c01f81890b1a178c6c68f4b0aa21a2457a808700b6059c2dd80d8807f47a4593403980ee2e92014c03f005200cc00080390e464be4450855d2af100e60148033160a00fc6cd8039007e00a40198001167e01e4815807b86a22bd203cc039007e14f457d80092caa10a457b40398a6a00fa014c02900722be201fcaf9005301e4036856700f200040038033012e00a4320902b040e00fc2de8af518420d4201fc033000200a43208007040e0e6c04780790ace373c57d800915ee178c815809714e24f4c56e888b0a8e09dc222872f1ba22b1403d8a6f220e2c0c57f86b913a61aec7d88c2d137610bc2a68037007e2462014c56700f2000404b93d30066001c56e808f15f6222c2a3800904ee022c35f87232abe0cd443785bd088a11942158ac500520e54172886b00fa4f5481591e51b9e14bc00c8cfb0bc2146420a803f0ada2bdc7098d7719560f4c4fa84b31e3a2c0a03ec07d0bb2026a045c033160a01e457b80990e5e2bfc045917710e1022e0478afb00121cbc2b380790002025c9e98033000e2b742a38277013a2c241c78dd10736022c562409d8012178c39782770ace000443188f101c639cc2b640998ace) (ReplayFast.packedGroup 6 0x2c006926f158a002400093b515ee00f403c4003960214d42a3800f0ea2000c2d68b0500260074610801a803b0034562800b0002001c56e8b0910ca02ea00dc7510022003c672965501e22bec29a8011001e002c0048001000e1f5c00d40138a6a003c0058001000e19044439655184203c43eb40038ea214d4008800b001a003c000834d00061904b2a91cf00f5000e0058751001a2aac29a8011158a003c57b8b0515ea29c45478003291e2c1c57f8f870806007457d40118a6a3a3c0038add002203c457d888b0b520034562800b15562bdc5478003160e21bc80f8693005a1c2c5808aff0eda21a43558ada802314d480f8011008201b2008c00f000e002c5828547001a2b14584886515ba221497e926f0012024c57d863316021f1c3559288801b002c000800715ba003400885490a8e008401280130b5246d40149113161100a600980110a9200840498003160e0034007800b0002001c34990710fad004e009800c804b004400485490042024c57d85e300062c1c006800b000219045808ff314e200b42cd876d00522bd401289fd07e22bfa014c011001e002c0008aab0a9200840498afb001200347f98a712706272c5e4864120e216a48da869300c90086006800b02ed00760078003160e001c2a48c090736002c55580090bc6002c3148549276a151c0078001000e2b7416f8a71148a2bd4547880900d623fc2b589cb0a2240040d386310c6a376c4d6882306f20a82009c00b0b09004657b8535001b003457b801316022be4006801301262bec0048011001e2c14227801d2ab22bd2008c00f003a2c141a1800d0026024c57d800715ba004416f8547001200044438af71602178c57c92eb10e255642c6870b15ea51a420f855f24962c0a00ec00d0026004400e9159000e2b74006801301262bec445801105be00240008b0114e22bdc01e92eb15fe1aac494401d800e2b740498afb1116002c00e8b0125d62bfc3558268803b2bdc0018b07000e2b74049800115f600242f18af911160b7c580855f10ce29c458186b31251004e0068af7001a004c008854700520d0c010802b21620072015c00f0002001c1038b71035900860078b0500023d3437280070c822bd4010887116e203c457d820719de00f47c38a8f16061ab46114029802600340078001000e16f41ae80290c823084103807a805300042de800f000e00a41038c21035900a62a3801d801e002c003828880270034397801315f603c457b8003160e01fc85886bd003d004e0068001007a003457b89ef001a001458380010b7e001c56e888b0e5e004416f800f0016002423d862915f209dc009864114e20e3c7e789cd11fe2a3c016839b160627141bb819f0eda3d944ca86b90b8e00dc7944013800e2b7416f800127a6151c00586290012003c445827714e22a3c5228c7102d6273447f89c516120ddc0cf8995071e171c2e28d11160500360058aab003a0034858933d00160024000800715ba0b7c57a8cc10a6e456457d801311162bfc57c92eb0af622fc355841f1c25008682b8b00803b00348588b00803307b4580400d9ece0074007800b000e2b7400c862915f2299c5808aab151e2c1497582df001a2c1c0108031012a22fc57f86ab07f206ac4298fcd187e35b2010d2eb001e2c14580800904ee00640058001000e2b745848641003e02ec3e3809501922bd200ec0210102007400f4021803a306c00fcaf9000e2b7458480010c82002c43188bf01750076799880f0e461c2c007800b0002001c845908d040e007c06181ef1c42066c142931c802700740098a76803f003c1cd800715ba002c0008b07160a221c39b84a2803b164c027400f801e1ca400e8021266a3f0c014800f0e5200847e1895f00662c1c0018af7001e007439493351f86007c014d19500e9007e0198b07001e1ca400e8fc319264cd41c7800901e22bec2f3800b000e549c56e887f158a02149379267046a2bfca00889d008e294a00ec033160e001c56e800b0002190400e954100662c1c0018af70a6a3d6a00ec033160e000c57b800f216200043208b0900662c1c29a800b0002001c56e857b15560114785401180162aaa007c033160e0164005c00f0692002c0198e77160e0044002400b801e00a40058e79069242bc9a1400b801e32f457a870b0022002c1cd800f0052000457b8b011606366c57c857b00a5006e2a3839b160e1cdc001892516150046007800109dd003e0088535001e002c00f801b03f600a400e800900024ed457d8b0115ea2bdc01e8b0315fe2c143b789fc803f004400780330c0601b200dc00f068e007400d873b267207fa009c59f16190046007801d001600a400089770055003e0148b0100020024014800b003a004c583803b0022007c0038add278a003c0788afb0bce00142bd88ef20aa00d40ee89e313a617140399190803f00a400e803b0022004c5838009001e03c457d85e7000a000419f953b00c601440ca90cd1a960dd40c889d3007e2c02007c029003a00ec178800f0ffa5852007c029001600740098b070076004458480010c8200e400f93db000e23bc2bd90a514be298450a8b0300922c043e88043001e15648ee81cf16c6303c1048c1f005e155c89a9407258a396c96d941d0952177a024c70b0e6a47749f7403b80262c1c001800b0052001c56e8af70076)) (q (ReplayFast.packedGroup 4 0xc57c800f160a0014004800100362c243208e7915ea164c0098af70a6e00646e98afa80270034562800900062be40038add0002006c3208b09198629944fc800f160a00140058aab14be39e457a85110af6164c3469081130a298465592fd016a49bc00991610a82008c79f906906ee09041ad401b800a009c0788afb00062be4002800b0002005c4748cc122aa00b45808af7007a2bfc3b69270802f00240018af90b26003c5828511000215ec0058aab000e2b74583888725e24272009c00714ce2b72002c0030026007c0038add00262c244428005001a000c72692fd00021904562800f001600245558af9151e330c1998a6102f225ec3919225039e2142009c003001a002c009804b0026001c56e80f115f6222c007800b00060034582926f158a2aac57c8a8f15fe21ac1fc86511605004e580800b0dca01bc0068ac50dca001c56e80f115f6222c0058003000249bc446801127aa019c40c845d0f7a21a45478aff117e23da008c0f100060034000855f002d0016001800d001600040038add0c822102001c00300d20042001c0110a6a000c372809315f6002c003800d158a003c0008add000a2c1c2af8b05111601c2008c0030dca0044006800f0016004c3bf874508c60d32009ce95000e2b7429a80030dca024c57d888b0022) (q (ReplayFast.packedGroup 3 0x46048886b1a3a2e2c03585f506ee0de400a94f8801f004c538800d0016112c00180010af62be45558ac50012001c56e800f13222bdc4ed8b8b0bc6260457d818b0935003e222800315f200240098a710b2a0034562809110d600040078007002e1904443853715f6447c9ea89d710322f4c22e87bd00322c04008822e8033000c00287310fdd005e0078b0500121444222800315f2004c5388595001a2b14048800b089621ac000857b15560014100800715ba092458480f115f6005c88f89d313ae276c65593d518ca376c4c089f5103247b4041845d0bc21ef445388a306ea1db46a488210e26060c38f8e108027) (ReplayFast.packedGroup 1 0xe2b740008009001600345628003000a08045558af90af6004c2258a71001e2bd40088ca515ed))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1822003 : (runProg 6 (evenMask 217) (s1822003,get4 s1822003 0) p1822003).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h60 h96 h105 h122 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u124 := (R (R (R Z4099 u32 32) u60 60) u96 96)
  have good : Claims4 f s1822003 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2854,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z951,Z3769,Z951,Z951⟩,Z1722,Z2348⟩,⟨⟨(R Z471 u66 66),(R u57 Z3116 57),(R Z471 u66 66),(R Z471 u66 66)⟩,⟨(R u70 Z1086 70),Z4027,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1847,Z2445⟩,⟨⟨Z622,Z3382,Z622,Z622⟩,⟨Z1294,(R (R Z4096 u32 32) u96 96),Z1294,Z1294⟩,Z2005,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z792,Z3579,Z792,Z792⟩,Z1499,(R u105 Z2207 105),Z2764⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2883,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z981,Z3805,Z981,Z981⟩,Z1760,Z2376⟩,⟨⟨Z507,Z3204,Z507,Z507⟩,⟨(R u7 Z1122 7),Z4044,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1890,Z2483⟩,⟨⟨(R u6 Z653 6),Z3430,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1353,Z4114,Z1353,Z1353⟩,Z2045,Z2674⟩,⟨⟨Z849,Z3644,Z849,Z849⟩,Z1534,(R Z2248 u60 60),Z2788⟩⟩,⟨⟨⟨(R u1 Z370 1),(R u57 Z2915 57),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1006,Z3840,Z1006,Z1006⟩,(R Z1796 u67 67),Z2393⟩,⟨⟨Z551,Z3237,Z551,Z551⟩,⟨(R u71 Z1156 71),Z4062,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1938 70),Z2547⟩,⟨⟨(R u7 Z694 7),Z3486,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u124 Z1410 124),Z4132,(R u124 Z1410 124),(R u124 Z1410 124)⟩,(R u121 (R u105 Z2106 105) 121),(R u124 Z2691 124)⟩,⟨⟨Z884,Z3691,Z884,Z884⟩,Z1579,Z2278,Z2808⟩⟩,⟨⟨⟨Z427,(R u57 Z3010 57),Z427,Z427⟩,⟨Z1045,Z3883,Z1045,Z1045⟩,Z1827,Z2418⟩,⟨⟨Z580,Z3323,Z580,Z580⟩,⟨(R u57 Z1225 57),Z4079,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u7 Z1973 7),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u71 Z730 71),Z3543,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1453,Z4151,Z1453,Z1453⟩,Z2154,Z2742⟩,⟨⟨(R Z924 u3 3),Z3735,(R Z924 u3 3),(R Z924 u3 3)⟩,(R u65 Z1679 65),Z2329,Z2834⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2858,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z962,Z3778,Z962,Z962⟩,Z1733,Z2358⟩,⟨⟨Z477,(R u57 Z3123 57),Z477,Z477⟩,⟨(R u70 Z1095 70),Z4032,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1851,Z2458⟩,⟨⟨(R Z631 u69 69),Z3388,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1309,(R (R Z4101 u32 32) u96 96),Z1309,Z1309⟩,Z2019,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u1 Z802 1),Z3596,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1512,(R Z2221 u123 123),Z2768⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2888,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z987,Z3824,Z987,Z987⟩,(R Z1772 u3 3),Z2380⟩,⟨⟨Z519,(R (R Z3209 u122 122) u125 125),Z519,Z519⟩,⟨(R u7 Z1129 7),Z4049,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1901 u69 69),(R Z2487 u128 128)⟩,⟨⟨(R u70 Z667 70),Z3437,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4118,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z2054,(R u124 Z2678 124)⟩,⟨⟨Z858,Z3653,Z858,Z858⟩,Z1549,(R u124 Z2257 124),Z2793⟩⟩,⟨⟨⟨(R u1 Z382 1),(R u57 Z2920 57),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1017,Z3866,Z1017,Z1017⟩,Z1801,Z2398⟩,⟨⟨Z559,(R (R (R Z3260 u123 123) u125 125) u128 128),Z559,Z559⟩,⟨Z1170,Z4066,Z1170,Z1170⟩,(R u70 Z1946 70),Z2563⟩,⟨⟨(R u7 Z701 7),Z3500,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R u124 Z1417 124),Z4136,(R u124 Z1417 124),(R u124 Z1417 124)⟩,Z2117,Z2701⟩,⟨⟨(R Z894 u66 66),Z3710,(R Z894 u66 66),(R Z894 u66 66)⟩,(R Z1584 u96 96),Z2300,Z2812⟩⟩,⟨⟨⟨Z434,(R u57 Z3014 57),Z434,Z434⟩,⟨(R Z1054 u69 69),Z4015,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1831,Z2422⟩,⟨⟨Z590,Z3333,Z590,Z590⟩,⟨(R u57 Z1232 57),Z4083,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u7 Z1978 7),Z2600⟩,⟨⟨Z746,Z3559,Z746,Z746⟩,⟨Z1468,Z4156,Z1468,Z1468⟩,Z2179,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z929,Z3749,Z929,Z929⟩,Z1695,Z2333,Z2838⟩⟩⟩,⟨⟨⟨⟨Z161,Z2862,Z161,Z161⟩,⟨Z972,Z3784,Z972,Z972⟩,(R Z1744 u66 66),Z2365⟩,⟨⟨Z484,Z3173,Z484,Z484⟩,⟨(R u70 Z1102 70),Z4036,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1863,Z2462⟩,⟨⟨(R u6 Z638 6),Z3412,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4105,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z2028,Z2651⟩,⟨⟨(R u1 Z811 1),Z3610,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1517,Z2227,Z2780⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2897,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z993,Z3828,Z993,Z993⟩,Z1777,Z2384⟩,⟨⟨(R Z525 u67 67),Z3220,(R Z525 u67 67),(R Z525 u67 67)⟩,⟨(R u71 Z1142 71),Z4053,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1915 6),(R u57 Z2497 57)⟩,⟨⟨(R u70 Z674 70),Z3445,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1375,Z4123,Z1375,Z1375⟩,(R Z2062 u72 72),(R u124 Z2682 124)⟩,⟨⟨(R Z868 u2 2),Z3661,(R Z868 u2 2),(R Z868 u2 2)⟩,(R Z1555 u32 32),(R u124 Z2263 124),Z2800⟩⟩,⟨⟨⟨(R u65 Z399 65),(R u57 Z2927 57),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1027 u5 5),Z3875,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1811,Z2409⟩,⟨⟨Z568,Z3267,Z568,Z568⟩,⟨Z1193,Z4070,Z1193,Z1193⟩,(R u70 Z1951 70),Z2567⟩,⟨⟨(R u71 Z714 71),Z3509,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1430,Z4141,Z1430,Z1430⟩,(R Z2140 u41 41),Z2713⟩,⟨⟨Z902,Z3716,Z902,Z902⟩,(R u1 Z1647 1),Z2306,Z2817⟩⟩,⟨⟨⟨(R Z443 u2 2),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u6 Z1065 6),(R (R Z4019 u32 32) u96 96),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1837,Z2429⟩,⟨⟨(R Z602 u5 5),Z3341,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1269,Z4088,Z1269,Z1269⟩,(R u71 Z1993 71),Z2615⟩,⟨⟨Z766,Z3568,Z766,Z766⟩,⟨(R (R Z1479 u89 89) u125 125),Z4161,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,(R Z2193 u41 41),Z2755⟩,⟨⟨Z937,Z3758,Z937,Z937⟩,Z1704,Z2337,Z2843⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z2875,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z976,Z3791,Z976,Z976⟩,Z1749,Z2369⟩,⟨⟨(R Z495 u3 3),Z3181,(R Z495 u3 3),(R Z495 u3 3)⟩,⟨(R u7 Z1113 7),Z4040,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1875 u5 5),Z2472⟩,⟨⟨(R u6 Z647 6),Z3422,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1345,Z4109,Z1345,Z1345⟩,Z2038,Z2659⟩,⟨⟨(R u65 Z830 65),Z3633,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1529 u96 96),Z2234,Z2784⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z2909 u128 128),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1001,Z3833,Z1001,Z1001⟩,Z1786,Z2388⟩,⟨⟨Z529,Z3233,Z529,Z529⟩,⟨(R u71 Z1150 71),Z4057,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1923 6),(R u57 Z2505 57)⟩,⟨⟨Z682,Z3470,Z682,Z682⟩,⟨Z1389,Z4127,Z1389,Z1389⟩,(R u121 (R u105 Z2098 105) 121),(R u124 Z2687 124)⟩,⟨⟨Z875,Z3670,Z875,Z875⟩,Z1573,(R u124 Z2268 124),Z2804⟩⟩,⟨⟨⟨(R u105 (R u65 Z412 65) 105),(R u57 Z2953 57),(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,⟨Z1037,Z3879,Z1037,Z1037⟩,Z1823,Z2413⟩,⟨⟨Z576,Z3318,Z576,Z576⟩,⟨(R (R Z1213 u72 72) u96 96),Z4075,(R (R Z1213 u72 72) u96 96),(R (R Z1213 u72 72) u96 96)⟩,(R u7 Z1965 7),Z2586⟩,⟨⟨(R u71 Z723 71),Z3517,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1440,Z4146,Z1440,Z1440⟩,(R u105 Z2147 105),Z2726⟩,⟨⟨Z911,Z3722,Z911,Z911⟩,(R u1 Z1659 1),(R u105 Z2313 105),Z2823⟩⟩,⟨⟨⟨Z460,(R u57 Z3106 57),Z460,Z460⟩,⟨(R u6 Z1073 6),Z4023,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1842,Z2433⟩,⟨⟨Z612,Z3375,Z612,Z612⟩,⟨Z1290,(R (R Z4092 u32 32) u96 96),Z1290,Z1290⟩,(R u71 Z2000 71),Z2626⟩,⟨⟨(R (R Z786 u72 72) u96 96),Z3574,(R (R Z786 u72 72) u96 96),(R (R Z786 u72 72) u96 96)⟩,Z1487,(R u105 Z2197 105),Z2759⟩,⟨⟨(R Z947 u67 67),Z3762,(R Z947 u67 67),(R Z947 u67 67)⟩,(R Z1715 u2 2),Z2342,Z2847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2855,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z952,Z3774,Z952,Z952⟩,Z1725,Z2351⟩,⟨⟨(R Z472 u66 66),(R u57 Z3117 57),(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u70 Z1089 70),Z4028,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1848,Z2449⟩,⟨⟨Z625,Z3384,Z625,Z625⟩,⟨Z1295,(R (R Z4097 u32 32) u96 96),Z1295,Z1295⟩,Z2011,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u1 Z795 1),Z3589,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1500,(R u105 Z2209 105),Z2765⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2884,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z982,Z3806,Z982,Z982⟩,Z1763,Z2377⟩,⟨⟨Z510,(R (R (R Z3205 u122 122) u125 125) u128 128),Z510,Z510⟩,⟨(R u7 Z1124 7),Z4046,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1892,(R Z2484 u128 128)⟩,⟨⟨Z656,Z3432,Z656,Z656⟩,⟨Z1354,Z4115,Z1354,Z1354⟩,Z2048,(R u124 Z2675 124)⟩,⟨⟨Z852,Z3645,Z852,Z852⟩,Z1545,(R u124 Z2252 124),Z2790⟩⟩,⟨⟨⟨(R u1 Z373 1),(R u57 Z2916 57),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1008,Z3841,Z1008,Z1008⟩,(R Z1798 u67 67),Z2394⟩,⟨⟨Z552,Z3257,Z552,Z552⟩,⟨Z1158,Z4063,Z1158,Z1158⟩,(R u70 Z1940 70),Z2548⟩,⟨⟨(R u7 Z695 7),Z3488,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R u124 Z1411 124),Z4133,(R u124 Z1411 124),(R u124 Z1411 124)⟩,(R u121 (R u105 Z2107 105) 121),(R u124 Z2693 124)⟩,⟨⟨Z886,Z3696,Z886,Z886⟩,(R Z1581 u96 96),Z2280,Z2809⟩⟩,⟨⟨⟨Z428,(R u57 Z3011 57),Z428,Z428⟩,⟨Z1048,Z3884,Z1048,Z1048⟩,Z1828,Z2419⟩,⟨⟨Z584,Z3327,Z584,Z584⟩,⟨(R u57 Z1226 57),Z4080,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u7 Z1974 7),(R Z2593 u122 122)⟩,⟨⟨(R u71 Z732 71),Z3545,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1456,Z4152,Z1456,Z1456⟩,Z2158,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z925,Z3737,Z925,Z925⟩,(R u105 (R u65 Z1681 65) 105),Z2330,Z2835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2859,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z964,Z3780,Z964,Z964⟩,Z1736,Z2359⟩,⟨⟨Z478,(R u57 Z3124 57),Z478,Z478⟩,⟨(R u70 Z1097 70),Z4033,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1852,Z2459⟩,⟨⟨(R Z632 u69 69),Z3390,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4102,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z2022,Z2647⟩,⟨⟨(R u1 Z804 1),Z3598,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1513,Z2223,Z2770⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2889,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z988,Z3825,Z988,Z988⟩,Z1773,Z2381⟩,⟨⟨(R Z521 u67 67),(R (R Z3210 u122 122) u128 128),(R Z521 u67 67),(R Z521 u67 67)⟩,⟨(R u7 Z1130 7),(R (R Z4050 u32 32) u96 96),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1905,(R u57 Z2490 57)⟩,⟨⟨(R u70 Z668 70),Z3439,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4119,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R Z2059 u72 72),Z2679⟩,⟨⟨Z860,Z3654,Z860,Z860⟩,Z1550,Z2258,Z2794⟩⟩,⟨⟨⟨(R u1 Z385 1),(R u57 Z2922 57),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1019,Z3868,Z1019,Z1019⟩,Z1802,Z2399⟩,⟨⟨Z561,(R (R Z3262 u123 123) u128 128),Z561,Z561⟩,⟨Z1176,Z4067,Z1176,Z1176⟩,(R u70 Z1947 70),Z2564⟩,⟨⟨(R u7 Z703 7),Z3501,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u124 Z1421 124),Z4138,(R u124 Z1421 124),(R u124 Z1421 124)⟩,Z2130,Z2706⟩,⟨⟨(R Z896 u66 66),Z3712,(R Z896 u66 66),(R Z896 u66 66)⟩,(R Z1585 u96 96),(R Z2301 u41 41),Z2813⟩⟩,⟨⟨⟨Z437,(R u57 Z3015 57),Z437,Z437⟩,⟨Z1057,Z4016,Z1057,Z1057⟩,Z1834,Z2424⟩,⟨⟨Z596,Z3335,Z596,Z596⟩,⟨(R u57 Z1234 57),Z4084,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1979,Z2606⟩,⟨⟨Z752,Z3563,Z752,Z752⟩,⟨(R (R Z1476 u89 89) u125 125),Z4157,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2188,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z931,Z3754,Z931,Z931⟩,Z1696,Z2334,Z2839⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z2863,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z973,Z3786,Z973,Z973⟩,(R Z1745 u66 66),Z2366⟩,⟨⟨Z487,Z3178,Z487,Z487⟩,⟨(R u70 Z1103 70),Z4037,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1866,Z2463⟩,⟨⟨(R u6 Z641 6),Z3413,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1322,Z4106,Z1322,Z1322⟩,(R Z2033 u8 8),Z2653⟩,⟨⟨Z814,Z3613,Z814,Z814⟩,Z1525,Z2228,Z2781⟩⟩,⟨⟨⟨(R u7 Z297 7),(R Z2906 u128 128),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z994,Z3829,Z994,Z994⟩,Z1778,Z2385⟩,⟨⟨(R Z526 u67 67),Z3228,(R Z526 u67 67),(R Z526 u67 67)⟩,⟨(R u71 Z1144 71),Z4054,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1918 6),(R u57 Z2499 57)⟩,⟨⟨(R u70 Z676 70),Z3446,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1377,Z4124,Z1377,Z1377⟩,(R Z2063 u72 72),Z2683⟩,⟨⟨(R Z870 u2 2),Z3663,(R Z870 u2 2),(R Z870 u2 2)⟩,(R Z1558 u32 32),(R u124 Z2265 124),Z2801⟩⟩,⟨⟨⟨(R u105 (R u65 Z403 65) 105),(R u57 (R Z2929 u41 41) 57),(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,⟨Z1031,Z3876,Z1031,Z1031⟩,Z1812,Z2410⟩,⟨⟨Z570,Z3272,Z570,Z570⟩,⟨Z1196,Z4071,Z1196,Z1196⟩,Z1952,Z2579⟩,⟨⟨(R u71 Z717 71),Z3510,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1431,Z4142,Z1431,Z1431⟩,(R Z2141 u41 41),Z2716⟩,⟨⟨Z903,Z3718,Z903,Z903⟩,(R u1 Z1650 1),(R u105 Z2307 105),Z2819⟩⟩,⟨⟨⟨Z453,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),Z453,Z453⟩,⟨(R u6 Z1067 6),Z4020,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1839,Z2430⟩,⟨⟨Z607,Z3353,Z607,Z607⟩,⟨Z1274,Z4089,Z1274,Z1274⟩,(R u71 Z1994 71),Z2616⟩,⟨⟨Z769,Z3569,Z769,Z769⟩,⟨(R (R Z1480 u89 89) u125 125),Z4163,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,(R Z2194 u41 41),Z2756⟩,⟨⟨Z939,Z3759,Z939,Z939⟩,Z1705,Z2339,Z2844⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z2880,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z977,Z3792,Z977,Z977⟩,Z1751,Z2371⟩,⟨⟨(R Z496 u3 3),Z3182,(R Z496 u3 3),(R Z496 u3 3)⟩,⟨(R u7 Z1116 7),Z4041,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1880,Z2474⟩,⟨⟨(R u6 Z648 6),Z3424,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1346,Z4111,Z1346,Z1346⟩,Z2039,Z2660⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3635,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R Z1530 u96 96),Z2236,Z2785⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z2910 u128 128),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1002,Z3835,Z1002,Z1002⟩,Z1789,Z2389⟩,⟨⟨Z540,Z3234,Z540,Z540⟩,⟨(R u71 Z1152 71),Z4058,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1924 6),(R u57 Z2506 57)⟩,⟨⟨Z686,Z3472,Z686,Z686⟩,⟨Z1403,Z4128,Z1403,Z1403⟩,(R u121 (R u105 Z2100 105) 121),(R u124 Z2688 124)⟩,⟨⟨Z876,Z3684,Z876,Z876⟩,Z1575,(R u124 Z2269 124),Z2805⟩⟩,⟨⟨⟨Z421,(R u57 Z2954 57),Z421,Z421⟩,⟨Z1039,Z3880,Z1039,Z1039⟩,Z1824,Z2414⟩,⟨⟨Z577,Z3319,Z577,Z577⟩,⟨(R (R Z1215 u72 72) u96 96),Z4076,(R (R Z1215 u72 72) u96 96),(R (R Z1215 u72 72) u96 96)⟩,(R u7 Z1967 7),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u71 Z726 71),Z3519,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1450,Z4147,Z1450,Z1450⟩,(R u105 Z2148 105),Z2729⟩,⟨⟨Z913,Z3724,Z913,Z913⟩,(R u65 Z1670 65),(R u105 Z2315 105),Z2824⟩⟩,⟨⟨⟨Z463,(R u57 Z3110 57),Z463,Z463⟩,⟨(R u6 Z1074 6),Z4024,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1843,Z2434⟩,⟨⟨Z616,Z3376,Z616,Z616⟩,⟨Z1291,(R (R Z4093 u32 32) u96 96),Z1291,Z1291⟩,(R u71 Z2002 71),Z2627⟩,⟨⟨(R (R Z789 u72 72) u96 96),Z3575,(R (R Z789 u72 72) u96 96),(R (R Z789 u72 72) u96 96)⟩,Z1488,(R u105 Z2198 105),Z2760⟩,⟨⟨(R Z948 u67 67),Z3763,(R Z948 u67 67),(R Z948 u67 67)⟩,(R Z1716 u2 2),Z2343,Z2849⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2856,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z953,Z3775,Z953,Z953⟩,Z1727,Z2353⟩,⟨⟨(R Z473 u66 66),(R u57 Z3118 57),(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u70 Z1091 70),Z4030,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1849,Z2450⟩,⟨⟨(R Z627 u69 69),Z3385,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1306,(R (R Z4098 u32 32) u96 96),Z1306,Z1306⟩,Z2016,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u1 Z798 1),Z3591,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1502 u32 32),(R u105 Z2211 105),Z2766⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z2885,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z985,Z3817,Z985,Z985⟩,(R Z1768 u3 3),Z2378⟩,⟨⟨Z512,(R (R (R Z3206 u122 122) u125 125) u128 128),Z512,Z512⟩,⟨(R u7 Z1126 7),Z4047,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1895,(R Z2485 u128 128)⟩,⟨⟨(R u70 Z661 70),Z3433,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1356,Z4116,Z1356,Z1356⟩,Z2049,Z2676⟩,⟨⟨Z854,Z3651,Z854,Z854⟩,Z1546,Z2254,Z2791⟩⟩,⟨⟨⟨(R u1 Z376 1),(R u57 Z2918 57),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1013,Z3854,Z1013,Z1013⟩,Z1799,Z2395⟩,⟨⟨Z553,(R (R (R Z3258 u123 123) u125 125) u128 128),Z553,Z553⟩,⟨Z1163,(R (R Z4064 u32 32) u96 96),Z1163,Z1163⟩,(R u70 Z1941 70),Z2551⟩,⟨⟨(R u7 Z697 7),Z3489,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1415,Z4134,Z1415,Z1415⟩,(R u121 (R u105 Z2109 105) 121),Z2696⟩,⟨⟨Z889,Z3707,Z889,Z889⟩,(R Z1582 u96 96),(R Z2297 u41 41),Z2810⟩⟩,⟨⟨⟨Z431,(R u57 Z3012 57),Z431,Z431⟩,⟨(R Z1051 u69 69),Z3885,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1829,Z2420⟩,⟨⟨Z586,Z3328,Z586,Z586⟩,⟨(R u57 Z1229 57),Z4081,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u7 Z1976 7),Z2594⟩,⟨⟨Z735,Z3546,Z735,Z735⟩,⟨Z1457,Z4153,Z1457,Z1457⟩,(R Z2169 u122 122),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z926,Z3739,Z926,Z926⟩,(R u105 (R u65 Z1684 65) 105),Z2331,Z2836⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z2860,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z966,Z3782,Z966,Z966⟩,(R Z1741 u66 66),Z2361⟩,⟨⟨Z480,Z3158,Z480,Z480⟩,⟨(R u70 Z1099 70),Z4034,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1857,Z2460⟩,⟨⟨Z633,Z3408,Z633,Z633⟩,⟨(R (R Z1318 u89 89) u122 122),Z4103,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z2023,Z2648⟩,⟨⟨(R u1 Z806 1),Z3602,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1514,Z2224,Z2771⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z2891,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z991,Z3826,Z991,Z991⟩,Z1774,Z2382⟩,⟨⟨(R Z522 u67 67),Z3211,(R Z522 u67 67),(R Z522 u67 67)⟩,⟨Z1132,Z4051,Z1132,Z1132⟩,(R u6 Z1909 6),(R u57 Z2493 57)⟩,⟨⟨(R u70 Z670 70),Z3441,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4121,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R Z2060 u72 72),Z2680⟩,⟨⟨Z863,Z3656,Z863,Z863⟩,Z1552,(R u124 Z2259 124),Z2796⟩⟩,⟨⟨⟨(R Z391 u41 41),(R u57 Z2923 57),(R Z391 u41 41),(R Z391 u41 41)⟩,⟨Z1022,Z3873,Z1022,Z1022⟩,Z1803,Z2401⟩,⟨⟨Z565,(R (R Z3263 u123 123) u125 125),Z565,Z565⟩,⟨(R (R Z1184 u8 8) u32 32),Z4068,(R (R Z1184 u8 8) u32 32),(R (R Z1184 u8 8) u32 32)⟩,(R u70 Z1949 70),Z2565⟩,⟨⟨(R u7 Z704 7),Z3505,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R Z1422 u96 96),Z4139,(R Z1422 u96 96),(R Z1422 u96 96)⟩,(R Z2138 u41 41),Z2707⟩,⟨⟨(R Z897 u66 66),Z3713,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1640,(R Z2302 u41 41),Z2814⟩⟩,⟨⟨⟨Z440,(R u124 Z3098 124),Z440,Z440⟩,⟨(R u6 Z1060 6),Z4017,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1835,Z2425⟩,⟨⟨Z599,Z3337,Z599,Z599⟩,⟨(R u57 Z1235 57),Z4085,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u71 Z1988 71),Z2610⟩,⟨⟨(R (R Z760 u8 8) u32 32),Z3564,(R (R Z760 u8 8) u32 32),(R (R Z760 u8 8) u32 32)⟩,⟨(R (R Z1477 u89 89) u125 125),Z4158,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,(R Z2191 u41 41),Z2753⟩,⟨⟨Z933,Z3756,Z933,Z933⟩,Z1698,Z2335,Z2840⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z2868,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z974,Z3787,Z974,Z974⟩,Z1746,Z2367⟩,⟨⟨Z490,Z3179,Z490,Z490⟩,⟨Z1105,Z4038,Z1105,Z1105⟩,Z1869,Z2466⟩,⟨⟨(R u6 Z642 6),Z3415,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1336,Z4107,Z1336,Z1336⟩,(R Z2034 u8 8),Z2654⟩,⟨⟨(R u65 Z821 65),Z3620,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1526,Z2230,Z2782⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R Z2907 u128 128),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z999,Z3830,Z999,Z999⟩,Z1780,Z2386⟩,⟨⟨Z527,Z3231,Z527,Z527⟩,⟨(R u71 Z1146 71),Z4055,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1920 6),(R u57 Z2502 57)⟩,⟨⟨(R u70 Z677 70),Z3456,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1378,Z4125,Z1378,Z1378⟩,(R u121 (R u105 Z2093 105) 121),(R u124 Z2684 124)⟩,⟨⟨Z872,Z3665,Z872,Z872⟩,Z1571,(R u124 Z2266 124),Z2802⟩⟩,⟨⟨⟨(R u65 Z405 65),(R u57 Z2951 57),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1032,Z3877,Z1032,Z1032⟩,Z1817,Z2411⟩,⟨⟨Z574,Z3278,Z574,Z574⟩,⟨Z1202,Z4072,Z1202,Z1202⟩,Z1958,Z2580⟩,⟨⟨(R u71 Z720 71),Z3512,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1433,Z4143,Z1433,Z1433⟩,(R Z2142 u41 41),Z2721⟩,⟨⟨Z905,Z3719,Z905,Z905⟩,(R u1 Z1653 1),(R u105 Z2309 105),Z2820⟩⟩,⟨⟨⟨Z457,(R u124 (R (R Z3102 u122 122) u123 123) 124),Z457,Z457⟩,⟨(R u6 Z1069 6),Z4021,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1840,Z2431⟩,⟨⟨Z609,Z3372,Z609,Z609⟩,⟨Z1275,(R (R Z4090 u32 32) u96 96),Z1275,Z1275⟩,(R u71 Z1997 71),Z2618⟩,⟨⟨Z772,Z3570,Z772,Z772⟩,⟨Z1481,Z4164,Z1481,Z1481⟩,Z2195,Z2757⟩,⟨⟨Z942,Z3760,Z942,Z942⟩,Z1707,Z2340,Z2845⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z2881,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z978,Z3801,Z978,Z978⟩,Z1752,Z2372⟩,⟨⟨Z503,Z3183,Z503,Z503⟩,⟨(R u7 Z1118 7),Z4042,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1883,Z2479⟩,⟨⟨(R u6 Z650 6),Z3427,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1347,Z4112,Z1347,Z1347⟩,Z2042,Z2663⟩,⟨⟨Z845,Z3641,Z845,Z845⟩,(R Z1531 u96 96),Z2238,Z2786⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R Z2911 u128 128),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1003,Z3837,Z1003,Z1003⟩,(R Z1794 u67 67),Z2390⟩,⟨⟨Z542,Z3235,Z542,Z542⟩,⟨(R u71 Z1153 71),Z4059,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1925 6),Z2511⟩,⟨⟨(R u7 Z688 7),Z3479,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1404,Z4130,Z1404,Z1404⟩,(R u121 (R u105 Z2102 105) 121),Z2689⟩,⟨⟨Z878,Z3689,Z878,Z878⟩,Z1576,Z2271,Z2806⟩⟩,⟨⟨⟨Z424,(R u57 Z2955 57),Z424,Z424⟩,⟨Z1041,Z3881,Z1041,Z1041⟩,Z1825,Z2415⟩,⟨⟨Z578,Z3320,Z578,Z578⟩,⟨(R u57 Z1220 57),(R (R Z4077 u32 32) u96 96),(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u7 Z1968 7),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u71 Z727 71),Z3521,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1451,Z4148,Z1451,Z1451⟩,(R u105 Z2150 105),Z2730⟩,⟨⟨Z916,Z3725,Z916,Z916⟩,(R u65 Z1673 65),(R u105 Z2320 105),Z2829⟩⟩,⟨⟨⟨Z466,(R u57 Z3111 57),Z466,Z466⟩,⟨(R u6 Z1076 6),Z4025,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1844,Z2435⟩,⟨⟨Z618,Z3378,Z618,Z618⟩,⟨Z1292,(R (R Z4094 u32 32) u96 96),Z1292,Z1292⟩,(R u71 Z2003 71),Z2630⟩,⟨⟨(R (R Z790 u72 72) u96 96),Z3577,(R (R Z790 u72 72) u96 96),(R (R Z790 u72 72) u96 96)⟩,Z1490,(R u105 Z2200 105),Z2761⟩,⟨⟨(R Z949 u67 67),Z3765,(R Z949 u67 67),(R Z949 u67 67)⟩,(R Z1718 u2 2),Z2345,Z2850⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z2857,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z954,Z3776,Z954,Z954⟩,Z1731,Z2357⟩,⟨⟨Z474,(R u57 Z3122 57),Z474,Z474⟩,⟨(R u70 Z1093 70),Z4031,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1850,Z2456⟩,⟨⟨(R Z628 u69 69),Z3386,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1307,(R (R Z4100 u32 32) u96 96),Z1307,Z1307⟩,Z2017,(R Z2645 u123 123)⟩,⟨⟨(R u1 Z800 1),Z3593,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1505 u32 32),Z2214,Z2767⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2886,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z986,Z3823,Z986,Z986⟩,(R Z1769 u3 3),Z2379⟩,⟨⟨Z516,(R (R (R Z3207 u122 122) u125 125) u128 128),Z516,Z516⟩,⟨(R u7 Z1127 7),Z4048,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1900 u69 69),(R Z2486 u128 128)⟩,⟨⟨(R u70 Z664 70),Z3434,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1365,Z4117,Z1365,Z1365⟩,Z2051,Z2677⟩,⟨⟨Z856,Z3652,Z856,Z856⟩,Z1547,(R u124 Z2255 124),Z2792⟩⟩,⟨⟨⟨(R u1 Z379 1),(R u57 Z2919 57),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1015,Z3861,Z1015,Z1015⟩,Z1800,Z2396⟩,⟨⟨Z557,(R (R (R Z3259 u123 123) u125 125) u128 128),Z557,Z557⟩,⟨Z1167,Z4065,Z1167,Z1167⟩,(R u70 Z1944 70),Z2562⟩,⟨⟨(R u7 Z700 7),Z3491,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R u124 Z1416 124),Z4135,(R u124 Z1416 124),(R u124 Z1416 124)⟩,(R u105 Z2112 105),Z2700⟩,⟨⟨(R Z892 u66 66),Z3708,(R Z892 u66 66),(R Z892 u66 66)⟩,(R Z1583 u96 96),(R Z2299 u41 41),Z2811⟩⟩,⟨⟨⟨Z433,(R u57 Z3013 57),Z433,Z433⟩,⟨(R Z1053 u69 69),Z3886,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1830,Z2421⟩,⟨⟨Z587,Z3331,Z587,Z587⟩,⟨(R u57 Z1231 57),Z4082,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u7 Z1977 7),Z2595⟩,⟨⟨Z739,Z3547,Z739,Z739⟩,⟨Z1462,Z4154,Z1462,Z1462⟩,Z2170,(R Z2750 u125 125)⟩,⟨⟨Z928,Z3746,Z928,Z928⟩,Z1693,Z2332,Z2837⟩⟩⟩,⟨⟨⟨⟨Z141,Z2861,Z141,Z141⟩,⟨Z969,Z3783,Z969,Z969⟩,(R Z1743 u66 66),Z2363⟩,⟨⟨Z481,Z3172,Z481,Z481⟩,⟨(R u70 Z1100 70),(R (R Z4035 u32 32) u96 96),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1860,Z2461⟩,⟨⟨(R u6 Z635 6),Z3410,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4104,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z2025,Z2650⟩,⟨⟨(R u1 Z809 1),Z3603,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1516,Z2225,Z2776⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2892,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z992,Z3827,Z992,Z992⟩,Z1775,Z2383⟩,⟨⟨(R Z524 u67 67),Z3219,(R Z524 u67 67),(R Z524 u67 67)⟩,⟨(R u71 Z1139 71),Z4052,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u6 Z1912 6),(R u57 Z2496 57)⟩,⟨⟨(R u70 Z673 70),Z3443,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4122,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R Z2061 u72 72),(R u124 Z2681 124)⟩,⟨⟨(R Z866 u2 2),Z3658,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1553,(R u124 Z2261 124),Z2797⟩⟩,⟨⟨⟨(R u65 Z396 65),(R u57 Z2925 57),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1025 u5 5),Z3874,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1804,Z2404⟩,⟨⟨Z567,Z3266,Z567,Z567⟩,⟨(R (R Z1187 u8 8) u32 32),Z4069,(R (R Z1187 u8 8) u32 32),(R (R Z1187 u8 8) u32 32)⟩,(R u70 Z1950 70),Z2566⟩,⟨⟨(R u7 Z706 7),Z3508,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1428,Z4140,Z1428,Z1428⟩,(R Z2139 u41 41),Z2712⟩,⟨⟨Z898,Z3715,Z898,Z898⟩,(R u1 Z1644 1),Z2304,Z2815⟩⟩,⟨⟨⟨(R Z442 u2 2),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u6 Z1063 6),Z4018,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1836,Z2427⟩,⟨⟨(R Z601 u5 5),Z3339,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1237,Z4086,Z1237,Z1237⟩,(R u71 Z1991 71),Z2614⟩,⟨⟨(R (R Z763 u8 8) u32 32),Z3566,(R (R Z763 u8 8) u32 32),(R (R Z763 u8 8) u32 32)⟩,⟨(R Z1478 u125 125),Z4160,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R Z2192 u41 41),Z2754⟩,⟨⟨Z935,Z3757,Z935,Z935⟩,Z1701,Z2336,Z2841⟩⟩⟩,⟨⟨⟨⟨Z187,Z2871,Z187,Z187⟩,⟨Z975,Z3789,Z975,Z975⟩,Z1748,Z2368⟩,⟨⟨Z493,Z3180,Z493,Z493⟩,⟨Z1110,Z4039,Z1110,Z1110⟩,(R Z1874 u5 5),Z2468⟩,⟨⟨(R u6 Z644 6),Z3417,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1344,Z4108,Z1344,Z1344⟩,(R Z2035 u8 8),Z2657⟩,⟨⟨(R u65 Z824 65),Z3632,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1528 u96 96),Z2232,Z2783⟩⟩,⟨⟨⟨(R u71 Z311 71),Z2908,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1000,Z3831,Z1000,Z1000⟩,Z1784,Z2387⟩,⟨⟨Z528,Z3232,Z528,Z528⟩,⟨(R u71 Z1148 71),Z4056,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1921 6),(R u57 Z2503 57)⟩,⟨⟨(R u70 Z679 70),Z3469,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1383,Z4126,Z1383,Z1383⟩,(R u121 (R u105 Z2096 105) 121),Z2685⟩,⟨⟨Z873,Z3666,Z873,Z873⟩,Z1572,Z2267,Z2803⟩⟩,⟨⟨⟨(R u105 (R u65 Z409 65) 105),(R u57 Z2952 57),(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,⟨Z1035,Z3878,Z1035,Z1035⟩,Z1820,Z2412⟩,⟨⟨Z575,Z3317,Z575,Z575⟩,⟨(R (R Z1210 u72 72) u96 96),Z4073,(R (R Z1210 u72 72) u96 96),(R (R Z1210 u72 72) u96 96)⟩,(R u7 Z1962 7),Z2583⟩,⟨⟨(R u71 Z721 71),Z3515,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1434,Z4145,Z1434,Z1434⟩,(R u105 Z2145 105),Z2722⟩,⟨⟨Z907,Z3721,Z907,Z907⟩,(R u1 Z1656 1),Z2311,Z2821⟩⟩,⟨⟨⟨Z459,(R (R u124 (R Z3103 u123 123) 124) u128 128),Z459,Z459⟩,⟨(R u6 Z1071 6),Z4022,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1841,Z2432⟩,⟨⟨Z610,Z3373,Z610,Z610⟩,⟨Z1277,(R (R Z4091 u32 32) u96 96),Z1277,Z1277⟩,(R u71 Z1999 71),Z2619⟩,⟨⟨Z778,Z3572,Z778,Z778⟩,⟨Z1486,Z4167,Z1486,Z1486⟩,(R Z2196 u41 41),Z2758⟩,⟨⟨(R Z945 u67 67),Z3761,(R Z945 u67 67),(R Z945 u67 67)⟩,Z1710,Z2341,Z2846⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z2882,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z979,Z3803,Z979,Z979⟩,Z1754,Z2374⟩,⟨⟨Z506,Z3184,Z506,Z506⟩,⟨(R u7 Z1120 7),Z4043,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1886,(R Z2482 u128 128)⟩,⟨⟨(R u6 Z651 6),Z3428,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1348,Z4113,Z1348,Z1348⟩,Z2043,Z2666⟩,⟨⟨Z847,Z3642,Z847,Z847⟩,(R Z1533 u96 96),Z2241,Z2787⟩⟩,⟨⟨⟨Z368,(R u57 Z2914 57),Z368,Z368⟩,⟨Z1004,Z3839,Z1004,Z1004⟩,(R Z1795 u67 67),Z2392⟩,⟨⟨Z550,Z3236,Z550,Z550⟩,⟨(R u71 Z1155 71),Z4061,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u70 Z1935 70),Z2541⟩,⟨⟨(R u7 Z691 7),Z3483,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R u124 Z1405 124),Z4131,(R u124 Z1405 124),(R u124 Z1405 124)⟩,(R u121 (R u105 Z2104 105) 121),(R u124 Z2690 124)⟩,⟨⟨Z880,Z3690,Z880,Z880⟩,Z1578,Z2276,Z2807⟩⟩,⟨⟨⟨Z425,(R u57 Z2956 57),Z425,Z425⟩,⟨Z1043,Z3882,Z1043,Z1043⟩,Z1826,Z2416⟩,⟨⟨Z579,Z3321,Z579,Z579⟩,⟨(R u57 Z1223 57),Z4078,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u7 Z1971 7),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u71 Z729 71),Z3524,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1452,Z4149,Z1452,Z1452⟩,(R u105 Z2152 105),Z2736⟩,⟨⟨(R Z921 u3 3),Z3733,(R Z921 u3 3),(R Z921 u3 3)⟩,(R u105 (R u65 Z1675 65) 105),(R Z2326 u125 125),Z2833⟩⟩,⟨⟨⟨(R Z469 u66 66),(R u57 Z3112 57),(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u6 Z1077 6),Z4026,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1846,Z2437⟩,⟨⟨Z619,Z3380,Z619,Z619⟩,⟨Z1293,(R (R Z4095 u32 32) u96 96),Z1293,Z1293⟩,(R u71 Z2004 71),Z2639⟩,⟨⟨(R (R Z791 u72 72) u96 96),Z3578,(R (R Z791 u72 72) u96 96),(R (R Z791 u72 72) u96 96)⟩,Z1491,Z2201,Z2762⟩,⟨⟨(R Z950 u67 67),Z3767,(R Z950 u67 67),(R Z950 u67 67)⟩,Z1720,Z2346,Z2853⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1822003 ok1822003)
