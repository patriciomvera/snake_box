import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2467371 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 106115288719529) (lf 67626341212251) (lf 3424613)) (node (lf 7969822186296669536392) (lf 139100905971885) (lf 15570878630) (lf 116560447045686)) (node (lf 99517145063587) (lf 1630279) (lf 8389566517) (lf 99517145063587)) (node (lf 12148170915) (lf 6107603027) (lf 3227913) (lf 12148170915))) (node (node (lf 1695903) (lf 7084382990303170461848) (lf 68725718605901) (lf 3506553)) (node (lf 981886983952629915) (lf 12819292319) (lf 15638012073) (lf 117660629778496)) (node (lf 100066833784994) (lf 110514274869385) (lf 140754200363224) (lf 100066833784994)) (node (lf 101716973740181) (lf 102762974708232082422267924) (lf 3457321) (lf 101716973740181))) (node (node (lf 46732801155093) (lf 855787295844221098) (lf 1826911) (lf 109961363914776)) (node (lf 8117414157133615939732) (lf 9445602263833815416992) (lf 8389501005) (lf 138552693194836)) (node (lf 8560118009301034123400) (lf 13893198019) (lf 141304224653501) (lf 8560118009301034123400)) (node (lf 101717107859607) (lf 103367511432038939215052822) (lf 3277117) (lf 101717107859607))) (node (node (lf 100615582834835) (lf 68723570810925) (lf 107598382910851810972958756) (lf 125355600674856)) (node (lf 88521290514584) (lf 55531042086981) (lf 974899) (lf 88521290514584)) (node (lf 15906218149) (lf 15906480325) (lf 8658067521) (lf 15906218149)) (node (lf 66524279136297) (lf 66526426865689) (lf 3424597) (lf 66524279136297)))) (node (node (node (lf 13020446866) (lf 136901614297257) (lf 104576584816600607743361050) (lf 3441009)) (node (lf 50031738724379) (lf 9298023808194401697948) (lf 7047258185) (lf 136351656640566)) (node (lf 125906229436579) (lf 118211393167559) (lf 8121147479) (lf 125906229436579)) (node (lf 12282388627) (lf 14698586323) (lf 3260685) (lf 12282388627))) (node (node (lf 10134659219) (lf 1414197357230645298) (lf 121510733455565) (lf 3375485)) (node (lf 4093911069) (lf 11806492703664571351072) (lf 136904835670185) (lf 138551351017536)) (node (lf 1333122668064743432) (lf 8560262142083443769540) (lf 1153058409375531192) (lf 1333122668064743432)) (node (lf 846777897163571364) (lf 121510599237781) (lf 3424565) (lf 846777897163571364))) (node (node (lf 117108257235091) (lf 855786745484361882) (lf 14967070879) (lf 1245208)) (node (lf 14966595743) (lf 6644342851) (lf 15906676909) (lf 136353804124246)) (node (lf 12550758563) (lf 1679437) (lf 140754468700348) (lf 12550758563)) (node (lf 855785096552530070) (lf 972895731106496662) (lf 3522881) (lf 855785096552530070))) (node (node (lf 118209782161559) (lf 106115557187757) (lf 130307766132901) (lf 102266661453876)) (node (lf 11476983971) (lf 125907571876035) (lf 811091) (lf 11476983971)) (node (lf 11879678120) (lf 14966989007) (lf 17249018049) (lf 11879678120)) (node (lf 66524816023605) (lf 119311441764505) (lf 3359063) (lf 66524816023605)))) (node (node (node (lf 11275534473) (lf 136902151184565) (lf 999920078253867210) (lf 3391859)) (node (lf 102814874558611) (lf 106115691405471) (lf 8121032777) (lf 116560715481146)) (node (lf 125906229502117) (lf 13893165251) (lf 113643749955258445950943320) (lf 125906229502117)) (node (lf 1482805) (lf 14430134467) (lf 3162395) (lf 1482805))) (node (node (lf 10403111059) (lf 105016045559979) (lf 139103053766813) (lf 3473789)) (node (lf 10537361557) (lf 106115691421857) (lf 1933482) (lf 125357748158536)) (node (lf 101716168335497) (lf 8560262142083443753096) (lf 2072701) (lf 101716168335497)) (node (lf 846777897163456660) (lf 990910679573217428) (lf 3359031) (lf 846777897163456660))) (node (node (lf 117108525703317) (lf 68723570860085) (lf 6778806339) (lf 98967321215016)) (node (lf 12819095703) (lf 13624729795) (lf 139104127590573) (lf 2031736)) (node (lf 1351139265865949220) (lf 14027432139) (lf 2097374) (lf 1351139265865949220)) (node (lf 1515577) (lf 48934106603593) (lf 3342661) (lf 1515577))) (node (node (lf 963857191877664914) (lf 139100906021045) (lf 129757943210148) (lf 117659824472116)) (node (lf 1351717) (lf 125907840344261) (lf 1728691) (lf 1351717)) (node (lf 3691421747) (lf 999913480378728646) (lf 3187075) (lf 3691421747)) (node (lf 35737953443865) (lf 136903762026697) (lf 3490135) (lf 35737953443865)))) (node (node (node (lf 1417373) (lf 106115288604825) (lf 1810525) (lf 3408249)) (node (lf 120409073901723) (lf 12953575583) (lf 15638241481) (lf 125356808634426)) (node (lf 100616656707747) (lf 1646665) (lf 113643749955258445145505848) (lf 100616656707747)) (node (lf 93091568025198314593337380) (lf 8043744303020015894674) (lf 3227941) (lf 93091568025198314593337380))) (node (node (lf 7748434236364146507923) (lf 105015911276715) (lf 995415378645057692) (lf 98966247473176)) (node (lf 14832378013) (lf 141300197728433) (lf 1941613) (lf 119860995244116)) (node (lf 128104447385737) (lf 13893214411) (lf 114852675792889672658419772) (lf 128104447385737)) (node (lf 11437512781245968695318) (lf 1761367) (lf 3506487) (lf 11437512781245968695318))) (node (node (lf 954848893111279762) (lf 35738221977629) (lf 59930162520133) (lf 116559507521576)) (node (lf 158331889221656) (lf 1613893) (lf 1007733) (lf 138555109113976)) (node (lf 15906218155) (lf 14027432133) (lf 1818814) (lf 15906218155)) (node (lf 35737953558569) (lf 48934106505241) (lf 3211601) (lf 35737953558569))) (node (node (lf 84628054252200188107194376) (lf 106115557138589) (lf 15637995687) (lf 138550545711156)) (node (lf 55528894308389) (lf 1026932878649893058) (lf 8121131093) (lf 55528894308389)) (node (lf 3959873587) (lf 14027440332) (lf 3482023) (lf 3959873587)) (node (lf 106115288719541) (lf 1117012018962530504) (lf 3342685) (lf 106115288719541))))) (node (node (node (node (lf 1335443) (lf 106115288719513) (lf 104576584825608357357961290) (lf 3457381)) (node (lf 7969822190145161576584) (lf 139100905971869) (lf 1622182) (lf 117659958689846)) (node (lf 125905424130211) (lf 179225227747394) (lf 7852564565) (lf 125905424130211)) (node (lf 12148170899) (lf 5704933395) (lf 3178765) (lf 12148170899))) (node (node (lf 1687710) (lf 9150449853405433495704) (lf 68725718605853) (lf 3539321)) (node (lf 1286173) (lf 864796144299327646) (lf 136904835899593) (lf 1572928)) (node (lf 1384489) (lf 128107132035269) (lf 140754200363192) (lf 1384489)) (node (lf 99517816152213) (lf 102762974726246480931749908) (lf 3391789) (lf 99517816152213))) (node (node (lf 46732801187861) (lf 855787295844221082) (lf 122610245099727) (lf 116558433779736)) (node (lf 10805829787) (lf 1597507) (lf 8389500973) (lf 119861129461846)) (node (lf 8560118009301034107016) (lf 14698537163) (lf 141304224522429) (lf 8560118009301034107016)) (node (lf 100617327796375) (lf 122609976533143) (lf 3350935) (lf 100617327796375))) (node (node (lf 118207768879251) (lf 68723570810909) (lf 107598678058756990325784612) (lf 136350717116456)) (node (lf 105563922088092) (lf 11953868503918762827842) (lf 1007715) (lf 105563922088092)) (node (lf 15906349229) (lf 15906611405) (lf 8658034753) (lf 15906349229)) (node (lf 66524279136281) (lf 66526426767385) (lf 3473749) (lf 66524279136281)))) (node (node (node (lf 40134926082057) (lf 136901614297241) (lf 122610379350219) (lf 3457393)) (node (lf 50031738707987) (lf 9298023808194401632412) (lf 7047258153) (lf 138550679928886)) (node (lf 99517413531813) (lf 13893181639) (lf 8121147447) (lf 99517413531813)) (node (lf 12550824099) (lf 14295916739) (lf 3326221) (lf 12550824099))) (node (node (lf 10403094675) (lf 11585104750433446281242) (lf 139103053766869) (lf 3391869)) (node (lf 4093878293) (lf 1441222253865304096) (lf 1117020815994978472) (lf 116561655005256)) (node (lf 10920940896786378424328) (lf 8560226109437932765320) (lf 8389615707) (lf 10920940896786378424328)) (node (lf 846777897163571348) (lf 119311307415701) (lf 3473717) (lf 846777897163571348))) (node (node (lf 99516339626131) (lf 1548349) (lf 14967038159) (lf 125354526933016)) (node (lf 10671579287) (lf 13356277955) (lf 16980484301) (lf 138552827412566)) (node (lf 102266125508770) (lf 5167996997) (lf 1153060608667254972) (lf 102266125508770)) (node (lf 828762948696850582) (lf 999917878962077846) (lf 3547567) (lf 828762948696850582))) (node (node (lf 118209782145171) (lf 139101174472891) (lf 128108474179749) (lf 105565196386356)) (node (lf 12013854883) (lf 117111747289283) (lf 811059) (lf 12013854883)) (node (lf 12886352044) (lf 13893198023) (lf 141304224751809) (lf 12886352044)) (node (lf 31339638497305) (lf 136903762043081) (lf 3408215) (lf 31339638497305)))) (node (node (node (lf 13423018121) (lf 101716973658265) (lf 999920078253867162) (lf 3424627)) (node (lf 120407060603027) (lf 12953575611) (lf 8121032745) (lf 117660227125306)) (node (lf 810742502202319010) (lf 14430036163) (lf 113643749955258445950943288) (lf 810742502202319010)) (node (lf 29140480991253) (lf 14430134419) (lf 3277083) (lf 29140480991253))) (node (node (lf 12013723795) (lf 105016045559963) (lf 139103053717709) (lf 3539325)) (node (lf 12684861595) (lf 141300197744829) (lf 15839346858) (lf 136352864600136)) (node (lf 128105521160359) (lf 1663051) (lf 68727329235005) (lf 128105521160359)) (node (lf 1499191) (lf 972894631594852500) (lf 3408183) (lf 1499191))) (node (node (lf 117110136316053) (lf 68723570860077) (lf 6778806307) (lf 100066832859176)) (node (lf 14966579351) (lf 14161600707) (lf 1135037413527748780) (lf 2064508)) (node (lf 11879686315) (lf 13758980293) (lf 2097342) (lf 11879686315)) (node (lf 35737953558581) (lf 66526426882133) (lf 3162439) (lf 35737953558581))) (node (node (lf 963870386419851410) (lf 139100906021037) (lf 127558718357668) (lf 1474612)) (node (lf 55528894275619) (lf 125908377215173) (lf 1720498) (lf 55528894275619)) (node (lf 3959857203) (lf 1712209) (lf 3219847) (lf 3959857203)) (node (lf 66524816023593) (lf 119311307448473) (lf 3539287) (lf 66524816023593)))) (node (node (node (lf 1679517) (lf 136902151184553) (lf 51133398294605) (lf 3424633)) (node (lf 120409073868947) (lf 105015911309471) (lf 15638241449) (lf 138550948364346)) (node (lf 11342766243) (lf 99135754527527676485877828) (lf 113643749955257345633878072) (lf 11342766243)) (node (lf 93091568025198314593337364) (lf 1744981) (lf 3375401) (lf 93091568025198314593337364))) (node (node (lf 1220629) (lf 105015911276699) (lf 1135028616763703452) (lf 100065759117336)) (node (lf 12684861589) (lf 141300197728417) (lf 8389501029) (lf 1736788)) (node (lf 6789194545579406164104) (lf 13758980291) (lf 114852675792889672658288700) (lf 6789194545579406164104)) (node (lf 1396180759429439510) (lf 103367511432038939215151174) (lf 3522871) (lf 1396180759429439510))) (node (node (lf 1237015) (lf 68723839311925) (lf 55531981545509) (lf 117659019165736)) (node (lf 158333969637404) (lf 55531042021443) (lf 958563) (lf 158333969637404)) (node (lf 11879686309) (lf 14832771277) (lf 2105473) (lf 11879686309)) (node (lf 35737953558553) (lf 66526426882073) (lf 3342673) (lf 35737953558553))) (node (node (lf 119307280490633) (lf 139101174472885) (lf 1900742) (lf 102266795671606)) (node (lf 55528894341157) (lf 1026937276696404162) (lf 8121131061) (lf 55528894341157)) (node (lf 3691405347) (lf 14027423944) (lf 3514795) (lf 3691405347)) (node (lf 101717107974313) (lf 977398781112287384) (lf 3514795) (lf 101717107974313))))) (node (node (node (node (lf 1597587) (lf 136902151184567) (lf 104575551798932480008470554) (lf 3285391)) (node (lf 7969822190145161560200) (lf 7084401006900703232156) (lf 1908841) (lf 1490998)) (node (lf 99517413499043) (lf 118210990497987) (lf 7852564533) (lf 99517413499043)) (node (lf 12550856883) (lf 6107619411) (lf 3195149) (lf 12550856883))) (node (node (lf 1204243) (lf 1531963) (lf 68725718556749) (lf 3187075)) (node (lf 2214830107) (lf 1581121) (lf 136904835899561) (lf 125357211287616)) (node (lf 1333122668064743460) (lf 128107668906181) (lf 140754200232120) (lf 1333122668064743460)) (node (lf 101716973625493) (lf 121510330785941) (lf 3457325) (lf 101716973625493))) (node (node (lf 86321931657363) (lf 855787295844155546) (lf 14967070935) (lf 117657945423896)) (node (lf 10805829783) (lf 5033730115) (lf 16980484325) (lf 1753174)) (node (lf 11611234467) (lf 14698504387) (lf 140754468831452) (lf 11611234467)) (node (lf 105015642742935) (lf 999917878962176198) (lf 3408193) (lf 105015642742935))) (node (node (lf 100615985504407) (lf 95507501207548606221221916) (lf 107598678076773038304034852) (lf 138549740404776)) (node (lf 11208532131) (lf 11953940561512800755778) (lf 1007699) (lf 11208532131)) (node (lf 8707709976289488486564) (lf 14027448523) (lf 17249050873) (lf 8707709976289488486564)) (node (lf 35737953542185) (lf 119311441764553) (lf 3490133) (lf 35737953542185)))) (node (node (node (lf 145140366901257) (lf 106115288703145) (lf 121510733439179) (lf 3482023)) (node (lf 1270046982634954770) (lf 9298023808193998979228) (lf 66527500738633) (lf 105565599039546)) (node (lf 125905692598437) (lf 14430052551) (lf 7986667575) (lf 125905692598437)) (node (lf 12550824083) (lf 14295916691) (lf 3490073) (lf 12550824083))) (node (node (lf 12013707411) (lf 1414197357230645274) (lf 121510733455517) (lf 3416479)) (node (lf 6241624093) (lf 1441222253865271328) (lf 15906463915) (lf 117661166649416)) (node (lf 92919941079177) (lf 8560262138234951729288) (lf 8389615675) (lf 92919941079177)) (node (lf 828761849185206420) (lf 121510330671253) (lf 3506485) (lf 828761849185206420))) (node (node (lf 117110136283283) (lf 35738222026805) (lf 14967038111) (lf 136349643374616)) (node (lf 12819095707) (lf 13624713411) (lf 16980484269) (lf 1785946)) (node (lf 4094009381) (lf 6241787981) (lf 139104060407996) (lf 4094009381)) (node (lf 855785096552431766) (lf 999917328870719638) (lf 3195205) (lf 855785096552431766))) (node (node (lf 118209782210711) (lf 103916399665325) (lf 130307497435301) (lf 109963242962996)) (node (lf 12013887651) (lf 125908377182403) (lf 679987) (lf 12013887651)) (node (lf 12886352040) (lf 14966972619) (lf 141304157634752) (lf 12886352040)) (node (lf 66524279119913) (lf 119311441666201) (lf 3424599) (lf 66524279119913)))) (node (node (node (lf 13423149193) (lf 136901614280873) (lf 999920078253801626) (lf 3252619)) (node (lf 120409073885339) (lf 106115691372703) (lf 7047028777) (lf 119859250413626)) (node (lf 1026915284316102818) (lf 14430101703) (lf 113643749955258445950812216) (lf 1026915284316102818)) (node (lf 33538661720085) (lf 14698569923) (lf 3211553) (lf 33538661720085))) (node (node (lf 14161207443) (lf 103916399648939) (lf 139103053717661) (lf 3383707)) (node (lf 14832345243) (lf 141300197744825) (lf 15839346858) (lf 138551887888456)) (node (lf 128104984289445) (lf 181424519471170) (lf 68726792364093) (lf 128104984289445)) (node (lf 1396180759429439538) (lf 990909030104334484) (lf 3424567) (lf 1396180759429439538))) (node (node (lf 117110136348821) (lf 68723570860061) (lf 1876069) (lf 105564391079976)) (node (lf 14966841503) (lf 14161633475) (lf 1657395038865129552) (lf 136354743648356)) (node (lf 11611234469) (lf 14832738507) (lf 17181687998) (lf 11611234469)) (node (lf 31339772813337) (lf 48934106603545) (lf 3457353) (lf 31339772813337))) (node (node (lf 1253401) (lf 139100906021021) (lf 129757741613220) (lf 125356405981236)) (node (lf 29140078370853) (lf 125908377247941) (lf 8389599349) (lf 29140078370853)) (node (lf 3557187619) (lf 5436448841) (lf 3416479) (lf 3557187619)) (node (lf 66524816023577) (lf 136903762026649) (lf 3359067) (lf 66524816023577)))) (node (node (node (lf 1679533) (lf 136902151184537) (lf 68725718605909) (lf 3449251)) (node (lf 837756402579759250) (lf 12819325111) (lf 16712016073) (lf 109964048269376)) (node (lf 12282306727) (lf 99135754527523827993837576) (lf 141303956185305) (lf 12282306727)) (node (lf 93091568007182266614972436) (lf 102762974726248130400632900) (lf 3408169) (lf 93091568007182266614972436))) (node (node (lf 29138736029715) (lf 105015911211163) (lf 1135028616763637916) (lf 102264782405656)) (node (lf 14832345237) (lf 7121298999747529801888) (lf 7315693645) (lf 125358553464916)) (node (lf 8560081976655523119240) (lf 14698520779) (lf 114852565098911132447113276) (lf 8560081976655523119240)) (node (lf 101717107957927) (lf 103367511432038939215151126) (lf 3359035) (lf 101717107957927))) (node (node (lf 47832447000599) (lf 68723839311917) (lf 107598678076773038304280644) (lf 119858042454056)) (node (lf 106113677910169) (lf 55530505183301) (lf 958515) (lf 106113677910169)) (node (lf 15906250925) (lf 15906513101) (lf 8658067577) (lf 15906250925)) (node (lf 66524816023607) (lf 66526426865737) (lf 3375445) (lf 66524816023607))) (node (node (lf 6789122479188201341064) (lf 139101174472877) (lf 1900710) (lf 105565330604086)) (node (lf 10773132750418941878306) (lf 1026937276964839618) (lf 8389566565) (lf 10773132750418941878306)) (node (lf 12282405043) (lf 1728595) (lf 3547567) (lf 12282405043)) (node (lf 101717107974297) (lf 1117012018962432152) (lf 3375461) (lf 101717107974297))))) (node (node (node (node (lf 1597603) (lf 101717107875993) (lf 104576584825608357357961242) (lf 3408241)) (node (lf 1269787) (lf 9298023808194401697964) (lf 8121032805) (lf 125356540198966)) (node (lf 125905692565667) (lf 13490512067) (lf 7852433461) (lf 125905692565667)) (node (lf 12282388643) (lf 14430150867) (lf 3244301) (lf 12282388643))) (node (node (lf 1812111379) (lf 1414163272303001626) (lf 12839492372788972978204) (lf 3219847)) (node (lf 1946378261) (lf 1441222253865304120) (lf 128108474212521) (lf 136352327729216)) (node (lf 10920940896786378424328) (lf 128106595131529) (lf 136904768684216) (lf 10920940896786378424328)) (node (lf 103915996881045) (lf 121510599237829) (lf 3391797) (lf 103915996881045))) (node (node (lf 99516071190675) (lf 846779546229620890) (lf 14967070927) (lf 119856968712216)) (node (lf 12819112095) (lf 5570601027) (lf 15906676941) (lf 125358687682646)) (node (lf 12550774955) (lf 981897982156300482) (lf 140754468831420) (lf 12550774955)) (node (lf 855785096552530086) (lf 999917878962176150) (lf 3440961) (lf 855785096552530086))) (node (node (lf 118208171548823) (lf 106115557187765) (lf 130307766132933) (lf 100067638165556)) (node (lf 11476967587) (lf 117111478853827) (lf 1007667) (lf 11476967587)) (node (lf 106114751766697) (lf 14027448519) (lf 17249050817) (lf 106114751766697)) (node (lf 35737953542169) (lf 136903762043093) (lf 3539285) (lf 35737953542169)))) (node (node (node (lf 110512261243017) (lf 106115288703129) (lf 122610245066955) (lf 3359091)) (node (lf 102815008792731) (lf 106115691405495) (lf 66527500738601) (lf 109963645616186)) (node (lf 125906229469349) (lf 118211393151171) (lf 2039929) (lf 125906229469349)) (node (lf 6863008549520194945170) (lf 14698602707) (lf 3522841) (lf 6863008549520194945170))) (node (node (lf 14161191059) (lf 105016045559987) (lf 139103053766861) (lf 3441021)) (node (lf 10805813403) (lf 106115691421873) (lf 1933514) (lf 1638472)) (node (lf 128104447402149) (lf 8560262142083443769480) (lf 8255135803) (lf 128104447402149)) (node (lf 846776247694688404) (lf 990910679573217476) (lf 3522869) (lf 846776247694688404))) (node (node (lf 99516339658901) (lf 68723839311931) (lf 1004422578034032798) (lf 138548666662936)) (node (lf 14966579355) (lf 14161584323) (lf 139104127590605) (lf 1867876)) (node (lf 7315365933) (lf 7315497029) (lf 17248805055) (lf 7315365933)) (node (lf 855784546461073558) (lf 1777753) (lf 3227973) (lf 855784546461073558))) (node (node (lf 819742003801809042) (lf 103916399665309) (lf 129757943210180) (lf 116560312827956)) (node (lf 801734203301724323) (lf 117111747322053) (lf 111830139851395718072385586) (lf 801734203301724323)) (node (lf 1466419) (lf 14966972615) (lf 3162371) (lf 1466419)) (node (lf 66524279119897) (lf 136903762043033) (lf 3473751) (lf 66524279119897)))) (node (node (node (lf 147339658756124) (lf 136901614280857) (lf 999919527894007962) (lf 3375481)) (node (lf 102815008776339) (lf 12953575607) (lf 16712016101) (lf 1523770)) (node (lf 1026919682362613922) (lf 963883583378350274) (lf 113643491687329514818043960) (lf 1026919682362613922)) (node (lf 93089501971846011145191444) (lf 14698569875) (lf 3277089) (lf 93089501971846011145191444))) (node (node (lf 14161240211) (lf 103916399583387) (lf 1135028616763703500) (lf 92369177608216)) (node (lf 12684894365) (lf 141300197744801) (lf 1654954) (lf 117661971955796)) (node (lf 128105521160357) (lf 120410416455883) (lf 114852675792889672658419804) (lf 128105521160357)) (node (lf 11437512781245968695318) (lf 990910679573102740) (lf 3473719) (lf 11437512781245968695318))) (node (node (lf 810733705035423890) (lf 35738221977645) (lf 57731139264549) (lf 109962437656616)) (node (lf 1318945) (lf 945866985711370435) (lf 974965) (lf 138553766936676)) (node (lf 12684992683) (lf 15906480331) (lf 17181687998) (lf 12684992683)) (node (lf 66524279136309) (lf 66526426882121) (lf 3342667) (lf 66524279136309))) (node (node (lf 84628054252196339615170568) (lf 106115557138605) (lf 1062977070777794724) (lf 136351522422836)) (node (lf 55528357437477) (lf 954875284611965122) (lf 8121131109) (lf 55528357437477)) (node (lf 3557187603) (lf 184723389907016) (lf 3449251) (lf 3557187603)) (node (lf 66524279021593) (lf 136903761928345) (lf 3391835) (lf 66524279021593)))) (node (node (node (lf 13691617436) (lf 136901614182553) (lf 51133398294557) (lf 3473785)) (node (lf 981871590655615122) (lf 12819325087) (lf 16712016041) (lf 116561118134336)) (node (lf 12282290339) (lf 128106595147973) (lf 141303956185273) (lf 12282290339)) (node (lf 93091568025198314593222676) (lf 102762974726248130400632852) (lf 3424553) (lf 93091568025198314593222676))) (node (node (lf 46732801122323) (lf 102816351084699) (lf 1135028616360984732) (lf 105563317338136)) (node (lf 14832607389) (lf 9445602264933595545776) (lf 7315693613) (lf 136353669906516)) (node (lf 8560118005452542083208) (lf 120410416439491) (lf 141304224653533) (lf 8560118005452542083208)) (node (lf 105015777091751) (lf 103367511405016791359471638) (lf 3391803) (lf 105015777091751))) (node (node (lf 87421443301523) (lf 68723839311901) (lf 107598678076773038304280612) (lf 1376296)) (node (lf 106113677893785) (lf 55531042054213) (lf 1007735) (lf 106113677893785)) (node (lf 12684992677) (lf 14832738501) (lf 70926889590849) (lf 12684992677)) (node (lf 31339772715033) (lf 48933972287513) (lf 3391829) (lf 31339772715033))) (node (node (lf 7969714099905612644488) (lf 139101174472861) (lf 15570878630) (lf 109963377180726)) (node (lf 95119098552483) (lf 1026937276964864197) (lf 8389566549) (lf 95119098552483)) (node (lf 12550840499) (lf 5839167571) (lf 3383707) (lf 12550840499)) (node (lf 136901614297269) (lf 1794139) (lf 3391845) (lf 136901614297269))))))
set_option maxRecDepth 524288 in
private def p2467371 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17942bd85ad0bbe15d430c81c30aca1b421bdc1950e4a052429586cd068a1d0c004809b08250b0e3928195095a0b0c369854b0462154a161c52b0d9a08fe3a18550846f0db401141958e4a05240a384e509c6137c26c8237047e13c427087270d8a1b3429586d3095e12e438884cb098a1b3c1618243053e0a7414980230d0a1a8c3a78009005e0e3435d81950d5e0dec16f83d1091211742fe86030afe15e42f485e30e92106420085490776153c1808370832b14ac36986c5032a10642e98548832b1aec36784b90d8a139427184d90e8e156c29f856501821b4436e80d7090e077437186190c3615d42bb85df0bfe171c1cf845f055203c40ca87508e8f1aec36786c50aa20dbc3a3874d0e511d4e2bc86028e9b1b3c27184d908f61d34254845f0cbe045407c8751835e19ca3a7c6c509e2138c26c838b05a61aec2e98549083202f4394874708f61d3422e845f05be03c435781af095219cc07c865e8e9b180c2bc85e30e921274357474b80ba06da3a4c4e509b20b7c1e8839c8e371c6c2f44747890a11ea394c4e709be136436886dd090e077438c85168ba7139c26f85650da20774181c7190dc50b0e3928149047e1c9c366852b0da612bc26286cf0e22028c25c84e10d8a13c411b84e509c6137c26c823d006e023c05885530ab20024394856708820b0c1c586d10d461aec36e84870dc6185c30c857f0aea17a42ff83bb08ba117c16f82e101e206bc33980fb002e160c2b885d306051d161b184ae847f1c943a2823f09e51d1639287450e7e15623a2c2370e4a1d0c366852b0da61d143a3854f0a911d1e39281490e861b3429586d3046e12bc26286cf09721d1422084e509c6137c26c82430aa606140bf818d0ab6159c2b286850ce6002435186d103a6121c37d86170c3215fc2ba85e90bfe117416c82d706020dbc011844d0d8a0eec1e783af0db91d16257853f0aa61cfe11c84f2846f1c940a482370e7e1b4c29586cd0e4e105c3a1c4490e83111c011473f8e7a12ba395c1d103a60724342471b8afe1772000c00101f61c6a393c397072a0022217c42f003d1c96392873f096e1cac123818b031a1c9c004472b8e7e12dc258873d0da614ac39586cc8e7f1c9414f8245049213c40c5818d00121cec25a873d0da614ac3668449082d1cf613a87108e770d1419d86cd0a561b4c39cc27504e6007a39bc18b0e6b063400447258e4a1cce0598731896212dc0b18357003d1c96392809b01221b34295872d0da51c9639280990e5612da392c7250da2139c26f86cd0a561b4c39880090316090414e829309621a1435184c503ba1b3c2b187190df516c62bf85b103691cc63988727096d1cc6366852b0da6023c396c71109611c96396818b0476002439786cd0e5214ac06787250da51cbe1a284b68e5b090406684b70e521cae1a180228e531b3404f852b016a1b4c2b285488e4f0d0401147258aca1552391c0170ae616122b7c56f00011c861a284b48e3f00fc021871d80021c6e00b856f0c4a160a38cc1b50e2f185c38ac6350b611c4e243845e8e231334265801e8e1f0d0c22384108e1b05fc13382428e1713ec0cc470989761c1e12d85388e0b0c341e2470385be1aba19fc33f05ad1c0629b851b8aee18ba28cc2cd095d135e28d84d70a31070e2b385650d461b8c36281c303a207740f981f503d21a1432f86490ce601a40be811d039513861c883930011070e2b285670d461b8c362855b09c21aec0e183910726002438084850922124c357865f061a046c23f470189f2144c28d850b07ba1a14357811f0dff0c3424141c389f215942b386a30dc6070c36246fd80d20f220e1c55b03861a142858513090a124435786f9861a11ea0e1c55b03860f3c28d84850922124c357865f061a1ba608e847e89c315942b386a30dc61b142ad83870dd2135c270850b0d0a1be436784870a360f3c0e1c4f30312061c00483130792070c24146f989e605f40c28189030e19cc34b8009049a0bb40cc819b01e200ec23a853f07691ba61c3855b0df61b3c37486f90ab6146428983cf09f619cc27981810306002417683af0a7e11d237dc4f7090e144a374c3870dd2146428983cf09f619cc27981090306068c00486f785da0eca374c4850922124c357865f061a0bcc1f2832d0dcf04b423f46e38ab60ee428486e70dd21bdc1c5838d00121b8c289848709261b3c32f81030df11b8e284855b09ee13ec367867302121be428c83cf07b61b8c32482f300a611d429f83b68df31214248847305e61aba37bc6dd0d7613e428a46e983a207740f981f503d21a1432f86490ce61ba437b86dd0a22121424384910d9e1abc08e810f001e04fa37bc4f107160e3402986f5801204040d646e989e21ba2373c6e703ba07a434286f38ce61bbe0be84f28dd313dc27c86cf0dde1aea373c5090772156c3798485090e124424986cf0d5e197c37485150dba1b9c179853f08dd1ba627c84fb0d761ba433946f38a12144c28c84fb0ce613dc36783b9079e1b741ed86e30c920bcc378c05307651bbe087805303591ba6179810f08e51b8636f86e10dd2043c376c67d0dd707cc32946e98dc207840ee810f0ca91b9e1e786dd075e0bcc372c6c50dc70f5c35746e183a206a436fc6df0cfa07a433346df83ae077433546dd8da21aec1e986c48db7144427b84f90d79) (ReplayFast.packedGroup 6 0x208e183847a904303ac07482408c5718b43158538903f0314039481d8292090240dc305078920660c28812902f0e1435c473384921ccc1204815897212c2171c45f08c211441714813823a071a3e7c11f039d100606880d5080101de03b865f00161aba14dc18509e60904123829b0f9d204621a8433003d203e0d681a901760162406c29500ca0722405c1790369184630884ee8cf705cc0b8867a90130e1c1f383b0900f1564402c551052615b2401c4bb0a6d20060b981988fff13fc25d82df0a6e11941ce45e18c3a17823fec18509e5180630e86008fc70f943f145bb8b9616ea3fdc05b07991fe608784748fef046c23e47f5892e11f23f9c25b0a0214ea305c60d0c151fc60bf84f28fdf13e424883dd0fdb09d43d0839c8fd7060c27947e9870e0f122f2c10f093611ca2d6c5e50b5a066a1ccc003000e0e623f3c49b08dd186e30d85108fcb15942a847e3870e1c120dbc05b036d1f8614e85528aeb18ac2ba87df8b8a0a9a3eec5690aa51f6e125853a8fb314b4128853a8faf102c25745a18a5a16823eac4f50df612ec30d47d380a602123e8c17103311e6e1f7879a8bf70fac29345b58c3a16d22f8c4f907c201042bd85168b7317c42fd85b88f9b14343e647c38a0e1f0a3e7c037013d1f3602e83bc8f970dfc1ce47c9872e02723e3c37f073d1c4e0e1845e88ff047c23f45c989ee1c4a2bec57d0b91146e28d86008f8b05c40db42a9849a0aa2380c4a108f5160e2c180168c371c0430d47c386fe01041cf4571891a0b7c22e456f8ae215ba2bdc6210af60e7a3e0c25b0abe14ea3dfc0410335110e1c7844285130b341a982fc850f0a2400c82868f7b03940e081ac8f770e2420947b9806601ba370c27f0dc11ede1ae835908dd1ed610081c68f670d7c17b47b187d61b123d7c35f05f91eb613e84cf09a210bc00f87ab84fe152213ec5450a8e09f42174079801601e2217c431085d1ea613d81aa8f2b0c2c23d45af8b5e1e5428947a785d211ca3d2c4910a21175630685d48f47047c0e547a18bbe18623cfc15f003d1e761f785268bdb18742f645e98c6a17a23cdc2170a491e6614b85528f2f142c0da47958afa188a3c9c17f04ce06a23c8c1ff0a4d1e3e13d85488b3f18742cf478d8f0e14ea3c5c2f308dd1e2614b87288f0f146c2d444658a361782230c46109b611923bac28f0ee91e1608e847c8f07061414e82428f03112c2a845fd823a17f23bfc5a70b891df610885248b4f18b42d345ff8c5a17fa3bdc7150b3516362fd858c8c4b0bcc23945778aee186a2c8c6250b211de627a85148eef09c41214775830a07223b9c5090a291dc630d85770b8e0a9a3b7c2f5003d1db60be81ff03911686127853a8af315e42d0476b849e0a9a221c4430ed30d0c20b47678ace15423b2c4d1003d1d8e24f87618436148a3afc11d040207323aec4450ab11d6e29d87598c321d5e316862a8eab125c23d475187ce14923a7c3e70e9b125c29347498422148a3a3c3eb0a411cee149870c8e570e1c377472982fa07e40e447258532155a301c4fb0c051b8e2be85ae8dc309f400f46038c3218b42d3819c8bfb05f40fd81ca8af715ec2f245ad8bf616b22efc62d0bbd178e10a85268b7b11141e6419f840a148a0cbc19709ba067a2bfc57f0b79174e10285248b470c342c24595898a151a2c2c38707ca0f220cac1950b4d15ce0be81ff0395152e27d85168a8705cc128819889cf0d7c00f43ab85ea0eac26cc1af080b09e413b801e84d70d541354401870e0f9c1e3437b88e611c41b082f68607052425b427589f21442135c3570a89070e2ff81958c5a186209cc649008219ca09bc03b073d0366392827500460a7c1bd86d304d61aec0ca84010d8a036436784ad09ce13642ac85530e86034c2b385650d461b4437186190aea169c09b854d04961cec11a8271068e19cc1a9872b033203c423a41378e4a09d4011829f032a1564220826b06f61b4c20085530aca1b7426f84e50d8a159c35186d10dc6185c2bf85e9077a070c06980c9019e1aec06c86cf095a05240a384d90832150c1ce839f04860b6401d818502fe11d423786850226017409b813900fa192213ac37b0da609ac35d8725032a100436280d90d9e12b40a4814709ce137c19c8341003e002413a8091031a151c12185670aca0a7435186d10d0a1b84181440182921384161802306d60d041b683cd001200cc27942c3853e11342ac426b86f61b4c0ca8725028e09ac1aa8435003d09ae1bd86d30e4a065425681490a9a1cec11a8009046f0e3427940d98e4a06540a3837b0da608dc13a801f0672008c1aa834904e219cc13586a3046208d412584e709b20b0c2ac855b0aca034c368872b0dc6186430d85750aee169c2e3819b0332010c02080fb002e16142b9859501b20aa211bc37b0da61c940ca84ad0a9a0e6c1dc837b0da6065411b8293053e0a7435180230d0a0db42a885650e5108de392819506f61b4c0a38355003e02d421886cd014608dc20c839b07720ccc27284d9044a154c12185590ace15940bf84410d461b4436e8673073e0e74371803f05c2185c30c857f0aea17d42d18405011a16442b88583002e12fc12b80fb02a10dee0ca87250292051c29586cd068a0d0c19e87270012008c00f837b0136063414f80bf048508de0ca81c30aa6154414f82368387)) (q (ReplayFast.packedGroup 6 0x6a4136c26d04de007a494c181035a06a4238847301760d84493c163003d178e24f85e28f870f543e1492586c602fc00f49238e220a0c2a447258ace11363c08023089a1c923b1c5690ec523360c18181001205f40bf884f06ae0b341688483024217942694849806a212226dc4db11990c9619287b2924315b42a9491f817e02d4122491d86c20be248dc3f300fd24661a98346846b055c11a49178166027240cc15502950b6e13d80b90a91000617082db00011e1e100828f10310e863d083a08a871e1c2a149158ee2135a489c0cb00e1244624581248fbb0a5c3ee490f8ad2148a486c4470ab1242e14e85588ee70f4c3b94909854e14e43ab85c4920f14b429c48ed89f623b21a6c34d09a9241628685b50375240e13881ae92030f543e648ff89fe1074295853a91fb0e0420e839e91eb05c447a40f584ae03d40cc48fb8c2e1c5440548f982e223da441c3e9110523de38c85148aeb15d43f942a983a60aa247ac1d3036923ce24f8526916314044508538811b04842414027804e0232130c2611161109621285368b8305c40da42658b121704132458b8b16185a478c26704810ab627c87c681530ab405482a691df02b405587c6846b08d40a548ed84a2209a475c0fb04ae1c2a22cc7570a6e177c2fa8459073923a627d848f01f21c4e389851291cf019c071456f88a2114c2b748e582d6050a3a5c50d0e95238e0428081018a038a44ac32d112a0cc238ec2e105b61c72470c29f0892156246fc2930aa5237606682a291b71324263801e91b3085c46bc05303551c1e280870691ab0a04141801e89cf151c2a282810506139a469c5470a8a11c405f879e8b5b0dfc1ea80410b5a0e82468c10f08e117361bb85cd0bb10d3629c853704be09741a685da919f18042d4845f119b13ac0cc48cb83fe07f442048c981b214bc34b40f38a5a036434b400181e600020bac45302ea17d2463c1ff038d1e4e107879290e715a443948c5819601ba461c3b1076602fc3b748c1801e0cb245fc48f0a25229e17788a68b5f07b42d748bd87c60f6436448bb863e0b2c17c48b985a20dac18b4765899e1d922edc377002e176a45bc41b073922d612682a69167094c458c4c30a7122462628499112212c2457c2cd06a60be22e6c5cd0e4603dc17148ad89321e2a455c579024922a62fb84b0914f0e1c1f283ae914b0fa41d8460587ee1812451c47108ea128c17b47878f0e1f623dfc1eb0f7d22863c3819a913f0bcc1d9489d86fe0eea44dc49d0df118461fb8610913306240c38008912f12bc29f84108e0b0fac382489586ce0de2449c4750bee12d2448c5f708e1223e1cb818909e522360c384f2863b002c18e488b816200ac02b488989321be2443c4c50a992216262847491070e1c1d948818172021228dc51b0a7111de179847690ff0bcc1d7438385da0eba0cac1950a2900fe1c1803f073d10c63aa831306f5049e074814a801b0034093427d88621c4413e487d80d20fb418683c890f70c5401147ab859217d2218c4310f5521ce10e887290f305142584801801604a22d7c0f9091e16bc400487781f2118243ac7110a8d15ee2bd851490e70fbc29247df8fbe183a438c4930a2521be03483c690db11cc2378161022521ae03481c890d31aec1e886ae90cf0e2c17682d690cb0fd410585248117022c38e47df849a169c3ef486387ea218a430c49d0a411b86430843508661c44370854690c7087429248618a8a152413fc27f0e210ef61c283bc90bf217c0f981e90ca1217e32a81ed0cd5194e32981e103da199a329c65103ae194a307c24d0c1d2176225885b889a008a42cc36906de0cba399c1490e65215e02a82790355215642a865303ee18ea42ac1e303c218da064c0c901c1214e17a847490a30db4427c4b702b2052a426c36f06da0b5a425c38b09e521260698070908f1b4435783e30c91210642086d0908b060427948439086194c0ed8636908707c40ec863a90831b141ed8648907f20f421e83ae907b0ecc05e83ae846f060c11b440b8852102a41dc06b03911a56295852d0d291c2616682eb0c69187600181830c3918b6128852d097618b43c385388c6b12bc0ac84d28bef039c2fb462d81f2150a205c40b085a056400f461d809a18560d681ab02be0452309c3f10c231274293460f82e6079407c81988c1b076415346058946149a0acc4af02b212da2fbc155022505ee0b8817a8b87158438440178b86005a2c4c6050b11166630a85988b0318542c044ef8c3a13ba2fac62d0c21172e31685f68b7f18b42df458b8c6a162a2d2c6350be9163e2e5858e82a318340a844ef8c2613ba2c5c60f09dd05462d28150802f162c00b45878b0e005a2c4c589002d05ee26e817a8fdb13e43f647d58aba1f522f8c1ef0be11c2627e87088f7b061c3de45718a0615c23e0c5010f811d8625287608f9f061c3e7480d840620323ecc5010fb11dde0bf87768a8714042a145fb894617ea41cc4a50a4d05ee275817b01fa117a41bc00f010520d61a1841090670d0c25a4831862a120a417c343095d20b61a18370904f209c28a482b801e02122d4c61d0b5120a626384af06a611ba413c62b0c31033e06782428ff7051c120426384c614ea2dcc4e908b90f060b8850d00ba07540dc85b90781189e3fd81b88b9f18542e745cd8c4e1732412c00f00f9) (ReplayFast.packedGroup 6 0x23251ac69f03ba1a02516c4470e4e1042514c50309f21b523ddc02b14510a2e00d801d051508ce1198a2d0f76008a33bca3509ea140433b4a358db213ec33c47bb81aa03343dd44638a0a118a519c4f708c528be14f8022945b08cc5178499145928c627a84ff0d7d28b61198289145928be00382f706a628b60118a2b81aa033420a4a2981620272513c6e50da108ce11983890e1d289624180eb09e508ce1a18232874309d427c83a094470a5c4c74a21871e0f121b8c40503f206a2119c2330042001c0018447143e027400d82f7063e0c8c1b84a1f888e10524e9c51109ea13dc36b4805841e235a17dc85f09ad08ce2238233100a125c0c582fb071213ca17dc007088e0a2417d43d58ac21a8a19bc6c50d760f54324423384660cdc4e94233882a08cc2a64805888e201250ec9a70da50bf628486890a1a1b2217dc41107120bf417d8359063e0dc24a0c0cb006201ca481c3951281142e087820d0361066e0bf8902832b13ec28483b5075e00ec1e7819503351426284850b0d09286e3e5839d07021b0a50cc01f080a27ba4cdc1011335285e2798a158302060c0044a1388f6120c24d8120824b03c409249cf939e0fa449c4a1187d202cc02983b106be204446a810b0361220e1e283c7062a019c0114089811208aa059c0531105022e24d847c8113022404540a181660282284c1c50a110e4e24c89a2861f124c32f41c590ba07141c98559054221ea0e2c5590542056c43d8009038a0c3a374c4a1060e1ba2506c4a1090106260c4818714190c3e011830f13ed283e1898008941b281c0044a0b8c4615f445a4a09823a120a14ac29510f5281e1898482879b05a4160439380d60e4c1e64a05823e120a0e2c1c50905280e14a8022940316642c349ff8af204a24fec0d30ab105ae0be81fb1025056e08f89fc828321ec1e6413f828204fc0ad816a93fb21ec24149fb82b605a24fcc1090359142628486c493ef21741c883cc93eb05740b449f384061dd24f8c2990aa527be02781aa812b025420949ed87121eec04ac411012a0cf400f49eb896e0564093477f854e1dfc0cc47e987ce1fa24f4c1fb02fa249a4f3c9e70c7e077431d49e783ea078c33e49e58a8e151421988d493c7040c23949e18ad61b824efc4c7092e1d5423e899f01d212da4eec10908e9276e2b386e093b31c442a649d189e2041414081ae845316fc114428393b20a0414189d093b313c40d789d9074a1d942a649d989e201540d749d784b60a9a4eac4991309274e39c854c93a3007c429c76510a5273e1c386c4939b0b641db49cb823e11f24e4c36f0905271e14781c6938b196c0f986a08e2713dc38949c3829a0a9a33ac4fd0a0219d24e0c23d029526fe0a782648b170dfc27c858b0ee512061858480885310b4214801e8deb13c41c5838d0de926f608080089377014c05b80b911ae13c41d849b982c206ba4dbc449004526d61b08363076926ce08788d108e60d8449347a587ba1e922cfc1290b3e171c30648fb83ba158427a850b11f6144a4d8c39300dd26be0af80bf051526b60b18161036126ae2a985510f0226a606a8022931f15b42a845bd871e105c2de8411016a263a4d3c55d0da12696014806e819f03540674713890e1c4a491c9230a89268e179887f08de11cc41e83631343058400f499f86d60b441a3499d800a01c24c7c0cb131d1e8624c847c8813051c258431b8542008a16ec37505ba0c6a013c0270811145e3d0851687a30dfc1e887fe80bf017c004499b823604fa4ccc66902f2199a4cbc0d10545265620b8411016a02724c9c019087d264625d8698931f00c404e498d8d761074366498b86ca0d441bc49898512105c20880b506be10fa41dc00f0285186e27e861a8863125c218443b831220ea21bc437003610ea22cc50308b1186e2ae861a91db14b4476482789ea209a2bdc4f90af516e628185b8919f141446745af89ee16ba2d6c5070b5923a60f688e888632224218462d8a0a18b2306c5610c190986280826081eb079407a48b38a5a22ca0bac50502e91efe28387be92d714b44b542ad87a60ab247ec4ff11f91dce27c8772807f141c01f460f8a0a183a11ac0ed046920660738818918b00c446249878ffe19fa4c2c7950045260e24f8784930312843c249138062244a4bfc11d0cc523e628588f892fb07e414b81c6901f000c084880e8fa3140412d81d30fa125ee0c584f292f30e1c2794977830a0a740e3497582fa01a40fe81ca92e70a4c2ac497181e211ca4b7c5690aa11836127860c92db014c10981ac92d71404128853892d303ac09049678ad2218a4b2c2d1109d258e073811492c309c42a6495f80a60ed24aec1490961256e02981ae8b7b0e3c2de45b98bbe17fc2dc839c92b3049c25847b5852e1ed202bc00500ad255e24e847a92ab169c0cb48c782fa231a4a9c0e5022925460f988bf89ee22fa384c2ed0e11253e10585268ff312e43fc494d892e148a100c2011025252e08481ae92931254095c00b03e204aa30dc4bb090e186a4a3c2d908dd2516296824f0a71250e12e82a692830d14208493f829612da49ec09b048d24ee2f587cc8e331c64289493980a60ec249bc2d1095d24d6147893301621c32499c1f9035524c6138817f048124be00280588ed715843b5492d829212d2493c1ad035202ec493492b82fe))) (q (q (ReplayFast.packedGroup 6 0xd641bc4a77842e1e72328c1d303b21942146c16305192286450853a91bf15a446f4a7582fe0424077413789fe04da538c21714cf05fc136892b03560444027801e884f12dc393842689530fdc2548a6681330d1404c4a4b932629923edc3f70a5104de2ef87570bea1f6c09b4a41898a29c440c84b0939f079c31d493586ba0de2021c043073d0ab627c82ac924f084c4e747a589f21e9226ec26f126904de26e81368b3f07642cf42ad8a120ab242fc50910bd23b62848926874314241d0458b8a12162a42ac50911d9209e28488268af714242bd47ef8a121fba3f6c5090fd9194e42a86529423142452549d38a12274a4e7c38714210b7624482dc8f4b14243d245bd888a16f230dc5090c3516be28485ae91d3142447448718a1221c23eac5090fa917c628485f08db7142436d47c989e21f22481c1671481103e207890287730ee44e7493582fa24d245fc509117d2546284895085b70adc16d454b8a12152a3bcc5090ef11456284851484eb142413a45138a12144a288c5090a211bee28486fa94df0a945374a39885628e2539c5630d4505b6287816c93f306044fc4919859a2462492c163124920ee10c883a94e3131423844e3821e138a494c10912511f663ec84650f8529be0ea81db0c7129b6084837a896b206425a4605842e1812535ca5d0ab129a60bc81db0e9507560e981d50c7d016601580b100b1299e10f8526826f05bc276813703551dfe07c877e84fb15ac13e4a6586c6134a407c181101d298e014861494c315844a2411780a6085c1fa811694bf03940044517800a01ba156c3d30a2e0ab2268c2990045041e268810708e9263e087898e94bb00841514a5b8ace09f2206c42f081a05622abc0210ada155a52cc1550961295e1a1815894ab236c5234a2394461562529c3430c690bfe40182fe94a3083408081b084cb02ac1324745867a1d12208c01b06c61042523c4b1103211d24f6c34313d9270612782298a5a08a2483c6c107a61b2a2abc2a30aad1c4e39f890688930a6422485568b431124523406380c600222a7c6a30b421a5a213c54f1382105a01fc73d0a91000628986190bbe17fc389845d01f60b840008017084e00fa527c3e10d75262e4c584ae949b0b642304a498a9a28dc027871093db05644f6481b935a10a22fcc6bd07c2192a213c5f9084d03be0a480ee8f93206c50a441587e624e2123c18b048d104620887c9082925564aa861894830834085813a94730e241d74a31849a07a41534a298d2e05cc3394a218d3a0f7434f4a198d2e1f6433949ed885227b24f4c8d50a990256217809492c705544b1428b93d20a2c271463783e607d431b492790660e54288485583a2280442a406180c20022234c469098e249a500c04f03611bc61c486f0927b063449e49b7841e28624ccc3af076a014c1fe4993803a264a1cac9990d7502661ca80230132105a2d6c6c50ce616b4324415782ae12d248bc5650aa51df6514877d0d7d0c9648b832493330f7435746ed8dda25ae0ee81e10ca920760c5881c9237062c48d485f90be144a399c18b0e65246e0a48248917705fc133880490930f54369481f90d21b123ebc1af0352085c02c46698a761cfc3eb866887b70194011416d82da22f41ed86ac806300c400444e382fa07ec0d4422b89c608aa3ebc25b0d191eee06f807e8f6728c452086d881fb280407e4029805200223bec4f70d7919ee11186148c3b08340d6409d813a156441789b6885b042c0d4440992d619ca113c6190b7e089a192c7bb035d08ce33d8998845f13c40e781c703fa21220b6c64507ae190208bc0850c3a207c040409d8a32045c04e823306be05b423588a3081210a20b6c23306be045c24e82f8822f146408b4165828e12d208bc117093608bc08b846b013a0a4c11984290712059208bc233045e0274149842d053e038c14e8429075a0e24192835f11760be4193877d02da1ecc250897b022d1ece0aa815f02fe042c0d582470446250448d416d89420a4c0b2c16d02ca13ca3bec44514410c7e0bf8a4c845f08cc18f87ae82cb08e41178164864b0e9c192409d84661f5c04e41458ad21df204ec233081e051404e87b3071228f4417849b09e628e44b48482947b2264279440f872a103a3d9c09d04660c7e24c87b2828b08cc1c784f3081e0c7c1d38429078e034401981450011103e0028345081d0c7e3d98325063e288205ec0bd017e06ba4c7c1fb147520d6202850a906713ec27c866e86e305f41b847ad8ace1eb2416c82d0aba1584353482d8d52158c36c432383fa28ea04ec233013a035420587af000e29220a2c1451066008a144c17d14790276119809d05120c8c1af88bb106a0a644168022906b1274215898e8e7f0944127866a85130a243d78005072a103a17fc6990b421a9204ec35f05fe22bc17c8389085a105c002809c881f105c05a809d819a0272119c233106a12bc258840f0e7d293613681ae949707742894233846620d406a8a4990a2008a41ac2331206291c0048397106a008a523c0cd00120e5c2094a458d0e078c3254507948a1b042838678948b140427f866e94870f5c1e986aa86a70d4c16682f6948313e427a86c0845705cc126822a947f283c1e44a3b82fa06b233ac675147528f60fc861494771b5c282867894730c7c1658316946f084c0d5408d893e) (ReplayFast.packedGroup 6 0x15a404986d315221a5a046c0990002020c3aa833f0e86156420782b3062e15442b482a3092e11f404984a902361aec00485a10e4e1fac20c86c50da60234346866b0fb218fa046c2330d0a143453781b50b661d5c051408380021d0c04c85510ad21564049833f011a23744cb8083071e104c1e382b70a3a11f2041c09900020cfc3a185590aa215a4049808d054623742078083093a11f415b8a2b0826168419e84f1072e046c07480e50962134c00c81630fae0cfc11986a3068a1a5c34289c10b66059215bc99314962562046c559081a0a841a1882f0822294a041c093013200043a185510ad20cfc2ac840f0566265c1518317018e120c23d849f0a3a147c0468015010603a425884b90c561a8a15ac099092e2a3423e82b306f6223c52f42b381320cfc3a0856914d505963288a7f0a1a202a04ac2d1062d024e00087430fc900063688743012a00041598165071e0264221870f132a024c21f42b38e8a059604a80010e860d0c0b283150b79089e0bf81aa81472864369409d949e192204ac7430002008c39a8743000202541c7802301321564206840f053203441e383cf142e20cc36f85150c4615f434b86a3146219ca04ac38f012a13340a38273127a1c84517881d00110006368874300020274486855101460a5c2b640a38e86109c000809d0aae0d0c01080990f661b742ac882f0e82295c25b84b908220ad415982b71032049c0a58a53003e11f43d0808b000603b432983f9002a01cc2348515010608cc30b87150d0a1b143a588550c71027600087430ab21c4c011408781d20482000c09d0002131441740018e86109c04e80a314b60d0c2a880990dba20bc000853f0d261a843638671143e121c0f481730a96093404382268147296c2ac8a5d081e22641a1802114ae12dc447842f10320c9450f400181321df404e8743084e296c1a1855914ba15442078899004214c428486dd07fe20bc52b84b7112e12e4388853f02962064093837d072e028c50f8a05064a11f404383010616121447686170bd20efc02d81cb03a21a5c00086ba813b1d0c2068099013a1adc27c84270d26142436e868302f2105c3d686a103ba23da20bc427013a1a0c01180990e861b7436384870db6185c38a869302f214242ac82990d4207740da409d813a1d0c206c31b0ab10276213809d145a1d0c33a8a5b084e0a8c46e8417067a103c04c86dd0d0a296c2848a470d4a1a3424382750c2e1c5440586df13ce25ac46a8a1709e210345244a4783ba1dcc520c6170e2a14242054a2d94b6109c04c86dd1459105e515840d082d28b6516809d898a291c04e8a40945b0264340869102f21a7c0ee85090efa23da403c1dd10151d163a18806887f1d1421f416582ca1542213c743084d05961a183030e4e28b404a853f02c9109e2ac829f0aa2008c1a18a8114ae109a2c5c1d70b152a8608782130351162e0b8858a953f04740454a9d8bea186428847038922124c32b46758e861562224c67508921aca115c6bb0e061b3a000c5130c3216fc35185090d9e19cc11580008ceb121c33a4a9b83ba1a92375c1dd0dd52a4635186850cbe05e4548860c9533251434846b183d21ac43f94a978c5e15dc288462b8c561b4a53fc6710d8e196c31686ca8817102c34b47c78d761f1c3624a7d8ea629f2240c11d090123061f988c094fb187c28949b9924a26e24cac021068626524f1c4a713c5215632788550c7900b601680089227060c0d54905893229fa41bc219106d1f8e27d819c8fbf27a446a89b88ebb0c1c16b47358eba1c4e2a882990ad91b5e02981b08d6318bc2bb85148cf3084c4d9442b94e61b4204cc7430cf215442ac8099085210ac52b84d10ad919e62ac83890e1e104c06680228ceb124435844678c321452224c4890da9111624386d6813b119c04e440b90161a12204c4090d2d0c86176818d92f61cd42794099831a026422287e2813306341f8849d0a4215942ad83890726184c0e88449013213cc23d847d060e0c2c0de80eb001200b411b803307660ec433a83210816156401180c700fe1b4c549862b0d1a1a8433e863f0e260174482862e888f183c32d418d831a11143f483150ab2100401143458d16194433c418d88920e241a280990e861564535840f062e11ec512808c81330e24279897b031a111c004874301310d161c4888d111e1ff40048345109d04fe08e813e8cf319d435486650dae1a6c3ef8678839f244c0e749ed84b629f2223c44713d9063e0028007031e212a54ac0490765206e1fa83891272014c10b881b07ea085c378809d0a4d2a4e25d86ce8c571b14342869701e61b3c3248a69049e13f431585b291c308cc31785a911c219ca548c9c10b89262645784b691c3096c0cc44498ad211243a08022914314044504741888e1542224c56908910cfe4708741067d1da610b8610867f1da45488a93067d181e30384d4867f125c3b480230e4e002419f87e513111da61cb809b0ed2008a548ca9115272a040114a9180122a340114a8f86de11ea546c31108f52a2e351868511ea19ca544c36b14090cfe188833e950f283c23d4a8586d611ea4e7ca6f139d2a0e1bf890095030d0c1814a7f88e605842374a7d82e2074c4504839843e20e253dc01b0032134a033c3c5078e019c184802294f31744172479d843e1e721acc32f065a)) (q (ReplayFast.packedGroup 6 0xb02333c63b04e61cf440885448c77152421a88748a0f154406a85070e8a0d0c1b6830283331e340cc43c3841601a41e184f108771e8c27043c384160fbc43786fd0c7610ec1e1463b87de1bf418a89a910dd0a5614a847a8787283c1e187ce8a37014c47141e788c213f428d41d583aa18ec33381e70cf9194e1fa82b284ff060413f41a78176057c0d38284881f07942e1825b081e18ba232c98d08ca1fca281c8490c5e1b4c34a8668873f055c1ef839f073a010416c850314aa192a328c31b062a28120eaca6f03aa19aa31cc31308f503562a9855101aa0d0c328885106de2812037c3c5079201bc06989a5076500e601c80088a0f154c06a85508a0718e432141578d7613e40ab86d0867b084c500432b86aa12ba135c549067a151a0abc6bb02ae140c36742338aca26aa0abc2330a0e09ac2b2815684d708cc1358507094a194a135c2330aca141a0abc26b02ad03ae075832a8cab043c2f2837b06b30b2c23d4143842a043c04c814302ba0d62119c6bb09fe08cc36945ab8422243a2cac04f1101155e0f8800b0ca90d6608788e4804316ac1ac83c5079600844d842338aca08ca273c04f03fa06aa21cc001087108ce26289230b2a139c05f82328097012c004455589c20e444448a6c871f10440d44157898a16542a280bf003e057c0ab88a284d7132c2a2826b06be155a1b4c4e109e50d5e31785770a250cfe25884b706ae0d1a0d9c3f5042e014c0404131867e10dc2b281310d0a08241c741318366127c1c78521043e15541fd81310aa50cae1cc84f282630a7c01187f7141a15441b78369151a284c09887af06551c6e33986c50c921f0c38d89008aab1e04517885b0aa9119623288fc848f0524123474b8a122a721c6c38d07160024359c2f313c5189606280c086530c1c173832882db05b4364864d07b21aca151c09d0e961934151838d07160e1c00488bd02121acc24c862485471d2c326809d079e0e4c35982a311791d2e04e83cf0e9612640b6838705451d2e04e83cf0e960e4c151816c8eb711c423781110edd0a8e279823705451d2e1c6838b070e00240b681090c49027604e86d08e8b008c09089c88e87058408a4427893626ca151c42705451d0635084828e6b0d5c4cf847a8c3b187423d42918522008a36dc4490db518760978482855f0c442414135826a0b02151c4f1030228fa13fc183150d04ee2b58748819303240d1836106c6187410682a304fe046c080896d08fa128400982af02751876026838d076916f64258008884b280c0b542a3819208340d581a9009a040413fc0090192212a0d1c20d10ae101421240c98346032415185bd04fd0a8e250849b06c21c2417c40c9893e1284064835706c6060c0c084f100120b5c50789988193101425081830302083413f805500a6007c0098167120611e4004837f0682008c14c855901920af20d1c27f0346060402a871100a6013410680090546007c0b381431046004a151c01d119909fe30e827f136a0a8a30ec4f1071a0e2c4de861c854708344d6883509a509fe10689ad098a09fc26588110f5206c452882a309e2060c0048819076a0b9c4c4472782021c861c6838b00111c4e1db83b5070e0ff2387c569033d1c16367848b0cbd05a624386bc82a7054c0b446df83fa21aa240c2a10902008a350c127096d1a0e10984a7021e19e4494847303060ba40044675800219d425884af029600744cf46758002131c264899f127d19c6252890e8cab12544ff4653898a1514237835f11a5194652e85528c7f20441d289d08c730b7c320462b83fe06aa2dec0550e2116ae42c83588b4305e43a5457593ea0b02226c5690899158e14085468aaf1314449454b8a1223d219ac2c50669150e00c81470e59147e1d9835f1011110e0be89b2884f05f40c087b9141e109a042c3e7042e0adc0298443010202142b588e689531d6c2894157924a02fc23a835f059a055c00f446987160bb41da844f924a11d2221c38707ea0adc40d80b312720d7c21e443f803210f2218c6a30d0a19245348696885f0db417b442d80020c9621683250d6d10b61928816818702dc06180e2884f034c1e2406f870e0f241e280d300dd1096216801e80df269403783b1000a10cc17c44178ac61bea209c3f5071a2a52095c4950b5615e409544118222007a207c0f9091612ec46743f9931a1b4a1efc6af07be19221cbc92513c90e3e24f852285ef034c1a142b1860e0ba4195404785ee08641c78047104a0e5c15882bb0aa50e5e10c838f008e244a1c7c219001e12844cd8701060e00221bfc4f105ad0d16023800886870004227433d86c610e2192c38106fe1b0a157c2af0572154a17bc4a1130a0a644fe403d83de05dc01e87e2856f015410b83f51376021215ac27b0ad6151a159c21f11e50a8e0bf81ab125601544d0423f84b615842ba423391b611d408884af06aa007a0b2c6a107a61a7a0b1c1db0c9903a608884708147185c38a87968133126c46840938caa07dc31f408d87ae1442041c4c108490006000855b047d000604c874300020cfc0498559081e15442b48083092e1d5441480a3081a23744cb808d071e1c142188a1708260f1c17b80f108320fbc23784b901d21aa4346867d0cd607542a140e98a0e1b4c34b894511c2273c33940a386160ad2046c00101320cfc3a1808d0aa2) (ReplayFast.packedGroup 6 0x15d210ac21503c30784342421f942a13c41f9821e84632854278821f80a6216210ac0470cbd076e263833b096906b640281ad080a0bbc1db836306aa12d203dc2170e9a125c33c81430bca2344087817f00f60d4c4d680d90e81043623b810d1021075652186ad07ba1ada047c29f0482090c04780970e2212ba04bc149028e025c047833b003d04de4cf863480bf037402f8836805b00b424f847d02360752016c49f062a0004369802d0d99036623982cb06f500b624f80010ec6260c23e811b005a076c09b8653062a0fe410f8611042a20a4533847b133e12bc25c81570a5614dc31785a90d461a1406c86730fa213cc07882d306f5085640f842d00020fe436982b30d7610b440f821502ae11f408d847b06020e7c2208559053e008c5428a8d096e1cdc0c68231005e28dc11587cb0bba1c54545439f82ae08ac41242b38d8614ac40b421589be143434089870d0d076e24f83150ec6212209bc49f062a1b4c00086cd130604dc34241b9897212ba09bc7630d46192424f8763130611f408d802d062a000418b81db0d8a01741c2850d026e0f3c15985e30a0219cc06c87c50d2e08a42d94137893e1d8c4c1847d023600b4362850d0c92017423d8301062a000418b83bf0bd617cc2dd843103721f1406c84eb0ce6140410a83f9026e1aea18bc0f30da50c5623d83c71035075623e847b0002213c39a899f0962031e00e8126805b11ec00082330c72226c270885d10f626ac2ac83150586156c46e80c708020fbc34b8317142e055c21b83f903aa1b4c296816f005a1cfc3398503050e030445086bb0bc20e7c1c0864685671aec24f87630d460f3c2f185210ce61b4c1fc83cb056604e20e9c85d1105036606c849f09e205bc0bf87370ce600043b18a8d0d9a1a8c23d86391036008c0e9830105960c1c16886c50da60a7c257850d070a096c2a985590972156c2208707116218bc01d85ed07760f041d9886887830f3c24f847b08fa0c0408d889d0d760f3c32983e70e42192436287f1078219ca141c281076a0bd417688d5050521d61c6887e8f4f129c08781a90f4e2852048c091003d21be4b288988e4f1c9c4b6486b830a271a430c17d12f9216e17783b690b30b9c1d9431789e61384169831706d6213a42bc4f5045207b442ac6190a2521460be893287c30f84020857a906b0d9448c483389761af23d5ca8f135108a6128817304510b1e16387aa905f138443e482386ae14da409c0a30a291dc612b828112bd16063b88512807f00fc2a2400d8b0e160400643db87b607220d2c1a50096236c23847e98e361aea139c435102209cc0a3829a8faf0c1c39b45559046285228bc0530fad0f261c383e70fd20f240698516890315543fa42db86b221b2160c0cd00050afe0bf81b302921cc412340e18ad6084413d82bf0582031c16d80e084131204104804d102505ae240816a904b22742f585df0f95206e3f289a9122d205e35686cb0d6e1ffc36344db8416136a2aac47301ca21b21e3c36f0fc90c5623d8315078e156406880228a431594290451b82fe155427942b7842e0fd415b851a90130db425b47f3892e11ba3f5c31907ba1ac23ebc4690222230c1d981ab05da2852234c1ad08d206c2196c2f309460fc41964555892e0e1c2aa462b82fa18aa234c46914290a064088281086a20443b281110fae06bc50a87d985da11d23ebc811022210d43b283ad08e9145e4d2851705f20eca3e9c0b1006102ee05d82448f9f13f425d8a608f8f07c415346b9888225ba323c64700821ae23d9c2130a351ebe0fe88d684c7108c13140cb870217c2018c0310196000a018c031019600123d6c35f05f11ea612d88fe8f470104232479f8aae18c215dc9ab0aa60a5c06a40e3871a268a032c1ff0c2605f432983f510ca014c46c801501020adc3e980650576038a3cdc1ff02fa071c2b980d113391e5e0ff817d023e071c2b9863b81a201c22e4c84500110d9e1f8886082270394089432d86620cb41b389350f150e5e31d83971245136e1fa8526897f1a6c0008694850728540d742578506042439040fb897e095c07d84db0b911e360f484170eb2170a09fc00f040e128409f4781890e1a1a3adc8db0eb51df606488d08dd3027c02446df87ce0d0a36dc11f0a031c8427941998a020662358c50f0db512a627a84a889cf055c3e3443b89ea1ac21e5c50113d90f1650a8a62816f02dc50e439187220f12041c4ff01050e2e0be84e6870705f436f409f87160e0a026c6e9113100260268008812302440044097812e0022035c06b00110116022800880930124004409b8136002201bc037001100ce0198008805f00bc004402b8056002201ac035001100960128008800b001404f40038006027a038c00300e101ce001807280db01b4377414182fa01b436f8069054221740a0430986120fb41e5415b91b612c2036c4f1087601b40ad84e08ec321741e540b78ab61d8442440af816e02bc123476f807623f21efc3df0d750f1642e83c4847f197c0f2823e8b7b07944eb4413811e246a11bc6950a6d06ce11b85bc8307124c32c411782b21d02062c0c901310216029821707ea005415b87d303660314209808500e6045c0c182f511ae1e7c0d64085810a1e6a209c1b3042e0fd43e980c5082602cc03946fd80a60c8a335c8af0e122474257466993f6)))) (q (q (q (ReplayFast.packedGroup 6 0x156c03f400d815e003c05f84550a1e1b7433981ed01f20b4c30c85a70e16003434b824d13b61a8a006c50f017e19cc27d800f03da11541698619015e1b741e7805f007603e42d3870b0156187c2bc81231082020418780750dca0c644ed86a30a8603d4408800d076e12f452640af8a1e1b740078123017e19cc27d81ed010203e418784eb08be12ec3698a290cce156c1e7846305b228e40b8868513b61a8c1398259076d020628787530c3e21c42ad8a1d00ff1b84539407390f2204202fc1ed01f2180c45f400f8a1e1b7403986d301720f3c372865f00be02fc42084a1001e0bbc00f805107560ec2007c4a1001e0edc1d7833100a21c8400f89d90e22046c1a8892d0a8a12d414282b9027901ce05c83cf0dca143c36e865f00be21d43678841001e02fc339853100e60edc028801f00fe1284198837306ba0d4450e892d0976121c34b82290c0d01fe1db8051003e1c84024833b0eb901ce05c83cf0dca143c36e865f00be21d436780bf0ce62104177801f00a203fc298800f0a1e01cc040807f0f76081c06b80af0d4620b4342869704521714154407381e614c403980df0f1a1a8a039c14310562504039821901820344209828681ff014439083b081c7081c03081ca8173197c37284a10002007428788410dca003c36e83cf02b2267c4608835065d017e287884100be0864215850f0dba210402f82190172038c372810d0d9e02fc33986a303a203fc2e386a30a8628c434b40ff8aee105a071c00102b902e628780bf0ce61b14420805f040e1a140b882190d46074420c84fb0dba1b941e785090852204436686d3105a0e14464825b0f8212a40cc862f090a13bc22b80e30d9d017e28788410dca003c36e83cf0172017c00f82ef06b61284198405f83860f3c372850f0dba21040b3801d001e128441d889502aa03fc0b082e700be008c185832f06ca12ca0e1c50f10821b9400783cf0dba02e447183ad0386007425088948387143c05f86730d4607a420c86dd0dca0f3c2148811003e1b34369882d06b6232412d84a9090a0cc205cc051017220aa05fc50f10821b7437283cf017e197c0078213008e0ad41e640bf8a1e1b744208053079e1b9411881230386232c3d7832307f2185405f83b7124a039a05fc50f0dba1b944208123038602fc1c486cd11920f3c46583f90d9e123c029832312c603c411887af0496185416c82ef080a235412086d3102a079a0e1c1230a1e1b744208053079e1b9411880670dda113c1db82d905e60bbc367848f0a061b4c46a854d0a9206bc25c855b01e20b4c0e184608a071b3c24786a302461bb4284855f05a618642ff850301e2258c40a84608a07185c38a831f0815113e28788410dca019c36e8053079e08c428186f1076610fc39086d30a0a1b3c084844f035d141636688c90832048c37687d48a07106428788410dca019c09186ed0dba014c1e7823105e60bbc28186d311aa20440d789b914b1140e36784df81e61f52268c00f04260ad62ca87b2817f0f3c49c88cb07f208c402988d7064618541d980bf020a0bbc00f425992a2187c2bc86190b4e17fc27b81f30a1e210403a86e506321b7401d80530ce603e407d819d032e13ac12c800d097a23a20a1c2071055038615a80e1028512fe46f8696894b25bc2b4814511be154c14c836f0dbd06b627e84bb1211050e2b5821104f606b449180b904d501ee10b84c9098e1cd43fa8a670d41004e0a1807b0025050e2528142892b125c2a887ab0aa511de0bf88f088d30e6451244598ace15442a9829309a20dbe1b6836f022d086e10d8670838f1b4c27e86ce830f061c0e3444387ea085c1fc40e18ad6218c070410d894e10d43b2810c887f18fc39044378e8606ba20ac3871149057600e843e81c303843c7815d102110460be87ae839f0a740e7878288031c8400483b087f3014c28b89f90e410fbe37787970e410fb636785050ce5041e1db83b31022041c39043cd80a6084c37a8414879713c439343c793961c821e0c31310cd0eee0298213021e11a21d5c7f70e410e7e35784950cbd0dee0fd844286e310441b8432593ba1c820d3c1a708e90b1e248866c81a7034c3dc42a187e60eda13cc2ed08da09de50a83aa848704243c941df88621b120ddc05d03be06ea073c0e70961071e0e5863b038d0906424818109e600042ad813313560e62099c55b072d01c62b988c7054201c2097ca1502fa120c31c8969026604bc0d84237896e0db419f417989422612014c92f0051019e0bc806704ce09e413b830d0906049c3984227942a089a033c06702f2083c27884e10352039437f406782f221741f68066842b27bc00f41ad84f60f342ba856282f3011c1078001035a05e413d824082f3085434281ad041e0c641bd8178844f0d140d5417982ae143c36e8515000205e428786dd00020c9436986c502ae145430c87570bbe00041fc8191054a1aec2bd803b044e14ec29b80830485089e25f8267044d05e6112839f02f218643ab83f90a1e1b7419281570da608dc34a88b304aa14242608157002e174416386ba873f18643ab83f902ae1b4c34a853a86f7143c50e41ad841e0fcc02988bb046206b2169c8bf0d9d0b1e2ef839d08b20b1c1a782e484870f4c12142b382ae0acc438865a8567055c3b981830a25090e47789be8483159c135854701be) (ReplayFast.packedGroup 6 0x1541da8925016a06ac01c847d03820482083c0f705e612643c582b10eba0d9449a40ff89320bcc48280ff08e503de1798905093211cc1c680f701ff044c3d040f785e61c84084847281a3083406840f58efa0eec4f340f3942a06ca075c56906cd039e17a8770812718dc04940d780021972068c10f136611cc1ac8a14817f24443bd88f4816f1bdc0c64095950a0252010c49d07d60c3401040ab81d60482053c4f30ab21944270405f928e0e72020c7a70bca0bc42024013802602dc251804100021b3402f8673002602dc25180f3073602ac073870f111204e4351833708c9017e00980b7094601041cd8013016e07fc2fd842d0092128c3c887b1079e039c302864908aa0c6407984ff000216ac366898d0d46017c47f862f0c5218cc2f085a50afa1f2c2738403080e0b141a5803b014e0b944c785d10cbe005c0f88942816f004c24e86cf0976004c07984ff073600044c680b70f620fdc32480bf0ce61f0c2f0862f0b8614f43518251097d02fe36784bb073600044c686cd0702004c05b83eb0f620fdc05f8685079e03cc27f817d03fe1e5c07385370c5e1784273803b0412185205fc649009203cc27f8a830e3617ac3ab85370ab61d241ea40b78d9e004c07980b70f220824339865f081e1a8c10285690a5102de0098041805a02a2009c013000215a44b7839b131a02dc36784bb0d5e12241158041043a21cc487881f0d8a012424f87990b721a142f589f10a1a22743a2830108d102de02080f500250106020867301a2004a020c649008206441cd83df0026000405f86cd131a23f42f385e10dc618bc25f80f309fe14c412881730a7a1efc25d865f016e1b3a009c01300f7000436640138d4601ec339853110921ea431780d70b521784009841d07fe03cc11f849709fe20e43ce8a9f079e286c34282d912e21f4206bc0f30d9e103c016865e80f7004c3518531109210741c086af01e613fc1cd821700f61b3c11584890ffe12ec1e7881f0a6e149c3178633093e18042f0857d0786197c00a846107461a14078803b03b21dac0d888e304de1a5a03dc013083a0e041ff84ff0736035c40f849701ee18bc2f0839d05b201ec3f940f7892e14c4424854f105229c206bc49714ed004e2988849083a0e0435780f309fe0e6c32483df017e035c00987ff0cbe1b3c35185311092146c3cf854e81eb08742b4894c81cf156c0cf83d481af0004366838107360f7c079898d0d5e1ffc3678649002602fc06886a30cbe0fec362804901ae1a140ff874c81af2a0c2ab85ee81a30e6c060c145089a0fea05fc0010d9a0e041cd83df01e626343248673017e1e8c1fd80490d461fa42b485d30d09004e00086cd070203cc1cd898d0d5e1ffc36780c10da2086c35180130f4619ca060c6cd070203cc1cd898d0ffe1b3c0ab87a50fde124430c82d90be21d5c33987f90a6d02fe32480010d9a0e6c07986730f46113435140b98f360f12057c497074e0ea43f989250c561202055c3f7129d02a6000847d08f60c2c1838087067d029614e8732813f001c1888a1280cb06044a540498d72012429886a300021b34295802d0cbe0194304862f014a263436280a90d9e071c382840f09760d3433985390632017c34280851086143432481bb0ef6027a054c001014a263403285c70d4600b432f80490156110c05486490a661f1a055c0650b8e1a8c016865f009216f433940a980021b3405286c5131a019431786a3005a197c29580490886004432481f1015214e402f86850a1a06ec2db8579065a027a054c02d0cbe1a8c00080a5131a110c32481f100ca171c0248535054d029600086cd0a56019431780a5005a110403f40a5809214c436781c71005027e357839f10010196000802d0882019403fc4970eaa1fd4414899f095e056425b89df0296242c09040658d8a00042208049005a197c36784bb0d461b3429584fd00ca14dc319857d0c5215fc04f807f04be02a415581d9014a1a14485822d0d2d027e024802d0cbe000436784bb0d9a14ac27e80650a6e18c4305848b09aa14c41a483750d5e04dc4ab407f80021b3435186cf097600b432f848b009214ac27e80650a6e18c430584d500fe1aec1e883770bb21c8c12e80f702a101fe00086cd009200b432f86cf09761a8c29584fd00ca14dc318860b0916135420786730c0216d41cd807f0b9a06b418c81f1002a0adc3244065805a197c00086cd0a561a8c367840f0ce616d4024898d0d8a01fc0d681d903e21a14032864881030c9c1db407f800200b432f86a30496093c02f86970d0a05fc28688d90376192202fc24b049e18ac34b829d0f061f4c3b6404987aa1ae44d3400f841e1b5a006c3cf0a1e1b9436e8841001a1b3c179800f0092041a028c9550a25012602887651159003e28786dd0dca003436782f3001e048c18780bf0ce607b427d8841079e1b4c50e88570a261a5c30c87570b4e017c03f81710d0a01241d283928093014401d82f3013e21fc0248389010212e423a80f10bee065c125829a810303cc38385390d46092c101828f104221aa03fc4fb05e6017c01d85130c32169c3f180f1093211ca02fc0f3076e0ecc20c8721104612e40738474801b003c091830f0a1e02fc33981ed09f61b741e780f9010202bc00686d3143a03cc25d87d500be118420c803b1399003628786dd001a)) (q (ReplayFast.packedGroup 6 0x11ea03fc697045219ca03bc9450d2d01d624682df0fd9004e00983b880e3002c4f3868902c61a9a02ec4b1012212ba022c0450071012642e842e807f0b0c016c87b142500ae0058a1c8043002c490401381660d7c0b9896d124e09b44d7400b80160084252800b0042070413d813b0ad609f4009821101c209ac06f807f0679004e01080130632030400540218042070400587670e4a00b43b180010042245c14c80ab1392008a010c001004200ac2ad8799001500ae00586cd13c21a1400580210ab6218c02e801300561a5c36986c500920e14339864904520f6449d402180161d8c010800b0ce6197c0f589670c91008632f800b13c2008401586970da618b433940218d9e002c2b48494802700fc01086ab00261b4c005802b00e20a64011836f0ecd01c6010803f0d56004c0e14021804200b43424021807e1274005856900e21d1c0104071801608743ed4021801610b42d58021062a1b4a010c33700561a5c00980490d6e190c33780210f990176226800a807f1abc075800a805b1f740054021845217aa00aca150f920c140698584801700ac34b86a3002a01d4016865f00ba002c362802103fe1a1421885b50b8e183404286d2804300ac34b86a30ce6093402e802d002a01d4110800b0cbe07c406a803f092e00843fa83c7037a13ca010c497000200ac51486bb0b5a0b64010403f80561a5c339824d14521b3c1f6877e804321b41cc888c80170174016801500ea002c0e28220801701740ff8685002a01d401680110cbe1a8c015869700421abc1cf800b02620f9c01f84970a42167c369403f870e07fc01f81a109e5017600a86a3005a197c0f8802b0d2e0004366852f01aa02e402e87510aca1b4c1278071035a1b3a038c0b90e9e017605c80150d4600b432f81f100ea00ac34b86c50c260e7c357800b00ba04a42ce859b0b4e1c54218811f0e4201c44a685650da608a437940718cbe00ac34b86cf0c1e0fbc339405d8172184c35786c5005a197c00a80750d4600ac34b805d0a1a1a143fa86cf00e219cc30780f90255017605c802d0c260e7c00a86c500ba01dc180848280bb016c02e8685039a072c0a1889880ef1b1400a86130d5e0f6405d86a3005a197c0f8807500561a5c1df85eb0bde17cc2d385790baa163c2dd8949063a01dc21880f105b200ec0c38a3b0e4219cc1d983b50c1e02bc36740b9802a01d435d80130da615942918525017204c635d801304661b4a05cc49d07f501c62b98071017103562ad8130817702ec2ad852500021b341c283810d8a0f9c35d40bb8d4600b432f84e5002a07c4015869701aa125c36780bb0da6093c0d641318056020206ac527062a1b4c00980010d9a1aec1c283e70d89005600a80bb805602162b280819356035200ac6490d4600ac34b86d300261aec1fa80810cbe02ec2e280150ce607940428685041621943a6855b0c5a1b3a042c65f0056183434b40158ed2005404240818c921b4c00986530d75005626d83f500560adc02986fd002a18ac4d780808177192400986bb0d4600ac34b8757045219cc221809b8f9e1b3a03fc1350cd100fe1f3838703ce0ecc17c82cb079100ae01581c100fe00ac0dd8565007e04c404d84f309c2237c283409b8aca154c3f28239101228ba03fc95d0e7a1c4412380b50aca00fa02bc2cb072100ae015809b0e6e01fc39981470e42015c257851906760b4400f883d0aa6147423d405780fe245c04d873704060b2c015817f00fe1ccc0a3872101760ed41d783f500ae006c2a9802d040a134a05dc09b0e6e080c165802b02fe01fc3998001028e1c8405d8553005a2994102c51d05b5080e01584ad01361cdc03f886706fe0b9c0e185310cd5070e48b86d281770ebc41f83630655026e03f87330a0100ae03f87330056026c39787368137212c04d8248805701fc39981c30176212c01582488177080c0e1807f0e661c840bf8737096e0b341d783f500ae222c05d420380fe247c10284b10e2210f20e1c203038608161b183550965070e03f8203123e070a101c07f0e661c841d883b507e20c844c441c380fe1ccc390818d0e5a1c2421e83b480ff070c11d8501038608f44bd83890476212c16084b1046e080c03f41c3840a05242588293040a091c39e8149000e070c000828d046e01fe53d802d00fd0816102884b047212dc1028209868228ba102c7210319080e2b2866683cf0f9c28f41c38fe21c84123826f057d06ee05281bb030a14020ddc1bb03831b4c00986ba837715943f0419f89f614520cbc1e911d5064e1da828305ea11b44f4418b83fa05f446a838b071d06261c1831b00d2112c184418189d2116c1d0403182fe07f414e838b0f0600c40e4417380a628da0b3c11d1062280c0c4820082c3099c0bf81af0356083408a415d852209120acc95d09c1054642e890a828b272417b4143855e0c6a09ec4f908be15c44e185da827311d416c83a0826f02c40cd41138742064c519407987c601e204bc203030a0f6a048c147012e008c19c83410121043611488548083083402040d981b211ea083c3f309a20f32046c491011903fe0c580ee811712640bc808b08f60a7c08d867481ef1264179847301ee03fc3598107031a19d430e410781fe12641798473060e1b9c08340ff893203dc4d183f30022041c17984730f1603fc2aa81090eb6) (ReplayFast.packedGroup 6 0x33407080ab0ce602bc0528733028e037c14f8179025203e405f40cd800e1c841c3800b07da072400685150c2e1c540058509014a2a2a04ac0070e420e1c04a88b906050256241811b014211ea003c095000e1f5c279400780f603343fe84830e02001a066c18d0ab208240814095812a03aa057c67303a203040f2813b12ed0256351800b07da07240de85130c2e1c54339854b0ffa1a12037c11d00dd01ce446886f09e501be5038a3c80631c0c17d885f07ae13ec336401f833e0b1c26b400b8266002c13888d500de03ac00f800b11aa10cc08b803102be06f41dc814309ae185c38a82710a1201cc346880b0cf901ce00f80eb0016092c46a8433022e00c40af81bd0772050c48a4031801600c446a827100df132c063403982d61c12018c00b11aa10cc08b827101d6007c01881e70d9e077c38b86fa8063002c46a8433022e09c412580eb003e04c40de84d70c2e1c5428486850062202c346403182622452005c00b0072087c04a803900a600c4005821f02e61c140d780f107e603ac00f83b90a9a0edc00684b905b2135c057861f1156198201cc06f087e1bbc03783970a7e10d41408811001601cc01c8a150e5a12bc0aa82d103621c04095407380de0e5c29f8073086a002c1d4800913160c1c194872d09061284043406f8a9a276444384cb00aa01bc0be81af0356212c0fd89630e86061c03d40c3842212da037c9d900aa002c03783b505ce285a057c4f714fa1182037c4f101c61c82005c0eb0a12007c0058433050206f403784110186050c26b86170e2a02bc0bf840a815f002c04ac43f09e501be0058811099a01cc140806f02fa069c42580cd012901be037800b05022044266843f007228540578a15062604ba057c0cd0a320eca037c00b050220442668073087e0ea400486ef015e24dc03740af81d6007c0058281037a04c426b86170e2a077c21f87f0807306bc08281af0216070a005c9d9110e153402a803901ce1cac0054039910e00e2005c9d900aa1534443812d01ce002c1658979015e27da0d4c485037a0dec38140e7819a039a0afc05302bd069e0be80a6830f12dc5448210825b15344ec891d00aa002a08bc8d504e2095c26782f5034e0ed2073c00b07620b3c48e40e3835e06ac080812a818702cc1f4805705f101f604284ae8073276400c805300fa00e42788a1501860ed201cc1730072256a061c8af022d02be46286250f7101f6029817f036605cc10d803992a6028423e401f815e007c04981ed03a2062a00fc01f086607b40be81d10dfa014c20880e7030e04041da82eb00c200e4061807d025a038a073c01f0866014c073815f85de0a82073c1ed003e039c0be805303a2185405089ca803f02bc0f6817d03a2235420881ab0352015400f810b012502be0f680e1015e057a0c5c17d046d02be0c580af03e204a44c7810f09c6015442988d482bf03840f68219047204a40f880af0dfa014c20883f302be2354408885a847308640b581ec843307b40be81d1043204a411bc4f3030f0e1c39083cb023304640c3421981c207b409181f1014202bc37e841102be272c08a41178596045a0f6c0eb03b31a8c0ee868483af076437680e080a313ec2378475090a03c4028414d82e21f8a081c2e70eb9017602e870c81ff040c08d80fe81fb11742308453029a03f20aec4ad06820572060c68501d6075c33940bd83da197a05ac0c103de1912022c0b305da28541c383e9016624e41af8219017a02d40848044846706ac0d7810f025508c6176846e8317039c0c5422f800a000c1a2422d84e224c43bb8059035606bc0fd89628457222c00541b384e205fc4ad40498ce612e425780c70fc20a7402e87770091031e25884af02fa01ec15d804909e6029c16a81b30636103410880c7045d06ce25884af02fa0ce4544814b13d206cc00c84388093034c0d680490f11001e0438121096212dc00384cb06da08420dbc1b70ec1088e186847f105d08862378475094e17da0f5c09f03d61edc1bc421d83de1a5c114864e83b31bac06f81d9025101be1c3806e802b0f9400a40f5893603d210dc01d0fbd01764ae805c8063095c018421987fe10f2001c3ff000500161ff8004842f0ffc1cc421187fe0d1a106c1570a21082e29883170a7508162b0834c83d30f5417f4015843e005207ac37b01e9073e0c281ce832713d441140fb83d203ea022c4e1008901d61ee807480630a040c94001800200c203cc1f700f1029e42e80a681c72264071420387361faa0ffc55f0875025e501809682d712840b541eb89320ac20f3c433114d03a626480e882d31e0406f40b982d202e20b2c16501c1035622280d4839b241c06a41cb861e03aa02dc44100b60ef20e4c67303d21a8a031c3950d61011603180448017002c38941c3801619ea0b6c00b02d9070600582a2813b002c04e41bd801611220ddc00b085506b60058a228343002c4cc4163801619da0a3c00b05f9050e0058a268277002c4bf41358016269a098c00b108d04ae00582228253002c33140eb80161b42070c00b0d4d037e005868881ab002c36c40d3801615b2066c00b07f9030600586c88177002c36e40b980161afa057c00b0c9902ae00586d48143002c25540958e42002420087ad076502461c38845000207ec0be884b00d6172401c81c9035603340504085812a))) (q (q (ReplayFast.packedGroup 6 0xac07b8649028e1aea02dc0c7008b107435d402d800e19cc01581c5005a011405e878701190116006807b0056007c30c82290d2e19240c281470d760294280402d852e19cc0168045017900b6003807b004a2a7c07b81cb0059001e339809700b6030400380338d0a05c4015800d0146007a003c05b0182009404b867300f600ac08580b5003e18642ef87570b4e172c114803301f61a1434b86af0922001c02886bb0b0623f41c0841d0b22009c0638333037102d61e78395070e074a02dc673052e071402d80bd023a1d7c0a2812080b7071400680970ce601ec0158509003e186430b82290bd21a5c36289f300b625ca04bc67300f600ac0858319012e0304012845501ee2224006842d0a2a18642ef8757006603ec34286c50d76020c099841d073a005c1648a78812f19cc0158981017a009407b849902b20acc30c82290d2e1e5404b408d83de042c0a180b50c82186404641598932088a0a3c381028d02de0c28978805b1aec20e802c800f0fa41c3897b016e106409e84b9000d02de3748414800f02dc0c6803b000e1f620aac10b08ce05363ab88ff0099051e20e83e0809b19bc06f82290d21011602682008003000402240338066098a0a1c001043900860008020827f000453d413d8066064a09dc033040904de0198198810700cc04141338066162a097c03303fd035600080d4825b00040e64129806607a2090c0010359045e000828a822b00040e341138002274a085c00102c500ae000802a804f00cc01341038066186a07dc03304c103e6019882681db00cc38340e780021a2a072c0010d51034e00080d281c7000432740df80021b02066c0010d69032e00086ca818f00cc29b40bb806614e2053c0330a79025600086648087000434d403d80661d5c11485390abe1a32012c00100561b3c00080330ce601ec28480430736071c24386fb0c32185c2ff87570b4e1c54025878d0976014413082630a72161c2c1824b0b9e1a8c20489730526207439080250f0e170434240258002071c32f80f911d221dc171856f05b20c6401e8025109a0284324847d012e0482047c11d12ee081c0e74089800205e414f8020810321743134051806613042108192808703ac35d86cf000200ac339804b0086072406080bd0f0e047434b82290c32018c02687b48087012c021807a809700043694043883a137a019c31700031164000402d8c9219cc06586ba800f03c40a640018002001c01680ba80030004075402382b21ff2000c0430046000400384c500662a7c257889106a500ce0118001098a00cc4424043800e055c0008673039206ec47c8684805b008c0008007098a12bc44483530fce037a011c0eb000e012c01186cf01ca001c025800100a2055c35180cd0ce601ec0e481bb0a2a18642d385ff01f6232428a86190bbe010c2ff8509005a05d43a581770e3a044a028c1c50859012e00081c90a1219cc003804b079e02ec35183950d0a05c436784170c2e1c5418681b68097055c0e481bb0a2a185c284807b00960e0434084ed0b61012e339807b0d7623240e481bb02ae012c36786a3005b13ac28a86190b4e177c284802d032e05d4228871f033a115c0c0404b8a12145430c85f502e21a12011c1c50175000607580070002008c025809d03120e52025c001000e02ea011c1bb000e000434286a301760e540ab8023012a1a5c0288a108003000402584c5034e05f406384af121609c41b680cf068501d60be81fb084d012e0038001098a00d625780990962021c24187a105a20d4c04488b8800301d40be80a700020204000817d00f6001c37780c7042e15042668711029612dc16a8035009617f421b40758d9e01d40dd80070d461a1434b8487041a014630b871500a101d636786a3004603940dd807b0702038c03a86850d5e1b1424381dd055a00ec0cd827102fe023c03d800709e605e42a182170229038e07281bb00f6001c20c86a3083e106c4b086850972121c10686230afa185c38a861f0c1618642ff848709aa077428481b509d604f2011c27102fe023c01184f301c61c440ac40e5800e1aea071c17f04e213cc41884e101ca04dc123400182fa001c138829d000208b2070c6b1007209d206fc4c5096212bc2fb83531109033624287850e09010e1c0841f008502fe0e880c11366075a057c1dd0cfe123434340ab827e0aca04ac4850df1022650a89dd06d101462848806805b0e0417088b6800f06ec00380ea801701f4161895d038a00b2003c6a30016001c02882f3098a0884258407d896212bc03e88b90936120c2fb80870fb2226436d407386d6284a028c051001619cc27d81c90d2e1abc12684910b01014600586730392001c262895d0a861c84408805080df0bb439b897880a313142a6824b0e720bd41da803b00a100ce3f388a8800f03ac367800b0392001c01986a307da071400685150c32169c339807b00de0df41c280730d262824223406f87da1424339807b1452232434b824d0df616bc30c861f0cbe169c2df81750bea175408e8785032e114424184a10d5e02241c3806e81130c0400682dd011100ce0058007031e072428483ed012a0e1c4bc80ab0066168c0de85130c2e1c5420540958016001c0e483ed012902ae279807b01da289439684b700360dac1084095801a290428a40078016001c1c38721012a) (ReplayFast.packedGroup 6 0x2c00684bb0206029c01284190842068416c80fc801f001c1e583e90166003c02b8a148067001c0be80328117022c34f40a982d2121c54d4019800e05f41b88019136d029e27a85110eb202ea035c0af00d5029607381e301c5028e07281dd01cd02864e283d302ca022e0f98658810f192c0fa86a4810703940f980948027004c003407f8d02078c321407983c2197a03bc68503c6192200ac65f03ee1922007c00707d2068c49c835f01650026025800907aa002c004800f002a13d403d807700fe18643ab8079010901de003800f002a13d40418087001213d403b40878016001c00780150972012404c806e810b028c06340838c5e15dc28985150e060eec0e0407f800e144c24286550e050106003849b01a100260058009001e0054015807b008201e625c8049006b00d4003406d800e0ed41d8846b05da09da004c007002a003c0628703054a13d401585130c3218843ab858d00f6002425c813d0176106421184210cbe1a5c357824b04a616242cb807900ca1c841da827907610026003807b002a003c062870309ea00ac28986210b1a18643ab82a500da01fc09e80bb0832108c210865f0d2e1abc12582530b12165c03c80650e4200241da4079800e00ec029864901b601e203fc00b000e005400780c5009201be25784b100de021c45c848280db001c007847104620424079800680bf12e402f402588460092035c69d091a1a92020c3950135007600381fb0315003e27a800f026a00540de807e801f005400780a1008211f404289ea801f00540de84f5026a144c30c875700f6003c549805a801f001c0208135002a06f4064801d095e12c405388b9079618742798235001d007600380c902fa10940d1801d067212cc40c814b0dfa022a020c007002a06f427a81350a2618643ab807b0082028413f806b12f211f4055805a80d7001c4e582950e5218e40354041802a06f427a81350a26185c38a86190eae17fc03d85090246059c041806d008a202c0204083800e059c1c38015037a13d428485130c2e1c544bc884501e605bc18980810d0901be0038387108a1bbc25880f3010e281a036c9910016031c05d80ad037a1a3c348869901060b7c07e404189be1a1a00ac0150073001c03d849901d220a43d0847b024e0c2c18380c2802b01ec00a84f5011a00e403680410c321d5c094841d0d4602e434088fb0d2101b600a83d509ea01bc382807e8073001c00a83d509ea00e403f40438c321d5c01f404187aa13d43bc851302ca02e420b83d30d8d0056003801501ee126402080a900160124036813500f613d405240158aba001c0218067002a027403d8a93013502ae0438814802b1574003804300ce01bc3828015014f13d428986170e2a1a5c34286490b421b1200ac007002a25e2037c00709421c043fb830701e5010e005800700f601240b5804300de0274015809a80df001c430811f00dd010e003878910c201ec01e80430056003404d40a5812e0aca051c6a3083a2a6204dc4f50ef2025e3ac805a80ef06ec03b86a280db001c0fc806c8117001c0fd811880ff0d5c01f407d800e0bcc02983f3113e0edc3908325124a019202fc38100bd01ce003820f125201be39086ee809b21843c48043800e014c3de8288807f1a5c04d86a2807b06240034031800e07f40a0402584aa029a004c00705ea0bb42358a150012136200fc00b11fe099447e400b8322001e0758673000e072400580310376009400f80e702e204b40858812803f002c01880df000e07240dd80250196039401e801f008500f65058772804b002c00381c9004a00f42488889019900f600581c501ce05c400381c90a1206ec08587188063002c28480070392009407b810b0376033424885130c2e1c5401885c101cd00c600381c9021606ec005802501ee033424885130c4615f4072804d116a010a005c007039200940dd810b014600c401e800b0926124401f86190a2a0acc0ea808b004100fe03d825b000e06ec3ab814d0f52196404486aa8017028c018800b04b6001c0e480250376042c28986190eae03b425c807b00e6053201ec0310146001c0e481bb007a00fc24886ab00f6051c20e8641016a04ba01fc0310016028c12d8007039200940dd810b0a2618643ab80ed097201ec0a6895d007d00f600381c911120092018c00b0146096c00381c9004a06ec07b8031007a1214381849107560c8433f847302e203c40ca8419026d00f604b80070392009407b80a30376042c28986190eae01f40764031800e072401280f70016028c2848031092219fc34782290b6623d2018c007039206ec085807f0a25002e005801f853a01ba005c00b038a01ec051825b000e07240dd8155029a007c0ea86190155002e02680070392009407b81c50376042c005803d0c322a7c018403d800e072401280f70146096c085803d00fb12e403e4073895e00844ae8073145d028e00386a280ff01fc30c4097800e023606989aa80df001c010404d8ffa02943904033852e0802003c00701d500b613487fa803f042c19b851502aa1864128804d028e18f2005c6ad0d2612440864007809619cc003802d018202340198673005600b40608007011a04c400f861904521d5c012807b02161a5c32481470d760e1c005818d097201bc1e080f9018e092c20c822b02b90236060802500f6)) (q (ReplayFast.packedGroup 6 0xc00080d50926124404a80cd001a00fa000c003090a000427a8007001e013c0098009012606ec28a86190bbe1d5c002841d00be031a004c003000e1c0c005800f000200442428009006600c400a84f300aa07ac02c8063006d001600380050005004e00580070306000a005c00b001f001c3828002800f0024019800f007e13cc1678006801f000c0de8009006602240bc8031019e25ca006c2e9000f002400e8053007e0d84024803300ce000c24280ff00c1000e025800d0006002401984f300f600040098217000e008414e8a2f006a027c263802f008601b2003c007001b000c005c009006613cc390801f001a131c00788da800f01ec00482930002027400584b9000d00560048031000200f40208065008e00a43ba401380120004019836912f2004c07f8047029204ac018815b048e02c403140138002002401980b7004613cc26384e10086011c02681bf1039003e01d80488007000c025400b80560092001c0010006027403d8115026a0054005811300261a7c32186bd0c32187c30b81f50bfe1d5c30585790e2a003c32c88010275003e000809d014e097c32181f500f6014412e85870b32092c0048123002e023c0078680802f002400b81230a120b0c0a884e10d0221ec0bd80808007002403d8033001a140409f873300b60a7c00140178066006c08d80ee802720cc00584bb002500560048001006600c402a829300b200b440e8068802700042fc400b8702107408a8009044a044c00580450fda186412f825d0bbe1d5c2e588fd018e0d3c00b85890bae164c19a80268017044c30c8757022a10740638381083a00241128113008a1fb430c814f069e002a000c0010095003e27a8a110c321d5c05d825d0c2e1c542ff81dd0a1205ec0da400d8066257428040058926035a000c4f5000a06ec004803300e2000403d800f00ba003400980150136121405f40138002003c03884b90069003e03d800100e213d400281bb00ba003454980150152026a000c0050376002401c800f00f6004c03e80010e06003400c80a70496018c3908056803312e4009807d00e2003c037401380e2001400786ed09ea06ec00480330e0a144c30f85790026003454980a70cbe092c092806a80270e1c02b400f80e2001400480330032019c009800d1526003a038c00501a61f84004405d800a0232003c05d000d01b6119800680030004003406b92b6001a034c161000d019e213800680cb2144003406380ca001a030c1a5000d016e15f800680af1fc400340558e76001a029c099000d013e0e08006809b29d40034049863e001a023c80f000d010e136800680831374003403f8bca001a01ec1f9000d00ee02a80068073014c003403382fe001a018c267000d007e0848006803b043c003401b8202001a00cc213000d003e0038005037600240bf810702e6092c00740158376016c317857703b2144a007c0a700d603e2002c007001205fc133820f001e299c1218aa10356006c1a2807b0e760a4c002847701ba054c15e400f8012003c003820f04ce01ec39d829308ee258c0a981b1057a013c06e822e801f012c003800911761aec02382a500f606f4004822500560e5403180250c321304261800b8bbe1d5c00f4009800e0024007800b012601c403a80190012003c0058115010e06ec00e84870976027400a401d801e00640dd8031003a06f402181128063001c004800f001601c4049801d012205b200ec0070012003c005807102d6024a00cc00b001e002407281f501c50056007807b152e0212005c0150032002c01c87028017001c0048019001e06ec00581d1002a1bb400e80a100f6020c045841d02fa0114019824b0222042410a81db044d00760a080068017002c0038009001e006404186ed002a074403e83f9082201241e7824b037606a40534019800e0054007807b0012043c1dd86830376006405180df019a263c08b838107ba124401d81388033001c00781bb002a1a0c1dd810f0012007400c80310066124433f81dd0d3900ce003807b083a00240e88045041a092c30c81b10bbe1dba018c019001e00241ee8a2103ba19fa00ec00700ea005200cc00f146a002200ac007001e01ec0048115002a1bb404181bb0032022c20e81290c5e15dc0708203014200f451081f30cad006600380150e0a002400786ed02fa020c0e880530dfa1854082895312ea003c0dd8115007e003454b4015802a002400781d8802b003c0dd8981003a018c30c8757007e012a007c009001e00540258009001e01e40058019001e01ec018800d005600cc38180408067001c019817d101a2752022c4f5041a1d641054019800e00cc007800903a2014c4fc8079000e1c84029878910c20064039806105ea01b41aa847905ad00ce0258007006601140338056808b001c005807b0066003c3c48069001a1c14015804180920092019c00f006601e40044033809a001a007c041001201140198a4500f60294007807f083a027408140458096003c03b8045000e043c023848501b10116003807b001e01140238395005601dc0ab820d0c32177c3ab820b0496142c01d88fd0d7501de0258007008e003c02bc1bd00f600ac1ca8a93004b055c04b820c801f001c00480f5001200cc03b80070246011c1e5800f009600ac0de800d022618643ab85ff022a01ec34b86cf000e) (ReplayFast.packedGroup 0 0x1d6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2467371 : (runProg 6 (evenMask 217) (s2467371,get4 s2467371 0) p2467371).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h48 h55 h56 h112 h122 h123 h125
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u8 := (R u23 (R u7 Z286 7) 23)
  have u3 := (R u23 (R u7 Z293 7) 23)
  have u15 := (R u23 (R u7 Z295 7) 23)
  have u39 := (R u23 (R u7 Z297 7) 23)
  have u87 := (R u23 Z1110 23)
  have u24 := (R u55 (R u23 (R u7 Z1120 7) 23) 55)
  have u21 := (R u55 (R u23 (R u7 Z1126 7) 23) 55)
  have u19 := (R u55 (R u23 (R u7 Z1129 7) 23) 55)
  have u31 := (R u55 (R u23 (R u7 Z1130 7) 23) 55)
  have u119 := (R u55 Z2806 55)
  have u53 := (R u56 (R u55 (R u23 Z2810 23) 55) 56)
  have u51 := (R u56 (R u55 (R u23 Z2813 23) 55) 56)
  have u63 := (R u56 (R u55 (R u23 Z2815 23) 55) 56)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have u115 := (R (R (R Z4141 u48 48) u51 51) u112 112)
  have u117 := (R (R (R Z4142 u48 48) u53 53) u112 112)
  have u127 := (R (R (R Z4146 u48 48) u63 63) u112 112)
  have u113 := (R u121 (R u117 (R u115 Z2525 115) 117) 121)
  have good : Claims4 f s2467371 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1406,Z2279,Z3778⟩,⟨Z577,Z1525,(R (R (R u115 Z2645 115) u119 119) u123 123),Z4066⟩,⟨Z873,Z1746,(R u57 Z2953 57),Z873⟩,⟨(R u121 Z1251 121),(R u57 Z2070 57),Z3353,(R u121 Z1251 121)⟩⟩,⟨⟨(R u71 Z312 71),Z1422,Z2337,Z3863⟩,⟨(R Z630 u69 69),(R u127 Z1579 127),(R u115 Z2683 115),Z4092⟩,⟨(R (R Z945 u67 67) u87 87),Z1829,(R (R Z3099 u122 122) u123 123),(R (R Z945 u67 67) u87 87)⟩,⟨Z1298,Z2141,Z3512,Z1298⟩⟩,⟨⟨Z437,(R Z1476 u125 125),Z2382,Z4020⟩,⟨Z682,Z1639,(R u56 Z2767 56),Z4121⟩,⟨Z1002,(R u117 Z1890 117),Z3199,Z1002⟩,⟨Z1356,Z2195,Z3602,Z1356⟩⟩,⟨⟨Z503,Z1499,Z2564,Z4041⟩,⟨(R (R Z787 u72 72) u112 112),Z1710,(R u57 Z2922 57),(R (R Z787 u72 72) u112 112)⟩,⟨(R u70 Z1102 70),(R u70 Z1950 70),(R u56 Z3279 56),(R u70 Z1102 70)⟩,⟨Z1384,Z2239,Z3710,Z1384⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1410,Z2301,Z3828⟩,⟨Z590,Z1530,(R u56 Z2659 56),Z4074⟩,⟨Z880,Z1777,(R u57 Z3002 57),Z880⟩,⟨(R u121 Z1258 121),(R u121 Z2096 121),Z3376,(R u121 Z1258 121)⟩⟩,⟨⟨(R u65 Z396 65),(R (R Z1450 u21 21) u31 31),Z2360,Z3873⟩,⟨(R u6 Z647 6),(R Z1610 u31 31),Z2693,Z4100⟩,⟨(R (R Z976 u19 19) u24 24),Z1846,(R Z3104 u122 122),(R (R Z976 u19 19) u24 24)⟩,⟨(R Z1317 u122 122),Z2156,Z3566,(R Z1317 u122 122)⟩⟩,⟨⟨Z451,(R Z1480 u125 125),(R u127 Z2424 127),(R (R Z4024 u48 48) u112 112)⟩,⟨(R u71 Z721 71),(R u1 Z1650 1),(R u117 Z2786 117),Z4129⟩,⟨(R u117 Z1048 117),Z1905,(R (R Z3207 u122 122) u125 125),(R u117 Z1048 117)⟩,⟨(R Z1371 u123 123),(R Z2220 u123 123),Z3619,(R Z1371 u123 123)⟩⟩,⟨⟨Z510,Z1509,Z2580,Z4049⟩,⟨(R u65 Z830 65),Z1722,(R u57 Z2926 57),(R u65 Z830 65)⟩,⟨(R (R (R Z1212 u72 72) u87 87) u120 120),(R u71 Z1993 71),(R u127 Z3297 127),(R (R (R Z1212 u72 72) u87 87) u120 120)⟩,⟨Z1388,Z2253,Z3716,Z1388⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z1414,(R Z2323 u125 125),Z3835⟩,⟨Z612,Z1563,(R u56 Z2664 56),Z4079⟩,⟨Z889,(R u115 Z1784 115),Z3073,Z889⟩,⟨Z1269,(R u121 Z2104 121),Z3441,Z1269⟩⟩,⟨⟨(R u65 Z405 65),Z1456,Z2365,Z3877⟩,⟨(R u70 Z664 70),Z1616,(R (R (R u117 (R Z2748 u113 113) 117) u119 119) u125 125),Z4106⟩,⟨Z985,Z1851,Z3158,Z985⟩,⟨(R Z1321 u122 122),(R Z2166 u122 122),Z3572,(R Z1321 u122 122)⟩⟩,⟨⟨Z460,Z1488,(R u57 Z2496 57),Z4032⟩,⟨(R u71 Z729 71),(R u65 Z1679 65),Z2797,(R (R Z4144 u48 48) u112 112)⟩,⟨(R (R Z1079 u21 21) u24 24),(R u70 Z1935 70),(R u127 (R (R (R Z3258 u119 119) u123 123) u125 125) 127),(R (R Z1079 u21 21) u24 24)⟩,⟨Z1375,Z2225,Z3641,Z1375⟩⟩,⟨⟨(R Z522 u67 67),Z1514,(R (R Z2589 u113 113) u122 122),Z4053⟩,⟨Z845,Z1731,(R u121 Z2944 121),Z845⟩,⟨(R u57 Z1220 57),(R Z2005 u119 119),Z3318,(R u57 Z1220 57)⟩,⟨Z1392,Z2263,Z3722,Z1392⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1418,Z2329,Z3859⟩,⟨Z622,(R u127 Z1570 127),(R u115 Z2676 115),Z4083⟩,⟨Z926,Z1799,Z3077,Z926⟩,⟨Z1291,Z2112,Z3491,Z1291⟩⟩,⟨⟨Z417,Z1465,(R Z2377 u112 112),Z4016⟩,⟨(R u70 Z674 70),Z1628,Z2753,Z4114⟩,⟨Z993,(R u117 Z1881 117),Z3180,Z993⟩,⟨(R Z1346 u19 19),Z2170,Z3578,(R Z1346 u19 19)⟩⟩,⟨⟨(R Z469 u66 66),Z1493,Z2547,Z4037⟩,⟨(R (R (R Z761 u8 8) u15 15) u48 48),Z1693,(R u57 Z2915 57),Z4165⟩,⟨(R u70 Z1093 70),(R u70 Z1944 70),(R u127 (R (R (R Z3263 u119 119) u123 123) u125 125) 127),(R u70 Z1093 70)⟩,⟨Z1380,Z2232,Z3690,Z1380⟩⟩,⟨⟨Z553,Z1519,(R u115 Z2630 115),Z4061⟩,⟨Z860,(R Z1742 u66 66),(R u57 Z2949 57),Z860⟩,⟨(R u57 Z1229 57),(R (R (R Z2061 u72 72) u112 112) u120 120),Z3335,(R u57 Z1229 57)⟩,⟨Z1402,(R Z2270 u112 112),Z3749,Z1402⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1407,Z2297,Z3780⟩,⟨Z578,Z1526,(R (R (R u115 (R Z2646 u113 113) 115) u119 119) u123 123),Z4067⟩,⟨Z875,(R (R (R Z1769 u3 3) u39 39) u51 51),(R u57 Z2954 57),Z875⟩,⟨(R u121 Z1252 121),(R u57 Z2074 57),Z3372,(R u121 Z1252 121)⟩⟩,⟨⟨(R (R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72) u87 87),Z1426,Z2339,Z3864⟩,⟨Z633,(R Z1581 u87 87),Z2687,(R (R Z4094 u48 48) u112 112)⟩,⟨Z951,Z1837,(R (R Z3100 u122 122) u123 123),Z951⟩,⟨Z1303,Z2142,Z3528,Z1303⟩⟩,⟨⟨Z440,(R Z1477 u125 125),Z2419,Z4021⟩,⟨(R u71 Z714 71),Z1640,(R u56 Z2768 56),Z4123⟩,⟨Z1003,(R u117 Z1892 117),Z3200,Z1003⟩,⟨Z1362,Z2214,Z3613,Z1362⟩⟩,⟨⟨Z504,Z1500,Z2565,Z4045⟩,⟨(R (R Z789 u72 72) u112 112),(R Z1715 u2 2),(R u57 Z2923 57),(R (R Z789 u72 72) u112 112)⟩,⟨(R u70 Z1103 70),(R u70 Z1951 70),(R u56 Z3282 56),(R u70 Z1103 70)⟩,⟨Z1385,Z2243,Z3712,Z1385⟩⟩⟩,⟨⟨⟨Z161,Z1411,Z2304,Z3829⟩,⟨Z599,Z1531,(R u56 Z2660 56),Z4075⟩,⟨Z882,(R u115 Z1778 115),(R u57 Z3003 57),Z882⟩,⟨(R u121 Z1260 121),(R u121 Z2098 121),Z3380,(R u121 Z1260 121)⟩⟩,⟨⟨(R u65 Z399 65),(R Z1451 u31 31),Z2361,Z3874⟩,⟨(R u6 Z650 6),(R (R Z1611 u24 24) u31 31),(R Z2699 u120 120),Z4102⟩,⟨(R Z977 u24 24),Z1848,(R u57 Z3111 57),(R Z977 u24 24)⟩,⟨(R Z1318 u122 122),Z2158,Z3568,(R Z1318 u122 122)⟩⟩,⟨⟨Z453,Z1481,(R u127 Z2425 127),Z4025⟩,⟨(R u71 Z723 71),(R u65 Z1670 65),(R u117 Z2787 117),Z4130⟩,⟨(R (R Z1051 u69 69) u87 87),(R u6 Z1912 6),(R Z3208 u125 125),(R (R Z1051 u69 69) u87 87)⟩,⟨(R Z1372 u123 123),(R Z2221 u123 123),Z3620,(R Z1372 u123 123)⟩⟩,⟨⟨Z516,Z1511,Z2583,Z4050⟩,⟨(R u65 Z832 65),Z1724,(R u57 Z2927 57),(R u65 Z832 65)⟩,⟨(R (R (R Z1213 u72 72) u87 87) u120 120),(R u71 Z1997 71),Z3303,(R (R (R Z1213 u72 72) u87 87) u120 120)⟩,⟨Z1389,Z2257,Z3718,Z1389⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z1415,(R Z2325 u125 125),Z3837⟩,⟨Z613,(R u127 Z1564 127),(R u56 Z2665 56),Z4080⟩,⟨(R Z892 u66 66),(R u115 Z1786 115),Z3074,(R Z892 u66 66)⟩,⟨Z1277,(R u121 Z2106 121),Z3446,Z1277⟩⟩,⟨⟨(R u65 Z408 65),Z1457,Z2372,Z3879⟩,⟨(R u70 Z667 70),Z1617,(R (R (R u117 Z2750 117) u119 119) u125 125),Z4110⟩,⟨Z986,Z1852,Z3177,Z986⟩,⟨Z1322,(R Z2167 u122 122),Z3574,Z1322⟩⟩,⟨⟨Z463,Z1490,(R u57 Z2497 57),Z4033⟩,⟨(R u71 Z730 71),(R u65 Z1681 65),(R Z2805 u120 120),(R (R Z4145 u48 48) u112 112)⟩,⟨(R u70 Z1086 70),(R u70 Z1938 70),(R u127 (R (R (R Z3259 u119 119) u123 123) u125 125) 127),(R u70 Z1086 70)⟩,⟨Z1376,Z2226,Z3642,Z1376⟩⟩,⟨⟨(R Z526 u67 67),Z1516,(R (R Z2591 u113 113) u122 122),(R (R Z4055 u48 48) u112 112)⟩,⟨Z854,Z1733,(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125),Z854⟩,⟨(R u57 Z1223 57),Z2011,Z3320,(R u57 Z1223 57)⟩,⟨Z1393,Z2264,Z3724,Z1393⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1419,Z2334,Z3860⟩,⟨Z625,Z1572,(R u115 Z2677 115),Z4088⟩,⟨(R u115 Z928 115),Z1820,Z3078,(R u115 Z928 115)⟩,⟨Z1292,Z2117,Z3508,Z1292⟩⟩,⟨⟨Z421,Z1466,(R Z2378 u112 112),Z4017⟩,⟨(R u70 Z676 70),Z1629,(R u56 Z2764 56),(R (R Z4115 u48 48) u112 112)⟩,⟨Z998,(R u117 Z1884 117),Z3181,Z998⟩,⟨(R (R Z1347 u19 19) u31 31),Z2191,Z3579,(R (R Z1347 u19 19) u31 31)⟩⟩,⟨⟨Z474,Z1494,Z2551,Z4038⟩,⟨(R (R (R Z763 u8 8) u15 15) u48 48),Z1701,(R u57 Z2916 57),(R (R (R Z763 u8 8) u15 15) u48 48)⟩,⟨(R u70 Z1095 70),(R u70 Z1946 70),Z3264,(R u70 Z1095 70)⟩,⟨Z1381,Z2233,Z3696,Z1381⟩⟩,⟨⟨Z568,Z1520,(R (R (R u115 (R Z2641 u113 113) 115) u119 119) u123 123),Z4063⟩,⟨Z863,(R Z1743 u66 66),(R u57 Z2950 57),Z863⟩,⟨(R u57 Z1231 57),(R (R (R Z2063 u72 72) u112 112) u120 120),Z3337,(R u57 Z1231 57)⟩,⟨Z1403,(R Z2271 u112 112),Z3763,Z1403⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1408,Z2298,Z3823⟩,⟨Z579,Z1528,Z2647,(R (R Z4069 u48 48) u112 112)⟩,⟨Z876,Z1774,(R u57 Z2955 57),Z876⟩,⟨(R u121 Z1255 121),(R u57 Z2076 57),Z3373,(R u121 Z1255 121)⟩⟩,⟨⟨Z368,Z1428,Z2346,Z3866⟩,⟨(R u6 Z635 6),Z1587,Z2688,Z4095⟩,⟨(R (R Z973 u19 19) u24 24),Z1839,(R (R Z3101 u122 122) u123 123),(R (R Z973 u19 19) u24 24)⟩,⟨Z1309,Z2150,Z3531,Z1309⟩⟩,⟨⟨Z448,(R Z1478 u125 125),(R u127 Z2420 127),Z4022⟩,⟨(R u71 Z717 71),(R u1 Z1647 1),(R u117 Z2784 117),(R (R Z4124 u48 48) u112 112)⟩,⟨(R u117 Z1037 117),(R u117 Z1895 117),(R (R Z3205 u122 122) u125 125),(R u117 Z1037 117)⟩,⟨Z1365,(R Z2217 u123 123),Z3615,Z1365⟩⟩,⟨⟨Z506,Z1502,Z2567,Z4046⟩,⟨(R u65 Z821 65),(R Z1716 u2 2),(R u57 Z2924 57),(R u65 Z821 65)⟩,⟨Z1105,(R u71 Z1988 71),(R u127 Z3291 127),Z1105⟩,⟨Z1386,Z2251,Z3713,Z1386⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z1412,Z2307,Z3830⟩,⟨(R (R Z601 u5 5) u15 15),Z1533,Z2661,Z4077⟩,⟨Z884,(R u115 Z1780 115),(R u57 Z3015 57),Z884⟩,⟨(R u121 Z1261 121),(R u121 Z2100 121),Z3437,(R u121 Z1261 121)⟩⟩,⟨⟨(R u65 Z402 65),(R (R Z1452 u21 21) u31 31),Z2362,Z3875⟩,⟨(R u6 Z653 6),(R (R Z1612 u24 24) u31 31),(R u117 Z2736 117),Z4103⟩,⟨Z980,Z1849,(R u57 Z3112 57),Z980⟩,⟨(R Z1319 u122 122),Z2161,Z3569,(R Z1319 u122 122)⟩⟩,⟨⟨Z457,Z1482,(R u127 Z2427 127),Z4029⟩,⟨(R u71 Z726 71),(R u65 Z1673 65),(R u117 Z2788 117),(R (R Z4132 u48 48) u112 112)⟩,⟨(R u6 Z1074 6),(R u6 Z1920 6),(R (R Z3209 u122 122) u125 125),(R u6 Z1074 6)⟩,⟨(R Z1373 u123 123),(R Z2222 u123 123),Z3633,(R Z1373 u123 123)⟩⟩,⟨⟨Z519,Z1512,Z2586,Z4051⟩,⟨(R u65 Z835 65),Z1727,(R u57 Z2928 57),(R u65 Z835 65)⟩,⟨(R (R (R Z1214 u72 72) u87 87) u120 120),(R u71 Z1999 71),(R (R Z3316 u112 112) u120 120),(R (R (R Z1214 u72 72) u87 87) u120 120)⟩,⟨Z1390,Z2258,Z3719,Z1390⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z1416,(R Z2326 u125 125),Z3854⟩,⟨Z616,Z1566,(R u56 Z2666 56),Z4081⟩,⟨(R Z894 u66 66),(R u115 Z1789 115),Z3075,(R Z894 u66 66)⟩,⟨Z1286,(R u121 Z2107 121),Z3470,Z1286⟩⟩,⟨⟨(R u65 Z409 65),Z1459,Z2374,Z3881⟩,⟨(R u70 Z668 70),Z1620,(R (R u117 (R Z2751 u113 113) 117) u125 125),Z4111⟩,⟨Z990,(R (R (R Z1875 u5 5) u39 39) u53 53),Z3178,Z990⟩,⟨(R (R Z1344 u19 19) u31 31),(R Z2168 u122 122),Z3575,(R (R Z1344 u19 19) u31 31)⟩⟩,⟨⟨Z466,Z1491,Z2541,Z4035⟩,⟨(R u71 Z732 71),(R u65 Z1684 65),(R u56 (R Z2885 u24 24) 56),Z4150⟩,⟨(R u70 Z1089 70),(R u70 Z1940 70),(R u127 (R (R Z3260 u123 123) u125 125) 127),(R u70 Z1089 70)⟩,⟨Z1378,Z2227,Z3656,Z1378⟩⟩,⟨⟨Z527,Z1517,(R (R Z2592 u113 113) u122 122),Z4056⟩,⟨Z856,Z1736,(R u57 Z2947 57),Z856⟩,⟨(R u57 Z1225 57),(R u56 Z2023 56),Z3331,(R u57 Z1225 57)⟩,⟨Z1394,Z2265,Z3733,Z1394⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1420,Z2335,Z3861⟩,⟨(R Z627 u69 69),(R u127 Z1573 127),(R u115 Z2681 115),Z4090⟩,⟨(R u115 Z933 115),Z1823,Z3095,(R u115 Z933 115)⟩,⟨Z1293,Z2138,Z3509,Z1293⟩⟩,⟨⟨Z424,Z1468,(R Z2379 u112 112),Z4018⟩,⟨(R u70 Z677 70),Z1634,(R u56 Z2765 56),Z4116⟩,⟨Z1000,(R u117 Z1886 117),Z3183,Z1000⟩,⟨Z1350,Z2193,Z3589,Z1350⟩⟩,⟨⟨Z484,Z1496,Z2562,Z4039⟩,⟨Z771,Z1705,(R u57 Z2918 57),Z771⟩,⟨(R u70 Z1099 70),(R u70 Z1947 70),(R u56 Z3275 56),(R u70 Z1099 70)⟩,⟨Z1382,Z2237,Z3707,Z1382⟩⟩,⟨⟨Z574,Z1522,(R (R (R u115 (R Z2642 u113 113) 115) u119 119) u123 123),Z4064⟩,⟨(R Z866 u2 2),(R Z1744 u66 66),(R u57 Z2951 57),(R Z866 u2 2)⟩,⟨(R u121 Z1246 121),Z2064,Z3339,(R u121 Z1246 121)⟩,⟨Z1404,(R Z2274 u112 112),Z3775,Z1404⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z1409,Z2299,Z3827⟩,⟨Z580,Z1529,(R u56 Z2658 56),Z4070⟩,⟨Z878,(R u115 Z1775 115),(R u57 Z2956 57),Z878⟩,⟨(R u121 Z1257 121),(R u121 Z2093 121),Z3375,(R u121 Z1257 121)⟩⟩,⟨⟨(R u1 Z373 1),(R (R Z1449 u21 21) u31 31),(R Z2353 u48 48),Z3868⟩,⟨(R u6 Z638 6),(R (R Z1609 u24 24) u31 31),Z2689,Z4099⟩,⟨(R Z975 u19 19),Z1841,(R (R Z3102 u122 122) u123 123),(R Z975 u19 19)⟩,⟨Z1312,Z2154,Z3564,Z1312⟩⟩,⟨⟨Z450,(R Z1479 u125 125),(R u127 Z2422 127),Z4023⟩,⟨(R u71 Z720 71),(R u1 Z1649 1),(R u117 Z2785 117),Z4125⟩,⟨(R u117 Z1039 117),(R Z1900 u69 69),(R (R Z3206 u122 122) u125 125),(R u117 Z1039 117)⟩,⟨(R Z1370 u123 123),(R Z2219 u123 123),Z3616,(R Z1370 u123 123)⟩⟩,⟨⟨Z507,Z1508,Z2579,Z4048⟩,⟨(R u65 Z824 65),Z1721,(R u57 Z2925 57),(R u65 Z824 65)⟩,⟨Z1200,(R u71 Z1991 71),(R u127 Z3294 127),Z1200⟩,⟨Z1387,Z2252,Z3715,Z1387⟩⟩⟩,⟨⟨⟨Z187,Z1413,Z2313,Z3833⟩,⟨Z609,Z1561,Z2662,Z4078⟩,⟨Z886,Z1783,Z3052,Z886⟩,⟨Z1263,(R u121 Z2102 121),Z3439,Z1263⟩⟩,⟨⟨(R u65 Z403 65),Z1455,Z2363,Z3876⟩,⟨(R u70 Z661 70),Z1615,(R (R (R u117 (R Z2747 u113 113) 117) u119 119) u125 125),(R (R Z4105 u48 48) u112 112)⟩,⟨Z981,Z1850,(R u57 Z3124 57),Z981⟩,⟨(R Z1320 u122 122),(R Z2164 u122 122),Z3570,(R Z1320 u122 122)⟩⟩,⟨⟨Z459,Z1485,(R Z2430 u112 112),Z4030⟩,⟨(R u71 Z727 71),(R u65 Z1675 65),Z2796,(R (R Z4140 u48 48) u112 112)⟩,⟨(R u6 Z1077 6),(R u6 Z1924 6),(R u127 Z3247 127),(R u6 Z1077 6)⟩,⟨(R Z1374 u123 123),Z2223,Z3635,(R Z1374 u123 123)⟩⟩,⟨⟨(R Z521 u67 67),Z1513,(R (R Z2588 u113 113) u122 122),Z4052⟩,⟨(R Z840 u113 113),Z1730,(R u57 Z2929 57),(R Z840 u113 113)⟩,⟨Z1216,(R u71 Z2002 71),Z3317,Z1216⟩,⟨Z1391,Z2259,Z3721,Z1391⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1417,(R Z2328 u125 125),Z3858⟩,⟨Z618,(R u127 Z1567 127),(R u115 Z2675 115),(R (R Z4082 u48 48) u112 112)⟩,⟨(R Z895 u66 66),(R Z1794 u67 67),Z3076,(R Z895 u66 66)⟩,⟨Z1290,(R u121 Z2109 121),Z3472,Z1290⟩⟩,⟨⟨(R u65 Z412 65),Z1462,(R Z2376 u112 112),Z4015⟩,⟨(R u70 Z673 70),Z1623,(R (R (R u117 (R Z2752 u113 113) 117) u119 119) u125 125),Z4113⟩,⟨Z992,Z1880,Z3179,Z992⟩,⟨(R Z1345 u31 31),(R Z2169 u122 122),Z3577,(R Z1345 u31 31)⟩⟩,⟨⟨(R Z468 u66 66),Z1492,Z2545,Z4036⟩,⟨Z739,(R Z1687 u113 113),(R u57 Z2914 57),Z4151⟩,⟨(R u70 Z1091 70),(R u70 Z1941 70),(R u127 (R (R Z3262 u119 119) u123 123) 127),(R u70 Z1091 70)⟩,⟨Z1379,Z2231,Z3670,Z1379⟩⟩,⟨⟨Z551,Z1518,(R Z2593 u122 122),Z4060⟩,⟨Z858,(R Z1741 u66 66),(R u57 Z2948 57),Z858⟩,⟨(R u57 Z1226 57),(R (R (R Z2033 u8 8) u39 39) u48 48),Z3333,(R u57 Z1226 57)⟩,⟨Z1395,Z2269,Z3735,Z1395⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1421,Z2336,Z3862⟩,⟨(R Z628 u69 69),(R u127 Z1576 127),(R u115 Z2682 115),Z4091⟩,⟨(R u115 Z939 115),Z1828,Z3096,(R u115 Z939 115)⟩,⟨Z1295,Z2140,Z3510,Z1295⟩⟩,⟨⟨Z431,Z1471,(R Z2381 u112 112),Z4019⟩,⟨(R u70 Z679 70),Z1635,(R u56 Z2766 56),Z4120⟩,⟨Z1001,Z1889,Z3198,Z1001⟩,⟨Z1353,Z2194,Z3591,Z1353⟩⟩,⟨⟨Z501,Z1497,Z2563,(R (R Z4040 u48 48) u112 112)⟩,⟨Z777,Z1707,(R u57 Z2919 57),Z777⟩,⟨(R u70 Z1100 70),(R u70 Z1949 70),Z3277,(R u70 Z1100 70)⟩,⟨Z1383,Z2238,Z3708,Z1383⟩⟩,⟨⟨Z575,Z1523,(R (R u115 (R Z2644 u113 113) 115) u123 123),Z4065⟩,⟨Z872,(R Z1745 u66 66),(R u57 Z2952 57),Z872⟩,⟨(R u121 Z1249 121),(R u57 Z2067 57),Z3341,(R u121 Z1249 121)⟩,⟨Z1405,Z2276,Z3776,Z1405⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2467371 ok2467371)
