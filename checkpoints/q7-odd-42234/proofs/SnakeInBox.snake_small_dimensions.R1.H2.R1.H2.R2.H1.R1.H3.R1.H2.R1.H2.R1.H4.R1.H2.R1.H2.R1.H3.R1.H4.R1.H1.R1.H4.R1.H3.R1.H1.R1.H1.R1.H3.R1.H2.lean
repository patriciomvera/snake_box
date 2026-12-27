import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s2398580 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 132507057873069) (lf 286739) (lf 286739)) (node (lf 93469629776035) (lf 3440961) (lf 93469629776035) (lf 93469629776035)) (node (lf 140200686117047) (lf 136351522422836) (lf 140200686117047) (lf 140200686117047)) (lf 123709622509769)) (node (node (lf 1695903) (lf 141303419314353) (lf 1695903) (lf 1695903)) (node (lf 8560118005452542083208) (lf 3506533) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 5839118407) (lf 138553498501216) (lf 5839118407) (lf 5839118407)) (lf 1008927827197329564)) (node (node (lf 100615985504407) (lf 17249067231) (lf 100615985504407) (lf 100615985504407)) (node (lf 106114751783081) (lf 13422362629) (lf 106114751783081) (lf 106114751783081)) (lf 7315497029) (lf 141302345490593)) (node (node (lf 6241394717) (lf 3326223) (lf 6241394717) (lf 6241394717)) (node (lf 66524279119913) (lf 12215001142) (lf 66524279119913) (lf 66524279119913)) (lf 48933972254741) (lf 7584161833))) (node (node (node (lf 172037) (lf 62129856929839) (lf 172037) (lf 172037)) (node (lf 125905692565667) (lf 3457353) (lf 125905692565667) (lf 125905692565667)) (node (lf 1441187619047669792) (lf 116561118134336) (lf 1441187619047669792) (lf 1441187619047669792)) (lf 9150593986187843240136)) (node (node (lf 5570207763) (lf 2089209) (lf 5570207763) (lf 5570207763)) (node (lf 3020251173) (lf 3309933) (lf 3020251173) (lf 3020251173)) (node (lf 57730333745223) (lf 139654889193596) (lf 57730333745223) (lf 57730333745223)) (lf 52232909938719)) (node (node (lf 18143619768329) (lf 141304358904001) (lf 18143619768329) (lf 18143619768329)) (node (lf 1482805) (lf 16643981317) (lf 1482805) (lf 1482805)) (lf 14027448519) (lf 6778806339)) (node (node (lf 6375612447) (lf 3490073) (lf 6375612447) (lf 6375612447)) (node (lf 136902151184565) (lf 15704662122) (lf 136902151184565) (lf 136902151184565)) (lf 990910679573102740) (lf 132506789388489))) (node (node (node (lf 1122313) (lf 140203907735759) (lf 1122313) (lf 1122313)) (node (lf 3691372583) (lf 3424597) (lf 3691372583) (lf 3691372583)) (node (lf 97322144410151951708749891) (lf 131954818023496) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 999920078253801626)) (node (node (lf 46732801155093) (lf 17249018041) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288719399) (lf 3449251) (lf 3288719399) (lf 3288719399)) (lf 128107668971721) (lf 122610245099727)) (node (node (lf 119309428007063) (lf 9482761497348356702400) (lf 119309428007063) (lf 119309428007063)) (node (lf 34638441930775) (lf 12214919222) (lf 34638441930775) (lf 34638441930775)) (lf 62127843418185) (lf 13134550210374361710628)) (node (node (lf 8191210140627843104918) (lf 3227943) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1581237) (lf 119856968712216) (lf 1581237) (lf 1581237)) (lf 122609976533143) (lf 109412288176133265261609034))) (node (node (node (lf 1286277) (lf 13577312605488510992464) (lf 1286277) (lf 1286277)) (node (lf 26940786647049) (lf 3277149) (lf 26940786647049) (lf 26940786647049)) (node (lf 117111478853827) (lf 128657222615126) (lf 117111478853827) (lf 117111478853827)) (lf 68725987057741)) (node (node (lf 7822230220957683957892) (lf 1711436586065690716) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040452263) (lf 3539327) (lf 16040452263) (lf 16040452263)) (lf 12175328513094859710530) (lf 53332689952801)) (node (node (lf 1270064574955225115) (lf 3178761) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 855785096552431766) (lf 15704580202) (lf 855785096552431766) (lf 855785096552431766)) (lf 5704933443) (lf 7449894983)) (node (node (lf 123708011454617) (lf 3391797) (lf 123708011454617) (lf 123708011454617)) (node (lf 1135012671294636188) (lf 125355600674856) (lf 1135012671294636188) (lf 1135012671294636188)) (lf 66526963769429) (lf 62129722712109)))) (node (node (node (node (lf 1204357) (lf 139104396091621) (lf 1204357) (lf 1204357)) (node (lf 29140078338083) (lf 3391811) (lf 29140078338083) (lf 29140078338083)) (node (lf 12819292319) (lf 109963377180726) (lf 12819292319) (lf 12819292319)) (lf 119311441666201)) (node (node (lf 139273) (lf 9445818464107210014896) (lf 139273) (lf 139273)) (node (lf 1342097980676988962) (lf 3424615) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 118211393167559) (lf 136354743648356) (lf 118211393167559) (lf 118211393167559)) (lf 1826911)) (node (node (lf 118208171532435) (lf 17114718399) (lf 118208171532435) (lf 118208171532435)) (node (lf 132503030833321) (lf 14362001413) (lf 132503030833321) (lf 132503030833321)) (lf 5436465227) (lf 123709890896033)) (node (node (lf 1286299) (lf 3195157) (lf 1286299) (lf 1286299)) (node (lf 66524816023577) (lf 13422960712) (lf 66524816023577) (lf 66524816023577)) (lf 12544182333624451366932) (lf 66528037642341))) (node (node (node (lf 1220741) (lf 69826572574799) (lf 1220741) (lf 1220741)) (node (lf 125906229469349) (lf 3195211) (lf 125906229469349) (lf 125906229469349)) (node (lf 141300197744825) (lf 125357211287616) (lf 141300197744825) (lf 141300197744825)) (lf 52233044189259)) (node (node (lf 82814444134824463330082835) (lf 2089143) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11879686315) (lf 3408241) (lf 11879686315) (lf 11879686315)) (lf 99135754491495030974873608) (lf 69825364418591)) (node (node (lf 48930482233365) (lf 141304224751809) (lf 48930482233365) (lf 48930482233365)) (node (lf 31339638464533) (lf 17046683653) (lf 31339638464533) (lf 31339638464533)) (lf 14966972619) (lf 811043)) (node (node (lf 6375596055) (lf 3277083) (lf 6375596055) (lf 6375596055)) (node (lf 106115288604825) (lf 16644186232) (lf 106115288604825) (lf 106115288604825)) (lf 48934106488855) (lf 128108474212521))) (node (node (node (lf 79791760605864921497911300) (lf 1144046262788374734) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 100617059377319) (lf 3359063) (lf 100617059377319) (lf 100617059377319)) (node (lf 111063963566275) (lf 117661971955796) (lf 111063963566275) (lf 111063963566275)) (lf 122060489179290)) (node (node (lf 83418980840616371454885892) (lf 141303956185305) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4228243499) (lf 3391869) (lf 4228243499) (lf 4228243499)) (lf 8560226109437932765320) (lf 140202699612319)) (node (node (lf 101715094446217) (lf 3219847) (lf 101715094446217) (lf 101715094446217)) (node (lf 34638307581975) (lf 13422878792) (lf 34638307581975) (lf 34638307581975)) (lf 101553901283135817486237712) (lf 128108474179749)) (node (node (lf 35736342732825) (lf 3424553) (lf 35736342732825) (lf 35736342732825)) (node (lf 1482925) (lf 131951596797976) (lf 1482925) (lf 1482925)) (lf 1777753) (lf 131407546245323))) (node (node (node (lf 253969) (lf 13577312604388730732592) (lf 253969) (lf 253969)) (node (lf 89464347826474012186542088) (lf 3318163) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 954873085387358340) (lf 139652339056726) (lf 954873085387358340) (lf 954873085387358340)) (lf 105180088500219139439820828)) (node (node (lf 47830433718291) (lf 208915598770268) (lf 47830433718291) (lf 47830433718291)) (node (lf 35737416622121) (lf 1089553) (lf 35737416622121) (lf 35737416622121)) (lf 129207314800843) (lf 12986944728738600517664)) (node (node (lf 10537361555) (lf 3326217) (lf 10537361555) (lf 10537361555)) (node (lf 31339772813337) (lf 16644104312) (lf 31339772813337) (lf 31339772813337)) (lf 5839151123) (lf 1612349146718289958)) (node (node (lf 8265006124671490523280) (lf 3522869) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 69823350956087) (lf 138549740404776) (lf 69823350956087) (lf 69823350956087)) (lf 66526426865689) (lf 68726792478765)))) (node (node (node (node (lf 1335431) (lf 1135039063399416036) (lf 1335431) (lf 1335431)) (node (lf 55528894308389) (lf 3227973) (lf 55528894308389) (lf 55528894308389)) (node (lf 140200551833775) (lf 123157516910646) (lf 140200551833775) (lf 140200551833775)) (lf 123709622493337)) (node (node (lf 1187977) (lf 9445818463007429755056) (lf 1187977) (lf 1187977)) (node (lf 15772000427) (lf 3211625) (lf 15772000427) (lf 15772000427)) (node (lf 963883583311200390) (lf 136355146301546) (lf 963883583311200390) (lf 963883583311200390)) (lf 53332690034719)) (node (node (lf 7896026202252887867526) (lf 141304359002361) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8855234388183685070992) (lf 15033171973) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 5302214727) (lf 9445746397716005191888)) (node (node (lf 14832378013) (lf 3211543) (lf 14832378013) (lf 14832378013)) (node (lf 136901614297269) (lf 14362484822) (lf 136901614297269) (lf 136901614297269)) (lf 121510599237781) (lf 66527500738601))) (node (node (node (lf 73735) (lf 7449960495) (lf 73735) (lf 73735)) (node (lf 8412526040113556504708) (lf 3490125) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9445602264933327044768) (lf 138551351017536) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 104576584825608357357895706)) (node (node (lf 84672462880915) (lf 66527500640313) (lf 84672462880915) (lf 84672462880915)) (node (lf 11879686309) (lf 3506545) (lf 11879686309) (lf 11879686309)) (lf 128106595147973) (lf 123710025195727)) (node (node (lf 84628054252196339615170568) (lf 141303956250849) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1387137825643986964) (lf 1187975) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 16040845519) (lf 57731139264549)) (node (node (lf 12819112095) (lf 3277089) (lf 12819112095) (lf 12819112095)) (node (lf 7084382990303170461848) (lf 17046839422) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 52232641372183) (lf 136904835670185))) (node (node (node (lf 7379454313395251101828) (lf 1144045712696787118) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 819750800901554310) (lf 3490135) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 46734412128323) (lf 128657088397396) (lf 46734412128323) (lf 46734412128323)) (lf 68725987057755)) (node (node (lf 117108525670547) (lf 1153058409375531192) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702699) (lf 3506557) (lf 11879702699) (lf 11879702699)) (lf 1663051) (lf 9371954918371161129118)) (node (node (lf 7969714099905612644488) (lf 3326211) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11437260579666835849238) (lf 14362402902) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 132506252353743) (lf 1062977070777794724)) (node (node (lf 87046200935750735069642768) (lf 3195179) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 2072733) (lf 98967321215016) (lf 2072733) (lf 2072733)) (lf 48934106603545) (lf 130857723322538))) (node (node (node (lf 9961593105864873607174) (lf 132507192107185) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 101716705222821) (lf 3440993) (lf 101716705222821) (lf 101716705222821)) (node (lf 1630279) (lf 131956025983066) (lf 1630279) (lf 1630279)) (lf 123709890977949)) (node (node (lf 30238650327059) (lf 140754468831452) (lf 30238650327059) (lf 30238650327059)) (node (lf 62125695672361) (lf 11274616837) (lf 62125695672361) (lf 62125695672361)) (lf 5436448843) (lf 123710025212121)) (node (node (lf 120407194820755) (lf 3260685) (lf 120407194820755) (lf 120407194820755)) (node (lf 66524816023607) (lf 17046757502) (lf 66524816023607) (lf 66524816023607)) (lf 1744981) (lf 1612349146315407398)) (node (node (lf 3422855203) (lf 3473719) (lf 3422855203) (lf 3422855203)) (node (lf 69823216672799) (lf 109963242962996) (lf 69823216672799) (lf 69823216672799)) (lf 66526426767385) (lf 68727060930637)))) (node (node (node (node (lf 1597603) (lf 1135039063399366828) (lf 1597603) (lf 1597603)) (node (lf 95119098552483) (lf 3342663) (lf 95119098552483) (lf 95119098552483)) (node (lf 35738356228145) (lf 136351656640566) (lf 35738356228145) (lf 35738356228145)) (lf 136904298930377)) (node (node (lf 1204243) (lf 811091) (lf 1204243) (lf 1204243)) (node (lf 15771984035) (lf 3391851) (lf 15771984035) (lf 15771984035)) (node (lf 57729259987013) (lf 138554572243056) (lf 57729259987013) (lf 57729259987013)) (lf 69825498701903)) (node (node (lf 18143619768341) (lf 141304358969585) (lf 18143619768341) (lf 18143619768341)) (node (lf 3557187603) (lf 15704342533) (lf 3557187603) (lf 3557187603)) (lf 7449731143) (lf 9445746397715736690848)) (node (node (lf 1302559) (lf 3375385) (lf 1302559) (lf 1302559)) (node (lf 101717107875993) (lf 15033573472) (lf 101717107875993) (lf 101717107875993)) (lf 990910679573102740) (lf 62129453998121))) (node (node (node (lf 1122439) (lf 8523735087) (lf 1122439) (lf 1122439)) (node (lf 30239724216359) (lf 3342673) (lf 30239724216359) (lf 30239724216359)) (node (lf 5570601027) (lf 119860189937736) (lf 5570601027) (lf 5570601027)) (lf 122610379350171)) (node (node (lf 29139004465171) (lf 66527433523256) (lf 29139004465171) (lf 29139004465171)) (node (lf 15906218149) (lf 3473779) (lf 15906218149) (lf 15906218149)) (lf 128107132035269) (lf 140202833862871)) (node (node (lf 119307280507029) (lf 9482770506747171700928) (lf 119307280507029) (lf 119307280507029)) (node (lf 101167217803412) (lf 11275395112) (lf 101167217803412) (lf 101167217803412)) (lf 53331750412361) (lf 57731139018789)) (node (node (lf 14966579355) (lf 3227941) (lf 14966579355) (lf 14966579355)) (node (lf 1564827) (lf 105563317338136) (lf 1564827) (lf 1564827)) (lf 12617996333166656798742) (lf 1117020815994978472))) (node (node (node (lf 630813) (lf 62129856913489) (lf 630813) (lf 630813)) (node (lf 31339370061863) (lf 3359067) (lf 31339370061863) (lf 31339370061863)) (node (lf 55531042054213) (lf 139652204838996) (lf 55531042054213) (lf 55531042054213)) (lf 68725718605853)) (node (node (lf 117110136316053) (lf 8523833451) (lf 117110136316053) (lf 117110136316053)) (node (lf 11745452199) (lf 3408255) (lf 11745452199) (lf 11745452199)) (lf 58829174300739) (lf 53332690051161)) (node (node (lf 7969822190145161560200) (lf 3482023) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12416639143) (lf 15033491552) (lf 12416639143) (lf 12416639143)) (lf 1080987069898670224) (lf 7047241767)) (node (node (lf 123705863954585) (lf 3244337) (lf 123705863954585) (lf 123705863954585)) (node (lf 16980123821) (lf 116559507521576) (lf 16980123821) (lf 16980123821)) (lf 66526426882121) (lf 1941613))) (node (node (node (lf 1302663) (lf 141303419347177) (lf 1302663) (lf 1302663)) (node (lf 128105521225897) (lf 3375461) (lf 128105521225897) (lf 128105521225897)) (node (lf 5302198343) (lf 125359358771296) (lf 5302198343) (lf 5302198343)) (lf 139103322218709)) (node (node (lf 84023517438318590189256710) (lf 1720444884832075838) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 91882494582086001678942224) (lf 12214255621) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 5436448837) (lf 123710025179345)) (node (node (lf 2214830107) (lf 3211535) (lf 2214830107) (lf 2214830107)) (node (lf 35737953542185) (lf 11275477032) (lf 35737953542185) (lf 35737953542185)) (lf 51132995624981) (lf 7047258185)) (node (node (lf 3422904355) (lf 3309887) (lf 3422904355) (lf 3422904355)) (node (lf 12953575583) (lf 123157382692916) (lf 12953575583) (lf 12953575583)) (lf 123709622509781) (lf 110016382146554406048989228))))) (node (node (node (node (node (lf 548883) (lf 139104127639781) (lf 548883) (lf 548883)) (node (lf 1351717) (lf 3506497) (lf 1351717) (lf 1351717)) (node (lf 140200686117039) (lf 138550545711156) (lf 140200686117039) (lf 140200686117039)) (lf 136904298930391)) (node (node (lf 1695919) (lf 132506789224625) (lf 1695919) (lf 1695919)) (node (lf 8560118009301034123400) (lf 3539301) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 98530627489893313900199942) (lf 139653010145376) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1135030266232520860)) (node (node (lf 118208171548823) (lf 17249067199) (lf 118208171548823) (lf 118208171548823)) (node (lf 132503030849705) (lf 13422862408) (lf 132503030849705) (lf 132503030849705)) (lf 7315628109) (lf 123709890961617)) (node (node (lf 6241361941) (lf 3424531) (lf 6241361941) (lf 6241361941)) (node (lf 66524279119897) (lf 12885426193) (lf 66524279119897) (lf 66524279119897)) (lf 51132995510293) (lf 8121032777))) (node (node (node (lf 303109) (lf 8523751535) (lf 303109) (lf 303109)) (node (lf 125906229436579) (lf 3490121) (lf 125906229436579) (lf 125906229436579)) (node (lf 11806208975238511067168) (lf 117660629778496) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 9150562459341049888920)) (node (node (lf 3422740499) (lf 2040023) (lf 3422740499) (lf 3422740499)) (node (lf 3288703013) (lf 3342701) (lf 3288703013) (lf 3288703013)) (lf 57729796874309) (lf 69825364451407)) (node (node (lf 48930482233367) (lf 141304358772929) (lf 48930482233367) (lf 48930482233367)) (node (lf 31339638579237) (lf 16644087928) (lf 31339638579237) (lf 31339638579237)) (lf 14966989007) (lf 6778806307)) (node (node (lf 4228112411) (lf 3522841) (lf 4228112411) (lf 4228112411)) (node (lf 101716973658265) (lf 16107044881) (lf 101716973658265) (lf 101716973658265)) (lf 1761367) (lf 132506789388457))) (node (node (node (lf 40134926082057) (lf 140203907735727) (lf 40134926082057) (lf 40134926082057)) (node (lf 88858040197222780681601030) (lf 3473749) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13356277955) (lf 136352864600136) (lf 13356277955) (lf 13356277955)) (lf 122060556427418)) (node (node (lf 46732801187861) (lf 16712016089) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228259887) (lf 3187075) (lf 4228259887) (lf 4228259887)) (lf 128107132035209) (lf 140202699612375)) (node (node (lf 88520954912905) (lf 3162371) (lf 88520954912905) (lf 88520954912905)) (node (lf 31339772698647) (lf 12885426183) (lf 31339772698647) (lf 31339772698647)) (lf 62128917192781) (lf 13134568224772871192612)) (node (node (lf 1318945) (lf 3309863) (lf 1318945) (lf 1318945)) (node (lf 1581229) (lf 123155503644696) (lf 1581229) (lf 1581229)) (lf 14967038103) (lf 109412288176133265261609002))) (node (node (node (lf 1417349) (lf 13577312605488510992432) (lf 1417349) (lf 1417349)) (node (lf 89462576903014139050622984) (lf 3342685) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 125907571876035) (lf 131955757547606) (lf 125907571876035) (lf 125907571876035)) (lf 68725987057693)) (node (node (lf 7822230220957885309060) (lf 208915598884972) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16040583343) (lf 1105925) (lf 16040583343) (lf 16040583343)) (lf 12175328519692063703115) (lf 53332555800657)) (node (node (lf 87421711769747) (lf 3211529) (lf 87421711769747) (lf 87421711769747)) (node (lf 1515577) (lf 16107044871) (lf 1515577) (lf 1515577)) (lf 5704933395) (lf 7449894951)) (node (node (lf 7084274890716363292816) (lf 3424565) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 1564735) (lf 128654135607336) (lf 1564735) (lf 1564735)) (lf 53332287332377) (lf 68726792478821)))) (node (node (node (node (lf 1335429) (lf 132507057823917) (lf 1335429) (lf 1335429)) (node (lf 55528894275619) (lf 3457347) (lf 55528894275619) (lf 55528894275619)) (node (lf 17114325175) (lf 116560447045686) (lf 17114325175) (lf 17114325175)) (lf 136903762043033)) (node (node (lf 270353) (lf 8892402629997261095088) (lf 270353) (lf 270353)) (node (lf 11745468587) (lf 3457383) (lf 11745468587) (lf 11745468587)) (node (lf 927851487757353094) (lf 138553766936676) (lf 927851487757353094) (lf 927851487757353094)) (lf 53332690034775)) (node (node (lf 118209782145171) (lf 17114587327) (lf 118209782145171) (lf 118209782145171)) (node (lf 132504104607917) (lf 14362386518) (lf 132504104607917) (lf 132504104607917)) (lf 5436465223) (lf 141302345474209)) (node (node (lf 14832345243) (lf 3227925) (lf 14832345243) (lf 14832345243)) (node (lf 66524279021593) (lf 14227767313) (lf 66524279021593) (lf 66524279021593)) (lf 12544200348022960848916) (lf 62129454227529))) (node (node (node (lf 1351813) (lf 69826572574767) (lf 1351813) (lf 1351813)) (node (lf 125906229502117) (lf 3244363) (lf 125906229502117) (lf 125906229502117)) (node (lf 17248559289) (lf 128655746220096) (lf 17248559289) (lf 17248559289)) (lf 52232909905995)) (node (node (lf 10134659219) (lf 1761463) (lf 10134659219) (lf 10134659219)) (node (lf 11611234469) (lf 3441009) (lf 11611234469) (lf 11611234469)) (lf 99135754527523827993837576) (lf 105784551419033653416149022)) (node (node (lf 84626873552489231146975240) (lf 141304224686305) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1387139475112869924) (lf 17046741118) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 16040714443) (lf 7181459523)) (node (node (lf 6375858207) (lf 3178785) (lf 6375858207) (lf 6375858207)) (node (lf 136902151184553) (lf 16912449553) (lf 136902151184553) (lf 136902151184553)) (lf 52232641470535) (lf 136905372803273))) (node (node (node (lf 110512261243017) (lf 1144046262788374702) (lf 110512261243017) (lf 110512261243017)) (node (lf 100617059360931) (lf 3408215) (lf 100617059360931) (lf 100617059360931)) (node (lf 1613893) (lf 119860995244116) (lf 1613893) (lf 1613893)) (lf 1810525)) (node (node (lf 86321931657363) (lf 141303956185273) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228243495) (lf 3416479) (lf 4228243495) (lf 4228243495)) (lf 8560262138234951729288) (lf 140202699579599)) (node (node (lf 119309428007061) (lf 3227907) (lf 119309428007061) (lf 119309428007061)) (node (lf 11437260579666835947558) (lf 14227767303) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 101553901350691461298487312) (lf 130307497435301)) (node (node (lf 53330676293661) (lf 3457321) (lf 53330676293661) (lf 53330676293661)) (node (lf 1482909) (lf 136349643374616) (lf 1482909) (lf 1482909)) (lf 53332287348821) (lf 130307900137643))) (node (node (node (lf 385041) (lf 132507192107241) (lf 385041) (lf 385041)) (node (lf 89464347826477860678582280) (lf 3342687) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1026930679425286276) (lf 123159932829786) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 105181121531399715726917660)) (node (node (lf 30238650343447) (lf 141304224653533) (lf 30238650343447) (lf 30238650343447)) (node (lf 62125695688745) (lf 1187973) (lf 62125695688745) (lf 62125695688745)) (lf 129207314768067) (lf 12986944728738600452128)) (node (node (lf 120407060603027) (lf 3178765) (lf 120407060603027) (lf 120407060603027)) (node (lf 66524279136309) (lf 16912449543) (lf 66524279136309) (lf 66524279136309)) (lf 6107586627) (lf 13208364209916231598118)) (node (node (lf 1335331) (lf 3359031) (lf 1335331) (lf 1335331)) (node (lf 69823350956079) (lf 139649252048936) (lf 69823350956079) (lf 69823350956079)) (lf 66526963769417) (lf 68727060930661)))) (node (node (node (node (lf 1597575) (lf 1080994218402152620) (lf 1597575) (lf 1597575)) (node (lf 55528894341157) (lf 3342661) (lf 55528894341157) (lf 55528894341157)) (node (lf 140200551833759) (lf 125356540198966) (lf 140200551833759) (lf 140200551833759)) (lf 136903762026697)) (node (node (lf 1319057) (lf 1007715) (lf 1319057) (lf 1319057)) (node (lf 11745452195) (lf 3228009) (lf 11745452195) (lf 11745452195)) (node (lf 1646665) (lf 138554169589866) (lf 1646665) (lf 1646665)) (lf 53332690001999)) (node (node (lf 7896026205551489900678) (lf 141304359002353) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8855301943827497320592) (lf 15033475168) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 6375989323) (lf 8302034753247350751392)) (node (node (lf 1286293) (lf 3227927) (lf 1286293) (lf 1286293)) (node (lf 106115288719529) (lf 14630469649) (lf 106115288719529) (lf 106115288719529)) (lf 119311307415701) (lf 57731139051561))) (node (node (node (lf 188423) (lf 69826438324303) (lf 188423) (lf 188423)) (node (lf 1368103) (lf 3490127) (lf 1368103) (lf 1368103)) (node (lf 1597507) (lf 139650862661696) (lf 1597507) (lf 1597507)) (lf 104576584816600607743361050)) (node (node (lf 1220629) (lf 8121024600) (lf 1220629) (lf 1220629)) (node (lf 1450157) (lf 3359091) (lf 1450157) (lf 1450157)) (lf 110514274869385) (lf 140202833862875)) (node (node (lf 84628054252200188107210760) (lf 141303956250817) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1387139475112755220) (lf 10200743943) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 8781650092566125297862) (lf 59930162520101)) (node (node (lf 14966595743) (lf 3326241) (lf 14966595743) (lf 14966595743)) (node (lf 9150449853405433594024) (lf 92369177608216) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 12617996333166656897094) (lf 1117024664621449416))) (node (node (node (lf 237585) (lf 1974385) (lf 237585) (lf 237585)) (node (lf 1384489) (lf 3539287) (lf 1384489) (lf 1384489)) (node (lf 55531042021443) (lf 131955623329876) (lf 55531042021443) (lf 55531042021443)) (lf 68725718605909)) (node (node (lf 117110136283283) (lf 8523849851) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702695) (lf 3539325) (lf 11879702695) (lf 11879702695)) (lf 50032947060803) (lf 9371954918370892693662)) (node (node (lf 7969822190145161576596) (lf 3350935) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11437260579116744491030) (lf 14630469639) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 132506252353737) (lf 127558718357668)) (node (node (lf 88521357631641) (lf 3309867) (lf 88521357631641) (lf 88521357631641)) (node (lf 12953493677) (lf 100066832859176) (lf 12953493677) (lf 12953493677)) (lf 53332287348809) (lf 1071986469458493610))) (node (node (node (lf 1302673) (lf 141303419363561) (lf 1302673) (lf 1302673)) (node (lf 97318121808009) (lf 3473761) (lf 97318121808009) (lf 97318121808009)) (node (lf 47833655337027) (lf 136354072559706) (lf 47833655337027) (lf 47833655337027)) (lf 139103053766869)) (node (node (lf 47832446984211) (lf 2089087) (lf 47832446984211) (lf 47832446984211)) (node (lf 62126769446957) (lf 11275378728) (lf 62126769446957) (lf 62126769446957)) (lf 5167996997) (lf 123710025212113)) (node (node (lf 14698143899) (lf 3293453) (lf 14698143899) (lf 14698143899)) (node (lf 31339772715033) (lf 10200743953) (lf 31339772715033) (lf 31339772715033)) (lf 51133264076883) (lf 1908841)) (node (node (lf 6644080675) (lf 3506487) (lf 6644080675) (lf 6644080675)) (node (lf 11732417495893667069982) (lf 116560312827956) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 103971162662587912732344344) (lf 68727060930605)))) (node (node (node (node (lf 873787397950718084) (lf 1957999) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517145063587) (lf 3375433) (lf 99517145063587) (lf 99517145063587)) (node (lf 35738356228129) (lf 138550679928886) (lf 35738356228129) (lf 35738356228129)) (lf 123709622395033)) (node (node (lf 1543675923) (lf 811059) (lf 1543675923) (lf 1543675923)) (node (lf 1053937981860438178) (lf 3441003) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 40136939708425) (lf 139654083887216) (lf 40136939708425) (lf 40136939708425)) (lf 69825498701855)) (node (node (lf 13745439023113) (lf 141304358969569) (lf 13745439023113) (lf 13745439023113)) (node (lf 3691405347) (lf 15704563818) (lf 3691405347) (lf 3691405347)) (lf 7449862223) (lf 9445746396616225063072)) (node (node (lf 2214846491) (lf 3408153) (lf 2214846491) (lf 2214846491)) (node (lf 136901614297257) (lf 15301640209) (lf 136901614297257) (lf 136901614297257)) (lf 120960776315028) (lf 66527500509225))) (node (node (node (lf 1237127) (lf 140203907735787) (lf 1237127) (lf 1237127)) (node (lf 3154452519) (lf 3227987) (lf 3154452519) (lf 3154452519)) (node (lf 6644342851) (lf 123158724870216) (lf 6644342851) (lf 6644342851)) (lf 121510733373595)) (node (node (lf 46732801122323) (lf 66527433523256) (lf 46732801122323) (lf 46732801122323)) (node (lf 1941677) (lf 3506547) (lf 1941677) (lf 1941677)) (lf 114912455598217) (lf 123710025162911)) (node (node (lf 88520954929289) (lf 9482770506747171569856) (lf 88520954929289) (lf 88520954929289)) (node (lf 1499191) (lf 12080021511) (lf 1499191) (lf 1499191)) (lf 62127843434569) (lf 59930162274341)) (node (node (lf 12819095703) (lf 3309861) (lf 12819095703) (lf 12819095703)) (node (lf 1400987) (lf 109961363914776) (lf 1400987) (lf 1400987)) (lf 12617996332616565440534) (lf 1117024664621220008))) (node (node (node (lf 9887797121271134814212) (lf 62129722695761) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 26940786663433) (lf 3391835) (lf 26940786663433) (lf 26940786663433)) (node (lf 55531042086981) (lf 119861129461846) (lf 55531042086981) (lf 55531042086981)) (lf 53332555767885)) (node (node (lf 117110136348821) (lf 8523833435) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819226795) (lf 3441023) (lf 12819226795) (lf 12819226795)) (lf 58829979639883) (lf 53332690051153)) (node (node (lf 1269787) (lf 3514795) (lf 1269787) (lf 1269787)) (node (lf 105015642742935) (lf 15301640199) (lf 105015642742935) (lf 105015642742935)) (lf 1080987069898621072) (lf 7449944135)) (node (node (lf 123708011454623) (lf 3309873) (lf 123708011454623) (lf 123708011454623)) (node (lf 16980123805) (lf 117659019165736) (lf 16980123805) (lf 16980123805)) (lf 48934106505241) (lf 62129722712165))) (node (node (node (lf 1433735) (lf 132507057856721) (lf 1433735) (lf 1433735)) (node (lf 6789194545579406164104) (lf 3391845) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5839069255) (lf 128657893703776) (lf 5839069255) (lf 5839069255)) (lf 123709890928797)) (node (node (lf 84023517546408279781031942) (lf 1720444884831944766) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 91882494649641645491191824) (lf 12214902838) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 6241787981) (lf 141302345490649)) (node (node (lf 1946378261) (lf 3244303) (lf 1946378261) (lf 1946378261)) (node (lf 35737953542169) (lf 12080021521) (lf 35737953542169) (lf 35737953542169)) (lf 46734814781461) (lf 7047258153)) (node (node (lf 11208532131) (lf 3350935) (lf 11208532131) (lf 11208532131)) (node (lf 17114341567) (lf 125356405981236) (lf 17114341567) (lf 17114341567)) (lf 119311441764553) (lf 110016824881924623227781164))))) (node (node (node (node (node (lf 548899) (lf 130307900350637) (lf 548899) (lf 548899)) (node (lf 29139809902627) (lf 3522881) (lf 29139809902627) (lf 29139809902627)) (node (lf 140200686117023) (lf 139650057355316) (lf 140200686117023) (lf 140200686117023)) (lf 123709622509721)) (node (node (lf 927837191354318982) (lf 141303419117745) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560118009301034107016) (lf 3359079) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 113812943986883) (lf 128658162139236) (lf 113812943986883) (lf 113812943986883)) (lf 1135028616763703452)) (node (node (lf 118209782161559) (lf 141304358756543) (lf 118209782161559) (lf 118209782161559)) (node (lf 132504104607919) (lf 14227767301) (lf 132504104607919) (lf 132504104607919)) (lf 100344827939109294114947140) (lf 141302345474265)) (node (node (lf 10805813403) (lf 3522835) (lf 10805813403) (lf 10805813403)) (node (lf 35737953443865) (lf 12886089792) (lf 35737953443865) (lf 35737953443865)) (lf 12544200349672429731908) (lf 8121032745))) (node (node (node (lf 565253) (lf 7584211023) (lf 565253) (lf 565253)) (node (lf 99517413531813) (lf 3539273) (lf 99517413531813) (lf 99517413531813)) (node (lf 1441187618644951072) (lf 119859653066816) (lf 1441187618644951072) (lf 1441187618644951072)) (lf 9150593986187843141784)) (node (node (lf 5570224147) (lf 2039991) (lf 5570224147) (lf 5570224147)) (node (lf 7315267629) (lf 3285391) (lf 7315267629) (lf 7315267629)) (lf 99135754527527676485877828) (lf 69825364451359)) (node (node (lf 48932092846103) (lf 141304224751857) (lf 48932092846103) (lf 48932092846103)) (node (lf 31339638579221) (lf 16912449541) (lf 31339638579221) (lf 31339638579221)) (lf 16040730831) (lf 876643)) (node (node (lf 6375596059) (lf 3162395) (lf 6375596059) (lf 6375596059)) (node (lf 136901614280873) (lf 16107315312) (lf 136901614280873) (lf 136901614280873)) (lf 48934106587159) (lf 136904835899593))) (node (node (node (lf 79790579942186610048679940) (lf 140203773485263) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 96218610196643) (lf 3490133) (lf 96218610196643) (lf 96218610196643)) (node (lf 13624713411) (lf 138551887888456) (lf 13624713411) (lf 13624713411)) (lf 999920078253801626)) (node (node (lf 83417800140907063963435012) (lf 16712016057) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449485359) (lf 3219847) (lf 7449485359) (lf 7449485359)) (lf 8560262142083443769540) (lf 122610245099679)) (node (node (lf 101715631349909) (lf 3187075) (lf 101715631349909) (lf 101715631349909)) (node (lf 34638307680279) (lf 12886007872) (lf 34638307680279) (lf 34638307680279)) (lf 62128917192777) (lf 13134568226422339960868)) (node (node (lf 35736342749209) (lf 3375401) (lf 35736342749209) (lf 35736342749209)) (node (lf 1581213) (lf 125354526933016) (lf 1581213) (lf 1581213)) (lf 14430036119) (lf 109412288167125515646877738))) (node (node (node (lf 1417373) (lf 13577312605488510795824) (lf 1417373) (lf 1417373)) (node (lf 89464347826477860678582308) (lf 3162463) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 125908377182403) (lf 136353804124246) (lf 125908377182403) (lf 125908377182403)) (lf 68725718556749)) (node (node (lf 1237015) (lf 208915598884956) (lf 1237015) (lf 1237015)) (node (lf 8781505959783715651750) (lf 1089543) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 120410416439491) (lf 53332555800609)) (node (node (lf 10671595675) (lf 3227913) (lf 10671595675) (lf 10671595675)) (node (lf 35737953558581) (lf 16107233392) (lf 35737953558581) (lf 35737953558581)) (lf 6107619411) (lf 6644359207)) (node (node (lf 8265006124671624773776) (lf 3473717) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 35738356211759) (lf 131952670539816) (lf 35738356211759) (lf 35738356211759)) (lf 66526426865737) (lf 59930565189677)))) (node (node (node (node (lf 1597573) (lf 139104396091565) (lf 1597573) (lf 1597573)) (node (lf 29140078370853) (lf 3490115) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325167) (lf 117659958689846) (lf 17114325167) (lf 17114325167)) (lf 123709622493385)) (node (node (lf 401425) (lf 9445818464107209818288) (lf 401425) (lf 401425)) (node (lf 11611234467) (lf 3506535) (lf 11611234467) (lf 11611234467)) (node (lf 963880284776317062) (lf 139653278580836) (lf 963880284776317062) (lf 963880284776317062)) (lf 53332690034767)) (node (node (lf 6715326495144419672198) (lf 140203773386943) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 132504104607913) (lf 14630469637) (lf 132504104607913) (lf 132504104607913)) (lf 6376005711) (lf 141302345441441)) (node (node (lf 10805813397) (lf 3277077) (lf 10805813397) (lf 10805813397)) (node (lf 101717107974313) (lf 14228267092) (lf 101717107974313) (lf 101717107974313)) (lf 12544200349672429617172) (lf 62129454227497))) (node (node (node (lf 1613957) (lf 8523735147) (lf 1613957) (lf 1613957)) (node (lf 6641602578041397330052) (lf 3293515) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17248559281) (lf 131954281152576) (lf 17248559281) (lf 17248559281)) (lf 104576584825608357357961290)) (node (node (lf 10403094675) (lf 139654621479094) (lf 10403094675) (lf 10403094675)) (node (lf 1417387) (lf 3457393) (lf 1417387) (lf 1417387)) (lf 99135754527527676485877768) (lf 105785658228184424664121374)) (node (node (lf 84628054144109948558278664) (lf 141304224686273) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1387139475112869908) (lf 1187847) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 14966972615) (lf 7181459491)) (node (node (lf 10805829787) (lf 3211553) (lf 10805829787) (lf 10805829787)) (node (lf 136902151184537) (lf 16912621692) (lf 136902151184537) (lf 136902151184537)) (lf 52232641470487) (lf 136905372803241))) (node (node (node (lf 6198790635083801870468) (lf 1080995317913600174) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 819747502366670982) (lf 3424599) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 46734143692867) (lf 123159530176596) (lf 46734143692867) (lf 46734143692867)) (lf 53332555817045)) (node (node (lf 99516071190675) (lf 141303956054201) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449468967) (lf 3441021) (lf 7449468967) (lf 7449468967)) (lf 8560262142083443769480) (lf 140202699579551)) (node (node (lf 101715631349897) (lf 3260675) (lf 101715631349897) (lf 101715631349897)) (node (lf 11437260579666835947542) (lf 14228185172) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 123709085573321) (lf 129757943210180)) (node (node (lf 53330676293657) (lf 3522857) (lf 53330676293657) (lf 53330676293657)) (node (lf 2072757) (lf 138548666662936) (lf 2072757) (lf 2072757)) (lf 48934106603593) (lf 131407411765419))) (node (node (node (lf 647185) (lf 141303419363565) (lf 647185) (lf 647185)) (node (lf 89464347826477860678565896) (lf 3375457) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1026937276495052932) (lf 125358956118106) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 123709890978005)) (node (node (lf 47830836387863) (lf 17249050845) (lf 47830836387863) (lf 47830836387863)) (node (lf 62126769446959) (lf 10200743941) (lf 62126769446959) (lf 62126769446959)) (lf 119860593516738) (lf 12986944728738332016672)) (node (node (lf 14698127515) (lf 3195149) (lf 14698127515) (lf 14698127515)) (node (lf 35737953558569) (lf 16912539772) (lf 35737953558569) (lf 35737953558569)) (lf 6107586579) (lf 1612345847780524070)) (node (node (lf 2617548835) (lf 3408183) (lf 2617548835) (lf 2617548835)) (node (lf 69823350956063) (lf 100067638165556) (lf 69823350956063) (lf 69823350956063)) (lf 53332287234073) (lf 62129722662989)))) (node (node (node (node (lf 1335443) (lf 1135039063399415980) (lf 1335443) (lf 1335443)) (node (lf 88253503491431971867082756) (lf 3162439) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 9371810785588483047582) (lf 128655075131446) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 119311307448473)) (node (node (lf 1450129) (lf 1007699) (lf 1450129) (lf 1450129)) (node (lf 129204361715875) (lf 3309929) (lf 129204361715875) (lf 129204361715875)) (node (lf 44535120453701) (lf 139653681234026) (lf 44535120453701) (lf 44535120453701)) (lf 69825498701911)) (node (node (lf 7896026205551422750854) (lf 141304359002337) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3691421747) (lf 15301640197) (lf 3691421747) (lf 3691421747)) (lf 7449731147) (lf 9445746397716005191840)) (node (node (lf 14832345237) (lf 3277079) (lf 14832345237) (lf 14832345237)) (node (lf 106115288719513) (lf 14630920282) (lf 106115288719513) (lf 106115288719513)) (lf 121510330671253) (lf 66528037642313))) (node (node (node (lf 319495) (lf 69826438324271) (lf 319495) (lf 319495)) (node (lf 30239321546787) (lf 3178833) (lf 30239321546787) (lf 30239321546787)) (node (lf 4765294659) (lf 116561655005256) (lf 4765294659) (lf 4765294659)) (lf 104576584825607806998102042)) (node (node (lf 29138736029715) (lf 8121024568) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906250925) (lf 3391859) (lf 15906250925) (lf 15906250925)) (lf 114912455614601) (lf 123710025195679)) (node (node (lf 84628054252200188107194376) (lf 141303956119745) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12416622741) (lf 10201653272) (lf 12416622741) (lf 12416622741)) (lf 1712209) (lf 59930430971973)) (node (node (lf 10671579287) (lf 3178789) (lf 10671579287) (lf 10671579287)) (node (lf 9150449853405433594008) (lf 98966247473176) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 12617996333166656897046) (lf 1117024664621449384))) (node (node (node (lf 368657) (lf 62129856946281) (lf 368657) (lf 368657)) (node (lf 26940786663461) (lf 3178841) (lf 26940786663461) (lf 26940786663461)) (node (lf 46734412161093) (lf 136353669906516) (lf 46734412161093) (lf 46734412161093)) (lf 51133398294557)) (node (node (lf 99516339658901) (lf 8389615723) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819243183) (lf 3359103) (lf 12819243183) (lf 12819243183)) (lf 58829040083011) (lf 9371950412022486253726)) (node (node (lf 7969822186296669536392) (lf 3416479) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105015777091735) (lf 14630838362) (lf 105015777091735) (lf 105015777091735)) (lf 1008921229322158224) (lf 129757741613220)) (node (node (lf 123705863954589) (lf 3178801) (lf 123705863954589) (lf 123705863954589)) (node (lf 12953493661) (lf 105564391079976) (lf 12953493661) (lf 12953493661)) (lf 66526963769431) (lf 129758144315562))) (node (node (node (lf 1433745) (lf 132507192074449) (lf 1433745) (lf 1433745)) (node (lf 101716168319113) (lf 3490145) (lf 101716168319113) (lf 101716168319113)) (node (lf 4899528771) (lf 138553095848026) (lf 4899528771) (lf 4899528771)) (lf 121510733455517)) (node (node (lf 47832447049751) (lf 69826438225983) (lf 47832447049751) (lf 47832447049751)) (node (lf 62126769446953) (lf 12080021509) (lf 62126769446953) (lf 62126769446953)) (lf 6241755211) (lf 141302345490653)) (node (node (lf 14698111123) (lf 3326221) (lf 14698111123) (lf 14698111123)) (node (lf 66524279136297) (lf 10201735192) (lf 66524279136297) (lf 66524279136297)) (lf 48933972369429) (lf 7584161893)) (node (node (lf 2886000675) (lf 3522871) (lf 2886000675) (lf 2886000675)) (node (lf 12953575607) (lf 117659824472116) (lf 12953575607) (lf 12953575607)) (lf 103972048137830297584074776) (lf 68726792429645)))) (node (node (node (node (lf 1089541) (lf 7584211051) (lf 1089541) (lf 1089541)) (node (lf 125905424130211) (lf 3408201) (lf 125905424130211) (lf 125905424130211)) (node (lf 35738356162593) (lf 139650191573046) (lf 35738356162593) (lf 35738356162593)) (lf 136904298930329)) (node (node (lf 1812111379) (lf 679987) (lf 1812111379) (lf 1812111379)) (node (lf 1417261) (lf 3457387) (lf 1417261) (lf 1417261)) (node (lf 48933703852103) (lf 138555109113976) (lf 48933703852103) (lf 48933703852103)) (lf 52232909938767)) (node (node (lf 31337759301653) (lf 141304358969537) (lf 31337759301653) (lf 31337759301653)) (node (lf 3691405331) (lf 16107044869) (lf 3691405331) (lf 3691405331)) (lf 100949364644900102929465414) (lf 827491)) (node (node (lf 2214846487) (lf 3424537) (lf 2214846487) (lf 2214846487)) (node (lf 136901614297241) (lf 15302008932) (lf 136901614297241) (lf 136901614297241)) (lf 118761551593620) (lf 108807751488355205353373736))) (node (node (node (lf 1368199) (lf 132507192090831) (lf 1368199) (lf 1368199)) (node (lf 3691323431) (lf 3375445) (lf 3691323431) (lf 3691323431)) (node (lf 5033746499) (lf 125357748158536) (lf 5033746499) (lf 5033746499)) (lf 122610245001371)) (node (node (lf 29139004497941) (lf 17249018089) (lf 29139004497941) (lf 29139004497941)) (node (lf 1433647) (lf 3539315) (lf 1433647) (lf 1433647)) (lf 128107668906181) (lf 140202833862863)) (node (node (lf 119307817394327) (lf 9482770506746634698944) (lf 119307817394327) (lf 119307817394327)) (node (lf 31339772796951) (lf 12080701492) (lf 31339772796951) (lf 31339772796951)) (lf 62128917192783) (lf 13134568226422340206660)) (node (node (lf 14966579351) (lf 3162407) (lf 14966579351) (lf 14966579351)) (node (lf 12819194011) (lf 116558433779736) (lf 12819194011) (lf 12819194011)) (lf 14967054551) (lf 1925227))) (node (node (node (lf 1286289) (lf 62129722695729) (lf 1286289) (lf 1286289)) (node (lf 57727649128487) (lf 3440987) (lf 57727649128487) (lf 57727649128487)) (node (lf 97926090784102505085681668) (lf 123159664394326) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 68725987057749)) (node (node (lf 6641530511650192507012) (lf 8255266907) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040452267) (lf 3473791) (lf 16040452267) (lf 16040452267)) (lf 58829979607107) (lf 53332690018385)) (node (node (lf 50029859676187) (lf 3547567) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819292311) (lf 15301927012) (lf 12819292311) (lf 12819292311)) (lf 5839167571) (lf 7449944103)) (node (node (lf 123705863938201) (lf 3195187) (lf 123705863938201) (lf 123705863938201)) (node (lf 16980025517) (lf 119858042454056) (lf 16980025517) (lf 16980025517)) (lf 66526426882073) (lf 68727060930667))) (node (node (node (lf 1695879) (lf 141303419347153) (lf 1695879) (lf 1695879)) (node (lf 8560118009301034123428) (lf 3424613) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 47834057990211) (lf 131956428636256) (lf 47834057990211) (lf 47834057990211)) (lf 139103322218653)) (node (node (lf 100615582834835) (lf 1720444884026638398) (lf 100615582834835) (lf 100615582834835)) (node (lf 97318524526761) (lf 12885426181) (lf 97318524526761) (lf 97318524526761)) (lf 7315529805) (lf 141302345490641)) (node (node (lf 6241361947) (lf 3260687) (lf 6241361947) (lf 6241361947)) (node (lf 66524816023605) (lf 12080783412) (lf 66524816023605) (lf 66524816023605)) (lf 51133264076869) (lf 8121098345)) (node (node (lf 11476967587) (lf 3375425) (lf 11476967587) (lf 11476967587)) (node (lf 106115691372719) (lf 128654940913716) (lf 106115691372719) (lf 106115691372719)) (lf 136903762043093) (lf 132507057873125))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 139104127639725) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528088969251) (lf 3547567) (lf 55528088969251) (lf 55528088969251)) (node (lf 12819292335) (lf 105565330604086) (lf 12819292335) (lf 12819292335)) (lf 136903762043081)) (node (node (lf 1187857) (lf 9445818464107210014928) (lf 1187857) (lf 1187857)) (node (lf 1400875) (lf 3408231) (lf 1400875) (lf 1400875)) (node (lf 118210990497987) (lf 131956697071716) (lf 118210990497987) (lf 118210990497987)) (lf 1135030266232471708)) (node (node (lf 100615985488019) (lf 17114718431) (lf 100615985488019) (lf 100615985488019)) (node (lf 106114751766697) (lf 14228168788) (lf 106114751766697) (lf 106114751766697)) (lf 1695823) (lf 141302345474257)) (node (node (lf 10537361557) (lf 3178773) (lf 10537361557) (lf 10537361557)) (node (lf 66524816023593) (lf 13422362641) (lf 66524816023593) (lf 66524816023593)) (lf 12544200349672429731860) (lf 7047028777))) (node (node (node (lf 1122437) (lf 7584210991) (lf 1122437) (lf 1122437)) (node (lf 125905692598437) (lf 3162443) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115691389089) (lf 123158187999296) (lf 106115691389089) (lf 106115691389089)) (lf 1794139)) (node (node (lf 3422773267) (lf 2089175) (lf 3422773267) (lf 3422773267)) (node (lf 7315234853) (lf 3375473) (lf 7315234853) (lf 7315234853)) (lf 99135164195684672269221896) (lf 69825364418639)) (node (node (lf 18143619751945) (lf 141304224751841) (lf 18143619751945) (lf 18143619751945)) (node (lf 29140480991253) (lf 16912523388) (lf 29140480991253) (lf 29140480991253)) (lf 13893198023) (lf 811075)) (node (node (lf 4228112407) (lf 3195163) (lf 4228112407) (lf 4228112407)) (node (lf 136901614280857) (lf 16643981329) (lf 136901614280857) (lf 136901614280857)) (lf 52232775720983) (lf 136904835899561))) (node (node (node (lf 79791760533807327459983364) (lf 140203773485231) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 100616656707747) (lf 3539285) (lf 100616656707747) (lf 100616656707747)) (node (lf 13624729795) (lf 139651399532616) (lf 13624729795) (lf 13624729795)) (lf 120960977551514)) (node (node (lf 83418980732527781374738436) (lf 16711884985) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3154468903) (lf 3375485) (lf 3154468903) (lf 3154468903)) (lf 7969930299079227113608) (lf 140202699612367)) (node (node (lf 119307817394325) (lf 3195139) (lf 119307817394325) (lf 119307817394325)) (node (lf 30239992635415) (lf 13422362631) (lf 30239992635415) (lf 30239992635415)) (lf 101553310987325458780586000) (lf 130307766132933)) (node (node (lf 53330676293663) (lf 3408169) (lf 53330676293663) (lf 53330676293663)) (node (lf 2072769) (lf 128653061865496) (lf 2072769) (lf 2072769)) (lf 999917878962077846) (lf 109412288176132714901618730))) (node (node (node (lf 94568470151300) (lf 13577312605488242360368) (lf 94568470151300) (lf 94568470151300)) (node (lf 89464347790445215167578120) (lf 3277151) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 125908377215173) (lf 138552827412566) (lf 125908377215173) (lf 125908377215173)) (lf 68725718556701)) (node (node (lf 30238247673875) (lf 1711436586065690716) (lf 30238247673875) (lf 30238247673875)) (node (lf 1450033) (lf 1187845) (lf 1450033) (lf 1450033)) (lf 129206509461699) (lf 12986944728738600517712)) (node (node (lf 120407194837147) (lf 3293449) (lf 120407194837147) (lf 120407194837147)) (node (lf 31339772813353) (lf 16643981319) (lf 31339772813353) (lf 31339772813353)) (lf 5839151171) (lf 1612349146718289990)) (node (node (lf 8265006124671624741008) (lf 3506485) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 35738356211743) (lf 136350717116456) (lf 35738356211743) (lf 35738356211743)) (lf 48933972287513) (lf 68726792478797)))) (node (node (node (node (lf 1204359) (lf 139104127590573) (lf 1204359) (lf 1204359)) (node (lf 55528357437477) (lf 3178821) (lf 55528357437477) (lf 55528357437477)) (node (lf 17114325151) (lf 119858981978166) (lf 17114325151) (lf 17114325151)) (lf 136904298930389)) (node (node (lf 663569) (lf 9445818464106941382832) (lf 663569) (lf 663569)) (node (lf 129204227498147) (lf 3539303) (lf 129204227498147) (lf 129204227498147)) (node (lf 963883583378350214) (lf 131957099724906) (lf 963883583378350214) (lf 963883583378350214)) (lf 69825498701915)) (node (node (lf 7895918115861830975622) (lf 1153061708313116862) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 7084346957107568115856) (lf 14630821978) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 7449747535) (lf 141302345375905)) (node (node (lf 1319069) (lf 3162391) (lf 1319069) (lf 1319069)) (node (lf 101717107974297) (lf 14362001425) (lf 101717107974297) (lf 101717107974297)) (lf 121510599237829) (lf 66527500738633))) (node (node (node (lf 1105927) (lf 7449960527) (lf 1105927) (lf 1105927)) (node (lf 8412490009117514285188) (lf 3342667) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115288670369) (lf 136352327729216) (lf 106115288670369) (lf 106115288670369)) (lf 104576584825608357357961242)) (node (node (lf 10403111059) (lf 2039929) (lf 10403111059) (lf 10403111059)) (node (lf 15906218155) (lf 3482023) (lf 15906218155) (lf 15906218155)) (lf 99135754527527676485861384) (lf 123710025195735)) (node (node (lf 84628054252200188107210772) (lf 141304224555201) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11363446580124630417428) (lf 1105937) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 16040714439) (lf 1876069)) (node (node (lf 10805829783) (lf 3244321) (lf 10805829783) (lf 10805829783)) (node (lf 136901614182553) (lf 17046683665) (lf 136901614182553) (lf 136901614182553)) (lf 47834326425623) (lf 132506789159081))) (node (node (node (lf 7379382255801213173892) (lf 1144046262788145326) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 819750800968704134) (lf 3473751) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 55530236715075) (lf 125358553464916) (lf 55530236715075) (lf 55530236715075)) (lf 53332555817037)) (node (node (lf 117108257235091) (lf 136904835801273) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449600047) (lf 3473789) (lf 7449600047) (lf 7449600047)) (lf 8560262142083443753096) (lf 8265145767599913156766)) (node (node (lf 6789122479188201341064) (lf 3293443) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11437233557518980268054) (lf 14362001415) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 132505178595529) (lf 129757943210148)) (node (node (lf 87045020344130017658339344) (lf 3162411) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 2072749) (lf 139648178307096) (lf 2072749) (lf 2072749)) (lf 66526426882133) (lf 130857723322570))) (node (node (node (lf 647199) (lf 132507192107217) (lf 647199) (lf 647199)) (node (lf 101716168335497) (lf 3408225) (lf 101716168335497) (lf 101716168335497)) (node (lf 1026937276696404100) (lf 128657491050586) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 139103322218715)) (node (node (lf 47832447000599) (lf 16980484317) (lf 47832447000599) (lf 47832447000599)) (node (lf 35737416605737) (lf 10201636888) (lf 35737416605737) (lf 35737416605737)) (lf 128656686538946) (lf 12986944727638820388896)) (node (node (lf 10671579283) (lf 3244301) (lf 10671579283) (lf 10671579283)) (node (lf 35737953558553) (lf 17046683655) (lf 35737953558553) (lf 35737953558553)) (lf 102157552558725185994768402) (lf 1612349146718060582)) (node (node (lf 2885984291) (lf 3424567) (lf 2885984291) (lf 2885984291)) (node (lf 69823216672815) (lf 105565196386356) (lf 69823216672815) (lf 69823216672815)) (lf 66526963769369) (lf 62129722662957)))) (node (node (node (node (lf 1597587) (lf 1135037413930598572) (lf 1597587) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 3211591) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1581121) (lf 131953610063926) (lf 1581121) (lf 1581121)) (lf 136903762026649)) (node (node (lf 1712273) (lf 1007667) (lf 1712273) (lf 1712273)) (node (lf 15772016811) (lf 3359083) (lf 15772016811) (lf 15772016811)) (node (lf 48933166964805) (lf 136355548954736) (lf 48933166964805) (lf 48933166964805)) (lf 53332690001951)) (node (node (lf 1253401) (lf 141304359002305) (lf 1253401) (lf 1253401)) (node (lf 3557187619) (lf 15301910628) (lf 3557187619) (lf 3557187619)) (lf 6375989319) (lf 9445746397716005126304)) (node (node (lf 1810589) (lf 3293463) (lf 1810589) (lf 1810589)) (node (lf 136902151184567) (lf 15033171985) (lf 136902151184567) (lf 136902151184567)) (lf 120960776315076) (lf 66528037642281))) (node (node (node (lf 581639) (lf 8523735119) (lf 581639) (lf 581639)) (node (lf 2751782947) (lf 3211601) (lf 2751782947) (lf 2751782947)) (node (lf 5033730115) (lf 117661166649416) (lf 5033730115) (lf 5033730115)) (lf 122610379350219)) (node (node (lf 46730922074131) (lf 8120893496) (lf 46730922074131) (lf 46730922074131)) (node (lf 1417381) (lf 3424627) (lf 1417381) (lf 1417381)) (lf 119311039013061) (lf 123710025162959)) (node (node (lf 88520954929301) (lf 141303419248833) (lf 88520954929301) (lf 88520954929301)) (node (lf 12148056213) (lf 11274616839) (lf 12148056213) (lf 12148056213)) (lf 53331750412365) (lf 59930430971941)) (node (node (lf 12819095707) (lf 3195173) (lf 12819095707) (lf 12819095707)) (node (lf 1564843) (lf 100065759117336) (lf 1564843) (lf 1564843)) (lf 12617969311018801217558) (lf 1080992018976014504))) (node (node (node (lf 630801) (lf 62129856946225) (lf 630801) (lf 630801)) (node (lf 31338833174565) (lf 3211609) (lf 31338833174565) (lf 31338833174565)) (node (lf 55530505183301) (lf 138552693194836) (lf 55530505183301) (lf 55530505183301)) (lf 68725718605901)) (node (node (lf 117108525703317) (lf 8389615707) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040468655) (lf 3383707) (lf 16040468655) (lf 16040468655)) (lf 58829979623499) (lf 1843297)) (node (node (lf 7969822190145161576584) (lf 3449251) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12819308727) (lf 15033171975) (lf 12819308727) (lf 12819308727)) (lf 1080978823360086160) (lf 7449944163)) (node (node (lf 106113677910169) (lf 3211569) (lf 106113677910169) (lf 106113677910169)) (node (lf 16980123829) (lf 109962437656616) (lf 16980123829) (lf 16980123829)) (lf 53332287348761) (lf 130857655943338))) (node (node (node (lf 1695889) (lf 141303419363537) (lf 1695889) (lf 1695889)) (node (lf 101716705222793) (lf 3514795) (lf 101716705222793) (lf 101716705222793)) (node (lf 47834058006599) (lf 139652607492186) (lf 47834058006599) (lf 47834058006599)) (lf 139103053766813)) (node (node (lf 84022336846697872777953286) (lf 1720444884832075870) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 91880723694654925561987088) (lf 12080685108) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 7315497035) (lf 123710025212065)) (node (node (lf 1286173) (lf 3162383) (lf 1286173) (lf 1286173)) (node (lf 66524279136281) (lf 11274616849) (lf 66524279136281) (lf 66524279136281)) (lf 51132995625029) (lf 8121032805)) (node (node (lf 3422871587) (lf 3277119) (lf 3422871587) (lf 3422871587)) (node (lf 12953575599) (lf 119858847760436) (lf 12953575599) (lf 12953575599)) (lf 103972048137830297449857048) (lf 68726792429613)))) (node (node (node (node (lf 73733) (lf 69826572574827) (lf 73733) (lf 73733)) (node (lf 99517413499043) (lf 3424585) (lf 99517413499043) (lf 99517413499043)) (node (lf 1441187619047669808) (lf 109964048269376) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 136903761928345)) (node (node (lf 3422724115) (lf 1666398938913718322) (lf 3422724115) (lf 3422724115)) (node (lf 3288703019) (lf 3195245) (lf 3288703019) (lf 3288703019)) (node (lf 57729796874311) (lf 139654620758136) (lf 57729796874311) (lf 57729796874311)) (lf 69825364451415)) (node (node (lf 48929945346069) (lf 141304358904033) (lf 48929945346069) (lf 48929945346069)) (node (lf 11289650596080848748562) (lf 16107217008) (lf 11289650596080848748562) (lf 11289650596080848748562)) (lf 14027448523) (lf 7181475939)) (node (node (lf 4228128799) (lf 3473689) (lf 4228128799) (lf 4228128799)) (node (lf 106115288703145) (lf 15704342545) (lf 106115288703145) (lf 106115288703145)) (lf 120960574849172) (lf 136905372803301))) (node (node (node (lf 1630343) (lf 132507192090799) (lf 1630343) (lf 1630343)) (node (lf 3691307043) (lf 3391829) (lf 3691307043) (lf 3691307043)) (node (lf 6644359235) (lf 128656283091016) (lf 6644359235) (lf 6644359235)) (lf 122060556427466)) (node (node (lf 46731190542357) (lf 17249018073) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288719403) (lf 3252619) (lf 3288719403) (lf 3288719403)) (lf 128106595131529) (lf 140202833862815)) (node (node (lf 119307280507017) (lf 9482770504547611443392) (lf 119307280507017) (lf 119307280507017)) (node (lf 34638441930791) (lf 12214255623) (lf 34638441930791) (lf 34638441930791)) (lf 53331750395977) (lf 13134568226422340206628)) (node (node (lf 14966841503) (lf 3211559) (lf 14966841503) (lf 14966841503)) (node (lf 12752076954) (lf 117657945423896) (lf 12752076954) (lf 12752076954)) (lf 14967038151) (lf 61030211084363))) (node (node (node (lf 1417361) (lf 62129722499121) (lf 1417361) (lf 1417361)) (node (lf 57728185999399) (lf 3490139) (lf 57728185999399) (lf 57728185999399)) (node (lf 97926681079912863791333380) (lf 125358687682646) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 53332555767837)) (node (node (lf 7822122132367603810436) (lf 2072701) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819226791) (lf 3506559) (lf 12819226791) (lf 12819226791)) (lf 12175256455500821782594) (lf 53332690018337)) (node (node (lf 1270031589472165906) (lf 3383707) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 12282290327) (lf 15704342535) (lf 12282290327) (lf 12282290327)) (lf 6107603027) (lf 7047012391)) (node (node (lf 123708011454621) (lf 3375413) (lf 123708011454621) (lf 123708011454621)) (node (lf 16980025501) (lf 123156577386536) (lf 16980025501) (lf 16980025501)) (lf 53332287332425) (lf 62129722712141))) (node (node (node (lf 1433759) (lf 141303419314385) (lf 1433759) (lf 1433759)) (node (lf 8560081976655523119240) (lf 3457381) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 5839052867) (lf 136354475212896) (lf 5839052867) (lf 5839052867)) (lf 139103053717661)) (node (node (lf 118207768879251) (lf 14093884496544365527102) (lf 118207768879251) (lf 118207768879251)) (node (lf 132503030849709) (lf 12885991488) (lf 132503030849709) (lf 132503030849709)) (lf 6241755205) (lf 123710025113761)) (node (node (lf 2214830101) (lf 3293455) (lf 2214830101) (lf 2214830101)) (node (lf 31339638497305) (lf 12214255633) (lf 31339638497305) (lf 31339638497305)) (lf 51133264076821) (lf 7584161865)) (node (node (lf 11476983971) (lf 3408193) (lf 11476983971) (lf 11476983971)) (node (lf 106115691372703) (lf 131953475846196) (lf 106115691372703) (lf 106115691372703)) (lf 119311441764505) (lf 139104396091627))))))
set_option maxRecDepth 524288 in
private def p2398580 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x17bc2f888a7160a2c445808b2919762bf46c088ab15f20d241a28dd112be2a1456a81df163a1df44118e0a83bf22d4573801d0ee61e143bb8af1162a0c342338d3f0ea6077c11380669ba3008c01089df065e374a6c0cdd10be22c042f48b05024a22ac57c8d811b2a374a6c0c125068e36026e8c1251ba1382e3b788f708e21a242e34cbb9c0e2c8458488a71652383470588a7165217c458085e9160a049465d88b49c1b2c241f48e0b91562be24e6c95d139932ee65d8af51b2a1d7469b88f89c131ff44454e0791462c22702c83711ed272656089c89c0735a453c4d5b87060e246ad8af49c0300940118d629bff119c3a64dfd999e278a6accd59151937ee6678a409bf3208c6fbc71d0ecd37d638e876c9be736e45824d9991f6366434a8b109be31a5447d4def81de2be42ee88a5164137b66eb89c69bd723dc6f4cd6914d9379e16f80849bcb255c5384de3948a23944ad8ad09a17342c56a4de19bb627fa6efc50f11ed37761e283c300cd36ee011801f0ee61ec46dd4ddb959627826e4c025003e1dcc6e484af1b0f151458e4d819b02229c5944d818466228c59085ef0be22c44580823d15e2376c6c08d869bb7206c4118b1d0aa61ebc186888e9b0f277c6ed8cc91b0d376e0118021116a0cbc3b9877715ea35ac58a4dd9943a375e5658a7a9bab20340334dd3916a32ec57a49a194ee26826e8c8a3164217bc588893719922c726a7cd4f11f132ee3b987770f0a2c5465d8af09b9f119c3a94dcd905a1dc26e5c9eb15ae27f24d2cac3134937263d68dc7847a2bc26e2cad512be27f42104dc391f6146c47c49a7958a269a6e0c7ad163936fe2d9851911ed20a641488f69b7b0c342184dbb84d22bc26dbc02300420ccc4ef89e11b6e278a6dcc025004236d26dbc95f12aa255c56a89ff159a23e420f885711c536d62ae85889b6716245824db193ca09a44e5c959139536be36084e90c9136b646988db164a2c3433786af0c85203e40780669b5719742c64da9865e277c4af8ad511ed369e4ae8a469b4b2c946d1c3db1afd36865658ac89b3f19446cec955159223926cdcd6913bd36664988d9791f2208c58e4d958046008418a832f0696364e67289de9b2329ec3b48d8f92aa2a1a6c6c68f11f50f7e1ee83df00cd362e27586489b1319b432149e992ba27a26c3c30d163936161d58d83861a0a0a6c0c95f15aa23e26bfc3d900cd34fe573801d0c02154c49b871b1122202c69f4d7d92b629126bdc7411af316246bbca7f155e290a6afc91d1252357a6bac32f1ae7291453b89e69ae32b2c51f4d6f9a3627926b6c6790b2d35ae1cf822904f935a656b8ad49acf19444724d6588f21d9a6b1c71d0e81358648d89271abf2ca44698b2493832afc4e04d5d8f4225e623384ce929301c44bc8949134e057a6adc3c115f935662558d5792b6288a6aac4810b66146c3b34d5391fe35465268d4f95822b6a6a6c5650d3a12042d94d4b8c9618b26a4c9230c021ae438c4d47862a0d9c11e832f0eda35164ef8d4395ae2a126a0c59b1a7f065c0334d3d88b21d0269dc71d0e7d34e60cb86829a6f0c5456a8adb12be255c4ef89fd13de0cb4210811906990afe15f82889a6b10dc27984df08be34ce5138ac3141d34c63a78d2f9016019a696c4690ea534ae14c87d69a531c7c3f187c09a4f1c7c3f188e30f8234965638ad7152d33f66408b131732337a67dccfb18f623546408b99162633f467d8c7b11aa0f3c6404d2381ea03cc6874d2186961da468fc9f11a232abc5454d0f847e090466accd5000d19fe33f806699f733ec6878c8099ff02cc1974cfb99f60a445cc8b1300ce065c67f8cfb052e0a645cc8b591626234c46b8c8318d613ac688801b1a3b05d43214d1b92b229fa68cc0ef0699345e11e834a9a2b16d42c38d139a16292267fccfb052e2e645ac83bb19fe320c6878c8111ae31ac3248d118d921b1c0424d0f99f60a445cc8b1319f934364aa8a3f0b0d342e4af8a3c9a0f1d543a687a70459339e003821319cd33fe67d829117322c4c4698c8119fb0f440334cfb96b22e6467e8c831a0e33ec3eb87d119fe2c4c6828c8111ae31ac27480851a1310341df4d0799fa320c67f840f077d337e1e88cde99fb234c64083d119f934161e8880699ff2e645ac8b13031233fc0b98d0319f633f46414d038fa20aec0334d0185be080267fcc6b11ae32045cc8b130312337a67ecb991626234c66f8c8099f7211c422808499f325e467bc05b12db25244b64cf5903a1da2679c945017633c64a1800699df13ac3ea4ced817633ae0618ce9800e339e02d8943158625aa672cad713d5338e26f8547144e2b0c51a4ce1950a1d9a66fc3cf00cd201e403806699bb13a466dc6c70c7d33663f588e299af1214272844899ab01c44a38ac512f1334e4bc807099a32384667c9571599333622287ce99970e640ab4cc98efa22d2663c7891169331606c859c99833304661ccbd1859330665e8c17197f0dc445b4cbd8efa22ca65dc46704521d4a65cc77d17fd32de1be8c06996b0e1c5e94cb38efa314a658c5c91946165c2338caf995e31742f58c36995f17542ec8c3a995b32ac603837d17d932ae1b5837117dd32a66548c890eea325a654c7770efa321a653cc5f0baa31e2651cca3194a31242ea8c4c994b17842e78c5c9947315463285cb18fd) (ReplayFast.packedGroup 6 0xb458187931c671d4c58b4e3186fe010c09a4e2f98d217f462c4e2d98821e4c5f24e2b8ef21dec5eb46778cee019a711c8e7158e257c54b8ab30f8218ac44f4e1f9082153c4474e1d875207840ab4e1b8c361c6270bc37d116d385617082829c0f236c7104ded91220b5c4434dc792aa29bc3744db7848a0a026d9c2b3050928865578a209b531f643a64d998d161ba26cbcb190fc62c526cac2c50845361e15b806693c30fa447c433d96420cf44f088a511422be459488d3164a0f3457a8365078e2bf26b0ca450e86357e4ad8a8093c30cf444b88931642049457680230042278445288a311422be45848b2911a62c941e68af5065e277c4f289e712be25644ad8a8514fe29146db8d5f11a21dcc6f78da9163a2c044118e0c9abf0eb41d78afd1b2a2bc24f0c33d112e2254590812515da009401180211abe2bf46b08b11114a228c45088bd117e230457c8b091652234c1f48695164a249458e882311fa2b544af89df147a0cbc57a8e1b1c3e36ca19ecb2113c2366419e4d599ab21d9a19ec3631c0e1dcc45288a315f22c241a18341067a361c57a836715e21e9c3d88dc71629361e4508b2911462c240928aed1b0e1dcc0728ae715c60094010801d1c362c142ae8e151622385c2c48d9714862bf44ac81e114fe055c6d48e011bda014270bc5cd0b4e2c043d58da9163a29e4411895f15aa23fa70ac55d004a00842e586950b1228f44af8a4915662b542d9889f0ec223fa6c3c773004a007c2e486170c3e18743058b0516022c445848d871b71381e1b1812515da228c45088d116122ca42e486170c3e18746db8b0516022c4451e855d08f61a544af8a490b6536664f08b21004600846cc88a51146228457c8b0916520c541a0836515fa24d45888df115aa257c4ef83309be723846e9cd69158d36664f08363164204945768af5114a228c45088bd117e386c57c8b0916522c146cc8afd126a24cc5888b1d0d2a172c7114d99961215741b1812515da03945718025004236641b685a70b9a172c5788e2116022c4456a804b124e257c0ab8b25147a1c2c70e858a9b8f2c0438e847b1c0236ec3b64da98ee61e9470a49e1964236a44f04cbb92be2a143b649e199762bd40928aed004600844518b091b8e229457c8315065e27844f289e712aa25644ad89c714fe29146db88d10ee6380458a87a50f4e2c046e98af09b0f28fc521895512b2287453f8d87095d371e1ce83ad075e2be457e8af111422ca46cac23d07d236526dbc5c90c2e37ca6d4cb2119762bd47038da9162224d4493893112362bf45928b1d1652385c6db4da999762bd46e38afd123a24cc5948b1d0d2a008c01088a515f20c544118da89bdb1e9c58a4dc79bda32ec57a802300420c5419789df12be2b546e38e298d2a3882703ce071641361e6f78d869c4f35bc1994e2187d223ea6e9c023003e08f43c382689b4b11ec34a8df11b0335442d94d5b9582293265dce07024a2bb41d38023003e356c57e8dd31976389c3b98d81114a386c57c8b051b7228fc521895512b2271c53f8e01162a1e9c7104d81824a2bb41d38e270c2e187c30e8b0516022c446c08da49c4f234445086170c3e18745948b0516022c4423d855d1b4a1a54712cd130b65379656b8a489ba7356c57e8e07024a2bb449a8929123a24cc5888b2516522c7434a8dd31bca388e1d38e1b160a208c6dc8d0b11ed379630b861f160a2c046dc865d0a8a29046f286e69ba7381c6ad8afd126a2c440928aed074e17242e58e1b1609356e7038d5b1c4a365c6e34d81947e25546c08dec9b2f049457683a71c4e385c6e98b110c3a386c5828db9147a290c4af895915aa29fc6f78d969ba70e9c6f88e2315aa257c70d8dd29c4f234445288a115f22ca41f48e229c4b356c7038d999b8e049457683a71c2e388c70d8b051b7228f44af8ad51b31388e30b861d160a2c446dc8d0b1be1356e703812515da32ec6ad8dc791422ca265dc5c9074e23444528e1b15f22c142e68b010f62371c65d4d5b9bda381c2d38023003e0fa447d8ad512be271453c8e1f0ee637bc58e8d5b1c432bc411e82689c3f28f44e285a50b92168c0928aed074e039457180250042386c58285cd0b96162c5808b110c9624c458e8e1f124e2bc4592804b1c3b194c70e8b0c9c3f008c00f87811b2138760ab87010e1e18fc26684cf088a149c2484e1b95ce007406c8d411c330adc19c4e1787d237b26c8c2f504d9356e3b987a71ab62c541a4871d104636447004dbb9a8629e265dc7730f4a32ec6dd4def8ee61e7c70a4d5b8ee61e9c58a8e01104629fc47c895915b932ee65d8b14824b37bc5908d5b024938567008b1493ef01c41f9897d154a27da709c2291c231e8c3a74e0f8e4a1df4706c47b0ecd382e2a98978824b04946f788b71641377e2868dde94cb2b0c5324dab804a00846d5498194d6254e0388953130137be70380ef1bdb229457c4dd3947a37ca6e8ce0311ed37265428ad7143537062b2868b0c5d36b651f8acb14dd36965738025004200742c6865d1b49360650e89c7004a008c00f87731b9209a42578af10a8a370269fcacd11c904966f785c9022e007458481251c0e2c842f485ef114e2c145888b291b5a234c46d8b25161a19cc0ba816d0b360f3406e4cbb9bda38020efc175077d049658481250b9203947038b210bd2)) (q (ReplayFast.packedGroup 6 0x18643078b7517122e342ae84591a7a29e453e8a7f12be255c4ac8a49159a290c2c2864b1ba21a2438b89271cb62eb26e8cec10b6935865d88ba111b23a3c3b5871f0e5e025c04a86951ba22e946b0873f14f2257c56a8ed3111e206c7274ed39742236404b809500be249447b88171036222a747c76b17421c7c4508bb111b23b545cc86951ba22e943d58e8f17123b4c39f4ed591422ec43b58ba10e3e18643078b89171a34f4769ca7912be2a1475c4ed18aba1612767c68b0dcd3b3640d87669d9737944ef4ec9903e23da74dc81b11ed374638f87db103e374439f4e8f9742025c04a807700ea1f646b088c910a22232727c8d91d6935863f18e4f124a2eb2668c76b17421c7c2e480b319a22dd46b08bad1d1e2e3474d860b0c3e2e445c4855d08b21624521895914fe1d0c69e87db0ee62e944928e4e9d4b0f5c5c24e9b975217247564e8f8b923a3a6b0c71f0b9223543f18d61171a3a3e30b861517522e24731c78f116535862e48d6117523a3c5cc86050c362e445c4855d1cc53a3e2e4865d11c22b344ab8a4114fa3b1c74d8b909ac317247528e8f0c3e2e645c88b890cba11646b08ec78aba161a747cea5173217242fe8e8f171a1d0c32e8ec69d731dcc75c4ec580ba3b12763cd770b193a963018ea517213b162c886809d0313bc3244cd197423a043f18bad079a3342761c91311e133466688ba90b922df41c1877711753a066688ba90ed617247408e5f16f93a065d0871f066e0cd475e873f14fa255c5668e8107ae2e141c488b89d7b025404887730f220a145bc4e639cc611646bc4cd199a23aee4518b9099a32e8404b809519a23aec3ec87db174a24944618890940b10844aec95d14093aee08b88c30b461cbc04b809100ee2cc402e8aeb1d762e2430980df002e11b424884c89d771dac5d0871f0ef21cfc53c895f150a22845d88eb988f63ade416876699a302cc3b58ba10e3e17245d688d50fc63a945cc8cd1171a184c5c48e5d159a255c53e87790e7d3ad634a88f69d630fec2184cd18aba197466885869d4b172430c860f17122e342ae845912ab35e43a1476b97421c7c101876b12aa266c5438ea517523ad45c28eb71d622de41088b7d067202cc1e68ebb175a2e4446a87e31d7a2dd41c28eb91d8303bc75fc8a517013af62e486170c3a187c5c68b991712157422c865d19a2162275dc5c90c06181c3058b9917122dd40e68043070a04d275cc5c9026204bc02181cd171218645cc4eb79d4a231c5d44eb59d4a2ea475a83ab07422de41088b7c9d6b3a945d4876b12aa2a1c1018ba10e3e3ac45bc82111d670f045be4eb1812a024413d828504661dcc3d68cf51749333e6678a7c9d5f15144344ea58b923a92756c77711653aae23d876c9d5320b43b44ea5840602540488ea516f222cc3b982851d4f0d8c45b4ea58f2222ca751c255083d3a8622b873c9d3f159c4a24e819d022e8274ec23d0ed93a6e30485ff1712398c5c64e978ac2158c674476b8ed62de41088b7d15923a5a74cc13313d727ac56b89989c9f025c04a87d90fb6393a74bcba1079a3a0205bcb2d15ce021c05b80bf19d13a561e08b849d2724944784e91879a2eb2747c6070bfa2e2422c8b8c9d1b0fa46a7c34b1a9e27ba745c5c9116d3a2638f87db0f121cf224dc5b7093604c2743c1c9017a04ba4dfc007137e251e562894699f333e40384e8381b20cb45be4e7b85461092670c0ef069d1dae5d0871f0ed62e943ed881d19c139be1e38b849cdb37242524ce18eea29ec10185c90e7a39ec22587751cda2e2422c8b8d0bfa183c5c88b9908f615144308aa715ae3382736c097012a024403b80751662181c3d8827f050a13241cd8e6c919b0c541a6476b947e080c2e48e6f0ed63a0c4668e7a89ef1f1c3e184f709bd3a1646c882d13c13a0e2e4809501220a144648e7a9d0339745d64e7f874a0a123b5ca3f0b92025c04a8e6f0ed61f6444887ad1cf539f604a809306fa0dac7288b849cdf080c2e4809501221dcc3bb87790e720a145d48b89074a184c303861f16fa2e345c88b751b6b03046da476b94f6080c5d0871f0b921cf42258e6f171211645c6876b1cf722cc5d44e7986e20dac73bcb8507ae2df273ac8a7172139ce1e68b7c9ce322ac5c0476b812e025404885fd0c2e1eb45c88b75111e09fc142847b103608cc1b1839b074a1dac5c08b7d15160c54077895913e20d3a737c5c9012e0254048807700ea2cc43d7827f09920a141b188b917520e6c3038e6d84a20064248496b92d6016a735cbb1103e2e92734c5c90c0e187c5c88b751ccf1574732c0c10b0d398e3c78e6188b21cf272fc383116d397646a8e5b8fc6238a72ccd790e79395e22584c899e3255456488e2928b25146784e5588f616ca729cac911cd39467248b8099a333445204e4f91222e92726c7891749392e5688d7d0b0d392620084309c8f03041964e458e7a390e6688a7c99c7116439e8d770b092a5e38f87e30e7a29e453d8a7d12be25544ab8a9715522b34694886111c213d42848ce2944f2b0c5134e41888a11b26bfc67d1afd38fe033867d102d38f671e8c3b0c0630da71ec6070c32317271dc7870f021dec6438553187938b67168e3b17ae1e3461e4e3b8f321e2c5f04e398126025c5c88b990c061c6271bc05f012e205c4484e2d9c5a321a71ac7730056) (ReplayFast.packedGroup 6 0x2b547cbc82311ed3e567b98f938ee622d27b9c8d3012e02547b94f9191a6025c04a8091158e22d447087730fb222445d287951f1f25e45c44f8b9e421dba4abc8d312ae38847c58b8507422df24abc77315aa2b6c4af8957158e2a2447087eb174a1eb45bc8e9d8e3a3a727c6cd43158d3e2e18a836311a638845c283ab16f23e2647282111f0f2b4c4f4832a885710ac7934f8590c23e0e56a8f8195ae2a9a7bfc84f0f9d3df65c08bb111a62e147aecf6d1c4110ae45386f517323d7c457893b085623bc4558b811ef622dc2f785eb16ea3d745c44f7b812602441b1836b06ee2df45ba85ff1ef303640ac4f7791a60254049843107c63dd67b688fa9ee7224444787d910363dc64708f6f9ba623da7b6cad51ed7257c6d34f69939a09b27b3c933170a07347b2c6e911ca3d8e6d08a6e9ec3024c0488105073a055a7afc8ef00ee01cc33986790da13d7647785fb012e024c048815702b217042ca84c69eb7025404989171c913d6640e8f578e4a1d9a7aacf4116e93d4e2f58f369ea30c541964f4f8a8a17ac373415b82b618ba766c4711d993cfe0598f3e9e970c541954f47812602441b1837107122e045ba81050bfe055a7a0c5ef1dcd3cfe225859c9a2b084469d495b8896131a477c05d12b623bc35c86c30d0123be68a895b171a23bc5cc8f3f174a3d047a58f469e9b0fa47384f4b8ee63c9c7a4c5e111653d1e3ff8097012a23b44484f4596fa08a41424f43812e025444788eb11153d0679385e111661dcc7788097012a01dc03a880910a2222a79fc8ef12b63cfc5cc4ec991b23b2279fcb8d1e6a3c9a79ec7d90e793cee2c28f399a8628f279bc79511653cd62f08cbc9e6703041974f318ee61e943d88b9d16f23cbe38e8f2d847a1da2795c5df1e53151437348ef92b623bc793c8a31751363e11e889f0ed2363c55a4f2587d238841a58f2395b627be56089ee9e432b6c78fcac115113c7614c87d49e3708441958d6f1a793c3656f8d7d0b0923be5d88d151e1a2df44778e6e9e33200c3e74f17865e16043a04f158ffe2142789c105072a055a784c5e911713c1e049809106c60e0c78348ef92b61abc5ca88db171a157c37a86f11a2a1a243258097012a0df4784895f14b22b5431688f709a2206c477888d174a3c4640f8f0f8f9e2e82786c3cd1a293c267848f029e170dc47524f09947a025c0498091116a22dc3b985e51712133426785c108960544059858a9e0f2dd408281569e0b17a47734f03916e17a45ba40df80ba2bac082810b01bd34564ad805d0d0e1abc342495b971a01dc0398b911a2a256c3694d15971a2e4468a8b990b96228448088a912162ea45c0809501263a9c2188cbf17093c061b588b69dff294477eca7713e53ac604a80931d613bee5258acb15693be611e8b789b8f371c51f4eed8aba11ec22c8ecb8b66344c2c24d15971a2e444adc6f11a2a256c7658ba91dda2e1277bc09301220d8c1c48ef582ae2dd2779c89110123bc63bb8b9c9d972e345c8895b17523454344864b1d962dd45c885cf012a024445988b70ee60d8c1c1838b16fa2de414282291d5a2e72777c8a91701394604a809306c60ddc7284ecb8b9e157404b80930122055c0a883a906c602cc5bc8ec7147a257c52485b3117211c43b9879b1d953bb62e7809301223b9c5ba8ea702ad3b9e1c488b692b72e340488d150126256c0ab8b75172217442ae86890c9601dc03988a511422e045d886d30daa3b4c3378a49175a257c4698da7958e23924adcd1517222e34344864b012e024c04880771662017457583631dce2df47768b7502a20e741d783ad016603845c08b79170a005c18a895b114212445d8823d099a0fa45c4834b0b9a27d46d38ec69dbf1734763495b971a2e4404b809100ee2cc45758eef173a11b4108832f13ce256c5228ec70b9a3b7c5c44eef8aba1e945c485cd08f638967128ec69ddb3b9c5be855d0ba23bae0608ec7147a257c5248dd09dd308441994d638ee611c404b809108f62e243d284c7173a112c1088d629dcf0d8c2ae88a5074e0e941d08b8116ea2de45c280ef0ba216d4528895b13e622845d8823d07d20d42772c0ef039a16d4771ca4912be29b43744ee1948a256c4f3832c9dbb2e1476dc1cd0dd13b564508ba89a2b03945c68b910d12192c04980911daa2df476d8ba90b9e345405980c116ea3a9c0ac4edb971a192c3448ed500e62cc476d88a502253b6e5be8093012201745758edb01fa0e7407081589db703945c68b910aba025c049809100e62cc45758b81022a0c5400b80ab02b20d8c1d78b791dae27cc4ad8a510b6a16ec2e68471171213343d2846d098d3b5e11e834e9dab024c048807316623b5c76a8ba9114a044c1d381589dab03945c8855d012e024c04880731662173c2da8a4912be28f42c2844b1daa044c0ac836307463b6a76ac44b1722173c76c801701fa2dd476e8ee1171211645ce833904522de41c58ed49dc3025c048807716623b7e24884c69dbb025c0488363071a3b6e45c8b790ee61e6c2678b889db3024c04880731662043c08a838f02b13b5e0728b9100e62cc405980ab022a22945d485cf1a2b157468a4ed58f3622e2769c0ef0b693b2e2668b889d1f28f40778e5b92be29242da4e4f9d960cb26b0c2f510c525663b58ba10e3e172404b8093176223646b08b990c3a))) (q (q (ReplayFast.packedGroup 6 0x2e4434f884d1c722e847848ba500ba23ac45e89271d921d345cc868115b6112c2338ac11712287c7e7c77f1f7b174c23d8545094938e602f8aeb00ee200c3e784ed003211141e68d06909b01d403b8e39109a2ea4450884e909b38e403a80771f7a200c4264fcd8f2a3f1e2f288b29db33b645be4fbd9c7205042158097012601d402e8077109e3ef434089150e313ef603b8e3900ea21340a0867917323f1c7de4fcb9f4216ca7decfbd17113f1e02f8aeb08ce1d343aa87a91f8e08b419b859c9f8f01dc00c81fd09da1f5271cc1410856025c049805d10123c245d48fc717321a0471c85eb17123f263d08dfe9f8f24ac38c4f099012025c04a89251d8b1e7c4484e3991661dcc3c1874d08ce2e220a0c42b00ba050436b87051d8a2e4471c85f917521a143008b890f0618145ba8e770bf23c245c64fc38fb63f127dfc82308f6360447b4eeb81de0dbc76983e91dfe0d32762cec5175201740a0860f0d0a18745ba8b8d172a15942e4864b1f7e2ec434f8eeb1ce53efe7628ed49ddf339451e4ec5972a0504382805d1d8a1a7c5d88fbf0d0a3f0c7774fc58e3e1cfa7e1cb950d3e2ec42e48f0b116d3f061a68d2306953c2e1b18e7d1e162df24bdc97b00e13efe0a085c90c1a3ae27adcf3717493b162e48ec5116d3bce0bd815e9d8b3b145d881410e0a17245ca864b1de619e45c68e7716ea186c5c4836311b6159404a80931eb62b0456d88fb07c610c45c28fb986fa39ca7adca41149a16142d98499116539de1c483831ced3bce1b181410e0a01743258bad0d0a18447bb8b7507122e12762c1410e0a01747458ec50d0a18445ba83891ca339445c24ec58e0a0d8c73e8b7d0b923c2c5c08f5b170a0e245ba861b1d732e24752c783116505e6072814e828317245ca8093012201745cc86810d063b140a08179029e185430b836317122ea453ac783117505e65cc85c90c962dd40bc8ba90c2617f45c48b910aca1a2c4508bb111b629d44928bb10b92025c04a847b0b66293c5288aaf14ee2a2c56f8ea51e8622343cf87ff173a2e8438e8eb89d4b3a6c5d84a758d1615945d285450dce29c45608a4d1ba11bc604b80950ee63bca0bcc17917622dd42c78b990b92192c53a85fb1722159434586f11cbe2b045be8a711d4929d645788a70c4905e65ba858f17321724325868f02f217ec5c48e5f16fa3a9453a8a7715be1a3c46d88f710363ee47decf5317493ee60cd8f429d4b1ba40e68ea482f32e6434788af16ea17245c886250aca1bc45608a7102f11bc604b8091149a16cc23884c903371dcc45941798d1e3ef20a0c0e502822ec437888db0d1e172459680870c96045c2ff86150c2e2e445c48ba90aca16d45258a4914a22b2c56b8a7714b629b456f862f1e9e1ba43738df111ee2e940bc819b1bbe206c1678f4300e21dcc4be88bb154a106c4d881ce8de305045d888db0d1e03942e480731662192c5ba8fb91722044c2b285b51492294456b8a7714da2b7c7de8ba9012a024c6f886e907c607345c289290de13ef63748e5f039a39da7dcc5fd1f722ea27ddc80911193ee65ba83c71e822e120a0c5c9012a024c0398b311f723d7c45088a9114e2ea45c081130c2a05045c48431079a1e0c65588b89f7317240398b3107f6102c5c28b811f72044c30b8cbf17513ee62058b8107f62e142e485ff0bfa2dd45d4836f116d3ede3778fb594ee29d27d9c8d50fba23827d8c8d511c93ebe00b81751d013eb62638b889f5734943e14f5f91da017c02e8f5f16fa0f84490891d174a2ea44548b811f530dac6644f5f87822e147af891b123e2ea45d288a917023e8e1b88cc89f1f1fac39e4f5f914222a45c08b9907822e145d48371114e2e442ea88b69eab024c04883a70c2e3de2215cf5508563b524afc7d90e9d100648e809501261004378c397086110ae3788b85078210aa477c8d711c910ae5be842b1722257c5d28f5511de3d7c1b18e7d0dea2e642ea8cbc9ebf025c04888b7198e22d42e485d9173a1dcc7c746f188562e444af8ba511de1bc45be837d1f451bc62158b9112be2e947aa88ef0de21acc5cc85d51ea63d0445b8b8916ea185476c46f19ebe10ac5c8895f174a23bc02e86830de23b647d1c8b7198e22d42ec8b9d0ee63e8c5c44ed986e20e2477b8b8116ea03f406c8ed892bf3d54480895e9f4f0e3c1f04fa5912a23924afcf5512be3bba7d1c0970122119c26785c90c2a3e4645b838916e9257e32588ef08562e447aa8f5f12be2e1404b809511422ea47d18f91111d3e8e41d8f9106e2025c04a80911c6e22dc2e485d91f1d3e866f28a6c9f3f225c1a54f918ee622cc45a85d906ea2e243d78b7892bf0fec4548b81175a025404984311f22257c76a4f91812e025447288e911aa1f645d0883b1119257e1b18ac712be3e445ca88b70d6617545cc4f9d91aa36727c8c8d70aca3e44559889f062a3aca7c8cf911f2b20ec3928ba09f230d8c04b8095111e1dcc7c88b890bb222e27c8c7a10e3a2e727afc42b11de01dc03986730cf21b3a7aac42b11de01dc03986d30cda1b52215cf271f2a10ac4558b81114e3d7c5d68bb111de1a243258f7b1f223ddc37885ff170a3d545cc4f958856229c7af8bad176223bc344864b06c6228c5d48f95174a3e4437885fb17323e6e7a98b889f23234c7ca8ba5198e2e747c88f9992be) (ReplayFast.packedGroup 6 0x3d0a51fcbad016e17143258613171211ec3bf8a3f112a2264805876714ff36745434a3f816e184c5c4877f0b8a11ec0a0866d1732151430b8b750b922eb43258a4915962b2451f877f08f6402c54b4a3f950a2a2c56b8aaf14da286c5278a3e949328745258a6f147f12b42db81210ddd02de5d685c50856025c049805d0c962e34343855d14921c642e4861d0c322dd45c4847b14fe2e943bf8fef20161d9c44987270e5202dc5658a4b1d8102de51f8ac90b0a161c47084550fe602da805c8231e853fbe2ae8a8b155e293c760cec10b6d29fe2ae847b14fe2e7404b809500ea01dc3cf8891111e1ff4450885094ff025c04a871d08b21de42c28a3d147e290c56b8acb155e2a1450e8a7f0ece12ac7ef881b00862e945bc87ad111d29262e285a3012e024459880770c961c1448d893117622e944698a4917123dac5ce871d0fd61dd47f788e108e22b342638ac1089629f439e4f6b8f4a133c2668463092129265d88ba51046234c2e2855d0c9611ec2e6877f1ed629245428ad50b6e1dbc47c83491d7d402656b8a490b6d401e3098f7ca00b1fac22c900391c237ec2c25001958229027ffcba517621a547954ffd958229f27fdc39d17013fae0608e72933b2b044ce4efd9fd62b72511cefd14453fe61f48ff29fef36744f64ff58842372c1a64ff3862a23941b28fec8b8b2e442e28f269fdf234c3f58df91f1a238273ccac1143d17165c88e79115617127bdcb990cda2e322e2c42b012e024c02e85c51ef622d445b8fe90b921c643434f7b8b8a2e042158097012601747bd83770d0e2dd430287188b8b2e047fa88a7176217145d2805d1fe60fa45c289371fde1a1a7fac5c5174a01747bd83710d0e24dc5c24ff39702229c5d88bad11a617145d28097012a01747f78687126e2e147f88ac715ae2b5445a88f91d0a1dcc3bb881b174238267048b9c9fe3234c7dd4fef9fd222d27f6cacd13de0d3273ccb9111562e040a0866f173219cc5c685e11cf222da4faca0713e93fae68887669fd31ddc3c18b9d171217ec4754fe196ea04145c045c59fc217142fd8b890f2a3f9e2e488b29fc305045c68fe10cde3cd45cc4fe591b223e27f1c22904f53f862e285c900ba1a1c3008f3717113f7e38e87eb1cc1171645585c49deb234c47245c58b8a2e0254bc767112623922e2cef51fbe2eb43be88530282189c04b8091010e01d402f8aeb00ee229c2e28bb1109e234c41188b3116a3dec1ba8b8d16f23d242f28b89098e133422587a9173a11b440c8433199a2a5c5d04ef58efa024c04888b506c60ddc77a4fdf8efa0504337867317323d245c64fdd912e23e2426c81d174105062158097012601740a0884d0d021a1447687189fb73f445c84fd9859e25227eac47b1f9f16cc3b38f299a22293a778c09701222cc403b84cd099e1184248484d9e522ea44268b9d0eee3bc433c8b991fa23f3c5c84fd18baa22ca794cf291e8722845d84f299de219e45cc8b950d1e236c4798f29109a2e740a0864b1faa2e947eb871d11ee2b6c5608a891e2a3f4475f4f15812e025403a80771e863c544484fd18ee61eb47e84fd7812e025440d888d0ffe20b45d04fd59cde2e5434788db114a2e041f48e2115b62b545608ad7151229b44fe8fd511a2228c5c88f1910463cc45c44fd586c6108420f81cd05ea2dd41d78b789e5323b47784f198ba63ca2788c81b1e213c3e79088f69de321340a08b950856025c049805d0c961a0c38c8ef117523c3c75d4ef19de23c645c88f7b1ce13c664268b9d02820174341842b012e024c38c8ef11db22e943c48bad0c962e5446b87eb11c22b345608a4d06c602442b288b30bb217745c48b7502ae0564072859501b2131c5be847106fa16ec5c2869f12462ec276cc93712622e145d4837d1e8e3b62778c42b012e0504049805d0d061c644268f191faa3bc45d44fd5973a24c43ba8ba49de33c644268ef09fa705445ba4f198856025c0a0809300ba1a0c38c8b95109a192c78c8b911e1e22d45d44f0f8aca2eb446b8b9d00be24c448d8ba510322ec43f5869f11c22b1c56b8a5915aa18b447b8ec909a2206c7874f19916a3c9a426c141109a01743428f1911462ea44758fcf91563d7e5c08f7b116923ae3b9878311d53c1e7bd8f0717013c6621580970282024c02e884d0d061c6478c8f5f17613c665ca842b012e0504049805d109a1a0c38c86850c963c627ddc64b11c93df63d289789e332e4434f88f3175a235c4728ac715ae2b5447b8f1917123e6c5d48935114a3df27cdc5d91d493c664bc87a11e17208c5d24e5395961f6472948eb92f22e22426c8ed11d62ea44268141172a10ac04b809300ba192c38c8b990d023c645d28f0b12f23e6a7a7c22916f925e604b809112f13c6604b80951f753c2e3b9809701261c645cc8f0b1762208c78c4f0b812e024c38c8b99114e22a45c88b810baa3c2c45d4f19812e024446d868f11ee2b6c56c8ad515822b2c56b8a8914b629b47a78b8908ce131c238876711321c943168ba109a23c6271ccadd10ce2ab65578aac91d7213471c8ba11e122e940a08b950856025c049809100ba228445288a317622e045c8881f0e4a1a7c475871917321a047648adb1582287c5448fcf1fa6133c5c4877f1c193f4e3b987a71fa33be43b44fcf8896119c7e78b8891d722845d88b951146)) (q (ReplayFast.packedGroup 6 0x123e01f848e891700fc2454051807201422acc0970ab5155604b85548aaf025c2ac4311812e155a06ec02901b9038601480e0861f025418842bf812a0c3a0f1c09303c5079e04981e6809b00e402641e9812607a2027c039009d0a7e14f82be821b00ec086410f8076043a089c03b0225044601d8110849f00f4127411580760452234c02d08d1038e01480e28627025418941e581260792126c03d0499094601e825088db00b4236446b805a11aa237c02d08dd08c60158230845f00ac117422d805608b2829c02920a539060168e4092871c743938729000e085c4a18ac3136942a644d831b042a1cfa853c2a9062542960e6837b0841428e0cb8686a143012c0ab509f89d218fa84ec4e90fa9426e7c188f8a13313a43e75097911214944485079a0f22b6284ac7d70f9e0a4440c509380961332848c4e90a65423e1b48d18953b2abc54e508d80960562845c32b13c72b044f150898d3e312a54ccacb1531421e14582e4a10b159462450839002019a4bbc97700e14206157829a9eaf11ec7ab507f859e0b341a5507d87e241ee34d88faa0f31fac678497380b629a44b950778d3e41d62b285b2a0e70654389507191aa41be3ee88e2a0db1944625506b8a8a3e1475a5069862a03bc1b4834f1dfe16e2833c8e520cb36845254a1f9582287c2565063a0522182830c71d189d417e1e18816a0bb234c6784947928e001a4b6c2f700b625b44eb4a11957e284282dc0b30659416644e8ed2a0af1ec482ac61f11a1414e056818701c141460fe8230a09f012c0a7504d88e21332825c04b0c3e055a824c8d70ca22382823c64b0dd141160778bbca0870d3c101823304f9410602584cea07f33c456c503d91a6238a81dc23f0e521da281cc82d11ed40de34488f6a06340c43b35035889614d42634f8190c22a167c08a8495172abc40d8a8b0edd40ce2b28c4aa06322642db502f926e154c447502d890a118c265502b90c640a647190279b422aa26eecb8d160e3772812c3bf0312340a811c07112ee258250acac31429408638e88230ed12a265608a890ed1407e3c68d60a03b0aec0c48066a0372b3480cc66311c9405e1f890158d5223ea809c0ef0bb616da808c89711363bf447c4f9f8ede2a245458ac1155e2b6c4f88f9f11f119f633e8066a01f1a4c376850b0b653ffe2a2881d0efe1f744304fd38b963b427e5c777116934b6696802d0ea5338e38e8ce2956b2ad444f4d21847a1c946904f7d843a1d3a6eccdd90955290611e8a410ecd379e01e8de69eef0c0c421888e9ee700a4016859c9ed717f42cd4f6793d20cb278ac2111d82345277dcb6901093b7645088a718c925de56189769d8335bc1954e73888a13ba6ddc7671b761cf2734c029032637526b1c89f1df616ca6afc029005a167a56ac5a31593328c459440188e21002526c07101ee25f45528994948b16144abcd770e81100607285b6816f10045d28a4d12ae17140a080b70ce619bc5cc864b1ce62e745c68f430eea1c742ae85cb012e024434a88231dda2e247e784711f5a133422587b10b0a2de45228d5f1ac529f679485b2949b255c20085c5028202dc3398b8d0aba19bc5cc85cb0b46025c0488b3100ee192c7b58b8908f622845d88fff0d2a3f2a4abc8a112ad290668f834a92af02dc73785c5016e05043398b8d0c9619bc5cc840112ae2df45268adb15aa2b0456b8a4114da39a47ff8b88949b171405b81410cde2e642008bb10d2a2e9441188fd07d23afa4abc3cd016d233e08c8ec6880322840a080b70ce62e347848b9d124a17143378b990b96192c5d88f150d2a1eac7768b88816f10045d28141016e19b45cc8bad0b8a192c4ab85c90c2e184c5ba8b8908f629343b988cf11921e7c5ce871d14fa22845d886951eee3b7253eca7114de2b045658a8915921d9c40d8ec0949b2eb44508bb111a61a547b386951ee5255e7a18401174a192c0a085c5016e19b45cc89570f3e168c8068b8908f6174c5d68097012a024c048869514fa2244445893310362e1475a8adb15aa1d345608ad70b2a293453685b90dd203940e68fd294fb234c3ec87fd174220b46f98eb492af2eb42d18b9d14fa1c748068b8908f6255c7be8766a01b1eac7784f7d95122b0456d8eb51e853cc646a87e311c13ad64698eb49d83025c04a88a1111a2ec43ec8a7b91a623824abcb9d012e025440d8a7b11422e145d889330d2a223c7bb87ab072e2e245c0847b12ad29f63b987791ef929ee40d88a11762234c04b809514f629f44454a7b903622845d888d3012e025453d8a7d8fb223845638ad715aa38a475f4a7b917a2232200d00b080128fe17a88688803171405b81410cda2e643258401171228fc5428ad714da3c64524c6951e8528fe2e28401171211ec3258bad016e05043368b99147e168c7fd8767112636745258a488803192c2e28bad016e28fc2d18ffb200e3bc43d88b9d16f21c743f58ec11f5a112c39e8a7914f629f456b8acb15822a145548acd1e62218c4708b8105ea234c5c2840117613b0638e85c5016e28fc2d18ffb0ece2a1c5658ac91d813fee3b9877f1efb3bc45c44a4994de2cb40498091010e2b9c3b7876711321c9c38e8b9d1efa2e242e985451e3229242db869316ea03946918ffb02ad3eb604b809108e211ec7d64fef8eea1cf2760c64b175a23945d68a9791a6) (q (ReplayFast.packedGroup 6 0x15ac5195131847608dc66a512f8c9e44b629f86e6a257080c3a75129870222da893c7530e9a0ae411651259012221a891c2f5083d448611e8ea8a23f323c2a28c3ea23b14ac276511b8042008c197443f8b96157456d8adf2002356c21f89dca23336b42c25117a22e31342e68c3aa22f172c2e98c34a22b354447b511392ba2b82888c79f0e9d443e1d688d0a21b1c944168a3315b223da885ced3182d442617a8eaea20f11942245105818e25344c651038a8a12b2880c08f01161bb287fcc7918be1a2c6364b95972a004c007801114bd10fe7da85b3087e1b9a87ec45f000e284a21fc43f0b0e161405d849509f243f21edc8f107b6201a87ec45f141e1ca44a250fb932625ea87cca3315b143de0e78951136143d622d8584a1e71c7451950f197ee1a2c5fa50ef9356073a876d00114b943ae875838706fa2f42875cbd507022fba874d0e906ea0e045f650e997a20dac5e950e5a1ca439c635869f18b9439e347869518b543966418c690d1631da871cc7f0ca231ca870c5230a5a133286fc2992049437625b84bd1115436e55a8abd197e2aea86cc0ef0b71435e86b8bd307162eda86bc37706ea2eca86acc150fc6304a869cbdf0bd62f5a868cc830ca231da867c2dd05c20802866c29921061f42865d0830f9d43263c888baa18f073437550c58a5a1242861c8d711aa31ba754c7251d5142ee85d90c1992a1f8c64650bf992a326c85ec81d0f8142ee64a90b3191942e603b80730da533466688b9ca16f1c743f1873ca16b2abc53b90b38e3e1cf2776ceed191e1f8c6434e9d991a2fac74e8c1ca16314c442790af80fe1b4a856c02b00520ce2854c07d00f21b4a5b6cb6d215217ac2f88bc2a15330ec2f78bba96db31fc5e585ed18852d865b68b60a0a306f408a4f61903a31ea028c09100a13c5678a8bd306de2eca78ac38506da2eda776c7dd0fd632126fccbc101de303a5b6cb6d18ba17745e14dcb8b3a06542cb4b4d88562d325b8c2a90fa12db62ea85ef177d2da655b85d515812d962229094969300545a44b6198fe31942eb8bca96bb2fe45fa85d518012d662d7834e96631d540fec1fd16612d563cb88b496a32ed41ce8bec969b18dc33a8b3500cd2d26069822f86720adc1174b4589d618dc5a0c46b0b2d2cf6108832a967313ac2244b358f9e0abc3eb4b31855608b2597cdcb083d2c9e66684ed0f9d2c3e1078d3a95d70c548544ae38ef63c5256bc77d11752b2e2e68eec958b1dd46fc401b963e006a560cb0b15812afe5838abe957b2bfc55e4abb95f62aea55ccb2715712ade5898ab6956b2c8c55a4ab396562aca557cb1b155d2a965818aa4953f2bdc54f4a9395de2a4a53bcb1714ed29a65798a6894bf2c3c52f4a5b95d6296a52ccae914b100e60138038805f2b9401749fb803a27ea561c02b20a102161688f6080a3009c028404d804e0132027c027009d011e0448046808b0224022404981120122023c031008d01160188044809300c4024401380260212008c0110109003e007808480372d9400d4ac196a2006a55fcb4d00352af65a2801a95772d0400d4ab996da006a55bcb5900352ad65b4801a95672dc400d4aaf96c2006a552cb4900352a7e59e801a95272cd400d4a7796ba006a534cb390035297e5aa801a94b72cc400d4a59965e006a03dc07b003501e603c801a807f00fc00d403d807a006a01cc039003500be017801a93f72b8c00d407d80fa006a01dc03b0035016e4fd805a800f27ec00349b393f626ca4b4c9fb12d101c65348070929f29a44a74a2d94d228b24cbca69132d259e534896692e32a944b84951954a25424a6caa5129915be55f856e92972afc4a54a51957e2a4a4dccabf1371264e55f899293172afc4c54965957e259218fcac5063d28ee5628a9e94532b1451449d1958a27424dbcac5136d26265628988939f2b0c4e749bd958626f24c7cac3131d277656089dc81532b040544a3395962ad24bfcacb12fd28c65658a5a930b2b5c4c24a0795ae29624baca0712e9268e50389a28a3b29dc28e450594ee14124beca7712f9283653b8a5e941729dc5284441955e110244fcabd113d282655d889e93bb2adc44f49859566227a4c1cab9113d15be51d856e8a3b28cc28e450594621412220ca0b088125fe504844092fb2834220431f93ba0c7a054c983015125d64c280a880e325fc038497192fa01c202dc97500b525be4b7805a92a325c402d400792a2001a4a7c94f000d25364a680069297252c0034e2391aa388a69bc3691a6d3c6e3c98f1a9b771c746dd4ce38ef2338a691c0331a45343e01a8d0e9fbf1dfc7ef4cb1915e32c2693c8d51a4d250e0118942a01b184c8064e8786f63a1a71bc0951c6d383e40e8e0e9b9b1c946e65057875e415a810c7752041412e1d7904a9a2b1dec68a46f192261bc273ec3631cf942ae2ea8e1681f300cc07c42fb811a0bea17cc08d05f1073e04581ce83a3022c0e840c78042031a064c02101910bde04682f6842b008c10a42178046085a07dc03301f503de01980f6848700d41214483806e120a22fc02508bd34d60128d3488bb009422e4547811e151a023c01f008d011600f80448a97023c2a54549811e1522024c01f0091031601080c4a14f234c47c4d2991aa34a2828c2ab20a13d8604a90a68ab7182c7b04491807e1242246c03f0919) (ReplayFast.packedGroup 6 0xf82955c8a5183a0c541b1832ca55317442ae89df13ce37944d085b7026211c423d80410996311a952c2ad077d4a8e4528c1d062a1dd438e88a318d2231c1b192a117d60eac1d78c33179e4a8c39e844b254e0cb44ef89e319ca2b3495252a7816603042ce8c58a54b1dd438e831525461cf42258d3b042603bc5d78b6f1652336447488950c9613fc2cb8c590ba20304333832d12d627944ef92951a2237946aa52a39506346c4f48acf065a23a405980c10c96166c62c52a1862a2b8a94fc2c703ea0a2294ec2290e9d4a6e1bc821125253fb61f483151fda40f294cd01f252f375c5545295869a49dc1f38976a5273ff44f1873f2523226c1954b45a48a19b48e68643168a191a946c67911e20aec9468066a51f06cc0f1528d83263c4a1c8c391071e2d82945c4f308b94a26920873ca50f2e64008800f156d4a16391831713b9339e1058ce6a5071fdc47150298e460c5c5194a1991a61fac38e8775104628643b38cf1150d286646987eb2052286283cc037250d2866469882320f223dc28b9285006e23e494181ab0eea1c743f5923d10c225dc4a98a3514324a2439e8d1b159e238427d86db0a8d4a2628b843509f2120c34a8546a0f3234c83c5285a50a234c3f59028a50f33dc93d528590461dd438e88d30fd6218424a91a50e794a0e41187750fd60b2c1619021150a218a940cce5130a0d341a5872701ce03ac687527f865a35cc2c3527d836a043293dc51724f306ac6695277869a0b2c1a752758ace11cc2db5273816a0c6419652718f5249be02584caa4db325467ac72519e949ae3c888b4a4d30044009803aa4cf07840ac52658d463812931c029005a1682930c5f10bb6319292fc69f18bd49762af862ea4b70c2c44652598bd2397a92bc1f3042d257e101895ea4ab030409852539346294a928c72713b9493e5638a070c5949362c4924b9afa2822924c1e10e29391e1bd8e46a48f147c18844b18962110c23552458cda166a7e1c78d1f8526064c086aaa4373c7c6ad85db24353f0e1088fc2a48735cc2c44e899d12380c76452419a36260a91fc21104d148f6047808d10cd48ee04980970b8a1c5a91cc82b11f148de0c6871aa4671154252442b885648ca91ac029005a2c1c33c85a08857024c04b842b0e353c4e33c859a9aff07843028f1287b735fc1ed52338126025c38c5231806e00cc2db522f92ee2584023522d8e4a28ca915c05b147148a63ed873ca44f0e041bc8c2ea44b19e48c9522381821622910c60d243f19b48c9521d8ba6486e23d92198ece22642d9521794e2406c896896aa42b1fcc47148cf9ab64004467915ca37b40046ad8fb51d8e46f48ae4e399c7223e2909c385039a108a908c7ef10c5483e39482370ed1476e8ed87d0a41b1114235520b9ec61baa904ccf7038e0ba46694dcf8f4a373a903c47b094948164b2896ea40707340635201a3d212928ffc5430a0221828fec47323dd47ee0e581830dd147de23391f6a3f302cc2cf51f78bf6165a67fc20319fd47d62ff859aa3e7278c19651f18e9e1d543d284689bfb37f41964efd906e11e477e8e04a3df159c2d951ed91562e3a8f5cd5b0b7547a66f28a1aa3cf05540ab818d03c947962ae85b2a3c714842ab51e18c26464a8e8d1d10c7d477e3fe874ca3bb07f43ea51db83fa1d3a8ecc0c31d8d475e648871f191147562a28f1903021bb28e9c043095547460dc86469363073c4b889b0a39f13443e751cd830e02b406e51cb8422322a881c0370062440c5a351c99156308a8e3c50319ed14e629c8477095947163fb8b0ea3871e843a751c18c2a464a8dfcb7d001e004c0088a9ea37b046437451bb8baa31a2836c65d20d943be88091690dd225dc0bf90eea37306440ac51b79ba623ea8dac82318a546ce0d5869319a546c638e877b0e8146be334895114c146b60088a68a357004455a519da33a30628d4c5ef1cbd44b6330912ca34f16e42d980a501ed469666788e2a347026c2b485b4a34326b466981cf233f14e4376519d8d2a466e4558c64824b008400f8125026146664528b3ea32f119c3a84105820a05528cac9e7134204c28c9c4670b2d46461028ce8a31f11942cb505ba0b6166a8c6c19f0dd1462e2b180bb0b0d462668889829e371c7478d4dbf8d4e36fa8c3c5190b6546163538d811c09460e3fb87f519d145a634c916888a325dc2288cd2a303208c5ff517f817e04d2228c96b08a2251a8bec7230e42251a8bdc69522b945e64168c7aa2ef15842b18946a2eb112c3a95173938e09928b8c55d18d145be7708ec6a2db346c39f516b858a0b3413244518ac211442c250fb869a41fc87d80f8a2d3377c37351678bc222da2adcb8116ea156c5c8516598521e7c8b1c82318592c6e58b880310122c6c40f8b1e8e57158439589dca2c303048528de10659457e14787d0a2bb15742da515b8aba27728acc0c30659455e009800f007945564e88cd2895f010c257515384221d128a8c9e3065a22dc05985c90b354076478901d0c85453e2948e72a29b0adc116514b8e4e45263948cd4a28f1e7c4118c7ca28b197c32d8cf68af70cbc44c857b0e81450e102820d1d2d45066b7832ea27f35cc2c64d75818235d4732513d8ac2158c4a2513b8cb644b2732c5e31cc944e62b6894aa26f125c24a86e69e7f375c6ed87411e7e0cba89ac72b2267))))) (q (q (q (ReplayFast.packedGroup 6 0x176c021901323d212b26c3c47f09023352511c8f10e9e065c6c3412ba55604aa102c9f5113d04ae953844b114a307418a88a318d2231446383630256323410287d90e9e3bbc5e780ef20b60eac5118beb188e08f4233834f18b227b42ae85d1018235c42c4505b979e080c2258c1d062a0c841b18bb116560ec410e822712fa0cac62c89df08ce11946f28c4700ce2acc23d901301a215942cd867518ed3bbe0958c8d118a08143ec874f0406229460e831506420d8c1d783ad17d607f411e832b13be33941a583e3077e0abe15b92b0840b04ac64688a5183a0c544518c69118a231c1b18bb1175e2dbc5958b291dde326c82d89c713da27fc5438aa925520ebc1d68beb186608f43c082f5069e0d2c936826510c609ac21280e501e603d41f183e50406081440d88250082070c812874f21be334c0a882af128e019c21980cb15654aa60958c8d19424a9c22588a5183a0c544518c69118e0d8c5e792a912fa311c2338c58a0b73284953844b114a307418a88a318d2231c1b192b720b62f3a911c55d0ba2488a82dd05b12fa316295bcddb1b4204ac6468ca1254e112c4528c1d062a228c63488c5118e0d8c5d88baf16de2cac59483af17d6416c195832d11d2238c62c8203041a081405d80c30c96194c3328893112a23543a78c7712de32544a5880508fe25fc03384d123b705b43234eef8256323465092a70896229460e83150642228c63488c51182231c1b18eef188e11ec95483af17d608f43c391db150e2a346b8905b1aae282c62c855d0b9a3b4425285b30c96197429a86890e22320a8edc76f0eda206c3928c950ffa476a954c47b062a0c845d78b6f16522f3c07785db12fa316482d89ed14960d3c93b834d0b6e49d486c823f0aca15a44a3868918ee46cc64192450cda4734321505b9b42376c95e905aa54702cc2cd4a23914631a423d92a70896229460e831506c60eb41d58bcf17d603bc2ed823d0f0e010c1a78a2309553bbe0958c8d254e112c4528c1d062a228c634836308ce31642ae92a318660eb41d58bcf17d603bc2e880c1047a0d3c7778588a547228c63492a7025632342338c590aba118c650844b114a307418a8321118a2304463836317622cac4be8bcf075e2fac11e92a30166030c95b820303fa0cac4f289df2552272c672829d05de0d3c1a5806704c603941f1804102a206141df52b78e9e1ff464a88d50e4a4ace4ee8acd11c54aa62ae8baf16de2ca44f289df13ce278c6888ce51bca35f4566834f069603d41f292a90b0a192c332865d19ee320c669855309021c4434485b2a55316a42bf85cb11ce320c44988d50aa61dc464a881b0ffa221a951c36318d225f45e7855d065a279c6be85890b16172c3258c830aa61c6c388814d218a13324bec55d0ba20304770858882573284953844b114a307418a88a318d2231446088c706c62ebc5b7871d25520eac1d78c33179e03bc95c821312fa0cb44f289df1a3633946f2834f2546326c959873d0ef21d7c623812b256e01044b092950a0e299c95a8c832577154c26652b399424a8c1b188a5114631a4953844b25520eac6198c1d075e2f3c0778315118e230446292b912fa0cb44ef8ce524ee376c4ff89e713423794109820b04a62ebc5b78b290fea4acc95b8c4708f6176c8098e870ad24aea95bc363114a228c63492a708964aa41298493009204aa951c7eb25454ad622184908257229460e8363114631a4953844b25520eac61983af179e03bc18a832d13be33941a683e724ee278c56689e71342231446088c7175e2dbc59492b50256070c0e68c8325861f643f587f5193633dc95b850719a54b0e46088c725464af464d92c18aa61c6a4bec213041603bc38e8315175e2dbc59480b3018202f405a8c590b3625f456889f3151a4af493b834d0fea1cdc1f3896f19ee252c669856708fe1d9c28a851b0882293c2dd497d81de1c745d78b6f1652282c95d92bd159a2b3c7fe89ef0e7a0d3c93b834d0ebe0f9c4be8a671906491463b88d7257f15944ee4a678bae1a4c86c497d941603bc4be89711a1e299c2b384410b7616dc26985d70d594af632588e892fb016c4b7896b145e252c94a856708fe27b44be8a3311aa235c27152bb94161c743f187f500b625bc4b58a2f1296159c23f85bb12fa144c94a84e313da235c51952b998d203bc6508c3304a61c74225831506c62ebc5b78b29065627944ef89e71bb6346c6728de5134227fc3a18741069e49dc1a687d90fd61fdc3fa87790ebe08fc1f38c9b188e4acc02492b519ee25ac6698507256e02d44a285670882144c2dd52b798d20d8c0958131039a17446418c590aa61184448849104ee133295ac0bd039204aa959c96312ca33dc4ec81c905f21092954c71d0e5e307418a8baf16de2fac11e82110ef646c453c8a831a8633944e68e9d0ed20d3c134847b090241fc07a80ef245d4a9e4528c1d062a0c8446288c106c64aac65092a7075e0eb45f5823d25520cac4f289df13963444672834b07c64acc646871d15c61dec3ec87eb04ca1da464d82e710362222959c753224e08840fe83bf256306241f052af81de2f3a955cbb11656337a954c20304221d4c64652a7918e2f3c95388a318d2229460e80ef062a0c8446283632556277c9548ce518b20d3c1a6859d1b9608f41f191cd17d60eac956c3bf055a) (ReplayFast.packedGroup 6 0x3e94589832122a614e403180610052172478983e0a2a714e457f8afb00120034005849b197e2ad2877cd371c413e96006800b0012126c8d48ab489372bec29c8aff09363b861f48d5e9d1f030432e85e3065a279c4f18d7d159a3e942c34e3d8d26467a24dc53915fe0024005800d09362c4c0e68afb062a0d948b08421157e280471e89ef1a322c2a71ec5fd1ee5357e4508b2a89372bec18a853915fe0d94006800b0012228c58580ef1abe249c91a80c10ba2393c59e832d09361a2432589e7154a268430c812f03861c5224dc55d0ba203044be832d13be279c6f289a10935357e29c806300c20c841f04b3d818217447708e668a73003400580090a724bea47ac55f0ba2399c34f8e8e8a73002c004800d26462c8c57d9335165623d455f8d5f0016002400683c1153e43bc7b9861715260da458985fd16161a5407786131606172446983150c96230c59e8a691c6a34fc021869501de2ba4572801d133a27bc73c8d5b026203ac1a792770a7216d493a80a1046a335259ec027001a002c004802b075638f4140801b04662cf478c50ef805a00a4307859c91eb4c8c59188f50b92228c58585cb0ba22c4c9a28aee91eb002c004800d26462c8c1e08a9f15f60c5447a8b1721de2a4c1b480c123062c0c9b187a714d2010c11e936701de454a9b3c13113d727ac1a75363a30615c4006802b1a594d1e11e847b20d1460e016802b0f4a1d4a8a9c8a3158143be47a800b001200349918b2307822a7c99a8b2b11a62bec18a841715ca007408b9183162619748a9861f0c162c0c585855d0d2a10fc83e8df107de4d1c51e8a6d21de161a9a3cde51ca9454e991934716452cf61a78ce514d923d60058009001a4c8c59183c1153e4cd45958afb062a23d454189e922a629a41b38b3ca2a700340058009075638f49ae48f580160024006932316460f0454f93351656234c57d88f515de0eb49b18b0308b2454c5798e3d00361fac3c5873d1132401432e8b13230718749a2515388b20c545748ae5003a0d9c10887931a7a490c8a987230e42030c05d9182a6c70eb4006800b0012187c9a6935d9432006a9a6c9330f56234247acafb00160024006932316460f0454f933511ea2caa921c2110f26490a982cdfd11c523d650c8b1f11ea2bcc1d58e3d8f5a4bfa47aca19163e1c74060836911a60c540168027001a002c0048211047a1dec68a8d471a7a0cbc3fb87f508e22a944f289df13ce278c3d58d1119ca26147da84cb0ed20d2c982855d1c7a20dc47a5323a6462bec006800b00124d34534935d26c62c5a9b2c83312ed4d8e1b5935f11694d863ec88e2a6bf00b401587730ea54d763c8935b86d622d29acc3f1069a06a447d5357813a057a075c3f101d60d322a0c54119f1499e1d49266a6a74964583530ba6162c4a9a6cafb004e0034005800900564d5c186934d16264d4c55287af04fe40bc1708250a69b4d5c006800b00123c042f585ef154a2bbc3d7934ca6af0dac006800b0012006c9ab8b030f2a22d29abc00d0016002400d8cc7162e00b401587a90ea54d4e016802b26a62c5c9aac7a30ea54d4e1b5878f11694d460168029269f19cc2cf5301805a009c3b993011c694d361d492fea69711cc66a53498e3a358a9a3c029004e00241d688a302b205540eb8114a68b0eb49335235801a002c0048abf0c1e48d29a1c66511c14d061a6933f9b260cb2933c029004e499a99ec61d24cd4cee21b84dea61f229c997930f16154ce64fa834ea31b1a5c8c6533781ea16d299ad3232663003400580092662229c5604e338ee600b401587891c654cce364863ea6632bec006800b0012228455a836b265e4c3e45c802d0052003400580090b92173c987532f805a00ac3b987771c654cb60b98642a6570dd45aa5329a15a2bda993c861116612743b3532591422c8a991c3c115ed4c8640e87251b1d4c7e4ae841ea63b13e427d8ed0a63710840c0817f1d8d4c660e58420a62f0bcc20f50478386411a98ac2ed20fe218a989c68b1e314b2e016802b25954c461e3893ea6070fbc83f88f891eb234c5748ae5003a23d4167901b26061ba2987c59d157d4c3614b87d0a617003400580090c9619746af8abea6130b9c20f530787d20d2a982c89915d22b9400e86650cce15dc39e87410fee081c74b5303833e33e211cc23919a54bfe013802b25fd4c062a984cea5ff0c3414252fd80c6009c0158281050a0b4c18952fb878e2ae2921c4591a7a0cbc44c9242a5f33b842c652f78102122a97ac2f525e7234c411902aa5e300a40138104a5df1c5c4648712a32b465419752ed88f63d62727c55d0ba203047278ed2a5d717447754f2591b63c92974c3a715dd4b9e0ac8155035e0792972c55d1caa3e8479552e38996478e8f184cea5c3172c0e68dc71ccd4b7e22c821114894b760e692db8dde4b667b188e8a5af3c645388a6f1ab636842d992d5912a2382969c76d01da44c2968cd730b094b3e06192cd88b6114c67452cb8fb21fac3aa8b16a593261456352c78e4a3f3a962c5290c8d4b0e0d981e4a5730e2c45b52b78fee23a2958c5f90b353f161098fc4a557201403352a9847a1c9c1a780f312954a9e0328816a4db16dc8f4cf290ed937266e484ac883b08f4077847b0f0e010c8098a4f14a6272c4d189f504d604cc20e8350a0b71eac2674eef88f6)) (q (ReplayFast.packedGroup 6 0x72579c2f520552bbe471802d9b4227fa014c00d001600240148a6926be22d41b18381265100ae0d589f680530034005800900522af4015802d003638cc459417982f216da016c01d07261e8c97f402b803a0e4c006800b0012172401592f1005900ae2e4800d001600245858b690bba499c5774029801600240068029153e00741be88b70b9200ac1cc802d952617a47b9402b805a00ac9aa800b001200340148a9f082e0df445b801d25fa1ea458185d915d322ac5604029803a00a40158ae5871a0ce229cc2cb0a71217e0fb93708a730b0420f449b863a158c5194063813633a2013c23306a10076006800b0012009c55a853915fe2bec00e85c9197d018642f8424804f00740138af7005200ac4638338803b0024005800d004e2bdc57d8063079a2ae444b8b1f0a722bfc014802b26022cac1f4801d16260ce498588e515a6257483f842116460734974401d8012002c006802715ee018c1e68ab9112e00a40158339003a006c03092cb11c5018629c8aff15f64c0459583e9163e009c57b8ad312ba41fc20f8b2305ea0e94579401d804e2bdc014802b067214e457f8afb26022cac1f480090016003403183cd15720c6c18e889b112e2c7c5748ae5003a01844728acd158e2b4c78f8d6912ba41fc6e188f911f6108420f8b23058a1a240d081c3074a24c489d849b19a61c6453489471c76154c3b68475160501860138af7005200ac19c853915fe2bec9808b2b07d20024005800d00c60f3455c8897163e192c9318b070ca6297c7708b23074a0e9c4988a69152608f403086890d5e38845858adb01de27bc1a840618a72018438a932d03c54c3e44b88e4a6032c7c83f93249dc32c7c83f4063801a002c00480631dc22ad457d853915fe0fa45958b1f261d467e46a922ca307194c4724ee195f614e47708afe80c72c7c03150ad8ba23b4a58fc02715ee0d8c8564063804e2bdc29c8aff0052003400580090056018c4f689f113de375c6b88d11140241fc5918339074a0e9c5348a930842107c17482f505de07140e681c9163e2c4c24d930122762c5c38e8f7315d22b9400e876d0ed214646698cf708b646c439e82070a0645dc2c281290b1544ee016802b0f3e1d4a031c00d001600240318ab520ff009c57b8029001a002c004802b067241fc57783a314d222d43c8935f162d41fe29c8aff001a002c0048f051ee5018e57d834b004e018c57b4d958ca623ba501c55f0ca6161a24dc02715ee2bec031c029001a002c004802b06720e9411e8a68804f14e457f8afb26622cac1f48d952276009c570895d26e9009e6ca849b15de009c0148afb062a4cbc585853915fe0d949988b2b07d244ec1a680e502a2070c99a919f00c62c4c34a8ae915ca0034005801d001238a447e889511a6236c83f93751572297c5008a0326a2278c6ad8fb5160e42ac2e58b23201e1ba41d78cd314d24dcc8a2513b9b2a4cbc585806316264cc459586950a722bfc57d83e909362bbc18a83650052009c006800b001227cc4f791831416280456d8ab91c52236c52f9351160e172c9b5915c9b2b4cbc585806316264cc459586950a722bfc57d83e909362bbc18a836515d22b940148027003a17249bd90ab1646185c30f8b07160615749a589ed13e627bc6b88ddb14163ed45008adb2636457423b913b26de23f407280f519ee053c66981c31b294d2e57d831509362bbc29c8aff26f64cc459583e906ca00a4013834d01ca053c0e1934b15c225749b4534b8a72018c9bd802909362bbc0138afb062a4cbc5858aff06ca4cc459583e9069a03940a781c301e60d2c99a8b1321562c8c30b8b070aba187c58185c90d2a2ba4572801d11fa41fc9b48a0113c6356c19584770b6607b49a5537ba65e2c2c0318b130a722bfc85588c716454de617a93778a8a219a7b9cf73157d4dd657d849b15de0c5429c8aff06ca00a4013834d26d703949b58150a6e70834195537183da0caa9b7c32b0546107a4bac0bb12e94db6063832ca6d7070c9b4c53915fe2bec1b28420a6c717fc2ce532f89362bbc006800b00124d8c9978abea6c70024006800b0a722bfc57d806316260d94451916715694d4e14b83bea68b4814022532f8bfe3dca991c5170ecd48d66ce89fea307234c5748ae5003a27b44f78da11bb6280456d903d1dea0cac20f842111f623e46e182a70a06060416281a119f1018e29c8aff15f60024006800b00c62b041b288a3156a4cbc45a4d5f8bca22da684c2e30829018e99180631abd2c6e14b8d0880c714e4190806300c22c6c1f04f7587d20c541b28adb15c2278c4f7895d06563a8c1a54e3591a6194c34f8f74963714e457f8afb07d20034005800909362bbc99185a30c3a467c1d78a69246a2c1c2ae831506ca00ac71a8a5f11b61a7c11e834b13da27bc5198adb0e3a23fc58b8b1b23e138d6991853915fe2bec1f4800d0016002424d8aef0b4618748cf83af14d20c541b28d17124e19bc47887d9001a002c00489ed13e2376c556832b04222c5c58d88092306006c71a8d60a66b0c541b283e701ea0d328c8c20d232111de35384770b654c8e006800b00122ad491a8b070b9e2bec29c8aff06ca22da97dc81f1fc948d624d8aef0c223dca8cfc029004e00240aa815922c306bc08a515388a6252a7d2c8fb1b86260224dc0090016003424d8ab526a6) (ReplayFast.packedGroup 6 0x5d452d4e5b8bd222da497cb750bd22e4445b8b7506ee39c2286c50d0a3621823b5c76b124e2ea4495892e99a31e24459495987d23462409c4eb0c7d1dae7dc80970126024421587170b921a24a0987d910262ea44ac83631cee2dd4302861b0c222e445c48b8d0aba3cdc5d288090ffe2e743b58cd108b21e3c0a7874501ca396c53c495990262ea4745842a90272284215860f171a180c5c8855d0c3a2dd430c8b8928261f6404b80931f721c5c34485c9282a2e7422c88130ffe2e943c589590e3a1cf24acc55d150235f47f5858890272e7422c8bb10fb2025c04a805f1742204c3b5895911b21c7c3a1877314f2223c6b48e9aa82b2ec45c48b911e12200c5d28ba1103e1dfc39293a2a8273ee4478541187761f427f0c09701263f843894fb98cde0502497c92f170a2e947dc8cc89fc31abc90f8b909def0dc477b83891fc1503e1b88ef707123f845c8406180c21bb2a06c2a5083d502e3ed8dbaa81319cc0a054078bb222caa02c1c508413dee0a085c50baa173c7bd54038fc61cfa1cfc0950126024403a8363029e03f45c0825106ea0dc41b58b79170a0e7c5be54019b4236529ffcd1b27fb2b3c72e536191a64d829fdcf6d11ed48ae9158548a7f31fac72253f78bb23f52801c7dd20054fd678f8766a7e7344456e8eb4a7e315747ea53ef9a362b3c66c402d805a10829f6c65d1f654fae493891b175a28645d84e618f1639829f4c1750c8d4f9e7ff865d27cb2aa46d08fb2a7c73c8447c53e18cba177c721c45919c61cf444a8e42a7bf375c52553dd8c222dd29edc3c7175948ee5c886b924754f6651989ed1a314f5e04a8091046608f45bc83ab0f5a0a0a9eac56521f238ea9e9c093012201cc9e653d1912a23da9e7c64707761f529e6c15902ae02ac08a53cb889636a447053b7812e024c34486950e262e6290fc8f30b46025c049807300ee4f2c2e785d50bb22e345cc8b89276e2e7490f86d502821c4a9e5c5a31166025c04880770ee61e0c9df8b88a793173c45953c78a921bb29e2c07500e601dc5c6855d0b663eb42258e410b0a19349e1c63f17294f0606c859aa77f133495a84cea77b24bc49b93bb975a4ee650c8ba4a76f1ddc049809100ea01cc03b88b511660d8c2ea8b9908563b645d28a190bba2eb45ba892f02b22e1406c837d237d4ed6186888896b322745ac53b3999a11aa9c2c8d51b4235c444a865d0b0a462c061938511d14eb69d68338a7630f241e58066a75f0ce43a793ad83260aec0334d018f920ae46809024a7570a5c42387d0a4730b0c91c53a9877e065c1568066a5a7350c6f292190b6616e441b88990ace15a496952199a86379490c53a7874a0e9c02653a58ba2399a9d1c5db1fa939863ed8e60a7431b140b88642a73f17f42cb5139832e019a7ecc56b2271145651888db0c5a497447d8515034602740bd8fd88c6b4e741e7867c82fb18d431681a302fa25229cec8f107a237529cdcffd13c64e669488740a72f154c3068710a72b1fd4750539397020044007801315751b7e36f88e50db31b6445b46df95a6257445b86df08414e4647c8dc315fe0b14669538f8aa624dc38d538d804a008c3a25385854e339c2808aa380b62a8c3fc52c5a58a190a6d6c5cb01864e146d68ec6a7172dd40088013001e2a4a9a4c31526914e2618a836506954e1e2a1865b26bd4e160e5865f0dd14e0e0c980dc9c9b12f423446f18de239328f7c2f319f110d621a91eea4d3215c2124009801249a2407c009101d4aae00492aa944700245114d4180123502946c00925194076004901ca2af00248ab50cd8012433286fc00921bd01ee004807aa153002485450cb8012432a5a6c009169901e600480788077002401d407d801201f201ec009007900fe004803e8cff002433f4d2f801234ba33ec0090cf940960049024a10700248414e3f801238fa6eac0091ba919de00486769a6300246984d078012341a033c00900cd340e0048d02900f00244034d05801234129c0c36725414dfe0c9859aa6fb236c34f88f6a6f7185406e53758576204a9b8c61502a1368e0048da2a6d70acc1894cdf8012337a1efc00907bd3f8e3f58d3a873f0e7c7f152798a1a49e21edc00907b54da635483ed11f94d7e34a86e6a6ab24544784ce788b6114c67353518e3a083c57b935126a92c3e2db85170b692bde69d8b0f15ed4d568988cd304ca0a9467b5351847645ac3b44f7381da16d40d0812e87b724bc1ed420f841e2bde1038ce895d3082c18b832e805303bc097401d818235e2006c6192699002e3d688d0801300a400e800d001600247b98af7156a173c5744f7380521724004800d00163dca9a5c8e311261cfa998c69f1d91490e43787169af31e4c22c8d7924854cbe1098332a65311ec992c5650d1616ca985cacd1de9474e3bd847b08b2474a931c04324c54c0632c88e4a5ff02f419952fd8d4e3812974c56525d1490e1089243113634f2978c44f0e421d02974c69f0b694b2e0e6812ea4cf1994474526388ea12aa83fc65d20fd44ee50090a4a0ff3a3c44e8e649dc30fb467c4e3b91b638ce34f88fa9657159434585b4964736844774b1f90be252a014c01d005222945914b178cba3b42014c0291d5a2c5a589c55d0b6d2c2e31f8b078a621f3a581c41707c12bfe0cf81a111f52bee2e788b6805300a45918af7914a))) (q (q (ReplayFast.packedGroup 6 0x16fc06f8b8d02822e24306809701223e4c2664b03812e037c5c6814117121834215809112462e145818d911f26133a6c8c42b12462e14581891f174a037c5c681411712119c6638b9c9aff02cc7414b659eaa2dd20a0c42b02822ec448f891b1cea35fc5d24b0381be2e34049809106c60e241be8b7516fa18447bc41418126047404b80df171a36445d4860f0e261a242158931174a1dac5d688d302822d945818e51172223dc56d8ffb243539466c88f2696071dac06f8b8d16ea3d5402e805f160536465b280df171a36445c88f471c131e0c45a4d9196ca037c5c6921f0bb238220a0c42b1b222e840a08ba9123624c473541419b222e840a08ed91ca220b45d84ed98856487c2ec8bb1123e3d6a0a0cb6501be05045c64e098c223e426c8cb650856037c5c68d9112622ea4704838927ba3b62704c81b1b2210ac4988ba9116a025c04a87730f1e3822785c5650d3e39526c8cba51e1636445d84e7581be2e345c885f91ca1364673a842b123635fe5d48795280d2d9621580df171a02445c28935126e2ea45d2879516ca17c42ec8b75172235fc7af4b6588562e1449a8ba9126e3d6a4adc46516c9170623d90308857037c5c6842b0b92183c306895a828318445ba85c91dcd047606f8b8d0cda050206fc0df023a025c049807500e601dc2ae855f172217145ca86050d5e1c4a06fc5c1023a037c30e861b12b73ae45d4485591f6069c2da40df8b82037c5c28d91176204743b58bad012e024c048807500e601dc2158935126e2ea45d2921f0b8a1c4c7f08689172a194c42a8587016605641d4895b0f2e2de242ac8d3147a40046b48acd11ee22cc42a8a7a8b83037c5c2876b175a36445d888d3023a025c049807500e601dc2e4842b126a24dc5d48ba5243e3dec2f28b910e263f845c48689172a1df4329855f12b617047cc8a3c92b70d8c45a45c1812e024c048815902ae02cc2e0895b0b153c0e33388e481bf047406f861b171217247818ea517513e9e174841e88ab199422a85849def4dbc67c40df9b222ec47818ba90ed62eb420b88d3023a025c049807500e6017c02e8077243e17147f08713172a1a24329855f01be3bdc7108fa717013bde3b58bad1b222ec44698f031752487c2e2807300ea01dc7f08b950ca63db206fc689243e2e4477b8571012e024c048815902ae02cc06f85c1116e2e042f28e2117122b6c26390011f9b112c2c54f039b222ec408e876b175a15c404b8093016e187438986891e060e9c7cac8a3114a4f4a781c8d300ea01cc03b91bf01560e741d78b8116f23dd471040ab8126024402e815902ae02ac0704e6785da47ba72bc7f305e6218a6c8ce571b22246c5d4891f1e6d395e6c8891b175217242e78e51812e024c5c885c50d721c4a6c8c11d0856187430d8ba9171236447e68ba49b230474215861d175217240cd923b023a10ac30e8ba90c362e242ae85c90ed62eb404b80950126224444787d9103620ec7ca8ba108f61e0c46a8fcf0ece1a245438717125f368432588e684732b346ca411d823a2ec411c8b75125e17446c88ba91e0a394445b4d919e86047611c842b0ed62eb404b80950126234c6c88ba51e061c5c344811d11ee206c4478e670ee624bc5ba85d1165a021c57386190f3e1eb45c48b9d16f2474c23d92d3143504764978097012608e478187170d1210ac2ae8b750ba22b6c8008d5b0b6a16cc238811d0c3239545c4411d8aba2dd42e885a30ae2025c0488ba90c4622dc459811d0ee6395c2c44f038ed62eb4469864b1eda02dc733c571047210ac49785a30c462ea46c88ba50ed62eb44698b750ba202540498f05116e22cc5c283630ee610c481783e3103623e26c8c92f16ea17446c88cbd175136463b58bad11a624bc11c842b0aba2dd42e88097012602dc30c871717121a247df4239925e15745ba85d10ed62eb46c886670cca399c7818ba9123624d44988bb1170a2e947f58b81200a2df41f4836f01de2cb40438ae7230e368447187d90fd61fcc5ce8cf725724a745bc82f5083e28044fe89ef1ab636fc1a88f1104714ae6a0a87a51711461e1f48ad9206f208c47c500586de030418a933f12b13fae7818f45914a2ea2781c92f16ea17447818389170a24dc79bccbd17493c4607686a90b693b2e4548bb08a37146c8c34dbf9bca35a46df4e678ed62eb47338b749b232dd43b58bad1b22399e46992b89b232dd46c88ba5126224dc7f54d9196ea4ae44978b750ba236445c48e670ee622cc5d487a527d62e72733c92f0aba2dd42e88097012232f45d480b70c324edc26784cd089611c47654d9180e601d403b8f45172a24bc2ae8b750ba21dac5d6857109263cdc8028ba9173a02dc49a8b85282a3a6c78888e1159a40044e485851cce112c5be87530452080c5bc879900860e146c84f118fb21f745d0874d08d213ac31f8f11206d505605b88c9276e3efa7a2cb751e8a4ae65d8892312363faea0a8b849e8b24bc5ba85d1012a02447f58935126e2ea45d28cd1173a22dc95c88b31cbe0d8c5bc87731e893fae3b58bad16ea24bc5c280930c4e050404b85a300ee01cc47986d50e261a7c46b8feb282b3c145d4541388961d327f5c92f0aba2dd42e8861912622e247df8ba49f732b6c47b492f972224bc7934e9b95b62b648008da1279616126d4c44b1b5139de6fd8a029ce3) (ReplayFast.packedGroup 6 0x287c8055023862a3eb699c8a8e9aff05045ce879f012e025403a8077114222fc81144af81be2e640a08b9d200e2e245bc8a3f16ea17b46bf84af174a1e7c45088a311a22ec45c88933114a234c34a847b170a2e047108d5121b112be06f8b9902822e748038b89147e2dd42f68043016e15148058e79095e12b42258fad273e2e42805c0df17321514555900b10c135fe46288a116f228fc6bf8ba5176205045ce90071712037c5cc88a31722208c8354d7f82822e7404b809500ea01dc4508d7f170a24cc811c891111e1ff44284d7f97622dd406f8b99039a0d8c0a08b9d200e2e242f68b79008602dc81e8acd133a4a8c09a4a3f816e05045ce807500e601dc7aa8617237e28fc5d2879f11422ec473e8b85207a0de456689e31f2a0e745c0859b062a35fa73ec933221d28fe03b807500e63d548df861702822e748038b89016e037c5cc8545147e2e141d68f94947f0de451f8aab1552278c6d088e3112e35fc2cd46f18e3a4f820a0c1411762228437847918c160452378cba91cfa05045d886f10f22245ca0a4ecba04601123c8c07700ea01cc95c91bf1d9639f45d480df173222cc6638f490f214ae637880df1d96214c1e089409d973b2c5d24f0785321f42765cba91cfa05045d886f11242505273ec777175138de95c8b8c8de32ea40a08bb11cfa1dcc3c486f11c6d39f65d48e7d07823c1c5ba8f7b170a3b2c9de8b789ef7037c5cc85c90bc23dec9e08b8c9d974f5c1b88ecb17014f5e7838b751176037c5cc85eb27ae2e22a0acfd7170939f60a08bb100ee01d403991bf1cfa22d2a07c6150b354fae00a80e09d97050476553dd8746185406c908ca7af0e8c06f8b99012617242f0908d01b22e329e9c0df17324f162f588b2a77b0e1c45d4e379c6e2e929ddc7eb27014ee62408a66a76f108421282c305f138de0a08bb10e5e025c04a888f107638da95cc65d11d1487e3d884ce9e0f487c7838ba8a43f037c5cc909b8bde3ab2806c315069d3fee518862c9e0f05047a14e519ca2190a75ec72303da1cfa4dfc9bf0485231e41c90a705963f820a0c07700ea01cc80691bf118e2ea406f8b9923522dd40a088b31e9222d43c8c5c90baa2e347838b90828340344638ba902822e14397805f0ee61e445bc83a91ff63af2806c1411d293ace4ef832a918f40345c4909b171a05045c280df1732487c4518b910d2a174c23d8eb30c2e2dd404a809300ea01cc03b88a5118e2e0421890d907c60f0452991bf13ea423e18a908e9d6740345c4872f02822e1484d8b8d11462e4423d80df1732174c34a88f300ee01cc36980b700ea22945c0859708d6111431f8b9511b615949a48eb2a477005c06e521f82822e1449489332775403684d8b8d02822e148068ba514324f6a806c8a32019426e0a08b8527b6426c0a08b8501be2e6403a807300ee286432e8ba51266487c1b183a1072e0eac1d691bf17022de45ba831504224f5c3bd8f331a8a3f8290fc8d3012a024c21883e324373db447c509b8e3a05045c280df1732025c04a881b104639ac5d28bad1266223444787d90ee61eac9f08b8882830504452909aa3df197453d51d38d2a157432e85b320ca29ea8c3d05b256a133284dd09b17513fae06f8b9900ea01cc03b86890d1e2e547f58642a2f70a94212509b8eee3f5a7fdce7504613fae2758e509fc31c743b44fdd86f641fa7ebc0df173222d445985c90baa503a7c8c5cb22f51dae1c3926a82832e040a08b790ed63de61b683e90e3a1dec11e8769151e34444fa8add1fba4c1a7afcadb1ab64572735c823174a24947eb476b97021dac0a08b7906da208c5d28fd7124a39aa7a3d03f11f12df640f8b7c8ed72eb43b593b896fb426c80f476b81be2e045d6814116f22df446983e9082e23cc04b80950ed6222c44688bd12752df65d68b8102822de41b68b7d1cd73f2c5d44b7d9702037c5cc87d911a6238c5638d691c523aea3b5c81b11f22b6c38e877b085708f454441419702025c04a809100ea05045d2842b103639ac5d487ad111e222c49287d9175a1dac5be83a51db30a0c73a82508ed70fa43b58e83959a40f273ac09501220a140fd82829ce30a1414181fb046139ae67f8b809ca30a647384e078d1e381a6c8c447091510ae5c0842b175233fe1b88fca885705045d28b8107d202dc2158fe511f22e844698bad124a2c0e3ff88f0885705045d28b8108562b6a3b5c9ef13c602dc04a809106ca0c549c4876b160608cc5c68b9104fe33fc7b54b03812a02441b28315271234641198b75075e0a0a3b5c9ef13c602540488365062a4e24119827f0506080c1d78f3316e910ae6ad90010f5a02dc479872f01be2e64039807711462e4436986950e3a10ac3bc8b89201a2e342ae85cb1da64f1430f8b748857228c5c88f1f1ab6037c5cc8097012a024490e87670ed22e242388233085505065c083e901be2e6404b80950122208c0a08ba911462e4434a877511fa2b6c6ad8f1f243a2b148108b8908e208cc3d8842b899a231c141414186e2331a08ecd5b15b638a206fc0df171a05045c4842b023a2ea448d876b175a401c5ce8bb112624ee208ec093023a025c06f8b8d02822e243068713085601cc03b8b0317623f8436a9193173a36447a393bd1709364606f8b8d02822e24306811d0126025c3898b0300ee01cc5d88fe10daa)) (q (ReplayFast.packedGroup 6 0x7345ba8f55143e22948df8b791eea2e02707d00b176102de043849308d2111406f8b99171a177c6608bb1174a1514225807500e601dc7078b951cea2e8475880b7114642e431f4eb1974a39445d68cc105e2037c5cc85450a02021c2258ba9127e1e542e288f09ceb01d403b808719820bc42498fe708d1383e347855f0c9a44643734cc19daa037c5cc85eb0a0222a466047958f2a383a736c0b7122223c2707ce0f08f639b2178c2f11d622ea2178c8a11c6e2e843ec80df17320bc45d2450181be2e6473a8f430a021f6476b8e37174a2e84178c54511462e443bf82f08a0339d40a08b9d012e0254280879f12662242280cba50a022e849ed8e518fba024a280c0871cea3d0c280807700ea213c05b80df00ee228c3e88b27217239427c2cde926bd14067c28f431cea02dc06f8b990fb23b5c71b8ba5174215143bf85009f0b021c7a18e7500ea01dc7c2893312522e945d680930fba3f9c5d04f859e8639d4043807500ee3b147c28fe7909e33327c2c0df173239d47628ba50a8a05045ce808708ca2e342ef844b1f0a1dfc252847b1d753e165d080df17322e9473c8aab078e3ffc5d64ec582822e7404b80951d893d0e4508e749e4f1a3c32886e69d63037c5cc85eb1dae3d6a73ac0df17322ea4553c5eb1d490bae03a80771762213c3e88feb0f9d021e0a08b9d010e1d3476b8ba505d62ea43ca93d28a031c945d2881d01be2e6403a807300ee2ec446c886115522a9c54c8d690f823b2426886890d1e4f0a175c2eb1d750bc65d280df17322ec440f8f851e4d0bae0438141173a037c5cc874d0fb23b5c71b8ba51742096e2a2877f103a3e04976408782822e743b98eb1172239d45d4879f0f4e2e945bc8f4308f6037c5cc85450ba62cb40438ae70d2a208c90c8a6d154e286c8ea86ed10ce218425684a505d60bd417885010086096c67b876f234234440cf8add11f93d3e89491be9e4f1a547644e3782822e743ec88031c6d3be62dc8d511be13b5e0a08b9d0fb2202471b4db1808636c47994eb19e4e39d63b993d29c6f024c5d64a5b8c12133a200ce9b1d69052e56691bd15a1024e04983c102962e3406f8b990802296c8b38ba894b738dc5638d69170a247606f8b99114222944518bb117022e443c8c8d31c5110060498363170a05045ce8095012210045d4838716f208a414287731fad10065c2859316f205e61b68ebe8127052c5c680df17321974049809100ea01cc03b91bf14b60d8c2008791170a0d94474837b159a2dd42ad90011ab602ac30f855d0b963b1c5c480b308f605e23c8c40106c6052c5c680df173219743c88a7b17622474758479195a23ed4566900108020d8c03b807500e646fc0a58b8d01be2e6432e88a517020da41b38b7516f202ac30f860b0f2217245c48b9117623f4c34a913723a510061b1807700ea01cc8df814b171a037c5cc865d012e024c0488ba90bc20e041c1836b16f22dd45c080ab1cea38dc56690011ab63a945c48609172215747638fd30166112c0a78401099138de06f8b99029638da73ac0df02822e743d488ab0c41296e0a58b8d01be2e6432e8a5b0bc6172c5c88e751cfd296e0a58b8d01be2e6432e8a5b1cff2b344744a5b94b62ea403b807500e646fc0a58b8d01be2e6432e8141165a2b9c73f8b910aba22944508b8117620c54469869523a6277421f87611d693ae610187529cff296c7934e758b4627bc4f18a5b175201dc03a8073237e052c049809116ea156c305831501560ebc5bc832d016605440728ed6952f2dd406f8b99012602442e485cb02a205642ad80e5075e3be41a74a5b81be2e640a588eba2ce2e32257c0c106d20cb202ec05d01c2024c0488073095d1e4648e83ab1d6112be0558791029d052e0a58ba9152e05045ce814b175212bc50f8b7500ea1e9c04a809114b62ec447582831cea22941284a5b82963b52475c07700ea01cc2c991bf07560e6c5c28b8120160fa4877459382822e743d38095012239fa0a5c0df173201d403980770b2646fc0a591a916e90e7e34c8e0482973ae42578141173a052c10e8a5b019e0e7c7f38141173a3ae4257814b043a296c067807700ea01cc2c991bf012602440ac814f0c2a03f45c48b810f064d6a0a5c07700ea01cc2c991bf1d72037c5cc84af02822e7404a80911e9e033c52d814b050a09ec3d4824717122e042f58f00829705045ce8363029623ac45a4f4f895e3d3c1b18fe787520e645c28b8100ee01d40398593237e0c5406f8b991fce2b348a890ab0b893f9e95e8e8b0b353d3e2578095012602440ac82850b92066a2c9c4af02822e7411485931d4f03641d183388b2705045ce80df17322dd42f7859311d622ca2c9c0df17322dd42f78141173a12bc1148f4f0b263a9c19c4f4f81be2e645ba85ef02822e74257822903361d4a75cc141173a119475c85a31fd21714778cfe70b2d3ae60a08b9d08ca12bc75c87a90ea63bc430a8b751e9e037c8d48b989d73037c5cc8b910baa3ae273fc2291cfd287e30b83af1f2912be5bc8a1f095d402e06f8b990d2a3aea7edc3e92711287e0a08b9d0f0a1e1c5d49007171112be5bc84af1752287c06f8b9911563f6a6bfc3811169287e5c08375116912be5bc8a1f095d28fe82e8ad8943f17f45c880df173205045ce9007171228fc5ba85ed008611ec6bf8ba50a8a) (q (ReplayFast.packedGroup 6 0x4a2a06fc8a1025502ae2938d90812f02bc93e409389961484267409180ba004400780131579021e06780b080ef01746f340758022455a02fcc5719423e44633405d80ba105c0bc8087171205045ce805f0f4a1ea43d08ba921d633245d24073803208b202fc05d00ee01d40398179237e017c048837d1e8902460488ba9114a017a048c05d00ee01d40398179237e037c5cc8b2d171a17148558b9080bf017403b807500e605e48df8b8106ca017c5d48e8b00be05045ce8087171225e402e807700ea01cc0bc91bf17020d945d480df11d62e6202fcb8100be2eb402e8179010e2e240a08b9d012e02448038f09174a0bc4101874f1c6e2e840498b750c3e02ac26683af08e22de417a87810a022a147ac409382822e745c082f104061d4c225809300ee01d40398179237e021c5c49007171a01741b280df173203040e6879b0c0e2e442ae80ef0b1204bc4d18a468f3705045ce8b8105e2080c3a98087171201dc04b8091099a228c95a42f18126037c5cc805d02822e7402f8bad00ee01d40398179237e021c5c49007171a0c541b282f116ea03040e68f3313ce268409780ef1d750bc63cd8aab02822e740438b89200e05e4178479b80ee01d40398179237e01744f18a1e85e3187c05583af16f205045ce8f09174a017417a807700ea01cc0bc91bf062a0d943c0823d0a02099473689c517623394983409381be2e640a08b9d010e24fc5c4405f80ba01dc03a807302f246fc0a08b9d01be2e6404987d914921d3c3a68b8d0406112c32e805f05e22e041b28315143e277c4f389e319ca35f4566916711ca2ea444a858b0b0a02cc54b42f181261f645248b8d01be2e6403b807500e605e48df805d114a2ea404ac5e11c2d017e02e807700ea01cc0bc91bf01be2e641bd80c1066635cc83f405d8f362ea403b807500e605e48df805d00be2dd41b48ebe80bf01741b1808717121e6c5d4861f1f29017603b807500e605e48df8141173a021c5c4879b1752401c5c687a5170a037c5cc805d072e0eb45c08b75062a178c0608e6f175a024c32e87d90e9e1d34101844b227e3cca02ec0950f362ea45c28cc127b601dc03a807302f246fc5c0831502822e740438b8911462e448038b8d0f4a017c04982f10fb2291c3a789e9040608b4799801500ba2dd2660c79b1e8902563cd8ba9114a0252573c65d11a6100204ac79b17522e141d58094909b19746ba479b810e2e240a08b9d0f362de43d4884d171a25e452485c91dae3cda426c141173a021c5c4879b16f21ea45c280df173217845738bad109a3cda5b2c89311ed2cb606f9167173102560a08b9d010e2e243d48095012201d476c4ae781261f6406f8b990cba17842b88141173a021c5c487a900ee01d40398179237e2cb404b809515ce22dc1b1838316ea02ac3048f3517222e942ae88911116248440d8bb11d6a234c34a8adb087e400419285868f371e6c7378bad01be2e6404987d914922e342f0807700ea01cc0bc8f4e9493021c5c481411bfe2e72426c097012a3b5c49688908f3701dc03a807302f246fc1c08087171205045ce87a116aa2e922c9c6930b6505e63cd81791752164c5bc83c1070e2e122c9c79b06c6021c5c48141173a025404882290f520a120bcc141173a021c5c480df17321e944518b9102f22e141eb8bad05e228f46f28a49109905e62c98b7902f21e6a426c141173a021c5c49007171a228c5c8855d0f4a213404b80910b6611c4266861f1ba22dd23cdc79b1d2917162d185c5010e2e240a091f717391e6e5b28ba9114621343cd8adb198240045c882f11d2133060438b8902822e743b987a511762ea23cdc79b17522d9642688b6923b19747e942f181261f640438b8902822e743a682f108ce2e323cdc79b1702228c5c880df1732228448e8bb1175a1a541f48e6b11f921360438b8902822e7406f8b99109a2ea449fd007171a172c75d484d81be2e642f78f7b16e91e6e452841701be2e6404b8095079a2eb404987d9115222ac5d8893b17223ad440d8823111a2e92280c7d91c6e213443142f182822e7406f8b99012619743ec94131fa5021e1788ba9010e3afa05bc65d0aba3a6a043c2f11752021c76b8141173a1e7c3a782030a022e1403a807300ee24fc56d89e3016e287c8df40b78f3614045c282f11752164c5bc836d010e3b5c7628919176224fc570895d07d2037c5cc80b7175a19742108b8d039a2d9250fc3651e951e6e49f879b15b124fe05b8bad05e22ea40438ed71d8a24645d888d3012a025c0a08b9d0f3e222c40d80df173214045c28eb511f23d345c8479b85e22ea40438ed71d8a24645d880b7175a156e6d08ef485e314045c287831fad02de0a08b9d010e3c245d480b727a50bae1f4823d271102de0a08b9d010e3c245d480df173214045c285eb1dae01d403980770ee61e6c5bc929d1c2e46fa043cba519822ec4411877f010e037c28082f105d602dca0488f1127e2e642a2844b0ab63aec34a847b094a486450d455b81be2e642e98eba85d702dc6608bb105e2037c5cc8501170a2e9403a807300ee2eb44698e511742383c2f585ed0ba62ea45ba855b0b8a3d5450f83e905d646fc5bc8f7511f5383e5d28cc11762208c6608bb1016e2e945d6850101be2e645c285451eb62ea470788d301be2e6403a807300ee23dc56f8fb50dda) (ReplayFast.packedGroup 6 0x3c0098ab2a2ff14c40df82e3002107260e4917e87bb0f7433f5473911e221c15a82bea8e326e44b7546f831e078aa36c013001e004456040fb813603eaa35c28305020ac418954698c224f0c2cd470d84564eb43aa46218912171a0a7c05102aa053c3868620a4f71ad493d5467907e0c0c4454deb9bd61baaa32c55d1ac54d9641a9364a4674c7491954638baa234c32e88e50cba234c34a8ac715a235a47da8afb1be2106c3745461860e490aa2ec8b527920daca2e8c5e8c67194c319545f87aa0f4c921545d9156304a7b5cf6b28b7064c921545981ae490aa2bc643272305b4921406391a60fa43b1872700c5471e4698a01159a2b6c20f8421207a239415293910302471aa2ac9ef13ba1c9c7e05453883e37841955451873a0e6c026544fa89e2ee41b88bb6a89f0e241bb8c06a51f1c6c947871080c70d9418a88f915b62b6457089e313de36844ae834b069a2394471936f065a217c0c1850300c551364168f0f1d51484e17a9212852b0a5400853558cf24d52a25c2470f75512643f8714a88f0f14a22c3c32485510e478944187a2203aa1fc4d719f150f615d8818a87750d4a1cc3cf0cfd50de66f8c66a86b244c9ce4635925618d2a19c71f1cba1f8c7d55431930a3acaa17d3b117e950b623d869f187108d61b6831b046a4c1aa15c3cf248550a641e883f001d509e3bb878517c1340663f864d18e5017602e8d00a273017489c53a780ba4e9a9d4c05d27514eb602e93ac8c6b017431a539d80ba4e729d7c05d275d0f6e02e83da901f017440752ab80ba4aaa511c05d1445350602e8d40a51b0174946501d80ba4072866c05d2199437e02e90dea1970174865401180ba0042007c05d001d004e02e80128cff017433f4d2f80ba34ba33ec05d0cf9409602e9024a10701748414e6980ba39a271fc05d1c7d375602e8dd48cef017433b4d3180ba34c2026c05d0099013e02e804e9a070174681480780ba201a682c05d1a0950963c288b4a8471c743bb873c80cf017433a8066a8430df466454038e3e500aa0fc2b7046150761bd9272a357017400991aa9df7017436386c91df5506e4a38cf7062e24faa0cc05d04524eb494e541799360fa461654159a86339495e889b069d502611e8c10a7fb0c4438c53f78bba22da9d8c05d276148ae37391fb24554f8632e8f30a48701740334cdf80ba337a436c86d248546b602e801323594f6e2e48cbca7af08a419c5027a04e21829e9c3c118613b061b3877b0e3a08447608740a40348042db53d18b36167c306846aa787017433d8066a77b174c72a539f91fa4e167908fe0a6e70fa447e5357912e225434a8eeaa67f4cfc65088d718ed4cfe46988db18e94c8664c88d319354846179921087bf01741ef531580ba202451140b78b9602da976c05d08ce1d343a98dcb0572019a965cd1115ba2a3450588230ba61a549e88e54a57b08f43c3876c80170eac499800aa57311ec2ed852125173ca42dc527d8032139c14d527b80ba019c33881670c8549e610e90cea4cb1c5443e8712a3ef06340f151d58fba2ff28e9c65314f5471614887d0a37b20b45fe51a18f5e361a8c3c23d047e08528abc96b12de25dc4dc8aeb2629253e4a789baa2a3078438c41a58c6618b40d29356a2871ebc448513f85fe22326d1c05d1b4504260848078a26b06ec05851318fb214d44435119a0ce16ca886c65d21df234c7b650c9a30e42e602e8277009941fe1d7908ca0db147c2aa506b836a06ec1df505da07e23da7b8c8d31ee140ae4698a7b1ba63882805ca1917fd401e15482be9cd739ac3244f4388b23d0a801c8d51ede3cc27f7c2b7219d3d562c28f550b153fb635488fb034e16ea7f5c47b1fd320b46dd4fe7905a349a7f1ca9d27f93f5e56c8fc59b4239727cac05d09d605b40ba80671a0201ea7bdcd9518053d6e4168f789eab17440624f4f9dda238a7a6c2bb04613d2e22c8f4588f63d0e3bc8dba9e6f15742e68ce29e131eac30c84c49d9f172c7674ed98aba3b5e96488e09dab0d941bc8bd29d8b01943434ebf8a4e111c2764ebb8ef21dd46204eb797fe2fcc7ef8bf08013017400780089d63084450f4e958e3a3fba748d06d189a194c6354e8f9cf2129273ac561041633aa737c51f0aad39b672086490c7e39ae0c586869cc746247ac4dc78bc607346e38e649cc303041bd92ca83cf07940f3818d00960552728c19307c1393e105832a9c8715742e58d63113e120423f89f51f8138f62e5855d0eea11ec22c85452402395271bd33f1a31383e02e80110026003c55c4de788da132a6e8c44b0995364602582849b0f012c1414ce785c201d602e8074974b1de45d24cc18f024c82378c7790de110762ed841c970b0e1c5c2495986de2562524c31514912ec63ba8fe2975b1f947e2484b80ba061c03348499092020c4254ba980424e125d2c71d1c852e863f5902a973b2354801420f8046083a5ccc02319cd10761b6841c972300dc6c348cf8ba2233a5c6c02322852e2646c910c970b17bc8644b81806a44c23cac5d90f292de63c193f696eb17947314b2d86ca3fb254bc38124d529261b48e4e9363022c4d849c586f63a3a4bcc5d31c7924fe1bc937291d7237489a479b8e4a3ada2e2c77b238914863bf92ec8a031c7c73042f1905a3f920bcc08f24f1050646d9264825f00dc93d412b886e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x328462c8c4719364f9c6414a4186ce2902adcc5cf157d56deabe8c350bb23122adac5d90b9e30d2ad9d5ab18b156c62228468ab5f327464c8c03179a0e0c56b55ad98fa31ec608958517bd56ae62385cd18d156a63ee8c60ab4f32546238c9b18d211ec2ae8725103a3f3aad2cc9f1922310c63282f108f63c843cd55a3992a1f7464d55a19846307c2908c2c86ab05441aa8158ab3f24ec44687b2aa2f2da445954d98d120f8c225840708165514a8b86b128ea004c7078aaf14ee1c7c3f194d8aa2f2294aa2868907c6112c455951721521184a9a559d9ce6111403e529799424a5c64d4feb9912324464e8c4318ca1f8c7f5559b9926306c6018c67179a20b48478f2311fd566660e836b1809565e6468ca118d2311c860959588f636eaa8bd51111f62b6c7fe88b32a2d564e37c86fb111956464168c92ab1f12e42aa558d8aba3f3aac5c00f003556262ef8c5cab0f1eac2375585847a33d2ac1ccb718320d946174cb7995632daac0c9ef116a233460c557f992a326cab88c69188e29e46a18520aafb4f242f28c36aa7b5514a9e88b52a2d55ee34486c10d62544465188fb15b236844598c551912324464e93e118fd55e663493c9193d532e6518c55193a31942ae94caa453322c6499229193155de50c8c96aaeb315c9e48c66aae730fc2f28c50aae342ec650556f897211baab6d3c918a15316a629565002255aeaa59566aac31d24ab055678772529a9f7d4e52a8a1dccab387ad27de322c6508c93193223ec3ed94d6a7df3bb49f79569a07e23ea9f7cc8d19364fbc85d5567aa8a53ec9c088fb2aa62b6c7fe9518a70332346028c1d17d643049c052b9988a324c6338c99179a4ae460d534797ca310460b8bc9268e318a95cc0ef257155960df9563836e190aaacceed2ab2322aab0c2df2abf0a4c100555d881a103c008555b8d125514a7295512aa623ec56d8ffd0e7a3bb4aaccc930fb63262aabd44f11695556aa78c8caaa72f846428c1305e23c84890555197d6328464a8c9b183a42ec11e8a791a8633d2aa2d4e12a89553e5f5876b186522ee87488baaa9b23ec47c882329e1552e17182db0fa1552687488b4aa8f2fac64f8c0507022faca128c9eaa8b54546505543926e2232aa0c6890e8222cc53c8d6911f652b6a568c58aa7f380c64f553d94f235a447d953b916a327aa9cc1bf036e1902a9bc21f248554d66578c4318ca174c63f4eab98d23aac62355339942513464955318a422a147ff552f97ea2ff42908bf0aa5b0804454824eaa5705540ab818d01c154a63928768aa4f314c2ae8c62aa4b1c946285523993a32645f4932b18355026a048bdea9a7534c62746458d8e1912a90cc4717d632546508c8d18d230745e7847b216e08f40778373282a29e2a8fcffd1e3e5474a8cd4e52a3154766428c5f187a546e23d879aaa331d0485b8bfd04222f8aa8bcc91191242dc64e551591a623646495513993e2fac6468a9718095426a848e039922322464e82f11c0642daa88cc9f237622caa87c82d192154364168c84aa17247c3885509a1d622eaa83c8b3193d541615f950392762232a80c7a729cd53fe11e944ca9db3114a768c98a9fb539477694e11fd24a5c7cb8adb1ffa3c7c39e8c8518be148461e52979906311c64a90bb252e3ffa7f4ceed1936323c6438c6329d23fa2a7dcc8b17d2306c6018ec1862a3b02a7bd4f129ee53e66508c670d2a3202a7bd4f329eb2864a6ad4d518bd53ce5f58c8d180a4eec60e54f19936318c34a8c7ca9df11ec63054ed9942319c6498c8125961482963c82d258d53ae64d944d191d53a623d8c40a9cf22941278200a9cb1c743928c84a9c7320c62c85cb18d1537ea6f8c68a9c3234c46a8c94a997532c64b54df9906247462c54cb99223154a658c7ea9bb319434a8c7ea9b7329c64451bb990646ec64f54d991f6535e701873ca6234c4447854d58d2a31e2a69c65d18f13a2664c8ca1193a324c7448c8aa9a3313c62c8c5118a63a2462a54cfa99e53445de85d7189953462e585d11785533e62e8c490bc62efaa66d21312ba2a0aa65c65d173953265fa8c01298f3e6c5f854c587724b12a61c9ed116630645e5908f18c952f6a5e8c00a98332646188c8b297f0df466354bd97da2ffc5fd8cab198d52ee1dc8642a5034a044c283ef229552e6687834aa96f05b445186430d8a170c2de800f2356003c01c93b1031e064c8df859b02a22afc92c938aa96b4d7453b54b385be1052057c1b5015e0452a58c47b0aba12946ab8a08a95f24dc8a854ad8bc2173c64186af18d152ae54c8a8694eb0e0c53a54a9847620c43b45475802251d2731c7251cc539d669e918b0b1a39d42c254a7a58a39cc32354a59d16165aa51c67311e2200c40781890326528696286471ce6167aa4fc83d107e0022a4ec88d110e0b4415487a3057d4ece84193b2a9373b442c2855f18b552661be88b49c37154c70d54978aca1a2c2ea85b2a92b36848375493843a34b26d4caad144221846d484a4a68b072c0e69344a92312b4020827aa91f05fc4d8548d87822fb2a45c0d926c50a6e1df82ad053552263268e6481bb16746e580dc8273167c09c8596a90f04041b0548589d61f3aa41c0c1260952062f485e5177551fe1cc805102a151f62038010a8f7064c07040e38326038aa3cc3110e3551de16a888ca8eb) (ReplayFast.packedGroup 6 0x14ca1aac9050c961dcc726890d0cda1654339806729862e14b07835508ce57fca60956107864bdaab0c0832ac201ec0ba80b10b863ebaa60d5c12c150d56482890d29862e14b0780670b2a3934225877308d612fc1e1867300ce192c1f18355276257fca604f8f991a326c7c78ca0a9835514aac953f297a484ca6043558ce619b433a8409115607941aa8b612c2622ccabb8c88ac272d8464f8c331dce2f3ab07c7a30f5e11aaafec3c300cd2e165c2890d2bfa583a0dbc1bf036d5846041807f2ac21b4c7d7807aac1f2e143da55fd88ce1eea5c2c905121a019c1e18b84abcb2394ade4b85920a24343398595170a119c33694c300ce19d472687731276544497b88ad00a20f8c20481e506aa5794148909d0faa1f44274942901224a1c9c58f4115695796a9a88b32b494bde45595e525ee1052a88c0832b1e4eea5c2c905121a019c1e18b84aa13025c2e34b85920a11ac25c84bf0962530c48680670ce6165433a866d1c9a112c3b9893b27764ec4af288ad07c610240f2835516c25424148909d0faa1f44274942901224a1c8d6938b14ee2e1455a5509aa125442af2c8ab082a06ec0df85c6a987241448680670ce6165433a866d1c9a192c20683fb081e0794afe846729861e8c2ac88a72a6a1234b07909d2122003c0488009156a00e4af2560faa6a1dccb06c8b32c1732446218c9718ca32747d98f8d0a41530e48695fd08ce1eec482890d00ce580c20589051c9a243420795fd08ce014433683fb0cea07942ca93b1076605644538b6d0ce6192c1f187732c1632446008c9d1f3a530ab05c40b2c131dccaa4560798ce300c60d908f179957f6482890d0cda0fec33a840f03ca019c33985951c9a192c225846b097e229c9d895fca1231b1c4229090abfb103c1fd840b081a0f8c3b995fd2c0a0a4484e87d1108a003ca368091250e002455a85d52bcb0544af25605a97a560ca728ca7116a324446a8c9cabfb1dcc3d794fb076605645b095fd2c070a44b00c83b0fa157f64598c9118ca30646178c01179657b646a80ef1fe52436482877308da11a43d487a1121a57b433892432bfa57feaa582910fa21f54274884eabfb19bc1f193b12bfa5524ae755fd87ea57eeafb95f9abe23272afbd0eb116957d61de8648abe706ec00455edabd6428aae7cc9f19222f9c64b95cf18314d7660a87dd182d2436482846d08d21e843d48773114e57b4486867126ba490a486c90d19be328c207840d0d0e05b432484e9001e22cc8d555edabda19bc20583fb2762548caa495f199222f9c64b8c2f11aa1f74af7c81d15e557b622595e92bd70f3c33b55e99946579e45994ca9c9b163c726490d8c6e24343e755e59dce4e2aaf1c7d52bc30ab492155db86ea5092aecc6b10dea1bcc9dd8012abaf19c492155cb8aba2e72ae4cc5105e23162abccbff1f662ff2ab5cc432acf17347685563958e35a445995b305e255caaa0d52f17fd10a66498c4518ce148464c4427884e10a438c553d840201eaa68c5e90b9e2efa8a8c92322a153161c78338a96f14c4009509d851e42740085477a1d63c5461753bb85c651da92dcefb246f004c008800f2a2d329eaac83fd1166329c39e8d1b159e23848dbcc810baa319a485d5591215435e490884124b506de04081b71ce619221fecc89193a4fe464b42578d120f8c3b983fd1916324c6508c9d1d121c7c3d78be9289a54f412b954087fb0b541718083037e1a2432583e30ee60ff436986f5111a5564a6888e1236e55e21fec2d505c61a2432583e30ee61abc34381950322484ca9f953d1dda0d8c3d7888d02b224ec1fe90d6a42753944708acd158e3ff46b495710e7a543447c490b9bae36844709228920b1dcca629567120a552c90984652aca119c48594bb2b8e01f455295d10f3e0c4442787d10522490c45e94b711861b4c91b859a9217242ca2b935d852224243e85213aace2414aa594c50ee6484c9ae81bf2b8e558c3d284632776572aab1d35d037e559c482954b2b8e484ca6287732b621f3c2988013154a5764ae8535daace2414aa58749298a1dcc4098d1d0c7e558c55f807d007600fcad891f1097a46ac2e395c8a427242c20783fb0816559c482954b0e9253144098d1d0c7e01f455e8abb2b6247c43d491ab14d20dc4a124a93a76246fa482ccdf120a576cab294bb2ad6571cab394c50ee6484c25e84bf08c229dc03e8ab315724eec56086d315261eac9ae4a93807601f48d588b3116a17741b18a932782055c8df81e106fa02429ddd5c700fa22ac20a94b72889484e9068647077a1f52482d5db2aca52ecab595c72ace5314225840b07f6241448686c30d8e1acc9c98091199a1f3c90684bd11e229dc38e928707c61dcc70795d7156a1eac3d8801b14d21fac9dd873d237e2a0c9e0895d2425577e60b8be5185a3dd45ff54f3a9e6326a909d213152557761b888b4abb7559c72083b70fa9574600795d0abb31e7c42755d78026003c3b99516abab12f42cd55d39912327cabbd5771939574603e8ab5116617642f5946d0d5e4a1aae7d5852b9b3c8417855cb956a2afcae4d3c91581567668e959d0c7d571e007852927d1571664f95c3ab3222d2ae0d535116535666488c4317ce31945e58725105a11ec0218d58ab7f327c6238c0514ea2f3aad4d5270aba56a2adecc93183644845f455bb992a)) (q (ReplayFast.packedGroup 6 0x32245f0966b185159de008955f219e0b4c44656758022092caaf567397b6308c6308f5b181959c66178e0307d23062aaad555193d59be0b986b50c8159b656d8f1f1d5159a66158c3f17c6318460a847b06da59a2af7d5451942326c5f58c33192a568caf7555faabe0042b35c3871169542e359950aac6f3c7403e94fd8f9e588442754f591aa41bc56692979e3e33d20dad6371831043e0da810ea15f020c8574fe9a52e53b47f494f529f9599e03d807d00f252d2ad6cc8b19322fa46188c1b2b13208c7bc5207856e599a88fce791e3e56b488f879b1d52481ca748c62a40f3c7c73c92072b1208f423d8bdaab4f569c62c4f8d9f1a3ecab34c3e91f3d599e4628338a68f31046318bff1792176c9a356659e460d4ab31cbd11e5a2fb27bfd62116163dfaac4cc3f2b0a2f5a88bd117186e56246245629ac52319ab30cea91921597e2ae85a90b09597645a965b91564ae2b2ccbdb27922f62b2bc6af0c7d533644184308057145c0155261a99a49842ee8c36acab18449e05653aa6a22cc6488c4318aa3194416872527e159463ee8862a657326c64f8beb26563072b27c8b52c9b0df4b25cc232c934f2461051d5a3aa2ffa0dac1bd0369591e1568200ac8b537464f41b5836a19028b8d17118b1590eae88aa4aac71ad43219563035a21cc43a8716ac83035ca344b0b89d22c2a14ac29529dd2c1e2748b06ac7f30141be8c32a16342c431f553d89d21ac431f54ef8fa2339ca9e884e962f30846188c27162e308a88fcc3f223e53bc252563d8c86191c3638e72ac77383461d5639809e0ed413d42a590ce0a9443054d1a9a2319462a85d117955346a688c490bba2ef2999c6c901024ccc3218e731076558ab1bcc091f363032b1ac83b121d58ce88d8af4a40f30246088c0d0a8a481ab18d41b19a558be23d92bcac5b39546045207a40e3022b15d101172d58a662e865d1891589e73995af0d8e243a10ad4710429589612080f3172101860e68060ac47313caecd5d918ad58863e782dd0fa9587e1b58383176d587610c827aa96b003ca5a4f8f991a1c747c754b59c1e0044a5a9474ac37304c5fd836b065958666338c57180636d45e6561784320802b0ad37102aa0ea40f2561380fe213a0b8c17100f157a62258e410c7e1accaf456119826286460b55e5943230b2a5ed5832979576650c8c52ab971cf4a6955af8a5639caabcc6b50d620042147c28f0fa9558e0b381712ac6490aab8cf792725558e8af8078aac3319c72a8c4496b32d643b654cd977e17645dd53ef98fe2f2c2f18c54a57332acac18beca4b7311c64f9161a78a320a5a4c159169245840aa509d991a32546509571199e3cc25c2c4bd09721c42482c30511191bde36386c924b50ef6359891f0e220d76336846c86af3ff485b88b31921095e3b9890504ae0d5c00b8445077a06dc1ae846308ca1e7c3d388a511421bdc5c24eef98822f946318c172a4e3bbc5e45091904620b4647490daa823e34abc46f780a2229432583e30ee60ee49d883cf0c92428caa288c31146231434486f7022a055c95c88e5159a2b1c78f8d692a8223ec4864b858c960f8c33b92432a8a05b433886492b761a2447d8adb15b23c7c6d095e486bb0d5c1de844504ae2414225835d0ce6228445283e327624fbc1dc86890c910d761ab83bd036e111412b8905089611bc3d587b10ee62e1489c864b07c622941e7835c94831ac4299435daaa25514aac94e52426242c54395bc86af095c482835506ae0d743a491f100ce2284aff435d86ae241412b835508961dcc258846d08d619b433a85950ce6019c25f84b90f6257fc1f1840d07f6103c84881e5213a003c94380091c1e02448d6801b14ee4dc43f5871d0e7a53349c54357920a095c1ab874923e2019c0db88a1114a0d741e18414921b311c64d8c1d18d232545f5872508f6207418a8a4086bb095c48283570e9247c445085950cda5584b084357920a095c1aa864b08961dcc236846b0cda19cc3d893b111425514a72955907c6242c56c8357115655349098ca086af551490994fa86ab1e7c3d5846a84af2414af5835504ae11941de81b7088a24143b9890d21462e141ab835d1159530e9d895488f2b31546488c43192e319464e85cd2b950d7635794c286af111422181b708c611948518671002e192c1f1844b080e22ac9d880131092569407086b106ae0d7429995630a6a1c0c38481532b5e55cca688c3518a61e5462455afaa8a2394ad74b85970a530a486c355077a06dc2228905121a5764a61490d84ae24141aa84652145095e1aa83bd121a095ca5bc4610f650ef622287d52a9633341de8649037e52da12bc9052bd60d540db890508de12fc25e956f088a112c12b94c287fb3224648871f07f955eeaac9511189e317c9e48c88aa231cf468d8dd7159e2aa44318c991e62323a12bc257170b10343638012921b0d542228905170a019cabb8b85120a57f448654d998260dac5fd490d920a2e141aa8445088619b433981b7121a006400b87732a225364a6155119276544420a490d881a24340098523298555de14887d4970b2e14af58904970b0d542228b8529870ee43244e4d8a66004a5c2c355088a110cab7890d120a11bc25f84bd089606fc12b954b199a20f40094257837e0f8c3b995452af6095c009490d881a103c00986c71082) (ReplayFast.packedGroup 6 0x118c23292431ab254d43b995e69ab3210cb29414f91f6569c7649684821f043c14a8445077a1a2422587731fce0a5422283bd021e2124323816d23a2095c3b9846308ca1eeca83924300260bf414582e52762511c11982492d21043e14a8445077a4744323814f021d220660c83e9185d0d7e6148e211825053e0b682570776053c9d88773089622044398257288e569449d95f72cda1ac4009835984920b920a7c88110e6006400b844b0ee6118c23287a32a0e4ec4a23801301c224ec17286af049a0d641af814f29a23564adf5503aafa22ca2e1c5e51875148e2ae8e5482771764611410fa7620a54222864723a20ef42e1844b0ee604ec0878295088a191c8e883bd0b8605b43b987b90a461b4c2259447115659b2291c13f0612490a09fc5230a622232087c295088a191c8e883bd0b86112c3b986b10d5e004c087813b8f5e511ca89410f852a11141de864702da006400b825708961dcc3dc9503283e569408794472cd9043e181877304920b9443a88b506c60d8413d810f027604fc38d566dad1e5692ad3cc2b1c423052a81c28b2485170eaa2816d0d12005c12b844b0ee6118c23287a300a2490ca83801305160bfc9d883c301c2569cac786d32586223445585bd0b86054440d95032bee23dc6008be7185e3dd460c55a7aa8a1abc45695a72666327ab35d3c918b1569e02886892b4e206c44682e52b261bfc1ac835f02ae53446acd5f71ab1569eafb88f71922310c632953395b654063928f1f1c190ef68e88b0b2c42004a1aad5b32b4d0a561de829506aa18fc321959d28ae39cc1dd82b70106540423587b129cd0d5614a914f0c8e05b4a158354a4534b2c7064355877a22841de8295229e191c1aa83bb0d12112c3b9966b2a663f9eaa294e51fce424447b8adb15b23ff46d08f4f245154ce34487730e921e9c3d288a50402228c119944721694f3eaa29532a16b5514a7595ef21223e5cb36966886ab22848a793e9155e2ae446a8689279e55148a793e90d12112c3b98aaf1572006c55987dd06aa42d4b3bcd1b29ff2b3c81e4355a7d22acc3b987a706a94f3e3d693e90ee62abc559835594d22294a7f8aba852b0ef49e78d1d0c7e190ca2b817307760adc450835509d20a541aa84e900f6213c3e853cf99be4f3cb3b8257276218f4720920d288e12f42cd969583264ab2b3bc257077a4ec43d293cf2b6218f41df94470522230c95681931a8159ae1aa83bc970b0f1492143bd970a0ef49d882570ee63a269e7863d2cfa0efc14882972486064c01e8e892b8d58664598ab4a9df064c0584e89837a02c265bc6c902ea2c6cae34b85877a4ec431f864328ae13a45c2960f052205cc68e83c3056e53bc0b993ab002246ac8df88a9003632dc6644b85a7620ef4a2b864302e618fc27482570ee634741e182b7170a437c8678010970b57dc55a43bd970a0ef48a7864702da50aa5c2ce892c1e2e127f3cc8d192a4ffc6504b85970a4ec41de877308963f9ca89d66b2bee32449ff8c9c9fcf453ca228646877b3a241de8b8527621dcc235863f28ae1ebc26883cf0786544cafb8c91193a3f9c64454bdaaa653ec9ff96189f2715745c44e89a7622e147c983bd297a453c323816d0ee650ac344844b2a8a3a247a78acd158e3ff46b490bb29eb424447b54bd8f6a1dcca2b828d079e0f0cae99617048e4c46a5e88b4877b3e4c5c282572c7a05cca7a83bd0f5e483466d801110860a4c122830305c90ef6a7a8f93170a4ec43b987b9097a12e445393111d860ef4b1e816d0dee210c48283e12ca70bfc480888c920b210c4908904a623515c15b9310a9eb3e4c5c293b10ee61ed4b1e817329ea1b1c008824502da490c10c9646ab4b324464e93ff191153d6a2b88a90432591c11983cf078652f445a94f4807b2ad454f803d11692e1666f8b84aa075a5464f4b858e923e4c5c287a326221e849d887732b4a453c32391d127220acc1e19653115a59d429185310d62540ab29d6570d82563c49d9676aa0f1a2436086b12a6a594ca835695980a316492c8bceab4b55140f5863f28ae1344739829d2c8e020c2838233049e0f0c45595f716ce2e9c6488c9f185e569439283ed07d63aa44168071150e274c54c82890f8d4cce6238c690bb2541a988d33326221b1c35989012a5b563cb3b53118c7e515c739828d010654b25c2cf930e924ec4b4a8b8526220f3ca2b86b10d5e1ad4b3a88ac970b1d245c287a928965a4ea2b914f2722191aa25c7732c8e08cca259692abf730541f48c2a970b1d243b987bb08ce2e148a7864702da490c1e195fa970b1eec25f84bd002a112c3b9863f0c8639cc0b680832486591c127835f078622ac1ac89392a562e14a6895e6ad2b3e4c9d8963d02da22a43a487732486591c11983cf2d270f0cb48d4f52d1f4ae445a54f59922325ca7a8c9c9f2756748a793e9156a095c9d88a9f1f2600f601d803d06c60dac1b08abaad1b05cc1df568b879e515ab44d37f24855a1e1c08b54ac3332445fe935b18293dbe8488f6ea0df2fac6238c69183a30cc20e8bce9e7310a479c96189983326c5f58c1d062a33027d5c8d50fba3eac8374e63862a398ab42d417182d5a0e60f8e8518115a0654c87c2acff58b4606544582da5112b3ec299077d554e6098c2907d2554ab3dcc290fc630aab3cc8b319394ffe9ff90b6acd7))) (q (q (ReplayFast.packedGroup 6 0x123440d8ca7194256f4790960e994f23945638d692bee571444088f894832f6411e8c0a8ab33bd464a448d8c9205cc2468559210e004a45dc03d0f4256c408788c908d219240c592432aee1e8c325844b0ee656eca2388bb1036290463290eb194d29065208a871ae257dcab58c54994f22d46324a4194823d5c62193c918692906ab68c909177551401e810f119219240c58687248605cc221864b04ae1dcc246855900260a2c172823311ca2b3478f95f72cc2327a2acc5511481123644182ff1c9900f624688a10079123601e88c9021e123425888a30cda22ec33980670c96095c22587732762546c42494e52a8a3fa4952909d121612e423087b102ea18ec0b98ad92cce14cca7a828d296a53dc1258fb8891b00f4087866d117619cc03388c90c96095c3b987490f4e1e9423285591fd622944249545254a05d431d817311461234a768ca70a6601eca23955f046657bc85a88e5212253c456692972cd1329e424848d0a6651d4008928728da424400d8aa5155e1c9491448bb807a2324087879f11461eac3d6920d0cda19cc2ca86750b1e192c22587730c9222ec02888a502e602bca2381e502a24ec4a9095532ce653eca8f95a7159a1a547988c7a917700f43cf87ab241a043cabb8066897f1c74706403d821e19b4339864b04ae112c3b9803d1176229c25f93b12a36511c4549604897f00f408788bb097e11140338461114e19b4a9a867308961dccabb90d690ff2104487887f0a6512fe01e82571152043c2c788bb114e19cc33680670b2a19d4225877308d64ea425f84b902ea18ec0b980af2aee329c0f2815116c2435e45995a4994f241486b9237235522ee01e810f0cda19cc32582570ee6119c45395351176546cb0648bb821e19cc23293b108ce19b412b803d0b1e229ca9a874900ce165433a864b0ee61e8c45493a900a202bc0ba863b02e655dca2381e502a251dc653828d040208cc45d8c9d18ca310c5f38c9118322f2c23d8fb101de50545634ca794d22ad48948a9e807b043c336867300ce163c464864b04ae112c3b9803d289612c43d987b509721184a8d884929ca55149528ca702ea18ec0b985c72cce14cc004828d048a585aa25c03d021e19b433980670b1e232432582570ee61d24233846527623faca2592a502ea5a5ca604febacda55da01ec10f0ce6019c325844b0ee600f47f588ab297a1114abb944727624274b2e9670ad3330fc2f58c7aac1f30c46498e85183554b63f18c28a97b00f40878feb115619cc033864b04ae112c3b993b12c1e4ea431d9577213a511ca5e4feb807a043c336867300ce163c46482570e921e8c23288ab1fd619240ba81732d2e0a341009447049e24ec041952cad2f00fc01d85c69fd718ec9d4403d821e19cc01e866d00ce192c22587732d2e1184a9a96991fd64272b4cc4452aed5a5ea23810f0ce600f412b844b0ee64ec4b0795132a37019c1489696807b043c33686730c96095c3b984670f4654d49d8803d288e5a5caa2967911ca2b3478f95f7193e3194621951b19215a5e03387d52cdb18ec952403d88ca019c3b9828d275205d401e55878f3e561aa75cbe5182e08f4a755653a88e24f2945cf5708f64a2aaf4c2910fa5579e9528066ab9731047e38c52a27f210c89f55bfa5362b327f5c8b31fd556eeaba8c9cab430a440335551851a0efa464c10f04ae0a5631c93a8821f0a5400c8445021e0ef4aa888c92b39556e30b93c0aaa322f44785381a9ca56fa88fc6b10d6a004a464c10f11422322749d5a118552326a238e93052a11148e888c9077a043c88f808311461b4a88fc44523a21a2400986c12702447caa887b108dd5546344844523a2004c3609381223e112c3b9955aa23f1e9c452911ea703112c3b9846508c23fa288fc44b0ee6447cadd87a52aa1447eaa2844b0ee653d456d8ad91ffa3c7c6d095bd223e5564a7295cb14f5447e3b9844b08c6445c88f4e93852a11141de8257021e2284aa286af11921a2422587731d264e043d887a72ab253941aa94f515b656fe7fe8f1f0e7a54729c0c44523a21ac400988a10c8e05b49c0555b914a5544aad95532b5a2864b42538180322294424824d24863f9e1458fb985660b92749c44b0ee611947f348c9821e3a4c087879f0f5611bc14a810f088a4744450864702da0ef47dc87ad0f561e7c2258773114a490c9c086170bfa2324a9086d3027e0c2cadf5381852a111408788a511420ef43d687ab0f3e112c3b988a3288e56fc650952127824e02adfc7ad0f561e7c34487732762569ea8a94fb2a3e2b6cacbc8f7105a569a7dcc10f126223c47dc558fab1a30dc2f38bbeab1b17342e88bba9f730a5435a86b10026043c222864702da095c45096210f3e1abc3d687ab0d121dccac686ff08de5514498844b114a490c17f888d1036511c0f1965529f6565ca8f8fb8ab1b1114323816d0d6a1ac400989310f3e5634ab788c30e35563649887ad0032183c452871b248609344418875210d043e14a810f0032204cace5449a8921c4aa83cc91188631546328725105a3562a5bcc350bd63132670cc0b19c22ef26acc47b0b9a5632087c295088a191c0b6942b052a11141de864702da47443b9810f0d8e1b0c35980132b1e3564a8394b72bd1541e14a84450c8e05b408786b323a21b1c009958f1086594c9214d598896) (ReplayFast.packedGroup 6 0x3aa25c03d27fa01f403d884f0fa20a4486b53fd89d611243e7852f29f92cc678e8299040213a43e882e1109d127659882572a8a327c650856f192a326c40e87252b4652543b98a8715521d9c43088b5116612741c08c470f522faa6f9cdf311f12cc69d88b30a657019c2cf531191ca10a2598cb310f52095c8489545007a1dcc9fe932b07c623e456c8da115324c4464b8c9d19221c943ee8fb3261a1f02988c8b326225056a2b80672bae170a9fed5450d1253d456d8add1e3e2ab4a0a88b327fa17242cb8755044e019aa0acc43192e327464885211ffe31943578c7ea7fb551434494f515b622cc78f84392b961abca97964f2afa3772995d32b27224cce9d48642a6572cc401e9311844e1d52986c64b09a218fa91ec1751a3a4a94909c0672bae428a598c77304ae48f459892132bf148f691e82b703fa0efc94bc189248504be4e8812ea4b7575c8944cd799ae01f291ec03d0ea9484e1f183f52b9d44a638b84c10e292cc6afb83f52a91095e12b8feb14d61e8c01e9213166245840b981bf2cfa4ec48a687549663484c12b87a3007a1dcc8948feb14d62cc467787d50c7a48a40df83bea453004400791bf1afe29a2909c03d242542d60dd90b4a4271d5415b9457056e44e28b0c00f235544a63aa822b0796490a86bd13928ad42d60ca80b0a13b575ca2b448b94d633bc3e8848b0b8e41aca4f4feb907e4c327f4c1732146190a535c4e9107a1f3a12bca6b0f42311c64f82570ee64ccc64f86af22c129ae12b86892a8a1e8401e877314d63fac7f49087ab6e22ca7f5cc43192231944168f0f1ead3fa64598fe78b9232bc7eac66d0b2d3ce679c95069f7317347ea4f399166596445a957d07022fca535c2570d1255143d087a3007a1dcc3578a6b1f72522c5b688b31e713ee63b987a30f42551412b86890d5e10e479c4a6b94d63ce65f38c91289a08f4777c8ab183110e62e188b284af1e843b982570872496a2b7d3b1180910e612b87a1087215ba464c5970b3e0364312456faa6a1dccb3c856f188632446328c7f105a54cc75a456f8ee6570221cd3b10f42232445585a304ae15c4aa287a30ee6189c7778b67174e2f9c6218c91180231fc60c872506ce0c5411e9121289a2a1c5468a8f0d321a6c5198d5713ea40341a580a507de25ec4c9856f01f210e42f692629ddf22ac3d196089cdb25dc4ea82fa9c9b0adc03348c9a88e2322660c4e500f9329e15b924295af139400945c3a96e17842e14a6b91565522464c03d1192428c12bd44704ad181630281e1289123263aa864302da242c1fe425784ae00f4321816d11921d54485c22b2485232612b864302da00f41fe875490ff2fa464e8c3110930e1ca1244b197ce32446178c0118323dd417843fd856e0f8212bc03d0ce2490c15b8754829f1e6c648410f802605cc3244097988e320c9bb8c9a807b043caf58097114200f4087814f012e561c236956f1c8212c4464864b04ae112c3b98e6d0c9219c40b992432aee2124299801305162124aac954529ca42744859091150e2aa43b4823305ca0b9ca888863190d025e12b810f007a053c23688c91cda12c404b88a70ce2490c72086490c96112c3b981732aee21fca2393b1115256ec98883fd11aa324243fc87f123e004c25ec843121d025e087803d029e2324736867124863904325844b0ee655dca729545012e12f4ae995592aea427453d921321222b3445a957b1ffa106439e9447185112f6a23803d021e053c23787af1c8223247368671248655dc22587732762544a04bc10f007a053c72088c91cda19c4921957708de12f4ab784b108961dcc45585c7012e574c45a83c9288e4ae204bc649012e1dcca5787af2aaa530cb384795918622f49fe47498d26348a343cbdb18c2303411e9528891b2394add414f829e228408795eb029e123401e810f04ae1dcc34387a9114e4ec43ca90a30ce23fac9214687829e123401e88c9021e192c3b995b10c92062c9219577114e4ec4a2394c92c16593445a960a829f12343a4803d1192043c12b844b029e1e9c3d291f12b62110c4528649031605cc921957727620f3c34346aba2e241ba343c18b24861dcc34388a3015e511c35548bb992a30148b88cc08d57212400c824d002e038435585331fce004a355c0510c9614d4381870902a23bbc3558c571e72563463346abaa8a23945668acf158e3c7c5568d691d2657bc84888f910c20fa43ee8c14829f043caf5810f2272095c087848d029e3fac9d887a9007a192c3b986ab0f2b56eca2395f72be11aaeaa287a90ee622aca91932b2122511c653414f807a043c246864b08961dccad895772762511c0a787952c9e53220a7c257021e232401e80650d0e56c4234848d2aee4a940b9944708864ec436b864b0c4e168c45587bb0ee61aac0a790912b891aae64e8c571932311495c85e515ad053eaa288490ee623945678ac7155a35a4ae2814f11f25a14355801305160bf417282332d211aae91e88f90356141c299853510ce218435592390fba29ac5af8952891b00f4464810f04ae1e7c3d187a1091a56c42348019088622a49d4887f049a062c0b980132486210c17f9086891b00f4464810f0f4256c4324818b24864ec41e7803d021e1e84ad888c908d219240c58687248655dcaa2844300321e8c32582570ee622ec455824d288e)) (q (ReplayFast.packedGroup 6 0xf146008211193a30bcaea9227091952060b681770fb21c745d38b6716421dcc34494c918aa496c63f86990d3647bcb4f969d159a33dc78f95ef19a5496e0c7925a83f328dcb50413f99be59c45f3825719121ee43b98c9d027e00ae8cd81f92902105c8cd8689192220b438e930d150e448401554818ee6466c3448c91105a30bc7bc8c19261a2a1c455814f29ba11c4a40519b992233ae41695b683f3315412b8c89193a2f9c3b981f916422d9c5d38be719223154675871d1f8a00ae6488ba716ce2a1c56c802b029d33ae3f188d30e3a44845438dd71b42126c85b95c71e62114c3338af683f3095c6448c9d19221f8c0fc831facee34520fcc257191232444168f7918321dcc313919b191232444168f79193a57544698ba716ce1a9c354855d063e0fac66989d128660a2490781f9233e2a1a18fcc91105a32744698c890e3a2e9c5b3953f05e2116c56d8ad91e3e277454c8ea92952483c18f8cd2827f511c12b87b92ce24ec45f38c89180208446758c9d007a489cb5496af11565ac4857813f0da606fc0b992a500ce0f840c9859e827f24ec274883d0a9e04fc3e982a92a095ac6b58923d290a20f441f96b3a2c205cc95294c8a90b437ca428ab4ad631024203916109d220f4afa87d2ad5f00f47ea56ad82ea48f46d783bf0d8a0a5c007563199a6152457f86ea99d74ec412b96712c62511c12b967117ce32246008211193a1dcc61792272baa5aa4455848d98aa3274469871d174e2d9c5908c650aba1234469871d19d62b6c70296aa99d7278c9cd928513ba0ccc229831919d558c65f38c89288e31546008211193a234c38e8ba716ce2c843b98c2f244e5aa44558c650d4e1aa42ae9631091b1994ae38ccf091958c6aea821111a61c74b5589e31e3e4e6c4ee83332bde114c18c80c32c615aae4698acd238e3b861f58ee0ad5330bc5d38b67164230644408a1f13c6471ab53c83709021d9ab4ec5c50fee5a72b52c3f707f24582b51c409080e4582b50ccd30a92071c375569f8fea571cb4ecccf23dd57562e28ccf2c094cae033932b01b65752b4dc18f0e3559c63b994472ce15a462f78b72ace34ec4afb566d83060ccab34c84b0b3559860339456acb3022c0468422a35b003c8d6564f8a161d9ab26c6e90dce2bfc4bb8a350a92116c27e873cac870acc15f560f946a1522b06cc3128be300ab05d3b117dd58269d88c02ac0b1fdc81e55f991563042af8c8d30d321a6c669901919ed57be11d88391fc1573e046808b08493f563068fd49e7b1dcc2258f3d0079572ea2f8c2a9dc33c0c77055c788b61fd439e55bb8a264ceaadbc8d91fae23da18fca2913a20c7aad3c93703c2386aac3caff08411f960d6818503c5137e2a986010e210c7e18f800309be1f043e387e5253d55f63369396805752a401582f0a8bb2feca2e8c4eaaf71dccafb530d95323684798930d1a5152066c485530c1a19b49cb944910f206b40c2803d03c6131c0a18598896352045de85f11869095e258944104ad55b635a8642aad72a7456e5555901219bc49588f0aa8f185466240fd81fa00eaa99c5c9194633145b0552f8e4e1d9aa90c50d0a2e2aac78f879a8317062c32454f7916622d42e495210bd61794a7b85970cda2fe41b58c10aa432fc41b58c08a9ef2fcc1b58c0aa657036c99552f592a628e47f341a1835206840994fe7895612b427c854a8e8f19b4b2a45418e8e00f2258c77304ae1f643a384b129ee4aac9d89521288e15043d495f7192e327c64e8be725ea30ba2a0d447115605dc3ec81971fce2c845b38ba7192e327c64e8c4318ca30bc41188d3207a4bcc5678ac705e60bb45568d6910c24da497e85409fcf4ec47f39523ac7e22d27f3c9391fce46d66018c31284232627f3c7d911a6548c34488e3158e35a445988f72afa3f9c8da552382da1904274818f06221c5cae0552184ae12c43ec9521192e327c64e8823288e327c46988811e8d54863b994472d1d546e3449456aa27544499088d3183630c44119372aa2323ec47b88232d09541e56d8ad91e3e36844718428a9ef095c2588f3985762052258c2570e8e1ff43d187a1101634bca23877329864ec434484b1115644e40c9859f1e72327cb1f95b3116d12c625895f71103220464f54c980ce190a258d5472bee12c2a61c16d032e190aa60c4ef27d152f60b683e0a453571c68e4645a76200f43aa92290f46095c0fe82b70c8a24841fe816d12060efaa3ec31517e258bc5e84645845a00540fe947d081a102c1fd83b923560afc32288410a3e2232a3ec1fb077e05b40b983fd297a0044363947ca97b210c18282e4a357103420791aa9983330466d51aba72646acaed91aca96f27bc9c4549f8aba1072a4acc4508f6319aa3ec841121d48a601e875528fa0adc914547d856e575aa25d5eb11e1435e26887c6a16b1024a3e425799be095a744c23d22420c5468f9306893b0efc17281730021095e01e877304ae1274a2590d7216a2c1ca4a93b11d115256aa581bf22c1512e78e8299166213a43e882212486213c0b6954b2cf942d69fe90b51569435e9d890d6a453019c85150d7893a095c3b990d7160e53f431b84eb1d12552c0df95c7002248a43d496429d132c1ca7e84eb0c6e3a2286bc03d04ae12743aa90b52896088486b50b582ea48f468e86492bfe552c2749243216a) (q (ReplayFast.packedGroup 6 0x1c740438adb1e3e3ff479e8ecd09c65ab455a93630cd1138e09f8c9d11a6021c56c8da11f76138c41e883f2aca4582271c02b04ae0c7c09f8c9d11a6021c56c8da10ee6322438e8adb1e3e3ff479e8ecd1f7604843d78c431e862ad40ba8d1d274236bcae885552d4a0c0c9b0959e810f048409f8c9d11a60c7c097802b0f5e095c47b88fb10360f8c3348175247a5ab495290af00ce48a427181bd010e18942cb4669a1be521455a8801210613ac03391da84f30f8c1b0412180561ebc09f8c4304ae0c7c3788c6508f619b4a9e8773025e32744698c890e3a3bf45d38b2109c64ec40908adb1ab63c7c6fa8e0d1d9a08cc40d8e0323fa16e40728d2318325a8c86f859706c22ad413c923d27d240943e595928243300423d866d0dae3274469871d1dfa2e9c5b3825310a623dc47d881b1072165c2e48611288e2f2c617888106f60fb44b8895300e2298451c89db0cd227fc50e8a4b1fce39542dc8121023622749db87f7260919a636b8c9d11a615c43138dd71b424e54472903d0cd21f640bb96b124860c24ac946f18cda595c9068e74827f04fc01587af0ee61bc49d888b3116a17aca9a8bf906d657e2a0ad3c519014d8eb3e886b02e612327a1c2991a5643343e884e900ca1f64b308d3b0d8a080c03b955e9d9b13ac7668ef182da19d432346f1863e095c378802a9ceb19b42fc85969c0717242cb46f18f5e19b427187731de116b60478089171e11ec25644e3807a48348ed9082827f00ac9d887af0ee622d45f8837d027d0c7e3de812f04ae00ac3d787730c4e0c7c5908b67174e32246218c9d18aa1c744698efd276230042718a4b15b223dc47d881b07c6315464e8c430b5a31fc2ef86f10a461f6463296ad290916b61f18c55188616b42918c652d5a1abc73a94848b5b0f8c2e485e70b9a2f2c63288ab2d5a1abc440948510f652ba271c4590e3a375c6d08d3d2b8e4a0c781820b12d625bc513913d09c628cc18c894b08ea25fa18fc25700564ec418f448ba72a226422a431f8f5e1dcc237831e829f0c9c2c4413fa88e307a097c25700561ebc3b98627025e32246218c9d027e16b462a848b1802234c6488bad105a2e9c5b38fc5150e2b640a78ea911f2145c16581ab00e2274c7014bad975a333c9414e03a53e50ca245c689091516b6648882d191232743f18ba716ce11643788f431c0642dcaca8517035629e44c08d4305963aa209fc12f04ae322438e802b027e50546008c9d11a62e9c5b38b210d121ebc3b9966110020c2401e96b118320f0c15b8315185e2204ac191c72b02278c4f789dd0b5a0cb49c48c65016608cc9b19638a82b1a24245813e9d2f19843fa8a7a89170f24b30413f825e315464e802b0f5e310c12b8c89174e2d9c59086890ee64ec4600848b18fe04fc73ac87910f6231e4009135210504fe09f909c8917116438e86990d36177cb4f865d0de2122c3fb8acd1ffa400473a448b91a61c749418f0312d625dc41c848b150e2b64302cfe1059623e2245c4591bae35c473a413f980200ac3d78c4304ae322422c88d30e3a2e9c5b38b210ee60a74148813f11ca2b347fe9001272a34f4105848b092f16342c280c31d2d122e62185c90b9a122c632413fa656192c32e8d1d18fe2ad48af848d10e621d40b9871703624a92097c68904ae00ac3d78773285204bc61e88b3116a17642f585f118be31e409f8bc4825f50a4344802b0f5e1dcc0978c45116622d42ec85eb0be2319c6408bcd027f19b430287472cb504bea14813f2a8a00ac3d78773116604bc3449414825f095ca72868900561ebc097803d08d63cf43ec80191a362b3c53d864b2b3904be3b988b511660a7434487af0ee60f24a818fc5150e2b64a828f31159a2b3c7fe8a9d216e1f8c4168ea90f360bc446387c3092e4a7c5c3812eaa0b17243258596aa0730fc5fe96990bb217c41be866d18c22f1c3028c2a946f28dc61e54298d1200ac3d78773285221e443d88b30b92170c38882bb2bad50a601587af0ee600f4a14868900561ebc3b99415116553de6228fc718ad50a61e4831e891b29ac2464ecd89d6112476690ca887313ac59a413f8d1200ac3d78773027e21e443d88012106598421c9135abae063c38b413f8d12095c01587af0ee604fc61e9135285253769e28c78a8534cac33695631a3a54f42468a76a26b095c09f802b0f5e30f43b98a379f8e313a406c195248504fe01587af0ee628dc09f86892cc20f2414891352c2e511c40651358d1259841e48309265653740ba923d0c920f0c15b84e91276155444693bb285244d420480cf04a258e2a6ecab7278a2a9209fc68926561dcc3368d892a7a3474a2b81730792123454f83c3027d520655f865d156d44d691e9135001d4cae2758a6b1fd6043a95cc81b214d496e0b68648946f00f401587af0ee64ec418fd447063d203612392b91f9512367f58010863f0c7c610949917e50c7ea8188ab29ed04fea4c8abc805700ac09f880d0cee21e49ce402bace2327412b8be719121ee43b9802b2ce2327409f88790fb22f9c12b8c890f72214c4009083091a4cac18f8c00891b095c3dc8c8917ce3274a40817711a61f6438e8ba716ce2c84249877318aa123463f91ef0cba5a7cb4e8acd158e2b4467b8f1f1ad23ed451b95ef1c0a58c2246c2570f7232245f38c9d29021dcc92d86af2762) (ReplayFast.packedGroup 6 0x31fca428c9111aa1f8c7e2899b14962a1c4818c551946157432e93e11aaa3b5c566831b063a0d5c85b845307ca0f9c66a4903970a31fc6178c1912060c546008a372a662324aa3859f0f5e2f2c78a80b32451240e5c28c9118fe30bc60c8c9d19121dcc48191f90b3e2324a99954701661ebc5e58f1517ce0734077823d13d600a2481c71d0ee6192c4818f31090220bc9fa8acc92071f8c46a8c2f18321c745d38b210ee6192c7f98a371e623b5c1f38c01159a159c2b48d0f2b0627bc78f8b58827f2e14617802b1152306464e8c890e3a0f8c206840f22c2210448188a718ca4a1c62a855d0316324409f831d216e192ca5d50b78fc6306438e8ba716ce1dcc7988f37159a2b4c6218ffd200227bc78f895d0f5e571ca0190b717ce114c1b6823d041e1db41a885a9263504fe64887e311aa1dcc9448ed708b2192c32e8c43027e31fa0c5c4e927b6062c66e528798ca00ac206840f22c230640829287062a300451b94baa50f3244015840d081e458428383e3193a4a1c64451f9993a322464887e311aa3004ac195a5260a112c8fc410589d20412a81d3b11801240e481802aa50f52ec7f9c7e311aa1c743258f311dae2b34569856713c627bc4ae93b1185e30645d38b211802560c7f9938908420cb404d819d1a1d454638e890f22a220ec9438a86a9ef15a434b8d0ea7b7420c5355287a9ee32428a8c773121e206c4548e0d0ed23064621823d0f5e2f9a75ecc65174e2d9c590877304a61ebc621953508f63d5c2278e551bea16e441785691d7a3f4669189be970b2e1401593db1242229c3b98fd10d660fec4878875116617248a894d09fa300ac5c28773250d2e1601593db1242229c3b98b8518be3f44359957d280e30f27e8c77329b622ca5c2cb8500564f6c49081ad114e1dcc7e886b31b1255f41fd8173121e210c42091291c1e53dc5434fd180561dcc7e888b5276222a487454f7a61a206c4874fd18056229c3b987af2b812e1601593db1242229c5c2877318c23f44359957d280e30fa7e8c02b170a1dcc4538c611fa231eaa6ecc570b9e319aa50c5ad170d517607a8b90a50f4a1c45954358022004c53b5429abd650d29b1d3631879505631c95e6a7b74ec49ed540f8eda0d1c4c253db80561dcc454968ea74315a46875363989e148c62f51299036210c008800f002651b455284bf14ed04fe35991290c86061409f5287914e328a914c1cd00512e16a238b84a26b0ea42184b85970a2004841887b10f200ac91486b3226948a601588a70ee62b245c2908302da00ac41d880127621dcc33a966119ba191c3648cb709d6476c0489499237d476e20690df00f52e16a238b84898324142608596970b2e14015883b0ee64d8c45392290f5e476c1de92870d921acc65b848d2a2d476e41d866d00ce476c184888ca6c700ac48f8b850ee648a43d793630d8657029b1c83b250f4714b3051db94d615521dec4eb0779421eaf58ec2970b2e143d7802b0ee6229c8434b85a452476c5c25229a76255ea8edd603005546d607f803aa337035ca0750af9a222ab44138fe10582218a5ccc0bb1731426e0ce81d0a0730aec9214dc59b8a0bc27f3c71d1a762e6439e496992d2284a787c5ef0bd23132766ce6f0aae14943e741ff85b207fc128402b99be00aa73ac0d72489299653294212c9529965f986ada7922fd212bc557098d00aea23802a820b2cd4b30402b820a00ac64d82572ba630cc9d89421180906864b58cf714ca258c35680490341298e50c8c7c8cd7016c531866a820b511c0824e6987822ffa3d9c36b119912e614c8200820b00ac12b95d30f661ed43b984b91cd239d46438c29116a0d8c1c4837106fa2f146098bfb11664f6c06c804b020a536a73ace75193230c47878e75190230c43b988b3116a57742e485ef0baa0d8c60d8ecd179939d63b98a19185a31f473a8a190ee622cc45a909b2bba17242ea83631792305c766cab501b2012c08244b9805624e412b95d30f6639a425c87731d9a30a4a4c8bfa9d9b1dcc76691b49e8730c4787d42118053b3650c8c2d1ceb52645ff44b98c1a19b43a392450b2e036c25c928e9cd34ec401582572ba639a43b9945c9cd34ec401582572ba61dccaec8e750ee6095c0158e689ceb4f2455a4e69acba574a701c37d176937561e49242956b318c50c8c6694c302840634a378792019a378c615278100aea23802b193e4ec43b995228b871d046b78a1e8af70c5446c871d04220d9c8908121150d138e4fa8350863f27b41a541ad8ce62c0c4788dd51cd20624a50413f8aa644a438881ad0c36078a097c013250d04866eb8ddb0af628ca043c8d9207100ae66f8257025e021c0158c8923363272015c77304ae00ac3d7812f010e0484aa2831f027e5434787951c863f311463385d92cf104fe09f8f9b19d6318209fcceb187d0486043812f00561ebc12b877302421bc409f94dd187904fe3b982570de204fc4598ceb2d3104fea0a8c44824328dcaa294f702422b6445985c32ae61abc416930c824323dc41695731165021e09f812118fe1dcc01587af188604bc64e88d304ae322438e8efd174e2d9c590831f010e2b6c56c8ffd1ab63c7c6d08f3d272a3b347dd84e318ca54d490e93bd23fa20e42b49019250625bc4b5894b12ee07ac0cc8ab5245242bc68e44e38ee60c7c09f82571912))))) (q (q (q (ReplayFast.packedGroup 6 0x148a8edc84723b532de65b8d1c9ed70aec7b554898abe5222994c5d326513c262a98f08ad53105cb544a37924228dab6ac6730b2d56ee27995baab070c84ac15261915e498293ec08324f94cee279933aada711142765139857644e26c8c3a91b215b468ff845eaba3030c32f916e8dc3071c37095d0ad9f1a5c0e386e8ad9b20946694e6f87d620e447e4b598d2a021a476c7fd14d5124624888030e9e089c33b8b588923415c476861f0c7e39bc24856cb8b961574b4e8c7aad93549c64794f117115b1e5fc8bb517da03bc7c8510ba99e549c6318bc929e2442ab62c52709995b0e44890970aa941168228c489a3f347c3b756c18f0e2fa2b5fc42d05095af6b5e87870efe2f92b5ecc410f022f5a74fc5691d3d4ebe11193ae86a71d941a9521d90461dfc90e4e3781820da471b507f8c3e41fab5dc61d2d5d5ae611483a5275d5ade30e83a711a136d606085d12002278c6da917506655ad61018a1ead632edc5768b3316e60d948e389ef13ba018c9c451dd8ffa1d343a795b123b95abe1d788d0ad5b190c32495d72b62202c3a656a9ac620dbc5da56a5979e2bb45998b73178e5a748e356a1926218642a988d10e321c4486481dd2bae5a7e6988d2f056222427e0d00113de3f4c2268fc0ad3b1c944ee5175840645d28c4c5cd0aba1c748c4568f92621864468968f2191443e49a861d221d0d76383835d099d390631f86431c8202bc30c804b20961c3c26744919c821314223852709215a66238853509895a3e49885531c361c440a6905b06bb1334221835ca19324c42a987190e220644aeb81e3010201fc86496799122223c4008850a263157438e8a3313da2a1c68c9131181159c6077823d24d9584e1198dd72c260a0200ec37f0039597639d8330acb70c341418285283f07eca0f56398e3a27b44f889ef1466344456d85670ad25a9c6fa90171a1d46268c49130ac630d941b48bb8ac27080c69e4a63990231e45318c82ac0727748e355f986f603048f9d1f3238d579e3bc93fea263157438e89831a3611643bc84bf29621cf440d9130abb30b5c42855d1972216caae4cdfb1fb954fe38e877b2a7d56de38e84592b293d6e63c8c8317be309c63d8f5b1821567e3c38be09a8b351450f501f97f62f4480f8bee970b005c5c28648ab2b492c2c252df980a311c5f5917125bd564e22c8a44ab170d9c1bf8bb6965f2cbc9c455818012003ca95557fa3123832a42d485191955ee5928bab1932322c6228c670cd655ce64c88231941558e64388231919551e04096129d6f3adc5fd418b83162f32a9fc2110182351a12bc03f00fa095aa99d091103a3252a91c66d2a33183c2cb55058022562a6e4cdc90ecd1c363d288c5117a230c38695d70c7e491c38854cd9e521dba90ecf1f1ab631346248695243952ee22c8c468cd7157422c85cd097e565454387ef0fda19aaa42cc59188e1164abf5027a04e2382a1ac00f28692d2606c83a70c2e2d229facf2306a14eae79f8a8689c7138c529534192621eac3d68051075a078430e81570e324f340dd94cca6573f14543466b9ae219ac768531b88b25462335c66b0b114a5e634882d18c142eea728e0d150e34446eb8add11f2572422c90baa50f46f46025229987e20b462351f9aa1a32328d9cc51105a31628d5c5cf18a5456e339901c8cd7060c335515186ce300285ed189257942de077909986e60d3a843cf1f0edd3fce2c38b9981862e6276cc0f301764d0275ec65d1db1394e8ad8c6497430bb44138ba099c311742a18868970b14ac2774ae584522b925acc643056e4a5a4f5c71d17f524be297852b089201f2481c845213121e60ee871290e71c9c3948947172246cc2d9486b8e4a42f2334d3932bba0242322c1b10376055a0c5cc5718ce4e94601413f805604fc3d088791886240c64e818b0d121b0c3598efb13d6319463f95350cd23154291865d1922191452588d51ca5062e015813f120621e43d188a910e6062c435890310761ff45ac418b827e1e8443c8c430056229c632847b120622a460c8c9d0f462f9c0c58c910c8a1c9446a87d91a5e4af40b68a87125e190a5acd3ab26561f448b08299098128de4218403121d21e609f87a100561dcc48188790d861acc65788b293d700ac35986c312061e842a08645101634bc0338dcb0b3e035c3124873805621cc481c809210d21ae322886b1f5e46ac4874879827e1914a618d2e90e721e432244c1881e48f403c4343901634bc0b694c8840f2904670413f805650a45c2802b10e622a460c83c118020c545c2802b027e3bec43986691802417c015813f170a3bec20688731912327434486c30d660af43348c910ee61c747e28207282a2a1c52588a918321f8c46a8c65007a13042cf8c432a6a02cc23d93050b720d0c3b64873970a00ac09f8efb0cd20af436186b30d124ec4439420794de292c3f188d518fe319438e8ba716421dcc62a8ca30aba19749f08acb22ba16cc3748ed7159a310c051819d1ffa1ebc5c89403040e2f9a439cc2f193a322464887e311aa1dcc60088e32b4a2b347fe8d5b1e3e4a6c75e8be68cd33fac841816d16350d5e77d8843081a19a4a0a8cb6827f2e1464e8c89005604fc49083fb114e4544632413f970a00ac4548c19193a322438e8ba716ce2c843b98c2f027e229c76e923d22a221e448f8873007a) (ReplayFast.packedGroup 6 0x4b845668bc52002356c48e93630b66112c3d5854f0c3e11c426246e18b96197446986e1221a37c48c681a72e1e29c26d5c8a12e76142a287c8a1114a143c5f68bf517e62fe45f78c032e5a3012287c8a10a1e1b4c0dc81bd037e22940cc868910a636ac6338ca11902315c6188b2516d62eac645871d1c86306c44b9515263a59f432591d109d642a49528e51016136ae28588d31b5658a461188e5158e35a471090fa9b57234c429973b0aba36ac6148dc718f136ae2ae871d2e661b862ae88d30cba172c370918516862e0c8868df11d6a0b3c6d589f6ae77313c38e88a5184231345a58b8b160a302cb9483150f220fa495b8d370cc62b6c2b3856913c64412287c8a10a1e5c265fa8bf317f22fbc6018c05221a1e4476cc8a517d9143e450850f18ce32846408c571862322ca7c9739112e545476c8ef7914a306a76ccdad0b9615745d58b6b164a214c1f48365263a192c32d8d1d10262ae40f5962514022b6c73788fd106e3b64210970b038e277c77b562586ca27bc6ad933527120d34b1285b2a63b0d941f485cb0aba2b2cb848a7115b61b9cb678e6f11fa20dc4bb8a350a924c7451e8ce52e16000c9c657098aba40044f78d5b23164cd49c485b304825c22b9cc71d19422294721450f9142142c469850f2e722c245c78b4f2c52029662e8c2318be239438e8acd158e40044f78d691fba029487dc8a518190296469831507d20d9495b907d069a23e46e180a521f55ce628788a10a16234c2ae922b185231e4a6a8dc7a9a6172c6e388e5178a2b3456890011ab63ed448e93630b661b9c22587ab0c3e5a62915c55d10a61c74915973396222d5c5cb8c27256e59364528c10ac0723ec47b83e31036437a95bc8d3062a0fa41b29602a457234c32e86e116862e0c8868eb51b5641fe4528c069b5737c434a8acb0aba172c8c2871d062a4d244ee89850eb60fbc5388a792c991b8634a85cb0cba157446988e5159a2b1c56890011ab64a146b48fb51b56462c73786e70dc21ba2287c8a10a1631246279733114a312462686951842302cb9483e90c9655a468e88130fb252047f4848c8a17214c6198c8d0e3a5ce4b9a8c591906225c4e28bcf0cba538c8b88baf16de2ca4634836522de5744b9d8a71159a5b3c47492b70a161fd44b5869312ee09041f2938913da376c5d4832a8a1702cc38e8acb188e1b9c37484fd038648ac83f850f0a162fac3bd8fceae773164a718c830cba31a48b78baf16de40044f194df17320caab9ccc59190619748b888e5159a5cde4ee83152e6b229460e556991a655a2b99cc4d236631447eb8eb4a4b713a492d93daae630c5476b572fa1de021aadfd5bf11c542ee6248c21189e302c8d98c3507d21de485d4e4398ce320462b8c3118362c945b58bab29f20fa41b283151c855cb68868790ae5713ac14c8078ae5331246268c2118ae302c62c90ef0f215c9e30c87a511a15c9655a8c5eac23584460d5723ac463162b90c0f501e63352b8fc61d27995c7677088faae371e9c94e5719926218642a988d1274e4efaaf2d5e518515c5e3d68be8a79719746b88da127962472b8ac229275e5c4e142828105a60942b88ca8725795c3e6ad8f90ae1b2f54a998c06ae1733946f29335271216ccb84c23f17215c1e3378927100623c2b82c71d1132224c62f8c87187a17347df570387561ec446857018c321e94b7a56ff8a463112b7ecd510a4509c630c89310f5623442a98ded11221d3c00882b104e208b2b7dc063260d5abe3d696aeadf3234445283b0a583186496056f7809a4efab2dc3ab2cb55bd606f88d09bdb24c43d585531bd95b7e18196deade73bfc84756f18aaa223ab77c3ad0c3e4d32b76d3a5179d5bae5e78ed318395b8e00780132dc55ba630f804b0f62438436981bd0366412ab73c00f0026004455256e586f62edab71c011157d44161b28a1f065a082c88256e18ffa552a98ac9250f3e4c52b6fc7ad11115b762b3847f1ac55b6e18382271b215b6615b8750adaf19c495550938c36154c8494d3b92d625bc4a289b901760cb41988379042d197e061865f0b0d1fbe3f782131a7514562af851490e72264439522b804248aa57bc77b15ed566ea8a959aa5531ca4954547d809651f2aa6c8f32a992df63ed8b7cac2b0e1c5aa53d591b64f52946c927251938de18a8e36a68b022c9a2544d91b25132ac2c7a1262912fe3bc84beaa671e04ac246338abe18ca4bac31912e952e642995329ed744e47b5538d869a03d407994b8a2af4e348ab53518ef64d42370c08b0dc148ae880922a8cd71e2c3354ee191a63b8257bd38d15ed52c62e694b0a5af174c96b547d8c2a5852031c03500c52df646c8b7c965f0d945974da58ba6369212bc03904ad4b9644d947ca46717349194db186fe36c2946c60f2519177e2ef92e4a30b12048c24aeba71a2baaae8c5cb2ba10d76382835c97431dd45d050af8eea42ba9a0d341221d39b60468e6c9d130de474454b5802652d29a2c01f26894bae2ae92ea9f2b1f2c7ca405d853201726d6c65f1b594e1e2e59386a4c71e1c9314bad91aa2eb2af7c77b2bdd56a62b895a8803b179c00e54a98e4a52a2a19c8d5286529d62f88a749b1b236c6c6547fa8fe054a319c8d70c6539862f18e609d9f193476753578bae4d5a4bac56312e939d63088e74a33719d48cd45238b9a)) (q (ReplayFast.packedGroup 6 0x10ec57380570a8647fcb848ab117d63ed49af510b8aba356c2e59231200236e478f899d01820dec0e693a51cc2488c09a865b01d210ec88585231c621a545f5510b92d2483c87e44018ff240042e58db911423c7c6ad8e79080211ec2918e0d0b8216b43b786930d2a1c9c7f9cd232e69100645280a50ff215740d488531142172c8008db91fe6442c1d787a71e3e356c2008c09183a1244025861f1f2230540728ea92096079c119807f28d510062ae8d5b0b9648c48008db90cbe3c7c73c89ef0e5e189c18a933520761004325865b0152162405989a52942311cab1c69507d258924d2c3af00965ba430f8643015e0552054cf1f2076157421d858308be43f450780f3015226940b044018f4e15742e590010b0a112c200510b9ab648c473c89ef127a442c82b88a52942311c96c8c089fe7094c2e58f1f1ab62674800872f1fe603041bd81cd274a488c01481350cb610ec4b4852325331a54b9a4969809225a422f4ff3a002172c6dc8d5b13de15745e78b730d2a16cc240847f1b5a3ede4528bb69d7307342e58d5b13de26742ae96a901de42b42db8b0f02661a5c3af804906a225841f289769b6b251450790fd2da2150c7db8ab095cf1cbc87e920f207621ce4528bd2887711fc21d87668803278c75c8a1e83531fe42ae80a51b6a1dcc45081a917f22ffc60285cb15cd06a64508db50ff202940d48401014a21cc3fc440193de157420088df0ee640042ae85cb0cba24742258ff32e5a449c9908c9b29e23a6cb014ff391be55144728ac71ad23ad464a8fc18e4a5cda0d4c8a11b6a1fe405281a910e721cc63e9315190121ce6ad89ef200215742e58db9253106a63b989ef0aba06a4200cb1116ae2e5cab18c828353237c800855d0b96197448e8fdd089621f40d4972d080106a6800891d0cba172c46f954511ca2b1c6b48eb5175e311c23d844d2e6a356c2ae85b30d2616dc0d49001231648c46dc8f1f062a0d946878fc110e61dc26dac7f90aba02944508db517f22ffc60285cb0f3e2b9e98a8ae7180536d645089ef0ff2157405296fb0ff222846da8d5b13de40042ae80a50b9636e47f99299a532442e6ad89ef22153fce80085cb1b72237c32e891d2316112cb87972d2642326c7f988e4ae5b1e7c8ef570f91be551447288a5158e2b4c76a8d6912ba573c75a8beb183a5c2678f920f13de08f499a876f27120f945c850a982da0efa6dacd5b20021fe42ae80a5114236d45fc8bff180a172c98a869518064ef432e891d1d6a2fc42258adf10fa3ed476d8bb49b6b228405289ef0ff215746da90a92df72c445ab8b97190631f498a8c812ac7593496cc31506ca5bec95b50a99ab627bc800855d0b9636e48549299a62a2e8c64d94f10b66120423f88a51b5a305a854d0010b9636e46ad89ef0aba42a4885cbab194253e42d988a5090211fc6d68c1aa153172c3d38f1f2002157432e891d089621f485491df08034c842008c9aa15355144728ac71ad23ad46238f57192921f63d3861f20ae012c49e84cf10fa1d326dac7f9114202943d3910b262a42a45e1837b1b6942a68008fdd2151442e6ad88a5221542a66ad805f179a03bc77b4fdd8cba3f748548bce95230c544ee47f9814a1fe45488adb25b24a629c3c69526e54a6662692991d6a4c7666f8c56952302943fc8a9125b3208c94cc8a118b1494e5ec83791816290490ec315260d2a4605287f913c6228462c921d186a337c3d28c59184231345f98c571d6a2b646d0903d0fb22a42550c5430cc24b6437347f997e630846268c53262a315c4508c590ff22b6c3c892988ff3314c450879f13c61fe48d987fd15231d3c101931c8ff3313462988a118b24c5462b8eb50ff22f647ba92988ff3314c98a8c571142316475a8ad91b423bd433088d3203240f44f1872f24a64e1c1298f1f1ab61a545a58b8b160a22bc67b897312d62a44550879d0ff211ec9de8dcd1d3e08fc94c525398a64c5462b88a118b23ad456c8da11dea19844699019207a2a6478f89e30d2a2e2c582872f0c4e494c9c3c2a7263b287c94cc8a51815494e4b9805b13a62a8451787f90e4a51343cd96a7253e11fc27b522b8b963984929915ca4234f7c69e44918f625ba424840a599be02928edd2991a2936b618a83e906ca4e3255ac2ed10c51b8601b8033006a49b2052c0a50dc22fec6018bff1432228460246e1814a228453186e118ce315c6188b2516d62eacab98c8b19323284a7c855d0b961c743ba8dad1f9e2ad4240847f1ab63c7c02f90211a462294b0850a99dea3fce6e98eb49b8f103c7c74b1b9b8e05d458d4f8f82e659f4728c07f0d921304721c4eb021d371e423829723b613ac3eb4ab58e3a172c2ae87751f9e12045388aab15b64e1c737936912ee48444b546e194c6371c46996230cba1b84a6a956327f51b8650c86e11569371e5318c5916de2ebc8b894e3191a326c32e87eb0eea23a45668ffd20023e3c7f98bb090e70f94439450f9d8a2062285cf1f13de0c5499a89dd0ace15a45c8894b0ece20944bd40a599be2284b84850f114202946508c5719165ce444b951509d2142c32586471b5705b49ed450ba9f22eac5b58b25186232046508c6710a6229498e8c1a814b228428588d31b562c245c78b4f2c5202946244dab9142142c469850f1b5615749158c2918f25354a6985cb11ca) (ReplayFast.packedGroup 6 0x28f45238de5134648c48078f73026a0224024896112ce25dc54a879d05da108c1f59734892307341bd80c10b9615740778029245626646728de50e9216da220c2530e5e4a649d2865b2446172c6dc81cd06f60304915803301d2124409a896908823ca421a4491933626646ed8de5086a43f418b832c888301244b48961000a11fc39389bd0ee214e412142a58ff202943d380a915b62b34152831506ca1b6c52389e90882079c32e88e912be0caa220c0a501522b6c15283650ff20c5436d8a4713d2456488d855d0b9628f46f2923119ca4cd46a18a43024a1e9c5388a01262a1b843498695188e2ebc30f8491192a2ac4392844b0e921dc42db82410692348c669936f0882135467b47498ebe16c480646e18f4e44042d985b508e2120423f80e51b5a33cc62342a5ae6a3ad45ac8ef7262a229460484911829049605287f901522b6c5668aab024a22840b087a7114a1b8460e8a3d1a860a92370c55d0b96197c0b08baf16de11ec24987a7114a307418a8365054a2a1c5468a8f1bb6355c50589f52466148c99a8693012e214c98a81e70cba45bc50f8ba911c9025e5d78b6f1652326c7338096854b2ebc594847b0b9609b4706876f054a148c3a49030854b224c2e58a4b149e4f2c6509315193615146d441618b961a545b293f0824b1fe405287a704a6172c0548adb159a2aac5388125022e22843708a3d148e350c6728de513d209b41529735188e0c541b2933522b205840f3865d11d2257c50f4161975e2ca42ae92310c4e4c542488c9b192a1c9467a8d551a460904687897112ea26a40b042a58aba172c91886951f224da42d988f7220239bc47e848111260fa415246e1814a1fe40548a7115562b6c09288a10b96157436d97350d2a4da447b8e6f112644047e786e1090225ec50888731fa6162432580b3114a2694604487381522b6c34a88f711261fe42e5855d1f9e11fc44b8eb515560294397844b2da221ccb648c410922326236dc33b270e1e9c2e5855d188e187c36d8ca1262a2b9a36dc8df123a112c43e443ba0ae311a152c07112e21da44e189950486000407b41e7994253e49b9412584a6172c2ae88a1035203041bd81cd03ce28f45238d431bca268c4f4826d24620494730813501d201244b089450e520c5c3b481ed1e65079e0d481cd06f6030412985cb0e5e079c5278a531a22268c136843a83cf3f742e58db904a6157439781a901820dec0e693a52446196c2258873201e079c54689a1026a0224024896912c610d48a286db054a53c20f3c1cd06f6030412985cb0aba1cbc136896908be04d4509899b1bb6079c4529231183a2dfc34a8f111cde254a439d3152e5a32845ac8c9283cf0c5472341a9979e1a549b98fb681531fe42ae80a5200227bc6ad8f1f01522fbc61385cb0352079c5ea8781185a4c546188b1708965cb461588a50e4a23545488c0683cf1dcc61381e70a461a54200c8a11865079e61385cb17de157460f84010c3e0ebc4508c332dd21a547c885b301ca11c4679904b262a3fa40f34401984e2ee49d2865d041b337c61841a9984e172c5c18afd17de15744508c330d2a3e449de85b308e206a45ea920f114a301c18a836701ea08f4079834b07de2e420d4cc1f0f4a039461385cb03522ee4679861f262a49c42258b16835303bc83f40a99ab61fe42ae80a50352214c45080a917f230142e586951f224ef42d980e517e211c43d284010f0208345e8440190a63c7c4f7840117a222945f6966306da08f444d9306880315746ad8bf90d2a4ef45f887a50b9616cc2388f9101ca083667988a52d8d02a60d4885311421fe42ae80a90f021dfc2008cfb17be083439389dd062a5932200c1a901521e043fc88a11ab627bc800855d0b9636e42008beb16ee1a542d9848108fe36b4439443ba74a488c09a865b12d110063fc855d1ab6172c0d480a90efe1dcc42988a1014a10ec20097350d2a3e442d980e508e233cc4528c0899e70ebc025861f209613340f380810aad10062e587732002157419d831506ca1004623861f15cf2ac42258fd30b12192c05989a49563012c8f1927088771fe42e581a901521dfc3c088a11ab6267480080a50e5e10ec7db80c106f607349d29223026a196c4b49299086910ee2ae8d5b0b9648c418a836508022ebc75c8bce8803356c4f78695260e1d7c2d940a98ff206a442988a113de02a46418401114a2f7c1bc8c1128124872200cc83172e2c4478f826d1ab627bc2ae820d0b9a11dc6d6964c841b320c5cb8b57162233ec4f7855d18762294608831525b236b44ac8c81230a2f0c24896ca81533c7c13687f9035222846ad8e792002029431385cb1b721004054847b0a4617042d6876f0d261a547f940a98e5e442c2ae8d5b0b9648c48008db90cbe3c7c13689c9015221cc5588b8106f20bd4907865b08760834679858884db11fca97420d92c225ac023820d04d910ee78f89e30e5e10ec22f8ae714260c6449f805a970322945bf4ab19e3e21cc90782f506f215746ad85cb246240046dc89c90e5e16148c5843b15ce36d44a2894d00ae071c4b08995008e03dc1358b0f170102a62ae8d5b0b9648c48008db90cbe3c7c4f7872f062a0d9499a903b1562196c0548589017647fcb84823d260e2eba8ffc31517d62ddcab14ab18aba356c2e59231200236e478f85852316))) (q (q (ReplayFast.packedGroup 6 0x10a46349171188e326c64a8c1d1cc63012386c01904461c346964429ab62134455e954523e210a4a0f87d926ba2b6c3aa93f113c63c7c1018a1f2a8147c684896852bf61c943ee87c1153a53fa272c09719be229498a8a9f121a045427293ce921b2af4aa2864b27623ae44868c6922e2311c64d8c95183a398e3bf847b1cc53ae655e95452622507cb4295fb28363eca272c6430c7e5674a2b816d09ca4b843d387950e1a2314461805103c6414c0aa4abd98ce328464c8c451862324c75c8c1a953f025c54f84152a96201484e4a9f812e48f49d89485153e59f40b692ab07fa47c254fca9f157e2ae455d8aa5003627ec0178ac1157a2964559877f104611ec2ae83e906ca4adc0318f9ea90b13ac40995d7227255daa25d68507d2512a497d66709d611bc84a8b39125e123a7a3c8d31e8d512e50c8c28a83f424447c531195b62b6478f8da12621506e56692c91e3e30342908c088853424447c8adb15b23c7c6d0903d085150269d88ba8a7e330b46038c2b259241c29e7caaf154a006c5608abd15662aec75cc47b0efe3ae29bbd67d27624a941df87cb1a0d4c5604b8cdf0dae189c0408173114a190c324864b2bae4ea4ad881b10f2a4b84b91921d24564c3caa2955925324b24470530fa27257fa970c75305721d32964cacd158e3c7c6b489e11d254a66a428ebb9d7632324f0d09113c148ae6458ebb2af54876b088c1ca3ff0c541b28a949c87390c0b9923d2cfa01e2721c07f0102390a8f1c1732ad945d695295d72ad945be6028c032017402c5fd4f6f9ede29ea8b2cbe9183608f49e74e2595662a945348aaf15761e1c7124cf996322d7c5cf8cf8a2a72c545ad8b9b19f1451e0258d91283e0a0a8a2cc0318360c546018c1b179a442e1b48f32a2030c0c87dc249050541fe11e8bd485d7300c6188be905d6306a16bc891110e0b5c15f5055987a48a45eb8f79181140c63c391209fbb19747ee500f98ae322c622845929f53fce3f18bfc9fd31f64ab44fddab923bd27ebcbbd1a6e2fca7dbc3152bf13e3e697874c8ab3551447c82f10ab256427bfc55709993d7e2ba832c9e531e9c1d297149dd701d4a3540979146025a76cc3151a9d3ae61f48e67ab9a1e6a730c36506da2f42466c3651199366e5f68c15176e021c6cd8f329c4b08f4a264db5880e1024a5a40e381c602c26d4c8df1aab234c7b6951299e70b5c1414ccd82da2ea615d83e095cf3414a254ab19efe26943234a959bfa2392508c315087d2716274864693873d7c0434097a88e025a4d2c16d255525d63b08e5128d925c680089dd0b0a0c7418d915292d33f5c5ac495f863a252a43ecc87191a2f843c0955283cf23dc46981e690e7157471247f9a27229aa0f3cc3103ce306a3b0cb1b002255747c74749874a1ec4a3546e1ab5a328236dc78115e5197e032881489ab096c60f44a380ca08ac6984441a7d22aca200cc331942326c64a8c1d17d6568ca5c87812a662a146b04097a762025a155c7a72d7105863d29054814b1d5401e874e812f228404b8bf5184602946348cdf2c52319c77a8acd13c6058494b882318c61e7c3fe874f0406229450f8c0c82c3319cb148ef5158e35a446988f907d243ea054c77f26ed025e052809719be02a4220881b1046451c4168c7d18f61ff4476874f1fd61f3c3e8812f055605ccb9592431fd206f4a7740a9814a025c66f87f9015230c45f788a117062bf42e5881b0aba1cbc61986951072234c416916322ca30ac3fe88ed2e5a3fac3e787d1279602442258a4b03325cac48e85b3013228f43b08b91062e2612054c8a1015104969648fb081531fe42e580a5012e337c05481610802301464d879f2e6a0494566900113c624748ba8a1e880319742e5855d0d2a20dc41c88d3080246043cf8e9b1c423b62200c8d30d2a19742e5855d1dea4b845668ac715a240046ad8d691f6a462c9188f911c425b3c8808a4c82c3029404b8cdf10361fe42ae8c032ae63284a7c879f2b225cb43fe88ed1fd61d3c66687d11c1e11a40fe88a51fd2306cb7483151dd62f32054c5cb0aba214c4138825104655cc6028b2916de2ebc32e80a92002278c4f7865f123a462c2259735143e4cd41018cd30ea61e943d38c4717d61154226941a815319745d78b6f1652172c5388acd2d9e5cd44748cd3062a0d943f987f12ba233da04bc0a915b6025c6138cdf18623ad4200409781522b6c04b816108832284641416199f623e41f4964c824b197447487d90921025e45080a915b6110405281250ff2172c0548adb159a2aac538855d0946124c23d8cdf02c232845f597350cba23a41bc8787047a0c5447296cf0fb21dbcae88893150e4fc46b884910d2611543cf809682c33ad4b60816089471fe40548adb159a029466f84a303ce4e1c32e88e9188e1f643d2849089472b6c25142a599420a945e744a3ae6a3ad477b4441980a3ad40d4ccdf18050496450812501522b6c602869511fa0fa476c4125814a02a456d8acd14e21fe409281a911421102248c74f09221d32220c77f0f4e337c22081e70cba3bd447488e519361f64a70972d0e9e12462258203123a35cc50f44418aba4a649de8d130b963bdc32e891d09461b9a0d4c8a103510a9632e930f138906a609280a915b629c450087f9014a0a940d48491039a0dec06082530b96157439788af0882) (ReplayFast.packedGroup 6 0x154484b913923e14a669c591ad286a51b4b7396e3237e157400e51dd85ba014402e80970c6a0b64498861d114a234480791dd07c61054040817303b206ec32181510c9619c4aeb80e11f5e420c15988891036037c90dc8d324353a3e6068c0b1812173474751ddac8648f4744881b1db247747ef9474a3bb154484b91390e213f7e8d680912ae250d276cc0811c862142744d47311121544999817302da46b40488013002250d4a3a9393237e420c3bd8db59d122aba16ec05d012e18d449887ad114a5aec0278db50d121ac435a8ed906060b741d288d105061be4170888e85bb017404b8635126222943d696bb1b6a1a2435886b51db20c0c02782d905ba0f8c68494b32dbe223c14187d90a6a0d8c7eb8fdf1842302c62b8bf3226341145964fdf9fbe3ae48ee958d0aba44c44699299183e462461452998aba234c97596b117693f7e606958d1d1d0b7631a893106061eb416e96df199a4ab41df8297254d3b660488e0f28da5b9cb71947527260fa4469958d0aba39546a888fa9b6b025c02e89310f5a5aec0278db506063b641d28285044a427276cc05d1b6a0c0c03f809712621eb4b5d804f114a3b6468494b32dbe09fc15c909c9db301746da809712621eb4b5d804f0c6a0c0c3d682dd2dbe333499942dd80fe020c16e8ce7077e09fc0b683fc9b6b4ec404b805d12621eb4b5d88a50c6a36d4573855123e219c4aeb83091752425a6dac05d012e02046da88510f5a18d449891e30ce2575c1848eb7975222226dac09700ba36d4400927a9d1f303460d8c0b180e2dfc59f8af91812304c8e3847b08b21de47474db5812e01746da83e302e6020449887ad2d76013c45282d90c6a190c93d864b061259e444485350e06206c15b88d104fe0d8c1198eb701bf037c6024eb79d6e3ae44698ed918422fcc8228ff89db34774ac6855d1fbe234c76c4eb7981a302cac68eb6a40331646348c1d261e30128eecb09171e2d3c6118bf51f6e2efa898c3151fbf2ed45f88bfb01de11ec22c877924013ae66338c57180638dc5e64eb7981a306c6058c0918262edc469913108f61de48084db582e624c43d696bb114a18d44e1d23d121b04440e081d525590b6604b805d114a3ae435886b505b224347ef93b10d6a1e7c49896f90df2270c6848d9b85aa223a486c2d9012e3ae435a86b10d12229402e879f12625adc8ee890d1386342416a888f11121bcc697816d0c8e56c42778019224d270e31a8eb7255a0efc33882930c8e56c4893490da8da5b9cb7185cd12190b6602e80970c6a229475c86b50d6224c43cf96bb009e3ca457392992a8a0c0c6da816d0ce21a247eb92c905b23424a5996df050609fc3ec83630406366c44d889d0c8e13444e142d980ba025c31a88a51d721a24498879f2d76013c79486b50d622b9c94c8fd7259255141818db502da19c496387d90c8e0efc26895b105b21d4c141820306c6366c44d889d1387270c5828b8b1696308460592b717e5270e44d9311062a2ed45fa8bfd01de17444e15311981a302460a8523105a1f0454c8a4a9faf31646348c1d180a29245e74d9baa8a4b246cd8c2118160fa47eb8e209b37366c9888bf529062efa988d311177229245f753118aba0fa497596a4a59330c460d83e92b354b1e49896df05ba0efa94cc7fd1fd548ae1849096a3e351bc38b4eb9812e01749d88eb885170a2ca2b4fdf812251b4b7396e327264e2ca4f91ac9d731e7c31a96ad1d6f05b41fe8d309b6b0c0c3cf8d2f24865b7c1138ce704fd2b9e048946d2dc651d49c9938b200a46fa486d6e328ea004c007801128da5b9c8d68aaf0aba11ec3c392c686230eb40f0971e80bb511c04b805d0d621a2436b86270622192c31c866f2bae2434b91922b1d6e36a46da92a4921b025c188866f2bae01743388637114a24341aac29125561f52188c05d0d120c444528ae706aa337caac929895cf01743448311114a025c55e86270dae5c8c9158eb727622b9a75bcc6922e256ac6238c9b191a39549ef8fde95cf4874b9195132e4a234c56d855d1ffa3adc18a970513b92af64938ae686230174344872f19be22941889545157a0d5484895131d722b6c56e82ab1ab63c7c55696bd29d63a4c34391f10fba35845ec852317ad47c66288523187d0d566238c9b0efe0d5275ccabd2a8a544c75c91f115b62b849ae850323aa278c4f7895d062a4fc41f48f7527120d9450f81ed0842596488d940d042e0604a384311914a025c66f805d0d6a1ac43448ab1062256c431e937707c6105415e954b0fb24aac9d88193031e4a6462c8c6922e22ca45d795ab1866307460292c9261f38dc5e752c9914a187438d88c1117a054c3a9811504060264b8589df143d4a66a898adb15b2356c6d0903d18ce5bfc62b51f1947e53d2731c4690e99323e0278284966352ac3e04a9f91a637ca257c315095d26965e48a1917890176a23805c925f4b84921442990263474b1b89a50c81017604b8cdf0dae189c98a88a508525c8c90e922b00ba5514aac94e525324244a25941f25922b644708a990c9618fc26887c1191e2864642405d80ba575c148930f0e1b4ea4272d1390c761f5202ecd1d0c7e54f4a2b892f0022017415b8b308853229498a8cdf153e10a400b8175247a192420a808309dd10a604b8cdf262a229454f9545121a18fcad884e50e1a)) (q (ReplayFast.packedGroup 6 0x20c452828b00ba025c66f9723243a0d7437094f32896234cb92855d0dfa1a2421485588dfb4874370944b2a262b6caef89ef0af61facab4457b98522c545ad8b9b25b22fea214c2970e1a48f4409807b0af6433c86f435d8c321ec402596bb075e4efc38793cc85bb025c02e82dd19be2294145861906ba10a4a5a86b10a9a5514aac94e5243a51bc389864b0dfa45c4650973118091bf690e90910cbe512c90d465f98620fa475c435d812e337c14582db296a1ac4274923d06ba599cb3e8ccd1e390d7604b86b129090b76452828b00ba025c66f9723243a0b7412786e129e6512cb9288d30aba0d742acd4e52ab24244a0f8adb15ba577c4ee8aad062a407a1aec2db296a1ac491e835d053215ec100435d8d625214b3342dd812e1ec402596bb075e0d74a358e412af20942145c09700ba18643d28cdf0516156402696f905ba020c9df87070dfa347438142dd8ab20a2c04b8cdf00ba1e9416e88a5049e10a457386b1247a1bfa16ec28b012e337c45282dc8ab30a2c04b8cdf00ba1e94452855900fe044c32f80e3902a05d4071481580fe020c40a807b048a0874aaf481588c61d349708814902f308c6038bb90e031574856465f852e197c38081df00f51c06275846327fa5b5c558465fa4f2437a2acc05d012e22941458cdf0f4a0b742148ae70d6248f432f8f7d0ab1197e32f8ba88ab3335c231807c8853337c35a817313850b7616d8ae70d6210a216dc6b51c850a2e04b8cdf00ba1e9416d82dd0ab2020c3808703002e05d495283bf2bae13bc14547038e060a4c1df857b02da2ea43a7470181060a5c17282e10e02077c381d12708c601ea380c57b2abd15663d288a519be0b7412785590d6248f437f97070ab21ac4274953d290a44e491e9636885313a4214867106aa575a37fc6ff0ea61d3432f83fc8dff118c03e857b0e9e591c40a457b83fa42a41fe4559802600448df94751c1e003c9c991ad01223b54469801b07d20c541ddc23d1046353a16ec17322e90b6e45287a5012e186402596bb075e249c16d807f279a1c0491e81152a550b6ea358251043a4dac14242d99c56567c61e428b8776191a126cc5f187a304cb178be080bb511c02e40e192621eb4b2d96bb009d01769d8855905ba017404b863505b2038440d883f29ca5514452900f1e36415485d824d1c563b64609424daaa63a2456d88f92ce64b1c7a540e18ab20b7402e80970c6a0b640708689049a0f8c20382d505b6403c78d88d305161dcc47d8adb15b227bc6d0857b0df21f4474490548df330849298bf28af74d8478d428b812e18d4807868912623fa4444424d81c21a242ac82dd00a2017404b863505b224c414586ff0de61be412680832df22294172857b0d57005ca60457ba0a251ec0a842e5852e4092145c0e10d12156416e805d012e18d416c8931051609363b9824d2a8a22948078f1b20aa42ecacb8e8915b5093614b824d0fa10a2e447888705a20bfc40b824da152420a070c55905ba017404b863505b224c40708773049a0f8c20382db201e3c6c469828b0a6a21ec6be87d120aa42ecaa98e890e0615ec5008adb0fee1f8c3fa8e612cb2370c58c8b5f2d550a2e2038f1b11a64eec3ec88c720aa42ec7448e82849b03843b985590106123c16e805d012e18d416c923d0d56220cab7890d2a8a22948078f1b20aa42ec7448acd1fe2020c14582e5049a0064277863e8af72f545f78c2b0af6301a744cffd1e3e4c6ca8e46ab80fe24c48ee95d705fe447a070c55905ba014402e80970c6a0b6449888a5201e3c6c46986ab0a6a03841f182d511121f646be8e8920aa1c0c85d4e89a106200433894569afb301c5f68ed51d1d1c0ea728ed91c561164a8f8e8281c3025c35588a500fe18d4498923d022a35f433887090e0603840a896f89afb190c0b6924305fe3ada486d0df167201ea355c07f1262223c17f95d723b915669d8809700ba18d416c82dd1d121aac498890d0ab221d445284150362230c38c4559921a025c02e863505b20b7474486ab114a403c20a81b10ab24bbc6be82b32bad156616e82d900ba025c31a8e890d5622948078f1b11a6243420a83e30ee621ec8f1864b2bae471482a90bb2aa61164a8f8acd15b6156276ccc5f18522c545ad8b9b17f6157495b4d7d9e36234c3b9809712624bbc38c888d0c9617243ec88c720aa42ec5d29552921b025c02e863505b20b7474486ab0ee624c4486881b10ea3b648ee864b114a403c78d88d31fbe20f482a90bb2aa6116498d8a791502350c6be95670d0d243604b805d0c6a0b6416e8e890d561dcc4528f1b121a590c95352c7a1aa57ec1f4952c9b6b36d48df4f1b98b2311c6198c8d183a30145f58e61062a3c6a953d00f012e234c95385350aa250d4a3696e72dc64e4c8df871d08b20c54a5852a7812e3a24498888d118e47c69538ba8a3bb47c430e87109b6b46b404880131b6a4e4a486c2dd05b2017404b86351d12229491e86ab02e6243404b81730c3a07649d49448a0ab415460f511fa2722232744c6890d621ad488f800f1c1e46b40488011286a51b4b7396e328ea234caea877b13f600bc52c871d1596148c77e86651496356c6d08adb2e391aae9d882dd05b2017404b863512624774b7c88a50d563a2420a808102e6190caeb8703056659e2744d23d2c863a2440d8ed91fbe) (q (ReplayFast.packedGroup 6 0x241e35986c71086278237bc48f201e1acc36486c70d861a24450813f0dee458415e91db19ae2284247813f120d47162cf85970c4a035c7c74cd7993a31fc6488c65188654d46448fe9238a335a8edc84312420c14b7851c598861de4632847b0e4a2e9c590953511923f142258a4b150e3d148fe85b90eda20bc8bacd231fa322a460c4cd7985e32243bc8fe908f632443928c9d11aa2e9c5b38b211802238cad28acd158e113c7fe8d5b1e3e4a6c90c9403277a16e43b6882f03da15a47e846f7891e228409f86f7120f241c480848f0d661b1c2aa88871a5e05b40c98cd68def123c36386b3114204fc48089072de21b0ca9a86c922ea0c0cb7387830ded45d616c88b2a253155492182ff220d448e4219129223f1ddca1a51079752222a856c309050a0ae44454ab798c230fcb178be289ab1354618448f956e18e403386c7091e5574aa8448f8d861b1c24790ad156e18dc88386730d661b24552900b001d43261d19418956f42b435986c31142337c87c90c90a82453c23294a727d205b49218aa504420f0ca04874e954b2abc00d8ab715822a94a988ab8a1f3324464b8c9d0fba418a864c8a10d861acc46488a92a6a511c85dccad116d42b645086c30d6642a665495351166324464b8c890fb6418e6218c65192231fc12d8c96a0ab513c45b505199321e246454d6199322fa46b08c30a03f24548ad500f922606b2805c40d28293fa66488c890fc632727efcc911832327460088d51cc24c124f0c06705fe15544f044c1802e05d426081131a3a16440584111881e05cc0884fd7862a370a7d6ce8f27993e061bc8bb29e971b1c36480129bfb23a418a83651bf9299e07785d324ea03bc5338d0f20193c6e22593fe9db302cc325859a9d733ff45d84e519ca22c6c8df81058d8e21140824eb7801e004c01c4e8f83ca06340c8859a9ca302047284e898e3a0c5495e8211275539062cb859d0c9602cc6e1cdfd11d1366e46a881d20c5361e38e8d0899e73bac6738cf29b03033c2ce44d5985a30ac3ee84d49afb48343eb44d5985a13546154d0995ce227420e4cd7ac7a167a26acc2709aa308a666c0b302612df67c08e0c965f2b9c23d889920252b9e23d823d06e603bc7d692bc956311a48934817902e30824f3c7d90e9a55624f0d1391115270e4f788cc934b234c9fd497d98620fa460d490d98d2301460e908f179d231e0a6804c9107443c49a8619099a5c0c026487b98b25bb46344815852220043e841a19942306c61883e903411c3e469870e8f87315c64085cb18cd1c3e7ba88f88e1b33ec4698c1b0df230c2383cc3322462faa0f4c8d90f8255ac7f24111822207a40e047038442490a37fce6517e91bf65fd831518251be634a8d81270d0ec69d883b084ef228413b465fad525b922bdc7b1075e361a24ec9310f5a5aea16dc52709890a5602583af2a5509de451805c84e312741df82b32979038e49a86192e06443cb7b4097934a2f3202ed447012e017430c80e312621eac2a988d1114a09dc13897192d6e1ac486442778cbe1ad40d8871884e30b6c04b805d0c32038c3d5893111a218d42a982712d1e1ac49df82950f5609dc8f8889084e31eac49896a10d621ad4138880b1a5e575c0c792c085b7025c02e80e30f5624c4452855305b615ecb4786b50cbf34246cd84148af71eacb5086b50af50b6e04b805d0c32038c3d58931114a234431a855305b615ecb4786b1277e197c14ad6f9029a0a54960465f8f56415c13b8ae7107e223a2bdc8ed0ffa09c2214c7250f850b763c08d60851755146508c9918622fa460d8c9313c23c84a9941a19942322c64c8c3117d22df464940e3a762017404b81a107c62294071842905ba15ec66f835d051653ca2bdc09700ba0684452842905ba038c1f18abd243a5c8c1ae94f32e4a234c2ae86fd0cbe1be47a3918111c60c5456689ef13ba1c742bd46f98fb2552a370d2b717fd197e344855d29e6234c1f184150102213c996864b2bae0a4432f8f4714f646048b18acd15a60c547fc8e612002278c4f7895d260a0cac01985a71da215ecb2c8b988cbf1f643e8442981c622940d083e319be1bfc90040e3914a06841f1809719be038c1ae855911a610a4a0f8adb15b2577c4f78da10df2238c9ae91d50fba56a458c8b5f173e4b646154559993630cc60e8c0517d60bd411e8b2e88530f8c214954b0fb22014aeb951b2ad10d766508c991862306c60182eb17d255cc730831513e21e0411e8d110ed2224c6a740e3812e337c02e87a5114a06841f182dd06ba1564aa292010cbe192c8f184150226038a32fcf6d283d156604b81a107c6229466f805d05ba0d742ac954b0fb2201495595d702da190c34495691fad156604b81a1114a10a620a8429100a49ea214d5ff24f50d76650865f18350b7630c804b075e191420a808306b90a2eaac90911e8e322c64c8c311806476c5f441a18516229416e855919be5c8c90e81a10dc253cc4d2944b11a65c942ae86fd0d1210a4aac9091283e2b6c56e95df13de2ab4847901e8a1b0c5487c41a1851622942ac809700ba337c31386d709265c8c90e82530dfe31a45948baf193630cc6468ca1180a2f3c3ba96a90fd60c544be85d1167a12bc524845b0cce27944f38d1b155a26843f7850d03411bfeb92921d2e46197c4d2944b1c6e402a2acc2dd00fe) (ReplayFast.packedGroup 6 0x132c30a8e5f27153f561cc804b220132dea3e83b302a52b0680591c486b3509cafb43038dfa586a0efc30306b1050e7ef8c2e81bb050c06e866d196e4ec40a180dd0d6602a4910901f0cda33744098b1b114218346e391bf001250d48b08011114e00e400d8ac11faa177454b938b14d2508470e809081bb077c0a180dd1636095a0efc0dd028619cc65b410580964efa06ec143020a050c0ef8dc701b93f56654961881bb229c05480dd1142119c0ef8461028632a458d87612a2e45820efc1df1ca319ccb4541df9142050c06e80a908ce118466f8ca90d8e1b0c58d87612a2e3bea06ed3b103be3f540a1867301ba095e0828dc7001d037612b80dd0b9222840a181df1faa19cc08287611b8e4e2c7288e5f22c1095e0ef8fd50ce602a430a8143015204143b08dc704ad3f5658d81429f570ed413e41dfa762077c7d4c48f01513626ac18cad1801077e66f86c90d8e1b0c0a188a116361d8477d8f4b001e2da465e801a828702a40ef866d0d6618346c49221203e18fc4088fa91ce600f4040854d0a4e1c4438984cd124606140f1814324893ea60548fd503bd3d3e649886b1931349629384471d0113fe1d490a083bf4ec40ef80a9114213fc233848f0c96019c33988a91a4a324464b8c9d18323ecc5668f1f2a662f9c3d492e09a4b349427f80a925da1dcc3d4954884af004c12b44c1815217ec30a80150981349605485c903be13fc233848f00ce066c9704aa59152306a27fc1df0152124c45085710c4e2a946488c9718fe322438f87db19be3274654881d261a2aa4430853d1a4a192c31f84d109fd349646a871f1f664fe45678a9d22b634a2247c6431a3a05b4247410f8c7605cc087801116d132c645a9447195913fe46a87c11a4a3d3a0efd3b103bd00a60e6836f0051077e4508cb11df61034a0a88a119623bec2068c97192202a427f846703be0a1c392881d1f523eac64e4cb1a762511c6588fe30d921b1c361900b217604bc2ea946c9fc7102ca0a4cb19fc60f0427f86c3196202a48c98615115241527f1c4ff0152119c8c986150d8632c44548cbd17fe587ca524fa99202528a0efc1df225113fe9d884ff089622847d48c911912337c64e8ca927fd13fe7d48fe3114213fc77d4fe391423ea464891231142322477d840d1142325c3ed8c9d1fc6471689480a89fc7235438f81df27d20a1c2688fe30f89448e4809122a2b704ac699933aa2ab22a465651298b2e167c30a9382a24719cc9ba88f089ff18e420693a889f313fc27c86e6a0c701342644fa9a7622a96a2388a11952211e4548cad1169123e2cb937b0b3d100e2018847121d02a6552848f01522284b308b1b020a0f3c765cdc722c12a9624780a9154a343e41d8cc1902a5982552d3b1091e2a9480f80a90cda204c66e8d89163632dc0b98761122e46fc7d4801a954b3304450813f0152123c41d9661020a20042aa8aa49983228446488a72b812cc627f84a493c31c9cb6e491791524e4a247c8a10152123c58d8efa897b15143bf847b143628846a18de5243229cc72a91fd0b72209437688990ad206740e6876d1a462932247c0a90d921b1c3618b1b2dce3e6ca3640a9914e02a2176c611249102a6054848f097a0bb2464c77d0f06310225ec9230cda18fc6c483fb02ea589c2cb859f0c220f049c142ed891e02a4336863f09a2407c45082ed1886324464e8c65119212f464b48c98e4a235440e87dd166214822e0c47b01de404c93a85c1113222742b488250eda34643f2c3e71a1d0bb624780a9097a0bb41e4848f01524e446c444bd9b1205cc336863f123e1f942a884ef15ae103425e47e5923e3624336950b07731c5c30887e485db0bb46208c1f28422fc2176c8a9195a3822054c8a7015222841dc848f21f20bb44508921146e0fec48788412d650bb61dc88a1015243e409f8c6518860bb43258675115230649d88c2f1922327446a8725174e2c8460088e5062a47fc56689dd0142278c4f78f1f0ace287c99a8203119234c464448c988f61de425f8df5105e343a176c3b9114230bc05490f9027e31946488c9d11aa1c946218ba716ce123c31f86431a3a13440b68173224647144648c891fd230044f0877911c645845d68acd159e141c66089ef1e3e2a7445481eb1c1a1f1460c883105124cd48aa40a98772123c450867322b6244c3218917185e229c6218c970efe324440e8c7f0a8a19cc3928ba716ce54d4632906308f614843f087df1b922a3478f8d571f6a2aac25280a926f2112c176934511924d3c3768979239a1a5c08b8eca8773229c1dc49078612089414243c3983e0df45f843b98772019c1e18906970b05d47d78b850c92147c552c2b31115241e45095350def22a49d890ba8773229c45083b9027e403c483848f0c8618fc68e816d02e62b5c89186f712420fec487892f1549448e906959d28ae34bc86dc2210e9d1bde45086f69d4b1ddc3c18c3c99af004486d4aa5903621048918011286a383c543930d155d0ee6453848f0c86511466f88a11282241c247863f0c8634740b98ad7154a004429583b9121d241e2478907288a190a48bc91722b52786421808302da44a2483c8a71142123c31f80831ce61bdea9a88c9115242ea247c6c70dee123c45086c9027e2784483916093c3123c450813f0d661bdc3619535120e1b243638ea52dcd))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xc6c6ad8971097625ec5c8859284af327464888d518aa31fc5d38b670b46325c12b94cb27da1f743498697159e254c54e8a2f267621aa057c5a30152337c651808301ba2c6c20684b7015e04fc17f865b0d861d347398e6a8d8734bc0b693328cb7020c321863f02da39cc49742ff81ba22a451b88b30eee30a463c82ff182502be2d180a91946196c3be80af185a0f045ff88b706d6092a057c0a901ba337c58d840d015e196c2d18ca30efa1e145f28773082e385c4a08bff121e4a741149279227256743a946ab8efa31f232dc0a915a902be2d18ca3015d12de06e85a30152328c25b8a37115213062608c208b1f34c426ac2272485130665f8c0a89771a5c99b44b7997a314a259c3711969037605482770d921b1c06e8f4b025e1b0ca368efb122e0ed605496e30b960044007807505fe024479a801b027e0ed4a1a88b3116e1e141b591ad237e0c346b5448f916e0f461b583c1237d0ed62e58eac85ff172c65f40dd96360372138c0331499095e6488c9d11aa31546328c7f1946325ca6587dd27da4f9c5668acf1b42356c54e825723ca21ac3ba84811a690376a2388a105fe124c36180dd0152328c42982bd0d1250a41388c9118fe30bc62a8c9d0e4a2354a81865d18ca2e9c5b38b2111ca2b345688d5b1ca63ed41e891e484e302a43618ca304e2308c70b942e84e34ec405483b504e10f4623f848106320c5c5c889452d9e071c51a865b278d09c61388c4c86af1e0c61d42ffa7620374361868901520bfca148357192231fc6328c43193a148c32e90651f610d5e05486c319460d5c05486c305fe0ed68aa8afa86af2fd470b8c2285ff31546268c4904e330848558bf281bb02a413b80dc82870bd45f440dda76202a43618ca30d120374249814316422d9c6488c9718fe30046328c550aba1c9417f877504e21f7432e907111aa3af45508b9d159a0c6418b8d5b086a43f217fcc970152315434486c318ca095c6d0907104e3337c64e4257903a15743928fcf08fe12045d38b2114962a1c8ae917519e9050e361814318fa318c61690ab17fd092e4548c16836b337c64c41438efa02a43618ac8822322a460840dd8d8602a448088a9022257ac06e4111994643e426a8cbf0369037647883d1101e42a2057cca9116502a605480dd015e1acc48f957c815f02bc0888d0f01b9044645080dd027e02bc36186c70d9204440a18efb1e96003c0088b6901ba228409f8143152622a478093928287037449080a910760c140a1888f0cea064c2cf84b70b35044636486c70d862284054811104963bec7a5800f001200440488eb716d23b9c9c580d90c2a3a3c0a8424b963602ba0a1d08324860bfc44441118d921b1c36188a101ba02bc807835716361d8412b8f4b122e2da465588b6815f4ec4a2380ae821f27b480640af81520444230824b01ba228405795af1086210431f86491f5e163c0b988a9021e335a057c0a90222228406e900f049604fc45480af0c9619d403385952016050c65b88a716c209c41f1905519222b5c6004271915222841da80a92016019c230846701ba04fc807923d254a18ec1388fdf0a9e14cc25990ad20bd09c61da807b0976417a0a1c8a901ba403c453811517522e12057c24b115202a4088846711420374807813f0c7e190c739852702e605b42a788a7015e050c8e6945701ba02a415d82b304e1050e30a8cb7099a02cc025848f18023fa460c83150285123e656901e8687349432442db9d5a397c5e24111849602a416d81112bfa123a16dc8a101ba02a409f8343091e39343a841119f52092c45080dd027e2b0435586751152229c5b082db098221040888fde8983228405480dd027e092c35588a905b62b044538fa9201e402c7f142db81ba403c05484c105b53f8e5b080670cea04fc7ef854f1fc6417e82a9477180232247f48c1925422f9a7f1c309220d2b5e64e8c65185e2f2caf68c1895833ea412588a10152037409f861515ae0b6c8058ac085b73ebc0ba82db0c912b0612580dd0152228409f8fa90c2a2b5c45486750c96403c7f1810f0a9e229c267811516ba012c65b958301662b0480fd4271169043e009916100223a04b4b810ea01705cc20793a89fc718540f28fdf0a9e133c0258fe3114e0ecc059811502a53f8e85d8ac09fbf004c66b4ad78c7e190c0b98ad709de0b6e2a782da996f079430a8cb69faf18549374fa981ba1aac03382ff0c96092c51b8843114202a409f900f1152229c9709139111614d47d48b6120aa31fc64e8fe9185e4b745e54fa98c2a16740598ac1195a42ec7e594da9583300464e8fe91832560c7eb46ab84963ea213fc04b04fd092e36386c90496003c80586c70d56092e9d8824a852734bc7e4424b8d921b1c36180a911422b04233824b1df6447c91b424b81522b04230807b0496019c31c829289770bfc3d78245043209f2149c40d2aa1092e06e8843158202a4233900f1142092c4908305027e417c444424b9582092ca5391cd01ba210c054900f02da2ea41f082ff04e343742cd424b9582529c054846100f602a430a80dd10861b2436386c3201e2284206816d05262ea41f092c304e200f417f824b048a222c1d984bb27992b0636486c70d86037405488a115823bec7a58011237e2da401f8eb71fc650d43d08fde9fc7004475b803f237e2a5c53487af1fbf) (ReplayFast.packedGroup 6 0x16223f7cc5920023ff45d78b6f16521c7474a87ef04ee34f43f68c770416193424b500b9ffa31646468fe30926092c8008927114631a4768864b11e21f6474a4fe38926228cad94eb1983a30cc7588bea9fbf31648008ffd0e3a1de413b8d3d18ee08442af8beb093a2f3c06085e70b11170678f8d5b13de176c2e04faf847a40323c6c2110f1a1fac9494e318f4a32341088bb0895f278c62c84af2e690bbe71882ef017a33da7d4c5710c2e4abc7174f4b88ea11e466a411b862a29e45418ce5139a27a4806826902360cba680cd0118a93c3e63e8cfb1f2e320a780ce9118ea32043268c568c431adc3104efb924e3b9e478867d879e19f2765c72d146537462388dd09d6f06f4367423185060a0418382309b33118c264497198ae319c63a864d1b311b4e1d4804b12e20a0a367c6cf01521b4a015c0a90055397e7518e5f0b0d3a8e2af855d18b50c0618090fa9ad7006410d93af1b6e00446b584891bcd39ae56690012935397e748864d18e9371eb928c689ad700ec08a8d358436091c1404017802e0452692c96f1fb246ba67ac5250a621c62655c3df19412e163d28b718c264bb259ec0db074e185c0c781589637311c6198bcf183a2fac451906f18d2226468445df8dae31a487285de961f157c63b4aeb874a037a56bc7b12d712b5644e831d063616dc25d8b908b831dfc2e04ac98dae168c63b90e50ca23b92486cc05121a2f3c4f7913a94cb0bd491a841e929f0fa477a91c715a6278c4f7895d06563a8c983490386f6194c59e480f86f60fa44ac87c593de471a364c193101d1ace14487c48807308c2e78c2084af253c575424b98b252ec646413f84ae3152057c71f0fb6535c76440a9815209dc09f8903015e2e1412540af815e2454125431f86de2f2a125c24b027e2c6c765424b827e240c09f831f0d9202bc359824b08060fec1da4403815e1acc66f84031b8e196a48bc80116e22222125c13f19be02bc35988a9049620ec40a909c8d931b2409f4761863a2512364c85319be22a4a23824a863f04fc481831e8cd31534820431f91520c7a32dc0132a090c7e05789151246247c09f824b96361d846e38013001e006c3be8668827f2b5405786b30cb604fc3648c971082243c1f180a918aa3b742ae8b85193a22a460c8c9107f630bc1258be7047a0db4587919f063d092e09f8ad50d92325c32d8841015e1544125830905762232364c8a7115204fc60c813f015231546488ad5170a327456b8c648cb7299409f9161081e05cc05786b30cb51a4e33895d7091f089c698413f914e04fa125c0af0d66427209fc6c904962b24247813f288e30b2247c6c914ca02a4349946d2dc6245c04885cf091d1b2653280a904962b24454869319ea04fc6298c630d92305a09fc0af0d6604fc6554d0f830a490a67ac0a928da5b8c364891699b71f9c3f4896e959322a40548cf5288e214c5648cdb184533d605488a9082e214c5648cc906e2336c606424b914e092a557c013001e00445574cdd87464f5a66dc5cf1979335e3f89342849702bc491891f0496335c6118c6319920dc44548c0c99af02bc491891f0152173c4548ac8849702bc491891f198602bc48f8cbd116e0dc41254cb78fe2499a65ac1d1084532ce62885cf18c132ae2a88841111e221c15a909c8d2702bc3598692973b088c3a74a6581522e7405786b315aa103448788a71152210c5328c551922319464b8c1915af23542ae90710e4a2b1c587898494cb511c56a80af0d66103448788431152229c0548a6518a6318c56b83c921392996453877d01524ec45324b9d95aa02bc359840d121e229c5c28c9d1086326405494dd19792e1605786b30cde4072589c317042e0cca56ac8a711522b5464880af123e325c48a8c9d0e4a235460c80a918aa41c45668e53161f0c54a814ad78b9e42ea56ac0af1246247c56a8ca915ae308caee8c0c95af02bc48f8ad5195202a449193c915912b560578915123e2b5479c80a495ab02bc35982b721392b266058c2119665772560c1d72269196e32d829a815f02a413b80ae9543282c2db4a3782e63a024bac80b111502be45380ae92133c3c5de85e11785196e00c8e808983209c32d43b5924258d206ec23d04d502be26080af01ba02a41da8cdf12123b2a1dac4c1015e03740548cdf11520ed44ba890989d239ac66d43b58982037451b8909076a13a4afa87d6876b28dc20783b4946f130451b8903920644e466e4a3799be03742608e43076b02bc9c98013076a04ba4b8cd91128307ec128492f9a223cb2260d447098112de4b7896b129612dc0799276898313047e880a90982315466f8c7f19221c9464e88d50cba540c47283151ca62b32260c8a90152328c2608c0d197e308a260c0a91946130457d93b1195924067568c288d930dc457d46c7a7622fca260c0a909811b0e9d88bec89231204248469382e6103c999465b84823f822c9c03700662c4c5a744b792ee25140798b0e89231a4c8f242ffa7922d3a12bcc4308b23222057c0a904ee02bc76e80af01ba02a412b8a371152229c6118ca3197e303212bc0af0152229c6518cbd18c502be15e80dd0152189c2d18ca319be02bc63f8c55193a2c6c2068257027e28dc4548c2f18320bfc36184912a050bfe64e8c9111aa1c942ae865d174e2d9c5908c891fd24f8475e8acd063a)) (q (ReplayFast.packedGroup 6 0x17449c5829506c60eb41ce83a7075e02449c991bf235a0c5417a91fb0f4a29dc108823d0e3a09944e38dd71bb63c5a8fdc3750022004c0078abf16d251b42e8938b073a4e4c1d391bf062a0ebc8d683ad01220d8c01c803f0b92172c09785cd2dce379c13b8b95047a3c94a3a891b2e013c9634f8f249c3b1eac95d4b6991460dd21e8c0d703ba05421c5c3df237d0dd68b08375052a22d21bac5c90022004c007803900120d8c1ba809106e20df41c48abb237e4e2c455815528da0364adc43758022004c007837514d20e2c45583d127250e2e2e480130022003c01c800928da2da42ee8e1d27150dd61b185c90022004c007803900120e2c1ba938b1576055c45581e116d10a562e480110026003c01f80390ee60a548b087770f061df48fd42958ee617240088013001e00fc01c8009244a006c3ba877f0f0250d4b738a69099622942338f29157e0a549c585d12493228ca36522591464894b7385c90022004c007803f00721dcc9248de714ee1dec53488a5001613342a9812f28da22142eb938aa4934894b7385c90022004c007803f0ee600e42668553025e132c0048467114209dc55f86d10b96171ca36522580260044007878714d2228ca3685d30bb604bc24e938aa3f7196ca1a96e7099613342338553157e17840974d8380260044007803900ea22dc45983630ee6360c048838706fa29a48df8777050208a4a1a4d8391661dcc1b180130022003c01c8075197a1e1432d8d8314d1411e8878935239a0e844684ec390123b0a77cc60d24491c369108a5e85d70cec640870d15b6356c78f82eb188a228c63394f92492558423d889511323be495e97168e1b0cec640870d05d7228c175470d914631146188c8119420fa41788c93067647ec8238c67249211ec714938710361c3440a94590b3547ee2fe86171c55411e64088a31c553be644c8c67194230c460d8e2915be3ed456d8f1f1c56185c924869507d20bac622847b257a3be45f480e5075e47ec2cd904702a547ee2b3889d1e3e27bc4f18bab164a02cc06b80d918060d946d6832f106e080c25f8d3119151c3644a933f2a8a1c3403391cb90362052175ce2b0c2e492408b8c670dae4ec41759057127a146e3d8888485d715c465086951862306c5d58b6b24a6472c1758a6d23f627cc4f78a0b15b6468c71493871cde031c44a851b131212ec66948858c2e012c82b83af110949267158c670dae17243e191b70ba6327462293b1249202cc8e5804b0f62415c1d7893d110b3eb4040807f277e22148d0894192820a128e5cc1b18060c54618836519420fa45f4925313be0d743d5832f25da472a929cca119ca0baa924cc670dae38ac2e487c3236e32742e98c45276249241d7859d0ba631149d8844b08ce53ea924c59d0896119ca7d804b211a05540d78fac9c571b5c6338bcd0bae38aa8a4c0f31a461dbc3b68827229148f60cb86849ad718448c74ac39586021413d40ff8c12012c1d1810301fe35ac01f523798b2197465052358aaa51ca90cc3e9062a514a28ac8db0a2a23da3cac8a3114a443c0f09341062202043ca41e3a77e020487087110e3206440f15201914618643d2855312625c64b93808307424e9ca3991f18a5e13328eec4db105e1f028edc9350c325c0a8e2d139032e1114af151759266185c1d688a32dde23440058c69188e1dcc3cf8beb08f63a246464441877a11028b8cb9301522eba8aec8d700060274319925d0a26138289dc8d72275455634a868b227730740548c0ea26b234c411877f0ba6441c34a912991323efa891c5412a45447e0de8156a20f4fcc7065101a5263a0a87ec60f248943ee5db8bed181617440608a0321f309dc60750dda01602a47f150bb8bae42ea86ac0650d0542a613b8c749c5742a45e64de998d2308c6068c671c56234c6f48e209593159456450a9986242a460d50d1a1a23282860cc5d18ce194462d50bba0b21e42854cca129f24d5c710905995b627bc6ad8959a0b22562850c65118ee3b6cab45065984e30446418c8107d255a282fc2e9084540ce34a8df11aa2479280ec69f23c93ac68b880a91d473ac47518c48a01f435460d500ba18232827f1cc6d18ea1f8c6374fdf9bf2316a72cc4591cb13b6e60783e918493ac675190329c572efc62e8edb184536066188653184133b699f8ca12ae623da23cc23d08f220943b74b758d62153438849c39c420fa44e18ada956730147a88c1c8fdf2fe46138c1107d223323c5c0ef0bae2caa390c33b064232343908c9f0f1e570a390c315191a124c78f89e30e421e2c1b2832d06561c743bc80b3040608445f588a30f5a31a47558745046609f42cd830900cd1e2e19d848b0c2e32342498f1f18661e2c64d800b1c563a74451847b18d11e2e650848b0c2e32347fe87eb0f16165c2258e948f17328464687eb062a122c30b8ffd1d2a112c6c08ca1191a3ff42458bb104061c743c584931e3e228c6348eab0a4238341198c9510361d1403384392c8e2aca3a2cc77267e4afa390cc8d13c60ebc1d6839d1d61122e6468c5909162dd464f448b8926092c62c90011fc6122c64187230b0a1934390472398b2157c390c27718ed122e245849304963f7c646448b9fc6124c1258c59191a40047fe8baf16de2ca464d8ebb0fde320c8058ca109161fac39e874511321c8c390821319da) (ReplayFast.packedGroup 6 0x226444d87290e4a1c9c9838aaf13e227cc3fe89cb1a22282c3a7876f0b6e11dc101916b2e412496451946d0da202444529393124a46b420ecd0911321072581c8a328da1b4404888a527262c0c9c589251b0e46b2492c8a128ea0e743688091114a4e4c0a280130022003c0778e1d157224940d68b9525d2356c56d86351c0e04ba70ec7ad114251d41ce86d1012222949c980130022003c52c89fb005e2d2409789310c1e23441d291bf1b4f0c544074b498d2a42ea581c72f114251d41ce86d1012222949c980130022003c01c8617114651b458189251262383c0978791169236161d78fac9693003c0088013073a228c45094750da202444529393007246b45a48f75237d2c0e007801100260e7430b88a328da1cbc3688091114a4e4c01c877908f65abc8d68b4906da3a248df465b8d163b921cec8a10022004c0078abf073a09dc5ca8b0314ee22949c987ad235a1b4404894751b4e2ae4492865b08b205146c28635025d369ea3a88db0abe02441b6871d08b205140098011001e29644fd802f0ca63de467185852b6e20dc3fa8a3d1486400418e8d691a86346c4e58acd1c424af478186a508ea4d421cec0110026003c55f8b0314ee11643688091114a4e4c0a2839d124a24c448c8e0f025e51d4a408da71b0b157c7868e06873b0e740098011001e2c0c53b8abf1b0a09dc5ca871d0ef222940a280391c3a46fc1d288a32e2651b410192111e15387613b8b9511b6004c008800f160629dc55f88a527260c548c492489b0b004c008800f1b0a369e13b8a5e9b0b004c008800f160629dc8d68793157e116424986d1114a4e4c0a2855f1b0a04bc91a864d1036161451e8d431e5d36160088013001e361431a8ab89b0b0044009800f157e157c5818a77235a1e4c3688091114a4e4c1b68459028a194c2c28a43148e346c4f493b1237e08449cc4b038022004c0078abf09261b4404888a527261e7c13b8b950abe2c0c8df96b9235a361470788d70ca6369cb968aaf0e4a387471296b7271634249244e258e4a46b43c38493028a004c008800f14b227ec017923510363cb45438d711b42126c51985851e06238418d844d1296336a70ec8a5002600440078931123204bca3a868f1c49369e00984689b0b1e7c4048e6296070044009800f04ee2e5455f8b030c96194c55c8b2f924a4e72581c0110026003c3cf8b03157220240098e6296070044009800f157e09dc5ca855f114a4e4c3cf86d10122051446b8b030e4a34b455782032e5a287c22592d0960722949c98315156326146d346d1914201d40098011001e00e455886d115252ac63d68d848da30c84a3a801100262c0c13b8b950da22cbca36869f1c3a2ac4a1a4e1da8da5b9c0088013001e2afc452832100721cbc94c8311025e19345654b2f8da25b9c0088013001e2c0c55f8277172a157c8d68321007200245978a77003a4e2c1d6860b2a552cbe008801315631e7c55846d1a8ea2c0c13b8b950022004c0078abf114a4e4c01f8039052a5bbc09786d12716193447a946d0c0e5a5a581c8a5272646b41b380110026003c01f8039114651b411e8b032dce1eacb77861309962e149c5844b14ee08443bd811b23612c0e452939306ce24cc3c3847b0e924e2c1d6861711a23a243cf94348e9308f41b3831501de2cbc387ceff2019196e325939c852b186470e414586ea22941ba8145052a0e764509474828b1c3c9c581450cb6003c008801306ea228ca3680392dde0c44b7385d3025d0a560078011002617241ba839d114651b49c9870f2716051432d803f00721d241d383af237e46b414a812f0ba65b9c3d584cb0896119c7608a76852b4e4c1ba87490e1e4e2c1d391bf062a0ebc8d6836301220fa4007801100260e740a2865b052a29644fd802f126236d411e834b13de471c55c867916051d2604893930e1e4e2c0a2865b06ea0e7414a85c90026004400780390012055c0aa80d923f6063455c81e5125619e424e8b031b691c3e0a2865b001e004400985c906ea228ca36803f0072176c2eb96e71c3a04ba0a2c375114651b43a496e7028a1c3c2e985db025e4e2c4508927126a51d47078091114a4e4c8fdc39d0b92004c008800f14b200e44fd802f0012055406c80b3222746fc5b4c3e906ca0c548f9470f828a1d24b73885306ea0e7414a85c9002600440078039001201d446888a51142228c9c99475109e51b423d88230ba6176c097938b02aa0c4406c8091082a46fc1f483651f3e399c11e8aaf14d21e9c5619024828b1d24b73885306ea0e742e480130022003c01c8b69114a2284451939328ea51b441185d30bb604bc9c58311074e0ebc0a28091237e46b470783e90e1d051633c8f13028a51e278bc35524852da646083748e93214c3a4839d06ea17240088013001e00fc01c8b85118a22847bf928d29691d264298375073a2e143a480911142368ca5a4749802600440078375073a2e1453b8853082e2da48d688a511421d249c94b698026004400780390f623baa3a4d58928e90e761ba85c90022004c007803f0072002403a8abf16d251b42e585cd0ba204bcb73938b1c3a006c1ce81572b02070c0f088a50e9202449c98277114246b417a8b9528ea0db434f88db07d238848898422873b00440078013007200fc2e48375157e2da4a3685cb025e1734b738e1d0036))) (q (q (ReplayFast.packedGroup 6 0xbae1758c1a8a1b14347105211880e4d4a903c0d7032e166a8fdd3791865177e13b85df235b193463b51899882311450c8c3c8aaf155c9df516b90464df2206c40f081a0512366c6cd02892abe2a28aaea2c31a3c7b851338cea09da894c60f2486166c8c7910b81a201e268ec3152215204e4098d1d00f14456aa294f4a227414cb4a4e779cee474a85dc727226540d69308c651796176c62141af835e1c4a485c90b0e9d408606d8fb98cf6166a7d6cbc90bd2314a484c90927dd12c62588bcb18aa179c621481f98d22694633407d87f2051203dc81f192d01e603c807d00f605120b3c1670c8d3eae2ec88b689ff078430d84fe9f0b1eb430b88a5009e25041414f7f9d6231a443d8d132dd53cfe34f8c74803b2efc5ed8c371892007462f4f2f993a269464f4f2784fe3eaa187c2a9061d3c962cd80db24853c3630691929df7186c02580389dd71e849764ee58abe3b5a760ce3b1aa24ba2747c0670de134e669c93c081ff121c07f4e89986602a46124e638f524322728c78f278938960198035201a2cfa70ec8f7059e23ea6dec3a91b79383e3d48dfe9b6b157c34f8fb89b0f249ca208ee69b0b30749be8c0c9b070e846bac93511a135beb5b965501b2481c9e14d2391e6246cb7a4d099006288a1cdcbe3073630525cacc411792415c5f24b2f9ade3a52209c41302892c0e0418414957f40047634abd9896314c605904511b6208c53b4abb8096487a55cc7eb20912abe0e685ed0ddd29f63f4903c8a2f381441b85170edd297e39d88e694b3207416e49fb91ba48b24d8c3b70fa1203e6828ee68cb70df48e34145801e45840a28d82871745a408ec9b10dd100fe326855f1ae900e62a987af099900be18687af205d006e6828efa8023282c2da400f8022004c007801b157200bc1c5401b914251d401f8091114a4e4c1f48011001e004c08e801b11be234c01c91ad06da208c3c0842b847a23e46a7812f95b6226c2154039805e46fc450803f023a004c008800f00720e9477587a72ccd00be451946d114251d401f8091073a04bc0098011001e296401c89fb005e002453e89271c1e196c4529393062a2da440780b327160ebc30e81548cb70c8401f80910022003c00991ad06f2297c32d4a93952623e253ec011001e004c53e865a95274c7c5704a7d864229f401f8091235a0de452fc315114251d401f809107d20cec8d688a328da0e740978011001e004c08e801b10461e0411e8db51a9e3c944698a5f157a2ae253ec8a128ea0e740978011001e004c08e801b114a4e4c4118a7d27165aec3d38cdf296929f618a88a128ea00fc04883e9114651b41ce812f028a004c008800f14b227ec01780ef211e203c4f989ef1572282c56d92e91fca297c55e8aae8e1b200c77d43d794fa1dba01fc8a115760e740978935114651b4008800f0026047400d8145007e00e4a3a83d7221e23449c5836307560e5c1d091ad272646fc0778749047a5b9c80684cb13da27c44f9844b1ae23444505922320424ba455f870d286929de974869f22290f5e3b988a3073a04bc008800f0026047400d8039114a4e4c188938b15265b9c8ed87a5235a29dca5a823d06e60f6c1eb8aaf237e3f0c108811a952751d41ce812f114651b4008800f0026047400d8145152629a452f8cdf2246599a534c56514d12a4e451946d0022003c009811d0036051455f82770aba2a4a55dc8a128ea228ca3680110026003c1ce812f0c1e2afc2ae86192dce047400d814504ee2a4e5ca8a6991b61a7c7df439d91420e72492c2111e7d1b46813903527f10e76008800f0026047400d94751046228c36b86cf28ea003c0088013023a0e74b73892528da1a540a2803f00721b4447b877315b63dfc7fe8d5b0c3e2294534938b1da64e4a368c8a328da51d434a839d2dce1b5c367892511ee2b6c7fe8a691e3e1b42534c8a328da04740088013001e00fc01c88990aba159455f8a5f0c263dfc3d28a77296a3cf4b6a49258026004400788d311b62ae452f8e5104ed1b46451946d04da1a541ce8011001e004c0a28a5913f623dc8c28adb1ab616d436887691a46196a368d6e70dae228ca36811d028a0044009800f007e00e438e94350f4a3dfc30f938b1da6196e4528aba873b228ca368011001e004c08e801b028a1dfc45094750d2a208c9658e0d112644a208ec8a30022004c007803f00720e74b738295025e1eac3688091114a4e4ca3686cf023a184c45084cb28ea196c52f8e8f124a004c008800f0072002433985951c1e4dc45a4938a924b004c008800f14b227ec01786430b36061c059942b2762444c707465b80260044007811d073a5b9c3d58039007e184c14a812f0da202444509475099a14d4a3688a5272605147038adf1f6a3c9c9af8ab90c962cba08ec8a5272651b40088013001e00fc01c839d2dce0a543688091025e051455f855d124a187c9c5811d28ea02a45ca864d0cb524960088013001e2afc01f8039073a5b9c14a812f0f561b4404888a527260514266853504ee22845ca94750c9a3e14703411d81de4d5c08e8f90873b1b4445280130022003c01c839d114624949c58617152629a424e8d849527228ca368b03286a11ec3cf88a527261b4404888a128ea0fa411e8d09257a2a3c4fa93891525342611e878706da11ec0a280130022003c52c89fb005e) (ReplayFast.packedGroup 6 0x1f9660b88a319361b5ca788c6301de4d5c4e1429f941e273c14f4721815e1eda32fc0670b2e166c42594a685d703649734279815247e413b881b015e4c7c17585fd0c2e184c94b92290ef209e45e78c330cbe5cd40548c9519be3284313917123f2539439082768cbf09dc40d80af263e02a466f82eb0c2617f494b91f924521de413c8c330c2e2f3c6508b290c4e45c423d92eb250e4c3c45290a1159a307498889e313de356c1f3927314cd0bae66f80a904ee206c057931f114a228c17592970cbe0e6c3f2882d242d1f9613b839b015247e44519297114a53943139171192a2f3c60e8c330e4339741b780ef0bae3254417883116524bac56689ef1ab63c9456a922913ba34641a792750ad21f9232fc0a911464a5c66f8277103602bc98f88a505d647e497592870cbe146c914877904f24c3c3908c1c8cbf02a4451929719be09dc40d80af263e2294175865f192a2f1c60a8b491855197e4528277103602bc98f92af01524a1c8fc8cdf05d6228c12994b90c4e4bac4168831105e1f8c8b88b6f26224c3c5e78c1d18660f9c56981cd062a01c44ae865f13b6109410982f8a65b02bc3d682770c1e24c44688277075e0e949965179a2f2320a996d0fd2a4619b485f531f8f5a0eac0058933061a184c7c280832de109e605492290ba61a5466f91f92b2202bc3d694e504ee4bac4168837107211ec5cf8b19263e46f413c8bc70c2e39f461588a5182a57ec18a83652dba58e49c6531f905a337cac882770736485e5e388a5182a2d24ae5439b874a185c06c93c11c9a0ce213cc47b0ba61a5412992eb04f24064941839b15b63ff46ad93950b7203b467c439b96322e7c5af85d30d2a4bac6f8839b242e25dc80b88a518290e6e7fe8d5b272a16e40d38cf884f31a549758acd158e356c78f8d690b7243643b68df101ca30541cd823304f14c6e62e932b2c75096eaac94e504b642448839188a17f4734a534f4f8152337c531955929ca3d3a749c2190509096e64a825b193516ae9068e730a3e012cb6240af8152337c13b90bf2a46228c6e3844b2ab253949758e931942324c6458c992b221dd49d8916f015e36ec2d59289114a4c6a749d3b104ee42fc3078cdf1022548c01e90fd0cda4bac05495590166529c82388a5243a228c0c9916f239a0ff41f088e3062a0ebc1598acd260a0a1478f836500963a4a98dc315243942fe0548cdf2ab209dc2b8862725d6298c98d88e3158e35a4451955929ca371c85f931f191942fe4718acd159e2b1c7fe8f1f155a2a746b4931f192a326c85f85211d2a32b48ad531f8d2a445298dccdf0152298caac94e504ee3d3e6458cdf015232842b8862725d63d3c45194f89e9f32643ba959119263e5c0578adb15b22b7478f8a99155a32b47a788610a8a456a715ce2b19014abe9578bb717da0dec603531597de0fa4602531198662434641515598224554606530fa016238a979d1cd2d29197e471865f1f0d44266198c8317d64424623425b84b6311a977cc2b11b230ca975d2eb0152337caa252eb99be430a207c40f02894afe3768fa11da5430e86192bf19254b76a1c944285bf0b7c1274e8d90463a32215cbef17a230148c083e908554b4618a933f06763b541f4835d1a9e290411e921b0ca62f72965c315129f0de44a7478d86f233643c68acc9ccb1e9ca4942a5979e30cc1528dfb1cc900fe6418c5918ee2f3c01f8c1ca59357946184d0d8ca6299204bc097179d07260e486551a1a266a961c7f325e53e069618bb91f022ed2961d2c306fe0dec5ea52c397de0e145e852bf91ba31d295dc165077d00fe18a803ea35b46b462c52afad5258c45f752a78d1e021a26dc4db287d47a623d91e91ca94a865ee869f17d54a6e5738bf4a1db43b43165299913a22642b28c3917ba2f045738c0ea51b30342b28c0ea4f331a42b28c76a4ef292c3c5526f810201fc428525f97be37c45ed4107816201e201dc10700752c3e5878c5885c3497c63642d385c20b4c4444a2d8a260a244e98a2d00e21a94add526797c61f8c5f048ef8ca223ba930d44721d549764c28a79147a34f41948588a4a7078430d871aa49f08f46a750f197ea43c434a80a91809492649396baa37303548dc5235837e1b3a35fc6bd0d7d48b629886cea2231ff488846bf8d7e0512550caa1141148961cc9486a43f183c49896f4a1430e0c1b49735193d3d8e6508c8318ee43448248f6326251c1e3ec87fd2556326c4718ad312ba1c1c832c3e3031259f2564cc770bae2b22792c613114a228c60e8c690f1631dc1e480671e4903260998135013603227bfc83d107e0512793cf7f180937e692788e0995b1dd4412964f10c12cb65e48c1718c603bc2e88ec09607020458148ff97ee2fbc6028bed17ea2fcc34f8653205521b66fc8c25165a303a40fc7af1e4d0f2e3fe90830ffe20fc41e87c910760f2c0a24721959a122e390848a879706c40df881b0fb244e4a9c886d08120f8c65688ff0796511c99f83e3103e3c0483248ffa67e328463a8c811916306c34788ff0e3a2b648508a33062a0f2c60150a18aca228c6334cada88e4cfc1f183cb195a238c5638d6911f2323464f87772b8932b664e8c8b195a3f2a832d21b191a301460e8c7718b21c7418a8ee4903f0f8c45190e520ca0bac850921b11d2207c6468c05183a2b3438e83150e89)) (q (ReplayFast.packedGroup 6 0x1dc13b85bd1cea43f4068938280ef397c9d892ab02da02a440287fd1e461abcaeb86b50d62051414b864709d61f248129211032601dc0a18c9b193e30146349599183a1e5c03c80b102262bec79a8c588f2f557c10e935b0f2e2faa0a1ce5f1e461ad435892ab02da2014aeb81450c8e13ac14b87c9204a01dca23819324221abc9d888030ffa1a243e58c991806327460d8c312b063e6405880792abe080c10e814324313e66633811315f6315c79ac61124893c8e0548e5f0d124aac3ec90f30b7a3cd463f8c9f18aa47bc4698ac71ad23e640b68f23032e27127ccc0a9193e23eca2388809e6b1ff49d88e5f0d12200c05490f30b7a3e643ec917f158e2b446b48fb51e6a2ffc6028bf911a619742f08f4922c223da8bfc8e3207a23a491b8cfa9e6b1ff472f8689015243cc2de8f990fb245fc64d8f35190545fe469903d158e35a447b917f116a459c355517f86fa511c8b1516190b21b9a7ccc0a90fb2314c62c88d3207a3e64563511facfa45fc69547cb8fb21f2c1df83e32ad116f672f92ab02da20142de50f3a762200c72f92ab02da20146408c9d21e6315c2dec0670c8e4b143e583bf032606fc6a085bd0d9d43ce6018095078a30c2791c16d242205142048197077e1f2c0b34e5fa9864aaa526c61525d9188630086208e4322742f085868463337c11843479136173423d855f14962a1c2918d4d0b6e38343b686a101460d1c1668a4c84632284390827718e2314c64c8231188243cc64d892988f6173480e8925a802292a488d40115b1201e34f96fd1c751c861188ba316c62c7430b88a5182e24945ff8929288e30b41b2891118e202a468c8c9b2d0a397c01e8541190e1c8438e8f3d100e3ff48e38c989cbf185c4528c17124a2ffca238c2d122231c469180a92d0a326c1b28ba316c62c7466f8c99127a1f14468823d075e2f92691c0a919362e8c5b18b1d248a02cc5b481b4922324945ff88a5182e511c6168365062a185c5d18b63163a397c4888c7d1a46326c46d88a318c6159434f95111e462b6c5f289ef24924b6464c49119cbe24945ff88a5182e511c61686170462310488f8a4b1ab6368456d8e0719365bd44888c99167a359a72fce5f228f228464d511fa65243ce4518c629cd311ec2b2872513f65c4272fd447124a229446d8c2d182e0fa44798bff06ca0c544518c630aca1a7c71d8f2315b22f943d390f3190d364615b80a49a33035c33a859a972b206c7a2479591460eb40f08311223e1e52494c6170b2e1674059864b036a237c4948b3d9932235c99080a918e124a64928bff114a305ca2391ff1859249611886e10c2e3a9c112920724851b8606c83a700a22cf465383388a2f47ac56d442d8ca245821e9c95b08d508c680b86e1085a31c405482772336145c5c28c8707a62ffc38e85711936187c249811717462c7418a82311b42376c519874717ca2e548ed87b1114624a463e8c63193240642b49283124a346474b896e9a332ffc08b898b138f031c1984925840651846c84747862a1c741b3877b124908c6370842d18e209dc1e98bff062a02a41188517878e4c821e9c3d31d1d08c656c833b0dc20eb42168c7104ee2e1464380a91936124c08b8ba316c60c8428b8be5172a476c02587b1114602bc4948c7d29e255346318c991d6a0f8c40d960305ca0944118451795b22a1c4f689c7047a0d9c3bd8f912bde145c9ac922e885b1b841d68493022e229460b8d19062a228464d88db085a2e540b088a306ce321c631871d04221594a18442d8dc2045c4528c171a32228464d88db062a189c20b8b63163a24a449a8c9918fa1a3c328842d190e1e945c288a318a61d1c63195272796172c07a843f14de4614374811d1cd2397a216c6e11252326449a8c7d0ca234644528c171142326c46d8315085a3e1c5f24e6d8ef608f44e389ed150e2b6413293592bde145c736442d8e5e1b841d68d1906421ec42169146a117235c11cc55f13ba08e27c8c23d06ce1dec91f4e699c3a523a68cce690dc12c8e5918ad88e8f31f46318c531f22346452546e1a02e4c3c3d8804b20ae0ebc19d874718e21b843979715170a228c4508bff18a6318c64d9685062a422a370c74718e20cec0da86e11146318c4508c9b0d3e36a248dc9d9276d1d1e9879057036a237c616861f17462d8c58e80a904ee326c3a3893c8dc34c3c82b81b511be30b430f8ba316c62c7448d8c9b127a1b8463882770e8f1d1c9228bff01662da2370c1b5261e415c48d8c9b0c96321c38e8c2d0c3e2e8c5b18b1d0ca6314c4518c630aca4f04370491b8152246c638865118f94c3e450930e9e4b0db479252098e3a08f41b688e5159a2b4c7fe8f1f12ba17147968df50842107c28c81cb24114c3e5f288a5182e08f4616836d036a2e8c5b18b1d19365a1498787c58f8a4e22987d3b117fd4b3e38e8e3b27aa2b6c18d831d13de3c7c1a8945d1be93e261b683151f1148a69678332a42f18bc316817b086e33a2791cc9b182e5a14a888f231a2d34161e78d050cfe23c2286c8db0a19168606b85a08b4f169c47d50a19c9e3a7a845cb63163a236c34f8e351c7632644938c7d0c9a10fa80bc8a5182d3e261088ad4823b1a5451e8d71200235a46df8a6f2036405c70e811c9f0f0d9c7c44f25862a3e2268ccc5318e2500464c4ad5a116471a533cf8711c9) (q (ReplayFast.packedGroup 6 0x32b605492f68f8b0d943e24885adde22120e4c8f31b5102fe05f81c882370dcc08d45c186de17025bec3151fe9079e47981e6964b23cca884ac991364aa255ec5cb206528462eb92be93671c74656494191e64452220c0a90881146e24e851a92071dfc5be48ff96922b22467c0191cc9130639291dc8923172c24840298bae00a20bac77509810176054805c81a702a4a56407981a601e20b4c16900f1058e0b1807882df05bc03c410b821601e2065c0cb00f1033e0678078819b033403c410d82ea01e2056c0ad00f1026604c8078802b00540864115802a0452401cbdd0ca62f6237fcd81184916f60e187128b67332445a878517c910ee0c592ab10061ff464c8c9d0efa511c618843b116913e699f8ca12ae625f447c443b870e0e241b8837d17d22f3460d8c0301aa2b92189c0d70cf6119c2cc419d8096332a0c5c077255605dc40288030ffa1f649d886db092a228c0c588a1267e06746018c7518ae319c65095730d3e4df456d8d5b0a4631148ed88a5186225f460d89c3002203940ee904a833b4cfc3d3819d046218741d7910f114a077447f8313009610ec1018753089613e463b95b318b2194c73588e289f34cfc41184f911c62b1c6b488f907d2361476d443ba67e10d4411843b09f330946118d810d3e3dc221dc8e3159a2b1c4f18d69143e3614607443598ee307462c8c330ca60c541b28a6686274f3403f8313128251aa0ced33f033a476c4528f2311fe10d421d8c77183a31a45e78c33062a240a21dc8230876301c5dc8c251846360447a443b91c62b3456390011ad223e41f490fb181910d662c8c0b226230820cec8a5267e067462c8c49177a30d42ed8abc833b563c0ce843518b62efc73b80c117e910d6a238f34833b3a8c63b8c690ca6301460e8c47179e21ec23d8a3d1bca404a0c5c18b114206720e7cc5711ae312a0cecf010e5e4cfc872893d114a3c8c37f972911c22b345638ad11ab635a47da85bd1e1e5444795843a83173c04397841711424cfc87288a50dfe23845638d69033a062c6ee419d98c63e5c634418ba1ca2b1c6b48f0f15a23ed45668d5b20023c0475185cb1da216cc2da818b1a1a10d427c9137033a117c0e789b314251bfe872933f1e022c945b58c0318ae32046338ced1422306a0c5d0e5267e3c047518117031623845638d691e1e1bfc6298f9718b1062e0c58d0b19d91bfe8728acd1a1a400446786fe90b3451462b449591461b6c3d388052556200c3fe84950c2e035c1d788a128d2594c4684495a55612543a5c67b0c1e4dfa24ac8a50e96172436d8b7100ee1ff4450849518fa31ac61d8c5d14d2320a24ac7fd100601dc36d8b7111423c54872933f0e9617243ec8f6b0ca241245668ac715a2356c6b48fb50dce125463492792dd5125636d8b7100ee1ff43ec88f7092a31047858c62892b216424a4f6b98e231dc61c913518b51d2e36d8b71009e1e9c9558dcb0e963dac1d596bf11a13dae3fe880300ee4ec436d87a70fb2228499f8e2b127a234406f8f35181a318c61183e914c93cd679a869f10da2fda79ad03f2a213c5664c8ca118ea31145e68c671dab176c5344b718f4e2dc273ac231179137cea238c248db7229436d43bb87762f72008cea318ea306c62b9607179a319c4f980ef0ba21a7c0084d0d958e2b446b48fb50dd23c3a383c65311e91b6ea2382dc892b125461c88230859125624a8651226a228c62d44958a8a208c81342dd900601dc450933f2762201495587fd0fb20b74b5e84951a1a5a147cc897d0db62fac619837911c61c1c5678aad1bd2442236dc80311421f643fe807727620b74b5e84951a1a25f4b42933f1db6208c36d8bd5180e307c11e8f6b18464df423d8f8a9a1b4cfc1ae85591a1a458c5f78bd5180e0c541b3924e9a1b15646868b1d16c62e8c1188bff17ca305c7c0823d0f8934362ac8a65a07a2b1c6b49036892b5af499f8f23092a0d74532835d267e37cc73a8c0f17da2f4c6058ed51a1939d6411933f1be63984968842a9be7458c6128d811be5125699f8e7512fa3cd476d88230db630845ea8c07183e36048e9823d204e2b3424a908685bb1ff44508803276201dc3ec8b851e2a112c79182dd1ceb39d44bec97d194139d67cc933f1cea3cd27ccd31517d939d64118edb0db630845a18afd17aa301c73a8d8123a61e041f78315047a0d9c7b88ed7204e2b34394872702f240044f789470b16026c80646db90460fa436d8bd29e6b2dbc5948baf180a31dc5f58c1d18662c3c62c86530f020c548ff83e715e60f9476b80bb104a452a16ec7fd10064ec44508b851e4601dc99f87d906ba0b74532cc7717d630746198c590ca639845324f23963a2d8c5d18c99193608c45ff8bc9182e505c7914f158ffa200c9d888a125562e143d2912720ca0d7478a8b1d16c62e8c64d823117fe2f2460b8f23985a3edc6294f15a76222849558b850f4a449c83287d90ffa200c03b933f06ba0b7460e8c331cc21c1a73acc250abe308272fd62d0b6a39540778bba9bd319ec8944d619e2a2ee45ea8373180d2cb634f8c0d0f2f0fa461142dd904623e456c8add1b422ab43cb878105ba358461291d318411e5e5f48bd923a62f722decf011d464394a6795132dd637a20b5c8a5114608c46298b2d18e1050e3c08bdc81a348dc64140b182d601e203bd2ab2762) (ReplayFast.packedGroup 6 0x402ca23967b0fb2154c48f8f7720ca1afc8f7914b03aa186c782910883ab237c1ba900b1dda38cc8a487af123e154c7bb86bf0fb2221c420814520ca1c640ea924285d70e8c1754d3587da41ea1bace3322923bb446f8a050f5e0dd2502d115203d0dd65028e3322923bb48a58d350bc245742a985c9288e59ec78291090096133c2e791312126086e243846c81ff121c244804b0b9203fc0aa8157019a076410d8db706e934d6a23967b140a452c78291091c66452477688df116622dc65f8773284e0d8c1be900f1fe634948ae9463115644c2692c04b1a6a154c30d9093099e110c06680fd02a92816a23967b1c664524776924f0ee6509c50288b706c60e241be91091fe618548bf4a05a49e22c43bb950d173632143c2877311e622bca2388df1a4a24eca6d88ab0fd223cca23967b1b2e477477687d911be403c9638e85140a2b8467b895d13ae43fc9848e06a1ff511cb3d8eed10a60af417c841e9a4b22c43bb94270ee64ec42e490ff2212177489886d70ae222ac69250ff9c66452477685530dae32142b8804b099e11849318d2507324aa406b80cf2486091c18491a09a4b511c7f98c850fd254345cd8b5b2cf653946cb91dd11be403c96390ff256e486c502823f1a494aa67768e332292424c025855311e6511cb3d908d038607746e29243258e42b47ea852f10a1498e06c83a3120e51a2927d4472cf638cc8a48eed11be22d44598363222a0e241be85c90f5e44247f9917fa7ba012c06c818f120e4b9c9e19654859b1db416687669c6745fc719523f87da561a787c8391e1d38ce24988df1c663fa47529407226145fe45594472cf6237c7198fe909263a94aee900e9c6738cc4519130805b00b447250dd8bce56542c2831b063a290c4a28a2124c500f601e95229c67124ca23967b29ca237c23d88a5201e38cc7f180a920164b1c86e8adb1e3e4af4933932d22ba2d2413c9109097e08d286ed4472cf6237c054900b04ee4bac3c888fb22ba1a24a91866d241a18fa719c8df114a403c23d92eb29ca437493392bd1a222b7471950dda1ba45742b288df114a403c23d92eb1dda127488490131ab62b6c719d17f288e4b1c71950dd91be11ec97590dd223148be99292198ca2419a86ec6950d164372736c31504221d1c73646cd819e0552365c6cb0d99485e49b830d228541e63f4808705e241e43cd51efa7864e5a8a1c55322850bb69e182ec940b429c90d8ae1030228128f5ccbf201d47763fa87e71909474e3298872a233174c88c51458812051288cc5650ca2446288bc277265a4c7a7d3c6c50d820512703c889212e2142305cd511d6908d64578eed11be182c452900f1f4e002c24e83af2d5e30a48ae82351232452c13b900b1fc624447034fa7a4ce237c7f4900f1f4e08f41d683a71fe645fc87fcc2911be403c5cd8b1516b64b1c3e2460ba9ca32143f387e911aa2e6c5ad88df0b92187430586170c3e4574a699131229609dc8a490ff0aba11ec7f19145222e21cc5258a4f013e35c45188d11123a18b468587bf03ee1dc28cdc7bf0c593e9e46f8fe91f4e45fe450900a9f4f237c7f4823504ee3f8ca72914b1dda54347d396ef22920b646da88a318bd3e9ea8688df1fd208d48a582771fc6194c963921a846b3bb446f8617114a22848058235126212747c588d10ee6554a11ac8a322623bb445091f911be402c4528617022e4574a6a8eb515b62b844f78d5b1e3e257411a800b0a3645242e98f0b1fc645fc4d24235a262237c80794e517362c545ad8c851dda4454933824d047a4d346e68c29258e120423f9307046a0d4418e894701ea3e9c669517f91be02a48058b9b162a2d6c8848eed0fb2192ca6986170b2e166c9e0803d01663fcc7cb8c2916d24586452900ea1ff1a5487f80a920153b2e18d8eca82df05bc083515d98f21f8c63d51378c364e3a42ac6a910a944c663087e318bd445688a9130a22f445c7519595141211645059144a26344dc93391311fe5452e62887e3189d452661f87e31879451687f9362a26f2fa49d88c0322630d9c1c09127a01e22947f45115a8be44545f48c3106f2582288ad267224e44546145127a4ce1f8c615911586f24ec47f9cff317f544265e387e3178943ee35f890ea1e74bac6785087831650f2724c9231c9141961849142a0b3202c7e4504b8142480a81bce05106e4c8a819c36b062a4d626b2c8371ac9196e1f4865aa0531a941f688fa9b7b078449b8dbc9aeb0e5c6ba502794ce080c6e74f698e9e242c11582231bd12a0e7b48a8290531a9c41450158f023fd668b889b1e5929a62e68a689f6f1e946ff492f90461e044974f978c2e39f2771c68b1dc64ca2674c77b0e3a375c9ca92f119d103b62ed847b0aca287452585b71a9a03b497a4ce99bae376c2e292ff24e633a27c5c60f00165bbc02887949f034d5c71485d70d2a41620a5c68b0ca6052c55c4f71873609da3b2c89b0eca0d3a7b5c7a92e2924be1bc831507d208f468b8d4f13e2224c4974121841604848144f3583c20e542184f2b8f5e3dda037c55f11ae18bc316915d02be01bc2704f1587da4052415c82b1e1f0fac47c4121912a226444e81209cd74aac4854e658bf64bb20b1c03b02c6041a6eac6110b36463c0674da9a0423752686c71d23d1342e010921699db03d48a444bd8ba612f2665d5b325bd))))) (q (q (q (ReplayFast.packedGroup 6 0x300c8ea842c854308c445282ab12822b6c56c8f1f1b424fb45f487812b79095e66f88a305423ac412b8c05192a457456692eb1f810a864518c690542095c6028ca1192a326c3ee915d159a278c7fe92eb0c1e14846238ad71866229460e8315143e0d949828203016643f46e787450e3e323256bd1db126a2fac71896f48a43228c634915d159a3c7c64a852119350a86150915d159e2ab464a8c9b1942311c7ff8c8291772a4460e42a184ae30148ae8ac7192a4bac1508beb1176228c4528b85183a323405783150e3e49e44c248bb98b2320c64a8c9b19421f7412b8c0525d622944518c1d18d21c9418a8ebc8543095c6028c95193645745668ffd25d6094c7e18c8d170a229445188ba84af45745678a9d159a3c7c7fe8b2916de325464d8d4125d622944518c1d18d21c942909533188e2fac66f8ad71942556464680af1a5210a45d8877518ee1d1426e82a103de0c7412b515d99be325464d90711941452e6c18c04a293511c619514799be3282898d1e5149635c47685127819a041a890ccdf12794456634927921ca284285bcc69216e3072884ca3d1bca4ba2788cf151aa23c4287fc21117a9436673a8c7118fa318c5ff8c172de61e2a85cc0ef202f176c7604e2d984a19446184d419a822284a5c4d41a122451a699cccf14f52a4e60b8f59182922e669984e0848b020c122955e906b1e1445c42e986f20ba41f588351525348e1f6940492db176c78547e5985a09dc4b680a9185a39d463e88a50fc9096e716825a92db183c691901686730ce41158d40858b218443482a3058a25b2744c68b0d2a3a2283fc69d0d4225ea83dc47b0bb64362832c47b183d40fe2328754a03f229c5fa500b9f962fea7f9c4e317a23fcc60044e3976a2fb45f78e6117a2402c11e8bf304ee2fdc4518bf501de17444508c051f32138c974500f91b610aa805cbd117da08f40268bb517de39848078bfb0ef6402c45088a3180a3e645fa80ef1f020d445fc89f11a2237d47f08471052a4602805cbed17a22fbc8058bb4a01f2ed45c2900b97e210744518bf49fe71e14aab442b97a223cc5ff878108553f8e3bd823d2bde4b3a7c6cc050f1b32846198c8d19361e345f54f838b2e2a161e493c2880310048488a5910061bfc17a8a850ca654946058a4118a20fa4a2687dd0c5207a2542cc0f18de5944542912094b33e0c6038bd3182a4d749f28a589f073e0c1f495fb1f1a5c327c1d091283e2a7c56d87dd13de3c7c6158be306da40527bbd33f194232341258c770e3a194c9fc442b97de2fb4730842a86bb25f41ae4eed8eaa0adc6834e33aa262b6c4f7834f069a0fa483f4dbb904e5b326cbccdf17d12d4617195f2940b2fb45f88bb525362f42499ccdf179921b6ac58bb506e62fb23f1c7732a511b0e7c1937c8d672b1c47142c38fc608d46098c1505861b0c307800b009a2f4c3bd88a1183a20b43598c090aa60a5482d8471089636ea359cbb70d86183c0058bd30ef601346cb882d0bb61acc7a28a8d0896282ca918f0b181d1b0e49986c30ef21dec6048bd30c265c0a361cc110e3e1b0c5e9800b263e228c30988a110363034604910718391b0e60886c3114221b460e46c39bae3454a4642c38fc61b0c16183b090db2b644518b5918191ace416879b1eae11c414a8c0885871b0c1b1886d180e1f8c5db8b3f15f23054609885325d608d412987ad074a2fb41618c11265a487c4518c0f114220b47e28ad91b090b0e38f81cd175a238c5668acf15a63ff44f19293153a257439e941d041642949db842513aa0b0c4e78945086e1aca361c86d1826305411a86c30f5a246460888a11146281460e49199262183c46846c3980e4bac5e995bf0d8521b64368773182a4bac11a89191142184c4518c1d11a23034498882d182240fc75a49199232304a436cc1310da24663bc8c0890db1f8c1d883a517da4bac11a88a1183a40f45638d691182228c60695970d121a7c8aa957d10d91f8e9758235114a304c60a87e30f565bbc60388a1183a24644988c11114628164b48c0c9233185c08b96af11a22f4c1d3877b2b7e2d423f1c8a51812304c60a871f0ef2281448c89310fc5365e4518c0c940b229460a8c130e3e30243bc8a05180e185c97582352d5e1b845e995bf17d928164508f8b0fc7228c60e8c11181a20b4883423591be07547f4916111be07547f48fe3140a402c7bb9109046a1f8c5cf8b5f1c664524a23967b1b2e3bb419d83e9201e3fcc7c492671146146a807d4472cf6237c502900b07d20cec0ea8fe91fc63ddc88482350fc62e7c5af8e332292187c77687ab25d6365c8ee83a71146234428d893124ce1bc48ae877b0c9648227f1d4472cf6237c502900b03aa3fa47bb9109046a1f8c5cf8b5f1c66452430f8eed0f5653946cb914b04ee3f8c2af900f07d24adc7f983a71146234489889311c7644348ae500f91be07548934f7791be07547f488a311be07547f48eed1142403c498915d288e59ec8058f772261403e46f81d51fd23bb471991491142402c08b94472cf61f644518e07226245747bbc8a51692403a703c7ab0aa6186444888d11b6f42e40f14a0591be07544508fe883ab237c0ea8a0486eb1094173888c83ab237c1ba900b03aa45746db85d5114e44c26dbd4472cf6237c1ba900b115247aa0eaceed1c6645243d788df06ea) (ReplayFast.packedGroup 6 0x35f499f8d85a3fe5cd26bec2770cda0ef406748cb91964cfc922827691970de417a88e515a6257421281c302b2232c8a6874e9aeb192c3298c5908ca3556067859a9a0f11bc7768c8c9637288c49a83db1635288e4528a22972b0a644634a2387b6311c2378c8d1446183c4518c6908f6214c12b86db0e1a32845f5879900a21b5c5d78b2916de307411e8a7f179e1b8460296f5062a448c99f8c7724f242f4393872915ce30cc17a855907c60f9c1f28b9508f21dbc669881b128e1f3c3e890df01320a442228d0698df37a49214b9586ce2a1c5478da113ea25744728ac9084a19644d781d095cf183c3ca4a7f983a31a42ed8a7f113222745734a239146288a58dc8a51635288e4528eb107b6311c62c8a23179e179c5f5879914ff31a460e80ef08f608f4809926d14a6226c4fa90b69447214c12b846f191a1c341ed80510c3a228c452879518b2328413b8c770ca64cfc6238c6908f63074ad98eb117d61e645d78b2916de30cc4ad8ff711360db411e8ac91a2e0f9c1f2897b20fe20941eb495b94fe4af2237c85304ae11bc00dc01b19411ede225872f04ae311c5ca83d288df1cbc23788df07b6311c5f5879910a61edc4ad860f2a46228c93c8a23180a53cc6ba878c9447183c1ed8d83114a1b84837495b98b209dc7bb446f87b61cbc237844b10a6095c1ed8c4717d61e643f58a2311be1cbc30788a318d231bc14882992786166c3db8e951e8a11ec53c881b1a86256c74e80791aea3e32637c3db04ae1cbc4518c69089631bc6234d0588961cbc623829718df2e546be4a2391be1cbc12b8c4711264cfc13b866d2a7a548c451844b241a31a439e966f14f205146a182971afa206c25f43db98de0f6c493893512621e342b743db87b615ba4a0c2991a050f6e51187ab04ae31bc1ed801b0f1b2fac619837919363234650878d0fd6225c57143db94461eac12b83db114a2502511c619029a360c8878d7514463012637c6190f4a31bcb80914b029931be3d28927126a24c465082570db63edc3a7827704064cfc45284350add288e5e7804d183a2fac66f89410f5624c490f82952e023164238953f19192506650832104ae53cc36d87a52e0237fc3a7893504ee080c99f8434918f1f4488e87d483c7228499f89271a0905360f18ee702990cd634f8c24829b186445288d1029222840a68277170a43f490e80b301be4b24ad688d3066a5be4215823114322e6c5ad8b1516d11936867884e829b186446888a1029a037e9d880de829b05244508619114622944688363029a39d4b428c1717ca31c463180ef1c7608f49fa414d9046228499f88a5029a14d43268c2517ba3b6c17a87811c711936451814d0a6a19346188be918ce0bd43c086c28c9b228499f8149114a19349d8842a8c9b22840a488a3114a19345c28dc7243a4b249be8f7510a328645f0464d8c9a1a7c9be88510dfe0722428cad91b4221446ca8f75181519366068c23062a1932438c653102121465ed880310231a7c4d246c38d86219a0f1c1491022228466f908703c5204630c81492df20f7ca1e86db1e71078e1508810829b1864468814d0e221c6c4638850829b44e430c88d1029222840a687110e32192c0c89243118e133c26684430552228c293852f03c62cd4b5b823125d621c433c8a2308d921c64528c6f06b9053630c88d110e201349d3814d0e3651447738149114218644a04c6f81be1f3c52c494186ba192c34488d11aaa037a438c61910a34384154c61911464efa0a4c2a90292250430c87ab126223442a9885125821c440a681d903ba438414a8145088637b4697846c90a3052466f827724790aa678489310aa618643d588d11282416c0a687190a5a1c6c0a488a1114609dc36a81bf03724ea20a4c9410c321eac49888d10aa60aa42ce814920b50aa649887ab1146250430c88d10aa622842308c6f052a05240a690fd28d21c64154808300fe1b52154d47319ea13b4b3c885110e20aa43ea4c6fa56a020c29794729283154c49887ab0c32013445181e28c9b31245848c5b171e2d3c5ed8653129d10b6450842d093a24c490080df2e4d10b6b7788a1186615bc4508c8319be0d94216972d2222119c101923714ce148613b933e885b320c66f92eb192a10b491b8fb12d3a2b32216c42d0c964782216c365204d0a862168571054242a421685710542095c452864d0a4243e2326c5710f4a443c13b88a31d2231ac87389408a43095c118842d0ae20a846a0852082874bac13b81430801148613b8c6f15ae3092216c42d170a315a216c7a5085a14848878257170a193256bc3e920e2374c7f2464d846235044528c0b18a230843ee83e91fca43cc56c4521970a3132216c257046235045c2827718ae312c62887dd08590a8612b855f0a421a3c32682a112823bdc64983151711250611887a525d625047b78ad911461f749e58c608a43157c12b82311a822294975852115ae373c3298fb3158e35a499888a317ea36143928e31862a26126e7cad704ae14842af8d41114a1e9477b8c811806443c18a897d1fca27ec56c4ad784ae148411888a50f4a0e9c155816115ae3204887828a95af4bac3298fb314b22b3449a8f1f182254cc5ef45219a8222943d28c7b1926443c32995fb24350a862af8d410f4a4bac347864d0a42228c1508941192631842e58e9a8a43)) (q (ReplayFast.packedGroup 6 0x325440a881b1c1a11ac54380b31bb62aca40bcc69179e013c1b480ef050608cc8118eaa8d271eb41cd804f120d19de34988a5102e02a43368c59193e1a4c33b8afb115631a240bc84d0152327c40b867719061e3424780a9117521360548beb0152327c33b87852a751a4e3498817815200ac40b80ec8d271a4c05489cb148609dc12b884d00cd290e0548c9b0cee332464f49cb8152326c33b80ed17d62d5464f4693815219dc4e58c9f0d26301425195d700ce279e45d8c82939702a4076848f04ed1a4e05486771396316413b8c9f22ce320c0548c1d0d262fac3c2935a939702a460e806720b2123c62380ed17d6327c3c3935a927f2bec634448f80ce19d424748bba2ce3162426c2270e59205e3d3802a8cef44e405493b1180a213405282270cee019c13b8c9f0056205c3a6484d81da2fac1c08c9e902f150445780a906420e0c1c0963f2b322f3c5f5881718b2019c33a866d044e34c43c648178a8202a440b95d711565b6c6348c470f064f2240bc571214512f625e80a48f274744367863e8f1b511c64d878d188e1e4c65e8c9e8f333ab464f4793993e320c2f785e123762f3c62c8793191a4ec4b1f8cc68f27119ca45963f19911e3664f8c9b1ea6320a396c077014911ae2cd859d238a11aa0d2c95112de26a44a5843703491c0e99f90d111ca32820b3c1970326059c27581068b8719b48f145598fce41e2265c2b728b512f610e8227248602c4a64433598460cd440b44af91ee10b447c4401abde20e41f593e286f31fd469995c685c3371c170869f143231d2150c82313490a2e30c8d82828739d46298c71182e1c1c631411fa88e22949d887a504ee047c0c58378823f337c99f82a10f4a03b48488401023e0a2c0a18c7088030a2c6298bd90f02100208fc28b1ac2157c3298a5917ca2f24b428c1711f22a7c11e8adb1d36279c80089ef08960d4408f858a885b2cb476d437fa1123122150d3b119be0a843d286db04ee0de63a7874d03fa118c463424b9fa6172c22586e72d324792076c37904961e94076825706fe1d3c3a68463170a4ec40fe8277118d0dfe1bc80ed0db6095a076c56f19be32841bc824b01da2e14068852111ca2b342578bcf2e6a0c54391842c86f3092c9d88c0506f2184ca238c3306fe1eac4528397991a1c745f5877b0422307450f85c313ca112c4e58d111f223a74020847109950dfe9d88c05288e337c3c6437997d632349d88c0501da092c8a38c8304ee46b463b8c590ef608445d78b2916de237c290837918660bd464d837f2dde0d8c1cb803e85eb0bd455c437f96de2ca45d7877b18b2320c13b91ad11be14841bc8c33161e31dc38e82112dde4d345e785c90c0e0dfc42680c12912291463490e5063221cc51e8a43148e400422d8453203612046a18de51a36272c4d18f7326a10de6108837911ca56fc5338acd0fee0c6418b89e324524e6a0a5c14b18ed12de1d382771d1e036470c446f979e31a460e8c33190623fc65542f59d722b32125cbeb188e092c5e788a308dd09963fa87f712de49cc58f424b9146311c0768beb114a307457386170dc230141b3824b19be3284132872f0f2608442458acd22ea30cc50f8e5d13ca325468d8d1126961f6417a8f25112608f475542f58c9643441de8b4084cb03b44528c1d15ce1b846028beb06ce228c1258cdf19420c5430b8c47191a1e7c7cb8c3304ca4bac64a82dd183a0c541b38c8318d2174c5d78b2916de1f6469788e302ee34645668ad118ee439493c89e313de356c45d8fb523fa24fc99a872d225e12da16ecca10e9e1d34101846514ce192c86894a71a321c0c086426595ce092c646879f1f2e30cc4528c1d0dc230145f588a318d2311c3fe9111040607f43c3823d08f62a2c50f424b81da229460e8ae70dc230145f583670c2e228c6418c4718d2174c5d78b2916de326c12b87990a8a511c61982f5047a11ec1258c8d05ba09942ac8755014a0f9422590e5097a1292132cbeb18660bd43cc820303fa09943e889c910362aac8fd4a8b8fa22a2c4f24ae79146311c0768a7f924a320a2efc5df18b1249666f8ca118b231a413b8c77124a4ca21edc0d90671092e11e836704221d1c8b94133839a0e1409940ed97d60f6c623824b0f0e03b445286e1179e228c53f40ed87b6311c5f582af1936092c3c38051180a487c3cf8c8d0422228c634847b01da2f3c4528c1d15ce3a746a28c3281db326c634847b243e1e7c646871d0422337c65087870dae2ebc5948b6f0086176c1bf852b0896548c63b8a2306560c5c6748a8701d9288e23d89e51bb63444076c2cd01d914ae3c38dd92361092e2958c59055e326c66f8ca112620f6c13b8c770ca6092c60288a3144632343cf96f49447311c5f5878718b21c7466548cb9c623072125c8a3055e326c49888a518b2337c650827718ee194c58783db188e2fac3c38c692b6629fc23d8bcf2d6e1e7c1258f3b1d3914ae1ed8c4717d6180c30e8bcf08df1e1c4528a7e855f288c45f885304ae11bc646870d144624d49d888cb0db62c6c0fe8f1d0fa214ac42782e3055e59f258dc8cb0032214c12b846f191a02945ca48cba762214c12b846f191a1b6c429825708de32343868ca11636341c4658d7518ee09dc6be90fc9197214c12b846f191a1c345118beb126a30cc6028b1b07b6328402888cb0166) (ReplayFast.packedGroup 6 0x1e9c0208028801f00a4076800f191a1e9c01f807704ae010606f8918807f03b4014866d014a08741139128801f00a4a91866d01da1cbc996920d2a7a4744b2b800f18d234143ec8f1d088100a6068807104ae326c01f8c8301da228c6348029191a1e9c24a8b710e9e1d34623821d044e112c232877f24863ef48858a210b3629cc33b867f095900a666f807119361dd438e88a318d203442b88c8316522dbc65087eb005231dc8689279267e3d8c87282f51bf23b5c9fc8437025607c44528a0f0ec23072014c071193632843f587750e3a228c63480d1007e320c07680410b2e166c225873d150226846ab8fbd188e11840148d1920ae05749218307127900a606888a5183a00fc2cd80b318d2320c5e78029229105763d883af1a32012c0678e932485049e15182c505ee2754513897709c20574348863081a3228c0768127075e320c01f8277235a31dc62c807104ae326c5b78baf18d2538c87280d111a2177c623804b19be328449e852128be30141528c8d0e3a1dd455c82f527f22b345cc8abe854b062c9e58a4b264a3b34826412798b22f3c45180ed04ee439464185e3235a01c412b8c9b19be32840938c8d03165c6c4528f2681a301c464d8c8301da1e9c3d88c8d1c7a311a038c03f190603b466f800b00e2316413b80d1161e0b74152839d18090b760388cdf01a2148465088e511462b447da8acd200200fc076807104ee31dc62c8cdf1942320c63494df1d9e112c29a8abb124a311a038c0ed007e002c6198cdf19421eb40389545192a11ac4518c69114a30744428c4708f60e6c6028365062a11bc02085970b36112c05995e7260a32343ec82dc88df31a46418c7721ca44621cdd3c10736181a235c071007e11ac23783c90cbd11ae01f8071180a11ac0208597217e166a235c0ed179e229460e831519be328401f800b18660dec64181cd00e23254aa2885304a62ca45b78baf18ee434429f85fd0e0600b453380bd15a22b4c1f283e712ba109473d859d05f2136c22589d513ae25dc67b85370fce1412038c0ed007e002c6198cdf1942320c0388683179e229460e88ff08d51a0e038853f19be00fc2cd8607a40e1a0a29fccdf21a24cfc076803f001630cc65080b30bfa036429f45fd99be434499f80ed007e002c6198ca108de14fe6c28c0488df03b401f800b073b228c452846e80e300fc020859b190601c45e78d1921060ef45858feb019e0e7414c814b82e655941df40718082229460e803f0b3602cc076800b1866320c1b788a318d200a44cd8ddb1ea215ba01fc0710c2e4ec460288a5007d049e6348c5904ee052a038c56f0c0e451a01fcbcf183a17246418b29175e15c42fe86131f5238bc623887b14da27f44ef8999143600fc23d8c1d179e0da4641832101da094c5948b6f175e080c0938c33039a3a1c73d8979121a10941f283e700e2334c4ed8cf705f214fc3bf8b31155d049e23d8bcf06d20c540768799024e0cb2256cc8318ee4344989403f983a00fc2b886131c5e12b4623403f983a2f3c1b48277007d12b65e78369062a17246418b29175e21ec75941278166320c64d85450efe1294256844b024e4454020859e90f711ec077836919ca3794806901324ea41ec9dc94f68c0f181c4518a7f188d181e46f86130c0e187c068887b200209dc566870295d734bc405964095cf147cb694a8b88961662399c7870e4a1cca52ccc4f0ca631b2521c71d18bd272e5b38b2119a914ce2218532920f1e8c9da49038a525b4c3aa48e98f460c341c982848d2f0a9ca38869691771eb457588d0909b345c11e8d1e904f183c3cf8fb91a61205e190886d17a60da45d9479980161eb41d5830d0c2e184c647473388f620b46e446978e66495a182c305126e0784218913927751a4e032868481ff02a4020878d01521a4c6348677191a010464f87770056575c3368c590d2e17a42f28bcf188e22acae2804b0b9208941d180ff2e2600646f34697815219dc64680410f311a4e0548677191a010464f87770d2619b4b354693808202a43c64041815219dc646864b01da229460e8041193609dc33980670cda328464187eb0d260e6c30b83af180a1c743ba88171ffa39e478f8e951762112c101859d016637f46198307114631a434b8eab188e08cc2a285d308f6524240bc0a90cee32340208c9b04ee19cc65087eb0c9639fa34bc7b100961b4c04185568d2702a40208c9b0cee323413b867319421fac3368c8300ce0a7407688a5183a094c3258b6f0c4e45c45e7871d0eea1a4c20b83ab060e228c63480ef0d2e311c3d8945f180a0c541b48e7f1ffa27bc8218bb08d2f1514481847b104e209496b869712ee275417b8eaf15562aa46ad8da125aa404a349cc8d19361dd45e78c8319423074619846b039a0dbc3f5829d01da094c5b785d701de0f2460288e91bfa4b6c5be8acd159e02f429e854307ce3ff44f78aad22ad0106020827688d7228c63440418cea11ac05488a500ce19b406f80408433118491d859c808302a466f80ed0c26002c6198c8306121eb460e88a318d222145e785d701de0dbc0e683c9180a2df41f192ad239a1674230810d0432591c14282330082122e74c900c88d702a433b8c8d0e3a229407680670612337c65087ad183a192c62388a30ef231a406f8693180a205c30b8f97091630cc56683651e62))) (q (q (ReplayFast.packedGroup 6 0x12b429b8ba30f5e0f7c5bf81750116278c45a877717364bb45c585e10bd22e5c5b986351cc6136c5d58b7b1706234c7a8857f005914de0ba8cc88a4317ac45b45058a0a2e5c5c385eb08d514666c68b928a0b2e1c0ba88b707be2dfc2f88b730f06136caee8b8289b705d406e8b771b7a33245d142dd88d60f7c5bf82dd095b17240ba80dd16ee01b4035806900ae014c02a8baf114e2e3c2e785d917162e1c24a8fcb22a512563d492ec891705a4921446f922a3b9a16ec3e905b9116ea2c946887bf05d445b8175116a1dcc06e8b7711562e3c2ee8b730bb22e1c02585cf1716172422d944717060f7c5bd877728422e6c7058ba288b72e5c22d846a87bf0f7c235c175116d0fce345869522e10f7e1ef8b730bba47b21efc0dd16ee22ac5c785d50b9e2e5c1128b8a82eb05d45cb83df17060dc45bf845b11661dcc1ef8b8306fa2dec1b180dd16ee3ab4a0c8b9a87bf0f7ca2f8b7b06d62dfc0ba8b9711522ebc1f9869523d90fce0ba8b9728be2dec1b58b7f11522ebc22d808b011e1bb44698175172e0dac5bf8383082e01ac0348a7114da356c6b488fb11ee22ac1f98b8f13f217544cb88b30eb6469a22dc5d523d9095e328920b11c905d60ba8b7f06d60dc412b417582ea2dcc1c1838904ad0a8e3ee8d9a82eb05d41518cbd17450a8e1b1817505462dec1be8b8301ba2ddc1fa8dbc858b1ea4a0c42a381ba2ddc4558b8f058a0a8c5cd844183365062162c8b301ba2ddc3b98d250efa2e8a151cb8705171e3ca03422581b208920bac0dd16ee511c5c1838906e20df45b98b7f16f622ac5c785cf02ea2e2c112cea7044a51a2135c3072c39078e18382472c39037606e8ba705460374a128ba681bb0b140f18ba30f02023404780dd1556219c411826791422eba06ec1e317461e0406e41f190461b0a06ec9c901b9078e1358b8303e22dec0f18267170e1e1c14588a329410a2e1358b8303e22dec0f18267170e1e1c51289cd01bb2e04046808906ce0372133c08901165bbc45188a516e6562c5c78b7f01de08f424541e396f601a4035805500da014c02b85c9114a2dfc1b3823d03c65bbc4518b73171e17440778b8b201a2e144f6874722a5078e4528b7b170e078c5bf87490b9a174c5b98b8b1f162e5a0f8c26b1706094c4528b7f05162e1c02882670b9207c44518795171e176c5b9426784d62e0c4528b7f05162e1c11e84410f0e0234044808f1142228c5d78b8f0b5a1ccc5128b9f139a4444101826685170e84045808f0f560a2cb7788a3269a22845cb8b73171e184c5d7869504ee3a8c508444180d201ac02a806d00a6015c8a9871d0ef622945bf823d170e228c5c785ad08f632ec50d426b84d60db45c0426bab9e02340448a0113fa27246b4826b0ef62e6c4508baf088222941018b7f047a098a220c06900d60154036805300ae444467c88a51d0a2dfa135c9c9011a0224135823d17010e7646a839c886b11842cb43df9b462eaa1cecaef2b9d0b76a238b82858b4ec45bd42a3870e0e0412bcb8328be2dea0f8cb970ba6078e4518b8e82eb17742e78b8b01b22dca0b8cb5326fa2d3a0aec6a70d46316a076c0fd020d037e0b8956c81a308ac3a74071a41e08dc6fa8519090501061fc968c807f13ac1de95772bad00a61e290828037239432c865712e5003e0768029001e18648ed87b119be328400d804118b209dc01f87230a4231dc12b8d95158e229421a88cb04061c74646818b0e9d0106076800f19be32840ae8c9b16e232343f5802923b630cc00d88a5183a0d94190861900824cfc92295230166112c5978ab28083003c076815d16e2323438e88a318d2337c6508c9b0fd600a48ed8c330036229460e8365062a18644719305159a02cc92287448037003c0148619180a36a401480ed001e1ec430c8c05074a234449882570f7a0aac6468c9b0eea337c65087eb0e3a228c63488a5183a2ca45b78baf18b209dc391852118ee1acc3298d43130a4fe44708175063a0c6c22d8453159e252c5568a2b20fe26cc2708df8801f15bc00d8029008224c412b8935001e03b43d38cdf0a4232844528277086a062c89540418036337c650800f01da1e9c3918c59188e00a403896bb114a17243018bcf183a31a41558277180a11ec63b80c12026344c501403f81a200a200dc00f191a3164623802901da228c634827718ee00fc3d68c9b04ae006c32987eb1e6d00fe6468c470ef2003c13b88a32b663ac463488a5183a037c62c802901da00fc24e92491eee326a01fc71d188e1de423d8bcf009e03bc809926d2c26292a007cc47005203b4007815d1936095c01f81e30546249c65088a3117a31a493c877f054a32340f887eb00823012152c74f043a089c63742a3801e00a40ae825703c600fc64d860f188e03b445288a301be3074634927911a21dfc3d38c8d0e3a07c460283152afe206c3e787d1241a165c15693c283e332340ae8c9b114631a4014860f07be32843f587b71f050576014860f01a303b449888ba80e3037c468403f801e00a40f1800f007e1cbc75d88a324f201c4602803f0e5e337c1e4881880e300fc38e87d90052229460e83152512112c89c951880831c7423d802901da094c5948b6f124e24d46508c3319e2238c5438acd174237d47fe8745250a1cf418a8319089e26fa01fcc8d007e062c12b403f81da) (ReplayFast.packedGroup 6 0x7ee66f8b6b0c2e229459f8e7d0f222d0a0f8c035006e208c5b2877082eb02a45b78b570d2a09dc01980370b7616e444a889d0ba6175c5a38b33114a2cfc0ba96ef19be2d8c5c28b6b14322d6a0bacb6f006a00cc5a18e2107d259920b2c035006600dc3b9816516ce07c45ad871d1bea2a1c5468dd7141607ec5b187ab168e05d45a5826716a602a479e8b6f2a462d5c2e986950b71099e0b28b67006e00d43b981f116b637d45468a0b006615942dd82578d3e228400741fb83e22d6c0b2825716cd07c60b28b670ee600d401b879f0f4a2d8c5a381fb16ae174c0f88a1b1a8637943b68899246107ee0b28b670f4a2d1c3cf8b630f4e1dcc01a8033006e228415788230ede2a3450581751696448c0fd425791422dbc50c8cdf16d507ee5a985650d3e16ea0f8cb470ba6440a0bac5a30b9a164a0b2c7730b4600d40198037115e00ac5a9856502ca2cec0cd85c90bb2173c2ea85dd168e2d2c5ab8b3302ea2d6c6fa8a8d141616ec344869f16de07c42a987af295e57da0f8c8af16c61ed4a108b4303c2248c1d482dd05da0c1c724417582ca05d459d4165833622bc0158b530aca1dcc01a8033006e17242ec85cf0baa17745a38b4b16ae2ccc0b28b5b1bea2a3450585bb0d1208943da8b370aa652bc3b58b4282cb173c5a585dd166617645a385c90f421ea4233816482eb1dcc0ba87a903d3501c5a341758ee635fc59b416582ca331459d4165966e0e042d9412d8636257a06ecc0b0b9e3032047c0b1020d02364168e67087a07a2045d5b5186e1794624408985220594921406da31603cc884406b9e7e319a034cc0d176e302c60780c10ba21a7c8e94057a7622fda02acf011b39014e33290f4803f005400f92050091005602a805300ae01a4035806d01ba2ddc00a8ba719be2eac12b8b9322e209dc133860f01122e1c3d8922103e205d2044c257172600545d3827704ce548c22590fd016602340fd8b8f0112022c047847b0bb6129c51289a3025a03bc5c04267802a2e9c12b8b9304ee337c5d59171011a07ec5c780dd16ee2e5c1f985d72c5629b46b48eb51036208c5d1931f17062d245c0425799be2eac0fd8b8f0116023c46b8267172e0fcc12b4267811a045c66f8bab03f62e3c00a8ba701ba2ddc4508baf0d3e099c2e4860f0c322e2c5c3804f0ca611ec5658873173603044528f2916f5099e00a8ba711422ebc1cd808d19be2eac0fd8b8f04ce192c3298b8b03e22e8c50c8ed51736464c5c341f1802a2e9c4508baf01ba07c45bb4267802a2e9c4508baf073603745bb826717160e745d181f1801624645c188a5074a07c21cec015174e22845d78cdf1756235c0fd8b8f1eda45aa1cdc015174e03745bb87730f5a108a133c015174e2e0404681fb171e174400a8ba711422ebc07788f51d822dec1f48d831705023666f8bab03f62e3c00a8ba701ba2ddc5b9808d171609dc5c9865304ce2ebc34f839b172e12741508ba2873707ec5c78015174e2dcc04682771726099c5d7869f1716337c5d5865301ba2ddc045808f0b963b3c7718a71170e40046ad87b10c3e012c48e8dd123c9099e00a88a1174d023600a8ba704ce0e7400a8ba70c2e03745bb8cdf075e02345d1800b12622e0c452839b03e32dfc0f88b7a811b337c5d58015174e28640468b9b0efe0f7a1d7c39d002a2e9c30b80dd16ee0ebc46896af0ee6108e0468ba2873b00545d3861701ba2ddc1d78cdf175601a4035805500da014c02b9171073a2344b5787a702e90e768b88015174e185c06e8b7719be2eac0fd8b8f073a002c49a8ba3172e286489a8b9b07bf2e145c3439d802a2e9c06e8b7717263dc45bd91710c2e2e0c5c081f199be2eac469808b06ca0fa40f882d39db200b20f8c3652b9e37847a8408d83f62e3c046808f03e107ee00a88a3174d05d68a98a191745005602a805700d201ac0368053002a454c3bb81751169005600a8537174500560ba806d00d601a402b805300aa511c5c180150fb21ff44048cf9073a2eaa00ac42701ba2ddc3d1801507be0b4c0fd8bae85a7511c5c180dd16ee1e8c211929d16f507ee48f82d303f60942211c01504660f7c5bf842307d252dc5004427972e511c5c184db175e109c4538b8e89b7005411983df16fe05d406e8b7708460fa450089ef2712459c5bd8b8b045222dc7539690895b17ec2338dca83f707ec3a7446b8aa20512211c3df16fe05d4046808b07d2108a213c5d508d50b7602583a903c213fc9e681bd03760bb41838ac0802b11ac16e83e307be2dfc0ba80dd16ee172400a8b8b0bc2173c2f285e9172e2e3c5c38b73114e2ebc29b8ba30c6a1ebc2a99093175616fca578b832cb2109c50089fd0eee27bc6b48b9b214e398c3ae938916f5005600a8b830b9212b45c38783084d12b606e8b7700da01ac034805700a6015424a91530eee109e1ef95dd16fd00562e482dd07be22bc06e8b7707ee0fe41fd8145115a14dc5d1830d095a2e5c35b8551084e52bc5b9945f0be22e1c24a86210f5e485c00a8f4d04f912b606e8b77061a17ac2f78b8716e60ea48d042dd82ea03745bb808d01160b74282846b095a14dc5d1853f14022b6c21182f117062e7c26d8b8b1b462eac46990a711f6206c344802f198214645cb44db811602340ba853f1402108c5c185e10bd22e5c26d8b728a7f14142e480dd16ee)) (q (ReplayFast.packedGroup 6 0x7843048037271d0bb6168830e85bb46ac63142af915e22dc93594da83d313ec2a341718062387480d838a82cb234c89d4131837e1b5201bc553295e0c1435b86bb028900d60f0913680670adc9e1403180622d3c4518b6705da05c459f803316c60bfc664403382e22cfc0988b3306ee07a45ab8033284a2cda019c3771f962d6c01a8033006e22d43c18b47055e2d7c6e68a8f1a2227d456e900d1d0a0592157c031169e18043d187fd25da384c5a59259167504c60b88b3f02622d5c17f81e99f962d6c0f48b37106a17242f085eb16963bac5a341e9806a3f2c5ad8171167e00cc3d181e906a240341f4816483d300dc01a8fcb16b627c46888dcd116a22dc5af87830bc21ff416e8b46826305c459f8131006a00cc01b82af03d21dcc3c187850eee2d1c59b8b5b00960e6c1ce835113e227bc6888adb1b9a2d7c3fe8d09110e4ae45b5439d87c60fa46de8b4287372cfc1b1836b1ed62cea17fc36b06e205960b28b3a855f05c42a98b470f062cfc0f4d5dd03d10596a2f8b42826304c4157945f167504c65a1813116ce00c45a782ff02ca3f2a17fcb4302622d9c0188b4f02ca2d6c17f8b4b02622d9c5a182af16760e6c3b98785166e3c148648b32873704c445a8b6685ff04c45b38031169e0e6c7e582ff16b50e6e5a18b6702cb0dc40b242ff82622d9c45a88b70ee61e0c2e482fe855f0abc176cb6f0062229c5a742af82622d9c0188b4f055e0dac0b242af855e2d0c1768b63126e2d5c0988b671f962d6c45b88b522ce17242f5877316960bfe9768b46855f00c45a788ab055d0bb60988cc916cd0abe01b803502622d9c1be8fcb16b62cfc71289ed13e2376c6888dcd2bba50845af877316c61ff4133d6b50e9d05c601888ab169d05964558b3e826300c44518b4e806300c40b888a116dd00c60b88b6f006204c45a98565006600dc5b3877d0f061ddc5b18b4716b6099c5b582af02ca202c17692310b76525c2e7868916ae47bc5a542ed80622d9c3bb8b5b0efa2d8c0988b5302e22dbc3c28b3702ca1ff45af8565149627ec1768b3b062a22a459f42ed96ce08a49d6836307464fdc59942af91ae00dc48f8b572432525a0b2c26716d600c43bb8b5b0f062d1c0988b5302ca0abc16ecdff16950abe46b85a30b9e164c329906684cf00c43bb8b5b0f062d1c3be8b6302e22dbc489958482e300c40988b530aca059401a8033006e1a7c2dd8a4b149e36846888dcd16be05c45b3877d0f061e143bb8b63168e2cdc5ad87fd253a3f2459d8b4b04ce2dacac2892d15f60df45a1426791b6460a0b8c13116a6159401980370d3e16ec0b88b5719be2dac12bca4b1b4223ba0b8c03702622d4c2b280330d3e16ec6ad8adb0b4605c401b803502622d4c2b280330d3e16ec5278d111b9a2d7c01881650b46206c4118b63126205d45ad87790ef62d1c59b86190aa61274b8181f191a236dc44741759262062cb9688870aa22c9a018c13116a615940b28035006200cc01b817516ce337c5b582570b76292c5278da1144234446fa876d0ede2d6c392881b16be062c3a6844b11422dbc4118b6311de2d5c49888870a6a154c2548b46835b145c8b5417582622d4c2b281650b4600cc01b82ff169622cc2e485d90baa2d1c5ab8175150e2a346eb8a0b0b761a7c5b781ad16b607c4a11844b1ada2dac46b8cf083e31f640f8935516d507c63ec8b5b0fd607545b1883b0aa6247c44341ad8b92059497641758b92059401a80371bea4bb45ad413182622d9c0ba8b570baa22cc0988b6702ea2d5c2ea80a916de00dc01986950b723ab45ad8035149e34446e68b5f00ee356c56d81f116c623b40b287830f0a2d1c59b929d167622dc8d490ab06c60dac5998b43167e012c4748fd5028a075c08084cb209d05d60988b6702ea17240d68783168e186c59988b7071207a6a238b42835b05d40988b670b463e6c17f8b470c1a2d2a0bac13116ce05d47cd8b4682eb04c45b3817516d606b45b183c7168650841e68b3a835b04c45b3817516d607a43378035006e5554495855316b606b43888df516961a2454685cf141647920f4c77d0eee2d8caaa8b5a82eb04c45b380a916de05942d18035006e05d45b18f9b168e099c5a585cf2792164c45b87850eee293c59b8b5b1a2237345af8077242e4a740f442678cda02a45b78267105a2d7ca9e817516c604c45b381650b4648842a98b5b277e1ddc45985dd166659540258b3b152e2cda133c66d02ea2d8c0988b6701522dbc46980371f362d1c910855316b61ddc6fb8fcb1a222b7445988f70bba1a2459994af2caa07a65a1837d167505d60988b6701522dbc2d1877d14320bfc5ad8b4b244207a2098c0a916de059401a8031006e09dc0ba860f2a4619b4225813116c6208c1338b33055e1dbc5468d5719be2dac50c8b5b23262d1c2ed84aa855f1dd43bf8b5b23262d1a133c82302ca00d401b9655114a443c59d8b3f16860d9471283151d1a27c44498d110ee104c613b90fd016619b448c8363114a2cfc0989655167638946c98f50826309dc4528b3f12320d8c87e80b30b4600d40188033006e2ccc0fd8b470bb64d9c098889d201226620fdc93104ee19b487e860f0aa64b045ba818d01c64a3a0bac27701522dbc0b28b570d2a05d45278d5b1a222b6c0f88b6303f62ccc2eb9199006a00dc83493b11675) (q (ReplayFast.packedGroup 6 0x68c45288a1001e099460888d3114630341ea881b1d6a2b646d0814b1f761e4a0a5c069114a01cc1ea814d182e0b0c7bf87cd029622941ea88a3181a206c1328c111142003c75a8ad91b423fc21eac3d5114a01cc034814d182e0b0c3e895e1114a01a40a68c1700e60b0c1ea87cf09d61f440d182651146115a247c59f0b36184c906445799820a6475b910b011d0f560d188a500e601a40a68c170586228400782651146455484186750f2605b43e541a3914a01a40a68c1700e60b0c0d193db09d23bc20d1c01500622294034814d182e01cc161883d0a0e304c38e88a1001e099460888a322aa234c6068c0f251a19441ea90cb0f9e05dc3ec8a7b1dae2b1c6b48a071be2387431780a7034625221eac8a504ca3044607865111464a34450800f22aa234c150c4d10c5a03465068ad111c901ce45288a304ca4554608814d182e01a4450800f11a630345c28c090ba60a8460a818b00e629ac41e8c0f251a1f3c785865109a23fec5254073914a0a8460a818b029a305cb968069170a30243cf82651822228c60688a1001e155422b8073055609dc06880db0cea0f5416b88bf0b35115e2e98c0f164e3c2c40d860a80e72294034814d182e0a8460a91111c9a2294034814d182e0a8460a972d08ca062c888826511461e4c21e81fd0fa23dfca23956500e510f625e8227043a3adc31e92432216041a150c015114a099460888a3181a01a45c28c090ba611ec0a68c170f3e2284007915511a62be4392882d16b2441c56d8ad915be1e1c6ad8f1f1b422a647da8bd3265247f43b8912d181e123c80c8a7d12e6016c4e98a2f253e1f1c27b84d10a0e1e4a132c8a5029a305c034860f04ca0a841d8c43d1a5d0a8613288a5029a305c034860f058610f48414265914a053460b893100d2228c1d882651f6e154c2538e070586221c41e80e284cb0ec40348265051b1d3c30782b727865a2206fc8a3118e1f442138f7f01be436c93d4265914a30241d8814d182e24c403482c30e96099448b924284cb2294609877900d2053460b82c31146303423d82a117da183c36b88a1001e234c40d8f7f1bee344456e85c3051a303c9468e7d0016099221ec67b26fd0ec645282a117da053460b86d700d2228c60688a1001e1dcc3d6879f0f5600f460982c31812303c946826506ee2054b20839a86ef22941bb8f7e87374ecc40a93c32a31099600a80310d3e11ec38e8bd30422234c57c8817176e010c2ed8a230a5634346b192d325fe115c227831914f2099457b42a1914a053460b893100d2183c450800f11a6228c60690211ade2edc13b8c1305861c7484182a10ee61eac01e8c09181e4a342ed869f1e164e8c525881b1462432c9d984d11a965462150c8a5029a305c034860f126235bc48c8d83074a0ec213bc79f1a5e242a0a6c06911be22944518c0d1142003c4299611170a302489a8c110c1e05345f682ab20421b849218bb704563b5460782bb0149053603488a51142003c4518c0d11be214cb088b85181244d4608860f1046234c190814d181e109c87e9123231e09dc47b86890c86411c056884b030e2ea486d4277914a237c450800f10a6584403488a3181a2e1460491351822053460790fd0efe11ec56d8f1f152601dc26580a4829b01a445288a1001e228c60688df10a658445c28c09226a3044307877f08f6234c313869f0aca45ac76a8adb15b22edc78f8a3108b62a4c402957705221344463862d0c96463a034c8a1001e22944518c0d04ee302c60786530d3e01a41508c1680d3005401888a5114622840078277073630246068c0f0d3e302c3298ea311a62be49d88bed087a304c0a6918500d2304488688fb1c3a0ebc4fb88551f424632034cc0d181605343d58277181e24c42a984a7176e01a406084711cee220c3ec8e06894f1274b778148829b1eac2e585d118222edc498849d2dde053221ec8a5073630243d588a31142003c13b8c0b181e194c75188d321de22944518c0d1142003c607869f26fa021c40d8c152e5a062c0ba844b0f9e30447e984d121d90ebe00a803111a6461434f865326fa23ec0438e1d2052254c51783af10e6479428a8a4a875f0054018871d0d3e194c469875b08fe0de42708df90c5a1fdc5068ad11dc10e6e45288a3181a22840078277181e1a7c60586530a460e2e2ad8a4a851b30342578eb50b863042110c7871c1901ce4528bd31146303446f881b1142003c5c28c090f0e01cc60891551d6a441c2e98adb1132356cb3f40738c1e166c8c79695015a212c1468221219e539a019c9310f3e5be41bb88a3114201cc67a86d5006501ce38481912d3e490a019c9310f3e337c38c886f0e9a1d3c019869300e611a21bbc61d00a21e5449888a319be2284040926f03b20e2c1bb88c507361c6438a886f084e4cfc1d791110e9a07f4b6987d4884f19b402e43af99be228400789310e2a192c1ef88a308460fcc40d83ae884700540188b0917ea2f6c6118c67259630321f9c01500622fc46228b0117ae307c9658c0887bf00540188bfb18261bf458a8c2917c2253c64543af897e344456e84ae873b1c745f78bd50422351a1cdc8ad0c3a01443ca81d9037e06f40dc969502a10dde0ec89310c3a055c1bb88d087170764498861d074e5adc0ab837790ea06f438c430f8c36418a182d3c325610bfe66f8c1a806f) (ReplayFast.packedGroup 6 0x2602228c031002a3b8221fc015006257c221ec0150062125a031c01500c5109e00a8031238d0f56018801526c90f4e018801525010f2e018801528a905f6018801502f90e860188fd886ef005401892d2841f00c400a820e82f300c40bc434980622b22169c01500624a52161c01517210a86018917684f300c489e425b806245f2127c031002a2e32111c015235d0866018801508a1001e018800683f700c44a641e78062251a0d1c031129506860188944833300c400a8cd2830f00c400a897a829b00540188976829700c400a895281bf00544a840af802a25ca02dc01500b502b600a896e814b005467b408f802a25aa02ec031087d01060188942807b228c02e8041084e548c307808f294e00f415d9668807b228c02e80412a46109c04794a725d6112c30790fd19be228400788a5007a411c056932d014a052490682d90c7e1a24acb916515b608d49c040ad830e463c92190db01590296047804119be228400788a5265a068443e80af276245ba047c041011e228c213953d00ba183c87e88a1014a408481c83bd00f2490c10f864d22bd029602088a300ba43f40c990391146109ca9e805d0b86051414b808f21fa337c45083bd2a96511c3e8969509961934056408f914601743078427011e01dc891918f22220a947b481fd01bd023e451805d0c1e023c24e87ad123207ec1d28b44811f228c02e860f2a46023c68c84a706ee4eca047c8a300ba548c213953d256a183c0268295168a483481091d100e73dfc8654041a762337c0479447114601740208b8500d22284007807314c624f49648dc720ae3e0404b4073802a01a445288a3114201740208b85288e023c05283150f6201cc00788851c564abc469814d1852309c57e8c23177202c438e80ef0bae27840a5881b1efe3ad40cc8adb13de356c4ee834f27724e820a6c031002a01a4450800f114605345888c5d1b4e2f0a0a6c015006201a4450800f07d2234c3098b85114605345848bbf16d20734169414d802a00c41f488d3062a38a434a8f8115b62b64ab48aed178a278c4f78da10fea1fdc96c9019214225aa052c7b1001e2fd45fc916f17de22147c08bb4811f511c451805d00822e14450800f114a023c325867307be0294ad6916f015f28643f240a591460174047806700e6228433982912266192ca23800f114a420c40a81a31fd633bc40d8f7f0c6e18ec127906b07fa390cb2383e3020e033c90d8e2a811f511c451805d0082184c5c280691142003c45288af0b3602cc0478cdf002a00c46e38a6322de56b4964869511a6270c19e8b68811f228c02e80410c26166ca238073170a337c0a58f7f02e65594b4a4073a762228c02e8041170a023c03987ab0c26197c66f92eb1142003c45280af110a5bbc0a681e70c9602942cb41e7846a23842118ac71ad2565c34a8f5a829b1eac451805d0c26228445280830a9e2c0c1279643254a05342628461021a0adcb23414d8a9e1214297810d11160ae4b2340afa88e228c02e8041170a023c11a80730f565394975861300d2228400788a511c62b345638ffd1ad2565c34494d5015e1674225873d0ef602c41f488f924be09e48bc40b1984e3a2461140af8cbe019410c91cd0c86192474083430b2a147c262408f808201cc3d58cdf25d6228c02e8613170a01a4450800f114a53e4645959111ee2b640478c030e8e2fa4442800b1c55023e25b8e2b07424d32039c8a300ba01045c28f4f1142003c97588a319be01740208b8514c6371c34a94f515b23684aac88e2808301cc15d80731b220102039c073114601740339693011d02967398792811f0104451805d00ce167c2cb88c309961d4a039c0411146017403b80a500e6019c1de8b0b248602bc06d8223011e02c475b94c8815f228c02e804100ee01cc0338b0b0f260ef4052843d248608b4b30816d246a59f2039c04100ee3642020c073015e096c400957700e602bc0a68f7f1036337c450800f114622943e6817300820efc1f181bf0c86192c90d8c6729f2322c62281e704cb3c8425f425b80e602bc0a68f7f1146017403391d128b6123a0a6c0af00e6052e451805d198220545a6924302da191c0c9848e815f337c45188a129ca052c0578c81187631e48bc8c7b0ef24c6a0a5c07319be228c02e80691142003c4528c6118be319c61b92970ef20534344930d150e2b643438fe502961e5a0a6c8a318be337c63388a118c233ac00740af99be01a4450800f11461a540578c8b188a564464994950ba61de4945944d0692399a057c2351142003c34a92eb00e6228c02e88a5015e052c51f959682971eb4005911707560c347cb8f85009e3852057c2351142003ca728069114602bc741800f1e3e2d6455b40af846a228451f800e80e7337c45088a31b8e298c03980af04b653b2039ccdf1142298c4518dc7001e462402e8069029601cc30b80971f02511c964414b9142003c34a8069114a192c0a594472a25052e56d8adf1ab63ed478c907b1ce901ce66f88a300ba22842cb83d3241a42c2034c8a505fe229445188a1001e234c1328c1122aa052c607928d0ca20a84452807300d2053460b82c303460a4492188a504ca30440a58c0f0ca2228400788d311ca22941328c110296303c4518069181a2b346ad93291812065c0c986130b35068e3ea87d721060f2c95d8f7e8297)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2462018c063126200546b7803d00d2228400788a3029200c45ea8bdb17ba2f5c5d983e9217100c60318149126200546b78069114600c462f8c29178a107461e403180d208f4031814905b2229449880151ade3584450803d19be4cfc007810f00d6307c61c8b010061043e0318149114a0054307902100d2228400788a318463de4b39881b073501ae38e823d1ac24a6423d92bd150e2a346eb8a0b1c02404c5dc8bc100630fa420085be802b228401e806319be4cfc3078069001e228c45280150c9600c424e8f8b094e0f7c21182d907e601ac5fb8af5262a2fbc5e88e61080208f42df406b88f61c7401e80691142003c0358bd517ba4a842b2850c80d71c743a39710806300549e1829d0c96018c66f88a1007a4cfc3078069001e2294018810f082e002c185806b009a1a7c2b2811905b2046c5f889eb176a2f4423d85db2ce1046e18a881702362eec5e28bb302b711ec38e90bc82370c54077811b0e3a227c51989f514960d3c83d823d17ad046e5f08749187904663d58553052a40bc29782a8821f183c03180150c964f0c14e803119be01a4450800f021e1c744f58b15191630a42958bc4821f229495780152786192c0318cdf114200f499f8069001e228c087806b17de2ee434f8565062a4f644ee83e314ba056c952410f99be24c41f4810f17ee300c5da84e30d3e03bc184902b1d821f642ed914317e1043e1f48315021e4f547ef410f87d23fe4102403199be228401e933f00d2003c4518c5f18ce2fd45df83690062308c1f483511ff20464016403180d20da44518cdf114200f499f8853001e105c005860b17b500560318cdf114200f499f860f00d2003c45188a50b2e166c22580b3002a00c462f8c2317ea3e2c0058bbf17b608f4108877b023646c2018c8a5114622840078069007a018c66f933f0c1e165c225859b01660054087849d1f16129c61482d90062307a087c8a5114622840078069007a018c66f933f0c1e165c225859b016600540358565288e2fbc61492af062a1c7444f8069062a3d9a035c0630c1e00f403488a3114a31b46128bf71f16002c40b8fdf17ba08f4087401599be0d4400a806b0d3e2c3429f8bf686a32c24633853f17e900561f4841719be0eec10288fb13862b6c56c8bf715ea27ac5fd8ffd13de356c6d085652c0a16ec00a847b13762fc421584a7255e0d42215c75f230e1d02102cc8b18ea300c38e8565062a081446643bb81de22bc19e83e919be23ec56d8f1f073a14fc5fb89eb176a4f5424e84a725c90e766458c7518061c742b28a9080c7183c01e80691142003c45188a5115e511c0318cdf267e371c17092c92a260fa456c8da1085645bc1dd831513860d94325833d0b3602cc29b839c885710aca2388a119be003c45288a3007a018c170951315b6356c4f7806925920fa46e3860f20422a142cd955b012e03bc1b7895906a2176c11991892486118403c821f2c8d10aea2388a119be003c45288a3007a018c170951315b236849648dc700d2546432593c307920eee1f4916f062a3bd41cecc8b18ea0d7638e93d480c7183c0318f13124e19e436488f080c72e14a23803d1142003c45188a5267e018c3d382a50fb2062c6a09507095d018ea2388a1007a4cfc5c28069001e228c45296bd00c6318c6118bdb10460fa41b6823d095e353c56d889b1511018e5c296bd288e228401e933f0c1e01a400788a3114a0eec9d8842b06ba0e741188823095e2b6c4f78f1f2076156c120823d17aa2bc403184da8ab73f6c832876e873b2e14b5e88a1007a4cfc034800f11462294349855b07390eee5c296bd288e228401e933f0c1e01a400788a3114a230446283bb20425adc73586931a8203ac2adc23d0b510eee46288c106c65af4450803d267e01a400788a3114a10acb7c835d062a08c441184af15b6278c4f78f1f223609b41dd83e9085a307c5ea8e3308f611e42ad43bb90460c541dd8d171a9e4f540318bd48d2f319c6228bcd0e92300a349cbdb17ba2f945d98ed517ad16a694c869f285a30e46388bc12026208ca66439d970a094c03488a1001e228c45280eb10462c746318e7518824d1ca7480ef06e6010c2ed83770672266466640eb847a23dc56d89ef1ab63c7c3b4903b0ede226444d839d161230dc5df83731a9e03ac3b283ef01ce15ba1cec23d08f6397c5dd85a921310b866e3869f05c231c2087c747021d04b6077837306a100c623d839c803700c40964015802a006a093c031002a049a343c01513951a0e00a86968cd70054551465f802a43da0d2c031002a069232dc031002a196a31ec0150062288a2acc0150ab118de01880151f49188600a8fe28c1700c4736460780624372301c031002a36ea1a3c031002a0d1a2fec031002a342a2f1c01500623e222efc031002a1f122e0c01500622b5208ec031023916fe00a92ce8b5b00c400a8a2c8b27005401891908adf00c400a8f4a85df0054177455b802a00c4676455580620054966453f806200545b44537806200548f9452b802a00c46d34519802a170210ac0150429145600a8cda8a1700549c64271802a09c2282c0311d3d13fe01880151a7513ee018910489c300546d644db8062005428544bd802a00c495b44b78062005496c44ab802a19aa24bc01500623f9a247c031002a5aaa0fcc031002a07e222bc0150062) (ReplayFast.packedGroup 6 0x2c75180691142003c45280170066018c11e80bf186e307c61c8bbb2b1a0fa434f812d1dfe397a031c8a300d200f4450800f17aa0fa403140bf914601a4005803d1d46005400b8033114a3584450800f0f0e043c5848c5b177e308c46d85e700860fa405f811518c6337c63386530262317c38e84592baa181c1bc808e8263228c01e8c5b19be319c32988a1001e01a461183e911b6002c751879f1d3623e440d8175252d043e0188bb917820fa4403403397b22ef46248c3500631e1c0874017802a228c01e800b00d2228400788a504a6005c018803307d204c45de8c4b208a405c61a413180d2228400783e9007a04c45e08807177504c6ac680691142003c1f48e3700d200f4450800f00ae03bc1f48ec0825f337c62240339d460cd457e8c251772307c6108c291496293c46d869f0ba211ec22c871d0ef234346eb8d7114422b2c9a4873d0e8208fc9198655054e0852018c017002a00f400580691142003c1558031184a2ee46108bef0d3e2922018c2ab002e0054005803d00d2228400788a3114a0fa46c38011006256340198e35178100ce1f480ef200a3b045fb4031960a2ef42958bf2802f094c00a88a3007a002c03488a1001e31245df8c23186e179c00b8c5f05562fd40608d8706a1005e62d88db184631245848ea308b21c743bc8cdf18ce194c25e8ba50b0a0de4adb8a450fee400418d8acd1e06085200ac8a3007a002c03488a1001e005424e8231104600c462d8c49184630dc46d83e911f22b6c7fe80171b8e317c4938501101e318200bc8a1001e01a4451803118460fa400a849d0462208c01e8c5b11b623e456d89ef1612002c75188a50f4e0aac9248bf5096e005a018c015093a08c4450800f1046228c01e800b1d4601a44528033160a30846258c3507d24df43bf847b15b6399c80889ef18a200c438682ab002e12dc5f94033802a1274450800f114600f40058ea300d222940198c1f18720fa434f812f0f4e492471a8016825f30e48c48c3d0e3a14341e68bf08067005424e82311142002c01e8069114622940ad85cd08f6127411888a1001e208c451803d00163a8c36b8033025e237c09888db0d3e354c80e4131961a12ac636412fa67e0b847df40338b9a11ec24e82310efe22840078823114600f40058ea300d21e9c1559249267e461447c880720222b6c5868c2517ee0d941e540158c3a002c01e80691142003c4518015074e04bc49888d10f3e337c01e80691142003c45188a500660fa42168c23183e308437f8acb185100ce45288a31142003c01e8cdf002e00cc6118c25183e201c610403380d2228c450800f007a018c11e879f0ee6337c99f8ea3006620e441b81311612316c6248c3718be194c38e95d506f207f46fa8475040a40a456d8ad91ffa368424d8d3d1e06083a102c1870332006c05289dd159a3c0a0feca871a22368456e8f0320520652098c06911462284007803d00c60db466f933f0ee61e7c0198837107208f475188a502622c346368c3918961c74aea847b0b9a49b44ad80f50cce19940cac14d011d04c63cf8e3b15b63ff44f78f1f1bde345c310889b049900ce47c8adb13de3c7c098803306da3fd2098cbdb1ef2317a097c2312d7a208c09783e9022904be7518c23184a2f5460f8c210d3e08f423d85cd07ad0456411811518b62f6c46d823d06da3a3409788f8822b00cc411823d06da3e7ca16937315b627bc78f9014802b002c01e80691142003c45188a5002a08c4b5e8131062a003c411815b022a308c5ea8c1f08f60d9c426415b801e0fa476d8c23183e29a46104131a01e2fda08ac92f00c72f6c019cbdd17ae201c5ec4015914600f40058ea300d2228400788a519be4cfc00a82d9002e00cc08a871d00c6307c5f88b010979018e0318bf517ee201c5f9411594b20f7a031c3151d461c74519898515b229e447d8e0106fe12f487f8d3c80670fa498a8c2318522f5460f831502b500c69ea880720c1005e633897d18ea31144038c56802b0144005879f002a34b469891110e9e077466f861d001600f445088a3114a005c0a88195222649945818130802f006445188a5002e01fc840906a802b005426581fd0c3a014445188a51a5e202c0ee822d02a241ac08a40158f3e002c3a6846900324532005c03d114a183c0318931002a2e143cf80310016081424e8aeb08b61d343a790db08ca0ac406788890066166a102c00b0062018c00a879f1262183cb7c83b1054901ae34b8be88017228c450800f00d200f400a8b85006222940318f8b0c1e002c035826919be4cfc1028a53151e09dc1468c37187e4a64392889e851b05245ed903118c109de5fa8bf7176a25b45f842699136227418a8bf517ee2ed45f88bd1250e1a7c3c393a2840b183c031800b00d622947c58031002a2e14451820517fa1c94502420593ea27343078063001622947c580150f3e24641b18b8500d2228c1028c3717762f5c0778fae840b183c031800b00d2228403588a51f1600543cf891906c62e1401e8cdf267e228c0a48bbf17b6010c11e878704d2080c41381931a61052694c847b02921d2485e8725178d052623d8bb317c603bc2ed8725154101ae03180150f3e1b6c1464031802a018c307902104ed0056031801500d6517c018410f88f608f407785db06e6404c9368a5311364ce2035c7ad074a)) (q (ReplayFast.packedGroup 6 0xf445190e500d2003c4528e2b004e3a8c78094cf00662f045dc8bbd178624443c84027914a002c45094471146337c7158085007a01a4007806d017e009c0358b1117f214ac613406d914a002c45094471146337c7158085007a4cfc034800f17822ee45e1806d0f21009e190808500162284a23803d00d2003c05f802700f223fcb05407981de309c61d83e9202d009e04288a100d200f40059447017e03bc66f933f114643940078613012e192c328859b0b2e309c06d846107d238841b7807924862b6c10f89ef004e591a05fcc6b11fe309204bc0971eba309a04bc0ef0bae0e2c59540859146337c63388a1007a4cfca238c2300164304872800f1eba01a2037c52523e101ae12b878a80a3194483383150ca2174c028856523fa11dc59584bb00d601b66cf8ad880d703cc6f88e1d00d60d040c389e3034607cc948406b94e205c2028c56527aa28cc4ee83f1149629bc56c878b02e100ce1c58ed2803b3c044724011914a2284451803d001643940078b2515b601a400889dd1ab600741f48c270e3a4ef46148b85183d007645288a1114600f400590e5001e2c9456d806900222774570895d13de278c86c801d17f2309c3f78365125e03cc9b78041143d00764ee8d5b1142002c451803d21ca01a400788af0066007419e89c315f900764ee8d5b13de278c450800b114600f48728069003a356c4f787290e4e068407983530b7500ce45088a3007a002c87289eb170a4ef45f8401d803a0d9c1b28bd5184a4ca438e8c1f16e230a200ed08f0ae20d34079801d184a4ca438e8d17183e30a45b88bd4803b261c98c936c802f345c0204011964a2b844ae8adf1f6a2b6c4f789e315b2003400885650ad2159c6358b0d184a3b6c6388fdb119a0d942708823047e16bc2d2936f263214f40d0808f26be13d428e40119612317462d8c2318c642ec2b683e91fb623341b28823047e4dbc0d081fb132a4c6404785430c9e37ac86381c701f100365fa856517ed002e00883c7114600f40058ea300d22284007808500da094c019800d00a2005c035806f062a025c3c3801d0ca603ac62d4097986e30e43838bba80df2fd45f880311769007645288a3114201a401e808500da00341298051002e003c005933f006601ac436809700de08f4751801d177e2eecac6811b08f605243cf83d7103605d200ec069047a094c451803d1d46228400788a5018202fc61b801d0bce36c42c38203147a44446a1828c817f23d40188c3880df4cfc037800e812f08f41298ea302ba043c5848c5b186e2fd45df86530d4a0c542f380c100864d9c2c380e707a628f2037c2532d7a02fc9a3400d807a004449a800b001a443c03784c3247a494a037c011001a5bbc0f083ad0c3201b41298085126a002c45188a506224cf4322905308620bb41df400d806601a4036823d04a60214008800b007a228400788a3114a0134436800d023e0b848b78dc7012e03bc3878700801b186449a87ab0aa6003414a811901c614b42178718806701b41298085114200f499f8011126a228c0058ea300d2003c4528c4906fe2fcc019831506ce01bc822804d040e27b44f98a3314161c742dd8c4f08e20a5408f406f875a5bbc0b0962280db00440058ddd010a0044451803d00163a8c03488a1001e22940368c5b18ea2f745fb83ab23b630e423d806f119e1e9c887804f17825c4c80982031496376c68e406fa3b62fdc63680e11432050a036c085002224d4005803d00d2228400788a3114a01b48ed8bd117b62fa440188f517660eb4b77816110a2050a036c0851142228c007806d17ea300c4948bf080db02140088935001601a445088a3114a01b46338bdb075601bc46787a711a2443c2e4804f177e5c4c0608203140635cc68e406f81c2371a036c01100d22284007806d188a2f5c32988f51776443c24e87a7231101b6450800f0d3e01a418a8085007a4cfc00888a300163a8c452847b0b9a148c9a4946513c2292c39287291bb601b46458c9317d2062c3d3874f221e080c42c406d8b9a35c46dc8a310d3e194c501845500da030c00381fb145e26a4037410f8d3e4a8461c80eb80622f0205fc82301d5005e00888a5002d02161e080108067002c00888a3007a3a8c03488a500a200cc00bc61d0f290046451803d00163a8c03488a1001e00445828c2107d2337c62b80150d8d00460088cdf1142003c01e88a51db6309458688a300163a8c0348c7500ae00561b2842713de12da008c015001600f403488a1001e228c452801107d210b46118cdf002e25f2008ccdf1142003c451801118461a7c00a803d001601a44528c31002f1bfc9d88bef11ea2ee425381c880234ec466f88a1001e236c00a800b007a01a445188a5002e02146338011073a129c56d84f8810b005430c800b007a228400788a30ca6021440d882302d624c43d58553094e07c2042d21b001d005e66f8015001600f4450800f114622940428931094e381c00887d90316194c00b882d153d0216450800f11b601a44528f23104623e456c8da1010a0c547bd40859142003c4528f231046236c47c8ae112ba2b646d08adb13de278c08f87a5114600f475189dd13f642ec394801703161d343a78463044e087404c88c7248607fc04281770af64abcb0393172c66335c031c1a1011d005e6498e3518c1005600a88a3007a) (ReplayFast.packedGroup 6 0x5c20cec04b074646e4175416b981a0dac0b58c5f03171ddc9ad416ba5da1ea43d08bdb16aa318a06cc8af19462d8465785c902d603645ae818b1dd62f6c54b8c5e8317318c0b58bdb0316585461140d98b924f041c883db01b2531411781972a6d062e457818b28be2d720c5c18b18be05ac54b8bda831722bc5b0839518c605ac5ed8ca30b920f6cb438b5c82e34ec45ae416b831622bc65185c90b3a32bc0b887a918be31743d78c6314861dcc0b58c5b04a622bc6518b0909262d8465280d916ba067420b83c718ce430446b87eb15720bd466393f9159a2b3c109820b0646277455690af074215ac2b689d903420bdc5078ce0800f001c509419d98c65084611418f91ba2074435842910c60a7c095418b995e05c43d78c630f52317c0c788af16c2012c1cc8ca30b921184921818b01b2033c5ae824704d652fc611418b8732055497381e301f905c60c788af19462d8465785c9031605c20c7c8af16c232bc65185c901ae063c0b0417180960e640ba81710289062e4578b61195e012c1cc8ca30b9204040ab815525da075c06c8c5f18462d741be8fca82d722bc5b08caf00960e6465185c91a3200ac0b8817502d60514080819c82eb012c1cc9243012611840ba824701fa1b320bac28105620a0a0b8c24905060bf4921416b915e32bc01585c919462d8468c804b073205ac0a2830103c905ae45780191945059e8708eb70d9e06cc0ab4161873242320a1c3870702050c612415d8f5e34920adc2e521f505261e08c2482870f045fb4133a70a23e2098d4a90ab104b666f8c74823f061c4e082428023227444b8d431bca004208ed243055a231a08dca31149503ee0e68385026603ec09a411981b2337208ac1cd218e1ba427885090bda02940fc410f8f0e30da084c0d9071e17fc19c40ef8f460e34a0c40eb8822104a071c78517ad02363d09196804f1df40718725104602340758ec9004e2a6c54c8f1f15524c9a075c77d15b62b7478f8aad264d038e39288d91046548447b8adb15b23c7c54c87670a2221aa046c8d90efa208c04680eb1d92009c54e8a99159e2aa445988e110c21b740f440278efa009c07181ab030e270446c8823085240f45668acf1e3e2ab475488b510c60cfc0fa8259048503ae3be8ad915ba368454c8aad11662384435886109ea1b8c2a3408d8efa009c46c8823146a023482e40e391b22992046c725142a05340d586a91cce023424140278e4a236441180e315ba4bec91c82c9004e5942071c823155a344443182c11d5101ae6a0806a81b70e341624069978a177462f403d846a238a00cc07f02e601e400c80e3007a0a6c0df83c9299100f666f803d01c6036c03494470152170c0b9807f1f4e22ac015926f1b12532449d82b30576222465488b52ba5038e03c84eb23a2019c070c2bb2aed036e03c801902e601fc06d84090535036e0549545288e170c0348079003205cc03f8d8901c20a6c1f181bf036e0d0c07180db116a1dcc45b82af237654d45b08fd724bd038e6018c3118ce42ac64040db95b2368445b80db0b9254d4325843481c3327c0198c9d1fd22204ab440db846a2382042c17300fe4a9414d816707c101ee0a9815104de0eca03cc17300f2190c3398069299202a495283f900f60a4415982b72272170c20481bb07c6192c03f8081007a24ec3e8881b010a080401588ad0c9a0b7cb3c96c30bf6171c25a828506c602fc90d8c9d1f96322a05fcc9f012f3f2c646408580f605cc03c94c90522190c05492a507f244e43e8881b081200f4339806907920acc15b81bb07c6192c03f81070b22033c0428cad00560944aa3881f1fe621fc90d83971865021605488ac80f301ec0df81bd00f101ee0408a37037e505427791d080d701ec648406982e6020401e806900d64a9403394c923a206f4277807982e64a94b3e806d82ce490a035c06b00ee33bcad083bc80d7006401e806902e601fc14d406982e606fca64806b00d205cc0df94c9037615040db846500ee436c083406b82e606fc32194c90b2a01a601592e080bf043432340558212041a028c7e90fce023a019cc7f18ca591434580a918e5009eb408aa8803b43a45f3915118310046a0785b68017229445188a1001e01a401e800b21ca337c99f9447010a009c0088c81186231d44be8e290aca369456d8adf188a40046ad8fb50c3e007478087c318ae017c4b88ec7049603940e180b3118a054a00eccdf0022002c6408085007a31d42b288a1001e511c99f88a512fa36946228069186238a456d8033170a0e72008c085288e002c01e80691142003c0088b1118d6309c2b283e9003a00cc00a8bf8803b2284451803d0016439466f933f288e003c0348011184e388402a8ad88023009c08b80850016228466f9447007a4cfc45190e500d2003c452801d184a38b42b280111842172c08e930b1ab64ca460f81c911ca187c3d58ad11f6a092a008c03d288e337c00e8e2d184a2bf40138117010a002c450933f11464394034800f114a00cc5f7831500a2004460f8b850a3630a47c38bd4803b02144508cdf007a4cfc034800f0f222b646d0801d1ace00cc01386171142337c01e933f00d2003c5868bf711ca3b6429f4033804e185c66f800b007a34e200ec0691142003c042879115b236840058cdf007a4cfc00e4027810a002c4508cdf288e))) (q (q (ReplayFast.packedGroup 6 0x1d02096c12d17ee002c6399447184a0dc445b80d5001631cc2f28c390b9e316ca238c250bd209dc5e0412d825a511c612800b18e60dc406a8b0d0292173c62d828d05510526a238c25001632fc63940d598960354a238c25001631cc1be815c81ab035461c800b1c1231ca06acc4b288e30940058c730456303c1b8829b18e2511c612800b18e622d406a8777029231b45ee8f0d095a34bc10293c28537303c0058c73288e3e8c612422b855a08ac6368c7119be31d450c829a849b10d4126422b855a31c4625822b0576081c625422b840e119c3aa9447184a002c639822b28422fda102c7a904090ab6625860d0aa60ab463687a108ce133c145814917ba464c02593c30412202c8cb42ad81b6002c7e58c7281ab036c0058c73116a0354147415d82ba2fda145c0db001622d4639426985c606fc2988144844b0c54981415f8aa61e844434089852e0a44044814524fa122a03ec3f700f90526005878518e5050e3fa80a481b7057c0a180db189605740a4419d866e166a0aec00b18e60e1c1c48bdd044a2f0206dc57102be0d8c0058c73033a057463683c1184a0dc460788ab01b6022c220415d82be002c63982ad02be002c63982af02be050c0ce8363001631cc4558c5b04d231c40ae828b187106760058c7317ba0e1c0a44143801631cc0ce814317b906760af82b118da002c6398c6b033a312c2f083c1184a0e245e0819b21910ac60058c730eee002c6398c6b033a3d24625419d8016057c639819d055f303c1b88148833b067461c800b18d631cc1578f5318e10abe0af8c6b001631cc0ce8c3901de3944636419d82be002c639819d055b0ab45e0419da8be18540ce86f0855b0e240a4415f82be2fda08ac6150f5e0452155c2cb023d057e0058c7306fa37ca06ac00b18e603544248bdc81ab002c6398c5b0556035445b8afb02be1764625880b055903560058c7306fa0dc41c48bf7181e2f0411480d515c9057e0058c7318b622dc57d85c901b21764625815f18710ab67e48c388557002c63987730f42501c61c42a9914e31da152c3e703310a7e3d08750853722a463b42958e52068a146c65b13c627bc7a88575096d09de0058c7304ee22d43b988ab051a2f7402583a32e2a0a3e3bb8c6c851b002ca128c7284ef002c639837104df22ac607426b86fa2bea134c00b18e61e2462d800b279231ca12dcc6d0152323212bc0d9116d06be0de81ae849b166c885924284971e0c7ab42318e3a37d4166811e81d30c6407480b5232908be0f3825b089e1cf2116cc550abe27ea10fc24107ca0d2a0cfc8570c06107c0cf8424842b0dc41f4820f0db23882107cae112ba22dc372842084131e84233860d0aa6081c26782270099081e306815fa786464a08ac1751faa051206ac0d51a61027646981e31312269c77a8ad11f6a2b1c5038acd13c623ec1f68e1d013a000418b815f065a0cac31880c70412045204ecef5158e281c46988fb07da38740f18187134e0e84317809d152a0c640af4205844e465a0ebc1d70fa508066a89076838b07141f68dc483ff4a8c29f41fd981629040fdc3e90bbd07e68148141029907d617992c283e7026c1a641f18fa2401c44641e983b204040ab409d813a3bca0f2c65d1ed9078e8148e1d0331078612384b883af13a40a241d59bbe0534b0741c98816437a0ddc4450e9906de4e8819882e302ec061806282d7101456040d9915e03642ea816b00f24ec45ae838116aa31f20b5c079115e4ec45ae80d90baa328c65785c9152e3bac63c4111830a041a03cc8af16c2328c03c924301ae03642ea85c9036e2f7a03cc0d90baa2f7c66f91b7053a172465788af194605ac8c98c7916c2012c9d88b5d00f231ac08881d502e2464c63d8c79009606ec184919318f21ddc63d8fc5150e22d41b1836b234230441198fe1115245e20ddc7771e364b8a0b8cc7b0e3e33ec5ef8b110ee61ebc63e8f611f8a2a1c5548f592a525944a10847105820bdc36889d70cae1964052411181b2175466f85c9195e22bc651816b23264ec45ae81710ee61ebc53188b506d604420b8c079115e2d84657804b194617240b88ebf1fae2b9c26641718b9232bc4578ca316c2012c0b8846125c62004abb41718b9232bc4578b610096328c06c85d502d6337c0b881c9019e06ea0e4c065051e420c2ab41bb8b9222bc65181b782d6166a0b8d1930096024c2308d5500ca0a3c59a9083108a298a03cc16b115e2d84657804b19461724015817100f2438484f40798b9232bc4578ca316c205ac015817119be02a48c980d90baa1e4c2758a631002166c0678079091905c68c981710f2613bc73984471fad05c6025809321c216ac31f416b915e03642ea8b6102d60ea41cc8c1102e2337c06c85d5184e192c45793b116ba46dc86a8cfb015223948dd8ac707d23fe46b485a682e322bc9d88b5d01b217545b0816b0732304418a83630c96328c65785c900ce19fc63591b70aca33ec47288b514ce2b343b989dd0e624bb463c416b915e2d846578ca30b9205ac92181b70b9232bc4578ca316c205ac1838171037600ac1ec90d48377012c2ab808302ea1b4a0b8ccaf115e2d8402582b702e106de4578b61195e012c2e48ca302d64b9c2ca9243056e05c4971802b19be43520b8c7af06120a120b5c0d70322423206cc8af194632bc2e480d902d6) (ReplayFast.packedGroup 6 0x2c009805711ae511c6188c9d267e22a460d8371007e1f4400c87cf01120a4463380672da61114040811d00e64ea40c9810702263eac622815d15f6073a039c03f136101b6065810680cf002c009805711ae327499f88a9183600fc3a6877326b6582201fc01300ae235c21d803f2879017e1b8836b2c1900fe009933f1152004c02b88d71916002c009805711ae32743bb8c1b21060f14aee8c308077247c0ad40198016004c02b88d7193a4cfc0e490df18360fec618801919fe322a00cc01300ae235c21d8f06802702a400c81730076043414c80130fae40947838f9509d201f485a84148027006401d810d0532139400580a9003205cc7bf8b3d0026189c01d810d11a601b402f94470f1a00fc0b680672a7a1f240a2863f219e0ae466883e10b920674069406d82e605b433b807700cd004e00c801302e600ec086816d2072019e58592431fde051201fc00b001e234c64e403b807e006431c83bd057600ea02fcc8b11a6096a01fc0a9003205cc01d84391efe13ac156863f0026234c0078c8d288e03fcaa7403ba722006601d80a9003200fc469800f09d6191c33b8c8d0eee362c344889511260efca0a8297238a44e40698fa708921f3c634847110363f3a01dc0a9003200fc469800f09d6191c33b8c8d0eee362c1348b4d01a622ca00cd3b10152006401d88d3001e301402f8f0700ce01dc0b2818b1919017e00c803b288e017c0368813138a01cc9088145037e06f404240738016271440980a911a63014619800f0c4e225c0b280732486064c08380e5037a051414b83bf07c623344f68ddb0656571410187770e5a096a039c29105761f42036c03b11a601cc02fc0a90076234c00793b1288e58fa01dc00b00323274a238c3100be0e241be8371179a300c60d80670076449a02fd4472762006402f921100ce00ec08381932d2a2ea41db840903ad00ee005801900ce484464e80fd0076042c5e6814518ce27142ee806c80cf34acb3e84e92169017e0058c311806327400c80a912fa306c02f80671e0e01dc0c58c8a80cf002c0338c9d020e039446689ef1402108445b85c902522f348da94dd248a46da033c00b193a225c45a832d13be376c67289ff06961ecc20f8421116e08cc072825d0386048c2e48be9179a054c0a882750972041a02fc1932d2a2ea44d84019801602a444b889500be13a43e687c9077e552c03e8b5104d24ec40a28019036210246c486430c96065c14583fd0566019c08380b300e6234c64e8c0318ae49fc2f28c45109e094440f887e80e702a40078677012d019e0058d8901524facb23806711a619dc05f40678016362464e8c0318ae49645e68e8b00f5017e32480e1223e484c02f403f89d6191c01f80e100163274aeb80671902178462b401382da18ec039810d055a004c8659094802701cc086863b02e603341578012819b002c039810d055a32740b98f7f20a2326440d8c8b0c7605b4449852f00562ce422592432aee0ad415c87d90e7a29e46eb8d4315521da445a886304660d8c12c827d17d101ce31d829922721f52036c03f00da043431d8d2a80db065c4a0800b015200fc64e9447186201b42748daf0c921ac46408f41179a01cc08380fd197e306a039c0cf019901b60a282971a0500fe275803f02da05cc039800b007e0ab414d403f8552319c27580a919422254a238d8b186200fc35a8c81227247143e78449103611c437c806d183500fe6c5803f08722d34aeb828f0d9d00fe91695d7057600fa154c4eb0552362c7d382afa2725882154c4eb02da05cc156807305510ab60b684eb1e2d0aa6005829b993a4144459428f9b1602a414d86b1160e01dc28740cd80163274a6e88b72aea0a3c0668bcd07124f4a147c00b193a300c1b5926118360a3c3be8c9885373284a8a933f0ff22712147d33f00da3dfc0ef814509d236ac14786b10c910a3e99f806d1efe077c0a2829b11da0a3c645429b9f4e496a147c00b193a0364756406d881205cc721967d254a06f403641df852e101c0ef41d3908605120c8c04b073202a42a9861b0d7e07a438c871103220454342409180161dcc617878517aa3f5402583e30c36182430a85c90122102c619854f184e02c46118c210ee6074c238875b099223f42258adb2002337c58b41d39866080455e805711da4bba0abc00b185e1dcc3be8c2d0c3618240588c230c2a308405b84630b1e032c0b140b7984e22a48ef874d186630ac9778809010e02dc618409380963f54049829b048e0a3c8f3815703a6163a147c101051d0a6e025828106c2489410e828f812240b407e40939faa012c322809123ce153c049835b099a110c140821d01f90a360548056836f06dc144410f821e2f6a031c20b00c50a2e0cb83e084ef3684824426fabd20afa100c2011c75078e0a081e2813b235c47289a51eca2b1c41b81cb1ad2027420d88fa841f071c1f68420801f003c64f406389ba135c03141f390422ad206dc8f9041e486a06ac7fd0fa23f243e7906d2939025604f81f280af015ca238c25001631cc06a8c6b06fa148404a80db187108ae18c81a281b7002c63980db051617243b992ed051d02560058c7301aa31aca238c25012a312a0aec6150499036e00580db18e504b629d882510c1036e06d88b681ab036c00580d518e604b457d8c5a825b04b41374149864e)) (q (ReplayFast.packedGroup 6 0x2fe45580d91985009e5f78389176a033406c80bf004e2fc2066c8ab05c502fe5538bf8804f009c65e8bfe8153192402b407988c6032c827406f8f5e01bc45580d901262402037c7af1faa012c0f48553212624ac0a2852f0a5a221c89290ad0e221ffc71f402799be2fbc172800d005258fc013861b0c1218545fc80a917e9009e037800d005258fc5f782e505c643ac3d78fd504a6009c5fc88ab00f202fc5fa87fd1f9202a6a318bf280df0034014963f17de0b9400990eb00961ebc12982e306c601bc5fc88ab00f22fd40b390f128c63ad46f88bf31036106c7b280cd1982015a037c00d005258fc17190eb0f5e3f540258363115607a42a9909300de2fd48df90ad090a14b405483e31c76427402b402780de0b8c8758bef07122ed44558bf506c62b6c8008f9b17e2012c30d81e9237e22a42a68bef07122ed430d90eb00960b8c00688ab17ea0d8c0138669099a112c24285271a5603f40aa80b3019e2fcc2ae85cf0b1102a6171836321be03f40aa80cf222501be17190eb17de0e245da88ab17ea0d8c01c8f9b17e2012c30d802703d201bc8df403991520b8a013c7af0f5245ba006c2e3004e22ac006402785c600e40138057019a2fe417282e3115258fc34789a4801b009c171800d007322a4943402797fa0b94054824b004e58fa006cbf517de0b941c48bb521d60b8c02b800d007222a4602425997e63f245f841918f5e3f5448f819080732ff4392937d0d3e2b6c5bc8d5b1e3e2fc4025861b04b211c401c802797fe475401342598d3e41d4458879a84972ff45f782e507122ed487582e306c602a4b1f928711562fd412594c70056012c84985530c364efc35885270a5e42b4aeb86411a1e1c4a125cbf504b22fe45ac946315b62fcc78f824b017e2fc47e484670c2a372c69742e5980605941be8c3080db46d4036400b8016543a116c00b04590b8e0058d88803b002c00e4033801600ca170c00b0d0d0b7e005878c85b3002c8eb42cd80163cba162c00b20690b0600584b08577002c48442b58016207a09fc00b027d0ac60058fe8855f002cb5142ad8016394a015c00b00550aa6005887e8537002c44042998016560a14bc00b2ba50a3e00594d084eb002ca9a42698016489a12dc00b233909660058b5c84a3002c5b641e580162d820ebc00b1271073e0058be68393002c63f41bf80162c820dec00b185d06c60058c90833b002c60c41938016325a0c5c00b127505960058c9c82bb002c621415b801618920a9c00b18c9051e0058ca2827b002c62a41298016300208ec00b1795046e00588ac8227002c3dd41058016322207fc00b0f7103860058ca881a7002c0698c7f193a315432e8029001e004c07086890d1e015c07f881b1efe390c1f1921a81ff002c0098029082e31fc64e80d301c2003c34780570d124ec407f8f07102a44e4a2b40ff90263b1414540e18052003c070800b1c423bba070c00b03ca3152069c00b18fe327462a8029001e004c6518c650066019a039cd351c3a0532033c55d0cba23947b28acd158e07340e390011ab635a46df85870b6a468c7108e1d04e100ee00988e48053002c4538cdf007600a4009807301524ec403380d1193a32245f38c0121c63c947e840678016094c9d880a900ae01cc01d8cdf0052004c42980d318fe327464490e311ca2b4c4ae88a900cd034e9d88073007600a445380d181b202fa066cc030ca22fe205fc8b71d5a0df45fd409783963d92033c00b082e239456689e318021c745908c191b120c5450f89dd0416084c03383a10396246a033c00b183215ac2b6855f113a2c8420b8c011b123c9450f84fb0416084c0e683a1123500a60058067185e00a4005807319be019c6448c2f0e3a02a402b88a718ca159401d8033107622a460c8c9d21c6004c1e08c010f9e0c542688a09141a18b2033c07300ce30a404b88a900161ddcac188b4812f582c033c073007622a445383c101b23ab4a6c88b6807720ec01d8067081902263d7810480fb1ebc025861b277d01de005944f18320c7c6174067801601dc41d891f114e01cc04086bd0aa201f438887170112019c31191f70b3e4f44906853280cf20ec0ee813d028e433484190cb00ce139c08340898102021630d946e80fb20ec40a86352786065c054868480ef0fec042407380fa01cc48f883b0ffa01dca4e855101125b84207408980e6021641d803a80e701f403988a701b21bda03ec83b0ffa3c1c3e780a907f6248448383c1076a45344814073801620ec3fe87cf09a202a404280731a02229c044807d00263274068807a811320ec3fe87cf010a1e84054851f037613b2042c83b0ffa1f3c836807d114e002c6218c7f09a202a402b8c65006615949de811b00f501f603b87fd1076244c6d1949c80f7002c054805718ca15940198013193a438c31640778ffa5802039c7fd1f91017e1cc87af0096059a01fc00b2b4900660058c9d192250cc64440138026430c05495448027002c00c801300ae235c99f8c9d10762cf4a2393b11e850066005801300ae235c64e801919161ddc0058013267e017c01f87d1052e1b2c35f805711ae327406c88b280cf1f4404487ce80bf002c009805711ae4cfc4548c1b193a017c0098073267e015c46b80191916229c487800b00ae235c64e933f198e22dc59e891f236d0066009933f114e) (q (ReplayFast.packedGroup 6 0x2c6f582bb915600ca114c7e70719087600d811d288e0e6c09e93b10252003c0e481bd1fba0e32085c39b001e006c08e9447037a227444b8209020a07240d881bf0fb20e340b387e90fce1e8c085813d05763f7432e812904521d442258585147a35c48008d6914de2b348b481e588a20bc2085d3b1041204141c68167288e237c12981bd0036047444e81b10fb204a418a831706320dec0ce8e11043a089c1f087e70fd21f740e4811d039a06fc0bb8051015e06844ed8433276e442c0b48a01020e356c072810b02a600cc0f285b480370e5c4548397003622ac1d2401b803604f4a238209020a1f647e4816722424b740b243a582a607241cb833b001e096c44e81b102ba2d646a893bc8037006c1d28397833a0c541cb43a58ae20bf21c7c315047a04a470981ce80370e341c7801b288e072432e800f00160e8e455839d8536486a1cdc391072f4ec40944391862a22a40ce438f914e006e00d838d99be05921c3c7e10fbe023a00dc03302a6511c0de8897039206c40df87dd0fd21f9c04b805100b6037c0568a39131a006c18a819d00ce0316454800e8037197444b8097022e06fc1c3819d063a006c0628ec710e635c4239847d14de152437343878cba225c0d888a9001e0e1c75a883300e50e2e1e38164870f3e7456c437f8b920aec8c9825086e747342cf859b08ce22ac0ad437189a20d321b7d03f02190da6503919a867f0f34094430f867e0c3c0a24353825206741718f5084cb06c4005826516b10a4e0e481b116b2054a104c72f038f337c15841958396071c0ca4207832e0d4a0c8c1b103261f6c082416783621f740c9400d801a00e48058128811b02340b38292811b0824103880b011900361b4819100190db657d8bf48323511c0948635101200240c888b6801b0da40149447025200341b687850f062f445f888b706de2fcc57d901e86df172424a436d916a04a21b5c60d09290da60948bff04b3332401cd447007106465fc81290bc217ac12c40bf896606741b681ce80df218c27e8866804f0b8c8e4800905c643ac5f783831772009c05f83630b463e6c60f87af00963bec30d8553099e4efc2978485218a01bc856844b032230cc1b5836906de05d49e1887886df168c05b8c211b0244c21b4c61b06d10dae5dc85530c361a7c1b4d24305cb077419a8712817f11c44558efb20ca308a013c2e3004e307c616877d1156501c611402797de0e0c5dc90eb05c600241b182e5004e472430d804b03d20514616877d06de112c05f84672c9102fe616877d185202fc1b58c3306d20dcc19c436b985a1df461480bf0d7e0daa05fc371017e0dce5628f2122d50dc614683112972502c615436f8b46153426384cf090a149c86287a906d702fc1b4cc290b4630b43be8ac51a222b74459916b016e0d96189834c85cb00245f783831772186c875847106d20b94938803906c90b961b484671852112c61682e51d2a346c5678cdf0026238c61842e5985a1fac172436985c622ac616877d2c950d9e66f801283c308740f042e599be0b921b2cc331ada4b22011c02310d100163bd800486c3235c91743078d160c1a1aec3171c9d025e33180968023226c008409381262aca181c30302090d56032835486b7189c36a43578c4e1a121a9c6270d010d4631384ec80af191c02b434d8c7e015a1a1c64300ad04360868056868319d402b416d82da015a0b9c17300ad0cfe3628056867b1ad402b43398d62015a19bc6af00ad0cd63388056863f19bc02b43138cda015a188c4e900ad0c3e3608056861713ac02b42a38efe151415141a591be004c66c412791be004c80c403b91be00ea011c023024d036e01081a480e3234c06d401587d20052002c00500e10c1e46b9118844b0dac11240179136005a0f1c8db03c507e646d81f882eb18540ba430186f6348a17ec8ab028d0bde3d1858e825b1dfc0964171804205c217ac30f09890bb646d902885d7008c2c942d58f0211e2141c8db14ed009601285548497186c334424786ca3d42122c0230d05066e03f824482cf1854189415791ba130209cc61107a104463d78fd480d301a408240dd81ba067207ecfad032503361ab81c881971aac0e440b7880606f2058d4dd02c9024eb1f800e8123434c0e74079997204a2015d261039d009e17190eb17de0e0c5dc8009185a22ac61182490c36012c3be8363115258fc8b1802706c24f24610849525922b0c33c8f130272035c23092432c2e03f2013c3e305aa4044141802b0f52015c1ae8c288013009c1be8c2700122a9c60f40758c82015a004c2e3115603640cd90eb05c6009c1be8383177222ac0488249048e01d4080800901fa121406c804b1986153c2648463120101d6013837d05c622ac06c8cc300ea009c87582e30122091c1be838317720d8c040804b23ce185461088ab0162308c06c8ead185202dc231858f00f2032c0884075812243ac171824900ea009c1be88ab01b2024c66140bf915230ca049d0eb05c60244123802706fa0e0c5dc83631156036475688b31852055c0494091804e0df487582e307062ee41b180bf1faa03341b0914506c60b8c875802706fa0e0c5dc80cd06c202fc02588ab01b202048f38167012222ca0b3c02706fa0b8c45580d91201033605f8fd500960a0445580d9020200242a789010096087407e84851b31) (ReplayFast.packedGroup 6 0x52e008816501b718d400d403187160046008800f001600c205fd447037900c60088119027a194ca23839d001d00460d887e902ce08d446e8119027a067400d81bf0fb2247c4538153017e206c41788310f7e057c0ae8011039e384c4838129029606f2008c47b0b9a1c94329855f047a39a43c3803106360c749368011068e03d451e8a310432280c0bd8632817f059c00d891f114e054c08c813d0ca608d42af819d03621f640ad8315071e04a470983c1017e29748008f1f0fc605e205fc1cf033a0c5409487d9071e1c943f387e911ba06f405f80db1a8654a4110877302ba128c2a982d681b706f40e7831502520c7418d813d0ca6157c3ec8a3d13fa05e43b987a11e5a057454685cd08f635645058ed1140635342db86a101b611341a2817f20be0b820bcc13d09461d3416b844b0aa616142e6815c82b71c944538153027a194c2af88dd033a08b44c289ed150e28f44ef815b037a05e40948e13039e02fc11e8d8f0ee20d3c3b994132cbd05e60ce8a1f0296080c8e1815c82b7229c0a9813d07f6056c6de945f023a4e94094415b827a0a342af8937039e08f46c787710ee61e1c238815d0aa6057c17a89051082112c35f81452b2a569c0ed8d49051d049642f84fe82334ec40d887d90036071ca23802d0c6a059400981bd0232057409482e3024a003c0a5c28d033a0c5445381530aca39a43928985039e277c3d18266824b067418a87e90e5e06fc1f481fb0a7e170421381ed13de371468b817f042e26e428a41198036046415886350321046600d808d02ce3be40b2401b803600b200ec5651db9006e0d88725003a003c14688dd0036072408c943b02ca19440a581530aca04920a5c01d114e003a08cc01d001e0a341048105023205941038ec2823306c400e800f051a006c09e872511ba08e2057c44b2b2900b60b3838c803b00b400d801d039204f4479800b036202bc66f81650cba0e8a084c7a31ef903b61848974803b0f1c104801b005a007407681b1027a02bc1e08129082e094c00581c902ca0424085c8ab0339042639288d9037e042456c82f1073e41f41f7814b029a066451780511e06030c5668acf13c61cac4ee8a9d06620a840f784f6821319743f387e90fba23640df8d711b42467c78180510a2a029413c8a5102120bc41cf907d07de0662084c23f037e2b6c56f8f1f1f6a40ec6e6879d0942127c24c858d0dce1bbc060869b0cbd03b60d8813d0212072200ec00b005a04f40d888d90036007405788ab01d904262af868f171103b60e788f3033a0a6c11e80ec803b06c4016813d0036007445580af82a600cc7c9401d839e06c4392800b005a04f446c801b0392067411e810b07e20fbc0578d8f289a3aa42af85630ac2157434c8a87151e06640c382e11bb62a644fa8a29132613dc0f783c1025200748068d1d01f102be0e787870f0204240ce801b02160fbc1f8823d082e00b409e81b111b207240df83c10252368c0b2865d023202bc098c0c3152902be3f387e911b2014428a80af029a25944ed8699073e011c17d8b8915b6093c4e482628233030446c865d1529042e0e7819d047a002c0d888d91a9e04261e0801c81db06740de80bf1a9d00b6a23802c81930b240db407788ca1d32016c38d037a0824082857111e6006c0e481b1037e1f640b387e90fce042432586510cc602b44c589b90192045c0e6837f01da04a40168dc5053603bc0e780771f920572076c117037a07240e688f303620dec07680b30b36167c233815b1b8a03ee455829a81db06f41bd81bf0a7e0cb40ce89df1ad222ac14940c9837a15c40d888d9020a07240df811d019204a439280fb15b6278c4ee8a610a7e0cc4196819d040609a481f821703d6033c08680ec821306c40de81c900762b1c6b480fb85e2021c1f4825a81933f240ae88f3037a07240d88119039e002c3c38725220e054c084819d053602fc69040778fd21f9c056898b00861e1c064899f133234446b48130805b045c0de8077070a03bc0e7401b841204140d887d9288e006c08e839b001e042c0e7821d02f20714016825106fe0f740b28fc902cd00b60de81c9112e06fc01683e907d60fb41e6822902ca1f743f480fb1f3a29ba07dc1cd05de1bbc374916903aa1a5421f818700862b344c9899d01f50bbe56c8adf1b423ed421f86e8805b06f41c281c9039a225c1e6802d02c9071610481050036192c1bf850302f20474a2381bd0216073c1c2839b113a225c0e481b1037e0f340b287e90cc6023c00781bd039a37140e2829b07d605348c282619156054a0bcc209020a087408581cf0736003ca2381bd0392006c08e81cd1136225c0d881bf02520c5418b8319033a08a40bc864b06fe0984344868f06e60d0a130c385105a021c6e281c515b62b6457083eb133a278c54c895d22f6109413080bd015a023c0d189cf029a0a2426c87c684c304d4130833282f306c40e48897288e06f400d811d0736003c10e810b045204a418a819d06320c5c02681cf041204140df83970a6a0bbc0b292dd2242214c0bc85c91aba09420bcc385039a37140e283eb074a29b44fe86e922f605e451d87fa874b35a46a181d50f0e15bc3cd42ef825206f41c281cd037e1f74174803b005a2b345638ad307da26746b4895d1bbe075421281990bda0bba1cbc11d037a07240e6800f0392))))) (q (q (q (ReplayFast.packedGroup 6 0x6c008944700fe071c0008003027a03140a9808d02ba11ec344863503621c94005808715b6356c78f82211eae073c3b980ef1efa01dc0a58f0b0b720ce408680e5055e5a54083400381e2003c0a9855d0fb2006c0089447038e18d40b2857100021a240d887e70fd2004c39781bd067606fc479800b171206440438adb15b2356c6d08a990a463c0c0ae80510a2a154c3d089bd144e013400186fb02be224401895d8809b29440ae81530e4a214c0df81cf0f3a1e6c75496a704da11c40fb82431df6068c163828f01460a0c27b400382a6021c56d8d5b0a4605743d08553037a0cec0df804d08e247942e88002809b094c0438adb1ab6148c0ae81bd15b2368478189e30aba2e243f387e9067606fc266804d022e000c23f93b1025209a418b817106320bac1994003810e2b646d08f0300a2263c56d8d5b0aba2e242dd817b01460fb407b400183621f6400d944700fe071c31a81650fce1fa400981bd010a247c007800b02f2073c00180010279000e0a9808d02ba11ec3c380da8003073c007815302ca1f9c3f480130e4a06fc0c8800104420572000c01302ca003c0e781530fce1fa43978725037e1f6424985530f42000c238847f09020bd4092844b08c64004156809f05e22b646d08f030a2a262c00081a3063202645ce8128800315740f58001062e04643298f54813f003c0b287e70fd206fc1f583ed08a2053456380511ad2027c9be81eb0231000e0df801302ca1fa43f38153001e06443928dcd047608dc0bf8125055a05ec1f68003031105fe00781bf002605943f487e70322373411b855d0d4e05fc5c480a3031205ea0c8cd111e3e2b7497e81248313003c1f683eb0aba05943f480130e4a06fc04f8051029a068497e86a7230a136456c89a50afa25fa04fc00f07da059400986671e0620441668acf0d4e2a741a680c921ad000e2ae87e70fd2000c051809f02fe04940a69001141e014422f86670b1505fe97e86a70a2d05ee1788e6715b62b8478f895d1b9a097412f841e82f3003c0b287d902f2023409e87a302a621c41a68f7d037604620bcc7a302a605947be815b00ee06ec09e88710699056e0ae815302324df44388adb027a356c0a58f0a810b06c43ec801b0022511c03f81c70c6a05943f387e902a618d4454800f0016056c23d815d0aa6057c38b871124de02120adc15302ca004c0de81b101b61dcc0ad813d10e20d341a1818902f2490c159909709dd05e622296d92485056e3b98153011a01dc0ae8787039e3df408c869f26fa2b7c0a58a0b20e9052e2e48d5505890466086834281b71c940df87671cce2a1c6888f1f07d60fb454c8add25fa4df40928199069a0d0c09e89d109a206243e3828903d60434653903e80ff337c0788165001e192c008801b0016036c00d81b10022511c03f80f10562003c00581190e0a1c2c0a5815d02ca1f9c3f48507037a06fc09e81251ab6056c13081618d3e148a0adc1bf0362511c0de807f0a0e03c400781650fd21f9c09e81252002192c005801b0dae039c1e48165001e06f40df8129059a486c1f583ed08ae05342e691d900a1052e0d8872501e2003c00581650fce1fa4a2382b1003601fc2a885070c9606f400886d7037e02343d0813d024a40040a580e7079204a4166921b07c60fb4889815b07d6115c0b093a50239056e46c8507010606f40df87d9039e0ba4b218457029a222c2ae80510a5e030c7e684c48297192c09e800f11b2141c2af89dd2762059400781bd11b204a477a8319062e0b3490d8acf0d4a0fac54e80c905c213743e341198e4a05943f387e9001e141c32581bd037e1f6408c813d024a356c78f88ab02a6052c0ae87a1212e204415980e6829717341108e0d1e16073c3b9922b01cd04965668adb03c9046632580db862622ac408815280ff192c00d87d901b61bd4379807f062619e49e182b1011a057408c8125227e1afa092c1530d120d6c00781b1001649bc043888715b61dcca80411982ca1a240d886b92e5e003a03fc01b01b61a24325807f066e1ae433e800f03620594591808680ff006c06d86f30dea1a24325807f051a0c7c0a5800e80ff06c4392813d02a6511c3ec80f1001e0d6c005807f24de223444387731b6a05743d087af05620f3c15f40f19152004206dc01101b60312075c06506ad036e07580f10232036c0b2801302a604f4325801b036204940738fb1002206c40098165024a052c35386a9159a40042ae81bf0fb20abc9528173028a0af40a68051056e4ec409480c31d8e162c2e6844b053e05720a5c8f300160b32092c55d0d3e20447d88369158d046600d867d056103c6455801081d7192c008801b062619e445581b101d6054c0b288dd1152003c34f93fa81d7206c005800f01d6247c48740e7866a490a035c4cd0a5e4efa018c5510a62221a008d447038e06749d88129062a0b8c008828d053606f40d8800f11b2046409e801b037e1cbc01881650c6a064c03592fb0fc21f7c6a78adb13c61cac8ac8124806304a418a81bd11b206fc3f487e7084e07ec29f89e30e56217c06184fe8023046409e819d00361b5c0d881bf0fb200440b28031037a052c0c9846f001e0a6c19f92fb15c225742af88dd15b23b2c56d89ef13c61f7c3f0831505323f6c4668a3311d645640b88387014a0cbc0d089ad048a095407880e71969) (ReplayFast.packedGroup 6 0x337c2a9871d027a059444e831706320c8c192801f0ee61dec0e780250fee25542259447037a0dec08e861b1156014e1258088804b337c1b3877b039e003c2a9871d02ca06fc01287d900021fd439a9217115616240de8153147a40048c2837b1ad22b34228811d075e3bd447d861b1df602240af864b0d1201d2012c36700a62b344738667004a2552029cffd20021d0c12e8586803f337c1b3832506460c6418b889d0e3a04f40b28d7b003e00943fb91a5092d007e66f8367113a0c9414a8164800b337c1b381db020a1c7409e812902ca04c400287f704260cac4f289df13c6346c4c28acd0e8615dc47340058262076c082813d003e0012017c30d075203c200fccdf0ef6073c007871d027a04a40b281bf003e014c2af802f037a04d429f810a826b337c1b381bd0abe168c00781650dae15e477a88ab159a2b1c0ce829b13de35a49ac821f0c6d00be66f8367066e059449b9217005e569c26f87d91036047432580e7018229ec54f8801159a2b3c0d889e3153a400c694842915d206ac28980c880a7337c1b3812902ca261456389df11c61cdc195401f99be0d9c0b28037001e124c38e81bf02a60ab42ae918515b628cc4c2899b14962a1c51e885500a6029400f848f033206f441c8e1d11f21a2416595a70ee204742d892548263337c1b381db020a04f4002877b039e1dcc2a9871d0252059409887f704264a0c5668ffd13c61d0c199844b0182047430d90408263076c0948315033a041409e80050ef61dcc4558cdf06ce06fc0b28105027a04d444e800f02a64614098413586ce0c5c44e80591e06199c061824f056104c666f8319062e22740e7800f020a04f40b281bf004a511c0de81310b124004566848f0cca3bd2098c553027a0304152811c800b003c094810502920ae400240498ac609e4012808f0b1a35dcae3400599be04a40b282d719be0d9c0b2871d026204a401b81bf000a06f402485630ac202b40d1812104162a1c56c832b206e278c24741318cca0de2024c3670e3a28cc4c289dd150e2b6453c8ac7084e40dcae38450806f0d9c3338130800b337c1b389370c02168c2a984930e3a05940df80370abe158c2b0833709be569c38c864b023a070c1bc80c1014a02b44b18a17034604844cd8a87026a0014024403799be0d9c249871d02ca06fc5198985133627b45438ad914f2277c81b82492b8e02944b1819915fe4d640ce8037023a0304799813504220122127c3670cce093c2c342d78fee0b1e109910085730414094814902520ade18a810a856337ec21e42959e06199c725423b8cce08ea127ca47200227a45668a5f0665052666f836702a61574007871d02ca06fc8c2814914962a1c56c88550492053412782ad130a2b3453c92831e06571c047424f8aba1c740df8315062e0c6416182e10b6e08c422982710422255c911424986ce20e4302414986ce375c6b88da1024228cc9418f03063200940a4858883b7076c627824f1d5a0924045405b80b6023c51c81a10a96113c23a84a4849f076c12782839f96313a13ec8ab1815093e5f98283049d082645486fc83b7076c1048ea51f8e30f213dc16d2106057a104c1db04fa154c13d8773284e0a5430082b10bd208245e242b38aea14fa158c2950c0209f40ed827b284e1dcc2a9820905b50a5613e81db04f6509c3b98553052a0a9630d8292852b317c2e782da84f722cc2f482951789076e0ed8ea504f60a7a150c8ab00610a7e0458ea51165053e1b3814e83b71ddc13e829503b50a664558bd2852b0a0c45a429380963bec04484cf090a11b2141c1c5003600d489c921683b7076c124c8ab00623f2a0edc28f1d59013e49b830d0726076c0278f7f049211acaa1427d840e1ab413dc8ab1961099e66f819d001e05940df829b0bc606f2131c3672499097e14788b684bb199c012403d99be0d9c01e8c8a806f0e5401b41db83b60ffc21842558a8a1172127cbbd07062fca122c30f02f705ec1a181730289090e1a6834301565422120c55f210908ee061927e847342ec14a8a3283231a340c8423795061cfa116c1630d9d08ae34c8195084108a614d8fe48197309c63e80cb2bba32f417e8c10843b30842f08c268437376c7af8a328433317c8fc937c8413012c77d821b099d081e3bb8bfa840b05cc19e834283ef305caed8be483df0c5c08f414f9bae35c4519814f1a79044e129811283d748440a240758a4e01d20f2c3170455072e0e5904a83a71fb4750415f82be05cc7bf4027804e0e2470141cd916a501c1e141c1881207020e2c37d004d06ee2a9969b251d06de02b914f068506b600584be812b025406341918d2206620c4c3e5054905fe2568d2f040a490a0bdc3110699013e13d827d0f5e013a0bcc6531dc9057e0b6815f219a04320afc30b0f9d04ce1f78839048204ca092ce97199e4e5208cc3a124a2068a042c31106aa0212083c1270cc6482a07bc689069903d640a924281e3012c3d78e7105720a12077c0f501e60b8205cc1bf029a0b8405c808e81b7012c3d48a5a818b012c3d4854d0c364234870907281471a7c2b2847b0359027e490830d276a425c0e9408581ce01fe18883390699013692180d7060900c6a2382e2805b1e043be81ce80570c4c786401b86420e0401540138f522932008c3151549000e3d48e64800300b400888ab0fb2)) (q (ReplayFast.packedGroup 6 0x4a120afc3672511055666f92ac829f0d9c8c2414986ce3bf20a3c3671305050e1b389dc827f0d9c44f413b86ce261209cc3671ac504de1b38e04826b0d9c710413186ce23da090c36711f1045666f81d681ef0d9c31640f199be324a072c36711f5036666f818a81a3337c1f040bf86ce1f02034c36711cd00f63fb8142806b3f2c01a8cc9190d00d666f83671f96322c01a828d00520824a72823511c62b344ee8565114e317a01accdf06ce3f2c6458005191a02fc068803523f253946428235007a2b3c5638a9d1ad21f0410c808709a20c4c07b403586ce3f2c0688c5f288e02fc6468005006a292c56c88b506b222dc75285c900d2154c77d804b011211c4040852d0a4e0d9434f856506be16ec08a80e5027100d666f8fcb01a2511c05f8c8b191a368481e87d9116a0d6445b87731d4a172403485530069034666f83671f96322ca238c29017e1b5c6468bfb162a168c06891f929ca321411a803d159e2b1c5698a9d1ad225743e08f0f010e00e4289818708ae137431581e51309034666f83671f96322ca238c29191a2fec58a80d115b222d44558c1307d207ec3ae88f881a3337c3de8fcb288e30a4646885317f6322c58a8da11bb600ec81e85031156304c1818a1f03060a9c33540bf99be3f2c6458c8d10a62fec58a80050ae231e4a238c29017e1a3c328809d1dea03646d080f0817f3f2ca238c2901a230a463c8c8d01e2368405f803c81e3337c1b38c2918f2322c56c88ab18260d7c1f486de817f337c1b38c8b1b4200ec32582151826091413d92108023337c00840af9b42014a04fcf7f03bd01d61b3928280930124443406b8276307a033c7d1122e222416882be80bb04dca24405386ce238a024d06d0f9d006e14e8213265e4f0c94880b315161d0a002ccdf000a006c08282970326337c0b2813d051a1c743f581291152337c1b38165033a0c540bc402f828e00ba023c36705b20e444c2403986ce48fa00dc005288e03844238cdf01c245bc0e288b4800b337c1b3801b02ca04f40028129288e06f4069800105b200e4146839102f100e666f801b037a00140e48165027a197401d8ac71ad2034c0d8800f00162d641308228805f337c1b3800f03920594019806702a5006e01c801b006222ac14f401f99be007a00dc005007200246ee8cdf007200c400280090092322ca698c7917f6011c00d83830f5e0c345e288ab005e014c646892102d6027a029c36718be31e42f08b1529aa3d2402e88f70eb61d5ca324049800a00e401882fd1d59011e1b3865d064a378c3904039850600147e5916718f1007e92c8bcc800b076c09e8005003e00c401c815d0b9a098201cc553003e00c400285c903b604a4a2381bd04d20dec0e7811d0f5e00e200fc1db020a007c66f8367025200a41c8800102ca04f4146855f0e3a4aca00fc00503b6041438e813d0252007c0ae85cd02a60adc023401f800a076c082871d027a007c023ccdf06ce04a40b28025065a2a544ef8573130900961b3857f0aea2ac200fc1db020a001400f877b039e1dcc0948315033a154c2e48025007322ac149403580963bec044806b0a4e1f3a00fccdf06ce04a418c83170aa6124c00785c90e3a04f40b281bf0dae007c22584530342258452a80350072045c02385f50b4601240de95bf039e1ebc0294049862a067449b83f51b7a3cd40e782e7042208da01accdf027a15f42c081650e760ccc4f1930a803f337c007871d02ca007cb3b873c803f337c094813d0e3a007c18a819d113a17240b287d90fee1fd401c8035037a012471387408093337c2a9800f0e3a05940df82030422073c3d788ab00963bec1cc8281011211c411985070eda3c7c2474035806a485c32581cf0b1608444ab4039862a0674012c8ab051d007e1b38cdf02ca15fc193939b1a7d00160ed81050e3a04f4094800502ba04fc3bc801f0072009401880750091013e08e837b017d01261b3925c8073337c0b2828d0052157c329800119c5009666f87790e3a05940df86d710a6003c01285630ac200e4027820b034602bc10980490cca02b2057c66725f1013e8a08d3c8073337c1b388530dae06fc0b2800f004a15740a985610ac61de438e85791156067472283670182030c3fb87f5014a05c44c88121047e27b4806834b034e03e2012c3670ef21c740a795b7047626149448263143a2a1c3328a790fee02ec6b28d3d0416016a00fc7790e3a04f4012801f0722003a012c89d06460c946bd401f99be1de438e813d113a053c5438d65143a0c540ce8165037e214c00f8d791cb216246bd81cf0fb200043fb87f52002080c24781bd07ea36f4027401f99be0d9c18c8317113a1de438e813d02ca06fc36b80c3064e564c9cd8665159a4a0c02d400583b6041409e8129000a00e466f836700520e440008165051a194c2af85530e3a08ec01280c1003e04743b9877b0c36073c02580af099d009666f836707220a342af81652496280a00fc367051a157c38e80bb2482125a002c1db027a04a4082800f000a00c400f802500eb1574130402580620d8c09e8129004a0d9c38e898513be1dec0e7807504c61ce4198407586ce02cc060811d0c36012c77d88ab02aa11c40a980e51541009666f836702ca04f438e898513be2b1c53c8129004a098cb2e88e2804b337c38e816506521d042c18ef4803f) (q (ReplayFast.packedGroup 6 0x420c02982c702ee0b6c5664083800a020c204810103b251fc13181b9282221dc38940839efe1f3c07a920d0b41019e2a987af009602240ba90e110f1008e01a804302a60014003838d020a04a40079447037a214c01f805b0aca1a7c38e86d700e6073c10882952baa1fd403d864b00ce1844306802280f700ec1538acd158e0c5c18c89e32736281c14b833280cf00d4082944702520e340de8005000e003c429871d008600fc03981cf052a1f6402d86d700ce008c2a99397251e1c6c0c281b324223dfc0f84067800a016c03d80ff012a3dfc033407b8aa64e5c38d81d91efe0d6c44680830a5209ba039c15300b61594007869f067606f4094825300f601cc04fc5c90c2218340a7811d02ba0ab423d93a323d204e404ec83903dd01ee32593c323960a02039c25302a6016c2b2869f067606f40948073023a06ec0ae82c508f605249d182ad23d204e410082cf03dd01ce0398095013e01ea04ac40902020764a3f87150372098a03dcf7f028a154438d871103ba14a486540738aa63bec9cb852d0111016e189805a807f00d41c68129007e041202dc20504f601fc0f54043806a0414094944710a6001c00288ab037a003c1c681bf033a0a6c1338315026607ec29f80150b8208fc0508213008615ac1d081a113b20be420f89ff1b42014c16887f5011d010e2fc831303fd008e0a9815d08f6159434f82110e3a0e340df811d058a010c9d18377027218f4074883714f2286c18b92ff0b8a4e5402d401da2da051a003c01d01c200d40e4810500e60a341c6801d03262ae45688fb5159e2ab45668ffd158e1fac3288129037e00142b88007037a4a4c105802303620e4402390b303e6062c2b6856b0342079c4c38a0f0322072c375854304a9008e0c987bd03920a341c68ab915a23ed45638a07159e2ab45668f1f1ffa1fac3288e951366229c019815300f63c642798437117204aa003c035020a04a400e819300e600141c687eb03920a3455c8acd159e2a745568ffd0ae22ec474a820b000e06c4151818e800f0e340e4828d15722b347fe8bb104163c7c5678aad0fd626cc68a8e95215e1c7420b8ac7140e19440df85710f7a008c04a815300f6159416b812b086e050c0538006812b0a341c686510fd62ae45668ffd159e2ab45638a07082e1c748578bb11d2a345478f89b30f7a008c0ae844b0129008e2a281d3089e008a04ac38d0bf622ac0ce83151c81007601a807300520b6414681c9071a1944014800102520e440e1801d051901ce01a81db00e6511c06c8035001e04140028853071a06f40e48129037e15c43bd809515b62b6457089e31b42257403a8e97024e014c17480df0e6e275c4c6832b06664edc18c9202812b1dec0e7871d10a60e340de81c9025206fc2b882b7055202540198153026a039413c8131020e06741f1881b00161d6c02990df03be2b345638d5b140e015c328856505ae02740a185bb014e175c138405784f6098c9529243032e05ec02b830b062208b204ac1bd03920aa415b877b0ef21c743b9838d025215c404a8053159a3ff407d81b100164a9c1788d2728660fac8ad81990e862744109820b051103ee0e481cf01f61a24347827b06860d048419243254a0c241f188891036048207dc1bd026a042a04ac38d037e000439b81070d121a3c13d83430152192c1a08311054e490c18a92a5055e0672039d44701b200d41c681bd001e07240948105037e025401981530e3a01cc56d8ad915c23c7c6d0895d2d4e0ba4107819907d620e429c939e80e71c7442982b7055204d413c810700e6061c14a8053220227545668ad30426082c17c8f1f12ba08c4212847f058606540f285690cc2070a04ac0350392511c06c8035071a003c0948105000a025401fc0010362002c01f805322022eb46939433159a2b1c1058f1f1ad209242d68086812b0e340de800f025206fc2b880fb15b62b6457089e313de36844ae80751d2e049c01d80df0c9619444c6824504f648440ce829b06a6429404a40fb90a606f4007838d056e0aa4115829500a644045668ad304263c7c4ae8249029a275417c80fb083d08ae0de800f071a06fc3fb87f5020e1a24347827b0686192c1a08ef524862b3456992a51e3e25741f182490455041e3fa87f70fb20aa415b8e6f026201cc0ca81991036023c174810715a614d44ae837485d301d474b812701490b860578ad885b73ff49ca873f0e7a02b4105844f074207940a1423986ce08e210dc367043504ce1b3813282f30d9c0bc411986ce0462075ccdf01d50b5e1b38dc085a30d9c98042cd99be0d5a069ccdf01a501ce1b38072812f0d9c04b407b99be01ea01fccdf007d006666f80188517337c145422586ce08920eac36703a90b2e1b38828857f337c979402386ce008a15cc36720650ade1b3839e85630d9c20042ad86ce3c42154c3671a690a9e1b38a66854b0d9c78a429f86ce20aa14bc3670bf90a561b395be8527337c4be428399be444a140ccdf059909e61b38e1c84c7337cb4a426186ce10a212ec3672b2d093e1b391fe84970d9c6a7423b99be45ba11bc3672afd08d61b396028163337c058421986ce0ab210accdf0551082666f959083b7337c14b41d786ce3fb20e1c3671dad05f61b3817c83570d9c78141a786ce2bca0c5c3672609060e1b3921482d70d9c97e416586ce) (ReplayFast.packedGroup 6 0x222c15a823319ce4e240b983e302a901c619b91471b4200ec325834304f632544558ddb180a451c60e8093062a15e48cf404d809201c45f9836d00e206a40248bf30032001c19b944717de02448de8bfd1abe22dc5f885c90aa622ac7cc804c80e3012400c8007288e01c405488b7014217241478095011502a66108c49116e21242e4828f17b256d404ac5530f4201f477d83390a5e0b94076924280e30254a23804901524c7410480711abe04ba038c20d00320cdc00385530f42180492c88491266365c45582e505260bfc18a924300e2092a054c019012a511c02480b50152357c45b8c3f0e4a22acb418c0915b20c5410d40a9800e00640249447012a02d419b85530c0222d445b92590f0a031c0548bc7105a01341f480cd91562eda054c6010aa60cdc45582e5007e20b402683e901522f4a01fcb19007e3052063c6010aa60cdc5dc8bd505ca02a677d80db0912121c73992430152089c0b9810d0336051205acc212366314405a80bd9c1230d205ac3370aa6180402683e904f90136026921a812b006400394470122012404a40aba63a2beca1b4095812a029e04588b6812b021405380950141029e6108c49116e212414795b500fa2f62050c8b515f61e145ed409fa422051419e81d90202070204ac08504be01f62a9807c812309ec19b83430c960cd407380f50522206c1df83e324360bdc10a4071844e0c24119827e80bb144c22b404d9b8a192c2de40498032001c046944700ba0e34094800f02ba06f4024804d02a606c4000800b08f61c940298acd158e2b4c4f18f1f1ad225746e68221007204840b5853910be0fa408f406d9c12311a02ec019000e02340488049008d01563c2878317ad013603880498626023445585f925620cdc0368049069a015402680ab21b601742e3409186260234031806d00f70b1445b407180b6046a036c313115617e419b824280c72bac0848dd480ab34bc0c6926480930c4c2fc83371baa090a023c8b5116e043c2ec80e2805f00bc09e4043844a0ae41ea814d0d4604c2011cc2110922f6200cc01900460e3400781c9027a1974a2381bd01a600040058a9f134a0aec14d40238032279c00c944700462fe445b8c27162233f462682fd182200fe159801480470064a23801b916e178410e82fd17e64c745828c0b07d207ec038875d116900660038019071a06fc094800f0392006c0e79447037a036401e819d1156054c011815303920e343fe8fc901aa057413a883d107e11ec157836104f659f402b403d847a07ea00dc1c9001e0e34a2380d90036054c00ec01d004706c400082e116b100763fe8e0f003a046a00dc0d9001e0e34001801b036200040058053158e35a4455822880371e8c3fe80770079006612b801b288e0064613884917bd006600d9447000e22d445b80230ee617bc2338019176621245dc4023916a22dc3c280908037006c12b401d8f461ff43a780491efa01dc1138f7f2486442c0b1401b800e05fc00d8cfd154e04ba00dc00702fe006c6418aa7188d006e003944701b205fc45580230036033445a401b82fe119401e801d0fb234bc00d868f04ee2b6412e401d82fe11943d18f7d2d860c24921816900da007201ec7a30ffa012417b8f7d1efe05a4885805480471e8c00c801d84a2415200dc16d068206da00cc5ff1b963e3a003c035071a006401481c7036204a41c88007123e0a3408281bf000a008c0e7801d0ee61de40ae85530c1a3cac35f87110e3247bc325829d0612223c70f881b028a006c0ec811c803b00d41c69447037a006401481c705b206c40948391000e0a3408280051152229c0ce81530aca011c0af919f0286007453c89df089627b454d820b1c82087c99a8157007a0662011c39115c5006e0348dc3159a2b3c05a80bd13c62a7419580631a51006601a8023001e04a4082838d037e00640ce8315288e06f414d81fb0b821d7439b8f468033001c0028035004604143bc815d0c1a1dec0078129071a511c0de803f000206c4005801900a6349c5668ac715a63ff44f18d6912ba006c01c813105e2144c1ae80c8807f0e340de8129001e073c306871d10a606fc455805b02a6159434f809d00ce047405080532ad22b345638ad307d60fb47fe89e31ab605946b4895d03f2006ca0e89d505864edc2dd812320ed008e01a802303b500f60df86110c1a04740ae941d045d008e01a9447037a003c0948105071a06fc38e804302a6008c0ce829b062a0054213856713de3c7cb53850a804700d40079447037e0e340828129037a00fc02181530e3a001c002857100b61a7c2b28023013a02540e78211052a0ac4aea87f500f6196401e80ad03c6262c56d8ae113c63c7c0a1895d1dd25a9c18c80c70602066204ac03502a600140038105025206f401f805b0aca1a7c19d871d04a6027c04a409d801e0e3432593c300760a044008291159a2b1c40d883710721f4c0a18d69140e134418c817d01c90256129803502a60014003838d020a04a40de803f00b6159434f833b0e3a025408e80a701420574162847b02924e8c09c91e9055a0272053c0532ad22b341f18ffd057e2a2c39e40a18aa6016c3ec80a1010210240d782bf0b3211841a88f1d02dd02863d785530fb23dfc783888b0612093204ac005000e00d40df838d020a04a401f805b0e3a019c0ae80830fb2)))) (q (q (ReplayFast.packedGroup 6 0x45c00f80110066054c0e4800f025206fc1c680070062001408285710e3a00840ae82750ef211ec0928265220e206ca238269037a073c183809703be008c56d8ad913c6356c78f8da100ea39546fa80df011e22742b4850503da26344e34023800e00c4072823507c6015a010c105000a00cc0a981c9001e04a40df838d000e00c42498615288e09a40de81cf0222017c0108969036100860108ad91b4200ec325865102f5008638e80070062214c1548e6f01ca04dc11a8199030e0f8c20d805705d219442b28acd158e2b440a18a071f6a079407b86eb09a6075200fc2a1000d0066094804f000d004600394470011001e003838d003200a400081b1001a0e4414687250046054c2b2813b158e014a003c023003200e448f9447001a00a41468007003e0834a1b80f1002215943928fab027604bc4ef8553011a02c498e88351b2e3cac35f80211c8e24ca010c08d0aa6186c70d871103ba0b3200fc023007a097c011803d014e00641468029001a511c011803d003e008401c8043000d008601088b701ba0c5401f40438c36154c48f808905ee1af40ee8718807f32cc392884921162f6201ec0390046001c046807b0072001c04680230032511c006845b00ca0bdc45b806b00aa526201cc2570047229c00c401f9152006601c8019000e007c1c68129001e511c0de800b0ffa008c0a9869f0aca00f409e865310e2365440d8ac70f9e281c26880f6807b06fc0de838d0252003c0a98565002a067434f87fd011a057423d803d007e04741628f0b029e08045258d5b07d6376c5188adb283a4df40be881b239d00fe20480810c220764080947f01ae098ca08881b24860a041aa864b1ad60d4201ec153011a057423d85650d3e1ff47f5838d01223dfc0a293c31e0e1f3c28384d109ce14a40a5809902b63c2c1008839149628c40be4023837e0e34011813d0abe00540854023837e0e342fc88ab033a00f40ff8043039d002e0df838d03620004005872500a62b3c5638a9d1ad209840ab80bf05da021c17882c909ba18a40c381e51c45007e00c8007003e008c05388b7058a01340234023803e511c01c8019000e0234011836d17e5008e0468023186631a41358c5880470234055808d004200fc0508022807f0234120803f1b2a385c566828f0b9e27bc0128b09096e303201fc08d04822c1400a8c0b04be00963d0855300fa3bec02583990a5e42b492181dd0189008605b88b6803f00e400c80070042007c0368553011a316445a8e5b0f0a2f3c0128bea803f007c054803f003e511c01c8019009204bc6af931c80930254028808a807f007c054801f012a00642fc88ab003e511c003804d00d204bc53a8932803f0064003808d0aa60084a238039007e06a410a931d004a007a01fc019000e02342a98021288e00e401f8bef0092024c4558ff280932fcc0128f05176900fe00c8007011a154c0109447007200fc038809311560122049c601011a154c35d81d90e2603ac1454071811a154c01288ab116a01c42af8e5b15da00545db4071977a2c1460581fb07d21d7469b90a6804b180435d81d90206012c38980eb004900fe30086bb1842396c5dc81d902061c4c0758025009650945ea4025901a0542010d447004201b48a38c05186600e400c8007011a31646ca88b51c2e2b343c289e317d600fc4558c95183a024c3928315004900860108071015338245f8407180e2008404ac055116902467bf881480e30084a238039003201c4704812e80e30144038808b858222da038c0510bf222ac034c0691c122c0460483e903fe07ec45a864b0eba486a034cbb914ea307a028c0071156013405e855f116e17945808c1f002a3022026c063008719ec17b40218042010ca128bd0808700640038021288e00fc94380390032001c0468bf30352194c4558f992435008600c8007288e00e401080431156085400c8007011a01260248e5b116a1e145d9404998422c140fe4043811a010c106931d1e0a24ca021c0430abe396c5dc8aed002a0332021c03f011a30845de8c511156302c1f48d371d0900fe30087a10aa61ff40248f7f28ce1f3c44581450a4e09cc2664021800e006401c94470042085400380190072511c010808d0046157c45a878517aa2bc400a82988043045c04687a10aa6124c2d186d704a622ac77d84710912051415e804d00424c7414982ff01e2157c17883150e4a050c56d4021916e01a4329803f00422be41278afc807f157c0218d95007e00545668ac70e4a3c7c0a18d691b9a0c5c0a082ed023d010e2af8c2b180e1c9418a8037028604fc0bc8adb13ea010c028406998422c1460585f3002a07ec52a856d0ad608fc0d0404d8ffa519a024c7a10ffa1d3a01cc019000e0124026838d037e04a4007813d288e06f401c81530aba00540ce805d03620004005872500a62b345678ac704322a746b4831704c20a940b5812101920a1c1f1829d077e05b4068405d8ffa09ec0428feb055e051495280e7040900e6026838d288e06f400780190dae001c2d18337012206c4000800b0e4a014c0348acf13fe2b6454e8039024204c405f83eb00b901a66d08a9900d202fc3258370809b01240268c59288e24fc6198c050032001c19b807113da357c45b88b524b2212462385c90ee62f3c5f5855311560b9477d8c1d1a5e12249218309044e) (ReplayFast.packedGroup 6 0xec16887d90fe202b404789b9002a057423d80190e4e1ca40d180f30036287c4ef8ce51bca0b4c34e85ba8037080c10b81130e9d00660a182371402008200ac00b000e0a341c6800d000200ec32881c90012064c0ce831502a6159400781050c963c32007c71d002a0692005c0070016000412c81b48017001c006801928420064005800f0b46001c0068009288e0b8c1468001163a314c60b8d950ca6396c18a8acd116a093c84589ef01761c9c394875903ce0d2c806899107ce03e2005c00b04b2001a005c007001a0064a23800905c600d4000801b11921e145f280030016385a00dc0010012305caee8019a88e002400e401582762b1a008c8a7000d003e0008007001a508416e8e16801322a4003c001288e0024003838d037e04a40de8193001e076c411801105c6067414d8315002a14fc0fd8ad70242486c2e08579046606c469b864b040604f408e84b91ba90046003800f0002064c41181db288e06f4094800900220d8c134837b039e047400c88ab02a6006c3b9877f02ba012c30d81e9003e2b1c6b4812107c60a0c0ac81dd2486089c6d9401f871a511c09e88710002014c3ec8167010a027c67994108037001c4558153003204f4008800f0002064c4119447037a04a40df838d00121b5c0fa8023159a2b3c5639001155a35a414f936902420b2c20c814d00de219c51a808f0a8e199c0618ede8033001c0949447037a00441bd811d04d2073c00780010326208c0ed838d00120454455836b02a6057400d877f15b62b6478f8da11eae00ec0d8864b03c23752008c007001e00040c98823071a28640ed9447037a04a40df80090dae004409e88ab02a600943b9877f0f0200b40ae8019159a2b3c5638ad32002278c5568d6912ba0a7c9b481210596007c1f1814d050626ac51a802700b219949d2811d03a2012c1cc861b084a056417381dd09aa0a12013c547004e1fcc1798864804f26dc052915901862c4a00cc007001e0024a23813d0002064c411838d037a21c40ed81bf00a6060c65b80190fb2059c42e885b003e0214a7e8adf15c213444ae841f08a21204353851c804b001c0a9800f0002064c4119447037a04a40df8023159a2b1c4f18f1f1ad209b414f93690596061c0f28219065a1ca405d81a28047001c1c69447037a00040c9800f03ea054c4118a19025206fc0d58cb7003202b400f8adb13c63c7c13681e504321ca427f401f853e4da416581988023001c00780010326208c0ed8009288e0454455815300362b64008877f005a0dac0ae401b8002511c098937d0d120c4c015834d0686491c1dc8710802315c4094838d0dae00046d08ddb00a600ec3ec81670c96006c168966d010a004410182052cea0dbc908401b871a00040c99447037a04a46d080530fe200ec6ed81f5104606fc11180a5015a1a7c2b2916b14ae2b6c6ad8f1f04da07941968239283a026c8d180a30bed001e00094470046007c003944705c63322003c01b003e511c17180070052000458e8c2d18a6305c00a853f0aea22da00ec2e300020072011cc05193650846194021a4d2067c0c080a4803f006c0009447003e0a840e28bf500f24f245f9401f803622ac664800118a62bec631401b80120004a23801b047601e400f82a121d62fd41b581cc803f0004013801b8036511c0e280010b6500766648c2c8037511c0e28035001200041b5802280130004a2382df00120e340df8129037a064c0ed8823003a0b8c0ce829b002a14fc090921b016615e469b864b027a04748fa801a803b000416f800903b6511c0de801d115600ba00ec33b0002064c41181c9071a511c0de8129003e0dec08e825b134a0074455815d226a054a00fc8ab003700040c9882303920e34a2381bd02a600cc89a8eb5134a057456c8adf15c2192c00e8da11f6a25741bf811d00c2014a004c001288e007c065800105be511c004801f0035001e0008006803f0084012801e80430004a238009004233240fb4025a88e002401a8003004900a6000802799922ffa012d44700020024011c8c911690086a2380091156095a00fd4470012095a009c153051a0e340098e0f023a22a43ec819d04ee49da00ec64b238100660c18cb703560292008c20500fe0512005c00b18c60b742ec80131881002e2e48bc901fa17c424a8c40800f33240da4001800e00c445480190252001c027801f0032054c0078129071a004400380310676511c13481bd039e0074012815d08f6002c09e85cd0aba053c01081b100021c9481e8acd158e356c78f82191ad2075c6e6831705560bc2010c13d02ba0084525816100b900861c6940100b9002e010800b0626018a010c7a30ffa01dc084874f019e089ca34401d803204a4003944704d2073c00f8153001e0e340088031000a041400e815d004206c499581ac8043006400f8153000e00c40088129288e09a40e78005003a057423d81050ef21c74308838d037a003c19d807300b6159434f809d0292020c3ec903d015e55a45668a8707d60fb40b2811f1be900660038019288e009a00cc019003e2fd400880070062511c8758021004a531a010c007288e43ac00c801f17ea00440188005040e073400ec61100fa1ebc0ba867b00cd00660039447038900460088019003e00440a981c9001e04a41c680070042511c13481bd01b2073c00e802e8043)) (q (ReplayFast.packedGroup 3 0x464128188801f1fc43f981708007002c0008193000e003c070877f005a05741b5800300260722007c007001a0024005819d062a00040c99447037a06fc1c682e3051a00440a98565001e041400a8acd159e278c4f78e791e3e050c5568a1f048e087c99a87270e52080c00c815d08f6146400d812d030e03bc4dc8349201a085c3b18e5680370574101810503260e343ec87f10fe61d5400d80b9089626ec16a853b12ce01142544019a66a0c5410f81bf071a119c3a987550f521f640e781a7069220940c340158016001c0068009071a511c0de80010326067418a828d0022054c2b2800f020a06fc171818300a6) (q (ReplayFast.packedGroup 2 0x4a238007051a003400482e300160e340df81bd0326067418a8003000a04f43978d950ca6422c01b8acd159e2b4c12782a70e4e1ca44f78d5b155a257405d80c1023206840f389af136a264400780110f021d64020834b201a39ec1f3818901f2124484d40118e52004c10b80170022069a009d3171cae) (ReplayFast.packedGroup 0 0x2762))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2398580 : (runProg 6 (evenMask 217) (s2398580,get4 s2398580 0) p2398580).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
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
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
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
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1807 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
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
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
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
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h51 h58 h64 h93 h94 h102 h123 h188
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u29 := (R u93 Z1428 93)
  have u30 := (R u94 Z1481 94)
  have u115 := (R u51 Z2594 51)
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
  have good : Claims4 f s2398580 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2783,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z3616,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1567,Z4060,Z1567,Z1567⟩,Z2254⟩,⟨⟨(R u71 Z312 71),Z2903,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1001,Z3782,Z1001,Z1001⟩,⟨(R u51 Z1763 51),Z4145,(R u51 Z1763 51),(R u51 Z1763 51)⟩,(R Z2377 u102 102)⟩,⟨⟨Z506,(R u123 Z3243 123),Z506,Z506⟩,⟨Z1194,Z3915,Z1194,Z1194⟩,(R u6 Z1924 6),Z2471⟩,⟨⟨(R u6 Z648 6),Z3390,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1390,Z3986,Z1390,Z1390⟩,Z2132,(R u51 Z2654 51)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2810,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z878,Z3656,Z878,Z878⟩,⟨(R (R Z1610 u30 30) u64 64),Z4091,(R (R Z1610 u30 30) u64 64),(R (R Z1610 u30 30) u64 64)⟩,Z2270⟩,⟨⟨(R u1 Z377 1),(R u123 (R u121 Z3026 121) 123),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1063 6),Z3816,(R u6 Z1063 6),(R u6 Z1063 6)⟩,⟨Z1807,Z4167,Z1807,Z1807⟩,Z2395⟩,⟨⟨Z532,Z3299,Z532,Z532⟩,⟨Z1269,Z3933,Z1269,Z1269⟩,(R u71 Z1991 71),(R u57 Z2496 57)⟩,⟨⟨(R u7 Z695 7),Z3437,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1414,Z4006,Z1414,Z1414⟩,(R Z2169 u122 122),Z2685⟩⟩,⟨⟨⟨Z141,Z2840,Z141,Z141⟩,⟨(R u51 Z916 51),Z3710,(R u51 Z916 51),(R u51 Z916 51)⟩,⟨Z1661,Z4109,Z1661,Z1661⟩,(R Z2324 u105 105)⟩,⟨⟨Z437,(R u123 Z3085 123),Z437,Z437⟩,⟨(R u7 Z1116 7),Z3861,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1842,Z2419⟩,⟨⟨Z563,Z3316,Z563,Z563⟩,⟨Z1328,Z3950,Z1328,Z1328⟩,Z2023,(R Z2565 u58 58)⟩,⟨⟨Z735,Z3501,Z735,Z735⟩,⟨(R u94 (R u93 Z1508 93) 94),Z4023,(R u94 (R u93 Z1508 93) 94),(R u94 (R u93 Z1508 93) 94)⟩,Z2214,Z2721⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z2880 u64 64),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z963,Z3746,Z963,Z963⟩,⟨Z1721,Z4127,Z1721,Z1721⟩,Z2343⟩,⟨⟨Z472,(R (R Z3179 u58 58) u64 64),Z472,Z472⟩,⟨(R u71 Z1155 71),Z3886,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1875 u5 5),Z2444⟩,⟨⟨(R (R Z604 u5 5) u29 29),Z3351,(R (R Z604 u5 5) u29 29),(R (R Z604 u5 5) u29 29)⟩,⟨(R Z1369 u89 89),Z3970,(R Z1369 u89 89),(R Z1369 u89 89)⟩,(R u57 Z2072 57),(R u51 Z2606 51)⟩,⟨⟨Z784,Z3564,Z784,Z784⟩,⟨(R u94 Z1533 94),Z4041,(R u94 Z1533 94),(R u94 Z1533 94)⟩,Z2235,Z2757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2790,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z850,Z3623,Z850,Z850⟩,⟨(R u93 Z1572 93),Z4065,(R u93 Z1572 93),(R u93 Z1572 93)⟩,Z2258⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2907,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R (R Z1025 u5 5) u29 29),Z3787,(R (R Z1025 u5 5) u29 29),(R (R Z1025 u5 5) u29 29)⟩,⟨Z1777,Z4150,Z1777,Z1777⟩,Z2382⟩,⟨⟨Z513,(R u123 Z3255 123),Z513,Z513⟩,⟨Z1202,Z3919,Z1202,Z1202⟩,(R u7 Z1962 7),Z2476⟩,⟨⟨(R u94 (R u70 Z667 70) 94),Z3413,(R u94 (R u70 Z667 70) 94),(R u94 (R u70 Z667 70) 94)⟩,⟨Z1394,Z3992,Z1394,Z1394⟩,(R Z2141 u58 58),Z2658⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2814,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z886,Z3663,Z886,Z886⟩,⟨Z1620,Z4095,Z1620,Z1620⟩,Z2278⟩,⟨⟨Z391,(R u123 (R u121 Z3038 121) 123),Z391,Z391⟩,⟨(R u70 Z1086 70),Z3827,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1822,Z2401⟩,⟨⟨Z540,Z3303,Z540,Z540⟩,⟨Z1283,Z3937,Z1283,Z1283⟩,(R u71 Z1999 71),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R u7 Z704 7),Z3446,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1418,Z4010,Z1418,Z1418⟩,Z2179,Z2689⟩⟩,⟨⟨⟨Z164,(R Z2853 u115 115),Z164,Z164⟩,⟨Z929,Z3716,Z929,Z929⟩,⟨(R (R Z1687 u105 105) u113 113),Z4113,(R (R Z1687 u105 105) u113 113),(R (R Z1687 u105 105) u113 113)⟩,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z446,Z3095,Z446,Z446⟩,⟨(R u7 Z1124 7),Z3874,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1848,Z2424⟩,⟨⟨Z567,Z3320,Z567,Z567⟩,⟨Z1339,Z3956,Z1339,Z1339⟩,Z2034,Z2583⟩,⟨⟨Z751,Z3510,Z751,Z751⟩,⟨(R u94 (R u93 Z1512 93) 94),Z4028,(R u94 (R u93 Z1512 93) 94),(R u94 (R u93 Z1512 93) 94)⟩,Z2223,Z2729⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z2885 u64 64),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z975,Z3756,Z975,Z975⟩,⟨(R Z1741 u102 102),Z4131,(R Z1741 u102 102),(R Z1741 u102 102)⟩,Z2351⟩,⟨⟨Z478,(R (R (R Z3184 u30 30) u58 58) u64 64),Z478,Z478⟩,⟨Z1168,Z3901,Z1168,Z1168⟩,Z1892,(R Z2458 u64 64)⟩,⟨⟨(R u93 Z612 93),Z3359,(R u93 Z612 93),(R u93 Z612 93)⟩,⟨Z1378,Z3974,Z1378,Z1378⟩,(R u57 Z2080 57),(R (R u51 Z2616 51) u59 59)⟩,⟨⟨Z791,Z3570,Z791,Z791⟩,⟨Z1541,Z4046,Z1541,Z1541⟩,Z2239,Z2762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z2800 u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z860,Z3635,Z860,Z860⟩,⟨Z1578,Z4069,Z1578,Z1578⟩,Z2262⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2911,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u93 Z1039 93),Z3794,(R u93 Z1039 93),(R u93 Z1039 93)⟩,⟨(R Z1798 u115 115),Z4159,(R Z1798 u115 115),(R Z1798 u115 115)⟩,Z2386⟩,⟨⟨Z524,Z3291,Z524,Z524⟩,⟨Z1212,Z3923,Z1212,Z1212⟩,(R u7 Z1971 7),Z2482⟩,⟨⟨(R u70 Z674 70),Z3424,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1405,Z3996,Z1405,Z1405⟩,Z2156,Z2662⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u51 Z2819 51),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z896,Z3677,Z896,Z896⟩,⟨Z1638,Z4100,Z1638,Z1638⟩,Z2300⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3072,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1095 70),Z3831,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1828,Z2410⟩,⟨⟨Z551,Z3307,Z551,Z551⟩,⟨(R (R Z1294 u30 30) u58 58),Z3942,(R (R Z1294 u30 30) u58 58),(R (R Z1294 u30 30) u58 58)⟩,(R u71 Z2004 71),Z2545⟩,⟨⟨(R u71 Z720 71),Z3472,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1422,Z4014,Z1422,Z1422⟩,Z2188,Z2693⟩⟩,⟨⟨⟨Z190,(R Z2858 u115 115),Z190,Z190⟩,⟨(R Z950 u115 115),Z3722,(R Z950 u115 115),(R Z950 u115 115)⟩,⟨Z1698,Z4118,Z1698,Z1698⟩,Z2332⟩,⟨⟨Z454,(R Z3104 u122 122),Z454,Z454⟩,⟨(R u71 Z1139 71),Z3878,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1852,Z2432⟩,⟨⟨Z575,Z3327,Z575,Z575⟩,⟨(R Z1347 u59 59),Z3960,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z2045,(R Z2590 u113 113)⟩,⟨⟨Z761,Z3519,Z761,Z761⟩,⟨(R u94 (R u93 Z1517 93) 94),Z4032,(R u94 (R u93 Z1517 93) 94),(R u94 (R u93 Z1517 93) 94)⟩,Z2227,(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2889,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z988,Z3760,Z988,Z988⟩,⟨Z1746,Z4136,Z1746,Z1746⟩,Z2359⟩,⟨⟨Z486,(R (R Z3205 u122 122) u125 125),Z486,Z486⟩,⟨Z1176,Z3905,Z1176,Z1176⟩,(R u6 Z1909 6),Z2462⟩,⟨⟨Z619,Z3376,Z619,Z619⟩,⟨Z1382,Z3978,Z1382,Z1382⟩,Z2117,(R (R u51 Z2620 51) u59 59)⟩,⟨⟨(R u1 Z800 1),Z3577,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1553,Z4051,Z1553,Z1553⟩,Z2243,Z2767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z2805 u102 102),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z872,Z3651,Z872,Z872⟩,⟨Z1592,Z4074,Z1592,Z1592⟩,Z2266⟩,⟨⟨Z368,(R u57 Z2926 57),Z368,Z368⟩,⟨(R u93 Z1048 93),Z3803,(R u93 Z1048 93),(R u93 Z1048 93)⟩,⟨Z1802,Z4163,Z1802,Z1802⟩,Z2390⟩,⟨⟨Z528,Z3295,Z528,Z528⟩,⟨(R u57 Z1226 57),Z3929,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u7 Z1977 7),Z2486⟩,⟨⟨Z686,Z3432,Z686,Z686⟩,⟨Z1409,Z4000,Z1409,Z1409⟩,(R Z2165 u105 105),Z2666⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u51 Z2824 51),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z903,Z3696,Z903,Z903⟩,⟨(R u1 Z1649 1),Z4104,(R u1 Z1649 1),(R u1 Z1649 1)⟩,Z2306⟩,⟨⟨Z427,(R (R (R Z3076 u58 58) u59 59) u188 188),Z427,Z427⟩,⟨(R u70 Z1102 70),Z3839,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1837,Z2414⟩,⟨⟨Z557,Z3312,Z557,Z557⟩,⟨(R (R Z1319 u89 89) u122 122),Z3946,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z2016,Z2557⟩,⟨⟨(R u71 Z727 71),Z3491,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R u94 (R u93 Z1457 93) 94),Z4019,(R u94 (R u93 Z1457 93) 94),(R u94 (R u93 Z1457 93) 94)⟩,(R Z2195 u59 59),(R Z2697 u115 115)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2865,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z956,Z3733,Z956,Z956⟩,⟨Z1707,Z4122,Z1707,Z1707⟩,Z2339⟩,⟨⟨Z463,(R u57 Z3116 57),Z463,Z463⟩,⟨(R u71 Z1148 71),Z3882,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1864,Z2436⟩,⟨⟨Z579,Z3335,Z579,Z579⟩,⟨(R u123 Z1357 123),Z3964,(R u123 Z1357 123),(R u123 Z1357 123)⟩,(R Z2061 u102 102),(R u51 Z2598 51)⟩,⟨⟨Z772,Z3547,Z772,Z772⟩,⟨(R u94 Z1522 94),Z4037,(R u94 Z1522 94),(R u94 Z1522 94)⟩,Z2231,Z2753⟩⟩,⟨⟨⟨(R u71 Z308 71),Z2896,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z995,Z3775,Z995,Z995⟩,⟨(R u51 Z1752 51),Z4140,(R u51 Z1752 51),(R u51 Z1752 51)⟩,Z2367⟩,⟨⟨Z496,(R (R Z3233 u59 59) u64 64),Z496,Z496⟩,⟨Z1186,Z3909,Z1186,Z1186⟩,(R u6 Z1918 6),Z2466⟩,⟨⟨(R u6 Z635 6),Z3384,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1386,Z3982,Z1386,Z1386⟩,Z2124,(R u51 Z2650 51)⟩,⟨⟨(R u1 Z809 1),Z3611,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨(R u93 Z1563 93),Z4055,(R u93 Z1563 93),(R u93 Z1563 93)⟩,Z2250,Z2776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2784,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z845,Z3618,Z845,Z845⟩,⟨Z1569,Z4061,Z1569,Z1569⟩,Z2255⟩,⟨⟨(R u71 Z313 71),Z2904,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1002,Z3783,Z1002,Z1002⟩,⟨Z1768,Z4146,Z1768,Z1768⟩,(R Z2379 u102 102)⟩,⟨⟨Z507,(R u123 Z3244 123),Z507,Z507⟩,⟨Z1196,Z3916,Z1196,Z1196⟩,(R u6 Z1925 6),Z2472⟩,⟨⟨(R u6 Z651 6),Z3405,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1391,Z3989,Z1391,Z1391⟩,Z2135,(R u51 Z2655 51)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u51 Z2811 51),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z880,Z3658,Z880,Z880⟩,⟨(R Z1612 u64 64),Z4092,(R Z1612 u64 64),(R Z1612 u64 64)⟩,Z2273⟩,⟨⟨(R u1 Z382 1),(R u123 (R u121 Z3028 121) 123),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1069 6),Z3817,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1811,Z2396⟩,⟨⟨Z534,Z3300,Z534,Z534⟩,⟨Z1271,Z3934,Z1271,Z1271⟩,(R u71 Z1993 71),(R u57 Z2497 57)⟩,⟨⟨(R u7 Z700 7),Z3439,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1415,Z4007,Z1415,Z1415⟩,Z2170,Z2686⟩⟩,⟨⟨⟨Z161,Z2841,Z161,Z161⟩,⟨Z919,Z3712,Z919,Z919⟩,⟨(R u65 Z1670 65),Z4110,(R u65 Z1670 65),(R u65 Z1670 65)⟩,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z440,(R u123 Z3086 123),Z440,Z440⟩,⟨(R u7 Z1118 7),Z3866,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1844,Z2420⟩,⟨⟨Z564,Z3317,Z564,Z564⟩,⟨Z1330,Z3953,Z1330,Z1330⟩,Z2025,(R Z2566 u58 58)⟩,⟨⟨Z739,Z3505,Z739,Z739⟩,⟨(R u94 (R u93 Z1509 93) 94),Z4024,(R u94 (R u93 Z1509 93) 94),(R u94 (R u93 Z1509 93) 94)⟩,(R u123 Z2215 123),Z2722⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z2881 u64 64),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z972,Z3749,Z972,Z972⟩,⟨Z1722,Z4128,Z1722,Z1722⟩,Z2345⟩,⟨⟨Z473,(R (R (R Z3180 u30 30) u58 58) u64 64),Z473,Z473⟩,⟨(R u71 Z1156 71),Z3896,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1876 u5 5),Z2446⟩,⟨⟨Z607,Z3352,Z607,Z607⟩,⟨Z1375,Z3971,Z1375,Z1375⟩,(R u57 Z2074 57),(R u51 Z2607 51)⟩,⟨⟨Z786,Z3566,Z786,Z786⟩,⟨Z1534,Z4043,Z1534,Z1534⟩,Z2236,Z2758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2792,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z854,Z3627,Z854,Z854⟩,⟨(R u93 Z1573 93),Z4066,(R u93 Z1573 93),(R u93 Z1573 93)⟩,Z2259⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2908,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u93 Z1032 93),Z3789,(R u93 Z1032 93),(R u93 Z1032 93)⟩,⟨(R Z1795 u115 115),Z4151,(R Z1795 u115 115),(R Z1795 u115 115)⟩,Z2383⟩,⟨⟨Z516,(R u123 Z3256 123),Z516,Z516⟩,⟨Z1204,Z3920,Z1204,Z1204⟩,(R u7 Z1965 7),Z2477⟩,⟨⟨(R u70 Z668 70),Z3415,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1395,Z3993,Z1395,Z1395⟩,(R Z2142 u58 58),Z2659⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2815,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z889,Z3665,Z889,Z889⟩,⟨(R u94 Z1626 94),Z4097,(R u94 Z1626 94),(R u94 Z1626 94)⟩,Z2287⟩,⟨⟨(R u65 Z396 65),(R u123 (R u121 Z3041 121) 123),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1089 70),Z3828,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1823,Z2404⟩,⟨⟨Z548,Z3304,Z548,Z548⟩,⟨(R (R Z1291 u30 30) u58 58),Z3938,(R (R Z1291 u30 30) u58 58),(R (R Z1291 u30 30) u58 58)⟩,(R u71 Z2000 71),(R u57 Z2505 57)⟩,⟨⟨(R u7 Z706 7),Z3469,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1419,Z4011,Z1419,Z1419⟩,Z2181,Z2690⟩⟩,⟨⟨⟨Z187,(R Z2854 u115 115),Z187,Z187⟩,⟨Z935,Z3718,Z935,Z935⟩,⟨Z1693,Z4114,Z1693,Z1693⟩,Z2329⟩,⟨⟨Z448,Z3096,Z448,Z448⟩,⟨(R u7 Z1127 7),Z3875,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1849,Z2425⟩,⟨⟨Z569,Z3321,Z569,Z569⟩,⟨(R Z1344 u59 59),Z3957,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z2035,Z2586⟩,⟨⟨Z755,Z3512,Z755,Z755⟩,⟨(R u94 (R u93 Z1513 93) 94),Z4029,(R u94 (R u93 Z1513 93) 94),(R u94 (R u93 Z1513 93) 94)⟩,Z2224,Z2736⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2886,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z976,Z3757,Z976,Z976⟩,⟨(R Z1742 u102 102),Z4132,(R Z1742 u102 102),(R Z1742 u102 102)⟩,Z2353⟩,⟨⟨Z480,Z3198,Z480,Z480⟩,⟨Z1170,Z3902,Z1170,Z1170⟩,Z1895,(R Z2459 u64 64)⟩,⟨⟨Z613,Z3372,Z613,Z613⟩,⟨Z1379,Z3975,Z1379,Z1379⟩,(R u57 Z2081 57),(R u51 Z2617 51)⟩,⟨⟨Z792,Z3572,Z792,Z792⟩,⟨Z1543,Z4047,Z1543,Z1543⟩,Z2240,Z2764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z2802 u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z863,Z3641,Z863,Z863⟩,⟨Z1579,Z4070,Z1579,Z1579⟩,Z2263⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u57 Z2923 57),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u93 Z1041 93),Z3795,(R u93 Z1041 93),(R u93 Z1041 93)⟩,⟨Z1799,Z4160,Z1799,Z1799⟩,Z2387⟩,⟨⟨Z525,Z3292,Z525,Z525⟩,⟨Z1213,Z3924,Z1213,Z1213⟩,(R u7 Z1973 7),Z2483⟩,⟨⟨(R u94 (R u70 Z676 70) 94),Z3425,(R u94 (R u70 Z676 70) 94),(R u94 (R u70 Z676 70) 94)⟩,⟨Z1406,Z3997,Z1406,Z1406⟩,Z2158,Z2663⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2820,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z898,Z3686,Z898,Z898⟩,⟨Z1640,Z4101,Z1640,Z1640⟩,Z2301⟩,⟨⟨Z421,(R (R (R (R Z3073 u58 58) u59 59) u64 64) u188 188),Z421,Z421⟩,⟨(R u94 (R u70 Z1097 70) 94),Z3833,(R u94 (R u70 Z1097 70) 94),(R u94 (R u70 Z1097 70) 94)⟩,Z1829,Z2411⟩,⟨⟨Z552,Z3308,Z552,Z552⟩,⟨(R (R Z1295 u30 30) u58 58),Z3943,(R (R Z1295 u30 30) u58 58),(R (R Z1295 u30 30) u58 58)⟩,Z2005,Z2548⟩,⟨⟨(R u71 Z721 71),Z3475,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1423,Z4015,Z1423,Z1423⟩,(R Z2191 u59 59),(R Z2694 u115 115)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2859,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z951,Z3724,Z951,Z951⟩,⟨Z1701,Z4119,Z1701,Z1701⟩,Z2335⟩,⟨⟨Z457,(R u57 Z3106 57),Z457,Z457⟩,⟨(R u71 Z1142 71),Z3879,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1857,Z2433⟩,⟨⟨Z576,Z3328,Z576,Z576⟩,⟨(R Z1348 u59 59),Z3961,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z2054,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z766,Z3524,Z766,Z766⟩,⟨(R u94 Z1518 94),Z4033,(R u94 Z1518 94),(R u94 Z1518 94)⟩,Z2228,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z2890,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z989,Z3761,Z989,Z989⟩,⟨Z1748,Z4137,Z1748,Z1748⟩,Z2361⟩,⟨⟨Z490,Z3211,Z490,Z490⟩,⟨Z1178,Z3906,Z1178,Z1178⟩,(R u6 Z1912 6),Z2463⟩,⟨⟨(R u93 Z622 93),Z3378,(R u93 Z622 93),(R u93 Z622 93)⟩,⟨Z1383,Z3979,Z1383,Z1383⟩,Z2118,Z2647⟩,⟨⟨(R u1 Z802 1),Z3578,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨(R Z1555 u29 29),Z4052,(R Z1555 u29 29),(R Z1555 u29 29)⟩,Z2245,Z2768⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2806,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z873,Z3652,Z873,Z873⟩,⟨Z1593,Z4075,Z1593,Z1593⟩,Z2267⟩,⟨⟨(R u1 Z370 1),(R u57 Z2927 57),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1053 u69 69),Z3805,(R Z1053 u69 69),(R Z1053 u69 69)⟩,⟨Z1803,Z4164,Z1803,Z1803⟩,Z2392⟩,⟨⟨Z529,Z3296,Z529,Z529⟩,⟨(R u57 Z1231 57),Z3930,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u7 Z1978 7),Z2487⟩,⟨⟨(R u7 Z688 7),Z3433,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1410,Z4001,Z1410,Z1410⟩,(R (R Z2166 u105 105) u122 122),Z2667⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2834,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u51 Z905 51),Z3701,(R u51 Z905 51),(R u51 Z905 51)⟩,⟨(R u1 Z1650 1),Z4105,(R u1 Z1650 1),(R u1 Z1650 1)⟩,Z2311⟩,⟨⟨Z431,(R (R (R Z3078 u58 58) u64 64) u188 188),Z431,Z431⟩,⟨(R u94 (R u70 Z1103 70) 94),Z3840,(R u94 (R u70 Z1103 70) 94),(R u94 (R u70 Z1103 70) 94)⟩,Z1838,Z2415⟩,⟨⟨Z558,Z3313,Z558,Z558⟩,⟨Z1322,Z3947,Z1322,Z1322⟩,Z2017,Z2560⟩,⟨⟨(R u71 Z729 71),Z3495,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R u94 (R u93 Z1462 93) 94),Z4020,(R u94 (R u93 Z1462 93) 94),(R u94 (R u93 Z1462 93) 94)⟩,(R Z2196 u59 59),(R Z2698 u115 115)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2871,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z957,Z3735,Z957,Z957⟩,⟨Z1710,Z4123,Z1710,Z1710⟩,Z2340⟩,⟨⟨Z466,(R u57 Z3117 57),Z466,Z466⟩,⟨(R u71 Z1150 71),Z3883,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1866,Z2437⟩,⟨⟨Z580,Z3337,Z580,Z580⟩,⟨Z1365,Z3965,Z1365,Z1365⟩,(R Z2063 u102 102),(R u51 Z2600 51)⟩,⟨⟨Z775,Z3550,Z775,Z775⟩,⟨(R u94 Z1523 94),Z4038,(R u94 Z1523 94),(R u94 Z1523 94)⟩,Z2232,Z2754⟩⟩,⟨⟨⟨(R u71 Z309 71),Z2897,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z998,Z3776,Z998,Z998⟩,⟨(R u51 Z1754 51),Z4142,(R u51 Z1754 51),(R u51 Z1754 51)⟩,Z2368⟩,⟨⟨Z500,(R (R Z3234 u59 59) u64 64),Z500,Z500⟩,⟨Z1187,Z3910,Z1187,Z1187⟩,(R u6 Z1920 6),Z2467⟩,⟨⟨(R u6 Z638 6),Z3385,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1387,Z3983,Z1387,Z1387⟩,Z2126,(R u51 Z2651 51)⟩,⟨⟨(R u65 Z821 65),Z3613,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R u93 Z1564 93),Z4056,(R u93 Z1564 93),(R u93 Z1564 93)⟩,Z2251,Z2779⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2786,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z847,Z3619,Z847,Z847⟩,⟨Z1570,Z4062,Z1570,Z1570⟩,Z2256⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2905,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1003,Z3784,Z1003,Z1003⟩,⟨Z1773,Z4148,Z1773,Z1773⟩,(R Z2380 u102 102)⟩,⟨⟨Z510,Z3247,Z510,Z510⟩,⟨Z1198,Z3917,Z1198,Z1198⟩,Z1926,Z2473⟩,⟨⟨(R u70 Z661 70),Z3410,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1392,Z3990,Z1392,Z1392⟩,(R Z2138 u58 58),(R u51 Z2656 51)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u51 Z2812 51),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z882,Z3660,Z882,Z882⟩,⟨(R (R Z1613 u30 30) u64 64),Z4093,(R (R Z1613 u30 30) u64 64),(R (R Z1613 u30 30) u64 64)⟩,Z2274⟩,⟨⟨(R u1 Z383 1),(R u123 (R u121 Z3029 121) 123),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1073 6),Z3823,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1820,Z2398⟩,⟨⟨Z537,Z3301,Z537,Z537⟩,⟨Z1272,Z3935,Z1272,Z1272⟩,(R u71 Z1994 71),(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R u7 Z701 7),Z3441,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1416,Z4008,Z1416,Z1416⟩,Z2174,Z2687⟩⟩,⟨⟨⟨Z162,Z2846,Z162,Z162⟩,⟨Z925,Z3713,Z925,Z925⟩,⟨(R u65 Z1673 65),Z4111,(R u65 Z1673 65),(R u65 Z1673 65)⟩,(R Z2326 u125 125)⟩,⟨⟨Z442,(R u123 Z3087 123),Z442,Z442⟩,⟨(R u7 Z1120 7),Z3868,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1846,Z2421⟩,⟨⟨Z565,Z3318,Z565,Z565⟩,⟨Z1334,Z3954,Z1334,Z1334⟩,Z2028,(R Z2567 u58 58)⟩,⟨⟨Z745,Z3508,Z745,Z745⟩,⟨(R u94 (R u93 Z1510 93) 94),Z4025,(R u94 (R u93 Z1510 93) 94),(R u94 (R u93 Z1510 93) 94)⟩,(R u123 Z2216 123),Z2725⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z2883 u64 64),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z973,Z3750,Z973,Z973⟩,⟨Z1727,Z4129,Z1727,Z1727⟩,Z2346⟩,⟨⟨Z474,(R (R (R Z3181 u30 30) u58 58) u64 64),Z474,Z474⟩,⟨Z1158,Z3897,Z1158,Z1158⟩,Z1889,Z2448⟩,⟨⟨(R u93 Z609 93),Z3353,(R u93 Z609 93),(R u93 Z609 93)⟩,⟨Z1376,Z3972,Z1376,Z1376⟩,(R u57 Z2076 57),(R u51 Z2610 51)⟩,⟨⟨Z789,Z3568,Z789,Z789⟩,⟨Z1539,Z4044,Z1539,Z1539⟩,Z2237,Z2760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2794,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z856,Z3629,Z856,Z856⟩,⟨(R u93 Z1575 93),Z4067,(R u93 Z1575 93),(R u93 Z1575 93)⟩,Z2260⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2909,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u93 Z1035 93),Z3791,(R u93 Z1035 93),(R u93 Z1035 93)⟩,⟨(R Z1796 u115 115),Z4152,(R Z1796 u115 115),(R Z1796 u115 115)⟩,Z2384⟩,⟨⟨Z521,Z3257,Z521,Z521⟩,⟨Z1207,Z3921,Z1207,Z1207⟩,(R u7 Z1967 7),Z2480⟩,⟨⟨(R u70 Z670 70),Z3417,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1403,Z3994,Z1403,Z1403⟩,(R Z2143 u58 58),Z2660⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u51 Z2817 51),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z892,Z3668,Z892,Z892⟩,⟨(R u94 Z1628 94),Z4098,(R u94 Z1628 94),(R u94 Z1628 94)⟩,Z2297⟩,⟨⟨(R u65 Z399 65),(R u123 (R Z3050 u115 115) 123),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u94 (R u70 Z1091 70) 94),Z3829,(R u94 (R u70 Z1091 70) 94),(R u94 (R u70 Z1091 70) 94)⟩,Z1824,Z2406⟩,⟨⟨Z549,Z3305,Z549,Z549⟩,⟨(R (R Z1292 u30 30) u58 58),Z3940,(R (R Z1292 u30 30) u58 58),(R (R Z1292 u30 30) u58 58)⟩,(R u71 Z2002 71),(R u57 Z2506 57)⟩,⟨⟨(R u71 Z714 71),Z3470,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1420,Z4012,Z1420,Z1420⟩,Z2183,Z2691⟩⟩,⟨⟨⟨Z188,(R Z2855 u115 115),Z188,Z188⟩,⟨(R Z948 u115 115),Z3719,(R Z948 u115 115),(R Z948 u115 115)⟩,⟨Z1695,Z4115,Z1695,Z1695⟩,Z2330⟩,⟨⟨Z450,Z3097,Z450,Z450⟩,⟨(R u7 Z1129 7),Z3876,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1850,Z2427⟩,⟨⟨Z570,Z3323,Z570,Z570⟩,⟨(R Z1345 u59 59),Z3958,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z2042,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z758,Z3515,Z758,Z758⟩,⟨(R u94 (R u93 Z1514 93) 94),Z4030,(R u94 (R u93 Z1514 93) 94),(R u94 (R u93 Z1514 93) 94)⟩,Z2225,Z2742⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2887,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z977,Z3758,Z977,Z977⟩,⟨(R Z1744 u102 102),Z4133,(R Z1744 u102 102),(R Z1744 u102 102)⟩,Z2356⟩,⟨⟨Z481,(R u94 Z3200 94),Z481,Z481⟩,⟨Z1172,Z3903,Z1172,Z1172⟩,(R (R Z1900 u69 69) u102 102),(R Z2460 u64 64)⟩,⟨⟨(R u93 Z616 93),Z3373,(R u93 Z616 93),(R u93 Z616 93)⟩,⟨Z1380,Z3976,Z1380,Z1380⟩,(R u57 Z2083 57),(R (R u51 Z2618 51) u59 59)⟩,⟨⟨(R u1 Z795 1),Z3574,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1544,Z4048,Z1544,Z1544⟩,Z2241,Z2765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z2803 u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z866,Z3642,Z866,Z866⟩,⟨Z1585,Z4072,Z1585,Z1585⟩,Z2264⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u57 Z2924 57),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1043,Z3799,Z1043,Z1043⟩,⟨Z1800,Z4161,Z1800,Z1800⟩,Z2388⟩,⟨⟨Z526,Z3293,Z526,Z526⟩,⟨(R u57 Z1220 57),Z3925,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u7 Z1974 7),Z2484⟩,⟨⟨(R u70 Z677 70),Z3427,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1407,Z3998,Z1407,Z1407⟩,Z2161,Z2664⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2821,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z900,Z3689,Z900,Z900⟩,⟨(R u1 Z1644 1),Z4102,(R u1 Z1644 1),(R u1 Z1644 1)⟩,Z2302⟩,⟨⟨Z424,(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188),Z424,Z424⟩,⟨(R u70 Z1099 70),Z3835,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1832,Z2412⟩,⟨⟨Z553,Z3309,Z553,Z553⟩,⟨(R u94 Z1307 94),Z3944,(R u94 Z1307 94),(R u94 Z1307 94)⟩,Z2011,Z2553⟩,⟨⟨(R u71 Z723 71),Z3488,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1424,Z4016,Z1424,Z1424⟩,(R Z2193 u59 59),(R Z2695 u115 115)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2860,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z952,Z3725,Z952,Z952⟩,⟨Z1704,Z4120,Z1704,Z1704⟩,Z2336⟩,⟨⟨Z459,(R u57 Z3110 57),Z459,Z459⟩,⟨(R u71 Z1144 71),Z3880,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1858,Z2434⟩,⟨⟨Z577,Z3331,Z577,Z577⟩,⟨Z1354,Z3962,Z1354,Z1354⟩,(R Z2059 u102 102),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z769,Z3545,Z769,Z769⟩,⟨(R u94 Z1519 94),Z4035,(R u94 Z1519 94),(R u94 Z1519 94)⟩,Z2229,(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z2891,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z991,Z3762,Z991,Z991⟩,⟨(R u51 Z1749 51),Z4138,(R u51 Z1749 51),(R u51 Z1749 51)⟩,Z2362⟩,⟨⟨Z493,Z3231,Z493,Z493⟩,⟨Z1181,Z3907,Z1181,Z1181⟩,(R u6 Z1914 6),Z2464⟩,⟨⟨(R u93 Z625 93),Z3380,(R u93 Z625 93),(R u93 Z625 93)⟩,⟨Z1384,Z3980,Z1384,Z1384⟩,Z2121,(R u51 Z2648 51)⟩,⟨⟨(R u1 Z804 1),Z3579,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨(R u93 Z1561 93),Z4053,(R u93 Z1561 93),(R u93 Z1561 93)⟩,Z2248,Z2770⟩⟩⟩,⟨⟨⟨⟨Z35,(R u51 Z2807 51),Z35,Z35⟩,⟨Z875,Z3653,Z875,Z875⟩,⟨Z1595,Z4076,Z1595,Z1595⟩,Z2268⟩,⟨⟨(R u1 Z373 1),(R u57 Z2928 57),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1057,Z3806,Z1057,Z1057⟩,⟨Z1804,Z4165,Z1804,Z1804⟩,Z2393⟩,⟨⟨Z530,Z3297,Z530,Z530⟩,⟨(R u57 Z1232 57),Z3931,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1979,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R u7 Z691 7),Z3434,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1411,Z4002,Z1411,Z1411⟩,(R (R Z2167 u105 105) u122 122),Z2673⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2835,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u51 Z907 51),Z3707,(R u51 Z907 51),(R u51 Z907 51)⟩,⟨(R u1 Z1653 1),Z4106,(R u1 Z1653 1),(R u1 Z1653 1)⟩,Z2317⟩,⟨⟨Z433,(R u123 Z3083 123),Z433,Z433⟩,⟨Z1110,Z3841,Z1110,Z1110⟩,Z1839,Z2416⟩,⟨⟨Z560,Z3314,Z560,Z560⟩,⟨Z1325,Z3948,Z1325,Z1325⟩,Z2019,(R Z2562 u58 58)⟩,⟨⟨(R u71 Z730 71),Z3498,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R u93 Z1468 93),Z4021,(R u93 Z1468 93),(R u93 Z1468 93)⟩,(R u123 Z2202 123),Z2700⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2872,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z958,Z3737,Z958,Z958⟩,⟨Z1715,Z4124,Z1715,Z1715⟩,Z2341⟩,⟨⟨Z468,(R u57 Z3122 57),Z468,Z468⟩,⟨(R u71 Z1152 71),Z3884,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1869,Z2440⟩,⟨⟨Z584,Z3339,Z584,Z584⟩,⟨(R u123 Z1367 123),Z3966,(R u123 Z1367 123),(R u123 Z1367 123)⟩,(R u57 Z2067 57),(R u51 Z2601 51)⟩,⟨⟨Z778,Z3555,Z778,Z778⟩,⟨(R u94 Z1525 94),Z4039,(R u94 Z1525 94),(R u94 Z1525 94)⟩,Z2233,Z2755⟩⟩,⟨⟨⟨(R u71 Z310 71),Z2899,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z999,Z3778,Z999,Z999⟩,⟨Z1757,Z4143,Z1757,Z1757⟩,Z2371⟩,⟨⟨Z503,(R (R Z3236 u59 59) u64 64),Z503,Z503⟩,⟨Z1190,Z3913,Z1190,Z1190⟩,(R u6 Z1921 6),Z2469⟩,⟨⟨(R u6 Z642 6),Z3386,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1388,Z3984,Z1388,Z1388⟩,Z2128,(R u51 Z2652 51)⟩,⟨⟨(R u65 Z824 65),Z3614,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1565,Z4058,Z1565,Z1565⟩,Z2252,Z2780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2788,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z849,Z3620,Z849,Z849⟩,⟨(R u93 Z1571 93),Z4064,(R u93 Z1571 93),(R u93 Z1571 93)⟩,Z2257⟩,⟨⟨Z315,Z2906,Z315,Z315⟩,⟨Z1004,Z3786,Z1004,Z1004⟩,⟨Z1774,Z4149,Z1774,Z1774⟩,(R Z2381 u102 102)⟩,⟨⟨Z512,(R u123 Z3254 123),Z512,Z512⟩,⟨Z1200,Z3918,Z1200,Z1200⟩,Z1958,Z2475⟩,⟨⟨(R u70 Z664 70),Z3412,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1393,Z3991,Z1393,Z1393⟩,(R Z2140 u58 58),(R u51 Z2657 51)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u51 Z2813 51),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z884,Z3661,Z884,Z884⟩,⟨Z1619,Z4094,Z1619,Z1619⟩,Z2276⟩,⟨⟨(R u1 Z385 1),(R u123 (R u121 Z3037 121) 123),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1076 6),Z3826,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1821,Z2399⟩,⟨⟨Z538,Z3302,Z538,Z538⟩,⟨Z1277,Z3936,Z1277,Z1277⟩,(R u71 Z1997 71),(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R u7 Z703 7),Z3443,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1417,Z4009,Z1417,Z1417⟩,Z2177,Z2688⟩⟩,⟨⟨⟨Z163,Z2847,Z163,Z163⟩,⟨Z926,Z3715,Z926,Z926⟩,⟨(R u65 Z1679 65),Z4112,(R u65 Z1679 65),(R u65 Z1679 65)⟩,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z443,(R u123 Z3088 123),Z443,Z443⟩,⟨(R u7 Z1122 7),Z3873,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1847,Z2422⟩,⟨⟨Z566,Z3319,Z566,Z566⟩,⟨Z1336,Z3955,Z1336,Z1336⟩,Z2033,Z2579⟩,⟨⟨Z749,Z3509,Z749,Z749⟩,⟨(R u94 (R u93 Z1511 93) 94),Z4027,(R u94 (R u93 Z1511 93) 94),(R u94 (R u93 Z1511 93) 94)⟩,(R Z2218 u105 105),Z2726⟩⟩,⟨⟨⟨(R (R u70 (R Z280 u69 69) 70) u102 102),(R Z2884 u64 64),(R (R u70 (R Z280 u69 69) 70) u102 102),(R (R u70 (R Z280 u69 69) 70) u102 102)⟩,⟨Z974,Z3754,Z974,Z974⟩,⟨Z1733,Z4130,Z1733,Z1733⟩,Z2348⟩,⟨⟨Z477,(R (R Z3183 u30 30) u58 58),Z477,Z477⟩,⟨Z1163,Z3900,Z1163,Z1163⟩,Z1890,(R Z2456 u64 64)⟩,⟨⟨Z610,Z3357,Z610,Z610⟩,⟨Z1377,Z3973,Z1377,Z1377⟩,(R u57 Z2078 57),(R (R u51 Z2615 51) u59 59)⟩,⟨⟨Z790,Z3569,Z790,Z790⟩,⟨Z1540,Z4045,Z1540,Z1540⟩,Z2238,Z2761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2797,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z858,Z3632,Z858,Z858⟩,⟨(R u93 Z1576 93),Z4068,(R u93 Z1576 93),(R u93 Z1576 93)⟩,Z2261⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2910,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1037,Z3792,Z1037,Z1037⟩,⟨(R Z1797 u115 115),Z4158,(R Z1797 u115 115),(R Z1797 u115 115)⟩,Z2385⟩,⟨⟨Z522,(R Z3261 u125 125),Z522,Z522⟩,⟨Z1210,Z3922,Z1210,Z1210⟩,(R u7 Z1968 7),Z2481⟩,⟨⟨(R u94 (R u70 Z673 70) 94),Z3422,(R u94 (R u70 Z673 70) 94),(R u94 (R u70 Z673 70) 94)⟩,⟨Z1404,Z3995,Z1404,Z1404⟩,Z2154,Z2661⟩⟩,⟨⟨⟨Z88,(R u51 Z2818 51),Z88,Z88⟩,⟨Z894,Z3670,Z894,Z894⟩,⟨Z1630,Z4099,Z1630,Z1630⟩,Z2299⟩,⟨⟨(R u65 Z405 65),Z3052,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1093 70),Z3830,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1825,Z2409⟩,⟨⟨Z550,Z3306,Z550,Z550⟩,⟨(R Z1293 u58 58),Z3941,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u71 Z2003 71),Z2541⟩,⟨⟨(R u71 Z717 71),Z3471,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1421,Z4013,Z1421,Z1421⟩,Z2185,Z2692⟩⟩,⟨⟨⟨Z189,(R Z2857 u115 115),Z189,Z189⟩,⟨(R Z949 u115 115),Z3721,(R Z949 u115 115),(R Z949 u115 115)⟩,⟨Z1696,Z4116,Z1696,Z1696⟩,Z2331⟩,⟨⟨Z451,Z3098,Z451,Z451⟩,⟨(R u7 Z1130 7),Z3877,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1851,Z2430⟩,⟨⟨Z574,Z3325,Z574,Z574⟩,⟨(R Z1346 u59 59),Z3959,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z2043,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z760,Z3517,Z760,Z760⟩,⟨(R u94 (R u93 Z1516 93) 94),Z4031,(R u94 (R u93 Z1516 93) 94),(R u94 (R u93 Z1516 93) 94)⟩,Z2226,(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2888,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z985,Z3759,Z985,Z985⟩,⟨(R Z1745 u102 102),Z4135,(R Z1745 u102 102),(R Z1745 u102 102)⟩,Z2358⟩,⟨⟨Z484,(R u94 Z3204 94),Z484,Z484⟩,⟨Z1174,Z3904,Z1174,Z1174⟩,(R (R Z1901 u69 69) u102 102),(R Z2461 u64 64)⟩,⟨⟨(R u93 Z618 93),Z3375,(R u93 Z618 93),(R u93 Z618 93)⟩,⟨Z1381,Z3977,Z1381,Z1381⟩,Z2086,(R (R u51 Z2619 51) u59 59)⟩,⟨⟨(R u1 Z798 1),Z3575,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1552,Z4050,Z1552,Z1552⟩,Z2242,Z2766⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z2804 u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z868,Z3644,Z868,Z868⟩,⟨Z1587,Z4073,Z1587,Z1587⟩,Z2265⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u57 Z2925 57),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u93 Z1045 93),Z3801,(R u93 Z1045 93),(R u93 Z1045 93)⟩,⟨Z1801,Z4162,Z1801,Z1801⟩,Z2389⟩,⟨⟨Z527,Z3294,Z527,Z527⟩,⟨(R u57 Z1225 57),Z3926,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u7 Z1976 7),Z2485⟩,⟨⟨(R u94 (R u70 Z679 70) 94),Z3428,(R u94 (R u70 Z679 70) 94),(R u94 (R u70 Z679 70) 94)⟩,⟨Z1408,Z3999,Z1408,Z1408⟩,(R (R Z2164 u105 105) u122 122),Z2665⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u51 Z2823 51),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u51 Z902 51),Z3690,(R u51 Z902 51),(R u51 Z902 51)⟩,⟨(R u1 Z1647 1),Z4103,(R u1 Z1647 1),(R u1 Z1647 1)⟩,Z2304⟩,⟨⟨Z425,(R (R (R (R Z3075 u58 58) u59 59) u64 64) u188 188),Z425,Z425⟩,⟨(R u94 (R u70 Z1100 70) 94),Z3837,(R u94 (R u70 Z1100 70) 94),(R u94 (R u70 Z1100 70) 94)⟩,Z1836,Z2413⟩,⟨⟨Z554,Z3310,Z554,Z554⟩,⟨(R u94 Z1312 94),Z3945,(R u94 Z1312 94),(R u94 Z1312 94)⟩,Z2013,Z2554⟩,⟨⟨(R u71 Z726 71),Z3489,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R u94 (R u93 Z1456 93) 94),Z4017,(R u94 (R u93 Z1456 93) 94),(R u94 (R u93 Z1456 93) 94)⟩,(R Z2194 u59 59),(R Z2696 u115 115)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2863,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z953,Z3726,Z953,Z953⟩,⟨Z1705,Z4121,Z1705,Z1705⟩,Z2337⟩,⟨⟨Z460,(R u57 Z3111 57),Z460,Z460⟩,⟨(R u71 Z1146 71),Z3881,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1860,Z2435⟩,⟨⟨Z578,Z3333,Z578,Z578⟩,⟨(R u123 Z1355 123),Z3963,(R u123 Z1355 123),(R u123 Z1355 123)⟩,(R Z2060 u102 102),(R u51 Z2595 51)⟩,⟨⟨Z771,Z3546,Z771,Z771⟩,⟨(R u94 Z1520 94),Z4036,(R u94 Z1520 94),(R u94 Z1520 94)⟩,Z2230,(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z2893,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z994,Z3763,Z994,Z994⟩,⟨Z1751,Z4139,Z1751,Z1751⟩,Z2365⟩,⟨⟨Z495,(R (R Z3232 u59 59) u64 64),Z495,Z495⟩,⟨Z1184,Z3908,Z1184,Z1184⟩,(R u6 Z1915 6),Z2465⟩,⟨⟨Z633,Z3382,Z633,Z633⟩,⟨Z1385,Z3981,Z1385,Z1385⟩,Z2122,(R u51 Z2649 51)⟩,⟨⟨(R u1 Z806 1),Z3610,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨(R u93 Z1562 93),Z4054,(R u93 Z1562 93),(R u93 Z1562 93)⟩,Z2249,Z2771⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2808,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z876,Z3654,Z876,Z876⟩,⟨(R (R Z1609 u30 30) u64 64),Z4090,(R (R Z1609 u30 30) u64 64),(R (R Z1609 u30 30) u64 64)⟩,Z2269⟩,⟨⟨(R u1 Z376 1),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1060 6),Z3811,(R u6 Z1060 6),(R u6 Z1060 6)⟩,⟨Z1805,Z4166,Z1805,Z1805⟩,Z2394⟩,⟨⟨Z531,Z3298,Z531,Z531⟩,⟨(R Z1237 u29 29),Z3932,(R Z1237 u29 29),(R Z1237 u29 29)⟩,(R u71 Z1988 71),(R u57 Z2493 57)⟩,⟨⟨(R u7 Z694 7),Z3436,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1412,Z4005,Z1412,Z1412⟩,(R (R Z2168 u105 105) u122 122),Z2684⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2836,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u51 Z913 51),Z3708,(R u51 Z913 51),(R u51 Z913 51)⟩,⟨(R u1 Z1656 1),Z4108,(R u1 Z1656 1),(R u1 Z1656 1)⟩,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z434,(R u123 Z3084 123),Z434,Z434⟩,⟨(R u7 Z1113 7),Z3854,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1841,Z2418⟩,⟨⟨Z562,Z3315,Z562,Z562⟩,⟨Z1327,Z3949,Z1327,Z1327⟩,Z2022,(R Z2563 u58 58)⟩,⟨⟨(R u71 Z732 71),Z3500,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R (R u93 (R Z1480 u89 89) 93) u125 125),Z4022,(R (R u93 (R Z1480 u89 89) 93) u125 125),(R (R u93 (R Z1480 u89 89) 93) u125 125)⟩,(R u123 Z2213 123),Z2703⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2875,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z960,Z3739,Z960,Z960⟩,⟨Z1716,Z4125,Z1716,Z1716⟩,Z2342⟩,⟨⟨Z469,Z3158,Z469,Z469⟩,⟨(R u71 Z1153 71),Z3885,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1874 u5 5),Z2442⟩,⟨⟨(R (R Z601 u5 5) u29 29),Z3341,(R (R Z601 u5 5) u29 29),(R (R Z601 u5 5) u29 29)⟩,⟨(R u123 Z1368 123),Z3969,(R u123 Z1368 123),(R u123 Z1368 123)⟩,(R u57 Z2070 57),(R u51 Z2604 51)⟩,⟨⟨Z781,Z3563,Z781,Z781⟩,⟨(R u94 Z1526 94),Z4040,(R u94 Z1526 94),(R u94 Z1526 94)⟩,Z2234,Z2756⟩⟩,⟨⟨⟨(R u71 Z311 71),Z2902,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1000,Z3780,Z1000,Z1000⟩,⟨(R u51 Z1760 51),Z4144,(R u51 Z1760 51),(R u51 Z1760 51)⟩,Z2374⟩,⟨⟨Z504,(R Z3237 u59 59),Z504,Z504⟩,⟨Z1193,Z3914,Z1193,Z1193⟩,(R u6 Z1923 6),Z2470⟩,⟨⟨(R u6 Z644 6),Z3388,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1389,Z3985,Z1389,Z1389⟩,Z2130,(R u51 Z2653 51)⟩,⟨⟨(R u65 Z830 65),Z3615,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1566,Z4059,Z1566,Z1566⟩,Z2253,Z2781⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2398580 ok2398580)
