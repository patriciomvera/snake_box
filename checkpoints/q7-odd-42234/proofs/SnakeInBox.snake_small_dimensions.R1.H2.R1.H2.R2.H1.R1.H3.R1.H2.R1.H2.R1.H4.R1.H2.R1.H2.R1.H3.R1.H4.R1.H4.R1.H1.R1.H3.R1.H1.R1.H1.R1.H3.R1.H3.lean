import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s1846902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 206716776947768) (lf 286739) (lf 286739)) (node (lf 8412526040113757855876) (lf 14630469637) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 140200686117039) (lf 9150593986187708924056)) (node (node (lf 1187857) (lf 1157564758855909600) (lf 1187857) (lf 1187857)) (node (lf 102816082665643) (lf 14630920282) (lf 102816082665643) (lf 102816082665643)) (lf 125907571876035) (lf 140202699612319)) (node (node (lf 7896026205551422750854) (lf 3195179) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8855234388183685070992) (lf 125356540198966) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 8560226109437932765320) (lf 66527500755045)) (node (node (lf 10805829787) (lf 3375461) (lf 10805829787) (lf 10805829787)) (node (lf 136902151184553) (lf 16107913306) (lf 136902151184553) (lf 136902151184553)) (lf 114912858317001) (lf 1080994217999302828))) (node (node (node (lf 172037) (lf 1024091) (lf 172037) (lf 172037)) (node (lf 100617059377319) (lf 17046683653) (lf 100617059377319) (lf 100617059377319)) (lf 70922862583869) (lf 68725718605909)) (node (node (lf 84672462880915) (lf 3178761) (lf 84672462880915) (lf 84672462880915)) (node (lf 7315267629) (lf 98966247473176) (lf 7315267629) (lf 7315267629)) (lf 56630687899719) (lf 123710025212065)) (node (node (lf 101715094446217) (lf 3178813) (lf 101715094446217) (lf 101715094446217)) (node (lf 34638307581975) (lf 16107651130) (lf 34638307581975) (lf 34638307581975)) (lf 129207314768067) (lf 132506789404841)) (node (node (lf 53328528777241) (lf 3211631) (lf 53328528777241) (lf 53328528777241)) (node (lf 855787295844155546) (lf 139653278580836) (lf 855787295844155546) (lf 855787295844155546)) (lf 186922681532436) (lf 140203907735759))) (node (node (node (lf 1122313) (lf 14093889002892771967038) (lf 1122313) (lf 1122313)) (node (lf 26940786663433) (lf 14630469639) (lf 26940786663433) (lf 26940786663433)) (lf 141300197728417) (lf 1008927827197329612)) (node (node (lf 117108525670547) (lf 3326223) (lf 117108525670547) (lf 117108525670547)) (node (lf 3288719399) (lf 109962437656616) (lf 3288719399) (lf 3288719399)) (lf 127008023109831) (lf 9445746396616225063072)) (node (node (lf 120409073885339) (lf 3408201) (lf 120409073885339) (lf 120409073885339)) (node (lf 31339772813337) (lf 119860189937736) (lf 31339772813337) (lf 31339772813337)) (lf 15906480331) (lf 9150666052578913616040)) (node (node (lf 8265006124671624741008) (lf 3391869) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 95509714830349899919622172) (lf 1540282755446259734) (lf 141303419363561))) (node (node (node (lf 1417349) (lf 70927023808577) (lf 1417349) (lf 1417349)) (node (lf 128104447402121) (lf 10201735192) (lf 128104447402121) (lf 128104447402121)) (lf 13624729795) (lf 69825364418591)) (node (node (lf 84022336846697872777953286) (lf 3211553) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8781505959783715651750) (lf 116560312827956) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 119310502125765) (lf 1612349146718330950)) (node (node (lf 12684861595) (lf 3408215) (lf 12684861595) (lf 12684861595)) (node (lf 66524816023577) (lf 136353669906516) (lf 66524816023577) (lf 66524816023577)) (lf 14027448523) (lf 59930565189709)) (node (node (lf 55528357437477) (lf 11274616837) (lf 55528357437477) (lf 55528357437477)) (lf 35738356244511) (lf 136903762043081) (lf 9445818464107210014928)))) (node (node (node (node (lf 1204357) (lf 17249018073) (lf 1204357) (lf 1204357)) (node (lf 30239724216359) (lf 15301640197) (lf 30239724216359) (lf 30239724216359)) (lf 140200551866551) (lf 121510733373595)) (node (node (lf 663569) (lf 3187075) (lf 663569) (lf 663569)) (node (lf 129205167038635) (lf 15302008932) (lf 129205167038635) (lf 129205167038635)) (lf 125907840344261) (lf 9371954918370892693662)) (node (node (lf 10330428900450345598996) (lf 3375413) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 33538661720085) (lf 136351656640566) (lf 33538661720085) (lf 33538661720085)) (lf 1663051) (lf 66527500754985)) (node (node (lf 10671579287) (lf 3539301) (lf 10671579287) (lf 10671579287)) (node (lf 9150449853405433594024) (lf 125359358771296) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 123709085556937) (lf 61030076833839))) (node (node (node (lf 1220741) (lf 1040443) (lf 1220741) (lf 1220741)) (node (lf 127005338427555) (lf 1187975) (lf 127005338427555) (lf 127005338427555)) (lf 96718788228421268019740704) (lf 68725987057741)) (node (node (lf 46731190509587) (lf 3326217) (lf 46731190509587) (lf 46731190509587)) (node (lf 11879686315) (lf 119856968712216) (lf 11879686315) (lf 11879686315)) (lf 98530627489893313900199942) (lf 141302345474265)) (node (node (lf 6789122479188201341064) (lf 3375425) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11437260579666835849238) (lf 116561118134336) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 1679437) (lf 136905372803301)) (node (node (lf 87046200935750735069642768) (lf 3482023) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 35738222026805) (lf 15436054630) (lf 35738222026805) (lf 35738222026805)) (lf 14564368581) (lf 131407411994799))) (node (node (node (lf 79791760605864921497911300) (lf 140203773386943) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 89464347826477860678582308) (lf 15301927012) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 7121298999747529801888) (lf 1008927826794610844)) (node (node (lf 6641530511650192507012) (lf 3227925) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449468967) (lf 123156577386536) (lf 7449468967) (lf 7449468967)) (lf 8486466157489772093574) (lf 1603340847951945764)) (node (node (lf 120409073868947) (lf 3342667) (lf 120409073868947) (lf 120409073868947)) (node (lf 66524816023607) (lf 128656283091016) (lf 66524816023607) (lf 66524816023607)) (lf 14832738501) (lf 7449960491)) (node (node (lf 1306066984232058915) (lf 3506557) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 106115557187741) (lf 122609976533143) (lf 141303419363505))) (node (node (node (lf 918828892453732484) (lf 70926889394241) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128105521225897) (lf 12214255633) (lf 128105521225897) (lf 128105521225897)) (lf 55530236715075) (lf 123710025195727)) (node (node (lf 118207768879251) (lf 3391779) (lf 118207768879251) (lf 118207768879251)) (node (lf 11215841098488869093392) (lf 125356405981236) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 114912455614601) (lf 1612349146650951718)) (node (node (lf 14832378013) (lf 3539287) (lf 14832378013) (lf 14832378013)) (node (lf 101717107974297) (lf 123159664394326) (lf 101717107974297) (lf 101717107974297)) (lf 13893198023) (lf 13429720636300764741676)) (node (node (lf 88255274378863047984037892) (lf 12214255621) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 69823350956087) (lf 136904298930389) (lf 9445818464106941382832)))) (node (node (node (node (lf 1335431) (lf 16711884985) (lf 1335431) (lf 1335431)) (node (lf 56628540137507) (lf 15704342533) (lf 56628540137507) (lf 56628540137507)) (lf 140200551833759) (lf 122060556427418)) (node (node (lf 1712273) (lf 3326211) (lf 1712273) (lf 1712273)) (node (lf 129205167022243) (lf 15704662122) (lf 129205167022243) (lf 129205167022243)) (lf 8412670170696942895236) (lf 53332555735073)) (node (node (lf 88520954929301) (lf 3506485) (lf 88520954929301) (lf 88520954929301)) (node (lf 11363464596172608667668) (lf 109963645616186) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 120410416455883) (lf 57731139051561)) (node (node (lf 14966579351) (lf 3506535) (lf 14966579351) (lf 14966579351)) (node (lf 1531963) (lf 136354475212896) (lf 1531963) (lf 1531963)) (lf 8265082710607389065360) (lf 13503584176538449985582))) (node (node (node (lf 73735) (lf 8389501021) (lf 73735) (lf 73735)) (node (lf 8486285992611741450374) (lf 12214919222) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 106115691421857) (lf 105181121531399715726917660)) (node (node (lf 46732801155093) (lf 3260685) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685025453) (lf 16107372568) (lf 12685025453) (lf 12685025453)) (lf 118210990497987) (lf 141302345474209)) (node (node (lf 7969822190145161576584) (lf 3547567) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 104465954168998) (lf 125357211287616) (lf 104465954168998) (lf 104465954168998)) (lf 6241787981) (lf 136905372803273)) (node (node (lf 123708011454623) (lf 3424633) (lf 123708011454623) (lf 123708011454623)) (node (lf 35738221977645) (lf 15704490090) (lf 35738221977645) (lf 35738221977645)) (lf 14832803989) (lf 140203773452463))) (node (node (node (lf 7379454313395251101828) (lf 1153061708313116862) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 97318121824421) (lf 15704580202) (lf 97318121824421) (lf 97318121824421)) (lf 9445602264933327044768) (lf 53332690001999)) (node (node (lf 1237015) (lf 3277079) (lf 1237015) (lf 1237015)) (node (lf 12819243183) (lf 16107503656) (lf 12819243183) (lf 12819243183)) (lf 40136939708425) (lf 15638241477)) (node (node (lf 1286173) (lf 3342673) (lf 1286173) (lf 1286173)) (node (lf 35737953542185) (lf 139651399532616) (lf 35737953542185) (lf 35737953542185)) (lf 1695823) (lf 131407411765419)) (node (node (lf 93469629776035) (lf 1105925) (lf 93469629776035) (lf 93469629776035)) (lf 106115557138589) (lf 999917878962077846) (lf 132507057856689))) (node (node (node (lf 1695889) (lf 141304358969537) (lf 1695889) (lf 1695889)) (node (lf 8560081976655523119240) (lf 12885426193) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 46734412161093) (lf 140202833862871)) (node (node (lf 100615985488019) (lf 3162407) (lf 100615985488019) (lf 100615985488019)) (node (lf 106114751783081) (lf 136351522422836) (lf 106114751783081) (lf 106114751783081)) (lf 128107132035269) (lf 131407143297191)) (node (node (lf 8117414157133615939732) (lf 3277151) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 136902151184567) (lf 16107880534) (lf 136902151184567) (lf 136902151184567)) (lf 16040714439) (lf 132507057873069)) (node (node (lf 99517413499043) (lf 12885426181) (lf 99517413499043) (lf 99517413499043)) (lf 96114251522628260181950494) (lf 123709622395033) (lf 2039989)))) (node (node (node (node (lf 1597603) (lf 136904835801273) (lf 1597603) (lf 1597603)) (node (lf 88859811120685952419553286) (lf 16643981317) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 9371806279240076607646) (lf 53332555817045)) (node (node (lf 1234000593027235859) (lf 3482023) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 3288703019) (lf 1187964) (lf 3288703019) (lf 3288703019)) (lf 47833655337027) (lf 106390194929471084095471648)) (node (node (lf 101715631349911) (lf 3424567) (lf 101715631349911) (lf 101715631349911)) (node (lf 12685058197) (lf 123157785346106) (lf 12685058197) (lf 12685058197)) (lf 129207314784459) (lf 128108608659657)) (node (node (lf 35736342749209) (lf 3195245) (lf 35736342749209) (lf 35736342749209)) (node (lf 103916399583387) (lf 128658162139236) (lf 103916399583387) (lf 103916399583387)) (lf 1744981) (lf 132507192090799))) (node (node (node (lf 1122439) (lf 8523735135) (lf 1122439) (lf 1122439)) (node (lf 1384489) (lf 13422878792) (lf 1384489) (lf 1384489)) (lf 106115691323553) (lf 121510733455565)) (node (node (lf 86321931657363) (lf 3211535) (lf 86321931657363) (lf 86321931657363)) (node (lf 15906349229) (lf 98967321215016) (lf 15906349229) (lf 15906349229)) (lf 127008023060679) (lf 8302034753247350751392)) (node (node (lf 102815008792731) (lf 3342661) (lf 102815008792731) (lf 102815008792731)) (node (lf 104465886920854) (lf 136352327729216) (lf 104465886920854) (lf 104465886920854)) (lf 7315628109) (lf 9150666052579048063176)) (node (node (lf 123708011454617) (lf 3539321) (lf 123708011454617) (lf 123708011454617)) (node (lf 68723839311901) (lf 17047617662) (lf 68723839311901) (lf 68723839311901)) (lf 52232641372183) (lf 9372026984762365821102))) (node (node (node (lf 1286289) (lf 70927023841401) (lf 1286289) (lf 1286289)) (node (lf 97318121824393) (lf 1106044) (lf 97318121824393) (lf 97318121824393)) (lf 5033730115) (lf 69825498701855)) (node (node (lf 47830836387863) (lf 3490073) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040452267) (lf 100067638165556) (lf 16040452267) (lf 16040452267)) (lf 12101532526851584983048) (lf 1062977070777794724)) (node (node (lf 6241361941) (lf 3473749) (lf 6241361941) (lf 6241361941)) (node (lf 66524279119913) (lf 125358553464916) (lf 66524279119913) (lf 66524279119913)) (lf 6375989319) (lf 129758144315562)) (node (node (lf 29140078338083) (lf 1089553) (lf 29140078338083) (lf 29140078338083)) (lf 851282596235411612) (lf 119311441764505) (lf 141303419314385))) (node (node (node (lf 1433759) (lf 141303956250849) (lf 1433759) (lf 1433759)) (node (lf 1400875) (lf 14228267092) (lf 1400875) (lf 1400875)) (lf 97926090784102505085681668) (lf 122610245099727)) (node (node (lf 6715326495144419672198) (lf 3375401) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 132503030833321) (lf 105565330604086) (lf 132503030833321) (lf 132503030833321)) (lf 128107668971721) (lf 127558852591782)) (node (node (lf 2080595991) (lf 3408225) (lf 2080595991) (lf 2080595991)) (node (lf 106115288703145) (lf 123159932829786) (lf 106115288703145) (lf 106115288703145)) (lf 53331750412361) (lf 132507057823917)) (node (node (lf 6641602578041397330052) (lf 14227767301) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 140200686117051) (lf 8265118743802991411352) (lf 136354744402100))))) (node (node (node (node (node (lf 548883) (lf 206716307046456) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 14630821978) (lf 1368103) (lf 1368103)) (lf 140200686117023) (lf 1794139)) (node (node (lf 139273) (lf 1157564758855778496) (lf 139273) (lf 139273)) (node (lf 129204361732267) (lf 15033171985) (lf 129204361732267) (lf 129204361732267)) (lf 117111747289283) (lf 140202699579599)) (node (node (lf 1253401) (lf 3178801) (lf 1253401) (lf 1253401)) (node (lf 8855301943827497320592) (lf 126456051843126) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 8560262138234951729288) (lf 57731273498697)) (node (node (lf 10805829783) (lf 3391845) (lf 10805829783) (lf 10805829783)) (node (lf 136902151184537) (lf 136354072559706) (lf 136902151184537) (lf 136902151184537)) (lf 123709085573321) (lf 1957999))) (node (node (node (lf 303109) (lf 1024059) (lf 303109) (lf 303109)) (node (lf 127005338443943) (lf 17046741118) (lf 127005338443943) (lf 127005338443943)) (lf 96718788228421268288241712) (lf 53332555767885)) (node (node (lf 1220629) (lf 3211529) (lf 1220629) (lf 1220629)) (node (lf 4094009381) (lf 100065759117336) (lf 4094009381) (lf 4094009381)) (lf 47834057990211) (lf 123710025179297)) (node (node (lf 119307280490633) (lf 3277117) (lf 119307280490633) (lf 119307280490633)) (node (lf 1396149973103861798) (lf 136351925076026) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 981897982156300482) (lf 136904835915977)) (node (node (lf 53330676293661) (lf 3285391) (lf 53330676293661) (lf 53330676293661)) (node (lf 103366643761306) (lf 128658296356966) (lf 103366643761306) (lf 103366643761306)) (lf 1531274456545656852) (lf 140203907735727))) (node (node (node (lf 40134926082057) (lf 141304358887647) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727649128487) (lf 14630838362) (lf 57727649128487) (lf 57727649128487)) (lf 141300197695665) (lf 1008927827197329564)) (node (node (lf 99516339658901) (lf 3522835) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228259887) (lf 116559507521576) (lf 4228259887) (lf 4228259887)) (lf 7896134315035445444742) (lf 1876069)) (node (node (lf 102815008776339) (lf 3457353) (lf 102815008776339) (lf 102815008776339)) (node (lf 66524279136309) (lf 123158724870216) (lf 66524279136309) (lf 66524279136309)) (lf 14027432133) (lf 1925227)) (node (node (lf 8265006124671490523280) (lf 3416479) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 95509714816837451367415836) (lf 122610110881991) (lf 132507192074449))) (node (node (node (lf 1417373) (lf 70927023611969) (lf 1417373) (lf 1417373)) (node (lf 128105521160357) (lf 11275477032) (lf 128105521160357) (lf 128105521160357)) (lf 111063963566275) (lf 105785658228184424664121374)) (node (node (lf 84023517438318590189256710) (lf 3244321) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1450033) (lf 117659824472116) (lf 1450033) (lf 1450033)) (lf 128106595147973) (lf 1612349146718330918)) (node (node (lf 14832345243) (lf 3424599) (lf 14832345243) (lf 14832345243)) (node (lf 66524279021593) (lf 14228095060) (lf 66524279021593) (lf 66524279021593)) (lf 14027448519) (lf 59930565189677)) (node (node (lf 55528894308389) (lf 11275378728) (lf 55528894308389) (lf 55528894308389)) (lf 69823350956091) (lf 119311441666201) (lf 9445818464107210014896)))) (node (node (node (node (lf 1335429) (lf 17249018041) (lf 1335429) (lf 1335429)) (node (lf 56628003282983) (lf 15301910628) (lf 56628003282983) (lf 56628003282983)) (lf 140200551866543) (lf 122610245001371)) (node (node (lf 1187977) (lf 3195139) (lf 1187977) (lf 1187977)) (node (lf 102816082649251) (lf 15435874321) (lf 102816082649251) (lf 102816082649251)) (lf 125908377215173) (lf 1843297)) (node (node (lf 10330428896601853558792) (lf 3391797) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1387141674337476644) (lf 12214829110) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 58829040083011) (lf 57731273269289)) (node (node (lf 12819095707) (lf 3359079) (lf 12819095707) (lf 12819095707)) (node (lf 9150449853405433594008) (lf 126458870415456) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 132505178579145) (lf 69826438291535))) (node (node (node (lf 1351813) (lf 876635) (lf 1351813) (lf 1351813)) (node (lf 127005875298467) (lf 10201653272) (lf 127005875298467) (lf 127005875298467)) (lf 96718788228420168508112928) (lf 68725987057693)) (node (node (lf 46732801122323) (lf 3178765) (lf 46732801122323) (lf 46732801122323)) (node (lf 11611234469) (lf 125354526933016) (lf 11611234469) (lf 11611234469)) (lf 98531217785703672605851654) (lf 123709890961569)) (node (node (lf 7969714099905612644488) (lf 3408193) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 105015777091751) (lf 117660629778496) (lf 105015777091751) (lf 105015777091751)) (lf 5167996997) (lf 132506789388489)) (node (node (lf 123705863954589) (lf 3252619) (lf 123705863954589) (lf 123705863954589)) (node (lf 35738222026797) (lf 139653412798566) (lf 35738222026797) (lf 35738222026797)) (lf 14564368533) (lf 140203773485263))) (node (node (node (lf 110512261243017) (lf 140754603065566) (lf 110512261243017) (lf 110512261243017)) (node (lf 89464347826474012186542088) (lf 15435874311) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 9445602264933595545776) (lf 1826911)) (node (node (lf 7822122132367603810436) (lf 3277077) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7449600047) (lf 125355600674856) (lf 7449600047) (lf 7449600047)) (lf 8486466157489704943750) (lf 1603338648727093284)) (node (node (lf 837756402579759250) (lf 3440975) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 31339772715033) (lf 16107765832) (lf 31339772715033) (lf 31339772715033)) (lf 15906480325) (lf 13355938164705535279146)) (node (node (lf 11208532131) (lf 3359103) (lf 11208532131) (lf 11208532131)) (lf 103916399665325) (lf 122060287959238) (lf 132507191877809))) (node (node (node (lf 9961593105864873607174) (lf 70926620958785) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128104984289417) (lf 12215001142) (lf 128104984289417) (lf 128104984289417)) (lf 46734412128323) (lf 140202833862875)) (node (node (lf 100615985504407) (lf 3457315) (lf 100615985504407) (lf 100615985504407)) (node (lf 97318524526761) (lf 126455917625396) (lf 97318524526761) (lf 97318524526761)) (lf 128107668906183) (lf 131407277777095)) (node (node (lf 12684861589) (lf 3195229) (lf 12684861589) (lf 12684861589)) (node (lf 136901614297269) (lf 125358687682646) (lf 136901614297269) (lf 136901614297269)) (lf 14966972619) (lf 13429788191944845393964)) (node (node (lf 95119098552483) (lf 12214902838) (lf 95119098552483) (lf 95119098552483)) (lf 69823350956079) (lf 123709622493337) (lf 9445818463007429755056)))) (node (node (node (node (lf 1597575) (lf 141303956185305) (lf 1597575) (lf 1597575)) (node (lf 56628540203047) (lf 15704563818) (lf 56628540203047) (lf 56628540203047)) (lf 7084410014100092207262) (lf 120960977551514)) (node (node (lf 1204243) (lf 3350935) (lf 1204243) (lf 1204243)) (node (lf 837765199746654370) (lf 1966225) (lf 837765199746654370) (lf 837765199746654370)) (lf 8412670172895966150788) (lf 70925010214945)) (node (node (lf 101715094462613) (lf 3522869) (lf 101715094462613) (lf 101715094462613)) (node (lf 12685090997) (lf 116560715481146) (lf 12685090997) (lf 12685090997)) (lf 129206509478091) (lf 66527500509225)) (node (node (lf 14966841503) (lf 3539303) (lf 14966841503) (lf 14966841503)) (node (lf 11584834534455803985946) (lf 15033401440) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 8855446076609906966672) (lf 132507192090855))) (node (node (node (lf 188423) (lf 8389500989) (lf 188423) (lf 188423)) (node (lf 8486322021408760414342) (lf 12482723847) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 141300197744829) (lf 123709890978005)) (node (node (lf 46732801187861) (lf 3293453) (lf 46732801187861) (lf 46732801187861)) (node (lf 15906250925) (lf 136349643374616) (lf 15906250925) (lf 15906250925)) (lf 127007083520195) (lf 123709622460577)) (node (node (lf 7969822190145161560200) (lf 3457347) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 104465954168982) (lf 126456722931776) (lf 104465954168982) (lf 104465954168982)) (lf 7315529805) (lf 136905372803241)) (node (node (lf 106113677893785) (lf 3449251) (lf 106113677893785) (lf 106113677893785)) (node (lf 35738221977629) (lf 139653681234026) (lf 35738221977629) (lf 35738221977629)) (lf 14295802005) (lf 9372026984762366017742))) (node (node (node (lf 368669) (lf 1153061708313116862) (lf 368669) (lf 368669)) (node (lf 101716168335525) (lf 1966215) (lf 101716168335525) (lf 101716168335525)) (lf 9445602263833815416992) (lf 69825498701911)) (node (node (lf 30238247673875) (lf 3375385) (lf 30238247673875) (lf 30238247673875)) (node (lf 16040468655) (lf 136350717116456) (lf 16040468655) (lf 16040468655)) (lf 44535120437257) (lf 15638241445)) (node (node (lf 2214830101) (lf 3375445) (lf 2214830101) (lf 2214830101)) (node (lf 35737953542169) (lf 117661971955796) (lf 35737953542169) (lf 35737953542169)) (lf 5436465223) (lf 130857723322570)) (node (node (lf 1351717) (lf 1089543) (lf 1351717) (lf 1351717)) (lf 864795044787683500) (lf 122060220711062) (lf 141303419347153))) (node (node (node (lf 1302663) (lf 141304358904033) (lf 1302663) (lf 1302663)) (node (lf 8560118005452542083208) (lf 12886089792) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 55530505183301) (lf 123710025162911)) (node (node (lf 118208171532435) (lf 3211559) (lf 118208171532435) (lf 118208171532435)) (node (lf 132503030849705) (lf 12080611380) (lf 132503030849705) (lf 132503030849705)) (lf 114912455598217) (lf 130857454854342)) (node (node (lf 1302559) (lf 3318163) (lf 1302559) (lf 1302559)) (node (lf 101717107875993) (lf 136353804124246) (lf 101717107875993) (lf 101717107875993)) (lf 16040845519) (lf 130307900350669)) (node (node (lf 99517413531813) (lf 12885991488) (lf 99517413531813) (lf 99517413531813)) (lf 106115691405495) (lf 136904298930329) (lf 1876181)))) (node (node (node (node (lf 873787397950718084) (lf 1153058409375531192) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 96218610196643) (lf 16644087928) (lf 96218610196643) (lf 96218610196643)) (lf 1581121) (lf 53332555817037)) (node (node (lf 10134659219) (lf 3514795) (lf 10134659219) (lf 10134659219)) (node (lf 4094009387) (lf 17046683665) (lf 4094009387) (lf 4094009387)) (lf 56629748359235) (lf 12987084341976450596896)) (node (node (lf 119307817394327) (lf 3506487) (lf 119307817394327) (lf 119307817394327)) (node (lf 12148056213) (lf 125356808634426) (lf 12148056213) (lf 12148056213)) (lf 120410416439491) (lf 128108608659625)) (node (node (lf 53328528793625) (lf 3309933) (lf 53328528793625) (lf 53328528793625)) (node (lf 105015911211163) (lf 16107995236) (lf 105015911211163) (lf 105015911211163)) (lf 51132995510293) (lf 140203907735783))) (node (node (node (lf 1237127) (lf 8523735103) (lf 1237127) (lf 1237127)) (node (lf 26940786663461) (lf 14228185172) (lf 26940786663461) (lf 26940786663461)) (lf 106115557171361) (lf 121510733455517)) (node (node (lf 99516071190675) (lf 3244303) (lf 99516071190675) (lf 99516071190675)) (node (lf 8707709976289488486564) (lf 100066832859176) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 118211393151171) (lf 9445746397716005191840)) (node (node (lf 120407194837147) (lf 3227975) (lf 120407194837147) (lf 120407194837147)) (node (lf 1515577) (lf 12885917760) (lf 1515577) (lf 1515577)) (lf 14027432139) (lf 9150666052579048063144)) (node (node (lf 7084274890716363292816) (lf 3187075) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 68723570810925) (lf 16644014200) (lf 68723570810925) (lf 68723570810925)) (lf 188022797295686) (lf 9372026984762097385646))) (node (node (node (lf 1417361) (lf 70927023841377) (lf 1417361) (lf 1417361)) (node (lf 128104984289447) (lf 17046683655) (lf 128104984289447) (lf 128104984289447)) (lf 1450199766641705027) (lf 69825364451415)) (node (node (lf 47832447000599) (lf 3522841) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819226791) (lf 102266661453876) (lf 12819226791) (lf 12819226791)) (lf 12101532530700077023240) (lf 1892455)) (node (node (lf 6241624093) (lf 3490133) (lf 6241624093) (lf 6241624093)) (node (lf 66524279119897) (lf 126458065109076) (lf 66524279119897) (lf 66524279119897)) (lf 7449731143) (lf 130857655943338)) (node (node (lf 55528357404707) (lf 1187973) (lf 55528357404707) (lf 55528357404707)) (lf 864795044384964764) (lf 123709622509769) (lf 141303419314353))) (node (node (node (lf 1695903) (lf 141303956250817) (lf 1695903) (lf 1695903)) (node (lf 25841543503907) (lf 14362001425) (lf 25841543503907) (lf 25841543503907)) (lf 97926681079912863791333380) (lf 140202699612375)) (node (node (lf 7895918115861830975622) (lf 3408169) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132504104607917) (lf 109963377180726) (lf 132504104607917) (lf 132504104607917)) (lf 119311039013001) (lf 1071984270166769830)) (node (node (lf 4228112407) (lf 3440993) (lf 4228112407) (lf 4228112407)) (node (lf 106115288703129) (lf 125358956118106) (lf 106115288703129) (lf 106115288703129)) (lf 53331750395977) (lf 1080994218402152652)) (node (node (lf 8412490009117514285188) (lf 14228168788) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115691372719) (lf 9150593986187843240088) (lf 2039929))))) (node (node (node (node (node (lf 548899) (lf 1693423836756508728) (lf 548899) (lf 548899)) (node (lf 30239321546787) (lf 15033171973) (lf 30239321546787) (lf 30239321546787)) (lf 105015911309487) (lf 122610379350219)) (node (node (lf 270353) (lf 1157561459784024256) (lf 270353) (lf 270353)) (node (lf 102815948431523) (lf 15033573472) (lf 102815948431523) (lf 102815948431523)) (lf 125907840311491) (lf 140202699579551)) (node (node (lf 18143619768341) (lf 3211569) (lf 18143619768341) (lf 18143619768341)) (node (lf 8855301943827497287824) (lf 128655075131446) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 8560262142083443769480) (lf 57731273498665)) (node (node (lf 12819112095) (lf 3457381) (lf 12819112095) (lf 12819112095)) (node (lf 136901614182553) (lf 14630748250) (lf 136901614182553) (lf 136901614182553)) (lf 132505178595529) (lf 69826438324327))) (node (node (node (lf 565253) (lf 1040491) (lf 565253) (lf 565253)) (node (lf 127005875314855) (lf 1187847) (lf 127005875314855) (lf 127005875314855)) (lf 96718788228421268288241696) (lf 68725987057749)) (node (node (lf 29138736029715) (lf 3227913) (lf 29138736029715) (lf 29138736029715)) (node (lf 7315234853) (lf 102264782405656) (lf 7315234853) (lf 7315234853)) (lf 56630687883331) (lf 141302345490641)) (node (node (lf 101715631349897) (lf 3244351) (lf 101715631349897) (lf 101715631349897)) (node (lf 1396149973103861782) (lf 12483264570) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 1053955576194228418) (lf 136904835915945)) (node (node (lf 53330676293657) (lf 3309935) (lf 53330676293657) (lf 53330676293657)) (node (lf 104466155389082) (lf 16108011622) (lf 104466155389082) (lf 104466155389082)) (lf 14832836821) (lf 140203773485287))) (node (node (node (lf 79790579942186610048679940) (lf 141304358887615) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26940786647049) (lf 15033491552) (lf 26940786647049) (lf 26940786647049)) (lf 141300197695649) (lf 1008927827197264028)) (node (node (lf 117108525703317) (lf 3178773) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449485359) (lf 117659019165736) (lf 7449485359) (lf 7449485359)) (lf 8486430125394151096454) (lf 59930162274341)) (node (node (lf 120407194820755) (lf 3162443) (lf 120407194820755) (lf 120407194820755)) (node (lf 35737953558569) (lf 125357748158536) (lf 35737953558569) (lf 35737953558569)) (lf 14832771277) (lf 7449976939)) (node (node (lf 1335331) (lf 3441021) (lf 1335331) (lf 1335331)) (lf 106115557187765) (lf 122610110881943) (lf 132507192074417))) (node (node (node (lf 1679517) (lf 70926889590881) (lf 1679517) (lf 1679517)) (node (lf 128104447385737) (lf 12080021521) (lf 128104447385737) (lf 128104447385737)) (lf 1613893) (lf 105785658223678075989245982)) (node (node (lf 87421443301523) (lf 3277089) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737416622121) (lf 119858847760436) (lf 35737416622121) (lf 35737416622121)) (lf 119311039013063) (lf 1612345848116068390)) (node (node (lf 10805813397) (lf 3473751) (lf 10805813397) (lf 10805813397)) (node (lf 106115288719541) (lf 139652204838996) (lf 106115288719541) (lf 106115288719541)) (lf 14966989007) (lf 68726792429645)) (node (node (lf 55528894341157) (lf 12080021509) (lf 55528894341157) (lf 55528894341157)) (lf 35738356211759) (lf 136903762043033) (lf 8892402629997261095088)))) (node (node (node (node (lf 1597573) (lf 16712016089) (lf 1597573) (lf 1597573)) (node (lf 56628540153895) (lf 15435874309) (lf 56628540153895) (lf 56628540153895)) (lf 140200551866527) (lf 122060556427466)) (node (node (lf 1319057) (lf 3219847) (lf 1319057) (lf 1319057)) (node (lf 129204361715875) (lf 15436226662) (lf 129204361715875) (lf 129204361715875)) (lf 7822338331541218279556) (lf 53332690051153)) (node (node (lf 10330428900450345598984) (lf 3424565) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1387141674337476628) (lf 139650191573046) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 12175256455500821782594) (lf 66527500738633)) (node (node (lf 14966579355) (lf 3408231) (lf 14966579355) (lf 14966579355)) (node (lf 9150449853405433495704) (lf 128657893703776) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 132506252353741) (lf 69826438291503))) (node (node (node (lf 1613957) (lf 876603) (lf 1613957) (lf 1613957)) (node (lf 127005875364007) (lf 11275395112) (lf 127005875364007) (lf 127005875364007)) (lf 106115691421881) (lf 68725718556749)) (node (node (lf 29139004497941) (lf 3195149) (lf 29139004497941) (lf 29139004497941)) (node (lf 12684992683) (lf 126454038577176) (lf 12684992683) (lf 12684992683)) (lf 98531217821735768159698950) (lf 141302345474257)) (node (node (lf 7969822190145161576596) (lf 3440961) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105015777091735) (lf 119859653066816) (lf 105015777091735) (lf 105015777091735)) (lf 7315497035) (lf 132506789388457)) (node (node (lf 106113677910169) (lf 3375481) (lf 106113677910169) (lf 106113677910169)) (node (lf 68723839311931) (lf 16108044394) (lf 68723839311931) (lf 68723839311931)) (lf 14832804037) (lf 140203773485231))) (node (node (node (lf 6198790635083801870468) (lf 140754603065534) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 89464347826477860678582280) (lf 15436144742) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 9445602264933595545760) (lf 53332690034775)) (node (node (lf 7822230220957683957892) (lf 3162391) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879702699) (lf 126455112319016) (lf 11879702699) (lf 11879702699)) (lf 1646665) (lf 13134568226422339960868)) (node (node (lf 981871590655615122) (lf 3178833) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 66524279136297) (lf 136352864600136) (lf 66524279136297) (lf 66524279136297)) (lf 15906611405) (lf 131407546245323)) (node (node (lf 11476967587) (lf 3383707) (lf 11476967587) (lf 11476967587)) (lf 103916399665309) (lf 122060287959190) (lf 141303419347177))) (node (node (node (lf 1302673) (lf 141304358969585) (lf 1302673) (lf 1302673)) (node (lf 6789194545579406164104) (lf 12482723857) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 55530505150531) (lf 123710025195679)) (node (node (lf 118208171548823) (lf 3195173) (lf 118208171548823) (lf 118208171548823)) (node (lf 106114751783085) (lf 128654940913716) (lf 106114751783085) (lf 106114751783085)) (lf 119310502125705) (lf 131407277777063)) (node (node (lf 14832345237) (lf 3342685) (lf 14832345237) (lf 14832345237)) (node (lf 106115288719529) (lf 126458199326806) (lf 106115288719529) (lf 106115288719529)) (lf 16040714443) (lf 132507057873125)) (node (node (lf 99517145063587) (lf 12482723845) (lf 99517145063587) (lf 99517145063587)) (lf 69823350956063) (lf 119311307448473) (lf 2040037)))) (node (node (node (node (lf 1335443) (lf 141303956185273) (lf 1335443) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 1966085) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 9371810785588751483038) (lf 122060489179290)) (node (node (lf 1543675923) (lf 3416479) (lf 1543675923) (lf 1543675923)) (node (lf 1053937981860438178) (lf 16644186232) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 8412670172896167501956) (lf 12987084341976450695248)) (node (node (lf 119307280507029) (lf 3359031) (lf 119307280507029) (lf 119307280507029)) (node (lf 103915996881045) (lf 117660227125306) (lf 103915996881045) (lf 103915996881045)) (lf 120410282221763) (lf 132506789404901)) (node (node (lf 8191210140627843104918) (lf 3391851) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105016045559979) (lf 139653010145376) (lf 105016045559979) (lf 105016045559979)) (lf 8855446076609906933904) (lf 140203907735787))) (node (node (node (lf 319495) (lf 14020102025498287898684) (lf 319495) (lf 319495)) (node (lf 8486322024707362447494) (lf 12483354682) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 106115691389105) (lf 123709890977997)) (node (node (lf 83417800140907063963435012) (lf 3326221) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12684992677) (lf 10201563160) (lf 12684992677) (lf 12684992677)) (lf 118211393167559) (lf 141302345441441)) (node (node (lf 10404368998033204142098) (lf 3490115) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 101167352037526) (lf 128655746220096) (lf 101167352037526) (lf 101167352037526)) (lf 6241755205) (lf 132506789159081)) (node (node (lf 123705863938201) (lf 3473785) (lf 123705863938201) (lf 123705863938201)) (node (lf 68723839311925) (lf 16644964472) (lf 68723839311925) (lf 68723839311925)) (lf 990910679573102740) (lf 9372026984762366017710))) (node (node (node (lf 630829) (lf 140203706269886) (lf 630829) (lf 630829)) (node (lf 128104447402149) (lf 16644104312) (lf 128104447402149) (lf 128104447402149)) (lf 1597507) (lf 53332690001951)) (node (node (lf 47830433718291) (lf 3408153) (lf 47830433718291) (lf 47830433718291)) (node (lf 11745452199) (lf 11275305000) (lf 11745452199) (lf 11745452199)) (lf 12101532530700077023300) (lf 128108474179749)) (node (node (lf 6241394717) (lf 3391829) (lf 6241394717) (lf 6241394717)) (node (lf 66524816023605) (lf 119860995244116) (lf 66524816023605) (lf 66524816023605)) (lf 6376005711) (lf 130857723322538)) (node (node (lf 29139809902627) (lf 1106053) (lf 29139809902627) (lf 29139809902627)) (lf 864795044787683484) (lf 123709622509781) (lf 141303419347121))) (node (node (node (lf 1433735) (lf 141304358904001) (lf 1433735) (lf 1433735)) (node (lf 8560118009301034123400) (lf 13422362641) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 55531042054213) (lf 140202833862863)) (node (node (lf 118209782145171) (lf 3227943) (lf 118209782145171) (lf 118209782145171)) (node (lf 132504104607919) (lf 139650057355316) (lf 132504104607919) (lf 132504104607919)) (lf 128107668906181) (lf 130857454854310)) (node (node (lf 2214846487) (lf 3342687) (lf 2214846487) (lf 2214846487)) (node (lf 136901614297257) (lf 14362312790) (lf 136901614297257) (lf 136901614297257)) (lf 8781650092566125297862) (lf 130307900350637)) (node (node (lf 125905692598437) (lf 13422362629) (lf 125905692598437) (lf 125905692598437)) (lf 106115691405487) (lf 136903761928345) (lf 1876149)))) (node (node (node (node (lf 1089541) (lf 1040509) (lf 1089541) (lf 1089541)) (node (lf 100616656707747) (lf 1015813) (lf 100616656707747) (lf 100616656707747)) (lf 35738356260913) (lf 68725987057755)) (node (node (lf 10403094675) (lf 3547567) (lf 10403094675) (lf 10403094675)) (node (lf 3288703013) (lf 17046839422) (lf 3288703013) (lf 3288703013)) (lf 47834058006599) (lf 12987084341976316379168)) (node (node (lf 119309428007063) (lf 3522871) (lf 119309428007063) (lf 119309428007063)) (node (lf 846777897163456660) (lf 126456320278586) (lf 846777897163456660) (lf 846777897163456660)) (lf 129206509461699) (lf 136905372803303)) (node (node (lf 53330676293663) (lf 3342701) (lf 53330676293663) (lf 53330676293663)) (node (lf 104466222637226) (lf 136354743648356) (lf 104466222637226) (lf 104466222637226)) (lf 186923151433796) (lf 132507192058063))) (node (node (node (lf 1368199) (lf 8523604031) (lf 1368199) (lf 1368199)) (node (lf 22542605918217) (lf 14362001415) (lf 22542605918217) (lf 22542605918217)) (lf 141300197728441) (lf 123709890928845)) (node (node (lf 117108257235091) (lf 3260687) (lf 117108257235091) (lf 117108257235091)) (node (lf 1433647) (lf 102265856147496) (lf 1433647) (lf 1433647)) (lf 127007486173379) (lf 9445746397716005126304)) (node (node (lf 102814874558611) (lf 3260743) (lf 102814874558611) (lf 102814874558611)) (node (lf 35737953558581) (lf 139650862661696) (lf 35737953558581) (lf 35737953558581)) (lf 13758980293) (lf 8855486620552901755048)) (node (node (lf 8264866511433774596240) (lf 3219847) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 68723570810909) (lf 139654620758136) (lf 68723570810909) (lf 68723570810909)) (lf 188022797295638) (lf 9372022478413690945710))) (node (node (node (lf 1679505) (lf 70927023841345) (lf 1679505) (lf 1679505)) (node (lf 101716168335497) (lf 17046757502) (lf 101716168335497) (lf 101716168335497)) (lf 13356277955) (lf 52232909938719)) (node (node (lf 47832446984211) (lf 3195163) (lf 47832446984211) (lf 47832446984211)) (node (lf 16040452263) (lf 105565196386356) (lf 16040452263) (lf 16040452263)) (lf 12101532530700077006856) (lf 61029942616103)) (node (node (lf 10805813403) (lf 3539285) (lf 10805813403) (lf 10805813403)) (node (lf 35737953443865) (lf 128657088397396) (lf 35737953443865) (lf 35737953443865)) (lf 7449862223) (lf 1941613)) (node (node (lf 55528894275619) (lf 10200743941) (lf 55528894275619) (lf 55528894275619)) (lf 1564735) (lf 136904298930391) (lf 132506789224625))) (node (node (node (lf 1695919) (lf 141303956119745) (lf 1695919) (lf 1695919)) (node (lf 58826892337187) (lf 14362484822) (lf 58826892337187) (lf 58826892337187)) (lf 112713432342723) (lf 122610245099679)) (node (node (lf 7896026202252887867526) (lf 3457321) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 132504104607913) (lf 119858981978166) (lf 132504104607913) (lf 132504104607913)) (lf 8560262142083443769540) (lf 130857387475110)) (node (node (lf 6375596055) (lf 3490145) (lf 6375596055) (lf 6375596055)) (node (lf 101716973658265) (lf 126458467762266) (lf 101716973658265) (lf 101716973658265)) (lf 12396576851988690042896) (lf 1080994218402152620)) (node (node (lf 8412526037914533249156) (lf 14362001413) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115691372703) (lf 9150562459341049888920) (lf 206716776947816))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 17249018089) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56627600613411) (lf 15033475168) (lf 56627600613411) (lf 56627600613411)) (lf 105015911309471) (lf 122610379350171)) (node (node (lf 401425) (lf 3162371) (lf 401425) (lf 401425)) (node (lf 129204227498147) (lf 15301640209) (lf 129204227498147) (lf 129204227498147)) (lf 117111747322053) (lf 8265145767599913156766)) (node (node (lf 13745439023113) (lf 3260721) (lf 13745439023113) (lf 13745439023113)) (node (lf 1482805) (lf 16107618358) (lf 1482805) (lf 1482805)) (lf 8560262142083443753096) (lf 66527500755017)) (node (node (lf 14966595743) (lf 3506533) (lf 14966595743) (lf 14966595743)) (node (lf 7084382990303170461848) (lf 139652607492186) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 132506252353743) (lf 61030076833871))) (node (node (node (lf 1122437) (lf 1040475) (lf 1122437) (lf 1122437)) (node (lf 100617059360931) (lf 1105937) (lf 100617059360931) (lf 100617059360931)) (lf 96718788228421268288176160) (lf 53332555767837)) (node (node (lf 46730922074131) (lf 3260681) (lf 46730922074131) (lf 46730922074131)) (node (lf 7315365933) (lf 105563317338136) (lf 7315365933) (lf 7315365933)) (lf 56630687948871) (lf 123710025113761)) (node (node (lf 119307817394313) (lf 3350935) (lf 119307817394313) (lf 119307817394313)) (node (lf 1396146674501730326) (lf 139650460008506) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 1053962173398221003) (lf 128108608430249)) (node (node (lf 87045020344130017658339344) (lf 3342703) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1548349) (lf 136354877866086) (lf 1548349) (lf 1548349)) (lf 121510599237781) (lf 131407411994831))) (node (node (node (lf 79791760533807327459983364) (lf 141304358756543) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 89462576903014139050622984) (lf 15301640199) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 141300197630113) (lf 995415378645057692)) (node (node (lf 117110136316053) (lf 3195157) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228243495) (lf 119858042454056) (lf 4228243495) (lf 4228243495)) (lf 8486466154191170060422) (lf 1603340847951945796)) (node (node (lf 120409073901723) (lf 3195211) (lf 120409073901723) (lf 120409073901723)) (node (lf 35737953558553) (lf 126457259802696) (lf 35737953558553) (lf 35737953558553)) (lf 15906513101) (lf 61030211084363)) (node (node (lf 2617548835) (lf 3473789) (lf 2617548835) (lf 2617548835)) (lf 106115557187757) (lf 119311441649815) (lf 141303419363537))) (node (node (node (lf 1679533) (lf 70926889590849) (lf 1679533) (lf 1679533)) (node (lf 101716705222793) (lf 12080783412) (lf 101716705222793) (lf 101716705222793)) (lf 46734143692867) (lf 123710025195735)) (node (node (lf 100615582834835) (lf 3359011) (lf 100615582834835) (lf 100615582834835)) (node (lf 35737416605737) (lf 123157382692916) (lf 35737416605737) (lf 35737416605737)) (lf 128107132035271) (lf 13208364209916567142438)) (node (node (lf 12684894365) (lf 3490135) (lf 12684894365) (lf 12684894365)) (node (lf 101717107974313) (lf 119861129461846) (lf 101717107974313) (lf 101717107974313)) (lf 16040730831) (lf 68726792429613)) (node (node (lf 88253503491431971867082756) (lf 12080685108) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 35738356211743) (lf 123709622493385) (lf 9445818464107209818288)))) (node (node (node (node (lf 1204359) (lf 16712016057) (lf 1204359) (lf 1204359)) (node (lf 56628003266595) (lf 15436128358) (lf 56628003266595) (lf 56628003266595)) (lf 140200551833775) (lf 999920078253801626)) (node (node (lf 1450129) (lf 3227907) (lf 1450129) (lf 1450129)) (node (lf 129205167055019) (lf 15704342545) (lf 129205167055019) (lf 129205167055019)) (lf 8412634141899923931268) (lf 53332690051105)) (node (node (lf 10330428900450345582600) (lf 3473717) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1387139475112755220) (lf 105565599039546) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 12175328519692063703115) (lf 66527500738601)) (node (node (lf 12819095703) (lf 3457383) (lf 12819095703) (lf 12819095703)) (node (lf 9150449853405299277976) (lf 16107962464) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 132506252353737) (lf 13503584176538450182190))) (node (node (node (lf 1105927) (lf 745531) (lf 1105927) (lf 1105927)) (node (lf 6715398561535624495238) (lf 12080701492) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 106115691421873) (lf 68725718556701)) (node (node (lf 46731190542357) (lf 3244301) (lf 46731190542357) (lf 46731190542357)) (node (lf 15906218155) (lf 128653061865496) (lf 15906218155) (lf 15906218155)) (lf 113812943986883) (lf 123709890896033)) (node (node (lf 7969822186296669536392) (lf 3522881) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105015642742935) (lf 123158187999296) (lf 105015642742935) (lf 105015642742935)) (lf 5436448837) (lf 128108474212521)) (node (node (lf 123705863954585) (lf 3408249) (lf 123705863954585) (lf 123705863954585)) (node (lf 68723570860085) (lf 136355146301546) (lf 68723570860085) (lf 68723570860085)) (lf 121510330671253) (lf 140203773452495))) (node (node (node (lf 7379382255801213173892) (lf 140754602934462) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 89464347826477860678565896) (lf 15704342535) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 9445602264933595480224) (lf 69825498701915)) (node (node (lf 7822230220957885309060) (lf 3211543) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11879702695) (lf 128654135607336) (lf 11879702695) (lf 11879702695)) (lf 44535120453701) (lf 15906709733)) (node (node (lf 981886983952629915) (lf 3211601) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 66524279136281) (lf 13422788680) (lf 66524279136281) (lf 66524279136281)) (lf 8707854109071898132676) (lf 130307900137643)) (node (node (lf 11476983971) (lf 3441023) (lf 11476983971) (lf 11476983971)) (lf 106115557138605) (lf 118761685827734) (lf 132507057856721))) (node (node (node (lf 1433745) (lf 141304358969569) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034123428) (lf 12483436602) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 55531042021443) (lf 123710025162959)) (node (node (lf 118209782161559) (lf 3309861) (lf 118209782161559) (lf 118209782161559)) (node (lf 132503030849709) (lf 16107601972) (lf 132503030849709) (lf 132503030849709)) (lf 119311039013061) (lf 128108608413863)) (node (node (lf 14832607389) (lf 3211615) (lf 14832607389) (lf 14832607389)) (node (lf 106115288719513) (lf 128657222615126) (lf 106115288719513) (lf 106115288719513)) (lf 14966972615) (lf 132507057873101)) (node (node (lf 125905424130211) (lf 12483338298) (lf 125905424130211) (lf 125905424130211)) (lf 69823216705591) (lf 136904298930377) (lf 2040021)))) (node (node (node (node (lf 1597587) (lf 141303956054201) (lf 1597587) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 1966213) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9371810785588483047582) (lf 1810525)) (node (node (lf 1812127763) (lf 3449251) (lf 1812127763) (lf 1812127763)) (node (lf 1417261) (lf 1015825) (lf 1417261) (lf 1417261)) (lf 1630279) (lf 12987084341976450695200)) (node (node (lf 88520954929289) (lf 3408183) (lf 88520954929289) (lf 88520954929289)) (node (lf 12685058213) (lf 119859250413626) (lf 12685058213) (lf 12685058213)) (lf 129206375243971) (lf 136904835916005)) (node (node (lf 1318945) (lf 3178861) (lf 1318945) (lf 1318945)) (node (lf 105016045559963) (lf 126459138850916) (lf 105016045559963) (lf 105016045559963)) (lf 8855446076609772716176) (lf 132507192090831))) (node (node (node (lf 581639) (lf 2089087) (lf 581639) (lf 581639)) (node (lf 8486322024707295297670) (lf 12886007872) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 141300197744825) (lf 123709890977949)) (node (node (lf 83418980732527781374738436) (lf 3162383) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15906218149) (lf 139648178307096) (lf 15906218149) (lf 15906218149)) (lf 127007486189767) (lf 9445746397716005191888)) (node (node (lf 10404369013426501156891) (lf 3227973) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 855785096552431766) (lf 16107700288) (lf 855785096552431766) (lf 855785096552431766)) (lf 7315497029) (lf 136904835670185)) (node (node (lf 123708011454621) (lf 3506553) (lf 123708011454621) (lf 123708011454621)) (node (lf 68723839311917) (lf 1966204) (lf 68723839311917) (lf 68723839311917)) (lf 1761367) (lf 8855513644349823500462))) (node (node (node (lf 9887797121271134814212) (lf 2105473) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716705222823) (lf 1015815) (lf 101716705222823) (lf 101716705222823)) (lf 4765294659) (lf 69825498701903)) (node (node (lf 30238650343447) (lf 3424537) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819226795) (lf 139649252048936) (lf 12819226795) (lf 12819226795)) (lf 12101424440460528091144) (lf 15369543845)) (node (node (lf 4093878293) (lf 3424597) (lf 4093878293) (lf 4093878293)) (node (lf 31339638497305) (lf 123159530176596) (lf 31339638497305) (lf 31339638497305)) (lf 7449747535) (lf 1071986469458493610)) (node (node (lf 55528088969251) (lf 1187845) (lf 55528088969251) (lf 55528088969251)) (lf 864795044787617948) (lf 119311441764553) (lf 132507057660081))) (node (node (node (lf 1695879) (lf 141304358772929) (lf 1695879) (lf 1695879)) (node (lf 8560118009301034107016) (lf 13422960712) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 55531042086981) (lf 140202833862815)) (node (node (lf 118209782210711) (lf 3309863) (lf 118209782210711) (lf 118209782210711)) (node (lf 106114751766697) (lf 102266795671606) (lf 106114751766697) (lf 106114751766697)) (lf 128106595131529) (lf 1071984270166769830)) (node (node (lf 4228128799) (lf 3375457) (lf 4228128799) (lf 4228128799)) (node (lf 136901614297241) (lf 139652339056726) (lf 136901614297241) (lf 136901614297241)) (lf 1712209) (lf 132507057823949)) (node (node (lf 125906229469349) (lf 13422862408) (lf 125906229469349) (lf 125906229469349)) (lf 106115691405471) (lf 9150593986187843240136) (lf 1745077)))) (node (node (node (node (lf 73733) (lf 1024107) (lf 73733) (lf 73733)) (node (lf 127004935774371) (lf 1089660) (lf 127004935774371) (lf 127004935774371)) (lf 35738356260897) (lf 53332555816989)) (node (node (lf 10403111059) (lf 3383707) (lf 10403111059) (lf 10403111059)) (node (lf 4094042157) (lf 92369177608216) (lf 4094042157) (lf 4094042157)) (lf 56630151028807) (lf 141302345490653)) (node (node (lf 119307817394325) (lf 3391803) (lf 119307817394325) (lf 119307817394325)) (node (lf 1499191) (lf 128655343566906) (lf 1499191) (lf 1499191)) (lf 129207314800843) (lf 132506789404873)) (node (node (lf 35736342732825) (lf 3162479) (lf 35736342732825) (lf 35736342732825)) (node (lf 104466222637210) (lf 15301836900) (lf 104466222637210) (lf 104466222637210)) (lf 186923151433748) (lf 132507192058031))) (node (node (node (lf 1630343) (lf 69826438225983) (lf 1630343) (lf 1630343)) (node (lf 57727112241189) (lf 14362402902) (lf 57727112241189) (lf 57727112241189)) (lf 106115557105825) (lf 123709890928797)) (node (node (lf 99516339626131) (lf 3293455) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288719403) (lf 105564391079976) (lf 3288719403) (lf 3288719403)) (lf 127008023044291) (lf 9445746397715736690848)) (node (node (lf 120407060603027) (lf 3375433) (lf 120407060603027) (lf 120407060603027)) (node (lf 31339772813353) (lf 116561655005256) (lf 31339772813353) (lf 31339772813353)) (lf 14832738507) (lf 9150634525732254580904)) (node (node (lf 8265006124671624773776) (lf 3375485) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 95507501207548606221221916) (lf 17046683772) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 188022327394326) (lf 132507192107241))) (node (node (node (lf 1286277) (lf 70927023808609) (lf 1286277) (lf 1286277)) (node (lf 128105521160359) (lf 10200743953) (lf 128105521160359) (lf 128105521160359)) (lf 13624713411) (lf 69825364418639)) (node (node (lf 47832447049751) (lf 3277083) (lf 47832447049751) (lf 47832447049751)) (node (lf 16040583343) (lf 109963242962996) (lf 16040583343) (lf 16040583343)) (lf 114912455614661) (lf 61029808136231)) (node (node (lf 10537361557) (lf 3359063) (lf 10537361557) (lf 10537361557)) (node (lf 66524816023593) (lf 16107864148) (lf 66524816023593) (lf 66524816023593)) (lf 100949364644900102929465414) (lf 68726792478821)) (node (node (lf 29140078370853) (lf 10201636888) (lf 29140078370853) (lf 29140078370853)) (lf 35738356244535) (lf 123709622509721) (lf 141303419117745))) (node (node (node (lf 927837191354318982) (lf 141303419248833) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 10994520702001000833058) (lf 14630469649) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 117111478853827) (lf 140202699612367)) (node (node (lf 7896026205551489900678) (lf 3522857) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 7084346957107568115856) (lf 123157516910646) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 7969930299079227113608) (lf 1908841)) (node (node (lf 6375858207) (lf 3514795) (lf 6375858207) (lf 6375858207)) (node (lf 106115288604825) (lf 128657491050586) (lf 106115288604825) (lf 106115288604825)) (lf 12396644407632502292496) (lf 1067481769849749676)) (node (node (lf 8412526040113556504708) (lf 14362386518) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 140200686117047) (lf 9150593986187843141784) (lf 1693423836756508728))))))
set_option maxRecDepth 524288 in
private def p1846902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x257a44ccc2f1301091e0688c351432313c06d89e9048e0d8c1ad836113c227944f88cdb14423344636822513062832123cc4f01b627a461a8a1901a2275c4e880230042317c510824713ca0c3c4858895135e200442b889913e230141ff884f109a06342b98bef00fe284416e882d189627b2123cc5f1442091c400889919b627c244cc8671439091e62f8a210206008400f89af136e091c44a889b13e2255446c8c8d021e27e40d28a0513ea328450e424787fe321c4f280230042007c4d789b5136e225444c889b121623f446c8311021e0e9c0cb833306720db410189e1048e0b8c65d844e942b128437049f593ae274400e833306720d9c10189e1009a30f4389870f0dfe28544fa8a090bce163c6244c4f986a28640688c4f06760d6c1a7836113ca27a44f88cd7190e27b464b8c60989f034461a8a1913fa313c4f88c5b1002215c64e8c5f903a287262dc025004600844d788951216255418785a113ca1fdc4fc4c4f8042007c62d880110ae21844358a21140a313c3388c71021e28340cb8c8498b70094010801f135e26dc44a889b12aa23642d0810f13f2069462f498399021ff44d788951306337462d4c8590061c1c50a8c8513e9338e1bc8ca298ff0de463f4cc1913a26e2627c8d511b2225444d8955136e20044358c4f140932ee43a8a14918325d4449c06b11262302627cc83197530d60688ce3067630d44f48cc113e2335c6274ce582921852662ccc50b4525e64aa89c312f1338e3f889e5004600843f789f9061e244444d895b1919317e62f8a0499c305241d24cdf8eee01a247fc89d11fd32765108c97193930d61a08c3499bb009401186ca99b70ffc6434bcf979e243266cc4a10dc9335e1f9833299ab089437a4cd388120e7a668c8591439333e3418ccd8f5e212a665c4b90de533261018338998f0b6c03f4cc592ae1a74661c89712f533061a98c34925732fc495492192420f0265fc9c3121532f63838802997732344fc4cb98cce173265bc9c3130523e65f188f8996b26dc659c97f11b132c616c83a4925324544e68928995f225c4d84cad936226cc4964cab90ce2002654c193082d329e338884e91bb26f446e4c9d93ae2744426884f0d0a1a0c64e4c05980a0ffc1f98a21105227b2602c9d713a228744108823103a28044f68a21074a3294427833905aa3012652c333087a0e7a651c2fd08a13286411881d13da10245104c9f913223f264ec07f0f46285264dc6791933147c30a4c9787f2313a64ac79b1099324e4d78c9193862702647c2250669323601280210b41322e5f1890899130fe45ed4c8786ca0cca642c5db0b1e1afa641c5d50ce2173261ec023003e30f41254c818e02316a63fc2fd08a531c6338880110ae31c450a4c7d912a26bc4004c7b86ea0cd263cc5210c2931de319861098eb22744894c7387020bf413a4c718f36212a637c9c312160c3a636c367066931ae44d895a98d316844c2c98513522562633c97f122131964e1895498c730344874c619052288262fc5d50b9a19c43338a21104e280262ec37903ee09ba4e5c9cd1395316e3fa8a0898b31b8462bcc2f1359315601280230d96314e60f880298a319ec2e94c4f93da208c50e4c4d935a200247ac9ab11e9312e19c89d713a2101c202807e987f12e461f4c3d987a23f2624c48b0a0d311e25385bb0aba1b82622c9631366273a621c8bb127726ac49d4c418942136261fc5d70b9d30f644c89b5100530ee38f8c398f361fa261bcc1d121530d63f889e498670ebc1854c31867e083418786e5121230be4e6898a857f11d4365427f857e09fa612c571184930b63d8857100fd30ae148875a9853087c39286f8984f1e4c3ad4c2585be01fa611c86d10952fce5f98b8d103e2e4a610c5410c25307e4c18c1d938626ba60dc0df01ba305a60cc9a9131d305e108821317a72f4c0034c1182720e7a5fac40d0d0a21525f9cb9317e62fd4147829105122a145228a07103a20845ca8b790a42147c28c801b00fe01a46088149081a30560b7839e98270e7c0c9861098232fcc5fa828f05222a145228a07103a20845ca8b790a42301400d8c0f82921842606c8991309302e06d8324981311d42ce4bfd841a0c8a5fdcbfd12bd2fce5f98bfb17ea0a3c1448a85148a281c5c9882116f2051c0a08c0517de01a43068c078a9a1d4a5fdcc070c2a2fea603cbf5051e2fec5428a4517e63016340867f00fd300e44a890b061930063ca884c97fb227c4a94be9800e07945f44bf5948a2a145f88b9517fa2fbc3ad8bf5172620845bc851f00fe2ffe20583a497fb2fc45ca8bf5081a0e925faca85148a281c5fa816117f6051c5fb8bef17e52fde3aa875b057215040344bf5950a29145fd8147073a2fd43ad851f172601fc40e8bf697f72de44108b9297f30b6c0e84bf788162e525fac18b150a291416f807f0f562fce5ca8bf1903a2e4a5f7c7ad0f5601fa45cc8b9115b015c446c88d1159221e443800697db14843ac4beb800e2fa602b8887137622aa5f3c32317cb26b45f1c9cd12292f8645b89bb12992f7e28f8bdd8cfe18325edc3c5073d2f662578bd78a36118a5eac39b0c212f4e035888b137a22e25e8c8b900d52f3e44b89c4979b117c3a94bcb86aa2be25e4caf9178f0d7c55d4bc597862be41aa8ad897870d0c1a48adc97832ed45cd87011749) (q (ReplayFast.packedGroup 6 0x38364c78a9500b20174705c7ef0c9138263828dc0931f29f44c78daa9b8f1fcc5444c598f0a36da48ec9311239312662c8d6493831e4c693498f953227045428865131d2706549864510e6341c425498f9526191402c805d0c9231243fe89b51352263c4e087830f362a3437084970b4a172a6b7c017013e24ba4e0c64515262a6402c805d0c9231243fe89ad139a245442a884b07ba21d453988231b8e29bc20485a514d627042e64c499526024404786ff18922a343cd87e51c121bcc3b684b91ade2a22624c7010e0e2a2453b85d7189138263f98d4a9c0f1d743c187549c0b0dfc2244e03813e0e7a700c4a11bff16ec3708dfd983225926d2c6ff0e6636926fdc0d1025629826fcc091011e1d743af87e50f262a42624c6ff0e0e31226fbcdf30d7d37d63958a929893312453b4df390f22a4a624c091011631226d2cda50dc5319e3fe8c1d93e216724adc95b18ce0c324aac59d183a25526f8c0db068e36141f48da7064937be696884a9bdb0c9460d8322917722ec0354deb894216fa6f4cc590ff9379e6818a729bcb03440944de39502208454c4cc3834a21ac34b8cc3100937861928ddf97ca20024bec97f12f9377600b8149125d376627f8a769bab21b45494c93992620d24e0c0d1064922563a885248c8b1914549469f92ee1a5a323c871011e02341ff837108a119166d586450c8e01c403688950d3e211c43a86870c0e27026e8c0d10141270654c805b00b21fdc1ed839f137d227e204884c912b185c323864514fa36ac6e8889f14e62a64048808f0fde2a546ea87e91a0a26bc44a89c11bb20ed46edc7f714cd37566838a9892ef226c4bb4d058dfe1ff244fca99113e0fe44dfc82314dd227e6ea8a6b1532023c0468451089e0cec1d38dd9137e341444f8a95122a0e041c1884d14c629843cd80db151a08341934dd98122023c41a881f0eba375e54887950fcd375654c83ff109a341e3ca8d069ba32a643238dd1152a2194542863310422a026e9c7bb0ea519163228daa9b1f024404586ff0e1a363a6e8c7ef0c8d373e66187fc9b9b0f741914dcb87ba21326c0c4971b0137263c1884c9b8f0234045833b06920d845358a6101de1764098464580b20174338867b0c8937161c480c70719370e0f186c89307260c48a4dc183c61b2a6dfc71d0fd136f63ae86c69b7730bc4a94c43988601aa6dcc0b1061d36de10686e2923326cc48c4db583c60c2c63182be9b671e4c5494db18e2a2a4a6d7c0ef06de04c2685c0b11a16200a6d6c3611001191e3238dab953a36a640e8a988c8f017402c86490cd6191a6d3c96712fe246a6d2c20d14c5368e25084750b762fec2ce4d03811e023419d834f1a05368668588009b3f0d840d288010d2e330e66189b09b3b19ac6cdc81d153934261878d091221236646c859e9b330ed40f183109b2f1ca45494d95892e13fa6c9c7f1152936463fa8a889b1f141c53b4d8d8b7a362e44d89ac9b131c4c4014d878fd22a4a6c2c0db0b7935fe6bf830c9b0719ac35e4d818f061b826bfc89b121135f624b85009af71e0c4254d7983361a6a6bbcc5f0d9135d660f86c89ae708ac37e4d7184561be26b7c70d14ed35b6292860c925f149430a489d913a24ba6b5c5250c2535a63c286e09acf1c745494d658e021ff26b1c08f011608941364d6186ca114a6afc4730d8d3576234849909b1356e06d8d5987be0c926abc20d0dc935563b084770d8d234e48a89cd11a5354e51289d70102029c0578bea9aa3067c05681089a9f001c479888b937a222a6a6c1a3117322e40354d4b8122023c02e805b0f361dfc3f24d4985460a742154d4781b60c9a6a2c08f011a0d541a18d0314e5350e05885a09a83069434d4d3f8752109269ec2030dc534ee1aa8d3987520c2a69bc1d30eba1b2269ac5bd14f934ce3908a929a6334b442648ab9156015a697c33b100534b63cd8a929a57078c15f4d298cf629f2693ca91103e2a62692c08f011a0cec1a1844907e629aa691c35b1001348643a8a929a3f0fe42274d1d8162167a68dc70d1a3311d43634d17935e1ff268aca9d1a2721cc5494d118fe629e2444cc690d8d221e44488869a1f1fd45334d0d894216ea681cd0314d5342e4db8d0998d6167a683c81f1521341619d89c5112f225c4d888009a070ffc2284d0188ea1b1c4c2859c928b26ec4a243d588be14f424943d387aa018c1e94cff86da089413a4cfd8f3e33ee11486f499f30db41984c058982301267bc549091933d62a4849299e71e7c3f44cf1811a024453e8a850bba1afa677c79b151933b602d805d01221dfc3f54ce999d22e6a675c3570086043a674cb4b0e222b42673cce7168e1c445664ce78e061c145604cd18b9a13942e94cc18ada15843f44cbb8802214e3d1885299431e842c287e8993b0ffc4274c9786fe06e40984c858be21afa640c4b70de5307660e880298fb1c7c37a49f593ea200a489c91319821ffa638c2fd089531b61aa8c6190d6200262fcc1f0ff9316e111827505a61bd2627c1ed1897086c1394c45939e30f665787fc928726a44a14c35896a1742602c79d0de52fbe63e890a9433193434b4a0d892e1bf2502c203064527d664689f198ca26ba4f4cc650b452796101833492bf227c4af85ba93c31e546114983939a26024b1cc450b7523f64d9896291b32fec2dd489b939a) (ReplayFast.packedGroup 6 0x28d400d493d9486006a49aca29003524ce513801a80eb01d400d407380e6006a01fc03f003500f601e801a807300e400d402f805e006a493c9d1003501de03b801a807700ec00d4057924e015a003c927000d22a649388a880d725cc03548b1934622c2448c9a3112124c64d1893c920f268c48348a79346229a447c9ab111d23264d588c8914b26ac452491f937a2662480c9bd12d523c64de894691db26f448048eb937a23b2463c9bd118d23a64dd88f0919b26ec46648bd938622f2473c9c3123d22d64e688b4813324c404c48db9262236a45fc97f117d230e4bf896688b726a422d41c9935207222afc94b0abd116e499845a917f24d422d41c991d6072245ec8e9039122d647381c88133230c04c406b917e01aa458c8bd00d5015e45a8056915f22bc02b48919162015a003c891000d223e44780069d5f0d3c7574db58e2236d2680c7031a01306e0198c1a982f00d460b4e2d807e38b2685c35b1a15367e4358d9e9aa30d4c6a84ced811e33b2652c4091949399e1c28e669cbb0e1472e4e2186de3882759c7051b8532ee43a8cba9a8b0cec6a24cab869232aa616c03f1859038e01980e285d3021c17441a7810a069a0d4c085035102de01080b683cf008c0f341e9804607a2070c03301c1085e01a8216842b00d410a4219806a0862254c037095112b601b84ac895700dc255447b804a11ea23cc02508f1011e00f8046808b007c022457f811215fa2bec0890af9012600f8048816b008405a4e638556398a70fc0911c3d33de0168cf699eb00b467a459581221652265c03f0995130e01f84c2898f00fc26344c9807e1322262c03f09891246016849080a300e402845978122165a2c8c0910b21164e0488592819300a406440cb8052032a066c02901990c06047830085ff023c17f4305811e0c120ddc08d0375070604681c0809b00e402641c3811a070a027c039009d09fe14c827e837b02340de4c25807e309207cc03b01f103ee01d80fa81ff00ec07f40fd807603f211ac03d046908be01e822e820300ec080448d805a1232067c029019d0c0e0478302840300ac10041bf811a06fa119c03d046508de01e8236846300f41184493805a124a247c02d091d1256016849483ff00ac0ff41fb805607ea0fec02b03f907e601581f89c8f02347234e65805239926c7c53d1b1d0f5601683d49d6317742e54eaf81b63782756c1ed03e60a52755c1a506a61092754c16f0c923a9e03383da9d4b012c0984ea38a3e1832750c51f0eb13a7e2c084fe9d3b1af435b81b90bf93a6e28f87529d3315cc2b287e89d2f1f8c2b387ea9c7f38fc1fc8e4e9d2b147c3d387529d27012c2824e918a3e15d2747c34118153a3602581329d171b640e98e2a9d131d3c30949b3828e0e7a486c9b3121926564e189949d0f05742264e8585020b82741c18d073d3a063b7877100d138fe7268e3e916f22dc0354e7f8a261d4a73ec66b109d39ee325884e9c7f2d945b18e3f16be207c6008b5c9cf31e0c32588509cef0b2c1648322815b02b41de830c9167015c4b988b29ceb18745aa46b38d661faa739c7e30a8e1fa2738c18708a139be64889609cdb199c2e5488b9116001a446c057111a241249bc05708f222bc4d589369cd70b0c16083229cd30a3c1ce4e678e6e17d440d4e65813a057c0664e63839a07fa730c04b0251397e0e7839c9cbb012c2fa81309cb71e0c42a4e599b1a1ff271fce3f1c9d395e2be8be197c201aa72ac2910739394e25885ce9ca30e9c0e9830a9c9f2d94726c81d16c5392e33d88549c93125c7214e47830205740de4e458dca315c3fe4e438aee13fa720c737103538fe43a8b5e9c7b215471dc7830dc538e643f858f0fd138de32985bc99bf0e941ce816117ed1df63bc8cde8ef71dec033877c9c6b01ac45b89029c6708941984e3184560ce2717c70709421ff46c585c09c5b130c2b185710fc938ae4008e29986e0c2a713c6510d36154c2dd4e258e021ffc711cc570dc938861fe80eb0665387e2a385909c3b0d1470dc3df0645331e01e8cc69c331e8c70bc40b1099385617987a30fd1384e0f184751bed38462088685109d37be0f18def1b8537ee52a807e916f26ec45b4def98c60c2a6c7c45f0a4926c637088990d8d242e3228a8d1b522a7448588571bdd242e4858a92922b215442583f91109242e6c78a8d1b522a7454c898b152a1914046808b00b201743cd885510960f7443988750c9229cc3fe89af136226b44e189b3139a242c4968915104629bc2048a6b0fee16c42d2834914ce0ed41868425064a04146fd4d8f951a36a454e8a8913162a54048808f00b2017437f8a930f361fa443986490b5a16946c7499f9376267a707c71f152537ce24b8df29c1b077c1d8830a9c1701ac07088bd134623426fbc59d130a1b2a6f9c0d10b7d376620483389b67080c3724d878122022c24b84a11bb1262e4c78db3151a191402c805d0c2e1fbc3248df30fda2a243f88a670fde29e4048808f011a1afc40685f30bde298453b80b109421c0c2cf8953139a262c37087831b0d36ce02c805d1c161914048808d1b6629dc2f78df69b67263c6938de31ace16dc048808f00b628a4038805d099a36cc70649579366255a706c6f3098614843a987ed0f0221e43f44cf18f4a212a46bc9b311ad263e4c78a950c8a38343458df319e1))) (q (ReplayFast.packedGroup 6 0x1b027f7c0db156d3fb61928c039806245a7f5c3a5055a0f6a7f4c39f055a0e927f3cc2f0dc53f961928fd507ce22da7f1c40907393f864118bf316313f7e5428011001e26ea7eec6110c2a05bc29f806897d307745f44fdb8d061ebc42a4fd98c4a36827ebc18901f13f5619282c7064d3f4e24c85be9fa308941ba8272814b02941864fcf88d22faa7e6c04b0a053f2e38787fe9f930044009803a9f8f06e40994fc5893a16ea7e1c3591e5d3f063c986f49f7f0bec2274fbd935e1ffa7ddc2fb0fcd3ee60588d23186f30dc1864fb78156223a339c4e308ba123a337c6730cde3cca4c7c08d0122263c35e4f479e8e078c5434fb583720dbc22646459f6a023404886450d8136be0dc85df1b5d3ed604680910d7d3ece01b80330b7d3ec602b89509f5f23f44ab85bd020a167a78ec5e31e393eb610386e29f57117c29e848e9f53128426a4fa7914a22ba7d2c4990b753e8e0d181590d2d2f3e5e7830c9f431d9c4564f9f81a216f27cbcf970c193e7646480b69f370ea47554f99808613627cbc18d0c2523960d388b111c93e5634d85310d2d3e4e11686fc9f23089c1984f8f82be02740644f8d8fe62e7a7c5c709041a2f9c3ff4f898af2127426d4f878ece289a7c2c0c102e13e0e29988b89f0314ec2c84f7f875a06942124f7d88e213727bdca67001e004c008897e9ceb1fcc5b241798c4a39d209ac7f316f5025e0bc809702693de60bf865117a13dde38286ca9eeb00444a54f73802226aa78bc6291e2d3dc604a85bc848f15e434d401f8042007c123810a9edf03bc0974f6d83aa2faa7b5cb610fe62e727b4cf570722398a7b3c0ab0b3d3d96398881a9eb322dc7ac8bd09ec711dc45c4f61916e2f447938da10b3a11dc23788ab0152222a7afc47509b13d7638f8cca9eb711d46334f59915611ac4454f5790522efa7aacf271a3933ae4888cb318d6243c4a180b1008611d46048ceb0d2213727a9c8b717a222ec44788ab1e4e11aa7a8c1cf05253d3e05980ab115622bc44388a5040e3d36018824a9e972cf41ef8b0c9e93256c2cf4f478106021c1274f45858a0b241244f43900226bc63288b711762f444558f2708d6223c7a0c0ab1b4111ae235859c9e7f11d43664f3d88ea168a495c0b11d5624ac1864f3b850e1d5279cc3a91e6f06742124907826a237c48382e89e6b02cc1864f338026003c01e4f318eda2eda797c1e30e1e244e489830a9e5b02dc46488ba9e5715ac6c74f298f261bca793c6270c4622b2645cc8b0cb53c963118f169e471c4415f4f218ed6015c4ce4f1f899e1a5278ec0ef0b993c6e105820717a53c662bb86949e2f15ec34a4f1586de3c4e07783329e231ff45da4f0f92be26b2786c4a116953c2e2bc88b89e13231405b4f078e2e1bca782c35910013c0e37f86c89e0323244574eff8a7222aa540c089010a1a6a23dca810026003c008893c800f11ec00389389dfb069c44888e49df7188c23b859c9a1302c46844ef99df20d7c1aa8ab89df32afc1ac8adc946b28d41a6835915b128d655c83431575196e1d48a348c9f3be43278b790cb62da2327c64f0ca62d9a77ccb9516ee19345c34ef785061d5a77ac6830d0a004a779c5650ade1412778c3df075a108a777c29119bd13be27784f50fc93bb640f89a29dd7036c2e04a9f953e2aec1b18aa2953f0d3c1a68a9e9dd32c143af8b009dcf06340a64ee586c6010c1274ee397421c3c56b4ee185b20b740e84edf84521bf276ec2911d021d5276dce810ea53b6603e856b0eb628b41494ed78e3e1bca76ac823103e2c7a769c56f0ad6118a768c03f0076173a767c19101fd16562b285949d9b15bc2654ecb9042207c5bf4ec987c60fbc57c4ec39d863b1e5d9875f17413b160c6814a9d871b1c5d04ec18ebe1b1a75fc6c712cd3af65d6875f17353aee56b8bab1aae2c3275cc0790d113ade03b80730d113ad63e087cd0ea5398e411881d164d37be0c880fa9b4f16f462acda7064d297624384fe94b30644080404f8116013a1aec35d15760d1c54f435d86ba0d145514a55802a0b54149805b001d294e5808a3915b1294655480db15f928de3228639146d293607a8332949320844118b168c3b24f430e89ba948b00a401685b4948701940a54a3f807e00f437e4a3b8ea628b43c04a29839a28a251cc1e3186528de302863b145a01a251ac3511463078c1854a2f8a42118a516c753055e1d6a515c1a506ba10aa514c2ab03f1289e0f086c8943f1c146f74a038e02315200dca17003527564ff8a2693a327ec4e849cd93e627324e1c9eb138526f650f89bc9377281c4dd49ab943626aa4d4ca231351268e50989a2933327dc4cc497f93ce25fa4b9c9df12e525ae507896a92cf282c4b3494b93c6252a4a3c9ef128d24f6501893c80ff276c03f493593b624d2499c9d9126500e60138038805f274c0174927803a249a028c02b1cc5013e0138050809b009c0264049804e013a018c083006101160418044808f020c02440318062011a022c03100890126018804880ff275403f4013802601fa008c01100fd003e007807e8037294c00d4a27947e006a4e8ca3b0035273651b801a938728c400d49bd94b2006a4ddca45003526ae52a801a9353297400d49a394a2006a4ccca39003525fe517801a92e728ac00d496b949a006a4b3ca490035252e516801a928f) (q (ReplayFast.packedGroup 6 0x3e0c0ea453193ee003437f8707141e285c3cd86f3098619d424cc8731095075640189af136a32fc4a1830d061602ac4ec89d3003a126444581d503b201147be449993b2007423384990b3a135426c853121420112121c2e30406009c01586ff048609c44f14cad900232b421250958cbe3f127bec8ad20ba3df2833cd8b1a1934fe19e83df1a7d414e16c807f0f560a524aec9eb0b6e41e44f9833d001a002c00480d102020624192818f07be1ac61cf8946835f00340058009135627ac2db823f13be41e44f9833d060e018402f8029004e26f41ed83b510ce32ac4d689b917c622740d7812b01a204040c48325031e0e7c82941af847e277c83c89f313d60cf4030805f001a002c0048197035e10941ee83df07d2251c511839f073a05343358855109e0b6435882951d4601fa488c9ad113626d44a184a11a1a135432585770d6d187611f89df001a002c00485eb137a29143199066847f27ac30e8a07047e185c004800d001641e44f9833d122226ac4de90b513a242cc4ff80db076a257469189af136a26b465f894317c6226c052830b015a0c947ea832707ce071c30b90b313fe27644e9802d005200742da87f30bce282c4fb81e50e1a3f4c445888f17a222bc24e9094a16700b401485d50b693d7e3338cb90ba6176c24b8f5f13ed25764f9800d00160024210c867137908fe006800b001224444d589eb060e41e4081838b13e60cf4013802b216627ec0588d0b1b42167c37f895312ba2f8c63a830d061e10841918203047e42de13989e2a16b219c1da8fb8a1671874503800d0016002448889ab13d641e44f9833d13b2274c0168029003a42cc49e8633137a16d443383b50bce17543f98d2313ee27fc50589af135a036c6488cbf17c6226c41a90030616029405683271fa61d940e38beaa1670024006800b213320844de4f83876a26f230ec00d001600244de800d0016002448889ab13d641e44f9886b1a4626e444e89b712fa26bc65f8c91034a1a2c19e830713b2274c030805f003a0ed405683db06163aac6a483dd07be0f941f38947073a0e7c7c186290c3a22b40a38bd121323bb27c1c1a510d627644e9801d1b3e20d434e85551f0524464f5907913e60cf4006800b0012244450389bd20fa3d261da80b10c4a3d22123c651048d32c67738cb100fd42be14a90298f2a006a4adc0b112b63472488c9eb205227fc06d907913e60cf4006800b00121fb43f789bd141627ec1da80b11fea35fc186864b121224445f18c6b19660c9468e810907d2185c0cb8a2310de1aea814c103001a002c00485dd0fde27ec8578617137a1884814893ca15f41e44f98009001600344de83b513d60cf4058830d122231ac857800d0016002479e8999142e1cc48464ceb816233aa858c10b11a60c9a857c7ed141542b640e8a22a15342a400d50858be642127b2c87b1ec93c8e0f18f22a15740dc00d50a98e6640da853c22f0de9429611786fc9d7f282c006800b0012284c3af8ebea14720744de50a183be22b284fc5690df941e683c909d9446426e40e908aa133154483b5097828e184284ac4730a621352849c37f1f8d4246400908f9b1616fa846c02d004e163c2ed8506a1170034005800913790f061e090899122248a843cc650b4142161c18fc69feb003400580090be617bc4b989f708ea3fd2841c7f1143542064148a22a0ff036c0588feca0fb1fbc4e84fc78052009c7e3507ba04a288a83cc50d07f20024005800d20d326f4830c82313dd1436004800b001a41a4830884c88b311642865077851e01fa216c029004e10c42168128a0eb1bec50750739a1a25aa838c0df0b7941be6c58d84a0db224449183bea0d7051c30a8751074941a682f800d001600242019065109e1a044de8009001a002c833c82112794196006800b00124182831c8651001418643a801aa0bf417c006800900161e8c00d505f80fe002c00680090f42006a79cc5d901f10f861f08f38a06b03440779034a0bb14bc298859ca0b7056c212815502a6167a0adc15b02ae167a82cc5e30b99415e3d8807ea0ab08841fd8336a0a70f7c4f75051851e1d52827c12b13bd41361f48322a097003400580090d0220ac49e50498a022662823c59b061d411640089aa9c0f381c4d15037804e00ac81b50439eba283a820c70f1aeb078c6ba87fea07f213442787a30f4240f633b807ea077034481cc197025140de17e8276a06b16f44ff50338f461e8403f50318c2224f2817c00d0016002400d4ceb83c633ac187502d80c2009c015827304ee0b3c1814e09801a002c004871d0e6625ac704894a9fcf08347f3502b841a09227b7c029004e3dba814c6670c223f5c65c501580361ca480a8a0a9aff02c46bf8d84a04f04cc0978183037d409641489eea047069468e902192f21a5a80fc7230985407640f89a313c2006a80dc3f9203321c44275017801a002c004873300354056006800b00121ccc398894b1b6a27da809c47708de2faa5fdcd8517f63472808c7310035403e2b58612a01b00a401381ad01d604a2805c18b082540260e181bb0d4606144275007825240160c381bea0071d9c1db8834a003079436447758eea1dcc0344fff80ca018c3bf4dfd8b7e37f43724ffd8e62141a7fdc4a5094e2f4a7fcc1410c253fde3b687e09feb02c44ad85a09fe711742654ff18b1e) (ReplayFast.packedGroup 6 0x129c5e8891f140e00340058009135627cc4358801135e32fc6488c65137a0ed4312881f061620d42ce81dd03b214dc3b446fb940e00b4013800d0016002439385010aee1a54255c6251379091e11186fa826f0f744358801136a3064030800d00160024325864d0b7224f409b8a0f10aa414c3d887a5028e0a541d241379cb61ba204cd07913e627ac19e80e313fe06a4503886b100226bc65f8f35135a2f8c7be89b9113a226c63289d913a6007419385bd0b7e19347bc865111ba22ec09b893b0132091c2ce8457182e12aa123c9d9003a1a3c79383b11a920c2a04cc0ab013100064f5907913e6038c4ff81a9140e00340058009135621ac19e8801135a2f8c7be889b047e277c4ec89d30bda27dc45383e511a2091c00080dd064e16f42df86510942428445d424790d620044dc889d136e25f44d6889b135e32fc4ec89d3048e3de47e28bd0848f16644ec89d3118e40741238e351e4940760d1841f016e0c32792c8c70b32003400580091e4a02dc7c1830c9e4b014c1d982e908552346183907904720e24004800d001607a44a388a707ba06a411f89df00c2017c014802711a2034409489db837e135e0c084d691a30024006800b114e0f744f580e313fe06a450389ab20f227cc435833d100226b444d8be3064e083450785bd0c96213c42a879b1109229e4f581a9140e00340058009135641e44f9886b067a20044dc889d135a2f8c11f89df060e017c0148027064a034446288a704720e2409486b1832e06fc0c281810d61231643583b3034632b2453d07913e61664006800b00123e0c07189ff13d641e44f9833d0352281c4358801135a2f8c19280dd06463df44dc889d136a250c4d78cbf047e27644e9830d0846090c73580b7118a232c45b88a7008a3e220f4c00d001600240f440e3801a002c00480e320d107a641189bc81c727ac006800b001208fc4ef89db0bca41e44f981a9140e23440768f2513f601e4183806100be07a40c5818d0302051c49e861901c60fa4511884f10aa0f6c030800b073a0a547d3c7951109038e006800b001208fc4ef89db0bca26ac83c81a911a203b479289fb13d627cc19e8a0710d63d041838029004e04a41c48239100226bc65f8f35137222744db897d135a2f8c4da894318ca178c4fb81730b6e0c94071832283d341e44f989eb067a08fc4ef81a911a203b479289fb001a002c00489db0bca26ac503886b100226bc65f8f35137222744db897d135a2f8c4da894318ca178c4fb81730b6e0c1c01480271f4e0f740c9840d030a0c941918a2302520e244138239127a184430b8f4101c707a41d880e29f4f0c1c83c806100be135a7adc061001a002c00490af07491ac683c89f313d60cf4006800b0012109469f83a70d61276e83c823f13be06a446880ed00be009c01489da9e4b017c01480270bb2276e09590050b9924c68518a2291a3234484e48eb8e421bd2468c009001a002c4ed867b119f426449e44d787b60e7a256c28f074911c67d3804481c727644e9801d01c6233c4688f27115a229c498857b1e4a11c423580451116135c1088559095907a60d48a0720f227cc4f5833d084a067421185b7047e277c1838029004e0034005800901a204ac09485e50bc617641c489ab13ee27ec11c88011e8226bc4d680e3197e2f8c467830b064623ac14e81c704863d6c0f449dba0f206a402f81bf0b6e281c11f89df13d627cc19e830713b20184006800b003a00244de83db10d20ed44ed901d0bca178c2ec89ab13ee27ec6558625135e26b44dc8f4118ca324465f8be3113a20d41858f35064a1094152819d0b3a038c23888ad119d407683c89f3047e277c4f5833d0052009c006800b001204ac068901d13560c9448e89b919554076006800b00124072829c7af20ad276e83c89f313d60184006800b00120f741ef8947073a414c42a41a98012003400581a913aa426c5118671137a08fc4ef85df13b6208449e8cb90b9603b485e884b184a329a85ec00d0016002485dc873003542e616a8754a14323d410b4cb1851e1d6a5ffc2df082d238e819801a8c3b41e44f989eb00be0034005800907ba0f7c427884d128e19d433b866b196114c602f800d0016002433a86770cd63b9c03f893d105620bc4d1894708430a3c5ff41a98352077e84d8a2310de00340058009137a208c40f8821128e268c49e866b1096213c3d587ad081a01fa0ead07913e627ac02f800d001600241ee83df128e213c1cf866b1dcd06be14a83a2835318744fd89eb0b6e1a2c11f89df20f227cc19e800d001600244d581af0be227dc84d8a230a62200c4d789ad137232fc5f1889d1e6a3df40ef83e51cd610840d488e111c622940ea4421801a002c004842108513df619e83e701be0c920efd07913e627ac19e861d13f600340058009135616dc11f89df035e17c484d8a230a62200c4d78cbf1e6a26b444d89b5128627dc4ec89d31efa228c5e8849d0b7616fc2aa80dd09aa136c2388467008a077c7b6cf830615077e4ec89d3003a077c7b64f7da0f227cc4f5833d0c3a27ec006800b001226ac2db823f13be06bc2f8909b144614c440189af197e3cd44d6889b136a250c4fb89d913a600740ea88a1114a22dc24e85bb0b7e155406e84d508e2119c457888b076207641854f3587663cd20eac803135e3194006800b0012)))) (q (q (ReplayFast.packedGroup 6 0x26bc65b829d0d91246e11f907913e60754006800b001207a44d58801137222740d484230d22276c160870d084a26bc65b89d9003a246c0aa88ad120a257417489fb04763cfa4edc9eb001a002c00481e9135608fc40089ad17c607541914691801a002c00481e9135608fc0ea89eb100226b45f1832313b2246c29c801d047e41e44f981d5001a002c00481e9135620044dc889d0352108c150842502aa22b44a789050e1a26d44a182c112ba0ba44fd824108ea137426c86910aa615fa48dc00d0016002448d89d112bb00043fb89e692370034005800903d226ac11f8801135e15566328c0883530024005800d137a20cc0d4441f834a367c1dbc69d0aaa15f20d4d07913e60024005800d0002279c4de83b707721fdc4fd89eb03d226ac11f8801137222744d68be3135e319465b8a1703aa27644e9801d083e207440f8d1b0b3e167419283231446268c4cc846f08ee02543ca88af111e06a4108904313a9107e004800b001a00044f383a7137a1fdc4fd81e9135608fc40089af196e1894503841f1a3627da20fc00113ce00a401580090016003418e8a1713d607a44d580e3047e41e401680270bb617c42c789ff12e60e3406d87351afa42420eac00d0016002400d800113ce246c1d387f713f60024006800b13d641e44f983df128e0fa451183dd073a107c0f489ab137a32ac4db897d10ce01840ea8a070c4a1a5c32588550f461e5414a41d592360e9c83c89f313d60fa4511887303a9246e006800b001226f47768a1720f227cc4f583e914460f743ca884d10aa21cc48d491f8fea282a48dc009001a002c00089e711a2281c83c89f313d60fa45118a170f2a0034005800903d226ac1ef8947137a32ac4d78c9110ce0f7431288350c3a20843ae839f127a182c3a948d18fee274240cc97301b60ca230ec3a7001a002c0048835103e20843ae8a17134624f43ca88550d0219fc03f8421051e182c3ab40e38012003400589eb20f227cc07183e914460f744de902f0c3a21543ca8eec8c3b003400580090002279c3f889ab0c3a281c3fb89fb137a189483c89f313d6038c1f48a2300be00a4013864b200a367c4ef8821025624f433d8a588d63213442787952066412c509461da0f227cc4f580e307d2288c004800d001642ec07189eb20f227cc1f4861d1445038e11f84a301c5135e33a903c894700044f3907913e6003400580090fe226f443389aa847f00044f3907913e627ac1a4908281c700044f380e3123a26e44009082842f27644e9801d0dca1b8c2ad8bd1115a11dc36385390b39038e006800b0012038c4968caf208a07a600087f113cd038e00089e7210627ac19280d10002279c83c89f300be00a4013800d001600243fb87f5137a27ec50580e3140e418c31289af18ca324480181a913aa173432590051b3e413a0d4c00120f227cc4f589d9003a036c06e905b0b3a167c09bc4771e0202d2071c00113ce1fd450587f713f60024005800d137a27ac19280d1064641e44f989d913a600a400e802b01c6109421483a707720edc121831d0ffe26bc65b8821127a32e44ff80db01ba277c1be894b040a08ec80986ca81c703440148027001a002c0048197025620044b989af01b6041463289d5013232e449e40998c42167a000d09d01c627fc0d4823f13be0c1c83c8029004e0034005800903d2251c0008099026e246c46182170816103403f8101025604a42fa8385102e20644fb822f20be212c325856f1a1a41d210bd079060e06a4004800d001607a44a38001013208fc4ef8029004e085c25180790012003400581e9128e038c52c81891eb62152251c1371236230c83c830703520024006800b03d2251c000809901c627fc11f89df0052009c080812b025217d440b89f7109a213c829864b20e504de83c830703520024006800b03d2251c0008099047e277c0148027026e085e0958811025104de07189ff060e41e409b409980c2017c0df818509ad0006004800d001607a44a389eb0352281c11f89df20f227cc19e830700c2017c0148027135621ac40089ad13722f8c44e800101320f7410b89db0255085e004800d001641e44f981a9140e26ac43589eb01c627fc19e8801135a2f8c183813780c2017c1ed895c813327ac0d4823f13be41e44f9833d00be00a4013832501a21ac4095400193d6038c4ff81a9140e00340058009135641e44f9886b067a20044db897d135a226c5f1823f13be0c1c00089fb013208e41c48217026e0f941048322826f41e44f989eb067a038c4ff81a9140e21ac40089af197e383479a89ad17c63df44db897d18ca0024006800b03d2251c4ec89d3003a2f447a18f27115a081482e8323064e04dc34a42178052009c3288e27207616f204cc1a913d6281c006800b001226ac83c89f310d60cf440089b9113a26b45f1809907ca39ac7c184228133278c83c89f313d60cf407189ff0352281c006800b001226ac4358801135e32fc00089fb1e6a26b45f18f7d1372227404c8325064603744538217038e3db210bc801135a226c4ec89d3003a3d0c32885bb1ff6128c6a78216914f0ec418586fb853a108a04cc0e3035200042fb84cd20f227cc4f5833d13fe281c006800b001226ac435880113f626b45f18f7d136e25f444d81e9128e27644e9801d0132037419081370b76125c37d896b1ff6) (q (ReplayFast.packedGroup 6 0x2c004800d067610b450d87f112fe096c4f9835106a6278c4ef895d12d637f471a8daf0e6e26626fec00100be00a4013841106060cbc0948f01025d0c0e0308027005609b41398733060536be0f48a0b0e060004199833101a203bc10189ff094237f212dc2c112c20cec2168a1b00020ffc438833301a2096c0778daf13fd096e000833b07fe0cc419988710016002400687f112fe017c4b9835713c6088471a825b08a2060c07d81bd00fe1a0c758857110a10b060058009001a0cec2168a1b0fe225fc000909b14460b044e683ff10e20ccc7c1897306ae278c7b68191109d3e0e000833b0016003400482c1139a0ffc1988871201a3db442684a38016414c2514f6d80020cec005800d00120b044e683ff066221c4110884f109a15cc03f42c198ca002c004800d06761fc44bf81e914160d441a989e313be405c160881b1cce17cc4fb89bd140e3d6e23a8f3f8c4a1672792c32f025204bc0c28f018be606fa77fc51f0f2e1d4a73dc02d004e003400580091c6e16fc5038497094226642f785029c6b0cec000833301a238d44ff8daf058321b41604e3580020cec19882210666002c004800d0fe225fc07780f712e601fc1a9868320322732703c33b00020ccc068800b001200343f8897f06a20d5c4e689df210a03bc50389ff1c6e288c4388daf9cf616f24aec001004e00ac3928fd0885b143421689ae8a1b0cec0f48a0b0002009c0158d65141e14344f182251a0a09ca286c1e914161c3c3fe442d996e0cec000806100be00a4006800b001200ac2168a070a1a27cc1aa89e7063a26f41eb8625103a288c204861c8a1b25744ef833b000214346d78de587fe0fcc83d4daf80024034006800b001226f46bec81f1042208c40e89a3127a251c511839d1a9f206483b457f87fe38ca286c00d001600244de857f0002018402f83d907e620742868a228aff003400580090afd257619d8029001a002c004802b06c20d6c4e688a993ce0c742bfc9bd078a4182216c9ad113626d460c87fb0b320cec0f48a0b000201840148027001a002c004802b142e10b44b587010afe273411f897306c60d6c4f189e705fa40dc18e826d0e6a26f41e28203044227dc40f82930dc6381c68d457f83d2282c3808a170d1626d460c8943067600a4006800b001200ac1aa835f06c2279c4f189df063a26f41d3895d0e6a27dc68d84750eca353c37084d509b2155c2bf8045115225426a7c001001a002c00484970942275407785df0b9d25764dc889d136a3064000802d004e00340058009005609dc13982e305e6080c3728497084e0ccc07780eb13fe01fc25085872091109e0008029004e0f741979039084d10b619d8001004e00ac21689f306be278c390822504e510b619d80011a9e0fec1fe807f0f3a10b44f18721206d10b600083fb07fa01fc19d802900560d641b189e713be257418e832f0859353e43f8001067600a4006800b001200ac719894b06b240fc4f3831d137a0f14731495d80020cd437e80d1092e13042df89fe847f00040138daf1f8e17c411f41e9801a002c00481e90035247e306888f8ae61d4a40cc7ab0cfe2152181c2d1060507a648f89ff001a002c00487ed135607a4447896b12ba20044d6889b005600b440c86d90e5627dc686864b137a000440e88231446251c4f5c40913b721543e0884e92bb003400580090fda26ac4de800110ae219c4328859139a281c51183ff207d07a6006800b00121fb44d587f512fe0d541ac89cd03d2278a48fc009001600344de80011042207c411881d127a268c4a38a230cf61e5448dc40910a92066004800b001a20644de488f801a002c00489bd005a00ac38a86d910331db440f8a128d230694058810889470b7411842c190e240b2121c2310671075643a81d4847f27dc014802713fe17f42fb84a1037208ee6f285be83d300041b6872d206d07561ff884c81c70b1c07141a9838e0c2a071c2c10845000600089e7123e128c006800b001207a44d58a1703aa27ac11f800113ce41e44f98027005620044d689b917c622740d48423084a0b8c34889991a9e27fc0718735123609dc101837d1031038e83c89f3047e0754006800b001207a44d580e3100226e444e81a9084a1a444cc8d4f13fe26b45f189db084608ec15089b712fa226c4d78c6513b2274c00e894b12ba0b944fd82431afa277c2f88a07033a223c45d88af0ca214cc29c8694911f0034005800903d226ac4f5823f100226bc63289ad17c6226c83c89f303aa26e444e81a9084a08ec21182a10d2226644ed8d4f13fe252c172895d13f6090c6be870f136a327c00089d3003a22944648031016a1684362846f049608144474d7d83aa27ac11f907913e627644e9801d01b606646c283290b7e156410288b71dfe3d626a7c0e320f227cc006800b0012178c2ed8973034a281a4edc1d513d60034005800901c608fc19280d301ba277c2f189d484870034005800903d226ac11f8801137222744d78c6503aa41e482d89f284770034004800b0d22266411f907913e607540f489ab100226e444e81a908460b8c4d78cb7142e276c10182431236252c11d86c89237009c015873504e11a4611f800d001600240f489ab100226bc65b870d0d22353c6af891a9a9f0034005800903d226ac0d486910e1a08fc83c89f303aa20044dc889d0846) (ReplayFast.packedGroup 6 0x125c25a84b713fe25ac4008d8b13c910b6022802d0052009c006800b001200ac26b831d12fe10b44ea84271332423450386911b5e161425a85008d2300340058009195a26ac11d89fb13e6096c000895d066626dc65986909b5f0004203840500fd109e022800d0016002465689ab047627ec4f9825b03d2282c000802700561c3423a8805135e26e465b889d1a56278c139822504ee25ac17182bf210e02c418489df084e36ba216c4d700160024006802b00520c744bf8045195a26ac0f48a0b047627ec12d8001004e20044d789ad196e226c21689f70e1a34ac4f18273044a25ac25089e4885b08ec006800b001232b44d5825b100226b444d8045000210b424b85bf13ca03445078333066a08b425b840700fd10b62db8001005a00a401385010a06163c2c285fb085a281c09480d101d640d471b807f0c96288c3d1840510a9279612d81e9141600042df8e2501a2279271ac1e9141615dc2c789f708ea3ea2348c001001a002c00480d101de1a444b946b1834a042226bc00d001600244de84d7215918763af8a1289af0024005800d137a32b44d5823b13f6000420484d712ba281c4d786251922187226ec0eb00fd135e43984d6808b00340058009195a26ac0158029008a279c18e89bd103e268c02f806107ae08ec4fd800109ba2664410881d127a288c2048331142e1cd438f87950d6208c442a8eb50c16108226ec1e91416096c37f8805135e32dc23a8d1b08d720c4633404584b600340058009195a26ac37f8805136a250c64f89af197e319465b81e9141608ec4fd89f313a6007450b8e3513c61cd439089f712d611d436382bf054a077484380ab016202cc72185330a7211ac26e888711420112721c9d913a6007445688ab1146221c022849b09b138d637f81e914160034005800903c634ac4cc871f12d63ddc23b8e0988de07a450581e313b2274c00e830f1c1a02c47a74d2b83d234ac5054cad801a002c00489bd04b627cc11d89fb195a281c856800b001200343f8897f076a07a4505886f1fea405440d44d7800210244268331109e0b7426b4cad8016002400680010052009c345909b144638244ef8cad085a04a407589bd1046285c4a3886d2066227a704c00b001200343f8897f047627ec4f9825b1e9226f26d9ce09003532b602f8029004e409a11dc7ef001600240068cad04760b04859423b995a0034004800b135608ec4de881f134636cc85680010822103c03f84d70f56381e85e884a9b670034005800903d226ac12d8801103e268c4da8c19000220745118333066237bc101884f10aa21cc3c187a517821b8c4b54cad801a002400589ab047625cc3fb897f13e6281c0d28db3137a096c00083b5195a0f741994db3940e0034004800b047625cc3fb897f13e6096c0f48a0b0002009c0158db307ba0cbc4de83b51d5624b465788050dfe1c3c85b4dfd8812251a6d9c0010012003400587f704760c0c4ea80f7137a35f60058009001a018402f83db1af9257612d81e9141600044028d650e1e283c71989e28607002c004800d00c2017c2db80fb031e06244de83db073e418211dc1e91416002c004800d0fee25fc4f9825b000200a4013823b141e0c0c2f58a07085a04a44de83b51b6638cc4ae4db398da26e444e81e91416096c0008027001a002c004802b07ba0cbc21182e304da2576797894a8a1b19342de442d8002017c08d81bf030a0cca181c00b0012003402f8029004e0c0a11dc00b0012003402f8029004e08ec181c133025e29140c181bf058318cc467423b83d2282c6b289ad1136096c01480270bd617b42ec89f713fe128471282030476000402f811b037e061419b425b801a002c004825b13a21fbc4d587f712fe0b041aa89f285830034005800904b627443f789ab06761fdc4bf835b13be0d644f181e91416009c015850d12d61c046b2842d136a3064181826d04061b9416085ed0bb227dc25089fe858307a4505800d0016002412d89d10fde26ac286896b0e0235944da8c1906761fdc4bf835913c6009c015835b13be10b4181826d04061b9424b89b712fa0b045038001005a00a40998f6f148a065c4ff861709421a747218998860700a401382fd088e0c0c099450d86760034005800904b627443f789ab0fee25fc1ac89e300023794719442d801a002c004825b13a21fbc4d5833b0fee25fc1ad89df06b2278c0f48a0b004e00ac3808d65136a26dc60c897d085a17b42ec830313ee27fc17e84a11b6609b2216c009001a002c12d89d10fde26ac19d87f712fe0d644f1835b13be0b0450380010052009c0998f6f148a065c4ff86170d2e192c3298c9d14450c0e006800b001226ac0f48a0b0e021b6c013802b0bda17644fb873913fe12846d98272858317ac849425b84b6271447e8caf0a1a286c16083030676003400580091bfa381c51189e31c6a257439b896b1b5e27da181c0011bca0c0a160c00b0012003419d825b138a32bc2868a1b0fe20b044bf425b867600340058009085a286c3f8897f04b60b064b9835706a6278c85489cc84b7096c51182c112c210b450d80011bfa0c0c1f990248607002c004800d06761fc44bf800100be00a401389f306a2278c79283029bfb002c004800d06761fc44bf80010666034407789ff1c6e281c84289f306a2278c4ae896b202e39ea12dc2c112c2))) (q (ReplayFast.packedGroup 6 0x26dc6598c9f135e319465b823f13e6096c1058207008a16f411e819902fe04341208428847b082c103804503d2282c38289d913a600745e88ffb1202029c2cf85a112ba042423b823d033e18c47d086c8808b27644e9801d008914b612189ff03d2282c006800b0012252c3828d65136a30644d6889b188e26bc65b89b704b627644e9801d0b7e389437080d901aa082c78d8bd108de22fc47886c70a5a1d1c287495d83d2282c2d0846f0e0a27644e9801d0216043c06c80d5033e3c6c125824d03c20b9410b490f801a00240058973048627fc4a5823f0052096c0f48a0b12fe0e3c058832d128224444cc85ef121d244638284a108ea3e62487c25b047e00340058009129625fc4b980b1065a2504014838f048627fc0f48a0b0e0a006c01680271c6a3ff22f4c633148a17a42f588e38fee0e3a121c24321391bb67bb8d2b0d2314dc70444a3801a002c004862511a10cb60f48a0b03c631ba121c4a3065a0004006800b00121b6c204867b0486238c42a432d93de20a4511825b047e27cc4f784d7001a002c00480290002252c25186ed13ce0dac4d5836912e607a45058d65137222743fb89fb136a30644a187050db6017c33d8691121e281c2ed89f700863d7c19680f7109e052c3548610921f069421283dd142e090c81988548ddb27bc12d81e914161c1411f89f30cb632fc4d7880514360034004800b09ae1fbc4fd8db513321784014890f18324204348c0010cf6172c2e68497065a396c37044d7801a002c00483ad137913461d48a1e89470024006800b119d08fe0f48a0b0052096c000800d001600241b8836506da26ac4bf894b208208fc84e42438002002c03c80f70485109e07b8338847f00041ff81e9141600340058009137a1d7c50b89a310ea3002022c0d901aa3fea014c0450002426c51183ff06660cc40149065109a213c0c884a280530034004800b008a00a411f8426885b278c1184427801a002c00490aa847f1cd400d402984b607a4505800d001600244fb84270dfe10b44d58805135e319426889fb08ea167401484ab140d00a626889fb001a002c004842d1356096c21386ff100a26b444d804509ae08fc5078029137900ae0a586108053002c004800d008a07a450589f708ea26ac12d86ff100a26bc632859d000240344d6889b0052009c0dc8129206a192c015869120c207a400083f31c663ed443f87408d2307a4505825b100a26bc23a800b001200344bf8cb7008a0004030805f07b20fcc7198dc1129500ae30b805f00520034005800900560c741e289bd0296188481844d789a227ec0f48a0b13ee11d4006800b001210b44d5825b084e1bfc40289af18ca135c4ff859d0c2e168465b804500020184014802b12e617f434880b113ce0c741e289bd1d7e346c3ae8a1710fe2444507822d0dda0a4c3aa44dd9cc626f226bc9f709a227ec21386ff001a002c004842d1356000426e8333066203dc077897303d2282c23a825b100a26bc65b804500be00a4006800b001200ac4ae89e7063a0f144de814b1d7e135c68d807f0eba278e16e90b892bb07a4505847504b620144d78c651a85137626e804489af096c40289af196e07a4006800b00123afc64d893d0c42319a268c427085a011426b84d09153169430844d78016002400681e9000226f4411894707e60cc4410881d127a288c33d88a889a3011400084d701a2134226bc04509ae278c5038001201a00340058009085a26ac4ff825b084e1bfc40289ad1136426c51183ff066214344ae893c93c717ac7e3495d801a002c00489ab13ee2574000864b0cfe38bc03f822d141d257600083ff03d222a226bc00d00160024216842703d20114000869109ae37bc19789bd215a22a6427885510ea1bb439c44d7808a0004268ccd709ae0cca216c42713ee0114006800b001210b4268907c8d2300040048331066a0ff407d44d1940e07a4505800b001200343f8897f08ea13444c38c6b09561672268c1e9141611d4006800b001236ca216c1e91416002c004800d0fe225fc4fb908512e61fbc4fd8475016231a4006800900161fc44bf87ef13f607a450584751b65109e4fb804503d2282c006800b001210b450d87f112fe13444a587110fde27ec23a8691140e42144b980b1084e1682348c1e9141601143f789fb08ea0024005800d137a1fc44bf84d11296078c38886251bed109e4ac8c0d084d1346006800b001242a2216c045001a002c004842d2156278a216c045005200340058009005622a44fb902f04b607a4505870d100a26d464f89af196e01140f184270d9207a450581e3001a002c004875d085a284c3af89bc885b0024006800b03d2282c4fb847513a21c34000842d12d6137419882031c4a134412544dd9bca000226bc3ff20f510b64fb8001001a1e4c79486f50406092412582e3008638b44ef85d91edd109e0f48dc114150116006800b0012011400d423b8aee1402022c42d13de27cc0058009001a1a444bf83a9195a26ac0f48a0b047627ec12d8001084e266426b804512ba0ccc19889af197e196c18689e30162088426e89de808b27bc4f9800b00120034348897f0752011465689ab03d2282c12d802700560f744008fc31372278c44e827705c6108a348c06100be00a401583d70639135e022800d0016002465689ab04b600b401385850a02) (q (ReplayFast.packedGroup 6 0x2c00689bd005200041b289f307720b9c12d836b135607a4505836712961c3c40289af18ca32dc4ec89d3003a1b24363859f03ae11dc23780a717d501fe006800900160eec4cc823f13ce0cb41d387f713f600a4000836513e6135c4a389bd008a283c310893d142e1e4c38f8ed70dea12dc195822d136601fa1ddc303047e279c3fb89fb0012002c00680290002096c1b589ab03d2282c1b3894b0e1e20144d78cb71a350cb6006800b001226f40148001047e279c12d836b135607a4505836712961c3c40289af1922207c4d18045141e285c3c98303000200340058009106a207441184a31446251c50384090a622152181c00d001600244de823f13ce07a450583030d8a23440f48a0b001a002c0048029000208fc4f3836b13560d9c4a5870f08d50c0e0228a0f001a002c00489bd0052000411f89e704b60dac4d581e914160d9c4a5870f100a26bc40f89a3136a327c65b86c90eba285c3c9830305c61b2c19689f708ea2342196c25b001a002c0048029000208fc4f3836b135607a4505836712961c3c40289b712fa0d944f98045141e1c7c3f285770b1e281c0d284a30d390c0e0f48a0b0e1e003400580091dca09244cc820318f90b9e12d800d001600240148001047e279c1b589ab03d2282c1b3894b0e1e20144d78cb703c226f43b386c884870eec715423f801200340058243047d0b063c98752857f062407d4243937a00340058009103e268c030805f060e106c1ed8001001a002c004881d1042208c511893d128e10246698fe31032051c83b42418e42335211fc009001a002c0f48a0b000200a412d89cd06e20db44d5894b0e1e078c40289af197e0c2c006800b001227344de825b001a002c004802900020dc44d581e914160db44a5870f100a26bc65b81e310661b22052c47518d23c8a022c009001a002c0008029008a0d9c4bf823f13e60dd44d5837312e602944fd825b216a422a11ec3b103ca0c4210ac4a101b319342dd40a58012003400588cf014a281c0f48a0b001a002c0048001005201141ba89ab1aca26e444e836712fe0dcc4b9823f13e626f41da8eab07ba036410a89ff06060034004800b00520004022837312e608fc4f981a503d2282c1ba89ab1aca26dc4be89b518321c0412d802d004e0ce4101825f1c4a1b8c24b87830a0215dc34d864b0ca62154511421593e6002c004800d12fe281c4dc889d137a0ed475583dd000235f42eb80f70cfa173206cc23f13e6002c004800d000200a4022836712fe0294503837312e607a45058375135635944dc889d137a0ed475583dd0db603646be807b01ee19f4083c4c50ba503664fb823f13e6002c004800d000200a4022836712fe0294503837312e607a45058375135635944dc889d137a0ed475583dd04b627fc18184a119923892052c1e9141600340058009000200a40228375135635944d6889b136a30644d78cbf0e020d9c4bf837312e608e411f89f304b60c7c4ec89d3003a03648598a4513fe179c4fb84a11c4a1b8416489bd076a02940d4821511e623dc4458fd3188e34340be806a81b3003400580090581011612189ff001a002c004894b047e27cc0f48a0b005a009c0228a070482166411e80d9135635944d789b5135a26dc65b8943113625f408389730bf606944888999057e16ec724869a857f0034004800b03d2282c4a5824313fe090406c89ab1aca26d44a1823d135e32dc0838973122226642cc80450bf6281c36d802d004e192c329864d144614b424b84ff0a061cec3ec87c3109503661208045140e003400580090956090c4ff800d0012002c000802906ee25cc120836b12fe02c412d8045140e08fc4f981a512960cb446a810901aa03640f48a0b0e0a26344b08c4703c627644e9801d204637dc2dc846f1e361b92120c00d001600244e887ef0012003400589d1129608fc4f9802904b607a45058001135626f4120836912fe078c122c3b51c5509064718028808b00340058009008a233a11ec1e914161c14014825b00020034005800911f6327c4da880514360dac1bb897f12e602c4196421781aa16fa0ccc0d90cba16f2083c1e914160034005800912961c1411f89f30052096c000837706d226ac4bf8d652082078c4d78f77057e32fc348404583d2282c006800b0012252c382823f13e600a412d80010bd227ec022837706d226ac4bf8d652082078c4d789b5196e32fc64f86ec808b090c4ff81e91416180c345800d001600244a58705047e27cc014825b000225cc487836b135635944d789b5135a32dc6328c9f1832226c623852d047a1b8c0cc80d9042e01140eb824b0492041c120859f0c5e26f210bc7830f1a288c50b819f8cd612620ccc1e91416096c11f89f3001a002c004894b0e0a00a4000890f06d626ac6b289b5193e1a2c3018973047a0b9412189ff18321b8c3c1852d135a226c62389b9113a26dc65989af18ca32dc2de864b033209140cf82170f1a381c51142e585ce07841244245848627fc0f48a0b001a002c004894b0e0a08fc4f9825b13b2274c00e8109021a02bc05382410852092416581d71ff509060f48a0b13b2274c00e82e705ca09147b186ca8333192c000800d001600240cc866102fe288c212885509ae37f211ec52d048627fc0f48a0b001a002c004894b0e0a35944da8c19135a226c62389b9113a) (ReplayFast.packedGroup 6 0x2443f3875d1a021b3c54447bd895619142f88a77131e12842fe86ff0be62a54048808d01161e0c6ff86e10c9626344c88c190d7a319446189b50c2e16fc401859f01a20cec05181288bfb2a64048808f1a0e1fa2255ca61107a2a643de8a9510b22a7442b886714e6340c5498ebf0b3219142db85fd00de01b403889110dfe1cac39a88031512298c4d78d1f196e319436486c7144e075c23784771aa602642cf847b0c2e12aa488c83d15321ef454a8859153a215c4338a73152616643228ebf0b6e17f40478d071c711ef641e88570c8a3afc54c8091011e02340378071131617bc35e8a770c9636fc54989110fd61fa43ae89c1151a1ef4686876d12c22a2465b87031a312706047809113821fa26dfc64b1abe215c549893f151a368c3f68a88927f0244047879b1b7d20f66d48a9d1a2a298441e893f152a36b46f38800927f36a454e8d15153201bc0368071131612ac49f483d9a2a02440468eb70c961af44c58a991a2a36a454e8eb70c96378c7688a6b1d7e29844d6889b0c062f8c3458a95069e20f275bc9ad113636a454e8d151d7e298454c8d8514d63adc768c84f081226fa75bcda9153a2a64037806d00e219ac49fc82108f5244675f8a610bde1ca4399871d14ee2a245318a8d122212844af893e92eb0ed43f88a6691830d1c05883b518063ada331c89312ea198a41eca250102036c6c28fd51816077c0bf88c110793afe75f8d159532207468a4ebf9532263c6cd4eb787d2302a740c5210c1939ee38684751c11396e1ad8fb89c93024c49a4e438542108a71ac33904be0cca704c7fd183e1b2a703c149074537f63af86c89bcb11d453b4dd7875e0c321dec3bd1c55370683387fc9b670ed41864daf82a6360e7d8857c9afb253c2be4d5f80de01b403886250c422a14335847a9a9f05243094d2b8c4a340268fc091011e1d743af8dd699bf1e545484cc9811e023468f4cad867e287a4c7ca7d0ce2263a637c45107f20f62634c08f0116080c1068a6307021ccc13a4a239cbe08ba50bc7fb0b6e0c7c6378a1708360e245118da9195a2a72511c7f7153216dc637833b150a20044d6889b00b2017453c86490b6e31bc19d808d011601bc03680710c4a3684051812b01a204042de850d013e192c5114a178b6e0c7c637837f14e631a442b886b142d31a6038806f00da16dc18f8c6f06fa3dec1bf8a73067636a454e808d011631a4068812b01462a641da830d197e26bc6368a85195b344c3224c6f811a022c0368a4498d30cec5498a99103e42445488bf9892e3ca25fbc08f011608941b9827497d31fdc53c4a45826604c404d8100947f078c6ed4a379e1e2002511c61108f5286e2828ff30a0d285e3228a8494270fcc509815f17b5284e3fa806307e60d9418e8331073a0e7c0e7815d03f609442244a0f85fa1f8a012c71b0049282e4d68be3064e037406d832302f626d460c8c9f0dc6128473b8ffb116e075c4508f4c907b20f433141e9903e324463286250b3a3d9c05981e91069281e148875893ff0f2c1e6806893f7224c4d349f78e9a0adc5fc84d693e7102c3d6885493df30bc37049e78bf2013428049e58cfa051430849e38a9a05bc03449df8b1e179c35b49d98e42274e11186f4933b1d946af497989661be24aec403109d24f63d8893188022132489ca6b0022003c00989c2921f240459d8861177d240642c886716791b3659d8b251c362c2a012c7210f01008e01280230d9923ee259803e8ed332fc6488c6506aa0ed410b8f67103e38ac2358f3503d30a940f4853700ae26743b448f7a01e1842479c0b3119e25e42cf48e394c20044009800f12e5234619e8322919f068c3138696819305ac064424383ca090a451c4570b7500060008fdc8cdf0004337477d80023f223bac0010ee91d1e0008f328ddb000476e469180023bba03ac00100e919760008eb68c5f000476d461d800228da039c00100e500ee000803a80ef000403b403d800200f22f4c0011da100fe000803e8a63000451f452d80021df226bc00119bd08f60008e8080d30004034410f80022fda023c0b1034a08f40878f551146011a255c091011a360a251c16f02c60e8224cc54b091d0eee2a08524865b17b4095432b8a7a148a181c2e304e10b9e155829284b70594227423f8686244a10bc3b5106907a623b846f17d10296000803d007e1bfc380896b0f261bda030c06100be01fc05241df8b7e15642de405f8d92289c02f40a59e362f4412482a1115901fe1058f450dc501860f0805f83ae2faa022c1e3061d00361b683368017036c084400993e21682000c001001a002c00489bd20f227cc43388691436077c503402d81620292014c733103500763d4905080030024006800b12620024006800b03d2282c0008029003a277c1b4897f06e6252c0f1836f13e60ddc4d5825b0e1e20144d78cbf1a76251c65b8045141e018402f8409142e1e6c42a89bd07b63f8c6698ee7031a00b430e86c8805b00042048d4e804f1e94426401d85ce096c006800b001200a4000823f13ce0dac4d581e914160d9c4a5870f100a26b444d89af196e0d944f98045141e27644e9802d004e00744de832d07721fdc4fd83030776266419584a30c5a01fc50388ab1d7e11bc36481d7142e221c38f858f211a14044ff8497042d0cae181823f13ce0cb43fb89fb0012))))) (q (q (q (ReplayFast.packedGroup 6 0x176057805d015b1bfc06b8a9280bb107c6d48a9d09562a1402e8a8d015a30344da8a9905d22a54057898911fe26045f18c2f10d22a4c53980d70c8e1ccc3988a6b14c629dc1a58c691b4a010c37287830ab60934125849b058a075c0698dcb0651107e20f83a7015e2a646d48a9d09562a1402e8a8d015a30344da82e9152a208c5378cc912ea29ca20fc0af15320efc2558a8500ba2a340568c0d136a0ba454a89c7106a18944c643bf9b522a7468f8a9285d31c04102c8650ff902be42b80ad181a26d402e8a8d1b522a746b28dd5152902b66d48a9d152602bc056820510ae21b443a8a951bb629cc1b0824515310b1e305839e840b2a646d48a9d1a3e3c0c06b41a1878a3322056cd27153202bc549805d151a36a454e84ab150a0204037806d13ae01c43f787f7152a3dec38088650ffa0d6c0f181e5135e26e46488cbf113a02b40d087651a3e22b443a890514e606941da842508560b0c17441a186b612ac5428865152602044eb882314de066c53981a5042e0ed43148425085622b4161890505d1066e3ca887502ff0fe442640af94f22a4c6d48a9d153202bc4368d1f01ae1bfc3988de50d8d035e6d48a9d0d86024404787e90f2a33b2057ca7909562a143128a9300ba2a346d48a9d0102275c54a88651aca26bc4db8c6512fa035c3b387651a3e21d453980af115a253c604841e815f0d840578da081af12ac542886500ba2a346b289b712fa26bc6488c650e02189404089d71a561b24363883508ee0a8c411859f1a3a02bc4568891129e248c20f83be80bb066c53b8e0f02fe035c0cd8a771b522a7408186c31a5a12ac048808b00ba1bcc66584b30bf6124c28340d7833629dc6d48a9d0122023c037806d00e205fc54a80d71d7e15fc1128a630e1e1fdc7bd81a1181a26d44028a9310ae30ea0d0c1e31b522a74048808f0d922a4c3ae879b0e3e1f9206bc17f152a066c53b80d714d6364c0d08da9153a364c048808f1006200454986ff10ae30e20d0cbe5187e0c9a0bfcda902fe2a720cdca93033612ac5428da9153a040c047808b0f36043454a81a110ae21d45398a9906c220144d78cb718ca0814531872119aa37e436481d304ee0e2c3fb8f5b14f108160cd81a110ae36a454e810d152a21d45398361100a26d464f89af18ca2a6406b80430496078c5338be909563d6c54241a19b522a740868a950f36066c06b8091011e1fa43f387210eba298c1b1804318a6200c4da8c9f049628fc68d8a78833736a454e870d152a05fe549810d90da24fa06bcda9153a080c06b86ff1a5a1bd206bcda9153a05fc5358d9309562a1475b8a770406024404782c70dfa1bd424b8a930e421c745318a95040a08240218803136a26dc4a18cb309b613642bc857b08d2034c08681a5033629cc3ae88750fcd034e512808113ae035c0698bd2833712ac5428803135e32dc512808113ae066c0d08bd1144e22b21f8c1c70d910b1e6d48d2d153905fe6d48a9d1a5a05fc54a82031ace1bd20bfcda9153a0b1c53983ff1d6e29dc0bf80430afe1c342558a8504060ce406883f111aa25044d7810d100a1a4c54984db0f3628321f8c17f00e201bc03682c714e6080c6d48a9d07fe0cc41b28f7b047215fc75b87fb020632fc1f88a6f09a610f469844d39b522a741ff83390d861b6c485806d00b201c402e8cc91fc60e7c7018875029a03ec3a0867b0c1a1bd468c889487e328e454c42c79d6e29dc0bf80431b522a742bf870d09562a1410181a510d620144db89b91966227408680d106720f74204842514de0eb454c417f94c6080c6d48a9d02fe29cc10cc3ff19f105fe038806f00da298c6998f7b1b522a742bf8eb714ee1c3418f84ab150a080c36d81a510d620144d789b7137232dc65f8cb312fa2274768833901a204346a88edb058e086447488f512062494269817f07e20ea469d842b1a920ba2269c70d09562a1404089d70d363e5426988af03ca1b2a76dc4ab150a069421283b515313b462558a8507ba10247cd8a6e9a67080c047808b06ce34cc13a457f86760d8c1b08a630afe29ca75bcda9153a080c75b4ebf9b522a7475bcc7d1525364e1a0834f1b26299a63ec79b18f930fe06880db187e29f271cc4650d8d379e0e98d769bc732dc36348f9864e23e41254dbf997e0c426cec47718cd361e29c85330d39357e44187e69aa7078c704400980121ff24cfc99f03fd34662908d269a2b0d4c7a44d13839607ea681c35f1f9527061d383ad1caa29ba4cfc08f011609dc0e58274932301b402c8991002a0a440a5499180de016c49a81490525263e23084c4931b1fbc53c498b8bb217320aac15508492446051830d018e299a446c88d05d112ae68a84aa907b267c45544ab89562a64048808d0d7a36746f144ab895629e43198de28f7b023c045806f00da01c43fe88010dfe1c1c386871306762a345448a6319fe09dc53581f706863dea255ca990956366a322c08d01160164099813101360332255cd13095517f64d6889b135e3194046808b1b0e167c2df80a301a204aa255ca93122212ac32285f3152a17c453b8a990122023c02d805d0bfa1bfc3de8a8d0f361c5439087e715121dfc5318475004e16746338c6510ce26bc539880307fe0d3453547bd8bfa244425586450be229dc3de883c92232a64048808d0c2e357c35e483d811e) (q (ReplayFast.packedGroup 6 0x26bc63281df14d6043453c8a9910ca1894411876914de29cc1f98f151a3a29820efc0591512344402c8a8915261ca454a8715151a1bfc40189ad17c61cb4531820d06460f744da8c19040a29cc6d5887503bd075e3ae81d6840b01645448a930e522a5437f8715151a200c4d68be30e5a298c106832307ba26d460c89af209a2a7471d84ab150a21ac2cc8a250102275c42a867b153205e43b441d7811a2a620d0c0910116178c283408d80b22a242558a8500de01b4038810d14f218943f687f5152a02347bd8865103a2a740d089c5026e208c41a8a7314de0e9c6908cc8834312ac542805915121fb454a8865112d023619d807100de01b47bd810d14f212ac5428625012202340458a9510ca0d641ad834306aa298c5308a6b14e619140d081d7138a255c47e8caf0f7a29dc2f18a7d0b3e16740518465025237cc28041d786aa29cc2558a8510ca043453c8625104620d453783a71a490686255805915121cbc2fb80ef19ae26fa09bc869042d043602c8dc681af1e9454e40599b522a7402c8dd51b522a7402c8a93021a2a3406b873114ee2a6409b84ab150a06846958a7883431fbc02c4137826e0efc54c413780b236a46ea8a9c815b07340fd405da1120f0a02cc137015a215c54a8da9153a2a4c43a8a7300b20d7c53182e91a2d016602e8a61152a01640568a93153206843e081d70ebe2a443e687551d6a04dc42b806f00da01c440289af136a319460c82e914c62084411820508f629bc38f852105222a344c88935017602840738a6b083e355a174cc6515322a4c0d087350409092e23a81d30b46028c18e420595322a4c0eb8a7700b220c41024059815a2a4c54c81a10f8236a454e81d70ebe2a443e687551d6a21d4539813710ae2a54037806d00b601640388f7b07b60d541da8805135e26b465f8be31042208c186847b14de14841488991126a334c535839f07ba0c940518dd083af36a454e80ad10ea29cc42b8a95026e1ff44d78c91104629bc65f81a10f821f3402e84ab150a0204037806d13ae01c40eb8f7b06aa0ed41218217103e208431286290c562a44186847b11223ad43aa88cb0a420a4472480b683af36a454e80ad10ea29cc42b8a95026e1ff44d7882314de26b444d8cb703421f043e6805d14c2023c045806f03ae29ac1258349151a1b2424d81d314c60df4136881f046e2a44162c2910ea9092e0568857152a04dc3fe89af18ca068438f82c514ee08166048be883af36a454e805d14c210241b488550666192c06880ef1a6906860d08da9153a0244047875d0ebe337c3f241a1952a04dc6d48a9d015a21d453988570ffa26b444d89af19220174530806f104629bc0eb8a6b08120684531835f1aea299c1b482c506660cc440f883501a203bc54889c114fa08c45fc85be8343017453086c3011e022c02d81a106e6267c13b41d7952a04dc6d48a9d015a21d453988570ffa26b45f189af197e324465b805d14c212ac5428a25011e022c040806f00da275c038834903ae20d436486170c4a18a431581d30d8e29e423289110b6a1fdc2ec85ed1ef629f453b9041048607742348a63115609c4443820301ba0c9a0ebcda9153a02b443a8a73152a0d2418f8857026e1ff44d7882314de26b45f1806f074e0ed453381a114c6126c546879b0dea080c6e68a22834332dc09b805d14c2023c045837d04ee074c3644137815a215c54a805d14c236a454e86c309562a1404089d70dfe1c04386870f151a29dc5498a9914c637e45fb8d4b1e5221d463e8a6b097212cc539821f069229f40528801142e024c4d785ed18ca324453c8625106a400c10b859f0b3a0ee409b40ad815a2a546d48a9d1532075c10281a1137d08162558a8510ca29cc1028a6306be20146d48a9d135a226c5f1820514c60d7c02e8a6100de01b4038824b06d229ac24d8a8d103e2084548847b05d20d2a162c4ab058a2a1224dc4ab150a21941068e25083f125c10689b518321b8c2ad89ad17c636a454e8a25010201bc03689d700e22084505832708f629f40688c50849712ac5428865104629bc6d48a9d135a226c5f189b518320814531835f144a0204037806d13ae01c440f8821152211ec1258a6b05d20d2c546820d0dc6389419187830ab60f744288a0b1a510d2e3d286fd1096125c325867b0b7629f2174c203046a0c8c1ee8026849736a454e84090662213401382030f061b8c546420589562a1443283bf00ba29841be824b069229ac3fe89b51832208c5378de70409092e2558a8510ca20144d789b5135a32dc60c8be31046092c53742c58c4a2fa2125c05d14c20df42558a8510ca0efc047808d01161b240e9826d04060814535832701a204a405180c71fb229e2102c08b011e09b41018da9153a358c2048a8d03bf38ec42641d789562a1454c8865077e01745308da9153a2894040806f00da275c0388f7b1a8a075c53983b51aea298c10289af135a32dc6488cbf17c6226c364821703a6079430b86250c5218ac455805711221b1c1868a791272232c23280a3016e16d400180950bb211e453e81df0b7e3f942508a6b151a0dcc6b142058956081454241d79b522a74038806f00da3dec6a284ab150a2a64432805d14c2092c1bf8a6303ae3ef2125c08f011a016c02c8c6f08a5075e65b83bf1b85034e10e8330815f0df42f680c71d19) (ReplayFast.packedGroup 6 0x2c6c0f18abc94a7294c55d4a61867a0d4455d4a0d831e104a474c6150c1a058c0a548978fde1fb43f885cb0b9a29bc4038a6b1322271c474856903f211842838a7710aa063c038889714520b5c1688a0d01d2012c2f481d10402019c15b8a610a49283602c85cb08c215a42e68a6f1016201c3f787ed0fe2283402681a1002a09bc30881ff0a7e29f6031864894ef172c2e68a6f14d623a4230856910e220ac3f8884514ee01e40c487b70ea20e9453cc823164129de51487ad05b2149403280670a7e0f6c308839d14e7027c0a54a6f80b2213c46a884a94d728fc4154a6795ba2b645508adb14c70d1c1ef85a294c321543aa818f05ae28a251fc821170128a602c800f0ef9289e4108ae5042e2cb2512cb5b15d62e2c5998d15155918860bc8b570c422de2506c0590efa17a407c88971f2123a602c85cd100e21c441587ef0fda1fc44c889c70c2a18340c4809f02c63aa4324814b0a9a23a45128507096a12c4506877c944b20ac3f787ed17362e9450bcb8f16be34ac5a548e980b23af44748a0713e615c400985e8905720ac4368bb6941b00e420589d985160e724e3c9bf0c2a18340b189c18a8a19224dfc5610a76164a4c8c3d50c2a18340b185490c91250611083308d6302c41a986b0927f016414784d691eb05ac1ed482b91ea2ea45db882b109a213c2b987950f462ec4482868113ad234e1ba83a5039e08c2415cb930fda2e7c3f88af30fde2d8c4e08b0b127e26444158b3b07f210044df482b93220f7420d83a9164a102c48287a11096192c341867f0ad62dd45c288d30c322ad44158da317622d3c51687311cce0bfc74c493f927e2ec44e3884b05be1e84482840d1281271e0c989c7120a19fc4ebc82b1709271e70c8941905a2c9249fc7ed173e2e4c4e08b0b0fe22bcc3f78b6313c21e540c98941120a3864200893f1675250632587f115e61fbc5b187ed173e263c33f856b16ea2e143a986190eba368c4a0493f964a27840c9864b0f2a106c19e841300fa0b5c3aa875d143e2b543998e151c3e24fc5ba867b105d2706208840f081226fe4828b250f42212c33f882f905e2e124cfc40f12e92646201840d16760ea4592498f8d0626363d5884a92eb1eb44264941969e24fe2fe8ab51cce32b456a492585be1eda488c683121712d42e548d3867a036c05881a51816234c08448f5975221bc485891110960b7c49288f512092496437891110961e0c1ee867116ea1fc457987ef16c61fb45cf8403082206142068b3b16162c9419e83a9124a41fc55a49359806302a492c5f30d761afc30b8925169e128438184750dc236ec2ce49258b1e2eda488c675032619ac4828b85081620bc592490b90de213442786750cee24143d18bb6920b01640088013001e26f2481c4cb11fb140c2828543092519c64378671194d23d63d08bb691d31d743a98ebc91cb0b4413a467180b2177433885cd1096172c46ac18f1849225e02c8411081e01c40088013001e17a43be88110669225602582769063012c13a47bd85ba01be02c806e8f6b01643428ef50022003c489803d00760ce20f4c30903d11c461ab87108f671d8c80046438f6601f43da46418c82019432141e9804207a2122c86704891c463888cea8e8f00dc7fd46d7906e3da2349c0351e35191e3838e008c8b0d6482045fd868235fa2d1c8691efd15fe04288e489b30d8466144d186a21342269c3511c1912ae3828a26893715cc76c446b8e0a3e1a1a5c79f13b10ba63d286fc85cf0db482a42bf85aa3d420fcc569131d075e0e682e68343027c7eb410d80b20044007801312d5035e02c8011001e004c4e6409199020232047c09f057d023602c800f002600442984081817a0282038c059198d01be008874680db189460e880480b72efc71b8b7480b301c44eb806d00de020451284ab150a016454482e91ef6016c3f687f315322a5453c8869076a18941aa8245100236840f489ae80b70164544846b00b6298c5398a99011a1d7402c8a8903ae29dc3978091011e0d2a02dc07100de01b41748f7b09562a141ac849b1532219478284ab150a02343ae810d14f2189411c8059151226bc632805b01171b64232859c80b702343ae810d14f20ba40eb8a7700b22a24048808b00b601c40e986d703f228a428080191a4e1d542698a610342132c40e80d689a732fc038806f00da0ba46dc8f7a8937016454481d71bea29da0ebc0591512075c235c7ed15290efe1da81df867a0c2a0ebca9303ae0efc2558091011e1fec0ef86ff08d6220c3f541df877e29cc2558a85153221a40ef446b9526075c048808f0dfe1c1c67787e483bf077c232805915121fcc54c8a7908d6023220fc19d1a990efe54c8091011e02343ae8d9b152621d468387e683bf077c02c8a89153202343ae86d903a612ac54287ed152a2194038806f00da1fd47bd8091011e0914539834b95261fac43a8d9a848b0d5412241df80b22a240ef8d971529077e02c8a891b62077c549420588120cc20efc05915121cb40ef8a8d0dfe1334037806d00e208141748f7b100626bc63287fb14fa016454484ab150a1fcc54c8a790bee189468e85fd14c10ba602c8d90840b298c02c82051511077e02c8a8915261ca43968a9514c6077c102c3591a1d077e02c8a891a1e2a4c02c8a890e522a542558a850dfe289404089d71006))) (q (ReplayFast.packedGroup 6 0x4c25d8df89f63104407883389bb71ebc6ed48eb8f3623aa7d7c5210ea53e4625f803e9a2f004c00d4427884e0ce468b8f031f2200ea213c411084d3ea61da84249f431ef437c4f998dfa1e743cf80109f2312fc37e4f8787e60e7a7c1c2d10fcd3dfe007801313513dd62b9819305be00427b9c3fd00e20d941fd8a2906693dbe3ce879f14513db63f487e105660bfa7b1c79b10ea21427afc5211a893d561b38e329ea312fc260800f007d3d3e0b381ba9e9b004c007801113a93d261b38c8e9e8b003c799c01100353c963d187a10ef93c8e3d588549e370d9c4a04cb5969e207c5a4410b996a042a78ac56309853c3e116840f06613c0e3d787b114513c06442884a9bf337e42e94ef5863a04a40b381be8d6b013c09781290d6a17da6dcc12f025205740df86b51095347e3368d1e8d631e6417987e483cb2fec06d8db90bfa189431386230d6207941e04eef8e020d0c4014301859e0c021b7c36f19ad3b9e201884c8c8f1e143234ee5a11e1ff276ece19109a1e845144edb80fa01ec034814d0a3e2be4182877b05752be63ed87cd05750f3e1e883cf00d12a9e308860d028214640344aa395f22a9c1a48aa295f30d841a78af89db3013427f428d851a0042768c6fd0dea1c642614ebf8f62213275bc7d90d753a0e1e483c700d13926204820510aa0ce41b98dee9c870a9c72146fb85461bea71dc2850739383e3cb8799001d38367068acb0e122e5a706c7010e1e2b326fdcb9f0e1e2b524fbcb910c322e0a02cc05913ed278e02c89e280030164000466f80b219ba3bec0590ef91dd602c87748ddb0164376469180b21a42317c0590c5d004602c8010801f0164007401380b2004a6fcc0591de914b602c852c89af016426b423d80b208f2616c0591859013602c804c809301640244c2580b23092034c05900d1043e02c810e9beb2e7c3f68bba9be701641ce839f051205040344df186160c3c36581570a6e22ba6f3c70103ca1b24153830a9bcb1c7c3ce8ddb896e1bda6eac05900de003c0098011007e1bda6e8c79b18fa1bcc25b80709b9b1c043634dcb80b218ec31c80689b8f0cc408c83389b870ad40ff4dbb80b2004c7b94db180b219fc3408dfa9b57134c45649ff909a1ef419c48e195fe08345c541a780b227fa082c59f0d2e3dc40a98105034e02d446388e09b071a547d18d829b530164391850109fa17d40264da58b96174c2f180f89b3701640098f7491ab016419a86f911aa1bd26cbc56d1b271854628860d1b23058c5394d7f976a21945c7492190ce2cda47fc1931d050a7e19f820d0e0a078c3658981131230bc5f188ff18ea1b8c3728323064e01fc124830b061e156c0bd829f083a055c45b89208c7f005c00a849300ce07fa31ec0590c7a18fc0344d678c72184a6b1c3e9108135663298df09aa3209c5df8821170d209e40e8827170935365db8d4b903a2ee26a2c7590ea60b641494d3580b200440078013128d34ce1ef8d31869237b2696c2d70525243e4878bba9a53083438586e480530e0443d80289a4f15a423085229a4b18dc3084d218032147414a4d1f80b2146403486370276184268cc7250de9345e07a83389a2301e403e84c3002e03ea687c7b110a929ce0c48a729a0f1c5437a4cef8e1a11d426a4ced82820e8a675c2890ea932061dc8c8090631cd44184c69817a03a40964bf78326062c30843b997ee2bba0f3c20d0422079a0aac9b9113a26bc64883b902aa20d25fcc1b90d7d2fde5798bf70f2a2a325fbcaf317f210345fb4bf995e631a45fc8f7a98d3102c5fb4bf995e631a45748a8d0eda1d4c28f8bf898d32bcc4e486c30ff2016440f8aed10422b9428f8bdf0c7618ba55dc9c915e2215c6348af515e6219c4328add15de2b9c55d840308023dec33a8cdf8f42212a55dcc6915ea215c4278abb1099331e20184011ef531a64e48af110b22bca5e9c18f014127263f88af318d22bb44e48aef13c22f4a61fc5611f012fa6072807295330dc451349c98fe227245774a278322064c19949c993921fc46348aed15e61e545e949c98fe22bcc4e48bd293cf016435381b7047a1f9a4e4c7f118d22bb45798be910da21340c98cdf15be33ac3ae87710ede331c57189e713923dec70c8bf693931fc454c8ae715e62b7443487ef15c21cc44368c3f0c9601f433f8e99144e0bfc4e289c91cce25f45508faf0d2d279e02c8731032621b454c87f118d22bb43f787ed07f210047bd856f0aca3a6424d843505fa006440d84930bea279a675c1930fe231a457687530eaa15ac16b8f7a99bf1fc45f4886d109a33245758193187e192c6348aed0fde2b843f68ae91b462b8c3418f7b05ae1d543ae8d0099931c7461d4cc78fe22bcc33d8bf8998717840fc4cad843e09ca653c0f3028a0282640cbd315e52a4e23a8a9298df08b437a4c698fe2207c5794c3f8fe22bcc3f78ae10c4a2a645734c3b83261bd4379856f00e130e625087851361300e02c85210a3205040a4806913ee01d254cc7f115e62a6457a866b17f320845724bf790462b6a5f4c7f115dd2f9611481d097a7207457a4abb8ae619dc3d18f7a953b14842614a998fe220745794a9580b21cc42c785ef1eca1adc1c18381009a3ff4282845d19e92a4e38189b095231cc42f784fc951b207c5764a898a7e1492542c64d0d2929de19e8d5894d7) (q (ReplayFast.packedGroup 6 0x1fdc7bd50e19b1e117c03b50df94d62b6a61ccb9d175e2eec5a68b73174e1d7c61c50dd961a0d0c57a50db97422efc5bb8b511d8e2eac25089b0a1b319e4009800f0bd1435e25d803ea1ab138c869c45d0985434604f80faa0eb216483a50cf97621e145d450cd966e21a45c750cb89e2150c2c850c9969242368468ba2a18f17a432e50a58e4a4292862c8591355430e0098fc8a183307c76050bf90ce1ff285ecf351e412f2e5e58b09067a2ce25e5cbc31795246648c8caf0ffe0c945844a438c26004c0078a430925428604e90a0905b3b54592882d176142ee5d08b6516a22efc5d58ec71a562e5232dcb2515e62cec32d8ad4a17313c42a18494a15f150c3f3448d89c61174248426984d22fdc0089099091940fe59883b515d123de5d08af5161a2b5c5d58b3d1d8e0cfc1da8a1e891b12341348bf70022102c841448d84d22fdc00882d700e2123436a81d08e332ed45db88591771123684c9085213209a420a82d105ae0b6c16f8079091a006400a83dd08ca1bfc6c790150c1a052c850815d108e19ac33d80650202123c27a84f709e204ac3f387f70fde32040e88d7f207e074c65b86cb1daa3e32246c269003223dc85786d5216642dc00881470326183c6c78519052212343aa87190e561eea85bc2db216b0a2c0e850b38816103400850af91ee09a41ea90af0c193af675e8bb6a15f064c008840b215542b655187fea157281c8414ec3977e2e8476190a8a107417c84150a995ae340c59e48f78da223da84dce6310522c9284cc2df05ae1d52847cad7177a2bd41ac8ad717562ef47c58b0c91ef006424983d500ca23da842ce632107421c5df507b90fe1f9a83bd085177923de47b8edb8326062c30748f7802a3b6a20ac411081e0042134c46504d241ec84c909b09ea138c278848b082a147c3a98f750c19105603d807d0832105400a86ff11ee052c850815d0fee1fbc64090830cf219a483b5083802a172c35c9077a10641dc842908f043a0db474680fb0669423e36b8b25157a2c6c8478b1ea143057c0a5509b8da2426a84ecf691641422e83b8bbd21162efa84dc07b04d2006400a848f00ca052c47b4cd996ee2eac66c8b50a13341ec13484650cfe2f7c30685110ada426424587f70fde0ee4425909b1daa2eda84dc8570dfe1cd476a8bbb173e354c56a509980321b44247507b8da241ea849c12f0262059406648e191c22b22846cd0d16dd422e4328b94a08b41145ac507b84d201ec1ea80150032124c0328edb8296184a134c6d120f61fbc1344acd8d963b0457681e3159d09a683d8edb0ad6281c37f846504d22b34334908aa11328d43ff5087903a421a83bc85f20ee2eea42fc85910be2e4a76dc26920f623dc1cb8acd02820e6c00c80150dfe1834288851f0ac2123c03484f50e6a423435b885710fe3b6c0f89089177a2b5c5d98bbf17422bd4847c75f0c894236232908ba112420a487c901121d422682f9087904a2ec2842c825175d420e5de8bbf172a21943fe8ec3983e3b0a566c8f7028201f403d80190dfe102433f87a117ba14442b48561091e13d427b871f0e6a172c11a8acd210321cc35b4acd802a10240808019091e0fe41cd83dd08ca06fc3fb85b307720744425832d03a6215c81f8acd196e1b2c5ce8acb160228d47c5507b84d2006483d87310e52124283dc6d120f541fe77c8804a0fb2ef45df8b65172a2194829507b84d2006423286ff09260f5424880670a861c7c39a907aa0f341e457a5073a0e62efa83dca0700fa184c306839b0cd219fc2b9907b03a2074c83e905f17762e7c5c9885f1c1141f65ca8bbd177e2e844328e08a0f708d41f98d5e959b2e9c5668d53172d41e65de8ad71aa62e8283bc85b172141d65d78ec11739357e17f8d5ea0e72e545de8ad717423b1c57a88650c890a7e5cf8a57152e2ea456a8b0b053e2bca834cbbf16ea194c5c95049a0922daa832cbb916e2194c5c75061969212845b74f0d9e1a2e9282fc81d20af207c5d95055972a3cfc5b250538c4a319a827cb730ca62e42134c2691a99412e3128b8ea093194c5c450458c4a2e22134c2690fda09a43f7867f07aa1832134c6d104d1410e1aa8f8a84d309a41cb88f684d309a433f860d0ada212a6bfcd7f176d40fe48b89af0ffa2c245598e8f16e509a633f83f9081201ec00c8015110a183428885690ac20f5424788f70bce172c3fb85b309ee0e6c0a086b9020201a40dd812f071209a413182baa07b207c5d6503b8da2124a81cc14102d60e8a81bcf7f206b2074482503380d2146431750318eaa1dbc11e902f834e33b2816c18f03120e92813c2db082d40960c4809f0201407643f8bf898af1c043718c570ffd32f61ad8cbca033082c3c486e29eff00447bf501785e20fec2284c4385fa1c8413a4a0b841a26d460c86e30ab626b45f18a0b064e0c8c73b84a902f6310a80ac8f71b1e184a5f7cbef0619403e3cb8799145124064808b3910ba2ef2806c47d0a02400629d8462995b07b46564ffb98ae200a642c58f19093fd63d288549fbb1bcc37e871b045d3f6607985d29faf07cc18e4471834606942384fd587aa14027e9c6850d0601ba7e8c87510993f2e0c683a511fe0ab414a4427845a0ce421385c91dbd3f26007801a9f8f175c4854fc584420ce27dec40f0822004a7dcc221066d3ed6178826c9bf3) (ReplayFast.packedGroup 6 0x461c7fa5185905a24643a0873b09c609a48c2909d230f3a54013868110860ba43aa82d50119461641689190e7609a47fa909ca2ab3a5467a849307aa019c3ac8f97051a3512868d15504420cc419c837321a1460e3d882230df9460642a917f0c19442675e846507aa18343358d7f176a44243fe89af196e2edc3639044a2ff15b46c7517d851a1d528a9c2870eb1246648c91009abf3e5c28c807922f218440c8866d0142454c6af5179827605148a98068a2eb0bbc17051019ed2371e7318b249a7f307c7bb492d925a241251cc60d22ea184a160cfab05821cfa48cd14b123124b60078d9b1a6a36ec7bd896722023f0a48cc82d0f2a09a47e88dc704d220b48bc917d09ea138c89384f122b61cd427b879508ca1bfc89491570ea6276c1ea86810c161fdc2d983d30712246452281711d9e40cc0508f3b12fe45fc4e649198712065c0e0812f01a228e45918ad316122ce457883df068a34fc48c892c947328d484489af135a32dc65f8be314722c6c55e90df1eee2c7251cca53064a0f7c5988abf14722b728a9cf3b00e5371e134882d22f245f427a84f122b61cd45ef879503aa276c42686811d6a1d541ea860b0fee16cc1e98dc720663cec141842d22a5371e0318171057e371c0e0517f9296259c4a383ad1f8626aa8bec82d0f2a3eac3a9517b96ea2ea46868b4ea2f31c7c0138fab1d6945de19983310076089c5145175831a42828b9c79f05ea41ea8b8c22d067145be5e18bcb15b10fbe59283ef161545b65d9881f177d3ba65808ee90d8d45ae2ea8cb8a2d3051400751679f56123c8b2c5490c19458e59283e3167545860f18af2a2bf0bd43f350e98cfe1a04874515d801e052a8adc66b10e61adc8acc63319e9455e5928bbb15aa2c2c59d834d07be43fa8aac06f22a728a419c5151973a2d648228c66a29b2d740368b8ca24b3b0460689b510461ff45914edb894238925e6cb9f169e2ea45dd8b7509422a8c7124a6787be2cc23c2ca6715cd09a6368826889372e943c28bac84d309a42d6849a8b2f192c30a449b893644945e68edb08be165c1348549092a1cc439b914d2105453e3348574a29b006420583f922860c1430a816307360e5c03482bb0fe207f28a5c5490b5a124a89cc7290e62123a2cbc6d10b2d3a8e16b82d1057506be20281ae8b2f126c8928bcd1db6117422f82690a9244e48a5863308fe165c39c914d1a992f3622f875921322f341cd861503263a8a8a6c40b002619fc3d78574a297126c13491390c2e119484186ff07f245268839144a28f40f45db51459d7a261c3638c6aa287102c33f8012a27344e42d68268a2832c041a18ae8a2770a243ac51398936449422f845d217244e489d861507362fb4841513f953e44f442c895592aa2d8a89ec95516c944ee24d912508be117485c91390326420c84c8bcd0f2e004a89cc40b081a004c33f87a10ae9449613485ad224944de3968735091d3b6e0c98edaa26b2e8c5678f8b160944ce40e8f7ea1b3004486c51318cf6449c612884aa25344a45c98bbb10d62cea897cb7515e62c2c896ce8f156944ae33f87ab1d21378e75e8bb70ffe207c4d78de3173144a68948b3910d22e42894c86510ce2cba893c67b0b95449613491238da233d2890d09905121d543ac851f0f75447e63389d0a23b063c5145109a2122ed224dc6d10935446e30287530ae61eea424c60510921d4a88cc8231645445e1a68f8a89bb005c29084dca22b2e545b28af5167a408c55b51138c6e01a2888c85915ea2b5c5b2835912a9443e6338b12a21b074403a510b94f22eda884cc6716bd2fe643b8bf89a172d7c5588d0b15dd441e5da892192422eda751c5730025126e41682691d46181487b81930b5a33d400c849b00253a8e13485ad1d4544167048b9e9d430a1c7508010a2030ebc1d68adc86bb3be41ae8b38a1ff2c2c5d48bbb1f162b527c1c8231635217616f8f8290b7216c5c988631675216e42e885b165d43a64828db12023004c008800f1fbe268c4b388650ebe317c3634edb80f6062c6c7861498d72d646338b9c930f261c6068c6b136a1ff42ce8b609d470f5467a801709bb18540b1818b029509a6368901121fe2fdc26e91011db643d487482691d4611fc87cd0a313513a8e7d58ea2a02343fc5fb84dd22023b6c87a90e904d21194424867f0cd62f343a98fab2022241487c8966a2032fdc26e90e904d23a046079101135201d403b9034a20309a487484dd181e2a9c1449100a2070d243ff51019d0240a43aa50ff89ba43a41ea8ea38eb20e6c3094a438e621c8c3dd44dd8da2137236bcea3001d137676d826921d22fdc87f86d709ba126c00746d78c1a147c69a86d71efd137613490e914862fdc87f910108fe1372880cfab0c26052c0318d44a1ff3b6c8748bf717be43f669a90fb90462412808d011135543e60098fdf001e1bfc4328e0900361cd44a581e321c53b6e84c90e894870f5476d90f71486126c3064a4387aa290a87bc2df0ea5438660790e10c1943d6007856b1a9d43ce5d88b0b1752316456a50f18ba6172c2f281a08c8f21645d88b751752191c5a750c5a11619a47bf8013001e431448249dd8f72023200fc01f13b943be7b48b26a1db01f420950e9905a09a480a814921c22fdc8749082a1d7220c3f38738a1d3102c5ee90e7802643967768904a1c7)))) (q (q (ReplayFast.packedGroup 6 0x28286dc6810292108487a4de389ee42ac48c82690c1a1844553853d0a3e0a246f19137073a0a240a38c0f056a44340a389f31e65378e368848d09ee246455382890c22051c306851f215609a423286ff073a303c1e382b51a7e1a4477080109a7f26ac4bf896712d6252c83f81e31a7d30e63ca88548c8f436c3238c38904b086c17044f7a1062094368891904d247240a384f722b6378c874867f10ae3864008515b8e6a3eac5ee80110f460a2c10d82f305c143a627b8919104a1b44855848d04d21bfc39f84f509e2378c8ad91c902820e4423290e90f460a2c1ce83a722be0f6c17782e1044e0a7c90bc81f2349457e3d1887522bd378e134918089ef246441286d1215609a437f873b0e7213dc6f1519da33a2dca6f1d1c9028e460433f8011043619ac0a084651afe4424243806903d60bac136833b1bc648565d79213903e2eea412c91921c23cac6a789a3242620944d4521392321b448708f2b1a9e01d423286ff0cd643a2908c60d0c2214f40a08068a40f353c00d50ab923209a48558e95003a1b44160920705220044907c14707490b0638f87210581481e85586d112320074903801b0292353c87a83d5032216cc0505207981e006a855c6d11232481c38f916704d242ac841520d9c121b1c3af9160a34b2ebc5cc8aed159e2c140f1823e91f32dcc5788ad3169a3dac55981e3067e010c06d88f8a1571c7c7d58d4f08ca1bfc8558bdd0f3619ec86a91a521d1481e48c8269202a051c0a492072105482e2b785730df9481e8c0867b0cfe435400d80110f62469a902d0b5045200428f7c28503a1461e427884d0cfe3b843db4d53935625fc4b38d531295095612a82e0a2c3458456a4e7d90ae39f46bf49f980ea01dc03989dc93eb27d44fc4e9d90fe3a72891c291074912363fb9123091a13d43688490a15719ac4ed448d8fe2123277ac62516b912363688491123247bc6a78ef50e3e1234855801aa0a720745cf448d8da2124477a871f091a09a437f918722113bd648c91ef1a9e119437f920520a6281c77a9082a29b2ebc59a8acf06be45328dfc011216a3b8416787e6a24f004411390b49deb1b44134891923de1bfc2328d4f240a12449039053140e13dc2468bdd237e449c008828b073a0f14894860d2412074c77a5209a2a21b2c704898716c22eec3128b909deb0f14894864b002242d4113810106320c4c77a920920df207c5dd8b0b16ea1ff48378ab4a41344a45d78aa3229945468a88b9ea0a726ac03a89bd00ee01cc4dd886520a5481e368891923de353c37f801b140e44248415205923247bc6a786d1240a42e484092072102420a761c90f1d862ef2903ca0721f1481648c91ef0c1e1b4424690b91a9e1cec902801b140e07b4321914f240d183e0a3866d0c1d481e85a821b1e894816335860ca16b42d40085203935242d47bf50818cd64202900c795206547fe3a991a30f7547be36883d49d7301f475c491992321fbc8f751fd845a0cc28f7c9190da2124439891eea3f72ae46db8ad8a3df47bc84e4dd3a346247c6e951f98e2e1c8c8fbc7ef092147be48c87ef04d2246423286ff0da21244398873723de47d63f891f51636437c6fb8b12a3eb2d7c4118b9f15aa2bcc8f9c1e31bed43368668bb6a3e3452c5ad51aba3562dd28f7d1ed20972d7c8258bb6a297452c5d451ed90de39f248cc6d1123138761068e1ca3d703ac51451e998ce2d8a8f3c6670c1947960bd8bd0a3c71f7422841138662044c19c51e197622e3479f8b5ca29b45345d851df80de28a419b4f4b9e962c9a8eecb251632189458951d983224762827d04f1779476e0c485d2a3b3062430751d78cda18448bc81810f821f0c35e491f8a3e247a8eac2ed0575474e146910ca3a30a340e851cf807600f4006488f8a3e223a8e6caf506aa2cf28e5c51f0cd21832886c7550f7a44343dd51c98c22184c33f8d8ea38f01241c5826ca38b2dbc6c28aaea38704ec03451c190462c528dfc68104d2276a8dec00f027e46128ddc79510a136ae6d58bd09d0f058474351b9894226d460c8d28a36f0e2409451b5894234a2829cdbb00223f7c482905313a146ce1138338a3632194482425b82d6096a8c4c755231246be031813f00ea0a4a8d6ca81150546ae5b4862516a546a6225844f06fe391a0acc00902b2319a8d3c08d234b3b7c2984c37986e1ffa04dc09b007546762fe8ab2a29718945c54919923220b48a5919d2139468e3a982d90eb1468616a86fca33b45643358bdf22ce183430884f509e2146435c818102ba46268ae9185a32601a28a5c919229642728aac283233a01d28a5d189123220b48c291550e7213c427184f709ea09a489591270d02452c8d085b30fee3d148c986810f5a45f43a98755109a01d40ff860b057e0b3444280a104da33e41bf8ecea343124c1ea80650c261d4c3d6915ca33f1eb477b519d843607428cdcb0115d20d0c1865199a2fa01d26a1cb6315e6350c55a5189a31244028cbc1eb03a14656196812f06fe06fa8c4c9910b5a46228c9c7ad23230a0c3aa5189905a46148aa89190e72138c278912b1322121c6bf82690dfe183430888550f061eb43a8918902760514034807303d6463e0e88203176a46363fe918b936a30643718ba4a3131b5c79951558e4e3a548aa8fab091e459c3a98d6700ca1ea40c6915ca30f) (q (ReplayFast.packedGroup 6 0x25527dfd15b130e2b346354ec3a076098c2a486d1092a1cd41ea88f9132218dc034913b0c2e119437f890f22e63b0a7a5cb39076a2bc2764cec91e951aae02791b68d5318dc35586a91f7e01a28e9d15b221f208c887511f9b76004488f51c996e63be45b98a7b147a27f45a98ae316561ffc3b489aea38b2ebc6338b5ca30f0ac4170515196ea2d3c50a8ba8a2731e8442887d90ae9446e8088dbaa19700fc01d85d0a0df07f46f1c2fb1d060aea60ac7170e461252394c7290e621252533c2ad0eb123e613186070a9209a453388f90cce19ec6f1909d182a19225e6ce83074123e65e6826911f247b453382630c0e152430b84650dfe378c324816f0da2125439b839f23e92f3653388f904c6152413486d1179a3ae46f18493092a192400c872300c6446c14a84a32139378e3f788f8979b1b44131860522b241bc8994a6791f2098c2a487290e6244e248cc67f0d023afc00948f9a076119437f91c511f2378c53348f984c6152481d91c50c9205bc8c389190c0e185c13484650dfe420c33f868121962f34009915f0da2125439a915b22a20e7c47c51c5a30e19ac84151879232098c30284650dfe223c8d19133002640ec8c3513da27a2ef28c3c6810c2e422c83e9173903a456e8f48bbaa07716b4131491984c609a448c8549207645363038fe91b950b1e14283a484c70b1c22f82630c1944e63f78494a26f19e433e8012a26719a4336801284c70b1c22f82630922451a892c8071d7d3bd677a8b8ca21b2d7c5b88b0721d317f455850bf873a0b342254263858e117c85f82630e621ca400b90e9092a44260328ec50c25216e42d8bbf172a21a459e50bf84c60b1c22f84911f2e42fc84150e98fde098a85fc67f21c2004a837d1a32105098e163845f04c61832714c85910062bcc5cf91611c513ade75b86b89c770e3c1994a67a1d22ed247cd1252299191e5338b1a84c70b1c131845f092220b2278c295090b0b5416c86fc85d72b840f18ac284c70b1c22f84910c2605047cb801904d20bac42b8de3179a422c48790c505ea098c8b985430d4e3a0c2274263890a2f348458667003243146f1890f05ea215c32584650dfe098c85c87e70f0613c423e864689e3378c8628857121e0bd427882690dab3a0c1ce4263890a00645e690c51bc6243c17a885704d211fc241873f00d23a0c47c8263089512165e680190daa121447c8068979b378c33f866b002644a4865915e91f3243c8628e83217d0bae163845f09223e5c22e86ff221a19fc00986d105d6442423f87390633460c3a042eb858e117c30981410922443433d866b1f2e19fc00990cb0da2192c22e826908ca1bfc8af87a3200a0bac38f8721009e1bf410182d5045a409447c85f7073a1fe418c812b20de453247cc71f0e42013c23286ff0b32120c1ce83a7034e46941c485b30b5204cc1ae88f90ffa26bc4d68cb717c648345b58b011a8e2aaa175d15f0da2192c23286ff05d648240e98bcd08fa38ec5dd87fd218326b444d917a9c7745448608baf174e2d345b08e3b172143063fe90c121192f36034828105de0aec0d387f885d71b448af90050f46192c23286ff08fe120c39f806905d60a04170820304be09841109215204a1ff42d98129135e26b45e68cb711363ba440f91c4a21b0b1c22f8491210543e61e390bea1d32d7c8258c66a17f0a048ea50af84420b82846cbb116922cd48468d8b217d38ee3af8d2a9abf0a0412a82ba957f0d241a68abe91f323e4584491f85520e7227bc281073913c614082d9215e01a2248cf97123e468c009448d95de2dc45af904b160e2fec55842c789e20b1c30686d121d10b1e48c84f7058e3cac7cb84f1091a09a46af8e3b0cfe004487086d123f2201c8c387ef056a124439b8200a1c321b470c4e3b858e420a6afcf2b1a9e26c64d1881f137913de16384f1123209a427b90e11c76484227bc4651e56353c7cb90830cfe19ec27b89d9002113de4d189bd13aa006c37f87290e621c744368967133225ac426875f09421e0c4d842c789e2246413482c709ee303c3068611154e051c15a8d5f100e213a6afc53d2272147c48c8d5f240a474a6afc53d2272006a27bc4f704d224646af92070da213c4874c7ef07a913de27887290e6247da163c91904d20b1c8ad860c858f13dc13489191caa0b1c90344f784d2246472a84f6a15721b460044f789e21ca448c87311f56353c4de807700ea3e5c89c806700ca44ca278c26909e213dc69f4de38e3219ac6bf4d3f9cfa1c6227bc4f109ee24641348d3f1bc62a9c1e38c39121d378e134891909ee13c469f910d0a7a3a0c487866b225134fe72a8d3f181e26ac4de8859187226a269fce55058e353c7cb89ab137a01d443290c50cd626ea278c4f7123209a46f184f121d213c4134891909ee378c6af920704d224641638de289e3246427b90f909e244dc29e910c89e343e4134891909ee378c6af86d12156123437f873f09e234fa6afca070c16448a69fc465221a14f46af879521b61d5469f8289079201a26afd10d0c160e94144828f0ea201a41e4816b1a7e357c87a50f989ee24641348e5521f144ce9009132a1f3378c27b891904d243e43ca82c70ea543e687c915b8a7a37ca874d10d0a7a44343059123074a0a24147806902d6006c87490f4a1f3353c87c510d8c260e643ac50e98322) (ReplayFast.packedGroup 6 0x1dd28dfc0e700754546061831ca26b174c27585cc95f7058c30a499390462eda367cadf06862bea085c10b0d9e43ba48ec823164d1b3e085909a87df2b545d48c1516160fbc4c9834d041a2474191410b8d9e042a7b5c3c71b770abc1ce4d299102114a5eac62517292cfe6e5861094b32cfc5a747c3881a1024205800f22a11b4e2928d4e8d6b1cac396810b0d861bfc3e187f30da61fd435a83dd081610241fc840d046a475489a8dbb0cfe2f540e846b584c61bfc4ed867f0d021ad452c8011216a38641458e5f10ea0e945a1c14107b5296633f867b09921a048df8a5910ea386487a90e694b30e9c335867b0cfe192c1ed8065028205ac0b383a50c260a5429282d5002e296419c80d1242a2d0c8948e58968744a45ba91ab239129663258a590d563dac512d1290ffa42345128b431a5146fe1ce839f052a05248cec60b1363118c03a46b58cd619ec33f84c90d02192c0338fe90b220524732860b08c626c414281d1211e449c8df839d04060e2452c86b5074e47cc7b5caf1161246747b551f3a2521ff484689b5183228943728b43903e46da59fcb3f0c4a2d0a8ead0f5181d36ee81d8013120a244c0868dbb1b3628a406b8999007e31444339103237227528e9c7a305ea0b828a8c3dd08160fe42069134a07740ec5ee5135922604346dd8d9b120a035c1a691508f871cb408587f30da61fd43e1908523aa215c43a8ea923a60f742048c8111322f2c62c881f226947568428e1923d2475475483f913b6181c34083a500220a528ead1e9210a474c1ee840907f21034859912923a947a633f8cdea3ab386414a8e0707460b043038cdf0025474e1cf860713b51f0e0338a7d0cd621cc4ed884b1c320f7420483f9081a1f0c3d091bf1bba24146dd801301ae219c16051b7969e12845ba4d29936a306440f8ba915aa2d3c6948b0aa2e71e843f3515190ce3e2a8a4c407080a00428a2c3a505c2051c008410b8216353289fc52108c61d4c2b891fea27b281c14881d10a3e1d5416e87ba9d8705247618c0ea27312c423145158c2218340a0851500d1446e0a48c0f1fd20e7c30a8dcb210a05bc889c53f0c9144460a390f39fd2349284ad08509f1423e1e38e5f23dd3496000839e89f31af427c86ba944b28945d44bd997b201da085c6ff0e5a1cac8418eff20ee042c7bf8bab177a2d44692864b0cda19f48458dc116ed34963fa8eff20ee3dfc0a38d2520d618441cf8fe902de40ca692c3dd080e0fdc487908e82172aec08590830e561bfc3258d250cda19f48458d898ffa26b444d881d22f5349677f90772069042e0858abb903a2eea373c16f07451a4e0078dba82171fd408544679d0226f2085d08320ee3bfc395872d08ce422c487885915762ea456a8b4f120a0d640a383f7036231dc0ca80d11b12042c4d680ed113637ac5ba4467a10641dc77f872b0e5a1bfc69287fd135e26d44d68c651832226c3f990f302e6051c30886150c2e148440e8a1d152e2ea456a8b4f15e62dd45b1915b0942167c7728f6708ce028c8bd909501a21a4c05090690dce26f468f87831e7543ce4d6889b021a0044009800f1e9a266468686531fbe43cc3c187550512443e8428aa6a1e726d460c881d22a139a684c8e68a10b18d48894d258fe61cac39690851dfe349483b83dd103a24141fb84071131421677f9077020e051c30a81f90b96174c0768600a0ef4264821507583f2174a692d043020e051c8358d251fd240ca821c799127d041e0098a29020d40ee28d80769f7f146c0094a7d80ce29f2761c6150a7e069c685c39f07460b5c14a410b90b22d8c5d48ad5169e2ad41ac8043197a02c40854c1590b243ca2efc5df12ab06e475b48f99f7601a244ccba915aa2eec59d8b0b20862bca368c2b507b50b064e1896b1356445c4a542698c2a05241428281007e12ec394426384c6152427a82690b5a3052134c26909ea23e41608ff510aa45fc3d7884f13b6343c13186170da222642d686ff08ca215c68548998a92119437f8ddd0e52456430a814722362412394c013028e1852160c4f50da21ca484282c121391ca613185ad0da2098c2a484f511f2185c23286ff07aa125438f87191322456c31b80692276417a27ad03b0da223e413484f50e5247b44c84729913240ec13185490da213d43948493002e0f5447c89910c2a18dc0a5807b23fe421244cd03b04c6152436884f50e520f5447c89910c6e01a489d914689eb40ec36882630a92124c00b849509ea42e41ea88f90c2e119437f89910c2a18dc44c89550296060435f885710e6342e8ad910f1769255613482630a9240ec368849311f2264433988990c6e01a41ea8615092a13d485c861708ca1bfc0a3913b12aa1cec8a488771d062fe417b844b06f2342c90a4c59903e2eba4aad13910e6214c009489984c6152481d86d1092623e44c8863707aa185400b849509ea42e430b84651132052c03d81810d7e255475a91fe92ab1bfc42b91d320ed2266131854920761b4447c89910c6e01a41ea861708ca1bfc89d88990e32451244cc2630a9240ec36883d511f2264431b80692276125427a90b90c2e09a423286ff0e6a3b0c741901d05f621fc225833b227a25541b28fbf227e2e9c5698bbb175e2c2462c889920e93efe8ad898718d63b048e249559f7e25545b08ad3173a47cc5784955a222))) (q (q (ReplayFast.packedGroup 6 0x80c10e916f18ad265e83b801091f3443c45dc3cb05f20a240f982ba914b050430848a1919e196634a88ad0aa6253c32c483f8b36360a018c031157520ee0a38fe9167d20e63488faf13551dae0a4911b19360e9433e828f001d1a665038e550a323a0a32fc057115a25445e8857d1af119665e8857d033a1a62018c10b0062414a1e0cdcb154d0c3e29091388417307c27a415795b6191455e4031840e420c01886ff0416106c414881d143a2a5c56a87f715e645841ac86450ffe26bc65b8cbf1eee379c187830b0a6e055c1e046579d0637ca105c743103a287454b8ad516761fdc57991610415176e3b785190b16121c31c854e810f0214043842887db33ac6e540318062081a126c00f1b35082e322835f1a0626bc65b8cbf0616134c7bb83b30a6e3c82053c5530dc1017628c858b0a9d00c6085905301ea00c437f805d014e373c8d640a79c9a029c02e810b21061cfc37f909b103a2fc43fe8b3b135e32dc63284f51df6082c1a6835916162bcc1f983c51caa0e7c1ce8149028e0a3c5ec8904841726d460c89af197e32dc52b8a1d0e86133412683c50416019c3b785190b16153c503861703f6368463380a308de0c741b28b0b049f282c6ab424d943a2bcc8b08eb31bce1daa105c24d14260f747c58b0a814f0174018810b21061cfc37f8d03135e26dc65b897d09ea46b47268d03136a30641058f47135e32dc66e89b712fa31941af841b0e86133440e8bf11f6e2bcc4678efb014e0fb441d8f610dc21dbc28c858b0a9e185c34a85531cad029e4d689cb105226e444e8841114a1e2c79b405d8216420c39f858f021201741af8359014e19b433483e2814f34144da8c19103a163c0848b3b0f8a2bca02ed08302161cfc2c781090dfe01743368669049e029c1f144a9847a23e2126c3cf049a2f6a1f1d09b103a2cec482887f1d060a863cc82f507ea279c227424f903a2a5a053ce4d08361ffc4da8c191e8e26bc65b8cdd0e86426c40e8fb7120a2bcc14781a71ec20e747c584051615017608586ff0ffe26e444e89b5193e420c39f8031014e017472686ff0ffe26d460c8f47135e32dc66e858f0212207459d87c51f762bcc3c18df0849b0e740a09210814f163c08486ff049a299202ece4d08361bfc3ff89b518323d1c4d78cb719ba163c084874300ba11ac12788a480bb1bfc3ff89ad139620a420d89b51832082c7a389af196e33744dc889d113631942c781090e8620747db8af31ec221047c5878b1616029c5ba8a690b7a416c02e88ad084a05d45e8424f9ec23edc5794249936e25f44d78cb7034a361c34e852f1b9900c60188207903a2ea2084c76f04c647fa018c03101eb207456a40a78b1e176c65c80f7201e03d43b887cd23f100c637f87fd07c642f4325810b21061cfc018834d06c620748348b0b1e3a2ad2029c57d0d3900c637f89b51832082c7a389af196e33744db8cb3193e32fc6328743099a197c40e8a9716c62cec5c986570cb2081c45b805300aa12ac0f082a111421b2c127824908de00c4101820d132e01845858af3014e0d942cf83350d1e034408440f58b96173425a84b101ea45f48654207936a30641058f47135e32dc66e8c650ca6195c32c84a9040e22ea32fc6ff136a30641058f47135e32dc66e89b9113a327c63284cd103a2a5c5b18b930cae20fc41c88a51f5a12a21f1c6ff0ffa042c39f858f217a192c84186ff135e26d44dc8cb7193e306444e84f51b7a47fc1f1881d04161f1459d8f6106be197a3e2c6ff10fe0f3c7dd87830f8a1e5c3cc8db7120a2c2c0d88d608417082c3c686e29ec30f748b18661834e37ca32fc9b518323d1c4d78cb719ba26e444e8c65114a3d845ba865f0cc13d8632585db0b96125c41c86e08cc32d8c5ba8a690cc2416c45c48a5937222744d78cb7114929a65b1847722b6297e29c86c687c7163c126835f06c629c47b08a5e849b021c04186ff049a083453483e314e221fc1b283cf1f761f143cb8f7287c7021c04283e308513eee2c7887f212a1dc47dd509580d206dc84a4a13879e0fcc509839d24230a2403451ff8ede146431a854e87c7021c04283dd07c610ac53683a7073a39541cf82890292421474089329b7b1bfc4da8c191e8e26bc65b8cdd193e32fc325874314ca20745798b6322c20d646f88fb70c8a01fc36587830f162cec29b8dbd132e19845ba4f47806e00d43724a6594ca0d647a350bd8216414a7b0c5f1203924ee28c854e840f24ec1034dbd90fe163c2ed91ff0d6e1dc484244f58dfe11946de84f49e6f22b402e8f3717a128ae15580ac914b390c255483f86be196432b883f07d63eb425488bb0956078415082a7114a093c5158030895319647b04207800a081c25486e4933711dc3b286c68ed70d643b5899b116602cc1874df183c60d643ff89af196e1b2c23789b5183232fc3228fad1bce37c27dbc1e306b21ffc4d78cb70d96191429b89b51832327c03f89b9113a32fc7db878b132e0fb472190bc932f0d6445b89971bce1daa7dbc1e306b21ffc4d78cb70d9611bc4da8c19197e19147d684d31be337c47db830ea41306040ae81baa40f015c451893908f1277e31989dea3ff21fc2c785db0cce3eec8fcd0850d6d37f60f18dfca3ef12c401f4f739ee6112a8a8c33b22a22a7a8fac7ff215a0cec8a851f38cda18428e4c61502c6) (ReplayFast.packedGroup 6 0x3edc23389a90a3e33922efc1470bbe2cfc350c2890745177e0a3839f0746063c14889a9014218540b6911288cf3edc7bf89a9051e381a21dc637210a08f421d82890f2e1e647bf8147074510ee1448dbd1e76381c4d443e38d96318c0ef420b99da05040b0c2d7073d00c60188aba811326147594031811200c442c88570216422c4878ba9173e082c39f83e302c2420c3368669120a199c5ba864b169e0bf431986ff02121e641e789e715e610ec55a85eb06fe1b0422887cf213110ee2508cbd087626b4228901717c60f747478b0a82c30f8c018890f10b2422c42b808902162e7c1058b4f0c662ea437f8161219e1fdc57984db16ea285460c89b5197a2ad42f5895482c3042463b8e83079e05841ec823d1ee50f8e018890f10b2422c42b808902162e7c1058b4f0e7e0bf45d486ff1e3a2ad41f1864b0cce19a43368b75120a128421d844b07ea426a21dc33b06da200c58589ad11363baa1f1c03110b2243c42b908b021602245cf820b0e7e0bf478e8ab5169e2ea437f83e3219e1fdc5798cbd136a306450a84db16e90f8e42c863321360bf46078467154d082e31986ff0e6a277c2c785e715aa192c33386c116ea06e455a8363100626bc4d68cb712be13d424b86a303723b62044c089210506de37f844f08961a8c0dc833b009a200c10584fe811300c4044908b0cd219b4430810907c5022684d803110b22d8c5d4890f2116022442b8c0f036e1cd417e8b4f0d421aa42c68e9d0d7a479c0d885150a8214444de907b120a0a2c16f87bd073a177c1d383c50876012455a8af304da02c465e835b03a636fc4d746a9914a01a2350c031121e21640db82fd0112303c1e3908308cf018c11e8f6108cd06de018885902162ea4487908b0112215c37f873f15aa13e40dc81b703622ad41b18803136a30648418109212a019c56a823d05123edc3e2906e87df004c7ef4089811218143258617021600c442c88570dfe422c4878ba9173e2d8c33386370cd219b431a90850d420bec5ba89051b462d3c39a80cb0a720fbc1fd844f08a20e9c1e7833b1c5114e611e87991ded032e74183f5089d022684d803110b20224085873f0c2e215c845890f17522e7c5a78b630c6e18d484282fd1d0611d478e8049156a14e457989cb06f207cc21983f307ea0c7411b8015019514e665e80b113d226ba219c37903e609b2044c735021600c442c80890dfe2b54845890f173e2ec431a8e83086617c43548ab507e60d8c7fd8c148867163c5d4873515aa1bfc80e804d156a0d8c40189af136a32dc60c84f51b2a35a2044c10b01121cfc845890f021218dc84282fd1d0608f41448f611b7a381c4de408990ae422c487858f021218dc84284a905121e5c3cc8905028e0fdc0d8902d0329021604480850d3900c6841803115750fc6348883913561dc411e85211b963fe2018c10b20a6426c37f8c450a721b9c01887350dfe20745d487fd135e26d44d68cb71832226c27a916322f60fc43b589bd0d22448c3df81471f6d0fc68c88a7b103a1b9c37f87fd135a226c01887350a7236245d489af196e13d44da8c1922c645ec4db897d17c632fc57983dd10821e0c219885d137a303c4f290f5080a0fd48b78b3b1106379c1f8485d852230ac37687550a3e018c3ae83c10d9219f40e9807121690fc61ee8a9714ae28740498149181e27946a78c9b21ea14642c8840510ba2c2c3ae823d11a237341f8815108e63f3a219cb930e6a042c30b8dcb0d2a1dc417c82891e7615dc4de87e721d610cc70351638a4236040a0863b0c2536263fb853894f714e437380310e6a136c37f8d8889b718cc33385d522c5020e044808314f6128426d519180621cd440e8b4e98bf0fcc32b45398a722aea4e5c2fd06f221fc1e7844a8213163408445398e86042c01887350dfe207450e8a97173e2d3c5b189cb08ea39ec3fe82a5135e319460481590a723c82373c6e71575262e4c591c68dcf1b9c84149cb98be272a8b1d1e703f2172a85ecc0f00ce0f2c0f982bb050a0a04308860d028e3efc03b85248dcf1b9c84d50a382ba18427dbceff1f6e0042817c0e90c02172a7afc0191ebd3eee4e680d71f6f1e648be4faf90fe31fa6c0c52108c636043174fad90462c627b9c06300ce18cc63b8e8123ae052c70791910dad3d860f5828705753c761bf81b908a5395e2908a2c9be3208c58e4de390462c426e7c1451dfe45724a3c823128d1b9e325810b00621cd437f86e70eba1dc41e087fd135e32dc40e8a65973e272e5a78d1b16c51b9e08586e720a523e628c8a06917714640b680688dcf00c439a86e711f2081c32583c111760a240338a6503d63cec8cb8de31395299632583c111760be414480671b7a428c0a4911b1c0e18541e382b50a3e220c2c887e710ba383c5e98407017a08dc8e348f98c9636f43198c772396303c0a3899721451b9e37f80310e6a192c47c87fd135e31944da8c1914ca1b9c5534d3d93a218944dd46e78c9636f43738291051e34f432485190c2a05248514d3d82da050430a851f21462f4e88d8bd3001d1b9e3738d3d0c911b9e0a086e69b7b148477f90770e51361e03481a702da0c726bcc1410c29355e65c8d3d8a321d6265cd02f00d1299653e8e81181e29945a38b5b22963022532c28921463cec8cb87831a7923e6325810b006223e43fc49cb8f06)) (q (ReplayFast.packedGroup 6 0xe324b6ca7d240200324afc5fb09fd24de39a819f14fa00343ca89370eaa1d4c90080ad0c0a05b40b7831d13b60cec1b483dd22ae37c44118abd1f162bda4aaca7d240124de39a819f14fa0734006879520ee3bfc3aa875324020a4430285210c1205b40b78d2512362f4c1ee840d22a2244c4b58f8b129522965408a0308d6311c6c1419f801a1e540cf4861851221745f689a890bb0a2470347c5852233b2354c14900ed1a8e0a08e8919d918c6599835515d5177e2c984fe8b8342442528c17064d119e51683c08877086c7da436580ae25b4318432986860c920dbc20302170a440e84105903a2eda006c00d1a99029e5528823156901b631a85890d6d00c68d4839e801b01b4085803117422ef437f8bbf014e1cd4006908b0ffa26bc65b84f5020a398c5de8ba117562efc5a8908b172a1ff44d78c651eb62d944d6889b0c960d945df8bbd21161ff44da8c190cf219f47bf83f520be458c3cc876b0d2226a2082c031177e398c37f803102162e84036864b014e1cd45a8800d177a422c3fe89af177e2eac65b8105110613d44d6889b136a30640db8af5239a207c5d9916306520d966868b768653207c5d98b510486267452d8a21153619e433e8f7f05e61e6414783290eba08f46bb8dcd02a2074c0ee84691156221c821809305b6480a194c7e71f021d5a0dbc6ff17421cd45a887f7020b2d9423a907c801b00c45df8e63014e00c403686690cda3dfc1798735177a199c32586ff020a21fc1fa800d10060cec228844b03720f1455b835b15e900361fa8b5117562ddc2508a21153626d44d68c19113627bc66c8fa50b821e0c10180d105c200341478b0d17661e1c60d41099b161ff2082c0a7006201b439a8b511756199c5bb8bbd0c961bfc4878dc0814f00c45df8e6302161cfc266803115ae2efc036864b17422eac5de8a2115361bfc053810921162e5408285990fee2bd483981e306b219142ed87ff0eba1d943b38e83135e26d44d68263196e306444d86cb22c606dc5bb88a304970ef449b41b78cf219f4233410580da192c085803117422eac5de86ff16ca18943fe89af136e32dc4be84f5103e1a5c5d9810515ea0d6421d41058ffa26dc4be89ad11362f8c4da8c19135e31941e288ff020a05040a4823d1b023edc4d44105878a23fc183841b0c963e1c1cf8b0d07ba0fd41a6820d1efe0ca433c8175020a2dda084c0a70062042c39f8bbf00da2ef4334866d10fe163c7bf82f5036e2b5c5d08bab0dfe04241258af4836f0bd43ae8ec70f3241ea084c6690cda3dfc1fa8ba10dfe0f1485f81b71a5e0d9424b89b518323aea053c10b0e7e13340188ad7177e01b45d08bab177a1bfc59e890f0d4642a41af897b135e26d465b8cbf183213d42358109172a029c3fb8af50aaf0ed451840a78c96288454d8b65133618944678695115a253c2be8557014d04265de8ba1121e42a44d78cbf15ae2cf41af8bbf0bbe04242f385b50fee028c6cc8af4821319a43368f7f0dfe2d9482f81090f8a069c35447c5974232fc56b8bbd06be296c5108a9b15ea41e43e287688d53042414783a31972182c0a085388bbf19a43368f7f0c0a18dc842853922d901b601890ef00622efc2ef806d0d51092e759835918a501b60188bbf0bbe01b4845824b210901b60188bbf0bbe01b4354d05f181e1aa47408e83135220e63b788f880db00c45df85df00da2d946e5824ba0be0f1c3b882891b7a092a036c617006201b457a8bbf02162e845de86ff0ffa10ec4d7835918ca2b5c39a8c0916a110ee5d086ff177a1ff44d78af50aaa2d4439a8ad70c8a078c4198e2a80db1fdc036424b90c20e8a036c5df078a00c45df806d0d52415a036c03116ca177c1e28bbf02162e845de86ff0c2e10ec5ca8a7d0ffa26bc632881f17662174586806d06760d3456b873516a2092c73d406d8062042c5d086ff177a20e439a8b5108ea01b241cc5df021600c45de86ff0e7e133441c485d878a0fcc5098f871caa15340a48dbd135120e65d58ba10ffa26bc65b8ad708d6185c648881f1766266c4da8c1918ca0f14183841b14b6288454d8839106a01b43ae846f0b3e028c0e6831d06ca2c345058eba839b07ec0e68d5690730e445108a9b20da054411e8dbd02a220e4034443b977e10ec82f4053915622b445b894f033a014a3e2c1e3208d15663c386e10ab22282373c28503e22be22efc03102162e845d586a3138a177c3738bbf074e207c5d98bbd0f8a0f043b882b505620f2c6de8af5239a21745de890f0dfe1ffc4d78cbf177e207c5d983c10ee236f40338633110630dc18580a303c62b5c39a88610c2a147c2c887e70f061e6462b8f7f17a6080c8f7807290c318240a4915313511f165df890f074e207c5d98bbd16ca1f14430875d057220d48878bd490c32efc40f8bb31d02217660789a9212e3eda3e2cbbf074e207c5d9861702de08f46de87c5034e20e629f8a0719ca26a23e2c6ff15ea47343ff89af18ca32fc604830b16a2078c39a8ad68bbf00c45df85df1cc51b9e01890ee8bbf00c42ef86a9006245b2354cc0f1d0226a41488e550746062c0a0823d1f6d177e5df890f167a2ef437f916d1046177c59346a3921e00c45de86ff1879177e30b8bbf14b6288454d85df0a9a1dc411e83c102c62d943fe89af0ed22bd465c874f0c29177e21d8dbd0bbe) (ReplayFast.packedGroup 6 0x68c48344718dfe003402e826307a221cc1f685570e7e08e430b87951b963cec5098a3100f60a5c3fe89af19221df431d89b9113a26d460c8943196e3eb46f88f83104633744ce84c715b62c3c6c0821706aa1f1426286c513b629b41ee8fa91fb211c46208b1494633bfc13244c79046131a509c3d11b961bfc1f6805d001a1ff44d78cbf07a627bc0e98c39081e45bc5098b3b164a34e45794a13996e3e0c364882310662b6c11f8af68aaf003402e83ed07a621cc1e882630f2a1cd42ab867f0d023edc0fe861d092224b42ed807513de01a4501c13f018216d40b885ed038127be1418af88aaf0f442ed83ed001a1e542ab8e8117be18444f4d1791f6e46222abc00d13b60f446e5800d00ba0fb41e987350f2a3cec0fe8af9050613743e28eff001e104426c915687db00341e887950dfe02fc39a85570c961a0433d8fb70ffa26b444d83ed21b612444cc896b1a1a27522abc79519d60f0205fc3d100ba003437f907f1df202fc4d78dcb154e32fc86d849117be1a047dd8fb712fe259c4a585571379279e4e1867f0b21273603280672401272e4a3895e93871e54425495f9a1a2ea24a3cd0d1be1124629084908fa3003c4de893312fe27444e6802f124e1da23e7c19b0019136641190df098f2b6c1228b0e87a301743fc42658026059600787c4817f00343ca8cea815b003c160405d8fee00343ca86ff00ba1f343e8823d0ee221243fe89ad113602fc3ee83d1015a1cd41bc8c7f08960594200831d03da212c8f4864b033f003c00984d8815b1e543ee819f1a2607ec056875b0a3e00440e6c40123a5067e1e887dd03aa21348f4915107ba10040078d9b021a3e2c48940bf8dfe00340cf879500ba1f3442487fd135a226c4d78c91196e1dbc3b8823d0f9e1d740e687350bee251c4af8a65130a0e9c05f801903da131c895884d10961a0403891d0817f02fc424896d109a212c696864b0d0216f40688265038205c4305875a84cb0df4132812e817f02fc51c85210f89257e3b887cd0f2a213442591e90d0218143ad828d1a590996132831c928f1cd43ca81410cc232e421082910d471034424884b23d2192c8a1800f09b33d3408683179a1a26620e6c6ff001a067c3ca805d0f9a21243fe89af19221dbc3b8823d0f9e1d7439f84cd039a136435180190926270c8ab8985074e0c5c02685fb128d0c5e061831712bd270e42691e90829261649b883492bf0c7419d83690b8d24de41191dc862f074c056875b0a3e0c5c3fe89b712fa26bc65b884d10961054325860b22ae05c40cb893712ab1a5c7d649378d924112351c8490ffa1a8c02685fb126e124c4a3c4ff17be132a351c6a3126f14843ad8d2d109913663ca84d9015a1d6c302884a909319ec42546a3818626b444d87c5027e028430880d101d2192c4c244d98f2a185c0b6816f063a0cec2e38369133e213442591e9014e3ef4208864b09b1171e3ff89b5183226bc65b91571be23e0c66e8dcd10463d1c5368b13157a2bdc127c46f049d07363b78771047a1e541e681410cc232e42108291015a1a8c1e6814119a647d44db897d135a226c4da8c19135e319465b9151081a185c42591e90c9619ec8a180d7001e3d34482810d1fbe1a544e889671296447c2cf852f114901760cf800d0f2a07342e388750fba3edc02e873505fa1f9c424806517be1642424c19b126d1f76201868110a10176006819f0b8e098c0e6873f00ba0f3c3ee8849009a066c0318f5f0f2a25543aa484980c60dec06181b310911f762e38263039a1cfc02e83cf001a21d40cf87950dfe12a403485770fba16142738f3b0ffa26dc4be8947145e21d477381d5109a212c54f83dd0802192c87f800f1fbe34f434a494786f6114c2258197035a10044828013001e34f434e8fde8b8f073400687950dfe171c4a3806500c63d7c3aa87fd135a226c4af87c5017e46bc3e286110142192c33d80d1130b16f44b6d1c116e92556696895492bf3edc34091790c21255600689db109a392c76687d912bd251e2e381cd001a24de90087951e763bfc3a991930a421f146e7800f0d0218423e2c9471379171e0e6819f001a1e5437f85c700ca018c1e681410cc232e42108cd307ba10343a9829123aa147c29089bd13a225ac0178927126627344b3803b007e270c69e87fd18a20d244da89ad13aa447c60c8be3113611bc6238dec8b8f00343ca9201051240c20e6c19f001a1e540e68a7d10ea171c3aa87530c0a21443e28d2c909321d463f831d089a07ec3e2c4031f6d171e1fc88510c0e2f6a0e6c19f001a07342e38b62871b1034859838c8b8f208c589895500ca058c0b78df308423bfc3e2840d071b004c00789d0839b067c30b800d0dfe073439f87fd135a226c1c685c718ce1df423a8f83173d1df66f18b4e8b472da45ba8b150b462caa2e3ca7d12aa01940b1816f1be632e42108cd3081a0a4477f8849020e004c471810d001e244c7a680db1bd6266226cc0d709b23f7a1c6ca7d06fa0e347af895502da05bc0b4831d03da099409981290bee03a401d438d86fa29f44aa806502c605b40b781691be6361c210840d04ca04cc0948eff109217dc2e3902f0ef907360cf8a7d001a1e5439a8937039a25b40b6816f1dfe1d543a980ad0c0a0c741c689db082a34b20e6c73514fa00340e6896d00ca058c0b78d8719a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19ec325887300ba1bfc2cc8d05135e26b44db8cb7197e226c4be89ef099a1cd412584cd0b32142c77c867b0c96207c50e8a9716762e4c5798b7515aa45843d98645220a1d8445184791272015c1d98fa30621092e77c8cb717322e8c5d88aed151e28445678b6f159a11ac6ba81e311461d9412549ef939a275640f90c08f0f1e1c60d86e4939b26b444d90c8815b00343e08873098e017437f891b015a133439a89cd0fee34144ea89e70a1600344da8c190e6a13343e0891b0dfe207c50e8a57152e2ea459d8b7516162b541a4820d0dca129450549e9810e29c24f3c9b518322e645d18a8f149e284459a8b5d159e2c1422d91c5049f0d2412749d592362fd47259135081628a425a8da5002a303c53e8ec2939b02b439a800d098e1f0402e86ff128f246c4a3907f136a3064285881f17522bcc5858ad51b6e1d14322494797622bb43eecb35076a4692056c00d098e1f043e687db10e6017437f873f128e02b43fb8d05217a26bc4da89ad196e319460c889b139a1f7428584a9937a46ac40f84a917251f7622d87dc939b2fd472586110c1a102c1cd81070a2232e2056c0ad0ff1116e77a8bb0815b003437f84c70f82246c8b78947181e0174308860d028e07e4056845b0a1625ae4b587fe88b71bfc5cc8bb115da2cd41aa87fd0486116a056c0ad0b96246c79c494780ba1bfc30b89471a0a26bc63287dd0a1626f640f8b63169e11d48ad4555937a15545d88aed151e293c5088b350ed22d724deca09150e291c5cf8b5916621da45744555903e2d8c2aa8b4e928f1f6c3e0800d10e6131c02e8dcb052e251c68287f708b5267659d8b9316162dd40ab8ab488b726e444e89ad11362f8c4da89af196e116a4b5c81f143a2a5c5d48b4f16162dd4234c9b5183212843728a150f0e26b444d89af196e1d146f586c708d2306a22dcc1910e61f0437f891b13b645bc1ee840b081a25ac22d850b903e2e7a22dc81f143a295c54b8ba916762e4c5a7890516162bcc5ba84a1118a15447be88d1042637b445b846908b6142c455496b97462dbc623893a928f372c0068bf51c96246c1ee840b0fee041c2a882970e7e1bfc8b787ff135e26b44dc8cb717c6227449d881f001a2cec5858af3064a23440688203015a17342e98df90c2a17640a491c703d600fa49dcb9917462ec45768a8f149e284459a8b8d16922c147d4899d11a2084c20f492f909244d48f489db0f464472496cb971a1a2daa483c7830f460434008800f00263d3450a89988fcf4574009892e8fbb2e645ae8c091691136633d884923d2276c3d184d9020d13e62c7866b09f242042f890a320111f466bd8a148f9f1e8c207884c8b8f104448245578cf621248f489db0f46136489885d7020d136633d818f031602b430a44c780ba20b2254cba916c6311c5cf8d55152e295c50e8b4f14ca45ec2508a1508ea1d8c32a86e50592056445c431795962cc470e8b0082af069400540ada26a41d202ec00d0f2a02b43e6805d033600343ee884b0cfe24c487e40bf86fe114202ec0ad0ee2003405f805d0cd6443a02ec00d015a1f3405f823d028210843ca875d00ba1bfc0ab87fd135e3244425867f0d020c5c86d801301ae24147bd80111a7a085a18bc6810cfe185c7548605073e30ac20591430fa1055e056823d017e050400687950f9a21243b8875d00ba1bfc31d83c117be184c325868121b6148412a80d71ef600440ab835512ce1cd46ba8d9a82af1ff44d6889b02ad0956205869100e9055e0868f4d00220c5a05fc0bf015a00343ca87cd10921d7402e86ff17be212c325868108e21cd40ab882304aa455a0abc157163511c63fe89ad113645ec1e8c823162226b444d8b1d1a1a2c5205fc00d0f2a02b43e68849047a1d7402e86ff0c761ff44d789ad196e226c4b691e91096192c34080bf099a1cd477c84d90b8e09564cf8904817f29944a3877c815b02fc3e7800d0f2a02fc43a87dd1f6e0f4402e89cd015a12445ef884b0cd6095439a83ed050624121f6c87512610a0e0078d351ef6366c4b383af1f85095600688750f2a1cfc4f382fd0fcd02b60068875139a1e543ee8fb70c6618ec25489e70e6a161430e87dd193a21441ee840109ba02b205fc3d100ba00343ca86ff04aa212414180bf0e6a0fb42488bdf1096192c340866b21b63edc3fe89991f7624cc4bf89bb12d600bc4b3892713aa26f44d789ad136e0d541da8cb7197e226c4be830b186e379c4ce8fa503ba3e8c7b88bea87db1e543198dcb0c72279c17c87e68507003402e83d104aa0a0c1f684910d023edc335867f139a1e5413184710e6a24b47db81fd07a6124403a84c714064802263c3d30f2a3a8c42644718e7e16443f382f321f90fb63ca861c850700344e1825587a2098c02e800d0f2a21cc3ec83ed07a6155c39f84710cfe1a0433d88471f6e131c248893b21fa01d412a8069027e03042da81710bfe046c05042558fb627bc14182548f8b208c69a44c78d0219fc6e58605233e0992238c3ed0fb2098c006879508e23a045ef8611127627a2238c6ff07da155c02e800d10e61ff44da8c19135e32fc39f823907a60f4413187950c0618ec6e582971e76284c518847117522cec5928af317260ea41aa8d3b1b02074c3e28af9012609e44ed8173137222744d68be3135e239c1ee8411084610941c98b0b1cd6) (q (ReplayFast.packedGroup 6 0x47a4349405d8c2e184a022c05d008a142c5cc4045801a0114030866b098e0fe44ed4061808a003426383f900c21bfc43a87fd136e25f44d6889b136a3064188805d015a155c125873f099a276c325867f0d0246b440f8a1d14ae2ea456a89050f4616ec0ea84a516160d34505424b8aae0fe443a86ff0e6a38fc4de914b14b2343473c8a14815b1bfc3fe89b712fa26b444d89b51832250c4d78c65196e21d45d18a8f14222d745b78bb1171a116c8f084d91336167c23a8735188e2b3c23580ad0c961a5c6d78694815b3274428824f16090186022800d098e0fe4056806110ea1bfc40f8ba915aa1ff44da8c19077a19fc340824a877b32744288b0b049f1e0c6db41598f4624c2056c061001a011443a83110dfe1cd43fe89b51832131c1fc881f17522d3c5ba8dc9142901fe3e887fc80c30174006804510ea2ec41888b6f1732166441b86ff00c21cfc26687f717461ff44d78cb7159e11ac4d6889b136a306464f8a11151e2bb4566835903c619141de807f0eca22b402b89a1127211e422b8c470f221b82030c00d008a21d402e86ff06222dbc3fe89b518322e8c39a8b49142a1e0c0bf882c808b05642858159001a131c030866b13d6011405686ff09521cfc26684f90c2e1ff44da8c19103e287452b8a9717522cec5b18ad51616093c8ad44a982b20034030868b008a02b418886ff0c061cd43fe89af137a26d44a18cb70106207c50e8b630d1a2d3a041ca8b010629d20acc00d098e018433589eb008a02b4188805d106e1bfc5cc8ba3151e293c5088b3516ba2dbc3fe8bb1160a26bc4da89ad069232dc60c889b1336311c0ac8b490e6a13e45678617041a4714372846f141505662508a1508ea346c37282c90f2205643b3883c80c300342638045015a0c4437f87fd135e26d44d689b7196e306444d897d09521cd42aa80610cfe1a04175850b0c96207c8d68557143a295c5d48b3b16c62e4c56a8a69161616f446790190956311c06f88b880c315542548735015a01140308307098e142c00689eb0dfe0c441c8881f0ffa26e444e89ad113626d460c89af18ca32dc2ab8a1d14ae2a5c5d48b3b16c62e4c56a8a6916160d7c80c84ab1b6e311c3c1885107ba416c79b4557903e2dd22aac4a90e6a133405686ff001a0114188805d0aae192c2aa455789521cd426680ad0dfe00343fe84c700ba27ac4f344a9815a1bfc00680450ffa26b444d89b512860c4402e84d90a161bfc02e800d008a0c4405687fd136a250c4d6889b09b230644d78cb709510bae2048edd13fd02b63fb8061801a011418884c700ba1bfc05685570c9619fc340866b0ffa26bc4da89ad136e32fc60c889b12fa46b435184cd0e6a1d840308b9715962cc45c48b6b15d240642de8c4705d6185c70c90f50ab30044009896685d72d644678a47141231ac34b869502ea14bc6d540618cd6192c3b08ef90ffa26bc65f86810cfe018430b8e1921ea3dec00880131b36078c4e890471aa5018677c87fd136e25f48d689ad113626d460c89af196e15644fa806114962bac5ad8b33171604343d98d55057a22842dd40619df227d43fe89b712fa46b44d6889b136a306464f89af18ca32dc7a382eb1aaa16f42cf8c67188e3dc42378bf30d2e1a540a981750afa01844a78ab90f6622b2175cb2916ae2b841758ac30d2e1a543d98f77034614bc903455996da2d4c5b489fd147a2cac5628d55119e4064255855900a51d863fe89b712fa46b43b089ae8d471bfc00680450aae1ff44d6889b136a3064340867f0622131c4838e19109a00443514557898e01142ab8735001a276c1ee840b081210348f4800f0022004c160468d94ca29a423a876302b20d922abc00d008a0c4426386ff0ffa26d460c89db081a47a4483884a89b32e645d18b8d16ba2d245b790c9094211d4677868d23890c4633d892f09b102b600683110d0219fc02284c7015a092e70c8904815b1bfc02e800d008a02b439a85570b3241fc4d789ad11361334188864b103e092a188c6ff015a1cd400684c700ba251c3d087c313b502b600680450aae131c02e86ff015a19ac41f8d05136a207c60c8310907f2e8c5768b3516922dbc1aa87ff0fa326d460c87d0815b0034022855700ba1bfc3fe80ad0c9627544e687fc815b1bfc00680450aae1ff44da8c19098e0174056881f06232ea45cf8b3b169e2bcc5ba8a1506aa1e0c48d896a815b1ff44dc889d135a2f8c4da8c19135e32dc5cc8ba317622bb459a8b8d16922dbc50a83550f06090c428891b07ba2734328893a808b131c1c8805d001a1bfc43980ad0c9619ec02283070fee1ff44d789b5135a26dc4dc8cb71832226c4be889d235a0c4426687350aaa207c50e8a5717522e7c59d8b6317262dd45348ad5119e16f41af9019188e12ac45691e51e6d12ae3b184aa8aab1ff44db897d135a226c4da8c19135e319465b8b9917462ec459a8b8d16ba2b3c5b7845b13360d7c452859e86231bfc3fe89ad113626d460c89af196e4234254892d1689011600680ad0cf6192c439805d0dfe0c443fe89af136a26b44db8cb7197e306444d897d235a155426687351df21d8440f8a1d17522e7c59d8b6317262bcc5ba8a6915aa483402287b3188e20fa3b0cbb115da293c5088b3516ba116c3b445558ffa26b444d89af211a155452c91ab103e257a188c00d015a) (ReplayFast.packedGroup 6 0x1d7450f4d2f8e661f8a692c5f10b1e3a4a690c8731385282e4de8b23104626f45dd47698e0a282a010c0210ed1008e3828022849321ac1244ceb809633aa689c35120810f5e78d83d699cb05146724427881e109a54ac1931529333e3818a1486a71e944248027199e212c34283529a0b1e94437884b0cd619d4426819306a701c437e808d05ae1d6c84c85411a4d011e1a980469503021c79b465f9502197a0f2c34103c91da65408d8280bf219c3b440238046017a677d0a11b711ace43f86b297a705245e94ceb8bda4652495c3531255177e01c85de87af0df41eb4ce5914246f24fec9fd15f5300e1fa90be884f1ec42134a9580f23f2a490c74f1805225e43d8a948ce319c444b47b58d061ed202cc29100b123ce31388f2895719fc25545f78bee2482542c6191509337633d8d9299b31c7c6e848c586aa231229cc0630a7109563d68254925b19dc496443385ee10ca661d0db181d32f62ea8e6c89bb13747404c8b8326450a634c5d918d12a462c78a90990b0e447644a6f8cce29ba5e5c3071795278e03e8d208a571fdc64044598a561162195c45f065522fe15c89e2912b0dfc44a40b38166189c2cf478d8caa067434b450f918622fc2dd86510a1d0fae1f5878d10811e263c482130dc531ae0f4824498c71db477f4c5390aa0ccc3d187a123d5311668a83a91cb62eea620c5cd1986174a11dc497047530f65cd8aef15622d2c3888ad098731fac74b8590982b3e6c4948e8e980f212c42791e90f462b0a5f5c7bd04e92f562628c5086cb350c29a8364926b02c41a08934976717cc5b4c38510352d5e28285071fe615c4595c94710a92ca649481ba830721e42c78183103529be2ee85cd1d6221bc5374afb90fa17cc1c1881a83770d1c6ad418395f61afc35b8169030606ea57dc8790b1e321435b81251ffa141422e915895c3208c58946b385fa09d413b81cb1b8607fc22982b70d652b1640e8ba0937b26f45db89bd14f12b0e2f081070316063c83a8614937b44044f0882c8057003c00988e9137a019429f802a938f17d40258991138e141a55dcbbf153f2cf455b8d1515e92a1e5438b129527216c8348b3b20462ad2545cfe117252a1e4118b6294f72c744118ba894eb29d453d864894eb153453a4a7b82de05a42294a758a8a1faa538ce6502511c2e3858aca94d341a48bd4a17942e2e924d0cad116422e945cd8aef166e322c4d04a65802e26f430a4a5f95ea2d447098ad694b30f747474a4b9452003c849468d8d1a442a523c00f12cd28c65cd8b7116be2d2c7868a92944b184430681f921e1285e5af8b9b1a022d2a509cebd176e285c5cd4a0990fa112a0cfc19f1569280e2a687808bbf00fc03b85de93ff11d45a84559801e1562346c68d105a2784877868d105a278484d49f593ea27f643c87310e66013c1c181b90be604c435f8a45031e478a4fac3710e621ccc02781b90be604c40998eb701ce18dc06649f3839600f2452c8a50b9927ae5d189e7903e2ea2452c5cb03f22752346c00d0d1a20b44f38d7f114a441c2fb8e7c93cf20b43468857138600324eac60d1b221852055c0dd01563fb24e6c40108061a4a4dec56d0a49268659b8b071c3a2b424cbcb6f18162aba4b5c0bb00e5257e492884e929f2cd41a48b0482af2c645878af7162a055c552494780f643b249dc40f10a924de29a8a5e92630da407d492f8ae215b423180768f6f01ec03c87b6925b21dc4ae48a58f56147c3df90850c1922863d58e9a907f421468f860c907b15c46cb47d1813e35bc30a853f0c211f0e53e85211d0247247af47c1a2fa46f403a47bf8a3e28b23bbc51f14750f5e8ef80eb1c690ab608782ad07ad1d860c2818f02610de61bc81ed06391cb628c8c068dcf100442a46b583162152346c0450d1a2eda351c40108062412346c04514f1198e17b84488bef1004201855580263d12263d0a10b690ee62a6860c833f2d8c68e8af2808b00340cf83b9177601146d884c718b1011600680450772067c2aa86630d1a1e543b685f68cc701140cf800d077247a42aac00d0f9a1f042aa86630bef27cc6de87550d260a442e345558f9a3bfc33143b9849e067e022872d0e56013c00686ff07721554325867f0d0219ec33587f30bee1ff44d6889b0d46198c35a87770a5a0504175819f08160e7c0d38e8302ce05ac51283890265067e008819e8d471cac3b684c7132e067a2aac045077200344f5872b0e5a1bfc2aa86630d1b1ad43df884a8cc71f3435a45558f2a1db44f98dbd0eaa3bfc14885550b8e3d34007810d12261ff44cc91b91295171e206911b00e515565fa8106877300341dc80450e561bfc33d864b08e10ee600683b913b5142e0c0815d22b90ee600683b9138620b227cc17d0cc5136629f861489531fd457943b98dfe0034022872d0f9a21cc43a84a9105a1ff44d78eff21321fd41dc84d90b8e455a26cc937104627b45198a6d161e1da458944a98fe60112188c6071fd10116022800d062212a46d89215098f41dc11e814108410fc66d887a308160fc48a690da895300344ed8045001a0c44205840d0d2612a48f444ab8a3e0ef457d8bde88cf147c23344a9801a0114188840b081a1a4c5dd87cd1dfe3162235c3cb0dcd0186201840100c10ef611e8efe86230114127cb2310462eea125c64b0d2902b63d1884c80c3))) (q (ReplayFast.packedGroup 6 0x2d3c54b80b108ea06941f487031e7a331449589590af60ec41d98c0d1e421b1a736c81f1745393e0de8d4d06ea2ae43f885c51c3a420a720c5c506ea31ec2e98c410666087430a840700e2052486b45c586ea2ae42e28d6e9c3b35e46d581069c0325442be45c586ea2ae42e24d978b96173461e84b51b2d37ae2e585cd03f22fea6f1c2d505b60e726e0c5050a06150c2c94d9783422a2630a8a890c21280e2e6890b0fa2280a509ca131749171633c867d0b8a01bc63d4d6f8cf219f486c4ab9880a25021a2c33d068a2ae2684c33d064930f62e585cd08c22fee0d08614958b44f473482b5040129a66d286110c1a051c28f8921020d297e15b82009457172c0fc860c940717344858dab01f125d61ce896985720f6a47cc2b91405236e2a58494914330f45c7433f807600f419a41bd8ff6331c0de8e89037a37045bb41bd8fe206f20f2cead145506f645088db10f61fb43fd8cc7037a0fe470e8d6f23d2213c7208e29021a24143258dd90ab20fbc3128da317f6355c6bd8e6c837b420c72787fb198e2fcc3fd8cc71142236c3f688f912d206f44e4839103ca1894562881d067d06f643d82fd0e660e046ba8a751af22a9c308806700c61dc41e3814720ee1fac229806f0b2220c40de4969840e2eaa19fcad7161a078c382833f14be34246bd8ab683cb21ec5798b9f143a41a40f28d7b169e29a423a870312c20a7c7008cb705fa1ccc3c18d970d8d23e645087fb198e0fcc1b883310666195c03280670ede23e4819842d201e1ccc6ba906a91b71fc446d8969207a20aa0f2ca971616079455a4969a106236e3f688a10ff6331c6a6887107f2213c4c982551bd638a46f18e7d0c9625d475b801307de34e45148dd90c4a003c6d18bfb0072355c47183830bea424a0f2cd8512c225a465f88db03c93aee28f86129b9f3adc6e78f4c91431fc4450483985223aec81887970022051c1d18839034d3b1e0a48417001e47541cf88bf1dfd3aee3cc828f20613ade12a801121663742610c72d00d1280e3c08a0318413a7634085c69d370b541374d0b834e01a40a08d0a9d27353c4d44e8996e2438443691e91c523d3273ec255103237440864e7ba3d224126ecc06f1452376448949fb93f61e426f6d0e110da47a46e48ded01ad39e67f482949ac7194c6b14e71894a1b82736cab121c221b48f48e2911c5390657790e110da47a47bd8e298d02103442748a18fda228270fcc91042d3876870886d23d20e3469c8ded8d02213a486c19d0d35235e0d28f950cbd011e4ab88d7121a011a6f5c99304aa24146f3c40d1ba1378e4c98a47948e37442ac825584aa05242104dd1828e448c6e74a47881642cc2068013148d373e03c86811b7e171a6e4c40b081a035a6dfc5210e513406205840d0aa909563d6828f04aa14843ad49938cfe206428f87ab17ba185453e8a0307361d5a1c6c40b071922864c98bb71326352c4c98d01114240f2680c9930ff6331c40f8d011b7d371e5d18d5b021936fe5d68d5b0aa922865ef88a11b4b29f45014d5b88161eb449f4d018d0236aa549c8ff1fd223d405048d38666234c19c49939392264c6df8da50aca15bc6e4856b0ff6331c84183bd1dfe05043ae86130c2e20745c98ba916c637d45498d01169e1cc42fa8d5b09fa2b548b084651b8d3726325885b17562d945bb8b9517422efc3128da3222a2d442fa87311ab613f456b846503c6371e3828df69b8320745ba4dbf932636943fd8cc7210635e628f8d79077936964c987fb198e36fc3448eb911fe06340c881931d520e947f4861307b601940b580a11b4936fe4c987fb198e36ac6e08dab1b7e3dfa6e0d0351b7f420c6dcd0770ee208f45538ea9041536be0df8167041523de59e8b0d067a0ed45d08bab15ae23dc50f875d20ed36ae03c81470c22185429f8ea914fa19241d1816d17a636966cd852500320a526cdc521052201ca4c9c9c90ff6331c870886d105647a46cd864b0d02003c0868d39002600447a6803913263b344b38d3d1b46355c39885f511f9366e43690e1109e2784859840d001e004c77649cd8be62912056cbb500c321d403091e91b622734056406190ea01844274cc7998e093a6c8c27704e60b3c11b4cc79b2227224bac67f0d0221c466389751ef536662a980209b2f1d743f14d95881e35a26c8c829049d2da61c08e4094171ccc5b44829941620a43358d911b8d364e2f78ff09b23282c6c888289b13096c3988d889b2319ac7b44d898bde163c0148d83809a286a12dc87d15f606e41c185f31af61ccc0278a45026604c40738a29019a0bd41fd825a8d670e0435980289a5f0bcc6974d7590f60e0417e8e990d12064c7384b138fd2387c3f1499381ae0fbc4718d15120920a64c98b1d162620a45d54b139b062c724c9ca0b162635d45908d751325360e411882a9b0310044ba4d759aea2c94731867f0d0235bc69a4d759aea3da26bdc3830bea3d926bac67f0d0243ec6b7c4011ad134e600780131a7135a643680ac9ab717d402587371de61a240c881871cb9355e00780130022266269cc01113a12c4e5058b131a722c926a1c76d213134e65058b131eae282c4158b1394f2208c58a8b13161e47746e38b1910d2192c8118aa5076a19fc340886d1a6a1e8c42682d1081e2bdc19e8d390fda2c6a69ccda316221cc473387e3157a) (q (ReplayFast.packedGroup 6 0x2e5a1a2cb6516a22cf45d08b0d15ea2b5c1da83451b692736334866d206d26ee471824d0ab2355c69c802d1ef525ee17f82a905620e724b9c2b703fd13de27b806892b325a427b494b80f201f416c87bd074a0e7413881410da124fe1578969074524ae5ba8b6315e624d455a48d785a21fa2460c76d20ed2176607828b0502145403a473d81ae24147a68d391efe244c47188c11ef50bb617680ca870721f457d8383037217cc522826b8e7a09ac2284849870606e44e6481185121dd43ac449b8936204241cd10d15dd0dd61ba8c7b00e20cca24ac6170c6a4214741849522421d7450b4495a10a217472a8494902328c45d24059981e18348e58aa7092a004402c8e69056a44f23ddc5211d02421445f913a892b006c2908e810c6a125451d8a2f125e1322388c60d0c2e285a381c703028e446c89180728e0701e403d8dbe8bc3051c2038fe9210a47ca0dec1bd008e19ec4de901b0fe217842f4886d180e44c4427467187f2213a2f0c67b0ce21a644048849109e102c2048c250bc22b0a34cc07b17ea10346e887b68bd301ec6d545e18ada1c0a023c047220100a643d838100520bf439985e5162601245f5451b80ca018c3c043eb9422293c54788b8808f011c8414235807e00ec2e940478a36011c0de82350bc20fac6bd87bb0cf219f440886990e2217a23ddc5cd121630f40d087bb21e600541fb80f887d706f411a85e107d6011c41c86790cfa1a643f887ed0aaa0fd4147893f0cae1ef4033851904021d6485a854b061e431a41cc5e10b96173425a84b10f760a4481687f10fda15541fa8ac5127e3dac1008ee08f77432c04d876b07ea2f4a11ac3eb0a36011c0de87ed1a9a08d433c867d10221a643f885c50e2300441fa90428b8b431c2f285c48d3319f433c876b07ea003a2e2c9d1129626644b389bb12e61c444bf4235837a289453e88d70b8a006414888391af2080426281d121e208d400081608b8b06f42e285190ede1c0c6de803e8b8b06f42e28a2487d71fc40de80470702146c3f686990cf219f43dd89590bc21cdc7b286430aaa0fd4178892b07d60a2c10d914487d70fac0a48fe9074a07fc74d492b8096225413a8051039624aa4acc381142600a417e87330bca012413a827700e201bc16a821b1257370c1ce47bb837a011c1c087bb0bc23d946a647bb837a1a6433e8679008e0e046a6802905fa1ccc40885e5009209d413b80710ed627ca34cc7ed037a011c1c0851b0f76289434c897a8f771fb40de80470702146c2f0873712163d942e689c7034243cc1fb83f50aa91a660de80470702146c51289590fda011c0de892b14d20a4450386990eaa147c1fa87ba92f7284c4acc87b05fa1ccc53a495580f601e40a380730e520a5429f8bcc925706f44c8851b008e28946d2913f0036235e3b5814907ee0fd464d81068b8b19240a086151882148401d451b808e0fcc0de837119ae03dc52683311e261fb428d86790b92477c3de9177059e0b5449f839d074a3a0c3058e4708c6114423e887b1425146e02383f30a360dc419890830cae019c28c8aa70a9a281c216451b837a011c1b88cd701ee0fcc52683310b8a2ae4069806f239e146c25d86150c1a050432485450a9215342ba8a2f0c8621ec17e87330fd5011e023910091130bcc269c22104e90cfe31280a7034a2552023cd4d037a011c4e487f10fda235c19f86790cfa21042699082908321045df44d38e860e4440e8b3b14c2134a19fc7f1037a0cfc2f08d4d1112420a46bc7f11a9a0cfc0de85e111ae420a47bc81f1669235e3c58d6f111105860b083a29023148489b87991961134e5b18ba9143a2bcc59d8ad5152e2c2c14f8b9f041a11dc8268917196e32fc7598f3509a63c8219fc0471a9a06f44e487f10fda0cfc8418391040e256433c867d1022210647b8f7e90230e4440e8206867f353484187f1037a256433c867d0f1635bc89b8011001e204419f478b880a410a103cb63173e2d3c23a829e808f35340de82070fe2011c5b28b9510821e2c5df88d7153e19e433e892a9083011c5ca8b65037a353410387f110822aea023c047210524ae2f087f1070a012c52582f31b5e20c472e813305aa03a481c80cc91af17843f88a031216172c2e683851b5612c40748a290bd20bcc10d8830808f06f46a682070bc21fc426687ed0472272442d878b10822fc4444867d1c9a207455a8b3b1616011c1f482911f6e24ac11e83a719d922266dc890b0b9a36ac51448418bc21fc41c2804b108236e44858dab1495210602586790cfa292c82182f300e220c23c5c5e106ea17147208ab9121603dc51443eb8bd203e4729404796c62ea450e8ab515e62e7c59d8b0b152e295c1f48047125625ec4e783a707620ecc444864b07d621043c588d69113173461e90cb01e61dac76382d71c0d081e3f88d4d040e2efc5ca8b650fda2e845d58b511a561d7485d81bd12b241dc77f867d1efd081e3f882068e0743c430a42079c9e1fb46a6885b21061ccc0de87fb0e8627244ac86790cfa39341038703070a2fc440e88888e0720746fa8b3b16162d3c482870308ea410c14782f320ee01c411e826f19da074c1d383e292b336e470e4889943a2ad45798b9f16762c2c5a78a9712b202c41f4870308ea188c313892b07623c844444c0d83fe36424acca1d156a2bcc5cf8b3b1616) (ReplayFast.packedGroup 6 0x29f44fc8f9108c614fc32484f10945125688d8703003a0e1e009801104690cd6607860d0c220cd426083750ada43c46b98234866b303c30887f10282051c19a89dd10ba0e7436892051f22172c4068344866b18440a081470c1a303c7408519046a37cc368920482670cd403e807b0fda010c0998723096e02442b383872236125400c8c2919ea36a224ac99117b1099e0c1860c82670cd403e807b0fda010c3f890f3028239940df8387076229f4754839d052a073c0448725101a203c027813304cd0ec66d28e94870f010c19a833d21050dd603e807b1f7e183219ecc0f0f4e3a043488076866b1fb402187f1223636ac19e8723066a36947548383073a27741a2828b11f50cd6021833d0e4643cc0a087f11b56446c19a89dd068a2174259803f073a1b445f2433d8fe236ac8798141037e1fb4021833d1b4a3aa41ba839d13ba0b5416c8d19070e1bd219ec7f11b5643cc0a081bf22361fb402183350c1a277442e839d0da248144fc8461068a0cf41c3c80d101e013c8fe8a4504cd0e0e88d8703003a004c008803f06210dd688d80430e0600741b2c01306090d1637c86f305ba1ee219ec72504461be219ad11b00861c0c74083050e460c4401f86910f520042188cfa1234d0c1626191a70f523cca176c7b9214909ae5af8aef19d22b445cd8e13169509a637a8229039e483c6ea426791422d7a12dd0651071081e32989631ac506f65b58ba1209216ea0cfc6f90f7a1bca036c725098630a403641838ada15a437940898dea15c437c406d898600f437c4043837a010c537886f0cd647b44de901b081610344e487f10fda20ac0368ded23d227841da90b31bb2004c2ac800f021a02244d1833d06ee1d7c50f824c80db010c3f687f1037a19ac4de91ed081a21bc4258c250f061024205901b14de060c2f7806d1a02160c3d5856d0d6e1afc3bd8615210a05241cd9025072e482450883050576074c0fe8019092613f437f8ebd17361b244c08ba515a23f9c583418380861fb40de866b10de212c4de91ed1a021eac2b68ebd0e210226206840b07ba3dec1c68dc91bb224147a683b111c5016620590b32185010e0de87fb1392010c41486671379010e3f687f1037a010c33385dd1d621734092808910fa060c485889700da28a41fa80588307199c2e68125145607e431a90851d0609a41ce83f307ea37ac08381b90ac61afa044c1bd0086199c2ee85cd0fda02246a68731030504960a3818f21e502260de80430cce3ac40fc8615028e1774515908504d218dc2e680891406420a044c1bd0086199c75881f90c2a051c2ee8a2b210a02246128a2d2105022633387f10f76420a021c7f1139206f4092887d04ce010c32586690cda02242f78d8916be2c1c2aa82ed13a2203c60183a71d0618d436081b9033d022604483f5206d02263f687f113920224359825b1376410c841408996be2c1c2aa838316e22ac42fe83a7073a0a3c8414043824a06f443e87ed0fe2010c2f78b69112e01b402c83f707ea15542c186b70d7e185c84281b90111016674190f3223609ac1ce81470282190c3bd89ce8087049413387f1037a016402782071092420c6bc910f0ee209ac83b83f7008509ae5098656840f0e443f6812504ce1fc402c8d4b040d016609287ed0fe206f4359826b07ee016475e849b1771016624a805884d706f4092838121e605041358e8300d20bdc504426b9426420a133c1bd10fa0fcc1b88cd7066209ac13386690cda477a133c37107e606f443e834504ce06e42f8806d1d061132135c2d5059e0e9422881b9011d099e1b883f3037a21f43f687f121e60d147328afb037217cc4fa826b026504963f687f1037a353443c83350cd219b42f083650bde1cc42c7881b1436235c1338387024a364c188908484cf1cc446b893504cd0d962f081bd066a19b43348d4d07221fb43f889c906ca081c40e884086cb17840de83350cda19a46a688790fda1fc4345873306ee012439e82f306ca0dd446b902717fe16341388d2f056e1dfa1bac2f30e661fb43f8894b06ea3ffc69743658c060d9482145e1837a0cd46a689cd0f16420a19ac33521050dd6179894b0fc639cc4ac877e868b43cc0478332866b35341c887ed0fe206f46bc8a13066a443c144877122762fb483b83d509962a441ba8377040e20741a2437790f21ccc5d943759af21cf434586030e060d961ee8365103a245a19ac7ed0fe206f43c585e1002628a403784cb09260dd419a8a9106ee26ea50bc56909f91eee50990f3223605046f987bb12d21b4489e801a9427019c31a8aa69423012c1c290929407403c11e875693fb45141ce83a505622d0a044c0890eba448475e408981122bba4e8c87d0bde2da457d8d8285db16243538e8305da082c03449cf80a201a484790f90036273c2aa419fa1d22dc2044cd4b17522e7c56a8089033d099e3988e6704ce1cf43f487eb05b225d67ff897491af2ffc46b8416926b1cc473382670e7a1e643f4492b855e381a48bcb6516ee2cf45868af5156e0ec61da893486cb2dd450e8bbf152e2cec5858af3156a24ac74783b30762245c6328365033d24ae59d83e91255273e2c184af1f7e453a021cd3911c63d346ab810d1ef6244c12680db01620d04021820d21611c2e673870b168921264fe866d10911ace43c87330d662ecc024470b8e16)))) (q (q (ReplayFast.packedGroup 6 0x10c38b805906ea010c01484851a2e010c03b899106690dd60218029090a00540a48c0f001e185428f851106e912162058d0e805b1fb43f882ed0022010c01487af0de613040808089043e02440168ccc87d3205c0944371828239940df812a805b013c404880b212600b2176c02900860dc4169833d1a1e004a169c7af097a1bca02cc029008621bc33591ed199a0162067c8bf0fc901b624a8ea90da500a603680290cda010c6a6871d019e19f46ba8193028e01e454c90830f26448c85341c380f213c2014c04300da353438e8131005233f40084029819e010c6a6871d10f601b4098819f03861a243f684b9005212fc19e87f10bba096c2e241c38262070c00882d283871e7c17a8cf31ce61a9c06540cf80da010c067871d0262070c00c8cfd002219b40a3819311fe448c3f88ea9092a35aa0e1c04300da033c38e81310fe2070c3c98f2904d640cc0a082ed0cda17a21a2cb3b07d22c2a176c33d094637520e1c04300da033c0e180790a29070e38e87f102620cf40e18371001e096e16c8ce083871c74098833d002e004c26c879f05b20b3c43c87ed12ea1f8a098c56f0ae61bca067c06d019e04c40a381932246420a098c04300da0bb406787ed0022121484140cf80861fc4176806d068a1c5c12d80cf090a430c0a385e100e614847cb8da50ea6098c3758a2e819f096c02183450e2e01b43bd8263152a010c3918725009e1fc4176806d0d1227740e185c31f2217240a480a1101e36bc0b0816b0262033a0e1c1c3008517e623185f38c160e9212dc043068a1c5c176806d2106096c242c01d0f520a3c3ad860b11f2058212dc66d22663f220e1c2ed00da12140e18ce1233a0e920e1c25b038513663448f91033d0d1626c82ed00da010c1a285f30d12067c19e876b1f2117ce1a284d900861fc403681470bd3064c2f083710a423e5c754839e8bc306440c98a928bbb1a247a8819e868b1364176806d00860d142ee80791d720b6419e8ce11f21177602182ed00da277428ac147032613c673c83a489b3010c176806d0cda067c19e82d32106128e3d4828f0eb63384290803e85a719b4899800f06e10b3e16982cf0de90b6616a82d90de90bb602184a305da420a251c0430fe201b42b785731e0e1bcc2b5866900fa01ec40684a31d2a28ec6d2854b23aa0cd486344a38cf219a403e807b0ef6098c19a865d23aa29f475482951c0d07c60f88cb8886b2ba4217cb6b16023a3c555438396ee2bd45868e8f156d00b65778b5f17362ac4568802d169501b60218d4d00da420c3c9910f04d70a243b8875483fb14c42908a3a835f05240fe8c0e80db010c0d7871d00da0e0c00a801919fa09ac03d879d180a022404886f3043e08ac0e78f15009e105c08087f110f61fa421c8435085e206c1d18a710bf1126e37887e4892b019475343b1965e2bfc4688ae68707010c0d7871d04d61e740c186f30c2a12f4354426b835e01b4021871d04d50dd653e8649052a05bc703430583c62b42176c51f060906be0d782ed21050c163d38c2a85db010c3f68e950a3e369430641fd89b237720d7c06d035e07f41fb83f5002107f602182ed0e2e1c940d783050032010c3f881fd240a08040338a7d1ad90c1602182ed0e2e1c940d780430fe207f4008920514be0072176c06d008609ae19e83f703fb1fc46d541af80da010c0d783f707ea0cf418289dc835f010c1ba87230e2e0c143bd806d0e4a1fc40fe81af028e05241cb89dd13f23a8c28a861704d506be02187f100da0dd4182825b0c2a184429f8a7d1d5214940d7846103860bb2182c0430e461c5c0368383028e05241cd83051d0236945f6438380861c8c38b806d0c2a184429f85211b4a192484c816d17a601cc182c23506090dd60368043067a1fc42f4433d833e01c461286f484b70b7c3dc41c385b61bf2036c04300da1c7412d8c050385096e036911b00861c7412d807b00fa1e74044818301221bcc25e856300ee087c0e78e5f074a050419e887b1d060ee43f0433d8e3a25ec71687f112d1096e021871d0387096c0e1887b2236010c38e833d06e20d9453e8955033e004c25982f50f3e2c4a12dc0430e3a096c0e1ccfd2222004207ec0fd0386065212dd11b00861c7419e837106ca096c23087290c2a1e7c0a086f50c920b3c2a685450fc90dc601e803f0df10d963068611028e067c230803e867b446c1c18793047a14c40a08c7884b729f4021871d0df21bcc3cf87bd052a051c3f881339d520e82036c0430266446c036825b00f613042e585d30bca03e41b883310fda20341158991125e1bca12dc06d0fda420c88d8043092a36943068e810e9a1a4411a406d808601b412d87ed0762420a19ac4bd17ad096e841806d008604cc88d870304b636941c1801d0e460d9212dc71707061dcc32b406d8266010c607806d067a0dd44fc860d00fa15b40c185110ad235cc3928e8314461bf2036c133181e010c3068611028e0cd44ee885d093627e429287f1073a481411480670fda0e9c1008cf90e4a01b44e3825a8937217428a83c707390cd630881470266303c0218e81154e0f1c72a803d007e14c403a86f914860c12099c0430fda04cc19a911b1b4a2644251807b09823a542e585d30936179407c880d1ae1128e021813322361fb44c883351b4a125424d87f11b563aa44ec89dc8937) (q (ReplayFast.packedGroup 6 0x7f47fa884b09ba096c25584c305d21bcc03882db0e421f340c584110eaa2cfc143822e84b7096c18cc7a510963fd43f78dcb0f7e0bb444284030119096e7fa87a517be18443ed818b011907f639e87a504ce1fbc33f86810b2a18740fe87d90696096c016c7a5005a148426182e900e20b5401387cd0ea900b60168eb505ae009a0fec67f0d020dc439e87a50c3a165413387ef0632130c00b8521221207f218cc319033d206e5518800902f2154398833c8d9f1b3c400480f8c1a060c40746cf8d9e1c348a0425385ee112412982ba901f18440c5833c901b2dd459d81bb16151f76308860d10aa062c2098225213e02323edc7ef05db1ec4687884b0802221212dc2ed009e005c12d86f30dea28e4309845d045a16d40a590250fee0e242ff815d025115ee4db897d0efa3b548d68a1d14ae2e4c5ba8b3b0d2e1a543c681a30af63c2a3ecc8751279196e65f8ed50cb62e7a3ddc823161e2c6c55e8d1315b51e2e3d889d28e7b20b4133c2670f4a09542ca84671fea103404645958cfe1a0404642098ffa26b45f189af196e082424cc7dd1519082650e8a9714ae2e4c5858b75169e2e7c59d8af315aa23448b086cb118a3df4104847311710a068d2881f16162e7c5799161047d099e24c879b0502121413389db081a212c43983f90fde165431d81bf10ae1c541ee880b0e42013c37f87f70b4a32041c49215148a41fc4d68be30fba2c2c8968b74866b0cd400945958c1a18446078141072e0e6c7df808d0a6215a42888f9900d227cc57c428184ce126433f868106e216546e5860505021e2c377c40b22990a063cd8c8b0d16325414082ef0f9a0b8413186ef08c51656340867f06e212643cd8595011a386403a88750292353c0b085250fee12522cac49904ce1e6c645868b192a1f6c3e687d90b2a182c23091a10749165613184630c26153c37781411d0a01a224cc7f304ce12643bd82628933099c3f78741093212142ca863318ee183460781471f7e006c1b8821f0f5e427a2cac7ef0932165448a87af035e2a240a383710035165624c8485066a070c00944998fe619fc13387ef0e82165486a82630932460c34545958d0219fc1b886c104ce1fbc3a0867f0f62088c2ca84c30df916563f7866b08163afc39e82670e821ec42ca918308c2184c0a0877b110a153c74182f11abe01a239ecdcb0c72181c1408bcd1109099e13387f30e7a0b4e24291671f560b4c394473d84ce19fc34086d5a1a6067a133c7ef0daa1214405873d0f36212c42a885710e621d42068dd505a6099c3f98dd507ba18ec6e581bf0f76005408086f50b621fdc6408203043e1aac5e59215100226b45f1842f0f4e1f7458588d116751f7640f87dc8f7701dc0a486150ac215a437b822f05f21f9415c892a8e7b1b543dd873c9017121418f891b08121ebc41d8dd88f7712143198c770c1a303c0a38fbf030609a400d473d8daa1cf41fc86d50fde24543d781af090a44443dd4809835a38123ddc2691a2d1cf63f789150f5e06bc24288851c5209a487346d58cfe1a0433587f30daa1e6c39e8dd510ea211c3fb82cf85b20b3c1d2839d028225a424a85910fc91ee65d78b9d0ebe2eea3d4cb9f207e466a3d3c70d0e1e2b02067cdcb0c72181c14082ef0b22033c1d046d58f4e1ea41fc866b0b2a1a043bd82ed0d16096c16c854f0da91ea61fc914c8f4f1fbc33f868104d219ac442873d0f621a2c3c5c00f21c91dde5298af68ee727542928a8900ca29ca176c67f0d020bb23b5c1a308491cf670b8dd48e631ebc59545c78f36308a2d3c0170292171c07f8c0f0b4e028207ec40d028e03f2333c3b50ccd1c461f4801a8da7103c8b846c18d163f2235fc1a515491ade7f98dc0811f023c19c46a78cfe1a04423894123bd1a2e33f86810025199e5e782168c8719fc3d584668bfb003c0098038891b095474e897f1ef6052424645e9962a2bdc5528adb097b036c0d284bc8bc3251c209807111c9177606d81a507be12f22e2cbb7166e2ac45838b8f16e22c845948a6289b319fc26c45c38f5a155228acb2516762e4c5858ab515e630545ba44d98d02155225ec32512523ea2251c67f1999123633f8c9887d31c7402c437590e21a044ae436b8f4e1dda176c4c3033d096e0c18461033d08ae29088e8805b1ea43ad4029805200b434081c3881a4442099c147081a070a016c029008600b438e886d21c247a402cc79b1ba900b6014804302660164016831f081208ac12d801702920dd41cf867f1bb23c3c12a836b00d908ae2048e3104563c0c10286f5102a213212dc029026600b4204831f0086096c251867f1bb23c3c40a8ebe84b704cc016831f0052010c176867f1bb21ec463741338052010c43883f920363afc48c867f1e8900b60148043005a19ec33f81330e460dc412d800f081644921b8c0190022130c3d88ede84b700a4016867b0202010c09987230e4a013c33f864b00b2345c2058ebf102620543f89093091904ce014802d0cfe010c1348133001e102c12d4269802242cc3d8826882670164014802d0cf612f4080867f0c96010c68b87b1081601d4379884d08c21bd416c87f10446013c0998371091904ce099861286e305047328371200a0fa225ec029005a19fc0218d1709731ec403a84b30de500b602c8029008612141ba802d094600444038ccc8947) (ReplayFast.packedGroup 6 0x20c36788f68e7f07f406787db0fee1cfa3edc31f12363fa43d187a1028e376239fcbc510021fcc42a878302a51b3e5e28801136a30647a389ad11362f8c40f8b6f15da2c147be8c471cee27ea234c9a70f2108265d48a1d152e2dd45a78bb116162e7c407846882a726d460c81531cda207c5b78b49199e2e620a9cba916ea2d3c4078a14806b1fbc0fe8599110a08241ee840b081a10243fb8b37178a1b3c5838801006a26bc4d689b9197e2f8c44e8b8f176e2bbc0438ba5076a3ea4684855504260c347558153033a02542a88f2c8413033c42741a1819e07f4306861103f21cfc1048a2b0ba6176404f818903423c9448d882c8f0f21d44274209841220b2385cb75169e333c7c642098e7e033c104831190ea19c2104c7f30fde1cfc3fb80cf0c1a0c4430881471f7e050460781fd0fb6246c3c38bc507ba0e6c40089b518321d042a88511207601a414b820903d60744101870b1cda202c407c7010e0e2d12405c6e5103e4182385cba916ea2d3c76d8f8c84131c2c10447db8f421d023c3c0cf10a91cfe88587ef0622033c3068611181e051c7df801b002215b448a46cf960e20044d68be311a22bba188c0cf062232ec8a343118622033c416857b8f46102c42a431180fa033c0fe87ef110a257c42541cd8816213a067c1fd0fde19fc340866b228e0c4431d8dcb0c72164406788572252132417d83650802457c45f852d055e112c39f825f0399033e3f79215228e07f43f780450cd619fc18886390b22372c31d867b0d02033c43a82fb06ca2c4c3f5868b021a3d340078d5700221e0c29689670e0e128462440cfa28e07f43f780450cd619fc18886390b22372c14b863b0c2e19ec3258787057a1e8c17780cf16261f9442388bf0a5a0abc15b82e10af61ff44008e0d06760884367881b018e0c723c3c6810cfe1a2c007874180224392067c66b0cfe1e8c20580ce86230c44416473d9aca123e60f8dcc862319ac340867f0fde0c4424784c9890636c2247d1470622215c70c4483a3620fba188c7ef062248521b2c7a310ea0bd45894311a28e19ec340867f03fa0d9443a83f91c3221340868f4d1aae1e0c250831086cb0d9479590151a9e1fcc3fb8141228e07f43f780450cf619ac340867f091e0c7c20482eb21a23764421870b090616443a0806889071194241849506a6354a247c465228e07f43f780450cf619ac340867f0c962f1440089af136a26b44db8cb71832226c4be880b235a1cf4264859100d2123c34582ef0fca1d747368dcd0bff207c5cc44c988ca120c24a835312ce268c4cc870d1d810d963f9866b0cf61fbc3fb914703fa011433f84c90d020d9418f82eb1bb2210c2ff85910fba018c3a0c2ef0fb517fe03384950e810d96335867b0fde1fdc8a381fd008a19fc26486810c962f1440089b5135a26dc60c889b12fa46b439e880b06ca16d42ff87870b221f7403187db200a0bbc17c8a290d551f7633f80690efe05043f287e10c26211c29283a5059a1a2a3c3c6810cfe019c24a83530e821a2c0078eec8e8319fc3408353081605840a4878686cb07f433d867f0d021fbc8a3866b0fee2f1440089b51832202c02287410b221f7403483650fb60be41c4480b8f46241c2ac870102191f7633f814102d6184c0b0868b0a490d962c8864b178a20044da8c19135a226c4db897d235a1cf40348365009e0be43ed87a3002217f23edcb130fca211c4b48dba8e8307f4325867b0fde19ac8a38bc5100226d460c89ad113626dc4be91ad0e7a011433f84c90d020194033849506a61d041b2838b017a1e1c6458eec8f0f0e7c1ce860b13620a523a0c0490bfa02f48ce81608e7b2ea450e8b75169e2ec458584a10e0e38bc50a8fa50f0d0d961b28467903e2c121b2c4670b2201a41b28e0d05f22fac322436588ce16445e28801136a306448383650c8b0be413b82b70fc9119e5e28801136a3064033849506a630341b2c81f17462dbc5a491b5159d0d4e008828b21660e72188c7071bd1099e741839e83fb1fcc0fe826706a60d9443a84ab10e619ec7fa831109ba0f7442b87a50fde119c31d8dcb0c7208f42c887551e7642641548235011a1f943fb8411030a1bfc390838918d20d7412784c78ffa26e444e80a7097e1eec3c28823106629ac71544bf97262c9459d8f9b15e5119e2558ff509ba1e943068611101e14640c587cd0f8202321b2c7f304ce07f433d8ff5062213748b3825b0c6645ac63b85d5031e131a188c7a50cf612142338bf50119099e3f9882d04ce07f43cd867b090a202c5fa808d0982174c2e585d905a706844544269973e2bcc3228ad484cf20b40fe84bf04ce19ec24282d30e7a1ebc0d782691b960c4420681471fd10c463d78335185a0c42134c61106ca051c134473d8cf61bae3f78914897f19ec8b58c77197a027c0c484c1097e30b401f87732166392a133c82d0fde099c6bf81fd0cf60bb475e86390dfe24543c187af0dd62ed42e98a291c5210340a387fd110a18544d78bcd0a12265413c874b1759099e3f7874103fa19ec30686111f56099c3ed873d0f5e1bac8ed802a8e7b19ec3088e4b0fba062c1ff90a1011a16d426085d90342174a133c67b0c2218343f78485181e051c7df823500221ebc48a41fd8e7a07f4319866b18ee2f7c7408ff50316130c03882e883fb1fcc39e87a504ce))) (q (q (ReplayFast.packedGroup 6 0x7ac10d91d08bd32f2c4118fad0bd22c3a0abc40f1f89002e5e2800b02ae375c4ce417d8d0219fc0be914680172b9c5508ad915c6002c56e45d983ea09ba2e1c56908c22a222d3c37f1d4914d600985de8a5f00d42eb85ed002a169a27bcaf3047e2c2a005c1a5068e002a26dc9e71b8d135600786ef1059131e29a852f0d290f4603a91a7045213ac37a420b8966118a0fecb010c8e10ba0efc73b009a14020d0c20b09ed010605e85ed0b6900d63f78041177600d488c41538dce3c0201ac041006a1fbc12a86430093379c3494041834200d402088571386010401a87ef1afe18cc5ef85f71a7d01060d08035008234843f981a1008200d43198bdf18ee01240fe84db0fde2f043fe89b51832379c0c588550f06054c5d2882316222c6c6678b1482a71c2c5d440498fee0104319803517be170c3f781fd03420104319860d18ee077c85081530bd6012401a8e810e7214645ef884b10aa21dc03883c10f823d121e0c75d0f020acc15b827105a71eec13441df808200d40d086331d022f7c66181079d6e006a020c7f703be0f040fe87ef008a00d43ca81a10082392c26e82d3098a041c0c78c5085a71e545ef851f0c76372c66e823d0ac611c2083c03503421e5472584dd03fa22942ec84c5020e314420782d2808300d40ef87950342010442a42c19d0218343088519027608f48bc4041806a077c3ca81fd0fde01141e087f30d32203c020807b03420f7426e8403030a062c208818f167e13545e287711e76013c1608389098e02f40944041806a077c25580350342077c34c880f0ffa01041e0879503fa21544258c8110ea1f141ee89b9113a26bc648840f21322f143ae88231f5a0f4458781370d1e3ea234cc04103be0f040fe8df0808307f45d48b4f16ea1c1c25087fd136a306402080350342077c0fe8ba9169e1c1c3f780450f2a1b9435a820300f600d40d081fd17521e5430a8b3f09aa14843b88f3b15aa01cc1068fb11615135630a8b3f1f021dc417c87e480831fbc01a81a103be07f45d48b4f0e0e1ff44d68be3136a30644a189af197e0f045928b93008a3e345a784a10e0e1b94101804109562412020cb4f0e0e295c54b8a1d15e632ec59d8d3b03a64584179827104de010402483731aba3e246998b0a878300d40d083658f2a09ac1e042b19c96212c201888483f33a0430884c5031231420efd10b006a07e40fe836503be0ac43c187ab1bce28a40098bd51aae1ff44da8c19142a3d321b2c03503fa0ac43d58de702190ac60d086ea83f307e40d080350f5a1b9a0fcc7ef034200d43d68f0083431fbc33f86810cd606842648035034207e442b8d80834307e4335867f03fa1fbc0d08db1176a01141b241a1806a07e43f7867b0cd607f4340867f03421e54022887503aa0d9458989131aae04347a682fd0e0e12843fe824d136a083460c86e4834300d40d0910a83f319ac3f791290fde00d40fc82b107e2093a24fc2cd0ea910763fa880e856300d433f866b03fa19ec340864b0fee0ac420e44718eae0aa43f2441d8fe629ec4078470856309541f78d57021a3d3406b8f7b20ce31b20fcc7ef176a19ec0fe803503422e945a587070ffa192c1e88bb683431a0433f817d84aa3adc36040cf86d20cca01ac0cf006a215c0d0817d228e32ec338841c82fb033c0d086330c1a31dc01a88570fde05f488341a1819e00d4416807f90ae1fbc3389128806b033c0fe80350c6618340fc8cbd006a01fc06782b11976068420ec41d0f4200ac2018786883b21dc42542b1806a033c03f81a12215077e3838b4a834321dc338407f8fde485406780350c66183463b807f10e605f60be858d0b0e149442587a31f7e062c427407fa216033c01a807f18ee051c319860d10e605f42c685870a4a3efc205885282fb21cc63b863321021af42f5920880ff01fc5d641538c661fcc7d585b480ff207c067803503fa2ea45a78b75176e1c1c439807e806b00d43f79214806b1fdc01a80cf03fa05f40a981a114f232ec43a884f23d2100c08341a1976e21d442791e90d45054e0be80cf02a505f60d08035019e07f40be85a5114905f60d080351b96185c06781fd056211cc0be87f3178a20044d68be3136a30644a189af192207f43f78045019e39b4407881f16922e645768b35160a126410b824505f21d74362841d03a6077a20ec7831c961f941ee857711a21b7c26a41df8dc21b8c24b82030d3105f606781a11b9607f401a82b108e61fbc30b8ba917262d3c5d88b3b15e61c1c1aa8803135e26d44d68cbf193e30645f18b0b0d9e05f40e98b9f03be07d444c8ad5083a40aa239c4090fb505f659d8af306aa2d3c0fe8ba90e0e200c4db897d135a2f8c4da8c19135e32fc65b8a57152e28742db8297106e180c58586cf03a6077c3658d77076611cc45688ab12de1d14370849f1e3e3f940be86648d9f2c2c0fe8ba9169e1c1c5798b3b0fde011436783dd1132234419482f9040603444c546cf961607f45d487ef1c96213c3c187c90dc21b8c6db849704062b5434cc5d30b96471c08e826e85631fbc44289150d32213c2048925184a44c42b685d30bb22fea104c2f903e609da01ac82d019e00d40a9c311228d020e0a481af14ca18542b087e505520ac470340358342372c01a873f08121fdc0fe88370fe62f1440089b51286054c1048e6d101e) (ReplayFast.packedGroup 6 0xd4064847f00ea08cc6e58607105a102c1634227881e089c170423380821e8c1f680c9006a11fc03a823310590a0620791b2846740543f780410f4600d424584650d0219fc1c8840b06a6050414583a70da227f4902822704360a7c62c8391053e383490b4229825a0cb4025838881931a0433f80c90d161d02064c7f3019220b20f5c373009622220d0cceb071204b2064c6ef00821e8c1f680c9105906060ab8e3a80a309bc02882e082430bcc0318fff0fca13ec606821b04e9044e32d8e0d135e41fa083cc7d0e3e08a425c40c98fde485402087ef006a19fc34080c90b6a041c022867b0bda37bc20587a30c96044c0b08fe9074a0e9c24a828b00a20b543ee83390aee13ec1c5881b1b2226dc706897d234a04845c48aab1a822cc2089c67b006a03242da85ed1bde102c340867f0fde044c8688e3a822700d4020867f0d0203242da81070fde102c3d1811300ea0d4c14583a713fa086c0a2ce0d0501044e01a85ed0fde0e2c3058041008a102c3d1801908c613942768113046606040a081a100d20e648ba41138c8a3032083c7a307a23b5c23081068193044c7c780c902c1044e20580c502263fac0b04113818a16ac05186810cfe19ec02080350fde182c0838045242a044c03a8ecd06a6140c1d386d10096449c706907f135e32fc8d287a90243207c8b084f682271fbc90a860b0032118c24b867b08161a0433f814521a2044c7068ef9040604820a2c4970fde19ec30580c50b561a046d7840b00821e8c01a81450466371452284e9030206840348399230d0606706854f0eba12641344145978a01043f780450cf603142d5840b0cfe00d4179804b1436162c0d086d104e2080c4f58e251732207c7c641218ffe26d460c86e509b5041e1058c7d045201d204ec2f3215d010601a87ef228e0104319866b0bce31dc5ef860d0a32027442b91070d76041c6c0850a820f0fe432b409da28e010433586330c1a14643f780350fe631dc5ef85e7020e04fc661809d028a16d48ae87f708ca1eb415d88550eba01c42008c81081e0c145da8a7b17962f0434687ff024226bc4d68cb707822f8c6e6804b062e2c6a083c7f7020d048685689af196e37345cd4107a28e01043358c77006a1fcc3198bdf1d02041c3f785e702423ccc6f3883f00e62fdc0c08189050e3fd435c86bb17822ed427988770b662154196878305660e3c0f542b3a32e080c10e918b215904868a380410cd631dc01a87f30c662f7c74081070bce16d47c78f331bce24b40c581891fea320c34684cb0a06012c09081eb86662682083c0790f5a17dc0f540418fde35fc3fb8041228e1fbc08382b30b5a054c5ef91690c210aee6729193167d0ace08380350082121c24591470fde19ec33f86810b26003c12a87ad0b5216cc51d860b0142034415982bb01ce191c39d8d828577122c2d484870b263b3c5cd8bb5178211943fe89af196e13d415d804b14350ace18282d90f020acc15782e10406088c1168bb5146a200418cc9af135a32fc5f183270eee2c2a16cc26305b21d52182c071067a19cc37e42bb8ffa26bc65b86cb060a2bba083c0350082121c23f848b08ca451c3f7810706322f0429a85ad0b5216cc0a9860d0c223ccc6f3807309b22fdc0c081890d1a2ed41438855109e17343c1874d110a1adc15d804d232e080c8c642bb825a38842d3833b087a110c84482bb135e26d40e98cb7197e30645d285df164230cc8fd45df973e3ddc56a45358c861ad226cd1c3167d07f63fe89af135a32dc5f181fd1b9a2db45568aeb16062ccc58e80db14ed07f60fe8ae8863300d4243847f0916451c18c8ff50f4a2f7c5fb833d0ce6469a083c035008211fc24591470fde19ec33f8681061e16b42d481070a6a13643d685f70bd61cec02686b68a6b1fbc8a3804108ca00d4245847f061e041c2d985a917821a0433f867b090e14d435b80390096004414687ad0eaa1d743c082b7176a47441139089135e32dc5d28dcd1f063e3229ac48708fe122c131873b0f020adc0319155145233aa298c6810cfe1a6400841078cfe041a247c48f0ff90c3e340867f0f4a469c2ca853109c633ea0bec80d164901068a3817d00820c6431c8dcb006a177c2d285b1061e005c367868d0a6a1eac2c9800f09fa329c2654535a28e1fbc78088550f7e100c007430f8fde451c0be804106321fcc2d285df0c7200d429a868d0d6a164c27e84970dae0c3c86580110d8a0ac236bc0410b4a451c0be83190c72177c29a868d006a1ad42c984fd092e1fbc3f98dcb0996395c362c7830d891b3e3218de7001d1b165e086c50ffa093a362c9b518321b845d246c196ea2ad45798b0b06b6351a35ac07b0a3e23a229ad147006a190c75b8de70a69177e8a387ef02a5096e1c5826e80831fdc02041eb80f209540a5404182fa18448a387ef02a601040a286d6808300d40be861100823e3c2da85d70fde451c0a987f30c1a26fc28c8e8117be177c12d868d1782132c28081df0072004409d818b00d221540f582870f06463a2efc17d228e3a045ef8106808300d4308860d137e451c28c8e8117be17b402085b50bbe031475b8a7304b6173434684cb09f9054e3d681528d331eb430e469397962f14578417d82fa442a323c221133e086444245f780ca018c51d87810a4246622f5cec50c26148428c807500d2)) (q (ReplayFast.packedGroup 6 0x1a417787e280ff010403083d3006a002c23f86810cfe00ac2ed87950b66014403f81c1022605c403a860b051a1d6a03fc0610fde093c020802b006a176c02880630f2a01fc00585b300c20f4c23f848b0fde1a0433f864b051602947db87e50f821d5416c807503fe15dc2798171010229540cb80d101ce09c45e28e0d211226dc18c897d0d362382052c041005600d42ed805100c61e5403f800b0b66211c03083d309161fbc145875d014a005409f8113014207fc30980d1022e0464073874f04ee2f14170820306320322052c03508fe122c3f780410d0219fc3ca830f00ea0a3441282270241018601a800b08fe122c23286810cfe19ec32587ef00820a2c01587950e86180c1f882551d6e1b3c523848d1bb237541f789051e9a043406b8927005e24cc77780a517860ed44d689b7091e30dc11f889b12fa1d943b38fa31ee207744558945110e1294287400b8d0219fc3f7803500820a2c015879500c2002c31d8dcb0a621fcc302823d1cae14e43ab8db100de24142fe81d7055209c4141400b80c21a0433f90fd00160104030867b0fde00ac041899f180203ee1ee85150bd23202005c0610d0219fc87e8041006a00ac2ed800b00a308f48c2400b8d0200ac04181c100821e5401a807f108e01841e9867b0fde0a2c3f9811301f6041c0c0823307160f4c07e89af136e32fc659800b014605c4305875b23460b543ae805102431eec8ab4113827e3e12041c041006a17b42da80c5047a464c900407f8faa127a030c6810cfe192c3f7803500820a2c01583f104aa3adc367868b1bb20fbc06b85fd007e2f0c40085010a0626dc2bb85ed12fa3504471404d8d0219fc3f784c880571fbc020804d2252215c015863b0c72018465d807f01061e840904083809a1fbc0899128805701043f7804d2252215c0418061197600ac425406180821fbc02691290cfe1a04030814b0f46120a0a5c6810cfe01043f7912910ae018442684010905020e026807f00821fbc026912910ae19fc34080611c32120a026c7f70099016670687fe809b01643f7803500820a2c026848b090e020c0a585ad0c19052e43a917f1b1e161465087e105f61dfa0a2c04b0659020e4168035009a11fc02c8041010645fc3d187a10c2a06bc0a38740810700d40268487091611943f7804100b20a2c48d81450c76372c2d782bb0106052c0d0885507ba102c0c1817d2429060e04880348107246c02080350306102c5148fc7204a040449f80828307246c88d8e4b0201051602c891b072200d4026848b08ca1fbc020828b0c1a18446c785690306051c0a085851f8e40940a2918107ba05f45c88af117762dcc59c8ab316122f2c25e417d978a206c4d789ad196e2f8c21a912f1cda1c047748ec1132d05162f6814b0a0a028c025829f242a2f1470687ff135e32dc65f8acd0f5104864ae87e6805701043d086110f0e062c0154113808221d442540fd900218c407e8d6515d103f66b28d2315550136416805900821fcc188811300b21fbc01a8041051606fc0be863b1b9611cc0d08121009a1e8407e82c6809b1fbc01a8041051601640be8dcb08e604840df81a102260aec0264121808200d42978120809b0e2c6e5863b0c2e0a2c1638585009a0be43f2875d12d20adc157839d04de0f746408203060901360268501096e12bc01f8285028a0d745788b9d17761ee47a58ba7143e2b4a0a2ce0d028a0e9c24c839d07ba22620bec11300b218343088c0f028e05f42b682c682fb00d402087ef05160164089817d0bae18440a08147181e18340df84cd0b32246c0488855058e0f74640839b0b0a144481d8569179601a42808297009a0be48cb87e504061d74182831717222eec5b98b39156612f45844317903626bc4d689b7137232dc5f18cb3113a10bc1d886c1003e18ac3148e6d1c4a373422b8479127227a402b4305a42a206c4d789ad19222f8c1d886c1026e23da0dfc0590fde00d4020828b0bda04840df8147081a0aec30a884f0b861f1c27e4121835e05240908614837f016402080350fde0a2c08985ed02fa372c239863b0c2e06fa15dc40d10a906fe2f681bf058e161428384fd0096125c25b82bb1f8e0e24051810102590aee15d8bc5100226bc65f87a91c1a12645798ba922c22b546188b0a858f004c3a0417d8c1a184460781471f7e04840088525007e17f42c58a5c8243161450b41138fde010402c803500fa01e43d18cbb024218ec163893b0226005c3e88a892142052c0be81a1806a175c6cb414b837e17b40d041138fe61fbc01a804105161e8c090807900b20b1c474863b0296170c379893b1976044c18280f918a205f6127881b135a2f8c0538ed502f90c162f68fcc858f010402c857a85772bc45dd87b916722f2c333412180b2010465d87a300f201f43f780350516183430887f310aa0b44207840b19b242842da85ed0716044c09085e1029613ec00b83bb0fc9044e08987b9050d0ace025827085171c7c022428795e22c8c5ce8b39174e134456940c99df2200202cc7f700b2032433f868109a90606207818084672e445788b2317762dcc59c8b0915662f2c2ee40c98cfe0164340800f105a005c02080350292353c205839f0a4a162c2a0915f092901663fb86810cfe010401a87ef0192119424582331b62241480885590dfe1c0402c810c8467) (ReplayFast.packedGroup 6 0x60e699818190462c2a0bec33b1f723be20b8c7fd135a226c0498f7100ea00242328a2e82973dc47054117806e2e2c57f84a7094a34ca07dc03504aa03ec1278035022e125c1a587ad04aa19ec32581070ffa200437f8abf0dea08b45e441178f5a1a0433f867b1e523b5c016411380162a1a07dc035001619ec12a86810cfe192c442802705b60cf484c82e90dfe1d7424b81070ffa2dcc59c8b23177616ec1d68e6f130903261a48322806b00d420091470f463f42036c44b08a23a0c1e782b902ce0f62030cba917262c2c25386950d36361406f86270afd00d600591470f4600d40218cc91ad1015e4008dad069201344118abd154a07ac57b404d95aa2ad40f58b0a806b20b490a867b0232002c8a3840b022e133433d8061008a1e8c340864b006a03ec3fa804d10021ff419d8e0d05e6044c40d8101009620c4104827705aa086c685839d00ca0c54803404d8816031415e89af136a26b44db8cb718ca324464f889b12fa32342dd85bd1f6646b40268e6d103e2e3459a8b9908b6233c380899b20061962026c0d1057a2ec459d8ba917262e7c46784a70e0235540268b0b02ae0ccc19c8ad506760da410182e50cbe2ad2026c701094e037406f8bd10e8e22b43b1804c806b451c340867f006a0324400833b178a1a9c17540358016192c0628117099a0af44d789ad136e319444d897d0b7616f47d991ad17e600d43128f3f0d2a1a5c26385530afa05d45f0403580c2002c32580c5135e319464689ad113616ec7d989b712fa46b45f985bd01a2125c5f18cb7022e133415e8bb115e62cec5d488f3094e129402b8b9f00da2c2c06e80df183600d2036c67f08160a04036833900ea0b5424085f880af1c046aa87b300ae22b44a88bd10afa2432090c9ad1136272c3be4117822e485208cc55716dd045e08b867b00c2192c3fa89ef0ffa203c5a3870d172d045e41692150cfe01b48a3867b0f46045c064880102262f1208bc64b0cf601844d6889b219219ec325881f22f5044e1108e4880c3451c33f80610e2a33f408987f5097201b4416411380c21fd433f8681228e018438a87a3067a0b3c4164061a28e0294030828b19fa12e407d882c820f26b444d85bb12d903f659d8349161503ee3d1840b029233841cf82cd034e162c3f288bf0a82353a030c82d0cf6451c030822d040a029436983690f4634447c94061a28e19ec030800b0c96031407d8b9d16d62cc45c48acb16022d145cf87132206189463389ad136e226c4be8f1f0b7503ee005914700c2031407d8baf1692116c3d38475238903ee33d8557001619ec33f914700c2102c062868106e21e8c07e86d524261e9c07d40fd801619ec33f91470816031470c868106e21e8c37f87cd04c603ec5c88b4d17761ee423a8625130e1b1a07dc64b0ffa26b444d85bd0b76034424b80fb02920284051800908ea32d207dc0750dfa118c16a85f2818b2d7440f8b6280db005c005814900da0582052c00b0ff10186390878a80a31c943c5404d83b635da01ac0410e8e2f4413e80348083129c63288f31efa03743a38bd1117a076401acf27115a417434a402b8e4e091a005c0350082002c335887313bd002e020802b0f2a002c42b8051009a212a028c02b0016215c3f78d812251002e020802b0f2a00d43f7828b01f618ec6e5823d001621d4052400b8fee03ec6e5804100561e5431d823d1e76395c028800b0fde00d403080fd00e6093c06285d701e61732062c85507ba06142088a0d178a041c28a881b1372031444e80a70b46036c04f41078bda02f4114408181ca020207ec02b0fde00d4020828b0016014407d80610f2a372c31d823d01fa3cec13240fd8b0a147c23840fb80562f7c028800b00821e5416089050f8a00ac005806186ca0102028c035008200ac2ed80610c760142062c9ad17c60c94585809f90462bda030c7f70056095403c800b0c223a04020879512761fbc01a828b00fe32ec03e806108ca122c07d8bc5018a175c2e58e4b0b9a137c1ee82db05a23204068809f0fca01d43ae91d114f6074c07e882315ee2c6c19289831b9903f65cf8b2516762c2c38083a907c503ee01582550fde093a062c03500c2122c23287ef0082002c308802b1d021e5449d828b00fe32ec12a807900fa176c2d480510f82212c42a8063027e1d743e983dd05b601d453d8b5723a20804025851503fa020e4118701163501fe03c807d067a3fd2030c02b04aa01e40058611214201043ca893b197600d43f780830b6a175c07d885480171fbc01a8041051600ac3ca867b0cfe1a0400580611b621a2c6ea8f4d1d9a01fa052c2fb0fc501fe02080610f2a438c02081d512261fbc01a828b1baa043443a8343100226bc4d68cb717c601fc232848b0ab21c046e686cb0eba078c507824c80ff00442fe80350a0617b44718a591099018602088751b01002e3fb802b008201840058dcb0c0a14e2030c0610d0219fc87e400b808201841e980350016122c23287ef0c960a2c01585db0f2a01fc4cf80a501fa031442682d105ae42646408c3b0fd21d6c3ae8bcb0aee182c0b88197049e200453d89af136e32dc4be8dcd0d362e2207ec04100561e5401a85db0fde0a2c03f80a5133e01841e9800b08fe122c34081c10716044c18780751f6e1d7407e8e1505e6086c279827481fb0b4c14340a5847a))))) (q (q (q (ReplayFast.packedGroup 6 0x8c3cd885507ba02b4683881f022f080c58580c591a212a2056c0230f3621542068391005a2fcc40f87fd135e319464689b9113a26b444d8be3196e0f7454b8b0b173e24141a4810d1aaa154482d80ad18ce38243638009054a3c9c4488bd1124639ac2118309078502b623a8cd9169d025e00580c480ff22140118ccd005a38a42aa4041900226b444d8061021a26bc6328c8d137222744db897d17c626d460c8cbf0166056c3a4804104220c844538f428083319464686e50b720102030c4a700c100de07580ce806700dc01985bf1479018632885ba80a300dc0198ee5147900d65cd870d169500b6011800b005a010c0148d0f0f620b5c611884b006a025c03f90990eb61c5c4098da50a821e042e6861100c629ca01ac02300f2002c01680430f6200a468782db006a01f4028807f203e0ba2028c07d001600b402187b10046343c16d8079005200d43b98a8900a21c8c19e405180f21ec4687884b1846103c2008051102e013c40a8cef0b8900b601680ad005a2eec011806108164462030c84f10aa1e8c442402d812e045c3d6802d0242008c49d8cbb12da392c6a1884b02a629ec0be80230242025c3d68117005a25b4725884b02a629ec0308823135a2f8c4d78cb70f5a392c42581530d1a137416882db07ba32ec49d807d16162e7c59d91570e020d2419280d118a2173426284ed09ca09c469b86b080c326dc4be89ad17c626bc6488cb700461eb449d8cbb1c960f74089884b02a6002c53d868d13da28cc5368b2523ba2c3c57b8b1b06921c044cd900300be01843ae81551aee22cc47781e70645018658c82d100f201f47db90f70fca01847c0857719a21a7407486be82a701fc3e69098822f008c0a98097824220b2030c079045601d201ccb1915fe0f7c597402d8046002c2db802d0072331c2058117176900e6016800b0046180c090868d00c22a1c0b887a3197624ec53d803910461e8c40f8b1f0eda426442a40398b6e0af454b8a1d14ae2e4c5928b0b16760d241ef8801135e26b44dc8c6511ce2f8c44d889d0376386c192810d20b6084406e8747037e194445b88b10072237c4558055812e01520adcee50dbe0c9a030c02d0046048434685b700160af441b860302b605c43d18cbb127620b43a1818314f60184041c0831fc23e0c0eb8823161d075e3fe89af18ca3cfc23b84750c4a167c4d6889b1f6619543288c8d136e25f45f189b518323244411900314da2bdc0298893069202a44a480fb81f61702030ca97143a295c5c98b25173e2c2c59d86510caa1c044fd8060838f26943c8417d9aca20045808349166105c6090910a82b7044c090c0230816045c09041579aaa1ecc05988ac82971ff44d78c65191a056c45582a7054635da090c255228d045e3d18854821b1954838402d8b6e008c1768485105a343c16d807900fa01fc63e802c820f0d245e340fb8caa16e406e86e5182e11bc28740d78ffa26b444d8fb3135e31946468be3136a30645c58a831632045c2dd8ee5188e13e2036c33112620ce2030c349100a26d44d68c1917c639c46994057937e3f5202ac3ab08460a641c940399162232c63089af197e319402a86231b423d6405a81c71a7500d600b86fd08c223a2011c00b0cfe1a04011868b001e004401a8711008500d6340867f00460044345800f07de19ec7a6800b0c9636c401a89051a7a00e46ec87c4807304340058d390022003c01f803900de015c06b801b008a21d4030855900da1ff44008709068609347bd82fd18b901b64db897d0d2a15dc77687951fed01863808d651b46319c4db8d5708ca25f478c850080af0434008800f007e00e465589af135a26dc632889b12fa3cfc686869508ca355c2bb8501008a006a01ac0230d161a0433f800f0022006c3cd808c8047015c01a8255004601346b48a7880af00d4011804d1ad22eda026c00b00861eb4340867f0cf60b6c16b833d05d21d6c3918a9c8047008c01a87ad009a075412a8a79006a008c02687ad03aa2eda026c03504aa19ec4b681d7006a095433d800b009a331c011840108361eb415e864b1516442c43a82f5008a39cc3f187e900da15dc19d8801135a26dc44d897d0b7616f47d986950c4a0182026c03500461f6412a910a804700d412a81c10cf600d412a896d001619ec07d803504aa331c885804514f6008c3fe88010e0e1c241aa8057083a2b7a011c00b0c9619ec15e803504aa03ec663910b008a060c18f81d714f6052c4d789b5135a26dc4dc8107024232dc6328c9f113625f444e8037092e129c25285bd01a2008c380870902ae208c18f8b9f009a1fd46228af282af055c564402381a20a048d68c8d081e05c40ed88cf104603443a1817d1e361fd456a8339173e0d7c1018efb05ca3c84011417d81a20c7c15e8af302fa31141f08e0a83b7208c5c9414b9632052c6b28c6d16361fd456d414b963247746cf8a6d146626bc4d689b7020e319444d897d094e167c2de878d0295075e005803504aa2a1a0c1ca8712da060c0e0cb0f0343208c59d4183857a068453d81bf006e129c25281830ffa20043848bc500ae10720c1c9af135a26dc6328be312fa32348d68182837f041c3fe88011b5a1c1c38483490efa208c02641a1963228cc5368b1d164a477457b8cab135e26dc0838c6512fa129c2508f3f0f1a1a5444984c71c01) (q (ReplayFast.packedGroup 6 0x2c9419f82491c4a400c2ae82c900a5013e0178023005a000c03f8de700163fd43d2803907ba100c0c7818503160ac47ae8c510b9a185430886010a32185c089864902da027c6538f91016a1fd40278129067620044d7877d18ca02b46048b1a816b087c47540ad935e31944118c09173d027e04f86ab040623aa055c0ed20b102a658d8c49163902367b1910a805f00bc416407f801e0e1a017c003005a008c0d780ad070d000e0178003049d001628f8c270f7e3ad415f86f48007008c001802f000a1eac40c851f0f7e1d6c69680150d69001601780030046001405a8023005a000c0468005805a000c017800500fe02a420187c48153000c017800500fe008c4118055164101fe01186a300aa2eda019cd39080601545af400580060014005802f005a008c301896d150e01fc53d8087082605cc0198fad10460f7453d89ed146629b45878af7069232ac3fa8c81135e26b44dc809f076a02ac4628e2b18ca226c44e821304221bec0308f5280672e4c59d8b2516160d24019407f800600bc00280231fea01fc1ee82030fea027a002c02f0006008c00280a9016b0ffc04140a9804600b40018005011b00bc04384dd082a10440b2408790aa3e9c4274005801600bc0018743005a20dc301808d000a021c20187c50d45021e046800b0046000c3018837005a1d0c01780050107442c02ac875237500164b68a7b150e00140e08a87010600cc1a48180806720044d789ad137231944738be31136227464681810066018408683df1c36021c82d8325042608445e880dd11ba01547a9400595fe2e24380800481072c644f68a3314da2c948ee8af71a6a2c6c1a48cab02e61c046d089af135a26dc6338c91113625f423b900300c231ac05a83e517a222b404188ce811b002c0178003005a008c7fa87a5011a212c1ee840309ba28340c28885150e25b40548f290dea130c0e08203013e0c1c05a80c51002206c19d8107043e25ac73040c5935a2f8c0648180816b2c644f68a6d164a477457b8b1b19560d244d789ad137236846328be3113a03ea04fcbc5100226b45f186cd0646027a054c7a50e3e1c843e684c30eaa0ba404bc1cf045d01fe7fa87a509ba3b4201ccff50f4a104404640058ffa26b45f18b8b165e00e406b8349000900be001802d0046002c0178097009100be001802d0046002c03f802f1b9e025e3d5851f17ba185453e8141184101fe18f840910321c0c6ec402f8006008c01787ab09562452017c07f081a002c0168003120a244c007801300220fbc69e840d120a002c1c683f91b9232ac4d78c6506920f744dc889d20b626b45f18da1001e00440098933005e249c6358f7b02421fd452340858e5a192203fc0232236000c381802d1032215400980112051017e5e0918c8007000c4164051912a072c11b40038046000c1fc80510f0e40f2028c3f900461e1c5db4003a42a000c4164041971635945c4400380060c7c01680231236102442788850f4244446ec4003905a046408b8051012e02a402f9147069220044d789ad136e226c4be803300062fcc3128da1010a207c63587f515d9000e1a48801135a226c0198be30722008c3018a9717262ec45d48133008201fc1ee80b50c2e303c81d81c50006084c0624003869220044d6889b00662a5c5c980b5021a01844d78c65191a26e444e8be3132a2f4400188ed11e23c9c2d084591c86054c3fa874b15e61b7446840b5869220044d68be31b42000c002c2130645000e1a48801135e31944dc889d20b626b444d810d00c232345f18cbf17a2231c6988c0b0006001405a88a71ea501061a48801135a226c5c9810d00c22a5c01989af18ca32344dc889d136a30644ca83910046180c3c48bd111da23c403f83dd0296167c00486171e4e1164607903b1c8607140a9874b008212a20a9c27f0536108a0a5c349100226bc63289b9113a416c4d6889b00c204344da8c190f122f444638c8d17c634c460580031ce2010405a4133805a008c0e1890480bf02a402f811788ce2c2a054c8f71675017e4f58603069220044d6889b0066045c02f87010bfd017e1a48801135e319464689b9113a26dc4be89ad11362f8c4da8c191922311c5f986251e7e368440f8a8f1732017c77d900308ea008405480fba0b60482054c349100226bc6328c910c4a400c77d8a8f1b4226b444d810d17c626d460c89b707ca3de41f588f1015203ea08bc349100226b444d8033135e319464689b9113a26d460c8cb713d60e448a38023152e2e4c5d88b9f00c204343808d550f122f4445b81570296045c3d0885507ba416c2118a81053a1d8c6bb4117805a008c48280ad8266051c00c8a8880ff1e8442a4051905a0464011807f0f3621541ee809700a202b468387f504062f1440089ad17c6045c40f83231609045e08b8b3a815b00b43cd802310aa103437f8dd507ba02b440f8b8d166a2c145cc8cab1d5e1c3c38689af155e2b3c5a48c65009612dc2c2850108ca3cfa056c6ff00461e6c42a83dd00162c2c5cf8dfb1d5e1c3455a8b4f009612dc2c289910a010146005807f012e008c3cd885507ba1ff402889af135a26e46328be3113a32340568a8f171a116c5d88b35160a253c2cf805f20b62bb409087f5173104866488c651df6400c44888cb064a302c06e80b4815b02b440f8b3a815b1ff44d68be3012e) (ReplayFast.packedGroup 6 0x2e146b286190c9a008a058c001016229245db40b190ea31fa055c05b00020dfc3fa811b0bc617c42fa80d1078a02c405582fd10ea32844188ce3080601c2055cbc1015502c600086ff0e6a02ae6bf8f1100ff26b444d8a7916ea2e4c2868b8480b70dfc08a87f50bc617c42fa80d100fe02ac18e83c521162f045c78bb50ffa26b444d8e6300b502ae06885f50be2178c03f81f7015901fe08d837f00960bf439a8831112a072c05383cf03da07dc2f185f10bea0344055803b08fa02b402587350b1601fc28040ab83ee178c2f685f10bea03441bf804b01ce02b439a858b00fe02aa056d08b17822dc45da87fd135a226c83285bc815707b40fb850108ca0f542a5854901560bf43f2827505ba08da055d08b17822d7c5c78bb52106319c6e980a98c4218645c240a7814a09d4224832f046d029603e807905e209d40388448813f0dfc0258e8d0a0a140c0d9854301070f3c7eb806880ff0dfc025807f01d212d425880ed0076313c514407f86fe012c03f8275112a072c0248e2101ce088451484af00bd012611b807d00f2012203fc49701a21fc417e87f50e322f04027405f80760404029c1ed043a09ca027cbb51dca2dc2026c3d50a96351484140498996005c080403986fe012c3938cad007212dc25989a9004e316c7bf403986fe012c3938cad0df21bcc11280391352009c0cf879d177100e61bf804b002e40341e7831d03e6094403481b302523a3422485e3031e0402013c0e5035a3982011c9af135a26dc632889b12fa167406c869508ca08ea00fc17702ea0c92005c34f1001000e5b289ff1741000600180010cd6007c4c68003003e008c000866b0016270c53c4023800219ac001801f13862eda005c0010cd6270c005401f80060004439801f176e29e428f87ab000219ac615910f0c2a395c354401f800221cc001910b0017095475b8de72185000e41680030016007c714802323d22eb2011c013001e00444d14003903e20b400f8003176e38a473d401f905a002c000866b0399002e0008873228d000e0008873176d0006005800110ae000c00f8043004e1e94425804d0b29007e00f80030002215c6bf8023138500b630287528007000442b800b005a010c251803900061a041ba85c7219900e642b893d1d7e1ec48668cc9184500b600f802d105900be0d680be805b008c000912910ae19c2011c0010cfe1a04264401f800244a442b81591afd000600087ed0002008c0058043003e1e9442588711fea171c014802d0072402c506802f0c22173402488130de900be0058001005200b40118043003e3fd43d2884b10e2171c01c900b005e1c8c37a8611009329f46d282bf0ea900e601c851f1d2a0ee41b5402f801600040118043003e1e9442580291fea137401784c3100e1bca017c00b0052010c25188710e61007e0058001005220b2001c3e90aa90006000824f000200b40118003003e013c02440038002000c016800b003e01243d5851f193620644c98c2b028205241cd80531355007e90a80018046007c0018001107a002c0178c9b17be1ad409f8084805f20b4000c00b003e000c01180010812246c4278fdb0f4215b42b88567110a183430a8c510b96185c0a080ef0c9218042a4802f0fea2d7c5588aef01620d6c6d0402f92361e0c0ef805f04060862000c01f00460004017804f8f56318c48a402f803e000c0278003004600040178c5101a2007c03f8e4b109e1e84442407f87ba1fd46408bc5100226b45f18329022d011638a86f2805f007c001802d0046002c25a85710ad2130425d85631c962454306861507f2011453e8cf7028200bc29686d90fca07bc17f4001803e000c00580010f56147c64d8819132630ac0a08149073601dc029c23d17d9000600f80030002013e1fc80531c95000600180230002172c628800b1322007c03d802d0ff22f5c017801501f2047408a804f0a2218342a2857500a71e848a3404f834e0c740f281f080030004005801f000600b40118497096a15c42b484bb0ac6392c48a860d0c2a0fe40228a7d02820e6c01786490a9a1f9417f87f903da074410189eb101e3912000c00b0006008c4c8801f00f600b47ed84c10f5e128c19a83f918a2172c48a802f002a3e640e580f90de61fe408e811508d60c741cb8000805f00b4011800b00ee303c53e82951d863aa4703401f800600b4011807f005e379c027868d003e104407b884f010e336c62885cd014a027c02984e106660ce41b68445046206540e5813b0eea1b6200fc003004600b403f802f1bce020c00f409f9bce002c07680ab18a207e43e184c4803f00bc00f804f004600b4001807f1bce021c1ee84dd031e062c6288611098a1fd430b80ab0226206c4d789b918ca227405384bf1a3a1e1200fc003005e008c016807f1bce007c041c4030105014e00586011149007e0058003004600b403f802f010e062c30886150a3219240a88de709ba013c0c78c51098a02ac5518113103629ec2668617092e014c58d801f0e0202a2029c003004600b403f802f010e063c2e68de709ba013c62884c501562a8c005881b0316184405386150a3219240b689b9113a0f74276868d03b6014c0d0882322ae027c0f684be813f26e444e80c5034a080c181842880a713746538234803f26dc659801f135e3244053897d163228cc5368b0f1636))) (q (ReplayFast.packedGroup 6 0x270450d409f8ba212c4865405b801200cc61a809f0012012c1bf8033025e031c03f8c9700b60004023800d014e0bdc03485810a22459428340a7813e00cc0258c9706fe04bc0638001008e003405d807f04ea22540e5803d03e612bc8068068813f01fc0258727096e14142c08069013707cc17b889480b70c1c4e480330b4e065c025837f025e02ec06380a3192e01b402d80898fea013a02dc37f00960bf42c28275112a14140e584af0079013e6bf8b8f1782013c02d809e80db1bfc39a809f1afe2e3c027805b8ffa26bc4d6805b18ca226c0548b5316aa16e406c404f96c22e0c5b989f70152193481040098066012c1bf812f018e028c64b804f1de615bc2b286ff0e6a1cdc27f84650011016e4d789b718ca25f405486970c422d8a004cd7f0011013e01985a7035a012c1bf812f0176325c024801123ee012c01985a7035a325c027401183da10ec008404f8b9e012634380010d1100ce027806d006603b4074808900921cdc006805b00fe0534077837f0096026c05382f105b609b421981ed00d200ec23e85172271029e5148419096a0f141d18289052201a401d847d1d3d026e2008911145101b6027805b00921cdc04480330e5e03b4074800d0e6a0dfc025877b00da00ec0f6843b145224446a8406d80b601fc01980ef0fee02240248737001a1cbc0258019096201b427f847d079e01a40f984331d4608da03fc37f018606cc746406da172118c29d85610a4d013e01980ed01d2016c1bf804b009e01fc25884ff2002016c1bf806d1d1a06cc041406d86fe030c088806c80ff00ec0f6843b145212d427f85651215013e01980ed01de03a404480490e6a016c1bf804b009e04440d9807f1452020c23e803b03da10ea03fc07d00fe006423e8237086601a203fc03b06f20f14488909c809f00cc3fb804908ca1cdc07687350dfe016c1bf804b1d1a028c061806d08fa026c0f6843b14522444057403380921cdc39a86ff00b60dfc01980eb0fee02ac05180c3022201fc056804f08ca029c057c719001300245af40ad8b06162451483fb00d9013e025805b009200cc03f87370e6a1bfc06884ff092e013c053cbf907fe19d41eb407f8156044406180a300661fdc073808900921cdc00687350dfe016c068837f009601fc05383ff0aee034c8e783d700da11f425784fe81571fdc04480490e6e003439a86ff00b603441bf80ab1d1900ce3fb808900921cdc00687350dfe016c068837f009600cc52280ab832e06e404fcd7f171e027c5a98b6116aa0424286409f971e35fc04f8b8316e627dc326869f0a19027e3fe80ab135901fe6bf8bb516e2193c72c400d80020032019c0490e6e1cbc39a86ff0112016c068837f009601ec03c81ad03223a3405180c3013e125c27184e709961184019807f17f2013e38c804e80ff01fc394864080ff1a343204033831e01b40c8807900f61bfc06886b923b2153c03f8b8f0ef602b40548032815b254c055c89b0161027e0c7806d01461cdc39a86ff01a2027c04d847d09fe15dc2c485450a764764053cd7f0155027e0c7806d03221cdc39787350dfe034400c809f1afe029c27f8577137e15148ec80ab971e02ac3fe89af135a319444d80a916a614345aa40a98152167a055cb6117062dcc28689771509029e00c8191031e034423283d519ea476437f807f00f201ec42a87b7006635fc004c0091769027e2c484ff19ea1ae203fcd7f11022ed422687fd078a01fa024c08900b6012c024807b01da06b43fa80af013e0064481409f80b60dfc02481ad1d1a0224075804b00bf0c6c6c840498112016c068837f0096029c746809f0fea06e43f88049145212d477984af0ae2017c00a80e7046e09d417e844708722144056404980b6027c044837f00960bc444a827503da088402480e90962172411a40a78112016c1bf804b018e02ec06181110156026c0538503095e12c4514810105e2134a055c01903da1fd4625801100be12d447e40a7813611f41e7806905ee029a044c05b06fe012c39380c9011228a425b809f0a0a02ec2b38cd519960402044c72706fe012c656805b01ca063c0d680731d1a12cc06185050a06150c036c3cf0cc601a202dc37f0096016c3938cad00da01ec05f80c5079d01b6025837f00b61c9c064806d022a046c2f185ed0be217d451484b701120f3c06b80ab0639035e1e78727019228a425b87f519fe040400b849308a614042c288808113016c393804b01120242064c22305e209d2062c0e500e612cc80640bf822a016c393837f009632b408d831d014a28a4072818f00e6112425980ab84a21be2048c4b7011b16042804089822a016c036872706fe012c656811b0be217d423e84e10a9600ec01380e7011a0c740528a2901121bcc128879d1a51023639383c5011a09d4111841908a222047b784ee80db016c393811506fe01b418e8895078a023617e910a80db016c393837f009632b404883c5079e0234178825100d902363938275044602ac2018191011902c65c08b8f0a1a2dc2055ca291e0612dc2c085010a961f94885409180b61c9c1bf804b195a046c052806d04a2114c224884508060242036cddb145203944bc807280b7046c2f1811506fe016c055831d01620fe41cf84491c0640940c4825100d902c602d811b015602c2011cba9173e2eec5b18b751726) (q (ReplayFast.packedGroup 6 0x349c3a94041956a2cec0208b0a808f15ac00840419ab22efa01fcb7b170a1d7c5bf403994a22d9a019cb4f08ea2e7a017cc850645009e7f488f5073d008e59e8af51b662efa00dc621170a2e4c30c8b6280230644024400f80960dfc064800905fa310c44a806f035a003c03182b705560ad40fa825308a61d840c785ed0252033431f80110de2139432240118a021f1c76b400f8096002417e837f1886225410f800f035a33fc064806903fe00444f984b30902140400d802f08a6063c0b5812880371f1c7ee401186fe02e4013400f80ca019c2c581ff091214b424d850080130dfc02580330112004439380c9195a008c034800905fa310c44a800f00de06b409480bb007e12cc4f9400f8b1602443ce854b0fc9002602580110e4e0dfc06480090176009c00784b70de61ebc082803880130224011806900220dfc0258727195a010400484b30035010623e801a801300441bf804b0e4e32b400d80090096004439385ed0be21fd402b820a80470044393809a802300242fa85e3011217b42f8803306fe012c00880a30fea020c7308067032e06b4028805f00820bf4418804d009e0284011805b029e335c6f1804680b705247314023a116008c8418e0f2065010600880a306fe00cc00485f50be217b42f1804b0fea39840cb805f0082074c6bf8bc100b62e7c5dd8b631726008c3fe8001136e3824834897d0b361a5a02dc37f0022028c3fa80090bea2f042f88d7f006639840cb85ed0bc6016c0008b5f176a2e3c3fe8625136e25f4832869680b70dfc00880a30fea00242fa8bc10be235fc01985ed0bc639840cb8b8f176a1ff44db897d00b50146019837f0022028c7308197001217b42fa85e30be2014402fc6ff0e6a00346bf8b8f176a1ff44db897d00b62d8c5ba8b850c32286202dc6210d2e2e043268b7080a300cc1bf8011014639840d680890106012c02081ed00a209d417e82f100b601dc2aa405b88fa016c009405180660dfc00880a31cc206b40448083009600f423e805100e2016e257808c80a300242fa85f100660dfc00880a31cc206b40208251009a013c0448083190e112c023888105ba162c3f2876f2105013e00485e30be200cc66d804700fa0b7416d804910a9013600880a300820944019837f1cc206b404480830012178c2f883c508621104643804700fa0b740248e7310a24272020c03306fe398418e843f112900463fa803300960dfc0088197025202ec00485ed0bea17c40208497009a422c028808906fe0bf439a8831007e225400c89f2809b00440cb80090bda17c42fa80330002336c02782fd0e6a0132027cd7f17822e3c0278bbb16c61ff44f880a8809f2e3c5e08d7f176a1ff44d78c65015238fc57040418022065c00485ed0bea178c2f88033009601040008cdb00be013417e8d7f17822e3c011804f02f22d845c1805b16e5017e37f87351afe2e3c0278b6117062dcc4fb805b8c9a2362027c7fd135e26b4632889b01522d4c06c8b54809b017c02340418bc617b42f885f506fe0104101804d05fa20c2026d08b17822d7c5da8b71171e1ff44d789ad18ca226c2cf868f0b75004600485e30bda17c42fa803306fe004424b84eb09ca1fd402682fd1062080c0208cdb10ea38540234041a11601045b98b6d009e2daa020d08b00822d845dd8b91209e189446c404180822d645ad804f8e02388c6b24041809e016c020805b00da2584632859f23e218943808b9e80db06f42dd8d650ca62eaa02dc9af135a319444d859f037a1c048f8404f8ffa26bc4da8c651832167c37291f0809b35fc0278bc100022d7c5da8b71171e1ff44d789ad18ca226c2cf85bb0c4a41a2008c7f50012013408f80bb011201fc008807d0bc617b42f885f500660dfc025805b00da09d402388950396336c18a803f11023582026c08900fe004403e80090bc617b42f885f500660dfc02587f50106016c03680670b0209d402388950a020dbc0e58cdb00990226019837f018606cc730407f8fea00cc025837f035a04a403c80090bc617b42f885f500b601b444a8047062a0ff4404406d85fa35fc028cbc116be2ed43fe89af18ca412c2cf404786fe012c0288274802300242f185ed0be217d41bf804b002202ec00787f501060bc4023805b8e6a00340274047801e012413a80710f7a0b54023858b0fca152c2804047809e015c88d882d07721d5a008c04b06fe004400485f5008e016c006803f0aaa017e019804b06fe04a417880a5062a225202dc0090bc617b42f885f500b61cbc39a804e80b7012c1bf80110012178c2f685f10bea022401fc37f0096082401f8068808f012c1bf80110012178c2f685f10bea047c3fa8083008e013c39a803e808f17c42f180490bda17d4025800d007e015c00d847d0c1a1514280403f86fe012c17e858b1062140423e803c801300cc1bf804b025e325c03f85a70146031c05d8197035a002402d8011013e00fc053805f0002011c006806c814f00fc02d80330b4e06b4025837f025e031c39387f50192004c47e405f80be01b650d85031b82150c104806880bf1cbc39a8737009d00fe019804b06fe04bc05d80090b4e06b402d8011013e065c06380a300fe325c01f84b308c2029c02f873700d9017e01985a700960dfc09780bb00b606b4008803f0966004c173805e814f0004023800d0c1a) (ReplayFast.packedGroup 6 0x3dd46154117983a200208ac3f90899044e5db8d4d000228fa088c0011771019e4b981ff00ce30e2020c0411725043608281098002420a083c40d0119041676589d7176104063418cde81e31eac3d6808c81430284007403b81e200ea07dc87102fd03e63e780ee81ef0bd4200845081eb03d4563882115a903d600080f515ad03ce224891f06020cc2077cc9d125a19d404640ed931e267c708808c81d7064c02440e78cea039a074c5730091039e33b808c81cb1e5c3cc808c81af222c23688ac81a71d543ad85410a45031e425884d1c32064c04640c58b7616fc3268a5081870db466b40c1880a12b2056c3a3073a062c20b40a98d0a0232040c0c1001d01de7408c0f001d01d614883a280e7318c3b688c104d61d4c3aa808d2066366c607816d17a500162a08d270009017669682d7009b0fdc0464035806a1ff2017cab7161a2ddc1a780db00fd003e039807700ea0232002c74d0de5000e5df8e6301021db45d08003005e02fc58680c7177a0134007809f018600145a8400f8e421e4c17e87e90aee1dbc7418bbf047a2e5405f89ad136e2f8c4be8821170e050402e8cc10e9e30fc007903107423d741ee838280bb2efc4108b8700ba2efc4108b8704961852026c081177e08f43b7875d005e02fc5868793018e2ef411c8b3d0692030c4d78c9110422e1c0a0804d01521d6c14780c5076a2bd433080d3082d02a65df875d172a1db43c98ba1177a0d2406189af192220845c389ad17c608f40a88a9b14421d3c8188af5026e090c735862911190136040823d018e2efc3ae802f0f2602fc5868bbd167a0d2406189af192220845c381411372227465f876f00061c8406b87e9009a1d3c61f80ad2062088c0b08af51ca202a2026cbbf172a20845c38141167a1d6c14780c5076a2bd43308417009a01ec58940d7810208f40638bbf0eba00bc05f8b0d177a2cf41a480c3135e32444108b8702821dbc001872105e61f5c05680c5076a2bd433088d701a7064c30a40c580ba20d2056c793018626e444e89af19222efc11e876f0eba2e543a780ad0a3e14840a09031011a2bd41da81370846185c1ee86110d22338433e865c818720045de40ad9a4e3ca2040c0030e421e4c3f08bbf123a00f43c9872100061f8c17c8069177e02fc5868bbd141e2cf41a482f305c61f840178b95018e2a6c52d87550ea6158461f808d027232ac4d789b9197e2274026839f074e0f340b5816f08562bd401181a518d62adc5b285ed010216d46cd832a809b0f740c78185084610a41da81a515ea2adc1be80c31cc100161a790dd00122ada001cbbf005e220c069876d0ee208f439082fd009a02fc3c980c7177a0d2c7e086f3043e03144108b87000602b46bc800480072e845a8809f135e20845c38c65011a000c7c8867d13ca136430b8c0916c9000e26184610132372c0019054818b1c843c986f3092e02fc58680c7177a02bc06240d38e420bf4026802f017e2c343c980c7177a1f9437984970ac61644062c00f1eba2adc5bb834f01b64242026c7930ede1f9401ec53b0ea500be3908793018e2ef4069802f007a1dbc2c687e4807b2ef406380d3005e1c841a5804d0ee203a4390802f069601343b8823d0f261bcc062803d011903160628d51013304ec309404d8f261f9435686a50b0e0234160804c807b472c6a8402f90fe1f7c3ea82f305f21e4c06b8069005e39fc046402f8f261c8437a82f90f26035c8198b8700d20bcc17180bf161a2cf41a48bbf0e42080c10f8259005e1d4c593853d0a2e00f40a186f3007a01ec40089af18ca039433780f30b9a02842ea80a30131039624b8b770986141c2f88fef2121026604c8b6481af0be4390879300ca039406b875281cb0bcc0468e9500ca1c8402640d3817e1c843c980d305fa0be417980e700d2039404684170b0e2efc4118b2701d203ac09886bc81d706d47a79209073d03963c9872101ca1bd2074d0851aa1039e3b7858d0fc1039605f80d305fa0bcc17c8721018e087c12b825104b22ef41718b0d167a0d241018bbf005e2c9c65589af135a324465f8be301ca1d743b7823d0fae06ac0748af501ce085c5bb86170cde1af2074c1ab079a361c47f86bc81cf2c3401183270146034406d8129156d03963c987530fc214ec06b402f9de224a401740d38e421e4c0638bbd0fc639cc3f485870696023406987710f261d6c06bc0c51e51034e39087930fd2161c3f1875d047a163c3b68ba1069602345a887711ce602fc586874f0dea06ac386821f057e034c59e9103135e32dc68d8b650c7a183c6a840c78e321e4c39080c70de9034e03c80c90525031e38c890f2116215c3c98721141e08f43b882fd1ce61fa42c38223011a031c37940c99d060fdc22740c7818a309c15f8e8307ee3042062cd1f1a4d02fe11287211f8102c63cf879d011902be25b8ed6815b01f490581310e4208ba055cbbb103a2ef2054c2b304b5029e1b48f12814b1e6c7ae409f8e1a1ff204dc37f1945024610689b518321c24371408da06a3dfc000847b10422412044c73318e5020e6a890831b961e4c135404180822dd203fcd8d100101c61a48c6080df2d943128bbe80db219464987fc80bf21f42f78b6880b722fc0b7854908be299c034405789223a4a028c00115fa2cb45c08b7f0f2a0752027ca7f00022a6a026cf290f26)))) (q (q (ReplayFast.packedGroup 6 0x13c4594179809e22ba0b2c04f1159053e02788aa8297013c60d414981ca18ba09cca070a7e073a08ac73509f904463ad856b01a5005643a800106f60f1464483f902223a1c22581ad05f6052c00a80bb004504461e2811481ef208457e8001103a2c3206dca5710422904000881d14b5032e3c186e88193043c14882ac818b0574524882e81630a4414481430272145c03440ad80f201ec0dd80ac81230ce419983730859022e3f781cc80e71c943d2811310da06ca037c7f115c900e601c8aa910422ad201cc06f104200e4596834715f901be5ba8b3b02762c2c06d83471b4d00e64108fe116ce00e457e8c55018901b643981951c321e840d04067801e01a2027ca9700ce20dc410804e80cf207454d40658b1a21fc07b840301ce023435e854d030101863cd81b280af0edc34b400380062ee2006ce6320be3544006806500ce01b4503805700c24212033ce6320be003403380659aa218dc0394061878e053a02ec521092244ec842400d80c22d947b48d5120be398c20d81c1177a2e545dc806f001a01740328ba100061ff463389af136a11946328c190b3e028c0e08bb9177a35440328ba1000601b4503814900ae2eac324872d0f06039437083f7028e1c0c0c88089892e28bc050406d8a323a0c03481e503123a840a74065800e318c46080571efe14641fb865680bb417c6a881c11772398c5de83c900ba000c0f58ba080bb398c1e4905f1aa22ee40f5806100de2d940e08bbd172a1ff44d78c650b3e417c7318d5100ca317c58683c9028201d4031841b1ed22ee40068a5b15362e840368af51972198477f805c80db1ff44d78cb703d21b24419823e801b07045de8a2114b62a6c3ae811b047a2e840a880031aee319c0368477054641b40ee800c80c3354482f8e6300c22ee411e863b00e705041e481b080cf08f45dc406183ca018428c851f1d0606240464061940e070a02bca0700ad010e1c0887b05fa1ccc04487f104ee072c033402f9706219c596402d970621945bc4023863a1fd40fd400d8ffa26bc6328f6718ce02cc80940078fda00045de8bbf000e059430b800d172a2ee48459063135e3194731905f1182318c7bf8407028e1c0c891864b0c0a45340bf801116ca2ddc82a8da1146e1194051849708c60282006c0012202000400390830c6e421440882890c12147c0e283a4800f0004016800d000e2efa006c00103820032003c0011772000400387f515e9001e000802d0fda2ef45d581650c2e008c00388572116421431982fb0ef22d943f587e30b1e1e0c5a88707100626bc632802f15ae07d4045402f975602445864007800239d4000802300862e5420d8b0d005a2eac0b286c30c2e288452d8603009e166441190631e822c9c4d789b5135a26dc63281db113625f40f780b11182318c046817307ee1c0c325860502fe1a5434b802f0eb22ddc82a905d020609e40308d0d1146001c77e8c1703b20722021c001210a18d443f82fb0ef21f8c3f58e970d5e247406480cb0119008e0008307005a059430b8603009e2cf41da87f316ca010c5de890100462e54842877900e5008e57a8bbf167a296c63089af197e31ac0114073822e1194745402d80020444877810902361e4c016807282cb00043fa8af503da0cec3f987ed177a05948e690dd06b62adc71081ef02220bf40f881f30fca1514324816f02d2058c22481790ac2159430a41f38fea00043f68bbd239a2bd408890dd06b62adc71080e5210507c617e908510fe17645078e970f7907be000811b210507b60e08ad706b22ef20f5cc63118202341fb88ff0e05079e390800c83cb0fd48d181df8a32195a0edcc65016502660b7816b0132148405041d78c66051c8f941cf803206f20e6cd51005244020e2c0c1080e02320e1c0572276372a0e0c7ef177e06fe6a8802902ad062e0c58014837b1d543ac856d0a4506ee1ce8407080a02320dac0bb014106ce4268c3b1095000e36187fb1dc61c040018baa836306c40b086110c2615ac04641b1828e304a0d7c84b109a102c05441a181ce041a0cbc1a1032e039c3d6810c832f06840d782df032e103404687a1022506be437884e83570b7c88e41a190de067c0cbc001032e2924415419f909a212c20580e6832f3414086412f8f42041e083884e80a7012c029858f0be23494283845d017646fc09740a98d0602a20cac8731c32039c42540c9836221fc3e5858d019106261fb89b283071c8411286f68163000482f402b844a379438f8e33191e063c04680b105a2222401584e90fc9060643a917282ff19f433c808c82fb1194769417987f60ff4046417781ce21420bac8750f3605fa0b8c6950d2e14cc20f41658e36003204dc1b910fe026a075c56b01d50576592815782ae44020adc9371b39056605180a082af00045244155899e16720a9c863040d015e0008056829f0004430406d8c4a01b20a6c0012189020e041910082931e4c317413d8f4a1d4a092c1910249003e09e800e8287050c00740b98172003a05ec0bd001d02ee05d800e819b052400740938126003a00bc0170199052e00b814c802b00540a640ef90ee267c077413f96c620845aa413b970a2e4c3268b74826f2cb468a8aa88267059c0ae807482430d145df411f851e0b8208ecb931676069455a406f80de2e5208dc76d0002352c7984119a246) (q (ReplayFast.packedGroup 6 0x354476580ed16ce02a404340ed9d9602c4596803f170600bc5bc886b002a20044d78c91042e13341da8e2b054a32fc18689b712fa26b444d8d51010e192c34a85bb0a663662070cecb20a22922067c6db099a192c05481d916cd007601f8b83005e2de40588b2d10d60d5440089af197e1d746578b7f076a055c58b8b8714022df4016813d003a2bf428483bf020e007c15283dd07ca06040b280870366269432580a90af22d9c24e878f0abd02ce01f818d170502c65c08d5101622dfc0cd80c481631d0c082409b9fc6246c14780a8805b055c58b802d02ea2e02016c09b0c9603b45b3803f170600bc5c2802d002a20044d6889b1f3e0c7c04d864b01da2d9c01f8b83005e2cb40588ae501662e141da8157162e102401680150672089456387f31e5e2dea059c03f005e2e140168b83002a20044db897d135a226c4d78c9118ca2de45008b55003602cc68a81370b7a3d0410b82450f1a038415288cd029d02c65968157162e102401f8b83005e026c0768b85005a005440089ad11362d9c3258b790fee006c2de8d9f01a2033c55440a78fee006a04dc18512361e6c5c040678fee2b92032d2110379017e16f81930ae60232029c04d0ea5014643f8851054205da017c02f1701013614782890162023428989e300cd00f62a3803c80870fd4026402f80862e1200ac053002a014419d803f1706215c42c802f17022e1c07c8afd069e0d345548ac70372026c17e8faf00ca0f3a029c0c500a2017c0288015014e0cec01f8b8300a62aa41b0834f165a2bf41e283f3170221fc638405380a20054053803f1706014c57e834901e62cb2029c051002a029c19d803f17062e040298b410e1a1ff44da8c19025e0682079c1b9078a3ebc5c040a7807e2e0c563836306be0d345548b2d01e62bf200ac051007e2e0c0538ac706c60d7c5548b2d1702292400a81a0814f014402f8051067600fc5c180a70dfe1c343808b4116fa06fc57e8f55025a3d220dfc03f17060d241a78b2d00122aa2053c03f170600b4028833b0ffa26b444d81bf06920d844118afd15522c5c5c08d510812314c05383330c963e7c5b341bf965a014419d8b8105fa29246a883c507f221d4225405180a22b920d0c81d170d0146082803f17060d0c1aa874300a235420cfc0e71109065e3fb8b54831b1c0409a4185962e055e4118b848087010c524413790ce18b41aa8117100214dc70f89ae825f20dc204836715720cc471980e7040638f45d5800116f904b619788d480172eec585800b1569049e10983e5064504260b288211401007e4dc889d135a2f8c1f3801f0849010e6a88ecb10e61e5402140f383720da41e283f3089a21fc0794107869226bc65f830d137222744d68be3114e0ca47558179012a3e72063c0c70ead040e04a832481f7386408080a9020d03b621380a881172d8c00d8c0880c3018404540c78a3e023204bc1a112a101ce00087a50dea1bcc25b84b301a60b5404b406f88121a42030cbb7105621b438e806080bf1fd45bd40538e6a014a021c19f1aa100fe5c0810d007e2b1c3f88ae500862cb41a887ed16f6078c5c28d5110da1e544f0884d1046057470c80c70812159457e8f6d077e1c744848b7d17c60422021cb851aa2010c5bf819b02ad010e3f88ae5007e2b1c02f8aa906ae1fb45bd81e3170a354443680431bfa26044c48c2f18ea30cc0ae812f02ea03ec0968b7d0f0636dc57e405f8fda2dec6bd8b411aa21fbc5aa8475032e006c01f8ac70fe22b940f18df700871fb401f8b811aa22b1c5bd886d0dfe1c140308b7c807f1fbc01f801b032e06fc5c2403f807e1fbc5aa403f80de1fb402f8aa90206399c0768385026e070401f8b2d1702282c02182fd024e11441fc80c4807f017c5548103007e17945058b80807f2e140768b7910d204dc0e087ed16f6017c55481031cce2d0423a8b670b3a254c4ab889b138a085c4118b81007e04bc039864b03b104de40e8b8482072e044368d5081db017c55483771701017e4e4830702061fb45c2813701da0e9c1d7815d030a017c3598b80830b0e040c2887107f21134723839e830b2e142cc81be81db2e1409b838112b60d0457e810d1aa203140cb887101f6406c0768a2701d104de081881d0382065c09b8b78825f0574870812f109504b6204884d0ae636541758191031a234a095c795170103ae42680eb0ea504960d08468821308345fe904d07ba42ac0e0408f8812023c66940ad97d20282022cb930c062dd409d917b01b21e6c24b80448083010400c814700f2049405683f721e6079427840ad800204943fb80410032051c041819318f2420a041c14700f23fa41cf84f101320f6a020c7f303ae051c000810903d2184459f8fe9051206140c7840707ee02b442d83cb117e0ad43f7852b0b6216943aa8bcb014217343c181d1040604ac020881d1772020c0f5412b825a04ac12e838883d72ef45d08c57175507a60848193032207968a68f9703bb051c1cf8fe90a32448c04c806883b7033430941d996fa34345a0417187661daa06dc1ad029d013e06d804f02e1035e02780db01ad073e06d804f2025073606d804f1a61072606d804f0ed1071606d804f03d1070e06d804f1eb106ee06d88868367036c0278bd0835b013c06d88b68343036c02788928313036c02788b080d7036c027806a8303) (ReplayFast.packedGroup 6 0x6c405183a71d06069c59d890f15e60d545f7402d8c9602242dd4009803a35445df90871776287403d807d0aa21e5c631851f1d7600245cf86150c2e37ec56a864b0cd205345c987fd135e26dc65b897d0d2a0ef477f861d02a21d745b18d771a36056c0f0802c801300745df908700ae2c2c6a88bbb220201f4038851f0c2a19a45c9807b029a192c5ba8c63173e3aec1de8eff0e5a18740b7875d16c637cc0338ca901a203fc71b807f12c20d0c65b8af31a3600245a74067803a2d8c6a88bbf210e3aec1de816902da05bc77f80571616079c03e807b0a3e18540a686172202318c5dd8df3014232a476982fd08ca236c74c8117086e0d3c7308ab480af35448808bbf00c20394027808d0a3e01e402b86690c29015e00e8bbf2202354403080e5009e023428f8c2b00f23aec0388b75177602fc5d48c63173e1c0442f906900ce359424b91b7135e26b42c28cb711363a442de80d11dfe18743ae8e3900ad01e60a083bc80e305fc6bc4067803a2eec5df885f16ea41a42dd8d8b1ac9018600e80bf17522eec03c84070082051c381839f22463fa4325866d032205fc42f81dd01322dd47cb823d00d215242a28057146e16ec19d8965066e306410180cb0ea5015e00e81e7092e46dc51781150a02028409185fa809f0a3c202809c807f00745dd8ab516760d845ba8a1d0002005401f91291726047409d88011b3e26b44db89b90c3e186c44d897d113a06642de8e2701b21a6c06a8497009e2ea468684a5005a15f46a4894d035a06ec107827b1169013e3cd8182807f000403680c4803b00740ae882300c100e606b81b2806f0a4445f8138805f03c45ff40298c72372c74186a0803b1fbc00e401f82de0f6a00ec02900c2208400a401b83822ef200acb851aa23b2c095803900362df4524801d15ca35447658015007e2e0c0178b7901622cb4435801f02e62fd42068b67010e200432588ff135a26dc6cf81a717c6226c4be8aa90a5234342dd8695006e129c57e857d024e025a01cc01d15ca00bc053401f803a2b9400f8196805b05946be401f80362df400e8ae51aa2292400a803f170600bc5bc80b1165a21ac6308da1135e26b44db8c6519222f8c4be8039011a154400f8b670fea1e345bd8c0920063bec0168021024e192c082403994923544765828f0816135a016c1ad129a06cc0588b2d005e2de400a803f170631844db897d135e3244632886b1812400c77d80570346042200fc0b1165a00bc5bc8015007e2e0c63089ad17c626bc632801d15ca35447658a490d06246c7918afd07ba0c9406887f50ba62dec25a8c091681006e01f8b831aa200b457e80b1165a00bc5bc801f16aa01c44d78c65002a21ac00d8da101463b2c3d28a49003a2b943fa8b7b1ab630245a08b81014a02bc38f8ed718fa11ec03984970966080c10f8039028602b200fc067003b35447658a49002a00fc5c1802f16f202c4596886b14020ed440089af135a32fc44d830d003a18943158629003e15440798095005a2bf408383dd010e192c06781791192013c5fa8b671ee2361405b4095805e007400d8b7d01662df4079801f0aa200bc0588b2d002a00fc5c18b7910d620044d6889b136a30646a88ecb1492311c5b38bf5009f356c046401f9aa23b2c0958ecb005e00fc5c1801516f202c4596886b100226e444e89ad11360ed46a88a49009e036c04a842b1f520f7416181ad003e05ec57e85bd12362d9c6ad87b4812b28040178b79003a18a4315804f019e05e446480db0c4a02c459683b5002a00fc5c1886b100226bc65f830d137222744d6889b17c63544524819d034a06b405b82bd01c63dc404a8b67064e02a408240cf805e007400d80b1165a005401f8b8316f221ac06740db805e2de400e86290c56006c0588b2d002a00fc5c1886b1402053c067c2430269013e0178b79003a18a4315803f170600540588b2d10d620044dc889d135a2f8c1da8e2b1aa22924500864b0d1e246c2158fa91a922bf473583e701b5007601f8b83002a00bc5bc80b1165a21ac40089ad17c626d460c89af19220ed46a8881f1d96292440e82170eba03cc07080ed168203e4081847b003a192c48d8afd003e013c5be8ff5027a0f742b488d104060ba2027c707024e06240358971134a19943c88a14803b03cc0588b2d007e2e0c0178b7910d6005440089af1922085c3ae80e101da2d0407c83b51c560a9465f830d136e25f44d6889b17c6354440f8a49103a280478b8fa3009e071400e80cf024e041648d8afc820703cc0588b2d007e2e0c0178b7910d6005440089af1922085c3ae80e101da2d0407c83b5197e0c344db897d135a226c6328d51103e292440e8bf516ce040c3258f171f461a542dd8d0d02aa0072081cd5114922fd45b3840d02e626b45f189b51832207c765881d002a02c4596803f1706246c7fa8afd16fa049c383806b038e285207cc03f170600540178b7901622cb44358801136e25f46a88a490aa215e4046869517ea19445b340f39aa204ac76540ed81622cb41da8015007e2e0c0178b7910d638ac40089af1922085c152875d197e0c344dc889d135a2f8c6328d511492280407080ed07ba10242068fa902e2108c7558afd08f6067473588d1020615440d481c3035a3c22076c0b1165a00fc5c1802f16f221ac00a8801135e324410b875d01c2))) (q (q (ReplayFast.packedGroup 6 0x2e00080c51aa201b4005800d81f621543ea811f0151002e00a882116ea04ec4518a1d16ea311c0a5400990ea0fe41e482fd00a200c2003c01d000200544108b0b177603146a8820303362cec002c34917ce440a001c01d000200544108bbb018a354400c829100de30ac16286910222034c58585610eba15041ee83f916760d240028075074e00dc08781a702ce2bcc0018007173e146c13480b517521c04881823f135a074c5f18a050215001e00080c5002a208479882c4800b000400a8821018a35440378b0b0d2230ac00c829101a604441628f31003a15840008d51018a0fe40c581630266000c00a882117762cec1a483dd0eba2e7c28d800700121f340028ba90e02440c4d789ad196e2f8c364832303a606da004c01d0aa2000400a8821177628746a8810119e204ec5ba8ba91aca1cf44d68be31136228c0e6400790e61af2001c01d10ae1af48944001800244040018147000e033414880090eb6135c16289210a3e010c8a48416801300048808003028e002a003c0012202000c0a381410a42001c30680090017039408940099cae3082003c0012202000c0a08607092208f40894003801600040048029103a006c2908613000e2e840018c790c9644041d2839f051e016c45f817f08c61d4c5dc8b77092e1e0c3c98dff1755002e00e8001001200a440e801b0a42184c0038ba10006185c63c910100be064c72b875b0c3a42141478b652116004c0be8c668013007400091010016005c1cf83a300ea0a240d8908521160084004881d001a007a010c193031e185445d80a0803f00740009101002e0e8c1448075036242145f9908b1b96185c1cf8161103a006c0038b65167a2e8400187fd18ce26bc4db847508ee3194648897d0b3e400c05180a1031e02342a8851f0b2e008200bc00b0002440400b881d0076009c00e80012202002c00b881d0076243c00d83a715ea007c06482c500ba05bc08d80f700c22e840e98003047d007e00e80012202002c00b881d00761254487802d003e01dc75d802f018202340c98191010500be75d80770002207457a8b3d003603dc01a806902d602840688191011a0a3c1d283dd005d00d614482b90ea9007e00e8001002e207457a9101001600ec487802d00360e9c00f88bf000e00d41448fe91742028c3ab83dd0006028428f87ff01a240b44d6808d17c6030419480f6807700740008e83001a14648458c2b0c6a076a016c01d0002005c40e801b220200b48e683c7001a015c842908a805b00040059101078a009e0d383cd0a32032439681da802f0074005800122022eec00b8b3b004e0d841aa8349156a2bcc585805d007606d2013c01d0002005c4878bbb0016440401381a7079a14646b380c903b62d8c30b8615001236840c88158802f002c00091011d0614646158016804f002c0009101005a030402e803b014205ac0138969072a101c063403b80024404005805d018200ec04680091d75017661591230a3e4522016c01d167612545798bbb074e002c000910102422c2c016805d01920b14031816f0eba046c3c08269173e079c03081d3039608fc3808fc1175101860009101224642dc654861080bb00745dd80a100830344017cddf1a1100b60b5802712d20e543aa400b803a0004880802d0a32147c3a8874d074a0e8c84c80430356017c1d381a7011a243c02084070d26184430b816f003e1b4401780a1014600d440e800a806b000400d800715ea2e840018c36805f0074000910123de00bc40e80070ff100be00e82030d26243c5dd8bbf16762c2c6ef904c805b185400e8001220200b42b9811903b6185c8428dcb2116017c1d2839f051e05fc05580110142028c005881d001a2d947548b3d1b4202ec1b08ab6805b0a241d182b90eb100a629080290c2500265db8001220200a401686ed047a03340049051011900b6880816f02c6058403a8009011900a600091010a4200a400e802d16ea148400c8617000244045df8bbb002e31e459d890f0c9600bc02081930cda061c0c88b631726367c1cf8083156a22fc02d875308c61e0c24b85bb11b228dc0a988c301460cec1af8b0b136e04a456a80610fea012c01a402f98f200640009101005e395c30e908500f20122017c0e9210a44cc02e828905720b7c1d0402d8a4200640009101005a005c63c867d02fe0a3c06091a30eb622fc01783a0805b14840009101005305040a38149176d005e0009101002e015c014802c80af3aec309804303bd00b65b18001220200b402b804300122eda02bc01d0002440403880d117762f6c1cf83a50cae2bcc1d3828f0a7e396c30a8ab50c9605fc8df8b7516160d0c03f402d800244042908c7900f2064402180570025005e000910100ce00a401680710c2e005a016c02d0141015e14791a30a9a2f32016c0012202019c03c804318f201c401683a5051e05fa016c01d00ce2dd40009101177602842908c790c9601e4021839f17b6016c01684631186125c4db8057146d01e663c8001001219a4447811b1b49005e000910102da002c63c801717b6010c02f8669010901c600e80012202243c8458719210a00240218fe8801700745b18bbb0146167c63289af2202368402b80bb156a002c1b08b3b07e62f6a02bc01d17762bcc782834301ea2c2c02b8bb680cf007400091011776184c28c85210142) (ReplayFast.packedGroup 5 0x2212004c0011aa2215400e8001000a1d4c0628755051e3544206808d0a26147403280151042246c5858bbb07f22cec1a4856907ba000c026884b10ae00245ba800b135a2f8c1928c0b01a2003455a400b803a215c00a882110022eea004c5d301a23782003c01d000a000400a8821177603146a887550ea60a3c0048b3b000e246c5858349001606bc5fa885510ae1fd404683dd15e615a402085d28017007400080151042002459d8bbb1aa20314003891b16160d24002875500061d4c026828f00160f74206808d0a3a144c03287f51096215c40089ad17c60c9489780d1001b02e4050400b8002354442a80078002354406280050eaa0a3c05480e70ea615ac024840d065600544108009000601341cf83a70952007400a8821177644a40628bf3167635441aa8c6d1c5626b40e9889b0db2001c39580448013000406280050eaa0a3c6a8800b01520022005c0011aa203141fc80550225002600e8001002a20845dd80c51aa200143aa80030ea601346448af3051e0024585834307f2039c2b580490022003447f83a71d06145c005400d803a3f446bf400b900226bc65f8159061900261fc831f1236227c0778ca50f6a011a002c001002a208479880050225001e00e884d033e2152002c001018a3544002801d032a066c8944005803a1dc43b7823d000200544108b9f0eba000c5dd80c51aa2001418f8409123607540ca884d17e61f340048ba90016013c3da803f1aca0dcc4d6833311360344003400b803a2eec13481a719a63f8c04d815f051e008c1188369011d002600e80011aa2031448d831f002a20845dd8c6f048204c41348dd9034e23fa002c01d0ee21dbc000801510422eec0628d5116160014036817517e62cec1a4800915aa23ac012834b1e52125c6268203000200544108d5117c6226c19180d907ba2dd47e98ff4801300740008015104203146a8817516762e7c3ae8bbb04721c3c6818269135e1fdc65b813f0d8e00cc38f8072800b0074000801510422c2c5cf8bbb104e1d0c5d48005001208e41a6820d00b2389462b89ad0ab60b2c3c88be3134a0c9c0bd806a80130074000801510422eec380823d018a3544413874315aa002459d834922060f941f389ad1136002c7128c570ab60492005c001018a35441ee806d17e60054410820306420034003c50d16e9001600e8001002a20845dd8ba90e022c2c11e81510eba000c50e80c51aa2445c56a800700122cec1a49103000a26bc4da89ad1372084c1088cb718322f8c44d889d0d921b1c19286fb01a2002c205840d011a15440078b7501be037401c400f82a228746fc8093001e02840e7808116c5)) (q (ReplayFast.packedGroup 4 0x1bfc38086f31751000e00e80011aa20314004800500161d5414780a901ce1d4c2b58049081a00544108bbb0a2e003c00187fd04ce44a2001c01d135e32fc00480011aa20314002800b0eaa0a3c05480e70ea615ac02482890a2e01a423080151042001c5cf8bbb01d6000c5d486f311fe0e9c1e481a71676221457983550e4245841854003803a002400280011aa203140058755051e02a407380eb0c9600544108bbb16ea26b444d8bf301b21d4c2b58049081a0a2428b8069002211540078007173e000c50e86db042a46dc0068b0b1b0a006455a8ad5003a061c47f816b034e05143fc400d803a329419c8091110a00fc118400b800a1d4c00e80011aa203140028009001e0054410842101522dd45dd80e717e6192c0038b9f000628742b5832b0a460124008803d081a061c47f8013001626bc4d68c651136036424b8017175200348bd8215094a2c2c6c28ab500322b5402585010e6a044a00cc34d0391005e00a80d9092e108437982e9002e2c2c65283330626125200bc31f1b0a08bc55a825f0e4e09845a78129017a022a005c01d0002354442b801510422eec0628007173e00143fe8d650016027c6fd8bb717520cec5a7819b005603f2009c84d1aa1003e0008005000603140298754801b007419983390462030c71a82570fca) (ReplayFast.packedGroup 1 0x8680011aa2000c3ca811280070074000801510422eec0028007173e002c3a984610006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1846902 : (runProg 6 (evenMask 217) (s1846902,get4 s1846902 0) p1846902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1314 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2715 := (m.upC 52 0 [54, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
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
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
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
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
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
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  intro h44 h56 h58 h59 h61 h122 h126
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1846902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3075 u44 44) u58 58) u59 59),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z897,Z3921,Z897,Z897⟩,Z1569,Z2275⟩,⟨⟨Z315,(R Z3311 u126 126),Z315,Z315⟩,⟨Z1032,Z3998,Z1032,Z1032⟩,Z1722,Z2424⟩,⟨⟨Z526,Z3519,Z526,Z526⟩,⟨Z1212,Z4070,Z1212,Z1212⟩,Z1848,Z2649⟩,⟨⟨(R u71 Z714 71),Z3775,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1419,(R Z4136 u56 56),Z1419,Z1419⟩,Z2038,(R Z2805 u126 126)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u61 (R u57 Z3111 57) 61),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z929,Z3937,Z929,Z929⟩,Z1591,Z2335⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3351,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1073 6),Z4016,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1754,Z2465⟩,⟨⟨Z567,Z3598,Z567,Z567⟩,⟨Z1339,(R Z4086 u56 56),Z1339,Z1339⟩,Z1895,Z2680⟩,⟨⟨Z752,Z3820,Z752,Z752⟩,⟨(R Z1478 u125 125),Z4152,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R (R (R Z2141 u41 41) u44 44) u58 58),Z2840⟩⟩,⟨⟨⟨Z141,(R Z3236 u59 59),Z141,Z141⟩,⟨Z957,Z3961,Z957,Z957⟩,Z1629,(R Z2376 u126 126)⟩,⟨⟨Z454,Z3390,Z454,Z454⟩,⟨(R u7 Z1116 7),Z4036,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1789,Z2487⟩,⟨⟨Z616,Z3653,Z616,Z616⟩,⟨Z1378,Z4104,Z1378,Z1378⟩,(R u70 Z1941 70),Z2699⟩,⟨⟨Z790,Z3874,Z790,Z790⟩,Z1505,(R (R Z2195 u44 44) u59 59),Z2890⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3271,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z987,Z3980,Z987,Z987⟩,(R u65 Z1679 65),Z2401⟩,⟨⟨Z495,Z3470,Z495,Z495⟩,⟨Z1158,Z4052,Z1158,Z1158⟩,Z1827,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨(R u70 Z667 70),Z3718,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1394,Z4120,Z1394,Z1394⟩,(R u71 Z1988 71),Z2759⟩,⟨⟨Z858,Z3905,Z858,Z858⟩,Z1537,Z2257,Z2906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u122 Z3090 122),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z903,Z3925,Z903,Z903⟩,Z1573,Z2311⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3318,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1039,Z4002,Z1039,Z1039⟩,Z1731,Z2433⟩,⟨⟨(R Z550 u44 44),Z3563,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1286,Z4074,Z1286,Z1286⟩,Z1852,Z2656⟩,⟨⟨(R u71 Z723 71),Z3783,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1423,Z4140,Z1423,Z1423⟩,Z2048,Z2819⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u61 (R u57 Z3118 57) 61),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z937,Z3942,Z937,Z937⟩,Z1612,Z2343⟩,⟨⟨Z428,Z3359,Z428,Z428⟩,⟨(R u70 Z1086 70),Z4023,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1768,Z2473⟩,⟨⟨Z574,Z3614,Z574,Z574⟩,⟨(R Z1347 u59 59),Z4091,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z1905,Z2684⟩,⟨⟨Z761,Z3830,Z761,Z761⟩,⟨Z1482,(R Z4156 u126 126),Z1482,Z1482⟩,(R u122 Z2157 122),Z2845⟩⟩,⟨⟨⟨Z164,Z3257,Z164,Z164⟩,⟨Z973,Z3966,Z973,Z973⟩,Z1634,(R Z2381 u126 126)⟩,⟨⟨Z468,Z3415,Z468,Z468⟩,⟨(R u7 Z1129 7),Z4040,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1797,(R (R Z2563 u49 49) u58 58)⟩,⟨⟨Z625,Z3670,Z625,Z625⟩,⟨Z1382,Z4108,Z1382,Z1382⟩,(R u70 Z1949 70),(R u61 Z2715 61)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3878,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1510,Z2214,Z2894⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3280,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z995,Z3985,Z995,Z995⟩,Z1696,Z2410⟩,⟨⟨Z504,Z3479,Z504,Z504⟩,⟨(R Z1186 u56 56),Z4056,(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1832,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R u70 Z674 70),Z3724,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1404,Z4124,Z1404,Z1404⟩,(R u71 Z1997 71),(R Z2776 u56 56)⟩,⟨⟨Z868,Z3909,Z868,Z868⟩,Z1541,Z2261,Z2910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u122 Z3094 122),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z913,Z3929,Z913,Z913⟩,Z1579,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3327,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1048,Z4006,Z1048,Z1048⟩,Z1743,Z2450⟩,⟨⟨Z554,Z3569,Z554,Z554⟩,⟨(R Z1295 u58 58),Z4078,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1880,Z2663⟩,⟨⟨(R u71 Z730 71),Z3791,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1428,Z4144,Z1428,Z1428⟩,Z2059,(R Z2830 u56 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u61 Z3166 61),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z947,Z3950,Z947,Z947⟩,Z1616,Z2353⟩,⟨⟨Z437,Z3376,Z437,Z437⟩,⟨(R u70 Z1097 70),(R Z4028 u56 56),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1774,Z2477⟩,⟨⟨Z578,Z3620,Z578,Z578⟩,⟨(R (R Z1370 u89 89) u123 123),Z4095,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u6 Z1920 6),Z2690⟩,⟨⟨Z775,Z3860,Z775,Z775⟩,⟨Z1492,(R Z4160 u126 126),Z1492,Z1492⟩,(R u122 Z2162 122),Z2850⟩⟩,⟨⟨⟨Z190,(R Z3261 u125 125),Z190,Z190⟩,⟨Z978,Z3970,Z978,Z978⟩,Z1638,Z2387⟩,⟨⟨Z474,Z3427,Z474,Z474⟩,⟨(R u71 Z1144 71),(R Z4044 u56 56),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1803,(R u122 Z2581 122)⟩,⟨⟨Z633,Z3696,Z633,Z633⟩,⟨Z1386,Z4112,Z1386,Z1386⟩,Z1958,Z2742⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3896,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1519,(R Z2221 u123 123),Z2898⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3297,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1000,Z3989,Z1000,Z1000⟩,Z1704,Z2414⟩,⟨⟨Z512,Z3498,Z512,Z512⟩,⟨Z1194,Z4060,Z1194,Z1194⟩,Z1837,Z2639⟩,⟨⟨Z682,Z3754,Z682,Z682⟩,⟨Z1408,(R Z4128 u56 56),Z1408,Z1408⟩,(R u71 Z2003 71),Z2783⟩,⟨⟨Z876,Z3913,Z876,Z876⟩,Z1560,Z2267,(R u122 (R u121 Z2976 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3098,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z923,Z3933,Z923,Z923⟩,Z1586,Z2330⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3335,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u6 Z1060 6),(R Z4012 u126 126),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1748,Z2459⟩,⟨⟨Z559,Z3575,Z559,Z559⟩,⟨(R u122 Z1314 122),Z4082,(R u122 Z1314 122),(R u122 Z1314 122)⟩,Z1886,Z2676⟩,⟨⟨Z745,Z3811,Z745,Z745⟩,⟨Z1462,Z4148,Z1462,Z1462⟩,Z2117,Z2836⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u61 Z3225 61),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z951,Z3956,Z951,Z951⟩,Z1621,Z2360⟩,⟨⟨Z448,Z3384,Z448,Z448⟩,⟨(R u70 Z1103 70),Z4032,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1780,Z2483⟩,⟨⟨Z609,Z3641,Z609,Z609⟩,⟨(R (R Z1374 u89 89) u123 123),Z4099,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u6 Z1925 6),Z2694⟩,⟨⟨Z784,Z3864,Z784,Z784⟩,⟨Z1497,(R Z4164 u56 56),Z1497,Z1497⟩,Z2188,Z2856⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3265,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z983,(R Z3976 u126 126),Z983,Z983⟩,(R u1 Z1647 1),Z2392⟩,⟨⟨Z481,Z3437,Z481,Z481⟩,⟨(R u71 Z1152 71),Z4048,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1823 u44 44),(R Z2590 u113 113)⟩,⟨⟨(R u6 Z651 6),Z3712,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1390,Z4116,Z1390,Z1390⟩,(R u7 Z1976 7),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z850,Z3901,Z850,Z850⟩,(R Z1532 u126 126),Z2253,Z2902⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3307,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1004,Z3994,Z1004,Z1004⟩,Z1715,Z2419⟩,⟨⟨Z521,Z3508,Z521,Z521⟩,⟨Z1202,Z4064,Z1202,Z1202⟩,Z1842,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u7 Z697 7),Z3759,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1412,Z4132,Z1412,Z1412⟩,Z2016,Z2792⟩,⟨⟨Z892,Z3917,Z892,Z892⟩,Z1564,Z2271,(R (R u122 Z2998 122) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z3076 u44 44) u58 58) u59 59),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z898,Z3922,Z898,Z898⟩,Z1570,Z2276⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z3313 u126 126),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1034,Z3999,Z1034,Z1034⟩,Z1724,Z2425⟩,⟨⟨Z527,Z3545,Z527,Z527⟩,⟨Z1213,Z4071,Z1213,Z1213⟩,Z1849,Z2650⟩,⟨⟨(R u71 Z717 71),Z3776,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1420,Z4137,Z1420,Z1420⟩,Z2042,Z2806⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u61 (R u57 Z3112 57) 61),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z931,Z3938,Z931,Z931⟩,Z1609,Z2340⟩,⟨⟨Z421,Z3352,Z421,Z421⟩,⟨(R u6 Z1074 6),Z4017,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1757,Z2468⟩,⟨⟨Z568,Z3602,Z568,Z568⟩,⟨(R (R Z1344 u25 25) u59 59),Z4087,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R Z1900 u69 69),Z2681⟩,⟨⟨Z755,Z3823,Z755,Z755⟩,⟨(R (R Z1479 u89 89) u125 125),Z4153,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,(R (R Z2143 u44 44) u58 58),Z2841⟩⟩,⟨⟨⟨Z161,Z3245,Z161,Z161⟩,⟨Z958,Z3962,Z958,Z958⟩,Z1631,(R Z2378 u126 126)⟩,⟨⟨Z459,Z3410,Z459,Z459⟩,⟨(R u7 Z1118 7),Z4037,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1794,Z2541⟩,⟨⟨Z618,Z3656,Z618,Z618⟩,⟨Z1379,Z4105,Z1379,Z1379⟩,(R u70 Z1944 70),Z2700⟩,⟨⟨Z791,Z3875,Z791,Z791⟩,Z1506,Z2201,Z2891⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3274,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z992,Z3982,Z992,Z992⟩,(R (R Z1687 u105 105) u113 113),Z2406⟩,⟨⟨Z496,Z3471,Z496,Z496⟩,⟨Z1163,Z4053,Z1163,Z1163⟩,Z1828,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨(R u70 Z668 70),Z3719,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1395,(R Z4121 u126 126),Z1395,Z1395⟩,(R u71 Z1991 71),Z2760⟩,⟨⟨Z860,Z3906,Z860,Z860⟩,Z1538,Z2258,Z2907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u122 Z3091 122),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z905,Z3926,Z905,Z905⟩,Z1575,Z2317⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3319,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1041,Z4003,Z1041,Z1041⟩,Z1733,Z2435⟩,⟨⟨(R Z551 u44 44),Z3564,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R (R Z1291 u25 25) u58 58),(R Z4075 u126 126),(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,Z1858,Z2657⟩,⟨⟨(R u71 Z726 71),Z3784,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1424,Z4141,Z1424,Z1424⟩,Z2049,Z2823⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u61 (R u57 Z3122 57) 61),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z939,Z3944,Z939,Z939⟩,Z1613,Z2345⟩,⟨⟨Z431,Z3372,Z431,Z431⟩,⟨(R u70 Z1089 70),Z4025,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1769,Z2474⟩,⟨⟨Z575,Z3615,Z575,Z575⟩,⟨Z1353,Z4092,Z1353,Z1353⟩,(R u6 Z1912 6),Z2685⟩,⟨⟨Z769,Z3854,Z769,Z769⟩,⟨Z1483,Z4157,Z1483,Z1483⟩,(R u122 Z2159 122),Z2846⟩⟩,⟨⟨⟨Z187,(R (R Z3258 u123 123) u125 125),Z187,Z187⟩,⟨Z975,Z3967,Z975,Z975⟩,Z1635,Z2382⟩,⟨⟨Z469,Z3417,Z469,Z469⟩,⟨(R u7 Z1130 7),Z4041,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1798,(R (R Z2565 u49 49) u58 58)⟩,⟨⟨(R Z627 u69 69),Z3683,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1383,(R Z4109 u56 56),Z1383,Z1383⟩,(R u70 Z1950 70),(R Z2723 u49 49)⟩,⟨⟨(R u65 Z821 65),Z3880,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1512,(R (R Z2217 u105 105) u123 123),Z2895⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3283,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z996,Z3986,Z996,Z996⟩,Z1698,Z2411⟩,⟨⟨Z506,Z3483,Z506,Z506⟩,⟨Z1190,Z4057,Z1190,Z1190⟩,Z1833,Z2626⟩,⟨⟨(R u70 Z676 70),Z3743,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1405,Z4125,Z1405,Z1405⟩,(R u71 Z1999 71),(R Z2777 u56 56)⟩,⟨⟨Z872,Z3910,Z872,Z872⟩,Z1543,Z2262,Z2911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3095,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z916,Z3930,Z916,Z916⟩,Z1581,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z368,Z3328,Z368,Z368⟩,⟨(R Z1051 u69 69),(R Z4008 u56 56),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1744,Z2455⟩,⟨⟨Z556,Z3570,Z556,Z556⟩,⟨(R u122 Z1308 122),Z4079,(R u122 Z1308 122),(R u122 Z1308 122)⟩,Z1881,Z2667⟩,⟨⟨(R u71 Z732 71),Z3792,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R Z1449 u25 25),(R Z4145 u126 126),(R Z1449 u25 25),(R Z1449 u25 25)⟩,Z2061,Z2833⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u61 Z3167 61),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z948,Z3951,Z948,Z948⟩,Z1617,Z2356⟩,⟨⟨Z440,Z3378,Z440,Z440⟩,⟨(R u70 Z1099 70),Z4029,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1775,Z2479⟩,⟨⟨Z579,Z3627,Z579,Z579⟩,⟨(R (R Z1371 u89 89) u123 123),Z4096,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u6 Z1921 6),Z2691⟩,⟨⟨Z777,Z3861,Z777,Z777⟩,⟨Z1493,Z4161,Z1493,Z1493⟩,(R u122 Z2163 122),Z2853⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3262 u123 123),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z979,(R Z3972 u56 56),Z979,Z979⟩,Z1639,Z2388⟩,⟨⟨Z477,Z3432,Z477,Z477⟩,⟨(R u71 Z1146 71),Z4045,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1812,(R u122 Z2582 122)⟩,⟨⟨(R u6 Z644 6),Z3707,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1387,Z4113,Z1387,Z1387⟩,(R u7 Z1965 7),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z845,Z3897,Z845,Z845⟩,(R Z1529 u126 126),(R (R Z2222 u105 105) u123 123),Z2899⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3298,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1001,Z3990,Z1001,Z1001⟩,Z1705,Z2415⟩,⟨⟨Z513,Z3500,Z513,Z513⟩,⟨Z1196,(R Z4061 u126 126),Z1196,Z1196⟩,Z1838,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z686,Z3756,Z686,Z686⟩,⟨Z1409,Z4129,Z1409,Z1409⟩,(R u71 Z2004 71),Z2785⟩,⟨⟨Z882,Z3914,Z882,Z882⟩,Z1561,Z2268,(R u122 (R u121 Z2980 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3103 u123 123),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z925,Z3934,Z925,Z925⟩,Z1587,Z2331⟩,⟨⟨(R u65 Z396 65),Z3337,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1065 6),Z4013,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1749,(R Z2460 u44 44)⟩,⟨⟨Z560,Z3578,Z560,Z560⟩,⟨(R u122 Z1315 122),Z4083,(R u122 Z1315 122),(R u122 Z1315 122)⟩,Z1889,Z2677⟩,⟨⟨Z746,Z3816,Z746,Z746⟩,⟨Z1468,(R Z4149 u56 56),Z1468,Z1468⟩,Z2135,Z2837⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u61 Z3226 61),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z952,Z3958,Z952,Z952⟩,Z1625,Z2362⟩,⟨⟨Z450,Z3385,Z450,Z450⟩,⟨Z1105,Z4033,Z1105,Z1105⟩,Z1783,Z2484⟩,⟨⟨Z610,Z3645,Z610,Z610⟩,⟨Z1375,(R Z4100 u126 126),Z1375,Z1375⟩,(R u70 Z1935 70),Z2695⟩,⟨⟨Z786,Z3866,Z786,Z786⟩,⟨Z1499,(R Z4165 u126 126),Z1499,Z1499⟩,(R (R (R Z2191 u41 41) u44 44) u59 59),Z2857⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3267,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z984,Z3977,Z984,Z984⟩,(R (R Z1661 u41 41) u49 49),Z2394⟩,⟨⟨Z484,Z3439,Z484,Z484⟩,⟨(R u71 Z1153 71),Z4049,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1824 u44 44),Z2594⟩,⟨⟨(R u6 Z653 6),Z3713,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1391,Z4117,Z1391,Z1391⟩,(R u7 Z1977 7),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z852,Z3902,Z852,Z852⟩,(R Z1533 u126 126),Z2254,Z2903⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3308,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1005,Z3995,Z1005,Z1005⟩,Z1716,Z2420⟩,⟨⟨Z522,Z3509,Z522,Z522⟩,⟨Z1204,Z4065,Z1204,Z1204⟩,Z1843,(R Z2645 u123 123)⟩,⟨⟨(R u7 Z703 7),Z3760,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1413,Z4133,Z1413,Z1413⟩,Z2022,(R Z2800 u126 126)⟩,⟨⟨Z894,Z3918,Z894,Z894⟩,Z1565,Z2272,Z3052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3078 u44 44) u58 58),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z900,Z3923,Z900,Z900⟩,Z1571,Z2304⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3316 u126 126),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1035,Z4000,Z1035,Z1035⟩,Z1725,Z2427⟩,⟨⟨Z528,Z3546,Z528,Z528⟩,⟨Z1214,Z4072,Z1214,Z1214⟩,Z1850,Z2651⟩,⟨⟨(R u71 Z720 71),Z3780,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1421,(R Z4138 u126 126),Z1421,Z1421⟩,Z2043,Z2817⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u61 (R u57 Z3116 57) 61),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z933,Z3940,Z933,Z933⟩,Z1610,Z2341⟩,⟨⟨Z424,Z3353,Z424,Z424⟩,⟨(R u6 Z1076 6),Z4018,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1760,Z2469⟩,⟨⟨Z570,Z3609,Z570,Z570⟩,⟨(R (R Z1345 u25 25) u59 59),(R Z4088 u126 126),(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R Z1901 u69 69),Z2682⟩,⟨⟨Z758,Z3824,Z758,Z758⟩,⟨(R (R Z1480 u89 89) u125 125),(R Z4154 u56 56),(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,(R u122 Z2155 122),Z2843⟩⟩,⟨⟨⟨Z162,Z3246,Z162,Z162⟩,⟨Z963,Z3964,Z963,Z963⟩,Z1632,(R Z2379 u126 126)⟩,⟨⟨Z460,Z3412,Z460,Z460⟩,⟨(R u7 Z1120 7),Z4038,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1795,Z2560⟩,⟨⟨Z619,Z3661,Z619,Z619⟩,⟨Z1380,Z4106,Z1380,Z1380⟩,(R u70 Z1946 70),(R u61 Z2702 61)⟩,⟨⟨Z792,Z3876,Z792,Z792⟩,Z1508,Z2203,Z2892⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3276,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z993,Z3983,Z993,Z993⟩,Z1693,Z2408⟩,⟨⟨Z501,Z3472,Z501,Z501⟩,⟨Z1168,Z4054,Z1168,Z1168⟩,Z1830,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨(R u70 Z670 70),Z3721,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1402,Z4122,Z1402,Z1402⟩,(R u71 Z1993 71),Z2770⟩,⟨⟨Z863,Z3907,Z863,Z863⟩,Z1539,Z2259,Z2908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u122 Z3092 122),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z907,Z3927,Z907,Z907⟩,Z1576,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3320,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1043,Z4004,Z1043,Z1043⟩,Z1741,Z2437⟩,⟨⟨(R Z552 u44 44),Z3566,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R (R Z1292 u25 25) u58 58),Z4076,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R Z1874 u5 5),Z2661⟩,⟨⟨(R u71 Z727 71),Z3786,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1426,Z4142,Z1426,Z1426⟩,Z2051,Z2824⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u61 (R u57 Z3123 57) 61),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z942,Z3946,Z942,Z942⟩,Z1614,Z2346⟩,⟨⟨Z433,Z3373,Z433,Z433⟩,⟨(R u70 Z1091 70),Z4026,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1772,Z2475⟩,⟨⟨Z576,Z3616,Z576,Z576⟩,⟨Z1354,Z4093,Z1354,Z1354⟩,(R u6 Z1915 6),Z2686⟩,⟨⟨Z771,Z3858,Z771,Z771⟩,⟨Z1485,(R Z4158 u56 56),Z1485,Z1485⟩,(R u122 Z2160 122),Z2847⟩⟩,⟨⟨⟨Z188,(R (R Z3259 u123 123) u125 125),Z188,Z188⟩,⟨Z976,Z3968,Z976,Z976⟩,Z1636,Z2383⟩,⟨⟨Z472,Z3422,Z472,Z472⟩,⟨(R u71 Z1139 71),Z4042,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1799,(R Z2567 u58 58)⟩,⟨⟨(R Z628 u69 69),Z3689,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1384,Z4110,Z1384,Z1384⟩,(R u70 Z1951 70),Z2729⟩,⟨⟨(R u65 Z824 65),Z3881,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1513,(R (R Z2219 u105 105) u123 123),Z2896⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3295,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z998,Z3987,Z998,Z998⟩,Z1699,Z2412⟩,⟨⟨Z507,Z3489,Z507,Z507⟩,⟨Z1191,Z4058,Z1191,Z1191⟩,Z1834,Z2627⟩,⟨⟨(R u70 Z677 70),Z3749,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1406,Z4126,Z1406,Z1406⟩,(R u71 Z2000 71),Z2780⟩,⟨⟨Z873,Z3911,Z873,Z873⟩,Z1544,Z2264,(R u122 (R u121 Z2974 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3096,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z919,(R Z3931 u56 56),Z919,Z919⟩,Z1584,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u1 Z370 1),Z3331,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1053 u69 69),Z4010,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1745,(R Z2456 u44 44)⟩,⟨⟨Z557,Z3572,Z557,Z557⟩,⟨Z1312,Z4080,Z1312,Z1312⟩,Z1883,Z2674⟩,⟨⟨Z735,Z3803,Z735,Z735⟩,⟨Z1456,Z4146,Z1456,Z1456⟩,Z2062,Z2834⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3184 u58 58),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z949,Z3952,Z949,Z949⟩,Z1618,Z2357⟩,⟨⟨Z442,Z3380,Z442,Z442⟩,⟨(R u70 Z1100 70),(R Z4030 u126 126),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1777,Z2480⟩,⟨⟨(R Z602 u5 5),Z3629,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4097,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u6 Z1923 6),Z2692⟩,⟨⟨Z778,Z3862,Z778,Z778⟩,⟨Z1494,(R Z4162 u56 56),Z1494,Z1494⟩,(R Z2165 u105 105),Z2854⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z3263 u123 123) u125 125),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z981,Z3974,Z981,Z981⟩,Z1640,Z2389⟩,⟨⟨Z478,Z3433,Z478,Z478⟩,⟨(R u71 Z1148 71),(R Z4046 u126 126),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1820 u44 44),Z2583⟩,⟨⟨(R u6 Z648 6),Z3708,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1388,Z4114,Z1388,Z1388⟩,(R u7 Z1967 7),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z847,Z3898,Z847,Z847⟩,(R Z1530 u126 126),Z2250,Z2900⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3299,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1002,Z3991,Z1002,Z1002⟩,Z1707,Z2416⟩,⟨⟨Z516,Z3501,Z516,Z516⟩,⟨Z1198,Z4062,Z1198,Z1198⟩,Z1839,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u7 Z691 7),Z3757,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1410,(R Z4130 u126 126),Z1410,Z1410⟩,Z2005,Z2786⟩,⟨⟨Z884,Z3915,Z884,Z884⟩,Z1562,Z2269,(R u122 (R u121 Z2981 121) 122)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u61 (R u57 Z3106 57) 61),Z35,Z35⟩,⟨Z926,(R Z3935 u126 126),Z926,Z926⟩,Z1589,Z2332⟩,⟨⟨(R u65 Z399 65),Z3339,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1069 6),Z4014,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1751,(R Z2461 u44 44)⟩,⟨⟨Z563,Z3579,Z563,Z563⟩,⟨(R Z1316 u89 89),Z4084,(R Z1316 u89 89),(R Z1316 u89 89)⟩,Z1890,Z2678⟩,⟨⟨Z749,Z3817,Z749,Z749⟩,⟨(R (R Z1476 u89 89) u125 125),Z4150,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,(R (R (R Z2138 u41 41) u44 44) u58 58),Z2838⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u61 Z3227 61),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z954,Z3959,Z954,Z954⟩,Z1626,Z2366⟩,⟨⟨Z451,Z3386,Z451,Z451⟩,⟨Z1110,Z4034,Z1110,Z1110⟩,Z1784,Z2485⟩,⟨⟨Z612,Z3647,Z612,Z612⟩,⟨Z1376,Z4101,Z1376,Z1376⟩,(R u70 Z1938 70),Z2696⟩,⟨⟨Z787,Z3868,Z787,Z787⟩,⟨Z1500,Z4166,Z1500,Z1500⟩,(R (R (R Z2193 u41 41) u44 44) u59 59),Z2858⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3268,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z985,Z3978,Z985,Z985⟩,(R u65 Z1670 65),Z2395⟩,⟨⟨Z490,Z3443,Z490,Z490⟩,⟨(R u71 Z1155 71),Z4050,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1825 u44 44),Z2601⟩,⟨⟨(R u70 Z661 70),Z3715,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1392,Z4118,Z1392,Z1392⟩,(R u7 Z1978 7),Z2753⟩,⟨⟨Z854,Z3903,Z854,Z854⟩,Z1534,Z2255,Z2904⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3309,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1011,Z3996,Z1011,Z1011⟩,Z1720,Z2421⟩,⟨⟨Z524,Z3512,Z524,Z524⟩,⟨Z1207,Z4068,Z1207,Z1207⟩,Z1846,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u7 Z704 7),Z3762,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1415,Z4134,Z1415,Z1415⟩,(R Z2034 u56 56),(R Z2801 u126 126)⟩,⟨⟨Z895,Z3919,Z895,Z895⟩,Z1566,Z2273,(R (R (R Z3073 u44 44) u58 58) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u122 Z3089 122),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z902,Z3924,Z902,Z902⟩,Z1572,Z2306⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3317,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1037,Z4001,Z1037,Z1037⟩,Z1730,Z2430⟩,⟨⟨Z529,Z3548,Z529,Z529⟩,⟨Z1269,(R Z4073 u56 56),Z1269,Z1269⟩,Z1851,Z2655⟩,⟨⟨(R u71 Z721 71),Z3782,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1422,Z4139,Z1422,Z1422⟩,Z2045,Z2818⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u61 (R u57 Z3117 57) 61),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z935,Z3941,Z935,Z935⟩,Z1611,Z2342⟩,⟨⟨Z425,Z3355,Z425,Z425⟩,⟨(R u6 Z1077 6),Z4019,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1763,Z2470⟩,⟨⟨Z571,Z3613,Z571,Z571⟩,⟨(R (R Z1346 u25 25) u59 59),Z4089,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R Z1902 u69 69),Z2683⟩,⟨⟨Z760,Z3825,Z760,Z760⟩,⟨Z1481,Z4155,Z1481,Z1481⟩,Z2156,Z2844⟩⟩,⟨⟨⟨Z163,Z3247,Z163,Z163⟩,⟨Z972,Z3965,Z972,Z972⟩,Z1633,(R Z2380 u126 126)⟩,⟨⟨Z463,Z3413,Z463,Z463⟩,⟨(R u7 Z1127 7),Z4039,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1796,(R (R Z2562 u49 49) u58 58)⟩,⟨⟨Z622,Z3663,Z622,Z622⟩,⟨Z1381,Z4107,Z1381,Z1381⟩,(R u70 Z1947 70),Z2703⟩,⟨⟨(R u1 Z795 1),Z3877,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1509,Z2205,Z2893⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3277,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z994,Z3984,Z994,Z994⟩,Z1695,Z2409⟩,⟨⟨Z503,Z3477,Z503,Z503⟩,⟨Z1174,Z4055,Z1174,Z1174⟩,Z1831,(R Z2619 u59 59)⟩,⟨⟨(R u70 Z673 70),Z3722,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1403,Z4123,Z1403,Z1403⟩,(R u71 Z1994 71),Z2771⟩,⟨⟨Z866,Z3908,Z866,Z866⟩,Z1540,Z2260,Z2909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u122 Z3093 122),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z911,Z3928,Z911,Z911⟩,Z1578,(R Z2324 u105 105)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3321,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1045,Z4005,Z1045,Z1045⟩,Z1742,Z2439⟩,⟨⟨(R Z553 u44 44),Z3568,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R (R Z1293 u25 25) u58 58),Z4077,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,(R Z1876 u5 5),Z2662⟩,⟨⟨(R u71 Z729 71),Z3789,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1427,(R Z4143 u56 56),Z1427,Z1427⟩,Z2054,(R Z2828 u56 56)⟩⟩,⟨⟨⟨Z88,(R u61 (R u57 Z3124 57) 61),Z88,Z88⟩,⟨Z945,Z3948,Z945,Z945⟩,Z1615,Z2348⟩,⟨⟨Z434,Z3375,Z434,Z434⟩,⟨(R u70 Z1093 70),Z4027,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1773,Z2476⟩,⟨⟨Z577,Z3619,Z577,Z577⟩,⟨Z1365,Z4094,Z1365,Z1365⟩,(R u6 Z1918 6),Z2689⟩,⟨⟨Z772,Z3859,Z772,Z772⟩,⟨Z1488,Z4159,Z1488,Z1488⟩,Z2161,Z2849⟩⟩,⟨⟨⟨Z189,(R (R Z3260 u123 123) u125 125),Z189,Z189⟩,⟨Z977,Z3969,Z977,Z977⟩,Z1637,Z2385⟩,⟨⟨Z473,Z3424,Z473,Z473⟩,⟨(R u71 Z1142 71),Z4043,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1800,(R u122 Z2578 122)⟩,⟨⟨(R Z630 u69 69),Z3690,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1385,(R Z4111 u126 126),Z1385,Z1385⟩,Z1952,Z2736⟩,⟨⟨(R u65 Z830 65),Z3883,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1518,(R (R Z2220 u105 105) u123 123),Z2897⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3296,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z999,Z3988,Z999,Z999⟩,Z1701,Z2413⟩,⟨⟨Z510,Z3495,Z510,Z510⟩,⟨Z1193,(R Z4059 u56 56),Z1193,Z1193⟩,Z1836,Z2630⟩,⟨⟨(R u70 Z679 70),Z3752,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1407,Z4127,Z1407,Z1407⟩,(R u71 Z2002 71),Z2782⟩,⟨⟨Z875,Z3912,Z875,Z875⟩,Z1547,Z2266,(R u122 (R u121 Z2975 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3097,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z921,(R Z3932 u56 56),Z921,Z921⟩,Z1585,Z2329⟩,⟨⟨(R u1 Z379 1),Z3333,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1057,(R Z4011 u126 126),Z1057,Z1057⟩,Z1746,(R Z2458 u44 44)⟩,⟨⟨Z558,Z3574,Z558,Z558⟩,⟨(R u122 Z1313 122),Z4081,(R u122 Z1313 122),(R u122 Z1313 122)⟩,Z1884,Z2675⟩,⟨⟨Z739,Z3810,Z739,Z739⟩,⟨Z1457,Z4147,Z1457,Z1457⟩,Z2063,Z2835⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3211,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z950,Z3954,Z950,Z950⟩,Z1620,Z2359⟩,⟨⟨Z443,Z3382,Z443,Z443⟩,⟨(R u70 Z1102 70),Z4031,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1778,Z2482⟩,⟨⟨(R Z604 u5 5),Z3635,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R Z1373 u123 123),(R Z4098 u56 56),(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u6 Z1924 6),Z2693⟩,⟨⟨Z781,Z3863,Z781,Z781⟩,⟨Z1496,(R (R Z4163 u56 56) u126 126),Z1496,Z1496⟩,Z2170,Z2855⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3264,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z982,(R Z3975 u126 126),Z982,Z982⟩,(R u1 Z1644 1),Z2390⟩,⟨⟨Z480,Z3434,Z480,Z480⟩,⟨(R u71 Z1150 71),Z4047,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1821 u44 44),(R u122 Z2587 122)⟩,⟨⟨(R u6 Z650 6),Z3710,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1389,Z4115,Z1389,Z1389⟩,(R u7 Z1968 7),(R Z2750 u125 125)⟩,⟨⟨Z849,Z3900,Z849,Z849⟩,(R Z1531 u126 126),Z2251,Z2901⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3300,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1003,Z3992,Z1003,Z1003⟩,Z1710,Z2418⟩,⟨⟨Z519,Z3505,Z519,Z519⟩,⟨Z1200,Z4063,Z1200,Z1200⟩,Z1841,(R Z2643 u113 113)⟩,⟨⟨(R u7 Z694 7),Z3758,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1411,Z4131,Z1411,Z1411⟩,Z2011,Z2791⟩,⟨⟨Z886,Z3916,Z886,Z886⟩,Z1563,Z2270,(R u122 (R u121 Z2982 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u61 (R u57 Z3110 57) 61),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z928,(R Z3936 u126 126),Z928,Z928⟩,Z1590,Z2333⟩,⟨⟨(R u65 Z405 65),Z3341,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1071 6),Z4015,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1752,Z2464⟩,⟨⟨Z566,Z3591,Z566,Z566⟩,⟨Z1322,Z4085,Z1322,Z1322⟩,Z1892,Z2679⟩,⟨⟨Z751,Z3818,Z751,Z751⟩,⟨(R (R Z1477 u89 89) u125 125),(R Z4151 u126 126),(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,(R (R (R Z2140 u41 41) u44 44) u58 58),Z2839⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3231,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z955,Z3960,Z955,Z955⟩,Z1627,Z2368⟩,⟨⟨Z453,Z3388,Z453,Z453⟩,⟨(R u7 Z1113 7),Z4035,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1786,Z2486⟩,⟨⟨Z613,Z3652,Z613,Z613⟩,⟨Z1377,Z4102,Z1377,Z1377⟩,(R u70 Z1940 70),Z2697⟩,⟨⟨Z789,Z3873,Z789,Z789⟩,⟨Z1502,(R Z4167 u126 126),Z1502,Z1502⟩,(R (R (R Z2194 u41 41) u44 44) u59 59),Z2886⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3270,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z986,Z3979,Z986,Z986⟩,(R u65 Z1673 65),Z2399⟩,⟨⟨Z493,Z3446,Z493,Z493⟩,⟨(R u71 Z1156 71),Z4051,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1826,Z2613⟩,⟨⟨(R u70 Z664 70),Z3716,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1393,(R Z4119 u56 56),Z1393,Z1393⟩,Z1979,Z2758⟩,⟨⟨Z856,Z3904,Z856,Z856⟩,Z1535,Z2256,Z2905⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3310,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1025 u5 5),Z3997,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1721,Z2422⟩,⟨⟨Z525,Z3515,Z525,Z525⟩,⟨Z1210,Z4069,Z1210,Z1210⟩,Z1847,Z2647⟩,⟨⟨(R u7 Z706 7),Z3763,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1418,Z4135,Z1418,Z1418⟩,(R Z2035 u56 56),(R Z2804 u126 126)⟩,⟨⟨Z896,Z3920,Z896,Z896⟩,Z1567,Z2274,(R (R Z3074 u58 58) u59 59)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1846902 ok1846902)
