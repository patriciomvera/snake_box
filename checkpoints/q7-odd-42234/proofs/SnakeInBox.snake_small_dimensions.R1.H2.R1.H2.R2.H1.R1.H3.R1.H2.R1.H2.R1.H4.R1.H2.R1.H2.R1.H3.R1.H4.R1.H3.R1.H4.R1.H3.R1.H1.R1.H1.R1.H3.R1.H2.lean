import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s2460640 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 8523817073) (lf 286725) (lf 286725)) (node (lf 100617059377319) (lf 11274616839) (lf 100617059377319) (lf 100617059377319)) (lf 1581121) (lf 1810525)) (node (node (lf 1695919) (lf 3277089) (lf 1695919) (lf 1695919)) (node (lf 3288719399) (lf 16643981329) (lf 3288719399) (lf 3288719399)) (lf 56630687948871) (lf 6913024035)) (node (node (lf 7896026205551422750854) (lf 3490125) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 34638307581975) (lf 131953610063926) (lf 34638307581975) (lf 34638307581975)) (lf 14832738501) (lf 1117024664621220008)) (node (node (lf 14966579351) (lf 3219847) (lf 14966579351) (lf 14966579351)) (node (lf 11584834534455804051482) (lf 136354072559706) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 52232641470487) (lf 1144045712696787118))) (node (node (node (lf 303109) (lf 14167657960940944228416) (lf 303109) (lf 303109)) (node (lf 89464347826477860678582280) (lf 14630469639) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 869299194305052832) (lf 105181121531399715726917660)) (node (node (lf 3422740499) (lf 3457325) (lf 3422740499) (lf 3422740499)) (node (lf 8781505959783715651750) (lf 125354526933016) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 48933166948361) (lf 130307497435301)) (node (node (lf 101715631349909) (lf 3539287) (lf 101715631349909) (lf 101715631349909)) (node (lf 31339772813353) (lf 139650460008506) (lf 31339772813353) (lf 31339772813353)) (lf 16040730831) (lf 68726792478821)) (node (node (lf 2885984291) (lf 1105925) (lf 2885984291) (lf 2885984291)) (node (lf 68723570810909) (lf 15704342630) (lf 68723570810909) (lf 68723570810909)) (lf 1777753) (lf 1085498367650955440))) (node (node (node (lf 79791760533807327459983364) (lf 3227913) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 58827831877675) (lf 17046683655) (lf 58827831877675) (lf 58827831877675)) (lf 55530505150531) (lf 53332690001951)) (node (node (lf 83418980732527781374738436) (lf 3506487) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8855234388183685070992) (lf 125355600674856) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 8560226109437932765320) (lf 62129454243941)) (node (node (lf 1286173) (lf 3457381) (lf 1286173) (lf 1286173)) (node (lf 66524816023593) (lf 13422559304) (lf 66524816023593) (lf 66524816023593)) (lf 132505178579145) (lf 132507057873101)) (node (node (lf 55528894308389) (lf 12885426181) (lf 55528894308389) (lf 55528894308389)) (lf 9298023808194401632412) (lf 66526426865689) (lf 136904768684216))) (node (node (node (lf 1679517) (lf 3178773) (lf 1679517) (lf 1679517)) (node (lf 4094042157) (lf 14227767313) (lf 4094042157) (lf 4094042157)) (lf 125907840344261) (lf 1144036915530023070)) (node (node (lf 47830433718291) (lf 3195205) (lf 47830433718291) (lf 47830433718291)) (node (lf 11363464596172608782372) (lf 12080431156) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1679437) (lf 62129453998121)) (node (node (lf 2214846491) (lf 3285391) (lf 2214846491) (lf 2214846491)) (node (lf 101716973658265) (lf 138552693194836) (lf 101716973658265) (lf 101716973658265)) (lf 46734814781461) (lf 62129856897103)) (node (node (lf 8412526040113556504708) (lf 15704342533) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 96114251527134608588390430) (lf 1117012018962530456) (lf 16980484317)))) (node (node (node (node (lf 1335429) (lf 8523751489) (lf 1335429) (lf 1335429)) (node (lf 819750800968704134) (lf 12214255623) (lf 819750800968704134) (lf 819750800968704134)) (lf 4362477601) (lf 53332555816989)) (node (node (lf 270353) (lf 3522851) (lf 270353) (lf 270353)) (node (lf 7449468967) (lf 17046683665) (lf 7449468967) (lf 7449468967)) (lf 118210990497987) (lf 59930162520133)) (node (node (lf 48932092846103) (lf 3342673) (lf 48932092846103) (lf 48932092846103)) (node (lf 11437260579666835849238) (lf 105565599039546) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 1695823) (lf 61030211084331)) (node (node (lf 53328528793625) (lf 3441021) (lf 53328528793625) (lf 53328528793625)) (node (lf 1548349) (lf 835680) (lf 1548349) (lf 1548349)) (lf 12617996333166656897046) (lf 7584210993))) (node (node (node (lf 1351813) (lf 3219847) (lf 1351813) (lf 1351813)) (node (lf 128104984289447) (lf 15301640199) (lf 128104984289447) (lf 128104984289447)) (lf 4765294659) (lf 139103053717709)) (node (node (lf 10403111059) (lf 3260721) (lf 10403111059) (lf 10403111059)) (node (lf 62126769446953) (lf 136349643374616) (lf 62126769446953) (lf 62126769446953)) (lf 99135754527527676485877768) (lf 129757741613220)) (node (node (lf 7969714099905612644488) (lf 3490139) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 35737953558553) (lf 119859653066816) (lf 35737953558553) (lf 35737953558553)) (lf 16040714439) (lf 68726792478765)) (node (node (lf 87650737709102135901454371) (lf 1089553) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 106115557187741) (lf 17046683750) (lf 106115557187741) (lf 106115557187741)) (lf 48934106603545) (lf 679987))) (node (node (node (lf 7379454313395251101828) (lf 3244301) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 10994520702001000833058) (lf 11274616849) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 55531042054213) (lf 69825364451407)) (node (node (lf 99516339626131) (lf 3440955) (lf 99516339626131) (lf 99516339626131)) (node (lf 3557187619) (lf 136350717116456) (lf 3557187619) (lf 3557187619)) (lf 1663051) (lf 66528037642343)) (node (node (lf 6241624093) (lf 3408231) (lf 6241624093) (lf 6241624093)) (node (lf 101717107974313) (lf 131954818023496) (lf 101717107974313) (lf 101717107974313)) (lf 6107603027) (lf 132507057823949)) (node (node (lf 95119098552483) (lf 14227767301) (lf 95119098552483) (lf 95119098552483)) (lf 69823350956091) (lf 66526426767385) (lf 2072763))) (node (node (node (lf 385041) (lf 3277079) (lf 385041) (lf 385041)) (node (lf 7315365933) (lf 14630469649) (lf 7315365933) (lf 7315365933)) (lf 8412634141899923931268) (lf 6510338129)) (node (node (lf 47832446984211) (lf 3211591) (lf 47832446984211) (lf 47832446984211)) (node (lf 11363464596172608667668) (lf 138550545711156) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 5436448837) (lf 132506789388457)) (node (node (lf 4228112411) (lf 3424627) (lf 4228112411) (lf 4228112411)) (node (lf 136902151184553) (lf 125358687682646) (lf 136902151184553) (lf 136902151184553)) (lf 12544182333624451366932) (lf 61030076833839)) (node (node (lf 30239321546787) (lf 16643981317) (lf 30239321546787) (lf 30239321546787)) (lf 106115691372703) (lf 51133398278171) (lf 2089087)))) (node (node (node (node (lf 1597575) (lf 8389599297) (lf 1597575) (lf 1597575)) (node (lf 22542605918217) (lf 12885426183) (lf 22542605918217) (lf 22542605918217)) (lf 106115691421857) (lf 68725718605901)) (node (node (lf 1319057) (lf 3375401) (lf 1319057) (lf 1319057)) (node (lf 12819243183) (lf 100065759117336) (lf 12819243183) (lf 12819243183)) (lf 963880284776317062) (lf 13134568226422340206660)) (node (node (lf 84628054252200188107194376) (lf 3473749) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 105015642742935) (lf 119859250413626) (lf 105015642742935) (lf 105015642742935)) (lf 6375989323) (lf 13355938164705535475786)) (node (node (lf 87045020344130017658339344) (lf 3359103) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 68723839311931) (lf 16912449632) (lf 68723839311931) (lf 68723839311931)) (lf 122610110881943) (lf 132507057856721))) (node (node (node (lf 188423) (lf 3350935) (lf 188423) (lf 188423)) (node (lf 128105521160357) (lf 15704342535) (lf 128105521160357) (lf 128105521160357)) (lf 97322144410151951708749891) (lf 1135028616763703452)) (node (node (lf 46730922074131) (lf 3424565) (lf 46730922074131) (lf 46730922074131)) (node (lf 106114751783081) (lf 100066832859176) (lf 106114751783081) (lf 106114751783081)) (lf 119311039013063) (lf 57731273252903)) (node (node (lf 32437539397651) (lf 3375457) (lf 32437539397651) (lf 32437539397651)) (node (lf 66524279136281) (lf 128655746220096) (lf 66524279136281) (lf 66524279136281)) (lf 53331750412361) (lf 68727060930637)) (node (node (lf 93469629776035) (lf 11274616837) (lf 93469629776035) (lf 93469629776035)) (node (lf 139100906021045) (lf 139653681234026) (lf 139100906021045) (lf 139100906021045)) (lf 66526426882121) (lf 8120901689))) (node (node (node (lf 9887797121271134814212) (lf 3162383) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1053944579064430763) (lf 12214255633) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 97926681115943859833552900) (lf 122610245099727)) (node (node (lf 117108525703317) (lf 3277119) (lf 117108525703317) (lf 117108525703317)) (node (lf 3691405331) (lf 102266661453876) (lf 3691405331) (lf 3691405331)) (lf 12175256455500821782594) (lf 66527500754985)) (node (node (lf 14832345243) (lf 3539303) (lf 14832345243) (lf 14832345243)) (node (lf 106115288719513) (lf 117661971955796) (lf 106115288719513) (lf 106115288719513)) (lf 5839151171) (lf 139104127590605)) (node (node (lf 125906229436579) (lf 14630469637) (lf 125906229436579) (lf 125906229436579)) (lf 69823350956063) (lf 136903762043081) (lf 1925339))) (node (node (node (lf 1302673) (lf 3490073) (lf 1302673) (lf 1302673)) (node (lf 12685025453) (lf 15301640209) (lf 12685025453) (lf 12685025453)) (lf 1630279) (lf 6510223393)) (node (node (lf 118207768879251) (lf 3408201) (lf 118207768879251) (lf 118207768879251)) (node (lf 103366442524836) (lf 109963377180726) (lf 103366442524836) (lf 103366442524836)) (lf 7315628109) (lf 136905372803273)) (node (node (lf 10805829787) (lf 3252619) (lf 10805829787) (lf 10805829787)) (node (lf 9150418326558640242840) (lf 136353804124246) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 121510599237781) (lf 69826438291503)) (node (node (lf 56628540153895) (lf 17046683653) (lf 56628540153895) (lf 56628540153895)) (lf 140200551866551) (lf 12765570287955625001034) (lf 17114718431)))) (node (node (node (node (lf 873787397950718084) (lf 8121098337) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 89462576903014139050622984) (lf 14227767303) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 106115557171377) (lf 53332555767837)) (node (node (lf 1543675923) (lf 3506473) (lf 1543675923) (lf 1543675923)) (node (lf 16040452267) (lf 116558433779736) (lf 16040452267) (lf 16040452267)) (lf 44535120453701) (lf 13134568226422339960868)) (node (node (lf 119307280507029) (lf 3408215) (lf 119307280507029) (lf 119307280507029)) (node (lf 855785096552431766) (lf 128655343566906) (lf 855785096552431766) (lf 855785096552431766)) (lf 100949364644900102929465414) (lf 1071986469458493610)) (node (node (lf 725166411895472272) (lf 3473791) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 68723570860077) (lf 131956697071716) (lf 68723570860077) (lf 68723570860077)) (lf 122060287959190) (lf 1085498367919587536))) (node (node (node (lf 1237127) (lf 3514795) (lf 1237127) (lf 1237127)) (node (lf 8560118005452542083208) (lf 16643981319) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1613893) (lf 53332690034767)) (node (node (lf 46731190542357) (lf 3359031) (lf 46731190542357) (lf 46731190542357)) (node (lf 132503030833321) (lf 116559507521576) (lf 132503030833321) (lf 132503030833321)) (lf 128107132035269) (lf 13208337187768711561254)) (node (node (lf 10404224882845128286226) (lf 3514795) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 31339638497305) (lf 139650862661696) (lf 31339638497305) (lf 31339638497305)) (lf 101553901350691461298487312) (lf 110016824881924623630434348)) (node (node (lf 55528088969251) (lf 12214255621) (lf 55528088969251) (lf 55528088969251)) (node (lf 139101174472877) (lf 138555109113976) (lf 139101174472877) (lf 139101174472877)) (lf 66526963769429) (lf 16712007864))) (node (node (node (lf 1286277) (lf 3293455) (lf 1286277) (lf 1286277)) (node (lf 3288703019) (lf 12885426193) (lf 3288703019) (lf 3288703019)) (lf 117111747289283) (lf 140202699579551)) (node (node (lf 7822122132367603810436) (lf 3522881) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 31339638579237) (lf 117659824472116) (lf 31339638579237) (lf 31339638579237)) (lf 120410282221763) (lf 62129454227497)) (node (node (lf 12684861589) (lf 3457387) (lf 12684861589) (lf 12684861589)) (node (lf 136901614297241) (lf 14227914836) (lf 136901614297241) (lf 136901614297241)) (lf 1744981) (lf 1957999)) (node (node (lf 125906229502117) (lf 15301640197) (lf 125906229502117) (lf 125906229502117)) (lf 69823216705583) (lf 119311307448473) (lf 2072701))) (node (node (node (lf 1433735) (lf 3277083) (lf 1433735) (lf 1433735)) (node (lf 15906349229) (lf 15704342545) (lf 15906349229) (lf 15906349229)) (lf 47834058006599) (lf 6778806339)) (node (node (lf 118209782145171) (lf 3539273) (lf 118209782145171) (lf 118209782145171)) (node (lf 846777897163456660) (lf 12214599734) (lf 846777897163456660) (lf 846777897163456660)) (lf 14832738507) (lf 1117024664621449416)) (node (node (lf 10671579287) (lf 3473785) (lf 10671579287) (lf 10671579287)) (node (lf 34638576115755) (lf 125358956118106) (lf 34638576115755) (lf 34638576115755)) (lf 120960776315028) (lf 140203907735727)) (node (node (lf 88858040197222780681601030) (lf 1105937) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 9371810785588751548590) (lf 12765570287405265141786) (lf 8523849849))))) (node (node (node (node (node (lf 548899) (lf 8523817057) (lf 548899) (lf 548899)) (node (lf 100617059360931) (lf 11275395112) (lf 100617059360931) (lf 100617059360931)) (lf 35738356260913) (lf 53332555817045)) (node (node (lf 927837191354318982) (lf 3359011) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4228259887) (lf 16644186232) (lf 4228259887) (lf 4228259887)) (lf 98530627489893313900199942) (lf 7181459523)) (node (node (lf 1253401) (lf 3490127) (lf 1253401) (lf 1253401)) (node (lf 11437260579666835947558) (lf 136351656640566) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 15906480325) (lf 1925227)) (node (node (lf 14966841503) (lf 3375485) (lf 14966841503) (lf 14966841503)) (node (lf 11584825526706189451290) (lf 138553095848026) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 47834326425623) (lf 1974385))) (node (node (node (lf 565253) (lf 3162371) (lf 565253) (lf 565253)) (node (lf 89464347826477860678565896) (lf 14630838362) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 869299194036617376) (lf 121510733455565)) (node (node (lf 82814444134824463330082835) (lf 3178801) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1450033) (lf 10201382936) (lf 1450033) (lf 1450033)) (lf 99135754527527676485877828) (lf 129757943210180)) (node (node (lf 119307817394325) (lf 3359067) (lf 119307817394325) (lf 119307817394325)) (node (lf 31339772813337) (lf 109964048269376) (lf 31339772813337) (lf 31339772813337)) (lf 14966972619) (lf 59930565189709)) (node (node (lf 6644080675) (lf 1089543) (lf 6644080675) (lf 6644080675)) (node (lf 95509714830349899919622172) (lf 16107044966) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 53332287348821) (lf 1085497268139327664))) (node (node (node (lf 110512261243017) (lf 3260681) (lf 110512261243017) (lf 110512261243017)) (node (lf 58827026554915) (lf 17046757502) (lf 58827026554915) (lf 58827026554915)) (lf 55531042021443) (lf 52232909938767)) (node (node (lf 86321931657363) (lf 3522871) (lf 86321931657363) (lf 86321931657363)) (node (lf 8855301943827497320592) (lf 11275124776) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 8560262138234951729288) (lf 66527500755045)) (node (node (lf 2214830107) (lf 3506533) (lf 2214830107) (lf 2214830107)) (node (lf 66524816023577) (lf 125357748158536) (lf 66524816023577) (lf 66524816023577)) (lf 941365585509941392) (lf 132507057873069)) (node (node (lf 55528894341157) (lf 12885991488) (lf 55528894341157) (lf 55528894341157)) (lf 9298010295745849426076) (lf 66526963769417) (lf 2089213))) (node (node (node (lf 1679533) (lf 3277077) (lf 1679533) (lf 1679533)) (node (lf 7315267629) (lf 14228267092) (lf 7315267629) (lf 7315267629)) (lf 125908377215173) (lf 1144036915261587614)) (node (node (lf 30238650343447) (lf 3227973) (lf 30238650343447) (lf 30238650343447)) (node (lf 11363464596172608782356) (lf 128654940913716) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 5436448843) (lf 66527500509225)) (node (node (lf 2214846487) (lf 3482023) (lf 2214846487) (lf 2214846487)) (node (lf 136901614280873) (lf 139652204838996) (lf 136901614280873) (lf 136901614280873)) (lf 48933972254741) (lf 62129856897071)) (node (node (lf 8412526040113757855876) (lf 15704563818) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 106115691405495) (lf 1117012018962432152) (lf 16980484285)))) (node (node (node (node (lf 1597573) (lf 8523620417) (lf 1597573) (lf 1597573)) (node (lf 819750800901554310) (lf 12214919222) (lf 819750800901554310) (lf 819750800901554310)) (lf 96716463925156082222497824) (lf 51133398294605)) (node (node (lf 401425) (lf 3227941) (lf 401425) (lf 401425)) (node (lf 7449600047) (lf 17046839422) (lf 7449600047) (lf 7449600047)) (lf 118211393167559) (lf 59930162520101)) (node (node (lf 84628054252200188107210772) (lf 3375445) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11437260579116744491030) (lf 109963645616186) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 5436465227) (lf 59930565173291)) (node (node (lf 35736342732825) (lf 3473789) (lf 35736342732825) (lf 35736342732825)) (node (lf 35738222026805) (lf 15704342624) (lf 35738222026805) (lf 35738222026805)) (lf 12617969311018801217558) (lf 132507192107241))) (node (node (node (lf 1613957) (lf 3227907) (lf 1613957) (lf 1613957)) (node (lf 128105521160359) (lf 15301927012) (lf 128105521160359) (lf 128105521160359)) (lf 5033730115) (lf 139103053717661)) (node (node (lf 84672462880915) (lf 3309873) (lf 84672462880915) (lf 84672462880915)) (node (lf 91882494582086001678942224) (lf 138548666662936) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 99135754527527676485861384) (lf 1062977070777794724)) (node (node (lf 7969822186296669536392) (lf 3539291) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 66524816023607) (lf 12885688384) (lf 66524816023607) (lf 66524816023607)) (lf 16040845519) (lf 68727060930661)) (node (node (lf 11208532131) (lf 1187973) (lf 11208532131) (lf 11208532131)) (node (lf 139101174472891) (lf 131957099724906) (lf 139101174472891) (lf 139101174472891)) (lf 53332287348809) (lf 203416228479026))) (node (node (node (lf 237585) (lf 3260685) (lf 237585) (lf 237585)) (node (lf 10994736874783114616866) (lf 11275477032) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 55531042086981) (lf 69825364451359)) (node (node (lf 117108525670547) (lf 3522875) (lf 117108525670547) (lf 117108525670547)) (node (lf 3557187603) (lf 138549740404776) (lf 3557187603) (lf 3557187603)) (lf 58829979623499) (lf 62129454243913)) (node (node (lf 10805813403) (lf 3424615) (lf 10805813403) (lf 10805813403)) (node (lf 101717107974297) (lf 136352864600136) (lf 101717107974297) (lf 101717107974297)) (lf 5704933443) (lf 132507057823917)) (node (node (lf 99517145063587) (lf 14228168788) (lf 99517145063587) (lf 99517145063587)) (lf 35738356211759) (lf 119311441764553) (lf 2089195))) (node (node (node (lf 647185) (lf 3375385) (lf 647185) (lf 647185)) (node (lf 90673421238059478307651620) (lf 14630920282) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 8412670170696942895236) (lf 6510338081)) (node (node (lf 47832447049751) (lf 3227975) (lf 47832447049751) (lf 47832447049751)) (node (lf 103916265447573) (lf 139650057355316) (lf 103916265447573) (lf 103916265447573)) (lf 7315529805) (lf 136904835899593)) (node (node (lf 6375596059) (lf 3473779) (lf 6375596059) (lf 6375596059)) (node (lf 136902151184537) (lf 14362132566) (lf 136902151184537) (lf 136902151184537)) (lf 12544200348022960848916) (lf 69826438324303)) (node (node (lf 56627600613411) (lf 16644087928) (lf 56627600613411) (lf 56627600613411)) (lf 140200686117047) (lf 52232909905995) (lf 8523735135)))) (node (node (node (node (lf 1335443) (lf 8389533793) (lf 1335443) (lf 1335443)) (node (lf 31338833174537) (lf 12886007872) (lf 31338833174537) (lf 31338833174537)) (lf 106115691389105) (lf 68725718605853)) (node (node (lf 1450129) (lf 3408169) (lf 1450129) (lf 1450129)) (node (lf 16040468655) (lf 102264782405656) (lf 16040468655) (lf 16040468655)) (lf 963883583378350214) (lf 13134568226422340206628)) (node (node (lf 88520954929301) (lf 3490133) (lf 88520954929301) (lf 88520954929301)) (node (lf 104465954168998) (lf 12483035194) (lf 104465954168998) (lf 104465954168998)) (lf 7449731147) (lf 13355938164705535475754)) (node (node (lf 106113677910173) (lf 3383707) (lf 106113677910173) (lf 106113677910173)) (node (lf 33539064504365) (lf 17046683744) (lf 33539064504365) (lf 33539064504365)) (lf 119311441649815) (lf 132507057856689))) (node (node (node (lf 319495) (lf 3416479) (lf 319495) (lf 319495)) (node (lf 6789194545579406164104) (lf 15704580202) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13356277955) (lf 1135028616763637916)) (node (node (lf 46731190509587) (lf 3473717) (lf 46731190509587) (lf 46731190509587)) (node (lf 132503030849705) (lf 102265856147496) (lf 132503030849705) (lf 132503030849705)) (lf 128107668906183) (lf 13208364209916567371846)) (node (node (lf 50031738724379) (lf 3408225) (lf 50031738724379) (lf 50031738724379)) (node (lf 35737953542185) (lf 131954281152576) (lf 35737953542185) (lf 35737953542185)) (lf 53331750395977) (lf 68726792429645)) (node (node (lf 1351717) (lf 11275378728) (lf 1351717) (lf 1351717)) (node (lf 106115557138605) (lf 136355548954736) (lf 106115557138605) (lf 106115557138605)) (lf 48934106505241) (lf 1693419987324829752))) (node (node (node (lf 1286289) (lf 3211535) (lf 1286289) (lf 1286289)) (node (lf 1053944578930204834) (lf 12215001142) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 112713432342723) (lf 140202699612375)) (node (node (lf 117110136316053) (lf 3309887) (lf 117110136316053) (lf 117110136316053)) (node (lf 3959840803) (lf 105565196386356) (lf 3959840803) (lf 3959840803)) (lf 12175328513094859710530) (lf 57731273269289)) (node (node (lf 10805813397) (lf 3359083) (lf 10805813397) (lf 10805813397)) (node (lf 136902151184567) (lf 119860995244116) (lf 136902151184567) (lf 136902151184567)) (lf 5839151123) (lf 139104127590573)) (node (node (lf 99517413531813) (lf 14630821978) (lf 99517413531813) (lf 99517413531813)) (lf 34638576148527) (lf 119311441666201) (lf 1925307))) (node (node (node (lf 1433745) (lf 3522841) (lf 1433745) (lf 1433745)) (node (lf 15906250925) (lf 15302008932) (lf 15906250925) (lf 15906250925)) (lf 43435608825923) (lf 106389051217826615441096736)) (node (node (lf 100615985504407) (lf 3424585) (lf 100615985504407) (lf 100615985504407)) (node (lf 103366442524820) (lf 116560447045686) (lf 103366442524820) (lf 103366442524820)) (lf 100344827939109294114947140) (lf 136905372803241)) (node (node (lf 10805829783) (lf 3375481) (lf 10805829783) (lf 10805829783)) (node (lf 1531963) (lf 138552827412566) (lf 1531963) (lf 1531963)) (lf 119311307415701) (lf 140203907735787)) (node (node (lf 30239724199971) (lf 17046741118) (lf 30239724199971) (lf 30239724199971)) (lf 140200551833775) (lf 12765570287955625000986) (lf 17114718399)))) (node (node (node (node (lf 1089541) (lf 8120967233) (lf 1089541) (lf 1089541)) (node (lf 89464347826477860678582308) (lf 14228185172) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 7121298999747529801888) (lf 68725987057693)) (node (node (lf 1812111379) (lf 3522857) (lf 1812111379) (lf 1812111379)) (node (lf 12819226791) (lf 117657945423896) (lf 12819226791) (lf 12819226791)) (lf 48933166964805) (lf 130307766132933)) (node (node (lf 88520954929289) (lf 3424599) (lf 88520954929289) (lf 88520954929289)) (node (lf 104465886920854) (lf 131953878499386) (lf 104465886920854) (lf 104465886920854)) (lf 14027448523) (lf 1941613)) (node (node (lf 864779649745649808) (lf 3211649) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 68723570860061) (lf 136354743648356) (lf 68723570860061) (lf 68723570860061)) (lf 118761685827734) (lf 1085498367919587504))) (node (node (node (lf 1368199) (lf 3547567) (lf 1368199) (lf 1368199)) (node (lf 8560118009301034123400) (lf 16644104312) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 46734143692867) (lf 69825498701915)) (node (node (lf 46732801155093) (lf 3408183) (lf 46732801155093) (lf 46732801155093)) (node (lf 132504104607917) (lf 117659019165736) (lf 132504104607917) (lf 132504104607917)) (lf 128107668906181) (lf 13208364209916567142438)) (node (node (lf 10404368998033204142098) (lf 3375461) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 66524279119913) (lf 116561655005256) (lf 66524279119913) (lf 66524279119913)) (lf 114912858317001) (lf 110016824881924623227781164)) (node (node (lf 55528894275619) (lf 12214902838) (lf 55528894275619) (lf 55528894275619)) (node (lf 139101174472861) (lf 139654620758136) (lf 139101174472861) (lf 139101174472861)) (lf 53332287332377) (lf 16711876792))) (node (node (node (lf 1417349) (lf 3326223) (lf 1417349) (lf 1417349)) (node (lf 3020251173) (lf 12886089792) (lf 3020251173) (lf 3020251173)) (lf 125907840311491) (lf 1144036915530088654)) (node (node (lf 7822230220957683957892) (lf 3547567) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 31339638579221) (lf 119858847760436) (lf 31339638579221) (lf 31339638579221)) (lf 129206509461699) (lf 66527500738633)) (node (node (lf 14832345237) (lf 3506539) (lf 14832345237) (lf 14832345237)) (node (lf 106115288703145) (lf 128657088397396) (lf 106115288703145) (lf 106115288703145)) (lf 48933972369477) (lf 62129856929895)) (node (node (lf 6641602578041397330052) (lf 15301910628) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 69823216705567) (lf 136903762026649) (lf 8389501021))) (node (node (node (lf 1695879) (lf 3408159) (lf 1695879) (lf 1695879)) (node (lf 8707709976289488486564) (lf 15704662122) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 56630151028807) (lf 6778806307)) (node (node (lf 118209782210711) (lf 3162443) (lf 118209782210711) (lf 118209782210711)) (node (lf 1499191) (lf 125356540198966) (lf 1499191) (lf 1499191)) (lf 14027432133) (lf 1117024664621449384)) (node (node (lf 12819095707) (lf 3506553) (lf 12819095707) (lf 12819095707)) (node (lf 34638576050203) (lf 14630568026) (lf 34638576050203) (lf 34638576050203)) (lf 118761551593620) (lf 1144046262788374734)) (node (node (lf 88859811120685952352403462) (lf 1187975) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 9371810785588751548574) (lf 14967087323) (lf 8523849841))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 8523817025) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 783718705347707014) (lf 12080021511) (lf 783718705347707014) (lf 783718705347707014)) (lf 35738356162593) (lf 53332555817037)) (node (node (lf 1187857) (lf 3391779) (lf 1187857) (lf 1187857)) (node (lf 7449485359) (lf 16912449553) (lf 7449485359) (lf 7449485359)) (lf 98531217785703672605851654) (lf 7181459491)) (node (node (lf 13745439023113) (lf 3178833) (lf 13745439023113) (lf 13745439023113)) (node (lf 11437260579666835947542) (lf 138550679928886) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 15906611405) (lf 61030211084387)) (node (node (lf 1318945) (lf 3391869) (lf 1318945) (lf 1318945)) (node (lf 11584834533905444192282) (lf 139652607492186) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 52232641372183) (lf 7584211053))) (node (node (node (lf 1122437) (lf 3187075) (lf 1122437) (lf 1122437)) (node (lf 97318121824421) (lf 786439) (lf 97318121824421) (lf 97318121824421)) (lf 869298094524989600) (lf 139103053766869)) (node (node (lf 10134659219) (lf 3211569) (lf 10134659219) (lf 10134659219)) (node (lf 35737416622121) (lf 128653061865496) (lf 35737416622121) (lf 35737416622121)) (lf 99135164195684672269221896) (lf 129757943210148)) (node (node (lf 101715094446217) (lf 3391835) (lf 101715094446217) (lf 101715094446217)) (node (lf 66524279136309) (lf 116561118134336) (lf 66524279136309) (lf 66524279136309)) (lf 16040714443) (lf 59930565189677)) (node (node (lf 2886000675) (lf 139269) (lf 2886000675) (lf 2886000675)) (node (lf 106115557187765) (lf 16643981414) (lf 106115557187765) (lf 106115557187765)) (lf 48934106603593) (lf 811091))) (node (node (node (lf 6198790635083801870468) (lf 3178765) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 58827831894059) (lf 10200743953) (lf 58827831894059) (lf 58827831894059)) (lf 46734412161093) (lf 69825364451415)) (node (node (lf 99516071190675) (lf 3359035) (lf 99516071190675) (lf 99516071190675)) (node (lf 3691421747) (lf 128654135607336) (lf 3691421747) (lf 3691421747)) (lf 8560262142083443769480) (lf 57731273498697)) (node (node (lf 1946378261) (lf 3539301) (lf 1946378261) (lf 1946378261)) (node (lf 66524279021593) (lf 13422608456) (lf 66524279021593) (lf 66524279021593)) (lf 1080978823360118928) (lf 139104127639781)) (node (node (lf 88253503491431971867082756) (lf 13422362629) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1564735) (lf 53332287234073) (lf 2072811))) (node (node (node (lf 918828892453732484) (lf 3162391) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 4094009381) (lf 14362001425) (lf 4094009381) (lf 4094009381)) (lf 125908377247941) (lf 6510338141)) (node (node (lf 47830836387863) (lf 3342661) (lf 47830836387863) (lf 47830836387863)) (node (lf 11363446580124630417428) (lf 131953475846196) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 5167996997) (lf 136905372803301)) (node (node (lf 4228128799) (lf 3359091) (lf 4228128799) (lf 4228128799)) (node (lf 136901614280857) (lf 119861129461846) (lf 136901614280857) (lf 136901614280857)) (lf 12544200349672429731908) (lf 69826438324327)) (node (node (lf 1368103) (lf 16107044869) (lf 1368103) (lf 1368103)) (lf 140200686117051) (lf 1794139) (lf 16980353213)))) (node (node (node (node (lf 1204359) (lf 8389599345) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 12482723847) (lf 1384489) (lf 1384489)) (lf 106115691421881) (lf 68725718605909)) (node (node (lf 663569) (lf 3211559) (lf 663569) (lf 663569)) (node (lf 11879702699) (lf 92369177608216) (lf 11879702699) (lf 11879702699)) (lf 118211393151171) (lf 57731139018789)) (node (node (lf 84628054252196339615170568) (lf 3391829) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 105015777091735) (lf 116560715481146) (lf 105015777091735) (lf 105015777091735)) (lf 5436465223) (lf 59930564976683)) (node (node (lf 53328528777241) (lf 3506557) (lf 53328528777241) (lf 53328528777241)) (node (lf 35738222026797) (lf 16107044960) (lf 35738222026797) (lf 35738222026797)) (lf 12617996333166656798742) (lf 132507192074449))) (node (node (node (lf 1105927) (lf 3260675) (lf 1105927) (lf 1105927)) (node (lf 101716705222821) (lf 835591) (lf 101716705222821) (lf 101716705222821)) (lf 6644342851) (lf 1135028616763703500)) (node (node (lf 1220629) (lf 3375413) (lf 1220629) (lf 1220629)) (node (lf 91882494649641645491191824) (lf 139648178307096) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 114912455614661) (lf 57731273482311)) (node (node (lf 7969822190145161576584) (lf 3342685) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 31339772715033) (lf 125357211287616) (lf 31339772715033) (lf 31339772715033)) (lf 8781650092566125297862) (lf 62129722662989)) (node (node (lf 11476967587) (lf 10200743941) (lf 11476967587) (lf 11476967587)) (node (lf 103916399665325) (lf 136355146301546) (lf 103916399665325) (lf 103916399665325)) (lf 66526963769431) (lf 2039929))) (node (node (node (lf 368657) (lf 3293453) (lf 368657) (lf 368657)) (node (lf 102815948431523) (lf 12080021521) (lf 102815948431523) (lf 102815948431523)) (lf 97926090784102505085681668) (lf 69825364418639)) (node (node (lf 117110136283283) (lf 3178813) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959873587) (lf 139649252048936) (lf 3959873587) (lf 3959873587)) (lf 58829979639883) (lf 62129454243881)) (node (node (lf 10537361557) (lf 3457383) (lf 10537361557) (lf 10537361557)) (node (lf 136901614297269) (lf 138551887888456) (lf 136901614297269) (lf 136901614297269)) (lf 5704933395) (lf 139104396091597)) (node (node (lf 99517413499043) (lf 14362001413) (lf 99517413499043) (lf 99517413499043)) (lf 35738356211743) (lf 136903762043093) (lf 2089179))) (node (node (node (lf 647199) (lf 3408153) (lf 647199) (lf 647199)) (node (lf 11611234469) (lf 786449) (lf 11611234469) (lf 11611234469)) (lf 8412670172895966150788) (lf 6510321745)) (node (node (lf 84022336846697872777953286) (lf 3342663) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101716973625493) (lf 102266795671606) (lf 101716973625493) (lf 101716973625493)) (lf 6241755205) (lf 136904835899561)) (node (node (lf 4228112407) (lf 3506547) (lf 4228112407) (lf 4228112407)) (node (lf 136901614182553) (lf 128657222615126) (lf 136901614182553) (lf 136901614182553)) (lf 12544200349672429617172) (lf 69826438324271)) (node (node (lf 30239724216359) (lf 16912449541) (lf 30239724216359) (lf 30239724216359)) (lf 140200686117039) (lf 52232909905947) (lf 8523604031)))) (node (node (node (node (lf 1597587) (lf 8389533761) (lf 1597587) (lf 1597587)) (node (lf 26940786647049) (lf 13422362631) (lf 26940786647049) (lf 26940786647049)) (lf 106115691389089) (lf 53332555767885)) (node (node (lf 1712273) (lf 3424553) (lf 1712273) (lf 1712273)) (node (lf 11745452199) (lf 105563317338136) (lf 11745452199) (lf 11745452199)) (lf 963883583311200390) (lf 13134550210374361710628)) (node (node (lf 84122774184073) (lf 3539285) (lf 84122774184073) (lf 84122774184073)) (node (lf 104465954168982) (lf 125356808634426) (lf 104465954168982) (lf 104465954168982)) (lf 7449731143) (lf 13355929156955920744490)) (node (node (lf 106113677910169) (lf 3408255) (lf 106113677910169) (lf 106113677910169)) (node (lf 33539064504349) (lf 15301656676) (lf 33539064504349) (lf 33539064504349)) (lf 122609976533143) (lf 132507057660081))) (node (node (node (lf 581639) (lf 3449251) (lf 581639) (lf 581639)) (node (lf 8560118009301034123428) (lf 16107044871) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 13624713411) (lf 1826911)) (node (node (lf 46732801122323) (lf 3506485) (lf 46732801122323) (lf 46732801122323)) (node (lf 132504104607919) (lf 105564391079976) (lf 132504104607919) (lf 132504104607919)) (lf 128106595147913) (lf 13208364209916567371814)) (node (node (lf 50031738740763) (lf 3440993) (lf 50031738740763) (lf 50031738740763)) (node (lf 35737953542169) (lf 136352327729216) (lf 35737953542169) (lf 35737953542169)) (lf 62128917192777) (lf 68726792429613)) (node (node (lf 24741763391523) (lf 12080021509) (lf 24741763391523) (lf 24741763391523)) (node (lf 106115557138589) (lf 138554572243056) (lf 106115557138589) (lf 106115557138589)) (lf 66526426882073) (lf 136904835801273))) (node (node (node (lf 1417361) (lf 3244303) (lf 1417361) (lf 1417361)) (node (lf 1053944579064422562) (lf 12482723857) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 117111478853827) (lf 122610245099679)) (node (node (lf 117110136348821) (lf 3350935) (lf 117110136348821) (lf 117110136348821)) (node (lf 3959840787) (lf 109963242962996) (lf 3959840787) (lf 3959840787)) (lf 113813212455107) (lf 66528037642341)) (node (node (lf 12684894365) (lf 3391851) (lf 12684894365) (lf 12684894365)) (node (lf 101717107875993) (lf 14227865684) (lf 101717107875993) (lf 101717107875993)) (lf 6107586627) (lf 8855504637150434525356)) (node (node (lf 125905692598437) (lf 786437) (lf 125905692598437) (lf 125905692598437)) (lf 34638576148511) (lf 136903762043033) (lf 1794235))) (node (node (node (lf 1695889) (lf 3162395) (lf 1695889) (lf 1695889)) (node (lf 12684992677) (lf 835601) (lf 12684992677) (lf 12684992677)) (lf 47833655337027) (lf 6913040483)) (node (node (lf 118208171548823) (lf 3457353) (lf 118208171548823) (lf 118208171548823)) (node (lf 101167217803412) (lf 117659958689846) (lf 101167217803412) (lf 101167217803412)) (lf 14027432139) (lf 132506789159081)) (node (node (lf 12819112095) (lf 3408249) (lf 12819112095) (lf 12819112095)) (node (lf 34638710399019) (lf 139652339056726) (lf 34638710399019) (lf 34638710399019)) (lf 121510330671253) (lf 132507192090831)) (node (node (lf 56628540137507) (lf 139271) (lf 56628540137507) (lf 56628540137507)) (lf 140200551833759) (lf 12765570287955624935450) (lf 17114587327)))) (node (node (node (node (lf 73733) (lf 7584096321) (lf 73733) (lf 73733)) (node (lf 89464347790445215167578120) (lf 14362001415) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 869299194305118384) (lf 68725718556749)) (node (node (lf 3422724115) (lf 3162411) (lf 3422724115) (lf 3422724115)) (node (lf 16040452263) (lf 119856968712216) (lf 16040452263) (lf 16040452263)) (lf 57729259987013) (lf 130307766132901)) (node (node (lf 119307817394327) (lf 3473751) (lf 119307817394327) (lf 119307817394327)) (node (lf 1515577) (lf 136351925076026) (lf 1515577) (lf 1515577)) (lf 14027448519) (lf 62129722712165)) (node (node (lf 1335331) (lf 3277185) (lf 1335331) (lf 1335331)) (node (lf 68723839311925) (lf 138553766936676) (lf 68723839311925) (lf 68723839311925)) (lf 999917878962077846) (lf 8892402629997261095088))) (node (node (node (lf 1630343) (lf 3383707) (lf 1630343) (lf 1630343)) (node (lf 8560118009301034107016) (lf 16912449543) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 55530236715075) (lf 53332690034719)) (node (node (lf 46732801187861) (lf 3424567) (lf 46732801187861) (lf 46732801187861)) (node (lf 132504104607913) (lf 119858042454056) (lf 132504104607913) (lf 132504104607913)) (lf 128107668971721) (lf 13208364209366475784230)) (node (node (lf 837756402579759250) (lf 3391845) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 66524279119897) (lf 117661166649416) (lf 66524279119897) (lf 66524279119897)) (lf 132505178595533) (lf 132507057873125)) (node (node (lf 29140078370853) (lf 12482723845) (lf 29140078370853) (lf 29140078370853)) (node (lf 139100905971885) (lf 139654889193596) (lf 139100905971885) (lf 139100905971885)) (lf 66526426865737) (lf 136904768684216))) (node (node (node (lf 1679493) (lf 3490067) (lf 1679493) (lf 1679493)) (node (lf 7315234859) (lf 13422362641) (lf 7315234859) (lf 7315234859)) (lf 125908377182403) (lf 1004422578034032798)) (node (node (lf 1237015) (lf 3424579) (lf 1237015) (lf 1237015)) (node (lf 33538661834789) (lf 12080382004) (lf 33538661834789) (lf 33538661834789)) (lf 1053955576194228418) (lf 66527500738601)) (node (node (lf 14832607389) (lf 3244397) (lf 14832607389) (lf 14832607389)) (node (lf 106115288703129) (lf 131955623329876) (lf 106115288703129) (lf 106115288703129)) (lf 48933972369429) (lf 69826572574827)) (node (node (lf 8412490009117514285188) (lf 835589) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 69823216672799) (lf 136903761928345) (lf 8389500989))) (node (node (node (lf 1433759) (lf 3440927) (lf 1433759) (lf 1433759)) (node (lf 1433647) (lf 16107044881) (lf 1433647) (lf 1433647)) (lf 56630687899719) (lf 7181492323)) (node (node (lf 6715326495144419672198) (lf 3244363) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 31339772698647) (lf 12214648886) (lf 31339772698647) (lf 31339772698647)) (lf 14832771277) (lf 1080992018976014504)) (node (node (lf 14966579355) (lf 3539321) (lf 14966579355) (lf 14966579355)) (node (lf 32439015923739) (lf 128657491050586) (lf 32439015923739) (lf 32439015923739)) (lf 120960574849172) (lf 1144046262788374702)) (node (node (lf 96218610196643) (lf 10200743943) (lf 96218610196643) (lf 96218610196643)) (lf 9371810785588751483038) (lf 14967070875) (lf 8523849825))))) (node (node (node (node (node (lf 1204357) (lf 8523751521) (lf 1204357) (lf 1204357)) (node (lf 819747502366670982) (lf 12080701492) (lf 819747502366670982) (lf 819747502366670982)) (lf 4362575921) (lf 68725987057755)) (node (node (lf 139273) (lf 3457315) (lf 139273) (lf 139273)) (node (lf 4228243499) (lf 16912621692) (lf 4228243499) (lf 4228243499)) (lf 113812943986883) (lf 1876069)) (node (node (lf 48929945346057) (lf 3211601) (lf 48929945346057) (lf 48929945346057)) (node (lf 11437233557518980268054) (lf 139650191573046) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 8707854109071898132676) (lf 61030211084363)) (node (node (lf 35736342749209) (lf 3416479) (lf 35736342749209) (lf 35736342749209)) (node (lf 855787295844155546) (lf 15301640288) (lf 855787295844155546) (lf 855787295844155546)) (lf 12617996333166656897094) (lf 62129856946225))) (node (node (node (lf 1220741) (lf 3195139) (lf 1220741) (lf 1220741)) (node (lf 128104447402149) (lf 1106016) (lf 128104447402149) (lf 128104447402149)) (lf 1597507) (lf 121510733455517)) (node (node (lf 10403094675) (lf 3244337) (lf 10403094675) (lf 10403094675)) (node (lf 35737416605737) (lf 131951596797976) (lf 35737416605737) (lf 35737416605737)) (lf 99135754527523827993837576) (lf 127558718357668)) (node (node (lf 6789122479188201341064) (lf 3440987) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 35737953558569) (lf 117660629778496) (lf 35737953558569) (lf 35737953558569)) (lf 14966972615) (lf 68726792478797)) (node (node (lf 3422871587) (lf 1187845) (lf 3422871587) (lf 3422871587)) (node (lf 106115557187757) (lf 16912449638) (lf 106115557187757) (lf 106115557187757)) (lf 66526426882133) (lf 811059))) (node (node (node (lf 7379382255801213173892) (lf 3195149) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 58827831861283) (lf 10201735192) (lf 58827831861283) (lf 58827831861283)) (lf 55530505183301) (lf 52232909938719)) (node (node (lf 117108257235091) (lf 3391803) (lf 117108257235091) (lf 117108257235091)) (node (lf 3959857203) (lf 131952670539816) (lf 3959857203) (lf 3959857203)) (lf 8560262142083443753096) (lf 57731273498665)) (node (node (lf 4093878293) (lf 3359079) (lf 4093878293) (lf 4093878293)) (node (lf 106115288719541) (lf 128656283091016) (lf 106115288719541) (lf 106115288719541)) (lf 5839167571) (lf 139104396091621)) (node (node (lf 88255274378863047984037892) (lf 13422862408) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 35738356244535) (lf 66526963769369) (lf 2072795))) (node (node (node (lf 253969) (lf 3211543) (lf 253969) (lf 253969)) (node (lf 7315234853) (lf 14362484822) (lf 7315234853) (lf 7315234853)) (lf 7822338331541218279556) (lf 6510338137)) (node (node (lf 47832447000599) (lf 3162439) (lf 47832447000599) (lf 47832447000599)) (node (lf 11363464594523139899412) (lf 136351522422836) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7315497035) (lf 132506789388489)) (node (node (lf 2080595991) (lf 3391859) (lf 2080595991) (lf 2080595991)) (node (lf 106115288604825) (lf 14362083414) (lf 106115288604825) (lf 106115288604825)) (lf 12544200349672429731860) (lf 61030076833871)) (node (node (lf 25841275035683) (lf 16107217008) (lf 25841275035683) (lf 25841275035683)) (lf 106115691372719) (lf 51133398278219) (lf 139104060407996)))) (node (node (node (node (lf 1335431) (lf 8389599329) (lf 1335431) (lf 1335431)) (node (lf 31338833174565) (lf 12483354682) (lf 31338833174565) (lf 31338833174565)) (lf 106115691421873) (lf 51133398294557)) (node (node (lf 1187977) (lf 3227943) (lf 1187977) (lf 1187977)) (node (lf 11879702695) (lf 98966247473176) (lf 11879702695) (lf 11879702695)) (lf 927851487757353094) (lf 59930162274341)) (node (node (lf 84628054252200188107210760) (lf 3424597) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 101717107859607) (lf 117660227125306) (lf 101717107859607) (lf 101717107859607)) (lf 5302214727) (lf 61030076801099)) (node (node (lf 53330676293657) (lf 3539325) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738222026781) (lf 16643981408) (lf 35738222026781) (lf 35738222026781)) (lf 12617996332616565440534) (lf 132507192074417))) (node (node (node (lf 73735) (lf 3326211) (lf 73735) (lf 73735)) (node (lf 128104984289445) (lf 1106022) (lf 128104984289445) (lf 128104984289445)) (lf 6644392003) (lf 995415378645057692)) (node (node (lf 29138736029715) (lf 3391797) (lf 29138736029715) (lf 29138736029715)) (node (lf 106114751783085) (lf 98967321215016) (lf 106114751783085) (lf 106114751783085)) (lf 128106595147973) (lf 61029942616135)) (node (node (lf 7969822190145161560200) (lf 3318163) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 66524279136297) (lf 12885737536) (lf 66524279136297) (lf 66524279136297)) (lf 1712209) (lf 62129722662957)) (node (node (lf 11476983971) (lf 10201636888) (lf 11476983971) (lf 11476983971)) (node (lf 103916399665309) (lf 138554169589866) (lf 103916399665309) (lf 103916399665309)) (lf 53332287348761) (lf 8121032761))) (node (node (node (lf 630801) (lf 3326221) (lf 630801) (lf 630801)) (node (lf 1053937981860438178) (lf 12080783412) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 97926681079912863791333380) (lf 69825364418591)) (node (node (lf 99516339658901) (lf 3277117) (lf 99516339658901) (lf 99516339658901)) (node (lf 3691405347) (lf 100067638165556) (lf 3691405347) (lf 3691405347)) (lf 58829979607107) (lf 66527500755017)) (node (node (lf 12684861595) (lf 3506535) (lf 12684861595) (lf 12684861595)) (node (lf 106115288719529) (lf 139651399532616) (lf 106115288719529) (lf 106115288719529)) (lf 6107619411) (lf 139104396091565)) (node (node (lf 125905692565667) (lf 14362386518) (lf 125905692565667) (lf 125905692565667)) (lf 69823350956087) (lf 119311441764505) (lf 2089147))) (node (node (node (lf 9961593105864873607174) (lf 3473689) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 11879686309) (lf 1187936) (lf 11879686309) (lf 11879686309)) (lf 8412670172896167501956) (lf 53332555735073)) (node (node (lf 100615582834835) (lf 3375433) (lf 100615582834835) (lf 100615582834835)) (node (lf 103915996881045) (lf 105565330604086) (lf 103915996881045) (lf 103915996881045)) (lf 7315497029) (lf 128108474212521)) (node (node (lf 86441664369572614550798358) (lf 3539315) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 7084382990303170461848) (lf 131955757547606) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 121510599237829) (lf 69826438291535)) (node (node (lf 56628003282983) (lf 16912523388) (lf 56628003282983) (lf 56628003282983)) (lf 140200686117023) (lf 50033349713947) (lf 1720444884026638398)))) (node (node (node (node (lf 1597603) (lf 8389402689) (lf 1597603) (lf 1597603)) (node (lf 31338833158153) (lf 13422878792) (lf 31338833158153) (lf 31338833158153)) (lf 106115691323553) (lf 68725987057749)) (node (node (lf 1204243) (lf 3457321) (lf 1204243) (lf 1204243)) (node (lf 12819226795) (lf 109961363914776) (lf 12819226795) (lf 12819226795)) (lf 1646665) (lf 13134568224772871192612)) (node (node (lf 101715094462613) (lf 3359063) (lf 101715094462613) (lf 101715094462613)) (node (lf 101167352037526) (lf 12483084346) (lf 101167352037526) (lf 101167352037526)) (lf 7449862223) (lf 13355938164155175485482)) (node (node (lf 106113677893785) (lf 3441023) (lf 106113677893785) (lf 106113677893785)) (node (lf 68723570860085) (lf 128658162139236) (lf 68723570860085) (lf 68723570860085)) (lf 122060287959238) (lf 132506789224625))) (node (node (node (lf 1122439) (lf 3482023) (lf 1122439) (lf 1122439)) (node (lf 8560081976655523119240) (lf 16107233392) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 111063963566275) (lf 53332690034775)) (node (node (lf 29139004497941) (lf 3522869) (lf 29139004497941) (lf 29139004497941)) (node (lf 106114751766697) (lf 109962437656616) (lf 106114751766697) (lf 106114751766697)) (lf 119311039013061) (lf 108202919607636519910162470)) (node (node (lf 50031738707987) (lf 3490145) (lf 50031738707987) (lf 50031738707987)) (node (lf 66524816023605) (lf 138551351017536) (lf 66524816023605) (lf 66524816023605)) (lf 101553901283135817486237712) (lf 110016382146554406048989228)) (node (node (lf 29139809902627) (lf 12080685108) (lf 29139809902627) (lf 29139809902627)) (node (lf 139101174472885) (lf 139654083887216) (lf 139101174472885) (lf 139101174472885)) (lf 53332287332425) (lf 16712007896))) (node (node (node (lf 1679505) (lf 3260687) (lf 1679505) (lf 1679505)) (node (lf 1417261) (lf 12483436602) (lf 1417261) (lf 1417261)) (lf 125907571876035) (lf 140202699579599)) (node (node (lf 6641530511650192507012) (lf 3408193) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1482805) (lf 116560312827956) (lf 1482805) (lf 1482805)) (lf 129206509478091) (lf 62129454227529)) (node (node (lf 14832378013) (lf 3441003) (lf 14832378013) (lf 14832378013)) (node (lf 136901614297257) (lf 125358553464916) (lf 136901614297257) (lf 136901614297257)) (lf 6107586579) (lf 9298226494919463764140)) (node (node (lf 125906229469349) (lf 1089632) (lf 125906229469349) (lf 125906229469349)) (lf 69823216705591) (lf 136903762026697) (lf 1144052859522465978))) (node (node (node (lf 1302663) (lf 3244315) (lf 1302663) (lf 1302663)) (node (lf 15906218149) (lf 1187942) (lf 15906218149) (lf 15906218149)) (lf 56629748359235) (lf 7181475939)) (node (node (lf 118209782161559) (lf 3490121) (lf 118209782161559) (lf 118209782161559)) (node (lf 103366241058964) (lf 119858981978166) (lf 103366241058964) (lf 103366241058964)) (lf 13758980293) (lf 136904835670185)) (node (node (lf 14966595743) (lf 3449251) (lf 14966595743) (lf 14966595743)) (node (lf 33539064487963) (lf 14630518874) (lf 33539064487963) (lf 33539064487963)) (lf 120960776315076) (lf 140203907735759)) (node (node (lf 56628540203047) (lf 1187847) (lf 56628540203047) (lf 56628540203047)) (lf 7084410014100092207262) (lf 12765561280206010400794) (lf 140203706269886)))) (node (node (node (node (lf 172037) (lf 14167666970339759226944) (lf 172037) (lf 172037)) (node (lf 89464347826474012186542088) (lf 14362402902) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 869299194305118368) (lf 68725718556701)) (node (node (lf 1812127763) (lf 3195179) (lf 1812127763) (lf 1812127763)) (node (lf 16040583343) (lf 10201333784) (lf 16040583343) (lf 16040583343)) (lf 40136939708425) (lf 128108474179749)) (node (node (lf 88520954912905) (lf 3490135) (lf 88520954912905) (lf 88520954912905)) (node (lf 35737953558581) (lf 138550948364346) (lf 35737953558581) (lf 35737953558581)) (lf 14966989007) (lf 68727060930667)) (node (node (lf 2617548835) (lf 57349) (lf 2617548835) (lf 2617548835)) (node (lf 68723570810925) (lf 139653278580836) (lf 68723570810925) (lf 68723570810925)) (lf 122060220711062) (lf 1085498367919390896))) (node (node (node (lf 40134926082057) (lf 3178761) (lf 40134926082057) (lf 40134926082057)) (node (lf 58826892337187) (lf 16912539772) (lf 58826892337187) (lf 58826892337187)) (lf 46734412128323) (lf 69825498701911)) (node (node (lf 83417800140907063963435012) (lf 3473719) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7084346957107568115856) (lf 11275075624) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 7969930299079227113608) (lf 1908841)) (node (node (lf 981871590655615122) (lf 3424613) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 35737953443865) (lf 119860189937736) (lf 35737953443865) (lf 35737953443865)) (lf 132505178595529) (lf 139104396091627)) (node (node (lf 55528357437477) (lf 12483338298) (lf 55528357437477) (lf 55528357437477)) (lf 139100905971869) (lf 48933972287513) (lf 136904768684216))) (node (node (node (lf 1417373) (lf 3522835) (lf 1417373) (lf 1417373)) (node (lf 3288703013) (lf 13422960712) (lf 3288703013) (lf 3288703013)) (lf 117111747322053) (lf 1144036915530088606)) (node (node (lf 30238247673875) (lf 3178821) (lf 30238247673875) (lf 30238247673875)) (node (lf 31339638464533) (lf 125356405981236) (lf 31339638464533) (lf 31339638464533)) (lf 1053962173398212802) (lf 57731139051561)) (node (node (lf 1302559) (lf 3342701) (lf 1302559) (lf 1302559)) (node (lf 136902151184565) (lf 136353669906516) (lf 136902151184565) (lf 136902151184565)) (lf 51132995625029) (lf 69826572574823)) (node (node (lf 8412526037914533249156) (lf 1089638) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 96114251527134608856825886) (lf 977398781112287384) (lf 1711436585126035516))) (node (node (node (lf 1695903) (lf 3178785) (lf 1695903) (lf 1695903)) (node (lf 3288719403) (lf 16107315312) (lf 3288719403) (lf 3288719403)) (lf 56630687883331) (lf 6913024067)) (node (node (lf 7895918115861830975622) (lf 3342667) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 30239992635415) (lf 128655075131446) (lf 30239992635415) (lf 30239992635415)) (lf 15906513101) (lf 1117020815994978472)) (node (node (lf 12819095703) (lf 3187075) (lf 12819095703) (lf 12819095703)) (node (lf 11584834534455804051498) (lf 131956025983066) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 1761367) (lf 1080995317913600174)) (node (node (lf 100616656707747) (lf 10201653272) (lf 100616656707747) (lf 100616656707747)) (lf 9371806279240076607646) (lf 999920078253801626) (lf 8523849793))))))
set_option maxRecDepth 524288 in
private def p2460640 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27b43e389d0894b008c00f801d031e0444405886d10de27c44198837121a23d42b686030cda2744252865319a930ae4e6810901ba008c010801f003a32ec4e08cf318ae26d44dc82c5199e0c0461589c905ca22bc45a8833107221b444988f11226044467a856d138a27543378beb095530ae62b89b90046008400e8c2b0b361eec3db89c508e20da435f89b1189e087a667cc571372333c6714cbb81ba04244e6801f003a32ec41b886f133e044265dc7b70d7e166c2388023003a225c47a84a7138a33f465d8cd113713356238859e999710cc24741098212339a664c74900c9316e10f889b9076226a084c1090b4233244e08cf3136a315c4dc82c519960c0466a8893106622bc62d4ccb8b4204246658ce2912b25dc44a4d1b98ce24ea68cc93b0d29345e63e8c2498c3008c0108c609a2b1d343d14ce58e9a3392689c3eb192d342e5e988b098970c74011801d066a0cfc4da89b118661ee44ee86bf0dee2714685847d1896253a688cbd3121d343e3dc86bf0dee1bcc37689dd138a27944ec847d0ebe343633a86b29a171afc0f286f70dda27744e289d91a1311f4683c6750d7130f64778c33195e32741f387b90d7e32dc4d0c9dd1342008c00e801b040a004c0d582f105ea0ed406c85d7187932de35f8023003a1bdc65b4d0599722722681c6750ebe1b0435a4d0187c60c5267fc023003a30cc1a681e50f721afc65d8cb699fb008c010801d0f761edc1ab83530d7e1bc437589b1138227944ee89d9055219d4111869519f733ac4494cf98042007c00e811105d233c44364cf78536020a324c6490ed61fba645cc8b13e1233646683a299ab168466a8cf58f6e32ee010801d0d7e1bdc65d4cf386be1eea615c021003e30dc3db87bb08e21afc37b86eb06be27744d889d9136a19d46154cf1930e22ba645c9d5101e322a62ec021003e3172669c023003a1afc66984ab19df14d44f24cd78d9e1eca62dc021003e316c3dd4cd18ba23342665cccb19ae27a2667c7bb06d2333a676c8f119d7261c49e4ce990062752673cccb13d133963a7806499c7008400e87bb0f6e0d7c1b486bf136a26c4162821f060633865ef889099bf24e44384cc9999627a42d087b713aa17144e286f11991337637887b699b71d9435e4cd988be15da66bc5a119ad334666887b699af1edc6688cd5938a17144ea487592fe21d2669c6f3199f333c4ee4cd193ba1bdc667c1f11361333637b8c6c9997171c4ea4cc9903a2792663c023003a32e43dc87bb13921afc2eb8cb7996e2712662c72b0d82308a661c6f313c9089e1a987b9134e006c1db8c3305e210940d5822704de0b0437281dc9983135421b4cbf8f9226f265ec3b7068e107a65dc21f136132e6011801f196132de253847d13b932d64bc8bff0d6932ce23280649963151c2b44caf869a0c52656c8b3043e32ae41b889699531eac456899312c9329e3a98064994b06b41274ca3930e2612650c3531342006c6198c970536081400981ab05e20bd41da80d9193f17343dd4c9d869a1eea64ac353192930e6011801f1871326e5ef88ac993320cc4a44c97868e0c5264ac3eb0629324e15e8422989b313410f4c918caa167a647c2bd084922de41d88b6991b0da415e823a99171f0c4f64c8987720192643c569190b20e44894c83927a1a52640c4710b3531fe34a8c7d8ad231ee4a08963122131e61728c77922631d649c88b498e70da43dc4c7191e231be4c3890c98db0d8c3de4c6b8d2a31a65fd88b298cf264c4c84c6583ae0bc2631c47b0d65318633a8694933f063c4ea4001934a00044cf806f03f62154447c971111d317e1a987b898bb1ee462dc35f05ca26d2462c83d11893166010801f05c9315e1a987ba98ab0d4c2124c4d912e20dc6264c5388e230da628c463098d313e2538c49113131364bc87b29897129c624c83911ed311e2eb87b6988b17443db4c438fde246c4bb899698830d7c3dc48eb92e223aa61fc67d0f5530f64e2847d094d30ee2a786430902161a61cc5490ad130de2e5859a985f008c00e8c2e986b0edc2124c33869a0c5a618c1f113b930be253850d095530b6163839705c130ae162832103e20b9435c8c29915a309e4c98946984b112434a4c238cea1a4a610c4650ae60bdc1da8c1f8766019260ec5490f55306e2e68598849309fc12448fb91f625fc46f4c198d4e1a94281874b00c9305e35386a50a06119a60ac6770e3a1c4a609c6770e421c42608c99312a5303e33b8716981b251c605c993112130264c38974980f03ac0748bd8980b2a7c05d8adc98070c0c35a8c01917e2ffe4b1894c97fb02b42b34bfb906e25025fcc1c1157d2fde073830497eb07c41814bef97de245a5f9c5a10b2e2efa5f8c833121a159a5f7c83d12152fb635486a30dda076a5f5c6bf0f6d2f8600281c317c1214e429884780a220a6414884697d31d6c5c44be78eb61ad25f2c82300092f8e0028be180a2208c4bf884497bf264c45c4bdd91f625fc4824bdb88922d025ecc1f503ee2f5e002806f104e26044294bd590a601ba5e9c83513112f464b2899312e52f3e1aa812c979b03dc2cd4bcb81a615ea5e4c0d305e92f1e19b8aee978b2f145b385c316792f162d685b116812f0e1958aef066e2b3a195c32506562b4a5dfcbbf17822d442d68b54978316e42d38b66977f2d7c5b885a3171d) (q (ReplayFast.packedGroup 6 0x34ec52d494d94a60b3452b4871816e0b8a41cc1b30b42024c04786bf0d861b14346823d1506297c1b185d70ba217745278a6314ce291c05d8cb08d6f24f40d98a7b0cee024c04886910872358c52f844914c61adc5418839063a21c44a68a4f066e296c2118a6f07d6200c545494d863a024c04882f505e2034c523834314b6108c1db83eb1a962a1a438c31d14a60c941988a4f1792291a41cca7b0cee06cc21c8d6314be112453186b715061a1c2d080950126023c02b80550f6625cc41e8947107208cc0f28d650d6920e62d08a7b0cee06cc21c8d6314be112453186b715061ecc4bd883910e225cc41e8947117210f434380950126015c02a894d1acb1d643b2879f15161f0c3ab494d8b421acc35a847d093e11ec53385cf14de291c4a68a53069e206c52d494d9aca043c4a6818f149e0d6c52d4d6593ee269c04280df01c62f624a6c2c513ee269c0428305021e04340b280af17b11ade04a8093011e17342ed86f314ce291c3d08237047a11f43ac81e5063a0d5c1b186b714a6293c4a682c501ce20dc45f83069ac7168404a8093011e01d403989fb0dea1e8411b84c1047a1d640f28471063a1adc4a3883d12e61ecc54183570ba2082c00b84949ac31e043cf4d5f908a014236ac09501261afc36a8d429abb07046124d5b9aa21eca6acc80f1505355e2a38d558176159a6a9c80f14dd35463618a769a9f11243484d4d98fa1a425f2c82517c9352e3fc8a8a9a9311f42c34d3b9a76294a6a3c389084a296a69fcd3f12f5351638d871f1a871e8c53f4d418d7e024c5398d1f0daa29fa69fcc850acd34f65298a8b1a770fac2114d3981760b8a69bc7b3063a109269ac4491a671a4463d85649a63090412385f30be204cc09b84cf09962f8a697cc690d2534b621a84f708d90c3e0d5830f05e932261dd8c889a5713fc27d86a29a530d3c1894d278a02119a692cb411a4717445b34d219a422b1c55b86cb1585348669086e10da62e8a690cb490d9a2d1268fc05500ae02543ab87a29a3b2d3c36f8b9e9a1f29fc4038a8a9a0b0ce401f811099ff2dd42e68b6299fb0b141638aed0f9e2c1a67cccf9168a1b7c5614cf98d8a1b1c55b4cf58f861f1c5dd863b170133be0b9817f084133a6409880717721f0c5dd45eb8fbe260c41e895312ca1c442f587aa99cf1ddc29f87a099c70edc1794cd58b9e166a604cc090f6532e63d98cc71971334e15e841c9973169c65c4cd183fa08e247ac96311e9333e4f0872113b1331e6378974998720e44bd4cbf92261a5c41c894299430d943dc410993d232840844cb798de15b2650c001135a32dc6508c2a9977079418b4ca18d7e008c00e85a10bb617742ea89c9138a27544e68ca1197132de18e87b8821304244f44c31907a251c35c4109800226b408489b5196e27346188023003a1ee435f87bb0b42177465d89c513aa32864868911106620dc4788941194212aa618c021003e0d641b689b913620b1417288af116a20cc41c8893122630c43db8cbb8b42176c6824cb7800226b42ea87bb000226b42ea8109136a008400f835906da26e44d882c505ca22bc41988930f6e30c6010801d0d7e30c2650c9bd19dd323e4c9893a991725dc48d4c0d981a087a630cbef0b0d313e4c989168213318400089ad06ca037464587b913aa1eec2ed85dd1392271465c890d122220cc41b8c4f021226e2645c001135a1684641c3650f7530c6618821e98c3273400089ad18bb0d94625c5d50f7530f6613893a937b1afc37289a193ba31844ec48d190ae2584468499f83ae1ba4352489788fa1aca432c86512fe21fa000c00113d2225c64548f786b6324a44bc00119d227a242dc35b191d12961d282f0844f01bc418885a8213225c47a8cfe800312940848001063a089c4da83391362008c01087b9196e1afc37688f113ba276441986751905089e06e84a501ce26e4000831d0212312c4e0810313aa32bc1f589f107d20f9c4d387fd13da0edc11382f302a60662437c3970701194e4a3899311dd000608480dd094a039c4dc8653138200044da83531a0226f41638021003e0b9445788b5106620e44788913198d000625280e71372037408480e50002194c4e083530f721afc00e81030042325c6198c3d07d60f9c0f2883d13e2251c68789b1043e226441c88f71341194e4cf801f003a04444378837112e23d467f89b519f2194c1c58cbf13d930be2a786370be500064dc8001133e30ba000c9b9000230be62b89c08003007400f811110de20dc47a88971372008c01087bb0f6e33f41ab86bf138a26c461784a7043e088c152847d0001194e1ce8cf8894b273408480dd094a30ac2e889c513aa0c74011801d0f721afc32989b5067226c437986ed18ba2772329c31d0f721afc65d89c1185617444e285cd139227540818023003e0074329856d121a20cc47884ab0a6a279437989b119420cb44dc4cbb985617444e289d5063a008c00e833f13621ee44ee86bf0de61bb462ec9e513b214d46308ced095530ae18e87ba894b273408480dd094a30aa627c8f11126008c010801d0d7e334c10f84ab136214d466144a593aa17344e485d1138a12944e08023003e007462786530ce215b44868913106620e447888b509561afc3dc8c5d06a60d7c4dc82c51369313e011801f003a04444368833121a15b4329c6170c06) (ReplayFast.packedGroup 6 0xd0c3d948458126023c35f86dd047a292a10ac0ad012e29ec33b85a1042a299c2e688ff14de298c19b8697128220dc48885690ada152430b8a6b0f8e2a1a19bc94d14f508561c48a7b042a0cdc38d871d108920ee41d88d8866f040c19b48358f021e8219bc389042a025c53d8677066e1afc349893b107a251c41a8a5f14ee1afc23e86b30eca261241ac7b50d7e01cc4fd80531356175c37b86f101b2292c53f8a77002602943ad86b5040a07c418b8a52866f15fc3438095011e01d44fd805700a626ac19b8a5f0bae036400a846d092a130219bc09714f619dc5e48693128220dc45983370f71144623e83b18eca1aca19bc389015a0c7417582e9149d0856056809714f619dc2d08a870e4229bc10a8a630bae297c19b8989106a24fc5e48692866f1c843ef87fd0c0e2a2c3e68a6a842b151c30b8d110acd025e53d86770366025c419886d11ae252419b8a831b0a296c2888d8114960704527821505ea0bc40568389076236245438a670e4235e4523833f1b1603740738a53062a0fc43ff8a8a9af316842ed85dd14c629bc52f85470892185c2b48d119a221f7a10ac6770366360452581c1149e296c2d080950126295c6c380ad1b12299c10a8a470bb6177408c8a6314be151c22486df0ad2242c488883d106e25944a08d6f0d22294c38d871d1af630ca10aca5b1496361c0568d8914ce06cc2d0833f1b16037407382f114a60e2418a83c51af20cfc0888215081536262d085d10baa29bc52f8a47031e00fc19f81109b0f06cc17a45119b0a296c19b8a83012e20cc45d831d1b0e293c1b1834d1496294c2888a57078e0b346a383028a230cdc5418097106622ec6c28a5b1b0e293c1b28a47069a294c3da831d10da06cc6c48a6701ce362c056851105ed362e2d08d790215144634380930a21362604b883311760cdc5418d8514b6361c5278365148e0d8c52587b5063a23c443681b30d0e168404985d111fe29bc52f818f0dbe00fc25581110a6a02b453f82f70762347a6c3c7b5063a06cc049808f0382292c1ab823714a607941628303078e0f3c52b87cf1515361619b8a831b0a0da41af8a4b0382293a6c2c3371506361435f87b89b0b29ec0d98677012e20cc4a483371506360452581c1149e1a1c049809100ae01542128423076e2a1c3ab8a4b012e20cc4a48a7b0cee0254049807500e629dc6c18a7f0f3e1d643c086b507d607c45294d83902629ba6c0c093011e08cc11e81e50d7e1bcc53f8be714ed2f4e3ef8bd3127d34de1a682f097931b1453b43378b42025c419894912ea0cdc5e446d588fa1ae219bc1b314f61b5469b8a4b0cee0cdc18e8d5a9aff0f141eb84210756295a19bc0930122023c119823d03ca1afc3d98425076e293c19b8a8b14ee35f63b286b49a6f024c04881c10dba293c1db8d369a7b0d1c21246d5836629ec33b868700ae015454387571a7a292c36a80950126023c3d9831d101a08cc6bdca7f03ca35ec3cf4d3d8126024436e87b3063a0cbc3fc8d3c9af71d6435a8a769af3063c5374d77888e1a426bac43d08ea129a6b9c0e7078e0c1204bc0971ae32a0c5378803101e358c5454d6b887215f26b4c1f10d7134ee40189858f862a2a418cd53150d1ade2a5854d17c51a3e33b872308961a4204bc6b7149607045278967127a24340d98a7b0cee025c347883114ce174452f86df130920c62d0883114c6175c52f86df1a75359e0878d439172264c4354d3b94f619dc4c2c691129b1c6c390871d150e211669d8a7e9063151c2b48825815a0bd2347ca7b0cee1ed41a6835f14a6296c41186910dbe297c2eb85d114c6299c2a3868e90470254049871b0e3a350a347ca7b0cee1a1c2d080930ad202b417b8d6f14ae14461d88a871a3e205453f40978d6e292c0e08a4f037206fc4b3890d036629ec33b85a113ee269c0428053135623fc533851114be175c2ee8a6314de291c22584430a8e1a3c2b3861900a221144128823000a025c06c82f5069a294c16887aa8d1f27dc4d38085016202e45f1451191fe299c34786b71496070452781b9037e26144b38955036629ec33b85a113ee269c04a80930892111c21e8a630bb629bc523803f1ace29fc4a6831d0f6a0d341af87a114a6296c3ac80e7031e043c435883d1172245c6b487a905a21c442c480050a2218dc418882e9ad30c1c6a3c1f114ed25365378a670d0e015c02a894d0a9e351c53587c70ead25363438a7b0cee015c02a894d0eae1f8c1784d4793ee269c0428553000a208c412884500a2351c69d8a869a8f024c048861b0fbe205c6a3494d94de176c03889fb05ea033407f8d3b150e1eac40b87fd14b62a2c2528d13129934ee04a809300ea01cc69d879e9acf1adc525844914c629bc47f81c1149e259c0d98a7b0cee35a46b58a531ace204c1788a870762295c6b7c2cd0f5535ae53785db00e227ec1a682f505e2033407f8caf1ad635b64098a869ad701cc03883b1076e1f0c1fe4d6994de299c2a78a6b0f061f346874d6786be207452d46b78d6e29da47fc5d10b9a297c2248a62904f2604413485390a601ba418c4d1106223fa35bc6b71acb29fc53788131a1e358e3e18a869a970b14182483986c608f235bc90d14f60254049807500e620e435b871b0e421e7c5438d3b8f861e02658c3b71793296c40d8a6e866f024c0488337064a))) (q (ReplayFast.packedGroup 6 0xb8a426c051125e213270fc6451c3b153c2c34e1b8f4a1a4270cc60716a5385e5b18e158ffa2d52709c79b09fe1e82702cc730de62d743e48e0516c1384616280e706460c1c4a9858c9c1f204c5b04e0d8cea2d5a705c80316a9209e41380049053014441488a491c725c44714e09900e2d52703c3a9032e107a483c0ad05c52386483898111c138164098b549237153c4bb891b0b11380e37b87b89c031bdc4684dff8086049a468c5dd0f791d8e0fa86810d690f7e3b0876300de23441ef4dfd8912166a6fdc1b305c137e60b8814b033137be6f786b29bef1bcc3dc4df58dda1ee26f9c7fb16c11efe37b85d10f7d37c62a78b529bdf1e942c54cc988c21a8a2c2c585060d1d2e3a58cc891cf25fc4734ded859a0f5c1c0475580c2017c3aa43fb82fe060c60d43f987f601f41fc4deb81ce16cc2c54de98c5618a40324de78b4620da6f2c2f505e2056406c4de387d203cc18a4de18f9a1f545904ddf970a1f3c5884c17982e00ac3534ddd89fe150a69ac6751a69376e1938dd9859a0f1c1814dd78de62532699c5490b6e34ca24dc9670f55102624d8499093e19cc2048220980719f46014ced99da129a6eac1f11b661aca67bc03b19ed374e15987790f413746013802b0af51a5e2db85490d2d373e2e88cdc9b9b07042248db69b971b943554dc9858e0b145764dc78b9a15e260ec449183a1a445fd896a9b8307046e08c8e9b8b05fc2cf4d6f8cea19dc5d049479ade251c46b4dc399f6087a428c97f10a1370663482e089bb10d426e4dbf9702175c59f4dbd8d6630f43484dbb8f56251c2c34869804e00ac2be485780de03b442b896110d136e616382e09b6f159463d86949b6b0fc418d4db398020c0a638c6c10892128c63885648fc31bc43f04d6d9ada29ba6d8c6c10d2136be1c487de98a3175c628490f92ee243a49fc977127d0bae17587c705d62a1c5378dad8ffa1f345454d418cea1b1c6a048f392ee23ca6d5c67d0eca330a461c8db118536a633a872b1a9d369e1b3841a9a8f351c5254da588fa368e2c386b31b3f2ffc48e47e1812a023c4fd8075098a131c22a84948e7f025404987590eca1e7c39f8a7a85d7368c4c28da314de1fa43e287e105d6343a6bfc6bf0de6367a19bc09301220f146bf8337084535fe04980911afd368e02980570c6531463758095011e31426d0cd0f14dd367e4a086b49b2b36545414c75812a024c37287a2981311c42cb4913922631d4171490d981224326cec71d1b31366e073832911ae0f3c4a98304986b024c048835f1869366633b869286030c0435d4d97860a301c181485590aa01ba6cac80314dd364e3ac879e926f24e449b4d91812602441f58d8f86a6108a6c6ca7b0ee61e7a605c7ab043e302c4b24d8b8ffa29ba6c4c6751ad1361e069812e9b0b0f8c52b4d818122023c07b8d7b86b204b26bcc75b1ac719f43594c8181ba32026b0c2c505c135460568d509ab703dc66a4d51887215ea647c1c1184522e664788b89a83070434a4d3f8e361a4269dc0bb05c9330e0f886b4993307c43d586b51932259a65fc997117b25dc45e4cb1932e252e4bb894a98c307041708c6918492f461e287ee979303dc1a8812c9323170405d8d3f0f65254e48f89391181251e48c898712cd25060f88a4a927b151c23e84490b0e2fbc2b2491798c223fa154c2a90441235e0738588907b247c66187b2906b242c073883d122e1622418c83105c51a5e22485648a2329bc5458511012a024c03a8073100e20d453f4511812e29ec33b88d7151629bc4038a7f0de21a5c52f8693127620f44a3851091af1f0c53d8677012e2a1c3908693127620f44a388d711b3360c53f48d78de224f452f48378a8e1592418cc4f1159208e53788131ac51a5e04a809300ea01cc38d8d60866f0d4c5294215812e29ec33b85a1015a0854523883114c60cdc2ea85dd14ce297c2a384490ad2244441b89410d2e309435f8822866f29bc5418a7b012e085452380ad066e34ec5434831815a0cdc54385db150634ec53743378cee1c8419b8a630bb60d0a19bc3370687354c54143378b4220c42ee8a6f14ce297c30b8449197e23fa10ac0970d0e168410a83370686235c54188d914dd25361b187b891ff151c2b3483194de16842e688ff14c61a5c30b8830927b015c02a86870eae29ec33b809501261e7c3ac889714ed236654380930122205c4098a5b14fe10943da8d1e91af2a1c3438a7b0cee024c04888111a82296c3498425127a0c7460448af92ea1eca1a1c7c30685211636188338f562f443d945118d7e144453b4343810a024c04a89a713ee29ec2d08097015a0cdc54583430cee29bc3e38a6b0c761f2452b883314c622bc49d883d12a625944c8884514ce173469d8a82908b29ec545854f0f5629dc3b288450e2522be049809514f6025c33b807500e61a4c35f8834908b0de43f748338cee152430185671216244441e88371246254c4a08d310d261c4c35f87590f4120c663d856c86870854343805700aa014c3aa87e70f8e15c431742eb812a024c03a80731ac1085653d821515060bac3908a87196208545418389015a025c2d08a4f067a0ba4457883312ea356a175c21515060e24056809714f619dc2d082eb149e0cf417488b3106e25046a8869285d729ec33b82ef05d62114349893d106625d441883b714b6) (q (ReplayFast.packedGroup 6 0x39d61b587ba82c7232c6088d310e25050e0b1809f028604e2135c72504d539ce1ac87b891db19d433d88ec90cb058c0998137032221940764881832220bc44048ed806a143c242800511d939c630a844b0ac939be56d863715b139b65aa8b530c6e2d42735c67516f539a648789269ccf153c2c44e659cca0cbc19d8ace9ccb2abc1928ab093570e2c4d54e639cc639945bb864516cd399631d863f16c9398e5c98b750c6e2e1267accf5171d398616683029cbf2e3c3038b809cbb195c32c80109cb7147c29384c49cb303541da82f29caf039c2c64e5595fe1c8457d4e53957e170c55b4e51868a00fc1114e4f973e1b745664e4d82ee0662725c74b00ca119435445238a4e148c21b486980ba016431988689c9300f401c859a9c8f204c5534d7d8cfa35f2722cb8b0c0e2df2721c3c907ae2bba71fce3f1c832ec43908b9e9c7f2ec46c48b9e842b08545394dc19ade1c843484d898cee1a42513ca2717561c845cc4be98a6a00fc2544a43973e2b345d48d89160d197e014802705e9196e32f807f0cb528fe0c080fe9477254c1834a37946e28ec2e185c9153d28ee5a085c7152d28de5c78aa90b8a2d2a519c45f097d283e22a84be8b6b16d45074a2f97d22e2a024c08f009128ae5158ab106522a32515c33f064e2a42513c71f0e562e5a511cb870c0e2de250bca9d01ce2bda2daca1716ce16d454f4a1f8af6056c2bb4a1b81f20c5250bc5ad0b8e2a6a509c9650b5a25c24f7c01313dd283e5c78b710b5e2aa2505cadd15b216b45734a0780c204f2501c49b0d72160e2c18306930306b44c049ff838230b24fdc6c1158527e657d8359154127be06689d385ea0bcc13a81dc936f11a42bb49ab858e0ccc0e082e09327175c4c3c6eb0f79260613681da92ff06fc61149778d8e370249ec5a5127900664f3801892e3273c4bb496f939625c24b6c9c312dd25ae4dd896c92d327bc4b5496593ae25a24b1c9eb12c925864f989629273278c4b0492f938e24e2494c9b7125d24964d789289247277c492491f93b6248a481c9b3123d24064df890291bb274c48048d593562372041c9a911a900de0128036805b268c0164049804a0122022c0250089011e01280468083021c017804080230044041400f801e020a006c00d0105006651b801892ef287c00c4971943600624b7ca13003125b6505801892d728fc00c4969944e00624b2ca3b0031258e521801892c328cc00c4939942e0062497ca07003124a64ff8018924b28bc00c49239456006248fca030031240e50780189203288c00c48dd93f6006246ac9f9003101e603c801880ef01dc00c403d807a006201dc03b003100de01b8018805b00b400c407b80f6006201cc0390031014646a8050800b2354002406f925e01ba417c961105d20b64b0882c91532584454484392c2210a415c9711055222e4b8888a908325c4420489f9302227a44ec97f1139220e4bb8882886325dc218449b930e126a42fc98710bd236e4c38924918f261c463487d932621f242cc99310b1232e4c9892290bb236c42e40a391b6028a450c8db119521ce46d88728a3324e428c44f3927213ca425c9391095222649c8928910f24e448f426b92c609aa0d4c96303511eae4b787aa910b25b43d5488392d21eaa43ec9650f5521ee4b587aa8a33240c28c44f3920213ca218c8dd086109ae450826a8353221c0d4485f910a06a242ec8890351216644181a882df21ec0b7484f90fa05ba051c85f0145212e42e80a280df21640374051909e0142424c84900a120be4258050800b20bc002482d905a0012415c82b000938f633b8c1c984300ac61043df8ebe0f7a630c6df18c136f633a8dbc9a6b1b1469a4c078062301a5ecc03317b136a63658da893230cf44c847e18bae1f8268fc0931a3d336e33e8cda9c030db47004e3b8dda31ca71cc3511bc5323e3638c8e9973169c65c42ad81160ab2155c08b0555064604481908183007c06041c5804207120e3c021038d03b601880ec83f300cc0fc41fb806607ea241c0350905121601a8484889f008c227444d80461132228c02308a1010600e80408a73023429c4537811a14da05fc01f017d37761af84a49b0302546ee4d278baa3602665c03d199533a60158d268a8b20646744495807a1252248c03d0921124e01e8492891f00f4247446b805611aa024c0370091150e04a8542858302542a240d7804e035a06cc02701b1036e01380da857f024c160425981260afa022c0370089011e01b80468493096412441998122066207ec03901f903fe01c80fe841300ec104410180720402233c02b08cd0b0e04982c283c700a40f1419b8122066a103c03b040d082e01d820a840b00ec102446d805611b2234c02b08d111be015846e83c300a40f041dd805207720efc02903bd076e01481da9bf302446fc44dd89ee13726efcde11bbd34b60158d2c9c6f1bb43de4e35808604b261fc53b097d259e4c38967187d37de1b48df69c67065c2124e318a56147c3d045218f3614843d14e099c122d72717c32317ed38b65b0880f16a938ae70b8b6092b3258c4ac4e29808604ba458c977116125564c389549c4f052c20f4e059c0a2d7c7058e268e87153c5a847418e821d0c032485190a201ba713c7cf16c537be23e8dee9ac711f46b14e258c6a1fda711c28b05120c0a710c0b70742) (ReplayFast.packedGroup 6 0x9479750038cf219ec5f14ff38dca3fcc4ed500188fa35e2418c5470b5202ec41888d69b3716a46cd4fff825e04ac0b9819a93bf24f44ef4ffd8cfa36ea7fdc6b901ca3ae27fcc72b00313fde0058009000e1bcc7f74ff58dee1ef27f9c00b0012001c37986f11246240c78d89c69fe3112c2218be29fdf204c00c4fed8b46151c46b8bef1aa93be640589c29d4b201c00c49e38d7e002c004800713b63be43a289231d4a278a7f5c67d1b453fa60058009000e039c18288c1110e235c2a78fe78f8e23726ccc1c31b313f960f8867f060e03a44154fe386ca3f8606982f29fbf162c7eecd9f0d713f6e23e86d3007e1ae47ecc653095110160f880e708fa1b4c01f8deb123a2484655887311860884087840506113f5e23f848117ad3f561de83bf00c93f4e46187aa9fa315247e7c6031aa93e162a385a91f093f267e48bbc9f9b3f2459c4fcb886612527e4c81717253f1e2d48d569f270b143608675191e25dc0f8893b073a309c5ef86b5060e0c0c0b683de9b3b19dc7c98d9c9f8b24fc45886931f871e9c1704fc1869a0d2c2da444d89ca11327dfcf930d213ef6537800f001a25925f0c1bb17c13eee2bf86b903ca0c4c18b83f501fd3ee633d82c909353ede1a683129f6b0e5c30682e318ee159a7d9c17901f93ec62a884750b153ebe05782cb05c532ce2bc857b02ba32ca60fce59183d3eb602184c297cf19f45f3469d8d3a1a7c2834fab801e004401c4fa98b36149c6654fa78a52332a7d2c08d010e12ac52e4fa38cfa2cba7d0c5490be53cb605280d682130aec3cf401d803e00740848c591e5a26b27cfc87312413e762b48f9b990a221269cc3351a713e66257843308d13e5e36c8d9c9f07252c64585b31f0536760e08d9c9f2b31dc2b44f9397f621ea7c8c02f006628a47c7c1c1043d329e3a88ca69f1b00d4018858a907f20fc0204f8b8446087c14082ac9e430b1c1ca8f208e5b112c3968ed89f130e2420f4f878c1615927c2c0bb0ad13e0e23e8f818d661e942c34f7f8442087c12f82ac9efb118c3514f7b83e239827bcc68103d61ad27bbc43509ee11a27bacc8f17513da67b484a29ee7172c2bb4f718b9e15e2141c2830441261e2ee89869edf1a9435486eb08cd3db619c8d389ed7118c2bd4f69989e23ba764c9dd1d913d9e2a3858691d323a42414d7b81ee17546bd4f65867221c447388469ec7175c7954f618e7a1a8a7afc4711ab53d663048f589ebb2eb433b8b9a9eb707c45c44f59826617ca7abc03f094d3d5610183129ea7053405380d69cff00d40178e7f142921c6163839510e13d465ff86ba9e9f0f6c1ec8bd49e9b14c423c84a89e971cd44bf4e9f859a3a7a527ca4f001a004400789289e931b445d44f478b5a2dd270cc6171c313d160ab812e9e870d447994f418a2610bc5eb4f3f88fa2ea20b2c16d02ca043a79ec6d317513cee33a86c70d293ce600789029e6f003c4b14dc18e06370204cc0990aa6162279ac6e518bd3a3e7478bac9e6703dc18a4001803e0074000810c9e63284450c8e8313f93cbe07b812a9e5b22d466f810c9e57118c2bb4f299b72239c793c1b717c5027e2a9809f0b113c9622e85769e4721d46af4f21817a0b9a78fc54d016a159a78ecbff10f53c6e33a8c609e3314542c3443f90a210fc5ea4f178cee2b8a78ac0b902213c4e22484a6887f357c21f88269e2319ec33c88269e1f18fc7754f0d97123c2e3b28b8a9dfb152c2a688268cdf22d466f8c85116623d45fd80bb0b7600fc2248efd1a0a19bc2554f0988ce1aa2778c5dd1de13c1e2a38b749e0b2ce41e38b069e0721f449d86929e0317547444eff86a2107277ec4490dbe15943d28c24850b0a14144821a887f152c21f85649a4f294c5238d2714cd3bee5b68c4b15493be64ed87450e8e278c3ae89e69def19dc5b64ef586d60d4c5484ef3889215b2778c6eb0f6d3bbe4e789af18970dac62542a7952a17541534eed8dca1ee2775c5470b113ba62a388829dcf0b1c1ca80bd05c53b960bb84209dc70044006803a9dc300fc1104edf8e26139c38b4edd807e12aa76dc765174d3a4e33b876d1d253b660e086989daf0cec473c2c711cd158617287a50ac21a5276acc9b13551c3e38785f09da7243c2b24c79817631e46aa4ed18a9615345f24d558b763552767c0bb15193b362ab882a8e731ce4028895e90bf091c42f4ecb8b9a1eda764ca75145a214a763c19908413b163688b949d8707046a8cceb19e21a546a882e49d83173c75fc0f70b313af63418ebb8aaa126a75cc1ef03d62f5a75bc5cf0aed3ad60c284209d671a9c351827703b53ac6695854291cf0e4c0de82e091bf239c46f4eaf8aae155409a8bd69d5b2c8c1a98af09d572eac29a8b469d5323244938d3106fd3a9e7538b550b4a2d02753c5a30b562cea752c67d1b493a8e37286a49d430dac3e04e9f87ae0c1274ec8d716013a6e3e28b469d3319f45d24e97972e19f45ca4e95972e1d945ca4e938d262f5439188469d230f6c1ec88529d1f1d945d2438d8502229415642a78f760d4c1ac8a9484d706fc1c682a7048209aa746c6bf0d253a2e2ed8e8986b21eea743c76515c13a1609b8be29d07176c73a4e818f8a2ec273fc535095139f65c38b690c6e2de2535ca6b0022003400788dc800b113c00288e49cf723f42694e798cea2b8273bc2c70935)))) (q (q (ReplayFast.packedGroup 6 0x258c01489d68947331c2b440298e5a016a013c02913b6112402c85471e5e006c0058009000e009c494865f135e39cc35f89d72096279c6a0893b1286248c6278c4908fa352433484a28cbf0024003800b004e24a401489db089201642a38f2f017615a432f8903067231f232fc91117f6242c613801b0052276c224805900160024003835712461ee433a847d0d8a1bcc34886b30f0a006202dc00b0012001c4b4805b1f2a270a02ec0bb18f9016e0038009001625a481289d700360fac0038009001625a402c857f1e5e203c40989eb13ce0d4c4d98313062a1f3462f88690de23f9c80589ca80b3006c02d805900160024003897113ae01744b4880f102e1ff44f5896d13e60d4c1f5865f201a40440cc841f0f9e0f0a02ec9d700ba40d44e1405d800e002c00489d700ba258c396c8031edd017600480070016409c4948971209a279c797801b00ba0d4c4e58dcf18be3bbc4d989c70e5a0ce4481504d93ae412e0058009000e204c4038f6f12d1404600d83e901f60c527a0c6f30f813cbe00d800b0012001c2d08f41135e412c4b1904d12e23cbc1a89010a09b002c00480072096258c2bf8a12a0973d044d785a11d12006a7a0d04b1e82272a825c5a11ba131f636f844918fa26ea824c47d208f153c31b8586a08b037418d50098d8e11f42248f56939f00fc4e743a181f60c6a174c3a1016e0ba27f4c54f20113f9e00480071fd136a600d800706260c5c397c3e901fd13c60058009000e26cc49184f100311cb64eb802913b60024003800b0cbe24a435f84491b52240c822872d128632147f385648e5b00a44ed84490d7e002c00480071a8226ec76c8019017a02d4397872c9b5300a44ed844913ae0024003800b1366248c00c86750a6a411c6d4869112d21c743e28938a08f00a44ed84490012001c005865f1252250c6428c49094611f44b8900d124a02ec2b68fe78c06185c7f349bb838226ec3d38c24a08b00a44ed86df0012001c005865f12521ea42a3866f12e240344d7504382e6108a820c43d0cf21a5265dc0dd1975402632285889f77063c08549cf88ee129a46ec54f0c6e1622278c02913b61b0402e89cf0cea408c00480070016006c4eb90410bae271c23e900912d213c446e854f0c6e368c2c3875f123a27cc5ff8fbaa083315c00d50239d16006a805c9232016271a806c01b0baa3cba805c02913b61b1433a801b062a0c4c06e80f703ca273c2a3847d1fbd372e2a3858a80570d4407b8d008053002c00480071b96258c806800b0012001c6e58963005600a481189e70e8e1aa26e5cdcb2016002c00480070032275c4038f6ea017002c00480071b96402c00c4fe9840a01f407f4dcb803600ac0058009000e00a479a8dcb13861d1c7f4503f85360812013c01b004e00a41a682f4a07b069c0cf82e08a1b143429c503b88762f8a81cc80b13ad40de4e189d7206b202c7b750338b52235a818c5490c1a159a793c1bd1e4d40b632684790b0d403e0b981009df319f4442401b8036270c003800900163be47f4c9691f2b205c4eb4ef99ede275c00d8ef89edf1f0c4f94d578de60dba489c0bb0b52244c6ab4ef38b7e3bca41ac5490b52355c32288348037006c0038009001640b43e489688cdf02ec3374f418b76275a6a1c10d1a860c1a4f1c1f113bf11f470849bf8de21f024ddc1c10dbe3e524d9c6f3201d26a63b588509347026c09c43dd87ba038c182468d910a1eac24d8c85116e25d42b482e50d1a1eca278c02b004e18942be4025874620bc467401b9366006c012447589e21a620d1c47517ad00964f980070012002c809401b800e0024005902d12d226fc4d989f31376409c49489d7206200941918fe912e2006c4b7805d8b9a374200dc3230c760f5c16689a91346006c30185491aaa31e44858c6717be232c43e87ef060a17c40d18e2301c6037c7a04025936627cc0038009001640b44b489d7206218ec02e8029135e3bbc1b580250b4217742ed89c71396180c3dc89e313be3dbc4ed5031800e0024005902d1fcf3f9c4b4502f8cea36ea4f1c5470c7e277c4f14fe9937e0f5c166863f1fd100960138025000e0dac625812f02560654080502d936640964f987fd13ad3fce17a840d05ed3fbe4618306936726ec0058009000e1f0c4d9900d12c526ce0038009001625a481287cf125226fc3e682c51366001c005800911ba40944948969072e275c43489cb205a3fdc4d7836b0f723fcc7f749b39366275a7f4c5af1fd140a63e189689fef152481449b3863a0c9419089eb13663fdc3dc502d8b4616ec777502b81d616226cec6d91b3940a605d8fb4a04b009c0149024a0431b348105027804e00a41db82f6a04b0d7c17a50239032275a810c75b0cfa326280fc293057d40762d388fea037174c2cc501984020f9c18c5017879e0c0a2aec6dd0ab94056637849b0d121592809c9631006275a2aec33b038219dc349893b128a2fec43e88b712f20b942ae87b2a01f0094014900ea023270c40d89d6a01f0af411e500d92d2203c4eb500b92d2402640989d6a00719d40f88e61117622fc6758cab11ea2ffc348822109561ad438d82a30a5e364a396c1c11352268c00d872d20063092803c6790cf62f92337c1c10cde0b927cac449184a0b943d28f949a83002c00480070de6248c6a08902a00b0db43dd4f2f804e) (q (ReplayFast.packedGroup 6 0xd0e6378ceb136d0bae0ff8312846f004c06d409786c217640698e2880af08dc5458a6f14ee025c4c28a87101e2a0c49d8c270cea1a1c04a809300aa015c409881714fe296c68f8d9114a635fc3ac879f0f961d5a10ac72b09e1025e53b867518aa29fc4c28097150e08dc5458d8d1d1a347a04bc23715161f2c04b82eb130a2a1c53d87210686315453f8a770cea1a1c04a808f00ea085452f888d1a3e1afc6b68690842b26145438a7b0e421a1c1a18a770cea1b143488439042935b621c9035097d0d0e11b8a8b0f86298c62a8a7f14ee19d411b8a8b150e0d0c6c68d1f0d7e1bc481386909a3f08dc5458687012a024c3d087731a3d31566b68985846e261261ac013035626ca4dbce1b0ac9250600b846c911b115410a473f858a0c1a10ac577042a15f2288c3eb1a5108de11b8d94866f0c1c670821e846f1cfc52f833714c60bac4468a5b0fd21a1c5378093012201cc038805500a601d402b8a770cea1b146d98a670c7e16ac23e89b70bb61444523894100260054234857d019a293c0f087d30f8a08dc1e18c54928325045378c3520b525062ed8db300e203fc53b8a6714de18fc52f85ab08fa291c3f480750cc60bac049809100e601540298057149e035c2be8469002e10d40f0823706a63404211813d1b0a17fc6dd854f14d508de53b807314a6082c7088237128138be1628e2e936f1cfc343888d14b60cdc53182eb00a6015c4db85791f973a0c67980d6936f00544db4db385d6014c02b8dc70b9a39246258cf308d2343e00a80d68fc3315c62580fc8e7f0cdc53187e914de343c6e787e0866f29dc19b87e91b410cde03a807300e2223452d8d8b150e30d452783370e7e19d43f48093012236cc21184251b0a0e241d583ff0f720bec7c986bf0de2292c52f81c118c2309419c893b1a4e151c43e4db3863a0d4c1b48a5314963f2c16286c71b66416239fca6f0e7e416e3fe8a86911b202c53741fb911a07ea82cc6750d693c3e2d18f0ea0af06ac0ee5055932e322c775473f8ebe1cfc53f5053847a08ec0d581e0a0a318fc2d78bf712a6395a7c1cf83132d413e2a786451a91187630e84450ac93c66072864f0b11145e28b8f18a09b10e4351504b8366087a81cc6cb0cfa392a81bc2f5014a26ca115c31b04560c5281acf73092940be3908692a04f112452f502583d620aa811c5471b49353e36b8d4e9b1b0254049871b0e423632809c32112ed40463658e4aa01b33ac48c500b858e0ce44bb4ffb893622ec5fb4fe7902e29ba7eac42307ca0f0a7e5c093011e07940f88a4b06d21bcc11d4d85858a0b1c6c28a529f8704bc09680a5020132960698578851b13147e584c6829b0f8c1a3805f1f5605340a9838708361f4c1468ca505e13eae1a382f29f2b0af43cd4d2f8dbe070469789aa9f271bcc7c0c3570f713dee38e87108b071ea42c14f6f95da2c846d58b1890d321a418b4f2f802a0362771c2f505e2056477143ad875a0ebc0324eef85ea0bc435286a702b2140c771c27900c93b366138c4f1d4a161c2c6876f0f4a15442a98ffa9d4b309c6278f809c9716cc6d24d4f8e3a353a724c5cd0aed37a6282815d00c905c62aa8ecc829717fc3ea8171029604f26f2c5490b7a20ca6e8c7e70d4315f435082f69aef1ccc6bb41939b6a107c0c980649b6b0aec20e496b94a6003c006801112d536a615e87a29a9b350459b8805177935063fc88111671339601180210d31331e3458fc2924b291c0078011001a2492659c2c5205d329e162831f060532260bf80fe98fb056406b4c1f8eb62b8a60ccae515a6207456e4bed96d63dec5874be18892353211bc093011e08dc3da8232800f001c60f49f3800e3f524f5c0071f55279e0038ca693b7001c65949d7800e3b8a4e5c0071c9501e6003807880ef001c03b4039800e00e203dc00700f500ee003803a938f001c724403d800e00f24e1c0071bd11d2e003874a8e83001c3a049b3800e37924b2c00719c9258e0038c888e5b001c60c465f800e2fb2032c00700c913c61908f92850b140c234405b8cbe006402d835f050a258a02dc05b0cbe0edc003801900f20bc413782bf045e25943dc854480b7001c01d803909e20c5c003805b00ee01e44814415876e1054396405b8cbe00641db841d06be016c4b142858f860a124d7c1530841240e3e187c907fd23560ab81988cbf197c278c35f12c61f0c27889608cbf001c46a83b700ee00ec01c807912060af415d89af0f861f9c3e489611bd2197c4b282f3083e056c06c812319e6200c4b149af8e8e24a60ee82f092070edc3e4865f08391cb60a982f28cbf1f0c18b83fe89e3200c4b2428590022582131c2f305ee0d8c0ee410b8896110c5f040598cea009c00d802900b1016e400880d2052258200dcc2312fe006a02cceb917aa086c1318846805307bc14286b4804f06fc00dc1b917c5002e003803b00720b14163896b1b6a2402004c0e70215001e0048007001600a44f99013005227cc013801b00160024003805912da317c3788ea513ad0166014903913e500a63e1805a804f016c81b801b004e0d4c1a8872c804f001c0058009004e25bc02c90230051016600480070016009c4b7865f00b215fc797801b001213c46d48fe710d340fc18a472d800e002c004865f804e25bc02c857f0bc63742013c9c70016002400380270053) (ReplayFast.packedGroup 6 0x427606782f28bef18342fb509b876a0ecc032488d9942223464150998b9a165a84bc6f70bae0d5c3de50958bae3372849c9ab0cea32a25f6caf517da2aea1d4c3a916e51c060ff87008753203c5b343a787520e9c03250918996214a847cb6f0eb62daa846c3e30625422e23e8dba9d8b422c7628ac0a1171b0c36e8ac283272e3c3018b8080a7014c0c94de980a637a2771c0531dc53bbe0298eee800f014c00349f380a627ca4f3c05313cd276e02989da9397014c4e5400f80a6003a006c0530019004602980109cbb014c72e49c380a6270a3a5c0530e951d06029874092cb014c4b2496380a6258a610c05318411cb6029872c808b014c022404780a6011a032c05300c9422636181c3184609a417050878cea1b0c348462780a6189c3118064a10b173c2bd508382aa3f82840c34b20ef034c83b507f8f861f1c5c2502f8cee40ba83ec27503c141ee19a8fae9e6f014c0088f36a0f3309c5ef8f410f4e0c1a7adcf5b15f10eb602983aca0ef014c7f082f5000e09d40ae83c0a0eb09e413b82f8a0e7165c2cf85d301f93ce602980111e7141c6838880d101e2e32838cb8f10262eca837c5991b87029407e48cd9b863cea201c47b0a6212a2130c32103e21b1c33a81c10d2a24ec4a28c2717be226c45b90590d720c0c183802904360b84172851502da0984201814710a22332836c01318660d3405289d2a0d72ef44038b90a0d3202459b50678b563522832c81d1611418e029800f001a00444804d4d9a9a2ee2830c05308c63cac35186a7143e141413b8064a0bf0da43dd4f4183e21b4c35c4d9f86d23d02098c47d0b662a1c059cd9f0b19028e4238827016604c4051505d81f20c6a82dc01501fd36ce0bc8db2a073122c2cb50358dea275a4d1c331159d227644e8d5e82d717dc2f8816b1345409e37a87a2a03319dc419500985761092185c3d7059a0c2a7fbc81315c93f9e3fe8aea9fb736c456e4fd78ff62b927eac2011a513ae62248eb89f770f5c7dac49b132a1fba7d9ce8715d53dee3b28dbc9d0f3a1c5714f69889216942a386751a9224647a6cceb18de1a443ed85649e97112476cc47d1d731b146de4e8d8a8e169469a4e5195a20b345674e1b96362c545598b1714aa2bb450682149c332c540e08ab29c230c7c1998ab09b6702a409e4db1902e2b4a4f5c053001a27aa6d6c6751b6136865c48d99902e2cba60fcae5183e2b8228dce1916aa18345bb44f58a3613d41604d9781ea16626cacf1d1af1364605d83351f7536362a385a31b761eac240847f1186365a6c5c5a30a8e1b0423e84490a6a3da46a44d85995226aa6b8c053001e004400689689adb12546b2c4c3098a13ec2364d61903a2ed26a9c1c118f1351e021823c93af010c11d49bb853a20c602989d6804f0ce401344058b6610123bec5491a8d1dee16288308c631c946cc462d8ef602043be449d8c5a01843184409893a1022337c6df1375009e36f866e80430084013410b8042042a202c3270809353e01a8fd69a8f0b1c7da4d4580663ae2693c75b2071347e2d4900899ef0b1c7fb4cad8b663f6a418c323106131d633b8f7a92ff16ac7a648ed8d8e25fa217c42f11d931463718e50876319f41d84a8b8d8e3d2a543c6cb20012a0e33b8d4e94ff0d3c80c444d8856113253dc0a91f6529de261851d098d248e029800f001a0044491496d80a6003c006801112d929ce0298cf693af003c4eb4a6f96c22ef47878b7294c7076c3544a5f90e6245252dc359130d295e37587b894970b341834a47868e27de1f58312934f0b344b3498587ae3982411c0f910d1025630b8de681270d343dc4071802607444d94057873a0c7c6b0405380ae014c0388da080af35c46b2805718ea29ca029c0950126208c3e187cb150e29ec6a28052904735c402b8a730dca208a41cc03f067e088a094cca10bbd02461f88312811f03dc1a58316810b004c06b407180ae29cc38d874700e101d601f8cad1a7501ce4d99037002621a2038ca8700a7354c5418a5b14de01c44c2831d0fb229bc3fe8053151501c60388a5714de1f3c68f40719aa62a0c03a807300e2293c41c8a6314de185c1cb82c70fbe262448788b1117a0b8c05680bb011e02142a48dad14d5023e5238a6f0122023c2d085a3025204bc69380dd06da351c1834085858e0e5c17180b5185a06cc7738a6f0c2e015c53989f7010a269c2b284390d4e1bac3768a5f1496187421d8f2894cf02ec19182e294b7015c5398a6f1026205c53f8a5b11b31b94620483994de015c5398d531506314452f88d91b0a291c2e2807500e601c441c8a4f0dda29dc6b68ecb0f9a1f3c3e58a6714d6295c53d847d0a9e18dc1638ffc9b0b015c5398d598dda329a68fc7fd151520e602b8a730dda024c04781d71071329e2ed8a5386da1ef246cca4b11b2294c53b4c55879e329a529c05714e61b443698a8318a2297a46cca6f1ab2292c62a88d914ed160e2c188d691b3236402b8a7318a2297c2e68a6708fa347c5238095012601cc03880750dca3f9c52d8f350f721e84529831d06be1d640f880e7149e1aec6c1c2c51aff3fbc4a84c5580ae31545394d6d9b162a2a68fc05714e6176c62acd8314fe26de37287b6930b205c52d4823904629fa446c5dd0df913c619081c11db231a46dc40558b5a2372029c093012201540298fd50849))) (q (ReplayFast.packedGroup 6 0x4576148829f0102457276dcedb175d457625c879ea2b743a48aacb33102e2e3225cc4b909f6150a0efc1df04f544e62a38da2a1db003400c500d8b6e2d9a696c7fd22722d525e3c1f117cd17f63ea85fc86570cac581831f16690cae1958bc6940f200c5c64819976e2e4c40c8bba8c5b455c88945fd8f8e43b48348f0d1a5a1f34806817b0bfa42d4503852d224a1bc43164a0780220034503846ca01b1f348768d2d0bfe060c1ff83fd224e403425d8c56a01b43b43e68d2d0bfe060c1fe83ff01ae449c31a9069087211ac237801100c61944295900d20d543f65de90fd176d40361a986bf0de61e7c62b81dd1d2e21a420785a101ba0bc48069153a2a638545b05153a2722c7c5a68b73174e2ba4163914f88fa427a89cc7fd16822e245c38f6916cd449e3e69112a1f7151c6ce50ed8f9a1f1c87d906a89bb43b426e8bbb0ff62eca87dc29f052241a43cf50b588d611bc00a8a06a0d312e427d846e8783018403183c09e1b12bc219846a81af1f5406b46f98df241a45de46f9a1f6455214bcb2d073a2b7a06bcf0d05da003c14b8a7301ae1a7c0d844dd8ff242d2098c0e702610bb60c1817b229e17fa06bc7d10f9a0a5c14d91390026137425d81b10df21bdc2bc87bb05da078c02f8fcb01ae0d641fc46f989ba12e4148829f0f8e454a26ecf0d09ba1f34148829f00fa44e400b801308d2018427d813d0bfe449c37c879f0dfa08c43dd85cd0cc51be6148829f0f3e1be28acca2722b22e7289cc7d5227141a68348bb4a1f71fec87d5159975e1c745da51578de241aa8a8ccb11b5544e678691390d3e449c8a7c7d109b944e6786914f097212ec00b846d1a5a44e489380630f9a45428aacb39102a2eda8a8c00f05220a7c3e3915107f2454c37b8cf303c5454e3cf90e2a2a30a7c3e3829107ce45440f186f71a8145460e58c9d0f3e1bea8a7c01708d6119c34f84f7224f449c89cc18302f617fa893c00f14e60a5c0d84f0d8faa1f3478684bb00fe02048934f0d8f9a44e4786514d900e2b92894c6e522254486292879e9ef72f145a58b710b562e3a786c07f0faa02043e683ff07fa44a400b801308721afc234806109ee13ec09e85ff0fa21f1c31a86510a56444c7bd83c508721afc20986f30f3e3a0c3dd840f01fe15cc18b82f303ca3c345a68b9d15962ba45d38aab03820ce48904f0d9d2e3f9c88e893b184e1b545fcc7fd1e1a2fe488d46d596ea2ea436a8b4ea23b38fc88e914b8ffa2e1a7f3cfe715b921be163886ea2932eac58d8b99176a2b1c58091478e4213c61cb84f0a28b04ac096815301b5450e33e86b4a2832d742a38b6ea27f2d6c33e8b58a27b3d6c55f5129a25244ee3e69139a24a1f1c89bc6e520d7440c83551358f8e438a899d09b22630d1c178512f961e151c586512d897612bc2cb512b8dce438a894c7d5010201fc00b846b09761f34893c3ff07fa315c89250f1a1e22d5a892c7cd0f8e444a891c32d224300fc4664f0d9e1a3a5c49f894b0d2a446a88fcb4f159a2ec45de8b9f16ea2ea45838aad08fa37040f880e7065a41e449d4f0d932e1fbc3fe8f0ca23b3a5c88c511b972e2da45ca8b4308fa0ec288cc6951b82445e57181c1158940365a78bbd16ea2ea45c9847d1c7e16ac806858c8827104c3cf4d4d86ba3f826a0cd411a9944565dc8b9110362cda889d113222344445dc88031721444e5c98bbb101e2ef2882d10522231fe43fe8b8ea21f09643cf51059726203c5dd4f7ba0d644045138bb717462eac5cc8b6f220a3dea130cb9d147a2a145d38acb160a2ba41628260a21b2ef4885cb730c7e2e42879d0f316d144265db8b6f0c7e2e32883c6bb168e11f45b64feb96de2edc5d18bab220a1d947f55105974611f45a4506ba0d62ed274bcd6f1d2d440e8808bb70ffa2e32880c7fb21f943fe5c98b630b462dd287ec813172543ee5db87ff166543e65ba8b93012a2d8a87bcb710c7e2e3a87ac2b704f53d1e5c98f471775346e68d8690a1e718fc5c350f18c2e2e1a877c2f105ee0d8406c50ed976a2ef44008bb8a1d72ed459b881d172143a640a88131655439e87390e9153216bc5aa50e98b4616a454f50e796ce2d442dd8a9aa1cb2c044098af8a1c741c45da8bb910322e42870cbd90605437e5d3860d16f5437603080630785436e2738f28a1b30704199821ea1af1b9c7be50d587a60f545ea50d38e2625544a44cd7867a335a868c1ef0ed21ad24b0c00f12c1365633e8d94a19f0f9c21150cd883a10841a881988b07246445d85829a83350459a87ff1775432e41b85650a922d9284ec065213642723bfc07d00fe1dfa864c39b0fbd431e280909aa18b153c31b85ad0b0d234e16a887c87c3074c17c406f80de234c1f050c381a64212742c1331d09430632c8657106142fe5fd8694a073172c81c50bd8af6287c06b50bb856208ca72ec011091a397285cc0bb16121df459b50b781f60fa418d50b5901a2eda78ac2910f3d2586006801112c1062e0c58f14a1670fa4539834707ce42c64f58316a15f222c4244971802200340078970a15b135429684fb086d42ae1da8198a153056c06c450d894e143425542c3847608e413782c2a14f26cc06c805f03b9429613782bea147074417a469d85ea0bcc4e9869d213542860ec8ee30d51397672e859ea13f151c6dd49a9851e0afa3b6c76d1351) (q (ReplayFast.packedGroup 6 0x1ff45c5913d1afa2e22900cbdf0e7d47fe28f852b0f3d40968128848849b09340d851fb97522b345a78b75160e2ce42028aaca3bb2edc5668b0723770b1481051b597461fec5d45189a36a2b2a65cccb91391455e8fd8b5ca247477457a40a78faa029a828c3a51a9937e65968721166136ce30b8b5a814f1f1c0534bf9a3d603fa053d12522ae44ec3e680d708721afc90386f10de646ac7bb80610a0236cc86e80a70bb61ed48288df9083d029e2bc80ad0fa2414462b8fcb1d06394405391ff240217fc31a89dfa406277c3fe8bf907ae2be2828c7d11d2e46226d9c6f12356018c37984390d7e36cc1af87bb0ae6176c2e682f50366415c7db87d1223e448c58f8ba7169a2b2c58291b716e62aac5c8847d059a4142891c7fd170e2d045c48abf153e2be489e91229b6714040308f7708720f046d985730f6a0bca6d9cfe30af203349048db30caa1944247859b01fa0d348dd52098fa23f8c35f8c9d230e447a6fcce4d1bf217fa903c7cd20d545268a48ae4a40b1fbc6a8899489e32e7c5908bbd176e2b3457584f1160d455e89d87cd224a455c2355203a36e3e0a8b5d16b16c547fe7a991ff0bfd48065ba8ba9159a2d3c5758b07155a07c401f832101ce16cc6a15051865a41428ffc6550ca2370c247859a9b6736cc2cc4e1b9c362b42278c72b09e147f65ca8ac3165e26ac570413196162c5c58d8b0f15262bb40988b18a01b151c2d18db698d731ac4d54ea79d4e2cf48068b50a3f72ed430b8b8ca3cb31bc41b4ddb83e2376a78acf1523ca2b428fcc0e71d3d47c65908bb117522b345838f07059a07c433e91f110f547de2a385a5211547d641889eb063147ce293848e815302a401c4f059e0a2c828f8cbff0da947be58f8b130c2e2c328f5c18123d543de87b8bbaa3db1ff458951eb82f217fa783cf0716c547a65c488971681479e5b588d715450a1e33f8f2884970e0c1c08287049547961ce8b089c4f1dcc3fb414f829e389a8f1c47d1e8147861c08383078e0f4c1ea8247138228445eb51df961e2bd459383c717d947765788d4915f9476e23e867d23b30b346dd50af96b22d445aa906716752f9e5c58be7171126be0ac89ae838b42bc0e251d796660f1c58051d1a3a22bca8eac2cd1605474e0528038a3a30f1c59251cf864a0cf454841c9839208ca8e6c1d305e1472e12881b0a3931fec5c651c796120f3c57651c5872e0e0a8e1c59b014a271a8e0cb73174e35245a64e519b923942101c315062600e410189eaa37f0f5c57951bd969a2e9c5b991b7112e32c665887eea377194432a859b143627ac7aa89c6a3732e3c55485bb16bd46de58f83d71609403e09789ef201e04aa8dac1c115d146ce3bc82b50f3d46c600981dca35f0f1c59640d78faa035a3aed1af0ebe1d745d051af97461d945d551ad86be0bca8d2d099234a166a8d5c6e50de211a28d4cafb064a2b7a8d2c65113d53bde77b8b68a22b469488a51a796e62ba45828e2f155546968d18b35102e2e3a8d1c80f10222caa8d0caff0e3e2c024efcb1315da2acc5908ad116162c5c5878a9303e218fc2d589dea0cb2c4c8328b1aa33f203c6b8519da32e466e8cc8b8d10122caa8ccc80710162cca8cbcb93176e207459c5135959a2bac7b68aaca2532d842a38b7281af035c3e687c7225244dc89a519585ee0bc41a580d8a2531f1c3e69128a327056c0ae82f6a3231894835517d80fe45f21a4c34905e944a689480d6a31f2c3c0738a92a31b2ebc5a68b73174e2a1c5da518b96ba2d5440e8b24a2ff0b34810517586960bd206bc7d101ad3c561cb839115a518b684d82f287f30a7c78a40d78f9a035c8ba862522fe455c8bf862d01ae14048ba856f0f9a18943138469002e41ac12a86f3207e0fe415d87bb19e610340ef43f99d2e0ff41fc817f186646266f09187a30246165c8918390162cda8c0c7ff0ffa2caa6f0cb9f1bc22ef28bfc7cd01ae45d48b2c625222518b606b91750ade1f34312862701020a7c14884b90c5a11548899165021241aa8b2c3f90f3e459437e462d81ae45d428087cd0c4a18b4234517d81020ffa8bdd15b21d545e65c885ad16e545d63e39174a2ef0b347df517581ae140423787cd22ae449a06bc7d101ad0eb61d682f6a2e71b9488140d78f8e035a003c347000e0bc27b7cb171ede2aca06bc7cd01ae44dc893516fa2de2d8a27bc4f7086a119a6d9cdb30bfd45c65c68b8917162be45e38abea2df2d3c2d28b74a2db1c7c5b6516b97622d3c5db8b75175211f42a3867d0eb6368a8b4d037062d000600089ac81af1f5406b51678eca1fba06bc7c70f9a035c83551619c322b428afc93f12961a4488d515d814a21a27c1cbaf160a2ba45b98ba715561d947178cbf0fdd17f6583832515d5104e23e8dbc85db0d1c4e940d78f9a0bb406b915d07fd035e8b087cd0bfa0bb406b83c508721afc8af863522ce12ec2b991690cc614ac28f841322261bcc2ed879f081e0bcc5fc8baf177a2dcc5d38aab169a1d947c187ee97f344747f3893b128a309c45b8bf9173e2c845568acd067227fa8b4c5cd2225459e62b9112a2bf0bb488986f10de63ddc81f8c570bfe15cc8af516586ae1eea8b0c2ed0f9a45841fe516396621d945974de19bc22ce45758b4f1c8234bc56642ed80fe0bb28b0c7cd22ba41aa8afcdc70bb61ed418b80a901fd) (ReplayFast.packedGroup 6 0x3f2946cb151cee2b7a6dac3b31b6946fe8df8b0c8b03160443d528b96ea1d945b65289968e1d945a74e959d2a2e7a943cb5b0eca2d8a942cb891b322e9a941c817164524362d3890d20394a06582880f15f149fe4078b8aa4fb2c7c93dc80f162549e65c4880f174d49de1908ae6a4eb0b3478e8f40a4e7039c1968306a4e30b1c6ca526f87da0fbc79b4ee99dd22dc2936cb2515a634ec54a526b974649a65998b011bb62b1a933cba116622bfc6ed8ac4a4cb2db45fb8aa4a0032c5c58d8b0b16324004587434983ae0d2273cce7915bd14962948525086e01ea931c67d24693fe6006800f1ff2247a316c35b0c5949861f683ef1ae1497e5b08b731f8e2ba292ec77907da1fda92dcddb18023d0292ccb0d13be39845795013859a0e5c8094a0392e62f7c4bc8bff12ea0cbc0f882cd1405495e3ac87f6a4ab2d842d38b7294eb29d40468a5ca4a7003c008891e91db1c94476524fa49e2d0a928c6b905fe21f24d7c9af175d002659b8b91160a2dcc0048aaaa49f2e545ab920916d10fde03f80810eee0fdc3fb524d95822cb46ed8afa8013063c004524b86ce108a88fc05f223d45261f69148a49303c401c524787120eac17182c71641491633a8c2302161a4291dc5c70b822d5283ac29b0839189e83a8626a40748f406992032476189a863cb910b8e2aaa85dd0c3247a431c6a6492d83fa42ea310c051125a18826a5c3251a95490e0a9815505e537ce6f98b5ca4832dbc3fd8b72a47f1f9c212819712c948f62ec8ca4a47741d405348d39da2234c5f25239878a3ed2772c1831dc948de162867503820c846d58561129148d6163887ca46702b447f523191760c0a917c74f07721f9a7dec0111f7915866758cf10ac2126a916c01301b132de66b80bb196e25d2913c35b03a608ca59ac3c507920f5c59a9227160548ae58782c715b148a658982c715b9489e4b1834f19a50236046808714ca11f425446b78ada159405e86b6a0170e5c8054f39801a3ce2912c1b90445080e1a3848b091242cc50d8202a44707bc3b89058a44300d401986b89a7f1afc21c8d3f014d487e22587330d2148760e0902ea4372b046618afaa433037418b5215891200f2909cba31afa2eaa906d0b30629428603190a0a4172c5c3b28b18a40717645e5516581de00e26f7c67f0d650c062d8847d060237ba88fc0d5223d089e113890922c947ee0578d44a3eb2c148db8bf4a3d70e5c163837ea34b21547f2c6811fc90a0e0f78282a2cb129c25484e90a71457e559832f15d91a6e34d80a6a2a70ce408651498ef20ad41505147969a11f45b9513b8a7a1e7a896c1f11b560b146009016a23f189c2be4d7988e235e288bc35d21393cde0068f369b4b16946d245e38aee15f406985e2875b07641d6510b90a2228c15649298eca368a42cc1b7059207ac42c44f1a42616e490544bb957e2e2c6d58af882971ca442940d786be274a053c7c70f9a035c0a580a70a0244ec2379127225a1bdc49484bb08721afc3ea87d10df2315c67984f09c87390c78250fb9c7247d261ecf0723f5277e55c81f115e5052e3e68a070296029c312856f01ae140421c86bf0dca1bc43798f9921321f443ea8fcd18ae3a0c679911f187a442c4ef50b58cea225a834c7770fed052e3e6814a9ed32d1c2e18b8a9ea700f401c859c99232e2c40e8b30940f1f1c83549298dca1bc423748019802376a34ec69d172d02ce6b1847d01651a7688b8db68bf72c2c55b8b4515e2376c59144359002281a0a5d165014d035e2fd80a781ae029c89287d10f8e1a7490384350f9a005c3ea85ff086610e435f86e50de21bcc74b814b216a01f48f5820519220c6c8f889291a5b3a9c58f8b4d174e2dcc5c88b0516c211f431f82cd213d24a669692030ffa43cc4a4920d1715053e64b8ae8829710d43e680170bfe00540a584591f9a1bcc3728e8312523d4c2bc87b5029e107c211827100c91a763e6869d20d51f8674b915e89e313c48a48e510fc136ce5c388131731325e5a68b6115962e745c88027155526be6d98b8a8fc31fec5d78b6115962dcc5ce90fb15d11a763e387d5224a1bcc37886e50c6a029c21a87d10866005c00a80d708721afc3e68fcd135e41a423780610d3a2d8c5d88bbd169e2e4c5cf8ba91c7e1c8430b8f6917f62dd44c586510caa312c3ef801103320e2415a84208d3b018c0ee8fcd1d2e18d435f87e106be26cc34e8cf30baa04646968c9724291f860308fcd1d2e1afc86e914718ae1f828a3c6350d7e16843da841f1c9a17548a947e19f9a18d43dd836b13be19543f049af8f9a3f342198017002a116437986e512521f348d286f30dca10e435f89af16422ec45de8b9f159a2bac8a38b06a34b315c1a98e8b0b9a28fc18a4929a1360d7c6da8928935f1bcc37886e50c6a10e435f89af0bb617344ef49af8de61bc4372863508721afc2bc87bb06d626bc15a89df0caa46927e6d1871f9a2ef23f0c7e10b3526be4d78fcaa42f2d0c5ab8b69229e2e5290acbaf174e1d948de52139676170c5aa51afa35e2c52402c80517762cd44058b8e900b484c40288031655484e5c9881b167144e623e85a52271484656b81c11571483e073873ea41b33ac6e0520b8b7a2d02904c5471a9145ae12c91fea2af2b945c68b6f16ba455c5808fed154d44768b7916a987b480c61e911ca407))))) (q (q (q (ReplayFast.packedGroup 6 0x44d65c98a4115122ab45a78bb1160e2b3489a80bb0cfa07c4369803f116601d46a18cab11ea2ffc0de80e30442100c868910aa60332fc74f52ffa5fe1b4c3658ac6a5ff2d243668ab6a5fb3bbc0eb823d04720ac410552fb960a376c56552f795f2376c55f4eef83a23bba7c1cc1325da31047c152c98a021a8a7c1d2ed1826317c96492ed18261f345de910d0fa246dc5d38baf1f0619f497b8d2ca5931f343e892c90c354bde2ee8ea0a5931f3496492f5a5a62c4a964c7cd25922d9c3fe8b74a593304c96492ed1ca21f3470b854725ea4bdc97cc36b0f714bde3fe8fe715f22e2c54f83d712ce22ec71752f5972643fc5758bb10c2e0e5c33e92b510fa10e44c187df0e361a8a979c76525254bc618f8329151d4bbe1b687b8a5db1f347e652eb96aa205c5924d73859a0ca46b952e98672017218fc31f06462a52964c7cd25914b9e6148cc2a5c706cc61252d1902e2bba967cb9123922e4a964d2c91f994b3613a8064a593304c97192d7063a0da41a9836b1d724b245c88b8716262e4c56e8abf15f244f44ff83d719363982964ce5125921edc2e892d0a5934b249668617259d4b961918d8ca5c7304c62052e18d8e40ba5fec7a917fa0bca96fc01703c147b659091ed163d4b7633a92db88924ad2950cb0715e22bd49508afaa5b32e1c5aa8b9315ba2afc5c58af90d8e48da96ac50525a94b5e60987b8a5ab13f43d152d1829e4b2496892d38ffa2c82968c7fd25963f9c5cf8acd1e362d3a967ce5125924b34967912f15a2458463c8a92a59b2ef45b991b725994b3e7f387fd25962c1c566832121d94b3672889ed147a2a145ce8b0515964434574867506423632965c3971fcd4b2694c8b60a58f1b4c560413d970e2c4c5a08675027949a647a84aa98e311f429a8c709dab2b1c58d8ba317322b945998ed524d14b165c492c3903a2cba609c7c718254b065758b4f159a009c55652bfa5722ea295ec80b165d4aee2ee8e88a5732cbc4058b88a56f315c8ce52b59f361592959cb132563202c58452af973e4ab6596880b170d37365758b4f159a3c1c6e652ab9682202c59152a996c64a9e5aa880b16494a964038b88a5472e8c4098b88a53f0c8419c8a90a5273c7444b52758c821632929c817170d47a665187dea37b204c5b3517793061f7a88fd25f155543b65b18b7512262ab2812ccf322f5403e3ae875b1761402e2eb8c9c9fb301f41f48fcb840a3eda7adc00f21d937867ec86b29b7b474c4e94daf88922d3a400c8011985345e22491769827001c9034bf996aa204c5ae4999801a494a412c1b310491cbe3f4906a8c372ea42ffc7fd1711001e3e880068b0311f401f83391d9a24ec44888ad11de323c10f88e710e212a427590248827034c1b285db201d0ec644388848617112427141a588920bcc17880ad0366345a0bdc1ab007504f655f8b6716aa2be423e854724e9001e3e68eb9034a1f3489286e51d2e1bcc37886bf000e2c7c5de8baf13da28f45428b4d173a2b2c5c88edb027a44345b991bd08fa16ac44b8e8b1d4a02cc5ff8aab115a23bc06e8999007e1fbc253897f078a3d3c2238caf1eca2ba209ecbbd0b9a306c84c87bb01ba11c418e83b112a2230c74f8b0506a63f32003c1a50f9a44943728e970de61bc435f856d000e2b345a78b21176239045c9813d16ea11f47e6830b1d162ab40bd900b15d505ee1a98acd13de05ea185c47d151229044f88acd160e290c94982cd12922ffc223843d10f633ac65185530036186c864417b86be2d3c5ba85ab1d162ab401f817b1292253c6758ca3189240bc25481b30cda36bc178417b8daa0794619872f1f6d04f65908b4f159a3a5c2e6909908e204f47208acd1bc22bac62b9013160d04f66798c9d1672496c58340079c7e449437887cd21e63f343b286bf224a1bc437286f30f9a06942b687211d2e36f48f687fd157e2d9c8f48413129225445ff843919d625544618999205e323c60981b31fce13241af89ef223e001c7ad8af907ae0b3418585810fdd001e74580070c4617fc5fc813d02f632ba6decc1b213211c471f85cd0e421d946de8439143e15ec05287fd1f961ffc59541a58f9a069475ccb8917522f463fe8ba6834b1f347e687cd224a1b9474b86f30de21afc0d28b1f177a2ebc5b08b4d17223b6c2db8bd1221a325e8118b7297a32d845a68b910b6e2e742248acb177a2f4458284e318962aaa5e8cb9115962e745a68b61177a0d4c6258aab17a22ba41638c9697a316dc22480730366309449d894318ce309c6248d7d1dba07943348bd11f6d069689286e50f9a06942b6d14b173d069689287cd0de24a6c35f91250dca1bcc3e686f1135e385c74b84490ada1e0c0d28e3f8ffa2e2a271c03f07ae0cb480141a588921c843b28dc11d7224ec4a1803508e211ec23b8c27182231242cb8d7d18261c4c3fe85a10baa069455f89d51626138c54f456da24a1b943e686bf1642390471f8b9312862fec30b85b7190a262c2b687df015a0e241cb91ad15d526be70b89af25372d3c879c7fd168126be7538e97135e2e7c5b48e9521e6408a4d7c44925364a7c5b68b8b135e4a8631f893ca53f1c843b28413253b1ff45b3529ba1f231ec71f52998ffa2d8a94bc7ff16454a563ff8b2ca5271c846e08dbd12761d94948cc271485138e76e88d309c6241429c528f802a) (q (ReplayFast.packedGroup 6 0x4c9450387c7027a312c3ea8f830caa19441a993651ae23ef43fe89609a4b04f49928a07189637dc3e387d5080215fc79a86e511b21ee43db831d1a49418e9969063125e25ac4b08f39124a248c1858998a72b2d845d38bbd163e2b2c5828b9d169a0c2c5555365856a0f9c9b253939e6a41aa9c8d28716b14b6696c8fe71c2e1ff458382c5258129e64f08a3114f2214a9c7c9d9145229c4429538d807a00e42cf538b864634ea9b4c0f706b24da479942b385664e26100823aa5ef2c4c97b8b2aa5f72c7c97d8b36a6ff2e9c5ce867526fd4e1e4b68fbd101625829c2cb89157e1b4c25d414f96c22aac0a78ae9173a2b2c5a693838f524ba29c0c72115c537f64e380fd1bf94dfe3628c24a6fb4df459d85bb152d4df62db85c515314dee3a586a2a6f30db49825377898a130c27d82c0a4d749ac58d537596262d545958a9f15ba0e2c69c461f8dda0d8c30f4a83970e2e345a08a8317154dce5908b6317262bac16392c0a6e30d5c6fa536f86ae1efa9b6cafb15fe1c74580536b8176350a237c50308dd4da65398316a6cf00e401d8316a6cb108c20e936382aa06629b0cf9b1aa9354e5668d5315594d7e3fe8b06a6bb0dac4c349178a8e245a9adc5410f4533263a48cc8a6ab017c0ec872c9bdf11fc6f74be988fa2fa29a9c7d91f994b965a386d3158947b63728f60a36b2ae41998af313be0b1480b4f9fa5d62d826c8c5a31b223e7c7754eb9806a00c40198fde827b1eb43ea813c9be725b440b8fbc9a5b46d45d34c979be62d8a5e8c67526a904f609e9124935f22ec183461f83ae3bbc173c23d04720a3c105413d8f8e3ae499382e7027a1f1c33e861f0fa22eba30fc7cd0f8e41ac1739327027a4d4c3e6867511b215b209ecbd126a61f1c3e6906b0f9a1f1c8f687cd0f8e3e0c31a861f027a3cd462f8c570d7e1bc42d087d1135e2ef45a68edb192d04f63e687c725ca1f1c7c187cd0c3e18d42a38d2d11b2187c2a387cd1f0618d462086f30de23a9c09e861725420b346dd847d0ffa2d3a696cb91177a2c1469685a3128e3e145555359928e2a7a9abc9491e814d56166908aa6a71f1c57487cd1fcd4d4640b8b1ea69f20745b7534d86c6380a9a5caa115f64d2646b89531ae54d1e43080be85cf0b9c3e68bbb0f8e44429a2c7cb17594d0e1b48ff4a6831bcc529533f8ebe1fba99ecb391a722ab299dcb2d1a722a82173c2e70f8e4cec75cc7cd1d714cee33e87cd0f8e1f445d78e3f9c7e2ec299cc9531c5d4cd64098b8aa58b32445d54d818f4236043cd5253a4a62cb2173c2e717a32e243e68ba90f8e2f4285ad2c517450b9e85a82e7264d4b4e5b3880716dd4a6e58991b7900e2c82173c7cd05ce281a8a7c813163d427e5b38b7310262dba707cb551c1e2d72173c7c705ce2c7c58987cd25a50b9e3e3863505ce187c3e68f851d4e4b94163909f229e2d3284fc547058e36ec23e929a9f0b0dac715c5dd137d187e3e38b610f9a385a173c7c70c6a1f3471591b725ca3cd487382c70c6a151c84f8a2514da2a7c5c88b87017639dc1cb87ab10fa246445b890b1dd60b9c7c28fc701c2187c085509fa1ce0b1c31a9335213e11f45a693378de2317a99ac547058e185c43e87fd12164cce7e38aaca36f439c8db92e596ea2d9c3fe8b72a36f46dc54f8b9115f20e5c3bd51b7858e4ccc4f68a85147a2ef455591b725ca2c12999c547058e126c3fe891926632ab446b8b06a65b0034008932c925f0034008800f125d4cbe1b68df4a65b003c4b7532b8eb62d6a7c0c6f71f014ca63e18b1ea64f1f34992c7c71f994c8e5a7880b16814bd697a8b74a6432a7c4058aaca63f0e2c1638d3913562a32977c6f325dd491678f924489ff13fc160531d902e2c4a98dc6f1263317743db5317a5062d0298aca9f102e2a52989c55108fe36ea988c817164d4c3e15b81d502c143866af884917ca222c05a82e305ce0ccc0e350b59f06449268ac5411a29403e05e86190acd400e05e8566900b1f0c402401b8d8e006a180c6cf060131c62a38c70996f16f465b48238026208a77ec6c521692f1e3668bc68bef15242fb43af8f06403a0a6c3af02993a4e18280eb01d243822c0c6df0b010166363805899cb1b14801476b8ed63a4a051cefd0145006e672801aa3c30b348f04a038da2280a638c5b718e101d619c8074919b1b1c466510b8116442a896c3332259366e2a38d9aa0f307c483c49cf8da6273a7fcc0111ff1488e3639222a5d316fc97450d18cfa434266bc5c919ad36462dd8d90a41316949045227856e489a42cc68110b14c363a78108a38b0b1c8e2530b8d861eca824c5ab2091390e1b98e42a5e310049784fd587ce3f52195c2d7065537a61a38ce29a8f09e46f4416186ce351a09dc16102754c263b481f722853a76873914116de2a9c8848e9ca3cf479c57e5307823221a2982c5d50f7943b68768aeaa5834b045cf52d9a5b22e22981c7a30a42150a97acb2710162d9a976cadd15a6202c5754f838f8e3e0a973c2c725694b5e171923511593e0e6098f830f6d47d660086ba9f074b5c97683531f061f341b5836906be100418e857f0ba241ac692ceb91ca21e0c3e88d25177a2c145658baf169a1b4c8fa9135980236aa692ceb91ca23f9c70b8d25072e4bd2692cfe70b4244d43fe8a9f1a4a2e2c57c8abf1eda19f43b286d325cd) (ReplayFast.packedGroup 6 0x34c61f841700b60edc077806503a6489c15b913304160a6c09040ef88a6130c25f86f509ea10da04bd43301de42ec07880f701ea30fc8778417007212248399433012e1bdc89280ef217630fc87780f1082e00e424487c301ea03dc02186610102147c10584bf244e114c0324d658cae165a61fc367019e18b60cb8e2881df025ca19836700863594077862d1ada033c08990ef076e105c8ca91d303a608bc032841b08a642cc2438c3ea1df025c7e1c6f7286d35b66b280970dee1bd46f490e28c5b50cc069857b0c5a140491e4d65812e1bdc37a943306ce010c6b28fc3022650e26b2c0970dee1bd41b3819502fe438c668c3b7083d165624a942f0acd12562a4854716c9105e0e583b721dd025ea1983670086105c03f80f501e6065497e8097092a005c6b64495a8660d9c20b81951c5203cc021817f05ce0bbc20f4417a8660d9c0218cd11c5250a4666849513d6122c72d84870a52509c00980ef19c6082c11d84170fee444a24ad43328520d9c02182b102c208ec0e58201092a03c4244859527193346a1983670086034c06280cf022633448e9942d0986121c24489eb02020ac49c44cd1802e072c7778cd1001e509c2458d64a85b474c229909b00ca0adca16543d8a761302a1dcb7f171a23745b7543386ce177408c811d2866216ca1ccce321c550cea198367023a17741db943721c60af4673903511ee0fbc53954378dea438aa1ac36719c550ce08c85dd06ce50c66719112a85f146c3018b82a85b50ac11d841b0622082aa15c08100fa0ac411d8a73083550a61b380431c521314261819709f60f8684d83e100c91256105808100fa1252920d24116e9509e01c8101039607fc11c54258f9a19743fb44dd8a061e8c26e4495892a0054080542387da108aa10ce632239420e1af8e58896f03541b285db210604ba149d41f0d46020414984b70f31507e35185210f4612de25b8eb0a83b15245c2541b8ab21952a0cc7cd1621206619a839d0c1a244a21ac4351031505e23881e50d790ebe1d78ba89b5f2d8c6d78b9ea7f74fec5af541595de2cb454a82cd28153d6e0088f5aa463259c91854138e4e1ca44244939802200340078938a1c30e2c77390e0a8230fb420e524b832a492aa07c3a916e1502e5938b3128162fdaa06cb6715f22e2c5958a9f170e0b346b9940b8cee3f4aa04c8870b15501e2458b4aa47748ec54c85b9153d406e07a901aa80b4bdc5c4540383e20882a00c1610356082a1a4c0c506914fbe598867d27dd09b6136824ea7ff075c1b082f0a7fb39c463d868e9b9700d40188dcb143946be8d78afaa7f72d2c2248b9a97b72d545ed8b86a7ef00549fb53f9961a16e458953f7891241ca9facb890d922e32815c72d03aa0192320c64120554fce6008bc6874f19dc6dd4279883a108c1d3909b04f24fc60aa83c29d6b0e2475a53ef961248d456953ed97121b3c5a053cda79a2d1436d8b94a7d7251c55453e9951a4d2455853e78cee251a9f2d3c916254f8e5c58b8715ba3e5c55f53e197122d545a0920916cd2a0e5418b54a7bf2d5447f8b66a7bb2e1c4078b9c82431084090841ca7b723542104fad8bb23eb29ecc74b21ad0ace1aa80430565483e9268b14a39f2e7479d8aca97872dcc5558ae9160a0cf4907432b86562f0c57349a3a39e268c5474e3586ce38d29ebcbb515ca0e5c58d53d5975e19dc5ce4d09969a2dcc6848b9c9dfb2d9c77e8b86a62719fc98952758f520e02603c6c5059a19f423e83970fbe262449f8c8b1296220c6b186b90aa2154c3b38c0724ea1b148178efd03761da43b38bd6a7a72d142e18b88a7a30ae40e9823ca79f073c35253cd8d861b3c5a1519fa33e3ef29e5c2b51b01478e5d08b6d168e478c56253c995f237645954da7832a369a9e3cbad17361c845dc53c5a2aa2ed20efc25503bd2f2e1998a8c8337066c0a981570af1189e063857a814f176c65280d306ca189c2ed83651796029c3de53c38bae33329e0c5db20094efe9d787a908094ef640b8b8aa7770b349d74d2f902e2e1c55f8b131a5e2b729dccb2f152a2c9c5918ab5275e2bba9dbd1fd162d4ed62eb86f70f6d4ece3758c46a7634ebc23e87a51bd52fa62d786cd17d14ebe23e81f1065a039c6bf8f4088cf305c75981db00c6119a9d6cb091636205458f50a7a14e274a9d5cb0f161a44bc576903315254cb69968b24a753490c0cd53a789fa0b029d2cf0727354e8e48c8586a7432cdc1e78b04a6672d8c9998b74a73f2e442d18b72a73b2b7c1628afaa7372d8c5a78aeb159a2ab49748b9ea73319dc6e649d78dee0db44eb539788fa32ca944d28916894e562d28db6a6d319f4389532d964e2bbc54a92c78a8e40ca67cccf916864b1c5ca5237965e2ad45698b31246e2bba992c27703c11dee5b18b75160e2bac3bd8aaca5b30bcc03290b182a61092831c04704793e0e5d891dd15d5299e1628a669a4b1bdc9bc46558f9a04f2328c35326d24d942a5c831216104f609e854b1b9e281a2a5c7d1027a1f547c186550ca24c9450387c71bee312c692932d25b2310467986bf0b42418c9ca827d1c2e4e5c5908ba9172627c45208a89159a2c1c5cf8e41155a2d3c30b81f1007e0cb469a8449119a152c2a6834319ca06e447883d51056100c42a53978ffa2c4c5c48af9153e2afc5a0830b170d4b6696c814ea65b))) (q (ReplayFast.packedGroup 6 0xf44b5802d0c7e278c491403d8022003c006803d06a64d9a2a5cfbd0ffa35c201ec00d001e004401e821512e227ac4188c33149e00b47de93870f961f340059095127229ac491892f0cfa153c250c637211508562e689c681071b94233403d801e0044006896f270e27ac4188c33149e25b401e8925066a00b4008800f001a1f343e7800b14d6248c480854919ee0e2c4b48d39115a21f433e87c5127100f61ac854a805b00f45098083124a3a2c0418925005a3d6c006800f0022168401e8a13138e25c45f5896b042a25b484a87b7200a320c491892f0dca3ce452781f108fa247c68381c10cea25244a88ceb11361a5425090d8842b020c492802d1eb6003400780110b4200f44e389711f0a51144974083801a003c00885a1138e25c42d78fbc805b00b449785a10022003c00689c7288d00b63c19443007a284c008800f001a4ecc9da891f1e72248ca248d711ff2512c01e85a10022003c0068083005a33cc1a98a4f12d6404c10a544b902a25b2a24c7c312c2201c7de5443807a16843dd4a13801e0044006896f142625c42d18fbc986f158c1724a13807a1684008800f001a1eec7de8a130b760064492881d06d625b2509c03d1f7a16dc6e7892e807b3cdc01e892f0b863ef201ecf37001e0044006803d13d63ef450985b9186e25ba5f5c5a1001e0044006803d006e1afc4918beb1e6e1b0c367944297d716845f5544792e251162d58fbca887266449784c308c625bc2dc8fbc8d071544341849aa88315ec2808dc6a87f2d8c30b8bbca7530d946bd8f3302ea4ea22d4cb0716ea2d8c5568b39164216a49a4543d86ae38daa1cc4cd0ece1c42a1aca690f9a2a22a19c63f0c6e2c1c3e68af6a85f371c2bd84650c6550b64038b0689bb13745f440a78bb612dc05390c3194a50a62808632a84f017c319540d8f3a2a82a00c24506fd4f465de863b170535ce5958af9153e35cc589538d96ce2dcc3038b64814b274c05290a6a7131f9c3a789650e9a03542be8263002e11a297ecb8510162ca291fd40d16252426484850ca44f2d545ed82b10ac9471e5958af926922c4a783cb670a8e2d52782c6771f35345e5b48abb15ea2cf477b86df1a2d37c678387cd092b37c424a8b509c873c1472191c6a42b39545824e419c822ef28f9cb7917061c845be51cd969a11245ce519581b2056c3f34df1892a37c2877ce431cc141d652f811098db1bcc6365073840214427e1caf90c762bda4ebc59b0b2e06044eb4fa9987e370a6ffcaf91ba7202c5774cc18b9a33026d3d1cd00c9338e2e68ce29adb17349da8ecb0f764f04376836306ae33064968cc119c73ea460d4cc18b9a275c61fc07f0302332c84c49d79b8603f42bc80150c5211a2496c57b217a029400a8825983647cc2cd479d81ce16bc46e46278bb6189a331c56901764bbc556465da0922e1228fcb07175207c439f44dd91de131662790488967076403244b1a6922c1a1c7c7c517621f2459085550aae1ea43d288c719d62a2452089f10d2a1a4439187250e3a2edc3db86f3159a07040dc802115d63a146798c9d16723c141c78380890f1d1c86b445388ee11ec5eb4417858a24ec4a28bdf113622dc39f821f020a0b920c9c19316bd0f865ab8b790c062e1a173c51b17062e443018b6085634df45a085bf153d089619282c50db63792105c8250ad1074e0c080f081df2d7c0c984950acd025e077803b012e0d9c6718123076e0d9c178822f084905ee6608010812f00ec11283b70cba03bc2ec85dd06ce010c0bd82b705620194a1a80c50246105c02d809709ea0fbc20f417b80760edc1b38043047605ec6f49075024105ee32e816103a601940e58367008608ec01d83b701de0314091817b2856082c04b4225876e197407785d906ce0af437a87c712ca48fc6d484fd0c5d025e2298011090e50f201dc0ef0bba025c01d84b30962438c15e91131a26374c090420b844a1314105403b81de0f84091865d0a3e00ec04085dd286e0b9c090816105de34f21f0c65d0a3e00ec04080ef0bba025c1b3804307c250dc173853b0242130468984dc8cbb025c1b380cf032e37fa28fc09700860d9c0ca812700fa03bc2ee943705ce058409082ef098b0fa46d342e7857a438a090c3670086500411d403b81de17741b380430076031400683e1056250dc11d89bb21c615043ce8503098100ee07785dd286e010c1b3865d01de1774871836700864f44032836700860af42a090350982114c01d40ef812e0d9c021812b187e38d4062819501de147c262865d0cc604847e1828d09864ddc27d93d100c904860778fc3012e38d402183670256031426281950cba00f40088a7f05620b9c11d82ef14e60482331c59d09123d4a262ce0101de025c021836702560314a1b90e306ce010c15e853f0476058426281ab090e00ea28fc0ef0086147c7e18e5a8a3f025c71a819500860d9c09580c501e2197490a80971c6a065428f465d839624b4007451f8b3603c632e87cd0cc503be0218367012e04ac06280d3187e105c02d83b71c6a0654077848700220ac407890350536334a078c09700860d9c09580c501a630fc20b805b1c6a06542438011056203c41f68a7313ae13d621a8bb30a8a2e3a078c0971c6a010c1b3812b018a034c61f841700b60654243801105620edc09040ef80860d9c04b812b018a) (q (ReplayFast.packedGroup 6 0x15646db87b3177619545c28603172544765c985590caa2e143018b3917522dd4731911d173e24f495d8b4ea23b0d6440e8eed176d366e5c987c7170a18dc2bf85590f8a2ec46cd8b4f1c762b345d4867d209211f4369891d223a2ffc79a8f41160d366e3e38b850c6e168c301857f0ab21bac9ae8c4118be366c575431b82ea05cc18d48b9864222e2220c8270882211a45cc2c5191e22e45fa54498ffa2afaa23c39712ed51161668fd31cc1510e5bb87fd1709502e2a7854916e63b2c5b053bf8562373c87353b1869e34029d3c0d102ba15e29c5c5db06ca034c0954e038bb63a826c8c6031709311e37b8d91188e2d8a6c8c6f7269a2bac5c985591c060d5c1b683690f6e2c1c5568b390ba22dd40738d91270f195473153778b421eda9b3c2cd25b9310e2bf911d0b121d74621534b96fe204c5c1533b8f7e011a146d3a705194cce5938ad315de3fb454a532b96022074577531f9692207459152c3a5862e8a982c67d17154b6691d8b28a48b46e454f503399d631bc9224bef95ba2d9c54f8fc717de40ca949c65900793be640e8ef8a4db15245948b77247720745bf520f965e2bbc59890938cfa424a77ccb0117462eac1628ef8a3732a5440e8aa6a34b43e42d090050561467e59490ff90162dda87cc6f7188942f63e28b8aa1270b149b05077900e2d22065c0cb00ed4136162938aa07726fc37c502997522ce45838acd1bb62c827eccc8b121e125475393e10b2a42ba7e5c34d10d201f40bf8fca89ab17543da85cd00e2195441180731fb221a403b81d90d3e164c21b84db20520fac26a50299f6e26a421144dba486066226ac3e321660f9c26d84d5214a1f5c4f992d89d7715242df90310aca187405c80b1207519fe33f8eba9ff30fbc1f6803c9eb71a9435181d908ca01927a9d23b23713ce65a0863b169d3cde5cf8b870c762de2688d0310c1a34426e2caf70c062be26d3cb0106622a9a03cc1831b8901de03b807880f70d6c72c909b1b4d01e603d8079007939ee6d790f88cdf02ec2df81c106420b1469d8c690cdd37ce1b59304827b312c5838ba90afe2ab409e8b6319fe3b2c84a8d9f19e61eec3728b4f159a2bac496831d173e00fc0f884390382233209ecb07059a2ea45c985590b7604f45c285490c0637cc5758dcf11b22d3c96e8b9e9be7180c2a485bb059a0c8c9b08cf70cfa3a045de4da58ab21f645c9943f058e0e5c52089f116ea37c487f90f91216243c62788cb13121f7c889865517524ad45c28e630cfe19f461d86810be23e8404f882b09ce39ea6cdcdf116ea4ccc5f793309ae319145c14d39892a1fa47218dc90f5a439c731890125ea4aa46ff831f003a34e45088a59165e2cac33a8d8c9a731fa46cd932099a32c3c1668af499270d2c7994c8d900a44525f5c5770af2117c06a806494d7123c66580152179293e593854f2815284e3a3899e935f03744d74a0385de1f9a4f5cca52186140483b44679b56300423349e396721f3459449c7806200cc39f8a0893330d74668498586ce324a4b8c6ef1ef925be2a7929292db15243228da492531914494496b96922a9c7008ac692c30fd401e492585ae0e2c1708925263e4842497c2d7165a2c940e08547195249b2492d33b16ad248e45e88830cea483a48fd32b16b924065b48b2d26962c52425ccf3233921162818576907f112454b4831869a0bca3c4ce5b26ed152e36e921c804b0b94170814704d20092251c03f044d119e19781f1130910163d382c9059620ac6a288550ee21ad2180c32f12e62f7c0f88e6107a60f541668c4f18764694501421592e62f7c0f8832f12f22ffc36886b50f4e0c1c181816d0cfe1aec7bc8c4f19560c0407380e91a9e2f9441f8282810719d4422403d9f7a002c79b803d1006258202dc6030a9231e201ec00b1e6e1f0c8cf401999ae02ec25140119126252410d878920b1003e163854f026e03840578faf109622d2006c2c72125002e7de800f002200340058019100e204c8148960805b4efc3d284048017002c008800f001a00b4814400b80164e1a01bd04d256900b66f9800b807a25ac016800f0022003401b88311272016c3e68a6b1246002c6208a4f058a020c4b88ecb0f8625bc6b885490c1a373c49792dd08ce2662041c05b0016310452787cd14d600f44b5800f00220034041892f212a3e147de896f124a180c31b8fec8107002c6208a4f007a25ac49188310022003c006803712723ce44b492f91249002e4188011001e003401b89391e7200f44b5805b124607c43e68a6b0d7e1bc4372892f123e002c4b8847d1a0e253c44390491f79002e02d89230022003c00686e5123e19d4378892f0d7e00f44b587cd14d600b43e182151ae225bc2a4860d08924ad46db800b059a06cc5278ddd1201016e4188011001e003401b89390106293c4b0805b0a9524e63798c8c81070b5c4b0800f002224e432a8a6b12da271c4b8864513c6020c4cc49e392e224bc0078011001a25bc7de8603127a248a4e3c96d125e003c008800d12c224e44b7865514d6152479c82d7006e27ac4e3891f25d224941b585d52289271e0078011010525b64b089390caa29ac0078011001a25bc01e896b1f0a3ef433089250c0620d44b885d11ea525a60f88321058a039c9d889530e7d24e67de9095125e3a0c492800d001e004410a89711e72) (ReplayFast.packedGroup 6 0x1dac54e8a8d152e153c36f85a88ed70f5c2d089470eda039c2a788bb118222f45be8b771b7e2af45108a6919d633c466f89970dbe00fc0e0863110e2043c3f781890ed536163e287c90f8641fc5cf8b7517622c845568b070a9e4f9a331c7b70002175c2e685a114261f143e487c70f86198c83f8aeb173e2dd45d88b2128e62ce4566854f0cee3612331ce631ce2198c9564e71a5ea153c8cf4663a9064acc97692f5058e39dc43e8919115a4aac6a493b680031edc2d087b90f8a1f243e387c3142600041b2836b0baa17741ac92ef255e1254954805d2566520c9768e77117633e4a36923680bb1f143e1907f1726180c9cc40018f6e16843dc831d0f8a1f243e387c31426000402e834d1bae0d7c954836f8616198c58a836f15f5198e1858e430cc62d3c5908aad1b5e2c1c5668ba90e1f00fc67246639bfe4acc1b7c5491d2e390ca2282cd227a180c7e1430b99f22e145bc8b3f157a2a745888b5315ee0c2c5bd405d8f6e00042d087b90f8a1f243e387c31426198c9b9805d0f5234e41b78b7916ee2cfc55e8a9d004e2d4a1b7c31d0f5a1ea400e87a50a92298450c8b5516ae2d6c55c8b0d16762a64908863b254e1b7c01f83531dea46fc9c887ef132e24fc44a88b10c621a5410f8871088e07a40b8884880bb0c741b783531ca23bd4738805d237e2d545ab8b5b0c7619dc9c88fb480bb39c402e8a8f15422a345528a9f152e20fc0e086770c061b7c6db405d80ba0f5c7568b8715be2e5c1f08f371fa24d844858c6711961c3c3f74eada47e3ab456e8f171e0a2b5291fcac5157e2adc33b8f058c064b6a756c66f0382016c5a04e7196f22cfc55e8adb153a19bc5a9436fa55a520c953836f16ee2cfc55e8adb153a51d4013436f86de2afc5a08a9f25d22b721b7c36f05f651bc75686030dbe11246db8c7783824bb2331c7b70b4231cc7c98e510cc64ab463b8a99153a2a9454f883f0a9219dc30192b498ef517c63b4d3995b6152456b4c77a55a4bb47288c7716562cc45928b291e0a3f4263bce51290621f463b466395d62c84a0e8b390716198a50bcbfb184924963b680e71176230424d88870cee3fa45bc476d87ae2fda02ecad1161a2c54559805d161516a65498a9b154a2a5c55182cd25e500063db87b9063a1f143e487c70f86284c2e884951cc600041a6835f1c8616a4a0a880b247d00063db85d10b421ee418e87c50f921f1c3e18a130eda000483f8aeb173e2e4ca398aad159a52145b1476d8f6e17442d08c731f2634e2000ce63092a0c7449283531ca2522c4428c85110e4eaca44800115b22d445b28b671fa22a6a000ce51110a337c000887d115a126c4ca8887190a24bc2c48f8d142e52345478a9915222a345228a9f11ce3b9c32083d71ce2357c3b687eea91b251c5678af91fa22bcaa44cb8715be2d5ca448b68a917125477b8f17125e19dc5c38b5729132bec55083e11fd924be57f8b19158a3a7c5524925a55e520c49787e929124bb424a82c719522492a44c80b162524be5698ab5164e2c24163892ea90f01fc03e8780a90b070402d537394261f0c9b94ead90163ab2a41c677283d520655982c7155d51fe54a8ad325d22c9299ecab30dbe2c2a055c0ab00ed31de456880b26e9198e5758b631b5e4cf463b8662a8fb37fc583539795a22c3c58a8b1716262c445858637272d51ae57e8af915ea2bc423e94331b7539be56c8add1cde2b4c9a48a8ea82b50545844f179e2e2b7a69cc4951cc651ac69c85a8a5432bf49508af8a8f73a5c7da9217256a11249445479956a51de4058abe9c7b2e2c5bb8b411c7a2d52a3ac2c7161a4ba4549547396420b1c5754d539aa62baaa37c80b15694b065c992c116c53bd65678afb15622be477a8af1004e2bca9cccacd173e2d8c5d88d1d2731517e9548549233d5076a0e8b629f873a5c72188850f5632144619227205217eca37863b1f86517c5bd546f9d2e1eac46190291106265c72187ef25524b6c74a546d90165012a0fcb3110162e2a6e6c3d722cd1dee5668b9f16c62ea43bd86c70cea3e146e64ce996d619145bd49239ca222c449193b694271b943db85a1283e1b943a386a504de06cc35184390f8e1f143e187c914261ee418e822d03b6096400b835306d6106472887e70c0215bc67485d11cc61254a369471256a51bc571867d15c151c65868b5115e644fc4a3546f98f22fbc57c546d95322a94551867d2569507e3a386e5283e1edaa35caeb151e2b4c56d8ad115b22b3c3229348851f0a74147879a84b3507c12c86a4a6cb01f49b24cc98dce332265ec315197a05cc26d5423856a508aa34cac50e422b02a33c013040940261dc9008a19f0ad48675465957e203c4018acb0f862b32a31c6810936069c35c483f907e2a62644cfb7191230caa30cad91cde18fc3e68aea9d3f039c19688d712a63a7a7a2c0cf1e891e263c48596a8bf2fd455e519585de46529f4cab3156a2af431b93e8a8bb1bb44a6545b876e25943c990b105e528ee073879d065a07c451d429380be18ba12cc29304de0962a2cc47124b5284e509874711b21b943db9355283e0a4c12c40c9819201da8fdc339021e04340c491faa8af1e4c21254558dca024aa29c9530f393a8e39e8ea2a8a3107c2128291057d513e8248b54a8135024442544d867a0c8c5dd8f93160d512e34a8bfb12f2)))) (q (q (ReplayFast.packedGroup 6 0x1e9439c884902e207ac42f47e1867200fc436889311e2087c20181e5243247ea3c8c7a90a92009c5bb478b96f615245ac4581967e152459d455196f215245ab4529957a152455c44599532152454e43c980c6017c317922e871f37a4a2d919513650a9e00086f1142636141538c57071e37a41db90ee871f1f1c15387c31b0a315c2e68e630eda16843e283531d161f2400086f10de61afc50983c916d22cf455d8b6b15362db456c803f25160ce40e0838f07d20c4c0f28c0d22850e3e1538d8506a63a2c00086f3071e11644b18529245e15f43f380650f2642c2294c9c311aa402222cc74d0c521f9c2be8c7d002645721e4c54f0aa2154c5bc8b3f157a274456d8a9d144229a45888b7b038216021c7cd85054e3a2c1a99365007a1f1c3e18c570b9a196c731876d0b421f143e487a90f4a000437886f30d7e284c21c856f1eee0e3c3f383890776258c0cc84e108b213ec248852d0eb21e3c21183c50fde265c4ca893f11e6252c3f088c7137a29d488d869522c2099c1c0837f03420f242a78b3f112e2dea1e4cb65143a1554742438f8f221d343c58f990a590a9e6c28dd50b9a284c00086f30de23a2c64e892d0f921eec67185290b2e18d43e280fb01ba0c743e187a90f4a1f1c35f8661125e14245358469084e0e3c97692b307922cb44e08a59054e2ad45918b2f1656070401f85c51aa221b48fd43c98f521e9440583c9157e2e1c5c48b8b03821d94902438f942600043788d851baa173464e8e8b125a1eec67180dd08720c743e187c70de61afc1c74a6b8102018c3a6916a8a5329ac7cc80810a521474031874d221d24be6ea80010de2361474585cd193a24b467180dd08721eec18e87c30f8e1bcc35f8a13125e0e3e5a78b9f170a2ce45668aad071e2e4c2e2818f007e21b4087492fa5da24bc955880b165a2ad45918e71165d4aae55f8b41170e2e24738c1c1007e23326eac7c70f8639c43b64d8580021bc43798049142636146ea92a7a37e48fe209849ea37f317424f4dd580021bc450986bf0de61e943e48d850f8e40b48df87c50f8617343dd831d13ae11c4a3e92bf1c861ea43d2923f156e4a246ea523f9c861ea43d2923720522fd4a379404a46f22fc5ff8f41148651bc25d49d78b2e166c4eb8181238f370c2bd51bf964e2bd455d8b6b161e376c45f8bff19861f0c3e2928a9b0b1f1c00086f10de6284c7418d85205a422c56c919f86be33cc1db82f321df15c49c4508b9d0600043788a130b9a33cc660502d8f521e942a78b3f157a2a7457b93af16f5361674187c30f8a1f1c00086f114260b5c660876d1b0a3c5e57a854f15ed36163d487c700021bc437986bf1b0a3c5c59e8abb16d62db454d81c1064200fc0f88c0d1b553c5e2a78b3f157a2a745f6c96916f51db65ba854f1709068e00087c3058a127c37886f30d7e284c0d187c50f923a5c77b88bb123225247418f6f0eda2d3c5ba8ba920ce2e4a3b6c2c50b520f5c191876d17d9068e16287c300021f2478b8e190f8e1bc437986bf142640b43e28ef71232068c857502d9d4e3f0c8168b4f16ea24945d4502d87ae4e5a7e1d1bf16c5068e75382c511e2246453a93e11d5a372c1908bf517da0c0c18289dd168a2ea4320902d0b0e07b40f480e903453c5e45d82c514261f1477bce9709353ab655b8abb1a922b0a70cca1315be4e7457d8d850f862e7a6c2ca1300022e543798ac1064207c46c2830307ae1f2458a4d859426000435f8b950de62b0445f8bff1b561f145cb449f94261f0c95787c3257e000437987c3093e4bb46c28ab515de07c419090ef0f922c226c2c7c3093e4bb4a3e80010de638443e18d850f9240a26c2c2c5079e2fd400086f328ed127e3e192ed00021afc37986f10f86361470c88bf17fe32ac45d8ceb0cea2ad457781f11e820704190849f043d386645d8cf100021afc37986f10f86361470c8ab113561f245764e198f86000437986bf1ba637fea3b8acc9ba722fc5ff8cab117633ac33a81f11e82070486c849f893e3cea6c2cad5156e2c8c5788b45169e44b474d4a4f8f8a3a5a492c5a50cea422a480caeb173e2c8459c8acd001a2ea23b5cb69161e2b645938abb001a2daa331cb57161a2ae45ac8ad7001a2c92258cb0f0a9e4e5a000ca130f861f1c3e487c50f721edc18e85a1000217342ed8e63096231cc7c98dd71b0a37fc7218e511cc61dac3318a95149e2ca2331d2f51ca2507c4058a9f162639c449244b18f8e1f0c3db80010b9a398c2ed85a10f721f24331834d06be240497a854f0962471c54f44b18a9e12c46e993e889632c8455684b11671374e6e992b10a9e3a7c497d3211529240697e8b768ed72da4480854f16f1198e3e387c30f6e00042e68e630bb616843dc87c91426198c1a98d851c321dac5608b1516d22bec550892f16f138665578adb15b22b3c5688a8f125f153c74f476b94261f243e287b70b4200042e685db0f8e1f0c73187b90cc60d4c6c2876b0f4a3bdc33b892e8ed7284c3db85a1000217342ed87c70f86398c3dc866306a636143e48e510bae0c743e287ad0ed62bd457b854f28d51dae728876b1c322c3c5898b1115264cf47568f0592321e723b5ce5107ae1dac59e8abb0dbe07047568ef591762fb2756cceb19e21a5434982e508721c6c056857d138618a415d93028ed739442d0801d1cc6) (q (ReplayFast.packedGroup 6 0x1f243e28e511d2e126c4428949190a3dbc0518c4b027a4efc18584910976180c70c87912569028e00086f300721f0c3e486bf0f8a284c74b855904d20174728849b12923dbc4ca89190f8e1bc473191f11d4e448c0d191e31b9a2b8202ec7c3000200e4108855904d21f1c37886f30d7e284c3e4835f0f8a0edca2d8e970fce0bcc30082f119e602b42d085670792242c0ee8c2710fa004c7b790a9059a312c9504039842215643e380010de6284c62b8353079200e402e83b71bd20bc492181232362036202ec7c50f92084462b85a10f86156413487c700021bc43798a13024e01740cf80a2824f00e40008a130f8a3a5c3e4821118ae16841a987c30ab209a43e386f10de61afc2bf8f0106de0794189831b078a104446a883f0fce0f8424f871b110a3efc71e8c850f21028e01c800114261f1474b87c90422315c2d083530f86156413487c70de21bcc35f8e630bbe01740d88197023a259418a8317078a10440f28fb50fde1f9c292922b132e18042c09023121e1a5c5ca40398002284c3e28e970f92084462b85a106a61f0c2ac82690f8e1bc437986bf219e1f8c0938963076e1f9401c8c4b07fa398c02e853d01460794102801708d6141c264819f036214941288adf162a0b1c90b4525968a2c2c56a86b51cee2522128c5810c061a5c73485f083632d045bb9229171225bc5b3419f9cc63a5c2ac92891d0e482c49785811cee180c48c93e081470c4c18b840f1b261c3a01cc7c70ab208441e480010de6284c09383b703c6258c27087c90f8a0d4c86782511d2e315c2d087c3080209a437886bf0f061f643d685df273615fc411836f03ca00cc1898317036242dc1e280dd0b22164c01c803d107e109c85683e10eb2149424f8fb50872126c43e87ab1f7e23c449d8fa5137a1a54332882122c2067c13380a313350dbe248855927363a5c1b783e1093e126c4a486b51afa4a247438efb158a009c5c5449f8ab25204914860310bd0dbe74b8559125e1ad44a48c6f1dee489c2b2879106dd12465ca87e11689049e000821106a61f8c8678c570ab21f1c37886f30fce107c21283e90f2e1e3c01e812702b618bc27c84910bbe208c06c449184220d4c62b87c30f8e000437886f31896046432d88690a5a005c248412784220d4c20f83c500021f8c3f386010f8a1f2462b85a10f86156413487c70de21bcc0248a131bd220fc62581271cc6017406e947b125e127a41fce970ab24e6c41f892f9d2e4a24743920b1d2a112497347e38fc6515a492c3150626519c51f48f381fe0a74a33483f907e3cdc4798885256a32143c88bda91e75204914863b10bf2cfca3a8ada907f3ed43f79229132e26544878565251a1e462ac8449107e2cfc7e88ad48e1f168406e811d08460f147da849f8fde415491543fd9bc600f2108c7c304210dbe56f82c716290a9e1e3944484230004378821126462c8a108c7c704222ca43e390ff170908462ac8211093e11243e4826900021bcc35f8a13054e1e441b7834d193a01cc41185a10366429c0d58c331f6e03ec1fe87c51d2e06946db86950fc6180c4a183f9153e2afc624852f1db90dbe3e48e43054e156424f844900021bcc9df836f16722b345d48b21155a2c1c515870e86df156415393bf093e11243e480010de61afc1b78ab515de2cbc58484e315290dbe3e487c70ab20a9c9df80010de21bcc5098a2b0f8a0dba3c8c2a70422127c3e4826900021bc437986bf11e624943c8885e924b156400086f10bbe3272479c55916ea2b345d48aad187a347c33a834d11e201cc67592e2854f084424f87c904d21f1c00086f10d7e3174153885f1cc61e445ba8b0717522c8416689248f231564753880b0f21217e5778b2f16722c9c58482cd0cea19148fb42a78002084462e849f04d21f1c35f8c9d0b42398c88e87910c06202c1538b268f232e245b3867508fa24a485e449f94264aba108c55904d2000437886f31426127c1088f0127364ab424f82111e0209a400086f30f221f865708ac325d22a8a3c8ca1300021bc413486f30ab2127c1088f01273651e41348559093e0844780947f25da4ba400687c9152508462ac82690f8e000437886f30d7e284c2c0821115d62e7c59c8acd175245bc6d781c1066619d4a25458196f22d9455e8b7b15b611240e08f3b12762ddc7318c4f20cd08463e48210854f24f495e4211800209a437986bf14261dac32292af257216946a4891d17fe23d448c8ceb08fa112433a89251a0e129c6128211290109a63e380010de21bcc35f8a130f520a9c24a87c3283a14a42a885810f1609a43c8854915ee07c43f08c4b18ba2ca469c83271ba6405a3f0c7910a9209a400086f10f8e0a9c2c087c30de6284c22c87c90b7e0c2a3c8c0010f8e0a9c50985510f861bcc3f08b250f2206cc908835f076e0bc23f0d41d10162d523c8c2a700021bcc3e3878b04d2277c57986f10b0214a424a87c30f4a1afc6258459065a00fc10f8891184e330c3e2928684d31f1c15387c3283a517c3e382a7092a3c0422c80010de614a437885810f16284c2a887a90d7e1eb462b83530b42208c1c78d39067200740e0879114c22d4c5aa85550fc21f1c1538b531432298400086f30a52284c2a881c106721e2c37885810f521e9435f87830fb233ac6788c8f0d2a0b84172844704d202dc3e48b0d0f52) (ReplayFast.packedGroup 6 0x1a9c35181b30e360b0c4598bff12b21c442648d79086d071e0008d6d0dda4de471d865528ba42d4093867d041a1a1c4858915182222dc1288b8d153e2cac4ea8a6d16ee28bc56e8335058606cc352871b13ce4da4388825b0342071c445814109962122161cadd1a761f2491442519ada38ec000865525b21bb49bc80011c7646e471d800128ba180c60c8c8526e23be490741b1800238ec0d887c5258609440d88e3b00024662128d37103f606c46b686550dda4de43e18b0716c62e14556941d17622bac301909283634dc43768d6d1c7606c40f2937903f61f2457c8add058a09a49ba8c9b27c906c66b686551c761bb49bc87c904a207ec0d88e5117124dd45aa8b77115a152443e867d217909469bc800106ae1efc023823b05860a447aa905d00ed06c60008e3b26561bb49bc8e3b03f609a43e481b11ada000432a90f904a206cc60b42a59fa215247cd4269a5e20c7c56942519ca2094454a8ad300b62ca2128ce51103a2dfc553805b15c907ee37693790c3e0d8c99d41b19ada38ec0cfc0012315049e00092c481472a8c5bd8b891f9e2b8202ecb11161a2a4c7e88ad080731334848400f8f8a2eac4038b8a801b42d4000c7831426000435f86f30de21f1c134805d001a100462b85a1001e1f2401c87c50f863a0c2e68e971cc6028c5ca8a2d168a2b0c5518b6b162e2b845d48ba1038200fc19c82c7042239dc91a83a7110e224c49d84791e32088c10f86310502442a051c7c700ba003462b80390b9a1f0c73180010f921f145098e971d06003c2d0840104d21bc437986bf014628544e28b43156e297474d8b3d169e2a5c56a8b0b251248d46d18339058e3ed449d88ad0902239c4388c8f0e463a42051ce970d7e067c09380a315422da474a8e4a824f2c3c59081271525067e5478ad91f66392a051c6f10de61afc3c182c7042221f46248887127629d46a48ead137a2a6c5ba81c1014500e63e4800f00ba003462b85a1007209a43e380010de2284c5ab8b3b16a62d6456b8675161a0b1c0cf8f0116aa12845a8419f80721f24586800f14262d5c00086f324222b5c5ac8ab90de22cec53089c9001a100413486bf0f062a649b980a3867200fc16386751cee21f44498949127622b411192230d2a239c43882ad088e20a2007c05d001a0d4c62b87c700021bcc5098de9033e0edc69b83c920ae30cc8368119071d003602e8039001e1f0c0068c9d0b9a4aa2006c7c3257e1f2402e800f1e021f0c01c826900021bc437986bf1426198c2e6892d08721f149578e97001a37fc55a400d98ee003459c8aeb18d62c82006d2b301462b740068b2a81471a5449d880b27dd003e3e480a3001e017401c8b0d1d162a4c0008b1714262c5433a8b0f04d21f1c35f87c30f8a398c5908127a416392a007c039001e1f0c954400f814609a43e380010de6284c093800f16f22af45bd8b29001a2b6a007c0a3024e017474582fb04d2000437986bf14261dac0d889dd172a28b45618aa3165e47f4570803f03820ce445988b707160b1c65587ab001e436441c867b1e220a940fd41b18f8606c2108c2c7110906c650980010de609a405181270ed601747458901036216ac2d98a9e8363413c48c92ad0cea39dc976412780ba3a2c13487c700021bcc35f8a13069a32744f785a10f861f146448e631d2e079495f92f501b311f47ee8d48814700043788b230f864c8a02ec127014600043798a130de20124953805c8147049c051805d00721f1c00086f10de61afc5098b5716762d4c55c8af3164a19d406c8b510f8631745b18ad71ba646d2093c0a300ba00e43e380010de21bcc5098c4b1d062d5c59d8b5315722bcc5a8867501b311f47a0894f110e513a051c05d00722d6474180a3237e0172051c03900022d6402e86f10de60124509923e80bb028c02e803916b21f0c5d4819f2571028e02e80a30f86067ca3e805d0146067c00087c30f8a1f2437886f30d7e03642fd8ab7169e44d45a340d98f861f240008a130f8a09a43e386f10de61afc06c8126833f00043788a13233d049e74b8127033e2dd459093bb1559067e0f88e970b520cb40cf847d161e068e1eb9444833f3a5c7a08949129e3bdc4438deb19a1049e55e8abb151a2acc566847d0b6619148ec40d98002284c05187c51d2e1f0c3e486f10de61afc2e6908b0f76275c721831d08e248dc81492f728de07c473092b081471f2401c826900021bcc5098b5715722bcc54c8b0d13be19d419694450f863f0a02ec7c9007209a43e380010de2284c02e8ae115fa2d6466081a319d21f0c5d4405d9ca2017401c826900021bc437986bf0cea036459d8ab915322b5c90889df0672028a06cc05d0cea394413487c700021bc437986bf1426330406c8af115ee2bd4548847d0b6621ec6dd8bff0f86191452140d980021bc45098cc100ba19d472882690de6036455b8abb151a11f42d980e72811036600086f11426330402e86751ca209a40f880d9167a2b5454b80e706423f4c18340d980021bc45098cc100ba19d472880d9151e4ebc56c40d980021bc45098cc100ba19d472882690f8e1afc0e081a30642036454e8a9b0c8a1f0c55640d983e2028e01f8c0a80bb00e400086f10de6284c56f8ac116862e545ab8afb154233044b48b68807301743e18001007208442ac82690f8e1bc437986bf1426))) (q (q (ReplayFast.packedGroup 6 0x305a69dc4bb0f760c745598b15162e07c45898d3b0002425458f8b0b102e2c247418cf315262b448b0803f12d223345878439125934ee6928b1b10264ca225dc4bb1a4b34945904d3995a2394405d887d1216159a692cb13100e1ff460b4a1b9ca24d8225dca1b162e2c5433a87c3163e349469c85dd0ba22c4c58f8b0d10262c6c3788c5f1882394425d4d3999e6315c9a18cdd1c35349658987c326a22c2250dc65516222c3458a8b171616349458d8d3914362c342a48d350e3a34ca69ccb0b0b6e2c4a692cb0b161a2c5458b8d251a7216842df8a9300022c7c3db87bb0de60c741b2835915662b4478a8e511e3534e632a8b11161a000458f860d1616152469c8b169a4b19545888b0d00022c7c3068b151616152458b8d25152616fc69ccd350e4234ce3e58b189a4b000458f860d18962c4c5878d1f8c6e24f260bcc17163d33a61b58eed06d62c5c58d8e83161a195458887b918964d7435f8b0f161618dc904891d10262ffc58f87c5200133065859049161d326e37686a491c306ec6218fb88a6f113c470853699132c4c31b8dcf161d31f615e83eb1a2631dc47b8173215531de1f5834f083911d623a856498d70b2c05a82e498871e943d48560987b2c24000931d163d305e0008b1a981b172c8304c0b859a20ac413885521aa50025f8c7cd16fe26f41b187bb171a16842e68b6f08262f8e2a78946979f19d406c4bcba0ea159a59acb910a6a2ed23c8c01f0f21170616390e089c71b14271418b8172062a2cac5590b2900463608010882f0cb420b40ef977e03ba00cc5c1003124a633e892894d71b7c6e94a3f8ab24efa515d22926e9275e0008b348e03275c87144678da2119a21ad03b1a8103e633e9438819b1eb421a4077819a01da06dc0f900ed030e0618076818f031c03b40c5818a01da00ac01501b504fe00a813e8027004c09f40fd802603f207fc01301fd0fc67238a9e8693324c07b808f07d60fd41f983f11cba29cc8608599145617543808205069201da380c1d121463bbc38087c305e2033c3a583c11e1128ae24585d30b39286e3018b1290372b4c40d8adc9427010c5e749ef97062e4431b8b7293af38ec8bd49d1902e2ca24e4c81316fd26f60368aa689231f2c24849b3a7422ef24cdcb290a922c92158d37d05622d524b5cb91166e063c555492f957e23f64b48a9e912f28ac54a8ab5065a2bba43fcb1315f22cac54f934916cd215e2d993488e8b437c5ac4215884a085420f4627a87e2e4a28bc6171aa912463a2873d20d511e650d82eb00ed111677780c905e5104e2bf863708264422148c6dd2031085614890a483230cbc4bc8973042a2ffc5ef8c4f20f23d0407587a50f4e3f9428b8e2310a901b608184790c4e12442d085d516de225c5a4865516fe2e3431b8b5d1746180c49e8b991c762b1c5d192ff08022d745a4865516fe180c23e9047123231bc6f384450876322c49a891d17fe236c31b89170a9229f451a89e51f4217c4a31814501362f94415887f11fa01b442b84d302d2059c09a870316361f3c621406d80da14c40c88672912f2e348cc8853176d215e46d85491f4217c4a31809b1056351447e88550d761da4269449192022e8c3db8e890f76401464186bf16020dac3e2849085ff1e9c2d2847d0a9224644a492091876162c44b86b90c8e028417f828910ad240673a917a904703dc1ac804910464ea48a248d58bb61eda445cba3169222f4645873f209203746718b6e90bf037439f46278c4e2edc74188538f8645ea41fc47d0a9e20e633e896726ad189e741919a88271f345bf410181a60d9402484b70202317420984651fc24b3417a4101a7160d942ed8d8702e6189c86181009053034c8ba4821858a19d419086c71d851f8e0f883210d8e3e3a23cc4790fc30dac2ee87ba8f2f04d442947918be617c40a2842b17c511e68ad84788ed7480c32a447988f22dbc3b58c5d15c91dae5da847916de349416b92bb1de21daa23ccbb51666125c5d181030afe1e5c5728791228238044b592bb1c222c040f8847915ca0b1480b88bb12ce1f145d547978bba320a3c8ce8b1de20b5c700876b8f923b52387c2c503823c0a332c5db0f75198e30184490dbe34ca30fc0d31ffd17ee5c48f0b172516a63e392068b0311c484c452d953e0c8c57c41e1a64a0784031930284d309a45488acf066a2bba292caf928662bd225dca9316262b448f7912f26c11286212841d02ea235224fcb6d154a514c932449180022ccc5728ac7175644b423cc7c3176d09465c98b63170a2ab41288b0688d72afc9748b86871f2aac5b0838f16990f865bf8b49154e2b9458d85bf19ed062e0c5860f17e221b21d3c3a7152a2f2c54743a7874e0ce419a8ab4874f2b4c19f8aae871f2ba456592e917390dbe5928a95164616fc161431f953a2a5c60e8aa086371edc6ab87ba86172aac5c88d5516c10b0e5928a9515a642e4594425b95f22afc5c591bb17190946162805a838f36445b141b180024672093c6ed26f206c40e387c5024d071e00b80150f7e174424483570b2e166c0c08dfc824f35b40008e3b231600046b68e3b0caa49b437693791ada38ec000865528ba071c0938c19248a3f445948fd12475049e0e380011ada1bb49bc8e3b0362517485a81270cfa0ac45c68a9f165628bc5a08add01760cd436585690872) (ReplayFast.packedGroup 6 0x15445ca8e970f7616842ea85dd1cfa004c06c83e695a31f649e386650caa15445ca8e9728d248540f887bb0b4217542ee8e7d00260f9c67c80d895674e7424d4a938fb2295e72087fd0425264e31f8e7d0f9a39021a0c4fd0a85084e1098b86841f426c207913a800f083c00382ffa78e4f7440782138e422e2a009cb6d0e422da2003c213041e0d040038103063a45647c28c4b07ce3a5c67c8013242a040430e865523e6183432a84951d4e1a14166805b074a06945fe8a2914e22da45ca8c6f05fd1a167538495256a221422488870529004e62b8e8b0caa004c342899302320c3c3eb83eb1f6d264e0098d130fad1a1698380d68427083c003834122b251a43de833b278e0c74332861d1f0a0f9c6258e9719f219548f984950c1a1a145b485a504251a1639081c108924e545b6461d96b61c845ab43e7968e1c845a142139d2e084c4858911189e2fec6ae82959cfa493a109d0310aca3c7c61c861d017a112421d8b97145229c45b48e7d0e5221244158685172a07ac06c420f8682001c18e915927aa2e74565820f15d2462419d93c71f0a2d3433286df16c24734612894317f632146258b6116e644a42d2856905b621ea107cacb0682001c8ac8213242a0cbc9e38f8502022d3467c8b6118ba2dcc2d2820e842f0f9c1f4803c8427084c003834122b22e7414a91128427456418e800706822e7414a93c70f9a0fac68991f31c720c4c64980dd16e6084c0408205061e2e448bc80ad01a623745b0891918de1652109c9bb03a61fda107cba7169a2dcc23e8b9d239a085c684820f042633b49bf42179292253c6758c491e76085c25342959f0a0a521a0c007063a45640bc8b9d15962cdc1a0832706664f1c90a8ae91c560a565d38b4d1d161954136cb6118ba2dcc4f782e7127905e69298721277a2cc209fcc5d16da347c5c54007852a51a40d7833f1bf205e490a8295035e51a419c87bd068a4f1c18e91590e36317c62b86bf0de2168474b87891f6e32bc0f280dd00a604fc82b800726ca0e9403987210b9a2e845b6826d168d014e03183b300a612c2003c29528d206bc1a293c722b20ce40bc921518be1bc45a1831d172a1ef438d8789195e03747db81e51d2e315c2d086bf027e415c9b283a500e61734492800716d1208e2a78fde8f7b4e0456f478987ce0fa401e83e307d61e2462b429582f2485418e91590e362b2c5558339067e0d145748b37278e327414a83eb21660fa41f1878989621dbc69b8ff3226601cc207853d0ae215cc89085068edf077482b8c3301fe173432a87d689630ecc15d84db1a790a565558acb067e2cdc8ac833915d20c746da8179242a2b2c5558345278e0ce45748caf01ba3edc0f29159067e2cdc04986f1169a32742d086bf063a2e9c9ea813f20ae4d941d290370b9a2dcc136c925000f11f40038fdf0a9e47ca0bcc17915960cb45554179a8d20cb40d7413f82f251a40d7832d068a395409f93c6835f2a943908aa082f32b2c5558345065a4f1c90a813f9f6e415c69b40a9859a0cbc1484013874a05341a383e31a020c4c0098387052a06bc13684a4802702a40bc8012815302a40bc813e87bf0ae4813431b8ede318a0bfc71b0fcd04c61a68313186605fc82d405d82fe03fa02dcc3b08021ef4549831b0f0604c402d86eb0962195458b8a55141a2c4c411831d06a60d7c1b48aed1ca20174559804512161b340f88c2717be0c1c58a8bf501c617443c483df08e21aea411c13114ae016a3dec05b1de204c218dc05b16360c6c7c28c3c863704c458987bd1e6a0c6a3dec05b1b9e2bb42588b0d15262c4c32a8b1100022c7c306813100b632243758b0f1fda205c3de8ad0844f434411344ff8baa208a02dcc3b162e04c427f8b1b1e6a12c432a8b11161a000458f860d0dca2c2c2a48b130b6e33a454988d90f722b447288d39063a016c33e81b31d462c6227fcb1310262c7c40387c3164112c60988b1709622acc0168c3b06a63cd45898993163633a454984ff13ef173462b44ff9a662c2a261c4c70986147427f8f7c805b00b458d84b11566305c5848aed064e27dc58b86cd03e204c49d98b0b02022a4c01f82a91122309c5e38b190f8a4eb260bc13113ee0d7c4c98b0b182e2a4c0168b1b09622acc58b8b131a4a1734699cb0f236e1374a0c4d2599e627de0168b1b13ee4a6a60bc13119d22c4a4fbc9f71d0600b483249f782624ecc58584b115662bb45688321005a2c6c58b81f1152625a458785cd125a338c3e580dd16324fcc39f402d95da12c45598131162e1b9484a87b71d9600b458585db161e2b444b48a92805b04c43728b1709622acc5768ecb27662c3c5858101152600b43decc41161112c62588369187512ee2e687bc896337d4098cb17097634944fb81311f262c6c84b8b0b06ae2c4c3e68b1127821eec54985cd161e153c31b8d271a650c6e60b8b08826327dc69287cd162212ec57681311a76375c84a86f327820c6c76585a1096134ee832813193ee34943e68b1109763a0c6fb8369276a2c6c3dd85cd16262c3c31b81310f8a453a58ac1f1231e0c1a4fbcb17162a2acc3638d250f9a2c4425d8d3b0b4217342eb8b13161e2c2c60b854f0c6e2c245e781e503e22bb41a989f69a7734ec5768c5718772c2460b8b12844f16cc23e854f11e224642c58c3b01ca089a60bc817103a)) (q (ReplayFast.packedGroup 6 0x251461388b70d7227fc0f2908d00b515462628c5f0f06137c84a8df706a64d9462b85a10b9a13445d48b4f16ea11f45568b931d2e1afc0bc87d90a720f8c3c483e90f2612c426d876f1a7a0bd41c4855103ca30cc09880ff00ed154623e8cad1a0e2524651866d0fbd14e65ba8ba90d7e0d4c7db8caf124a079410281ab01ba37747ef8c130ed9134635f85ff1d2e05e4879929d0eca11f476c87fd1ac6111c21e8a9f1292253c01f8955110e3784388904f0a1613445ee8538898b137c0bc8afb15fe15442624573913e22922a8cafd0aa21b143638af11562175c9a145518aa237dc558455195fa2be484a8af10aa224649af87cd15ee412457a85cd0f9e04fc3dd805b1ca22b3c18e94468aa32be457e909515e2083433b8a091372294467588db205e1a4464788ed1aee1ff40d981b9087a2b3c583813f1bba1f3457a852500b62bdc8168e850c0e17ca113c03f1292089a26fce8b0cca0dac262caef102e2be2244c7fd15f10f9e06e8c5285ff014c81c901b00790ace1b0861e85131ae414486b2835f17341ac834d125905e60058178834f3a2c70186f3020104fe2e68cf281af031c0954095891211547d640578ba6010c1598bc9032a3afc72d803c80a7195c949400b8fb2002c17f402d8a9e16c4419400b80ae002c513871b0fb2084c3fe8e410f9a47cc6fb9469000e00b41a98c5726ca17340098053034e0a52029cc570b9a37dc64a83eb18be0d4c3e680531f6e420c492820500ca1fdc00b830f0eee1e3426f85710ae6141a016c057035e084c513800b0fb21ff4720909507ce17143e691f31d2e485404a87bd19e61734009854f0c6e251c01640958fb2002c3fe8e41012a00b63e7802c80af3a0c005c7db1d2e289c3ec861d0caa47cc2a4800b1f0a015c1f3872108922e8436282130b6e3d3448c813f20921a7400986f31be5002e0d785510f7a289c26286f328d21bc41f3861d0fb61f6410987fd1c82035c005891481af15443de861d144e131437883e70b7e1bcc3ec865523e615243ed8ccf0ace1a5c0568b97145229c406b8729033a3aea005c8c310e61bc467985df007e16fc37980070d7e242c48888cb11ea002c31a86690cd612a40878471099303742cf400b8caa12741af86f3000e1afc8f985491d2e1c6c2f884c90f9e016c34283c507d60fb41f787f3242a002c166820f17ea06945ca46858de233cc2ef835f0d0a136ca11842300161e3c32b87f68d0b0d7c32c87f70f1a1e3c20e8423213605cc2838f0d0b3d154651384c50de20f9c3799469007e18742df87d9000e19548f985490fb6333c2a880bb25d233dc8188bcb04262e5c538890b122a19ac0c68729119621cc7d08d5f021a21d40a144c58fb2084c3fe8e4118821ef426282948b830b146548a668b4b0e6c1c045518e661c9c5cb44c58fb2025417f43378f3614843c040958fb2025430e86550b8247ca04ac8171bf2025474181ae812b1f6404a85a523e5025608187d90aa2001c16387ad144e131437883e70b8a0074a34803f1d2e1afc40b8df905ae025400985cd125a315c21c8ce3242a037419b89ff18d2446219bcb97145229c45ca872703e20cdc39f8d43117602dc0578ebd1e4d170651384c51d2e1bc41f387d90aa2001ca348397058e16dc6308cf700ae06ba262c8171bf21f642a8800728d20b5c2e081af15261f348f981a7098a004c1f38ecb0b8a33dc30e45c18fb2001ca348a571be6004c3ec87cd034e47ca2d2c7cd14ad154651388171bee37e2262ca271f0a42540d7861d052f16ec67b41a78426181c3de8397058e289c0bc809507ce3e1484a81af1226187204ac2c7012a1c844ff8ba1098a22b204ac54f172e2e54048d04912ce246202bc7ad144e0254048934100ad02460488297034e2cb214bc0911d2a1f6472083590cca19548f9861d012a2e5474b8a271b3e3e1467c83e70b8225b4009409186b2025451393410121069e3ec87ff1c81015ea3487d9278e2e54513921503e24c6c3ec93c7012a2e540818a7113b228a45cb85a519e2069c18e836b06da0d644fc8365165a0a5ca3487bd273a015c171929512ce06dc0568e410f9a47cc2a88171282615ec2bc81412851069e2d287d9278e02545ca8b97144e199432a855112ce069c5b485c115a231b49ce45c18cca025451380f7268201244348d7b0256054c62e82368b4b1f649e385a512921f649e38095144e4d045ca87d9278e2e5c67c8ad11afa024472045a5929222ec5ca8e9706d60db41ac8cf92436493474a82958f9e016a0d3c3e7012a2e5474b847d034e252435c86bf14a633e20d3ce97034e1874332835906ca2aca0d3cc6f07ce2e5423e80951d2e289c3ec85590b4a195424d91f3206202b49a0804919f23f7c06e812b19060d649ce4095972a3a5c5cb87270e5229c451487d90b4217542ed85dd042643c4009861d0caa0f9c4c9854708fa47cc14a8685122e246448e809d18de236c5ff80950be21e4438381a70d79024604886bf11a233e2048c6650c3a1f6432a91f30c1a15445ca8e9728d2001c5cb8b0903ca07ac04885a10baa177473e829500260f9c48c913911b61c1c2f840918122016c51386650caa15445ca8e970c3a2e5c393872914e227645148e7519061f0459687bd0de20c5c163923507ce037407b8967115a004c48c85c10b4a3ec2584c6650caa) (ReplayFast.packedGroup 6 0x2c1a4fcc1b30cea36da425c71b0fbd1db65838b750b661db43d2877b8f524eba3b6cb75160e039c23e81f11bd63f7c49087a7118627e228fc05b159a2c1c5d49103027a2dd43db851f1c06175c5568969169d147e2d0805b0fb20b5c881813d16ea0e5c5668b07064251cc5d486270caa2d8c8768b851cc636942ee877b08722d3c8f6883f176112ee0008fcc89570b1443e425b84b62e2210ac21520d62e4c5b18bb1176e0a5c3e38ba90cfa147c2558acd188e35b45a78b750eda398c365884a89572ea43e384bb0eda12aa425c47d0b56368a255c20d0bb612ac8ce44bb98964672092c6eb08c612ec09290848a3f2d8c5d48297176e1f1c5d8867d155a2a4c5668ab319fe212c28f919c95670a5c5db87c7176219f45568a93159a2e145c984dd0a9e2d3c2eb8ab310962baa559c5d717624adc8ee4a93988e35b45a78b750eda398c80844ab98ae12aa28fcaad15d60ce45d48b6316ea33fc7658c57160e2f1c4a489511042230c5cf851f2766264c06e8ce281c303940708bd68ea70d7c1db841d084a05d420a8198842b156410a8a0720d6467462f941d175231cc255cb0717622edc5498acc842b156432a8bb1042a2edc5c98559283a204c5de8753159a12ac5838ba9152745fc3e4805a8ea715645c981c7283a2ec45db8215173e1c7435f86f7175250845a791a51a6912ae2ac8b93038e50745c28b9f0cee2edc38e8acd0cc62d3c5d484ab15d60d348ce87e1111512ae5668b9f1726323c4a18c851aaa2ab43f0919c842b1afc5c98559176e1bb43758ba920d619545668b4f283a071ca1085350b6e2a4c5758f83233a312c1a98aad007e0ce46aa80bb122224545e588f5116e06142559247042a514421c87530d512a4e35f86eb0caa5084a0e86ed159a41ac5d48bb1176e1f2402d917f160e467437684d519e50ebe2df83ae94c72d5467b8a9e94073d9c8f2891892a72d9c57c8b7715ba254c54f49f996ea49cc58343af81762f8214bc75d052e0ebc50187c313f1280e50182978eba14445db87c3176a0a5c382cc5f22b50a5e2888bab0eba2edc53187050f862ed457289bd16020c8c5c687cd16fe26f43e7805b1d960a5c5ae47058f862ed43e68b7f171a181c4de8b6f22f616bc31b854f0f9e016c9eb8c5f16021e744a389190e0a47a2531c75d176e14443e18bb51882456a529cce10551082e6758c6f04161a52288c75d0a2127ce4de8b7f171a27cc5b74a27937a2dfc5c68b6f15ca27ce58093390f39254e2a78323058a3fea48fcadb151e2b3c464c79d12a62fda288c9f30f861442445ccbd13b20fa426d461f9652181c59b44b786ca176c25b861e8a23289c3ae8a53137a2eac5db8b4917461f345bf8b8d0b8a222c46486fd22f619f435f875918ae0fac3fb8635045614442c881e5211e153c06c48c98eba222c5db806d0eb21bb48bd8c5706a60fac3fb83150302164407880811249222e580917b174626f45298b490eba2edc5c685c513f21f345bf8607175619f453e89e5146a1afc3e7805b059a222c56386ed06d245645cc8c1d16ba2fc43dd8c1f0b9a301c847488b8eba2edc3e7805b059a10045d187cd16fe2eac33e87670ed22d244de8a3513f200fc0f8832d275e2dbc53187270e521c2444585cd123e1524a22887d07aa2244885822091171d745db87cf00b62e343e68b7f17462eac3b3806d14fa279451a8cf3183e0f845ae892d111623248f591c521aa04cc4234a6396921d745db87cf00b60b345d58ba30cfa26f49d78b6f065a07c401f8401171a27e43e68b7f0c0e1d9c3b4806d14fa28d4531854916ba17346798c1f27ae24b43ef888b1311298e1669445110621f41ea8989112221443ef822111460e641564a538dd61bdc3ae8e9713f245645138b99137a2eac5db8ac717461f345bf8b8d14a62c048bd87cf00b6404c5728cf30b42175c2e8908f1be2295e31b894694a7289c3ae8bb70dee01b43ac917b03a7315c1a983eb0ba21fdc49283150102074a513c9f91407204c51749f9974e2ed43ad8bae93e70ebc5db48fb872e299a269c8fb09a5278e58f8baf17062dcc574867d0a9e48d24edc6d112ce22ba4ecc3b7042a0bc24c9c5cd0dd624b22e4c3450b9200fc626496d85ea07644ed82f291a318dc31f89e2913f118c37585d709851a8630b8c78877b1a8417bc9c3077a0bda350c87513ce03541df86a090eb227c43a8a030d51227e2be887588ca27cc3f342f79386076417b89c303b218ac4f385750d511d46031875114c5206e43a881b15cd21d65698c1900022ba440b8adc90af30045fa483396fe26f47e88ae49003343c04291c28fb7370c94784690af51ef6162883e8f272cdc5828ba7159619d4400478d969a215c55547898cea112464382108f034a7c547832d159d1dbe5578abd157233dc546469d967e2b5459d8cf7152d1a165be8b5b154a2b8c562833919ed19b63068eba8ccb112439090cb18f6362230ecb9702f23a322c2c1790c1a3a322b6c05b1ca20b346eb8ab089bf07c42c286bc854f07c415344d1898a137c62f8c571bee17342a8856d09a22afc3fe8acc89a3137c2628c5f1bee315c2e6855109a238fa2a8c35326ca0fac64a8313124a08143fb80ff0f1e410a268c4c518be3a5c62b85cd0b421afc1a984df212a1e0c2688ba9155a2dd45a7847d0aa22bac90e83391276)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x374406a89e688c319ec174c2d310f905ae417884910f220ac215816a850341ac1af87e10ea609461db89d905e2136c03e90a4844720cc5c6421595962ed45748baf23762c12088c11120d5083e23084c683cf1be4088c7c90221071e5f78b5482231954375802700b604445848c5f0362125473190e7038e201c57c8abf153e3a7c5b341c7958e2a9c5808e9f16dd06c63758c4482231bac2ee8ea11611009e01382150f8a41ac013c027022206c45758b090dd631020d8c0010222009c5c981b11672337479a8f851b9e175c5838aad16ea2d8c31393871fd906c60008fc88223009c08885d719ba08540f380270222175c66e910282232e7c5d48675159a1b1c0888aeb0382009c5c98a8913e229045b18655170a071ca0e8b0903622ef48358f85155a0ce435085bb1fa20b2c1648db712222454225844317f622dc4158a8b05d221220d8c655283a2d8c5668b9f02222bac0138001041e2edc0d88acd004e0444575820f0caa50745c981c716c62e7c95d8d530f9251ca107c33306722ce43f08aac83632ea433a86c703822c1c25582c503e215843878891043625243c38cc2822304447e681110361063623884fd1465044601381110ba233ca088c02702223e14568411186be2e7c5d48675159a1b1c0138aad02222c1c19681f1031a175c4df8ad0831b2dd40738b930b5e0d7c5d48b631be219540e38fdf1cc6160c637849b128e2ff41d2805a82230d7c013818d1f6e32bc088818f986a02920c6c35f07d2063482d820e831b0d7c18b8869186a04462eb8cf2804f2b345a780270a6a2ab40888aeb09760d7c0c68b9f1a3a2ea433a876d031e23bc61386d503ca30cc7db813107d2083e07f8dbc831f04445758acd169e009c29a84bb031a34745568ba90eda2e4c1af818f21060bec5cf867516ea11f401f85ab17d212a42538bb70a5e10e4000865d18be2ef49b2853909a2085c1f487410eea083c258883100ca15c426b8506831f2e7c5d48675169e2dd42d58b631be236bc128820b123106365568b4f17262dd45d486d30eda3cd45db821509ba1f445c24111959a2d3c29a8aad007e2e4c0138b750b560b5c19c811116c637c49d280bb04462ce40c7818d1795088e6f88b6316ea2d3c5c98d9b177a147c28b4111959a14d45568339169e00fc5c9802716ea16ac0888215176200045de8281173e34740e0921d1276250c4a28bdf19be226c45b822305463f3426880e7058a2fdc08782e1078a3ad2140c111042a00041408f351f990a065668535155a009c5ba8b4f160e25a45d441118222079e3e28bbc822304443ec828111e233c40f3906a850314d45568b93169e009c5ba8acd0cd62b345a78535155a00fc5c9802716ea16ac79f91ed08723cf425341e782222b3429a8aad06723a8c0d98c2d0fa6016a088cacd0a6a2ab419c8b4f007e2a244f88a41173e34740e087c5177a41ac3c181111286226445a90410446087c1748f7505021ccc39a8849109a22ac156839d1f5e40f44154111969e009c5ba8acd0a6a2ab45cf8d1d03821f1479f8bbd007e2e4c2d58cdf189225fc6ba84a9094e25dc344873517262d3c2998bbd067200fc5ba85ab151227c452086710fba044408780af016e03944248d5f1056214416481e705c230a436a4977969e2b3429a8aad007e2e4c0138b750b5634746248b9f0f8a3cfc254888719be2ef419c82d70ce219a47e6810f1cae037458383531a022ea402d9473259625da335cbb717d22ea232ecc570eda2ea229ac53515a200047418fcc8a6b009c32e8b0717262d3c5ba85ab159a2d8c6f8866b0002189c29a86e51752195436981f108fa398c06c8a030cfa10e47b08bb08a6b00045de8b75169e14d45c9466b96c62e4c5a78b75176e46748358d9b0f8e2e7c0e38c711751197625d80271d162d8c5ba865d20d6366c37e8c5e8cbb2dd45a78b9300023cd45de85359cf6147e4858c4f04a32ea432a865c8287034c4b6413d827a094208bc11719c5009e013814304a3312c7e6418d8caa071a0a1c027027b312c0d84027804e00043e28214804f12ec29a8acd169e2ab401f8b930b8a2ef40138b07027a0b5c16292c122061b9428f8bbd22062d8c55680bb160e0cb43138b93151227c41b98655170a50741288fd1179606cc0de890b122a06343358ea3119621cc7d085f1176204340a184cb1e4504f601384bb0a6a2d8c5c98b4f155a17145668aeb0caa5074835835f169e23645cf8d1d175204f433a805b074a0692013c5350976009c9c98dae804f12ec1a985350c4e2ef45b18b93169e2ab42e28acd22063cd45cf8d1d13ee4e0c01349f796c62bac32a8ba900e650744fc44bb8976465a29ac53513ee2c2625d919c9527063c19f810e8a6b17345568b4f159a2c1c1968a93162211c45d481f11612287c29a86e526f514d65668ba90da600fc5c985c5176e085429a849109521aa447c81b318b52c26549846508ba17345848ad096232a4c5888ad195a20852588c5cd0b3642640c08dc30af611949478b09a3561eda549c5cd16122a4c84c859b0302370ca204b0d8b9a04fc4964b0995261f6e2e690990b3606043ed4a93959a34745568b4f007e2e4c2e2847115262edc29a84a9252223ba568c7c520d52a4e2388acd1a3a2e7c58385cd15262bac5d48a43156720844a44a93800204fc7e644ab8956) (q (ReplayFast.packedGroup 6 0x179c0b8867b848e1c5228fc6870d05104e742838281370e5c36a4027804e026c65183970daa19ac28f809b19e20e5c3ec82c70c021cc4722867b271a288c33b84130136147c51187310cd633c43ba84d11d0637dc17d824b185a27fc350860715791dd63ec851f058e0e5c678866b0c0219ec9c6873101363a5c24d854f0edb27445bb467b8b9a371c33d87ba8e8b153c4b347318f96009a209c49b0a9e04ee4e48b76804f19ac09d87d90826009c3db86f320d519ae28f809b0276328c1cb866b0e622e7c0138b8516c618343ef872b176e1cde37987b68e63147c04d8ca3072e1f64398466b8a3e026c09d8ca318de0e5c3ec866b0e630b9c36ac7df0d071f2c0bc466b8b422e145b1941d0c1a2e4c6aa8565155a17746d7451f813604ec3e68b9f0a3e33ac5d486550cea104c2bb8d3f0f6d104e09d8cf10fb241ac2ed8aad172619ac013409b827633c43ec809b08261f3401386550bb62e4c55690fd0cd751346168817036619ac59c450788ca4c0a209ccf119460e5c2838b7708261f7c38d88130d062dfa209c50708262bdc04d8b770f5a1f6417385cd0bb636fc9c68a9d102e2ca471d8bed1579141e04d841319e21f64163850705ce181c2e685d70bb62be45b38a9f1682153c191849b185a06cc5c4867d12d2391455f84911935141e67883970276141c65187df0e361a0c39886d48d071b9434187b88e634a8c33e87310f962eaa398c7cb26691c868de8b6e8dab1b5465183970fbe1c6c09d809b0a0e104c67882c70e42092c61681b30d4a1b943e5849b0a92153c5fc85cd22da2dba390c5db0baa37c424d46d599460e5c3ef871b19e21bb46fa8683863a30b40d986a48a0f1f64013852f2205104e09d850701360e5c16384130f06456c3c18cf10fb20d4c6fa92a310262ddc55f86831896173454f8f6d1c1d1a0e5b3854f12ce14463e58b8a8827026c2d084ed11b633c46518c6f072e0b1c16b85111e6a0d4c6fa8b8d137a279451a8b7f158e20cc3038ba306722fe43ef88711f5e17345b7854f082617c498990da8a23026c2768cf119460e5c16391550dca3e4c3dc8e73063a316461681b31d4614445128b2b16ee2afc5c58a9f20f621c412c871b0fbe184475e8f288a2333c461681b31d460b1c62c809b0b4213b465183970fb20b5c1b9881714222ad430f8b3105862a543ef87270b9a21c47d78b270d063ca204dc09b18ae14443db409b8f6e026c288c6e522b5026e09d8cf1072e1f6416382d706e614b401387cd0f761edc18e836b0dca1bac171809b1c1e301440983e0813733c41cb82c70f760c7417180ad1946026c3ef82bf8c0215e204dc71b027614b401387b70dca4a8c6788397058e1eec18e82e3015a30b40d986eb0d7e1f343ec86a908ca15e4319815702ba050402f809b0f96338c28891a101ba0afc0f8913d0d13204c56342bfa5461cfc45f8bff22e2450c4098baa850f2fd40f891f4813733c41cb82c705c6316409d80270f9a13b446382bf078a21bc4f9809b0f0a204c3988a2516ee2e245a08b67157e0a1c4b742bf88420afc80f808100fa5092296c3691c6d092e16b878115620c8c546413b84961ffc67883970d121ff4595813b170e1a846dc86d5157e1bcc7c98e030a591b5619c8321153e3a2c57c46a1836607043358abe82771a243ff87fd16562754512824b118e33c41cb86e51e6a4ecc7018ecb15f22d0454f8b671bda0f5c07383230b6647ac7178c2d10e23ebc0d088c10366337c443866b1fd23ec455f882b007e21dc09d810e8d172ca479a8af68d131fa4881424b8caa092a340ca990d020ce455c4681872e0b1c1718c2d05ae27fc767921084971fa4a21824b1c2a1fa43fe91030a9218345c38ca3072e1f7c38d8cf118de1b9435186a5087206cc2b28db90b420c743e0424b99460e5c3ec868113ba2d645168b7b0e8a1e2c3ef87210e661cd427688c719e20e5c1638e771f7219e43458e8504963c8444e46818fd20b1c33a849b2886152470b467b863a241a32ec333157d13b62768a590a1f205c53644ed89da29842778a81010e022467882c70c4e143c61681b30cd629240e08a710dca3cd49d98ecb1c06294452e8a65148a197407391f90b66359a335cd9f0de60da415e85db0bae418a32ec1b300d601a4033804f00960134a1a90951bee297452481c114e21b947518ecb14f23b2441f8a648c4f29f42c1c81314d915c654487fd14d9143e7418df7148a0ce452444ef901e29b2276cca3072e0b1c27787df0a1e2a043fc880d286a152424d857114e213b45388549093629f44fa806b00d2019c02789a50096013463786e714ba3b242de867f12ce1a0478f8737105625722b8ccf1202a1ec466344ed8a1e2a0465184ef072e1f7c38d8cf10d4a1a8c0d984391b721ec4276450f89de31bc16b941b14d2152453688130a2e205c4198a4514b20dac7c28a5d0d2e3bb453844ef8ab2183453484ef0caa2a02277c60d0ff250d2276cc6f0aca1fe42a49434890b13bc27687de885f091c42c442d885a17c47b384e5085e143c22788df090914d6047903f1e65147e3e685350a3d15be22a8d0f0af514e66b3873e8a6b1f34299c027000214be6fb8fcc8a3f464432a4507a6e2009a26bc7cd224a009c376912489771eb488944b1804e2b3419d8bba895715d42b7896c894f02b492340d58fce) (ReplayFast.packedGroup 6 0x1afc2b88a291a0e253c4439049144913be512803500661afc2b88a291a0e253c4438c4909de281433a829d147200c429c85831d72163c2d7863713fa28841b2876a8b07153c51087cd100e29022b8c29d14721afc01980350dca1bac51a8a15144a16ac29c88ef184e313c35c87a51f1913be14e8a390d7e00cc01a8a291a0e25244a7895119d6312444d84ef146a143c37b8a250a7328542d58e7e8a1f13bc51486bf006600bc50086fd21b23e4419c8a110fc227f2277ca290cea1afc019802f0de21bcc50a8a0121b23e4419c81c1184a3cc214ec29d0b5a289214ec7ad224a28842a786bf006600c401a8fdf0cfa28c43e28a3d101e289210cc25b15b9072643e8d1883371bd47ca417796fe00045c0406b8a3a1e82033cd7116e5013e5958df71719012e0358a8100962a140008a7d00ce013c544406780ce012e0358a8100962924287858314b237dc53e40a7853a0482046c2bd06ce40d2045c97526150226293821680d729b403587c3101e2a12035c06b1511021e15b81ff039101a61db91308097012c540806900d7200c53640699512019c02584ef1501019e3e18a84809f201c536404d8bb63b046bd81770335012e0258a85009a1f0c544404d94da012c5428001100e29f2025c6270a1e29640338069009a01ac025804f1d9202240468a4d014e14e452e86d3010e3e9453a843918962c345228a610caa02ec5348d0514be40c2043c06700d20134035804b009e3b242878a59011a2934053853914ba1b4c47888f9004e226c52a808714a20d4c79a83e306264e3c0f28218810f019c034804d00d6012c0278ec90116021c19094028a73019c034804d00d6012c0278ec9010e02243788f851b9e317c522929f14ca294407381f10a71029e2d08cdd00ce01a4026806b0096013c76485a118ae29440f88a4d058a0c84045808714ba1b4c1108891184e2f7c18380dd014e29942cd87b708e21b94683938e814f16ac536408d8a1e29643ec820d0ae2297402480a70a1e29642b888d9011915c63788c40811b019c034804d00d6012c0278ec9271e19d4363878b14a207c42878a5914ba023409f8a6d14c219542b88a690f9605e4331478b8a1e29643c583eb0ae11e2e0338069009a01ac025804f1d923cd49c7867518be1bc452e8c570b421afc1af820d1f6e32bc0f2808d192604fc0c7408d94ca023423e8c3111dd0cce22a8576843b1b743d942198382022c0438219043a0ccc19d83390dbe29645408a451f0a29723c2c8070a65029e53685b70b8a16ac5308a45014e29923a2cb831c3e2dca39ecf7903d6341c28a84828e632e4c2dc8b628a6714cc56841e186d20af437989391bae08f40d581e08e171e7c15e8ac8804f02dc01391048c230c9457c41a1834228e228fc41d21ba09e2276c67516d1104e0bc87de85ff28e44f48bd683432044508414b92aa231c51c89e917022c0c5d28ebd026a04dc7428c0b0e4e03e205bc14b0a2233c41cb82c7004e052c5c781a1157e0cec17180ad185a06dc47390710fb244544ea8a250f9a1a8427688db118e328c75e851f0fbe1c9c2098e8509360e048e285490a9e155c1e2870d16aa503c79385f5016e18d454f925d0fee173c84282ff0eee332c2cb451f93aa289427688c7058e184430988490e62259c5c441a1804e052c5c7851f170e275451287cd0d421f6488a907109da231c6788ca3072e0b1c37482bd0e160f141f783eb07da47ac43792811f7a04d409b83250a121484616871b0e7a06843ef8e451d7a302a385c7d9004e445483882bd0a3e052c5c386e919e22e3c38587cd0d4213b44aa88c719460e5c16382d70e8a0b8c05687810e361cf43a487df1c8a09e430082e71d7a0d9c1a78a9f25023ebc3c287f70f4238c42a1878788c615f23c2c9d5144a1d643bb877917123ef407c936902be091c6054781857a1ba47ca85210f021de47de8b55249630123a2c2bd0dd20c7419e8423153e065c396470b872e1f6416b8373036636e419d8325067a51949408a9f057a07541f58c7727e226120a5c027101e052c9a241db8dd23e520a5c14b0e160c746518397004e1f3435086070fbe203c3ec911520e20b5c1b987270e521d1493781db084610740aa82750785076e18e82d7057a0aec56481db064206ac1898b028e8b009c3e686a120e20b1c28487770f0a0f143a24785804e27a451c84ed118e47ac437824502661e5a0a5c70b19460e5c01387cd0d42181c3ef871b0a3e203c5cd89e914721f6488a907109da231c16387cb175a1c9c3c285090f0e0f148f5886f048a04cc09a814a8f0f1ddc3a2c7f70cae2dc43a28ba48f0b1aa435286e909722b248d98321067200f45818e3915511c2e013880f268a328c1cb80270f9a1a8430387df19e230b413381b30e36147c4078b9b13d228e43ec911520e213b446d88c70e4e1c2c2a485550aae2d7c3c08ac9036e3a1441391c50e1a17d4122863d0c722f523c0c6e9057a1aac29087a308ca118c2a1477586a20fac92e87f70eee43ea385c2c7004e203c4b38ba48827231c75e870b08251cc62f481710342471228fc7cd004e147c350cb81101e2dda28fc68719460e5c28f86070da9147e3ec802719e233ac1cb8b8f0a3e1a840e18db90f5e308c93c46a199460e5c28f87df0c22184c4ea8a250f9a13b44aa82c710921f2c72286770936))) (q (ReplayFast.packedGroup 6 0x2d3208dc115102e2afc5c38b8b25c22e2208acb2f165a2ad49708b3080630f3c85d82730342025c1ae87ad023e15c4018909b074a06b41c487ad21c61eb488992790f9649f416693dd1ade13dc0f88ec50a820b9c2e981150b36166423880531a0e46cc4a48bff0e3633ac6518ef712f21f7c34887b30ab62d8208ad27d059a1eb488992790f9613dc0f88ec50a82174c06e80f5060e22ec45f88c31dee2ffc4be82af0f6611c45f98d6500a604548d9811b0a0612fa08ac7ad007a508c889403186ba0bc40188063023e025c3d6811503ba06b666490e2822b06b40d58115023e0f3c25d82c100a50fb63d690e285831eb48a490e2855f1e946b48528822b0f3c08f85d30f5a12d42cb901b091600f492e90e280630f3c01884b506ba045402983ed0582065c03282af08390b0602983ed06ba107a096c94103b904562e990bb06ba165c80d93f70b32122c924803d1dde497423682c1098e04541794031879e174c04b835d0f5a04b40cb819500ca12d42ce85970922122c018459d832e01941ae8053055e504225ac11f0975124624884af21421bea096c3cf0ba60d742ce848b096a04b409780f5019e00f403282af0849167608f83cf0ba60d743d6911321c6165ca1180528ae3047c3d691268923174c2ce83c982260bca08fc7c7076e0f3c2e990bb06ba1f0c24883c905e6445c3a685410fce140408f899907f2240c287c1831b2d047e2e98195023e044c25f859909161982248c7c301990f3e1e787c30551031606282f286032d4c31b8b5485530f3c0d082730ae231bc24887cd0a1e012c017809709ee0ea43d682e7177e0d7493c86d119721aec5c182a90602189a35dc04b005e0ea417387ad177e1a84407830127be189e93e80ad074a0bca287c7ad177e025c28745718342124404b87ad12ea2efc287c7b324f21b4427bcacb0957203c55f44918bb2034c6a6909b08be15ea1e7c3cf0f8e12ea1e7c2730f5a03341e78495177e12448898097159a0f243e487c5222e2c845d88cc901522e7a248c7ad177e125404b84bb0792200c55f87c90f8a445c5898b8b199202a45c343cf86ba1eb4069943085532dcc4868b6083430684197827395f208b694088030f862c1a0d0c09728c900d6212827328a100ce0ec84ab0d5100c692e803c805f28b42b881a1143a00d40178a290d8a1b1c50a90f9140100be0d08a1d0ae200d435f8ecb143200cc017803103621ee43db8a15063a16842ea86d313fa28049b8945d14122814162936a806b068450e8571006600d41e7867d0cea28c4514849105521aec3ac87cb14821d7c51a86e51d461e6c3dc87b7045a096446c81b11d961a8c35284f713021c621e7c57103422874019802f244225244a88ceb11360aa451483cf0c4e28042878f9121b20ce45088df313f9189e1e79221055228a44a888c3129e31242b881a1143a1b243df862714291b2618e8357138d189e0d08a1d0ae200bc01a8626879f48841548a29129e31240d08a1d0ae200bc01a8a05079e43e41b18a150c4f327c3dd8a190b423c4a1e7c571140a48841548a29129233ac4a881a1143a28041e78a09069a32743558c9f0ba206cc50c8c2514290f3e0d08a1d0ae231744fe88c3113600cc0178031065a0c1c184821f059a06cc1e742a992a2230c44d81a1143a15c4019802f00620aa4502945d1402189c10f81b30d5628241838309059a0f3e02d8ddd14220f3c3e78a408d5731741a68c9f00e5189e0d08a1d0ae231744fe945d14020c7419f832d0f721eec5088a090dca1352154c9511186253c66f8571055228643138a09138e0c741908df51401189e2b881a1143a06c450a802f00623c049b889fd140202ec2df91528553230c44d857103422874019802f1d96327c37286ed063a28d450089c705520d4c508458f86a20fac79945718ae228e22c1c65720d114e61ad8c6509df1ba40eb83b50e590a766bf86b8834314e4510854f006200d40d0876b0b1e24646378a250c4e0a7451486c10d8a1b1c51a8a15140200046eb90951c0228f45028a190a2e27f214ec5391442153c018803503421dac2c78921118621cc48c8c6f144a189c14e802f0f6e16842778a010d9a1b4c51a8a15263642544fe8a191fa22a4c5028c41142113be3dc831d26e225344e38a04834314e4510803514721e2c3138a390d8628a43648a3509de29043688a010b0628f435587491232068450280270f9e28320d0c1d71dc60d6c0d046ab8b0628f431386c314521b4450086cf142a1b2451a84ef148214e4510829d0d563df450c478ba18a2892355c57f0b4e372c306891918de20dc21c86ab03ae28144088fc7004e28444fe8a0d1f2a0af41f2808d0eee492c4dd458389de1f0c52044ef8a7228842a78033006200d4322858f123a2ffc66d8a3109de28e43fc85828c4f14e4510854f006600c401a8627147a1dac2c7891d17fe1ae433e8a310f9629043fe8a248ed718dc51246278ae228e429c8a210a9e0a740198031006a1f14518867d26ee3f7a2c1c7c5147915c65128803101e29043e18a3c8a7314e43e38a3c8a7314e451c87cd0ff2290229cc7cd148213be5128807146a00043fe8a3c853b00cc01880350d7e0a7451c85711452341c4a7888709de28d43788a150a7228843e68a41144a16ac31f858c8a730a7451c84ef146a1bc450a80350066) (q (ReplayFast.packedGroup 6 0x29d65bb868b25b129a640b8b828d1729b45bb840114d21a2c53a4a6994da2ddc5348adb11b229d63e1934a94d329b43e58a75167e38ec55e8b7b0da607c45348b83064229b43f48b7d0cfa377c05b88bb129239848a186b9078a1d6414b847d0fee1b945b280530cae4f2a534cb770f5a29a253aca6d1c762af43d693b31de206c43758495153a2d946208c5f15b62bdc12582c514ea05dc3e28b7d20422dea53ac2c516a62e0c173891314e30e5c14a4a6d8f5a2e042998b770ffa201c0bb8b8294d305dc403907e94cb020403e80f0911f00045d143bf82b60efc17941f98ab6223c0fc4a61a286441a52fc32d17e929764b190f494b345446e64a5588fa24a2529c6e718192946122824100712936123859c91172a7431b8a9e89a705cc18a4451885613942698450845f00041a680690ea608bc4454a4987ae215a522cdc71f52338a472c05111c9290603b8fcb20b528f661f8ce2878314047cc87da84c717343ed87cf0b36018c1e080fd1b86098a51cc1f11bb6405c02d87cf0a65197e32f8a358bb60d940a14a338f8614ca42bc857178d28c659f8637168128b64de8b490b8a3faa092cd6d0002227c09280449453091c1c14a258cae40e2511c063284d288644b8b8d16824f2454f8b2b157e00fc5294a1d96f2503457d416b873205aa50cc2470f5d28567378ace824b049444f46cd8d9a2b024fdc9650fce270c15d84a08db3285436c89fa942b2b1c3638ba28d9b1b345ca4a1181a60d840eb82f4941328245a04a0d967a1b4c5b54a098da62e224b6c0d30696173c4b64a05969a2e442e185e513de4702259c4b3226525861f989609403351c2be49fd83ca291a4fcc45f1ee51146272845093ef2eb4571832515fd27d63e4911291bf0c5c18a81e511bd27ce1f587f693cf077443e49e58e521c9c24849c9971e2dc487b86370f9a2e024e3d12b181926fe7ac80388c1317e42fa81710c1212ea4d2ce65159249dc581499b8f9e2c7a4ccc973189e25e45ff92510b1526063fe8a9e9043208445d49778ffa14ca4aec7fd170525069d981109273187c2ad48798d9221e2486cad90a9e2b6a3afc75f2549241e7068b5891f3201c5b344ed89da2daa46fc3c510b1234e56c8ad510ee2a3a468c21f0442225612f88268cdb07c401f832d121e22544a5821f04421d8c12f866c913b167424848778da621da44ccb9900022e720e2c449184a1a4413381c4910314a4248487788fa07c407385b3065a37ac7ef89210f4e3fba437cb73169a2aac4b48ae8815f12ec057861e90b332c482c4855958e1fec5654851a8922b2a184c0e7065a0c2217fcedb0ffe458a025c04b05fd052e025814a82d7012c440402f805e012c0b540e1805e012c0704227805e012c113484d805e012c6054039809600bc01c4791805e012c3c84191805e012c0c84849809647ea423c02f009640ca220c04b005e1102419c04b005e3c9a229c02f0096114a336c02f009619b2202c04b005e1012418c02f00963fc2012c04b0049128e017804b0945071602581c4905f012ca09482d80963a4a002c02f00091ce60258738905700bc469462180961882413c02f221501be025802f00dd1ade025802f0d6d1fe602591e08f63012c01790d48f5f00bc0258e848f4300bc8034797809600bc6c64163805e012c0b14171805e05c23c9c04b005e3b32010c02f00960082085c02f0096042a02cc04b005e016200dc04b005e006a3c5c04b1a9d1dae0178ed08e5b012c7b24719809600bc79446fb805e012c7a7443f805e012c21f46c9805e20b235dc02f104d1a66025802f1d51189e017804b1d5d187e017882a8b3b00bc5f24571805e012c5ea455b805e012c42a4529809600bc4284503809620ba25fc04b1099014602580508977012c42444b58096211a248c04b1abd11b60258d44880f00bc0258d3087eb012c5ec40b381ce02ca1e7cb2b11a22c9a135c26b16090e96299826b80022c044038af883972b245cd8ba525c22eb20d6c7931739017618b805d062506765c18b9d169a2aac5b08549239a16fc6db411982324a1408c800d801a323208fd31f16810466017804b191a2c243e681d1039606cc0ce87cf0f961f0c02d811905820b3408f8b3717062b2c4f68b9d25f62ebc0d683c70d8e07c419388bb117e1e4c4638cab04d61da43b3821b080e0e041bf8137026604d43848bd508821a6208fc02f0096323458487cf00b6046416082cd0f8645ec0e887cb1d2e1f340e581b3033a05e408d893b17f6309c5ef898b280a493440b89c11652187c55a887d0fbe1b1c0f8854f133605c41c4839b07321ae459390951fc6212423884e10fb50466025802f191a2c243e1917b0f9e016c3e587cd035607440e581b3033a30cc1a68093193a1bc408c80ff0b9a0b9c7cf811f262a046c1d2894307220e6464289c1165219b4591411f823e3e7a08ccb090f9a176c08c82e71f3e0bcc1c483a5023f047c8e691ce874b05e45e9811a81ff30cc7db83f501fd0b0657c8aef103a205c580800116090abe40b8ab484e72bdc57d8af91562198c57841ad835a32320eed1d5163906b649d8bdf0356072c58481ad0f864bec619834d06263a2c1fa8c9f01fd06b658481d103961f0c08f41a18f721eec2e886fc823f2c243e68943190a24ec5ef82e71f3e45ec5c18b91173a4bec34b80930de2) (ReplayFast.packedGroup 6 0x1f3c02d83eb0a4a0b341e287cb0f9a04ec31b8b8b0a9e2e2433e896710fa24644a4890b01ae28c40a38f85212a1bc4180851b21ce310460288fe828f19f43e68b8d178e2afc70086f71882254a06bc7cb17161f3409d854f08fa2a1c41f8deb137a37dc55f40d18fb218d44e49071281e44548898087101e1f345bb80d1111618d43ba92810f9a2ddc2a7925d010e49e40ae80d7064a0cbc56e9465055214e415e8b411cfa080423e8675007a1ddc3fb83e524fa0b340ab812ba812252417e8d0681af18d492e815d24f21dd494087cd16ee190c323854f13aa1ecc4bc8bff028e389c06b812b1716266416882cf26121e2a0a3c3c507ca051c166927c84030fbc925415da4f21b440ae84f71ff200f415e924a82bb49e435f93ed0da2339c15e84f6828f25d44b9867f17be20b2095c6350eea4a0492e87f701ae49e43ac8777093600f445d8949032a261427b832f09bd03462a7880f0fb2034494083eb13e61f3c71380d70eb249f493c8b8b02562b7491480b7246a0cf41cb89db12ea22b417182e109ee4c2c0d982bd069e2e1c28f87808257040c63e8a4709ee07943688345196a1eca068c0d1059a1f3c93e40d181ce0cc406880d7078a2fdc46088c3110e25f42c587b30d5a2e2206bce27260a49e2068c0e70662126ca0488bb12ea0c1c3d986b124f1031e06392490255030606880d6810f021c3d680cd21c5021e3c180870f5a057450582010b5a27542da8103178a125c5e08bbf0b4208ec0a381c922f2084c13a874b0e822e1c0608b8a84eb0724282871b0c020cec02f80d104ea2c4c1cb87df131222c417089ff03662e1c23186e70d4d09d67b587d30ead084e3d68bbf0476051c0e4815d040216b413a9228839318ac4b2414782ba08042d6814724521f243d68274828f08ec3c180870f5a057450582010b5a27542da8103178a125c5e08bbf0b420a340a38b8b039245e406090d7170d030633b854b1276251443e88b70aa603020e4c62516ee153c2bd843908c62e1c36e81c10cee07220a3c7c5010e1eb40ae8a0b040216b45df8bc5042645e2060c1c10dba0cec17282e1028e0e7c1ce80c110c2218c3d088a91086140c02087331f1633ec34942138676435c5c3821313fe1f4c58942138f5a22b48898b890f9a19d4109428d84761eb40ae8a0b010e0cec10085ad0b6a2efc5e280ad01a24f645c381c105ca22cc4568bfb051a2e2c3e2828e851b021c36e87ad02ba282c10085ad177e487433b91790c4a084a11dc7ad02ba08042d6823b24521f2413a423b810e1eb40ae8a0b040216b45e28bbf0b6a08ec06893d9170e0704056833b0b420b944598bfb17120a3479d428f8f96444a146c4390aed09d63e7911284771eb45df85a10af1084e43e854f16ed055e2a7849a81af0d9c3164087840216b42d087ad177e2afc043857701ae08042d685a1178a1eb45df8abf010e16d422f806501a215e206bc2010b5a2afc06b9179178a1eb42da81570f5a0fb415c91a322260d9c0b08ce704ea3fe420e4157957e1eb4a1b40d78f5a021c646922f019b1f0c27a40878f5a16d404383671919021e3d685b5178a010c5df85a102ae021c4e1806508be13f4a1b84c6810f0acc2d08bc50f5a2efc2da815702ba282c10085ad056e021c5c68b8927ea035c3779125170e2ddc51186750a9e0ee40668af9058a084c43d84810ec22ffc68640cd87720adc63b80cc84272e2433a89d5058a0c943d5887b11862ffc3e2841d145e0f146f7882c81af010c146808101ae0482043c2010b5a0acc5e287ad0b6a1bd49878b87008608ec13b81b3011a079415b85a1177e055c0ae8a0b171219d4361828f22f2288c109843908aa15d434a8087025624ec57c861101ba4802109cb89170e3eb42388d07129233ac61187d104250a3e3e187c5051e0cda159c7ad040216b45958811100a45e211dc6f5057208f20abc0d102ae38a20aec2010b5a1eb42da8bbf178a16840ae8abf00860d8404b823b247905763d68bbf0b6a2f14106815d0f5a16d45e28031191909be021836104773d14159420196ce0ea43e1880316e905762d08ca51f82050c0698fe122ea274c2bd815d039a117c032408786aa04ac7ff808722c907fe021835501ae00f4100823b00ca117c26384fd0aed03ce0798a1281af010c1aa853b00ca29dc22a823b03fe459406b423b847209bc11d453b88be14ec263476da5761bf4739413b94da29a409d868b96ee00045c189d10eda2b6c53a8abd14fa2a7419c8001170629b44ae87e90d162de43e58ddf16fa27fc634921c94fb312c3458b791f0a2cfc7418b53089200041738a75157a1db456d81c112ba2ddc5b28e6b20191db60008b8314da1a2c5bc8b7b0eda31043788b3f14fa2a747418c5d16a60b9c5b28e8d0f96002a53eca6d0eda31043788b3f16f629d455e810314fa2d942a8902d10ee2bda53eca6d0eda31043788b3f0d162de40008b8312ba04fc3e58b5305ce2df48f984491b12250c5fd8c8513163bcc3ef80ad071246b23b6c0010ed9257653a8abd0d162de43638b7a82ef14cc4ae87ad100e05da53cc8090a652106420855a948b29147244a7596ee29e453a8b7e94f300046fb876d8eda2e0a53ac8070a6604ec534c7c31705296e3e582969467201c519404d94b61754a1e8049009a13fa345cb770d162ca453a800114d1)))) (q (q (ReplayFast.packedGroup 6 0x4aec0d0815783a61f2c1f58156829f01e4378917a828f06ac102407997221f3409d8b4d042a01e44f78b730a9e16ac3e587cf00b6053c56581ad0d7e1b945ce93d5174e47045e78921110e07940f8887304222c145748c9d148e30cc59b80dd028e2aac2ed826c835b1f3c02d87cb175e2e445a6807916e616ac3e6813b0a9e27bc0d6809315d20b1c5d391471ff906b60a78acb0f9e016c3e58baf169a01e45b987cd02762c14166883f174d053e3e7805b0f9a04ec03c8b730a9e27bc10a86f318e63e4c3dc8b37160a0db43c64147807e2a4a03cc21500f21de40298777007a1d6413887cf0fe6016c0a386bf0de61b940d68f0101f6306c657814e828f016c10a8271174e01e43b98baf0cfa2cdc5a687cd028e04ea03cc21504e22e9c59b8b4d0f9a04ec3e587cf175e016c33e8079028f3b2ca0587b70f720b9c5b085a10baa2aac4b581af1596051c7c991cd0ada4ad20d7c31d007e2f2c05d8ae9069a0a9c5824079842a09c45d387cb175e19f43e787cd0d7e1bcc37281af0fea01e41fb8f0104c60b9c0a7819d03661aaa131cc9f061a306a0d7c2150de62b2c37286bf04e22e9c3e58baf0cfa1f3c02d8b37169a1fdc02981af160a516413141af973a2b2c78082b315d2053c8c489ab193e06bc4598439217d0ace780834d195e327c7aa80a484c7196431a82150dca2e743798acb04e22e9c3e58baf0cfa1f3c02d8b37169a2e443e68b0525f60f1c19381f124b622fc4608a6b195624dc5748c5d1556098c2e2803f05ce10246724079842a1b945ce86f3159609c45d387cb175e19f43e7805b166e2d343fa8961160a4bec92d8a6b08e22ba42cb859f00f231743da80fd251e36f2138cba7042a312c13885cd1d962c344db8c5707822912138c7cb175e19f410a8c4b15561f3c5c887cd02760b9c5b0854904e23cd446c8a1b15d109c63e6813b16c215241738b4d042a37dc56586d30f962ebc33e8b9118962aac2e287cf00b62e740ce814f03661aac9b38b04842b2d345c887cd027609c455582150b8a2e745d3917b05661f2c8ac82b705ce2d842a48d34856f327c76583690df90ace1388215173a2e9c33a8bb5169a1b5c55587cd027627bc5b9854f0553296c725428f8f3a2dca138c7cd027609c459b8e8316c215245a68b910b6e312c4f791c1123a2ffc3e5918c842b085487542719ac22e4210acaab176a051c5658b4d17221f3409d821515d231043e7835f19e62e9c02d84dd16e61f2c64f84d5175e2d84582854922fd08565c88b4d155617140a38acb007e2ed43708b350f9a04ec16b8ba709ba2dcc3e58baf042a3b2c64f899306a610e45828edd0ca62f1a10acacb06720b5c5c887cd02760b9c5b085491fa202ec10a891517960fac1a98873030a0434211841f01ba09c44d48318828f1bb414793791556051c5b087cd1c762cdc5c8813b28ba2ba47e88915116e43ac7c987cf160a016c1c58a66851f1f3409d814716c215245a68b910b6e0b9c71d8b3713de470448c8c6f103a2ed46eb932f223d051e3e6813b051e2dcc2a789ef17222d343768ca71556171471d8b3723822484461937128ba2c140a391a6851f1bb4765428d954e2e345b78b0115ca1e7405b891884eb1d24964423b80ca426c0ad82f284270e4414a41ef816a02f444e4147878e0a5208dc52913c9034631f86370a661f3409d40138fb2034400983cf22b63f3440b88150f961f343e78b7716ce2e2c02d854f0722368433e81470d7e1bc437986e51682012455f8e7d02f216146978301096e4c541138ceb19463bdc08d8dc11aee1f7c16a843d0c2600820a3c8170fb23f348ad87cb1716368433e87cd16ee153c02d88150f720c740a38add2452009c3d588bb116e05747c98e73157e4c54515909516822824113415da80a0db46b94147902e1f647e687cb171619f43e68b770a9e25340498abf054e0b02009c0d10fb2004c731906b0a661ff40a38c411fce2d9c5c486551c0642546fb8c5f153e2d0442889690a49051e06880130a661ff45b3864f0c9a1fac3f691010fb241ac73186bf0de21bcc3728b890caa2d044288efd1d0611f44a78951153e312446185b3094607bc18480d78fa21342009c0d10fb218d43e687cf0f9604ec02d80d716da2d9c390938d0cce2dac33e8df71576051c3fb875902ba1bc4372878f167a39f4009866316a2134416690130bd651841c4835f083905763e58b6d16d619f402d87cd0276310462f87b915b2394457a831d06d6009c1cb8a9b129217ac67b8cc30e3605e45a88f7d1419051e06880d70e4237dc3e7805b078a0fac0a38c410f722b6418e80271de9051e06b80d10e422dac6fb8abb07d62bd40f887cf19a20f143e58b6d0cfa1f3409d8b670c7218f433389cd00b61bc43728b3d1cfa004c3318b511d062a6c196803f14be48c467288bb117e15542ab85ed088e33ac4638cab17fe169402c40d781a218d406b87f70f961f3409d86371716153c3e7805b1712051c51881570a4a0b340ae8c410f721edc56e831d06d6175c1cb888b0602146c489415d8dee1bc455f917f1719055e95d835318be3e042a88313062a1dfc47941478f961f3409d8637171619f42a7840108fa051c2928c5706a6317c2d08313062a1afc0f280dd1fbd051e23e813b0a9e18dc1668147009e20e455f414788fa1b2c6ca40d781a2) (q (ReplayFast.packedGroup 6 0x2be2049c7d90f06024c3808abe81272a7c5a0803f0dc208342ac82b113aa1e0c5c486550a362ddc2a4881516560d4c88087bb18be1f2c1f584d5052e2e2c56e8c0501261c7c19c8bcb131206147c487de812738ec55f81b11682312c54f8559056218342a4890f0cda159c57c8c05193a1354049420b85622a5c54c8aa108b22a7c0e2c60325b906b654c8aa10cea0c7a0d1caff15222bc46938afc830f2b645b68b6f15ea2aec5b5824b149105de608887d0e221c4c169814f899e132c120889c80f31aec37d87ee80eb15241d740678e3a3e5c6ce893b0a9e15542ab8c27182234347bc80f900f100260048067035a1bc45de807515d231048c3407582ee2d840a7939f16e619540048b9127a20b9c536854900ea2e745d3867500ce06b45de82d7030e2b2c8c486c71b6e110c0d181af9f0a461a0d1cb9116c227b4555830b01764d844858917184e313c2408f190809061e0a78b7302ee19541738b9116c20024536854900ea2e745d3867500ce2ef47e68e0115560c2c41a936112162c141638c4f163e29bc06e93b0829f053c03385d102ee19541738b9116c20024536854900ea2e745d38675035a1bc47e68df30f822aac1a9818726c1053e03385d115d233cc0a7419d8cea3262008c67503e230ac162849b0021061e1628b0480cf068c0c38f01035e01d40bb8b61169a2e740048bbd16e6019c0e2418782ee2d8400481af14da15240d18075239a2d345ce8bbd13da2aac02385bf033a2ba41c792e9017615a44858911122a309c5fd883b174e09c49bf86750d8a1e2416482cb0366070c16e82d9163e082c0f28d031a0e1ad45da84770ee2078435d8453166e22940c383d10556102a105c35704724234379917a833b068c1a68b4d02ee2d8455585bf001206bc536854900ea47345ce8bbd174e19d4362820b129209b40ce916903ca340c6eb8bb4833b06bc5a68177174e01d45ce86c50cea0672136c1af169a05dc5d381a300ea2e74362834d0cea01cc0cec1b305ce0672130cb6117220b9c34b41af82ee19520d1c1770caa068c0d780090baa44340bb8b7300ea2e745a68b61038b0b9c49e8ba6835f05dc32a8b9100ea2e745a6817716c22c140d78acb155619bc57486df034616848e68009177a29b47e682e706be1a5c4888bfb11ea3b7459a8ba726fe138c0d984a5163d068e5a6817716c2068c2db8b9083472c140d18acb038a2ba4636905f22f507160bb8b6100121954536854900ea2e745d38b4d058a0b9c96e41a382ee2d84004865514da152403a8b9d174e19d40e28bbd160a473410681f119062ba4130832103450716582807502ee2d848e68b4d173a002455585bf04da2cdc4d98329174e195433a86c514da15240e282d1054e00fc0f888cd056e062c010860b0aca34d448884eb24d10ade4e7847711de309c7a042a780ea05dc5b091cd160a2aac5a685bf054e2ba41368acb18da45ea0e2c07502ee2d848e68b4d0b7e0a9c004865514da15245ce8ba70d8a19d41948bbd13da09c424d92dd10fa02e445d860b1276405c52f81f503890a9e0bb82a716c109b682f826c854f02ec1628271801205dc5b08075173a2e9c32a867514da15247ce426d969a01d45ce817716c233cc565866f15d105de0bb9095035905de03a8b4d04e205dc004826d148a3f34147c5cd161a0f043db427184da2c1403a8b9d174e19d40bb8aab16e606bc565877b10ed09b65c88009177a09b42d08c57230d09b65d38009035a05dc5558075173a2ef44f68fcd1f26315c62f909506a62b2c2e686bf169a451c5b9910d007e1e4c43588ef1aea100c136891d17fe488c68381e503d60174070884915d230cc098c1311b7909b60048bbd13da2b2c5b9817715562e9c03a8b9d0b0e1d142c6855301ba039418a846d078a21643e88eda84c7175c7fa42158cea2acc6614177a7823a2c0bb41d38a4e0c5c0c18a7282ef3a0c46a85db001205dc0808365086905de59b8acb160a2e9c0f88009177a01d45ce8ae90df231543788a6b16990276162882117e901d60a78075013a00245d3817720d63cd46fb8c41160a2b2c3dc836b10dd05de004913680eb06b43728b9100122ef403a85d51d42460a03ac09d169a06bc5658ba70da600240d686e517222aac0a78f3518822c147658ae903e22d8432a82e7058a01d40bb854903664d84751867d175d06be0d680090a5d06b65da8b910012201c5de41698c961fba04ec1b10dd6027462f814e813b00245de809d26ba461204ecb0516e60024555814f172244340b485d70caa2d8404e8fed15d22364835416999ba14b44a0414f80123f3204ec6011ec60b9a03cc6bb11d100260a7809d159625345748079276a2d845c887cd05ce04eca058e011556355448a88730b7602ec3dc90f91f020c741b48008813b053c03c87cd013a2c140498ba70f6e39cc2e885d715560b9c92f890b0f9e1f2c4f1409d974e1f3409d814f281601e45c889ed03e21edc3dc85a10ba2175c2ee831d13de2dcc1738b6115563fb43ce80e715d224644908c8b188231bc46d88c3126a2cdc4b585950aca3e842f88309060e19cc04e816908560f2c167850b1271053e03c8b910f9a04ec37586f70de22e9c5ce8acb176a053c58287cb175e2f1c4a4894f19d6221c7cb8ae922f622341af8aab03420a3a0a7c0790de21bdc375814f06a6) (ReplayFast.packedGroup 6 0x13400981390f9a04ec2a480930ab22a445518a8f058a084c11c8aa1041619d437b849b1232205c639932c8473084c71d931484272a6c551804d0ab2439c00981390126185c109867d0f962a92109c7cd027615245488aa3135a2a3c546824b00b207c4162931309361eac441887d1b764ad448c8927121611f432085f11e3e403c3e584e5000a20cc552885d048608fc01c4059858a4c4c33a8cb30382126c43d87ab10fa4ad42408893123225245fd88b71216112c3208c6b201e01620f0c6971581013611c834d03c20c7409c804d042615642ef81570b421f3404987d90f9e205c161423982720134109855903c2177c0ab87b90de2456a109c1e102720d642ee827104720e241098b2307d6107c08e8c94854f204c04942398126204c0f085dd04e227140268b3d168a040c2d0801302721f3409d85490126185c2ac87d904721f3c5a1805b0cea0adc48c8f6708fe1b544c489831fb2220c465846101320b1c7ac882b268d09c60f085dd0b42013400981390126185c2ac8271054e204c11c924f12320ade65186d4854f09c409c8093054e0ace409806c854f0e241ac87830f9e016c1cb839104722cb456f83eb1a260f2420f4271809a004c09c87cd0276152404986170d0e1a5c485890f119626242f987cf00b61b541bb887d04b31f2c74b41579f02055a11cc3591dda01b20f0c23918ae04e43e78139193a1f3404985590fb23e4c3db8e89074e1bc40c2404d82721f340498f01009a315c12c8f930f6e1f3c3788c9d03c10966026823998ae456a026c5d11e02013409c823904b2317c1f586fd045634a407d822918ee4d8c6c74259a2b608e609c87cf0ba23c043e680931f2608e432b86590b221fd43288caf03c108e609c8f930f9e1744780804d0f9a024c11c925d07e60acc0f04239809a174409c8f930f9e3c043e680930ab2062c3bb89f303c20d3435581471866046608c80a483c315643ec83a70309062e4b0803d074203ec102859f002e123a026c18b189601320c5c18b03c21bac38241e18342062c04981e11c7606ba0f0c0930342062c09c87cd07e206bc62f87cf18ae13544098ae507c20ce456341af90262cca0d0c8170125062e09c87cd012615643ec94550dca3cd46e787b91e020c743e78185902e0dba09cc97701271f6409c906b030a04e43ec87010f9a04ec2a4818b012606143758139171a1f2c10c881518be2caa0c5c1390fb2024c0c286eb188245ea0c2c139012615643ec81850dee4b3c0c581a115f245ec1a68d13148e1db40c741a18316156404981850caa04ec2a48b87171219d409c87d9259e1bdc0f08cf306be1f3c0d0888d0b42348c02d801326b1062e2ac8093030a195409d8549170e2e2433a851b02721f6496786f7157e1afc5c6872b15ba062c3878af8830b04e45c68b870e56024c2ac8655171204ec28d86750d8215240d78af903c2310456e870f030a2afc7009343153e3f1c69141e18272456a0d7c1390e09062e09c8b8d0e56024c56e818b035e262453887de835f2b7449f8c8f26de2afa0c5c54902722e3404987d916ce06147e38a9f0bba24020c2c6750e56242c488890f10fa2fec4c48cc505ba1f7a09cc0931b9e062c5c985590caa146c09d801316ce024c37887b726361ee42d08a9f030a0c745958139069a1f3c56e9229103104e654f8b670ab2195409d8f0713aa2be45f780e7258e4d246eb891912422afc89e8c6f11b6230c18493df106e17c42f98307079a02c405c842b059e21e409c41859e0e06120c5c5590caa146c783801301261bc40c59181030b310462f818483171f640d740938316024c1b582591dda024c0c582590472078212cc25916822e1c2ac86551712146c15342598126312c0c541e1a39214ca049c55904b209c45c681e115ba062c2ac85490c1a1fec5c98cf30f9e177c02d87cb17160adc0498b8915f245fc71d8abe856f2a0c63d922684e3062c0f08add0ab20ac454f8b4113aa1e0c46c8df7170e2f6c67c865517122afc09d851b0cea00fc2a492271b6e34d44858911036606e439988f51bba14344e7805b105624120f0c55904e2078432a868a83c30adc299818b04e22a7c05d855905622d042a4903103c2242c48a8f351c76309c45b8af9209a06cc7519384856f062c1388a9f0176156415887cd0276152481881e1122a3cd445b8af911f60a52138ca9f0176156415891030f9a04ec28d9031122a243c45b8989052a2e343ec8397058e1f7c7b6872b157e1c045c342598caa04ea0f0c047153e2d040f0846a831715643ec8b2b03162b7412c8a9f056209c47e642ab97b615a2138c3350f9a04ec136ccf7052909660c58271171a2b74595855926a6096415586e5265e19747398b8904da2afc57c8921058a230c51c42ab8ab2062c56e8271171a4d4c12c87cd0a362d045c382a7171109662ea934109fe1f3c02d94050cd622ea0c5c18b1656156432a851b21d22e34372935328aa375c4db87cf00b650141c888bb1946212c12c418b9656156432a8b890276146c8748b41170e0a9c5c685490d8a15645ed89d51bae2afc62e8a9f0562489c01f833f1a6a24440c587330e6a23d40288908854f2d9c009893c84e32054595426d80264f8211cd35d16820dac08185590f9a312c3dc8ea7092a2d9c00986e5171235244de891d17fe2a1c2884185838e))) (q (q (ReplayFast.packedGroup 6 0x38c0c4816f1946236c3ef85f50736132c25d40e993d22b9c1cb87df1312260c44188c50aaa155c1c091eb026a091c42640bf8f9a2e045b8854f191a0fac4e483e5163a0774581926f0a120f145c789e916be064c5df849b0f5622144418dbb256a246444486990852162432080b71eb2101c07480bf10c2218c294859d0a0607cc132885c817f32341f58b0316e22efc3e68b810a9e27241f281dd163a126c48c858901d22e3c44288891eb2321407783c513d2064c4418699128e1fa420081b1017e26741cb881e83632efc0c98b5f17022dc42a789c9171e27a424d88851106251c48c8c8511121a642c480ef016e3d640748503072602fa0d6c245110106863e68b8116e2153c64683eb1392103c1f281dd163a49bc3bb81a112c61d3489d41a187122e041e289e91772397c4418698830b1eac441890b114204a209cce99175904a62a4838106fe1a640998135026e090412282470c72199c21f410596be15244b340bd868a3b8205cc40100024a1205bc4cb0c1617c205ac3671c6502c63ae80011d1e1fa440185fa8133172c7954093800a2c948ad9095009b1f647e68005164a01342e68b2716462cbc59587cd0276412448c80b7052901368ad802f156a4d4c4db87bb165a0c740e087cb022a251445b89ff052900be39b915a803b21dc5ca4015802a492200dc2c5174601b45538b99158e070433a8ca9209900163ec8005003600bc00e85d12049007600d804d054e2c045d1802f000a04e43e6813b0a92024c0fd8ac71a4207c400e805b059a1f2c14b8bab0cfa3c748a14093854e006c5a4809300da2a9c2dd8ba302721f3409d85490c2e2e643418d3480b304cc05f86c910c501064208040805f006c002804d0272024c3ec8013003a204c02d87cd027615242ac8ba316de2c040368aa7278a168c4a38c4119e619d42ef86eb173100763e78138803704e43e780050272006c6e780130de231042ac931b21ce01343e6813b0a92024c02d87cb102e2c9c5778a9516623e8c4a3401b800a156400e801b136e1b94094401b8ab20074753804d002604e40028dd70f9a04ec0498cf9005e016474b817904e60a540bc85490c2e345c1668dbb262621f4442847d1276242c443888916862adc90f88ff01323d6400d40598f9604e2017c139000a375c67c8559003a3a9c3e680930c2e2e545a286650f962e8200ec1390f96001409c8c5d147e1f3c02d8dd70f0601343e6813b0a92024c30b8559003a33e474b817904e60b34017888310fa06b477b89891216224445d8949102e1f7c2b3839900b2078455b4059859a07c41968a5f19861ae418383d307aa14540828827044100be5ca8ac30cc62d1200ec005012623646cc86e5000a236409c8c5d147e1f3c02d8dd7009a1f3409d85490126185c02c82cd003a06cc35384390aca4ad4485867d005d007644b854901360abc00e928281370b34449889112ce00be5ef9266803b1b4c0f8821f007e4c52002c04d02721f3409d85490126185c002802f003a2b3c570809b136e1b943e78dcf0f7216842ea8e510f962b5418e8a8f15c619f44b392b5112610e47ed8e3b155e07c401f86d320961a9a04dc01d1fee024a00ec02f027202e471d804d000a312c12581b1012615649be87cb01621f3409d85490c2e1eb404d87cf003a016c1cb8cf70efa1dbc34e8685152202f405a867d246a20e495a8983115a11dc2428718817300bc002804d02721f3404985590fb2456c4db87cf1b9e17541348184816336840178005009a04e43e6813b012615646258e3b03624df411c8aa280b30134160402f805e013409c825900b2026e3e78dc880b304e43e6813b0a92024c30b888313121f3c04d805a805f001402681390f9a04ec2a480930c2e2b8456f881315ca1f3c6e78e5115aa16dc96e40058126204c0178005009a04e43e6813b0a92024c30b806d0342016457a8b6915b213b459382c510fa3e144858697167901660d0800500da00bc026801302721f3409d85490126185c2d180b100b202e4824893d12324e744b387cb0c3902e62a4861715fa2e541628449256a1f2c6b7405980b22d147c28b2e80b3168c3e6813b0a9202e47008f85156a2cb457789c100b102e63e6813b0a922d0c57889c5164602e46fb8ab68173168c02cc32100b102c65708adf263624f456a402f800a024c01782a700da1b9497c9310805f0014049802f102601b437292f91b4100be01780930b460014026801302721f3409d8617016211f450188170872204c997806d0dca47b497c8b3125a21ef455a40b181260a9c036931b0dca4be4941402f800a024c6d8836b1dda0aca002c04d002604e43e6813b0a92024c30b855921ce082c1098acf15c226d456c8817258e039c9998919124231bc46d88c30ace15942f880b10856139401786871c762abc43b832d03e200141678306805f04e43e6813b0126185c0098549041601341098acf15b24b1c48c88db0be215648738c6f0aca13942b380b9016233ac40b9333136a2b843ec8e7915be126c4a38813059e455c0178df715162aba109c20b0ab2439c02681390f9a04ec1098239849609b2109c1390f9a04ec10580931fa2242c62780130ab2013440b932d1c76084c50e8b68842704e43e6813b0416024c7e8890b189e004c2ac804d0c2e152487391e70fd219d467e93608417) (ReplayFast.packedGroup 6 0x93474b8269017e0dcc64f8dcf063a0b045988b2f01262ad494b8ad31b5607c462e894912a22a546758955113600fc34988ed0e2608840dc827f055a15cc12442c184de373c07e8269054f312c0704271801200145fc426f8f92093e3e7906a849b09346b68009049e37dc3e79352849f09342e6905f049a35b48bd424d849e38145928b550f9e202c29940fd81fa093400087cf04c90936126824f800a09ba126c0fd17f209ba0fdc009000a462a0e7c00902fb001497540fd8b9a03f400b845d1e4a287c0be8a351ab23acc37281cf0f920a9a0e7c06304f6197a0bec5cd01fa11742bd82690f9e1f540be906f0a4619820bec0fd08ba173450f857b1a1e1f543e48f25002e1f4c03e83fb03f6306c0be81ce83f701f43ea8a1f0f9215ec3e9826914f6073e3198a2304f6093c35482ef070d03f613482712766073c0fd8101041203f403f8181091e4262104c5cd1049073e13893b30b9a09a40e7892d19c628f407e41cf84e20b040e7824d0faa4ecc3e785cd04d23564104808100fa123c330859685830b043e793b30b9a0194232813d12590b0613882690f9e4ecc2e68a1f19c628f409e80fc84e3173416091d30af209c431580090f9e45cc76542718582474c1388065075a0b048e982c301ba0b3c76586bf0dca1f243e78c9f063a09a429980090fa602fc7eb8d2d10aa1fec0f88d8324250b3e2e68d6d285d0b0e16091d30b9a15ec34d8eca8583173460d859b0a4e4ecc24742b381ce09ca0d7c1af16550abe2e682710af611a421987da854f002431987cd22050a563fe800884f7141442242738a9e0ec42c442718b9a5102134c7cf04d209be3e4800884d7002400086d90d9a2262134c26b06a609a4776910284db05cc0cc426984d609a417d91030fa61342135c7d9230e14ca134c7cf0f92099600480051c2d088e1118b5c8497153c516424380b62c72120c533177508fe26784cb1139032e4e180ca84730ae413d4213862e30d4434420b8b963daa0ffc48b007907ce165861e83c325cc5ef84c91a95076e35d87b082772ddc09d8b8110061a845348b8483974d9402941b1868e0c4a065c3330195068e4cc87b283430af41ad841c830b0d1c10b841b09b605cc03e8147063103ce04b85d904de48f2060c5d9018207fc0ca80f282ef280417940cb8aee15e422f80cb00c905be24d82d502ed04e605f8b030f864a02087c71b12e1033e05f9281160502fe0b78b05017e033c5838af90272204c58087cb098903861478a44817f02fc58380cf82de122458240bf8272033c05f804501c22bc437585d708c6425426140e182de2c1457c87cd15ee181c34381390ab22bf405f8ab1019e2a444dc803f0da617140c286e50f723b2c18e8af51e2e149423e90491232247446d88f50be225fc7ab84510da600fc23e85c52092247447a84a912fe24844398bff0cfa036414481eb099e0384338810e830b4394582416f8f860e920a5c001113d04e60a58af3000a1f0c58240bf95f204e458282c11bee02fa09cc1391ada05bc3e38f1682df04e46b68525058204e46b68af500022c0406783690f8a098c0d1413985822bcc0678a91000a2be42dd86551b8a2c140008af70a922bf41b48e3b0f722bec37b813915e234d43e5936c82731bcca168b00819f033c74182c0819f2bcc0028b0500022be458080cf02722bec3dd85dd0baa2bc42928af51b162bf20a5cb0715e600141354139819e261c5788af3000a2c1400087bb0f721f142ea86bf15fa2bfc14b852515ea03be33e9138819f0dac16040bf90262c0201dc7cd170232345c789e9078a49bc1f283eb0a122c740ee87c30f962ee45d68e5f017e00ec1c480cf17364f1c3ef8983131a2314465838106fe04cc09a81370482091412385290ae200e43138491088217c433484f2819f02fc3e190e30f962eb401d81a1191a10341c487cd1772397c5c785450fe60f941f581dd16062c749378509078a2e042008ba501de28940678b4b155204a456484ef0dd23e5438d80e8825307c43698a5f065a00fc45d88bf118e32ac5ff838106fe088486881350482209a077c9e916be15243d58885110622846428128819f173c0a18d65274e0f0c28e874b021102fe3e5813880772e943e58bad0f86438c5dc87f30f9a32341f28b1d07d60774581926f0a120fbc1e2803b019e4f1c3ee8729017e2aa40ed8ac914be22ec463838106fe091c0a540bf8f862ee406787dd0f964f1c64683c507de49bc28483e5163a0fac58181dd21c600ec3e68e5f175a1fcc5c08b8f13d202fc5738027123225240778b5f21ae2d2c8248b710b9e3594238851d1e821c2a077c549246a061205fc7c30f96033c9e38bad0fea2e3c2a287f3191a49bc1ae8d4d05e202fc0ec81d1222e031424690ac819f32341f58b030f9a1f0c5dc8e5f0f962eb487187f5171e15145c083e5163a0774937850907de0f1407480ef02de0d746a682f316be02fc0568885190a40c42db940717e500ee3e687c31772397c3e58bad17021c6c07480ef02de0d746a682f305e22d7c05680cf0366221443e874b190a24ec0e5856b00764fea0b7caa902de2b240f8832d288903be3e68b811cbe03a45c7854916be353455480ef02de2b2452f88bb118e25541c281938bde1c520b7c35b09b6216a077c5570aaa27a41208245048e05c402586270c7a)) (q (ReplayFast.packedGroup 6 0x4ec0ae855902da0d347c0807282db4d34993813b02ba152409880bf1d2e02cc02d82cd0f56230c002800900020a5c017826b24d620740ce415d82ba402c0b6415d8bca04c4059815d06c64f0c66687bf1532168424a8e6d28e10576017815d156a2ae484a826882bb02fc0f880b300b60b34098815d078e46bc8e88b31212a1b6414b91d720b2067438e89490aaa155c463895518ea305407c85ef06ea1fe20aec8970166016c05f82cd02622fd445f8bff033e05740e7419f9d2e1f64000829704d6330a0cecb2d033a2ad20b6c19f039d057684a917a82631f2c58441158c1218142fa40fd8e262944388402f853a00bc0008009000a2d5407e9095040d03f60008009000a2d5407e8115020602cc5b380131f9a1f3409d90950262153c5a0834d0b6621fa098c001001200145aa8fcd212a00bc08a810302da2caa07ec0fd1611049e4e98a4110d103f607e8b5502330014070407380e6046410940fd81fa00bc08a8103165602cc64f87b90f762d9c35f85a10bae2d0442980010dca00245c48b87002621fc5e7816d03ca03fe61980ff026103f658487cd0276153c2a4812716cd00be58487c3005e03f40048005024f327c5aa402f824e03f408a810301660d8c01780091ada2d545158c05116a32140ae87cd027643e42a482b105550576017800900020a3c5c6402f81fa00145aa85cd005d049e07e81270dda00240028ecb16a903f614e86f30f720a74000800916ce02cc02d835706c603f40ae429d96562e34584881501c10a3e53c8b2a850f1f0c5844115822a00044de8b2b0f5a202413fc7c30481045608a8a9f001200149e08b54822b2a7c004800516aa176c059805b1d16320c08a416d81722d9c5c48b4115ba2a7c23e85b304a62e340b685b308fa1f3409d854f0166016c2c38d2712322e2c013826f8f8a0022129c7cd0276153c059805b000200240098027274502e6129881d01722e8a129c26f04a64d3a137c81d04de09fc12989bc84ff1f3409d9049123a2ffc47a847d0b56205c00480011a422b1c01f84a90f8a3aac14b8d6284df2d24129c0010413205c004404d8f9a04ec5958ab5165e2c8c5698b27009a4124004891d000223d45998e8b17d22a52103c001001205f410386e51d95081e0008009000a4bac00080090afe02cc5848da1193e026c05f834d0f9605e474b8fdb009a205c6978b408137026c10382090b9a094c3dd83690f862afc0808ac684a708241298d6d156a2afc134c81d158d045e2e685791c92045c5224253a2f608262e682fb000226dc3db8009054e1bcc55a8817157d081e04d8b671576081c0008df726220022103cb6f16ce06be3e181019026002204dc09b0c6a1f2c080816d80260382080c1f10166016c16685cd183642647658c2b01ba11c435f8307020222fc14b8f50820307c410680b300b60b344db8c2b1d2e33e414e409b8f96026c070c7c30011026e10682fb0166016c04d8b6701c22a7c7418101022b501407ecadd004e22ea070c5cd141207c410680b300b60bec0818a450c0203842008ddb0722288445d89b71946104a070cb41007e0cb408185cd14122e2c17d8b2b035e0a5c4db80e0813707c407e816d02060cb440b809b0da604520b6c5cd041a0bec40b816d054e024c54a810115a505b64db88131379026e2e681f10f9a04ec059805b02060cb440b8189022a00fc04d8b3119e62b8c496802719c622ec42f41158b9a02cc02d82cd164633cc4968ad519c6009c4d7409b82da0bec52285cd03e208343e6813b0166016c0d782970eb61d9c4db85290ab60a3c45189c1165a3dfc449809b19d605c40dc8114835f1f643e682fb148a288c2e681f1041a02cc02d82cd2286254444d88c304420c1c5fa82a301ba0f1460d820919c6014c00b892d040e094c67982a10ef206ba0b6c0b300b60b3413e876907a6014c2c0828681fb1f3409d81f1041a02cc02d82fb16da2cf4506867d01fa2b640808a9b065a205c2e2803f164e204c5b788d902f2093c0c4816d048a1da486990d083130b340c480e307aa04d418388bd109d05b6294855b114605b2127c0f9080631244ad416d964e27340f880b300b60b345b78f7f11b2224c5b48ceb12ce40bc0dc817081fb19f40f8820d0166016c16682fb004e0c8444988bb12921cfc5fa8dd923be3d049848bc702da3a0c23d85291536228c01f8f7e81671eb43e4800901661ff43e78240816709fc13787c9001200141278269017e02cc16280fd0fa62d9c5c48b8b16aa2afc33e90951d062d049d78a9e84df1f2400487cf2205093e05982c10f9200240498df7049d02ce160826901fa02fc1378001001200140598b27165e2b4c5848b251bae1f3484a8101156a40b45918877152902ce07e826f0002002400980050fa609a405f82cf0f9e33cc62085331c2e168435f86f10ffa41445b38b890bf62e2c54f80b316810b3e1378df700020024002826901fa02fc7f38ae115ae2abc3e68e83212a243446942c38246136a160c40104ff1f3c584424d92324122124c6d301b103f613780010012001412680fd04fe0b045ac8ab916ae1b1c12442c184fe09bc00080090f9e14cc3ff80fd1d960b0435f8249165909fe1378001001200143e785330fa60bfc1609390849309bc00080090f9e001470b826f000200243e785330ffe1f4c07e81790f06) (ReplayFast.packedGroup 6 0x22ec45f802717fe00243e29384809f04ec033802f002200340598b5515ba2e249148b6717163a0c2a7847d153e028c6ca8011001a1004059805b171a013c0008abf0012009c11340a39712004424b800d08022824365804f157d019e017813b00220034059805b16aa2b745c48b670f8a3a0c2a78009153e004c01385b312323522017c13b002202cc02d80050a920024000802f171a2b745c486cb00ce2d9c23e92712179019e0088005001200040178b8d17121b2c059922915ba00342ac813b0a92125c02d8c4b05622a7c6028789170e38ec3e28abf04b62e2c01f833906a619f491a896710d625240868cbb17cd00be00280090f86001400485330f8a201c00280090002156409d85490166016c5d1822315ca2eac931890a803700144038898802300bc0088b3b000a00240008b4116921e14017801102322cea008c011003602fc95d800d18ae17440ab401b805e004400d86f1006b1f0c138401ba63231143f48df1001a310407090e70166016c002801316a22a6456b80b911ad00460178011006a006c08840359c760032008c02f001a02bc073800d18be00440778655092a14cc00686f100ce1f8473180a3006a0ee41dd89a9023e0f1409287c51d2e0a5c7da41258166016c163914d2451047e0068353062a09b46c74035801a0d4c08f87c50fce00d43aa819907d2134a08fc4a11352018c14940a3a1ce195424a813b001a0d4c1898317078a037408f80a31fd223e4a1d40a38caa24646458c6f132e028c99f8222823f195409d80b300b62d444838ad7058e09ca077c00d1f024cdc14040e78dee317a057c02f0022003400d80670fc2293c32a8e63092a14cc059805b017e0f5c166849b1f6a24643af8e9c8023004400dc00104c9004600680af0caa04ec29980bf0ba2417c6798e090a92006c4038add157e2e1c0e080111711006e00d8ae4815f174462b800c80cf00240028c96805f003401780e70bae03bc08f8cf30a6602bc00487fd00cd02be00690950a66175c059805b0fb21f1c3e28d6d024a3a0c3dd8c5704d604ec033831d017e394431d80af001e201c52c8ac6823f03bc29985d7001a42549208cf3016648ac006805b0f8a3a0c62b905f030d03be2eb800d212a315c7418cf3017e4d0c9d987b70d7e03bc5b38ad916de2a6c55d8b6916d607c40e08813082e00247cb87c516d903be2eb800d0f6e1afc3dd831d27664d0c67980b318ae394405f8e830f9a04ec84a87cb052e02bc0778ac71732085457240ef8bae003462b80bf212a1f3409d8e8319e602cc728934327661eec18e87cb015e3a5c14b87b70d7e016c07789b115822b1438e811f087212bc6d68fbf0b3624ec2ab855501ba309c6088bdf060a450c07c83d507e9047e2eb800d268633cc55793b31582315c84a87cd02763a0c0598e510f760c743e580af052e1edc35f805b143e15ec40084711a1a1f0c4a48027001103be2eb800d18ae02fc84a87cd02763a0c67980b31ca24d0c9d987bb063a1f2c0578e97052e1edc35f8cc3129233ac0d793e2815f0a5c059805b13ba2e8c5ca8aa315c22b0c5d081c11f2e24ec4a28c11116e31d460a88e705ca21c426784cb048e02ba073c02f001a2cf42e680e718ae02fc04d8b4481cf14cc5a087fd0012000483b402f805e2d042eb800d212a1eec1a9836906be0dac05f93b30f6e1afc03387cd0276153c5c68b89157e2e1c89e8add153e08640e084170f8a33140044067801a42542eb87bb06a602cc1af8e51017e0da418e80b300b614cc1eb8b8d17122afc9678857217900be006802f00ce175c62b406780ce00045198b4880cf003474180e70afe0024006802f00ce317c2a8897681cf00346fb80678012204c5a4402f801a3a0c05f800d0166016c3d680ef008a00bc84a85d701ce1f643e387c5029633cc3dd8297063a09ac03383d704fd019e09d80bf0166016c166857f144e247c24f88c9151a26b455080671545039e2eb800d212a02cc02d857f001241ac3e6813b19e6204c146402f817e03bc059805b059a2adc0178a9701ce0cb408f813b11ba2484461830703e22d1208fc7cd0f8e0a5429940ef801a37dc1b4826316921e140068df706d2098c0d78b488173009c48c409381362daa006c00d02d901ce23e854f1b7501363d781148093058c49d402f8b560572006cb0900920004004800d005e02cc02d87cd0276425402685a10b9a176c0398f93017e4c5c6cc809b0a9e11f41298a1480e7003401780b90126206a026c001001200bc3e6813b0c0e012484a800d01663c544db87b70f761bcc18e8207009a1f2c0bc87df131222f4491854f23bd0136006802f01720132024c001039d00360398365001a00047158009009205f2006c073001a38041b28987111900360398ca1009207ec08f86bf009204c414b807300da00bc8c5881d001a324462e8b27079e03ba024c073096e4f04024407382da375c03940e58a9e09cc44180e512ae03f207fc7cd027501ce0398131005e02cc02d8287001205b410380ff017e0b3440b8da1166219f49dc40ff80e605b41038287001200bc58487cd0276181c0be834d28aa049c07f81ab1a6e0e2415b8919102e36845919049164d05b6143917a82bb16bc54b4073a69a01cc0ae80012766073a0aec04500e645ec0a587c303cd01ce0398b2f005e00341044073a64e))))) (q (q (q (ReplayFast.packedGroup 6 0x401787c30012003c00d8675003a5174344401d800236ca00dc01108fa16cc006802f0afe1f0c00480131a9224745ff891918821afc3e6813b11b6003c30385f128c602cc02d85f3026a392c8ec80d90512144c0fc400f801a00bc2bf87c30012004c62086bf0022000455f8e3b170e19d4154400b802216cc00580a30fd20004008906b001e1f1c52a813a80171fa4000801101a2419c645906b001e265c8b34001805e00046eb800b0f9a14cc00e801b10a1007600587cd000a004424b853300020024006802f034e260200dc01b004207c400e801100161f34017800d11b20014059813f0a66016c1eb832d10ee13b4a22402180161f3429980010bfe002200ec00b0f9a14cc0178dd70002214400587cd000a004424b853300020024006802f034e26043d487a500161f3400280110a66006c006802f027e000400493af2539006e00580010012003401788d901ae0012005c00d005e00140008009027e04ec00585330036153c94e401b801614cc00080090bfe0034002802f027e002c299800100124a740058533001a00bc67985a118821afc0028001001204fc009835f0022125c0d38dd711b2006c05f812700ba07945e7914a8037004423e800d000a00bc09f853319e61684000800900262364059805b059a36ec3fe8675170d002e09d800d005e00140088497034e375c62088d9027e154405f801b0a9e002c550801d1581006e00680050022125c01781a7027e31046eb8551012602fa005c001001202cc02d800d000a004424b802f034e04fc6208dd70aa202fc1668cf30b42004c46c800b23ce24643e58ef680170004004800d000a004424b802f034e04fc6208dd70aa202fc67985a1002602cc02d8bd101350016006802f0022002c00d800111b231046eb8cf30012317435f85a10caa0014009849516aa2d5c5a88b59179e07944ef8a4712ed006e005800d005e0d7c008806d04e21f1c6208cf3076e312c24a86bf0b4200d429980af0036069433a92a4803700d405785330036002c138800d005e0d7c67983b71c76276409182f280170034017835f0016001400480010ea6008471d82508043002c00280090f86002c29980210037006c5c34021805e003400580050012310429987c70276152400884970d7e0edc158835f034a19d45c48807111d002e05780010012385c006802f015e195409d8a990022375c55c803f0002002428d8b59092e310435f88d916ae241c3c18b5505621004059805b0f962d6c005824f017202fc4ef82cd065a03843b48021112622ec10f822124b2039e12f83d5104d0086006800b02760044059805b19d6328c77b867f25c235dc3ef855707360082070c0b300b60b3400684011986300c4a883d307aa226c46840b9801a00bc6eb88d906be344c0c78a46815f2d543d68b5d1c1206bc12040678712013e25087e6805f0044006802f0f9a1f1c32a85330012013c6fb8e8300ce02bc79a80bf0ffa2b745c4892f16cd02be01780670f8e002405c87b7002602ba05cc00d005e1f1c3e6804f00ce19547418df7001214cc00880b3182618d40578c57017e186c7f387fd10a223f45b340af8022125c006802f0caa013c6fb8cf90f8e1f340338e83001214cc059805b0b42186c7f387fd10a227545b38a9f170e0ce44ff847d0f2622b2033c655001a3a0c00884970b9a2c3464f8ecb18ae1a6c1e08116809f16a4017c7ad027600bc027806715ae02bc07080b90c6a18ec31c824101de039c5ab800d0f9602cc02d800100120b9c1cb800b189637dc3ef8d0b0d0103be00687cb227e2d6c059805b058e2d6400884011c76312c55c8a990da6039c3c180011e6a002405f89df004e0e5c09489490d6a0f1492b40e7835e2d72070c04f00ce00342d08011092e39d49be40b9805e013c0338ad716b20034059805b01722d5c070800905ce0e5c07387cb02f2204c3ef8b5d131224fc6478df71571039e017806700124a6402740e1800228cc5ae40b9805e013c0338ad7015e2d6405c800900021f0c017806716ba1e1402740b995ae04ec008800d080202cc02d8027112623c44a492990f96312c71d868515322ae440986d3007e0ce45ae84031e6a02fc4ef93090312088410f81bd104d02be059805b058e2d640088497092a2d447538e6d1a9224644b3802704de2d6a033c7ad017209043e1800d0f5a02e41208e8300ce013c09d80b300b6002405780e1017e039c5708b6b1546009c78240e780ce013c3d680b9048200347418009015e038405f8df70276004424b80b300b6026c2a790491232009c4698aae815f013c409813b015e4a8a070c00d18be3e4c2a840b9809e0a54059805b017202fc1eb8067009e00044038a26817304ec027863b0fd2019c0088497001a02e400087c518be1afc403824b16dd02e614a804e815f0044059805b15ca2dbc013824c80cf00342e68c5700ce04f402780670a6602fc09d863b0b9a004424b892d19c6037414a80b300b60f5c00087c50f760a5c18e93010fdd019e2e6857f0022125c0068e8318ae3b2c49680bf148a0f0404d87c3136e4a8c004404f805e004424b800d0f5a013c2bf8b551712173403382410136315c05f40678b9a00340578c5700cd02be741800c80cf02cc02d80bf07ae17349148add0022125c0068a9f125a29141918ce30aea037415783050a5a) (q (ReplayFast.packedGroup 6 0x1c5c1bd85f883df1c9439186770202153c2aa8557017e096c06186c5009a252418d905903ca11b46948110809b236c4aa81df0bde17a402641df91b6231c1c1870d048e04520c1c7ef1f6a26542aa88c7070228641bf41099b9a0f5c4ca8fb50616231c75e8557092229341bf407f8482000405187c90486046434380ef0fce18ac4e186290576060c03f807d290e33bc19b81090d7e150c25c86f5097a15ec0888a5901ae0a54134808503bd060e3f389c3057618ac05187c904860a8408c86770d0e060c04085210d7e07bc14c8199009e108469e834f078a02bc04f82c720723ed42a780be853335347608351015e02fc20e82c70a9e48e20f7c7c90486046406b890314b2108420e811106ce06620c1c7e713860aec314862b01461f2412182a1023219dc343803d030607bc05f854f0456035c118c18f1f7508ae10b90cc83df0aec2e585990b2e07bc08886c714b2035c76082171d8d07be01e8fd503360f7c4dd84ad011a471a0c1c2bb2606150c04f879f07f2334c14c823103dd06063438157057202cc0be82a106021c6c0c087e713860aec8ff8ee5056d06063438157057202cc0be82a106020aac120800101461f24121811901de0434080871b0712258c12d80c30d8a0c5c15b807d0302521c0c183151f2a08ac06b8dcd07ae265c4ca830b06110c56051824101de044404f8a59066e035c20c8314862f47fc29e852b057a027c3cc43138bb23362186c1710975013638b85f1048e1554026430b91b6231c7ac813324e90c264aa88db118e1c9433b83090f520b54169823f0e2e0df42fc43098e461c9425d84b50cee0dfc1c0870d048a091c09a87af02e215c421e847308610c0634387c302ad0bf646d82fd099e17c217fc47f0886280a17ec8db09363e8416987ae8397163c4f9834703950ae607780d50e3a028212ac0ef0e3e035211cc67d0ece318a0eac6e905724f3c3cd825503aa08e212ac29904a905be4ba816f12e5079e56e80af0b72170c0f342ef95ba02bc40787c315d10b9e1f5925d13e600f43ac80fb0742505c2cf405d80ba2b7216ec77713e50b4607b8bcd03a63afa14dc2c725ad0a06047829b1925005e00b828080071b1c001419188fa0642167c5e50c650b062f287d6856f179433042b18bca18ba157c5e509390aae2f2865a8277188c09d42a98c4a04ea153c4d902750a863e3813a853b1f5409d40358d8a00d210ac6c70429000e001873c838f3c1c0e341918b620642130c5e504c10a5e2a78a54852b0d441fe42938b9e27aa147c54f12510a365e180d08513081c52142878dd240aa142c4e90a6d02de2a480b6817b1b8c05e41ef80c6297200fc01f03dd0a061a5853484e33d24120426f8dc6172202bc6f500ad09b6a2684b08047008c418426b819a003a134c34724190996377930e84c7180c34b409b813602e212fd0c701a1096e31489f884a745e40684251a7da0432127d3dd014109369fc824284974954068422fa4fa090a114d2790145089e1d480be844746a40504219a2be090a106cf6901dd08262fe8240840f393c12041fb9ca604420fcd4650221079e56b90d715a9077686b84630bb2287c3a54011a4920042000c0011d1d00ee000803a81d300040744105800204120e7c001138d06be00089f68357000419541a7800226920d1c00113e9033600080cc833f00044e4419d8002279a0c7c00103b9012e000804a830f00047ae417d800232320b6c0011ea5057600093fa82af00049e3414b80023ba209fc00124dd04f600085e282630004889412b800213d2094c0011e8d049e0009110824b00047bd4123800228da08fc0010b6904660008cf4822f00042a2411180022b22086c001171d040600089e881e700042f040ef80022eb2070c00106e1035e0008b0281ab00045d940d180022ee2061c001169502fe0008b70817300045df40b380022d7a057c00115cd02ae0008aa8814700045d240a180022e6a04fc0010dfd026e00085b501e63dea049ce670a9e028404f8885111217ca036c5790afa172c142405d901e2ba201ac6750a9e00b42d8847d0069016e2d8847d034500d624d812a805f00045818b7127d62c72010c00116e22d2c5af8e8d1735007600087cd02762dc42a789c91772397c2f8401b80022ee43e6813b0c6a014c0438e6716e5004606180aa801f0004871400d80024452005c7790079002600089e9163a2eb409b8133047d00162ec9060800300145c480011746002c51980088017001400092a2800b003c0008011092e002c106801b0dfa0074004800d005e00141af8c9f0e41003e0008011092e002c106801b0dfa0074004800f0da6003401787ad0afe16cc00980210482135c09d854f10ee352405f891d148e1f2c5ff81e514b62982010c0010022125c005820d00361bf4397801d800a00bc00683b705ee035200dc00d188200ba005c00b001f003c2998001137a00340028e83100e2a7a007c001137a00340028e830f86040454f400b8016006c007801b0002153c503813a80370004006802f000a0d7c3e6813b0f86153c64f909e8017040c006802f000a0d7c00884970016006c620809b193e02fc55d8a4707d608a4841811e8037002c007c53300020034017800506be327c969400b820602cc02d800f0a66002c1eb80bf00360004835401b801a00bc1178c40801f) (ReplayFast.packedGroup 6 0x4d84055403781421b9c24b80d101fe02cc2a480a30cfa1c6c01b813b027a0414076413d815e1f3c2c78243034e06743528397115a37ea09dc71b0142028c33e80370dce0d74099ccc926aa4272082c727021a02cc3018549014619f408080bf033e052c05c80852626249c2278f59020900de373810d01fe02cc301816d01fe152401b411b81de0344393872900a2090407f804d016615240be807f0066028c33e80a1021a1c6c06185b702361c1c09e81110da632644b780d7017e1f3c2c78243015604cc09d41518a423ac208dc0d1023604f637482bd0d461e8c27d930282371f3c121810d018616dc07f86030146040408d81108267014c3f8936503960c7467b80ae8237152433e888510f64ad44448439087617dc35487af0366091c0f581a8809b05f403f80a10e3604dc0288241007605f403f80a10f8603bc051867d01fe00cc38d8111009a1f3c86b811700e7067c03941178b0604ec02986590fe246cc15a81cb0a86018486e822a80e7030c05f812500e501363e180d10fba028c08680d7027a1f0c06880ff02021c6c3e7824321ae030c369804d0ece133411c853108f614644a7404d8da607c430387270e5219f402689490d6a045c384892b11420e0c1bf8133096a1ec2026c7270e5219f44b381df009a04cc09a8769023504f601d87c301a219f407f810d020218d4009863d0c721fdc3e781cf0eb2090c06186d31932330c2aa85570bda25244638a29109904ee92e82dd031504de86b86e9057a141c35141178cfa1b4c0f890d10d6a08e438385f5026604d408d4011a18611742e790c3194a1404167919302a20744008410981fe180c2a4863500a63e842f88f5904fa04d401c410591c620ba042c0b92569014638d807f014200cc0288085022e03bc051867d00021fa4059810d0a9218ec30181051f6a2464095813102fa14e415e86e90f9202bc19b824326c20f5c05580d7021229fa042c08504861fa40d1408581de043401980510166028c0008111010a045e1508126810b19f408085490c76180c44187ab1f6a060c49383db07b2099c12e8fa10be204dc26784cd08da2174025405180a2049a03bc1f124e501463e480a3054201440be807f01421fa4077871b00ee04ac43a87e712c60eec232857d0d460214374875080ef1fa409587e721ae258c06184650aee3adc35185a1017e1afc14b405184861f640be807f014203bc3f48033021a040438d860105ee270c15480af04ae0ee431d80770156028c000812b100e075415d81110942435c19c80e10186048c01f86d300a20356369803f0cfa21b44788949132a100c3598d7d0fde11dc0f28849078a4112028c67d19e2236c4aa896710e2014427584e71dbe37842fa8245048e11ec31340778146270c1dc82a901aa265c4ca894b00ed03563b2810d0c761fa43f78dcd02560f1406b82bb1dfd01de3b2867d021a0aa44e1862b0c521c6c24d854f017e045c06a90d7050e0aec061811126061b4c03b86b31ebe035a019c03302f903b63e7824280a301444af873a80671ea43d3807f0142043407781010e3600cc09d80b30192090c0c782c7015e03b406882550e521c9c30b899f027a05340b380bf033e0bf448c88dd01ba344c09841678b1e04c20a6c351016604342db80b90186324c04786e71dde40fa076c18f04860b1c057835105a60b3416a80b30206043408083b71bd201a49ff80ad03a2031421386bb002e219c05f819f01720a843d4860311fe242c62788cb1dd617cc0b380ec827700cc03f80a102760324121818f058e0d440578fe101a6426c232857c827700cc0a682a902760a74121818f21020b1c057414d80661ea43d3807f01421c6c0648243031e0b1c1a880af1cb2050c17b896d0b4217647ad80bf033e030c35f80a3058227f406c40778d7e0842019c0330192063a038c541041d00ce0eb8033015e0b1c12187cf026100ce03b81d701a2095403f80a10e360d1c0a680331cb201c20a6c2af027b03fc098407783ae034412a807f014204f4057807707660ed4038c1310e36267c1a38a4726ca08140a389cb00e104f6163824301931f3c0d1407783ae034412a807f014203bc1a38fab05e207449b280770192474c09e814d24860b041f5841e827b12cc664845b1e5e3c9409e80fb0b2605ea064c3471a02344c16040778e36267c1a38101053a090c16a82d3019212cc13491d300ee084a134ccc908b63cbc1538f25027a10dc2c988688193050406489e5084e16720ebc07f01421c6c3e48243058e02bc1db87e702af01a40eb81d11bd20d1c17b83bf1e5e474c109407f8d0e055c03f825b8f92090a108cdab014506062d08ebf017101fe343830102ae01fc08682410c760a8203fc71b01de1c8c392868702ae0ae4180807f0302090433b810d020200040c182a083df091c0f741f58cee091c0dd81ef83ea21720d8c85d12a1060e2a4860311063ed449383d907b626fc2f8418186e61a1c2ac80ef048219dc08087a9031e0b1c057800102fa0edc7d5834700d21f9c08c82a10c02056c15882fd00c626543f783c50362334c82b410981ba03dc78780be80ff1a1c0ab82b9016605f43e4824305420464077830104821c943918677021a040438d80a30002060403f8389076e258c05782c70212035c0c183c507b20f6c0f78211110622244ab8f590072))) (q (ReplayFast.packedGroup 6 0x3d402e8b9304822e7c5a78b631b5e2ea427893cd016200aca3982a1017715240e240b197622bac4f88241009a2c1c3d982c512ea33ac6378631184a1a3c0dd86b70c32083c3b5849a80bb0574705817d019a006409d80f502ba13c43e2805d00560a849e680ba80bb4f3427880b10fb201343d9897512f22ffc02e880319d626846788c6f009a2e1c56e8b8917162d045ed8af91a1a18c434788e1058a11dc00f86b702920b8a0aec7c5003205f4066813b01ea00cc077810d02ba028a07ac0f50315057605980a1018605743628d891286321413182a08177200c5c380758a922b745c48b4124522c4c33a87891bca21ec16f8a1680bb200c5c38add17122d0457c86750449006606687c302fa10043ec816d00321f1474b81670e3625940a0805d17622e4c12089f115d62e7c5b18aad17520cf405d86c3261625d44b98ceb19e2211c03a90870c620b8c2af92350351017602e82a082cf05f415e86f51a2a258c0cd83370fce521c14f93da80bb1f140b6805d1c163a5c2a487c91006042e5c38add24522a7c602833d0d1901d6165810a80bb1f1474b80af0166043405582a50f92017200cc0cd0f8605f403a824115d62e7c5a78b631b5e2ab45d493cd19ae006465b833d017619d44ba854d0c0206b203ac2a10f8a01d43e4816680eb3a5c05080af018602cc01980ab01461b1403a41679c16059c2a493cd02da091411e880316262d046028788835b33ac678810b248e1f9a0a2c04d1ca2095c12a826502ce0514401812313aa2c4c0ef8a9f07ae1ecc4ba897319d633c446389550936319c31888710c921fbc07e85ed0e4606b41c242658cee095212ec04d05421f2408080af048200cc077818701ae02ac08c824307ae1fbc4cb89951162255443880fc84af200c5c3425590062e2a11ecb8716ae08f4550424597122d64551823d8c0626420ebc5b903ad07fe33a82c512ea25e44be8ceb19e2231c46d895509363af45ff81f5211203e42ab93090d76189c3d88089022a0e041ca823e811f0a040a3808e81eb03dc11e80f514fe07fa11ec5d31799032e0be834f0b9611e417580cb0add08de1a882d11e8505260a48620846b15243a142338a9e0a42044c639011108c65c58af91712269c589422d95e616e457c422b96b616e45c542238cee1c940df8692841f1a3c10741d78382152433b87b3052225d416482cb19d631bc31886950412008a03cc6c30eca1914147848108fe075c985831d11be03747f4827319160b4c16a899700f1075e4ba897312aa126c63384610fde0f641ed81d68423324c1a582d0841f18c424842098a92183c801410b8e36259434986910282042a0fbc54908963e1a0f9ccc1162d07ae16481f283bf2e1c36d8b408197017c06541d785aa0de460784cf099a24e20d7c6370c762dd20d5c6db169d069e0b8855a83071b1c05140898c7a15c2025c7030066012c0c18247011225220c1c1010ab6012c23688eb1ef21af43698482829f1c0c01981010e22053c3894127816615243818033020221ec4418fb512b2249c1ed871301fa183c203409181ae08c4121408992aa4da2032c15f01f901761638242805b0434066802d01460a84016862900ca0d4402e87c9048601844b287e7076e02bc16383130f8a03bc33e807280cb1f1401680ef00661f2412187c304820404314806112ca1f9c1c482a101ae028c00081d6805b18a403089650fce0edc18982a10f921f0c3e2880328e62ec45a785c300ca060c5d483b715d61b3c33e87b3005a25d45ba8cf1094e3dc2032c7c30f8a2ec4150835100ba2dd42a78091175101767608f330112356a023c233046a1bd4023404d834e06ac13582bd027a060c05782c50202017402680650186049c07f87cb04021f3c0d780330016090c3e186bf0dd2034411181870146009c1cb89490472077c3ef80e91312260c4c783d5110623140fa85570aaa21320efc0ff039f181c0864127824e1f140984127841201940e7812704d606ac0c180d10486069c15e805d009a0c740ef8425083a06540ea41df8306043406881af014608240008033027a04041c482a103af0f5c33e863b1b9a26544638955061637b409a80fc83ab10448be83ff0fce0d041fc41cf8306073c3e480d0839f0824093c7d9024d01960d381ab04d601740c5804c802b1bd413281dd00ca065c00a40f5832a03d20d4c6190c2a0e8c28188ce83471d8c35a86b303ee114a0c5c0a70335060e09e832505de05ee575816790062b7202ec04d027a069c0d5826b0276059c192805c82cf06ac0d3804d04d60c740b3413b857a04ea0b3c2bd02ce04ec09841678f8600ec13c841d0f9e43720acc0430dea414c13b823c809b04f44d1804d015d04be703874a802b174c021816701ea04bc01e801502b250aa07ac0f502cf174c71a400b857a3e54290800a828b200c57c413d95f208b406b4015846e0052053c08d0dea0af4053413b8e9a25944b180b482370cec0fc410585d220aa03fc1470d51014601f832d0441013619180aa806700cc12a80d100a209fa01bc10d0166180c2a480a3020202fc0cf814b01720214989892710fa01cc7d0890b092e159c227814511c900ce02882410f860434028824101fe013405986030a9205f4077807f0066028c33e80a10e36046c3738037057a14e47ca8521015e1de47fc803d2496) (q (ReplayFast.packedGroup 6 0x8fc044811482271f0c06dc7c50f920a8400c80ca80cf019c56e40cb8236200c5d88acd28e62d8c5d48731012315244ed40678f8a05f4066802b0f9248a458987c31726006455f89d502360a845c580670bf62e242438b410122168411b8122812319f436889db0f66155c2aa897912e62ffc6338f790d66434411c86bb08a61bec0b4406782fa1f249148019157e046c1508b550a922e2403689da80571f243e1802b02f60a843e280cd00ce1f0c0158783003205f4200811b01222e7c4f88b9317622b341038b2128e619dc0eb81c116c602c410e897512f233ac6788d5119561a4c11185cb0b9e1c8c5a78aad0e5a31441c6826e816316842e3823715590246015801902360a843e287c310062e1c55f8b8b162648a436e81c10cee02445aa855d0ac215243928949246a24ec45685fb17121a547738c6b1ef2008a048cb870f8a2e2c33b802b00322afc36e92291626046c1508067019a1f0c3c1817d0802020c10e85a11d86252411b8045024617ec5c490590d66079423890b70b36165c15b80810a7e14ac507930d01b6078c8e540838cee07044ea897512f233ac6788d5119561a4c1118db90b96173c391839516822a7c25f803f11563e2a00fc11b003e2e7c5c98acd040e2c84a398b630e62180c2a4821d12ea31bc6788fb9202a0d0c1048f1f1dae008a00fc11b10062e1c55f8b1324522d540e08549003e2e2433a887d127622b461b8f3a803f0b1c08d8803170e2afc5aa86dd038208744ba8ceb18de33c46218fb909360b9476b8ee718d619e40118475003d01b62d0816d03022f3407b835103a63d0a033c7c905421f1401587c3003200b40438803173e2dd45d88aeb09622b34a398232805b021c5c38abf17162d9c56e9229067608ca015c7c5015e02840c3827f021a0a84015825b0afe18ec3e280330032044416380ef01460004647893b18ce309c608887d0fde488c07c85570aaa0f6c025402b84b60a8405f854f003204443e28033246a24ec64780a2803300ac0be80cd00321d1c3748da90f8a0af401680830f86059a015c17d019a00643a386e91b520af4290834f042e10746958962803300ac066801900ce024403687c316e902463e1809080db1f0c036408382fa04ec0c5406d803201b40438067009a033401582a10f8a153c0be8b9f17262c1c5d88aeb035e0b1433b88850936221c4ba93310f6604ec0c581aa80db00ac13f4067805600643e18b7500560064066817d057a0d3c3e18241173e2ea436182a1172606bc094854f0f8a3a5c03683b71a7a019c0d0841516c6085c4b281130a421bd45a7406d819a032c2a78ba9048205f415e947315d6126c1398dbb12ea037423e87b314fe2d3c19e86f5155a04ec19b402b819a00ac03687e90122020c058409182fa0edc1ad885b034210543e4817512ca05140ea4083854200ac00c806d0f92021c041854f0121020e0268e510106095a0a2c17d057a1bd468a818b12c6013a089c17d076e0692065c17d069e0eac1f18cd280db1f1415087c90056006403680b190062e22036c08700da02464018b6680db3a5c12a82570a9e200c4ea8079162500ae3e28187005601b40518019017e02cc2a387c501de1d940cf87c9012101b601580b30f8a061c05080a302fa0d3c00c80bf0a8e03343e280ef00660af43b28f4b0186067c37a8d1512c6334c21283c507c6085c7da82430a420b1c4b28415015d00ae3e281870f9201b40c7802a80db05f406687c904861f140c3834f00ce02bc163802a80cf05f415e83b71a9a01ec3a6804e805703340be87c50002028c00c80bf054219142a787c904860af47da807313ae1bd468a401982fa033415e87c3005600643a386e90f8a36a401680f502cd00b63a3815080571f0c0be83b706b6068442d87c9082a05d44b282f309b60b0c04b821103a9006606687c302fa0af400c87c50f920a8474b802d00563a045c9824113e22bac5cf8aad175251cc59085c704da1b0c3d9897519d633c424d867f0c6221c42ab805d160e0d3c033804f0942109438d896502a635ac348406782fa0e244b182e109c206ec186405d8d8625d4675863112fa07fc0fa8723113900b60be82bd0276173c1b380f5005a0b440be85cf005a143c15087c90f8645f415b81d50b2e109466587e51d6d00b60be841d0846258c3f28eb71ee213ec089879f1f4e3352015c02b02fa033400c87c90f8a0af4016806d02fa0d3c40193cd02fa0af45c38add17122e2c5a08a9f2452335c19e897512f233ac6788bff1afa079402381b318460b8438d8066805b00ac066801905421f243e287c3009a394401681670e3607244b28f73028210e44018e97170e27545c48b8b0bf62a7c57c8b13210e24ec6088bdf07ba03f2016c803279a013409187b312e62f7c72885fb153e2be41ee8144805705f406680190f921f0c15e802b0276173c1b3802d01ea258c2128cd3032a0b440ea402b82fa033400c87c50002028c3e182bd00560174036c0cb0dea085c718903880bb05f406687c300321f14051800100560d3c08c803301423a5c15e80c30d8a237c07d805d009e109466984a10e9e25940a9831100da4b7c023405d82fa0eec3f281991e5a108c2be83c50872346c3f7402b815602bc3e48243058e0464077804d01ae09746e68cbf07b9006606687c302fa006409d87c51d2e) (ReplayFast.packedGroup 6 0x19e000806901fe1f2c2a48e9700ce126c045822880cf1f3c0334069800204c2033c001058e08ba030c00105de04c2027c2e31a161f7a024c00101a203fc3e585490c1a00cc69a402b8f520b6416d8c7e803f0b1c0764019857a0d9c0ac40179f7e0e5c2b1829a80031f1400b801f077a1f0c150802b01de0284120800101ae006408887c90486043431d818314b2028a015c01f02fa005c1db80010032100406687830f861f240338d4d063a00ac5cf89f117262c1c56682071d022c8455685c701521ecc2ab855512ea25e44b98ceb19562ffc5ef8223009e007c0be87c30a9e2dd400b83b71a9a2ab43e48b210032081c5668001160e2e4c4f88b9f00ce0c743c184010c6a18e4024803f1e72172c6048288809f00b45d440498aaa155c166804906060c140f681e901c6069a024c3d507a61ec441392250d7500b616681f120b22fd486881890ece1ec441386bb0372086a015c8030059007e3e287c3054200ac120802b00021f240c78243003e0432015c7c3003200ac55f8803159900ae0be8017000200ac3e487c5054201245838b6317622c841978549059a276c5d440498002200c3e487c5009100ae0b6803109e1005e3e187c5009e005c120802b021a000406b80ef0256006408887c90542090c31d80a3090e296436980c2809f1f1400b80af0482000401980a101ae006408887c904860f5c45c80a280571f0c3e28017048202bc00080d7058a04343e482430542007e31d8126802f000400c80cd002e1f143e4801f0f86121c01688030056170c5a7402b8032000406680170f8a1f2400f87c3005a121c72882a1009a044c40189f1160e2b34740827116422ea45a780298f66276c4bc89730aae15545ff8bdf085e1aec11c87b117e9007e06680170e8e1f2415087c50002006400f822d03ce08ac12687c30e62032c0158abe803f007c0a287c301b6007e3e287c900023944150804d00322afc5aa8b8b0a9202c200bc001002e1f0c00f85a1009e170c08985c70052200c5cf40298f9239443e1804d0032200c5838acd040e3a0459081c10cee35445d488931176252410a8bf500521f8c020c76707aa0102027c0010f921f143e18049803200b655f8af917262e2c589802b88ce2e2200fc0010f92394415087c50f86013400c8049003e00b44018b75159a08cc740401f8002013400b87c30f920124728801f0056044a024c257173d00ae026817d0f92394400f87c30032200c56682071d022c840e0821d0cee25d44bc8d5119d633c465585cb0b9e1a4c6dc8b4f01c22ab438d838918a20a8c027401f82fa03343e487c50f0600642008b87157e2b745c58b13043a1b7404140178542005c3e1801f10061cc200fc001009a03343e18017003e1c0c00c8ec50f061f643d9897519d631bc67889a100562e7c5838aeb159a2d8c5d482c5041207dc64790890e7100ae4018016803f00647628803173e2ec45758acd03ae2d8a00bcb8916aa152456e800115f20b145c38019157e070436e87c313aa01340be84010fb219d443e870f003e24ec45683730d2a112c0124001803205f4066802b05420edc3e28de900d20d1c05680670f861f2403080b30232090408682430c061524024874703a207643f381570476053406284f90a0209d42b38437002e1afc48584710146000475280be809305f415085490c061f1407780330032044408080690366061c05080a300021b1c0248c2280c30334015817d068e1f0c0338de9015a01a43e283b70542018404380790e8e07440ec87e70c02055c11d80c5199213e42808275086e1afc238808f035e200c5ba891716c5023e5b38b8b17122e4c14b8b4080f303340be802b05420d1c03380610f921f0c6f480ad0f8a006411a80871d2e3b1403c81af10062e7c5ba89f117622b345908b631752180c9fe901d05fe242c48888cb08c220ac5fd8f590446124203cce97010e2e1c4ea8b6716262e2c5c4807917250186066802b02fa0d1c0338069076e006403087470fce023c0ab406782fa0edc6a68e5913f501860be80cd00561f141a387c300d237a41db82a100323a5c0478067008a084c07d80a509b648b40e68d3d00c20efc09687e70e36516c3ca8803173e2b345b18663169e080c260406782fa00ac1508b550a922e1c3e28b8b0cee006455f86dd068e1f2458989d50f8601a46f483b7011e17ec0b68213153e02941a2922d0f6605041df817f02dd00ae066801900560a843e2806701de044406a80bf02521f0c12080a3090e049406186d3052d03560be80cd00561f240338243015e043400c81110f8a03bc01982a10f86090409480a30002121c06181150156048c080863b01aa0ce433e813b0aae39da09dc67d0c76040406a8cf112aa21c43898247029d04a6033810d05421f0c120863b015e1f2412182c70f8a049e07780a3000219f4093406780ce04a409d814585de044a09dc0670252021c3e287c90542006408d87c310062dd45d88acd28e62ea42a789da8253021c3e287c90542006455f8b6715ba48a45c5833b0a9e02c64ed8b8880cf1f0c03380b10227200c57540b180ce03343e1817d00561f243e282a10032046c0898487100627c45d88acd164251cc5d48b4f04e202c44ed87b312ea25e44b98cf111b62ffc76b90d1047210bc0448871155a04562e78236811315542ab86bb0c4e)))) (q (q (ReplayFast.packedGroup 6 0x2d0489e8f41060e11c406e8cd480930af409b874b274e02d2000c40100d20bbc3e580ff05f61f3c0008049046a01b40478101017e007c0778033048602cc01383970c1a246449989130fbe02ac4c489830eea243c44188cb0c6a02e408688370cfa17cc7338e1d1e3e10b424c88650ce501b603480ff0002012411a83eb0f961f3c177800d00da020c01280cd013a0b1c4ed8041057a0d3c20e8079884602c40aa828680db0fac3e780ff010e013c03c86e70f66203c06380cb0da22d5455f8cf7057a2a7c9258ce701e21dd2024c00100d21f2c3e782ef01fe163c0368049019602bc16380830116027404680750cfa0a92057c06d0196203c531400180d21f2c3e782ef01fe003400080af011e028c05f801f01de00cc121854f0cfa0e5c43e8983039e1f7a057c00d00d20bbc00087cb0f9e03fc0578083004a017404e82c70a9e19f402b80ff00ba153c04187cb013a19f44418927093624643e78025014a021c03a80ed13b61ecc31b90471eb2077402086af011a043c07240af801a01a4177800107d61f2c3e780ff010e013c03c87b3101e031c06080cb0da22e2c2a78397157e19f414d82bd069e02b420e84230f0e02c40aa811480f325d4013927a809f021c02787b3101e0942027c97512e6009c62781f3162500061f587cb0f9e03fc2c180010e361d2c0a0804f011e040408680a3003e03bc12186070cfa009c1cb89490fbe0b9c4c4898b1306014c458888312b2232c13e9073185a03e408881b7037a0222027c3eb14a600043a581410e36160c2c787cb0f9e03fc02780a500ea020c012808d013a01bc66b867d12ea25e44b9805719e2236c4aa8bff01f20b9c029827d20e601042178ed70111013e2c78a530f9e203c06380cb153e2d04013897519ad000652983eb0f9e04dc0004049811e090c05780ab19ee02ca015c6cf0b7a1eca00bc6d10d9e2ada007c027115d003600680af002e01a413587cb030e00cc0be810d011e03fc30380a10056003c05f854f0092260c3ef83970f9e032a007c6bf0f96007c0778033021a023c07f860702021f3c12180a3072e060c36287df0222030c4c4898b1306003c458888312b2232c0558c2d0aae03e4710811880571f2c00f818701de00cc086808f01fe181c050802b017e153c43d888517f622243498631003a30bc0dd87cf001100ae3e5801f006603fc04781010f9e090c1cb804f0fbe02b44c4893f116200ac3488439210a01e405585cb1c42045c0614119838606ec0448769029d045e49f8d770d261a4425d81bb087a05c40f588828003000408b40118002004208ac001059d044e000825e803b000400e401b8002006a085c00104c103d6000927881db000450240e18002451a003c001000d036e000829281ab000412940d1800209e2067c00105190336000824a8197000411740c7800208a2062c00124c1030600082268163000486e40a5800227b204ec001175d02560008b04811f0004068408d80022aaa045c00116c1020e0008ba680eb00045c8406f80022d3202ec00116e5010e0008b9c80830004565402580022c7a006c00d00330004127400f8b960af40218367011a030404a806e801b00041148001001e000433a86c300d20bbc00b87cb001a1f3c117808317222ebc0128893129225d498585a104be021c2e185c70b1e2d34067930900322b2c3f18cc300820272012c00100d20bbc3e7822f058e020c33a80ff002e33c424d854f044e0174985802502820e5443882e3155602b42e7857900ea15ea02ec00100d2003407f867505de1f3c11782c70936153c113808317221b0c00b85a104be170c7618b4d1596006600c80f4804b000400680ff0cea0bbc163849b0a9e089c2ab87cb175e1b0c67586310cfe33c45c889ed080225e402e8bff019e0fac2c182e700a641cc5659189191e1c8c0124083800201a417787cf045e1f2c3618017101e05e45c59229004e0e5c4ba930b0b4201e421c8d89128a2fec45b898b05c61f7c05682be80f315dc2bd8601015a013a03ac501059d01be09081fd018d00960008baf13da03fc4b980570f520b840128395085e0c32033c8a705590186000854f27aa2e4452b8aaa80af00044b99235133501260c3801f10f900ae1cf81c31f89005e000800f00020034000802b009a0bec00b80d10166043430b80af0202100403487e901fe1f2c3e78549006603bc0c38243072e1f7c4c48983121e231446585170156163c0cf801d080e058c2f9851323d604d4145806e80570004006801701660434050802b018616dc0348049014500ae000801701a202cc0868617015e00ac0b680b900d203fc3e587cf0b1e15240198187048606741cb917680570004068810d0c2e02bc05080a30cea01a407f87cb0a9200cc00f802b26c221f4055893b191e044400c818a805700043e5801f006603fc06887cf04860e5c67b87df015626242c7814a802f00047168001049e015c2788017279a01a407f87cf101e01d200bc001002e015c2788061169a47345c886db174e19d4034802b017603fa02bc0011c5a0004033817d009a0c74030811b067a1bd415e805700d203fc3e587cf07d6152474b8c7705d641f40b08aab101e042a02bc16d00ae02e2033c0011c5a005e000824f0002018403385b917222e24361867500d203fc3e587cf0a9205e41269229002d) (q (ReplayFast.packedGroup 6 0x4d940f28087124a08143d989f31dde25e43ac86e717fe2982006c00106ba005c29c80690f9603fc023803100ce050c00f85a10272003c3d9867d12ea0034166849b0a9e0302033c0690f9603fc278804f8f6625d44078b550a9208c2023c00106ba14e407f8a470b1e1dd401480870c6a29943d98205028e25d44b990a3105231bc62780ad046a40c48574017802e05f2006caed161e2c2c2a7800c802f031c00b86c3101e2e1a00bc0c70002005c03487cb1d2e05e407f8047009e1ecc04384f102da015c018404f92ea25cc6758ca31342006440780cb210e308c5aa8abf0886112c0df860d0a9204148648490808f000400b8069008e25d43d984f1012e05b2023c0010f9605e407f8ceb0032203c8438b5517b6152404b8c7d0461005e06380471d8a013c3d9880f080201a43e58e9702f21e0c07f80191626275455f808700ae44f457c82cd00b6011454f8123002e24ec6138bdf0d720f9c52540178b42421c5458439002e15dc50f86b9031a045202dc00106ba036a02bc00107d6291c68981cb01f6160c4dd404f808e3b1440780690f9605e44ba8ceb134225cc5ef897917fe25543e580ff00322c4c5c58abf184603e40dc81b3009a44f457c82311cc2155c2aa81da809b00041a383eb148e20a40f2936522861d644f981cb1249011e40780470d862e1a023c04d008e1eca026c0010b420af41ad808701b601ec091827b0dea4d6a023c00100d200dc15e835b101e1f2c0bc897512e62f7c065804d000233ac03487cb01fe00641188af9210e308c2a78e61087206cc06081e52186011a026c00100d21f2c0bc8e97019625d467589a1194600dc40780ff078a06841c487df12aa231c1188b8b15f2155c2aa85e701f20f5433d884c80931bd467340378002344c1f58c7d11ee004c03d811d04f500ae00083471cb24f62013c6e7005203cc0228071000200a402286e7068e426c2599133088a115c2638a77004e1a8a014c001068e1b9c09940278f2a061200fc00106ba173c0a1401783e219d44a489510936226c4618307020e088410f81b902e22fd41418066802b0b5c000c26b02fa0054000804d00d21f2c3e782ef01fe009c0fc811b0672023c00f80a3021a03bc01982430156181c33e83970b1e1f7c05f80171311009e000804d063a0fac3e782bd00f231da00ac01502f9005e2a78882802b000402680690f961f3c17780ff063a0fac00a808f0146043401982430142181c1cb87df131224fc6478111057a31dc21180b102aa034400984d3033100560348001009a0fac3e782ef063a0cf408d82bd18ee02c40688013153e203c0464013857a163c3ba820123fe03c2006c6cf00b50006000817c8017181c5aa40058dce172c10584630132056c26385410229000603482ef001a000400a800b01fe023c0868607017e153c3e5803301de007c06b8687014619f44b3807311062464373892713121e7400e87df0156132c1cf8005006d003e5d089e116da2bfc5a392e5158a16c40c887b280170054000806905de1f2c07f800d010e005c11a800b00ba022c04a809d00ea0b1430186371fda0234041805d0c6e0254052867d13b636ec3cb804101c20f1437482bd06ce062c0538e1301a1002e03480ff0f960bbc00a927f002e000400580c7046a021c4078af9157e0b144ed400b801a01a407f87cb05de49fc00580291c0a1834407813d0026071a005c00b001d005e00a808700d203fc00b805d00ea18dc041806905de000404a82c501fe005402e854f0f960274006867d12ce015c6dd88bb0f66038435881dd019d005e006806901fe1f2c177801524fe0004013804f002e002c01580f4802f031c33e8017101e2d9c57c8b410a9e016a005c3e50dd20af41b38201025e002a013c027018e01a407f87cb05de005493f8001005719f4043880f018204f40098a9f058a0aca014c087101e031c06080cb027a004c54f867d17c5009e0ee800c802b000403482ef0f9603fc3f487cf19fa00a400a808f01de00cc12180b3072e183402440158052000403487e905de33f43e580ff001a009c045809d00ea020c2a486030b7219f44ed92b500ae4d8402084390056023437482bd06ce1a8c0378ce70e920052013c0690f960bbc3e7802924fe000407f802701960e5c035867d101e04f45aa8a9f0a921702013c0690f960bbc3e7802924fe00043f48cfd01fe003400780cb00d6203c5aa8af9157e152401385a113b501ae4078b88804f009c4a488bb0cfa203c55f913d0da20c1c64086b8801f1ba415e83670402002c3a5819728460484278800e8053000403487e905de33f43e787cb01fe00a4086808f01de00cc1218607072e012604787df130623144c589590486035c08080a30cfa03e40ce80e90aae15543d886bb048e064c1c14029801a01a4529800105de1f2c07f8049014a025404e807500de170c01486e9057a020c33e86cf0f66015c2ab806b0cae1fc46c0406b92f22ffc367925d00da0f147fc87f300d60782036c5830fee00f43ac815f034500a60248075001a01a4529806f0b861f2c04e8001012a1f3c01280a50fd20bbc67e80ff0082020c3718028809300340348a5300021fa41778cfd0f9e1f2c0248123001f203c0658251001d012652985cf0196009c45d894912ea012403687b3002e031a036c20d03f64f4c33e880f027a) (ReplayFast.packedGroup 6 0x1d6482c8c03002a2522012c5831b021fdc15a805280470014026804f0146035c0f880a10d8a063c121867d1f7e06747818c99288a111c4c181bf0ece1ec402284b480370014027804d0146028400180c30d8a01a407f810d0c0e1f3c02d805701ae1f2c077867d0066003c2ab803b0082006c1c491e91291003e002804d00d203fc08686070f9e015c05187cb01de19f4019819d130600ec3ef83890081000e002810d00d21f3c02d80ab00ae063c06b82430afe028405187cb01de19f401980ff0b96000c00781110d8e07c4661832d1932300c4a480470aae155400ac3d312aa03e4025400f857a1bd4011806325aa0092001c04d000a013c0348a25027e125c07f810d0c0e1f3c02d80ab0ab2015c0c780d7048615fc05080a30f9603bc33e80330eb21d9c3b487f70c6a196400781110d8e07c419680470ab6238c475801502e206e400182470361005600280a11f7e220c22689270be1003e00780290029013e0028100809b0014047404394ca4972002c0c90009000604d8000808306840004035948e0002016c539000100ae63e80008053136c000402597d60002011c07b0001006604b8000802b23dc00040139a260002008c3470001003e1ad8000801718342a480450fbe0e241cc800f05aa0b4c00580231da6249a007c0011e0621f40d9890b24660be2005c39905aa0b4c1bb823f0bed0016002817c800f00045238e5909661d2c232807e800b0014009800700b2203c0274007802601a40028007001601040388011010e003c03786e3005a020a007c02904d5002e0028013005609ac000801300d2001c008808701fe003c005805f148e00a43ba87490c6a29940a386a90872203c06080c716aa2d0423e8a02801f0004003801300d203fc002831d01a6005c0a1801f21461684007821900ce01e409c832f1576153c31b87cb158a476c561400f8002007c00b80d31a26291c02f800f22ca119402684f9086e08140408492800f0004081801300d203fc0028007014a009402180711a26003406e80f700ea022c11a80cd00ba180c02a8637123231bc2b2844304b20052003c013000a00ac135800100d2344c07b8035002600143e58775000e18d4532800100d203fc11a8a470016004c002831d028e032c89982f1018e203c0fc8019018213841c4806b16a900d60098069001a0014015c80f00cd003600680008027001403e826b0002025c01a801300d203fc29c84f100560094021808b010602540378075059a02ea015c4f100d203fc065800b018e203c00c813d16aa00ac5a040358002004c0028035142214e4036880d1b4d00d60098005006a018203ec01300c301b44078060806b0004009806901fe001418e809700fa023401280430106017404a803500dd02360008005063a01a403e8097002603fc063880f027a032c00c80c1006a2d0203ec0db0001004e0008069002631f41354013800201a4002831d07d60bac689916504d600048398e39007a025c01b853900261dd4237852280f32adc1978af080bf0004259805f222d01c6020832f012901b604a83310119016602083450119005600a8c6f11b6126c80e8fa105aa0b4c02c406b8b4e19d43ef8d111312260c49f8c8b11961184545908701261e4201ac2cd0069019e55f832f15f1018657c8331153d013e55f8345153d0136000857d0af21a7c61040458c264322005c60d001500ae2a49366800b001413540178002034c2ec8f6a801f00041ae80d305ea076472c91171eb611940bb400d948e344c00080d3061e0bb2002c17d00021004006808300d21f2c04e80250f0601d4002806f002e14e4020802b011a003c02280948093100c8688894808f18f40c4404583e200fc2e186cf0f6609bc4bc8973195623d45ff8bdf017a100c86880e71cc1003e04186cf001d00ae03785c30d9e1f2c04e867d01fe00b404a82cd03e200ac00f805d0a9e18dc06c402d80021f2c04e867d01fe291c689858f03ca037402e80e11045005e03a85c30d9e1f2c04e867d004a029407f80430f6625d44bc897312fa31bc5ff8bdf189e042c11c904900ba015c02d8095011a0b344b38ebd0aae005c1e287b10d7607bc00d81b90081006e000835b1cb223dc0cc8e4d00fa01b200bc2cd1cc20c1407183f4800b000403a87cb013a020c07f8017011a044c00d8539008201140138095059a00ac0028a3b00b900ae048808a804f000429c80570056009a00dc083002e044c046807508021f2c04e867d014a1e0c07f80430d864c2c4ba897912e633ac6558bff17be006c0208223006202540548cc3059a2fd42ab85550eb20f14712802c806300041a38a4726ca08140a3804d1869006e00081130f96027407f82bd18fa012404a80c500c20b340d088f700ba259c1da819902e6152472685990b96022a00bc001012e00c40208d130b1e1dd436880dd01aa299441e801a802300041a580ff00220d22006c17d001a005c36880c6802f000400b853909550036063800d002e01a43e580ff001e013c02380870f6625d44078b670a9e08c2027c00100d2005c006800f0a7210043e5878302461ecc4bc897312f632ac5ff8bdf19be203c065813d17162afc89e8b41153e0b34984803f17ea09bc05e823902ca2252023c001002e14e402280690f9603fc002816d009d003e00085390f960d1c1f58a4700ae))) (q (q (ReplayFast.packedGroup 4 0x7c4121832d008e181c33e8003008a1f7c07e83990ed200e433d8088801300fc369832d03e2224c478894900a2012410f4003800a013c01f80a30da6035c19681f1031e090c33e819d0006511464c88391122037c1e9876708a6014410f81b5104d000e00280d70486063c7e98a4a8003001400180a1014601a43e580ef0cfa000405980b9001a044436387cf000a0134027819f017e00cc07780ff0486002400880130016037448d8988801b0134002806901fe043430380030f9600cc0518001004202e40cf80bf0a9e03bc33e87cf003200ac0174001800a01a400180a101461f2c077867d00020444363800d0f9e0026026800501fe043430380bf0a9e00cc0c788831e06249c0df81b9185e002400e400d800a028c050800102221b1c001819f017e01a43e580ef01fe004c006803101ba047c4a788871ccd00060028003033e01a407f80bf0a9e028c3e580ef0cfa1f3c01b8001031e00bc00c807280070134027800500d21f3c12180ff000602cc30687cb0066028c077867d00ae15240ce89830fbe0e640c78883124e035c050810d001e00ec08481110fee1b1c3ac8c988007001403487cf00b602ac02b818f01ae090c2bf80a101461f2c077867d006603fc086800301861b1400d8111013e07c419680470076008c2ab8555004a) (ReplayFast.packedGroup 3 0x19cc05b816a801300140018007017201a407f80bf0a9e067c000802d0222028c3e580ef0cfa009c01a80c303ca0922003c00500d2000c0218001005a04443e580ef0146001c06b80090f9e063a004c0ff000a02fc2a7867d12ce01cc45d801700ee02aa003c011000d000e002804d009e01a407f810d0c0e028c3e580ef0cfa00cc3e780570486063c00180b30a920674441803b1306249c4ab8583008a1f7c1cc810924ba1fdc01e875900c9000e00280a3000200b4088806900ae035c0f887cf048603fc08684010f9603bc0198783003e294c05580c302460cb402380091946236c4aa8005009a013c05180f901ae)) (q (ReplayFast.packedGroup 1 0x1f3c002804d009e035c05c80b3017e153c0cf810d0c0e028c33e8243031e06748ed894723b2021444182732626260c4988481050a249c07580450fbe) (ReplayFast.packedGroup 0 0x135817d000a0004343840100d21f2c01980ef01fe1e0c00180070012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2460640 : (runProg 6 (evenMask 217) (s2460640,get4 s2460640 0) p2460640).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1602 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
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
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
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
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  intro h58 h59 h64 h112 h115 h122 h125
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2460640 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R u64 Z3269 64),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z929,Z3945,Z929,Z929⟩,Z1587,Z2329⟩,⟨⟨(R u71 Z313 71),Z3472,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1116 7),Z4009,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1763,(R u57 Z2503 57)⟩,⟨⟨Z526,Z3677,Z526,Z526⟩,⟨Z1339,Z4073,Z1339,Z1339⟩,(R u70 Z1949 70),(R Z2698 u115 115)⟩,⟨⟨(R u71 Z730 71),Z3868,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R Z1451 u61 61),Z4137,(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2183,(R Z2858 u115 115)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u64 Z3290 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z976,Z3961,Z976,Z976⟩,(R Z1637 u128 128),Z2353⟩,⟨⟨(R u1 Z382 1),Z3531,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1158,Z4025,Z1158,Z1158⟩,Z1814,Z2586⟩,⟨⟨Z565,Z3724,Z565,Z565⟩,⟨Z1377,Z4089,Z1377,Z1377⟩,(R u71 Z1994 71),Z2758⟩,⟨⟨(R u1 Z798 1),Z3896,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1500,(R Z4153 u115 115),Z1500,Z1500⟩,Z2223,(R Z2910 u128 128)⟩⟩,⟨⟨⟨Z163,Z3353,Z163,Z163⟩,⟨Z1013,Z3977,Z1013,Z1013⟩,Z1699,Z2389⟩,⟨⟨Z443,Z3578,Z443,Z443⟩,⟨Z1212,Z4041,Z1212,Z1212⟩,Z1848,Z2648⟩,⟨⟨Z633,Z3780,Z633,Z633⟩,⟨Z1393,(R Z4105 u112 112),Z1393,Z1393⟩,Z2049,Z2782⟩,⟨⟨Z860,Z3913,Z860,Z860⟩,Z1531,Z2239,(R (R Z3104 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3412,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1071 6),Z3993,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1731,(R Z2432 u112 112)⟩,⟨⟨Z478,Z3633,Z478,Z478⟩,⟨(R Z1291 u58 58),(R Z4057 u115 115),(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1905,Z2666⟩,⟨⟨(R u7 Z688 7),Z3823,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1415,Z4121,Z1415,Z1415⟩,Z2126,Z2812⟩,⟨⟨Z896,Z3929,Z896,Z896⟩,Z1559,(R Z2272 u112 112),(R u125 Z3192 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 Z3273 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z949 u115 115),Z3949,(R Z949 u115 115),(R Z949 u115 115)⟩,(R u64 Z1607 64),Z2333⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3486,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1129 7),Z4013,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1774,Z2547⟩,⟨⟨Z537,Z3696,Z537,Z537⟩,⟨(R Z1347 u59 59),Z4077,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z1958,Z2704⟩,⟨⟨Z746,Z3876,Z746,Z746⟩,⟨Z1481,(R (R Z4141 u112 112) u115 115),Z1481,Z1481⟩,(R Z2193 u59 59),(R u64 Z2868 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3320,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z984,Z3965,Z984,Z984⟩,(R u1 Z1644 1),Z2372⟩,⟨⟨(R u65 Z405 65),Z3548,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1181,Z4029,Z1181,Z1181⟩,Z1824,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z575,Z3739,Z575,Z575⟩,⟨Z1381,Z4093,Z1381,Z1381⟩,(R u71 Z2003 71),Z2762⟩,⟨⟨Z814,Z3901,Z814,Z814⟩,⟨Z1510,(R Z4157 u115 115),Z1510,Z1510⟩,Z2227,(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z190,Z3375,Z190,Z190⟩,⟨(R Z1025 u5 5),Z3981,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1707,Z2396⟩,⟨⟨Z453,Z3593,Z453,Z453⟩,⟨(R u57 Z1225 57),Z4045,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1852,Z2652⟩,⟨⟨(R u6 Z653 6),Z3786,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1403,Z4109,Z1403,Z1403⟩,(R u57 Z2070 57),Z2791⟩,⟨⟨Z872,Z3917,Z872,Z872⟩,Z1538,Z2243,(R u125 (R u121 Z3138 121) 125)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3427,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1077 6),Z3997,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1742,(R u64 Z2443 64)⟩,⟨⟨Z490,Z3644,Z490,Z490⟩,⟨(R Z1295 u58 58),Z4061,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1918 6),Z2686⟩,⟨⟨(R u7 Z700 7),Z3837,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1419,Z4125,Z1419,Z1419⟩,(R Z2141 u58 58),Z2819⟩,⟨⟨Z900,Z3933,Z900,Z900⟩,Z1566,Z2283,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u64 Z3277 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z954,Z3953,Z954,Z954⟩,Z1616,Z2337⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3508,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1144 71),Z4017,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1796 u115 115),(R Z2562 u58 58)⟩,⟨⟨Z553,Z3712,Z553,Z553⟩,⟨Z1365,Z4081,Z1365,Z1365⟩,(R u7 Z1973 7),(R Z2721 u61 61)⟩,⟨⟨Z760,Z3880,Z760,Z760⟩,⟨Z1485,(R Z4145 u112 112),Z1485,Z1485⟩,Z2203,Z2897⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3328,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z992,Z3969,Z992,Z992⟩,Z1661,(R Z2378 u112 112)⟩,⟨⟨Z425,Z3566,Z425,Z425⟩,⟨Z1194,Z4033,Z1194,Z1194⟩,Z1830,Z2604⟩,⟨⟨Z586,Z3758,Z586,Z586⟩,⟨Z1385,Z4097,Z1385,Z1385⟩,Z2016,Z2767⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3905,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1514,Z4161,Z1514,Z1514⟩,Z2231,(R u64 Z3071 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3382,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1054 u69 69),Z3985,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1718,Z2419⟩,⟨⟨Z460,Z3610,Z460,Z460⟩,⟨(R u57 Z1232 57),Z4049,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R Z1874 u5 5),Z2656⟩,⟨⟨(R u70 Z668 70),Z3792,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1407,Z4113,Z1407,Z1407⟩,(R u57 Z2078 57),Z2796⟩,⟨⟨Z880,Z3921,Z880,Z880⟩,Z1544,Z2257,(R u125 (R u121 Z3148 121) 125)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3437,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1097 70),Z4001,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1746,(R u64 Z2455 64)⟩,⟨⟨Z504,Z3653,Z504,Z504⟩,⟨(R (R Z1317 u89 89) u122 122),Z4065,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u6 Z1925 6),Z2690⟩,⟨⟨(R u71 Z714 71),Z3854,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1425,Z4129,Z1425,Z1425⟩,Z2156,Z2824⟩,⟨⟨Z907,Z3937,Z907,Z907⟩,Z1573,(R Z2297 u61 61),(R u125 Z3251 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u64 Z3281 64),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z972,Z3957,Z972,Z972⟩,Z1624,Z2342⟩,⟨⟨(R u1 Z370 1),Z3514,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1152 71),Z4021,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1800,(R Z2567 u58 58)⟩,⟨⟨Z557,Z3718,Z557,Z557⟩,⟨(R Z1373 u123 123),Z4085,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z1979,(R Z2749 u113 113)⟩,⟨⟨(R Z787 u112 112),Z3884,(R Z787 u112 112),(R Z787 u112 112)⟩,⟨Z1490,Z4149,Z1490,Z1490⟩,(R (R Z2219 u105 105) u123 123),(R Z2906 u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3337,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1001,Z3973,Z1001,Z1001⟩,Z1693,Z2384⟩,⟨⟨Z434,Z3572,Z434,Z434⟩,⟨Z1202,Z4037,Z1202,Z1202⟩,Z1837,(R Z2618 u59 59)⟩,⟨⟨(R Z601 u5 5),Z3763,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1389,Z4101,Z1389,Z1389⟩,Z2035,Z2777⟩,⟨⟨Z849,Z3909,Z849,Z849⟩,⟨Z1522,Z4165,Z1522,Z1522⟩,Z2235,(R (R (R Z3100 u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3388,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u6 Z1060 6),Z3989,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1724,Z2427⟩,⟨⟨Z469,Z3619,Z469,Z469⟩,⟨Z1271,Z4053,Z1271,Z1271⟩,Z1883,Z2660⟩,⟨⟨(R u70 Z676 70),Z3806,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1411,(R Z4117 u115 115),Z1411,Z1411⟩,Z2117,Z2806⟩,⟨⟨Z889,Z3925,Z889,Z889⟩,Z1549,Z2264,Z3158⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3446,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1103 70),Z4005,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1751,(R u57 Z2496 57)⟩,⟨⟨Z516,Z3660,Z516,Z516⟩,⟨(R Z1321 u122 122),(R Z4069 u112 112),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1940 70),(R Z2694 u115 115)⟩,⟨⟨(R u71 Z723 71),Z3862,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1439,Z4133,Z1439,Z1439⟩,(R (R Z2166 u105 105) u122 122),Z2841⟩,⟨⟨Z919,Z3941,Z919,Z919⟩,Z1582,(R Z2302 u61 61),(R u64 Z3265 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u64 Z3270 64),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z935,Z3946,Z935,Z935⟩,Z1589,Z2330⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3477,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1118 7),Z4010,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1768,(R u57 Z2505 57)⟩,⟨⟨Z527,Z3686,Z527,Z527⟩,⟨(R Z1344 u59 59),Z4074,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u70 Z1950 70),Z2700⟩,⟨⟨(R u71 Z732 71),Z3873,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R Z1453 u61 61),Z4138,(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2185,Z2859⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3317,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z977,Z3962,Z977,Z977⟩,(R Z1638 u128 128),Z2360⟩,⟨⟨Z391,Z3545,Z391,Z391⟩,⟨Z1163,(R Z4026 u115 115),Z1163,Z1163⟩,Z1820,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z566,Z3733,Z566,Z566⟩,⟨Z1378,Z4090,Z1378,Z1378⟩,(R u71 Z1999 71),Z2759⟩,⟨⟨(R u1 Z802 1),Z3897,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1505,(R Z4154 u115 115),Z1505,Z1505⟩,Z2224,(R Z2911 u128 128)⟩⟩,⟨⟨⟨Z187,Z3355,Z187,Z187⟩,⟨Z1017,Z3978,Z1017,Z1017⟩,Z1701,Z2393⟩,⟨⟨Z448,Z3579,Z448,Z448⟩,⟨Z1213,(R Z4042 u115 115),Z1213,Z1213⟩,Z1849,Z2649⟩,⟨⟨(R u6 Z635 6),Z3782,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1394,Z4106,Z1394,Z1394⟩,(R Z2059 u112 112),Z2783⟩,⟨⟨Z863,Z3914,Z863,Z863⟩,Z1532,Z2240,(R u125 (R u121 Z3132 121) 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3417,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1073 6),Z3994,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1733,(R Z2433 u112 112)⟩,⟨⟨Z480,Z3635,Z480,Z480⟩,⟨(R Z1292 u58 58),Z4058,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1909 6),Z2667⟩,⟨⟨(R u7 Z691 7),Z3830,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1416,Z4122,Z1416,Z1416⟩,Z2132,Z2813⟩,⟨⟨Z897,Z3930,Z897,Z897⟩,Z1561,(R Z2274 u112 112),(R u125 Z3193 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 Z3274 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z950 u115 115),Z3950,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1608,Z2334⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3491,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1130 7),Z4014,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1777,Z2548⟩,⟨⟨Z550,Z3707,Z550,Z550⟩,⟨(R Z1348 u59 59),Z4078,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u7 Z1962 7),Z2707⟩,⟨⟨Z751,Z3877,Z751,Z751⟩,⟨Z1482,(R Z4142 u112 112),Z1482,Z1482⟩,(R Z2194 u59 59),Z2886⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3321,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z986,Z3966,Z986,Z986⟩,(R u1 Z1647 1),Z2374⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3550,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1186,Z4030,Z1186,Z1186⟩,Z1825,(R Z2593 u122 122)⟩,⟨⟨Z577,Z3741,Z577,Z577⟩,⟨Z1382,(R Z4094 u112 112),Z1382,Z1382⟩,(R u71 Z2004 71),Z2764⟩,⟨⟨(R u65 Z821 65),Z3902,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1511,Z4158,Z1511,Z1511⟩,Z2228,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3376,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z1027 u5 5),Z3982,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1710,Z2398⟩,⟨⟨Z454,Z3596,Z454,Z454⟩,⟨(R u57 Z1226 57),Z4046,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1860,Z2653⟩,⟨⟨(R u70 Z661 70),Z3787,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1404,Z4110,Z1404,Z1404⟩,(R u57 Z2072 57),Z2792⟩,⟨⟨Z873,Z3918,Z873,Z873⟩,Z1539,Z2251,(R u125 (R u121 Z3142 121) 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3432,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1079,Z3998,Z1079,Z1079⟩,Z1743,(R u64 Z2445 64)⟩,⟨⟨Z493,Z3645,Z493,Z493⟩,⟨Z1307,Z4062,Z1307,Z1307⟩,(R u6 Z1921 6),Z2687⟩,⟨⟨(R u7 Z701 7),Z3839,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1420,(R Z4126 u115 115),Z1420,Z1420⟩,(R Z2142 u58 58),Z2820⟩,⟨⟨Z902,Z3934,Z902,Z902⟩,Z1567,Z2287,(R u64 Z3219 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u64 Z3278 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z959,Z3954,Z959,Z959⟩,Z1618,Z2339⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3509,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1146 71),Z4018,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1797 u115 115),(R Z2563 u58 58)⟩,⟨⟨Z554,Z3713,Z554,Z554⟩,⟨(R (R Z1370 u89 89) u123 123),(R Z4082 u112 112),(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u7 Z1974 7),(R Z2722 u61 61)⟩,⟨⟨Z768,Z3881,Z768,Z768⟩,⟨Z1486,(R Z4146 u112 112),Z1486,Z1486⟩,Z2205,Z2898⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3331,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z998,Z3970,Z998,Z998⟩,(R u65 Z1670 65),(R Z2379 u112 112)⟩,⟨⟨Z428,Z3568,Z428,Z428⟩,⟨Z1196,Z4034,Z1196,Z1196⟩,Z1833,(R Z2615 u59 59)⟩,⟨⟨Z590,Z3759,Z590,Z590⟩,⟨Z1386,Z4098,Z1386,Z1386⟩,Z2022,Z2770⟩,⟨⟨Z845,Z3906,Z845,Z845⟩,⟨Z1518,Z4162,Z1518,Z1518⟩,Z2232,(R (R Z3076 u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3384,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1055 u69 69),Z3986,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1720,Z2420⟩,⟨⟨Z463,Z3611,Z463,Z463⟩,⟨(R u57 Z1234 57),Z4050,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1875 u5 5),Z2657⟩,⟨⟨(R u70 Z670 70),Z3801,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1408,Z4114,Z1408,Z1408⟩,(R u57 Z2080 57),Z2797⟩,⟨⟨Z882,Z3922,Z882,Z882⟩,Z1545,Z2258,(R u125 (R u121 Z3149 121) 125)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3439,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1099 70),Z4002,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1747,Z2457⟩,⟨⟨Z506,Z3654,Z506,Z506⟩,⟨(R (R Z1318 u89 89) u122 122),Z4066,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z1926,Z2691⟩,⟨⟨(R u71 Z717 71),Z3858,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1428,Z4130,Z1428,Z1428⟩,Z2158,Z2834⟩,⟨⟨Z909,Z3938,Z909,Z909⟩,Z1578,(R Z2299 u61 61),(R u125 Z3252 125)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u64 Z3283 64),Z35,Z35⟩,⟨Z973,Z3958,Z973,Z973⟩,Z1634,Z2345⟩,⟨⟨(R u1 Z373 1),Z3515,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1153 71),Z4022,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1801,Z2579⟩,⟨⟨Z558,Z3719,Z558,Z558⟩,⟨(R (R Z1374 u89 89) u123 123),Z4086,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u71 Z1988 71),Z2753⟩,⟨⟨(R Z789 u112 112),Z3888,(R Z789 u112 112),(R Z789 u112 112)⟩,⟨Z1491,Z4150,Z1491,Z1491⟩,(R (R Z2220 u105 105) u123 123),(R Z2907 u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3339,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1002,Z3974,Z1002,Z1002⟩,Z1695,Z2385⟩,⟨⟨Z437,Z3574,Z437,Z437⟩,⟨Z1204,Z4038,Z1204,Z1204⟩,Z1839,(R Z2619 u59 59)⟩,⟨⟨(R Z602 u5 5),Z3775,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1390,Z4102,Z1390,Z1390⟩,Z2038,Z2779⟩,⟨⟨Z854,Z3910,Z854,Z854⟩,⟨Z1523,Z4166,Z1523,Z1523⟩,Z2236,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3390,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u6 Z1063 6),Z3990,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1725,(R Z2429 u112 112)⟩,⟨⟨Z472,Z3620,Z472,Z472⟩,⟨Z1272,Z4054,Z1272,Z1272⟩,Z1890,Z2661⟩,⟨⟨(R u70 Z677 70),Z3808,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1412,Z4118,Z1412,Z1412⟩,Z2119,Z2807⟩,⟨⟨Z892,Z3926,Z892,Z892⟩,Z1550,Z2265,(R u64 Z3172 64)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3462,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1105,Z4006,Z1105,Z1105⟩,Z1752,(R u57 Z2497 57)⟩,⟨⟨Z519,Z3661,Z519,Z519⟩,⟨Z1322,Z4070,Z1322,Z1322⟩,(R u70 Z1944 70),(R Z2695 u115 115)⟩,⟨⟨(R u71 Z726 71),Z3863,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1442,(R Z4134 u115 115),Z1442,Z1442⟩,(R (R Z2167 u105 105) u122 122),(R Z2853 u115 115)⟩,⟨⟨Z924,Z3942,Z924,Z924⟩,Z1583,(R u125 Z2305 125),(R u64 Z3266 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u64 Z3271 64),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z947 u115 115),Z3947,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1595,Z2331⟩,⟨⟨Z315,Z3479,Z315,Z315⟩,⟨(R u7 Z1120 7),Z4011,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1769,(R u57 Z2506 57)⟩,⟨⟨Z529,Z3689,Z529,Z529⟩,⟨(R Z1345 u59 59),Z4075,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u70 Z1951 70),Z2701⟩,⟨⟨Z739,Z3874,Z739,Z739⟩,⟨(R Z1454 u61 61),Z4139,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2188,(R u64 Z2861 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3318,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z978,(R Z3963 u112 112),Z978,Z978⟩,(R Z1639 u128 128),Z2361⟩,⟨⟨(R u65 Z396 65),Z3546,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1168,Z4027,Z1168,Z1168⟩,Z1821,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z567,Z3735,Z567,Z567⟩,⟨Z1379,Z4091,Z1379,Z1379⟩,(R u71 Z2000 71),Z2760⟩,⟨⟨(R u1 Z804 1),Z3899,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1508,(R Z4155 u115 115),Z1508,Z1508⟩,Z2225,(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z188,Z3372,Z188,Z188⟩,⟨Z1019,Z3979,Z1019,Z1019⟩,Z1704,Z2394⟩,⟨⟨Z450,Z3589,Z450,Z450⟩,⟨(R u57 Z1220 57),Z4043,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1850,Z2650⟩,⟨⟨(R u6 Z638 6),Z3783,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1395,(R Z4107 u115 115),Z1395,Z1395⟩,(R Z2061 u112 112),Z2784⟩,⟨⟨Z866,Z3915,Z866,Z866⟩,Z1534,Z2241,(R u125 (R u121 Z3136 121) 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3422,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1074 6),Z3995,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1736,(R u64 Z2438 64)⟩,⟨⟨Z481,Z3641,Z481,Z481⟩,⟨(R Z1293 u58 58),Z4059,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1912 6),Z2684⟩,⟨⟨(R u7 Z694 7),Z3833,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1417,Z4123,Z1417,Z1417⟩,(R Z2138 u58 58),Z2817⟩,⟨⟨Z898,Z3931,Z898,Z898⟩,Z1564,Z2276,(R u125 Z3194 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u64 Z3275 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z951,Z3951,Z951,Z951⟩,Z1614,Z2335⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3500,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1139 71),Z4015,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1783,Z2557⟩,⟨⟨Z551,Z3708,Z551,Z551⟩,⟨Z1354,Z4079,Z1354,Z1354⟩,(R u7 Z1965 7),Z2710⟩,⟨⟨Z752,Z3878,Z752,Z752⟩,⟨Z1483,(R Z4143 u112 112),Z1483,Z1483⟩,(R Z2195 u59 59),Z2891⟩⟩,⟨⟨⟨Z88,Z3323,Z88,Z88⟩,⟨Z988,(R Z3967 u115 115),Z988,Z988⟩,(R u1 Z1650 1),(R Z2376 u112 112)⟩,⟨⟨Z421,Z3563,Z421,Z421⟩,⟨Z1187,Z4031,Z1187,Z1187⟩,Z1826,Z2597⟩,⟨⟨Z578,Z3749,Z578,Z578⟩,⟨Z1383,Z4095,Z1383,Z1383⟩,Z2005,Z2765⟩,⟨⟨(R u65 Z824 65),Z3903,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1512,Z4159,Z1512,Z1512⟩,Z2229,Z3052⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3378,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1035,Z3983,Z1035,Z1035⟩,Z1715,Z2399⟩,⟨⟨Z457,Z3598,Z457,Z457⟩,⟨(R u57 Z1229 57),Z4047,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1866,Z2654⟩,⟨⟨(R u70 Z664 70),Z3789,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1405,Z4111,Z1405,Z1405⟩,(R u57 Z2074 57),Z2793⟩,⟨⟨Z876,Z3919,Z876,Z876⟩,Z1540,Z2252,(R u125 (R u121 Z3143 121) 125)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3433,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1089 70),(R Z3999 u112 112),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1744,(R u64 Z2449 64)⟩,⟨⟨Z495,Z3651,Z495,Z495⟩,⟨Z1309,Z4063,Z1309,Z1309⟩,(R u6 Z1923 6),Z2688⟩,⟨⟨(R u7 Z703 7),Z3840,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1421,Z4127,Z1421,Z1421⟩,(R Z2143 u58 58),Z2821⟩,⟨⟨Z903,Z3935,Z903,Z903⟩,Z1569,Z2289,(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u64 Z3279 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z963,Z3955,Z963,Z963⟩,Z1619,Z2340⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3510,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1148 71),Z4019,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1798 u115 115),(R Z2565 u58 58)⟩,⟨⟨Z555,Z3715,Z555,Z555⟩,⟨(R (R Z1371 u89 89) u123 123),Z4083,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u7 Z1977 7),(R Z2725 u61 61)⟩,⟨⟨Z771,Z3882,Z771,Z771⟩,⟨Z1487,(R Z4147 u115 115),Z1487,Z1487⟩,Z2214,Z2901⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3333,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z999,Z3971,Z999,Z999⟩,(R u65 Z1673 65),Z2382⟩,⟨⟨Z431,Z3569,Z431,Z431⟩,⟨Z1198,Z4035,Z1198,Z1198⟩,Z1835,(R Z2616 u59 59)⟩,⟨⟨Z596,Z3760,Z596,Z596⟩,⟨Z1387,Z4099,Z1387,Z1387⟩,Z2028,Z2771⟩,⟨⟨Z846,Z3907,Z846,Z846⟩,⟨Z1519,Z4163,Z1519,Z1519⟩,Z2233,Z3098⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3385,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1056 u69 69),Z3987,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1721,Z2421⟩,⟨⟨Z466,Z3613,Z466,Z466⟩,⟨(R u57 Z1235 57),Z4051,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1879,Z2658⟩,⟨⟨(R u70 Z673 70),Z3803,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1409,(R Z4115 u112 112),Z1409,Z1409⟩,(R u57 Z2081 57),Z2802⟩,⟨⟨Z884,(R Z3923 u112 112),Z884,Z884⟩,Z1546,Z2259,(R u125 (R u121 Z3150 121) 125)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3441,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1100 70),(R Z4003 u115 115),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1748,(R u57 Z2490 57)⟩,⟨⟨Z507,Z3656,Z507,Z507⟩,⟨(R (R Z1319 u89 89) u122 122),Z4067,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u70 Z1935 70),Z2692⟩,⟨⟨(R u71 Z720 71),Z3859,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1430,Z4131,Z1430,Z1430⟩,Z2161,Z2835⟩,⟨⟨Z913,Z3939,Z913,Z913⟩,Z1579,(R Z2300 u61 61),(R u125 Z3253 125)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u64 Z3284 64),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z974,Z3959,Z974,Z974⟩,(R Z1635 u128 128),Z2346⟩,⟨⟨(R u1 Z376 1),Z3517,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u71 Z1155 71),Z4023,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1802,Z2580⟩,⟨⟨Z560,Z3721,Z560,Z560⟩,⟨Z1375,Z4087,Z1375,Z1375⟩,(R u71 Z1991 71),Z2754⟩,⟨⟨Z792,Z3890,Z792,Z792⟩,⟨Z1494,Z4151,Z1494,Z1494⟩,(R Z2221 u123 123),Z2908⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3341,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1003,Z3975,Z1003,Z1003⟩,Z1696,Z2386⟩,⟨⟨Z440,Z3575,Z440,Z440⟩,⟨Z1207,Z4039,Z1207,Z1207⟩,Z1842,(R Z2620 u59 59)⟩,⟨⟨(R Z627 u69 69),Z3776,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1391,Z4103,Z1391,Z1391⟩,Z2040,Z2780⟩,⟨⟨Z856,Z3911,Z856,Z856⟩,⟨Z1525,Z4167,Z1525,Z1525⟩,Z2237,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3408,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u6 Z1067 6),Z3991,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1727,(R Z2430 u112 112)⟩,⟨⟨Z474,Z3625,Z474,Z474⟩,⟨Z1274,(R Z4055 u112 112),Z1274,Z1274⟩,(R Z1901 u69 69),Z2662⟩,⟨⟨(R u70 Z679 70),Z3813,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1413,Z4119,Z1413,Z1413⟩,Z2121,Z2808⟩,⟨⟨Z894,(R Z3927 u115 115),Z894,Z894⟩,Z1553,Z2269,(R u64 Z3173 64)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3463,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1110,Z4007,Z1110,Z1110⟩,Z1754,(R u57 Z2499 57)⟩,⟨⟨Z521,Z3665,Z521,Z521⟩,⟨Z1330,(R Z4071 u115 115),Z1330,Z1330⟩,(R u70 Z1946 70),(R Z2696 u115 115)⟩,⟨⟨(R u71 Z727 71),Z3864,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1445,Z4135,Z1445,Z1445⟩,(R (R Z2168 u105 105) u122 122),(R Z2854 u115 115)⟩,⟨⟨Z925,Z3943,Z925,Z925⟩,Z1584,(R u125 Z2318 125),(R u64 Z3267 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R u64 Z3272 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z948 u115 115),Z3948,(R Z948 u115 115),(R Z948 u115 115)⟩,(R u64 Z1602 64),Z2332⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3483,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1124 7),Z4012,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1773,Z2541⟩,⟨⟨Z536,Z3690,Z536,Z536⟩,⟨(R Z1346 u59 59),Z4076,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z1952,Z2703⟩,⟨⟨Z745,Z3875,Z745,Z745⟩,⟨(R Z1475 u89 89),(R Z4140 u112 112),(R Z1475 u89 89),(R Z1475 u89 89)⟩,(R Z2191 u59 59),Z2863⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3319,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z981,(R Z3964 u112 112),Z981,Z981⟩,Z1640,Z2362⟩,⟨⟨(R u65 Z399 65),Z3547,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1174,Z4028,Z1174,Z1174⟩,Z1823,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z574,Z3737,Z574,Z574⟩,⟨Z1380,Z4092,Z1380,Z1380⟩,(R u71 Z2002 71),Z2761⟩,⟨⟨(R u1 Z806 1),Z3900,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1509,(R Z4156 u115 115),Z1509,Z1509⟩,Z2226,(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z189,Z3373,Z189,Z189⟩,⟨Z1022,Z3980,Z1022,Z1022⟩,Z1705,Z2395⟩,⟨⟨Z451,Z3591,Z451,Z451⟩,⟨(R u57 Z1223 57),Z4044,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1851,Z2651⟩,⟨⟨(R u6 Z650 6),Z3784,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1402,Z4108,Z1402,Z1402⟩,(R u57 Z2067 57),Z2790⟩,⟨⟨Z868,Z3916,Z868,Z868⟩,Z1535,Z2242,(R u125 (R u121 Z3137 121) 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3424,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1076 6),Z3996,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1741,(R u64 Z2441 64)⟩,⟨⟨Z484,Z3642,Z484,Z484⟩,⟨(R Z1294 u58 58),Z4060,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1915 6),Z2685⟩,⟨⟨(R u7 Z697 7),Z3835,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1418,(R Z4124 u112 112),Z1418,Z1418⟩,(R Z2140 u58 58),Z2818⟩,⟨⟨Z899,Z3932,Z899,Z899⟩,Z1565,Z2281,(R (R Z3210 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u64 Z3276 64),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z953,Z3952,Z953,Z953⟩,Z1615,Z2336⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3501,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1142 71),Z4016,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1795 u115 115),Z2560⟩,⟨⟨Z552,Z3710,Z552,Z552⟩,⟨Z1356,Z4080,Z1356,Z1356⟩,(R u7 Z1971 7),Z2712⟩,⟨⟨Z758,Z3879,Z758,Z758⟩,⟨Z1484,(R Z4144 u112 112),Z1484,Z1484⟩,(R Z2196 u59 59),Z2892⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3327,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z990,(R Z3968 u115 115),Z990,Z990⟩,(R u1 Z1659 1),(R Z2377 u112 112)⟩,⟨⟨Z424,Z3564,Z424,Z424⟩,⟨Z1191,Z4032,Z1191,Z1191⟩,Z1828,Z2600⟩,⟨⟨Z579,Z3756,Z579,Z579⟩,⟨Z1384,(R Z4096 u115 115),Z1384,Z1384⟩,Z2011,Z2766⟩,⟨⟨(R u65 Z830 65),Z3904,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1513,Z4160,Z1513,Z1513⟩,Z2230,(R u64 Z3070 64)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3380,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z1053 u69 69),Z3984,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1716,Z2401⟩,⟨⟨Z459,Z3602,Z459,Z459⟩,⟨(R u57 Z1231 57),Z4048,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1869,Z2655⟩,⟨⟨(R u70 Z667 70),Z3791,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1406,Z4112,Z1406,Z1406⟩,(R u57 Z2076 57),Z2794⟩,⟨⟨Z878,Z3920,Z878,Z878⟩,Z1541,Z2253,(R u125 (R u121 Z3144 121) 125)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3436,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1095 70),(R Z4000 u112 112),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1745,Z2450⟩,⟨⟨Z503,Z3652,Z503,Z503⟩,⟨Z1312,Z4064,Z1312,Z1312⟩,(R u6 Z1924 6),Z2689⟩,⟨⟨Z709,Z3841,Z709,Z709⟩,⟨Z1422,Z4128,Z1422,Z1422⟩,Z2154,Z2823⟩,⟨⟨Z905,Z3936,Z905,Z905⟩,Z1570,Z2294,(R (R Z3237 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u64 Z3280 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z965,Z3956,Z965,Z965⟩,Z1621,Z2341⟩,⟨⟨Z368,Z3512,Z368,Z368⟩,⟨(R u71 Z1150 71),Z4020,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1799,(R Z2566 u58 58)⟩,⟨⟨Z556,Z3716,Z556,Z556⟩,⟨(R (R Z1372 u89 89) u123 123),(R Z4084 u115 115),(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u7 Z1978 7),(R Z2726 u61 61)⟩,⟨⟨Z777,Z3883,Z777,Z777⟩,⟨Z1488,Z4148,Z1488,Z1488⟩,(R (R Z2217 u105 105) u123 123),Z2904⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3335,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1000,Z3972,Z1000,Z1000⟩,(R (R Z1687 u105 105) u113 113),Z2383⟩,⟨⟨Z433,Z3570,Z433,Z433⟩,⟨Z1200,Z4036,Z1200,Z1200⟩,Z1836,Z2617⟩,⟨⟨Z599,Z3762,Z599,Z599⟩,⟨Z1388,Z4100,Z1388,Z1388⟩,Z2034,Z2776⟩,⟨⟨Z847,Z3908,Z847,Z847⟩,⟨Z1520,Z4164,Z1520,Z1520⟩,Z2234,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3386,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1057,Z3988,Z1057,Z1057⟩,Z1722,Z2425⟩,⟨⟨Z468,Z3615,Z468,Z468⟩,⟨Z1269,Z4052,Z1269,Z1269⟩,Z1881,Z2659⟩,⟨⟨(R u70 Z674 70),Z3805,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1410,Z4116,Z1410,Z1410⟩,(R u57 Z2083 57),Z2804⟩,⟨⟨Z886,(R Z3924 u112 112),Z886,Z886⟩,Z1547,Z2263,(R u125 Z3155 125)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3445,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1102 70),(R Z4004 u115 115),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1749,(R u57 Z2493 57)⟩,⟨⟨Z510,Z3658,Z510,Z510⟩,⟨(R (R Z1320 u89 89) u122 122),Z4068,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u70 Z1938 70),Z2693⟩,⟨⟨(R u71 Z721 71),Z3861,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1434,(R Z4132 u112 112),Z1434,Z1434⟩,(R (R Z2164 u105 105) u122 122),Z2840⟩,⟨⟨Z916,Z3940,Z916,Z916⟩,Z1581,(R Z2301 u61 61),(R (R Z3262 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u64 Z3286 64),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z975,Z3960,Z975,Z975⟩,(R Z1636 u128 128),Z2348⟩,⟨⟨(R u1 Z379 1),Z3519,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1156 71),(R Z4024 u112 112),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1803,Z2583⟩,⟨⟨Z564,Z3722,Z564,Z564⟩,⟨Z1376,Z4088,Z1376,Z1376⟩,(R u71 Z1993 71),Z2755⟩,⟨⟨(R u1 Z795 1),Z3895,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1499,Z4152,Z1499,Z1499⟩,(R (R Z2222 u105 105) u123 123),(R Z2909 u128 128)⟩⟩,⟨⟨⟨Z161,Z3351,Z161,Z161⟩,⟨Z1011,Z3976,Z1011,Z1011⟩,Z1698,Z2388⟩,⟨⟨Z442,Z3577,Z442,Z442⟩,⟨Z1210,(R Z4040 u112 112),Z1210,Z1210⟩,Z1847,Z2647⟩,⟨⟨(R Z628 u69 69),Z3778,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1392,Z4104,Z1392,Z1392⟩,Z2043,Z2781⟩,⟨⟨Z858,Z3912,Z858,Z858⟩,Z1526,Z2238,(R (R Z3103 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3410,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1069 6),Z3992,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1730,(R Z2431 u112 112)⟩,⟨⟨Z477,Z3632,Z477,Z477⟩,⟨Z1283,Z4056,Z1283,Z1283⟩,(R Z1904 u69 69),Z2663⟩,⟨⟨Z686,Z3817,Z686,Z686⟩,⟨Z1414,Z4120,Z1414,Z1414⟩,Z2122,Z2811⟩,⟨⟨Z895,(R Z3928 u115 115),Z895,Z895⟩,Z1558,(R Z2271 u112 112),(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3469,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1113 7),Z4008,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1760,(R u57 Z2502 57)⟩,⟨⟨Z522,Z3670,Z522,Z522⟩,⟨Z1336,Z4072,Z1336,Z1336⟩,(R u70 Z1947 70),(R Z2697 u115 115)⟩,⟨⟨(R u71 Z729 71),Z3866,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R Z1450 u61 61),Z4136,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2170,(R Z2855 u115 115)⟩,⟨⟨Z926,Z3944,Z926,Z926⟩,Z1586,(R Z2324 u105 105),(R u64 Z3268 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2460640 ok2460640)
