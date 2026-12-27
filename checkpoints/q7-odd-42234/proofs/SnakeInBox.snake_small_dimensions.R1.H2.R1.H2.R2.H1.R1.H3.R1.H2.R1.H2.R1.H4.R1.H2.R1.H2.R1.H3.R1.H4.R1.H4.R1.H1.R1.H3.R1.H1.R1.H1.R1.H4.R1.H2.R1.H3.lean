import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2458786 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3211543) (lf 155653) (lf 155653)) (node (lf 100617059360931) (lf 16107372568) (lf 100617059360931) (lf 100617059360931)) (lf 140200686117023) (lf 6778806339)) (node (node (lf 1695879) (lf 3424579) (lf 1695879) (lf 1695879)) (node (lf 11879686309) (lf 117661166649416) (lf 11879686309) (lf 11879686309)) (lf 118211393151171) (lf 136904835915945)) (node (node (lf 84626873552489231146975240) (lf 3187075) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 12685090997) (lf 7449862223) (lf 69826438324303)) (node (node (lf 14966579351) (lf 12483354682) (lf 14966579351) (lf 14966579351)) (lf 105016045559979) (lf 52232909905947) (lf 2072701))) (node (node (node (lf 73733) (lf 3162407) (lf 73733) (lf 73733)) (node (lf 89464347826477860678582308) (lf 138549740404776) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 35738221944865) (lf 13134568226422339960868)) (node (node (lf 1812127763) (lf 3227993) (lf 1812127763) (lf 1812127763)) (node (lf 7449600047) (lf 139652339056726) (lf 7449600047) (lf 7449600047)) (lf 1044949476249747652) (lf 61030211084387)) (node (node (lf 102814874558611) (lf 1089543) (lf 102814874558611) (lf 102814874558611)) (lf 855785096552431766) (lf 14027432137) (lf 140203773485231)) (node (node (lf 2617548835) (lf 1966215) (lf 2617548835) (lf 2617548835)) (lf 68723570860085) (lf 8389369947) (lf 14093884496544365527102))) (node (node (node (lf 79791760533807327459983364) (lf 3309873) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8560118005452542083208) (lf 105565330604086) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 97322144410151951708749891) (lf 13208364209916567371814)) (node (node (lf 86321931657363) (lf 3359079) (lf 86321931657363) (lf 86321931657363)) (node (lf 11215908654132681342992) (lf 136354877866086) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 129206509478091) (lf 130857655943338)) (node (node (lf 6241394717) (lf 13422362629) (lf 6241394717) (lf 6241394717)) (lf 66524279119913) (lf 761925) (lf 132506789224625)) (node (node (lf 55528357437477) (lf 12483436602) (lf 55528357437477) (lf 55528357437477)) (lf 103916399665325) (lf 52232909938719) (lf 1974465))) (node (node (node (lf 1417349) (lf 3391803) (lf 1417349) (lf 1417349)) (node (lf 1053937981860438178) (lf 126456320278586) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1026930679425286276) (lf 66527500755017)) (node (node (lf 118207768879251) (lf 3309935) (lf 118207768879251) (lf 118207768879251)) (lf 3557187619) (lf 14027432139) (lf 130307900350669)) (node (node (lf 4228128799) (lf 16912449541) (lf 4228128799) (lf 4228128799)) (lf 106115288703129) (lf 122060220711062) (lf 138555109966004)) (node (node (lf 1368103) (lf 16644186232) (lf 1368103) (lf 1368103)) (lf 69823350956087) (lf 140202699612375) (lf 3195149)))) (node (node (node (node (lf 9518817198302440767492) (lf 3162395) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6715398561535624495238) (lf 98967321215016) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 140200551866543) (lf 6913024035)) (node (node (lf 927837191354318982) (lf 3195205) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 15906349229) (lf 128656283091016) (lf 15906349229) (lf 15906349229)) (lf 7896134315035445444742) (lf 132506789388457)) (node (node (lf 828750302635278484) (lf 3416479) (lf 828750302635278484) (lf 828750302635278484)) (lf 1499191) (lf 16040730831) (lf 13503516619794991923246)) (node (node (lf 35736342749209) (lf 13422878792) (lf 35736342749209) (lf 35736342749209)) (lf 104466222637226) (lf 104576584825608357357895706) (lf 1711436586065559612))) (node (node (node (lf 1122437) (lf 3424553) (lf 1122437) (lf 1122437)) (node (lf 97318121824421) (lf 105565196386356) (lf 97318121824421) (lf 97318121824421)) (lf 11806208975238511067168) (lf 15638241445)) (node (node (lf 5570256915) (lf 3539291) (lf 5570256915) (lf 5570256915)) (node (lf 16040468655) (lf 16107913306) (lf 16040468655) (lf 16040468655)) (lf 1044949476249747592) (lf 61030076801067)) (node (node (lf 120407194820755) (lf 10200743941) (lf 120407194820755) (lf 120407194820755)) (lf 31339772813353) (lf 712787) (lf 9372026984762366017710)) (node (node (lf 3422871587) (lf 16912539772) (lf 3422871587) (lf 3422871587)) (lf 35738221977629) (lf 8389369933) (lf 140203706269886))) (node (node (node (lf 7379454313395251101828) (lf 3277107) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 10994520702001000833058) (lf 125356540198966) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 111063963566275) (lf 128108608413863)) (node (node (lf 810733704834072708) (lf 3539303) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 106114751783081) (lf 136355146301546) (lf 106114751783081) (lf 106114751783081)) (lf 120410416439491) (lf 59930565189677)) (node (node (lf 85837127663781805736280084) (lf 14630469637) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 66524816023577) (lf 1531274456344330260) (lf 1007699)) (node (node (lf 88255274378863047984037892) (lf 13422960712) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115557138605) (lf 69825364418591) (lf 3195139))) (node (node (node (lf 918828892453732484) (lf 3277117) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 4094009387) (lf 138550948364346) (lf 4094009387) (lf 4094009387)) (lf 56629748359235) (lf 66527500738601)) (node (node (lf 100615985488019) (lf 3391859) (lf 100615985488019) (lf 100615985488019)) (lf 3691405331) (lf 14027432133) (lf 132507057823949)) (node (node (lf 6375596059) (lf 139271) (lf 6375596059) (lf 6375596059)) (lf 9150449853405433594024) (lf 8120885321) (lf 16712016057)) (node (node (lf 56628003282983) (lf 17046839422) (lf 56628003282983) (lf 56628003282983)) (lf 69823216705583) (lf 140202699579599) (lf 3326221)))) (node (node (node (node (lf 1204359) (lf 3490077) (lf 1204359) (lf 1204359)) (node (lf 26940786663461) (lf 109962437656616) (lf 26940786663461) (lf 26940786663461)) (lf 7084410014100092207262) (lf 59930162520101)) (node (node (lf 1187977) (lf 3227975) (lf 1187977) (lf 1187977)) (node (lf 3288719399) (lf 139651399532616) (lf 3288719399) (lf 3288719399)) (lf 1646665) (lf 132506789159081)) (node (node (lf 1269787) (lf 3539325) (lf 1269787) (lf 1269787)) (lf 11437233557518980268054) (lf 14966972615) (lf 140203907735783)) (node (node (lf 106113677910169) (lf 14630838362) (lf 106113677910169) (lf 106113677910169)) (lf 104466155389082) (lf 121510733373595) (lf 16980484285))) (node (node (node (lf 73735) (lf 3195179) (lf 73735) (lf 73735)) (node (lf 128105521160359) (lf 125356405981236) (lf 128105521160359) (lf 128105521160359)) (lf 12953559217) (lf 1062977070777794724)) (node (node (lf 10403111059) (lf 3342687) (lf 10403111059) (lf 10403111059)) (node (lf 12819226791) (lf 126459138850916) (lf 12819226791) (lf 12819226791)) (lf 58829174300739) (lf 109412288176132714901618730)) (node (node (lf 981871590655615122) (lf 12080021509) (lf 981871590655615122) (lf 981871590655615122)) (lf 35737953558553) (lf 6107619411) (lf 9372022478413690945710)) (node (node (lf 11476967587) (lf 10201735192) (lf 11476967587) (lf 11476967587)) (lf 68723570810925) (lf 14832853149) (lf 2089201))) (node (node (node (lf 368669) (lf 3473717) (lf 368669) (lf 368669)) (node (lf 102815948431523) (lf 136351656640566) (lf 102815948431523) (lf 102815948431523)) (lf 6778626117) (lf 1071984270166769830)) (node (node (lf 47830836387863) (lf 3441003) (lf 47830836387863) (lf 47830836387863)) (node (lf 132504104607917) (lf 16913399932) (lf 132504104607917) (lf 132504104607917)) (lf 981897982156300482) (lf 68726792429613)) (node (node (lf 14832345243) (lf 15435874309) (lf 14832345243) (lf 14832345243)) (lf 101717107974297) (lf 52232641470535) (lf 679987)) (node (node (lf 125905692565667) (lf 14630920282) (lf 125905692565667) (lf 125905692565667)) (lf 9298023808194401632412) (lf 17114587355) (lf 3350935))) (node (node (node (lf 385055) (lf 3350935) (lf 385055) (lf 385055)) (node (lf 7315267629) (lf 119859653066816) (lf 7315267629) (lf 7315267629)) (lf 56630687948871) (lf 132506789404901)) (node (node (lf 6715326495144419672198) (lf 3252619) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1482805) (lf 15906611405) (lf 9298240007368016167116)) (node (node (lf 86441664369572614550798358) (lf 10201653272) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 34638710399027) (lf 991257) (lf 8389615707)) (node (node (lf 88858040197222780681601030) (lf 102264782405656) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 96111964126363120197550110) (lf 1827025) (lf 3260687)))) (node (node (node (node (lf 1597587) (lf 3211553) (lf 1597587) (lf 1597587)) (node (lf 57727649128487) (lf 126455112319016) (lf 57727649128487) (lf 57727649128487)) (lf 9371810785588483047582) (lf 13134568226422340206660)) (node (node (lf 1204243) (lf 3342667) (lf 1204243) (lf 1204243)) (node (lf 4228243499) (lf 128657222615126) (lf 4228243499) (lf 4228243499)) (lf 114912455614601) (lf 9150634525732254580904)) (node (node (lf 10404224882845128286226) (lf 3441023) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105015642742935) (lf 114912858317001) (lf 140203773485287)) (node (node (lf 10805813401) (lf 15436144742) (lf 10805813401) (lf 10805813401)) (lf 35738222026781) (lf 122060556427418) (lf 1720444884832075870))) (node (node (node (lf 1122439) (lf 3178801) (lf 1122439) (lf 1122439)) (node (lf 128105521225897) (lf 136351522422836) (lf 128105521225897) (lf 128105521225897)) (lf 4765294659) (lf 61029942616103)) (node (node (lf 1946361877) (lf 3424613) (lf 1946361877) (lf 1946361877)) (node (lf 1450033) (lf 138553766936676) (lf 1450033) (lf 1450033)) (lf 12175328513094859710530) (lf 130857723322570)) (node (node (lf 4093878299) (lf 12482723845) (lf 4093878299) (lf 4093878299)) (lf 35737953542185) (lf 679957) (lf 16175177937)) (node (node (lf 29139809902627) (lf 12080783412) (lf 29139809902627) (lf 29139809902627)) (lf 106115557187765) (lf 16980353181) (lf 2072769))) (node (node (node (lf 1286289) (lf 3424567) (lf 1286289) (lf 1286289)) (node (lf 129204361715875) (lf 109963645616186) (lf 129204361715875) (lf 129204361715875)) (lf 125907840311491) (lf 1908841)) (node (node (lf 84022336846697872777953286) (lf 3309933) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8855301943827497320592) (lf 139654889193596) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 7315497035) (lf 139104396091627)) (node (node (lf 14832607389) (lf 1966085) (lf 14832607389) (lf 14832607389)) (lf 101717107875993) (lf 14899929286) (lf 2039989)) (node (node (lf 8412490009117514285188) (lf 15704342545) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 35738356244511) (lf 14967038111) (lf 3383707))) (node (node (node (lf 1433745) (lf 3473729) (lf 1433745) (lf 1433745)) (node (lf 11879686315) (lf 16107700288) (lf 11879686315) (lf 11879686315)) (lf 127007083520195) (lf 136905372803303)) (node (node (lf 1677910037) (lf 3449251) (lf 1677910037) (lf 1677910037)) (lf 11363464596172608782356) (lf 6375989323) (lf 1957999)) (node (node (lf 10671579287) (lf 12080701492) (lf 10671579287) (lf 10671579287)) (lf 94905178124558541550665754) (lf 52233044189259) (lf 8523833403)) (node (node (lf 127004935774371) (lf 119856968712216) (lf 127004935774371) (lf 127004935774371)) (lf 140200686117051) (lf 1810593) (lf 3522835))))) (node (node (node (node (node (lf 286739) (lf 3227927) (lf 286739) (lf 286739)) (node (lf 127005338427555) (lf 136349643374616) (lf 127005338427555) (lf 127005338427555)) (lf 105015911309487) (lf 6778806307)) (node (node (lf 1433759) (lf 3457347) (lf 1433759) (lf 1433759)) (node (lf 12685025453) (lf 119860189937736) (lf 12685025453) (lf 12685025453)) (lf 127007486173379) (lf 128108608430249)) (node (node (lf 88520954929301) (lf 3219847) (lf 88520954929301) (lf 88520954929301)) (lf 12416622757) (lf 14027448523) (lf 69826438324271)) (node (node (lf 14966841503) (lf 12885426183) (lf 14966841503) (lf 14966841503)) (lf 105016045559963) (lf 52232909840411) (lf 68726792364093))) (node (node (node (lf 172037) (lf 3227943) (lf 172037) (lf 172037)) (node (lf 89464347826474012186542088) (lf 139649252048936) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 96716463925156082222497824) (lf 15906709733)) (node (node (lf 3422740499) (lf 3359067) (lf 3422740499) (lf 3422740499)) (node (lf 11879702699) (lf 125358956118106) (lf 11879702699) (lf 11879702699)) (lf 936859236700815496) (lf 61030211084363)) (node (node (lf 120407060603027) (lf 139269) (lf 120407060603027) (lf 120407060603027)) (lf 104465886920854) (lf 132505178579145) (lf 140203773452495)) (node (node (lf 2885984291) (lf 16643981319) (lf 2885984291) (lf 2885984291)) (lf 68723570860077) (lf 6241869853) (lf 17114718431))) (node (node (node (lf 110512261243017) (lf 3162419) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560118009301034123400) (lf 109963377180726) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 13356277955) (lf 13208337187768711561254)) (node (node (lf 99516071190675) (lf 3408231) (lf 99516071190675) (lf 99516071190675)) (node (lf 97318524526761) (lf 138553901154406) (lf 97318524526761) (lf 97318524526761)) (lf 120410282221763) (lf 1941613)) (node (node (lf 4093878293) (lf 13422862408) (lf 4093878293) (lf 4093878293)) (lf 66524279119897) (lf 761877) (lf 16174948529)) (node (node (lf 55528894308389) (lf 12885426193) (lf 55528894308389) (lf 55528894308389)) (lf 103916399665309) (lf 69825364451407) (lf 1144052860462170304))) (node (node (node (lf 1417373) (lf 3440955) (lf 1417373) (lf 1417373)) (node (lf 1417261) (lf 128655343566906) (lf 1417261) (lf 1417261)) (lf 1026932878448541828) (lf 66527500754985)) (node (node (lf 100615985504407) (lf 3342703) (lf 100615985504407) (lf 100615985504407)) (lf 3557187603) (lf 13758980293) (lf 130307900350637)) (node (node (lf 6375612447) (lf 16912523388) (lf 6375612447) (lf 6375612447)) (lf 101716973658265) (lf 712777) (lf 2039929)) (node (node (lf 30239321546787) (lf 16912449553) (lf 30239321546787) (lf 30239321546787)) (lf 69823350956079) (lf 122610245099679) (lf 3244301)))) (node (node (node (node (lf 1204357) (lf 3195163) (lf 1204357) (lf 1204357)) (node (lf 8486285992611741450374) (lf 100066832859176) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 140200551866527) (lf 7181459523)) (node (node (lf 139273) (lf 3227973) (lf 139273) (lf 139273)) (node (lf 8707709976289488486564) (lf 16107765832) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8486430125394151096454) (lf 128108474212521)) (node (node (lf 828746454143238280) (lf 3441021) (lf 828746454143238280) (lf 828746454143238280)) (lf 34638441930791) (lf 13893198023) (lf 132507192090855)) (node (node (lf 35736342732825) (lf 14362001415) (lf 35736342732825) (lf 35736342732825)) (lf 104466222637210) (lf 104576584816600607743361050) (lf 14020088513050138345532))) (node (node (node (lf 1220741) (lf 3457321) (lf 1220741) (lf 1220741)) (node (lf 97318121824393) (lf 109963242962996) (lf 97318121824393) (lf 97318121824393)) (lf 11806208974138999439392) (lf 128108474179749)) (node (node (lf 82814444134824463330082835) (lf 3211615) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11745452199) (lf 136354072559706) (lf 11745452199) (lf 11745452199)) (lf 1044949476249731208) (lf 109412288176133265261609034)) (node (node (lf 120409073901723) (lf 10201636888) (lf 120409073901723) (lf 120409073901723)) (lf 31339772813337) (lf 745555) (lf 8855513644349823500462)) (node (node (lf 3422904355) (lf 17046683655) (lf 3422904355) (lf 3422904355)) (lf 68723839311925) (lf 8389369885) (lf 17114833137))) (node (node (node (lf 237585) (lf 3375413) (lf 237585) (lf 237585)) (node (lf 10994736874783114616866) (lf 126456051843126) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1613893) (lf 131407143297191)) (node (node (lf 1237015) (lf 3228009) (lf 1237015) (lf 1237015)) (node (lf 132503030849705) (lf 138554169589866) (lf 132503030849705) (lf 132503030849705)) (lf 129206509461699) (lf 68726792478797)) (node (node (lf 10805813403) (lf 14630821978) (lf 10805813403) (lf 10805813403)) (lf 66524279021593) (lf 1761367) (lf 1007667)) (node (node (lf 95119098552483) (lf 14362001425) (lf 95119098552483) (lf 95119098552483)) (lf 106115557138589) (lf 12913148743045081579550) (lf 3219847))) (node (node (node (lf 253969) (lf 3162431) (lf 253969) (lf 253969)) (node (lf 7315234859) (lf 139650460008506) (lf 7315234859) (lf 7315234859)) (lf 56630151028807) (lf 57731139051561)) (node (node (lf 118208171532435) (lf 3424627) (lf 118208171532435) (lf 118208171532435)) (lf 3959840803) (lf 15906513101) (lf 132507057823917)) (node (node (lf 4228112407) (lf 1105937) (lf 4228112407) (lf 4228112407)) (lf 9150449853405433594008) (lf 8120885273) (lf 16712016057)) (node (node (lf 56628540153895) (lf 92369177608216) (lf 56628540153895) (lf 56628540153895)) (lf 69823216705567) (lf 140202699579551) (lf 3162383)))) (node (node (node (node (lf 1335431) (lf 3522845) (lf 1335431) (lf 1335431)) (node (lf 31338833174565) (lf 117659019165736) (lf 31338833174565) (lf 31338833174565)) (lf 9371810785588751548590) (lf 59930430971973)) (node (node (lf 1319057) (lf 3162443) (lf 1319057) (lf 1319057)) (node (lf 4228259887) (lf 119861129461846) (lf 4228259887) (lf 4228259887)) (lf 114912455614661) (lf 136904835670185)) (node (node (lf 50031738724379) (lf 3359103) (lf 50031738724379) (lf 50031738724379)) (lf 11437260579666835849238) (lf 16040714439) (lf 132507192058063)) (node (node (lf 10805829785) (lf 15301640199) (lf 10805829785) (lf 10805829785)) (lf 1548349) (lf 122610245001371) (lf 16980484317))) (node (node (node (lf 188423) (lf 3244331) (lf 188423) (lf 188423)) (node (lf 128104984289445) (lf 126455917625396) (lf 128104984289445) (lf 128104984289445)) (lf 12953559201) (lf 1892455)) (node (node (lf 84672462880915) (lf 3514795) (lf 84672462880915) (lf 84672462880915)) (node (lf 16040452263) (lf 128658162139236) (lf 16040452263) (lf 16040452263)) (lf 58829979639883) (lf 131407546245323)) (node (node (lf 1286173) (lf 12080685108) (lf 1286173) (lf 1286173)) (lf 66524816023607) (lf 6107586627) (lf 16175194345)) (node (node (lf 11476983971) (lf 11274616849) (lf 11476983971) (lf 11476983971)) (lf 68723570810909) (lf 139103053766861) (lf 2089153))) (node (node (node (lf 630813) (lf 3522869) (lf 630813) (lf 630813)) (node (lf 129204227498147) (lf 138550679928886) (lf 129204227498147) (lf 129204227498147)) (lf 97926681079912863791333380) (lf 127558852591782)) (node (node (lf 47832447000599) (lf 3457387) (lf 47832447000599) (lf 47832447000599)) (node (lf 132504104607913) (lf 17047617662) (lf 132504104607913) (lf 132504104607913)) (lf 1053955576194228418) (lf 13429720636300764741676)) (node (node (lf 10805813397) (lf 15436128358) (lf 10805813397) (lf 10805813397)) (lf 136901614297269) (lf 52232641372183) (lf 1666398938913718322)) (node (node (lf 99517413531813) (lf 15301640209) (lf 99517413531813) (lf 99517413531813)) (lf 9298023808193998979228) (lf 14967070879) (lf 3449251))) (node (node (node (lf 647215) (lf 3375425) (lf 647215) (lf 647215)) (node (lf 4094009381) (lf 125357211287616) (lf 4094009381) (lf 4094009381)) (lf 98530627489893313900199942) (lf 136904835916005)) (node (node (lf 7895918115861830975622) (lf 3375481) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 29140480991253) (lf 8707854109071898132676) (lf 9298240007368016167084)) (node (node (lf 10805829787) (lf 11274616839) (lf 10805829787) (lf 10805829787)) (lf 34638710399003) (lf 8120770585) (lf 8389615675)) (node (node (lf 88859811084653856798556166) (lf 105563317338136) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115691405495) (lf 14966988961) (lf 3293455)))) (node (node (node (node (lf 1597603) (lf 3277089) (lf 1597603) (lf 1597603)) (node (lf 57728185999399) (lf 128654135607336) (lf 57728185999399) (lf 57728185999399)) (lf 9371806279240076607646) (lf 13134568226422340206628)) (node (node (lf 1543675923) (lf 3391829) (lf 1543675923) (lf 1543675923)) (node (lf 7449468971) (lf 16107880534) (lf 7449468971) (lf 7449468971)) (lf 128106595147913) (lf 9150666052579047833768)) (node (node (lf 10404368998033204142098) (lf 3473791) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 104465954168998) (lf 14027448521) (lf 131407411994831)) (node (node (lf 12953329817) (lf 15704342535) (lf 12953329817) (lf 12953329817)) (lf 68723839311931) (lf 120960977551514) (lf 1720444884832075838))) (node (node (node (lf 1237127) (lf 3211569) (lf 1237127) (lf 1237127)) (node (lf 6789194545579406164104) (lf 138550545711156) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5033730115) (lf 61029808365607)) (node (node (lf 3556974613) (lf 3457381) (lf 3556974613) (lf 3556974613)) (node (lf 35737416622121) (lf 139653278580836) (lf 35737416622121) (lf 35737416622121)) (lf 12175328519692063703115) (lf 130857723322538)) (node (node (lf 6241361947) (lf 12483338298) (lf 6241361947) (lf 6241361947)) (lf 35737953542169) (lf 6241804357) (lf 16175177905)) (node (node (lf 55528088969251) (lf 12214255633) (lf 55528088969251) (lf 55528088969251)) (lf 106115557187757) (lf 1135028616763637916) (lf 2040049))) (node (node (node (lf 1417361) (lf 3473719) (lf 1417361) (lf 1417361)) (node (lf 129205167055019) (lf 117660227125306) (lf 129205167055019) (lf 129205167055019)) (lf 125907840344261) (lf 66527500755045)) (node (node (lf 84023517438318590189256710) (lf 3342701) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 8855301943827497287824) (lf 6241755205) (lf 132507057873101)) (node (node (lf 1302559) (lf 1966213) (lf 1302559) (lf 1302559)) (lf 136901614297257) (lf 14899929238) (lf 2072805)) (node (node (lf 8412526037914533249156) (lf 1966097) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 69823350956091) (lf 17114587343) (lf 3211529))) (node (node (node (lf 1695889) (lf 3522881) (lf 1695889) (lf 1695889)) (node (lf 11611234469) (lf 136352327729216) (lf 11611234469) (lf 11611234469)) (lf 118211393167559) (lf 132506789404873)) (node (node (lf 2214797335) (lf 3473785) (lf 2214797335) (lf 2214797335)) (lf 11363446580124630417428) (lf 7449731147) (lf 69826438324327)) (node (node (lf 12819095707) (lf 12214255623) (lf 12819095707) (lf 12819095707)) (lf 94905178124558541550600218) (lf 52233044189211) (lf 8255266907)) (node (node (lf 100617059377319) (lf 125354526933016) (lf 100617059377319) (lf 100617059377319)) (lf 106115691372719) (lf 122060556337312) (lf 3178773))))) (node (node (node (node (node (lf 548883) (lf 3277079) (lf 548883) (lf 548883)) (node (lf 127005875298467) (lf 138548666662936) (lf 127005875298467) (lf 127005875298467)) (lf 105015911309471) (lf 7181492323)) (node (node (lf 1695903) (lf 3490115) (lf 1695903) (lf 1695903)) (node (lf 12684992677) (lf 125357748158536) (lf 12684992677) (lf 12684992677)) (lf 127008023044291) (lf 136905372803301)) (node (node (lf 101715631349911) (lf 3375485) (lf 101715631349911) (lf 101715631349911)) (lf 12148056213) (lf 14027448519) (lf 69826438291535)) (node (node (lf 8191210140627843104918) (lf 12886007872) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103916399583387) (lf 104576584825608357357961290) (lf 1711436586065690716))) (node (node (node (lf 303109) (lf 3309863) (lf 303109) (lf 303109)) (node (lf 89464347826477860678582280) (lf 100067638165556) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 11806208975238779568176) (lf 130307766132933)) (node (node (lf 5570224147) (lf 3391835) (lf 5570224147) (lf 5570224147)) (node (lf 11879702695) (lf 126458467762266) (lf 11879702695) (lf 11879702695)) (lf 8560226109437932765320) (lf 61030211084331)) (node (node (lf 120409073885339) (lf 1089553) (lf 120409073885339) (lf 120409073885339)) (lf 1515577) (lf 16174948557) (lf 140203773452463)) (node (node (lf 6644080675) (lf 16644104312) (lf 6644080675) (lf 6644080675)) (lf 68723570860061) (lf 68725718605901) (lf 17114718399))) (node (node (node (lf 6198790635083801870468) (lf 3195187) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8560118009301034107016) (lf 117659958689846) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13624713411) (lf 13208364209916567142438)) (node (node (lf 99516339658901) (lf 3424615) (lf 99516339658901) (lf 99516339658901)) (node (lf 106114751783085) (lf 139653412798566) (lf 106114751783085) (lf 106114751783085)) (lf 129206375243971) (lf 68726792478821)) (node (node (lf 6241361941) (lf 14362001413) (lf 6241361941) (lf 6241361941)) (lf 35737953443865) (lf 565269) (lf 8892402629997261095088)) (node (node (lf 55528894341157) (lf 12886089792) (lf 55528894341157) (lf 55528894341157)) (lf 139100906021037) (lf 69825364451359) (lf 3162371))) (node (node (node (lf 1679517) (lf 3522875) (lf 1679517) (lf 1679517)) (node (lf 3288703019) (lf 16107651130) (lf 3288703019) (lf 3288703019)) (lf 1026932878649892996) (lf 57731273269289)) (node (node (lf 118208171548823) (lf 3482023) (lf 118208171548823) (lf 118208171548823)) (lf 3959873587) (lf 14832738507) (lf 139104127639757)) (node (node (lf 2080595991) (lf 17046683653) (lf 2080595991) (lf 2080595991)) (lf 106115288604825) (lf 991319) (lf 206716307046456)) (node (node (lf 56627600613411) (lf 16912621692) (lf 56627600613411) (lf 56627600613411)) (lf 69823350956063) (lf 140202699612367) (lf 3260685)))) (node (node (node (node (lf 1335429) (lf 3244315) (lf 1335429) (lf 1335429)) (node (lf 8486322024707295297670) (lf 102265856147496) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 140200551833775) (lf 1876069)) (node (node (lf 270353) (lf 3342661) (lf 270353) (lf 270353)) (node (lf 1433647) (lf 136352864600136) (lf 1433647) (lf 1433647)) (lf 8486466157489772093574) (lf 136905372803273)) (node (node (lf 828750302635278472) (lf 3473789) (lf 828750302635278472) (lf 828750302635278472)) (lf 11437260579666835947558) (lf 14966972619) (lf 132507192090831)) (node (node (lf 10625473221738958618640) (lf 14362402902) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 855787295844155546) (lf 122610379350219) (lf 14020088513050138345532))) (node (node (node (lf 1351813) (lf 3522857) (lf 1351813) (lf 1351813)) (node (lf 128104984289447) (lf 117659824472116) (lf 128104984289447) (lf 128104984289447)) (lf 12953575609) (lf 15906676933)) (node (node (lf 10134659219) (lf 3277151) (lf 10134659219) (lf 10134659219)) (node (lf 12819226795) (lf 138553095848026) (lf 12819226795) (lf 12819226795)) (lf 1663051) (lf 109412288176133265261609002)) (node (node (lf 120409073868947) (lf 11274616837) (lf 120409073868947) (lf 120409073868947)) (lf 66524279136309) (lf 680003) (lf 9372026984762365821102)) (node (node (lf 6644129827) (lf 17046757502) (lf 6644129827) (lf 6644129827)) (lf 68723839311917) (lf 14832853197) (lf 2089213))) (node (node (node (lf 368657) (lf 3391797) (lf 368657) (lf 368657)) (node (lf 102816082665643) (lf 128655075131446) (lf 102816082665643) (lf 102816082665643)) (lf 6778560579) (lf 130857454854342)) (node (node (lf 30238247673875) (lf 3359083) (lf 30238247673875) (lf 30238247673875)) (node (lf 106114751766697) (lf 139653681234026) (lf 106114751766697) (lf 106114751766697)) (lf 129207314800843) (lf 68726792478765)) (node (node (lf 10537361557) (lf 15301640197) (lf 10537361557) (lf 10537361557)) (lf 106115288719541) (lf 6376054855) (lf 811091)) (node (node (lf 99517145063587) (lf 14362484822) (lf 99517145063587) (lf 99517145063587)) (lf 9298023808194401697964) (lf 14967070935) (lf 3227907))) (node (node (node (lf 385041) (lf 3277119) (lf 385041) (lf 385041)) (node (lf 3288703013) (lf 109964048269376) (lf 3288703013) (lf 3288703013)) (lf 56630687899719) (lf 66527500509225)) (node (node (lf 118209782145171) (lf 3473779) (lf 118209782145171) (lf 118209782145171)) (lf 3959840787) (lf 14832738501) (lf 139104396091597)) (node (node (lf 6375596055) (lf 1187975) (lf 6375596055) (lf 6375596055)) (lf 9150449853405299277976) (lf 991305) (lf 8523849851)) (node (node (lf 56628540137507) (lf 98966247473176) (lf 56628540137507) (lf 56628540137507)) (lf 69823216672815) (lf 9371950412022486253726) (lf 3211535)))) (node (node (node (node (lf 1597575) (lf 3522847) (lf 1597575) (lf 1597575)) (node (lf 57727112241189) (lf 119858042454056) (lf 57727112241189) (lf 57727112241189)) (lf 9371810785588751548574) (lf 59930430971941)) (node (node (lf 1450129) (lf 3195211) (lf 1450129) (lf 1450129)) (node (lf 7449485359) (lf 125358687682646) (lf 7449485359) (lf 7449485359)) (lf 128106595147973) (lf 9150666052579048063176)) (node (node (lf 50031738740763) (lf 3383707) (lf 50031738740763) (lf 50031738740763)) (lf 11437260579116744491030) (lf 16040845519) (lf 132507192058031)) (node (node (lf 12953329823) (lf 15301927012) (lf 12953329823) (lf 12953329823)) (lf 35738222026805) (lf 122060556427466) (lf 2089087))) (node (node (node (lf 319495) (lf 3260715) (lf 319495) (lf 319495)) (node (lf 101716168319113) (lf 128654940913716) (lf 101716168319113) (lf 101716168319113)) (lf 7121298999747529801888) (lf 61029942616163)) (node (node (lf 1220629) (lf 3375461) (lf 1220629) (lf 1220629)) (node (lf 16040583343) (lf 16107995236) (lf 16040583343) (lf 16040583343)) (lf 58829979607107) (lf 130307900137643)) (node (node (lf 2214830107) (lf 12214255621) (lf 2214830107) (lf 2214830107)) (lf 66524279136297) (lf 6107586579) (lf 16175177961)) (node (node (lf 93469629776035) (lf 11275477032) (lf 93469629776035) (lf 93469629776035)) (lf 95507501207548606221221916) (lf 139103053766813) (lf 2072817))) (node (node (node (lf 630829) (lf 3359031) (lf 630829) (lf 630829)) (node (lf 129205167038635) (lf 139650191573046) (lf 129205167038635) (lf 129205167038635)) (lf 112713432342723) (lf 1071984270166769830)) (node (node (lf 47832446984211) (lf 3178861) (lf 47832446984211) (lf 47832446984211)) (node (lf 7084346957107568115856) (lf 138555109113976) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1053962173398221003) (lf 13429788191944845393964)) (node (node (lf 12684861589) (lf 15704342533) (lf 12684861589) (lf 12684861589)) (lf 106115288719529) (lf 12617996332616565440534) (lf 2072825)) (node (node (lf 125905692598437) (lf 15435874321) (lf 125905692598437) (lf 125905692598437)) (lf 1564735) (lf 14967038159) (lf 3482023))) (node (node (node (lf 9961593105864873607174) (lf 3408193) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 7315234853) (lf 126456722931776) (lf 7315234853) (lf 7315234853)) (lf 113812943986883) (lf 128108608659657)) (node (node (lf 7896026205551422750854) (lf 3408249) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 31339638464533) (lf 1695823) (lf 9298226494919463764140)) (node (node (lf 10805829783) (lf 11275395112) (lf 10805829783) (lf 10805829783)) (lf 34638576115755) (lf 1549304248285069336) (lf 8523833451)) (node (node (lf 96218610196643) (lf 109961363914776) (lf 96218610196643) (lf 96218610196643)) (lf 106115691405487) (lf 1826977) (lf 3326223)))) (node (node (node (node (lf 873787397950718084) (lf 3178789) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 57727649128485) (lf 16107503656) (lf 57727649128485) (lf 57727649128485)) (lf 1581121) (lf 13134550210374361710628)) (node (node (lf 1812111379) (lf 3424597) (lf 1812111379) (lf 1812111379)) (node (lf 4228243495) (lf 136353804124246) (lf 4228243495) (lf 4228243495)) (lf 128107132035269) (lf 9150666052578913616040)) (node (node (lf 102815008792731) (lf 3539327) (lf 102815008792731) (lf 102815008792731)) (lf 104465954168982) (lf 132505178595529) (lf 131407411994799)) (node (node (lf 7084274890716363292816) (lf 15704580202) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 33539064504365) (lf 122060489179290) (lf 1720444884831944766))) (node (node (node (lf 1368199) (lf 3244337) (lf 1368199) (lf 1368199)) (node (lf 8560118009301034123428) (lf 139650057355316) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5033746499) (lf 61029808136231)) (node (node (lf 3557007381) (lf 3506533) (lf 3557007381) (lf 3557007381)) (node (lf 35737416605737) (lf 128658296356966) (lf 35737416605737) (lf 35737416605737)) (lf 113813212455107) (lf 1071986469458493610)) (node (node (lf 2214830101) (lf 12885426181) (lf 2214830101) (lf 2214830101)) (lf 66524816023605) (lf 6241804309) (lf 16175145169)) (node (node (lf 55528894275619) (lf 12215001142) (lf 55528894275619) (lf 55528894275619)) (lf 106115557187741) (lf 1826911) (lf 16712081601))) (node (node (node (lf 1679505) (lf 3522871) (lf 1679505) (lf 1679505)) (node (lf 129205167022243) (lf 119859250413626) (lf 129205167022243) (lf 129205167022243)) (lf 918844288368394372) (lf 57731273498697)) (node (node (lf 87421443301523) (lf 3211631) (lf 87421443301523) (lf 87421443301523)) (lf 3691421747) (lf 7315497029) (lf 132507057873069)) (node (node (lf 2214846491) (lf 16643981317) (lf 2214846491) (lf 2214846491)) (lf 136901614297241) (lf 14430027926) (lf 2072757)) (node (node (lf 8412526040113556504708) (lf 1966225) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 35738356211759) (lf 17114587295) (lf 3227913))) (node (node (node (lf 1302663) (lf 3547567) (lf 1302663) (lf 1302663)) (node (lf 12684992683) (lf 138551351017536) (lf 12684992683) (lf 12684992683)) (lf 127007486189767) (lf 132506789404841)) (node (node (lf 2214797333) (lf 3506553) (lf 2214797333) (lf 2214797333)) (lf 11363464594523139899412) (lf 6375989319) (lf 61030076833871)) (node (node (lf 14966579355) (lf 12214919222) (lf 14966579355) (lf 14966579355)) (lf 94905178115550791936065562) (lf 51133398278171) (lf 8255266875)) (node (node (lf 127005338443943) (lf 126454038577176) (lf 127005338443943) (lf 127005338443943)) (lf 106115691372703) (lf 6913040483) (lf 3227925))))) (node (node (node (node (node (lf 548899) (lf 3490073) (lf 548899) (lf 548899)) (node (lf 127005875364007) (lf 139648178307096) (lf 127005875364007) (lf 127005875364007)) (lf 140200551866551) (lf 6913024067)) (node (node (lf 1695919) (lf 3178821) (lf 1695919) (lf 1695919)) (node (lf 15906218149) (lf 126457259802696) (lf 15906218149) (lf 15906218149)) (lf 127008023109831) (lf 132506789388489)) (node (node (lf 720660063086346376) (lf 3391869) (lf 720660063086346376) (lf 720660063086346376)) (lf 846777897163456660) (lf 14966989007) (lf 69826438291503)) (node (node (lf 1318945) (lf 13422362631) (lf 1318945) (lf 1318945)) (lf 105015911211163) (lf 104576584825608357357961242) (lf 1711436586065690684))) (node (node (node (lf 565253) (lf 3408169) (lf 565253) (lf 565253)) (node (lf 89464347826477860678565896) (lf 102266661453876) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 11806208975238779568160) (lf 15638241477)) (node (node (lf 3422773267) (lf 3440987) (lf 3422773267) (lf 3422773267)) (node (lf 12819243183) (lf 128657491050586) (lf 12819243183) (lf 12819243183)) (lf 1044945627757707400) (lf 59930565173291)) (node (node (lf 102815008776339) (lf 1187973) (lf 102815008776339) (lf 102815008776339)) (lf 35737953558581) (lf 16174948553) (lf 9372026984762366017742)) (node (node (lf 2886000675) (lf 16912449543) (lf 2886000675) (lf 2886000675)) (lf 35738221977645) (lf 68725718605853) (lf 17114587327))) (node (node (node (lf 7379382255801213173892) (lf 3227955) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1400875) (lf 119858981978166) (lf 1400875) (lf 1400875)) (lf 13624729795) (lf 13208364209366475784230)) (node (node (lf 702645114753925252) (lf 3457383) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 132503030849709) (lf 16108044394) (lf 132503030849709) (lf 132503030849709)) (lf 129207314784459) (lf 59930565189709)) (node (node (lf 6241624093) (lf 14362386518) (lf 6241624093) (lf 6241624093)) (lf 66524816023593) (lf 6241689621) (lf 1007715)) (node (node (lf 88253503491431971867082756) (lf 13422362641) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139100906021021) (lf 69825364418639) (lf 3187075))) (node (node (node (lf 1679533) (lf 3178813) (lf 1679533) (lf 1679533)) (node (lf 3020251173) (lf 136351925076026) (lf 3020251173) (lf 3020251173)) (lf 1630279) (lf 66527500738633)) (node (node (lf 118209782161559) (lf 3359091) (lf 118209782161559) (lf 118209782161559)) (lf 3691405347) (lf 15906480331) (lf 139104127639725)) (node (node (lf 4228112411) (lf 17046741118) (lf 4228112411) (lf 4228112411)) (lf 136901614182553) (lf 712729) (lf 2040041)) (node (node (lf 30239724216359) (lf 17046683665) (lf 30239724216359) (lf 30239724216359)) (lf 69823216705591) (lf 140202699612319) (lf 3293453)))) (node (node (node (node (lf 1597573) (lf 3277083) (lf 1597573) (lf 1597573)) (node (lf 1384489) (lf 105564391079976) (lf 1384489) (lf 1384489)) (lf 140200551833759) (lf 59930430972003)) (node (node (lf 401425) (lf 3211591) (lf 401425) (lf 401425)) (node (lf 3288719403) (lf 138551887888456) (lf 3288719403) (lf 3288719403)) (lf 8486466157489704943750) (lf 136905372803241)) (node (node (lf 828750302635262088) (lf 3506557) (lf 828750302635262088) (lf 828750302635262088)) (lf 11437260579666835947542) (lf 16040714443) (lf 132507192090799)) (node (node (lf 10805829789) (lf 14630469639) (lf 10805829789) (lf 10805829789)) (lf 103366643761306) (lf 122610379350171) (lf 1711436585126035516))) (node (node (node (lf 1613957) (lf 3162411) (lf 1613957) (lf 1613957)) (node (lf 101716168335497) (lf 119858847760436) (lf 101716168335497) (lf 101716168335497)) (lf 106115691323553) (lf 15906676901)) (node (node (lf 10403094675) (lf 3318163) (lf 10403094675) (lf 10403094675)) (node (lf 16040452267) (lf 139652607492186) (lf 16040452267) (lf 16040452267)) (lf 58829979623499) (lf 109412288167125515646877738)) (node (node (lf 837756402579759250) (lf 11275378728) (lf 837756402579759250) (lf 837756402579759250)) (lf 35737953558569) (lf 679955) (lf 9372026984762097385646)) (node (node (lf 11208532131) (lf 10200743953) (lf 11208532131) (lf 11208532131)) (lf 68723839311901) (lf 16980353243) (lf 2089209))) (node (node (node (lf 630801) (lf 3424565) (lf 630801) (lf 630801)) (node (lf 129204361732267) (lf 16107618358) (lf 129204361732267) (lf 129204361732267)) (lf 6778593349) (lf 130857454854310)) (node (node (lf 30238650343447) (lf 3391851) (lf 30238650343447) (lf 30238650343447)) (node (lf 132503030833321) (lf 16644964472) (lf 132503030833321) (lf 132503030833321)) (lf 129207314768067) (lf 68726792429645)) (node (node (lf 12684861595) (lf 15301910628) (lf 12684861595) (lf 12684861595)) (lf 101717107974313) (lf 6376054807) (lf 811059)) (node (node (lf 125905424130211) (lf 14630469649) (lf 125905424130211) (lf 125905424130211)) (lf 9298023808194401697948) (lf 14967070927) (lf 3260675))) (node (node (node (lf 647185) (lf 3309887) (lf 647185) (lf 647185)) (node (lf 4094042157) (lf 117660629778496) (lf 4094042157) (lf 4094042157)) (lf 56630687883331) (lf 13282196222757233557544)) (node (node (lf 118209782210711) (lf 3539315) (lf 118209782210711) (lf 118209782210711)) (lf 92484965266054652776169490) (lf 15906480325) (lf 139104396091565)) (node (node (lf 6375858207) (lf 10200743943) (lf 6375858207) (lf 6375858207)) (lf 1531963) (lf 598041) (lf 8389615723)) (node (node (lf 56628540203047) (lf 100065759117336) (lf 56628540203047) (lf 56628540203047)) (lf 69823216672799) (lf 1827037) (lf 3244303)))) (node (node (node (node (lf 1335443) (lf 3178785) (lf 1335443) (lf 1335443)) (node (lf 26940786663433) (lf 125355600674856) (lf 26940786663433) (lf 26940786663433)) (lf 9371810785588751483038) (lf 59930162274341)) (node (node (lf 1712273) (lf 3293515) (lf 1712273) (lf 1712273)) (node (lf 3154468903) (lf 126458199326806) (lf 3154468903) (lf 3154468903)) (lf 128107132035271) (lf 9150666052579048063144)) (node (node (lf 50031738707987) (lf 3408255) (lf 50031738707987) (lf 50031738707987)) (lf 105015777091751) (lf 8781650092566125297862) (lf 140203907735759)) (node (node (lf 106113677893785) (lf 15435874311) (lf 106113677893785) (lf 106113677893785)) (lf 35738222026797) (lf 999920078253801626) (lf 69826438225983))) (node (node (node (lf 581639) (lf 3309867) (lf 581639) (lf 581639)) (node (lf 128105521160357) (lf 16107601972) (lf 128105521160357) (lf 128105521160357)) (lf 1597507) (lf 57731273482279)) (node (node (lf 3556941843) (lf 3391845) (lf 3556941843) (lf 3556941843)) (node (lf 8781505959783715651750) (lf 136354743648356) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12175256455500821782594) (lf 131407411765419)) (node (node (lf 1946378261) (lf 12214902838) (lf 1946378261) (lf 1946378261)) (lf 66524279136281) (lf 761939) (lf 132507057856689)) (node (node (lf 1351717) (lf 12080021521) (lf 1351717) (lf 1351717)) (lf 95509714830349899919622172) (lf 16980353229) (lf 16980517057))) (node (node (node (lf 9887797121271134814212) (lf 3408183) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 102816082649251) (lf 105565599039546) (lf 102816082649251) (lf 102816082649251)) (lf 125907571876035) (lf 130857387475110)) (node (node (lf 47832447049751) (lf 3195245) (lf 47832447049751) (lf 47832447049751)) (node (lf 8855234388183685070992) (lf 139654620758136) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 5167996997) (lf 132507057873125)) (node (node (lf 14832345237) (lf 15704563818) (lf 14832345237) (lf 14832345237)) (lf 106115288719513) (lf 122609976533143) (lf 2040037)) (node (node (lf 6641602578041397330052) (lf 15436226662) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 35738356244535) (lf 17114587351) (lf 3547567))) (node (node (node (lf 1302673) (lf 3440961) (lf 1302673) (lf 1302673)) (node (lf 7315365933) (lf 128655746220096) (lf 7315365933) (lf 7315365933)) (lf 118210990497987) (lf 128108608659625)) (node (node (lf 1253401) (lf 3424633) (lf 1253401) (lf 1253401)) (lf 11363464596172608782372) (lf 5302214727) (lf 9298240007367613317292)) (node (node (lf 12819112095) (lf 12080021511) (lf 12819112095) (lf 12819112095)) (lf 94905178124558541550665770) (lf 1794139) (lf 8523833435)) (node (node (lf 100616656707747) (lf 117657945423896) (lf 100616656707747) (lf 100616656707747)) (lf 106115691405471) (lf 1810641) (lf 3490067)))) (node (node (node (node (lf 1089541) (lf 3227941) (lf 1089541) (lf 1089541)) (node (lf 89462576903014139050622984) (lf 136350717116456) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 35738356260913) (lf 13134568224772871192612)) (node (node (lf 3422724115) (lf 3424599) (lf 3422724115) (lf 3422724115)) (node (lf 7449468967) (lf 138552827412566) (lf 7449468967) (lf 7449468967)) (lf 128106595131529) (lf 1925227)) (node (node (lf 120407194837147) (lf 57349) (lf 120407194837147) (lf 120407194837147)) (lf 101167352037526) (lf 16174948559) (lf 140203773485263)) (node (node (lf 1335331) (lf 1966087) (lf 1335331) (lf 1335331)) (lf 33539064504349) (lf 1810525) (lf 1720444884026638398))) (node (node (node (lf 1630343) (lf 3260721) (lf 1630343) (lf 1630343)) (node (lf 8560081976655523119240) (lf 102266795671606) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5570617411) (lf 13208364209916567371846)) (node (node (lf 83417800140907063963435012) (lf 3539301) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11215841098488869093392) (lf 16108011622) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 120410416455883) (lf 129758144315562)) (node (node (lf 4093911069) (lf 12885991488) (lf 4093911069) (lf 4093911069)) (lf 31339638497305) (lf 5570600981) (lf 16175145137)) (node (node (lf 29140078370853) (lf 12482723857) (lf 29140078370853) (lf 29140078370853)) (lf 139101174472891) (lf 69825364451415) (lf 2040001))) (node (node (node (lf 1286277) (lf 3359035) (lf 1286277) (lf 1286277)) (node (lf 837765199746654370) (lf 125356808634426) (lf 837765199746654370) (lf 837765199746654370)) (lf 8412634141899923931268) (lf 57731273498665)) (node (node (lf 100615582834835) (lf 3285391) (lf 100615582834835) (lf 100615582834835)) (lf 3959857203) (lf 7315628109) (lf 139104127639781)) (node (node (lf 2214846487) (lf 16644087928) (lf 2214846487) (lf 2214846487)) (lf 106115288703145) (lf 122060220711062) (lf 1876149)) (node (node (lf 8412526040113757855876) (lf 16643981329) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 35738356211743) (lf 122610245099727) (lf 3178765))) (node (node (node (lf 1433735) (lf 3391811) (lf 1433735) (lf 1433735)) (node (lf 15906218155) (lf 139650862661696) (lf 15906218155) (lf 15906218155)) (lf 127008023060679) (lf 136904835915977)) (node (node (lf 3825410069) (lf 3539321) (lf 3825410069) (lf 3825410069)) (lf 11363464596172608667668) (lf 7449731143) (lf 61030076833839)) (node (node (lf 12819095703) (lf 12482723847) (lf 12819095703) (lf 12819095703)) (lf 94905178124557991190806554) (lf 52232909905995) (lf 8255135803)) (node (node (lf 127005875314855) (lf 128653061865496) (lf 127005875314855) (lf 127005875314855)) (lf 140200686117039) (lf 7181475939) (lf 3162391))))))
set_option maxRecDepth 524288 in
private def p2458786 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27063b786c50f0926d63b68784913b23e444e496d95da186a45cc8f91171244e629891a91ef0b745ef832718ad017602e88599876278242ac5fd0cbe309a02ec9cd00ba21542f7855b01ce305242ac5ef10aa156423f856d139121564de8be713d2277442a83e110b1217630286fb184521663e089c490ab215406585ef0ab521564eb89bd17ce27a44f2876d13ba17bc03c80770b3e2f8c4e284190666156c42c89bd066631644e0876d012e02543c2878917be1b0c1c989b912da23dc189885510ba245443e88f3123a1d943cd8659181d23de4eb8095012602440f081eb136a0d8c11d8305021d2166485890511f2245442c88f712262dfc1894c5990560b9462bc90b183a0c3a5dfc6f9177d315643e885c80bb16bc02e4c53918e18fa628c46701961582627c4670ab131363ba879a98971be435d4c498e961e6a4b6c07712da03c4058838a80bb016402e8c070b75311e5ac8798988b30e43ce4c4398361e62620c1f90c9d30fe5b78764987b0f5418d4c3b8f762772609c3d507b6304a61ccb590ec930de4da8363137130d61ed879a8fdf1fbc03a4c05803204b46024b3396661ab2619c77307421e22415c77310552fde2fe8bf698631cbc35c4c2f976e1e22616cbb70f3130ae302863e9363024c048832506660d244d889bc9853070c59e4c2783861872612c6c30c31308e0f5864098430c3460fc919183b23e442c4c1b9232231647c88c49833039c1ab810c936326c460bc0e7021930562b889b0924f016449380e701da031a609c38b138130462b289cc981f1be43a24c0d9652186a605c2050cad30261028652980f1ed44ee4c0589a61672601c91d10f7109c3ebc7d710f5300637d863e97ff0b941874aed95da22e25fec6fb0c812fee1eb830e97f31dbc362878697ef07ac3214bf58a5a14bc5844bf38bfe1b1c228861896331be432647c992061f223e5c7cb089a2c62587cb0f00e92fc616e830e97771dd437d8bba97df0e542134bed867a0b7c1ca82f697d71a0c32647df8fbe015a5f4c667089e18625f3c7b113b92f96343863097c71f044ee47c787aa0e223e2c7c70f892f861a6830697bf0eac3c44bdd81760be25edc0750e121fcc45788e09127240444943cf888a138c23143cd879e018c1e647d98eda1e2448287d912262bf25ecc1ff04852f5e38a82030c9d2f561aa831a9783121c5e04bd389da11725e8c48517a219342b087150e2603bc0444bd18036121432686530e2a08225e7c4ed08c5233655a8a8b0cd628723c6c78d150e19ac50c478d8cba197c50845b58b3a16542b080b10b6a04ba2d9c5b50b6515fe3c689050fb2233447386ab0afe1d4a5e6c365033604325e5c47d0c9922c633d864e90a7214c4588764979307d41204bc783ee0c7a5e2c5d5178711ec2af4bc18e2619325dfc1e10cad2ef64aa86c512992eee1f0879a97731e145dbcb5712092ed61f0879c913f23e444f4bb3918222d25d8c95116a225325d7c07507e21fc446f886c975b11b431f4bab88fe12a2458c7d711fd1fd645887d180ea1f443fa4ba987420de25d3cb9d0f312e96096859c97471c143cc4ba188ce15825cfc12d07211ba63748068905b1f5c416482991f220a25cecb5711692e165cd878896a3009c0128b508ddb1bb45c24b9b95da213a5ccc5fd0c7d2e5e2fe8642972b0fcc18e4b9383fe193a5c8c40707152e3e45b8826971b11fc3264b8b856202225c4c5c30e021e82433c84d10e90ede43383b6909b24244264b878b9a156a45bc909116d2e163778068900f22cc4034b8388fe157a5c0c6fb0c8d1f4e3e988f696ff1e6c31c8764901324044044b7d830610625bdc79d0a021e6a3f6c07502361fb4405c90310152de65ac879c96ef1f64489879c90570e6c3c447d58faa20aa5bac5df099a16725b9c4850ac12dc63c48b6f91ea241e484890696db07fc18f4b6b8bb2156a5b4c3f915fd2d9e2de855a96cb0d3418e4b4f969e20aa5b1c6f90c9d2d861ca837696bf0d6c18f4b5d899e16725adc7d710a5226e484889a90a322ec4284b5991e62d5e48a891296ab23044794b538bc215825a8c5fd0c392d3e47288fa904723c44114b4d86ee217e3ec885e96970b7c012802305f52d2623f855c968f11fc329489191e222425a2c6050ea52c9e593884c9687203c41ac8df10692d0616f83a105ed230648a88c0967f113c30e4b3d8bfa186a597c513165d2cee12e86c096731c2c3604b378bfe1b143554b358bfe1b1457d86ab16672414598c91511992cbe15a8088965b17fc3584b2b89ce166a594c8b7164f242447a48c791ca231a592c1ed03de2bce57980089647102c2f587a896430e2c0c18598963f04b42cc48bb8faa22ea58ec0d3061d2c6e27886b896331f2400445b38b6601a258bc40907212c5635d86c10512139c0344b13856206d2588c1b703692c3e3f687e180ae1f2c3f047c58f8a0022586c4cf0d7d2c2e05e8b098012015c3e289010fbd2c1e1868b0591e62c0e48a88548dcb1b9c3728068960317942ca4aff87720e2a57ec3e70f352bee1d5878695f311fc2ac4af788ea2bd6264844895e701d43e489030fd92bc63f6807495df02d40594aed8fa6242a575c4450d712ba6073855c95cf07fc3294ae5867a2902571ca4115c30d1c5054adf95ba290419e8a2495bb0cb41998a2895b72b3c55a865b157d) (ReplayFast.packedGroup 6 0x21fa66bc7790efe2aba66ac8030fdd334e4c2887f122d33466688347067a2822668ca0f068228a2667cccf066a0d045124ccf94120cb45054915872a2452666c7790eee2972665c2e5061933262f485eb0029331e2838511095133161eb839b0849330e12e8c7699833304505834b13dd330619b833513d532fe52686c5149132f655d8669144532ee15782b3036932e61018656996f326c35c4c85810e1434360827f04bd31b633d864c98cf1dcc3b78a6298b300fc01d855c97fb14442474bf78ee21dbc55349a98c0a2ff24c8c9a9132126b61ed83e7148126a63ce898518d926764ce89a5959a1b1455d49a182fa04ba4cecacd131a2aea4cccc53132b1b1430c499194ae2ed451f498d8bfe18624c4cac70d8a2ad24c2c3e70f39260655d8a23158a2fdc52a497d8e661cd435c49798ee61db45354975830203ca024c091009125c64b88a0b066227aa4b8c345065e27ba4b5c0ed0639258e3b8877314b9255e032812e929700fc01e865692871ae413f86f6920706c4481493b83862d0248ac2df0672070c17b4909899e112213fc6b904fe1b02481c27b03ad24060e08b3c90a3197c428401d92b6007247cc94711f123c649f88f091df24dc47748ed92c623b2475c95f11d5239e4b388e691cb255c47248df9286237a46bc93311ad232e49588ca9167254c45948af929e22ba452c92f1149228e49d88a29143252c4504871924a21c201cc029007102560168c8481130a8c04a404980520122022c0290089011e01480468043022c0188020802b0054044401380260222008c011011100764d0801c91f3263400e48f1930a0072477c97d003923b64d4801c91d7269400e48e7935a0072472c99d0039237e4c4801c91af25e400e48cb92e20072459c999003922be4ca801c914b25d400e48a393020072450c991003921c64b5801c80ff01fc00e407d80fa007201fc03f003900f601e801c807300e400e40818102007201dc03b0039015e438805680eb22bc03a4897915e225a3f2c8df0fc91f3e46f87ce8013237c004483f91be20fa3f9c8f10fe51f3647887cc912b23c4465488591e2228240fc8f1103d200e47888028ffb23c43fe47dd91e21f723fcc9030ff1220e48188d69103240c44a4831920620c23fbc9010fed21ae480886a905f24044174821920220823ffc9010ffd211e47c8846902723e4409487f9212316240ac909102921f648488a490c324244304845922a2112432c915114505c643e8170829321f40a440ab90fa02aa424c87d10c9204645988108fe322cc3f847e991661fa2220c8e508811d4e4778752908f23ac3a9484591ce1d4a421c8ed0ea511064418440902b21fc220481391021102408c88508810bbe42482ee8ff3211417747f790860bba3f9c84705dd05c640a81708293204c0a447f190220522055c7f901551fa63fb80aa80eb1fcc03a47e58fe201d202bc7e900ad1f8e3f180568f9f1f9402b40098f9e00223e6c7cd001115fe3b7857e976717f45d94bd1802a2f42592c0351649141601f8504966b1dbc59a4c638bfa318a5c0c6051701318601f8c6698530d5c6304afd8cbe30a206dc03301b50b0604782c0857f023c15f418d811a0632239c77915f9071e01281c6839300940e440d9806603620f9c03503e507c601a81f088a700dc2394041804e114a010c021008102fe01180be996b1db457d4cb38eda1e6a59bc76f166d321613d8c84812b02546594bd3805e2f4a5e7c02f179d123e01f848e891300fc244448d807e1232245c03f091511860178460809300e402440c78056031a064c02b01910b5e04a82d685ab025416a42db812a0b6a0cec0930339011601c8044808f00e40234b2f807e2cba078c03b01e103ce01d80f2841300f410440f5807603d222ec02f08b90b6604a82d883bf00b40ef420d807a0832105c03d0415118e017846288bf00bc22f4465805e11920eec02d03b9076601681d883b700b40ed41d7805a075a643c02b190d309e2718c26879f00bc1e74cb384f20b62658c06707a532be2668594995b14642514b45890e195a474c90911d22d12655c4cd0d7132a6266871b0d71329e02184a891a723944694ca58086043a651c12b0715328617b884f91f2213a467c909119d327e12682b6993b05f41c54c9b8db61b7403447eb8fd601d264cc4c10d71325e13f8260985711b4615463d8c7a0c3264ac2a1053e0c32649c14505f11f9e02b88af0fcd32460ab85fa991f1db43c34c8d8b9a15625f5c47f17d51f263e48008911723c44454c8b84b60e22644c393071122264818888990f02bc0a680c8990b06c40ee4c8388ce12a2640c1b3071131fe021810c98fb1bec3cc4c7b84ba0e22275c4eb094531e62f087a898ef0e441c4814f16291bce36186ba8dd31bac37446f18de2019c3794c7583fe0c6a639c1ff17a931c617283e706f131be57e879b18db0f6c5204415840a0c8a209c4150106104a635c3ef18d317243ce450589121414289874498cf101459745b9964e0bda2dbc5b70b7201a2632c183082d318e32d876516aa190a630c3fd01c60c7262fca63073629da62ec32f18b70b941eb830c98b323a43a94b8b807a2e2a62bc2df05ba28fa428c1c310a230a2629c5fd0bfe2af23f5c9010fd5214642882f6984f11142694bb38c7e2ecc30c4b7f86660c3a4eec2df05ed)) (q (ReplayFast.packedGroup 6 0x36e60f08c3c9b6f0ec436887869b6b180c170887e9b6700dc3f08dac9b6317a439187a89b5f05e40784dad89fa05bc5784dab8cd21d926d4c013002a00ea6d3c19b021d36962e18ba29b471f045394d4187b62c9c6d18da107b62c9c6a0856d0f8229b26a0c3411b260f6c1f483eb1b4a26b44f98d410b4230cc48587d31b4d350649e898313860d043bc8d411b4f1d94331856514ea33f45374da58f822c9a6d1c3db164e15c46d0c7c114f5367e2b78a8c9b3b1c2c3274d9b8cda1d926ccc5c30f31364e59383db0f6a345a6a4c44308b934ee2b889fa9a7314ac2c34d2191ea1d9268bc7c114f92c9e1118a1c873b2c9c17c42678346099c125433f8b9a33e20d2c1a50391088e111839d067d2d3669d8af08fd302dc3e6439d9a72345c4ed8959133e0e7419c87e8873b0e843bc82df169a242c482884f10be2d5c5a082f9073a0ddc1bc879b16f606e405b816905361fbc03a87cd106e34825a6c3a10ef20b7c61987870b5216ac5a687e70fc223646a486d31276212c42f8b5706ee0de43cd8b7b02d20a6c5784d498ef20b7c2bd884f1a3a0be405b8d488af71de443189190af535ee30388469a730e843bc82df1a2e1e7448c8917109e241c6198757156a070c2a182fc9a2f0f6c3f4c7bf14f10cfe111833f0fd134062e38a9c8af70ddc352879a867f2b3c1a089db12b2267c1d0877905be340419f884b16b6217c5ab891106ee0de43cd8c33053605a42bd8d16867f2b3c68083a113b6267c2de82df067e28042b28a9b1af60d041d082df05ee364c1d0856506820b7c17c80b7067e1de43cd8b7b1b3230cc4858c1d1a7136661a082df0742150c17c4d01868216f46808b5b11fe1d94336866315162afc2b28af9153534061ed8a7907ce293c1a083a105be0be405a833f1402066c6808cf18aca2a6a3f4c7e919e2088a6cbc19b1a0133c61d0877905be2b3c1a08cf10f3a246448b884f120e0be42a18c3299e30f541f38a4f0aca15c454d8cf11401365642489109b27246460e87d3199608543b24d0186ae34025eec33b17b9364624a844308bd1fd63fa85ca9b1f111c28584888447088c679c75515a1088e1118a1c844f17642ea8d128447089c6794031806200d44c981c30445362669581c313a533ce5678c198ada2a2a429c19b1831089e113885315a11fa65678d8b0ef229e41ed8cff0f3a246448e884f19e51f2e26889428a7f14ac16f80b7022e1fa2113c779159e2b441a0822711ea3622113c34112b2267c20e849105be22dc4268d070eb62ad40e1866905f61d9405d853f016e23ec47987cb0faa1f6c41d8021044e088c14882c09b131d943348d889b1b339c3ce4d8b86820ce453d4853959e0d0453c839510a636263ad8ab499e71f5c5678cf314f1361e14a829f0449361613a87869abf0ff46af4d838c1207943204d818eb62b626b5c09b01b535366b5818c835b06b46a64d43909e0be269dc1c31a8634ea5cdcb9b18650cfe19f8bdc9aff33e454d4d7d97360be2489c70508d6244c5d14d7b99f2293a6bcc89f0aa935de1ed879c9aeb33e45024d738a16134a6b6cd6d0b2935c65b78c329adf2b242ff8ab699e70e546794d6d82fa166a6b5c7e5103535a610386569acf080418d439f85be0e7a649c67517191fb616f82f906f20ddc05b81690fd90e7e1cf8c929acb137c3f04d6387461e1c13583769ac31b444804ce585ca33926afc3fb137135761bb837b05da046a583c66303d62c1c3b24d5b8b7a33e24dcc9b90022005400988d69ab32edc3ce4d578bfa197c30e4d55909e218a6a9c0131149354600988ea969b0b7c5a64d4f8df62b026a6c6a70495352e073810a9a9327741ce8d4783722c226a1c0b705f9345e16f83a11a8e2dec48c8917109e241c4308d17073a30cc1bc85a91a8620243ef4d4785be0e843f287eb101e351c61987870b5216ac3ef8b4d873a09ac5a6884a9a8f0b7c4858905109e217c6a183789a8b1aa41254d4385be345c17c80b7023535061a082df074223d44798907109a218461987871a0e277468b82f909be06e405b853d0fbe1f8c3e68845101220bc305811b04960df269fc67b171934f623f86568f9734ec422861d05d61f2a69dc6030c021f2269cccd502da0c3a69bc52d0a5e1f2269ac1b304bd34ce42b8917061e1e745b3c0cb16cd34c653f83d714a934be69682050ac2177c6894d2d840a121c6894d2b8116023c1134d2986f2349e08885989a4b0a5414f82209a471d6c4e94cd5861e325466a80da9a4334741254d1f889e18825a1c11b1686092a68ec52d0c16211a433c86705f1346e12986ba907f027408d880f107e0afa68cc529108d345e16f839f1a2b02f417c4d13802a004401e4d118d5a13643584853838619a442989dc9a1f070c31047ed85361fb2686c50d184d342e385864c9a131d6c5514d0786820e7616f839c9a0b0bec29fc74d0a7e1872681c52d0a5e1f12680c0e7021114d629a87cc99ff0f6c1a38c4499fb039c5a44cfb93aa265c5874cf981ce156a67bc53310fd33d60f481e515e5311e623876499e72fb410e842499e30d5c677c0e706390e761ce8ced837e0bda675c8930fbd33a62368a8a99cf1f5c48e4ce587ce0c3a671c6050df621fc48b879899c30fac1f48b0e99bf045c5844cdd8db228da66dc8e10e1127464e880150022004c4504cd985be) (ReplayFast.packedGroup 6 0x158c6f1892a97372e6c5a04df18e3a37c271dc17901e538e633e8b92874f0e9c0e282fe9c6f122c2b04171822a0f640b8401f92ce253c0e188b7109a2bf46ab82ff05f609dc1d4801e924b062c05c814892430ebc2d38788803f259c4a78925003e137422689210fbd38d62e2879c9c6703bc1914e318b8e2e8a470c20b05662382717c6fb189938b615c87449243248400f82e305c21f12715c3e5161d38a63bb85bf0f39389e6ef802c9c4b133438686b892cf003c006800b12ce0072711c5951c43145435c4e1b82c2058c3ce42d9854e0b6270cc3571c27039c5ca4e09880e1ea24b3c00f001a002c3ab896711d537f6158820a9bdf241c43a4de78ee61e1a4b3c56d11be1a1c6f3495b85c621fa49bc76f0f1122860b78bae832b06542fd4869928e15ac704892a83c70a740f142918352068417b41e38522109204dc2e90a5e21fa02fc09b161100b6709893f126e078c4b383e100160034007805f126600b43ae88ed0e9637f43ac875f11d6253c6f788f511e6241c5ab879d0b7a256c45088690f11228644d800b001a003c02f8933126e1d7447682e705d21d443a7874b1c2624fc4928921003e0ebc1d688a10f061b3c3f187fd0f9a1134701c5490ae202fa450c907116e2494490802f0052003c006801f00161e145f4859f0b4216a446f88a10fc6149c25185950f9a119c256844d102921a6005800d001e017c4998937005a1d7447685a90b56384c49f81e312ce0f843a58dfd124a248400f8def11ea23cc47f890716ae1f5c3c3879b16f61e742138425052a058c1388b0e805b384c49f8937005a0f844344e018ede23a2016c02d1bfb017c4998e13127e24dc1998e02805b017c499802d18aa23fc7018def80be24cc007800d00161d7c3b2894f0ada19a446f895b1c1a24ba016c05f126624dc007800d00160c3c065802d10ea37f4475875d0ebe23b46f7894e9bfb017c3ac89329bdb16843b88788805b017c4998e0300be24cc3af894f00160034007875d11da24dc18780cb061a384c49f8ded085200b43b288f51bdf37f44508b871bdd37f6007800d001614ac3b8887f0bfa15b42b2895311be2d2447c4ced874e33b26ebc3a705ee09b6136842498d707f432a40ab816e02aa5a6c25b07212c5e27e863e80bf017c434c96703c7003c006800b0f62007202fce13127e002c006800f03c623b41d58dd71256017c49b82dd064e2494490802b00520f843b68869061e032c0838187084e21dc439884f16ae0be43cd8b7b07de026c66a48698eda0eac4928921003e215c60e8907109a21dc48c8cb51bd20bdc70e84270f3a1e6c5bd827509be050414a8163161d078e3d689670016003c006805f11f221a42e688a10eee16f4709893f126e0f846eb892b05ba0c9c0158029176a246448e8c1d0fa61f5c187830d0196041c0c38429005a1d940f148699c2624fc49b87ad12ce0f84005800f001a0b74193886901960c3c62a88ff0eaa23ac3b2856d0cb2237c6f3895a91c30aac35d48698016003c006805f1c01079e289855883c71d544af40d5856a1062030c25b162d017e434805f0f5e259a02fc1e7001e00340058dd7125621a42a58e1906ce2294294893705ba384c49f832705e2018402f83e11bfa23b41e9876d1c3e1e6c5bd8c6b03c6035418641e3924a248457888830eda0eac00f8857120e213443f8cb50f120bdc3508b4d04ea16a436940d5801e00340058dd71256152c70c8367114a24dc0f581e3124a2484709893f0eda0f8470f8b7b18d601d44708af10f360eac16e8327005600a400f830f1c36035408387c9030e109c43b8d1d0e11387e1d583e105ba0c9c48c891d1c0b213c60e87d705ee0c341088e1c9ab31db42d085bf1ab237a20f3c00f001a002c6eb892b10d2152c70c8367114a24dc16e8e13127e0c9c1ee82bb03ce0c3460e88771c0a38761d5842490d3003c006800b10d1351e0df8d469a2b0ea468a402d85720784014802d0cb2086411f892e97df0c9c1eb8bee9c3724dc2a582dd1c2624fc193800f001a002c06580f502f20c3c0bf83d70716228a70cc02b0052002c085810f02ea03d2703c79d16f61fd26ebc00f001a002c703800f001a002c2b788df1bae379c00e4e178e021faa1f7c3ef061e05b43ce4e15813a0462709c7c112b5384609585989c1f0fbc067830e9c1b1a446f3c02f0052379a705c111071538261b28da69c0f15c44754e058eaa23b2701c75912bd38062ad88f89b4f00ac0148da69bff10ec25b4dfd801e0034005875510d3159447543b58f9e21a41da4dfb8256167435b83909bf315c44654df787720e2209fc429027e10926fac1fb07f60c826f9c3ed192a1e6a6f8c25b0d7537be2b289469bdb061c065802b005203ec083892a9bd70f841864c358ef230d26f4c76d17bd379e29384aa981b19a40e18c0d0ec937960c1817d0719378e6ef88f89bc30184014802d0482091415282d89bbb003c006800b1bb9377e01580291a9537763dd801c9bb702f46ecc451089a2c226ebc00f001a002c6e94dd5908a24126e9c68d00391e3e36883ad0f1d374637186e100d1373e237847115e5373662a87529b97149c2544dc98886123a6e3c38b04fa0e426e2c297034e09226e1c3ab0672070c45c884f0c3637063a782f69b7f101c1c44dbd8b3216740ac84e500d136ee30182e1108d))) (q (q (ReplayFast.packedGroup 6 0x462754c2470d593a9e61a8bb71cad3a960fc82409d4715645164e8b889e3a2a750c2070c9d3a7e43f89170f4130b63b78c2d13813a760c1864f0c9a14445c54e9b8b2a28ba74cc1ab04953a3e74785489627016426784c7024a04b40348b1300fd3a5e72b8e95976e35da749c6fb012513ee5ab88650f3a1e642c282a109f62f6a748c759146d3a3e2b380be932b17fc4ca4e8d889e11b4745c65d17653a2651382e514493a1e27284d29d0b0c9c5fd4e839baa1e12740ca5f0386283273fc59d0b2a05440974e7d816204ba73dc05900222c5273cc2ad0d8139de32f8a1c9ceb0384064810e9ce703942ad4e7183f60c6a737c05904b624ca736c15507a539ae200840b14fa0e545344e69856a1caa733c5e91ccb11ec2ac48ed80b2004c00a801111d9123e2478e63894e12a427484629cc31c5c5684e5f82fe2cba725c043048538ee159895e9b9f03bc2ad495f80b2257a5dfc0590bd633240098011198600f401d8322963b0b945df486b875621aa111c20f044526661988b1c8e531a7c4cc47278e4e021c394486b876621aa6a0c20f1a8100a601280289ac700dc6e74cf58ee6358a671c77519c51b8601a8cf4897b12f43704c0d8682303267dc95119f531be3bc8c6e9aef1de46bb4ced867233b2480c65f1201321628a8c84980318146004be38ee62f8a6b0c65f1ac134b638a8d2c9b4b1ddc6d24dad806e36b24c2c779130931c63bc8c709beb1c6432b426b86aa37d20d6c26b035934d61558d348123142c04845b9836216e26d7c0b11b5d312602c80130022005445948f180b2004c008801511e12f2e5e58c36987702c471d4c3780b2004400a8013127d304e50f81ff15812e2e02c8b8a92bf004c4af4c0787ce332a5ffc40706352f9e0738351063d2f8e1d08786975706c40ec49e984ba1aea4f2c1f70635278600b80c893af0f5c5ff49d18b260e2a149c42708560a4c15f49cd85ba0c420d0c6030342186a458c711116127263838cb3053a249a4e2cc2f0f3526f61388277085526c613782be924f17f4320485983be06d2245c35d01e5025e1a38daa81270cbc1f085fd0cbe07ac32088c9118e315448d8c491bd50246223848a80f70504213407987560b7417c407782620e2a02cc05917c6271202ec3af00b716ac3c4405997ce27a461d89e1180e279420e876d10b2025c049809100f201dc02d805900f615944e6805d1c9617ec4e885bd0b4214ac49389b1176a1e744de80e706a2041c1e98c87182526c660389e510b22f9c4f4876d1876278404980970aca01742fd807700f201ec72589d10b4214ac49389cd1362246448b87d3120e2eac3b28bdf13ae198c61b49278b7a15944e6809701260244087810d016a249c2ab89bd0ada2ed44e4891909462274608c44b0a912eae6088097012226c42b68765139219645d54e5d86660c4a72dc5850f0a12b436186b89cb302ec17f4c158e0e32ca42ccc1510b1395e3b9839b0f0d39561d68424963b0f8458e4e53899e1652573c67715cd394625685949c9f2d646264e4d902e0632725c097012617ec2e68c109c9309c42124231864608c418e4e478312109a722c12d071d390e362861a9c8337bc2134e3f825a166a71ecc1b0f35389e5948be89c1b320410442ef80120bba6fec10f021a02b407a4df98d861d126e4c4a91b9212aa370c6e108b2378e35c8513089108a61f98229029a2bfa114c75f00c60fcc1a6830706360e241c581b30296076411484349bc30e6c51f4ddf947e29ac42e8a629bbb0c7c6fe831c9ba3097435f4dbd87820f0c0344b138d660a1c58989329b53102439087a88a6b13c40ac80688a6714cc29a4da78e26352e2ea85168cab195415287449a5f22e44278dc10c3934b633e8d1383fa193a435c3a107620fc443587de998726f40098011002a23ba65bc79b16f6386c14a8af09937009c012862091b7015c46d86d298ef18446e04bbf87ce11cc5df830c98b30b74193830c8017002c6de42278016089a58ac00b1b512c260058dd092cf002c696495f8016344a4a9c00b1a5d253e0058cc280ff002c03f494b801632da03ec00b00f900ee005803a8103002c040403d801600f24a3c00b18b100fe005803e927f002c4a546e980161ba22dbc00b0b6d24ce0058c76925f002c64d46ed80161bb22d9c00b0b6501a600580689257002c58a46e580161b92465c15902a20e32434c7770b7e1e622f9c14f025d16e613d825e805f0cb416e85b90ec900b62fe8029003e00ac016401f967a240400f402d99ea2bc411082710fc100ae0f48d250c8100a60e0801f83762c22007c1bd05c20bea006c0ef0639002e016800f001a002c00f893300520d4c1a88df911d500a600f8933005a00ac014800f001a002c3ac88eb0ae215944958d4b11f1007e007800d0016007c192802f12be17cc4958de311be369c49f8339125e38343498de08be717cc2b389468be700bc4af8325001e00340058e2711960cec3df88f0805f0c94016802b0052003c006800b067a0d041a188f1125e24ac6a58868803f00b4017802b0052003c006800b1bba23ac2b685710aca237c49588f901ce041c00f895308fe157c2f984a2803f259c4a7800f001a002c6ee88eb0ae224ac016856511f2377c1ac88a50cd2070c0148853127e1d9447a88b7003e15146ab4de3805a003c006800b0ade) (ReplayFast.packedGroup 6 0x20761d581e3084a0bdc6eb821103e620740e4405f8eda0f8431d860700bd09c61d5876d10ee242c48c8e1d084e32d45ef8271196e05046b24f1386ba0d6c0224f119e2227cc19989ee9e230d2419b8a409e1f27fc1a48a769e1b1df43bd8a5c80bf0eac19382dd0f36246448b891d109e307448387d7061a0c3c5ef8afb1bae0be4148814509be017a785c6fb188626a2784c7d30ec93c1e12c80129e0b195c327867509113c0e1de83bb00d13c0633a8bca878f0f1c1e28068966717fc5fc86c516653bfe509866915293bf6509834714dd2f6e3cd8b7b17b5392613b8e4884db09cc1364b598eca2d6461a4efb8e1a1c3c0084ef99df2285c3318ab09df3196c3348a188a6b2ae43348a2080b3016429a400b80b2002a113c059044d2c2602c8b0892cf01644b3495380b2254a4a7c059129d252e02c894a80270164009401180b2004200ac0590029332602c8cc88dd301643744c6180b231822dbc0590b6d24ce02c8932925f01644974bd180b22f42376c0590dd916ce02c85b2808b0164022404780b2011a597c059165d01a602c80689257016449546e580b21b9277bc27707693bd63ad875715a93bce75f8a390ebe2ada778c52d0a5e2c92777c05907120e2c12a812500d13bb617b82fb0c3a050c26e87e29dd7196c0e28b3d04ee0bda774c67b0e2611f43284ee780b2257c0088015002600fc3284ee58bfa196c30c4c1786b2305a721c5ff1c853b8e1ac8cee9aa3016400a8d509dc31f243f082e119d9397e56983e114f136f602c8dbc9aa737bc72b4c9d80b21b9435d4b5b80b200546a9482d80b20c7c3298e5f0c9d107e28783b78b3a2d4c2ca81510c5909be2048389055e1ea2110c183193905ae19481eb0cbe17f40e1861d116a22fc4608b03105a2d6c4938643061a0c44015822105ee0bec27f816b04de107c0a187eb076d3b7e15982089dbb306c4934ed59da62b643b88aae9da71db43bb8aac9d772b443b68ad29d471afc35c82af04bd228e02c8013002200544514e9b855a097a73ec50b088e13426d3c01b099609826afc059098e3aec0344b478d062d1a657c0ed06452c5604180870912006407947938e4a1ea2316c1791cf916d658a85b50a1a142c6af8ea28b6b32bc58a8da7145e16d428885af0b2916d676a8da7145e1e4c6578b15010a18b44798b571d7e28e47648a3d07aa177c2da859d070e1afc51a8e2f189a28cc37c8a3718da3b026d3c793162a18b44798b571d9228f41ea87771c521e6c51686f90d7228d47178a33146e121c28f8da68f2732bc58a862d11e62d5c7648a3d07aa1e4c7698e9b0df23b7451787770f3a16f428b851f146d3b7602c8caf0f2618b44798b571d9228f41ea85950b3616f43ce87790eea289c51a81250dc93a6e31688f316ae3b2451e83d50f361e7c3bb85bd1d353b4e65787930d861d6c5188b150c5a23cc5ab88f5116e3b2451e83d51d7e28e42888595145e38a4516848708f628cc51585fd17d132be58a862d11e62d5c47a89071d9228f41ea8a3b0eda1e742de8ed30d8626d42cf8caf146a38bc5198edd090e142c51685951c5228ba76ecebf1d9228f41ea862d11e62d5c51d8cb3195e28d47178a331da61be432686230ec132be51d862d11ea241c7648a3d1da61b0c4da859f11e62d5c1ea876d0f3a16f458a8edd195e28ba76eca3b0c5a23d44838ec9147a3b4c3618ec49da73b2451e862d11e62d5c1ea8a3b0eda1e742de8cb30df22c547698a350d7213342858a2f1c523a8a76dc4870ab13b4e75f87611d9228f41ea862d11e62d5c51b8e2f14662c543388bc11da93b2e338864e962b3afc51c8b151d813b162d089b4962b2c5476a4d5f9d7e159451c4cdd824a0e3a58acec50c5a23cc5ab8ec9147a0f5415a82b1055a34f45198e2f146a1aec58a8ec9147a18b44798b5707aa38bc7658a34962b3b2451e862d11e62d5c1ea8e2f146a3afc66e87608c5b3afc51c8ec71d7e28e46af87651da618b451586610cda15a451b8a33141228b46968ec48c5b3b4c75f8a391abe1d9432c8ed5162a28cc51b86630cb6282451880430a4e12ac3168ec5056a0a9c3a24ec593723b1476bc17f0ab52c5602c8b8d15f22d2415a818316293b5675f8ec314713b4e75f8a391abe1d947698a2b1daa39947614ed59d7e28e46af87651da628ac32c8515198e3a740218a330cc62822769c6590cc215a451b8a33178228b26afcec91d7e28e46af8085010e3b4c4f68ed708323b545158569145a3b662ea8cf89dab3afc51c8d5f1da627b476a8ec29daf1f0451b4ed581ce2f12769c56b0ae628b45158ed18baa39926afcebf1472357c1928ebf14723b440c1817f02ee156c0868a2d0ad228ac0218cd11852333a768c3251d7e28e44dc8b8b054e3b441fd831f19a2039c51685691456392c51b4ed1854e0c9475f8a39199e28dc7258ec09d9f1bec51a4e4b8d22392a58ac0e11629357e4f68349066e28a46af8a249d9b060c0bd85989d971b5c51b481d90422072764c7b1146d38562c5858502d23852763c57113d93b162ea85d913713b0e2b28a2c9d8315b451540eb81d601f275fc7590f7628da75dc11f1d753af60bf80b29d7716c42cc4eb986ce329275bc91708e53ad61f382e506293ace06e807c9d631db44da8bb717693abe0c0818306393ab613c82d497ab07ec5ea4eab814e)) (q (ReplayFast.packedGroup 6 0x20c5bc85bd054e0ac415a83d5089619647e9869315a640243ce8919122e22e44838ad11f8a3afa7e9c41320120f3c2cd8b79093e12541ea844b0cae1a5c7e98760a013319c534877d1595401e24a86569fb7020c5bc849f0562112c33d86910d1a1f047ed5005816240146d74fdb8cb20f543d38fd71fb616f42098fad0f3a17342fa89190fa61d94192831f016203cc802c14d021d400e5488563154140064c487869fff2bb472b4fd38cb20d3c11d81b71fa617347ec4fd38ab23f4a7fec565153d3fee2b68a88933b267456c4b7988c2119400c8956893b127427484648d1f019403383d0892b1254221846082d7314c7d8865902d61a3c568898915a61e7448c89171172241c30c878710a329cc1d58a3082d73ec40b588510f3a3f9c48c88b91f6d214655d8a3d14aa288c5628a7f134a0b7419483ab10a12dde7d88b7716f22b625bbcf111fde3f3c4798b7713393ef648c87d31f692de65bc8fee9f432a442b48aa090b33e8400d8fbd10b218ac5888ff9002604ac0c18597184e131c12e845d0d7619d4343872e9ff30ac47fbc25703692c46204840b002521667de8fa100360f54225865908c60f3c230806500ce374424f84950b2a060c7a780131716095c204840319722c44349868d1fea1d7442c4ff58b7a3fce7d88c5315a63f9c3ce8919117218647f6c98915a12c460c18013080610241fa8257171616f46e8801707aa1964588875d019206d40db81df046e1a442e680f502162b4c7f68fef1fe32a742b38a029fdf3c443b24fed98a623d447988b716ae18747d5879e962337441ea86591fae2c443488feb8aca173454d4b1187aa37447d88b111fa93eb656c8abb1f5a3f8a7f4c565159d3f9e50b8ab1156629247178c1b10b93f4e32c8fd10d221f0a7d8cfa51f613f467eb8c531fa6187445d88fb1fc63f447f2ca13012e29ba7f1ca23012e29fa7dec6271f793f864bc877914d13f7e15a82ad0d753f765118ad7147a0d045118ac515ae2c1c52a4fbd8036118c1e780651f793f6e4bc8fb19f622b627eccc531fae3f4c2de861d116a2d5c3ce8f889faf3ebc56b4fd598a616f432c85cd1fa6187445a88bb16ae23ec3ce8a2314fe025c56b4fd3952a2aec7e8c5651f5d3f3e45a88bb16ae23ec3ce876515ad3ef67de8fcd830605ec2cb4fbd802e3ef20a6c14d025d3f2e5ab8e2e9f932b645658f0b15853f1e16f8ba89f8b26245f18a0d1a1e297a0a9c10b021a054c0644fc38c0a19027e0c52915353efe24a85589f7b04bc2cd4fbb879e166a7dbcc531f6d3ee65598a9515622a142368c009f6f18743948a350386286a7dacccf0ec93ece5648ab7132a2b527d8c76d0eea2b2a7d7cac9156e2b0456a8e2f173a1ca27d6cb291339353e6a78ac89f572acc37d8ab082d72ae44d389e3158628845298a3b05ba05aa7d4cad3157e3c2c5634ce999d22afa7d3c7751e15314e6298ab30c0a2ac27d2c76d0ede2b327d0c6271f413e8e5638a1d156a2b3c51b85ff18193e861e78f9f8b9e16527cec33d05ba2c1a7cdc3cf0b293e663b78ac69f2f189c2314f9589d211727c9c325065a0c7c661494b80d2131c4a54f918d761b6c4978dbd19b93e3e0bf817907213e360bc80b101e93e2e32d892716aa1d927c4c5650b9a2a8237fc1e90dfe19027a8c0131ea13e1e386870f1cf53e1627084489d4b07347524f8385da21127c0c7190f513dfe0e983069efb039473d4f7b8cee193a66fc11319bd3c9623f8f249ec70ac41044cc9881e17743d44bbf999217a43d387a3177e3ce610383231ebe155c65c4cc99992005c7a68f39081a103c79d4f399e9a1ea43258cae999333243d48f63082a3d942b04cc9881a103c3d28f391e7630dc0408cc91ef30c6432b4f77802200727bac3a117c63dce6ca83789ee3039c1ab83209edf07ec1914f6d83f60c827b5c2c90475332600a848119913da620780e906453d9e07183209ecb121401f4f6381de3c827b0c01500393d7e7198323195e3c847aa803a9ebb15c42b689f49c67103c7194f5b8756109a7acce3b0ca53d5e33b86529e93121c1fe83fb1e913d5624286569ea70d545b64f51802200544734f4f8a2a060c15a80129e9b03b42b04f4b87fa2e2c1a683fb1cf60c7a7a4c0131e753d1e38e871b1cf53d1638987151cf53d0e40f87e29e8317ac077864b0ac13cfe37487449d47133c7514ea99d520e2279ec34f18e93cee2428487002200fa79cc20500261c8c5a24f37802a004400988f89e6b0d3c5b64f3380223cc6009801c9e5f081c4b385609e5b20ac1bc8d278b3e349a795c34f1ce13ca65428a8f17f22a22793c64f040e2f2a792c6830ca1141616a85049e472dbc4154f218e461c9473d4cc9999215826afc5d31abd3c7e3878f1d85961d1278dc2a505ad385e3818e16982f1d942b283250ada2a545428c17142e0cd41a38a4914e63c665f380e719de30a478bcbc51715305e19280431e2e29cc1998a49182e2f9c073819303f62f144af4f1780862f340cd80e5194a031478b82c9059a39ec034847b0baa146c25184ed0bf53c5e0218bcd01c2066c65280c51e32214c52480cb0476078478b843507723ad452f4f1983a6073403488af0a4211dc22a84a29e2f010c5e680e51da22e2a1e5c73f0e6a0a2a1e4c3cb079201a278ac1e103d62f9c5244d658b32165409284c700d1) (q (ReplayFast.packedGroup 6 0x315e62b8e889fe30c7418d803b040239ea347c7b50d1d2e9e8288ff0815f05f4057468f8f6219647cd84610cf61a4422590490b7a3f4c3478ab715922b5456087290df62e9a347c44b179e174c2e79049184e118c2cd806700ca16f44d080af002e07643e0868f16032c04192830719a12c067e98b790eca40dc81e88f511e622dc5ab872916021e62824cad70f823eb25ceca67156e2b2456a8a510d8a26145ce898c932b2de43b2904911ea22dc4ca5075840e0c8a839cf8915ad4196660876495bb2b745728a24a09329a41f38a52932b40fc1f38994933b2aec5668ad9133a2bb44e0504194d22b0c5658a530df611ca4cac99514bd40fe81f8a48932b2654531503f949a32fc4c64f9b979e3e6a81eca5f07b629ca81dca6907b629f281cca6714f60f6c7eb503794c60f6c53b471792be39ec1914621879e17962e88594885b41043c489c118bd031e31380c682d72afc37d8ac6818f40ec832842d207a110c22280c702d613b42cf844b0cb2119424e868d0d2619fc2f287270eaa1c5c1ea84030c411c5e00a85178b9e145a310cad31f623fb481c9037118640ba2f2c01b08120fe42f282db0b3a05441c3838300d20a2c3ac81da818f189c063442f855a0a9c14540c7a0764194063842d888a1afc7ef8aeb070e16740c19048818f05ac2d7903b20ca40f40b584ed08ca127c24e8717088611142cf83d5089619647f685ef0b6201a48398fb1207e19648398acf0b3a0e0c1c380190d0641d42ac80f50c4210b43b080c7060a042c82840c7860e0a2c063842f021918865678419054e0a2c0db8fed156a188445d88fb20ef15947f2507587e61f0a839c6590812419c00a85170e46314c838cfed20d641be54a8565156d41ae30c88bb121a2b444e08ac68bcb10242f280149fa3095435f47178e2e16bc0b5471782d613b4232867b207641942228443093a1c5c34883d508961964835859d0b620e1c1c18069161a15641e581b70f823f42836c517002941ae2f7816a8e2f102420580150bca1c5c28b50698eca2b3a22fc6890d22117a81ec18320793f7652a8a3d05ba3f72803c013200d419e2f08558a0cb05ac831c627179d41867ef82550d761afc266872ea0bf05fc73d503b8c4e40ea822c77320864114619505d94ce30cc51c505b866a2c1a81ac019099e40d282cc5b100d1415e37c8656a0ab2a742b18a8ca0a706d403f50518ae215944fb504f91ea241c826ca3718662992825c5711401412628a8014a08f05fc0bd80b300f941166ca8376a0870e841cd8a28a083297c4158a72a07f40e456850379fda40da81ec08502f6309c2ce503b82d617bc0b583cf179e006481ad0350b3940e662987851216241445c8b57133a18647d5879aa06f241c3c28ad0a06b05440bd812e82d7189c0b54e1f949e287453c8e1f146d2166199876482d721640b583cf0d7e0e1c2cd48598c4e21627e6c011206921660b58859079e3f3481b8fe9190a16527f4c3cf1fd140de15a86b882d7189c0b55035810223ac2b485cd1e6d40ce60d8e2ea0272c7c8098594a06300442868e3e903b0a4440e500f95ae403c3b2457b9c5e298416f83a10af62f8a817cacb14a62b0c42e8a20a05b40645694f7585be3dd26efca611bbe2832815c5cf0aca3cda814c72d186d409e271844508b93fd62ad8ff50ab140966688764a047299c51c82df06f133a654d8ce90aa9408656b8ac9151a2a745608e2f08da407e60d8c00a03b0e6c53c501b85be0e541bc5019946e2c9c5324b4b969624e280bca771c5e29d280aca070ae22b5a208c0870821404e613844501013a067408a269d9f3b3c5195011953e15a4547500f94aa0cb451e500d95422a442b48ad6a0170b7c42f8ba8976711b45d950078bbe3ffe00a8011128d3fd60768481007d3fce537856914d93f5622184889f9f02c40794fbb95962c0637d8ac291e326245638a65156a29e47ff8e4282d70f3c0b5885911e216547e68fba91e31ed40b583cf1f9a21644788fbb1f35255e2e7801491e321644ab816b11e20f3c7e6868d08c23e7c00a48f196020f3c7e683d511e23f3c22586591f3616f42e7801500223544661846116f21a4419a8b5a91e32c041e78fcd07aa0fcc4788fcf8b2a3eee2e78dd3802a3dda478c44b0cb23e6c2de85cf002a00444788d5108c21a445bc834716b52c061e78fcd092a2c0400a80111cf611845a98f370aca374c6a8416b92ae0dbc1e78fcd10b20f5415a82b107ea102415682a70806166c2ca812d0706049403f816b0eaa3f6a7d9ca990ace27fa572cae514a20c9c53d4ae595ba2b920b5c495089619640b5845500d20a2c0db8fb31fb219fc3498ff49f673ec4346867b0d223f520b5c5bd12e217347e286570eb205aa4b8c5bd0cb21d9c2e685f516f225c433e8fd71bfb15945bbc56d150125c619280491bfa25c45bb8a7a96f33ec47e7899d0f3a24643e987651f65255e5bc83cf1f9a3eec7cf89569fd3166c4abc0150022255c2314b7996f21d541e78b790b2a3f6e3da8fd98b9a3f127e9cfd30ef21dd45314fd394d61df45664fc59fd22a6a5bcc083079e166c5bc85950b7a0f5422586591fb617447e283fb1fa619fc3498ff29fa740240418b79093e0a9c15883d5089619642e6842d1fa61a5c7ec81b704753f4e15882b5200d02be057814c9f8b0f3c2cd85950ba2) (ReplayFast.packedGroup 6 0x2cc435649578712255c22a8e238b9a37f26d4ca850ad22a524abc069049a00542ef902a8c573b3c37d8ac3075629d222cc24d12ad0f2e31584590b9e01a400a824d07952ca67d68b2915c72b8c5bcc333066a283a594cfb116f21d9447a88f3120e2d5c7948b2914fa2ed45294b298eca23d445b903f07c215a453749d184f20e22472c24d071122ce53b8bb514991a3e6b68e23213e00522f2d00115a1117e7d88fc884731d9c11c868f018e117c45985e51166031c347823908be239488880c70d1e274422f48e59ba2164c83148b384723e5c271897c8bcb179427184618bca164c831839104aa096c0348155003a118481848af93a243922f2c59b070a1afa230c1810165117e11c84610d1e031c2ca85991aca138c26682550bca117c1c4825502562c7c1429053025636a479845e58c4e179411c868f1aca09542cc812b0b2a133423080c7089619641c48b1f07760a14457894f1976004a457c8eb11ae22bc45988a5204a070c594423991ca1ed411c4d0d95762b3487b8ad891cb189c2f287608c431e6448c87d31f6a311c1928ff08473189c310868f11ca179406390131a1a35b411c8389190202542e78ff684731a3c06385e508c2189c4728621202634342cd86951ada0e1424f87270d2e005c2e785cd00261c5c0fa8f8d056e08e40a98ba6a22b05ac3cc5013a22a09441c483c507761f0a310c6270c4123be5648ad521ee2ada472c4610d1e17940638659202616f46868e3f11d6235c45988e511de445c47386fb0eea311a88bc68f0ba2404a88ac5950b32138c0928068a1fb3ec456e876511f623cc3e988c716ae43f40b5879b21f63f0c889ca4d07c229da87ec9e712ca26ac5628a3d159a2b6487e8fc2a22338fc00e48ef807600f4192832d064223ba887c12b0721442e1a08c4688c3189c885867b08c1443628885150cad442e313868f0bca118c23083cf00ce1a0c71f8d6d0b2a077c00e85cf220d44262b889fea20f3fdc1018012a20b09440da510385ba293a880c3ab14f143fe03f808100fa40a287ecad30f2e09c453c50fb94ea0f8452550f9950e29b45dd8a42a1d7233c35650e3959e33443b288fb118e2b1c7e18abea0c709741c84fe7949229cc1f08fe69f3f29cc3628a768bcb418c3ac862708c2179423180670d1e1d7406390e31c7e43ac31090f907720e247cf807f04c13e7e1dc838921e632040d88f9f1fed43e633d87c2a1d71a3c87184610cf643aa87bc72915da2fe2749c01304023fda2f2c62708c6019c347875d08c2031c8718e3f0896196486185e50d221ec487c8e931f62314c0db81d903620e241c983b920de3eb430e88b511762d5c47d890d0b2a16f43cc90f70df62fe456150f7959229dc04b8a1a9d27112c34790e30eba38fc31390c30bca118434890f90f821ec487990c31c7e19648378fad0b2a173c87b80131fee080487d8565152e284c5378a991d26291287dca7b1f5e0f845284fad9f5a2b5a87ccdd121ef23ac2b288f88bcb1a3c87190f30c4e125424e8e3f0d2e179400e8dd1039a1c9c28b90f0a1eb397c52750f38256174c2cb50f19fee07d479950ef8aca2a5a876c565152943ae71f8dd100393fde7fb8012a1d32a1c2b48a96a1cf374404090e58d72427c39750e38c4e0f3a86dc20706351a3e871868f0c4e1184349868d21b5438e3ac868ea1c3242c48288b9118a2d5c81f84731bbd436e86d902c9863427c7118c30a1bf0f9c52750dd95da186286dc7af0d1f189c3474e959d2a20aa86cc9790f11435e4158bb71869413e8278fb4a1a725e43c4904314d6289c6f48a569e473c8c86950d58aca296a869c765068e4312868c56514dd31760f58c5ca19f410c8558a26a19b1e243a3877314b229845d68a5aa197038c73d4f099216334478450c994ca20ac53c50c7864a0432862c5651425430e2e68594a18335dc53c5041a05e306c820508394c6286c8418a4c90db1bec3028c0113521e6401b829d09fa05bc3f288ad10da172c1f88bad1422350451550378f3a430481b495f92be39ec19050c18df63bea85fc32d146d42f62e68fbea17711cc52750b9816200ea698cd3114d53bee53083db14e92d6e0c08b5a99870f8452b4b5b82f2165a451c70f1df6330c0098c4911463d445ad908311d542de1d084731449388e2668e22858b0b14145508385ca0cd484150b59e0e06d2710c4cd1c4142ce51e833d14fd42c61ed8a64a15f13347cf50538d7638ec829872e84970df41bc8299049542163b99084a15b428c1bc50ab8756295a854c063024601fc12f50a7832e041a852cf43038d428e53c83d7149d42861728a50927f30dc65c893e873b0e743b240ad815a00ea84fc6b9055e1afa84ec2ab0cad426e52f84731491426653c8d7714c9425e4798b5715a64256527898514c9424e5308985149542460fa81b4a11f293c51b832d05f142360e581b4a1171dcc532424f849e1aea7ecc12900f93e6e1278d348d1f1a3c7ec8f9a8e2f3f3c38b508995da2f8a7e7c1fb06360c8c1ac8fcea10f2b9451b4fa9863607847d4507d8a1e309a7f4ca5707c228fa347cbcf20fa1a3c843870f0e1a3fa2843d0490d1d42161d0837ca1070f9c58350819e0e1aea83fc2530d7d41f61e78d6ca0f7174c2cc4e89823e04a4744806896532ca46ab50798b2a02bc2cd5049879e1ae2744cd1b00f9))))) (q (q (q (ReplayFast.packedGroup 6 0x22961ea88b30f360fcc7de449f8d12127c7128d6d114a3d442e9875f1c4a35b47a8812b137237ec2cc838b1b8e05644a549b987aa10147ee48a5893e35b47128b9d114a174c7ce48a5973a127c34386890cb21d7c2e98e251ada229412e801500223f3446f48a5961a1aec35f86f90b2622940c18390914b16f400988ed002226e43b6910b11492e7624f86871b522e72791c17f1e452e765468b9d1fb7158c54e4f9d80223542791c157016536a624f86871b5237f271bcd911ac936a63438b9c99173f7c6454d918b5a41625cece251ada2e7409587410b3935b67ef8d0d8e1e39ba5cec0151cf638da24fc49f0d0e37f482a4b778f321bec7fd449f8b9a127a160c7eb10720b02477c4c9002922ce668902511e61f4c5ab8b76893f1f0424f486d90da38ba24fc49f0d0e1a24477875f0cb22e741ea88b2973b3ec48108cd1204a23cc3e98b5716ee400a459cfb1201a415432c902511f6231c4598b9d03c243a44d48ffa973b0c6c191836d020a1162459d02511e62d5c66887d316ee23ec46388b30f2e15947ed4b77a02e1e6c767897d1c5e27544cb895104e22b0a4bec9d9133625541388aca91df127c343876ba1861d0604885588e672b0c5108ad514fa294c7ce8a3a8d0b0a141e9449f8f821a1c24f8ad50c4f15b4547449f8cb21a24343859f0c1a127c3af8b770c4e242c342856515ad1a162b28da91de5189e3e98627204a2b042368a8c893f1d7c32c86890d0e16b42d880690b3e3ec42ac84670122189c48589190f12327c34283d5093e28f45ef8a7e8d0b18ac7d884670c4e242c64487888c5716740968251049a00fc24083208c4f23143e9902504722b5a24fc62b189908e65608c01159104be11c84ed018e34340974321802a04ac2ce412f8472031c5ce84ed0c4e3644232867b0ab23f12063c2390b5e127c3d78733047213b43138465093e1a4c3428463003600641e78b9d0b3e031c22586590b3a16c4316812f010a020c872820b1fa61dac3df899d064241040b590e108591cce11c84ed0c4e127c34283cf0b3e112c32c85b100d23f447f68c531ad9127e313823909da118c00c8465093e0f3c6c88b9d0b3e19642ce85b10e66419c3a0862d025e05cc3d887b313ea2b3c86a90d11056242c3e98765218e2e9a3a0c0c7047213b43138b9d1b221ccc83385b100d20f3c232849f0b3e112c32c8fd10f621a5c7f68c5300d227d45d387611b7a074c1b1838904f21ea411d906f0df2078430c88b511762304486892713822af2399c23909da189c2318b9d0b620f3c2ce801908ca127c6c8859f08961ccc316812f0ab202143a0897d21c91d063a086970f862f345d347418cb2267434887c11e4640e2399c23909da189c2d88069079e167c22586591fa2314c80990710f8208e4276862708ca1a4480983cf08c62e742d880691fa2006c6c8859f018e112c32c8fad11de36f41c4827b12e21ccc3a048ef93ea40ac477903794f60eac51c502ba1a2409447a88b7120e3edc6f48a30a02708e42768627173a36442ac497192e2082a4d6c9ad1a613f6e5098a97153229140f58fc29f931e244fa4f2393ea435479190d09f2f1e248808a369b5337a453d4c9f959a28d46f48a768e83167409587411b52327c00a4b7796ee2a727c6c565159136a628f85168e831d04163906c9adb41ac55a4b298d8a29ca459cb291165343e01f803b0abd3436339867f08c91a16342868d08c925c6155897097c315b45434b9d8bde08e2580cdc3121527d67fe8ad491e323c411d42398ece08e2478c1b711e126862e785d30029265639f8ad28e7b3fb448c88b9156a17ce2f9898d146917ce4c68d0f14350b1678182c500d1111622285630ace27d2222ca810ade27da1dfc7990df622ca11cc239088a0efc2ca44598e7a17ea1dfcfdb0ba208e4222859b077e1a3c83c8d6d018e189c58087c3003226840a580630be616f400d844b0cb2265434e81d9093e42f45698acf20322f8422c49958cb216f42e78015059210d41928355132a2b4a580c239077e111434786270b3600644d080631ada17cc83c85bd0036112c32c87c11a1a19ec3488b9d03b22c0481c4d0d84720efc222859b00322684313806508c92e765358ad91a1a0e6c53f4995932a2e7222cd0951f1a246485387d320c90f2e81b8798877f17441e580c70472006c22184450d1e1164033859b0c4e11546d486951f2e0efc2de869d0eba35b432c85cf0b9a00540fe8ad3159e3f3c32b90870df2311c3ba8ac69f2f0e241308f2985560abc32b4459847211142cd8125079635b40638069078a11626d4c7b507952ca63b288f316ae1dd4623879d0df643ea1e5c5d1079525c6152828a879708e4222859b024a35b41e5897108aa2b3c8618dfc92e3189c2e78015018e01a412687611b7a0e2239fd0f50f390b1612682c488b311641c443cb847211143478d6d0b3616f4063844b0cb21ccc39f83cb0ce219ec33e8da907260e1479483b91f5a173c2e68015056e081c4b88b2912ad3ca633887609b530f2c33d86710e66110c00d80c707121194033909d04c1255e52883e114f50f2e39f8733024a16f4063844b0cb20f2c1c983850c4e23bc3b08dbd08aa173c2e680151ff60adc6d481e121ee117a1e5c0c720e60e2412383cb18a63ec4225865912ae2b545648ac1156e1ca436286fb116a) (ReplayFast.packedGroup 6 0x21346068d8320321d2c6768eed0fd20bea80cc3410eca23ec4638d830c7e19044798b5711ea311c3cd84fd02de36b43708d3712b5404e3da8fcaa01f05cc0cec14b033940366b187f48ff31fe400284b70d561ac43648dc4a00737143584fdd8eca23cc5ab88fb118e311c31f8cb309fa05bc3fa4c3d918623d448b89a90eca38bc0f0832518793f360e18e428c43233c48389c10c422cda7e5c0090ec1151e2a382fe9f7b03b423b803e9f6b17344514fa9869a28847fe834b1e3228127c9cabf13522b1a710cf4b0639333e2b68a5896830d1c1a489ea83a342ec53240098eb6002456981d100122b3a456c0df0075228e2b28a9890b7181c31f457b8aca1fd20e8c75f03a2002480c868b08db37f42e6846b8ab2156c04883298b2a16742d8862c801300243438e2080131d7c0e8857b0dae1a1c3448659199e2a340048fdb151a0cfc2b78a028013299c51c82df15aa0e8450f8ac1134625747f08e250aee29440f583e70652332c42b885b183a213443088c712322d0417c902306ee06e404e8247161a1aec37c88a30c8a1e840ad846d08d611a42e5800911593d86431891906ee1e6c625c2471895333e0e8857b0dae389434386890cb2333c6fe48e183662382798c3a105be0dda784ca2b0ad228b26efca590ad2296a667cccf1fc2377c2e6833f1e463c2437c86b9099e02447a6856101de420401d4f238ae227aa784cf230eca23cc5ab879b1a823c245154f2386820d2c4f64f099a8239462b989ec9bbf296419f857313e1333e7f08fb511e62d5c6ef8ccf14c1377e2e68ddf0df21d0435c4ddf8f3611cc5058d411449333e62b8ccf1f6a23cc58188fb118e283451f81eb0622032c6ef86f90d7202442ae4ddf8196311c3228d938b7a2e8261cc1e1063515ee3af857a9857062c587486d8ada290a3ecca0d066a28fa312c625018d15ee32c81d10d121a1c2bd8ac515ae29ac56c8acd144628f416f83a106820e743b288f5120e380429e8c328af740242bb857b13c62b0c56a8a691596288451d90410df60d04184886d0ec915ee3ec90090af62b045648a1f1472299c6a083a1204238bc2e689170b32218408890228af740242bb857b061230ac4db8a27146a28cc7678a2b141221b43b2834b0ad227b419f8a2c90db23ec47988c716ae21b2615c57b18561d941a08343142227ac2b4833f142530ae2bd8309201215dc47a88fb11e61f4c483884d10c2231c5ab8c2b186630e46c989b314361bec436cc3510d9364e1d08d41068238bc659879d16f60e7c4ec899b0fd930ae47d88c714b229845068a6306821bec6008c471856119c2de855914b515ee7da88f511f623cc3e98907118e2d5c6ef857b146a28cc512885d141115ee2bd8c3994323c8c55e457ba1061bec2bd84731a82282a3ecc59f0fb22b5c5358ad9144628f46198341187d1f663ec8ac315aa29a45658a211476364c1a08c391c5d1f662cf87d915822b2482e8a1f1472299c4828d411f951f663ec83090b3e15dc72887651d820d042b68a109ca3394420e88f511f623cc3e98907118e2d5c86c8f0914322af45198a611e4735042bd4f09a0123c244db886d14693c261d089bf10da298a728cf0921a51f662cf87d89c432b5c6b8c56d15211f663ec8a6b15b228f46b8900e8fb341047108fb515822b2451c8a5114ce1bec1d087d89c4323d447d88f3120e231c5ab90d91bbe42dc1d08ece83a3188c0e84de39e0636a62cd86b5071d2e760b5879a932b2d5c4ca4957946e235e57d8a789197255c56b45b5824a0f4a2c6c593089201fa0e8c75b03a1127e25686b088c310142018012858b0e4415b812b00250746097849f058a07442c685b51c421184457cfdf03063e720e8cdd104ba2ee426384cd0d760744034872f024a3f7c83145b59b52378c475458d8ebe0b1424f85b51c4243942c684cf08c23f7c0c190311e61118671090e5099e16342638461115d16d624f88cb1d7616d2465c49f0cb21d94162812f1b52378c31490e7099a2ee446b807d00fe00ec01e8f928b6b04bc24f82c50b6a36a46f190e7173a131c266825d03a21aec6b280690e5e3f7c4654de3825a146458f859d20c23f7c26384cd00d23c8c0084b9d825e2e722dac5b515a136a626784490d72144c87245b5977216d45ce4bb99ba209740da84cd0d760acc39745b591ea241c0968519163e16747ef85b50b3e13340088bdf07ee29e25cecb9d099a378c0404b9da1ca133c00e42c5858a127c5694af797721e6a162c75f058926e623b84489167066c2fd48a5867e27ca261c5990b2a04942618068858b0b1424f8ace858b0b14345849f183118862cf8e508a3304b458f8dc71b210b1632c849f058a16f47d88519159e445448c87d302d6311c7da83251f510b1632c849f0a320b14095800b9b8e002a28cc16b1f62229456742c58c52127c567869b02d63ec40978659114a0b14005812d024a01a4459801b0a323fdc749862103c232045688fb521fa0e4c47a89070f12167c2908433886617ea28cc519097e364427948b382d6229400589b91165002e005838a937304b4092807f00d2130c22484771f8922ce4598261173d0b1632c8fb102d6229434d8727025e019c03189b9049a0b141c48283056e078432c90e293733ec40b588a51b8e04b44598251036a0e240f083bb21c522ce7b08af70101)) (q (ReplayFast.packedGroup 6 0x231c4e4876d0bfa256c2bb81bb0f362dec37c85650af6386c3e08099068e0cd41a58a6f0203229452040998b7a1f040b6815b11ea19642fe88fb118e256c47f87d711fa201c4798b030aee154c04c8a6f0f82190204cc8b71ac219642fe895b16a2241c248805d0852109c3f087df0736223c5968d0310fe1fdc04f8099000a114c3218211042e186c08086c312be296c4fb88f91b2201a40cc845891f3095468d8b0d11f1257e2ac847b08ee420401f44f38db6131c2d684f290e3023c04683d507b610ac4df8393071231ec1c58255025a3644729887080f723fc3eb88f5120e0ebc03d8788862b241c45b86cf1dca136c4da43038cb217f447d88c712b623d445b8b510faa1a7c1818315147600ac68b43158cb217f447d88c7062a256e01b80350c850c563b688f316ae15dc0dd8b7b0bfa23ec46389c9160612442b28825145a1f046688553062920962fe88f5116e21bc6b08b5111f6231c48381c300b618743f087df0fc611344478b2d1a06256c3e6431591ea22dc5a887d30f820c54320ca41067e18ee2b889f2862b09c4512833f1d8d06ee2fe88f316ae23ec46389c90f2e05bc493863f006a06ea181c9b706823622114c009005a1a645588a170f6a19642de830311e62d5c55c82290ec10c0e3b285650ae20cd454a89fb19f22922114c65911f623cc47f88c716061f5c320876d045215dc18a8303104908a614687070f360f541f483e307da297c5398a4907722bfc114834d025624bc712895e860716f427a8b7b1c62140427e83d5152a19140f081eb149215646578b87063611dc01f80ef060642d218ac74f0eda16f40ad8e1b02de17240b6879b152a1be431d87c1062a29cc5248347084e15641cd8b8708f611dc52f80ed00763c1c7c848259326274c2bd46418c820d1c6d146418aee19644e989930c8215944124bab898e13ca15ec2bd1ca920962de8a9517e6292419f8d3a8c8323ec463879702de190431f81e9037713f42bd405b8766016a016c0090cb2404c01681bb1049031e32c844b184a031a412ca1b157a2acc629875d10492cc613d8baa904b2cc44798b571f6220945654b318eca3ed459848258f3a1e643838ba312aa266c4ec88f5116e241c6b0886f104a305e02e8e2a837700b455e80091566404c629875d0375240672489008377196460b88f511e62d5c7d881ba982f16f450d8b310ec906ee5658a1b0cb206ea5f9c8f3160623ec46381eb0c86314418941bb8b7a06ec598c335069629344ff856519f22a620ddc1bb104b1f0453b41bb916e21bc47d88c7139223cc5818d61120e25544cd89d90aee01740dd87e116f62bc42a985c9104a2a62596c00703ca114c321486f88a21b3c30c4825949a0cfc884455383d6190c189855302da1fd20ddc99b13b21e5c7c68fdc805b1dd480980090cb200b450c8ab103762cb44378824965b196447a89170eca1e74192833506960f5452589fd19de43ba437c8b7120e21ba0ddcab118a619642bb86e111ea06ec412c75d15851b862de8765066a0d2c52589fd19f243ba0ddc6c512a227543ba88b7120e233c721872913822fe413981bb09b6051c3f38057106e22641098b370d5e1c0c124839b06eb1f0453a421389f237fa016c7752026002434c86590aee1bec0168213125a26cc1ba87991232231460085510eba28822a8c7750f32245c4678907123222e46168e430e522fe459b84db04e6051c27b8ceb1bfd0dd63ae8374887f1bec3ba87651f1623d447d88f3118e2d5c6008e2f177613f41f1816f00ea1fbc412889103e210fc0d4887e86eb16f437d8a210c42230c60084670a9a1564509437191ea23ec47988b7120e231c5ab8e430e5227045fc8c01139238bc13984db028e36ca109cc5306e21d7419a86fb042616f41ba89bb0aa2278a109c3470df61dd43cc8f0b1232084c45c88c51c8640bc7d48a7c86eb0cd41a386fb0eea314c24885770dc2230c48b8c011c5e2fcc45a88bb16620dd2370c347066a1b8445b890710de3ea4529486f8e520fc62a089c086eb13f42a6837505322cb4688843d08a612dc440888e86eb13f401b816f00ea1fbc437889107e210fc2298843087a0dd43584bf38b7a0d2c4d48c01042615347218a9f1aea40ba370c5bd0df629f452085518c4230f21b8c75d0eca23cc5ab88fb118e300447a88ff0fae1bec7c5877506e2311a21fc4fd0aa210fc22943719c5e05bc1ea84fd116e2d440f281eb03d2078437d877517e60dc420e86e113761fe61a6831a8dc305bc27e88cf03ca07ac0f480351b5a01d469b886f10fe0fc417683750dc210f4596437187aa233c01a877505e215dc1b88af1011a023c4e189e3085630d436283931d5226fa1b8c8cf120e00d43ba8d3710fe1fa41b7837117f240ea3f4c88110621fe2016c009142e404c34c86590aee1244016834b13f61fa44d48f1521d91fa646488c718aa23ec60b402d9326274c4a686fb0eea314c3b28c4711f623cc4638b5718021bfc6c18e2f09fa05bc3f78891201a00142b284528057070c1a0876511ea22dc30e844d181a137447d88c70faa00ac47f87d711e62d5c42687e90e0a00b41f28e4919da1b543a588d91a2a1f9a016c3410fd6235436a80511dd60b8c0164ced9c921b5446a88d90fd61f9c70d83a9084d1fa60e183410eca23d445b861d089a23ec46387d50056) (q (ReplayFast.packedGroup 6 0x24bc36d800915822adc50f87e9024a19646c88e370b9a21c404c8a3903862b5453d8547206e362c40348719b7a36a23f4c5bd1c6d11465338a1f156e11443db8a7a88a32b0456486fb186a24644278915047108463da821084731d7451c42118056002455b86590aee2b54108801f803e058e5608ac90df61db44ef895d0aa21e6460d8238803f002455b8ad515921b1450f8ac10cb2058c53d845114ce007c51c908915f9007e2de895d1346277c5608ac9003e294437d834d0c42230c48b89a91b7238ba228c5bd12ba268c4ef8ac1143e2b2400f86fb0bfa0dbc3108ac91582277c4d188c3122e08e437f8e2f09fa228200fc6c50eda17f442e88c3116e241c04d872910de270422685ab003d058e0048ab715aa2b243628ac10df63a9c533816315fa2bb465a416380122adc56a85bd0cb215dc1b7816310e22a720b1cac1156e2b2437d809315aa151c3b685fd13be268c4ae85c70b9214a422883e315e220c40b182491b0606ac70088c282c71b143568b3311a20ebc45c816288a32b0456486fb15aa1db455b85fd13be268c7eb8e2f08a2246448b88c5108e233c4d486ff1b061fa4578487195822b2437d86210ab2230c2338238904b04b428c8b750722178c12d8010842308447e5480795aa1db42fe89df1346257454e8529104a1db42fe887112322e8c4034871909e34bc6dd884705fe11341718b0a904b16a44378aed1f91201e3b6890b04e2148e1f18c1684531c14238863e842300ac0048ab715821a643e0869f15aa1db42fe8a1f13be268c4ae86590aee29ec2a382110452299c74b8d771d2a1b3c48c89170b56307446280570fc6317444c8a51100e2a7429184bb09ee1c1431f48078b9a0c0a291c5fd0a5221fc17682eb0f9a1134237881289e710142018f9c8453149c27988710452173c457421184222b542de85470d3e1db44ef89a312ba19641148a6707b60e6c1ba85ab0b521f843708919122e30744628c5d11f2294429183031a011b861cd83db0b7a1a7c3b689df134625745bd879b0e0e148c57888570b92317454e830314a1151e6b08aed0e69148e45b88611ac21f9c3f0883715e205a41bd8e9906f10dd6533839b0b7a1a7c3b685fd13be268c4ae86590aee436486b890b120a140438388b9183a21bc62e8a5106062a742e4852915e2211444082ed05d612ec3e48d63089a204a114cdbd04522c7c729859511d6133412e8d6d071e04ac6a842299b2209545868e45071e23ac2c88dd08203133c4dc4099824a378a016c08d011e10a2015c02d00121a6404c802b14322ac43da81010423148c2794101958619641ba876d068e025c67f88f511e6298445b8907109a2d5c3ce83d51dde0e4c6de8c8f0f1228cc63b81c30a8e1872015c7b501320024016869900562ae450b86590a4e13cc6d1876d1326274c34f834719fe1d946238a5f11ea23cc47f87050e0e241c4268b570fae01743ce83d507ca2bc43f58883102e3bbc1c98dbd191e1e2451885a90da606fc4de82ff01760632015c0990056288432c88fd136625cc496841d02022de41a48a0b13d60cfc86241018eda1d9462388f511e61c14383890716ae1cd4114879c805700ac1a3833506961f0408090d0805700b400486990a4e13cc04c8659042217342e985cf0b9600ac2b287c114dd172e2b289ca805710742fe876511f6231c4ad88f5116e2d4434f85cb0e963f843b6802b11da28ec12d8dbd114a0e24583840314a5172e20e85fd11f6231c4ad88f5116e2d444798b570d3e1e743708d610b95084600486590eca23fc3eb802d0d3202641088807104a1db468b48258cb21d943e08a7d21a223cc5ab879d07aa2e8c32c85fd11f6231c4ad852709e612442a58303104a26444388a28900f107432c85fd0eca23ec463895b11ea22dc5a8852709e61a7c4558d610b96201a455c6590eca107447d88c70bfa256c47a88b716a2149c279869f0dc21d2c3b6802b147622945838a5306063ff2370c41d11f6231c47c85fd12b623d445b8b5111e62d5c34f8ba30f3a08a42e5c8a5005628ea114c907062a305a04cc7b5013104fe15f813e813308a4004802d0d32196404c8a1915861b843e08a75068e172a279c6db025e13ca2e5c8f316062d5c47a8907116e1db44a8899713aa16f434f86590aee107402e873521de152c1818a4b21f632cc5bd88dd00e232542e5874f02c622aa46ec8f316062d5c47a88b70eda1fd438483ef11ba1d3c0b1c86f0fc102661148009005a1a6404c8a210b7a058c862830314161f045bc4163936625cc49686590aee058c47ec7c1141d06ee0dd8cb282c71d944798b5711f6231c4e488ff0fae23d418a89070eda017439a81bb0fce1f845bd884115e20afc0b184288e6b1b441d68c8e86072e1c0778f870e6a0c0a2a9c55908b30d3423d84771e9625ac7f843038ab2156c23d847701da420468740998452196404c80970eca0cd41a587c1020241da04cc0090d32149c11485fd0b7a00b432c88f511fe22dc3eb80c706060bc4279845901321f0453e88a5068e154a47cc1e90e0e249a452c3d5207621c66de8eee8aa717f42de8ffd0aa62fcc529480791fe1f5c47a88b71201190626f86188aa70cfc2b88a048133149c279809888b308441a382168423084410bc7c113850846047808d10e210a204cc8f5062a23cc5ab865911f6) (ReplayFast.packedGroup 6 0x30c42bd84c714ca01a412a82c30515025651b8659036e02541198bed167a29943618e45161a007466e87e908a201a2310c5af02990b0e37380890586327435f850f0e5d15ee3bc83db072a0b7c7b044c38eba053221fc363018a066465243718a422eaa1afc775087e311a0a6c01f029a2b4a185c33f11d5053600f8009029a2ad20e8c96b13ca00720a6c01f157e007c0a68ad0837707d47b5414d8eda17f4394801f00122b3c34a86970cb206ec0e8876519e215c419285cd1402066c021833f021e043452780cb01ca0cb451b814d06161e6445a8919122e031c261414d8b9a0394065833f0df205ac1af80ad029a073460e89bd123242520e8c76d0bfa23d447988b716ae031c3cc91150f3a1be41ea8cf106e204041aa81d121290dc637c85cd0202074484a855912d6279401f41d1929e209400e41bb803e17f43948009159e1a5434b86590b7a06ec3b2856519e215c41928a010336010c19f8bcd021e293c06580e5065a28dc1b8830b116a031c0e88919122e130e60e88c50c4218fc56384670202128c056814d0a36073465d8f3283a3293c2de899f13b615dc65981d107aa05bc1f683b9086a1fd416682c909ea36442618f3286172d5c4608cb30616249a1b8c6590ae228043b283250086066c0878cf1067e293c1968a370b7a2f3407280cb133e25644ed876d0bfa15dc37c816b0e0a1c1c2bd816906be02b40a6819f039a215c4de890710c20c5453283a318e20b941d28bf510fd0d7e7df81008377007c4ac89db0bfa1ca40048acf0d2a1a5c32c857711ea23ec4798371116e231c5ab8b03158e031c4e481bb06be1d822a9c32d17e106ee4798b5703750d7e37c87050f2e33c42de899f13b615dc2a581010fea056c0b6899d029a280419b8553149d05361af819b00863c645e6810f149e038405681cd137a29940a68eb516ea078485a49bd96761334878499d82da412c1af819b00863c645e6810f149e02b46728313039a29940f0891584ba06d2473c33d13d91ca600f87c2842303544a1401f803e41cc10843039a063e0c3e242118f821ed400f800915762454485872906062b641c98bf9159a2b5c10888e7051238da473cad907262fe45668e53163e239c70888a084232b641c98bf9159a167c0ac8789125e08444ce8dbd09ca37445d288e6933b1d2c32c8a3d21661d9447a884d0ada0bdc54881c30d22288a394c7290607002400f8abb15b229fc48a890b14d6395c4d28ac515ae0c0c6b8495f80060bac0d1837706fa0f6408d430394fe1a445118fe311e62c0c62e8a55060623ae2b28aa0915f11bc40a47298012007c48a890b0e52257c004801f158a22bc55d85fd0cb2267456c89a515762b5c32c86911522389c475499d8a823eb24afcb1f1ca6239c12e8c7b071e05ec092892f11411ca656c8a7f0b3e22bc415872914d52456004801f15762b5c3e98fe30d2235c2457c8af15ad240612a838e8e5316c46c8892f0e520954386870f1ea204ac1c748af95b22aec32c8fa5134a26743c2844f12162a443e986911fc51ca612a82111a36391447346ef855a0e2a2a8c2df108914de45b884d1a0a21fa236c35f03a608ea14ec82f1b89058e3ba8c7c803f1ed400f4099872a0cf4212401f801219642bb8099053a007c55b816315a9007e32c801f0d22026414e80090aee11b47d890110a6e3eac6218fb88a6f43a47d885510ad214da313c141052514de54c8945139614da2a8c941138e2a2429bc6fb0f32154480f446d8b663ec43138be116ee245c7fd85cd0df61882234ca271aee28a214ec69f0132002400f86910cb215dc14e895d1346277c5608ab7151a2b542fe876d122611b451c8469122e1e74546856f0ac6280c54e833f0f82232a234c44f0bfa22dc4838b3f10de36dc02d81bd0fbe1f8c4498d03097621fc17187cd08d22052236cad50bfa11b4533876d0d222a342b7856314062a7419f8a51130a0b9448b887f0a6e3a546d0446d80561a445468563153a173471b429d80121d84236801f0d22388c00f802b115d0266004801f0d2219642bb86ef151a02645608ac90df62adc56a86c513be268c2278e8b1f5e1ca45d984fd02de22d43fa88c1053a26a204cc6ef0132007c34885bd151a11ac7ed48fd924e0a743cd402b8dba00aa1d1c6d10746323a455c29103e11bbe004801f0d2216cc00486ef003e1a4432c88eb1156189a475cdfd1eba1f0419f886d10b223762b68a6c9157314c45548af8d2237f46c8876a915723d445b8ffb0d8a326c5f489c706e22a1a452c08109a52286712887190e2004a441c01b1d4521c63879080900f16a446d47e98396094c14546ef813211b600f869108d91bb6267827e8dc3343c070855a8d3329844158a74813316f404c86dd1c6d16ce2b68a8488a3131c6e8437582ae01a211cc5191d7a0042108c4cf1c4a35b419040998b7a002400f87611c6e00ae1e082cf04aa074c145401f801200ac5608ab7143e0844361801f0db22b243ba86fb01321e6448c88b915fa08e204cc01f04221bbc2d986ed0db200ac00485bd08a204942cc401f8056002455b86590aee2b5400f802b01322b5400482110d862adc5608699125e0dd45338e971b410dd60998a1f15aa299c4ef895d0f8229ec2a38e5706ea24142d48b570fc21b8204cc02b15aa002455b86590aee007c01582110dba)))) (q (q (ReplayFast.packedGroup 6 0xb342364bab824a42a25d4c2df210926b63b98fc692cf081c4b344d786de26b2109c4d704252b961788ae4974b021c6d34b7f8f2a3f8202cc28900b12de6046808f08552dde36b8e249687156c7de8558833b1d543ab819c96171bec7008917189923c61cd8c3521ae245c2cf88f086a70f6c58542ad88221ea20cec19d04671eec568419d8f7e1eec532823308d608cc2ac847708f6156c06587bb003e1ebc5a18cf906a603b40778d0f1e663fc43ac8201054e0ab48168243211a12646c885fb033a16625a1cad312b2267c4ed8a79149e428c75f82e5064e2d0a119c7bf0f762ad43dd8a650f762afc2fe87bb04652c2e1cd82df161508ce3d78fc104650d4e1ad8353205908ce3b987591d7e410c16f88471216400439486c304662b4a195c327065627ca5bac2e51b9a31725adc84704e12d0e1388c1d1d092c2e19d80bb15df350c1384add85ca21fc42b8998937b0c9c69949098586245a478c8611a5123b63328a1691c32b4c545816b1d1520962278a8a8f4b26f450244f189e21bda3c8caa10ace281a34dd09b15751a5626385ad0b29190654d8563151518a660f8312803f1d9c00f4625889e3eda310cecf1479165e3ae8a368b230ca45c3401f803e188456743d785ca1dcc1cd8e5707ae3dca26dcd19153910460428410892f10343d4401f803e1eb4004448d884a109c147815d1685107e26d8640845b0cf453c40c794f20e5451b401f8c422b4400f8621083e1a6c0639009001219643af8a65045a1ecc81288f5120e2184826859f0b2a166428781111cd21cac24b848d158e2afc7e08a3705be380224bd04318ae42b2246c55b067e419c076836d08ee359c01f422d8f521ecc81283d511ea08b451b441f8c422b4400487b30cb2002431080c7003e1a2c31186290ebe4024246841f14ca0f3451b8497149e2b743b288f5045a0f5c53c44978396125c2878e690e561c5c15782a90b320a2c6c844979cfe16542ce80b10b3e0444118904d07aa402c482441f883e1cac3d982af05520f341458d910b2a0244833448d8f521ecc1ea8ec914ca08b447a87651eba2b7419e8cf921a108b616f890710c241346938ba883970214041872a818f007c31080090cb2072c11686230c521d7c0638ad10e422c3424d87b305b60f3414586b711c216543c8859d0b3e40d40bc8323209d100658486b30b62125a116c71f099a04060808d910b29072e3108ad10012031c390801f0c46165c3af868b0c421894586849b0d2a123448487910d6e08b42cc81290f66072a116c0c70012007c31186590c421a2c3af85970e422c3424d86250d2a123448487910d6e1be4314859f08021ecc2fc83cd0b220a2c0c2822d211a01f406e8ba68f23167483f8fd888031004764840f15ba1d9447a88fb120e231c61990ab21991a5683380910b3a05e45c340c78012007c31185970ebe19643d486b90d761ecc7ef8ec9098e133c123869514d223b406382df1d12126c0bf8e6b15ba346c1ce8aef00f91a5600487a907aa1ecc310869519921e447448c570b32167c82290d48d2b42047bb45978e3e32aa24dcd911abe165224bc11f0b2d107e289841e846f11ec8334101899a09fa00fc01f0c422b42063ccc9081a23b200fcb0b0c422afc00f8fed0cb2002431086970d2a1ecc5838765064a031c3d4872b05520acc080906719e1040632c849b11e1031e00487b30c4233c432c8765064a00243c890670ab604045c5849b092e0a9c2068b7904762b740e98d90803f00243d98b0b0c421a5c32c801f0e421e940638cf10203156c73d80ef01ca3fba063c6f911ea23ec45b88c7104a040455a87210df219642fe8927018e18fc0f0846712123ccc18d82311ed208dc01d81b50d6e094c6c88b5a904b23ec463865920ce119c5cc8ab487a324ac13e83d082032ad447a908b0bfa040200fc0090f662c2c31087a9003e33c2080c82514c9007e1ea86210d2a1a5c00486591f7e04043c8855b20ce2e2c0658e7b0936125c153840d16f2167c5ba87651fde0c9456e801f039a08ea5bac8f511e6241c5818b7516ed2de62cc85fb0c5a06646d74b778f1240745324b758e961dcc52b8b7f147d2d467be855a963717f455a48259f82209452747e9898e2c6a0e5c07d079a072c0da822d0fd12cf60bd87a8965b0b3421a4b0d802a3cca585c6210d2a39946784b0791ea241c57fca651cae29e24fbc7731ee926f62b38a9e8efb1df4560499d8816146403e493b89ca1672460c7731e611b6636c8fde8efb317452845518efa1542412c2e510fd1fb61a0893a8f23178476b472f8812253c03f4729a086379a347c4cf0d1d18863d880088987038401d401f8bc21b82004c01f00122b4a04ac15f03190026004801f012a2ad2228cc031c5d0dc62b889fc846729e41198a3686bf0954722414d825a020204ac14d0f720252161c77919b1025600f8acf003e02540048c5309861a542488697041e19640b589db133e2afc53c8a37158e0cf41af4095803e2b3c04a862109860534004801f0d2a196455f8a79146e17f419e876511ea1f4c45b80c70f2229e41b883c7046715ec53240958c42130c0a68009003e1a5c32c857713b6267c55f8a79146e0cf43b288f511e61f4c45b884d10c22d5c04a823302660b0c532877907b60e5461a90c116f61fb2161c0631fd63592119ca790dca) (ReplayFast.packedGroup 6 0x1674095876b1b2218ac2cf84670ab61d5c3aa81d107aa32ec59783191fea09fc0da908d1f62314c7f681b70f1a2b44569878502d625b460d41d18eaa17342ac80910b3a04ac3b58d910c56167c23387570eb23afc1c48bb907263ec47f68e1f0f16242c45c81d10f1a2ad453c86251b8628420e8c35b0a2e12040e8449b8f7e1eec24d45178b6a39ec5af449b8eae3afc3aa849b0b7a145c7f68fb115a22b4c88a8917120e235a2dac35b19d5145e3ab85d30eaa173c586875912ea096c28b8dff1bc603546e6451787120e44092858f0b2632bc6f3449b8eaa1d5c75f849b0a2e293c16e8ad318a63ec454d8529108e43d448c8b9c8a2f126c3aa87570eb216d4693849b0e4e190400585190a2e1d545698ad11f621d543ab8fed1d7e2cd42cf8785121622e455a8c25157d2cd60b58595095a2ad453c8b35158d145e1ad871717e6279428b801c89371d5c3ac87551b5a35945dc849b1bc60ad46e6c6f70512250c6becb130ddd2ee66b2800b0a3204947778d7d195e1a145dc801c9acb019c2d68d6482a7010c1b381529b5b1d543ab875919e636b41ea8cbb215e13342d68d911286418437c86c31b9936b63aa8d270c821d640058125190e37446d690af099a16b46c88eef195e3f426d6cb0d04b639bc1c48e3b1b5937461ad8717063a42bc2fc8eb9187525d62018e6f04b638ec5cf832306360d744ba45b587aa255a162c2c507120e4414185b491c33fb47d88e1f1ba22b144708aba9c3f2b647dd8a8f15863a2c55c4dd1a1ea3742708c567153537fe2d684c721e6035473c84189bcf38fc34790e69a871814356449b8832174c0958e111a86126a6f1cfdf20c210646c885d31ac937465ce8917120e3e5a4abcad31fda05ac4ab8ad09b9b255c56945178a3611d447785169b7329bc2b389f29b6f174c6944dad8a32021c6be807f1fee319e48188ed98ce1a123c6c78d150a23b45584da98eda1e745db8c8e965332fc88983e1165127163b689c486230b5413c82830711034e294887f10ae37ac18880d313e5369e0418087055e38ec1c88389047e04943424da38dae35b26d0c25516121afa5afc35b16be2e2c18e4af78eda2bda6bec4cf1ca6364402c8fd092af1db43cd8917120e255a6bace1f0f35354670d84269a87418412a8059071d34de16e8327190534a662e812b0a32418c03e4c5d8106021462e4d27825610146e38d9120f5346e4aa899b13b22c3a68cc94d1326274c5874ca781ce0d746534d17859634460fd8242994f329c67746ef8dde0e3a680c6c5146933b61ad8ced1a0233ac73280ef1cf5341616e83ab07c20c9c6998907109a21fc5d5878883bb07744af4d018ab633b61ad8ceb19d90efe1df90fb0f39330e1878ce5198533fe29c82f899eb1674743859899db177c2f1900699d7100c7384cdda066300260dcab11566300460d8c4c99b3293c51b8bf1864e2fc2669c1d50c6132ee2018405161932de14281de995f0a241e94b2b85122caa5e3c0e7178d32ae2778464994f2e2c18f4c2198421e6a641cd7d0f112c4656c8fbb162131f617487cc96232b0c53e8ab915b228840498a528bcf01840098b110bcd1fa63f4806896571bdc2788b2a98f7371c130485b88de216a633c1250721300e16e832718062d6a4cec7d708511cbe20585e680c31cbc09680608bcf04ac83180830bce267462ec4cf06411cbe390825b0e5e133c3604c4ba206211a624c4670941253e3ce879907aa1be44a74b5b8eda0b741f0832716b5310e267825d00f930f63b9877915b12c6e3bc82e519a5257e1228241054a0832296c3591ed9007e00f852d163629842fe895e96371efc3aa874f0e8e17442e785d30b7a2c6c4a889d518922b1453a8ac3051a3bec74a8e970f3a16a42d58917120e218467a88c10fce20dc0d64b1b8f761d5c58d4c0380be37aa296c52d0a5f1eec532452d8eaa007c2e885bd0f7e0b7c60189cb154225144c58a6f153e1de474a83db072a16a42d58d771232245c4278847120e2184297852d0a7a33d41bb82fd0fc6068c3e64c038a521eec6014c3194e62f744fd4c2595fa2872601cad3121243025d5c53d05f1237e00880150026237a4afc75714bd007e00f819d11e31f045674883922e30d200fc01f033a1ed4567401f833a2b3c0ce8ac1003e181456485fd156e18243038ad514ce29ec1ca82df1346277c4ae86d70f62220c56b857b109e23c42d485ab0c2923c61ed90d71896300a441c6d7033a299c3d88ad707b61dcc16f82631b22220c47886950b32126c37c806911422eac35d48438a4e329a30ac7df0fc61f1440f80b705f20bf419c81c8803f06745338ad50ee629ec1ca82df153a14a456089df12ba007c2bb88450ea6210c482884b1092231c5ee8a030f0e20ac02e84df0a86158c17c82fd151a0c9419c81b704ea287c3e787e30086203c40f824112be07840e48615159e190c2938c82983f0f6480d4add8ef22b72601c2f118051c96206872481570b8c05544fb8eee13ea291c76d0a451cfe3ca873e847304b411c405f806a017a60bc08f196d300e16f9044885b319c21642c1811e0b025fac17920092fce0418fce8e4b1c9479c4b138d6a2c4a4e4c65b139110062e9840091f3197c47c46ff8c0a1bfa599c76f16652ece1a88f18876f17841db40ab8a5e02aa4a9c20712a51cbe390872e88db)) (q (ReplayFast.packedGroup 6 0xe6c7964b0d88ee1562570c33315c10e5e1cb87e08e5b1cb4543866715612bd63418c6a8f271cec3c94adf9df21d924cac043020d25d6452859c92db010c11f493f86b2010c68b493b936e36244d948ef808637221b5c669143908f61b5823c91db2b9456f8a38919b10347b7422d845a28da452c50b088e33d244bc36518fd209613c84348f4b394c2ca8599098e047c4978e888f270a8c35d479185461d123c6c35106391e2e3308a8a8ed3072c59e4245859e074c12247678692280239ec62514751cb632d8661150917867cc90008a330b3c12282870e890ab62f08087090e0ab47a685188ce72ae451d8c0d144119066d785608c4b29a480d8a7c8be72b2455b86c515a916d633386691421164e0fe8f7a8b1b11e425043298652134c67a80650c590ab639182ac8a3339fc477850f114912de73b8abe891730ec1914481875634da232c71d1a250d6e0ff835b070720b463a435f833a111c0e8432b8e3a1b02190ca651996293a16dc4090f2508463d7801e8407020c162415397ae004a097c76d185e1e6200fc7bf003d040653e83e114a5007e3dd801e807b144428a864c803f1d540a9801f0b7a002c3ac803d0eae04bc32c86810cfe1da4080812b03063abc83182108203002c00f81530eb200f43ab812f0cfe1a0432c8ebf0b7a004c8838257065632dc1c48461020104be09780830256060c831872d040504be49f8013220e095c19588ed064100f6005803d0ce6054c00f812f05b60cae6f8871d04b61b042c98b2b0ddd0b6e2e989a11eed04be00f85d3001600f433f86730d0219643ac81530b7a40a4097864904221da4201831a842328dc080cad11f62084480088511fda2bec53f81010e7d04be01e800b0ce61bc40978153003e3ca416d8b9f0b1a0e4216dc8d70f190b1663d8390807b002c0a9801f0ba6074449f803d05b61d5c16242db8e3a096c3608b9f099e00fa01ec5d31342004401e42c58016054c00f85d3127e173481481db173e0b1486d848b20e90b167d8801f0b7a08445688c8920010a2e15482a50c9d08464ca890483b70aac157864e82a7173c00fc7bb003d04067f689170e7a241c2278cb514d9034e50080ab8ade2a2a00fc7bf0ece002c10880ab0eae1d640808755003e06740f082050b2a167c7f68fb115a21e144858c1d21ea0b12055c7bf001608443ac81010eaa02ac33986f1025e190487f800b0cfe19cc34086590eaa3afc58f859f156a3fb47d88ad10f0a242c45c85f306be113c0e18a1081571d5400582110eb204047d884f5010e02141b78577003e06742ca859d0b3e16b46c88111025a098c0408625086e120c224864d08961be4284838301a60b6c1048ebf0eae2b447f686f108ca076c3c2828b0952242c48883871e260c7453c80cb075602aa069c64d0df2098c2cf81ff01ea07fc22581e11f623afc3ab84650952054c24087a50756214453f8a6f14ee29042ff82dd0656034a1c1c64d0df2112c08887591f620dbc1c983831d7e1d5c7f6846509521204022820915a20d743c4831d1216244406580ab81562b4c4e28a79113a3f042a483e507c62ad40118dbb05e617fc4cd89d915e50bce45c861f05e6211a240cfed1f6207fc02187a50f12242c48689051172213c4698b571f66120459b85ff1666187c0de8791138a1cfc14c816f049220dc4188897096e013c28c898315e114661f083e512f601d2240c48118610406266871b020108463dd82108937095436e86ba858b0b1451b4321835e06c432788d707110b165278c5914f10846162821100161d9c190435f956a390c24d4321803633d4095801304ae1d643aa893f07121efc00d895709a616542ce85b1025616d2162c76704221d5400582c512763d9401f878b088e11e42cf8d910642020c49f85190f7e1d546c8824d0b620e24005864f0df21d64342882506be0c8c18d835d162920961548da7047a0d9c0234519849a1d647d882a503fa1d5c7f686f103b62334145839315a21e2448588b9156a20942f9435f95a243d41af42118ece08421afcad30eda35d2108c35f04ba1d540058e3700c608441ea893f025616644b6838e842334a41088287220d0d7e3b387550016359471b835f127e1464108803d0dc6133c00a871d12850d7e3aa8e3700c6095462e8db700fa3b341ea835f12db167c1c9892b0df22b444e28ad2927704b449d8b1e92af0194658450f8a1e142c605493b9276301249fc1d117162cbc32748e182ae1bbc11c48d7856a1cb23c6c2b10cad00f601e803f0ca51e2e2ca859902560744223803e8c83120c57a462b802a004c68746259eca15622dac685220d126e68f8a88890328c416e8a48842314646948df1002a004c01f8210858b194c32682b30e5908467ac893e8407193c10181b3221e3b9a0e8c6531c7619320cec50f0a16193200fc64f0a26194a005c7af0ec63afc005801f0b9a0672005c7bf0f76126c2e681d11cca156c0058e7b0422156423b87570eb23afc3aa82c507aa03544ab8d651c6e41844a18063195e35f2162ca4f0b9a156c0058e7b0a322ee468787271f62314c12b82c503ea2c445698d0514f1002e095817f001508463ac8755168633b407784611d26240c633838883a3126c2e6855908ce1d5c3ac87550ed602442cf85ad03a21eec2ce812b11c208445dc41d18f76126c2e685590122) (q (ReplayFast.packedGroup 6 0x193411586b909c613140ce84ab002212240ba855a98cf0b2c167870b18ce01a46368c99002131b6385867d0c9e0214167870b18ce01a4165867d03f208ac35c84e509c6131432685fb0956089c2444c67859e19f4385806518da319c35c4c6d8596004465480650cfa1dba635c59f1b223b543c24c679a1631766af8e7c986f07fc33e8d9c986316845574c2f8e2a1c4c0084c2b844e1582612c1eb18c5238e23e8c6c8e132bc43e887e111c60c543844c1b95aa04bc56b423d92da08f2606c27905ad30161a88cee96cf2d9c67241bb808606ea5fdc52b1d052fce0c985fa81c311dc0704bef9a6a1b025ebc1831ce517ae2f585e900212f360198035139a25ea150c79905421e72207c40f00212ee60438418973f19a47e64b718d9a0ec46474b538b521b2c4da48e98dae1aea322cba30e0a13f432248df8ef623a2346c4df0fbe09d472c430f867a09c20ddc5270d2212a201fc79b19ce387201cc2dd061d00761f0832705ba06ea008c94700260054008803f00722d4c79b856311be00743468dca928f3e740098015002215944a38f3696a7004c7ff4b2f80c6095464e44e9a0ae1e62070c04306c6039407084e9007d2cb607280e102a600ea577c5570302074233fc47f0cfe2b762ac89b9807a07440c0855c934b354c66249999dbe194a4bacb491a7e03947a246fd8a2612a2259c4b30dfa1aaa4afcb710ec9219e4e7806113cd1e2e3b88a5500c2291a1cbc399072d1dbe685870b1cfa1ae2397cee91cf51c9e5208de114a51a4e2948adc89af34c426b8fe88a0732fc52944e1934a2b6226acaa3155a1b1455344a7951e113c55c44a5948e0f84538449d89ae332a24ac61f042a0c4a22ac2dd08a9123e6e38e6d071511d63b689b50f12136409c8ef688db29fc51e8a5500f22b6222ac39510ce2fba21ccc6f1fd21e6a20dd0f519b229e21ffc7750eee2a9a182c43908a50b3667c831f063a17642ea8b8a8593213443f8db505fe0b8c106c7c507521f7a0ddc3ab15dd065e0ce84d28207109421382bb185503d65c98ae707fa2cba06ec47908ae1292056c0ad00862f32056c75d015a040c18280e501c2037407a86930012065c09880e706ca010c0dd820d05920ac411d846d039a01a401d8455098a26e2106ce7b083611ec1dc838f04aa0974034803b08aa32b20ddc3ff1cce39ea081c0ad01ea0374182868b01ca0384348836500861bc4081803b059a073424e8495079e06ec73d8e670e4e352a081c197060a039c06e80f50d2600243458043003611dc08184a308aa0f2403481d308da10bc106419786ca03140cb8ca48207127422484e10a061352056c30501ca03841b28043015a0b3423b84a31f0a0d940818ca5032e1dba081c365018a040c59642cd807607340dd8e7b08f6128c2838e64815b066c18280f50d1612540728365008632940628b2d08aa02b40e681bb1cf61754166400980c20022182c0f50d261a447e242cd8a42128c5e785fa81eb037402180f5010a03943af82cd0036123a166c36501ea064465280dd01c6010c182895e81eb0d9407a819b194903d606e83650086030c062810309d202b416684a708ea11dc73d80f505923442274c01b039a1d7c5e480130e5e11ec73142cd815a11541e48069059a25d206ec36500861a0c4cc80dd1cf611f43c584a9018614245c98b8d01e90376341836500863a9406e817f032201f46528479018a12a425384e9165b0f245968068933307f4164824292eb2294121843506320832452c08701060b241218b8b08691e2e1b28043194a12a4253819709d21dbe1e48f7f00d11cbe01d80f50c5707340fb82408bcf31d40ff882c8ba30b5415182a7071116462958aae892f1eec569433187560f846f482711c0a2442187c33b07c2266416dcc1d04e105861f08e4f10b1057e0b0815f061d05361108c3680c31ebc03082ac82530cc4501406182521ec403084cd029a33c42e88590829b133438f85d1167638dc2ce86ed029901863d8812900c233c42e882db170e03bc315446b8ebe26da16dc721092d018609487b10f661eb40308a6515a21dcc3c58cf080c301842f3872f1ba504d60ae81351a9904a609482ad8f622b3a11bc6cb0d9a1f8a094c7b1158e2ee45cf82db17ae22943d885d102521da431585d1046e11aa094c76f114a1ecc3d885d1055a18ac4ba817902522d4c7b284150f152f5e5dc85d105b62294095862b20ce11ec3d88c18977f283c1a589f296ab29e41998a4e85b71ec416d8ace9623112c32c8630914b174445242db85b62efc19f87b120950b6e5df87ad0f661ec416d900915a21e2e5328a79149e0b94199878b10ae2fec0658b868f172994851890710c217445328a791622293a16dc7b1158e1ec43d987ad0ba20b6c5df840920ce119c63c86f914f22afc527860516aa196456d86630f1628743af840918f20aa42b88a010086369a5aac63f16aa21625dfc7b1159e2ee63d88cf0973f1ec43d68ad08d03111c244435b8d020d6a25fcf411c650ede3758744855b021424382ad097e0eda5cec6710c992d7e1848bbe92eb05fc0bd897516a518ae008862a86fb046c0d1837c968706cc1044b3da17e293a13dc27b04c12cd60ff8f7a8f1b038c3c64b338aca262a1b5cacf06d62ad2595cacf156a199c5454b15951a113c55b48a58b3a22942ac4b1185ca) (ReplayFast.packedGroup 6 0x357a195c58d002e1b8c6c884bd21860cac20086c11a6a188c04285cf1cfd188e00d8f048803163438d840100250cae12c832a8b1b1b8c6c8858d00fa394c4d084cf0656188c0ed458d8dbe01843ab86e31b2212f458486c302461664857859b0b7a17342e986b300221d7c3118ea113ea20f42b28a3915ae299c2c68a50907b28b45508a4514b616361f383a11b5112f603086d715a612f458481250dc636442cd86df0dae16f42c68ad08e87418c7a78b3a8b1b1b0c35a8391071e0f541c98da8897b2c2409284bd0a0e05642cc44bd961204945ae86e301be12f403e805911c112f606f84cd0b3a05440968069097a01f229dc4570b190bce3a687490f0a14ec30c427f84fe1d0a03bc7550f5e1efc75f8a7915a60bcc0058aa915a216842958077157e276c4cf89591bd2242c60e889f1806293c1ae883d07aa0c7467780cb153616fc674483d92b2276c568899f14f22b4c179800b155214ac55f85a11bd2242c60e8c03149e24145ab857b1ab21e746ad8a9a8af72b443b88ebb00c22aa220dcd7912310b365a28916838b039c16640778f7e0bcc55f8a7919e61e042bd8367038a293c3ab8ebf156a002c1d585fd15521dc42958ded121624143d7884716ae2b4c16f8a6500ee16f42df8d7e838b1d5c75f841b05e62afc55a85fd19e62ba455487710af6083c53c899f12b20eac16e832717be34dc17b890b122202d40e281bd108e1f5c75c8533030e20f41494ae985e6002a20dc2f30836168467942db85b631622bdca1d19e61e0453c82f3157e276c4cf89590eae2ad432f8759146e0eac19c81c30f5e2b4c75d854700162aa42958ded0b42242c17b884f1b7634bc17184fb9bb60bfa20dc00b15510bce679801f8f7e29e43d78ad315d22a6c319876d1f823afc17883ab0af6213c60e8757156a007c1ad8a4f21ea312c20d832718ee153c6d4401f909e0eac1788ad30eda276c4cf8a1d205a0ce40e1801f05fe370455485450a860bcc2df8d591bda1b141f284fb120915ee53c890b0f5e2b4c51b8afb07561b0c6f68aa9003e1d5c532857b13112ba63d787590f7e2ba217bcb8505ed31e6681887e95d32ba45278a3705ba2b4c4ed899f12b229e472f83270eae2ad43aa8ad11d7609c41d58d33109e241c6478c771a0931be13883ab19412ba61ae8cf915d231e44b58c6e98f32ba42438cf90306329a18ccf4907fa194c01e83191e5d31be7b28557082931b60308ad298d730bc3284c6794520f8451e4c5d890a19325fbcbf718ba2b2a198c2dd06720cc262ec77b15591c8638f87210021310e08e8390968f07e45a34bef810a020c3984bb994e20f6c52e40b3816601f25cac151071503a653582df147900ee074803a969b3c34531877f154d254e5f380e71852254a5a2c771120e21f43c48587072604441c6443188621d1258fca1b0d8a285a4e8ccd1074f1f0450e420d886a274478d831a801f003c1d3820d05fd26664cc864c8bbb0a0416a449389263e522edc5db0bba0042288c511030200421c1c1ff0cfa0e0a577c3591ecd26563f5870f90720a4a386c70d0e1e00421d4c3a705f6003c17f82e307523762164c3390386197c2fe88b7109a2bf430e83a705f61374226874b0ea20b224a5c5a11551250e0428bb8847b1a4411e48d78e362d123e5c3ab1cb11e961aa8b948e77100c5a6440b810a021c20b417b871e0e240bd84188813102c204801081bf394c58f807c80ef1eec37887570eb2002c76a879d0f32253c1ea86f9063a39bc06f80e3002201f4265894300ca255c03b46f19f6244522f2cc87091d141e12e838e84732ddc36b8da309361ae435d80111296310c58f815704710fa638383e90f3513ae73e86bc8947181c67b420995aa2b5c53d90d714cd06562ec819483fb121456e41758aba2bbc2ac40f182ea17ea058c739174e1cec2ae85590b7a06042e685d50bae02c400880f1007a35a432c867b0df21c7446b90db064a2b3c2b88a0713f21ddc62340b18e721cec5d385590aba06042758acf0e72141c3418ba70e7615740768cc10cb215640c084eb03fa02c400b85bd0eca23d4479890716ae128c10486ef212d082600882092219128e2ac855d0302128c1c981810eba3b543788dbd0bca3d1c35c8df109820042378c1810b7a1bc47a38c850d76195c7cd80108de342548008ad88a0f1cec56e8ba689d719ec01e44a38cea00f20fecba70e7615742ac81810e7207f4022803d0cea128c27784ea894700640c084630eba128c37885071e8e1f2a3b7c28703b100f601e81d083fb005c3ae81fd0ebe1bc20fecba70e7615742ac81811e8e195c0fe82268e871c645f78df48e772e9c23f87399eba367c501422b89ce39f4115452599362532165c3f7071102061fb801080ff293c19b8a0080fb01f4040807f002108ae359864c829b19f43858ad70456053436d85250e89053656b87b5045630dc52a87c114fe2b6433e870b1a5a0b2c36186d70dba2aec0a68c6b12161f4c42c85650cce2a8469f8a90829b19f46ce822b1a5a07e416586dd125e1ce4385864d029a2f2c79d8fa0829b31740c7808503f21b0412f85fb044e060455085690ad62a440a68a0702aa2652165c70b0e8a17dc2f8851f00221e943b7422b8cfa1d0c39d82cf0596319c2fa822b00d2063c0cc8011140e2f042b58aa084570b2c33e870b1b3a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32846588c2293431b3c3658ab286bb0d746748ca113121e045b5896706463274073867919522c221aecce9090e0d7400881831b9d0d766748f4907aa0d743c0828d040e103420184e11f4a193c4c487810cfa268433c85f293431e0458b8b1f1f3e0d746508d9b11ea23cc47f807b120e2d5c3eb89a116f61e0c26f8d5118fd33b62ea85d9002133666058c5d01da3362328c67d03fe1942674c35d181632844c487810aba039c0768b0918ba19e4654c5730be50d764c48c2f06ba2a645b5c0ef16d50d764c48ce90a9630bc650835b0922012465480e306ba064c0864ce98f02308c6504cd98ca2081c61548e38e26238a650ca8513121eec3c085f31942330e2b28a98997f1eec2f94ca1931219ec23f8c09169203bc6504cbb95621b1455e4cb787563bca658c7bb131132b6351858499532c242b38a98994f1f044c44ca1985e31740764c9d890a121c077815301d932161ac8c84991f2c2401e84870ab61764644403d8aba1564072803c991334b40084b2d890a121c5964c8581ce2db263fcc7f15661b4468d4c7f8d9a1b1468c4c7b8ada2a124ecc6c50da227643e58abc95332a643628a94950b2a243628a84962f2c5c3e08fec98ef0fec1fe8010987b3d2c6024c238ad217ca58bcc2314422c5c53e4c23963e308c539834706723bca611cb1f0d8a29dc58bc34706722c5a518cd0114612c5e75f85f2961327fc36289fa9603175476d4a5b94b605e400b4a5ba17205e409849a1a1923b2c21648e197461c1458b482d905a0c6a02fc52f14ce017c66747d9865a0b741f7470987c20c3a02fc05f0fb21c2453047d980be19642978a6711c21d9419287d90aca15c452d8b0113e12386297805f0c66002452e86950cb2299c49c89bf12fe23d447d88f311c222dc48388c716ae289c3af875d14be29a42fe85a11bda21bc3c2827714ca268451f87b114d62c2452b856514b615c45d989f096133694483852300ba1e742e287ca934314bc02f86330012297447a869511c2289c3ae8a690ebe297c48385a10f0a29943488a0d1382298c36186590bfa14ac47d88c710fa299c3ec81eb1846318c37c84670d7212b42c285bd0ab220f2470c05f11c228343488a6491c30bc4297805f0c66002452e865914ce0d043b288f316ae1a544d086870f6229ac6d28b0911c22fd62e283e50f392c2652b87c11343017c32c852f14ce0d043b288f5120e083c17886330012297434b875b14d2168482647098cf6299202fc83d187a29845fa8a6b0a5e299c49c89bf12fe1a5438483090fb2268452b84d700be297c2fe865b10b223d447988b7120e2d5c58189910b7a15642ad84670196318c661855303d607b462b82e90eba29a439a807b062a3764852861c80bf29ac52b8309127226fc3af875b144e29a4584805f1a0926863e08a648e1314bc5338709064a2c044bc4709947e1c2463489f10a5e26845334c6986ae0712384cc3d14c214bc5338a650e121d943318a0d0ae227c4625c35903891c2661e8a6117ea29ac52b869511ea23cc4838b57189616f42e6816317461e743cc82a114ba0f946348a5f120e1a542978a67127226fc4bf8c770eba29a402e87350e1131de3da876098d31d7c3ad8a2714d2319e1d58dec989714bc5338cf912f11f662978a6706661f6452b4c3d94ca20f423f8bc102e92b7623f8adc8fb30c242978a67065a0cdc3ec8a27015a27c241eca5b0a5e20f25fac7b114c92e160ff8c7306aa20b25bfc5bd15f12d361ef81890851075e0d781d6961f11fc6464b0994d628fc49c89bf12fe295c26b82da9603071451f453796022bea0dec1bd0a6e36d234ac69516111d263a48b4c961329a40a5806112c51a5634a87ad14d51a56666875514ce1ee452b856514b6173420e8ccd0f2a3f4c5bf85af1ca61d8c3bc874b0ae2333c2b289f114b62be419f869514c2002451f84d70eb6416c2318a0d008612ac2938a6495fb140414a87ea844f2f9c67c81fb044d2ba62ec80e51705268607b89798ae227c24b5c05d16a61f7c2918e170f35238647d88c711ea213445b8663041e289c49c89bf12fe297c74085fd11f22bf430e8af109ba0b2417d844d017a3b82387c1410e1d20f62b28a668ed71c1c3b547cb862a2724587479387ca31a23b5c3e30f3513a62de855709d11d36076856081eb19dc07a8c728e9301847e942fb85c602dc17d45378e921d343a885368ed336544604103868a040a16dc32705b51bc63ca86f088ab0c9c22a449d86121272371c17d0ed109fe38c827e87d31de41f446df86761f2a259c60509650aa615487928407049c101412d80c23e22090c7190d7101f6090807c824f049c03e40ed81da01f2060c0c100f9030e061807c819304b403e401980320322098c0190261005e00b813081e7005c07946b5830e17ea317c7650cc62872311c51b08f612822c6c33b173512f603b8a008203040456c440198ce2892195c96b13ca01f2009c0130eae1b5c7e240138dc6364458490c30b9a004c2cc84cf0247048c03e414b987a25e453440138eae0cac3718d91097a018458486df0dae430c2e690af1abe1ad42cc801302961f0c200858c8b27073c848458d8b9a1664030875f0ab636bc3b585590bf612645fa836520591006100862f03690cae36b8061097a163419584cd0d661004009875f0b2640b2200c32b0dc6) (ReplayFast.packedGroup 6 0x26b405b853d023621fc407883503592ca62d3895e9143019c03185ba8dd71f8426c84dd1c2a15220ecc3070ebe07622b4cc3f0f0900263ab800886170d6461d40098012018456b830b20290bde1cd895e801301842b4800905ee3602004c061092e0022194c571140d0bde0308ad300c20bdc3af8a3c85ef1f040308a550f0215a45628b290b3e29fc1d5800b15ae15c45038d910dd60bdc0db86310aca2a842e68559170e110c26180e517a622847328fb100220ca44af870f0cc6288a17bc6eb05ba01845cd82f714d63e946b68b77093604b42b280111bf62f5c550456980c21d5c56b856d152215a44754b2980c21d7c3ab8ad721662c863e08c6c963f125c511834115ad2c5e5bb8da300220fdc1108d28961319f40044ab388a613dc27e85848c07180c54cc2eb10892a1686d90cb0639185e3658616946323e438383e31c792486367892110dd26e676a82110295268670884bc932b2edc76245378b4216fc74a40f9862603e42a4445b8a42116c25544fb83860ce41d58bdf0a6e0bdc48586d105c60b8442784fb1a5d26262e886ba92fb0a9421a494787121014201801082e3030c05940ab81561ebc56940ab897a05ac2b38a9b0cfe02aa068c0d102e1248657689b48a1b039c6778ddd04ba11845e18f4f0a1a1b0241dc70b0d7505363068763197a196c0a68ac48ed31da437785990b361434008476982562c82387c08703ea3fda321c3b11b0a370215dc68317b100fe19c82bb07c61c0c01f45f597ea1fac70b8d988ba3076c75687448ad311fc57c86751371140e5a4847f192619d407285590a2a3d6226ac60d1de5118e75f8ec7147110ae5e3822686bb169c3f141f3856a417a03bc7bb00ed07765438563152d05063b48c3280cb26243c08cbf0f020d746538f9f0ec6190c542856903e6314c4c487810eda019447a88fb11e6241c4638b5702821964004869111c2135458f8bf5124217420a0c643150a2624293806511fe1f5c4798b5711f6231c47a876d194e3e7c2b481f318a61b0c3c081dd163e2c5c77c814111c217441f28e1b196610a437c8e2c828307cc0ee8ef90f022c5c3218a851312149c03288ff0fae23ec46388f5120e1db46538f9f0ad2314c36183af0f12167c2d3814109aa10ac15c87450df2311c31f85bd08ce165483e84a083bb329c7cf81dd06922d3458441dd8ad2329c7cf876d00ca23cc5ab876b11f6231c47a88cf03e6314c5de89a103ba196c55989d31f561b347178163186a0f9423187df18fe36cc41784f920062e02231cca71f3e1db403288f5120e01720eec20f0ad2329c7cf876d00ca23cc5ab876b11fe1f5c47d88c703e6314c4d0895b11c2118c1f281dd18fe2c24028804b075e062c4ca44638ad2329c7cf876d00ca23cc5ab876b11fe1f5c5de89a1005a01ec72487e118fe20ec70d8ca283bb077410784631462329c3218a85131218ac594446380ca23cc5ab8ca71f3e23ec463876d03e6314c2b488e112b61dac47f87d711ea241c3e98bbd13420eac5ef8b79061e0f9463f87eb00a21c3a0eec06511e62d5c3e98ca71f3e15a43c0835906c6140c5948a31177625f2032c643150a07cc4c4878103ba1a4403241dd962e2b7a032cca71f3e15c4584856903e6314c5de8781169a1d9432d899313a601941ac83630a0628c45ad8539003901963218a851312149c2b88b09008612ac2b28a99108611dc231806700ca07cc3b180e11462251c085810d13c217d467c81dc928f159454c8ca71f3e15c4584876d03e6314c3c080e71a0a140a070c47708f6010c070810b021a030c0c981cd1792251a5a6c643150a329c7cf89890f020c94199833d0a0628c4315c0430c56149c42184ab0886030c456810a93b33b4400846438f0232c42b685f2853f190c14f863e90f70f946a846559c821e2230bc6cd02c638bc6d98c008ba307cc629856912b62ef44d08c7f13b21bfc559456983e632ea270c6170a9107ce3c081f3196217ca0f9c78103e60d7627087b1131107ce6538f9f0f020d74281833313121b0c3b68b2903e601ec42c85690cb22a1432a8cc28ad70ebc65989c5123a050443d41f3994e0d745948f9f0f02140c4c486c318f6246448e87d30fae216432c8569150a07cc2e8856b1532195632a85d515f1174603889890a4e2ef46538f9f0f020d742818333005a268472487e110321b0c584818d08523d6c15c82bb14621d1458f83631086192c7254569994e3e7c3c0835d0a06216432c8333131215a42b98d9b15322c2458f803d165a323a0f9c9891952056c6178bbd194e3e7c1ae8b290f02140c1998c7b123a1f5c01689a11c921f8440c87df104224643e988590cb2307431986c30a4e1d1415c8b4d08523314212809502be308c1c98e5d05ce07840f98ee9041e004416385d099532ef46538f9f06ba2ca43c08503066631ec48e87d7005a268472487e11076206448c87d310b219644c486c318fe13d46548a8519861956293847f15f217646178655002132a62b98d9b031a328e15f842898f7329c1ae8b2919661be47cf876d16f626844c48ca318fe1e4c54c8d3f18f5328e653835d165232cc37c8f9f0f02140c3b68bb50b7a26241468ca3150a34fc6614ca38ec6328c2b489471db62a62651c5690ae62a645848ca18bb239ca64ec3f71945308e53186c514bd0d761ae8a990f02)) (q (ReplayFast.packedGroup 6 0x7244ef8663043e278c3b288fb0faa08940f589bb03c223fc3eb808d049610a44e1835704ce272c5f38e13136e06b44df4267839215944ef424b80d601b4026806f0096013c00f8cfb011e022c0e489df0cc6087c4f1876511f61f5411281eb1376078447f87d707aa172c5f38f71049626da10fc21f04cd0a1e3318764843f07244ef806b00da0134037804b009e007c67d86630eb634640e1821e84571ec44f341c9845607244ed424b93860eac5bc41c983921ef44e141c99d7e01ac036804d00de012c027801f19f6083c178833907562de443b88290eae346432f893a803f07244db81df13be092c4f1804d00de013c036804b00d6007c68d82d113a6276c14380f485a30d040e18669173e2e3c69542878ae215944d789cb04bf2ba46178c92849707244db81df13be0d041258659009a01bc027806d009601ac00f8d1b0eb634646c481c30bfe276c413867b116e2cfc4e3424b86820134037804f00da012c035801f1a361d6c68c81c30cd217fc6958827116e2cfc4e3856515ba272a115c75513c5077e3dd89da8393077c0e48335068e0d2c4dd89c3135e088e2b2856d13962ecc4e341c98446007c0e4875d13c507263b288f5116e241c026806f009e01b4025806b1a361d7c68c806507e2263200fc01f03921d644ef85650ada272c56e89c6844719a43af89d2843f0bd43b241df8eb2277a00fc9db03be0724107870b003e08ac10f89d30dae18c47658d0b03b61ae457581b309c6124c73e87450ba22c5c168825e843f26dc12589e3039236740f0821f0446270c1d58286844707246ce81e1043e1f5447d822305f90a1e3ea887906722de2115c01f03be26dc0e4820f00de01b4035804f00960134143822b1a310a1e38586d70c62342c575849308621742115c27d0392367469a81c90496278c1c98d9d03c2087c3ea88fb104e241c11189df042237b44e74223868236aa00fc70b136e092c4f181c900de01b4035804f0096013441a8d190456007c111821e803f0e4c047808d104e1f5400f8879137e24cc49583d5077a270c19c842284570134027806b00da01bc02581c9106a346438589b70496278c14381e1043e209c00f89bf071e2ce435d892f024a08aa10fc1c3011e022c10f83390682270c17ec7bd13bd0a1e0e48d9c83bf083c481835b03be0a1c17e435b841e240c41a89da85fb20ec4ed424b8496348a17acb4f1a55092e12589da84cf1d744db424b8eaa277c33487b713860d1c0e4808f01161d9447d87d5044a088e0f08d9c8393072411180f513bd088e33c89da839319ec4ed41b98cae3d1c18f41ad81520d04690414d9b0607945cb84ff08a505160a68ad2827704ec2d385a50fcd04ee3c48785075e1b3c3f340a9901a02a456987c1035a20340548ad7027621341d082df163e0be417e8a230372341c3f689ab004a007c483877314fe2f8c3c484df028a236c0e4860b0c2904ee40681ad01522b5c178820f0276088c85984bc8447203405481a58f822b4a0b3ca070ae62a4209dc80d01522b4c0d68ad7109a241c3b983a105e21e241cf87c1216502a648387730276083c02d80a8827704ec48387730742059c3c4884d05e233441ae88668153241c0b38be30ee60e843c484df05fa09d4012801f10c20b7c3e781a5101e21fc11183eb07b6260c1ad80a900060df2111c9070ee60e843c482fd10c223044d681a30afa02a209dc907035a059c5f1877307421e2426f82fd04ea009400f886105be268c53d83db118226b40d1813b0fce1f7c46c8c7904ea184435386d283930bf4012890717c61dcc1d0878909be09d400f87df05be31e20b3c223035a23c2054c2fd120e2f8c13a877307421e2426f801f004a1f9c41b87e3103e1f3c407886105be07245fc824b0152046c038816704cd088e3e0890717c61dcc1d0878909be23a417e8025003e213416f82f1133e088c1ad8aa900b612f40d282f510fe423c19f8fc091d306b43e0904b159d219e1cf84bd8ee60b7c00f82fd004a241c1d0878917c6137c0d2887f109a2eaa1aec2fd120e2f8c13a877307421e2426f8025003e213416f87ed06820be41cf88db0a7a12f21adc2fd120e2f8c13a877307421e2426f8025003e0d6c1ae48358e1623a225ec90717c606b4430877305be21fc6a086a711810bf642682df07420bf448387730a861e221adc9070ee60e843c485a717c6137c00f886105be0d6c25e480d920e0e8403087b10c01099e13388c08c0337b455444bd834a21fa22ac9a312ba2bca1adc57d0a66068c5d441a584ea3d0c0d241ad8f7e06b43dd8a78835b1eec16f884d07422f7425e401f920e007c61940f58ada271a00fc84d0b42273c07a89df001606b405d89af0f76007a0d6c00b00de01b4035804f011a012c02683a105be0bf43ab8d19038626cc1ad87bf137611544e140f58b42273c42683a105be15c44d780f50a5214f44e582f9067e0cb44dd40f5906a0b7c1d085a10ae226bc4e7884d01ea02dc17c832d13760cfc2e540f58ee60b7c43f890717c601b4035804b10c203d44068833023606b45d440f58ee60b7c43f89b312d2248c026884d0742207c0d289dd17da0cb44e189bb0c021f343048db501e91806300860701eb274c07a89d4834b18440d24835920e16844338be30ec601b4035804b10c221343b983a105be0d046a082f91182) (ReplayFast.packedGroup 6 0x2b642c88c3103922d12037c75d0f8201343d98ed506de066c01b80ad0ebe3be4569876511f623cc4638b5703b22b440188ef912b228745548abf156a23e403741d987720d84378879d129e0f540ec8825071102962de85d90baa1bc43ce801104b61f1a026c1270eba152c0368037015a03dc02682690eca23cc58185f10ebe1ecc5698a65014a31446724269815a099a026c0ad04ce00dc03681270eba01343d98ad104d20f242a580ad06c203dc3b288f511e62d5c58182f505a216f445988a103b2067c02f80a115a50bd63b288f5120e180456842698eba01340cd806d006e02b429087b315a209a42fd85bd04ce1d9447982d116ae257c84a8c3085a323d4479887d16ae42545118aaf14d62b142c88c310b0e0b941b9905a84d300dc03681270eba14843d987630a9602b407b84ed0ebe1a5c62480a484cf1d7c77c423995a23fb42b441d980d203140ec422380c2049c2a5806d006e02b407b846708fe1d7c0528c9d044502960a5801f00623be43b288f511f623cc4638b571606260405282e508e626141f380a107de14040018cd4814b298452f8c251419028600f803110c20b94239898507ce33946f983ef0a02335403a80a5014220dc43f8c7106fe09a46a24223877211dc23d801107ea1bbc1c48257019107261518c0c824f1f04678411d8eda1e2a07ac5210b5a17ea01bc037066a01b63e08a4e806f02b41d340318392268c07a81c91346047401b8997006225cc0e489a304562cca018c03100da25ba018c0310392268c3368987133e00dc4cb8975166500d66148033985e3c9a018c1c913462ccc0e489a3006e265c018833506960d041a3897b12de25dc4c180e7187a2f9c0438487040a30aa018c1c913461d9447a88fb120e1f54019897b006a25dc018806d12de049c4c1875b134e319c19f898e824f38644bf80a9024d01b60e48571134500d6019897b11e62d5c47a887d120e072401b8997006a25fc11c89830eba269c036898f12a602c2036c223135607243bc8037132e14ac2d08ded00da16f467c80b08473088c4d5803512fe1de44798b57006e265c0e489a307b6267c3cd86f91a7e047201ac03312f623cc5ab82231356072401b8997006a30140584035806e265c1ea8403080a0044243899f185e3de42b085bd0bbe1e743bb898e806700d44798b03041e088c4d5803306123ad44e6831312ee0f541f08239130e00dc4cb897f130611fc1dc83891e523834329867b133d08e60e4856d134508ae341847f0079085e1ac8bc6823b15b44c340f58ae225ba01bc2d11306085c4bb81c9134604744c58035006e03d4631832506920d1c199896f12e610ac4bd40f5842e03d44bb4217842e26ac111c7b1133d085e0e489a3023a262c10b88c711f6088c10b88c918aa07244d1811d1316198c4cf89730ae225bc3e08983067a312c5e642178392268c08e898b006a247c01b8b811336267c10b8907109a099c32d89930eb6269c054897f05a2260c1d5822b1bda191c4c786f90b9a08e2168c7c1133d099e10b884d120e07244d1899f006e00d45c0891f172e256c4c9875b134e08ac3e089828457007c3a3805b067a37a457d8643100d085e0e489a3023a262c47a821704471d9419e8343065a260c4b78c6912f5085e42b81c91346267c01b80351702266c08e898b0cb21984331865b130e25cc4c986d70ae225bc3e088430a4e260c23d8f1f067a00445b58bcc83bf24ac12e83d0823b04740e4c7bb133d049e3ad89a6823b15944d140f58ebe264a047c2e718f9022e21d88891102010436284b880df007c2e185c50eca23d44838ec51bda09dc2d0852b10fa226c3b887ef15e2222c440806f00a6050c09c85490b1615b421d84b913820102037c01f101614ac43e889b0dd501b62c383730f3901ae2b28a44809f29a46f68a5c809b1a544b1877f1559012e12e8255024e04742628068805b020c042894702f5007e00f81df13bd007e4ed821713b608ac07a89e3009a013c035806d00de012c00f8d19011e196c4ea8667138e00b40f082231376072404583e10eda21dc4398c1d16ae0c4c5da80cb0b7a153c5c189ca81eb1ed44ed408f93b607243b288ff0fae1f0413389c2803f276c00f89b30d1201bc036806b009e012c0268565139615b42b889c7135e210c23f8cfb0f820b42016c02d01e902363ce879f0e9618f2045c22313760724047808d07c210a2016c9db009a01bc027806d009601ac00f89b3011627543418d9d1a3622c44f387c113862d8c01642d381962e0a016c223137607241f0802d19ce3132045c08b05a3270c4ed82d10f6a278a168c1c904ce21dc4398c1d0fa62d5c3b2822b0cb6274c11189bb07c232cc31c8c5908d5099e11189bb0392023c046842907c208aa045c9db003e26cc04582d306ca392a03ec07d00d1092e18d830b0645088e2e5808b0446270c0e4801f1366039c19f89cf16d633e42de85d70baa279c00887770a5a0f546c6802c84471f044ed421f8eea1e720e4c325003e26cc0e489c306920ccc19e89af137626dc21585ca839303d400f89b3039226ec1968337136e02b44d741c98aca272c00f89b30ae226bc0218852803f07244ef801f069626bc1a389c3066a26ec1a08223136d022e2b889ae803f007c4d781c90ae2277a00fc06b00da0134037804b009e007c67d808f0116))) (q (q (ReplayFast.packedGroup 6 0x2aba3e6c3df067d06860d082e706190a3e5d9804c826f1f441c4411b8f6e2aac3f68aaf06de1f3420e8bb902ba30d41ca833d1aee2dec04e8425052a109c70d85650b6902761ca82df10ee21d4427886105f20ddc80d829b02d2027409b811a82bb0e5416f833d1232245c48e884f0fa621843eb8bed05f21d941bb901b084e375c212821d027a0a3c0ae883e8fdf198c55247ed8f622aa23f5c7b515591f963ae8a2e8f7f1f0455447bb8c120d6a3d7c7810f6e2aac4a487650ada1964541804304562a9432d8aa91546149c421845b08f61ec455787af002224fc52380790f8229c203cc5f5109e307403c853908a51ebe2ec80e5032617ec08381570b75097e3db8aab08561d9412f8a1504562a943af865b1545097e3db8aab0eca025c3318aa31552097c552442b8f6e2aac1928347066628542158a468eb330bc76547578e161d12078c18101e10a7e2fe8b97053e1e7a392c52b11bd1c265a08bbe8003001400087088d031e0433fc7b11da917462d085ab1292188a28bc8350e1617421f9c3470cc607ac3b28b051cb908360cd835107720fcc3e0820c89f728640b18a1a896f1f9435e444f83120f94228436787c20b6a0cecbf51b4a0cda086c19d0d01034e4ca8e2880ef064c071810c80330064261400b80ee002c3dd80d28423113c335898c80171d5c3dd87bf0f5e084429784971d222c9c108852f1d220b7c4d0800b0f6e1e043d78759219e125c6f6890b109e241c4dc8a7917ba280427d8367038a293a108c2110f762682108c7bb0f021d6410887b70b421ebc4dc8497096e1efc51b8a791bd2241c76884fb149e2dac28b44fb85ba0f844de44b78cfe3afc10887b70b421e043d789b90f7e29e44ac8ab5143a12dc27d47098e1201022f5c7250bd51d5624385459ef21582111c4230445046e08d880b067d08ce3aa82328593355c2a282c88fcf2fd4150833e8fc71f8c0c647e5899a00423f1c30b1035002e587800a8fc30aac5a147df90620cfa3e8c14f14b51f3e05b80bd0c211f3666b8ccd14d5147617a8840848711f428e84a882e705cc0bc810c8483090414082428f97196c54a47c986b232923e3c56515251f163af8a2e8c571a4431547bd9dba1e6a3dbc7bb15511e7e19c878b904607c23b1c1931d66041a39bc53305a11c2602b888c8dfb03b46ee46f18806359a375c3d519b9122e203848b172110be21788e48da7130c083440f881a103a353c135084d1a5e0658ce48d132f046178ea1002111a62348a3c815702ac56743b18d1200420dfc1bf076200ba346cdbd0ddd1a2620282c48cf33be42b4466580ca1e12329c109020e08bc1b4464795ae2aec7c58ac48c8703242cd463d814a2112311c6cd0d960b4230bc5090df918561ad833888eb229c48589190b0e16144c28474864f0c9c1388c1d08a518461ab82d08c17230c4638907123601745fa813b866e0b42047c945153e007451640318062023a00fc01f0275115600f84548c03007c46d45f58062007c38445cb803e185a2dac031003e381a2c8c031003e17d227dc01f006213ea299c01f00622bf2296c031003e2eba291c01f00621f2a16dc031003e0b6a290c01f006231ba198c031003e0cc2280c031003e25aa1cbc01f072d003e00f8031001d13c600f80311a8d0b26018801f05910ea600f803107510c3e00f8031061d138e018801f1bb10076018801f0039131600f868c820700c400f810288eb007c23a4039803e00c401c41358062007c09a44bd803e429211bc01f046d11ce018801f0c2911ae00f803116b5114e018801f18050d4e018801f06a50c0e0188302876b007c1da42c180620b0221dc01f00621fd2219c031003e148a218c01f00622f6a211c031003e337a138c01f006209c21fbc031003e385a1f8c01f1de10f4601885328793007c43543bd8062305a014c031003e00a21d3c01f1ac50e7e00f8db286ff00c4681437d803e00c467043738062007c66a435d80621f221adc0310f990d5e01887c4867f00c400f8af0867300c400f87ee866f007c01887ea866b00c400f87d0861700c400f87e480eb00c400f807485fb007c3e742f5803e1f9a02bc01f00ad0bbe00f87e285af007c3f042d1803e1f7a134c01f1649099e3328bac8473007c0188945145a284c5378a9f06622912111c03105dd07662da85b281eb03d455b419595c20bda07acac10bfa03d456041758e6e0ada07aca6714f6287c5ba8a50814b4284533406fa1262b12036c6910941013e56b8a6715822adc52885fd16350136093804d08fe00dc2eb8558806f049c0268b0f08fe1f043ae806d006e3b54037839307920ee4290804f170610cc065859f09da128456986590eca257c4798a6916063392027cb0f08fe175456981750cb21d9447a88f3120e2d5c5818b1d009d01be093804d161e1d7476a8ae90f822be42de85d500222b4c026812706c202b401b819b08fe2b7432c8c470df2195c65c8f6312f90136093875d033601342e680f50792088c646404d86c2049c3e0875d033600dc0568763009a0ee43d98ed500de167c450875f1df21a5c56984f10eca23cc5ab80a519160b5c21a83d507ee1e6c00886f92092188a052cef9047101be3ae812706c21f0402683b90f663b540cd8037015a01bc2908267032a17ec3b285bd0baa23d4479801116ae0fd40528435155e) (ReplayFast.packedGroup 6 0x29f40d78349067a0ccc5028a3b14a608d41448170835f01841c08177029606bc1ddc3c11b7a0f0c26381df0bd10e060bb806102960eec78184c7167617a20d7c17700c2052c0d7873b046a0a240598155091e32bc1c08405096d0a260058061029605dc11a8ad5115a03b482842359676418c2668460835f002c53e895714762b541c9817700c2052c3a3810114a60a2411a81df13d2018c0ac86c300261bdc3398ab9161214b40db81af005e196c6ce8ac28a5b01840a590631ff22df42cc4235801608d456a80b301962fc460e8877084e03f450284c31ff908d60058ad500c2052c3a5839d05f2212c4268b0310ea0c342a98425084e07840658219030e03ec5108a050212041c11a891501650a260aa848f195e0e0435d4177801601840a5874b0512131c26686b70d660e441c78fdf010207cc29683931b7a00440bb840511da16640ac852f0d0a17c405980b50c221db42ad84ae8c2301842108009147a2aec0a2839c8be3002c030814b13c244142f8876d00121d822f8c00b15aa15c43298a0485131674030814b05121d0c2f4cd910c850e361a48a06851309541c782890d7d0056030814b099e2d742cd8d910dda145412a8fd105120e346f282b5002912be00589f48447029c25a84af04451756030806c8ba304541bd427b836209ea2abc7df04910a7614e8b808a13145428485fa8a5f05641e944e9836613ac64043b1810a020c1d844c1993201a2119cda50fcd002e0058232894b008c01282fe892f14bc5334421892e2b5a20ac4b5095e18421ffc20f0cc60db461c89a884cb0f6c1de842110160b5c1328d5c81432dec17280a100060dca169cc05081e039c2f48bc284d70b8c1ad4269882a080a12fc1ff11ae31dc639425b961a130a10fc3ed1829060e2438c6a829f053c00b407986720bb41ad406d8f6e2aac3e38079148e01b467c84c080f32aa403c8a2f0fda1d7455686810f6e2aac2b68a830aca2a4c3df8a710ae227e412f88ff0fae23cc5818b5706660f846598bb50df234fc552876b0b6a386c0b6842907e6397415c8a1503c20d8c725407995521fac3df8a710f6e2aac1998aa900da25242b2856d15262a0c3f683e10bea01e460e8aa505a62fc2036c7b715561f1c554821f155a09ac3db8aab0bae2abc76987bf14e233b437f85bd04b619640368a47094a2ed448c8917123a1f4c48387d703060eac5178269103a2a0a134c26b0f6e2aac3308d9b154a34b450a41838f0e109436182b9023717c43a2406d8f6e2aac3df8a71030601b452e811b145e3014134406d84b633b40c1806d0f6e2aac7b78323142a081c3f7406d84b619642ea8ced03061bfc3db8aab0aae17b43288cd904ae2a8c55280ed0cc2198c5418a150a4e115c036425b843e2ab413587b71556175c5578ed30f7e29c42ea8ced030616f43b28c47106223d425283e51772241c1ff8a2f1bd22bec27485ed04b62a9c1fb85d08bdb251c275c7d1072113a62eb8aaf043e3b4c3db8aab155a09ac3df8a710eca23d44838a2f15f61b0c0c18ced0b7a20c42528bb90baa1bfc19181e1040e0aac55289470aba3e9c4ab84eb154d0ffe0c18ced0bae2abc3df821f04d616f441884a5177217541ff8323063a0aac180894687ff060c67685d7155e1efc3db8aab043e3b4c13585bd188e20c42528bb90dfe155c6868aa70df635a4552421f8fca087c52387bf14e21edc55585d7155e33b40c186ff0b7a0cf408d8a5d0eb639bc5518aa707fe17b43b28c4711e61bec5ab8aa520ea081c27445ed8cd207ec3fa421f8f7e29c43db8aab0bae2abc67681830dfe16f419983e10eba28bc08d8a5d0eb639bc5518aa7043e246460e87d318b21d940f0866883072aa43d388290562021c0c186ff0b7a1efc53885ed0db219a455187a314ba046c3e246698f6e2aac334865b0cce28545528f2515051e8e3db8aab0f7e29c455785bd1052060c04385ed0db21e8c5568403148e0f54769879d123224743eb884f104e2a0c33087af1549209e3db8aab07aa2abc3df8a710b7a20a40c180870bda1b643d18ed30f3a245c48389190fa62ab432c82a70dfe149c3a286c3196a28bc40ec57104be27e23d1c6590dfe1edc555875b1d3a209a36cc7bf14e21edc5558aaf07aa2074523833310621e8c4798b57176a1b641ff48318f6e2aac7698c44903b1efc53887b715560ac42018a5d023635dc517891917ce1f4c4fc83490ec919463db8aab0cd2196c50a865115491fd650a87b7155619a468447af8f6e2aac3198333129218343e282db87560b6c16e881c8f471edc55587bf10b229c237fc7a30dfe3b543da8aa88dff1e8c55786f90b7a1e6448c87d315521edc55587b5155a09ac3b287bf14e21fd46768715154a19843318a83142a15c44fc825f0f5e28ba296c2b50306145400844c193f21edc2b88aaa84d315c44fc40cd99ca383c066826887eb0b746f9407d8cc61bfc30288e110ba38bc0b1816f0a59012e35c825b04aa012c00884c1174a01f2040c3f5010120a667687f4904f2a8c32d8aa4904b1b3c16b442b98163de4615426b84d610ac3db8aab0aca15b42b88a9315060a3c4fc442b84d61edc5558a71069227e421587c6901b17f4470852284d728bc3db8aab068627e41968a470682285419e8a710fea039c135880799da33e23faca930f6e159455547ed8f62)) (q (ReplayFast.packedGroup 6 0x19ec41645bb840a20b20c1c67d03fe060a158cbe7056230121a1ca2909b633441a189f30b76312c53745bb8a9616722bdc1990b6217ea0a6c65f0299007e3b8801e823b1d4408e45178ce2145a236c57b08d903460c480d0809727a4025459b80c636822bbc5770b75005e2bb8016826315dc09844d18aee1342036c59b00d916662cc806c8cd33f6403640c9819201b2091c12300d91326264806c823f047c0364125824a01b2095c12b00d9178e2f1806c8ba7174c03645cf8b9e01b22e6c5cd00d916c62d8806c8b5f16bc03645ad8b5a01b2266c4cd00d9177e2ef806c899f133c03644c7898e01b22e0c78100121e222c8c78100122f7a262c01b090a26621fac4a509890c9e1f08326829b001c0a640e186c6038208ec74b02390cb619683f48a2f1b5c28b41958ee606521d4c7750b21009e01383a887971d241e5412d825a125a119c777046506763bb819c81a3170406840358cf600d2312c0090c49194e004873c8ca314bc4c04129825208d217bc77305ed0b2e01187ce81171374045402d859600b2323c77717e918ae1a8862a89e3009427844e3804e138a25ec0250979190e7f281b08c7b3f8c21043fb87f62f52121c67b0485185e3418b848c23020c3874227869a388210bc217044d14ee33a853a89671dec25940dd8cea03722f9c691127d17c65aa80de8bdb01ac0f345e9a096037a2ced0d10461165666784968b1f3fec117457ba16610822a9cf0f045d14d629a81ca8a5f32f421044938886124a296c9d1047d0906021807703fe010c12045158b2a01b2120c68316da090468b872e8a13167403642d9880a0c7215dce3700d909060ff82bb04820b6463a44f39476072c19e8a7c89d7039c1ac831e891b1de43ce43ff834e1232017c4c3005d002e00583fe89d3002c6a744db801623b21b5c00b06d512fe0058646896f002c31e40a58016029222ac00b08a9013e005804e8933002c6b740e180160382104c00b0411123e0058c1a8917002c59540b1801602c2244c00b0e7108f6005823c88c3002c58a445d80163e8a203c00b0be50f0e00584f28777002c3be43858016136a1c0c00b0e650db600588ca86d3002c81b430180162b92156c00b20290aae0058c128513002c6c5426180160db212bc00b0f8508fe0058a1e846b002c4ae4231801629ea117c00b1591082e005836883cf002c52841df80161d820e5c00b15a906ce0058a8c8363002c54e41af801628e20bbc00b140505660058ac0829f002c55b414b80161a7209bc00b15b504b65308c6314bd04a62b28944823b16142c581691d5503d600580f4821b043432641058d2223ba059c11305a102260058f1114a204a453d40618016415202cc0b5020d005600580590ec2002c0308407002a041404484e917fe0c9402c87b11fda0d3c1b58ad1159e00240594105802a101c03080870bda0aac5ff8105023a0d44180848a820b018400a8407010e17b41578104823b002c02c8760802b1ec40058015080e0c8c04081ff063a0c9402c806100123fb41b58ad10167252c2b4408180160ab200ac4070646018400a81b3072202043d886e2802b002c08e805918a6101c18e83250646078400482c504161e943d8834f1fda1b8c00a8adb0df202cc09688d1121640041c9903710a236fc7c582470d5a2af2096c00b0fa641a208ec00b00b2101c18e832305560e24180876081130b14044813680b31ec408e8dbf080e01641918c8105560984031806704f6325c5c8831d00c204b4371897102620044118822f0c62005430b845c825b04742038059064636fc155812d00221c8c2ed8e08825b04745c8812d01e504762038059064604740d982ab070a0b1208ec7b1080e0e4402c831d0646047446681ff06b21b8c00a80110a2a144c2b0814580162e9a08ec00b00b21ec47e2840707220c8c030812d010204740438db1041504b637184bf1645047620383231c7604162eb8e0880b3101c030805909d60e2202cc05900c2101c04482af1c121ec42eb80f399e2037a044c2c504c2018c52d4059880e0184044825700b102267c7808080b31d7c2ed87b31c120944030840709d22ffc04480e3020a016400840898f62176c3d980891c1206c412880f30016018420384e917fe0db400d8f210e4612fc7ab86770916122411f852f093203c2079c1cb0e56079c07940df80162b3a059c4070646398471d40818712053c1c840598a1214bc5ca8017172100260048bf700c23ec2025c04b0d7500be06080b2801300242bd40158bb61ea2009c5db1f01002633f80610296002409580130192097400a86c1126627a458984cd0102118420c401580c2052c004812b005d004e030814b001204ac09284cf0026165400a802f8e1a15ea00ac6ed0fd1004e030814b001204942c7868f125e15ea004c01500c2052c004838f04aa36443b4400982ee01840a581af0eda2c841dd8061029605dc0d7876d164210841c98a3d0012077c4f4823502b2004c08e852d157606dc0a2802e801301840a581af0012037c030876d025a1082004c061035e1db451e814b02ee2c84144842107261d2c29780590012184412a8dc7157602d435e83d5028a02cc266876501963e3c479801116061cec2a9811c851301840d7876d08420a240d290b2851301840bb814b07720eea0d7c00b02ee01840a58ad50702) (q (ReplayFast.packedGroup 6 0x1f0411886f90e22063c32580f1092e10141c58179064503c60788420831f1ed43e0871108421be436184070ce218c40428c270ebe06bc0e5808104623024059817d892e03c605488828167020c04287b5002a072c0078081044210140be8515016606c200ac7b5080e19c40e5800f0f820204361818f0ebe18c41e68957002a108410180850106101410380f1181205f416281b1016604aa078c4930c9603c419142078ce238e45ce831109261d12101c671185e2e747508bcb1a91063e3da840701020a140c78c2f03af38e4765875f03ad063e04087c10f6a101c142808304f61d7c0c740b38b4202ca0c7c085079a0f4c1e18c42826319c46178e39173a3a845e58fd509061412007c7b5001e147c3e080810d86101c0988087810e021438986711e022e7459a874509060b541408bd30c6104c6040800f0bf204c40d980870ac606c42b7880702ed04ee6278b80826308bc0ac86050f62108427481cb0d961b343e08407001e147c27a859f0462020411a8687041202fc44e81310ebe06bc1b4848f138a0f541f285e502760f8c21d87c90ace05da09dc77509ea021c11882350d8608fc01f831108760cdc3a285290c46144c05e8c11094104c62cf84210eea13d429588470ebe072c210823121ae1dd40d783691bd20b8c170848f138a24342e283e311a6155c22a84b50d6102fe48589190b11003e2f7800e816708bc3bd87c10462020405981ca801f003c3d8842081772a64181406380ce018c2bb400f8176003c3ad81cb001218340d8859f0f8208c4040822f016616b432b80bf1bd23bca05fc0810f8208c41178009039602cc05f85c70b921e54294890b120a2274098849704121a842a884d4826314a411a86c30786371c0958011051a093419b89470c460a146de81af017a15242b1844b17ca06ca05fc1cb0f2a3a5424b83c31b8e04ac008824d058e251c1c9848f0df213a410382b6816714a411a85bf1d2a125c1e180b307260ebc31180bf122e21f47058586817f0a841d440b38b7e1a0449b81311209003e05d81b10a52167c3e08231045e08d4203814f09321eac2d785b70d8e1b24210877b0b7e063c007849707b609f416f82ed05d6245c3d086a50e061c0409d88a71152227442480bf06f60c5c05940bf8a520e641cb82ef09c60cfc3fe854901a202fa007c22f0ef61b2436387c10462020411a83c3078a1d746e38389035e0444128824d05c60b8469c8011114e080c0bc889d109e10dc18e82cb064a1384007418f8ef6211c45385870b0a04443518e9f07aa0f6c6e38496817702ec0a8c7b5080d04ce242844881771d6c040859f0f8208c411786c30012072c05d86570266004434487b102b2108427482090786156c07381770ab2119c2fb8605051a1b2c36682350d8605440c782af0f21063e86b86050a561b2c366818f17020964166879884b31b342e185c500ea0cdc41b86231b8a0ebc02e80b90316243448787f111a6160c358418f8a56230c30585c31689054611a86590d0e18fc0d9860b0b86244a099c0810f82167c07781330f6205640e5822f084213a410483c3064607840a889371216231423941518c1a1742099c08101de056c04186c30f82072c2cf8231045e08d417c8133031e0544311818507aa0f0c12c849708420e6c1fb89c485f319c405d8657039618342cf82310aee13b4318875f1de606dc13d868519f2251c0bb858d092d02ee2cf806700c615dc67c817716d6175421080670396152c118822f00220a34344815909d2181410483c3049a0e241c982851b7a04bc4e28937035e0f9448580bb067610ec44e884f118a0be43a884fd0c7e2c442a446898ce21a22340c5bf025d195e2d685b100d117ae25485131b91003600680108bb7158c0d944e58ac606c2040c5db010111ce5d08b8086cf04ac2e9859881030204148c4070f6a037a13cc5cd0ab502060f384e509b602042ea836d045e10843068ef5035e0b741188775046a1b34365836904e20d9c00e884f1a3a0a4405e84728103037c04087b5039505ee13c82c702f511ae2b781b2827b227409e85488103020421080df00ca14ac0f3822f046a17ac350875f035e11ac2f145eb81be019404084210b421d7c3e0836d06d227122f1c7c10461177e48b80a91de5111e2238d728bb71f0406f450f839608c40f38235084209c4717884f05b513963af875d080d13160888598832f14242cc84e5032d076e008815303b6143a207c4c5081e2f420bec203058a12140bc817d0ac1174665b82308b730b3c1db45578532155a2c4c4331c5d096e12d855a8a1f03241c8450b8d62108e25685148263219465640178262005c061402d810609ec016440f881a1c5475041f39e7a3cd433e81ff081603bc0f981531eaa03b2206c5e30bbe0042057c515015e01b2180c1af06020a2471c823e82771dd438087030d46162408a811302750c5e3ba86a50ba20fda13ec77b10fa09f425a858484fb21f443f8d3905d6108a12cc40f0e4617ac3aa40139d921d7476480130f621d7c7f6412191ea241c2d090c880271b0c76487190d76004c103840d21b609647af83510289004e36187190d76048466485db00260044704850b0996143c74d85b90cae09f418b8307018602c233fc5a10a56241c43e8e5a8cef14ac6ea8dec865f2b840f3832f047d19d65c587588ce7) (ReplayFast.packedGroup 6 0x10ac46b40058b9a0012165c5b70b9a0a042cc84c7024a01a2162c73b002100162d782c5165e0012162c71d0e360ade008812b0b310a9e3bc8694854728446258a42854310ec2da8d770d2900162d78005098e133c1e3806900ce049428340c7884e1d74063429782b6191c2e685af0502166410384c7024a0044372824f00d10a1660c80de85031734002427d80620ce2135c2e104d504563bf8115183d09ee03a8cda84cf28b42df846884b33944515425186860d24473424d880a0612125c33d0685088e0658193020d08868588ad2839b3e4c5694041899201020bfc1cd02fd07de3b38a7882ff07dc4f2831f047605fc153841684370cbc571823084330f743e64207899a1452101c4c70d7d07a62d08bfa83cb133c35c41d787da1c1c0f787bc836f02a475b41b5808639d444b41ab87a235ec1ad419f9be205520becced02f9063e2de85bf036205f60fe86e0813f13342cd809e81471c6c05141798d72126c263806882ab33b45a8415182561c34025401981e2006209dc4c518e104c601e8b2d0ab5043e596803c8033010c44b8131021e004400c8155114904c6072889681b3010c34584aa802b005459e80d881e3010c345851b194a331c64840d9802a037a051c4cd0d71027e32b8081899a01062e785148033278400c40158f82136a007c12500d9003617883410a59000600080de800b16bc28a4003a1b60032000c7b1002a108427486c301021f0400781510eb6000411781cb0d9a000c67c81770d9600240ac8231000a0104462809f027608d406c88d3061203c405140d9921a246c219879a814714542568605046a028c358883710660a5c0d382f5104601d40f883af068a113a04fc22f01021f04118800f002a05640a886c30eb600240e580010d9a000c67c8177084213a40028041118a213c3028235013e245c48388cf00ba188c4178c4f170203c4051cdc50a1501ce039860509fa13e46008b810d6237140d3839b07b607c41a282190849027e27a860d045e181447086590a2a309c31881b70dbe3bca020c6cb0d9a181411a88d11216246405f805d186a1e6c3cc84f500e613e43118497073e1ac441782471b8a09244a38b8103560e4c461884d17ba1352002ccf902ee001467c817716d61564008847b08d500160e584210462168486b86cb0d9a00243028235051a00142e182590c1604ea002c1cb0b4218341188cb7091d000e3ad81cb001205641188309045e08d42de85d719da173421084e902c6246448b88c5120e21f4392852b0b42319c1048d390b0a100c1118b4503520a8c1578fc30cb2046a000c7b1084206c404087c1002a05443ad81cb000616f411786cb0d9a00243068159046208d4274818f02c6245c483856300ba08dc0008895036608fc3378c0108ce06ec0a24001836205642b181b30d0e149c3068231061208d40bc800508ce159c0004005841e058c48c8563036608c448b890700ba213c2948ce30d961b343068309046a12a402280f7000211bc3af81af06d20a2417082cb05c613c417f400182c6245c483805d0c461ffc48c889f0ac614a467185550002028c1f280d88007005411780810f82003c0a8875b04620c243d8842109d204c411f84210362072c36586cd001205643028235031e000c13381b2800700240e58421047e05e424b81b10d961b3430681590c0a08d424885270d0e0014233846f08e2128405f844b08ae22741c280411c5e245c483805d046e1ff4001835b05c63bca001c529033e000c17080670b423a3a020c4970842072c36586cd046a0f8c1f28433066e24143118b57008221a40cf8066800b08d40ac800903961b3436581b10842063c2948605170207a40f2817d017e0e1400083e5000a027a0bec421046a00240e586cd0d96063c5c081e50a52171c0be8ce30146027c000418f918e231448d8e31017d027e21083e507c614a40e586cd0012181411a80410c461fdc19b8357075638c42e384b1122e04bc2a08814808310841f281cb001216ac1d7805d0d02123c48685c711a614542ab849e800b14a436586cd000a028c04f817d017e0cdc44e88870c4601042d5854882fb38c42e3841a80031b2c3668e2f19ba246448b891d113a231448387d71702017410c821b03ca188c70e84250fee1e0c04f80010a9105e60d881590c0a08d41cd83db186a246448b891d118a241c3eb838500ba0bb4175862306ae216c2378b810432086c21241318842072c118813101e2125a098c1b10ebe0da4059859902561454098806709920f0c38b413183ee073c0da8387049503c630685df186902ce2d0868080cf03242cc40158f821ed420380b302f2075411f86710ebe06bc144828100ce1b0c04080f1010609ec04281b7002a072c007817d088e04c44a38515092e16845cd41318ce2072c1188131023505f63da8407016619c436180810f8203c4041827b002a072c1188131173905e605986c301021f043da84070ce203c4041827b002a072c11881d702631c4421086f9010a1834779894702f903c66178e391d42004428f85dd0e8902ce3da84070ce21f0404086c30c6202cc344820300ce04c2059c7b5080e1b0c0e587c10ebe0da40d786710c6202041188085184e03c46648ecb173a0c042108205092602cc3a2849705720f6c0548875084903c63da84070ebe06bc00a81cb0102))))) (q (q (q (ReplayFast.packedGroup 6 0x1a1203dc00900f50e06002838080b7002402d459b80121cfa2cbc009222916360028fba8b1700148174589800a3fb22c3c005207510c600484308a6b001429a4585801238522c1c0091d050176004805c877b00241de409b8012026a1f7c00907dd159e0048e308aa3002469c453980122bea296c00916f5148e0048d328a3b0024423451b80121d4a288c00910fd143600489908a17002447b450580122ed227bc00512c113c6004879889db00243cd4257800a095a275c0090b0d138600486ae89ab00242c244d18012162a1bcc00906f113360028aca899300243ce44c5800a294a0e5c005039512c60028a7c8943001451d449f800a2812249c0051585123e0028ad8890700145474473800a2a7a1bbc00906ed11c600486b087a700141e9446b800a1bd2234c00515711196004878488bb0024355444f80121e1a224c005144110de0028a68885700240b18fa7122e3714875441b8da220921cbc009120e1e1a1bec0090cb61d944798b5711f6231c1cb88f5062a17f445b890704e623fc3eb837d1c360f9403d851d03e10df6004865b0bfa23841cb83ed00ea0ebc420862712bd09ce00486d10f0e09cc30d42958012196c3b288f316ae23ec46388f5052a0e9459442958012241c1d1865b0bfa238418a852306fa38d2132c5cd0e8214520aec0090eca23cc5ab819d05a20ebc594410f80120b7c5b0409d96062d5c1f38b67091901560878278801f04340074051800a002453e896114d240ec16f839502ba30d46bb8b7b013a02641f88427052a14cc41c82bf00a201546eb8d5504c90b6e1f082da8823001480841fd8cfa07f43858d0b08ca310479d8ced01d703ac2ad43a98c8e0ea41fb83e31965101e580819e87f71c2c293867b13110fc6004887a87db002440643dd800a2b421e8c0051ff90f3600280090396187c5768786878f00242a185391baa16421d9c5a9124102f600483b30b5602f464143c58b3e16842e68cf906f50e5e004870711f90546092892f02a10e1e29c801c86f7173429385fb0b321f0480743738012289400a85270a9628f42e687c10af61004497879b0b6a1be41f7817918ad0d5e2a0861882fb1c2c33e8465188205f2120c3590c2e09020efc00503bd04ce267813286ab173457c434386ce371c32b4009800a00221a0cc7715090cf62678508856f081c15b432f94be2fa452c432196d6276218bc56d04562a2a002c7b9000906e61aa81ff1ea631cc1fd81b918ee144410343058b7e2a02181c4a30f7621fa082c52702090bfe2088f6300361342002c7ad00090bee40280da85f3078476542e386da3132002c7b500090b2e77d8a61146610c43cd829501310b264268cff10fd0a1e1a38286856b2a5c4fe82a78be6201a14bc65b19b90a1614a813485031c041b942518cf62b72110c643152907362b287cb21dd070e1998a54837b173467c41a980861b4a09fcee30806201a002c75b000a037a079c23106760a240bb8c4b047d03561288c4b19a1031e3bb85c309ee161204bc5cd0ab100160798a79000a17c419e83470692073451b4005956a29e4569828501e60ad4002822114ca0a9c2a5876511e623fc5ab87d71aee16f457c8abf012e386c06340978bfa1d944798b570f361c1c47a85b50a560b0c2cb402794ca2564527832105ca0fbc0d4400581e6009c14282810eee025c3b2800511e613d42e18b57188e1e745d186f907aa43d455f8cfd17d61d741308002812f04dc06a836a800b001401380f3050214ac3bb8ab50a960a142488765188e23d447d88f30b7a171445b88c716ae1e6c72f83e30eba0ce451b882311222be455f85fd1732249c43f830510aa025a002cab512b203cc01382850df204fc3b2800511ea23ec47988b70faa2d5c14b81bd157e17a46258a1d0a1a0d4451b81c305910a0616586e7050106f6142802701e61be409f8ab50d3e18cc3ae8beb04f628dc50e81c31a4904fe32c8b8d026d001652790f50df22ad407980270eca23ec47988ff118e2d5c58187d7052e001455f870700ea0cdc4208817037a15c40f8818d00a204fa0f8c4291362109a0dec3f320b607ac065874b172e364c39f400581e6009c34f8633000a1d7413d8777065a28da0d4c3f110fd02ae34185e6812b02542144097835207c2013c285004e02ac06f8ad3012e2ad40de813706d608ac82541bd837a29e216acced15f106f651b8a65037a092c5ac4097956a025c15ac13706d608ac2f4409794f22b1c53281bd186a058448c8a4f0fa615c404b81cd9402085c50e41bd82d6073448c87d3012e1d940de8a1c839b05ac5328b7f218102ae013875d15a633c411880ab093206c40d78497186a14a448441bd94f20c942f8834904822802013cad3050a03cc3ae82b505aa000453c8a370496000409b876511e62d5c47d88c711ea05ac6298ac7156a2afc01381cd0eea058462681bd0ed6083c47083e50f3d0b5614280f30eba0ad422e816b026e037c53c8ac7156a28dc55f816104963e2c52781e109d617a215ac0d506d611740008a79146e409466888f5004f213445b836b158e2ad450e87750d9217fc0e181bd05f6187427180bd004d035623f8af9168e1a0c2ec8ced03fa157457a90b901da0abc06a8390850316bc14082cb0b9a166410384cf078a0954095801101920e2415a9080859b100c1e1871b090e) (ReplayFast.packedGroup 6 0x27b4504852719f215ec0dd804301b21004374847b08b6309c12680690a120e4c0ea812b085e0042005c605145217342a584a1126223d447d88f3120e233c4638b5700ba185c27684f117760f5420083e519f210ec00584f909fa11742388b81046e069c3c5405b83be1f0403580c921de12bc2ce805b0d1e05140b78dfc80b70eac47a88fb11e623fc3e98907119e231c5ab87d70252016c29c85910c2e0fc42fa84df11461bec5b881630b9608dc31180bf05ea0bf43318823105e210440d8073031a0a4a0b7c5270d0e04140dd80430b9e144c22d857b0b7201a2064c7c103be18340648a75092625442e6857113fa33e487d8a4b04e20074427854305b637bc2c840c980d61f04064858d099a19e425885cd03be149c343816f0ae20a1c24f844919f215ec0218101098a116c16e80690d0216da0b7c4b10b9a23cc5ab8bbb098a33e4097c571093d03262e6806b0f8203242b68a6d151212241d5860519f243e4521891705ba07a2064c1df007e1f0403585cd0a96149c343816f0eca15c433181ed075603241bd89ff13d6167c2d886570df6093409786e9059e07541ea83e107c60f9421d87450c6227bc27a8bef1c761cc415784570646164c07640c987561a1c29385cd19f215ec14e86fb049a0f840648a0a853b25541bf8a4c83db1a1c29385cd13e6283c2bd80c98376010c06c847b08ee116c61380690a12075409580c90c2200420b7c03f0f8201ac2a5836f11ea23cc4838b5703da0c241e28c9f0b2217041908b531c5e058c49e828d02de0f220f6c8f5120e016c47f87d711e62d5c47d88c7119e21343e983bf03da0eac29c861707e212942da843b061e1e5c27c84fd0c0a2dc4311829d08e107b64798b57077e23d4483805b160623ec463893d148229dc80b82dd065a2d4c5b88e01073e07b416842b787e210ea126c447138901ae01f81df0d0643bc0ef803f0f821a0c2578dfd0dae027c6b681510d0a1a3c035809f0022174c15b406b8d1e0934035468f8eca15943318a1280d71f4c094859d0bea01aa126c73b0022174c0c980e304991a1604f810502890ade47a89071b7216442cf82b68d071b5c0a885cd0b3216c432b817904aa1c347c7855a807f077c01f8ac5091e108451e8a6b0152215c47a856d1522149c34387c1055a29fc2b282871542288c2e68cf9008615ec52a845b00d2316c340c1d5059e07844b6403f807e06bc028c159092e1f04028462d89f210ea228c59f0cfd01460e580a9122e21d41d082df046a08c405e835307b630d41f884270a5a1c1c3f1403f807e01446fe406f81524352028c03f03be149c34387c107a23b0c86781df21aa02a443a8917028a16741ed8d77186a10942de86f9057215ec79f403f8f82014401f806f1d810dce7248e2f0c0101be3e08051007e433c2e6806f0b2a02a447a87650d422f82037c54b00be02a447a89170eca122462584d70d2a18b403740518b9a1284028820f0ae20e0467c849e807f149c3e085cd219e00fc5198a29144e0f6c1b98ecf146a435c223c451072f167c35a4373944e0e5c5048663050e0bdc479859f078a2d5c581837b07d20dca1cbc1df0dae1a1c2938f1f0ae227b40dd847b02a900fe3e090cf0b9a152c3428447072e1d9434e80a90d4221d448b8abd143229d477d803f0d1d0e5e47a88fb11e61a04483884d01520e5c4638b5700b62d2c5308a0d14c6185c33185ca888f1a143e090cf0a961a0c3b2805f0152245c1e584470c5b02a448b885705be135c34a8a4b0a5a1914321843a888f1734153837b012e156c2d685b1088e18b428446858f82433c2e6869f0d061d94342869d015221d448b86a114ea0fc416446a1836e198c5058cf91e451a7652b8a61050e2832342c7c10d061d940ef869f219e152c02f80a910ae21d448b868509ae1a545258a750c860b2234ac0a9122e21d40db83e914821a3e1f885b48d0b149c34386d71e3e0c82341c8f50fa6241c42680a921a62d2c1e28a570bea28fa340c8f511f623cc05488c716ae2984506807d14c519fe2e680810a2a0244267856101de21c407646798ada120a33bc6630cc228421d8c32d0c860fdc19b85c309e10e1e31182d10b4a119200dc12b0762006c0cb438182020e021bfc387064d07b61bf81ed17010c3e51a9113061e29da260c1b71485126e24d84c0858b0d9c0a88081058918e62e2848c86071be427641b78152215c0db8639180d00260048b888597002418142c980120b2a0f4c0090591009e004802683af00240eb41ab801207a205dc0090175018e00481aa800b00140314073801201ca287c0050a1d19be00486768ccb002433f4577800a15da279c00509e503d600480f481430024050432d80120cb203ec00900f911d600484748cab002433c44b7801212da047c005011d194e00486648c0700243014569801215a211cc0050471192e0048ab28c8b00246f9464380121f62313c0090ca916d600485b48c4b0024470461b801228c201fc009007d185e004876a8c1700243c94101800a0402280c0090a01128e00484a28413001410445f9801219122f9c00912bd11b6002846c894f001425345ef800a1c9a21cc009087117960048c8288bf001422f45df8012350a1dfc009077d177600286248ba300143294481801212022dbc009184112be00284ae870b00241c245af800a)) (q (ReplayFast.packedGroup 6 0x198452c40418b3e017c16f83a10bca17cc05a848917c2365c33084c0804b009425780251d860094475802503be1a1c29387c10ae20102012c1df00160094562848f147a29ac07483a10cde18140378acc804b077c343801b0016009427b84a1092610dc16f852b0f8212c42c38395005a109c2128571030e0ae424f80670cc611240dd804308f611dc22d80110aee055c0d481f5039e25b2033c52b05be1d941ce88f511e602dc16184a316ae18241ae83bc804b006c2cf800b004a28cc513852b0f82433c51490d30be6435c48586630c6a1474504857118ae0a9c4f640258a96077c03382df01520e846198b9b0bca245c4858905121e009442f87c100de0f2c2e285710b86018c55e8a751df619bc86b86a9021d018e054891707d20ce440183a105be35ac29f866f0c12018a037c6870a4e1b5c38687451da20aa400840678f82003c4bc401b8016006c0338f091f4210446ef80a903ba23d448b87650f823fcc6bb86610609019e00d800b03be18343e08067126228f42508a33144e28ac514866107b61d9417b88f511e623fc03d85a500d7241c5ab87d706e6395a033c01b00ce2b142478a6b152202a43308d2080cf1f0400d800b00ce13dc24984b1086e161c24182df0cc21d9447a88f310c22d5c2e881151b4a0fa46bb8581022e0b2c19c40678036165401cc48917c202a447a87650cc2198c0db82a28037006c76187c10036002c475814501ee077c3438527008200e421b404183be01bc86a90cf0b3a21d405f83db1c3a1b5c3868e2c8037149c00587c1003628f42508a271452433c2d083db1d2a01ac313401b8f82002c00d82ad03be25e416f8039219e02a41b888f50eca16842b8866f13e618d486b401b8f82002c00d8ac5091e29ac0748a7f219e02a42d0866f05ee215c31b8663093a288c1538a548037077c3e0800b001e006c01cc2df0d0e149c24984b10b0e0e54295802d0132109c15c81870bf616f467184cd0dae1c3408d402d90ee21cc3e9851d16ae1d9431a8c348037002c3e0800f05be433c05488f5122e1d9400d85bd1aee13c453a86350cdd006e3e085270bf6061c67c80a910ea135c2138a75036e2902007c43714c224e452b90cf0b4214ac2f983270cc628fc1538a0c8017077c00586710082072c11a81af0842019c06487c1005a003c0d8823102ee174c01c81e7013e006a033c041084206bc0ef800b092e019c04281b309ca072c054885716d609e434b81e6810b072c24b80a910ea10843388527010a167c32b87c1046208241ed8e1d0df20ae41db40678082072c0d784970152245c43a83a105be108411a81df0016021c033859f0f8208c410480bd07b60fc470e8d7706a63d6c2998e4c80cf002c6178041039606bc05488570842077c33880d703ce3a8400881df0ce22f0403340d785f2301a043cc2f0396125c054891710ea215c1d084210ce218cc3068c9303623c9c0f383e719ca301c06b87c1046210e4287852d03c609ea042c527039602a448b887508421f0411883db1aee3d6c035c5bd0d6901060ef800b00d60324016800f088a04ac2e9808503be1f0429383670b5a16c432b86e90a12010402283fb01ba134a020c671059e07543ab8c270c61003e0168671185e010400785b10cae1ba4043817b0021003e0208c2f001e032433880678b9e05ba020cc2f0f8219c429380410cae0edc16382cf0622238c33a40418a4e010402280dd024901066448ee90b9e01040fc8066805b1f04064867102ce174c095817906ce14242d88d8f204e1ba431885af1a1600b20bcc1930256174c04286710a4e14ec2bd85fb0dd216b432b8dc7080a05e43ab84d30a11059e3388c2f02ce021c008800f0b62195c374817b858e17dc3a2400f985e19c400880c902de003c33886e90516046a043c7c1019219c428f85cf02de16c432b86e9076e021c0bcc28302f505be086851482cf149c29d812591c6049209ac1bb08fa3222064c6710b9a2f04064840f024a04ac1b381970b621c2c36b8178824b19c433a81da819319c45e085cd06aa34b4008812b06ce14242d88657204e1ba4669406b80d623ac03581df001619c41aa805502cd01ae005806b1d86077c338835500aa0962035c06b095e01ac00587c103be433c0a28dfd01ee19c429380bf0dae028c1fd87571a5a0b3c00886570ba62fca05fd0d5015221d448b859d11460f6c04c8427186a1c0c29682b9026a1be46fc89f680d7002c0ef867106aa00fe02a84888017077c01f836f0016072c11a81af084205643e0823100d606c4294832703ce027c117800109d2181429c890b121a24141c288d316ae0b842ef860b0ace13b42ab824707aa098c1c48391024a0f4a04fc6d702a2027c6b683c306860042035c00b03961f041b4823102b210840d7803f03be152c2e68683045e000427486050a72016c4868875122e234c1f884ed09e211741f1862c80b7241c467846508ba167c211400b807e002c56287c111d629fc0ef85cd00b623d42b687650ae20a1c5488659140e288c2938cf90af606ec02186e908f6116c03482cf03aa1d1411e82b302a9016e2e6848f147a29fc48385910b3e16640a88acd00b60f146b8405b909a28f42478a5508da0b7429e8e008017016c761805b094228cc01f81df0b9a1f0451486831d9e28d400587650ada15c414386591456) (q (ReplayFast.packedGroup 6 0x142c05a81350086088a011c00f028a008c3e08005001e077c0128dfd00c1009633880250a4e145c29d803301c61014134402597262b9c1ac8c6118e9008e0078145001e1f04017800b005a008c133805f007237f401240398b0e38a4239402d81ee003c3e0802f000a002c0ef85270482145c011802d00bd00be4758420805b003c0ef80050ce2002c13384af219e02fc012c23103620f6c6ac4023922e241c25785a121a5003e0ef80050f82008c2ec800f15f21222011c1df0ce22f0461780110d1207440a98c931a5a0a2c024820b091219c462e8b2d0216156c06086e90235003e041867117820552002c00b03be003c00281cb035e10843e0823106d2008c36b8025036216fc29885a10166319c37c89050d72219425684d4804b1b5c6b68159046a072c676852b064e079c0128b6b1ada1c3400889e90d720244265874c804b1b5c6b683208047056411a81cb045e000427486050a72243448288d316ae177c259845d0c8e058c7178299096a15e419c826b0afd00764ca84f0800b00146fe80050f82002c0ef8ec311d612bc877859d003a319c5b7868e803b14ac633890b028a159460e801b128a114c522401b8d0e149c08281bb00860d64289845b0a3201a40cc80f0800b1f0400581df00360074562848f147a29fc1d5802f091e149c34385a10be615c43318a07000a288a00ec0231d82008c5f080230f82003c0058679003a0092011c01b004632841b8402383be1a1c293801b0f82003c00580230072328401683808073001409740238036008c6508462805b0984020402383be006c3e0800b00720eac0118ca10b4217cc2b8802c808303bc16c40238d0e149c0028b6b0a5615c4494832713dd00162ec819301ca010c2fd8005004500e62ec85711ce627ca011c45b06ea041a00dc7c10016006c562848f147a29fc1d58023005f2a4433080388047123c51e8a7f0756002c0ef85a118ce15c42f9890b140e198c4278a2300de0a9c5668a5508da181416e83c68037006c760801b0f82002c011802f092629d45438a19075619b401cc5a10be500be011801b0f82002c33c80258b4223741d586770be5008e00d8be100361f04007800b003a12c424186610eca23d447988ff109a2d5c3eb86170c8e067440b8839004615cc24f40238962083c07b813f020213140f882dd1a2a063200ec489027e14ac2b6894114da0c9c521401b8f82003c1b7800b003624c42508a3314521684295801d1412198c14385f30ad223d447983ad075e226c43e8b570c2e3694323815d067e137426c880b0b0a152200ec1df00361f04519806f0c4228d476386050016077c29584a10b4228a44988527054e06ec06c8a250802119c2258bbb161627142b58af712320ba417383ad046e0d6c20a88128037077c34385270f82003c005801b06e2008c1308045095211ec23b8011004a0e040ef801d0ae21d94016c66313d5009637886fc804704bc037820f0b4214ac2b889f313fe24a41d58c670df60c9c4858905138a213c4628b5707c60f946d28163067216f4411855908ce22ac5c0401b83be1a1c3e0800f0016006c0118951092629d450c85a10a56319c1988905149621940738bc50022100c2ae832319f211dc1598201054a16f408d84eb0dd20444017402383be002c3e0801b001e008c22483810cc6039c5e2801108060c8c67c81e1056616f4737845e8047077c00587c10036003c295801d0eca198c507892d18ce0c9c4828a0b16ae039c5e2801108060c8c67c82b30b7a39bc27d401d8b420dbc47a88fb11e6241c4638b570b22283c03e806f193d006e07b86870a4e152c10782a70376119c23d8011051a006c0118abd12a2124c53a90fb149616841d5827105ba007431389c5183a02dc0af82808047008c08084c5099a14ac71782dd0c0a147448c40238b4200940118935090224f2012c52b004a319c14e83271216241430288c50a3a2d5c5c082e11b4a191c3cf40258a5629dc520860505ba02f428e851b0356246462a83b10c45006e36b8f1e801f002c00d800f039608d40d7842102b2125c16f80a90742215c43a89170f8208c461a83db0a421c1c2128e2904da06740d88839057e2dac1dd400f8036002c3e0800f158a123c51e8a6b01d229fc86780a911ea1d94143866114462a4415688eb0b42064c072804300b21792007c7c10036056c005800f004a13dc25084930962161c16f802d090619843b288f511e6213443084a316ae2fb408785dd07d236940d181170c2900b601284a1001e1f04258839505be161c24984f70036002c295857107a200b424f85d9084a109c0c980e500ce198c2248cf90086104c0838c870309009600787c10016077c30690cf004a24c45198a2907b600e451586610eca0bdc47a88f311fe01ec2d2890716ae1f5c1b9872880730f6c0ef85270d0e16846f690d712221be476787d70dae38b42124025801e1f0400d815b001602a448b90cf0ae200e4012854b0b7e35dc2ce40398152245c43a82df219e29d477d82c90b4219bc61a86a902810096054891705be36942d08ded0bca242c487802300c5003e3e0801b001610dc513893914ae003c0428ddf0eca1f4c5b584d704e1003e5138979001e435200dc01b035e0144210401b804a19e40128ec1004a35c40128dfd004a006c2cf8041219e17cc01c808594c2) (ReplayFast.packedGroup 6 0x64c3c680e307aa319408485fb0186167c23c853b1a16193403286f90ad22bdc2974045800a07fc1a78672806b00140078035009a02c201ac00f000a00d4058400f808a003c1ee406f8226168c1cc8924801f00143af8045001e175409b80630f66003a033c76516de1782031c1210ec9014e1698004808b1ec400740398016297c13983b4804f0f64723400f801e006e3af8004801f003c257800f11d6003c876800f21de00e400785fd0cb61d9447a88fb11e623fc45b8907118e2d5c3eb8bb104e6272431290d5052a011400d802707d90116537839b07b60fc41504039801e049a013c5ab074a1702012c3d518ee13242de8206801f0114029802709ae003c5588abb14e6297c4a68067156a196477c872d000a15c403989fa801f0114029802709ae003c5628a6b14fe29542fe865b07360b94337876511ea23cc47f807b116e241c430809b16061f5c1398bf906ee0de41ff8cca801f00140228053004e135c007802512a2292c53a806f0cb204dc77c872d0a4e018c01c807381c206ea031ca750736152c2e68051120a21cc34c8397084d00960228053004e003c26b854b0cb61d9447a88f3116e2d5c5818bb1004a01440378a40801f135c530893914ae28fc32d800f0eca151c0f583f311ea23ec479807b025a231c5ab8b0307da05b40464053808a152c2498437091e11a426285fd0cb60b943b288f511e614442958050804f01142a5802715622aec52f894d1492014c47a88f316ae2c0c012805080a700143b285710e5a00dc4fd405187ce0b945ab8b0300a22612013c1a5008a009c0028be10ae200dc4fe40518c8a14b40284027808a17f432d876511ea23ec47988c716ae2c0c31280530f82437c0134053808a00142ca8571006e27c2028c3ef0875011602284690926196c2fe848f086e13dc3b288f511f623cc45b88c716ae0fa431280630962161c1ee8c350b1a014c772844d094e01ac29580510c0601e4288406b837a01cc1bd85b1125d014e00584690926196c3b288f316ae30d42c68e2f0bfa23ec463862507d223fc3eb88f5113622dc27b8e4900d614ac028819d0c06144419f87fb11aa0bb41ae86d5089a014c20f8e0280d71b0c0de80730911018e3e083dc808b0014031804515622aec5398a5f129a40f40338ef9042e34ea033c76505ee23d447988ff00f616a4035404580c60114562896514d629fc32d806705ee1b0c032859f0b422b4c0de837b0cfd0116031854b008a25445308a751df601bc09b8ef90e5a15c415a406f87361d9417b88f511e623fc03d85a9120e2d5c3eb83a31aee30d41f8873708490116031854b0bfa196c3b288f511f623cc47f88b7062a231c5ab87d717622724312806f052a0114032807d14f2426480e82b680fb0a5432d876511ea0c5402286c300e619fc2cf82f711b901ce5b5809704f21c3423d8477210203b2037c0630bfa196c3b288fb118e23cc5ab89c911ea22dc483827317620c5452b815d037a25e2031c0630f822ad2031c0630f822afa031c0630349019e2fe865b0eca23d445b886f0089018e32d876511ea22dc5d8805f052a06f43e085e880c300145b58459012d011632d876511ea22dc2fe890704e623cc2278ee5074a113416882f3017500e61cd865b149627f4172803910ae21d467280fb084d00e61cd890710c220ac72b83790c1e15f4288402580a20a546d28a490d360b941f38c070142128c066400f94c224e4535837d14bd002e1788005800a037c0028cf103be002c00280392095002e00280df000a002c1ee400d9cce0552005c005157e0184022854b00163b241d5800f001a136c2ea800512b2293c63385a10ae20b7448585f3090219bc60e80b70c0e182431b835d061a273440083df01b5003e00280df008a002c00285711402175c67c400b800a037c0028ad3004a0034005800f000a2afc4ac8a7906fe293a012c00515a600141ee8005001a08b40078045000a2afc01285e9189618ba012c005001a29e41d58959157e077c306830911ea23ec47988ff0fa6241c42688cf0152231c5ab87d704e2017463385910a72299430b83f107aa06f42d48a01004a1b7c1fa84f104ea2084417833700e61802030c005001a29e202cc5cd05750036002800d01bd01461f58638801b0034022c00519e10036002904b000a00340ef80398a063062017c5a108c900b667e8cf0801b001400683dc804b1be40b58e6f1266008e00a801984aa195a00ac36701020042006c0050bd2001400687b315a5003607b8005157e28dc00c800d0c5e23cc5818b5711f6231c3ea8015143a198c20e8023149e07ac0df821f0c8617e419c82c10fba08942b6802080473864678401b8b920fac2464019800a077c67880050bd20d940cd8c190d1600640da4015957e299450e86630359003e0028a3680170f74002c005002a002c31987c109e6003c0d7823106020a2419d86f90e161c44617823f055605dc000842115de101475384968017001400781af001605dc19d85e28017002c00781b1035e001400a87c1051208fc0ef801b0bb5003e007800b1d85003e00287c10495002e0028015001606bc3e080f2801700143e080d5002900163d8800f005e1f04011800f001600140e581af046206c41b68d58800b1f04011800f000a002c1e881450b4216746fe85ed0aca0f840478a2d0472)))) (q (q (ReplayFast.packedGroup 6 0x14600280110f62014203fc005015a1f0460c40358f6600460018011006a01fc0404045808a0012040ca79068e287203fc003006a01fc00881f680ff00d400880030be200140088051842e33c201ac0350022000c01f80050022159454d828f183100fe500834b143900d600280350022000c03f80ad183100d6008904b000a02b46348dfc8023000c3e08081002200fc03c800500062b8c044804d0cfa01440be875f006a245c286807d8b7a04c2026c0050cfa10fc026892f00f9020e00280c31d660422040c0030f820c940088081070600e2040c0050f820044001832500e61c24022ccef0562102c63280e716e60112039c1f3000900463e0801100e6000c03cc5ed06661672039c00300c70224571805f11ba0ccc436405f800a06ec34880e080a312c419984c4807f070c53f40118f82000c19280110e12071401c403d8b7a15ea01cc5651df9004600287c1000600442588349093e18ac016c2171bf900460088145000a0044012c62b1bf90046002875f000a000c3e08217002200b400280030f82085c01280110072000c012820f061218ec1a489f113f60f6c1cd85fd0b42271486c866f1d2a1c1448582eb0b7a17144628c4f053d00e60028003042e0044002821709122dac04b806b13b2119c2a986eb1e5500b632d89fb069229ca012c38d14fd00464fe834914e9003e2588347089100264ec84888007000c1ee80030cf2000c007825107a1000e002875f005a000c03280110012122c03940098f620022008c7b30013000c032802d0012122c3b288f5120e2bfc0018065001200b424585690b420024001802d09161d9447a890711e622dc20e802500ca15a42cf8dfd000a2b4c5ab800f0a9617340288a4f069a00440a585bb007203bc076835f0a2900e6002834d063e2d942b083fd12cd00460028f3d07aa0c0c01c400980060194016800f0f8200d443a88f5122e1d940ec8011007600f4244858f1bfa395c07b8c85005e15b448284d71522290c42f8425084e0024276828518e100d603288b7120e113c62f803f073629b401a8a72807f297c2ff832e807b00441cd803b94da199c53940399e92151201ac5ff17d100be33e803e804b01942928653089e051c5318a5f0bfe107c01c401194b2199c52f4003805a000c01280110916018a012c02d1bfa0044001802d004a07643b288f5120e16542d0882b11b900960fe800e8007049c01687c10916003c3b288f5120e004401a814b0006009438c864f010200ba012c00f0f8200b401a814b004a000e002834d0b760c645b2800301da1c6c62e4035801e1f0412f87b3004b00b4245876511e62c0c5ab869f001e18cc569803b14c9004600880250baa095a012c5d5002200b4245876511e623d4483869f001e18cc01280350d86113c23283930b3e017c0a5803d000a0d342dd876f060e02bc359810c80bf1754008802d09161d9447a8907006a1b0c232859f11e61a7c0078633007a001479e83fd037100d62ea8011005a122c3b288f30d3e003c3198035007b29945698b0316ae00ee01d8a4e804b0014008802d001e1754245876511e623d448380830d8611942cf8cab0266017c01e814b16ae2b4c03c834d004a0c742dd80ec807b175412f803c8107003c2ea8011006a017c03cc02d09161d94479803d80f22b4a008c02d1bfa003c3e0803d005a07643b288f5120e23cc5818b570e16175434f86330b9a020c00886c3125e113c2d885ef0b32044402f83d7010900463b288f316062d5c47a89070baa003c34f863301461ae435d84c700be00442cc859f21b206542f78085807629fa041c005001e06f4058401183ca020c034824f04a619a4008408383ca047c8408122808b00146028be7040a2e2c0619046807b003c0168dfd0cfa1c2c3268c5d1a5a310479d840d01d500ee17283e70c8a0fbc2184035800a0d3401d80a3068100b6002875f006a003c016836b010633c2016c02d00ca00f402285d48107001411580b080e72c1c3b2402d807a00b401a800f19e21c642ea847f16be2fac69e827f0fc2175c35d8f8109ce0bfa01ec085000a003c041803508fe01cc3b280b10cb200f2041c083006a00b4007808706d6018a043c005069e02aa041c083010b00d4678408386aa003a016c7b3005902063f086f280f70dac2b4407395a623cc5818b57001e01cc5324079813a293a039cb1d149d00b6002800f005a02c201dc005069a028c63b82270ff2436c0018c3b040a004401d8181067900b6002802d006d01162d08568805b003c01680358f62001400780b1000a00d40228079001e01ec4ba86c30ebe16742f690d500e6395c4858c1d0fa6275c2a7822080e7167486a8e571d2e01ca03dc005001e02c4007803500f20fec02284d70a4e19ec4ba801b00ca020426b80650b3a17b403d90d50b3e0bdc4d2852f0572303c57b40818b4210b42b4890b120a14bc3e98b571c52088203dc00f0b3a17b403d85fb032630bc3a282b9134a435203dc5d3185e1d1415c89a5107901e6002800f0cf601e403d80b100fb0014293875f06c6010c12284ab09de11aa03dc00500f2003c497843f016101e6002800f0162013600285270cf60d8c02181bb1d4a090c23c804d01861d8a039c90b15761f4c31e404d985e3c740084045800a003c0588005001e00d402285270cf60d4401985bb0106) (ReplayFast.packedGroup 6 0x840088328804300341b84017801a34ea009c00302a2016401789008023191c1f6400980121ec4007c00d0bd100260068145001e083c006800901123fbc47a88b71762003431d8571140e27ec1be89fc8013000c0128ceb00820034004400f801a15c43e08a00801b003c1ee8013003601fc01c8011001a168403d400d801e0c5c0064011801a003c00186c30b1237c416a807c801b01fc008800f007200342d081370be215a2006c00f026e00e403f80110006168403e8491002e2b8c2f9839300422b4c2eb826f0019005e007807d0b121b0c00180810bae005c021825b13d21c7c390840902e6418a040c00f15a6003c01c8a4f000616243618137002229e41f0885911e62d5c2cd84ed0b7a1be44f4825b183100e60018019007233bc0208ed9171501fe00785d50022095a03ec00f183101ee008800f15c601ea009c00f19e100160bf80048017002c00940798c56001203bcc05000901b6058800480d3002c25e4063887e0012025c00b0769012679a800480773cf4002403997ce001201bc00b0fe500d600581c6805f0f04002402d83a60012012c34f000900661a88004802f0d8c002400f8f62003a00ac6570029003e00d80190cf200640088469004a003c2248dab11e62d5c47a848f0a6a12c407b802d0202131429684c9002e191c1e885bf12ea124c30b85fd07e60c2c04d82fa802f004400784491b5623cc5ab84c90b7a13b437c802d0a4e23ec463857b002e25d42574017800a131422480110962000c249858b07e6005c497815103ca032c0b8402d800600d42574019803235c40088025003207640168ae30eca23cc5ab88fb118e23d44838003006e16842f985690ca60e4c3618277005e1c2c025838b1286067c6fe402f8b6622dc5d8801111ba2f84323802e806f07640088ae30eca23d44838003007200dc2f9403983b20044571876511ea22dc001859f002a01942d9858f0a822632016c019004a00e46b88049005a00141a88dfd00ee2f9c07382b1007500b60028351038a00b201dc20512ce30aa01cc019037a37f200cc0250022000c1b78491003200e4571803b12ca2aec297863d14fe23d447d852b0b421594483887d118e1e3c2b4805d00a61b3c20d8ac50ca20bf444785fd101e192c288843d023900ee0088ae3092200844ba85a100a600ec2b44021800a004457180f71df22b7c2d0802d11ea23ec47987d30caa152c45b87d5118e2d5c581806517621a7c0108a73142e2ac45248f150c8e087c6d283e11bd6397418582e905f500860088ae30be609dc43e889b01ee1b3c0318647075e106c1f687db21f6286421880211b0e13b2031c00b04ee000c1b78a7514820ed4295821f1b4a11d40a181390b8a1524268808b067d00e600c8025000600ac01a88eb005b00440164035800a0d445f38cef01ce010478b402d8b423be401c859d21de04a456f85690be60ebc47a88fb11e609dc4638b570c8e0fb48764015802a001200cc02500220064571802d12ca2aec2978a230c7a29fc52a88f511f6159445b8907118e2a8402e89750b9a2b1432881eb0bfa358423384bf10de157c27f82d7019608641f9402d80222b8c01a89750cf617b401d802d0ad2014e36183fb00c900ee2b28efe805b167c008859d07c2149c3b288f511e623fc45b8907119e2d5c58187d70a0a13b42de86f90bf615ec0c3842708521e0c15c8745125e228c01690ec806b2b8c0018ef915be23d445b8907006a170401bc6530726008e0a886ef00460e3a01ac0050b3e00d400ac151002900d67f3806518a60d5a00cc003004a00440de80390b3a00ac00c88ea805700ac002401980063be456f88f511f623cc45b8907118e2d5c01a85c10ca60e4c0a882c500320e3a01acbb121de000c2cf82c500ca314c451844f0c4a38bc1d683e50a0100be1d783ec805719ec015402d801617fc232814700060dbc64d898d083e09cc02b82f5076a226441b83e10a0a058410981a10e060924270402b806610143c64025804a00ac33c4025804a00ac6b88011005a196401d872d006a16846fe856d02fa290c032807d1d6100b6016820f002237f403188dd0eca23d447988b7120e2d5c2d98735005e05f403286530b1e326c2d383a9070d00be2d9876511ea22dc5f08bb106f900b60168004805700dc015856500be2a82015c6910a4e010c25581bb08862f3c002869106c6010c122843f00d2149c25584ef0376110c026862b0022017c03c859d17fa17b42f587650bf60f843a288ff030e0ae44ce402580060094234802b099a19e4002848f002218ac02681bb0202124c2338296804b00940298d7100da00bc396406d805e01b202ac67d00a900be0178dfc80db000c01580650022314c6fe85cd00c62f842c787650df6016c47a402b800a00ac0a88657002b01b400a84c70d19014e002836300861a4402685270376091425584430cae0f3c0288bfd0a2901462e68514806f013402f81cc804b00140de8024802f00140a88016806b00141b186590bce1cb200bc25d0a0e36f436d8202802300143af80030f8201fc008800506c20ee42ea8b6907f237dc59881c9060e10d40628191002d0046002800300fe1f0410680371831000e001904b0f620042001c0350022000c0288ae30ada00e402988dd068e2842028c035000601442f8800300a200d4031c06300f1)) (q (ReplayFast.packedGroup 6 0xb4419f819d019e18a2013c011001217f432f852b0b4200941d983450c36151c013801705ae0b44177833f1012224c0ce85c51232245c28e890710fa154408e80a7006e001c4e084b8804f004400485470bfa0f94219833f0672242c48882d71122231428e83af031602e40a4856f014e053401b40259b4a1c1448c8917118a21f4063863e803f000c00a8023000a1f040ac80030012083c0bb836f0462053c2fe84210a561684244802503ce02241b6801f0b8a170c01381d70e0e07bc57b84ed0c26246444e8c1d01f1009e00480110b42005c295833900ea0cfc420841b03563b14018890b1222113444e87d70a9203f40f8401780120ebc00b401f801200442d0852b0a0a3ac448c8917123a1b44367889d0a3a241c43e809b0fae0b9c00f805d0aa2210427182fd0a92203c07e811900e207c2012c02516d633ac4ec40158012000c2a580050f8208c40ac814f0bfa10842e6800d002a08bc00084e907aa0db41f283e300b6230c48b8163087613f43128b810cbe078411f80250635008e001801100121f041188159029e17f42108027047e197c2a3861b076600a429585a10046079c10d836d01261be427487050072118401685c5067e0b5c02e83af121604f4313402d8006002401684208073000c07b854b092200d42e28339110a15d201ac009005b141433289168053000c00287c102b2053c2fe8421037a0db400a4027800600143e0823102b2053c2fe8421041e312c0f3836d002a009c2e285c300be000c004814f0bfa06cc230865d03ae0ce419f881f00524374762402980220024368841b00ba0ebc485866f11720b9c01a8b3e804f002400185a10a56312c0f3820f0bfa14147588919122e1b4436788b90a3a241c04d82e700ba017c03484e30366197430e4015800600240ac85cd001a08bc00084e91c5e016c48b40058006002400887c1046205640a785fd0842125c1ed8005047e197c2a3861b005a05dc00a81b1004e16fc7148e971d2a246448e86cf0b4e231406882d704520cfa013c003002a001411f87c10052053a00ac0030012001411f87c1046200b40bb8345029e10840ac861b092e0f6c1cd854b002a079c1dd80f510ae3074483886110ee24644158c71004e15f42da401580060024008802d02ee053c21081590f8208c4002823f0a8e197c24b83db073617f41d980150b4237b41048e9512221c142e287d702050056001800902b21f041188497002a001411f802d0a9605dc1a2814f0842186c32f83db073617f4035846100721b0c33f859f0412010474a40398012437472b402d80060024002823f092e1f04118814f084203dc0168023036214dc014c0090022000c0d8852902b2197c2fe8421076608c430d8497002a1a7c01482091d2a20ac38285c9121624344828335070a180c44c82ed074e115425d844d088100a600180090022056432f85fd08420ecc0d8861b0a8e16ac16b8029005f17242e3833e80530044004800302b2197c2fe84210766151c2d582d1112606c429480150d3e35dc48c89170a8222e446283851aae08a41768029097622ba016c009000608c40ac823f0c360f6c1cd81e704360eec0498857183a1c1443088770d4e31c2011c0190389001600184970f8208c40ac814f0bfa10840178177000a079c01186930361008e00180090f8200bc002808903ce08c424b801502b2053c1078177007210841ed839b0a961734011802d036619740eb803f0b3e0824020c6270e0a062421d403f8b9a01442cc80910c8100b6001852706f61a440164005805e00140a2402d8b3e195c10486dd059e303a002c003004a00bc0ac814f0f82083c0bb80390462125c00a84210a9601ac0238005007e01042cf865704121b7401682cf0df21c14383823b03ca10ec0fd832b02b6105a020c06b0b9a014433f8599099e048c497403f800600240ac814f0f82083c0178177007208c424b801500d6108474b8e950d86114201cc0090022000c2108231092e0f6c1cd85fd0cde16842958ded05da0bac1048e951216244438287070b8a22743eb806f06720cfc22a881f083611341e68549006a03fc136402f8006002400884210f8208c424b83db073605640a785fd005e06c42948039014a12dc0278385120a17242e388631232395c02e83770872106c14d833e8073000c03c85da805f000c00487c10462125c1cd8159029e17f4210854b1896079c052866f0b9a00840d9865d03ae008c132859f041220ac38289050876217c0b48c708047000c00481e70462125c1cd850d1d2a245c2cf88610275008629386910376010c2558443079e2f3c28a40178316189a00ac0030012108400084e91d4d004e0018009084208bc2748c2c8023000c11a40098396000e0048002801f182c1fb40038036000c00b865b0041000e00d8002801b005401780228007000c006812e8007000c004c00d00d9000e00787b10012000c1b7801300ca314c01c8ab5007e019c32a8adf028e23d447d88f3116e241c46788c716ae2ec41398619083e012c168889315a605ac2cb801104262cdc563403f801a00fa01cc0410f8200e2008c01107522af2020c01300ca00240068489028a0dec2cf86550e1201846604013801a412c00681450f82004c01cc009001a1c242d085f30caa09dc56f88f5116e2ec44798b5711f6231c31d83af002e) (q (ReplayFast.packedGroup 5 0x1e0018007036613940048003029e00043e0800b000e06cc2d080050f62108400689b5047e242c45c8211045e003c03640078006002c3e08231000a01b43d880070841002e00480030f820014148800b186e014c0d98011001e1392008c06d0009003e001801900ee0b340224001800a0004036400d80060014024803b00e603bc0c183c28003000c00081b10bb6002400180010baa03dc3e0823108420014026823f00a6001c10d800d000600240088499045e0db40f381b10a5208c4210814f001e11342a08af71d62160c38187010b9209f2007c00300121264117836d03ce06c41188421029e003c3298eb11216153c45c8c1d092a1862007c003001200441b681e7036208c42d485ab0026186430f82150382087400f82d11032003c48c891d183a1f5c04a8312801f000c1188421001e0b8a009c00300120db40d88231084222d445f8b570fae0b8c296860b057a1c0c00f833e801b000c0048005009a149c11885d5084200341fd8497125e00f474b400780060024002867b003200ac2dd8033092e064c0418ea708f22c62000c003001200442ea87c1046210840a7800512ea06f402a81b308c2079c1b6821b047e025c13c866b08ce121c24280e5165a130c0aa8649000e08bc0008499131a0ecc45e88bf117622dc3eb890d0a460af402e86530ea20bbc2cf803100a212b44084007800a30bc2ea800d21023c1c2098174800b1ec400d8003001200442108159029e17f43e08231000a0dbc00a81b1002e14c42df85a100261a7c00e823f0cbe151c30d83b3004a001c48c8917113e241c43e8ec500ba154426a841b00ae0cfc44c8165097211bc2aa40078012004400185a1036216fc29881590a0a182c7148233067210cc440890b120a0e14432855109aa029c25c8007006d0076004801100061f04118814f002a06c421080170b7e168400981590ac606cc293800506de17f43488021016621a400e8393075a0ebc48c89170d861b3c17e838510fa3c7c40785510222029c1c5811902b6051403c84188043005437c81450012000c00a81b10842005c2df814f0b42158c0d98013000a0414031892f0935005e0018009002a06c4002836f0f8208c40ac814f0bfa1084006822f000213a400b823f0cbe151c30d83b30042004c329890b118a15346004021801200442d5801f05ea20dc017842a802f005400b8144803f002400885a90b560b5a00bc00302b200140068001002a06c40a7842109d23a340d981050b9e008200ac00300120044002836f0f8208c40ac814f0bfa10842a5802302ee005400f823f0cbe151c30d83450a5616841d98025004e0f840f5801705ae) (ReplayFast.packedGroup 3 0x2000c06f400180361ec40018009000a01b43e08007000210841b6800b0362158c06981b3009a014a005c00900061f04003836d08420014036823103ce00042d0814f12ea06cc230800b1d62119457b85c30b8a242c37c88b9183a00341178211131a08fc32c8c41031d0036001800512ea11840d987c1000e079c0a786330d3e05f413d823f04363254335874f0c31002e0018009000e1f04210800500da08c40f38001029e1b0c14886c50e1605f410d80350b86171420380030012001c3e0823103ce00042d080050c66125c0528209105609ec4858c1d1929)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458786 : (runProg 6 (evenMask 217) (s2458786,get4 s2458786 0) p2458786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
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
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1310 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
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
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h42 h44 h56 h58 h59 h106 h112 h122 h128
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3424,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z935,(R Z4028 u56 56),Z935,Z935⟩,Z1570,(R u57 Z2496 57)⟩,⟨⟨(R u71 Z310 71),Z3625,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1095 70),Z4103,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1783,Z2682⟩,⟨⟨Z548,Z3866,Z548,Z548⟩,(R u122 Z1308 122),(R u7 Z1978 7),Z2820⟩,⟨⟨(R u71 Z730 71),Z3952,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1456,Z2289,Z3158⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3498,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z973,Z4046,Z973,Z973⟩,Z1601,(R Z2567 u58 58)⟩,⟨⟨(R u1 Z379 1),Z3727,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1130 7),Z4131,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1846 u108 108),Z2701⟩,⟨⟨Z612,Z3897,Z612,Z612⟩,(R Z1373 u123 123),(R u112 Z2048 112),Z2847⟩,⟨⟨(R u1 Z795 1),(R Z3972 u56 56),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1488,(R u42 Z2335 42),(R Z3237 u59 59)⟩⟩,⟨⟨⟨Z163,Z3550,Z163,Z163⟩,⟨Z1001,Z4064,Z1001,Z1001⟩,Z1661,(R Z2616 u59 59)⟩,⟨⟨Z448,Z3784,Z448,Z448⟩,⟨(R Z1187 u56 56),Z4155,(R Z1187 u56 56),(R Z1187 u56 56)⟩,Z1881,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u6 Z648 6),Z3915,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1390,(R u44 (R u42 Z2128 42) 44),Z2904⟩,⟨⟨Z858,Z3988,Z858,Z858⟩,Z1512,Z2395,(R u128 (R u112 Z3310 112) 128)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3591,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1053 u69 69),Z4084,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1743 u106 106),Z2655⟩,⟨⟨Z504,Z3824,Z504,Z504⟩,(R u57 Z1225 57),(R u70 Z1935 70),Z2785⟩,⟨⟨(R u7 Z694 7),Z3935,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1413,(R (R Z2222 u105 105) u123 123),(R u122 (R Z2998 u106 106) 122)⟩,⟨⟨Z898,Z4010,Z898,Z898⟩,Z1541,Z2420,Z3373⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3441,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z945,Z4032,Z945,Z945⟩,Z1575,(R u57 Z2503 57)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3633,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1103 70),Z4108,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1794,Z2686⟩,⟨⟨(R Z576 u108 108),Z3875,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1322,(R u71 Z1994 71),(R Z2829 u56 56)⟩,⟨⟨Z745,Z3956,Z745,Z745⟩,(R (R Z1476 u89 89) u125 125),Z2300,(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3510,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z978,Z4050,Z978,Z978⟩,(R Z1612 u64 64),(R u122 Z2582 122)⟩,⟨⟨(R u1 Z386 1),Z3741,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1146 71),(R Z4136 u56 56),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1850 u108 108),Z2713⟩,⟨⟨Z619,Z3903,Z619,Z619⟩,Z1377,(R u57 (R u42 Z2067 42) 57),Z2854⟩,⟨⟨(R u1 Z806 1),Z3976,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1493,(R u42 Z2346 42),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨Z190,Z3559,Z190,Z190⟩,⟨(R Z1025 u5 5),Z4070,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R (R Z1687 u105 105) u113 113),Z2630⟩,⟨⟨(R Z472 u106 106),Z3792,(R Z472 u106 106),(R Z472 u106 106)⟩,⟨Z1194,Z4159,Z1194,Z1194⟩,Z1889,Z2760⟩,⟨⟨Z656,Z3921,Z656,Z656⟩,Z1394,(R (R u42 Z2142 42) u58 58),(R u57 Z2924 57)⟩,⟨⟨Z868,Z3992,Z868,Z868⟩,Z1518,Z2401,Z3319⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3602,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1065 6),Z4088,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1749,Z2662⟩,⟨⟨Z512,Z3835,Z512,Z512⟩,(R u57 Z1232 57),(R u70 Z1944 70),Z2791⟩,⟨⟨(R u7 Z701 7),Z3939,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1423,(R u44 Z2231 44),(R u122 Z3093 122)⟩,⟨⟨Z905,Z4014,Z905,Z905⟩,Z1549,Z2425,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3456,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z952,Z4036,Z952,Z952⟩,Z1581,Z2548⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3645,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1116 7),Z4112,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1799,Z2692⟩,⟨⟨Z580,Z3879,Z580,Z580⟩,(R Z1346 u59 59),(R u71 Z2002 71),Z2837⟩,⟨⟨Z771,Z3962,Z771,Z771⟩,(R (R Z1480 u89 89) u125 125),Z2311,(R u128 Z3199 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3519,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z986,Z4056,Z986,Z986⟩,(R u128 Z1628 128),(R Z2590 u113 113)⟩,⟨⟨(R u65 Z405 65),Z3757,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1153 71),Z4147,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1864,Z2726⟩,⟨⟨(R Z628 u69 69),Z3907,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1381,(R u57 Z2076 57),Z2858⟩,⟨⟨(R u65 Z824 65),Z3980,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1499,(R u112 Z2359 112),(R u128 (R u112 Z3298 112) 128)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3568,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1035,Z4074,Z1035,Z1035⟩,(R u42 Z1710 42),(R Z2643 u113 113)⟩,⟨⟨Z481,Z3805,Z481,Z481⟩,⟨Z1204,(R Z4163 u56 56),Z1204,Z1204⟩,(R Z1900 u69 69),Z2771⟩,⟨⟨(R u70 Z668 70),Z3927,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1404,Z2181,(R u57 Z2928 57)⟩,⟨⟨Z878,Z3998,Z878,Z878⟩,Z1531,(R u112 Z2411 112),Z3328⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3613,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1073 6),Z4093,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1763,Z2674⟩,⟨⟨Z521,Z3854,Z521,Z521⟩,Z1269,(R u70 Z1951 70),Z2800⟩,⟨⟨Z709,Z3944,Z709,Z709⟩,Z1429,(R u44 (R u42 Z2239 42) 44),(R u57 Z3111 57)⟩,⟨⟨Z919,Z4018,Z919,Z919⟩,Z1555,(R u128 (R u112 Z2469 112) 128),Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3470,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z958,Z4042,Z958,Z958⟩,Z1585,(R Z2562 u58 58)⟩,⟨⟨Z368,Z3670,Z368,Z368⟩,⟨(R u7 Z1124 7),Z4127,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1832,Z2697⟩,⟨⟨(R Z601 u5 5),Z3883,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1365,Z2038,Z2843⟩,⟨⟨(R u112 Z778 112),Z3968,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1484,(R (R Z2325 u105 105) u125 125),(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3545,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z995,Z4060,Z995,Z995⟩,(R u1 Z1644 1),Z2601⟩,⟨⟨(R u42 Z434 42),Z3778,(R u42 Z434 42),(R u42 Z434 42)⟩,⟨Z1163,Z4151,Z1163,Z1163⟩,(R Z1875 u5 5),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u6 Z641 6),Z3911,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1386,(R u44 (R u42 Z2121 42) 44),(R u128 Z2899 128)⟩,⟨⟨Z847,Z3984,Z847,Z847⟩,Z1508,(R u112 Z2371 112),(R u128 (R u112 Z3306 112) 128)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3575,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1043,Z4078,Z1043,Z1043⟩,Z1725,Z2647⟩,⟨⟨Z495,Z3816,Z495,Z495⟩,⟨Z1213,Z4167,Z1213,Z1213⟩,(R u6 Z1915 6),Z2781⟩,⟨⟨(R u70 Z679 70),(R Z3931 u56 56),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1409,(R (R (R Z2217 u105 105) u108 108) u123 123),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z894,Z4005,Z894,Z894⟩,Z1537,(R u112 Z2415 112),Z3341⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3617,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1086 70),(R Z4098 u56 56),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1775,Z2678⟩,⟨⟨(R u44 Z531 44),Z3861,(R u44 Z531 44),(R u44 Z531 44)⟩,(R Z1292 u58 58),(R u7 Z1973 7),Z2806⟩,⟨⟨(R u71 Z723 71),Z3948,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1451,Z2278,(R u57 Z3118 57)⟩,⟨⟨Z928,Z4023,Z928,Z928⟩,Z1564,(R u128 (R u112 Z2477 112) 128),Z3410⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3425,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z937,Z4029,Z937,Z937⟩,Z1571,(R u57 Z2497 57)⟩,⟨⟨(R u71 Z311 71),Z3627,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1097 70),Z4104,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1784,Z2683⟩,⟨⟨Z554,Z3868,Z554,Z554⟩,(R u122 Z1310 122),(R u71 Z1988 71),Z2821⟩,⟨⟨(R u71 Z732 71),Z3953,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1457,Z2291,Z3178⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3501,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z975,Z4047,Z975,Z975⟩,Z1608,(R u122 Z2578 122)⟩,⟨⟨(R u1 Z382 1),Z3733,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u71 Z1139 71),Z4133,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1847 u108 108),Z2703⟩,⟨⟨Z613,Z3899,Z613,Z613⟩,(R (R Z1374 u89 89) u123 123),Z2049,Z2849⟩,⟨⟨(R u1 Z798 1),Z3973,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1490,(R u42 Z2336 42),(R u128 Z3245 128)⟩⟩,⟨⟨⟨Z187,Z3553,Z187,Z187⟩,⟨Z1002,Z4065,Z1002,Z1002⟩,(R u65 Z1670 65),(R Z2618 u59 59)⟩,⟨⟨Z450,Z3786,Z450,Z450⟩,⟨Z1190,Z4156,Z1190,Z1190⟩,Z1883,Z2753⟩,⟨⟨(R u6 Z650 6),Z3916,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1391,(R u44 (R u42 Z2130 42) 44),(R u128 Z2905 128)⟩,⟨⟨Z860,Z3989,Z860,Z860⟩,Z1513,Z2396,(R u128 Z3312 128)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3593,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1057,Z4085,Z1057,Z1057⟩,(R Z1744 u106 106),Z2656⟩,⟨⟨Z506,Z3825,Z506,Z506⟩,(R u57 Z1226 57),(R u70 Z1938 70),Z2786⟩,⟨⟨(R u7 Z695 7),Z3936,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1415,(R u44 (R u42 Z2225 42) 44),Z3052⟩,⟨⟨Z900,Z4011,Z900,Z900⟩,Z1543,Z2421,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3443,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z947,Z4033,Z947,Z947⟩,Z1576,(R u57 Z2505 57)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3635,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1105,(R Z4109 u56 56),Z1105,Z1105⟩,Z1795,Z2689⟩,⟨⟨(R Z577 u108 108),Z3876,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1327,(R u71 Z1997 71),Z2833⟩,⟨⟨Z751,Z3959,Z751,Z751⟩,(R (R Z1477 u89 89) u125 125),Z2301,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3512,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z983,Z4051,Z983,Z983⟩,(R Z1613 u64 64),Z2583⟩,⟨⟨Z391,Z3752,Z391,Z391⟩,⟨(R u71 Z1148 71),Z4137,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1851 u108 108),Z2721⟩,⟨⟨Z622,Z3904,Z622,Z622⟩,Z1378,(R u57 (R u42 Z2070 42) 57),Z2855⟩,⟨⟨(R u1 Z809 1),Z3977,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1494,(R u42 Z2348 42),(R u128 Z3292 128)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3563,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z1027 u5 5),Z4071,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1693,Z2639⟩,⟨⟨Z474,Z3795,Z474,Z474⟩,⟨Z1196,Z4160,Z1196,Z1196⟩,Z1890,Z2761⟩,⟨⟨(R u70 Z661 70),Z3922,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1395,Z2170,(R u57 Z2925 57)⟩,⟨⟨Z872,Z3995,Z872,Z872⟩,Z1519,(R Z2404 u48 48),Z3320⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3606,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1067 6),Z4089,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1752,Z2663⟩,⟨⟨Z513,Z3837,Z513,Z513⟩,(R u57 Z1234 57),(R u70 Z1947 70),Z2792⟩,⟨⟨(R u7 Z703 7),Z3941,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1424,(R u44 Z2233 44),(R u128 Z3096 128)⟩,⟨⟨Z907,Z4015,Z907,Z907⟩,Z1550,Z2427,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3458,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z953,Z4038,Z953,Z953⟩,Z1582,Z2553⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3661,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1118 7),Z4123,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1826,Z2693⟩,⟨⟨Z590,Z3880,Z590,Z590⟩,(R Z1347 u59 59),(R u71 Z2003 71),Z2838⟩,⟨⟨(R u112 Z772 112),Z3965,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1481,Z2317,(R u122 Z3201 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3521,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z990,Z4057,Z990,Z990⟩,(R u128 Z1629 128),Z2594⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3763,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z1155 71),Z4148,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1866,Z2729⟩,⟨⟨Z633,Z3908,Z633,Z633⟩,Z1382,(R u57 Z2081 57),(R u128 Z2890 128)⟩,⟨⟨(R u65 Z830 65),Z3981,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1500,Z2363,(R u128 (R u112 Z3300 112) 128)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3570,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1037,Z4075,Z1037,Z1037⟩,Z1716,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z484,Z3806,Z484,Z484⟩,⟨Z1207,(R Z4164 u56 56),Z1207,Z1207⟩,(R Z1901 u69 69),(R Z2776 u56 56)⟩,⟨⟨(R u70 Z670 70),Z3928,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1405,Z2188,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z882,Z4001,Z882,Z882⟩,Z1533,(R u112 Z2412 112),Z3333⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3614,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1074 6),Z4095,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1768,Z2675⟩,⟨⟨Z522,Z3858,Z522,Z522⟩,Z1277,Z1952,Z2801⟩,⟨⟨(R u71 Z714 71),Z3945,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1431,(R u44 Z2243 44),(R u57 Z3112 57)⟩,⟨⟨Z921,Z4019,Z921,Z921⟩,Z1561,(R u112 Z2470 112),Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3472,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z960,Z4043,Z960,Z960⟩,Z1586,(R Z2563 u58 58)⟩,⟨⟨(R u1 Z370 1),Z3708,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1126 7),(R Z4128 u56 56),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1835,Z2698⟩,⟨⟨(R Z602 u5 5),Z3884,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1370 u89 89) u123 123),(R u112 Z2042 112),Z2844⟩,⟨⟨(R u112 Z784 112),Z3969,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1485,(R (R Z2327 u105 105) u125 125),(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3546,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z998,Z4061,Z998,Z998⟩,(R u1 Z1647 1),Z2607⟩,⟨⟨(R u42 Z437 42),Z3780,(R u42 Z437 42),(R u42 Z437 42)⟩,⟨Z1168,Z4152,Z1168,Z1168⟩,(R Z1876 u5 5),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u6 Z642 6),Z3912,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1387,(R u42 Z2122 42),(R u128 Z2900 128)⟩,⟨⟨Z849,Z3985,Z849,Z849⟩,Z1509,(R Z2380 u106 106),(R u128 (R u112 Z3307 112) 128)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3577,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1045,Z4080,Z1045,Z1045⟩,Z1731,Z2649⟩,⟨⟨Z496,Z3817,Z496,Z496⟩,Z1214,(R u6 Z1923 6),Z2782⟩,⟨⟨Z686,(R Z3932 u56 56),Z686,Z686⟩,Z1410,(R (R (R Z2219 u105 105) u108 108) u123 123),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z895,(R Z4007 u56 56),Z895,Z895⟩,Z1538,(R u112 Z2416 112),Z3352⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3619,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1089 70),Z4099,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1777,Z2679⟩,⟨⟨(R u44 Z534 44),Z3862,(R u44 Z534 44),(R u44 Z534 44)⟩,(R Z1293 u58 58),(R u7 Z1974 7),Z2817⟩,⟨⟨(R u71 Z726 71),Z3949,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1452,Z2280,(R u57 Z3122 57)⟩,⟨⟨Z929,Z4025,Z929,Z929⟩,Z1565,(R u112 (R Z2483 u108 108) 112),Z3412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3427,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z939,Z4030,Z939,Z939⟩,Z1572,(R u57 Z2499 57)⟩,⟨⟨(R u71 Z312 71),Z3629,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1100 70),Z4106,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1786,Z2684⟩,⟨⟨Z559,Z3873,Z559,Z559⟩,(R u122 Z1315 122),(R u71 Z1991 71),Z2823⟩,⟨⟨Z735,Z3954,Z735,Z735⟩,Z1462,Z2297,(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3505,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z976,Z4048,Z976,Z976⟩,(R Z1609 u64 64),Z2579⟩,⟨⟨(R u1 Z383 1),Z3735,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u71 Z1142 71),Z4134,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1848,Z2704⟩,⟨⟨Z616,Z3901,Z616,Z616⟩,Z1375,(R u112 Z2051 112),Z2850⟩,⟨⟨(R u1 Z802 1),Z3974,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1491,Z2337,(R u128 Z3246 128)⟩⟩,⟨⟨⟨Z188,Z3555,Z188,Z188⟩,⟨Z1003,Z4067,Z1003,Z1003⟩,(R u65 Z1673 65),(R Z2619 u59 59)⟩,⟨⟨Z459,Z3787,Z459,Z459⟩,⟨Z1191,Z4157,Z1191,Z1191⟩,Z1884,Z2758⟩,⟨⟨(R u6 Z651 6),Z3919,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1392,(R u44 (R u42 Z2132 42) 44),Z2908⟩,⟨⟨Z863,Z3990,Z863,Z863⟩,Z1516,Z2398,Z3317⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3596,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1060 6),(R Z4086 u56 56),(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1745 u106 106),Z2657⟩,⟨⟨Z507,Z3830,Z507,Z507⟩,(R u57 Z1229 57),(R u70 Z1940 70),Z2787⟩,⟨⟨(R u7 Z697 7),Z3937,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1418,(R u44 (R u42 Z2226 42) 44),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z902,Z4012,Z902,Z902⟩,Z1544,Z2422,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3445,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z950,Z4034,Z950,Z950⟩,Z1578,Z2541⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3641,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1110,Z4110,Z1110,Z1110⟩,Z1797,Z2690⟩,⟨⟨(R Z578 u108 108),Z3877,(R Z578 u108 108),(R Z578 u108 108)⟩,(R Z1344 u59 59),(R u71 Z1999 71),Z2835⟩,⟨⟨(R Z761 u48 48),Z3960,(R Z761 u48 48),(R Z761 u48 48)⟩,(R Z1478 u125 125),Z2304,(R Z3183 u58 58)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3515,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z984,Z4053,Z984,Z984⟩,(R u128 Z1620 128),(R u122 Z2584 122)⟩,⟨⟨(R u65 Z396 65),Z3754,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1150 71),Z4138,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1852,Z2722⟩,⟨⟨Z625,Z3905,Z625,Z625⟩,Z1379,(R u57 (R u42 Z2072 42) 57),Z2856⟩,⟨⟨(R u1 Z811 1),Z3978,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1496,(R u112 Z2357 112),(R u128 (R u112 Z3293 112) 128)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3564,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1032,Z4072,Z1032,Z1032⟩,(R u42 Z1701 42),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z477,Z3801,Z477,Z477⟩,⟨Z1200,Z4161,Z1200,Z1200⟩,Z1892,Z2762⟩,⟨⟨(R u70 Z664 70),Z3925,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1402,(R u44 Z2175 44),(R u57 Z2926 57)⟩,⟨⟨Z873,Z3996,Z873,Z873⟩,Z1529,(R u112 Z2409 112),Z3321⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3610,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1069 6),Z4090,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1754,Z2667⟩,⟨⟨Z516,Z3839,Z516,Z516⟩,(R u57 Z1235 57),(R u70 Z1949 70),Z2793⟩,⟨⟨(R u7 Z704 7),Z3942,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1427,(R u44 (R u42 Z2237 42) 44),(R u57 Z3106 57)⟩,⟨⟨Z913,Z4016,Z913,Z913⟩,Z1552,Z2434,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3467,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z955,Z4039,Z955,Z955⟩,Z1583,Z2554⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3663,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1120 7),Z4125,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1828,Z2694⟩,⟨⟨Z596,Z3881,Z596,Z596⟩,(R Z1348 u59 59),(R u71 Z2004 71),Z2839⟩,⟨⟨(R u112 Z775 112),Z3966,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1482,(R (R Z2323 u105 105) u125 125),Z3211⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3522,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z991,Z4058,Z991,Z991⟩,Z1634,Z2595⟩,⟨⟨Z421,Z3775,Z421,Z421⟩,⟨(R u71 Z1156 71),(R Z4149 u56 56),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1869,Z2736⟩,⟨⟨(R u6 Z635 6),Z3909,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1384,(R u57 Z2083 57),(R u128 Z2896 128)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3982,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1502,Z2365,(R u128 (R u112 Z3304 112) 128)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3572,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1039,Z4076,Z1039,Z1039⟩,Z1720,(R Z2645 u123 123)⟩,⟨⟨Z490,Z3810,Z490,Z490⟩,⟨Z1210,Z4165,Z1210,Z1210⟩,(R Z1902 u69 69),(R Z2777 u56 56)⟩,⟨⟨(R u70 Z676 70),Z3929,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1406,(R Z2196 u59 59),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z884,Z4003,Z884,Z884⟩,Z1534,(R u112 Z2413 112),Z3335⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3615,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1076 6),Z4096,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1773,Z2676⟩,⟨⟨Z526,Z3859,Z526,Z526⟩,Z1283,Z1958,Z2804⟩,⟨⟨(R u71 Z717 71),Z3946,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1439,(R (R u44 Z2248 44) u48 48),(R u57 Z3116 57)⟩,⟨⟨Z925,Z4020,Z925,Z925⟩,Z1562,(R u128 (R u112 Z2471 112) 128),Z3390⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3488,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z964,(R Z4044 u56 56),Z964,Z964⟩,Z1587,(R Z2565 u58 58)⟩,⟨⟨(R u1 Z373 1),Z3710,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1127 7),Z4129,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1837,Z2699⟩,⟨⟨Z609,Z3886,Z609,Z609⟩,(R (R Z1371 u89 89) u123 123),Z2043,Z2845⟩,⟨⟨Z786,Z3970,Z786,Z786⟩,Z1486,(R (R Z2328 u105 105) u125 125),(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3547,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z999,Z4062,Z999,Z999⟩,(R u1 Z1653 1),Z2613⟩,⟨⟨(R u42 Z440 42),Z3782,(R u42 Z440 42),(R u42 Z440 42)⟩,⟨Z1174,Z4153,Z1174,Z1174⟩,Z1879,(R Z2750 u125 125)⟩,⟨⟨(R u6 Z644 6),Z3913,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1388,(R u42 Z2124 42),(R u128 Z2902 128)⟩,⟨⟨Z854,Z3986,Z854,Z854⟩,Z1510,Z2382,(R u128 Z3308 128)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3579,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1048,Z4081,Z1048,Z1048⟩,(R Z1741 u106 106),Z2650⟩,⟨⟨Z501,Z3820,Z501,Z501⟩,(R u57 Z1220 57),(R u6 Z1924 6),Z2783⟩,⟨⟨(R u7 Z688 7),Z3933,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1411,(R (R (R Z2220 u105 105) u108 108) u123 123),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z896,(R Z4008 u56 56),Z896,Z896⟩,Z1539,(R u112 Z2418 112),Z3353⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3620,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1091 70),Z4100,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1778,Z2680⟩,⟨⟨(R u44 Z540 44),Z3863,(R u44 Z540 44),(R u44 Z540 44)⟩,(R Z1294 u58 58),(R u7 Z1976 7),Z2818⟩,⟨⟨(R u71 Z727 71),Z3950,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1453,Z2283,(R u57 Z3123 57)⟩,⟨⟨Z931,Z4026,Z931,Z931⟩,Z1566,(R u57 Z2490 57),Z3415⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3437,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z942,Z4031,Z942,Z942⟩,Z1573,(R u57 Z2502 57)⟩,⟨⟨(R u71 Z313 71),Z3632,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1102 70),Z4107,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1789,Z2685⟩,⟨⟨(R Z575 u108 108),Z3874,(R Z575 u108 108),(R Z575 u108 108)⟩,(R Z1316 u89 89),(R u71 Z1993 71),Z2824⟩,⟨⟨Z739,Z3955,Z739,Z739⟩,Z1468,Z2299,(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3509,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z977,Z4049,Z977,Z977⟩,(R Z1610 u64 64),(R u122 Z2581 122)⟩,⟨⟨(R u1 Z385 1),Z3737,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u71 Z1144 71),Z4135,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1849 u108 108),Z2707⟩,⟨⟨Z618,Z3902,Z618,Z618⟩,Z1376,(R u112 Z2054 112),Z2853⟩,⟨⟨(R u1 Z804 1),Z3975,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1492,Z2339,(R u128 Z3247 128)⟩⟩,⟨⟨⟨Z189,Z3557,Z189,Z189⟩,⟨Z1004,Z4068,Z1004,Z1004⟩,(R u65 Z1679 65),(R Z2620 u59 59)⟩,⟨⟨(R Z469 u106 106),Z3789,(R Z469 u106 106),(R Z469 u106 106)⟩,⟨Z1193,(R Z4158 u56 56),Z1193,Z1193⟩,Z1886,Z2759⟩,⟨⟨(R u6 Z653 6),Z3920,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1393,(R u42 Z2135 42),(R u57 Z2923 57)⟩,⟨⟨Z866,Z3991,Z866,Z866⟩,Z1517,Z2399,Z3318⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3598,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1063 6),Z4087,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1746,Z2661⟩,⟨⟨Z510,Z3833,Z510,Z510⟩,(R u57 Z1231 57),(R u70 Z1941 70),Z2788⟩,⟨⟨(R u7 Z700 7),Z3938,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1421,(R u44 (R u42 Z2227 42) 44),(R u128 (R u122 Z3089 122) 128)⟩,⟨⟨Z903,Z4013,Z903,Z903⟩,Z1547,Z2424,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3446,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z951,Z4035,Z951,Z951⟩,Z1579,Z2542⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3644,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1113 7),Z4111,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1798,Z2691⟩,⟨⟨(R Z579 u108 108),Z3878,(R Z579 u108 108),(R Z579 u108 108)⟩,(R Z1345 u59 59),(R u71 Z2000 71),Z2836⟩,⟨⟨(R u112 Z769 112),Z3961,(R u112 Z769 112),(R u112 Z769 112)⟩,(R (R Z1479 u89 89) u125 125),Z2306,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3517,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z985,Z4054,Z985,Z985⟩,Z1621,(R u122 Z2585 122)⟩,⟨⟨(R u65 Z399 65),Z3756,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1152 71),Z4139,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1860,Z2725⟩,⟨⟨(R Z627 u69 69),Z3906,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1380,(R u57 (R u42 Z2074 42) 57),Z2857⟩,⟨⟨(R u65 Z821 65),Z3979,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1497,(R u112 Z2358 112),(R u128 (R u112 Z3296 112) 128)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3566,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1034,(R Z4073 u56 56),Z1034,Z1034⟩,(R u42 Z1707 42),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z480,Z3803,Z480,Z480⟩,⟨Z1202,(R Z4162 u56 56),Z1202,Z1202⟩,Z1895,Z2770⟩,⟨⟨(R u70 Z667 70),Z3926,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1403,(R u44 Z2177 44),(R u57 Z2927 57)⟩,⟨⟨Z875,Z3997,Z875,Z875⟩,Z1530,(R u112 Z2410 112),Z3323⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3611,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1071 6),Z4092,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1760,(R Z2673 u56 56)⟩,⟨⟨Z519,Z3841,Z519,Z519⟩,Z1237,(R u70 Z1950 70),Z2794⟩,⟨⟨(R u7 Z706 7),Z3943,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1428,(R u44 (R u42 Z2238 42) 44),(R u57 Z3110 57)⟩,⟨⟨Z916,Z4017,Z916,Z916⟩,Z1553,(R u128 (R u112 Z2464 112) 128),Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3469,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z957,Z4041,Z957,Z957⟩,Z1584,Z2560⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3668,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1122 7),Z4126,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1831,Z2695⟩,⟨⟨Z599,Z3882,Z599,Z599⟩,Z1353,Z2005,Z2840⟩,⟨⟨Z777,Z3967,Z777,Z777⟩,Z1483,(R Z2324 u105 105),Z3231⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3524,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z992,(R Z4059 u56 56),Z992,Z992⟩,Z1640,Z2598⟩,⟨⟨(R u42 Z431 42),Z3776,(R u42 Z431 42),(R u42 Z431 42)⟩,⟨Z1158,Z4150,Z1158,Z1158⟩,(R Z1874 u5 5),Z2742⟩,⟨⟨(R u6 Z638 6),Z3910,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1385,(R u44 (R u42 Z2118 42) 44),Z2898⟩,⟨⟨Z845,Z3983,Z845,Z845⟩,Z1505,(R u112 Z2369 112),(R u128 Z3305 128)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3574,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1041,Z4077,Z1041,Z1041⟩,Z1722,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z493,Z3811,Z493,Z493⟩,⟨Z1212,Z4166,Z1212,Z1212⟩,(R u6 Z1912 6),Z2780⟩,⟨⟨(R u70 Z677 70),Z3930,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1407,Z2214,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z892,Z4004,Z892,Z892⟩,Z1535,(R u112 Z2414 112),Z3339⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3616,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1077 6),Z4097,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1774,Z2677⟩,⟨⟨Z527,Z3860,Z527,Z527⟩,(R Z1291 u58 58),(R u7 Z1971 7),Z2805⟩,⟨⟨(R u71 Z720 71),Z3947,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1450,Z2276,(R u57 Z3117 57)⟩,⟨⟨Z926,Z4022,Z926,Z926⟩,Z1563,(R u128 (R u112 Z2475 112) 128),Z3408⟩⟩⟩,⟨⟨⟨⟨Z35,Z3491,Z35,Z35⟩,⟨Z972,Z4045,Z972,Z972⟩,Z1589,(R Z2566 u58 58)⟩,⟨⟨(R u1 Z376 1),Z3719,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1129 7),Z4130,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1841,Z2700⟩,⟨⟨Z610,Z3895,Z610,Z610⟩,(R (R Z1372 u89 89) u123 123),(R u112 Z2045 112),Z2846⟩,⟨⟨Z792,(R Z3971 u56 56),Z792,Z792⟩,Z1487,Z2329,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3548,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1000,Z4063,Z1000,Z1000⟩,(R u1 Z1655 1),(R Z2615 u59 59)⟩,⟨⟨Z442,Z3783,Z442,Z442⟩,⟨(R Z1186 u56 56),(R Z4154 u56 56),(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1880,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u6 Z647 6),Z3914,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1389,(R u42 Z2126 42),(R u128 Z2903 128)⟩,⟨⟨Z856,Z3987,Z856,Z856⟩,Z1511,Z2394,(R u128 (R u112 Z3309 112) 128)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3589,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1051 u69 69),Z4083,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1742,Z2651⟩,⟨⟨Z503,Z3823,Z503,Z503⟩,(R u57 Z1223 57),(R u6 Z1925 6),Z2784⟩,⟨⟨(R u7 Z691 7),Z3934,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1412,(R (R Z2221 u108 108) u123 123),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z897,Z4009,Z897,Z897⟩,Z1540,Z2419,Z3372⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3623,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1093 70),Z4101,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1780,Z2681⟩,⟨⟨(R u44 Z543 44),Z3864,(R u44 Z543 44),(R u44 Z543 44)⟩,(R Z1295 u58 58),(R u7 Z1977 7),Z2819⟩,⟨⟨(R u71 Z729 71),Z3951,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1454,Z2287,(R u57 Z3124 57)⟩,⟨⟨Z933,Z4027,Z933,Z933⟩,Z1569,(R u57 Z2493 57),Z3422⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458786 ok2458786)
