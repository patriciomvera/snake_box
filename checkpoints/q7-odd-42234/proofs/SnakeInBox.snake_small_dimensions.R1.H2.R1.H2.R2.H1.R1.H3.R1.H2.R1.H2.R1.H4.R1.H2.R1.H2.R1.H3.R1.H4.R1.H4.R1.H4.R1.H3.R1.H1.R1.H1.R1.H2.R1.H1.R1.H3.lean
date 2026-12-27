import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2449881 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16712007864) (lf 155653) (lf 155653)) (node (lf 56628003282983) (lf 14362001413) (lf 56628003282983) (lf 56628003282983)) (lf 34638576148511) (lf 66526426865689)) (node (node (lf 1433735) (lf 3178761) (lf 1433735) (lf 1433735)) (node (lf 1053944579064422562) (lf 12214255633) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 55530505183301) (lf 69825498701911)) (node (node (lf 118207768879251) (lf 3522869) (lf 118207768879251) (lf 118207768879251)) (node (lf 33538661834789) (lf 102266661453876) (lf 33538661834789) (lf 33538661834789)) (lf 119311039013061) (lf 130857454854310)) (node (node (lf 4228112407) (lf 3457381) (lf 4228112407) (lf 4228112407)) (node (lf 136902151184567) (lf 117661971955796) (lf 136902151184567) (lf 136902151184567)) (lf 132505178595533) (lf 8389533797))) (node (node (node (lf 172037) (lf 1024093) (lf 172037) (lf 172037)) (node (lf 127005338427555) (lf 16912449541) (lf 127005338427555) (lf 127005338427555)) (lf 140200551833775) (lf 977398781112287384)) (node (node (lf 3422724115) (lf 3227925) (lf 3422724115) (lf 3422724115)) (node (lf 3288719399) (lf 15301640209) (lf 3288719399) (lf 3288719399)) (lf 8412634141899923931268) (lf 1144036915530088606)) (node (node (lf 84628054252196339615170568) (lf 3522881) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 846777897163456660) (lf 109963377180726) (lf 846777897163456660) (lf 846777897163456660)) (lf 129206509478091) (lf 62129454227497)) (node (node (lf 53328528777241) (lf 3482023) (lf 53328528777241) (lf 53328528777241)) (node (lf 1531963) (lf 136353804124246) (lf 1531963) (lf 1531963)) (lf 48933972254741) (lf 61030076833871))) (node (node (node (lf 79791760533807327459983364) (lf 8523817073) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 89464347826477860678582308) (lf 12885426183) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 106115691421881) (lf 1810525)) (node (node (lf 46732801155093) (lf 3440927) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040452263) (lf 100065759117336) (lf 16040452263) (lf 16040452263)) (lf 118210990497987) (lf 7181492323)) (node (node (lf 1269787) (lf 3195211) (lf 1269787) (lf 1269787)) (node (lf 104465954168998) (lf 119859250413626) (lf 104465954168998) (lf 104465954168998)) (lf 13758980293) (lf 136904835915945)) (node (node (lf 11476967587) (lf 3416479) (lf 11476967587) (lf 11476967587)) (node (lf 35738222026781) (lf 16912449632) (lf 35738222026781) (lf 35738222026781)) (lf 52232641372183) (lf 140203773452463))) (node (node (node (lf 1417349) (lf 14167657960940944228416) (lf 1417349) (lf 1417349)) (node (lf 8560081976655523119240) (lf 15704342535) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5033730115) (lf 139103053766869)) (node (node (lf 7822122132367603810436) (lf 3424553) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 132504104607913) (lf 100066832859176) (lf 132504104607913) (lf 132504104607913)) (lf 48933166964805) (lf 1892455)) (node (node (lf 10537361557) (lf 3473751) (lf 10537361557) (lf 10537361557)) (node (lf 35737953542185) (lf 128655746220096) (lf 35737953542185) (lf 35737953542185)) (lf 14966989007) (lf 7449960547)) (node (node (lf 125905692565667) (lf 10200743941) (lf 125905692565667) (lf 125905692565667)) (node (lf 139101174472885) (lf 139653681234026) (lf 139101174472885) (lf 139101174472885)) (lf 1777753) (lf 132507124957392)))) (node (node (node (node (lf 1204357) (lf 2089213) (lf 1204357) (lf 1204357)) (node (lf 56628540203047) (lf 786437) (lf 56628540203047) (lf 56628540203047)) (lf 69823216672815) (lf 66526426767385)) (node (node (lf 1695919) (lf 3244301) (lf 1695919) (lf 1695919)) (node (lf 4094042157) (lf 12885426193) (lf 4094042157) (lf 4094042157)) (lf 97926681115943859833552900) (lf 52232909938719)) (node (node (lf 100615985488019) (lf 3473719) (lf 100615985488019) (lf 100615985488019)) (node (lf 11363464596172608782372) (lf 117659824472116) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 7969930299079227113608) (lf 1908841)) (node (node (lf 12819112095) (lf 3408231) (lf 12819112095) (lf 12819112095)) (node (lf 106115288703145) (lf 126458065109076) (lf 106115288703145) (lf 106115288703145)) (lf 1080978823360118928) (lf 8389435469))) (node (node (node (lf 1220741) (lf 2089087) (lf 1220741) (lf 1220741)) (node (lf 8486285992611741450374) (lf 139271) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9371810785588751548574) (lf 1794139)) (node (node (lf 82814444134824463330082835) (lf 3227927) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4228243499) (lf 15704342545) (lf 4228243499) (lf 4228243499)) (lf 1630279) (lf 6510338137)) (node (node (lf 84122774184073) (lf 3227973) (lf 84122774184073) (lf 84122774184073)) (node (lf 34638307680279) (lf 12214599734) (lf 34638307680279) (lf 34638307680279)) (lf 1053955576194228418) (lf 66528037642313)) (node (node (lf 106113677910173) (lf 3473779) (lf 106113677910173) (lf 106113677910173)) (node (lf 33539064422427) (lf 125358956118106) (lf 33539064422427) (lf 33539064422427)) (lf 12544200349672429617172) (lf 69826438291535))) (node (node (node (lf 7379454313395251101828) (lf 8523751489) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 89464347826477860678565896) (lf 14227767303) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 106115691389089) (lf 53332555816989)) (node (node (lf 83418980840616371454885892) (lf 3359011) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 35737416622121) (lf 116558433779736) (lf 35737416622121) (lf 35737416622121)) (lf 127008023060679) (lf 7181459491)) (node (node (lf 50031738707987) (lf 3490127) (lf 50031738707987) (lf 50031738707987)) (node (lf 104465886920854) (lf 128655343566906) (lf 104465886920854) (lf 104465886920854)) (lf 14832738501) (lf 132506789388457)) (node (node (lf 29139809902627) (lf 3441023) (lf 29139809902627) (lf 29139809902627)) (node (lf 68723570860085) (lf 131956697071716) (lf 68723570860085) (lf 68723570860085)) (lf 12617969311018801217558) (lf 9372026984762365821102))) (node (node (node (lf 1679533) (lf 3219847) (lf 1679533) (lf 1679533)) (node (lf 58826892337187) (lf 16643981319) (lf 58826892337187) (lf 58826892337187)) (lf 6644392003) (lf 139103053717709)) (node (node (lf 30238247673875) (lf 3162411) (lf 30238247673875) (lf 30238247673875)) (node (lf 3691421747) (lf 116559507521576) (lf 3691421747) (lf 3691421747)) (lf 99135754527527676485877828) (lf 57731273252903)) (node (node (lf 12684894365) (lf 3391835) (lf 12684894365) (lf 12684894365)) (node (lf 66524279119913) (lf 139650862661696) (lf 66524279119913) (lf 66524279119913)) (lf 16040714443) (lf 7181459499)) (node (node (lf 125906229469349) (lf 12080021509) (lf 125906229469349) (lf 125906229469349)) (node (lf 139100905971869) (lf 138555109113976) (lf 139100905971869) (lf 139100905971869)) (lf 48934106603545) (lf 1085498367650955440)))) (node (node (node (node (lf 1335431) (lf 2089195) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 15435874309) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 106115691372719) (lf 136903762043081)) (node (node (lf 401425) (lf 3162383) (lf 401425) (lf 401425)) (node (lf 499757) (lf 14227767313) (lf 499757) (lf 499757)) (lf 117111747289283) (lf 69825364418591)) (node (node (lf 6715326495144419672198) (lf 3391803) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11363464596172608667668) (lf 126455917625396) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 8560262142083443753096) (lf 57731273498665)) (node (node (lf 14966579355) (lf 3539303) (lf 14966579355) (lf 14966579355)) (node (lf 136901614280873) (lf 138552693194836) (lf 136901614280873) (lf 136901614280873)) (lf 5704933395) (lf 13429788193593710182444))) (node (node (node (lf 188423) (lf 17114718431) (lf 188423) (lf 188423)) (node (lf 1384489) (lf 11274616839) (lf 1384489) (lf 1384489)) (lf 35738356260913) (lf 12765570287955625001034)) (node (node (lf 84672462880915) (lf 3473689) (lf 84672462880915) (lf 84672462880915)) (node (lf 11879702699) (lf 16643981329) (lf 11879702699) (lf 11879702699)) (lf 47834058006599) (lf 53332555735073)) (node (node (lf 101715631349909) (lf 3260743) (lf 101715631349909) (lf 101715631349909)) (node (lf 11437260579666835947542) (lf 131953610063926) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 1679437) (lf 132506789404901)) (node (node (lf 864779649745649808) (lf 3375481) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 11584834534455804051498) (lf 136354072559706) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 121510330671253) (lf 132507192090831))) (node (node (node (lf 237573) (lf 8389599297) (lf 237573) (lf 237573)) (node (lf 101716705222823) (lf 14630469639) (lf 101716705222823) (lf 101716705222823)) (lf 7121298999747529801888) (lf 68725718605901)) (node (node (lf 99516339626131) (lf 3522851) (lf 99516339626131) (lf 99516339626131)) (node (lf 91882494649641645491191824) (lf 125354526933016) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 127008023109831) (lf 57731139018789)) (node (node (lf 120407194820755) (lf 3391829) (lf 120407194820755) (lf 120407194820755)) (node (lf 31339772813337) (lf 139650460008506) (lf 31339772813337) (lf 31339772813337)) (lf 5436465223) (lf 136905372803273)) (node (node (lf 55528357437477) (lf 3277185) (lf 55528357437477) (lf 55528357437477)) (node (lf 95509714830349899516968988) (lf 128658296356966) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 122610110881943) (lf 7584211025))) (node (node (node (lf 647185) (lf 3285391) (lf 647185) (lf 647185)) (node (lf 58827831861283) (lf 17046683655) (lf 58827831861283) (lf 58827831861283)) (lf 13624729795) (lf 1135028616763703452)) (node (node (lf 47832447000599) (lf 3211569) (lf 47832447000599) (lf 47832447000599)) (node (lf 3959873587) (lf 125355600674856) (lf 3959873587) (lf 3959873587)) (lf 99135754527527676485861384) (lf 13208337187768711561254)) (node (node (lf 14832607389) (lf 3318163) (lf 14832607389) (lf 14832607389)) (node (lf 66524816023577) (lf 13422559304) (lf 66524816023577) (lf 66524816023577)) (lf 8781650092566125297862) (lf 130857655943338)) (node (node (lf 8412526037914533249156) (lf 12482723845) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 35738356244535) (lf 66526426882121) (lf 679987)))) (node (node (node (node (lf 1597603) (lf 1925307) (lf 1597603) (lf 1597603)) (node (lf 100617059377319) (lf 16107044869) (lf 100617059377319) (lf 100617059377319)) (lf 140200686117023) (lf 119311307448473)) (node (node (lf 1450129) (lf 3326223) (lf 1450129) (lf 1450129)) (node (lf 12685025453) (lf 14630469649) (lf 12685025453) (lf 12685025453)) (lf 125907840344261) (lf 140202699579599)) (node (node (lf 31338296188951) (lf 3522875) (lf 31338296188951) (lf 31338296188951)) (node (lf 103366442524836) (lf 138550545711156) (lf 103366442524836) (lf 103366442524836)) (lf 58829979607107) (lf 66527500755017)) (node (node (lf 1318945) (lf 3506539) (lf 1318945) (lf 1318945)) (node (lf 136902151184537) (lf 125358687682646) (lf 136902151184537) (lf 136902151184537)) (lf 6107586627) (lf 62129856929871))) (node (node (node (lf 1237127) (lf 8523849849) (lf 1237127) (lf 1237127)) (node (lf 31338833174537) (lf 12214255623) (lf 31338833174537) (lf 31338833174537)) (lf 4362575921) (lf 12765570287405265141786)) (node (node (lf 46731190509587) (lf 3195163) (lf 46731190509587) (lf 46731190509587)) (node (lf 11745452199) (lf 17046683665) (lf 11745452199) (lf 11745452199)) (lf 56630687948871) (lf 6913040483)) (node (node (lf 7969822190145161576596) (lf 3457353) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105015777091751) (lf 105565599039546) (lf 105015777091751) (lf 105015777091751)) (lf 663629) (lf 136905372803303)) (node (node (lf 6644080675) (lf 3506553) (lf 6644080675) (lf 6644080675)) (node (lf 11584834533905444192282) (lf 15435874400) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 120960574849172) (lf 140203907735759))) (node (node (node (lf 1286289) (lf 8121098337) (lf 1286289) (lf 1286289)) (node (lf 128104984289445) (lf 15301640199) (lf 128104984289445) (lf 128104984289445)) (lf 869299194036617376) (lf 53332555767837)) (node (node (lf 117108525703317) (lf 3227943) (lf 117108525703317) (lf 117108525703317)) (node (lf 132504104607919) (lf 136349643374616) (lf 132504104607919) (lf 132504104607919)) (lf 8486466157489772093574) (lf 15571132580)) (node (node (lf 2214830107) (lf 3539285) (lf 2214830107) (lf 2214830107)) (node (lf 66524816023607) (lf 119859653066816) (lf 66524816023607) (lf 66524816023607)) (lf 7449862223) (lf 9150666052579048063144)) (node (node (lf 95119098552483) (lf 139269) (lf 95119098552483) (lf 95119098552483)) (node (lf 103916399665309) (lf 139653412798566) (lf 103916399665309) (lf 103916399665309)) (lf 122060287959190) (lf 7583965233))) (node (node (node (lf 1302673) (lf 3482023) (lf 1302673) (lf 1302673)) (node (lf 837765199746654370) (lf 11274616849) (lf 837765199746654370) (lf 837765199746654370)) (lf 55530236715075) (lf 53332690034767)) (node (node (lf 84023517438318590189256710) (lf 3391797) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3959840787) (lf 136350717116456) (lf 3959840787) (lf 3959840787)) (lf 119311039013063) (lf 131407277777063)) (node (node (lf 4228128799) (lf 3514795) (lf 4228128799) (lf 4228128799)) (node (lf 101717107974297) (lf 131954818023496) (lf 101717107974297) (lf 101717107974297)) (lf 53331750395977) (lf 7181475917)) (node (node (lf 25841275035683) (lf 13422362629) (lf 25841275035683) (lf 25841275035683)) (lf 35738356211743) (lf 66526963769429) (lf 8120901689))))) (node (node (node (node (node (lf 286725) (lf 16711876792) (lf 286725) (lf 286725)) (node (lf 56628540153895) (lf 14362386518) (lf 56628540153895) (lf 56628540153895)) (lf 69823216705591) (lf 66526963769417)) (node (node (lf 1695879) (lf 3227913) (lf 1695879) (lf 1695879)) (node (lf 1417261) (lf 12215001142) (lf 1417261) (lf 1417261)) (lf 55531042054213) (lf 53332690001951)) (node (node (lf 100615985504407) (lf 3359031) (lf 100615985504407) (lf 100615985504407)) (node (lf 29140480991253) (lf 105565196386356) (lf 29140480991253) (lf 29140480991253)) (lf 128107132035269) (lf 127558852591782)) (node (node (lf 86441664369572614550798358) (lf 3506533) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 101717107875993) (lf 119860995244116) (lf 101717107875993) (lf 101717107875993)) (lf 132505178595529) (lf 7584129101))) (node (node (node (lf 303109) (lf 1024061) (lf 303109) (lf 303109)) (node (lf 127005875298467) (lf 16912523388) (lf 127005875298467) (lf 127005875298467)) (lf 140200551833759) (lf 1117012018962530456)) (node (node (lf 5570207763) (lf 3277077) (lf 5570207763) (lf 5570207763)) (node (lf 4228259887) (lf 15302008932) (lf 4228259887) (lf 4228259887)) (lf 8412670170696942895236) (lf 1144036915530023070)) (node (node (lf 84628054252200188107210760) (lf 3547567) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1499191) (lf 116560447045686) (lf 1499191) (lf 1499191)) (lf 120410282221763) (lf 66527500738633)) (node (node (lf 53330676293657) (lf 3359091) (lf 53330676293657) (lf 53330676293657)) (node (lf 34638710399019) (lf 138552827412566) (lf 34638710399019) (lf 34638710399019)) (lf 12544200349672429731908) (lf 61030076833839))) (node (node (node (lf 110512261243017) (lf 8523817057) (lf 110512261243017) (lf 110512261243017)) (node (lf 89464347790445215167578120) (lf 12886007872) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 106115691421873) (lf 53332555817045)) (node (node (lf 46732801187861) (lf 3178785) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040583343) (lf 102264782405656) (lf 16040583343) (lf 16040583343)) (lf 127007083520195) (lf 6913024067)) (node (node (lf 32437539397651) (lf 3244363) (lf 32437539397651) (lf 32437539397651)) (node (lf 104465954168982) (lf 12483035194) (lf 104465954168982) (lf 104465954168982)) (lf 14832738507) (lf 128108608430249)) (node (node (lf 11476983971) (lf 3359103) (lf 11476983971) (lf 11476983971)) (node (lf 68723839311931) (lf 17046683744) (lf 68723839311931) (lf 68723839311931)) (lf 12617996333166656897094) (lf 9372026984762366017742))) (node (node (node (lf 1679493) (lf 3162371) (lf 1679493) (lf 1679493)) (node (lf 8560118005452542083208) (lf 15704580202) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 5570601027) (lf 121510733455517)) (node (node (lf 7822230220957683957892) (lf 3457321) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7084346957107568115856) (lf 102265856147496) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 57729259987013) (lf 57731273482311)) (node (node (lf 12684861595) (lf 3490135) (lf 12684861595) (lf 12684861595)) (node (lf 35737953542169) (lf 131954281152576) (lf 35737953542169) (lf 35737953542169)) (lf 16040730831) (lf 7449960523)) (node (node (lf 125906229436579) (lf 10201636888) (lf 125906229436579) (lf 125906229436579)) (node (lf 139101174472877) (lf 136355548954736) (lf 139101174472877) (lf 139101174472877)) (lf 53332287348821) (lf 132507124957360)))) (node (node (node (node (lf 1335429) (lf 2072811) (lf 1335429) (lf 1335429)) (node (lf 88858040197222780681601030) (lf 1089632) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 69823216672799) (lf 119311441764553)) (node (node (lf 927837191354318982) (lf 3260685) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 401453) (lf 12886089792) (lf 401453) (lf 401453)) (lf 112713432342723) (lf 69825364451407)) (node (node (lf 118208171532435) (lf 3506487) (lf 118208171532435) (lf 118208171532435)) (node (lf 11363464596172608782356) (lf 119858847760436) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 8560226109437932765320) (lf 62129454243941)) (node (node (lf 14966595743) (lf 3424615) (lf 14966595743) (lf 14966595743)) (node (lf 106115288703129) (lf 128657088397396) (lf 106115288703129) (lf 106115288703129)) (lf 5839167571) (lf 8389435437))) (node (node (node (lf 1351813) (lf 8523735135) (lf 1351813) (lf 1351813)) (node (lf 8486322021408760414342) (lf 1187975) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 9371810785588751483038) (lf 51133398278171)) (node (node (lf 10134659219) (lf 3277079) (lf 10134659219) (lf 10134659219)) (node (lf 4228243495) (lf 15704662122) (lf 4228243495) (lf 4228243495)) (lf 43435608825923) (lf 6510338129)) (node (node (lf 119307280507029) (lf 3342661) (lf 119307280507029) (lf 119307280507029)) (node (lf 30239992635415) (lf 125356540198966) (lf 30239992635415) (lf 30239992635415)) (lf 1053962173398221003) (lf 66528037642281)) (node (node (lf 106113677910169) (lf 3506547) (lf 106113677910169) (lf 106113677910169)) (node (lf 34638576115755) (lf 126458467762266) (lf 34638576115755) (lf 34638576115755)) (lf 121510599237829) (lf 69826438291503))) (node (node (node (lf 237585) (lf 8523620417) (lf 237585) (lf 237585)) (node (lf 97318121824421) (lf 14228185172) (lf 97318121824421) (lf 97318121824421)) (lf 106115691323553) (lf 51133398294605)) (node (node (lf 86321931657363) (lf 3391779) (lf 86321931657363) (lf 86321931657363)) (node (lf 35737416605737) (lf 117657945423896) (lf 35737416605737) (lf 35737416605737)) (lf 118211393151171) (lf 1876069)) (node (node (lf 10404224882845128286226) (lf 3178833) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1515577) (lf 131953878499386) (lf 1515577) (lf 1515577)) (lf 990906280989769924) (lf 136904835899593)) (node (node (lf 55528088969251) (lf 3473791) (lf 55528088969251) (lf 55528088969251)) (node (lf 68723839311925) (lf 136354743648356) (lf 68723839311925) (lf 68723839311925)) (lf 12617996333166656798742) (lf 9372022478413690945710))) (node (node (node (lf 918828892453732484) (lf 3227907) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 58827831877675) (lf 16644104312) (lf 58827831877675) (lf 58827831877675)) (lf 97322144410151951708749891) (lf 139103053717661)) (node (node (lf 47830433718291) (lf 3195179) (lf 47830433718291) (lf 47830433718291)) (node (lf 3959857203) (lf 117659019165736) (lf 3959857203) (lf 3959857203)) (lf 99135164195684672269221896) (lf 56631493189671)) (node (node (lf 14832378013) (lf 3440987) (lf 14832378013) (lf 14832378013)) (node (lf 66524279119897) (lf 116561655005256) (lf 66524279119897) (lf 66524279119897)) (lf 14966972615) (lf 7181262891)) (node (node (lf 125906229502117) (lf 12080685108) (lf 125906229502117) (lf 125906229502117)) (node (lf 9298023808194401632412) (lf 139654620758136) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 53332287348809) (lf 132506722107568)))) (node (node (node (node (lf 1597575) (lf 2089179) (lf 1597575) (lf 1597575)) (node (lf 96218610196643) (lf 15436128358) (lf 96218610196643) (lf 96218610196643)) (lf 106115691372703) (lf 119311441666201)) (node (node (lf 663569) (lf 3211535) (lf 663569) (lf 663569)) (node (lf 97318390292645) (lf 14228267092) (lf 97318390292645) (lf 97318390292645)) (lf 125907840311491) (lf 122610245099727)) (node (node (lf 7895918115861830975622) (lf 3440955) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 103916265447573) (lf 128654940913716) (lf 103916265447573) (lf 103916265447573)) (lf 1663051) (lf 66528037642343)) (node (node (lf 12819095703) (lf 3391851) (lf 12819095703) (lf 12819095703)) (node (lf 136901614280857) (lf 139652204838996) (lf 136901614280857) (lf 136901614280857)) (lf 6107619411) (lf 1957999))) (node (node (node (lf 319495) (lf 17114718399) (lf 319495) (lf 319495)) (node (lf 31338833174565) (lf 11275395112) (lf 31338833174565) (lf 31338833174565)) (lf 35738356162593) (lf 12765570287955625000986)) (node (node (lf 1220629) (lf 3490073) (lf 1220629) (lf 1220629)) (node (lf 11879702695) (lf 16644186232) (lf 11879702695) (lf 11879702695)) (lf 56630151028807) (lf 6510321697)) (node (node (lf 119307817394325) (lf 3375433) (lf 119307817394325) (lf 119307817394325)) (node (lf 11437233557518980268054) (lf 136351656640566) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 5167996997) (lf 136904835916005)) (node (node (lf 1335331) (lf 3408249) (lf 1335331) (lf 1335331)) (node (lf 11584834534455804051482) (lf 138553095848026) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 120960776315076) (lf 140203907735783))) (node (node (node (lf 368645) (lf 8389533793) (lf 368645) (lf 368645)) (node (lf 128104984289447) (lf 14630838362) (lf 128104984289447) (lf 128104984289447)) (lf 869299194305118384) (lf 68725718605853)) (node (node (lf 117108525670547) (lf 3227941) (lf 117108525670547) (lf 117108525670547)) (node (lf 106114751783085) (lf 126454038577176) (lf 106114751783085) (lf 106114751783085)) (lf 7896134315035445444742) (lf 13134550210374361710628)) (node (node (lf 837756402579759250) (lf 3424597) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 66524279136309) (lf 109964048269376) (lf 66524279136309) (lf 66524279136309)) (lf 7449731147) (lf 136905372803241)) (node (node (lf 55528894308389) (lf 57349) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115557187765) (lf 131956831289446) (lf 106115557187765) (lf 106115557187765)) (lf 119311441649815) (lf 7584210993))) (node (node (node (lf 647199) (lf 3326211) (lf 647199) (lf 647199)) (node (lf 10994520702001000833058) (lf 17046757502) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 111063963566275) (lf 1135028616763637916)) (node (node (lf 47832446984211) (lf 3260721) (lf 47832446984211) (lf 47832446984211)) (node (lf 3691405347) (lf 126455112319016) (lf 3691405347) (lf 3691405347)) (lf 114912455614661) (lf 13208364209916567142438)) (node (node (lf 1302559) (lf 3408225) (lf 1302559) (lf 1302559)) (node (lf 66524279021593) (lf 125357748158536) (lf 66524279021593) (lf 66524279021593)) (lf 1712209) (lf 7584178277)) (node (node (lf 8412526040113556504708) (lf 12483338298) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 35738356244511) (lf 48934106505241) (lf 203416228479026)))) (node (node (node (node (lf 873787397950718084) (lf 1794235) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005338443943) (lf 16107217008) (lf 127005338443943) (lf 127005338443943)) (lf 105015911309487) (lf 136903762026649)) (node (node (lf 1712273) (lf 3490067) (lf 1712273) (lf 1712273)) (node (lf 12684992677) (lf 14630920282) (lf 12684992677) (lf 12684992677)) (lf 125908377215173) (lf 140202699579551)) (node (node (lf 48930482233367) (lf 3178813) (lf 48930482233367) (lf 48930482233367)) (node (lf 103366442524820) (lf 139650057355316) (lf 103366442524820) (lf 103366442524820)) (lf 12175328513094859710530) (lf 66527500754985)) (node (node (lf 35736342749209) (lf 3244397) (lf 35736342749209) (lf 35736342749209)) (node (lf 136901614182553) (lf 126458199326806) (lf 136901614182553) (lf 136901614182553)) (lf 6107586579) (lf 69826572574823))) (node (node (node (lf 1368199) (lf 8523849841) (lf 1368199) (lf 1368199)) (node (lf 57728185999399) (lf 12214919222) (lf 57728185999399) (lf 57728185999399)) (lf 4362575905) (lf 14967087323)) (node (node (lf 46732801122323) (lf 3244315) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819226795) (lf 17046839422) (lf 12819226795) (lf 12819226795)) (lf 98531217821732469624815622) (lf 7181475939)) (node (node (lf 7969822186296669536392) (lf 3490121) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105015777091735) (lf 109963645616186) (lf 105015777091735) (lf 105015777091735)) (lf 630853) (lf 132506789404873)) (node (node (lf 3422871587) (lf 3539321) (lf 3422871587) (lf 3422871587)) (node (lf 855787295844155546) (lf 15704342624) (lf 855787295844155546) (lf 855787295844155546)) (lf 1761367) (lf 140203907735727))) (node (node (node (lf 1417361) (lf 8120967233) (lf 1417361) (lf 1417361)) (node (lf 128105521160357) (lf 15301927012) (lf 128105521160357) (lf 128105521160357)) (lf 869298094524989600) (lf 68725718556749)) (node (node (lf 117110136316053) (lf 3260711) (lf 117110136316053) (lf 117110136316053)) (node (lf 106114751766697) (lf 138548666662936) (lf 106114751766697) (lf 106114751766697)) (lf 8486466157489704943750) (lf 127558718357668)) (node (node (lf 1946378261) (lf 3359063) (lf 1946378261) (lf 1946378261)) (node (lf 31339772715033) (lf 12885688384) (lf 31339772715033) (lf 31339772715033)) (lf 100949364644900102929465414) (lf 8855486620552901755048)) (node (node (lf 99517145063587) (lf 1187845) (lf 99517145063587) (lf 99517145063587)) (node (lf 139100906021045) (lf 131957099724906) (lf 139100906021045) (lf 139100906021045)) (lf 118761685827734) (lf 132507192074449))) (node (node (node (lf 1433745) (lf 3514795) (lf 1433745) (lf 1433745)) (node (lf 1053937981860438178) (lf 11275477032) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 46734412128323) (lf 69825498701915)) (node (node (lf 84023517546408279781031942) (lf 3424565) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1482805) (lf 138549740404776) (lf 1482805) (lf 1482805)) (lf 128107132035271) (lf 128108608413863)) (node (node (lf 2080595991) (lf 3375461) (lf 2080595991) (lf 2080595991)) (node (lf 136901614297269) (lf 136352864600136) (lf 136901614297269) (lf 136901614297269)) (lf 62128917192777) (lf 7181475885)) (node (node (lf 30239321546787) (lf 13422862408) (lf 30239321546787) (lf 30239321546787)) (lf 69823350956087) (lf 53332287332377) (lf 1693419987324829752))))) (node (node (node (node (node (lf 548869) (lf 136904768684216) (lf 548869) (lf 548869)) (node (lf 30239724199971) (lf 14630469637) (lf 30239724199971) (lf 30239724199971)) (lf 69823216705583) (lf 53332287234073)) (node (node (lf 1433759) (lf 3178765) (lf 1433759) (lf 1433759)) (node (lf 368683) (lf 12482723857) (lf 368683) (lf 368683)) (lf 55531042086981) (lf 52232909938767)) (node (node (lf 118208171548823) (lf 3408183) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339638464533) (lf 109963242962996) (lf 31339638464533) (lf 31339638464533)) (lf 128107668906181) (lf 1071984270166769830)) (node (node (lf 10805829787) (lf 3539301) (lf 10805829787) (lf 10805829787)) (node (lf 136901614297257) (lf 14227865684) (lf 136901614297257) (lf 136901614297257)) (lf 132505178579145) (lf 7584129069))) (node (node (node (lf 565253) (lf 16980353213) (lf 565253) (lf 565253)) (node (lf 127005875364007) (lf 17046683653) (lf 127005875364007) (lf 127005875364007)) (lf 7084410014100092207262) (lf 1117012018962432152)) (node (node (lf 1812127763) (lf 3162391) (lf 1812127763) (lf 1812127763)) (node (lf 7449485359) (lf 15435874321) (lf 7449485359) (lf 7449485359)) (lf 8412670172895966150788) (lf 1144036915261587614)) (node (node (lf 84628054252200188107194376) (lf 3424579) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 34638441930775) (lf 117659958689846) (lf 34638441930775) (lf 34638441930775)) (lf 129206509461699) (lf 66527500738601)) (node (node (lf 87045020344130017658339344) (lf 3391859) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 34638710399003) (lf 139652339056726) (lf 34638710399003) (lf 34638710399003)) (lf 12544200349672429731860) (lf 69826438324303))) (node (node (node (lf 6198790635083801870468) (lf 8523817025) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 89464347826474012186542088) (lf 13422362631) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 106115691421857) (lf 53332555817037)) (node (node (lf 83417800140907063963435012) (lf 3211553) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8781505959783715651750) (lf 105563317338136) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 118211393167559) (lf 6913024035)) (node (node (lf 50031738724379) (lf 3260747) (lf 50031738724379) (lf 50031738724379)) (node (lf 101167352037526) (lf 125356808634426) (lf 101167352037526) (lf 101167352037526)) (lf 14027432133) (lf 136905372803301)) (node (node (lf 93469629776035) (lf 3383707) (lf 93469629776035) (lf 93469629776035)) (node (lf 33539064504365) (lf 126459138850916) (lf 33539064504365) (lf 33539064504365)) (lf 103366625961301253300994070) (lf 9372026984762366017710))) (node (node (node (lf 1417373) (lf 3187075) (lf 1417373) (lf 1417373)) (node (lf 8560118009301034123400) (lf 16107044871) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 6644342851) (lf 139103053766861)) (node (node (lf 7822230220957885309060) (lf 3506473) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8855234388183685070992) (lf 105564391079976) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 40136939708425) (lf 57731273482279)) (node (node (lf 14832345243) (lf 3539287) (lf 14832345243) (lf 14832345243)) (node (lf 66524816023605) (lf 136352327729216) (lf 66524816023605) (lf 66524816023605)) (lf 13893198023) (lf 7449960491)) (node (node (lf 99517413531813) (lf 11274616837) (lf 99517413531813) (lf 99517413531813)) (node (lf 139101174472861) (lf 138554572243056) (lf 139101174472861) (lf 139101174472861)) (lf 48934106603593) (lf 1085498367650955440)))) (node (node (node (node (lf 1597573) (lf 2072795) (lf 1597573) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 15301640197) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115691405495) (lf 136903762043093)) (node (node (lf 139273) (lf 3293453) (lf 139273) (lf 139273)) (node (lf 4094009381) (lf 13422362641) (lf 4094009381) (lf 4094009381)) (lf 117111478853827) (lf 69825364451359)) (node (node (lf 118209782145171) (lf 3522871) (lf 118209782145171) (lf 118209782145171)) (node (lf 11363446580124630417428) (lf 12080382004) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 8560262138234951729288) (lf 66527500755045)) (node (node (lf 10671579287) (lf 3457383) (lf 10671579287) (lf 10671579287)) (node (lf 136902151184565) (lf 131955623329876) (lf 136902151184565) (lf 136902151184565)) (lf 6107603027) (lf 13429734147099646853164))) (node (node (node (lf 1613957) (lf 8523604031) (lf 1613957) (lf 1613957)) (node (lf 8486322024707362447494) (lf 10200743943) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 9371806279240076607646) (lf 52232909905947)) (node (node (lf 10403094675) (lf 3375385) (lf 10403094675) (lf 10403094675)) (node (lf 7449468967) (lf 16107044881) (lf 7449468967) (lf 7449468967)) (lf 47833655337027) (lf 6510338081)) (node (node (lf 119307817394327) (lf 3162439) (lf 119307817394327) (lf 119307817394327)) (node (lf 34638307581975) (lf 126456051843126) (lf 34638307581975) (lf 34638307581975)) (lf 1053962173263995074) (lf 62129453998121)) (node (node (lf 106113677893785) (lf 3539315) (lf 106113677893785) (lf 106113677893785)) (node (lf 34638576050203) (lf 128657491050586) (lf 34638576050203) (lf 34638576050203)) (lf 121510599237781) (lf 132507192090855))) (node (node (node (lf 368657) (lf 8389599345) (lf 368657) (lf 368657)) (node (lf 101716168335525) (lf 14362001415) (lf 101716168335525) (lf 101716168335525)) (lf 106115557171377) (lf 68725718605909)) (node (node (lf 99516071190675) (lf 3424547) (lf 99516071190675) (lf 99516071190675)) (node (lf 62126769446953) (lf 119856968712216) (lf 62126769446953) (lf 62126769446953)) (lf 127007486173379) (lf 6778806341)) (node (node (lf 10404368998033204142098) (lf 3342673) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 35737953558581) (lf 136351925076026) (lf 35737953558581) (lf 35737953558581)) (lf 1695823) (lf 136904835899561)) (node (node (lf 55528894275619) (lf 3506559) (lf 55528894275619) (lf 55528894275619)) (node (lf 68723570810909) (lf 138553766936676) (lf 68723570810909) (lf 68723570810909)) (lf 12617996332616565440534) (lf 1974385))) (node (node (node (lf 253969) (lf 3252619) (lf 253969) (lf 253969)) (node (lf 58827026554915) (lf 16912449543) (lf 58827026554915) (lf 58827026554915)) (lf 13356277955) (lf 1135028616763703500)) (node (node (lf 30238650343447) (lf 3260715) (lf 30238650343447) (lf 30238650343447)) (node (lf 3557187619) (lf 119858042454056) (lf 3557187619) (lf 3557187619)) (lf 99135754527523827993837576) (lf 13208364209916567371846)) (node (node (lf 12684861589) (lf 3490139) (lf 12684861589) (lf 12684861589)) (node (lf 35737953443865) (lf 117661166649416) (lf 35737953443865) (lf 35737953443865)) (lf 16040714439) (lf 61030076801099)) (node (node (lf 6641602578041397330052) (lf 12214255621) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 9298010295745849426076) (lf 139654889193596) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 66526963769431) (lf 811091)))) (node (node (node (node (lf 1335443) (lf 2089147) (lf 1335443) (lf 1335443)) (node (lf 100616656707747) (lf 15704342533) (lf 100616656707747) (lf 100616656707747)) (lf 140200686117047) (lf 136903762043033)) (node (node (lf 1187977) (lf 3244303) (lf 1187977) (lf 1187977)) (node (lf 11611234469) (lf 14362001425) (lf 11611234469) (lf 11611234469)) (lf 125908377182403) (lf 140202699612375)) (node (node (lf 7896026205551422750854) (lf 3473723) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101716973625493) (lf 131953475846196) (lf 101716973625493) (lf 101716973625493)) (lf 58829979623499) (lf 62129454243913)) (node (node (lf 14966579351) (lf 3441003) (lf 14966579351) (lf 14966579351)) (node (lf 106115288604825) (lf 119861129461846) (lf 106115288604825) (lf 106115288604825)) (lf 5839151171) (lf 62129856929895))) (node (node (node (lf 581639) (lf 17114587327) (lf 581639) (lf 581639)) (node (lf 22542605918217) (lf 12080021511) (lf 22542605918217) (lf 22542605918217)) (lf 4362592289) (lf 12765570287955624935450)) (node (node (lf 29138736029715) (lf 3522841) (lf 29138736029715) (lf 29138736029715)) (node (lf 12819243183) (lf 16912449553) (lf 12819243183) (lf 12819243183)) (lf 56630687899719) (lf 6510223393)) (node (node (lf 6789122479188201341064) (lf 3408201) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11437260579666835849238) (lf 138550679928886) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 630859) (lf 128108608659657)) (node (node (lf 2617548835) (lf 3449251) (lf 2617548835) (lf 2617548835)) (node (lf 11584834534455803985946) (lf 139652607492186) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 120960776315028) (lf 132507192058063))) (node (node (node (lf 630789) (lf 8389533761) (lf 630789) (lf 630789)) (node (lf 128105521160359) (lf 786439) (lf 128105521160359) (lf 128105521160359)) (lf 869299194305118368) (lf 53332555767885)) (node (node (lf 117110136283283) (lf 3162407) (lf 117110136283283) (lf 117110136283283)) (node (lf 106114751783081) (lf 128653061865496) (lf 106114751783081) (lf 106114751783081)) (lf 8486430125394151096454) (lf 128108474179749)) (node (node (lf 981871590655615122) (lf 3473749) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 35737953558569) (lf 116561118134336) (lf 35737953558569) (lf 35737953558569)) (lf 6375989319) (lf 132506789159081)) (node (node (lf 55528894341157) (lf 1105925) (lf 55528894341157) (lf 55528894341157)) (node (lf 139101174472891) (lf 136354877866086) (lf 139101174472891) (lf 139101174472891)) (lf 122609976533143) (lf 62129856913457))) (node (node (node (lf 647215) (lf 3350935) (lf 647215) (lf 647215)) (node (lf 10994736874783114616866) (lf 10200743953) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1613893) (lf 1826911)) (node (node (lf 47832447049751) (lf 3309873) (lf 47832447049751) (lf 47832447049751)) (node (lf 3691405331) (lf 128654135607336) (lf 3691405331) (lf 3691405331)) (lf 119310502125765) (lf 13208364209366475784230)) (node (node (lf 2214846491) (lf 3440993) (lf 2214846491) (lf 2214846491)) (node (lf 106115288719541) (lf 126457259802696) (lf 106115288719541) (lf 106115288719541)) (lf 53331750412361) (lf 8389533803)) (node (node (lf 8412526040113757855876) (lf 12885426181) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 69823350956091) (lf 66526426882073) (lf 2039929)))) (node (node (node (node (lf 1089541) (lf 1144052859522465978) (lf 1089541) (lf 1089541)) (node (lf 127005875314855) (lf 16643981317) (lf 127005875314855) (lf 127005875314855)) (lf 105015911309471) (lf 136903761928345)) (node (node (lf 1543675923) (lf 3522835) (lf 1543675923) (lf 1543675923)) (node (lf 846773498580123812) (lf 786449) (lf 846773498580123812) (lf 846773498580123812)) (lf 125908377247941) (lf 1144036915530088654)) (node (node (lf 48932092846103) (lf 3277117) (lf 48932092846103) (lf 48932092846103)) (node (lf 101167217803412) (lf 102266795671606) (lf 101167217803412) (lf 101167217803412)) (lf 12175328519691929477186) (lf 57731273269289)) (node (node (lf 53328528793625) (lf 3342701) (lf 53328528793625) (lf 53328528793625)) (node (lf 7084382990303170461848) (lf 128657222615126) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 1744981) (lf 62129856897103))) (node (node (node (lf 1630343) (lf 8523849825) (lf 1630343) (lf 1630343)) (node (lf 31338833158153) (lf 12482723847) (lf 31338833158153) (lf 31338833158153)) (lf 4362477601) (lf 14967070875)) (node (node (lf 29139004497941) (lf 3277083) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040452267) (lf 92369177608216) (lf 16040452267) (lf 16040452267)) (lf 98531217821735768159698950) (lf 6778806339)) (node (node (lf 7969822190145161576584) (lf 3539273) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 101717107859607) (lf 116560715481146) (lf 101717107859607) (lf 101717107859607)) (lf 761933) (lf 132506789404841)) (node (node (lf 87650737709102135901454371) (lf 3187075) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1548349) (lf 16107044960) (lf 1548349) (lf 1548349)) (lf 52232641470487) (lf 131407411994831))) (node (node (node (lf 1679505) (lf 7584096321) (lf 1679505) (lf 1679505)) (node (lf 6789194545579406164104) (lf 15435874311) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1597507) (lf 68725718556701)) (node (node (lf 117110136348821) (lf 3375401) (lf 117110136348821) (lf 117110136348821)) (node (lf 132503030833321) (lf 139648178307096) (lf 132503030833321) (lf 132503030833321)) (lf 1646665) (lf 15369535652)) (node (node (lf 4093878293) (lf 3408215) (lf 4093878293) (lf 4093878293)) (node (lf 66524279136297) (lf 125357211287616) (lf 66524279136297) (lf 66524279136297)) (lf 14027448523) (lf 9150634525732254580904)) (node (node (lf 125905424130211) (lf 1089553) (lf 125905424130211) (lf 125905424130211)) (node (lf 106115557138605) (lf 136355146301546) (lf 106115557138605) (lf 106115557138605)) (lf 999917878962077846) (lf 132507192074417))) (node (node (node (lf 1695889) (lf 3547567) (lf 1695889) (lf 1695889)) (node (lf 1053944579064430763) (lf 12080021521) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 55531042021443) (lf 53332690034719)) (node (node (lf 87421443301523) (lf 3473717) (lf 87421443301523) (lf 87421443301523)) (node (lf 31339638579237) (lf 139649252048936) (lf 31339638579237) (lf 31339638579237)) (lf 128107668906183) (lf 131407143297191)) (node (node (lf 4228112411) (lf 3391845) (lf 4228112411) (lf 4228112411)) (node (lf 106115288719529) (lf 138551887888456) (lf 106115288719529) (lf 106115288719529)) (lf 101553901350691461298487312) (lf 8389484621)) (node (node (lf 56627600613411) (lf 14227767301) (lf 56627600613411) (lf 56627600613411)) (lf 69823350956063) (lf 66526426865737) (lf 136904835801273))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 136904768684216) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628540137507) (lf 14630821978) (lf 56628540137507) (lf 56628540137507)) (lf 69823216705567) (lf 66526963769369)) (node (node (lf 1695903) (lf 3195149) (lf 1695903) (lf 1695903)) (node (lf 3288703013) (lf 12483436602) (lf 3288703013) (lf 3288703013)) (lf 97926681079912863791333380) (lf 69825364451415)) (node (node (lf 118209782161559) (lf 3424567) (lf 118209782161559) (lf 118209782161559)) (node (lf 93089501971846011145191444) (lf 116560312827956) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 128107668971721) (lf 130857387475110)) (node (node (lf 10805829783) (lf 3359079) (lf 10805829783) (lf 10805829783)) (node (lf 136901614297241) (lf 125358553464916) (lf 136901614297241) (lf 136901614297241)) (lf 941365585509941392) (lf 8389533773))) (node (node (node (lf 1122437) (lf 16980345020) (lf 1122437) (lf 1122437)) (node (lf 6715398561535624495238) (lf 17046741118) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 9371810785588751548590) (lf 1117012018828214424)) (node (node (lf 3422740499) (lf 3211543) (lf 3422740499) (lf 3422740499)) (node (lf 3154468903) (lf 15436226662) (lf 3154468903) (lf 3154468903)) (lf 8412670172896167501956) (lf 6510338141)) (node (node (lf 88520954929301) (lf 3178821) (lf 88520954929301) (lf 88520954929301)) (node (lf 31339772698647) (lf 119858981978166) (lf 31339772698647) (lf 31339772698647)) (lf 981897982156300482) (lf 57731139051561)) (node (node (lf 87046201075363972919820304) (lf 3424627) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 33539064487963) (lf 14630518874) (lf 33539064487963) (lf 33539064487963)) (lf 12544182333624451366932) (lf 69826438324271))) (node (node (node (lf 7379382255801213173892) (lf 8523751521) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 89464347826477860678582280) (lf 13422878792) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 106115691389105) (lf 68725987057755)) (node (node (lf 83418980732527781374738436) (lf 3277089) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1450033) (lf 109961363914776) (lf 1450033) (lf 1450033)) (lf 127007486189767) (lf 7181459523)) (node (node (lf 50031738740763) (lf 3359055) (lf 50031738740763) (lf 50031738740763)) (node (lf 855785096552431766) (lf 126456320278586) (lf 855785096552431766) (lf 855785096552431766)) (lf 14832771277) (lf 132506789388489)) (node (node (lf 1351717) (lf 3408255) (lf 1351717) (lf 1351717)) (node (lf 33539064504349) (lf 128658162139236) (lf 33539064504349) (lf 33539064504349)) (lf 12617996333166656897046) (lf 8855513644349823500462))) (node (node (node (lf 1679517) (lf 3195139) (lf 1679517) (lf 1679517)) (node (lf 8560118009301034107016) (lf 16107233392) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 5033746499) (lf 139103053766813)) (node (node (lf 1237015) (lf 3522857) (lf 1237015) (lf 1237015)) (node (lf 8855301943827497320592) (lf 109962437656616) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 48933166948361) (lf 61029942616103)) (node (node (lf 10805813397) (lf 3359067) (lf 10805813397) (lf 10805813397)) (node (lf 31339638497305) (lf 138551351017536) (lf 31339638497305) (lf 31339638497305)) (lf 14966972619) (lf 7181459531)) (node (node (lf 125905692598437) (lf 11275378728) (lf 125905692598437) (lf 125905692598437)) (node (lf 139100905971885) (lf 139654083887216) (lf 139100905971885) (lf 139100905971885)) (lf 66526426882133) (lf 132507124760752)))) (node (node (node (node (lf 1204359) (lf 2072763) (lf 1204359) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 15301910628) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 140200686117051) (lf 119311441764505)) (node (node (lf 270353) (lf 3326221) (lf 270353) (lf 270353)) (node (lf 368677) (lf 13422960712) (lf 368677) (lf 368677)) (lf 125907571876035) (lf 69825364418639)) (node (node (lf 118209782210711) (lf 3359035) (lf 118209782210711) (lf 118209782210711)) (node (lf 11363464594523139899412) (lf 125356405981236) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 8560262142083443769480) (lf 57731273498697)) (node (node (lf 12819095707) (lf 3506535) (lf 12819095707) (lf 12819095707)) (node (lf 101716973658265) (lf 136353669906516) (lf 101716973658265) (lf 101716973658265)) (lf 5704933443) (lf 13429788193594112835628))) (node (node (node (lf 73735) (lf 1720444884026638398) (lf 73735) (lf 73735)) (node (lf 8486322024707295297670) (lf 10201653272) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1581121) (lf 50033349713947)) (node (node (lf 10403111059) (lf 3408153) (lf 10403111059) (lf 10403111059)) (node (lf 7449600047) (lf 16107315312) (lf 7449600047) (lf 7449600047)) (lf 56629748359235) (lf 6510321745)) (node (node (lf 88520954912905) (lf 3227975) (lf 88520954912905) (lf 88520954912905)) (node (lf 11437260579666835947558) (lf 128655075131446) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 1053962173398212802) (lf 66527500509225)) (node (node (lf 725166411895472272) (lf 3252619) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 32439015923739) (lf 131956025983066) (lf 32439015923739) (lf 32439015923739)) (lf 119311307415701) (lf 140203907735787))) (node (node (node (lf 630801) (lf 8389599329) (lf 630801) (lf 630801)) (node (lf 128104447402149) (lf 14362402902) (lf 128104447402149) (lf 128104447402149)) (lf 106115557105825) (lf 51133398294557)) (node (node (lf 117108257235091) (lf 3457315) (lf 117108257235091) (lf 117108257235091)) (node (lf 91882494582086001678942224) (lf 10201333784) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 127008023044291) (lf 6778806309)) (node (node (lf 87421711769747) (lf 3375445) (lf 87421711769747) (lf 87421711769747)) (node (lf 31339772813353) (lf 138550948364346) (lf 31339772813353) (lf 31339772813353)) (lf 5436465227) (lf 128108474212521)) (node (node (lf 29140078370853) (lf 3211649) (lf 29140078370853) (lf 29140078370853)) (node (lf 95509714830349899919622172) (lf 139653278580836) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 122610110881991) (lf 925807))) (node (node (node (lf 385041) (lf 3260675) (lf 385041) (lf 385041)) (node (lf 58827831894059) (lf 16912539772) (lf 58827831894059) (lf 58827831894059)) (lf 13624713411) (lf 995415378645057692)) (node (node (lf 47830836387863) (lf 3178801) (lf 47830836387863) (lf 47830836387863)) (node (lf 3557187603) (lf 11275075624) (lf 3557187603) (lf 3557187603)) (lf 99135754527527676485877768) (lf 13208364209916567371814)) (node (node (lf 14832345237) (lf 3539291) (lf 14832345237) (lf 14832345237)) (node (lf 66524816023593) (lf 119860189937736) (lf 66524816023593) (lf 66524816023593)) (lf 16040845519) (lf 13355938164155175485482)) (node (node (lf 8412490009117514285188) (lf 12214902838) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1564735) (lf 53332287348761) (lf 811059)))) (node (node (node (node (lf 1597587) (lf 1925339) (lf 1597587) (lf 1597587)) (node (lf 127004935774371) (lf 15704563818) (lf 127004935774371) (lf 127004935774371)) (lf 140200686117039) (lf 136903762026697)) (node (node (lf 1319057) (lf 3260687) (lf 1319057) (lf 1319057)) (node (lf 11879686309) (lf 14362484822) (lf 11879686309) (lf 11879686309)) (lf 117111747322053) (lf 122610245099679)) (node (node (lf 1253401) (lf 3506491) (lf 1253401) (lf 1253401)) (node (lf 103915996881045) (lf 136351522422836) (lf 103915996881045) (lf 103915996881045)) (lf 58829979639883) (lf 62129454243881)) (node (node (lf 14966841503) (lf 3457387) (lf 14966841503) (lf 14966841503)) (node (lf 136902151184553) (lf 14362083414) (lf 136902151184553) (lf 136902151184553)) (lf 5839151123) (lf 69826572574827))) (node (node (node (lf 1122439) (lf 140203706269886) (lf 1122439) (lf 1122439)) (node (lf 57727649128487) (lf 12080701492) (lf 57727649128487) (lf 57727649128487)) (lf 35738221944865) (lf 12765561280206010400794)) (node (node (lf 46730922074131) (lf 3162395) (lf 46730922074131) (lf 46730922074131)) (node (lf 16040468655) (lf 16912621692) (lf 16040468655) (lf 16040468655)) (lf 56630687883331) (lf 106389051217826615441096736)) (node (node (lf 7969714099905612644488) (lf 3424585) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11437260579116744491030) (lf 139650191573046) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 5436448837) (lf 128108608659625)) (node (node (lf 2885984291) (lf 3473785) (lf 2885984291) (lf 2885984291)) (node (lf 11584825526706189451290) (lf 15301640288) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 118761551593620) (lf 132507192058031))) (node (node (node (lf 9887797121271134814212) (lf 8389402689) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716705222821) (lf 1106016) (lf 101716705222821) (lf 101716705222821)) (lf 869299194305052832) (lf 68725987057749)) (node (node (lf 99516339658901) (lf 3211559) (lf 99516339658901) (lf 99516339658901)) (node (lf 132503030849705) (lf 131951596797976) (lf 132503030849705) (lf 132503030849705)) (lf 8486466154191170060422) (lf 15571132612)) (node (node (lf 1286173) (lf 3490133) (lf 1286173) (lf 1286173)) (node (lf 35737953558553) (lf 117660629778496) (lf 35737953558553) (lf 35737953558553)) (lf 7449731143) (lf 136904835670185)) (node (node (lf 88253503491431971867082756) (lf 1089543) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 103916399665325) (lf 138553901154406) (lf 103916399665325) (lf 103916399665325)) (lf 122060287959238) (lf 925745))) (node (node (node (lf 9961593105864873607174) (lf 3416479) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 102815948431523) (lf 10201735192) (lf 102815948431523) (lf 102815948431523)) (lf 46734143692867) (lf 53332690034775)) (node (node (lf 84022336846697872777953286) (lf 3375413) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3959840803) (lf 131952670539816) (lf 3959840803) (lf 3959840803)) (lf 128106595147973) (lf 131407277777095)) (node (node (lf 2214846487) (lf 3490145) (lf 2214846487) (lf 2214846487)) (node (lf 101717107974313) (lf 128656283091016) (lf 101717107974313) (lf 101717107974313)) (lf 62128917192783) (lf 8389484645)) (node (node (lf 1368103) (lf 12885991488) (lf 1368103) (lf 1368103)) (lf 35738356211759) (lf 53332287332425) (lf 8121032793)))) (node (node (node (node (lf 73733) (lf 2072701) (lf 73733) (lf 73733)) (node (lf 100617059360931) (lf 16644087928) (lf 100617059360931) (lf 100617059360931)) (lf 140200551866551) (lf 1117012018962530504)) (node (node (lf 1812111379) (lf 3178773) (lf 1812111379) (lf 1812111379)) (node (lf 1433647) (lf 1187936) (lf 1433647) (lf 1433647)) (lf 7822338331541218279556) (lf 1004422578034032798)) (node (node (lf 84628054252200188107210772) (lf 3350935) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 103366241058964) (lf 105565330604086) (lf 103366241058964) (lf 103366241058964)) (lf 113813212455107) (lf 62129454227529)) (node (node (lf 35736342732825) (lf 3285391) (lf 35736342732825) (lf 35736342732825)) (node (lf 9150418326558640242840) (lf 131955757547606) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 46734814781461) (lf 69826438324327))) (node (node (node (lf 40134926082057) (lf 8523849793) (lf 40134926082057) (lf 40134926082057)) (node (lf 89462576903014139050622984) (lf 12483354682) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 96716463925156082222497824) (lf 999920078253801626)) (node (node (lf 46731190542357) (lf 3408159) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819226791) (lf 98966247473176) (lf 12819226791) (lf 12819226791)) (lf 113812943986883) (lf 6778806307)) (node (node (lf 7969822190145161560200) (lf 3162443) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 105015642742935) (lf 117660227125306) (lf 105015642742935) (lf 105015642742935)) (lf 14027432139) (lf 136904835915977)) (node (node (lf 11208532131) (lf 3219847) (lf 11208532131) (lf 11208532131)) (node (lf 35738222026805) (lf 16643981408) (lf 35738222026805) (lf 35738222026805)) (lf 47834326425623) (lf 140203773452495))) (node (node (node (lf 1286277) (lf 14167666970339759226944) (lf 1286277) (lf 1286277)) (node (lf 8560118009301034123428) (lf 15436144742) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 4765294659) (lf 121510733455565)) (node (node (lf 6641530511650192507012) (lf 3408169) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 132504104607917) (lf 98967321215016) (lf 132504104607917) (lf 132504104607917)) (lf 44535120453701) (lf 127558718357668)) (node (node (lf 10805813403) (lf 3424599) (lf 10805813403) (lf 10805813403)) (node (lf 66524279136281) (lf 126456722931776) (lf 66524279136281) (lf 66524279136281)) (lf 14027448519) (lf 1925227)) (node (node (lf 99517413499043) (lf 1187973) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115557138589) (lf 138554169589866) (lf 106115557138589) (lf 106115557138589)) (lf 122060220711062) (lf 132506789224625))) (node (node (node (lf 1302663) (lf 3383707) (lf 1302663) (lf 1302663)) (node (lf 1053944578930204834) (lf 12080783412) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 46734412161093) (lf 53332690001999)) (node (node (lf 100615582834835) (lf 3506485) (lf 100615582834835) (lf 100615582834835)) (node (lf 31339638579221) (lf 100067638165556) (lf 31339638579221) (lf 31339638579221)) (lf 128106595147913) (lf 130857454854342)) (node (node (lf 6375596059) (lf 3424613) (lf 6375596059) (lf 6375596059)) (node (lf 106115288719513) (lf 139651399532616) (lf 106115288719513) (lf 106115288719513)) (lf 114912858317001) (lf 8389484589)) (node (node (lf 30239724216359) (lf 14228168788) (lf 30239724216359) (lf 30239724216359)) (lf 34638576148527) (lf 48933972287513) (lf 16712007896))))))
set_option maxRecDepth 524288 in
private def p2449881 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x326c1d84307858e06640118021118e24cc49a887f10ee243c47c8c9d07620c1c4f889e918e227d41e9838d08b5327616381990046008464dc3bd086e27d422d8c91871a0c344f44c818e661ffa25dc0e702f6046408d81f703fe080c3eb8a11140209cc4fc84bb13b2274c63b4c6989da1e6643d893a8977046c08c879884e700940118021097613244d98c6510ee27f44a8897d0b4e1fb43698c68846f07dc08d811902f6039c0118021054e09cc1d783a9046e324410189ed19021c24372871d0e361ba44fc8a1d18da27a418388f710fe256c4d18c971402326c2de87f29937170c2c589fd1933185c3ff4c978c221ffa640c9ed02f609cc1d483af023604640738c80992b10545124c91846e05ec153827307520ebc1d681f702360464073805113b2008c01080030002274c5088c9113da084446b88d911b621a4436887111722254455814d00ee03ec342859319021c2464a8a1d18da27a418388f710fe256c63e4c958e121cac50c87010e061e4c3d984a9144a170c649c82f12be26d44e44c818046008400f824911be238c43b887911f226dc6404c91942207dc08d811900aa276401280230042007c4e980f114021f5c3848c79143a316c4fc872d14321c0438187930f6612a45128c8b138621fc47b8933060e13ac4f48c7f00ee2244432894b0afa068c647c9f5191b0e344004c8b905e1ab45044c7f8aea282263cc7090e5e317e4fc84c90e051f5e5008a1113b20094011801f000a274c12488e311ca21e443d89b7127612ec4fc88c709da01dc25e8895135e24ba25dcc5b18fd08de0bd82a704e60ea41d781f702360464073805300a22764001800113a608dc62f814d097627b43eb8a010b2631e4641887f12b6268c6428077112621a4475827519131b043f94c8793f212d42764c858b261a1425c85c29907008c01088f71362320618389e918da31fe3fd8a1c98f3164c4f682a703ee276401180210006274c508821111aa2364432886d112a01dc3428c61143a31b44f4830711ee23e443f887712b624d463c873f18fb170c63dc4a90e051f5e4f682a703ee039c02989d900460084001800113a616ec07d88a5114e22a4455886510d221b443888eb112a236c13a807704221b043d08c61143a31b44f4830711ee23e443f8877130e24d43eb8c79918e27e23ebc6110bb612a437644bb80a205ec00082a704e60ebc1d48c5f029a08dc1d681f7023604644ec89d301e2080c3eb8a1d11e627a425d8c7780ee24b44484c758b1a169a632c60b0bb512ee1538053000612ec13a88e9125b219463044bb81e2080c11b82c703ee046c08c8c6510ca24b425d8c5d93f21e6646389390aef21e44db87fa8977145c5008a11000a274c26e84c9097631743cc857718d721fc4d887fa98d3283439a87028aef251c4e1855b105e28942b98a090aee286439d87b30fd11e663c987990e0a1cec50c4c5d8cf22822479c02300420c1c3fd8c3d11f11f5e5008a11058e09cc1d483af0332014c02889d9004a008c010801f000a274c62d89f90fae01dc448889510ca21b446188ef125e12f4276893510ee23e418389e918e231aa3ebc2c70332014c02889d90046008400188c7126a21dc47c830713d21f5c638827513ea23a41c68865118623bc0d38c6905a1231e012801f18b91f5e28b805113b2009400f8c7113ea0e343eb88f310e2231c0d385750cf213c4499887f12ce1acc40186310c1a16344fe4c7387c2116a3ebc05313b21f5c1684c5f846e0a9c02989d90006274c45b88b9117a219443488711126229c46b88ed00ee09d462f8c6513d131b61bd834498cb23bc4618c6518da31c60d18a0898df1ce43ff4c6d858e0664029805113b231ae4fa81a705a20e34634c85318cf116c1f08a2098cb318450e4c6390122882630c8ef1186014c02889d9087a069c42c82d098bf07dc08d8119004a008c010801f060e23dc47c887f10ee261c49a89b318b203c41018a0114221fec50e8c5b13f23176276855109e1316e264873f0e053006264873f0c22300262cc0030002274c07d821109721b043d086ec84e7014c02880030002052c13988bd133e23b262bc2eb07920c2262ac8f718a727144c34c5189061b4a627c49d0b5e0c7c1ef8c4d87ba01aa625c58d0fe524fe30685d8924f24fc4de8926989315b4161808a988f1aec3b74c458f2a2ee2621c9871883271446e4c3f92fa30f64e089b2987703d40798c0a98732b3c0608b0c986f24244c6c9a1131930d605985a4986721e44c04c3183a62bba617c0f1066130b6101832e984b30944ad4c2b8bc2175c5f74c2990ee23e41854c2790ee25442d24c2590fe253a611c6dd0dae1d340f64c218bc21c243ff4c13800e075460946658cca01aa60fc893183b015c443c869110d306e3ca86ee98331dcc5dd4c1790ca02ec431c863000d30560038c1380ae218c4de8884982327144814c0f8992175a606c48316e1302e10382091813001c03b8867137e224a603c89300ed30163c08bbc9807268c4e289b09803143c28685450b112ffe08385da97fb08743814bfb892a1b725fcc49b0dad2fde06d85b68cff12e433f85770ab52fd61b28b1e97e72fcc5cb860316d92fce2f685f116e12fc61ac8b1f06ca2bfa1acc35306b22c0a5f7cbef17e22e042f68b8497e317e42f38b9697df2e3c5d085e3177d) (q (ReplayFast.packedGroup 6 0x10ec50e8385068910ee4f689e503ee1fec4d9887711f2008c0108cb1068a27a41be843a996f1eac03b490190fa240265ac7490db10836106807513ca236c3948a1c98bf0b8450c4c59872e0b8413247298e1231621d4ca1118e227d41d48a0d0e46317a1d4c709004a008c010801f0e0612a426489f90e52286417083a913d20c3447c8877126a13ac2b987ea91b72824421884f18c62892438c3e300d5083603a89e503ee046c08c817b01ce01444ec80030002274c10689ed01f6229445388ab10ca21a443888c31172236c0a5820b05560a9c65889e905d632d450e8385194e0d1c47b887f121e0ec41df89f5034e24b420a8753144a211c50c4cb5804600843fd89b31967270447c830c99630ddc1a2420d80ea279408d811902f6039c195832d041a287462c87570e9a1d4c3a089f9141a286450886b919562822657c5a7195b21ec4ab4cab804a008c00f857b195313c449a8877194325f43694c9f804a008c00f86d312fa21dc49a84ed193b12a42ed4c8b8da6320e2d38c7f930226844aa4c79861a31de4ab8c6b92f223fa62ccc7113ea30fe1cb8800928f24d4498c9c112a123ce1c8880491db1b4c475cc3311f9236624d86de841b045c638820c8dd7211451243d1861a27a41d4c38903d2097a139c9c5138508364fa8a0113ca07dc02880230042000410689f1029622e44348893075209cc50887fb0dd626cc506887711f20c344f4838907a615521d4c1f713b2274c49883a900ee0824508420d93ea28044f281f70046008410683d104e628443fd89b1136621fc43b890f11f20ec418683bd13d20e24375855514191bae35c88ec8aab07a418c4273804a007c13989f90ff626dc43c893918f613b21e8c9e503ee014c02889d9004a008c010801f13a624c41d48a11041201dc44888651186246c0d387fb136226cc4db887f10ee21e448788f912720ec418683d10aaa27e427684f10dd615ec4768a190e9228322aac7550e9e28643c08a0c8753009400f82730e7a27e450c87fb136e21e449c84f1060f15ec504420d93ea28044f281f700a601444ec800313a60a9c1d488f313d20e2418380771122224c44a886510d221b446188eb11b2069c13a820d0d8223b450681e90aaa31dc12f48ed804a008c3698c3f0ff515563a48c58860f31ac4e1898713ea279447989e907120a9c0fb805300a227640018001126231e44a388651186069c1838a05029a22f443888ed04ea1b043d086ed095215542ef882f0d2a2892183c307142a202c4278a2098f327d44f281f713b6275402889d9003a000c4e9820d142223541398865008e230c13281a718ef0b8462cc859143124c64988c591421317625986ec98b3009401187fb136626dc43b887912fa24e446389f90e9e2834625c6b90da5251e02980510006000445b88e9029a0c1c13a493184e6317233fc939134226da183c7a10d82261c4d186ed095212cc4fc8c65189627f203ac0e7060e1c2403a80f113da19fc4988a1c928b203c5104931925a31c44fa467f93da1c240fb89db13aa1cac38d872f143228444fc87030e02131c3d987b7011628941a48413108a27d220dc9d90006274c03b8211112a08de4d788d880eb0c1c384823703ee04640bd80e700a2276400089d31402106c50e867f13da03ec63688a7115222ac4f4886910da21c445c889511b6052c1758ca711ee21fc487807500ee0aac1d883bf13ea24b61c0880080eb07dc20d8a1d0e12000c4e9807504221f5e38e8c9713f119fe0fb841b143a1c2408d811900aa276401280230042007c4e9832b065a080c0ff8a1118b627e43968a190e061c0425487930f66289464589c310fe23dc49984eb18fe01dc4488865129615f40d189f5097b3244400441b8e3631e45084307846e07dc08d811902f6039c0118021003e0c1c07889ed097a287463689e90836092446f887711f20d141c0843b93ea10ec188451d85d60c3220dc1f713da327c1508c6d13d201444ec800113a6106c03b889310d222e40a582eb1936320c1d8843790fe243a20dc54d083610dc4f8441b88360d2221bc54d0a3a27d421b843318da27a41758c83138a327228ec9db13aa0e041a384130822022a25ec11b0232008c00f84bd0fad106e4ed89d5083a106c04544bd85420c1c078811b023205ec4ec89d318ee05ec25e843d18d60a840bd805500a601444ec80050002251c4ad8987190a053445b88b9117a21944348871118623bc45388d7128a069c1688c590f3a147433f44bd8542000c4e98211125a2352183c23703ee046c08c817b01ce0144011801f0002274c18389ed01f6229445388ab10ca21a443888b911b624c40a584bd143a31b44f48ca711f221dc46f8ca10491329e1758ca5804600841864ca38702200a650c1f718da27a41758c9b190621fc64e8c9f87de10cc1a3838113e9326e1638199193532761638199121e0ec464dc3bd086e27d4630c38108b524be2648c64897b008c00f84bd040231843ebc2490aef15dc47144bd940207dc0128023003e001400189d3142208441398075054227e425e824909da12ee3cc88e4860f280411b81f7023604640bd832b065a080c0ff8a110fae12ec50e8c5b13f20b1c0cc805113b200940118021003e001400089d3060e01dc449889510d221b445c892f029612f42768933126a21fc43b890f11f2) (ReplayFast.packedGroup 6 0x741f08c6d0632116c0df824f052e0b943a281ee91b7147c239414193ea27b446d81411439332e1298cca99a3203c4f84ccf90722892666c3e106ea1152665c23f13c9332612289e4998f00940108892996313b44f284b5043a2842647c9b7131a1bba600c49d00d5224e2c585a68faf0dec1a147d191fa0914204c87911c50a4e3f988f7138a268a08dc7b30fc501d603a83ef1402039c3e88c7113ea046c4f6814187020d0a08dc9f507de000c08d8119033205ec0a0811713b62754029805113b2008c010801f003a00044e983290fae28446478a25080610244f8814b052622dc45c89e910ca21a418688ef112623e403b88770a9a237c65589e5008a08fc12282d10f9a1cb460089f8991f008c010801f1026281465589e5196227a418688f911fe21dc43d88df12ae091463a8c8e996332c41c6880311be183443b89fd12a231d2655c741187d1f5e4fa83ef03320504029805113b2008c010801f00021f5c5128403081227c40a588b710ca230c47781a71956279414989e9061a23e443b88df047e211c1684293871a0f4c22883bb0632206414982b1198b070413d4cab995627d23ebc0230042007c4098a09140a32ac4f28cc513d20c3447c887711be1f5c1224cc58046007c1c688030fae183412289fd11ce31d443e8958995706641cb845905c2286440087090eae1d344fc8a0d0d7232aa661ca25114b210c50447d59412213c63147d191b628721d4c7d109e101d65008075143a000c08d811902f6039c028800113a60ea44f680fb114a229c454886510d221b446188ef117222540a587d5029932ee3068804993f0e1465b47d580a601444ec80230042007c64f89e51976284463889f5034e317c512867b198627a4175830d11ee23e443f88771386237c417823f048a1f5415282d09987317c51289db13aa2764011801f13a631b42bb82250826022c2a684d100ee176c30689fd18ea253c4a8887f10ee270c46f882f054a08fa65dc9e5022e014c4ec80230042007c3708cbb144a28240d1867b13ea33044f482eb061a23dc47c887f10ee270c46f882f047e1e6c3d582d099830e044ea801d18da15dc15f8229002a06fc18c831d07be038465fc60d100532f61bd8802997728240d189f518bf0e0462f4c9f870a327c5088cb7843a0d1264fc05113b2008c01089d3193e289463889f5034e19ec65d89e905d60c3447b887f138620bc3d48cb69977276c4ea89d913a631b42bb82190826022c2a680770f5620bc4e1887f129e31d44fe893f0c1a15ac2ed4c75804a008463a4c9f870a066450481a313ea10541a3845904a62002647c70913fa31f630687fe875331f44f483a913ca327c5088c8f065e1fbc3f88c7113ea0e3465d8709100132ee01280230042007c12288df10ee25444be85a70da627f4506860d19731ccc4024c8f8046007c481887f11ba323a658c023003e323e1228c710e12323a64fc7d7004a008c010801f048a237446f887f10ee240c4c38951065e1fbc3f886f10b4e12a44fe860d0bb51f5e38487d6875331f44f483a9142232563a0872898fb008c01082e9061a0cbc395cc1111ed1ca61c88800875328240d189f5072e0ea43f782e905e227a44f883d30e520c6440081e90eae1d4c50689f9195628621d4ca09004a008419783a91206183443f89fd129e1acc2d446e590ee26221d4c02300420cbc481887f11ee0c344f488f30e521d5c3a689f9141a1ae464f40759402000c08d811902f6039c00089d300ea27b407d88a510ca230c3728a1118fa0ea44f2457786ea0d0a1d4c3a910fe270c2bb87090e561cbc50c89f909921bfc2ef87930f6619d44178a2498fb087402889d918e227d40d3837d108632541a346e598fa1b944f24c7d80a2276463889f5034e0df44218c67944a317e20a83428dd70b8422c46e58e3615da03ac07513ca01444ec8001075221fc481832f05e2052c45b8865118615dc384872b0e361cbc50c8a1113f231c426481a70dfe1ecc4218a248aef008c00f843b8aee09121d4c9db13aa00940118021003e23744a782450e121cac38d872f143228444fc84c918ca1bfc4fe87b70f6a169c2c6808b140a0a9e34b85de80eb066402889d9000201d417482f113d227c40a588b710ca230c63889f5034e0e241e9885918be116a03ac199065e240c43f88f7136201d41538a1118e20ea44fa443583d21b621d4c21b0046008418689e907120ea451288391082288450c83e107a30b8422d43a993b627541d486990d36022a1d4c9db13aa177c26886fd0116106441b42a78ff606643898c71143227d41708a090046008418689e9109e0e2463340758ff61c2403a83a8841b1e4c38040758ff61c2401180210e261c3450c8a0d18e227d417083d08007039c03a820d01e2000c4f689e503ee0fbc1a3837d086a27d2001c0e70232046c03a820d01e210ec38489ed13ca000c50e820f870a2002001c0e700ea083407889ed13ca000c0fb8cb106920d144f4837d05d627d44f8841f0dd5000e0738119023601d410680f108761c244f689e503ee05ec073805113b2008c01080030002274c65889e9061a23dc43f890f12b6268c4e186e5041e284446a88d710ca21a446188b9029605342c98c7d0d0a19dc20d81a7054e0efc1d846e58dca1b9c3f985930b7a28144178813144910ee4f689e503ee))) (q (ReplayFast.packedGroup 6 0x7c6598879116231c40924cb38ffe1c242ed84a9004a007c471893909da27e40288cc919c627b2653c46d09a931a6174830c823b12a42ef40fb81f6047467b4c67848a239e43e88e6823b280408e85e119e227d468089e9194627b41748c67065a33a446f887711f23242633c5e1023a33ac67a48e1936a2382183c97b0da5014e6418c50800717843ff4001800605ec073800101e227b407d830700a62872625c06b093a1b72373c0250046312a029ccdb13ea014c1b586e713d1014e66d89f50042007c09288af10ee23e437389e9194e01544f88053102a333a45cc4150aed0c1e00080f113da000c07d80e7060e0d2c45c8a2513aa27d420a8c670fae0d1c43f89e9130e0d9c4008cb313c927561a58025003e0d8c1b689e913ca31b410e880114221c243ab89f9196612d4634898e9173039c001800101e227b407d8307069622e44fa8c6710fe261c4ea89e906ce2794665c80119561c243ab87530e9a28444fc8a19141a12d43cd8cc38d721bb24eac0e718da1f5c20888011966275450887391432211c50449d593aa1b8411481bf06320f84510883d141132ce38481f7043a1d5c3a68a1113f22834658c4b5190f1ae43784c678696045c49987d913d20d9c4f28c63928220023ecc93311ba0094011801f18da1f5c65e81f708222004384894113ca090c4e98a110e7e1ce44fc8a190fb213c24e9c9d5004a007c00e86e1045200540df8319063a0f7c0708617190d25063848025003e32ac3ab8c87142122e61a5836d13ca20043a98ce490db331c4fe48698d721e6c38586ee874f1ddc50643078046008400f8125116221e44718939065227a402a83bd074e289418389f5070210542298347058e07dc6658800874f007c0108125116221e44718939065227a402a88af10ee23e40118cd513ea0e041e189f1074e0c321e1c40d06850dc610e870086530094011801f18da0dec0fb88010e1233241228cb113f10c1e40a89f10786318a07dc0f113da17842fa85f3023a28744fc8051804a008c00f88030ffe0e141c087090ea21cfc3a589e513ea28645088a0d059a1ae412486d3000b25f446f4001800605ec07380510002274c183832301f6229c43488b902960014194894106d60dc443689e8928b15b43f449418042007c09288af10ee23e465389e919b621b64fa86e78aee1054661451d89921bfa194ccdd000901d628e89e8800b01440bd800113a60c1c19180fb114e21a445c814d0296280400180e7004a007c50e800507de0e943eb89e9065201541a5836713ca200440187090eae1d4c30689f9143228244fe857b18ea251c27840558046008400f8125062232a44574005943a01440bd800113a60c1c19180fb114e21a445c814d029622a443688951282280400180e7004a008419486e7069601d44fa88030c1a28244fe86430b1a16a44a7895110fe21dc4b389c312e6319c02a89d9000a274c33d86310d6e153c03b851b0f4e20ba45bc2bf011501d61a5836d13ca20043a9807514111b9e0128021003e0494457887711f2254465389e9197a183450489fd0c8616a2194ca1d060e17846518cf113e90c9634587a5105d0c1e500800313da33644fa86e7064a0cb41948307143a22dc3eac7d5144922de2018944860f27d401280230042007c45b8125115e22c443b887911f2238c49c84bd0e12332412289f913ca13c43a98307143122de4fa80230042178468089e919d232cc46f405380a60144000814b116e219448dc91b079d33a62f08ce90ffe3326011801f0e121d5c6644d01871a200a654c9c111f11b9e0018021003e32a4193832b19d6049445688af116221fc43b8879138623e44a889390dce289468087d51439340667189f9097a338450444bd8046008425e4ce1804a007c3848ce109e233fe2bd8a188dcf1b9c452c8a5143933ee38c87fa8dcf07dc0128021003e338c4fc8c910c1a28244fe88470b52286435786a719c213c4275882f0dce12a43c987051421324601180211922200a671c61119c533ae66e8ceb143933e63aa87ea9953000c0128023003e33e467d834b06b60d7c4f28a1d100232ac38487570e9a1d4c50889f9141a2864504857b0d7232a267ec93512fb27044be4cfb804a008400f8125115a22bc43f88771206254419787f105e2169c4f889fd19f6287467e8815144933f600f8021024a22b443f8903065e0bc44a2c9f11072251267dc60d19e933e62f0811d19ea33de66e8a1c99eb008c00f88030ffe0e341cb870913d227941748245065e33ce60888dc916725e44594cf199ba28742f087ff141218144fc875100e933be3a887fe99db1e7c37a4ceb8bc233aa671cce30ffd33ae3ff8ce319d327e43028a0899c707dc62d8ce299cf26f445b4ce590922862670c7390ea633845084ce394221d5c670c20313c9337e3ab88f299bb181c5044cdb90b6282266cccd91442215c5044cd99012289466ac84b141105064df88b882331c24011801f0406092450882cd0e72286203ac85d1431000e0738119000601d40788c7113ea27b40cc8a0902821054208840d144a27c44218a1d19aa20f45104cd7804a008c00f8cc71002200c4fe87090c2e09144fc89e509da12d46558a1099ab0e0401180211002093c4f482eb061a1c24011801f11f221dc46f8245108e2794669c7531431093e1c0880113b6) (q (ReplayFast.packedGroup 6 0x170c61285a29133226469b42cd859a091a6a5c3731a931cbc3fd4d4781e2171a43dc96310f61fea4adc94f01e221fc4ad85c69a7f34fc1854d458f5e1f9a6a1c4830b4535062c585a29a7f12f447b4d3d90122ada69dc3811505347668e8ab69a73347454f4d378b16169269ac70d18071fcc60187fa9243088c383487d90fa2482699c79f0dd934c61bd83189a5f12d43784d2d87de100c22b83d5150d34ae3cf86ee9a530dd422d4d2788f212b42764d258b2a218a691c0f107e20cc2690c641104d347e10186f09a3b210c68dc809157534662c785911829345e39c88009a2b048c481c903138a22b2688caab0eee1dcc55b8d11155d344e059831c9a23026c04c807d00f61fac3f388090e721f2a4dfc2f10fe5219e4df8866983f307c03b4d0f85d20cc2686c8090f95342e05e830a912703044494885910a015a684c7cb0fcd341e0e98c509a0b1dcc5574d038b16219606085a490c721944314cff87de0ef422b4cf7896a170a67ac9b9195a1692678c0c1061533ae13582710c6618c40a281490a32145460a4ce988de1504252433d837e0cf418e4ce5843a0992438c3e510e1338e2a286d699c31edc110870099bb0df41a0498789a2261a66dc549093d33662678cd90dfe177c3db87b5021e022a66cc019099e1bfc38187b7044d335e5b88611172d33066608cd515ce1c845b94cd58e5a1c7c5784cd38f6e1fa2668cb7f0e4e2f3a660ccc11791333e55788471575332e1b3803f024933265d2860d1725331e17482eb163a205459b4cc196f21c9c57b4cb399662dd43938af299671c3c3888ae6994320244068beb0cf62ec2333c1870326115a332c6670cc9327e429884717d220245f54c9b8f72160c3f44c7187c20c6a631c4c70dfd310e3d986fe987b183c2ed4a018f661f824f8cc3d0ff527b639d870093cb0b8439e87ea93b70b8422949d583ba1b624e9c7b50fd1270e10982629273268449c49878f6a1bfa4c0c1f70e0d257e254870692831ecc38043a7874e285249dc931136521ee43d89b891f307dc38041198726200203aca1d023201d243cc9310b5121b643f89c3105d046600089e1023221b4648487783ee0d12436c709004a007c2f0861b0c3a18544fe89f91412280443b8cc682330d2c4004075943a00044f0807513d225045008119004a007c40087091006178430e886d13f2282443bc95112aa21dc43c8935130224ec2784119804600841c38399073627b44fa89e505d20c3447c88ff10ee21ec46f895702321ffc436c5e10c3621b24a0c00113c21854401800113c2185403a89e9004600841c38399073627b44fa89e505d20c3447c887711be1ffc08cc023003e1c2408c493b8dce33fa487c9b512bd238e6218244913330942e144bd938a256a03ac899000227841c980e711c6200450488030c3618744fe89f9198e25444aa887710f212f403a89ec91c700044f085e1118f0e4c401411982320912452c2cd04912266500800113c221d61c987d98c2a200a3eacc5312f51b9e38487390e8a1a5650886e71419106e0f48cb4865312d437640018002287419487d487a30e24375432980022292127c38907a104761e9831881f701dc43a889880eb238c49c83288003047407889ed01f6039c000834b13aa27d403a89e906ce279401280231002250465587090e9a24d45088a0d10ee1ae4650407581ce047407889ed00020d2c07d89d513ea045c50487d7082a2894209841113b620f451083e1049e0c6c0b381ae80ab0f241d94051930e27144994001803e008407d80e7023a03c44f6800100aa27d41c083c313e201d4092805113d20e041e189f105d6200438480230042007c18688f711f223fc43f887710f6243c46f893512ae335c63181f713ca0d1c12483ef19360eca028c11d01e227b407380fb01de014402a89f507022004384801f00420f0c4f88075024a066408b80230aee31b43ec8415082207dc43f8a25049e261c6658a2113ca0914472887b1276274c50887391076286203ac023004222bc458887710f223e44718939065201d202acc710042007c09288b110f2238c49c832913d2015434a83bf19a22882028c9ed00a231c420d405193da014420dcca313e9014600f8021024a22c443c893911c627b4012802310061ffc02883850e1227e44f288c709da091412482c9096a106a34ac3cb00a9047650080fb01ce047464f89f5192218444fc8a090696009400f88010e121a544f4836713ca32ac3a9874d1966284234ac34b10021c2464f89f5192218444fc860d13fa282408b80250042007c34a85a912a221dc49a84f10af628643a9873913ca33041ad89ec993f324430889f914120d2c012801f06ae0db44f689e5193e200450887090ea61d34659ca19141a15ec3738cfd09e132461a58802823b280407d80e7023a324225ec93511be0094011801f0e12338412284f113ca15ec669411d941218344fe861113f204744fa80250042007c65986950d6a16a44a8895710ee21ec49a88ff09e21c2440084bd07020e344f682e913d132ce0128021003e0494457887712a216a434ac6570c8628844068a04823b0094010801f0346049442588af1162289443b887912a224e42d486430d5e281427586950239324650080fb01ce33244fa8d0113d2328c4f682e9196621e447e8c909993039c07d8a010042) (ReplayFast.packedGroup 6 0xdac67a49f18c2e27c2676c6c119d938161cd8e049c670dfc6e340f9806203e2168c09105a10b3e04882ce834b023c0d241a7811e069a063c021018d032601080c883af008c0eb40f7806203da105c033041508460198210890f00942434489804a1222020c01f008115f6049857c818b00840624de9871a04726bbc6151aed329e01e8ca699b700b466d4c9f90b2327a26dc03d09b5134e01e84d289af00f426b44d9807a136226ac03d09a9128e01684a2809300dc02445878136161a2c4c09b0b11037e01480de81c300a407040e38052038a172c09905c90b8e04c82e2808b00dc0224047806e011a0d7c097035d312601e8c48822300e408841138072044a116c03b0459089e01d8226822b00e408a449f805a127a072c02901c90b9e04c82e683eb00ac0fa41b1812e06c2115c03b045508be01d822e845300ec11444a5805a1292250c02d0941129e01684a683e700ac0f941ef805607ba0f8c02b03e107b601581ec9b8b025c6f445298a8214a26e1cdc51b8533a60168ce89c631d344024e2f808604f2644c57f0a1126964e089a5191138b62b785610fd138ae3f185630fd538a61a88c2e9c4f388c5c94e259722213c5c24e23907a2e12710c3971bc9265e4d089969c3f010c09f4c7b83ee31ea47dc9b511f538760f386d8932727044c94def82be11526f3cde7171e387441c8dee9123164c5c04077912201da70ecb851726379c5c7884f10122e426eec4b51bb935c625a8d7092e319d441b42af855e0ab4197488d80ae25c44464e1b8d0e38662c985c29c2f191c5c14df185d203c41a883331aa6172a6f3c3971bce0e5c6f28df1170d38565c98e1390862e12708c6b9170d383e3ba8b909c1b0b843aa87e290cf219c003488780ae221c4784929935e24a2705c847170938263808b889c0f1d5c4004e058eae37f2701c0430269380627a86d69bff1e4c25486fe9bfb18744024dfb83ee0cca6fcc777171537de10386c50ddd37d624c86de9be716143f54df18f0237be4078b909bdb071c1844deb891e1b5a6f4c18502be06ba6eecddd0dd9379e5c68753100137963a688009bc70b843f14d5f8eae357a6f0c7571009375e5c68dd71721377e2c98b829bbb1fb42e44ddb8b0a1f926ecc4990dad17062e083329baf1e045c34dd5843a0d026e9c2f108060eca6e8c223069110a60c98197127d109e2148085084d373e07885f30b912516269855f12893736335866900d5372e2f18d409b930c7418c816d01c1371e209810306853716409881b16a1370e5da8815168137061aa8dbf85e20fc419744e18ea61ca226fc9a50fe510f627084df09ca1adc21e82469b7b168c4a3c94709d933f667e84ec9b77080c68686ec916f00ec45b42d785ae1eec3f44db9805200b42db4d438bee16346a14db78c2233ba6dac1d3090631fa6d9c7450dbd36c617582e9163936be30685b49b5b064c2ef4d518d721aec5e849bf937e35446a34005800a0912448c9bd112114a623785289b572ec430b8b6e9b531fcc6a885c2915700a401685b8912f01dc07b8897133e22aa6d3c2eb061131fe2d18c7f0da5369620f83489a1b30dc19749f18ea227c2551cd0d1545368e3d687e492a726d44a9497f936a25fa4e6c9cd101a273455b8a9f107a204c55d4d678d721c446b34937936a24da6d0c60b181d367e360879f1ab52436491890c9b3b12a46cdc0e70bbd36660f486dc9b27120c2d44d3b872a1142684c4b51a0b170c3768aab931a25824f8c09b012a28ac03e850f0a22123426d49cd939a2acc54f8843157620246c949cd9b26346c6c989f115462734414880b1556341404d809900f601f46378d089a5b026404b83ef1a5a34ec22c4d2d8132025c6964d9380b2017433949f180b201744f886729ad31ccc38049f19b322acc4f88a9f1ad2364a6cccd0d153e20246674d97999e2a7a6cac57b09d127c64e689f11b2a2acc405807b00fa32043e34d9593e22a7c6c9c859155d27c64f887af157634346c5cd8b156535863a38bf89a1b026c04c8d6093e3026c04c89f100f601f46864d918952175a635c1e90e6e1b6a4abc95718d60c2a4f8c7310fd525464f889509b1f26cc3fd4d8d81e20d5c6a383fb1aa60cc2639c099012e0e34639432d865a1bca61dc33118760cba44ac89500ed359639886d69a73105441b49cd9536016402e866f0ce62a7c04d80991a722acc30b860d151e2a5c2c986771012333c6b285e10136026455384b50b86258c4bc89cd0fce2aec04d8099012e1e4c417884b07de1fac54587fd08b1362e4218a9e92ef25e44bb4d898b26351a6c3c7330db136161c084589a8b35145554d839566213c54f4c418fe6091462089a29b0320f454f4d7f8f261f9a6bec6b91a3d35ee06d813e9af31dcc5554a87881a2a1a6bbc097012a041c6bac387027935ce3ca8d718d821bb264ec0e7193935be17483089ad702cc6b54d6d820e30f26b5c4750b6d35a604d80990fcd359e0e986d29acb1ce43f54d638136026439c87e89ac31d143f54d5f8c2220126aec0c10619356e10186ee8dcb080c3f986ef0dca26926acc9c9120f26d44834d579392262e4da898a90ff074c18488eb18a116863f989a310fe23dc4bd830d0b421b4a6aac3ef105d33d630080c119ea1fea6a9c96312f2242a6a8c95d138226926a7c20314f535362c584b50906)))) (q (q (ReplayFast.packedGroup 6 0x18747824f238b162e92790cb6907e22cda78fc9571a6d3c7630a8e829e37041c78cc6130992176a78bc22309a23bc278ac08d01220922789c37f08a522a624187270b461fb462842a5854a0ab4120446588ca137a23dc58f08f6168a07cc331055e22a407c4d77950629dc6bb8a969e232e743ec8ad49e1f184473c4f0d97921e5c5e34f0b96c21e5c5b14f098d762e72783c39907022b02782c74b0ffd3c0e30a89e29e03280c4f187d987321f62744cac50c2a3a2277fc61d1cf13bf63a288009df7163c36388cc9df3162c2e34ef78b16233277ac2eb078e030c1854ef38316115a778c013001e00ea777c03f048d3bb629a876e9dd700fc2784ee98e621b62747c7a71d1d3b9e3d686fe9dcb1ccc36b4ee386d23ae61758eb88b3f0c343f6859f0da51cae3958a069dc31db43184c79818231e44324edf8b1e164443148658bf6219276ec59b10d51e3e3c7805713393b6e3b98af6918309c44604ed9954a297460f4ed7835e115a76ac1d31ad53b4e3978b729da3068c0914ecf8ee62f9a6b5c97d19521b4c6b5830c9d9b02cc2db4ecb8c1e3b2608385d89d8f1b1c762c59909bd3b0e10081fd18113b0630785b29d7f11d436b4ebd99c6161a75dc10706853ae61e281cf06113ade2cd8599028e302275acb5307022c82759cbdb0af62dda758c91312d633ac1d84eaf88ea071c36d4ead844e3aae0df86d89d533aa45c285e516e13aa62f185eb16d53a9e0e386d89d4b1d1436c4ea38732201a750c40306613a7e2b684d29d3b351c5984e9b8ae61e4c3f04e9989361d2c36b4e9790162dda74ac7330dfd3a4e39a86d69d23157c2c34e8f980e1de460e4e8d880e101460f4e8b854223c41684e8990060e041c38ac49d0f369c1de88269d0b186c741c38710053a060a48c149cff186c73a4e7d90162f8273dc57b09dd39e639f87fe95372edc5cc8677175124ae54d8013001e004448f4007890e001c4954e7785d6137a73ac399100539ce3b98be482ef05dc0528159029539c61c38800915322a444a4e6f8caa12142d14e6d961619dc5844e6b970a2e0c33b8b809cd3254c4b54e678b26171a732ce6506ba0da457f4e6595be0d4c5704a07877e281a731ce631cca2e9c3438b969ccb19ec3408b949cc72f0c5d28677176932866508bbe9cc30bc41974e5f977e191c5d84e5d8d321a6c0094e5b8ac215ac2874e5992d21ddc4d14e5781ba0f7c18d4e5581e2172a729cb2f0eee2caa728caef0c062b9a727c373007e0922726cbcf0e4a2bf2725c18b035d392615e82c10389088611087069c8f1cec37f45678ad6159c23948ab80c6017c33988aa9c8b00f401c85da9c871dd456b4e418be6351a695c6c11a5538fe1fa8403163d38f65f08777179d29be5378bdb1c771ddc5e44e398af600fc2774d7d979e2bf45ec8d7d166d1a86015802906391a7635080870d3938de0ca81129c6b354c1994d4d9a9a38d43018609159d38d65b88607158d35365df8ad90c0a2dea52fc48d0a11295e52f8a56988b31145dd4049812a0122539ca7315c20d5c55e4a7386da0d545604a6f8eea1e045e34a6b959a03c45934a5f94be2e5c2fa8ace94cf16dc0b785b294c704341a14a5f8bda181c5654a5b935617b44e04a37802a28da52bcbbf174217bc56c4a53961a2c242f68b16949f019c0a94a4b807a00ec3834a4789be1bc42dfc5bf0665277e0e089de9487074c62b4a3f8e162bca51dcb2b070e2b4251bc0d514670c7418d829b03dd28be25085b29457185c511c73f1009281e175836103a60c224f5c61713cf1d2c40249df852a07b24e2c5e51a99006e50d801a9383280c4e249bd93fe27024dac9f7137926be4f789b4935b288c4d749ab941626b24d4ca1f1355269e51389a89347285c4d349a193f6268a4cfc9eb134125e64f1899e92db284c4bc4969941e25b24b3c9e712d1258e4f98966923f281c4b1408b93be247a01bc027006d01260138048808b009c0224047804e011a020c08d005e0102009c01301150046008808a801f003c045401b94ce006a4e2ca4f00352706525801a937b290c00d49b59476006a4d7ca6f003526b652b801a935729ac00d49a994e6006a4d3ca630035268e523801a934328dc00d499f945e006a4bcca5f003525b652d801a92d328cc00d4967947e006a4b1ca530035247e515801a8103020400d407f80fe006a01ec03d003500ee01d801a806f00dc00d40838106006a01cc0390035015e48f8056800f247c0034873933e21ca437c99f10dd21ae4d7886a91a726bc46948a9935e22a2450c9af1141220e4d7888291d326f447448d5937a2352466c9b5119911ae4da846a917f26d445f44df9382137a460c9c1118125264e089689223270448848cb938a232a44dc9c51135248e4e28966913b248c44e40a9924602a248cc923123122d649188b48ab725e42ad488b92f2222a492c97912d923464bc8962837b26840de47f3935a1fca467c9ab0fe523364d387f29197268c3f948c993521fca2adc9490ab511ae492846a837b233c0de48c1919606f245fc8cd0379227646881bc913723240de4183917e060a447c8c1030502a644e80a89117226c0544057911e015a444c88900ad21ce4458056800f21cc003486f90de001a435c86b000d313e0168c4e90ff1c9c43f4cd980263362605c0331815251601e894499eb) (q (ReplayFast.packedGroup 6 0x40726c9c809144d255e06085e912ae340a368c5ff1b250076006800b0012007483086d092b716342f48d030d0e256a358c0c10d6140662fd8a0a9f7b048448183329f1f080c67fc4b51be1284e0cc82c719fd27ce3a8880693df074c3938fbc93bb1d4c81d49d78f4a01da48ec09f0295102e20580ed06611b4640789ac879f233c3f984df195a24044d985a7061a1b443fd402d805a00a433085b880c70f3c439891c803b285c00e806288d312b46044063944e0024005800d207d0076004800b001a41844d689f3142e289c4f79051133e282c833806306a240644e0801d137a06e63068db8803b0d4433d840305e227744eb801d0c8616344328c79129e09cc6088923119620bc198863103720abc07680e908d1018e50b8a27001a282c833867b00c600ac4f18f010732418c30e861b13f627fc321880114263e3c50750678012002c0069061202f405c4d650658d7236a280cc9f308060bc43409018a0c700a4013800907321f6409f813b03560452830ca1720bf289c41e8a0aa0bb0c74220831ea0b707dc71a5059921a0cca80cc5ef2031415e40489aca0a71634829505581ea171a829c0c11fe5285e004800d0016204450b8809135a00b401586dd0eee283a828c02900560f8418f504f8f2a1b04372504d856e0b92825c5e71a6d412630985d8a08f08642088346a08b0fec19750438f5a3cca820c93109be1b342d1503f9352210c505503b804e00ac81d503d93ee216c505503b85c2099a81cc853141540de37f90358e061edc113502f8d72080c7308909081224e44c6824709e21bbc16385731afd1e0e0e989dd13ae00743c1902f18a11ac60e986b106193ef62418c51061a1fb47de4d67801a002c00487390ea625b46b389669e073c0c40150338736200a7a7c029004e3d3a818c6150ffd40be35e86bf18293d367a6830ca05b12d46b94d3f8b1617a40608d3f1a8d36362f48d8ca05704fc09d818703613dee2868f7b0a21284e006800b0012271450987392053211c00d50278d8236a2812c6f101de3b0a811c78100354086242847d1829407e2f1858b1a8e3094432501d909627da80dc6c11a094066006800b001203c4198890b11a2351c2c99017901a247a80ac2030d860ccc079886aa027036c18d50118b92403e55586f0a01b01442774433840603c425a871d007e373c4b08965081222d44868247024610cc19a500b896e12e4604500987ce0fa40355007921a1fca802c58d2007190c4324fa98b1617a47d4500188da136a614cc2912093ffe3f783089ffb0dec1bc8a569ff72a7c008800f1355304e0e68c129ff316ec37881f706820d1421181129fef1afc17684de9feb0dec1a04ff3879219341858c770b493fc60c6811085570cc415583329fdf165425685c89fdb08741c282629fd702d4177830a980316d42db81711801313672b8c4c98371b0460d4fe98daa152a7cac4971f293f9e008801300713f963d687009fc70b7c0f64fe18bb615ac6534fdf8ada329a7eec7450dad3f6e14b86d89fb312746b24fd7812602342788a8c9fab11d47cb4fd38b1a18ca7e8c7791d1901d616f87e6803f008400f8075194a3d344f04fcf82463f3645a89649f971dd45ee4fc9924618c27e3c149028a031a7e2c5a71f8732b44674cf186c633c27e0c4f708da12827d3c98b121e17cc7d34fbf925a2cd27decc770b4d3eee61988c89f7300bc0198a591f6f074c1224fb5805600b436e4fb3806a00c42e44881910201027d8c249048a0a841684faf80ae25327d6c6390c6205240a2864b18293d0617583c71e81305e1758eb91dea0c3460b88849f57192c2d14fa98182169a7d3c4b51f4b1bb43f685c29f47091c122828705a13e861018e609f3f1b140fe86ee9f3b11bc2a084a09f371cd45fc4f998a6a3d227c4c4ad1f113e5e05985b89f2b182c2d94f938c1e16d2151c2a3048d279e30e89e69f231e045db4f8f8db21b743a5849e9f1b0d9c6784f8b893616da7c4c5950b853e1e3c08b729f0b18544024f838732288a7c0c58b0b85288e30e8a229aeb041c30a8d749eff071c6c34c0f8c22303a7bec3671a163ae460e4f7b8abe16227bcc6171e9535b62548d6c9ee319247b84f7797ba1aec5e54f758ad61a8a7b9c403185d3dc60a2863292bf07dc4af4f6f807e13b2747c7a51d1d3db61128706843f087c1a04f6b82c202b406f4e7b806a00bc73d8a449ed31cd428e4d0b85d60f1c6854f67880e10146034f658aea12c42774ea185e23a827b1c53f0b0d29fe53f800f002600444cf4f618bda2e9270bc6571c2d3d7e0b5813e9ebb0dfc75d44698aa611a460440a582f602940a64179830205e40914f5b8d721c443694f598022259a7abc01113513d563a2892c9ea71e7c5ea40018042007c00081209ea329045248e7f14593d3e083813a9e9b23fc45981209e97126c2d94f499b4e3ae47a3c1c918293d1624a85b29e87157c3f04f4181860c3a2c8c5910176169279fc98d11913cf62ab85c288f701dc23d8c069e771aec5894f3996261e5c58a4f37817e049279ac48309d93cce39d851c88f7221423d88669e631afc35e88669e5f1a0477c4f2d97723cae3cf8bba9e532ef43cb8bba8b1f163c2c888668d6323fc4598cad11fa24e461980c10bf600fc24188a919961ac42784f2788ea1b6a13cc1c304f13c9624f86dc9e0b) (ReplayFast.packedGroup 6 0x2ac08a4cc581b616d2158c50f200214420b0c40d06ea0194780816102ce0eec22888190562331418c4f0186ea0c6a778c753041d16fe3f885be9dbb2c745a88d9f169139161a2907b0685373600b80e09b93314c25e8db90b86172c3d487ed0b2a165c8124db998a612f47d24d038bd2340a6d2c5f31a11364e30685b2830b166476e415f8c7e206c0c2815f02a5359e2c685fd1805313639e821b0e01312e6118455035201aa611c2df08a5304e5978775166126be5418011001e004c4d74c0185c21faa525ca2716ce21145f64a27907221445b44a1f8d9e3ffa4bcca770022004c007897894370ba48324a1785d20d341974a0f8326044a505c16d01bd280e3ca8b1293ff2c54581885d161927ee5cd8fa1167d098604c809504c21ff412e4009801231324fbc0092011278e0048fe693bb002460049a980123c5a4cfc0091de1259e0048c4a81030024040407f801201fa01cc0090071020e00480828077002401d493b8012391201ec009007922ae0048a4a90e300246e6478380123722332c00910e10b9e0048664854b0024611406b801201aa045c29905cd0186030801b01160e3415289a88117022c03083e10012006c0408319052e0b9412c89ab1002327a045c009007600e43c183450012022c03f808103a11e0e004808b00fe02041ba81d088930f8422481670635022e1f0808b08a50a964048841134d0a2e0b3845683a32024407842c823f05ac0d7406180c2022e1c689a91012269c42189aa80c3002404583e100fe00ec01c8081023e0b7c4048827101e269c6e6806113560c6c22a816f01c204cc68088431351047e1f0880f08a6018640483450859017e18d831f072207ba016c48508fa304a014c6b9003a009c7618c0704820a2c60e402784020a94377401d83a2072c60a400d801200ec01c82e905d626bc6d28962801703c408f4009801600240068a17144e40fc50b8a27004e0074006800b001200a44da892d0ea240a45054029942e418a013c06120e60024006800b00c2009c4de802d123e27ec6dc8fb5141e0074828899f00520d2c1c0837f06fa26a44bc89670e461fec0e9803f136e26c420484bd048a07dc505805f1b7200744218ff9144e039c20a834880530024006800b004e26f43c1908500511e0e0058009001a009c4de802900be16ec6dc801d0016280c4008f031416405c81e834314361ce483d402793f600340058009004e00a64d4802914151a863fd893b0b4d00a63c18060804f3ed4507848300be162c6dc801d001a002c0048029133e009c4f18e710e12282c81e8a1b1ace1ce44bd898312da12f43cc84b519ee1aac2744027801600240068029133e3ed4507848300be162c6dc80c10b4e009c4b383671905009e4a78c53003a3ed4507805f001a002c0048027070a25b440086b9096a1c3c3a986ed0f9e006a030c00d001600244d68061207627da0dcc0c119050186004800b001a26b482f8a0b003a1054004800b001a26b402f85bb1b72213c4298a1f14360e044ee83410686204c49688ab0ea21ce480b8fed13fd017e00e806100be003400580091382282c0dc89ad109e215c41e8a1f136a289c1c084150d42420c80c81af08aa20541f641b9941606e483889f683730024006800b141606e44d487839086364a0dcc00b00120034828899f1382426c50d8db9003a06e41c089ff1b6e24b478089dd13f61e0c1b38966a137282c81ec00d0016002442988471b2626b280cc01d0826043c1a14f4f8ea6201a6dcc01d001a002c00485e11b72278c80c89a9213627047a7837f2079426e006800b001240644d485bb14b540666dc89e30bc23a0c00e4db99b7240644ff50998ea61ffa6dcc5e11b71320e3938483190627ba84bc4b5212b164c33b85c2a127039c1a442cb8596074412050918e2212d42418f6ea07300fc81c43cd821e0d22188c3cd017a0c42844c5932111405e00e806100160024089833f010a061c11484590e720b92781c01d00120d041a284130225280e006800b0012009c4ee896d1406006a3c1ca0b1f6a283c0058009001a1a844cf84832122259c7818783130632b42d186430cae405a3c1cfb5141e120c384800d001600246b389ef0036030c05d87850f0542467da8a0f0016002400689dd00361e044d687731016268a4f7c1d313de1fbc6284f039f6a283c393800b00120034350899f0fe2162c3588f031381423e0c38458a11b11e435e86d290ef039c43b508b83ee098a844c6870b8d421e0d1811ea07312bc2764ff98b2619dc2e34a039f6a283c38581b914061ae4842800b0012003400e8a0b210e185c4fd84b5207226b4016891f0b2619dc68285c30f362584513898d1ff1421e651801ca10b3a1400e4fed92da3fb44fd5083803a18547a74fed9f6a283c38786b9003a0d0c1a080e7020e07dc501858b096a4042015c6bb18a1009e00e802700561d047f650818b16137a83fc58b0b9141f61bf8107078541ee15f822880530074014802b06f60c7283cc765076141de0dd81b5061115462a8857ca0eb11dc60a507393ee282c838c84b1b2541be2f48d46a0db1d143ff506b8b1a19342d250698c1e16da833c73d0e01418e513884b14153d1e0e78f468d1f1a3c25885c2a0c3061c08a501d8e82201200ec01d13ee0024005800d203a26b481dc857141540766c98a0b003a))) (q (q (ReplayFast.packedGroup 6 0x11a624c059189101ae02c806aa1b707541488308a1b301644cf800f0026004401e8704a1af1ecc02e86ff098e22da331c0590cc6197c03550d582d2404a869c3790013036c00450d1901220345da50cf853607ca866c3831d753d5e02c80131ead24862b5856f1241432e6298c110aca1fbc19950c99652080c5dc400980b2404c18e8009053605c41f550c78bae177c30981109eb301640098f58a18b01646ec89f69db301641a287031db21c02861d0c3109a213c5de50c3977e214c5f150c18bb2246e0558110800b00147ad4431896615d42774289869e080c38886b903a61b4c4bd898518a63044473890120be1bc41978333004e0904184830d0aae0604144843102ba01dc48d50bf8582089a85ec01518da0dec0558a32a17717ac67b4f4f80b20044007801312c5292e5258be895570e5c401456584061c743784527872e3d3a0a1caab0b9502e62b284710a4d02a660e88670172050c0544e49821a0d220eec1dd1c9142e626990b7802e044a85ac7310e0142ce26285d6a1631e7c58950af8eaa38a2856c35f15fd42ae82089b2923b1dd458948e991d222120bfc6370c6205fc48e50a98d76300a853c2df08b54296085807e9ec715747b150a381fa01fa850c21919b9251e01f8946a13f085c131509d844a1c0284dc4032123137c4e3882ea10f120c2f2858b19ee42144ae482b890617942c586b9096a1c3c842895d131233dc41586eca10b24c441085a2a1071ddc589507396020bc457f5071968a074c5715065869a0d8457050638f022d12829c8571605365638f84830bee36524f1c059001e278a827cbb9208f215c5af4a03962a280c5884e179c2e2e143268ba6a07f157429f8588a01704142ec4d739e7e35ca804c0c106c6421a61dc58b0bc636a43f984b9096e243461d4c29985230ba7f9c293140d3fc602c80110026003c4d64fad89b63d96286850f0a8a129276cc19318913b0e0e98c789ce7010c1334e298086099269fc2c1133f01644cf4ccf999e2f324f7c717209d008e1b38022886717cc21947c58b1a38a23e1c2e91a7d19c63e180890f8919b633680670ce1138e2c68fac887b138c21e46b18e4e27ba011c7270d610076011801c805b008c016443386aa10ca727c035201538a61758ff29b4700cc7614d978f2a40226c5c5e92121360e17590529a7f0d4469f4d8194223b626b7c5eb1ec9358e3978e4e9a671b046994d4f8e2a40b2626c7b7189935161be904684f30ae413c4d3d815e3fc268ec77517a5346e286855f0a2134463c08bd292db0164008800f002625b24dac0590022003c00989b4999f39cc5ef4c6398c622ae02c800f0026004445548b780b222da4cfc011133d31ce5c88bed1e5e2e8a630c1ed0db92aee45a8958956f0e1c4f34ab38cae31e2557c49b0b712a9e3a58c8c95470bc41994a9f86ea10541a04a9788063982549c6571b952a3e3a58c9695170dec4004a87802a078c3c1407b87960d346b74059950e01ec02c8aa2950f2a7c5598d831a392a0e01f836d049101ee5578a8300f62aea541c847153d29de0838379068928be00a80de8fa300fc3e88d5c942f1e0c80080151c8927c63a28c8c93db03041a8830a939b0fec50b45bf8b7e351a106c1f70419025e82c899080b3016404b4261842a0d0204dc01501c502661c7861901b6387a02cc0591a35025e55b805915761e046a28aae812b00540df878280fb0ba4199407b953e214c69e4079882a337202ec7b313d9016602c8d8a80b70ccc679824480b32a7c02c88291a22333c04d80990e72368a02cc9f1151e025454989cd207e2a2c3658a9f0132025c03d807900b6016403e805d154e1ae46b18a970d0217ac25a8a2f0c36344453b8a83002a005c25085b901aa29fc0f98819101609841f68c6095072a0c54f8c73107a2ada541c61b1ac601e40898aa7152e2a7c3408a8f0bd612d453b882900fa1a944e68099012e01ec02d805900ba29fc06f85b90942006423781f304c20e041e1845902a62a1c31f8da90b2624aa130caa700f62a0c1178df104c2353a6bcc2e91c5128be4f886cb207e2a2c04a8a93139a016402e8a2f0b6a35de73f8d0101bd28be00b8a2e9ac7273402c805d1b5e18346c987d91a021284696c01701bd343665187d9022127c604a8a9310522a7c6868ccf1b6e27c2686c095152629ee30b8e78812b02545538a7b1ac61eb46884a7b9052365a04ac095155e360455b880b1af1025603e807b00f240fc5458d81156e31cc53f8d2d20c61ae44148099012e025422c845b150e0ef41ea842d10020c8c77887090ea229ec54781d310fe31441b3897b1aee162c465409586960e041cb8a8314f6025417487111a1a417a831c09b01321e4c3cd87e7155d235e46b8210a0bf1ae43774f2f8bc63cba828c1bf03dd40fe4258a9ea07b27244878ef8a0771a042f78c2f1aa639527d3cfa7139140a62c9868719ed196e32d847f0b4540963998800a03303bc34885c69e7b0df46ea45598ab23cf2452c72d007e0db44525017838e09125fec73717f9402638a86c11b49400618e80ab0f0509561a4825506853ffe0fe886a9fdb162c6844d45813602643bb8d449fcf1c546d24fb585e23cfa7d2c4df120a30ba04ac099012a07dc1018a7b072e1d4c1324fa192ba351a543c2e905d62a1c5414f1789523b9a781c13f027a) (ReplayFast.packedGroup 6 0x4415a82c3101a088421392110eae34040fa521597da484e3c08be6a4231f9c8c642218586088440682b5082248440fa8757144d48460ed8cbd0fce1d62907c0190946127c36a854123c7478c906c197031e18fa8f1c011116e0aec0e241539036204c0a98505010e022421691e30855482e5a79209968a47de3bb8b48a3c7328c8f14153902647dc0a951e18e8a472a8eec5690fcd3cb65f98b7b174217ac5df4153810e206c0448813085a10ac8f08019002a128403385410a8a054c31f8817101a19d4349856f1242474c8dd83ef08ea1c248e887530fce39fc4018443022616bc1a2831b03ee3cb45be8bcd15f62c645eb8adb03a60d9c8ee4f2d9aa248148ed897b18a634bc618c83d1e5a30c48ec4d2f974a2f646978b7ea3b738f48ed9207907a2eda902cb0d107a2c6a02ac2eb00a9480e3ba8b609c1f2e2c7078b8c81c704ec09e816701c5480636086eea3ff2e342c58b9ea3fb2e2c3608b88a3f71dd45dd50c9a1922bba8f0d1e123f3204c8fbd1e5101a47d63a291b1a35a46c28f9c80d231947c687f91ef86ea0c628f6cb3f0b162cf28f5c7472319478640d8089010e00642518505102610b42158ca323c147a640b91e7901a333a8ced19d170d478640991e0a3cb204c8f1c80d2395478640b880d23a5477e1ad91dd807e0012796cf2d1aa225fc4c586d323b13cb64e4882f107a3cb28edcd5123ad47665e38b99178a2dcc25a8d32a3af1b4c3bb91d59626074c57a51d3a38647128e8c4470fcd473e1c59012a39b2f745e5877717d13d4e7a98bdc94972f1c3cf8bc4944f289c52551cba382470e8df91c2a3932fa48e3cbc110b62d9a8e2ce3d17d9470e5f48843178147065e18beb109e2fb28dfc839107a2efa8dec2e30fcd46ee53791b1a3622f92144cbcd14da2ad45eb8afb166a2c641748288a3732fb48dbcba30d022f028cfd19f173146d65f38b9f0d022ef28d9c6f316ee12d45ce51b197da211c5e0501b973e2f9c5e98bdb23621e7c80d4e439c862b528d8cbd3096a2de28d7c77317a135466a88bc70d822f128d6d1a917ce46ae41e8bbca35320ec4298bc2a34f2f9c41f8b62a34b46945d24fcb9f962f8a8d2cbc315262e4a8d1cba10d022efa8d0c2db05393d865e18f6117d5467e3408bb6a33b195c5db519b86320c7c1c780e0a33330645db5197970e2e2c8cac7731719464e3b98ad0a32321544298b5aa31f463c8c88ac90bde2e128c8c5e30bd22b3a8c7cb97170217ec565491d923a2c528c6d0c317ca2fa442c8bc0999f29bc667518b8a8a127a8c4cc0b065d408e811896898871ce462144e9896a162c2748799119d461e033806907d946160e983610489460e1ff8401180d46060f48389064133ee1b58cfaa2ff08043d186ee934f00444d34d738d8235ca8bec41108b145ee170873d04c945e6229845706fe06ba2dfc95d120a16fa8bbc84d22eb20345f64a27944e2d9441f8beaa2e735042d1858d172945c6245850b0a7f14fc239510180d643fc880509f83b6427a8b7c54921fd45b665385d6a2d7164c33b85ed0b8545a617c88caa2cf042c2ef516588ea31aa8b1c1e90e6e1b628b0c1e50641457e3b98b30a2bb036c834515b8e6e1c02740c1451d01456615f8226a2af1ddc59a515599d2142a8a7c69b229d454e7298b34a2a324c42d1514f8d32267a877d0ef1739442641b91090692449c4d45139844a0d2489c85d50441453661986d2a167182c859514b8b6e299c06f4df99bf22e1a8a4c2d504b9397600984cb1cb93c9e79385a6a28f040c1a350678f66419a872cb9f21ca2e628a2c0c116721f145b35143899e00f2884c10f221144e68a083491c92442489c8038a283108c1e6513f821e104c1a4512f89a2104c208912ea27b1dd45f6513b8f022fb289cc4cf0e0d44de10e837d0e7a3b6479e513590e2209a79bd13517cd269e0078013134d067e0cf8f36a26b2f84899c773179d44c620988b706ea10444f18344a25f004488f512d8f6a1edc4f1512b93ee209a894c4091272091c27782c70ae61fa2469c8d31111449e34d810f0dfa177a892c7771789448e3d98836a2430ddc6ea511f899e1344007803c9383004c0078011138122ae2ef84d1115526a611289a90bbd447628f85710a8a11ca88dc3df035d44660b780e08aa313b42a884f0a22f1e0c070806503dd44563bb8b76a2272b6c3bb8ad498c71c041128c62a2230a5c172510f8abe134a886c1e3063943d687a8b9ca21708942108340a2131efc3e089e29fd30c7418d8a331fd243fa883c1eb0db9397672e85de8cab407c0788d5d0f86195c32c86552012075403151058b1636a2881c2b305c9275e3d389d6a203035c18d46378c9a18da87fc3df07ba01aa87ec119118e18743ad50fb8c1a175a87cc7570c2e0e1440250f78c2e33ba87ac775173d43ce39f8800a1e3281c35c82929d3f1c0474f8702a1df1ddc5cc50ed9746213c5cb50eb8eea2e72874c73518c5439e28a8c1ea1cb1e045d150e3881a0d02870c4b51b51437e86f8af10e362f1286fc70d0e4a2bca86ecbcd0e4a2bea625cbbf0c862ec202cc059189527de02c89f693bb01644ee49a980b226a24b3c05912cd004602c8010801f0164007401380b2004a72ec0591cb921c602c887099b3016466c466580b21992173c05905cd313e02c8c4e808b0164022404780b2)) (q (ReplayFast.packedGroup 6 0x37061018dc0a597040c4f152c981e23a8295ccb5117c22f6457e8b371e460bc410186c125722322963cbbb10962d82962c58b0bca4382961c99f13c60d1a960c56b09a919fe33f8eeaa57f1dd45de52bd863a113418f40af815e00e295dc2b905393c867908b50a573263469752b7832a4ada8d1d1a317d54ade0c6863e9e473c8c5c952b59736351c56952b3973a351c56a48938d863d22154cb85172e2c344498ace84eb0edc1d982a904e937be3d7883682c7058c6f752b1896a1592957cb3f164a2d5c1f889faa55b2c8467b8b2ca55712d43608c1b85e236a2469cb8917022e1485d8b6a85172eec60d8bb882db05b414541d791a6075a954cb6307e22cc2951d2a316454a9e1788b32a54b02ac01c52a387e22d52950cb2b22bf457c597529f86a60dac560415182a201fa94ec1e506314a6e13e81c4a53330145db529796720fec58e529587920eda8dec06923794a4e5d18bd719ee2df2839cdb120e54a462018b22a51f2df45eb8ba325160ca46abcd57105d4a365df8ad90bf62e3a904d20925172d3c2018b34a413394c2019208a0c304fc51b906102754a260e98b18a50f1eec16c87e6a50b00540f7528387e22d72829d0531619037e40d80dea5034a043cd879717a14a065e9879f17b549e687d92790bb549fe3a2875109410aee15d82b5053949f65958353161d49e634989e29e133c245cc51c9a4f2472293dcba316322cd46bc8adaa4f349e45b28857177d49e6427885116b533fe5a18b1d15c62d445808b3b168e2cfc56182030d0217ac67f527796862d2c93ac85d167149ce9379271177a21245ad5271908e212c5b1526f97862f9c42e8b68a3e72bf458d8f8d15b947865c8858b1745037e06f8813101a47848fa91f2a4db0c7c18c837901c14786406881323c149ae0b78171063d4956043925486ef0ddc18e51e1a3c2037a934cb3f01e22b0a933cbdf16fa2e8c5eb8d4f17c9460687f9180a4cb2e345c2885d16a949664a88d40a49b0bc44f751bb86f20c7206fc81701bd109e87f831a81bf204c06f924d0cc249645279259084e037c2a4924d0b56204c3308663094200648dd82810ea6498c16f88031a0211049165263a38a498692d925f978249764258b66a4b720fc41e8b5aa4b3204c06f924d24af19848e5523f9f222f02213c0df0a923f0492685ab10261984331808905860afc15a850324ae123438391cb084e01d46674427884e1f9c91f875aa4af037c9268549102619842508a4f23954956044842ca4a721745f25251978217b45d1524d901a4932927d1e31789493606f8549094e491c3a88cce81bf205c06f483b90763fc2925c745235920ee009883a81bf203406f51d1a3a22fb2919d23317d93b765a38edd15c5037e40980df23ea491a922d24517253ce679c8b1aa4931504237849ea48f204c8e549fb964a27ec57551a7977a2ee45dd8b2917ea2bba41dc84f1ff50c5618a91a7107621545b4524596fe17945d2524397c22dfc5f38ba517b212d42c586c10f2a3412920d0010689000600089e0a4772d843ba8b62a46f0bac1df83b2a4672f848e8c77517cd42c6044842481bf206c06f4fa78f3e20ba06fc80d01be333a338d071160118f60558e448a0b42c4588422197be2cd458c8ba317ae2b6c3cf8d791ab220ba06fc8130442037c919842c81bf48ec409863d0442037c1f784750e1248dc33a92410a0a16bc33886a50ade15848e891cb0ea61ce430d87e708860c6c6188bdf17da2e8c5eb8adb16fa1e7c7d3882e9863476c902897b130a314c4808c31179e2d4456e8afd06ce290a338c4110d2619c2920cca3239548de11091cb0ea21d4c39c8f9d20f6328c31f85af246d48fe1c28802a47b1aec5a4523b8442204c91d842a8443021c110523ba466333a91cc46d09a548de6d7861b0ffa0d140578112a4670ad41618089246548d65ef879f17ad48ce28187e6a4634644917cb6310ae2ef2281c5030a8a161a916c1f1053948ae2c58d04a43f003c00d51d38bee2e5a811d023135918f640d863ca10f20f48438b8497eb080c60d435986b22ccc1a68b6486b30d645fa4e5990862ef2674cbe7178621645f54a4f8ea246c231ec80d0c7919c6009800f1cb23fc231ed21f24224834674881323a6063c31e921d149e15c48f287510e7e19c2527c013001e293c25251d3a3a648ac3a891e8a457487c4098ce90c7e065c215842d01be474c33a92110946129c00980690d2615bc8f483810ea61ce43f38ca303de354422185e106324714914d2291c462e42914d087169e2df45d18bd716320bac913c4b52209421e41e8b7117722edc8438b96a3a7204c8e9522597ca488e5b3922190ba2f0290fd1e705860ad490887e6a43b128c2538017149d48462818545094d0fae033806907d5483627b846d0945037e40d80de862b2fb45f2884916cd054e5ae83cb161d037e0a9822100220aec45b80df0daa0712110c197031e483431f40df902e204c15d82bf0442005490e8505038a48443ab85b510060c540fa80651aee037c1c38426a423487428182b505862034908521d803212842a2880d199e486e15a82c30fcd088640d8220907720ec8d3520f9aae367a8f1d1af17a508860a982210daa478c906c8170a5108860a9920f0a0613dc2828019094a33a490691e300d2204c110521997da485e9098bce8443) (ReplayFast.packedGroup 6 0x4d145b953478de20cac4654dc59b8a2f7a9a0cb6717822cd45d1934115b54d165e28b8725d62e62212c08701121ee42128836a6872bc45ae8dc116554d060d1800aa67f0e5422c42c5882e0b1299ec10100714cee1de83d506160bac5a846018c0e18045c2533986a62cc295dd2bb045d45be5e0860715b545268ae933722de473a109c2132291343e1a98d0e818f059c0b4831a8147028c06353378c3233128b4cedf22d2218a99ac3ef21213bce0cb8ef2a6670ba435c81d3069e367c2cf8988a6630bac465532f87c6209a7fdc0131ff5167e4be8ca90b3e137a996c01501c121e667d80c110f226ca993c38903ca09725b2c3ef07ea100c5b2932716654cae59f82eb16114ca65a182eb16194c9e332837d13b54c96049808d152a12d427743038606169a68cc5a90b46030c68c4f59801e3d62991c1cb0491080610087ab20bd4c8601a80330de12fde06f8bf6a63f2bc46ad8b2aa63b26e46a4531b81ce0d1298cc4c100794c5e8988342a62b2d1c3cf8b4897ef18645fb4ddd81fe00e229bc6c30dd90cb62f884b5065a377207dc0fb129a14da989c0b51b454c4659a928b185940561e482eb076115f6362901485470804151453789da13bc29b857c8d231a44417530f95c60d7458e530d86ce0482162c7bb05b20b12985cb7d096a2e8a984c5810fcd4c1e1018d9f05d230dc8225305871644027abc00f1ead4bce0088013001e27042f889a09a13179468446258b6616e406d8624a5db01dc47782d0a5b31e7c682489b83920bb40fe889aa5874bcc2fc92eca4c72bbc5dd8d9f165133fe3bf8c1e894f0e3451940ad815a152406f91e50e66129c330873919fe46de4088cce99ff037c8f280ad0a92129c3308cfea10f1ccc66740df901a204c8f280ad0a92037c84391b09c7f38fc7904c319c664b0a3eacf2325b1057e57482031645037e40991d502be02b433085ab01be152423a87090e8a1d443a98fc121f6205c40d9263194639fc68091c50faa46dc61853038d720ca2980c84f25ff3dac5db52f58f7220da0afc81302bd4ade5bb86031775495e01e80390bb9129e399873f094d48765dd885d16c1475640691b0a10f1d143a884a69cb330dc6e0463b8c762f1a0a1cd71096a050a31dd1d518fd11be59d8ae716ea2c846e08b52854f2edc60c8bbc82db210472c415fa4ae02b206fc63b015b037c05691e5102e20340b68813236211bc4098019103618fc23687090e8a1d443a987391aa2057c90e8085256e08a415383492572421c93cd1d3169e2df45eb8ba317822cd45c884b50d020bc48825087a10e20f48cf8f6b8eee2eea0b1d2111631057e2378813003218fc00b815f09224bf43a987451cfe49e47b585b50ffa058c22a8459053201aa0b6c81302da46c2914cbb710a62f22908cb7d17222bec5e68bc100462b6a88ad11516e53fa65948657164537166e28bba9a1b1d34667416d901a206c8f287390ea61d443a280ad08de205c2368019002e037c23a881302da484425391c500d207bc97e8d510cea1c24686838d0f063fa468086150256421c2bb92f49a1b019c97e8d510e12461c9148ca31a1948a633a85e10ffa115472586152451343697e867510060e6461886971a1905b640992fd08da006400b84910ea61d1493c881325fe1d140b691c4a5ff328c1c08e850c1a38dc1a15279a1fe0e3461181ef063105b639c87530ea21d1433a84750e1205b430d860d186105b639c87530ea21d1433a84750e1216d4401839902da0b64618869724f14bf69308bed178635de42b8b689a1b34342ed416d82da35da97dc5e50bd22b1a97ccb73170e2e649138bc4a5ef2d843b98b62a5eb2f7c5eb879f251d4bce5b5860317094a0e9418b44908b21145f58b6510962efa422d2f1108a210c5ad52f19786216c5b4522b896a179491552ef960e074c57452ed8bfa2dc2975c58b19ed4b3e17192dca4872c545de8b9f171a4b3c598901f15ad476e92292428fab4bac3ea91daa5d720f45dd90c91a562ee2974cbc9179e211c5db4ecf9d9e2f3a973cbe125cb2eec4238bdaa107420c58752dd8ac215bc3f34fff9ffe222296dc56b0ade1c1a13bc27703894b665ec8afd16fe2e9459b8b6908662b7296bcbe715fa2cdc4f7c2e913dd4a269448afaa59f4b3c5c652ada55a2c92056c81b015947e61e991cea3bf2d743bb8b609b8b195c5c540ad901a204c8f280ad19ff1ce48d84a4f8ee62d12056d1e5149e47e440980df08ea1c2497187510ea649fc7ce80670a92477c8c380ad0c361ff49728dc508a902b62da80b3102e4b946518d771cfe41cc05692d725b618fc33a8c31a5ba33fc41e8c3108062ca28efc75124fe01a43a984750e124b941c688030b5e186c306831d038e41447fa8817238a477c5a78bd716fa2bec59a928b17462b6c5e084b505e24b628efc83d176e2dc45dc8aef159e2ca486491dea5cb205c9314dc59c96371431f52e3902646c2970c22506814b7e4178d6b138d293e8fc881323ca293c25152dda5160882921d24317254b5e7b592d70c7d4b6e5d28bd915fa2dfc58d8b3715ba080c01f834f01e217cc7de52d986b640ea96bc6970d26246c26a85daa5ab2f145798b5f140e2c42969c58b25a548fe91f8bbca5a7178c63f48ed91da281a968d2312449474e7548b6d23a62e02967cbe50cae2ef2966c9311a81))))) (q (q (q (ReplayFast.packedGroup 6 0x27da74ed18f23fe2e7c56b91b51d394ad695a8b2ca83704ac722541997922c5456b8b7900462bda9e2d3c5179d505e59c884b16a1505630e87fea7bb4f745dc54138fd638ac2c3541196ae212c5cb5401961a2c0c4258b1a844320341105275a4ea2d0a9f9c2eb27714f6e1859311a66223da110d3990ffe4f6c9f983810442204c1cc8397071a10bc1a585bb0c2246c48f9d3cf20e61f3440b91f317da2cd457d8bdf16fa1c7498893eb986e367a8f9d3cf20e6481471391f3079250028f9d2050bc247cc41e8acf19ae2eec5948aef1f1a1b043cf871d27d547ce5e18a7115722b745bf8be1166e2bf48f980c10d82080c38e803f11fa1f447de8409127226340e780ed048e10c48bf92ec9ab33564750540fa81e1c7438a8af6a81f2de438b8ae6a81b500c0f4826704c60b54117540b966a370457d5409965237045775407a3f62ef2a02c857178534962cb8d24a807078c36c4221a7324fcc6468220a7ff152436b4221a7e64e644968220985303041a88c2884434ffc9f9939910262fb48dc881725162f5c5ef82210d82500c93c53ff9026205c9ff938ca807187475153ff90264ffca00d3d716854ffe40993ff172e20f45d253ffa7324fcc83988131c4e162c9ff93fd107a48145948bbb159e100c4d289051af14ffe5e18b1b17c2195c36088cb129e219456e93fd873220029fdc79f27494fe69f68357157d4fde14b87eaa7eb0e6c40053f390264bf29f8cb8510ae2d52274c5e50b161ae42744d2385e20d5c69153ef86ce06e2274cf3f09d1422e0e3908aa7db0d341a88ac4a7d731546ad53e9838e31429f3c85723bd4c0e8ef885725fd3a6e14d806a89d31ae4241870f26063a6c27453e586a230ea9f1c39b100930d63f88c3506354f8635c93df89064ee2948cb3716422c949488b2aa7bb2edc5c28bc3161a2bbc5dd8b290e224cca9edd39910014f662a387eaa7af20f45a853d5879248129e9c80107324f4631087fea79f4e345eb53cd8e3a2bc26aacbb716862dc435c8d54a797389c5c8535d927213c2395caf716962f4c5e48b1516c61cac9ae53c9977221745af53c7821a39129e2cb1b16fe2bf40118adca7874ef45ec53c190962d7a9dfc61d1d054ef65af93bb90962ee29dccfc30b454ede5a193b590962ce29d9cbcf27632d744258bb6a75f2c6c5bf8afd1e4636d29d6cb7110962d4a9d5cb9327532e144258b54a5d3211c5dc52e7a5d21dcc9735399901a4e629d3c34f06ce2b029d2cf3f06514e8e9a78adaa7434a043ca8be0a73f185c65e539d810a104c9cdc2291fe94e664099398a43f004490f500da01a1bb29cccd3323614e5e9528a32a72b120c5bf4e599cb2356a9c9cb8510a62e329a4c00f2691344e0e38d12a7231ddc5ed538f905246c29c6cbd926d320f45dc4d33902e34ca7ffc4b5007e0d9c6e488dd11ee24cc1228eb91a1613bc29c8ffea0c3036c1c9861b20c14a3e46888cea33f0d9c43f512589064e1a029c48306360c6405981c700a536e60df803a9aab2bbc5cb8b85165212d42c593689a6747943a291251aaa204c8f287451aa21d4c3a88709233e2d3c5f68bdf144229b455a8b7d179a2bec5e092351a6646e45d1928f096a17ac1948e851b72050c4c68adb11ee24cc07389cb007e20bc2768d6f07de3d9c24087d71efa2c62699cbed0c1a24fc87d880301ce12a41a58d33132224347508b3507024bf26aad1e50e8a449440992fd102647943a28d510ea61d44384919f169e2fb45ef8b9116fa2f0491a85f71aaa46e4908cfed174535565c88b7d178217dc5e6848315f62fb46aa8b35270e1f6456d4d5597822bec5e68b7d17222fb41c087d915b6355458c82eb242135562fb8483142e071c628897b130609cc62987991a563bac0fb86ab1aaa3fd28cfd1e50e8a204c8cf938ba40e2f3a8cfd19f0eee4e2641e8bbaa70f00fc201835b205d467e8f28745102638f26e2ce27222a474c6a88dc5179e2e64525919f1fd9371671e8777173a2eec6e292918d022712904c83d1725420641f8b5c9f6b005c088482b968a39dc5874337866e482495c45bda5222cf219bc5bb1aa24ae49c385bd06520cdc4c48b4f1722420459a45bd95ce2ddc5b58b3b1642162c7da8d9e866f0ca44c48991131a24344e5882f066e162c41584df16560bc45a24337967a2c8c0af82f1066e16f44645387a6fe4e0498a879f0b1612d457a9369165d4e165d2879f17394e0e2828b1aa7032ddc3cf8b7e9497292c5e7537f97161e7c5c9537d90ae2d4a892cbd1224a2f5a9bdc2970536115a4d5c011001e004c4d5884f1ead25462f3895120954de642d8b5ea6ef2cd49bac84f16514dce4278bbaa6e32d3c9b7c84f16854db65dc884f17ad4dae1a78b16a6d30bc479f8564a6cf03c41ad8332a6cb0bac6b95363882e10647ab4ef79dee2e829b0cb5516063574562535f97a64d765b18b311b822bda9adcbd116c22cbc6e08af4a6b32e746178ad4a05b2d1c5a58b3b169240b459f437783d20dda858c08721614d5e58786b9162115a62b6856908e6020a3e3c087010a1f1a9aac6c12661109e1c48426a1030bc48405353882e10647f8535185b611429a7cb911746340c58c534d8f76105c41b534b9b8230dc2b24a47936230444db898d13660d7410182f1148d4c963c98836954b2a949928a8ca69300440098968a68b) (q (ReplayFast.packedGroup 6 0x2034a3987d923e608843498c8d1a021c242f094bf1c4e38f441e8b4317722ca45678aef16e244945db4693a7ba058a110d43523aa203401687d91036088434b8693070251ec7f88ffb107a269a8f9c02d286a47543ec9473101a206c21785bb1eaa1d144f888010ffe0d2c8f954bf97222f5c5f68b4f15f62cd45e68b7d224a2b6aa3dc2d9082251eaa1ec9a11ff650f47ac897914fe008c9a454bd9eaa46c29eed3dd240a389c41e8b3705d24f12a5dc777297328545308aa9183d52de5068a591542307aa5ac03d0072177aa59cb19166a0ba458c8b3515b652c61a88d5ca95f20f497f547f820e0e1ca3f8ebaa95b08641325409968650245ad540b969e502c5b3549f97ae2f3435c949ea9571d4ca4854a9936a3fec42589a6a94f1fac3f082b705c552965dc8aef0e3a498a0b1cb9115b6058c58c8bcd15f62df4a51c7f127dd528608789e2a93f1c3c628549d95aa1ddc5684d779aee2fb2a4dd49b16d617ec563549b8bee181456454998a1e14342a28588a6bf4d7c5a5549787263e12a4acb43170a2d6c5678b0d077e33c2a49c75729230e6c7c2465d8e9a0e4432e548f96a22e4c5e18b1b05d64f12a46d40f17a62bcc3968b7481cb05bc072548b870a3792a44cbbb10ba2f6aa43c0c11f790b9e70e82e6a90b11b436b54838c2252063ab87fea8ff22dc1a2547d807200ec1a2547b88b2114c0b481aea8f33f0c43254778d721c3c0295475907a38f2a39c753187d3b0e57e8ec315b91956174858b20de25744b28ca9116a1952a38c3990c4151be1cc89e69133162c44c546d90ae3feaa34c1eb0db1519e36e80ad0db114de25b85369c7312d471c5453903e4bf2a0fcb770e3a2bd29f2cae906c22c8c0af82e920894f3e9f88b909f9b178c8048fcd1df14e2e01a803100664042016c7f5103600b293cc84b1ff5484635c9468886b1d3421a402d805a47926e2c905066535562b986b68cbb07a4a01833784ce098c159822e805b20349e79437005a0cdc40686c10cba205c5ef465d902620348d8802d286e0cdca3388130d7227c49c544e990a62c5219bd41f28ce203440991b110262034a298813101a088433a865d066e3d544968ca30e121d442f088171b8a2fb45be923524210cde409880d27ca203411088130cba19d42c584e9066e088440986a50ade15846aa87450fc1355632e858b1026088433a92790ea61d448e98d550cae4a441788da9096a20f45bf5279866e088440986a50ade15843f043378cba204c406838d0442065c0ca818b0fae11644f893e5044219d42c5833709d32f045f68b3524f2178c4df8fa915b50cde17082210cea13a43848751102e0cda274c58b100e1784a368fa91aaa195c41e9291179e2dfc17884e8a8db51bc41e946ca8df2cdc4df8adca8db2ca44df8acea8d726242b2546985e24382a33c80d1632204c90254658722381aa31cad1165651866a38d531a4500b6016881317d620348e1545f872e3782a2ec75327c5516e3cd882ea8b32da46788adca7132d746788ad0805b00b44069389279f204c9e7545790a62f4aa2ad04f17ad514e5a18b51107a2d3a9c4c6c11026203440b8bdf27122f82a28cd531af1513e4298bbaa89b21745e4402d805a507e5dc881317b2203441e8bd6a7934f245e9402da83e00b4a1b544b972e211c5cf544796962d0c9ebc84716a100b6409802d23a94f2e5a48775169d00b6406802d169e2d0c913c81327ad00b64068675005a19744098fa923a64f9417593cb244e2df29e5c58b05d636a425a8b7f107a2dc27d4c3990f8718744f9465d901a2e444098e26805b203433a881327961f0c9f28f55231e0bac33a858b288e295454e8acf17822edc0608e7707921fcc465895d1202253c77c830f1f52340c075865d0059511e8c782eb0cea511c88284b516fa51263a8892ca88f162c1758657119620f44a794459a062b723e1d18f0f864f965d28b97107a2e8a3e1d3e5159e2f0459483c90f854f96175944514422ad45368bed15b64a2c9f28b34a88b162c17584df107a2574a21cadd1a8e2cdaa1ec00f002650f2a20c2410fa6417a4d0c00f002600444d0543f87363792a1ec011137950ee3ca8b8a841f1d5c107543990122d3aa1bc813286b203497e543396fe212c5b85411a8222e92a18cacf285f212c56e542d877e0bac6788a0715794fd63a993f4a8571d44a0a5429a6fa2dc2a13cacf10ae2b12a12c595096e36a2a11c85716ad508616d81e702e9507e11091e4a78f030c32c85a4a743030c2d246558bc61952196c719065921e62fe887898530ba46145189802a4f1a89cc421227143163a390c497eb1c5c5fa46378b1a18da1ecc7cd274105861ec8160a05f0cc407a80f323113ffe3938ffe80531c44014465586a219522c7c70f205d02a62c780a8948f1c6c52342a9a31e0aa23e8c3670fa100163888004a5db0244976530786c24c1a92cc5e724b144e63e091389b1b162c6c650cb8406432a81cc71d207108063888200a7df17fc9f74d498bfa35228bfc6c122fd33ee3048cfaa01317ec80450d78e76435a975c5e525d54c9e16d9326a7431b849d0489b8d8a226a94ac2eb252945de38687fa908321048bb50978bd6425a71fc3a11c7d4fe621793f8a1431044850435985f60d62739c37518e105d61ca8e72829b05d40a6541d8f4608249004df59bea) (ReplayFast.packedGroup 6 0x136e3ab959688e303f404c87570eaa39cc8c64427ab26109a07ed59301fa109e06d85b7266e152421340fd81321d5c3aa9593072a010c07e8f03024e31c48c640fd81325684ac983950086021c07e81930356065470f80d70a7e13dc27d84db08e23eb49a8881b101e19b29a8d3990cda466e1f084549f5b064c2a593508a7f064c9a88fad254a122c29f85089f5b1d5c3aa81032319270e225958f0b49112e2c6858b1729040e0ed83e123350266ad09593072a010c2258087020a040c0d5940d0132270c00c8fac9387112cac983950356387c02195a102060cdc0c9831708a9112ead09593072a010c4e18e1f2b12337ca5689e3098a396c25f856d2b0e005407f8c71045e09942258837239552b6ac995892b420e5402182d502ea09940ed82192b06040426085d52969270ead09593072a010c06d80cd01ae049c4e192a52b1a143425f84c113c6045416a94ac938700640ed940313860044ac384c51ec95636952848b21fe01ac16d958cab43564c1ca80430e86086cad089e3098e562428780cd0ac60dc428e8114ab431d0c1ca8043213e564c07e8193035601fc70f84c301ae143c286854526a343fc9a8806a8437086c16a8264ab3f092c381559b8afe142a8c0d59b23015676170918cab3712646355599975e2ef47fc8b9eab270e54095831b2b260e54096861d07c2565c8c682e1193642bc1e88419116d565e3aa918cab2b0e546385593825618741ca959198e2472aac7ce170c862ecaac6d58b04ca114419f822eab17022404282d504ca22dc2285589872a010c70f850f0a1a06b42a29161a1fe45840355583845e02240429582ab0f00e408a81db042a098aac2c8130d3e20daac1c4db002e04523dec7bd199d55fe07e81ab1c0545c626191709bab375410e8ed8a26b4354032806725fa27dc89a50d5871a395a06ec0dd0726186c86a813e856f560436b8089056e55fc3f055818dae38ac3f5957f8a023af2abec58d176955ee4098b4099d30d8c1e5864d12ad05b60b68ce8aaf312a40fb86f4a72b2e4c9ca8bceaaef2d3c5a58855167155d658f8b5d158a0bc4ab5521f8026487aab9c77d0efe22224d1c013001e00444d15571838e2a0a47cc8f9065d4cfe0d5933eaadf43b45d04e798bc239e48e9556b96ae2d84ab58c2eaadb2e5c5948bbb16b62b3c5db82f11a4655ae35d9006aad323442e45237922248daab3c7310dfd559623a85a88c03180456485f9159d41260829048aac750245dc55618406091aaafc175037e08ba1bbc0cd06ed552e5b086c12a95557614a827aaa8307a41c78318a2b708748ad552d820654b283fc035006241fc5265283a5062caa7a7c9c1001e004c0088f4f269229fc2c59541134530365c28c0d176d555e00b9556aab72cf42fc8b42aab32d0c59483f116b5555e26090c6aaab2ee43898bbca0ab1b640f3806a8d071a0c82a5553986e2fd28aad03f22a9554635d8da8aa9f1ccca64554d82d20fb2aa5cb3926622c0aaa4cbb90e322dc2a92d52516ea1c8c5e25547957a518457055458d7626fa4afc907121e0cbc4af8f80aa87547c5a155418d764cc2a8dc7432a3554fe91c86d6aa7b2ee45c28b7125d62e5aa9dcb851a6e2e5aa9ccbb7109e2f32098c4570262114aa9bc11f08ad4a7e14b87e4853b0b7414e5063a0c62d3a5f8cbcd1eb62bea1acc35917e22c5a856d29f215a2afa717c3951c5d002e0d18357001554d65ef86bb179954ce261847299632df45d18cb1179950963619424aa631fc41d9552f9d7a1f92a96c379068554ae5ba8603177154a616e81e504cd549e16f9412aa4b1c3438c8b72aa474d3466752b197a22e745bb92b115e954860f086d8aa3f2ca46df8b5a9a7706ac69d551d8e461c94573551b84361c12a8cd22f17c948b6140922caa2f0d8455e55158c363e1a0d8c1b102ce05ac2da5513819e16daa88c61719bd543e30d9032a8db51b44da550d812e1fc4219550b85e2025aa84cb5f158a2d5c5a98ae5012e2c7aa83d2d5168d520630b9480aa0b025c25a87ed1b9d38e62f787171c71025e25a820306b603c404b8564a1b31ce486c550389a6532224fc6d90dae07b4034849eaa0308741c28ed91ba9445e88b8a32a9ff2cfc59e91ed163a41bc56154c1a9822d5286cc7b321b153f61c98a22a9f7031c0d854f98a8e1622a7bc7bf099a1bfaa7ac2e30fc9457e174915ea8e351c44004ce199c20042a79c80f236153c679194cca9df25742e154ed96ce0fec59a54eb8f6e53a6a7287e2a9cf15ac2b786fea9cb0adc1598700a9c72e9458d8b371af22b72a70cbc915ae2bdc9f78b78a997532c5c652fba5f63502a22cb93288a2e92a6fcb790f2e2ddaa6ecf0d179d536e37e87e4a9b32e44a6bcbc10bc62e8aa6ac03b007a1c0aa69cdd900d553464f68acea99f2c3c1748b2aa99b2e4c5bf8b1b15fa2b749f78bcea83350645de54cb8f2e2e2a794cf2917854ebe35d93aea9931c0c69f86fea98f1c042b687029c531d5c1cd8e28a98b12d450d5381a7022dd2a61c5e518fd53065ab8b1f158a4f362c5906e996732cc5b993cd17894cce5af8ae516062d849998b1ea97f0acc3f153dd863601ac0b3845aa5af011c13351f397c24b5c58d49ed85d227b27c3c39b1c6138f6409802c8d270b643f142219f0e2de2016c02d044236dc8ea4221902e00b440d943523aa))) (q (ReplayFast.packedGroup 6 0x2df42418bcca2ab03840b788268217042c0f18ee8a06b1ed43f04ddf8896377a085c10b0e722a2c39494852069334e71f8e6082171ce421a810b15161ffc81a8cd30c2e4552669d10f09a6334c11394c6a2ab1ce421a8a8b206a1ffc08c810b1c021882669d4e519a540d681a9566a18f559c3da954e82171ce4a6a8987218e042c0078d3f29d1042e39c8987086a51a4646808505c6042c7b4952ea18f1ce438187390992261c21a9469191a3af4a5346fd95760492085c10b0dfa089c8b381970fad23ce3a988f28433396c6538087123501e610c8078a13f2ca433d8b269bb7176c2eb81951bb540fe701891a9fc32ca47d6c84b163d38a63068e289ecb4a740354e5b8c1a396a781c60d290231f4401950f0e9a1d041c883851c53344c7148e5b9fc224fa714c60d1bb6380e0438195194e43ea6edc91b022216d400b8d3b8cd21282689c5b7229602ac00b8c89927e4b042ed4c7181e217bc7fc4c6b8c36544a625c34b1a2d274e2d380c127ea2b7246dd09717691ef659b8bd9040601f2352c9330d3f12f484b457783d601aa29fd461166d0f064058be1101e2d442cc859b0fe21fb4488897d157229c451286d30ef21dec3b98be70ffe1d4c57e81d30396007458d8e811a0232f45b48f2107820eca285c4af0966302227ecc4b171d136e5c38ba90c862eda25fce1717662f043218b908917526c5b885ff159d113e1a982e90e46359a1edc6c909bd0b5e0c28894801735e42f78903001509e63a08800842709e41098bdb05ab20448d84279842608be4058bda842f1d04a8042138b76085c4988213118d085e35d83870b2619dc2dd8a1914ca2ab44ae82171d064efc08c8e850bc2084c5bc8709171a253c84b864309061de4029892317a64b4c1ed86310c661d045a585190ef62bdc0e58e80842f1d7c3658cce842718a42f0861d0c362de45c684830c8645ca081cd130b4d03fe0ca847081fb0dc45fe8413189102665c78c4b08961692030c043072a086c170917b02ea267c0d580610536116a030c04300760b841ca917b02ea085c030806b03e602646dc848f1d2502661ca80cb2afd0186034858503e61264a6d850a80770e5402180990a7e03fc3a1821b213e040c035806105c245ec0ba80fd133e06ac09a80cd0076130c6dc40fd8b0a274a030c0fd0c320184081809901fe010c1ca87430436084c066957f001e460470184c722aa08bc13282d507a609e416b8771199d0b5e02180ff0e860e5410d8213019a55fc007918100c21ef216ac3950426033418d422f889e0c6a109c0610a7e040c03580ff072a010c3a1909f0426126424590228427018407f839500861d0c84f8c6b204614fc081806b008603fc3a1917080c314fc081806b01fe0e540218743213e03f416b84bf2b2a033403084c30916142a081c0ff0e861a9207fc0fd01fe040c1ca8c7102660f841ca831904b2116a0f2c8db0025040e07f82d707c214fc07e86190c3a0e5402181e505b60b540359595019a04cc0818061045e13ec20c845483cb03fc1f08395063614fc0ba81e500d6076c1ca804304ca03fc1f080fd019a04cc6dc958b042608ba25fc3e10a0213e481f831b08e6033403042d787c214fc07e86190eaa20344138c010a8e19ba117c48b002612fcacd40ff81fa187404c80ff09fa13e48c682e1239622e416b81308427092c109822e81ff03f42bb81330a7e136c07f80890c3a565cace813102ea0c5c69445778a7e136c07f808901fa187404c83951c06565cace81310aee111418d453f81320e5406b81ad1c05136e04c8043072a06ac09a808501fa1874acb959d02ea04c418b8213882634ea098c3950086557c13240ff81fa18741ca804301fe0334007916105aa565c1328d3f1bb6463207fc0fd0c3a565c0218395042603f430e918d00770e54021952900d60e5402182e10b0a42bc285848b007503f604c8395008604ec07f8e2f019a06ac07e853f0d3e084c644813109b604c434f80991c5e06ac02183950276036c3a191630436004c7b244db89b60ac428694990a8a54a4035413181fa136c04c8e2f00860e5409d80cd0d3e06ac109803d0986004c6a282d5066e099418b88b7026132262ee84c124ad1a960f282db02e91a7e70280fd0132010c1ca813b019a565c8c6839500860b842c1826502ea143c0df84bf007514fe07e80430a7e136c72d453f813238bc0d58043072a04ec066847104264c6404c8e2f035614fa109c1db0426004229fc5db08e31a7c40986a481fb010c1ca80990276033406d80ff020601841f08e2f035603f425f801305aa11c485782bf13b511c604c8043072a04ec06680db01fe040c0308e2f035612fc00982d508e2105c45b8e2909f705b45f18c9f177d11c604c8e2f00860e5409d80cd01b603fc0818061035612fc00982d507c204c207ec043072a026409d80cd01b603fc081806107c203f403581e5264e0b6c8f881750e864aea07ec48b0a1a14243aa903f08e50266ac980fd22920404083810501fe13ec08180390982431cac995a101321d5c8f280fd229203fc27d8101020600e42608809020a041c02186a3011215841178509264e122c03544278d32175a07fc39501ae06b470f40fd8132564c1ca804301fa03fc213847101ae049c27d83e1020649b495281e504b201ac228848b226212fc64444fb8132) (q (ReplayFast.packedGroup 6 0x373a4dac99f002600440078037134600f46468a7e93471d4c62c403d85f6269c0088013136a316c40d892b19e2278c4e08687007a296c9a4403d938226840088013001e26f42c6850d135e0ba4273803d09063fec32193b9138a1aec4b689a31e9f1ce477349e399e226840088013001e269c62d89bd136a206c495858d1eb20bec01b89e31e9e25a49f78979073218540714f4f8022004c52d4cf1936a269c62d881b12560044009800f137a14344d78fa91ff61a8c4bc864312b6270430892569907080c1a782e901e25414632cd5300f9316e7fd90f7134239fc4bc800f0022004c49d89c11eb214344d784e7007a1a047c7896d0e7240da4dac50d135e269c27380110026003c4b18403136a24ec73f89c112f235e4078890b11a2422448f880d18b526d60088013001e26f44b1850d135e3d641a782e905f600f463290c70e723b9c4b4880103a60e644bc89b51aba3d3c47b4c658022004c00789bd0a1a26bc4d384031eb20d3c17482fb12da38f4101892b065e16344828e770d724d243a287ff0db23f8cac0450d80260044007850d070251f262dcffb107a3fc2286c00f0022004c286893b1382278c4cf8c6d14fe139c7fd94a91022204c86c800d21ee268c495896d13421b042c98c218cee438249dc60d1275296e3a2849e936b3d6453f89790022004c00789bd0182139c01e899f218e316c4b489a119061fc4a1e450d8022004c00789bd2952278c4cf8c6d14fe26d4286897906c6139c0098011001e204c86c8815001a24ac4b689630b1a360c1df89ad19e223dc46586c11016268a286c38725e5139e52d8c212a2625e4742951312f2319490f800f0022004c2f08a5b184224ec4e0850d135e408c4da9279134e436487b87ff2066231c4b689a10e8a3d6453f8203096a25a464381d30d7226244c8897d11ce1b4c2739184a047544c4bc8c65243e003c00880130bc2296c49d89c11f52408c4d05279a4f226d2a89c00f0022004c2f0893b138217bc7fd52f380260044007947c98cb31944d085e100260044007893b1382408e2f58ffa98cb1f3452d8c21002600440078e99204620244d388471ff530860088013001e26f461089c10bc63fea610ca5b0bc2004c008800f10063fec61085fb003625e442e83991369308652d8ffb0bee36dc4d04a5b9eae0044009800f007a278c52d89a125e617f430489bd187a25e252dcf570022004c007803d13c63fec52d85f918ca26f2286c5e10022004c007803d006e1c24a89896d18423d5c38687190a19544e007899f0022004c01e87090e0514369a489a10a1a126c4de85f91ff554061c88d16a9f716dc2a48daea9d32e4c32b8beca81b1f8ca0687e0a9b704140808ce1007153562ea81952991335664a8cd5108e2f3a66ac87529aa33544238adca9ab3c3c4238b7e99ab17ec321858d19aa120c2bd85a312aa24e4775884715f900ae68b831306f600aaa50c3931aea3aec0c494faa25b3a5485fd0bf0e05392678c8f33020a44b20eecbfd099e087439b94c722b63924a6a8dd103ba5282a5acb37174a2e4c56e8b6916a217a4a3054ad870a38c2a4cca9910262ae2a4bc6810cee2cdc4098b26a90b36bc2db849d0ce550be4238b368d4b1a9471c54179d2a133c7b487331b0e06fc126849ea81b161c03482e2a7a30194339535198e22b42993c26f07614c665f6867b17654b4e3b18630a5772d6c5948acf1a462d0a189c31323030dec68b40ab946602ac88b431389c20c4a6dec81b097d0c4e3208739191a36f418991811026345c3ff90f706960e4c63e85e11f9e4aec5ad8b29159e2e9c5b88b970b264b4c4b2890d1a4620545a152d39b9e12a462152bb8bc2204c41487f50c8e36ac5938acd16b22bb45ca803f034603c409188ad1822348c6e14fcf95b62bec5e08b67166a2ecc5be8ba3034631c401f80f11f9d46063208dbd0626460294ec46d206d0c4e39c8c8d1a2e209c1f3831313ee529c2a285b89b7b1ce46468dbd253a460440692bb0c864b065da884b16b14aee5aa884b172536f66de929d9026202425f5035aada2d0a6dec10b176e2e145948aef153a282439c87cd206a46042dd9497101a31bc407880b159e2e9c2f0861119ae2d0c5dd858d0c96193c606803f0e4e0bc435d88cf0ef61e6402b8467929a1542015d035230231bc30885e11a2e0d2c085880f101a1ce4a4b85bb191a119c0158aef159e2ca45c28bb7174e335c5a18c0d0b1a00fc39382f122f64ee44aa86bb12722eec78b84ec88cf2b145ae8b1f15ca2d545ac8b3916a6163417884831b7a4ee477386bb16c100aea1793ab0346212c5388ab915fa2f3c5da8cd116fe4e542c6803f0b46253c4aa8959124630cc49c88b51dd613b4092819f0d5615e425480b70c623b9c2338be1003a00aa6dec4a909922d4c01f8727090636f28bdcb85181a122c2d150358e72323481a880f25f940d60858739191a45ec81a94fd231e46044068d171cc60d2c936903b172e4a5e5ad8b2928c22d0a81dd26d1c7e505c8c79297163e2da45ab957505e23b9c254903aa52f398ca08946110962cda936cadd159e212c56251818e72323497e517ba86a112a887cb970b162e1281ac73902321ce49e84f238d763f0a790cf231026112a6efc4d3221e40d2225cddf08962e0271fcf211c7e4a5a8b8cba91766459e3bb8baca2c3) (ReplayFast.packedGroup 6 0x1ffca349581056e0b8a4cec0d706f20c6a3c8c99d0f210346068807ea31713cc8c555058dae20041ce8eff225a127c2669238a9f307dc6dc531386ce048c090819d2625531e2b78470a9631d1454554a98aee0c62a3ecd5318e151c63a09490a8db425c5c25463924a245aa26c56b032a060a978d2f117d55116ab488cea28f0e0c8a34e9f80323a7a064c36b06a22fac7788b36813b048c092809d019136e6a63953f0e051be600c80151b721be436c54418da630cc4db859d18fe1fec5f58e3d176a190c5e1543d9786167471e8bb50c862da45ec8ba51cc650f45e789c5277e2dfaa1ec38710ba3bf45f34ce1978620345da86770b7616744058be119c22dfc7108afd28762f643609097096a1c744b091db131a3d542b28b36a8771ccca388c8099c320345da86770bc6190c2dd859d0e9651bc646892d19c22c6aa18c189030e0d22a16c2f1200e39829eecba7107a2ed29d2c5930b1a2e8c63e8b90a73b122c6db918ea7370df41e1538981b205c42da53618c360e4c06d813aa693186c7514fcd8f9a49ca703c6431769002e3ab800b19322e4a005c75728ca2c6c5e18e07070a0e6c1cb87ff166e2b745b4861101822e9400580f11c7e3f3440d8e62a5e70bc49f04c938b76476c2e3928119254b666af8046a51b2de46a18bc8856353e4158527996ae2c0c58f901f1589495e5bc885d16a548dea268b5ca34b1b045dd506fa34a2d62612cb0d172e2b3c6818c2520dd487e34d8182a34b21745d7519b96b2456e4258ba681a7034c03f514b85d252c2878c9f3062943665ec8b69166e2bf46e08b50a18f0dec722808503264e6a28fc6150ffa183454387331c7a462450b939d1c8a01fc0f586d50ba611cc29290c7082a147a863cff522061162292c0c7035d147e20691310822149428f9111103a27dc9ee50758b1a17fc83585a30cb602fc05b90749d8b205c05c87708d871b0c76250578832105c0c1503b8bb653542eb50378db21b5c0f5849d00d5408e56e879715a91806300928c9fe31cd47f1d4e729913e3e5b8867b16fd3e165e78bb70cf62ea27b2c2592b3d1f2638094c70f9136b6598835f15ad189e2ef85d90992189a040c1971b5901fe03f808081070e2472b90ff1ec90206041808103053d669ca91a49eaf1eb43f14dc58f5a363639e8de29b1303042ff81d3069e0ba46ae88eb0d6134d61cc8f84805b1f640164d09869e21fa016cb3717b216ec56e802d1726332463e90f70a4e3404401874516fe2bf458d8d1306962f3c01f820308ea074c002402d966e0bc45ec8bc30b3a17ec0168bb50b1a190c6848b1b1b6e27c45bf93e1179d3426321858d0bf60bc41a894791b061b0473e8bec99e31ce49fe4ce19e422e94a228c2528851ede3db87b5030531ee3438bb28d233d9c3488c0698b7131c7234c3b889620a471f8db10fea463c731888128224eac62d8fe127da007c63d8a4115122d7c5ad86b9187531ee4148d8d2861316e4148e6308961ce468b834b207649b45ad8d8d165131662fa8d8898932cfc1788b2497fb0de475d4a7fa392211640488448203261c2eb85d902020414670914294b71ecc7994a0189aa329c00b914a93c72d5c2c9956a938306fc11349bd8e7628024dac0e71b8926be18b8826801333148ae8549001114366cf8c370a1926b65b4881316b107768ad81dd043a2ff46248193068926ae018803300fa28e24d3c38b23351bae1ca86ea93431d3c5fc499f8b264e924bcc58d0d0e34224b6c68725b125a6396840912720b3463d84ec92c72de456b8e0515ed24ee2118182923f0bec1df8309123e50b4977492b85f62d745aa81d30b160a4c9b0491fa7122e1a445d43b171922065cc8b5d28c62d1241dc483158d05761bd831a80c70c34184815d0522018a286c35d04062a5a196c7ef05da0bbc4358da3112a1eac37742a393623044101835d136e263438d86ef0fde0ccc19781810d861bcc7cf84bd08120cb407880f31c9e218c44082a289cf00344d544338d7234d20c1c00d1eae3fec0c18843134d0fce321858d18f1046e170873d0235060e0068f57101220ea00dc8df13125102009c14703360fcc34480ef246e060a008c2eb0b26052407580b51fd6222c47f400f85d643c2006c0110026003c006801b1ff6214c4d688471012269a01bd50d0fda10ca006c00d00260044007803720ad003600694a8807b3afc9dc4037a8da003628689af09ce0044009800f006e267c4d1803d10264364495896d001a323453f82e9123e270463e8809137a3fc42c6864d1b6e26849f0849f2691247e01e800d191a29fc409892b0a1a26bc0088013001e247c4d090f71f523fec4de89790c8619dc80f491f807a00346468a7f0a1a26bc86c896d133e004c008800f006e268c7ac8c8327fa25e2006c99f00260044007803713463d6428689af007a43644b68203102624ac38487510e8a26844b4800d138212d4643898f11a2425c7fd400d807a43644b680130022003c3a289690d721d444d087090a1a26bc409892b09ce202449d8ff1137a16343268483277231fc00682f1038e29fc6f48962807b267c0098011001e00dc4d18f590a1a26bc01e8a7f071a345c4da87510e8a26844b4891f138221d449d9116923f25b435c87090406269c27380130022003c25a8c87131e2344814891f1c7a39fc4bc80970fe2)))) (q (q (ReplayFast.packedGroup 6 0x36ae20185e1137e3dcc0788593120a242c4838bad174e36ac5768a51153232a445989c9007e1dec6858123105e06747474ee19016203c40490d1179e2e945f08b5115ba2cdc2c9954483731ffc000861b0c2e18342f0880106965434405880f101a20240dc90d116362f3c5d28be116a2562c5b48afd0b261aec7f941b99cc638240dc93b09c1350442c9919a837356749db940128220bac73b88cb1b52237c4ae88f70952564c9d68cf72a0e1c0c37f81f70f2642441fa8ac515ca00fc7db40018ffe1784400880b101e2034404950d00020e4c1cc86150c3a0e1c9fa8e632766112c9d58dff276e567471f90732802504473b81b9120a32cc999884b2ac537fe405880921a22f0c32193ae837356748488dff220900063ff85e110020d2c405880f101a2024a86800103720dec270838d2756274e01588e11c122d144e98b2a9c1300ac4708e3f1c122dfc5a88add272a2cdc57e8bd91d6b00fc2c74e099fc24edc4e9c58d1aa238fca1682f12192190c84f48e199662ed45d48b6f15da2b345a08b83164e44945d541b98ffe00042f088011016203c40688092a1a274ca4781b90fe23c8c4708ba9174e2dbc5768acd00462e0a470c34b0fea1fc400f87ed0b1a2a445248b85170e2e2c5748b3d16d62b24977867b27521c9c01f83812afa16f4704882f139225fc47088fb0ef61b4c1228d0b090207ec0c288889c131fc43c9937f17121c0437f81f709520cbc894890883730d2c75a838120e655f4a7f81b90b7a2e145c38b8b167a19ec35d9091285a1e4c9bf81f71c1106e6a7f81b9157e2b4455e8ad5159e2b1c41d81d30d76190c3938c7e837306e420193df176e2c3c5e384db1f0a4014a3c894f04e6248c770882ea7bf567caba8b0d1e764f7c582559f95ea2bbc57386bb27bf190c9ef55759b12074c1f98b70a9ff2ea45b78aed16162b346c48b829d6b4ec4ace93a91d6a2e9c5b78aed16162b34ac68022a96b212c5c24eb59d6a2bbc5b88acf27de2c3275ac39d0646561c75a86430e4e120c63f8e6f83a650024e9c7ff0bc230fc778907313a64ec47378ac9159a2b54567883b0b1a1aec9fdc643277139be7379035a75616348cd4f23961616345834e6fa76250048398e6f16b62d845aa8b591e464012737d0732b3a232c47b884b2929274e58d8b5123b62da41df89d2987730cc6284a6b9ee603c4482890b09be234435d9089175106e65808b3d168a2b8c0dc8b3a923f2b0c5658ad5158e2b4c17893fa80031ffc400834b1016203c40688092a1a18442258e6300020dec1c68e3f296a55d4425903480031ffc30885e110020d2c405880f101a2024a86891f0002434458d8bcf1786562c56e8afd2b3e2e4a48fc7ff0c22178461f8ef118750006731844b0696247c1c090732b4a233c65688d129fe568c0008b0917022e545cb90051595000683988cf1166000446588f709be271c4688cad1256171c7d98a6b2b4e2afc5648ac1157a29d45678eb91dea1a0c2018e6f110a275c41755a7937e2bfc59490051645568e5db8b0f170e568c5cc55a588963c2479d892b0d762edc5c395a396562b4426d901e92572cbc5a48af52a522b5248fd3b32b3a24ac41495a32802112c1758293123d568e4258b4292572c0c5728b5716720bac49555a1810e02143e5559f83a60fcaa47d50d1012523a75ac84b1d69567635d92c6ab372b8c1758adeab2f2b1458193ef16a9565657187271675564e9d6872718ef561c57740b1816201fa4e9cb1b17264e54a2c8c7713a5538e7f08b369d3f23343f988cf285a272448688d103ee538c9ac8e9f2b064ad2a62cb01167e2d145a38b4316822cec33b94c4aaff2cb45948b25164212d4a4b8da89cdb2c245868e6d1606518455f5575aaea2ce279dcf3b161d30ee2258e632afe30eca5a5291965a4a44594558f9aa2424497c93b909064e02ac6c2eb167a4fbc561558b96a20bac58d4109821200e2761cec31635561e4258ae4a78b2f0c9e28b92aafb2bfc5958ae116523c1c590802316454ebe57e8bcf17262f8466893aea3b755f45c9509f9aa238fc46787f3195a24348bd90d908de561c33d909f23b62eaaac3cd510fe6243486c88cd139238fc41793ab27be292aac1c4031f4d55b65cd8687175554363a287ff0bc255b43a286d9052e071c36b8475101a202c404880f2a1a20041a5825703da0adc00c83810732113483988270c8216ac66d86110a02398c22595832b124ee4ac38b130d822c42ac4cb3d17022c8c8fe89beab0f31e46128b28ab072b2456a8ad30d824ee2ab6c7452ad955fe58d8abf16062c2c5808b0915fe1a1ca30556dab021ffaa5fc2c1297d0adeac082b70db1303e308873f0992303c2b7903aaa9f2bdc577884710a6553aa3dc08528f537663a38dd8999b0d0c66681870a4955ae16c841708b155a657a877715e1429e1f190a6a2fb0b648be555f95de213c421954f95f6202457e55478d8a137c0dd86f0907720ec5644a0f9fea283c63650bfa17e1bfa969c94925a554be4928998aa5303c41ad8d471aa63a827afc0d71ebd476e6168aeca2ab0c5c8aa4f6595c62b9457686772a8d38d673191da8df303c4638835b040638d2280c7451dd23a4c637850109ea56043f087031eca0a5c37c81ec85c7019433742b7856e0a5c1714c37986e30b2a89c4a92695543620d89f10e8a) (q (ReplayFast.packedGroup 6 0x2b32248c06900ca19bc99743f59ce645543c143c199a60f0465183f51ce60f8483843f5901a0f044048cd319461834731868f0bc2202c1c08e85101e00043a887390ea61c24a86849117322db45758b9b15962e74584803f270a0d9c0e983f508260d040fb88e324010fd61e08cd307023a1400087390ea60fd42b68665104e21c408f90a68adb19a441385b91416005431e44918b2616542cb8ba916de2bb45028b0b159a294454c8b411756074c7ff43f599a60f04742838128f6060c40688091946183434e8e630d1e1784405880f0fe21fb400087510e721d4c384950d08ea16ac7ce8827077a0f9433281af0a6212442a284d70ae21e4c3ee845907de20bc4e489c712fe24dc4c589110dce2a948ec86d30ce20a3c1d983b1036e0fd42c98b6f06522eaa1facb95149a166474043c199a636ec306950d00021d4c39c87511d0a32f4689880f1006396c2b685d70cea202c08780e7069620243f887ed101a1c243518e090a9a2804250845d078250049db83f516ba27d45448e8915ca2d4c5af8b5b03a600fc3028d6b115e4c4a1fac7f10fda212c1fa8aef176e2ee45dd81d30f3e4b7a1e0d50d00021d446698dbb0c1a32f474287391a26200c72d80e708ea0d2c404880d0ea61c241e04a01811201a4967456d94023f04044856d0abe46f2704cdbb00021ce43a88cd31d0a183465e8d131cb6039c23a88030696202440687530e12543470483c196fe2f3c5da8b6915fa2b741e08bc30c0a068c01f88af02453826a00926d252e212c5ae8ae516a638245af529795de2dc45db8bb91c13074c01f80049b7720344048e090d1d334e00087510ea60124a868cd31b76466e8709129a0c21392870c87509c936ee00087510e72543438487530fda203c669880d1f5a438440588090c1a200c1a58ddb0952538c9e18e3f0fe21fb48948ae7270236ea894ce3f0fe21fb489290d9185a561cab15125921226342b28d7d2b0e498a6edc5d70bb6376c0ca9105923616da870cb57164a2bac5cd8b3f1b8224244c68d5b1012202c9c24cd3901a00043a887390ea639fc6698fad1fc22c2484fc38d1a020f8418d90718b5a209a7f0ce7f00021d4439c950d0c1a34047144fad8fe21fb42c98b6f15da2b3459380971755334e73f88091016203400087510e72543417d8e290d1e334c7b9cb250b262c9a669c7f1101a00043a887390ea61c246698f7316da2bac5cd8b9d1596074c1a7803f0406238c6cf4f738b262dbc5768acd19062eaa347cba50b262ed2234c0010e72202417484e50ea21d4c384950d08d2202c4078d511eca24144ae89891cfe3b743478b7f174a2f6485d8bc28d1f0ba448f840306a23dcc4fd446985d220240008739101e3eb4747880d0ea21d4c384950d0d1e202c7b2895d08d2234a347d1d30b7a1a3c5bf8ba514d62f62347c403298916f62de8b9288d3474c174893512ba2a94a9e8f0720fe0d3c61689fb065e0cc45088b7517b21a0c34785c303fe07ec07984689f5b0004482873905d254344058f659aa2137a783cae715d633dc5794e8faa1a2c3ca678b2b19a620245e74cd3aa1a000439c8bc50ea62bc41a7820319a60cbc201880f1689334ea8680010e121ce45e2875315e224244c68d9f10162f1a272d50d10124ecc0008739101213945af8bd900021ce49dd44e580021d4c40484e528023a3c5728b1f04060d3c669880f16713a3e40484e52802538c000875320ca1ce44048e8f101e4362747c2e907f630b400087531e0d1396404940100021c243a987390ea220247478f6512122634204890512fa1ae45728b1f040615940e9834f09ca09127b2c9051952000438487530e721d444048e8f1eca2b84503880f16393d9640480010ea61c247708f0995fa3c1e4258aee9dc324244c68409120a25f435c82030aca074c8c284e589ca3d6a747cb0515ce2d4c5908b7516fe4c1c74b4dab90163542535c5e50d7243824f1cb1b179e2d445b48afd001e2f62440cb99167e2c245ab8aeb001e2e6a0dccb87167a2ba45c48b07001e2d52000d50d10122034407880b10021ffc1a585e10002183430d8e63037230fc77884e11dc23f8471f90731cc608344408ac513c62d62440d41120e64b1c4258acf1686382453541b9901a20243ff80010c1a398c30d85e11002203c0dc837b071a2204a0885931b564a5c5674dab8b2614fc6d58f648a7f2d4456e853f16d136ae7d693b50b2654a49364881a5822e9a106cb991102164c5d441b9901a20243ff80010c1a398c30d85e11002203ca8681b907023b84747820d15e22d145cc8b2b15a236ac5d44e8f95be2c2c5848aff16022afc6d5c5932a510836a86880f10161ffc2f080010c1a186c40688091cc620040dc83811dc208343f68f090d7624aa106d50d0ffe1784000860d0c3620344048e63100206e41c08ee1101e41cc21786170696202c3e687f51b562b847838b2f14722c945908b1d164e074c393803f0b263a3cabf8da911be257410684b1049240642028ff38ef64bb26d5d0731b5641c459f8b4316822b0caca8e8f1d3f25746384daba0e6398c2018dab15962db45758727007e074c7478905041a27ea747c97d19521b4c1868475016616e443886692a4d083646f89c7048a08344174dab880641cc2f0801f1cc636ac5668abd15aa2b1c2c995510e4e3a7c25490bf123d) (ReplayFast.packedGroup 6 0x4ab423492b12b062c42054c80900021ce401c82350b3a0a4440687510ea61c24a86880f071a202c1f08d51104e0c6c32083191a0202cc2f085a50922253c0f78c531196005476e911905e21f649484039846a167440680010ea654346518381092200e405483e11ce60c640638133250a0382054c80b101e08d465185e110121674148880d00021d4439c87532a1a04b46ff81b5015104b601c80010e725434405880f046a328c2f0838110120a4440687510ea61c242dd8f1d085607dc1a09431088a047c41340a98072000439c950d101635444078235194617841c088090b3a0a4440687510ea61c2473186211bfe07140968343068a0fbc22281f7212220bc41384db2656272432087831fda254c6a18bc48073000439c950d101635444078235194617841c088090b3a0a4440687510ea61c248be81350cca0f8441280390fb213947318dff0b0202a40fb82290032128c2a58513036a071426d827d161e2d1417592f889b72dd459d8b050dde39dc4c4427d8f06190c6a18e690c6107165b88ba726522ee44cf8b96836b398c6a8859d2702141498a8a0b0f0639dc321895d2a7902a61a08345088635fc49b4039901a167411a849100021d4ca86813507c207d43328531101e202c1c0917d04fa1ce46a88ca30bc2202421782910ea21c243e6881f0fea1884a6685bb231210ac0fb803306820d140e2913f07de039c2e885d30072060c415845d223a136c3c985690faa424423a84df11961fcc49a897b1fae1b9c36986a710c219c40da828f0152273a215c4d70b3a53346a8842b09b61f5426f89890dde34ac9c085051e222bd40118bba8fab1674acd93290c86274a215cd510b3a282c377898912623d948bd85a3107610aa26bcbc511c62dd209ac001046a0e048be8ca30b3a20343a887390ea6209c22a845b08261f7c3ee8183026a05bc337854309ae18848c480e089af08d41c08ca31012203400087510e721d4c3ec812b0d3a39142b8801909ad04d611a838108aa0fbc00088270c82202c4078ca30bc220242ce8291101a1d443a980490e725434739882b0fb204d47318dff01ce563c50587d4905735442ce94cd1056282e6a893810a0a4c54525848327e528061a18341140238da502c1130582280600a8228905720ac7c28a01119e4ee4656883b18192806acd93290cf6274e5b7958d161520ae848882f265227244e389530b4620ac41dc59d090620ec5b79005160924de2f080e7025a11641f790910fab20bc81e932a89cb371c0c14235901208d2215cb0f05d62d121e0c3f1285908d60008751046a50cc5a94235901a08d45ac880d22b62ed211ac59d046a1394241880f0522000439c87530e1254341e087d5126e0dec65e8a17231217840e39117037e31b47fa810f0856202c6a88c7f0da6190c4c1921b159e2bbc3cc85731dd524de4078e3f07821674272848300021ce43a9939d126e2da457e8bd916a22b7459b8a731d6924de2ce83c1273a1394241880f00021ce43a98709126e2b9458f8b5f16724e1c5624937846a203c406859d07824e7400087510ea65434539880b13a51f561e0823509ca203c14880010ea21ce43a987090faa281449b8a00940b167400087510c4232f23eac59d174a2bf45ec8add0faa362c35c837b126a285c4be93e8878308d4272880f0522203400087510e721c2443a83c11402398c49b8ba5166e2f645a882f114d524de2ce91d3109624da500cb1f16be2da45ab8b3905e21ae434392c48783000439c823510ea1394148880d0e1232f42f08e63287a24dc321884b07822d5a49bcbb9172e1ae425a896d1183202c5dd44e5aa1a4eca11ac59d052200043a887532a1a139411a8f1d299a4ec427282351e3a0a4400087390ea62304471cb1115e64fbc56948c1aa1a00043a882910ea6167427282351e3a533463b82910b3a139411a8f1d2b2e50049f7800f101e2b0a11ac59d0522203400087510e721d4c384950d0f0608d458d8bcf16d22bf45ec9245272a074c1b086b928811e0e5d48b9515da2eac585848303a63d6c4bd8ba71cc612f485d4235901e08d21e0c9c5278108d6000873905221d4c384950d11021a1c9d993bd0bca33dc4b0898d127225744be84b509061ae45358c8709da314411a959a8523203400087510e721d4c384950d0fe20f04225880923b6165431e878311c60a44460858d164e080c49b87d910ea2d6479183551dc2411249bc8c10b1a0a440008751101a0f043c188090e721d4ca86856d101e17fc47048c1800220341e0950d0c7a20243a9893716aa23040e392ef13eb0e341f08318926f52d48ed48c1878200043a98739101a238c148815f16461d443c18595089620243f687090fb215b41ad803f048a23746298d5b10164dfa148c80d078220248ed9035101a0f042258f1d0ada00043a985950ea21e0c39c88e32a1a18f43f887090fea328c1c085e123120fd47918367003e074c49b8a9117062e142cc89f5101a0f045c18a49152200043a985952a1a18f40e983670e72238c3a887830fe21fb438487cd103e25f465486d306120c342408291017a203c59e87f10fda1e3c444818503fa23024fac367007e22bc46f8935048a10c40fb931b262524de3f8858d00462e9a471cbab0b1a2e223c1cb6f0b1a2daa31ecba90b1a2e1a2cacaed0b1a2ba22b6cac90b1a))) (q (q (ReplayFast.packedGroup 6 0x2c5457b8bdb260e221e4048be691031dd45d6486180022ef241dc85518de2ef2415cadd19562bf4a6683670e6624b436c81c709451f7e4078b4a89472f0c5c98bb515ba128c59b47d595de4fbc5db4783907a2bba2decadb172216f45be46e7975e2de456b8b15169617fc6c1419f833e193c61388ae8cbb19745629517157d197632e836706c62b9232ecb0306da2b7a2decb1915f64fbc5e6456996aa2b145a985ff09b5141656d8bc110ca2e420dcc1b91775136e5aa8ac5160645145ac44d796522bbc5dd89ef1779128e17483f2837306e45c5446f9c0e2e4a234c00124e510ae802858d1f850fd69fc93ed16050a465d78ad707e62c5213ec74d292219741c892d883732b545d69005162504d65698bab1772400c58840e19c4202a6000880924e500e628b90e68023202c972400fa79200063e6950d00021c243a987390ea2203414880a9001e10bc65185e10022203c01c880b101239fc3068d511cc603845e28a5d16ea2bcc5698b9b168e2c445ec8bd103a600fc1b382eb046a39dcaa888d111be12c480c8249048a1dec15092ec81c32034054800f194600e430688091cc6000439c880f101654346a88e7f0022178421782910ea21d4c38480e1148a27e45b98ae7151a3a5c5b68b7f158e2c1459d9381266234141b382eb212223dc25c8eb91a163f42070c7391aa21c240dc813501c22b445cc8a4b1b4904d659f8b51026a2b0a0dccabf16124e0c6d240e18e721d443a987090f9a0bac11a88cb0f3223444bd8aa519ee3c1c3738acb174a074c0704039901e0044054800f1946178401c8291101a00043a887392a1a2e1c5b58b8317122c1c35c8b3d05d606e478e8b8518422e020dcc039101e2cf4008950d170e00043a992ef160e1ce45c48ae90ea22dac54889fd001e10bc14887090f9a2b24a4780e186ce00fc17586b91cee232c46f898912f623dc12482010da63ae468582d10902221a008c0a9001e0e04651880d00021d4ca868e73213e0f84698849120a231b485e812b07e9003e0548039002220240078cbd0c1a4eaa007c80900021ce49e1880f0152004478e880900720a4400087510e721d4c384950d03721834689847510164ecc6a8800f01c106d65618605168503867848ae4801f39bc0078b69163623b45a8400fa76e0384586800f16b50386369897b1096552a008c80f01c200440548039167a3a1456180010e722d1ca868b450d722cfc148880d0e1220244058e6316a204d698a8da4802300e40088809275500460708291101a000439c87532a1a04d40088ba915da2eac5ac800f16150046070813501523a14191829100021ce43a987092a1a22040da8a11178a29745798ad316be4b54588803f03a60d9c47e8901077e0bac20487f30022461454186bf1e620b2446b41b5901206d211ac2eb119d06d6a8680010ea61ce414880e1026a22040548e8513c606d42f585f3159d06d6814895d27621ae473b9400826b02a47428291101a000439c87530e1254341bd8cbd146e1784404880b141e398c6a881f727865044096c4b5201e33da070c0010ea22d4c4049432815304d407080010ea654343a88049233602a2070c13501c202a401c880d00021d443a987092a1a2e1c5b58b8315d22c8c5aa86b9025a2e04404887517262c1c77093e4826b03840548039101a00043a887532a1a1f6473f8b8716d62e0c5748b2317021ae4096c4b50aca263c468946c81c302a401c80010e722e2473f80e121c202a2070c03900021ce45c480a90ea21d4c024950d225102a607080010e7202a401c8b8910122f6484f93bc81c302a40708809213e538c05480e1213e000439c88091016203c3a887530e1204b42378ae716fe4fac5bb412d9012203c00087392a1a202c148880d0ea21d4c384812d1aa204d40da8ba516a2542c56e41b58406354448f835b036a12d459f81c5880650b20dacd510aca26244c78f6511a2373c624413595da2bac55e8ae315fa12d42f98687183504b600087392a1a03844058d511012203c3a887530e1218347f088031bb638fc1a584a9224a4364a049587040639849da40e1901e00e414880010ea654345c38ae916462b2459e815f0d720d6ca1688090b7902a640780390522203400087510e7254340548b11165a2e2471484692ada20245ec40a9a0e602a401c829100021d443a987090d7204b45b58ae915922c1c977815f06ce0382096c0a90d7241cc148880d00021d4439c87530e125434714812d16422c9c5928ac1096a17cc4648da9131a20243438d7c825b000439c87512a1a38a405486b920e60a443a9812d15ce2bac55e84b50be603c4a22412d80021ce43a8950d1c5202a435c90730522080c0968b6d160a2b1c078834f200e0cca096c0010ea21ce4a868e2901521ae4839812d157e025c584412d80021ce43a8950d1c5202a435c90730522203438481d308d20d3c0968acd15961a1c4048adc825b080c070c03f188102a601c80010ea21ce43a9950d161e2bc45b98bc5170e2cac5688e2919062e6201cc0a91012000439c8039046a1674148880d0ea21d4c384950d101e202c8398d5109be233c4c48cad1dba03843ec802d273a238426b92630c863a3c41d93b881c300043a980391012203c384880b0e7254346a8859d052202a483984df13123b744e3895d101a1d4473192b923a6) (ReplayFast.packedGroup 6 0x4f5c7958e7f006e49da795cf071d322cec7928ae3163a2c041a7803716962d1c1018ac319062cfc3068d131cb620440738b492aa601f201bcb1d1e4a2b8c7838b470e8a43dc3ff8c7d006e2cec30d8b3f1602320c56140379e0e1d145a38f2515c62c7463e8e99167e2cec08a8ac3006e323459c4f259e4a0e5c73c4f259bca3c1a73ccb39190b39e45a140fb8be612d42c9893512ba172464280ef01f539e642b885d1cf13c1e7838f119e222d42791c67122953c465a18847107a39e2784d07328f13c1e5a28f0916961dcc7834f0980022d3c5a287771e0f20445a44ee18cee271273cce79169d3b761cc8efd07322d1c5a58e7f167a38f45a088010fb251bc3848b3f167619dc975896110a626345a7880b2059201630d88049d6b2cec84b8b3e9d570b8420a88b91d360f440c3911a9d3710541be84528a7b14f42d140fd8e6e03f479e4e9781ce3fe2747c2ef01760c32744c7ed0fe2167a73cc001169539be24795329cd30bc44358867112a460c9934e5d8212053e0a780b09bab0df46ea4e3f8d7204b237ec6fd0b4938de5e0857b17c938a642e8aee92c700844b14e0b8e1e4e1a071c5d501c5382644b8fce833f02fc0cf49c38b3a270a00dc70b003502665f7809892db1b044b64c6b8e4e3b825b2c0192539289e9949494935300045b2484198d64632286c71b0a19107e8788a2682db39e45f7402baa0200aa0aac7f502d90356409884080ff035403f414f829e01fa086c10d00fd032e065807e819f033c03f40cd819a01fa00bc01702a9005600a8154822300540884113802a044a1bbcbfd020e29dc20a84230842107c72e88b7229e38244d48e0b04520ddc03f4e0b83c6202418c83eb1e49382626286130bb93426581885b1619324e5d98bc10cee2e8a635ce2125a129cea598b9094c701cc56b4943a9da2fb2245d49b09162e1246bd3931721230e5e08b6703462b6a44bca73158a2b941ad8b1e8e572d0c5948b5b159e51845cb457d8be651822accacf0cf62b3223fcbed169e2cd45d18afb2a522b6a0adc45b02b61152195d4e917850ca632b8864836b06d459d42b594c6098403f42af90a62d0a151d40301a20c6a109c5bb0cee34248da41a58e4a42a20adc2b5222103d61ae89b713620a8c4c68c11097a432c2b280f50fda1fbc2be8559055e2252039c11704261cac63583290bc218545cf889716f238f45d78bbd0cee2e345e98643138a2f247108af717a6503c2178b8d16f238f45d78643096a42544ae89311b9611fc23b890f12ea25844c689490cee22642c68aad14ca28647e986312a8e056c04f886310d6230c4a180730656146c0be817b028e1d7c5a58815192501ce0398575034a1ada44bcbbd24e236ec5f3432b929216347e986312a8e027c4358da31286225437987a30a350ca6704821317a61ffc74188032066231c3848b310732202c46b40a78fde179425a858d12ba26249758c850b920ca43788689014e0cac15688969c1339d496840e3820e0e1c02491892942038a635cc6b1c0f186c3ff4dff97a62de4483890f00fa425c0738e5b173d371e073807c98d731ac5f38e7f1b7720249684d8b896a164c6bdc6c1134a51aa635ce7f16c631ac58a8e851662186c1098829062a40cc3848bd315ee4c1c1174d0990262eba635c39318ed045606d83930092037408a887520c212748098e9b063904569b083930c3635ec0c38c6b22ba0452624c0db2375307e17486b9069e1c4476a4c1584060d3c3888fb68e571cac443c399110d08ae0df822a97ef051c60f49638c6618c40ad84611829221e30e88028e5748c4395486197ee38f2395c861173e1cac43a8b148e5721845cf949305f6084c9df8f050e56203c5f2486197ca2d8c26e821317a6045c2dd8c49162a21848ff8e0512c64efc8328b310406221c58a82e9208a24144d2822e9893187446348619d0a3c1417d82131c0a203c39542139a122f9c6dd8d8b070e40945e48c49173e21846e38213101a2eba6e3cd8b070e288c8128c4910c22f245bc8e85171a120c5cf85e523fe2c544078b4b05d6202c6bf4d8b9662362c68492729b1734245f38d8b1b7746ac5f24d8b873240945e48c491cfe47fc5c690f310062de42f08483177a203c4058b4b05e235fe5ed880d0d764fec5d74d099a1220245f24cd38e6639c46694d09a462207c1cc9025236d334e640943f0e663c1430d81192a0a3aac6dc4c778c36200a624cc771012312263bcc490c2a32048db4c498c2a39d49394c418032133c89645d5870e18547648bff1882298c2ea4c418c2a2ffc2688ec9032e51fa613d12f08261c0c7f1833f135117568a185d51ba110765c6841d15ae309c3a0874d17a638f45e486b9175e40142c68cad046a53cc5a5441da9262e346208baf0b1a190c30a8f8717924a344a78cad28e22f4c35c88cb046a0ba45a58b31219a2ffc764841d1ee9310630a8f8723d1309e4008be7072e49c2610c0db2055303e5dc8f2b17852a0e5678351165107ce0f9806928250fd61fa8ac115fe0d8c58f4a6b9652525c5924a378e821ffa508c61b141f0e6c80e4a0b981e14724fec80d28e6333a4f1d1e728e650da4e9c70104a21fa208fc45b08a6062408f49cf8fb211a249bc8472331247e7058b8c91db2c345db8b711a122ca2471c39b04f123865ce8ad528fa4d6246bc00116c6)) (q (ReplayFast.packedGroup 6 0x44543ec8d51196638f48b8844b0c9a196c5cc85e50465196e3bb81d30906530c5ce42339aa208cc4a78955097a30cc683841195364d12119d06b0b46164463a865b0186120c23b8bc714b22a845cc8a9b0efe222443586c9178a07f409641c394460ae41a58ccf2a6a2f3457d81c316324a241b491cd1f522df463b8727172245846288983186632b43ec8b91174647842f285a705fe23220e1cafb14460ae41a58ccf0386454c1ae91cd1f52045468b8b7d19662e4443a8ba30bca08ca11ec4110826060a11cd13117f9070e0e182b91446333c1a58bcd1422472a0e1cccf06960ae45118bcd142247344098415117245c4719834117fa039c5d181c304720224114833d1782494405980db1ff22e444ae8931138508e669f80ff106d070e88581c3030508ce5eb8b7d174612d45e69161047a32c4119823919fa527a11ec989131e25f43cc8f5b047a13b2508cfa91a2e2842511c2b90696333c9818bcd15f62d9c1b7835506c247348a98b191a2e1f0c508cbd716fa3a1471e8921972221d45d18c93097e27122b0c875173a3b845dd42b9944655a4a4e836d23be15848a98a23293a55a41b3908306e647341a58ccf125a328c68b87090ea217846a88ac31fea1f5c0fb80e700b20ae4828892128f60f4c50b87770c1a2f445ce8a1116ed016603483dd00b2293a490ca232ad252741b991cd199e0d9c2b09153125a1d445b9834b1a2e2f148418ac30fae039c7fa81f71aa2328c2f0870905724144a3d83d3142e1834500892117312b8e2c99010958710442098183081a105468b8ac31945288e2b091530696333c57d8adb06ce0db41b98b1916ce473468b8cbd144610548988413081a2b0e5278ac31a6241748f88a17088616042d685af23ba152a561c1ef20a231b4089860d1c7a2072527c3dd05be14946944a2395b62bec1b68b67199e0d9c58c834b14460f746114a238ac2454c57d8adb06e647341b38b190fae039c7fa81f7199e0db45b38a8b0ea22df465e85e10e120d2c68b8bd72a6a0ae4828947b07a640043068ba314232804490c4b51a6640442c991708ac3158457d835b15b51586ab4835b29390ae62b09569293a0d6c1b98e53057247322b0cafb15b60dcc1ad91cd22a60ae67fa90511a61070e66787b30386448c33a8bcd17be1dec3bc8815169e54d45108ab514da204c8b8808718b60ae434c856125ba4b6c39e873917822e8c796807520a22bec8e6859313d6454c4908a1105ee0bac58c92bd1172039c9528ff908ba42dc4ae8e811892252425f86329423164c0d288cf0696234474b834293d70bc41ae81a48387333c40a8b4f07de105420c841726a6454c17881c305731ecc3f0855f0dfd070e66787b318b62df45e68bdf102645c4384873d0e722bec8e681c30c062f020e1c35d034a1fec2c989b11746304434c8331031b039c45540af8f661cc477490b5297e270200bd5650dad00561e9816106ea10341e18341002a0eec15c81c32aba047200ac017031a005200bc0af031a005a3d4c2dd19f11b4676c83408ce31ea462e4501870e288a0eec38503b90abe78881b51f6e2d2a0dacf850a0206d4157861123da3c1c30e8ac316862cf44f58739190a2ce46468b0110ca2564480892d28e63c8c58e4501855e27ac39c8c851672323428042af855e27ac39c93fd1cf10abe5618b3b0bc20aba2d4d4171ad10abe6428b39036a2cf44f58739191a2c040608001169e16a44aa8959186624041578b450eee2d243d68de315c60d9c35842af93d61ce46468b01036a2cf47aa82af0db116a60da8b3d1e0e16a436884750dae2d12157cf2b163906d673c82af0002202c5a58b49149e284456181b5160227ac1578cab15c60d9c4068b4114f61ccc4968c7d16862c748398b3f1b7249a482d8c70855f2d3c33882af169519c64f586710e662d3c5088ac3036a2c047aa90f71a2e31f458e8db906962cfc93481f7168601f448588d118e23dd2338c1b5169e284456189eb168a418c5a5873921ee51cc400892d18fa2cecaca8ae30ce20d2c58e9073007e49a402d81f71fca47da508ce7f1cf106d64f58f25036a0c8650894fd022906d60da838d1cf106d65618f25163a27ac68b8a2b169606d4401860d24d249d44f58a2b167609e4571803f1e4a2c741ad88030c1a2cfc8128b451686345c5a5944710262d046388965116a1e040918121169e066405983e102b60c82792c9eb06f6345c7928b4a9f6f204440493ca83270dec1a08c6d032642da7cec37b04460d046368f878326044a7c2cc6f13d53c1e7838b4b168600045a786471eeb489c5a04f0796864f5c5a188131682191ca1c4eaf837e07b24b4c7331d7d22961b6803f081225a475788a49dbb169c55d812081f745fc07d40e38c2a038a4f5ce791e0e3c945a58f5513d638f45a08b3d0e8a2d0c76e8ac313e22004580907306960fcc79ec1c71d493cae0e3914a9e4b2d0c4238b5110222d243ba8b4f108e20245a849eb9e0e2d1c7928ae3006e39e41c08f55168627ac5a58edd15863cac798c60d19453cae79e8b3a806f00dc5a58f2515c63cc459c8b1d06aa3cac5a3871704063c1c74c8b3b022a2b0c01f82cd11ba314c5fa8b49101655da798cf071e560e344f58b3b1cfe2b0c01b8b4b1e4a2b8c5a38b431e62183479ecb3f27ae1a94abd4f319a023cae5a180371696) (ReplayFast.packedGroup 6 0x40922b0c2af20e60bc42708ae08a5f080c2e086f48783080c1e045138e720e04a3d841518be0d045008229106e044c3ee908e89cf2e945ec870907023fd43eb8a0103ee08a40df80e71bd240449cc868e81f700fc4c480fa894f164c34480ef0b8d0e9e02c90b32092060a19ec38f18410ab60668ddd027508ce37882ad0dd906ee306838706f6344a0d0c00d260505de74293490ea604520a9c60d1a0102b66db8c7d0c1a02b4067cd011a2501ee067813a80b31a6490f400d903e003411940378b2617c4601400d80f6003434f8a6f103e4bfc41e91c5102645c4a399569014e00dc1c08ca328f618348778059037621fa02ccca30c1a51cc62f8415125a0e0440980591fea4354500822900d620dc00c833d0f721f6c29785ad0b5e152a01bc07b293a4bfc537800d103e20f48e290f7222a181440991710d3e35448a981532106340430690ef0b2619dc4df803682a7207c006883d238a1a7c0a98037902a00da03dce7f001b208434f8d5114de207c6fc8e3d22e216340068fa900f644543bb848317a21c3c97f85f7210a25742b090970c7643bc3a98d34801b52740bb908314de139c3a995690ea244546fc88210d3e207c97f883d238a06840068958834305dc8418df914de139c3a891150bfe1d4c40f869f1c7a45c42c68821074e16946a180b3178e296455084a70efe06cc83a400d921a22d43a88d010c4200fc2ff8753014e1c244a78955124624e400686750d561ab42778d9d0245003671e866d071a1d4c053870922e216346a886310a2620540da81a107de105420b84191066454c00682f1038630b40298bc483431d446808621071a0684292956b08b200343ee8699106d06861c6869b106e1f6c3ee845308b243fc0c3854b241a177a0bbca6f09ce1d4488a87532ad200fc6fc85ff103e029c34f8e3d22e2163441083a70cb603049f78d8320d61bf497f8bc71542253c4ac86ad03421dfc49188b51fa622140908ce702ed139e40f92ff107a4714646908309ce21fe40a82ae8f970ba414989ec8d3f207c34f8b408e0f0e7468b469f94de207c98091cd25fe20540da8a6f103e4c048e6873902a6420c64693e68cb71e243be8bc6867f0cfc383463d8f6a316a273c81f02a608ca0b3c7e31c561f2a0a9ca6f103e054c39c81671bf238f4273917082cf215c8ef81671cfe52720b3c81f02ce196c8b84167822e207c31e80a705d61fd453781530ea24454302801f2ad200fc39c8d510e12215c8ef82fb02ce43bc3068d13194611d472d915301ce1a7c52188eb23ad1a7e5e38a5915422f143be820300b601f47de8905017a02d47638f4689cf29bc0a987391aa21d4488a881f0c7a029cab483c905d617dc43f8d8300f652720a9c85723be207c31e80a72ad20bec9fe949d28ea204c0a991710376139c877911518fa18146c18df88cb7204c5a0463d94de215ca3991de89cf29bc7d490f7293a37e4208c5fb1b0506ee97f864721060f241758a6f2606059c88a8fa921ee52744ab8df882cf0bac0b3877714862f4434f88f682cf164c5e38bc5212e26944ae415394de4bfc40f881322e2191c84183c905d6029c39c87b30fc21f8c37f8701056612a42af81f709ce054c87789570bde19dc6f88df922a643dc496940c82a71ecc52d914f1672503204dc61b18dd01ee3fa8a6f0376026ca2e807a81370e1c0dd8a6f28ba2d2a03dd569103e47345e28a6f22a6080ca15881f239a06ec5e281171542283452c8bc70cb632a404d834b07320e6c1c38a3b07262d740a995692106533c03d830b210226940e480b3238a204c8b8863d030a55cc2db85b502ae1524339409b8cb6207c8e681bb178a2f1c5378c771c7a18f44d284111732026c5a488f3299d026e63b81bb14de041ca5580491c8a35d409d816710ea026a32dc81f239a196c40f91cd037629bca2e881f1696473232dc989120a2f146a88a6f07320e6c1c38cb3263e4d0c52588150369104688a81bb178a354425a841113121bc438493e3196510466a884111bf231dc1c38393168910464989115178a12d40dd8d5114de207c2ce85e51c7a137c8b8906b016651740248cb32022039c09d88c7070e533a0ddcbc51aa22f1c3be877f1542296440f85e10c2a186c30e92ff233a43bc6fc8e3d222a2cf42c584b522e2104432d889912ba2584050893112922634549863112c61d8c0dd86f496972d2c3848dfd19652d2e63b8df9103e38f48b8864d0c7a2f146a88bc71006178430a861d15361044877911512ba4b4c9154b49903e473463b8e3d0c7a2f146a8956922a6080c40185e10c2a187454d90ef222a32cc0964b45a99e137a5a0d4af23892cf63408a9b1026471259cc41922450f6e17983da94230e0c5084b018bb6175c0828fe29587151c2c34a23899e1344a6d4a11820e32da15cc77f0eee52da0e1d0ff08864c22053c1c3014e08ce8e695390257213c7b540a78466070c51182b9022e0d2c6678fa91a2e1f6488a8d51196604ac8a981151bf238f48b8864d1a2e38f422591d30cb60bc40da83d300a630d452c8aa117322f1449880a68cb7474c22593b9119e120c46884108257345c6518e851c7a005432d8a1102560cf440e84151fe9284600a88b91039196ea0d84a68467070cab4834b199e420c1b491cd1a2e070c15c8a23199e55a48418369239a0d2c63b8df91f52)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa44630848b1e6e202440a81630cb60aba357c211100114763c9821105ae0f643808801191a31f4a0b43d984220f64400441d85223cda1ecc3d925a1104642a922087b30f641a582d705960a44108879310122da456e8f291e6e03847b48e9515fa1c045bf84a903ee1814396803f0af613bc25d82cc87b3084481842d785220b2c1ec82d710121e5216bc88b05970a441088be710122f94165892d24610b2e1088bdb05222f9c16582d710122f9458a8a6316620d445de8813175e298c40a82af18fa10445c642d79012204c5d78bbd14c62e7c96885ef0cee164c40a82af125a2cc43b089be85970a445f3821110122f9464692308523084416b8a63094e2f9440682cb0d5e2cc43c28291173e03c434385930b8e2594486880106963a843ef429185ae20a41088f290f2e0a4420e8f39191a49c2148d28104221e4c28e882905ae129c5f2821125023ca4406879729961abc59887df14c62bdc1ad807305e249c464682911efe50623cbc21118f91e1610880028d5f20a42e8c211125a49ca253c82923590ea667982cc85af1e5c16b944f17bd0b5e67c880d05961e5c940882904222004646892d0ffe32ac1a583991e722cbc2f08af520460ba416b94cb07522e747878f292aea0fcc7bf8f0c8753163434386ae85af0844496882925021ffc2f08801073232ac40682cb18fa398c5ce85930d5d084663b882905ae08441d48f0b1cfe129c8118a62894f31dc2e884a70f2e0042357c80f1255129e63b928105ae08442e883a91e1639fc40682cb0e7e537c414873329ba1d043848bdb15ee1aec01f8f290cf61814253860d194634046ed8b311e7212a41748a0d0ec6137c4b58631126a1aba253cc7725021cfca6f88290ba21ccc40682cb05ae08441d48f0b0e822bdc7948605007e53745ed86bb0f4a1e9c5328e7f0e122e7c3c2838118423ce40e98367101e0abc73b88df12ba09242538ff28f0b2e7c63b92810e7e537c41485d1101a0b2c16b874115ee3ca4302867b166254a43ef43a998ee20a4217927285af31dc41482d719fa2f6a16bcc770ba22034165858d2996164c3f887ed25021cfca6f88290e6653743a087090f2e1e9c3d28a6514322ab45318af7173e00fc3068f2907523ce40e983671ad6237c482824510963c2c6518b31081607ec16b43a998ee174440682cb10521634a658593173e3ca43068d0124e10b2e5d787971759084663b94cb0752341c108878515a9084663b94cb075217444148ce71e72203c15782f705e21fbc940873329ba1cfca6f84830e821b8440687090f2e1e9c50c8aad14c62ebc57b8b310bfe00fc1bd805313ee0f842988f0b06da067c08188df126a212c2a8894b129a015c46a82110595040e4be893102061b4a3c2cc7710524a0439994dd0e7e2ddc3a08af517b61fbc2e887090bfe4fbc79c880f055e0bc4597837b00a60f8467c43a998ee532c41492810e66537439f85d1101a341c6848bdb14c228545548bad16ee2b5424185ff075224c426f87850b4e1af435f80b710d6168c05f864b11110ea663b92810e822bd439f8b771a0e2b5401f85ff10521ccca6e848317b61c2449a83a89a1331dca65882925021ccca6e873f0e82174440687090f2e1aec50c8aad14c62ebc57b8b7909be17fc01f8483126a1dec3bc8d7f277215443278fae9a0f31dc039882919fb211c7944ce798ee532c94087330e7e1d046738c7725021ccc41492e699f321247854ce780e6538265bca63175e2ef465b8b9e999b298c5d78bbd173e2c5465bcb3128a231c2658c59306a20ba47d24caf98e2354c6174c7798ee20242e846af8d5e13ba642caf71c522b9263bcbe717c20f64399877329b930866668b5d082614922e8d0870ba1280e2c98e4081bb0e4c30d80dd18410f661ec8bd88ba317443ca888b90a631122e8c79517b638ec940888b17ce01cc3c9874d25a2328c1c08415106e0d0c0ca85d108e20224500488b96624b4463b87091116343457b488ba5022f9c40a82af05e210bc5e98813175e2f6c36087a10f462de45318a650f2a00fc101835b012e2e7c3be877f0eca280c306888b0b1a50b4465840111ba4bb41234a03a5022f9c40a82af177a204c5d78bd317b61e840398aad143229946808a030dce2e346898dff1226405494a9183028a307263bc74b199d03fe6518381082a184441b8a010686022407f479597ae2f943ca8bde98c3204c406921898831ccc6204c5f879227b2493c81323a9146e493851a98b751cc97e4c23969e2f7c5d98ba316321b042c9933098071c6c4d28d8e96bb0f840ad831896971834399874b1a2510ee1b98609007e10ea4eec31d03d6277418d49ad8cee1a044d64b49935e0f9e43883e7169126be5ae8b4b135e1b725aec5b9169712748954b4990e207ac18f887103d616c436e4b4580d231825a0cf190c2604147f885d6967b53aca0649ff93fe342458b4a6f90360aba4ffcb0313fe000458c88571619292e5d78a63200a2c52440c881175d28ee48d8fb5094216da506d15f1199258e5b38b3517ae2bec35c8e588afb2df42be8ada91d7164c7d2424d8e661ecc8338e95049a48e436d47dd8d72120c65782348fb74e9c55f835b15fd1bd656f8aed15d2360c55e469f9d5a36e232dc7750b8118ee5b78b0516d6360c56345c1975a2e2c56a8b1315ea0d9c6c145af871a) (q (ReplayFast.packedGroup 6 0x253c25e943b094502d605a800b00022fb40d082a1016a002c3a2800111ba30440fc42a1816a002c3a28afd09e22b7417d8b7f1786005c5d285eb0542264449e82d117b23f646dc8ee9037e07b414b941285a3002c3a28be1007e2e9438e84b51ae2112427784ed0f263d542b9847516d21f946d982c72ae10a8605a800b0e8a000448681f983f23d5497e41f995fa13c456e8367002e2e945bf8b37190603c41748bd929f20cca05ac0b5036b202c5f640b5816a0bec40f81f9126a32a40da91b083f313c456e8bc316fe005c5d285eb15fa0a845f3872d0af638e40fc8eea85432bf45bf84f115ba00fc5e18017174a17ac46a87451d4a3f744ef8475093a13b438e8bd90f5a3b1477341f992d22f620dac0b515fa13c456e83671d4a071c62b8819036902d657e84f115ba0d9c5bf803f157228945388bcf19a2074c4058bed242a1f3405a898311ca23fc8468249048a0c4415087890f16222444688f505a20f2c7f5907710d502d65bf8017174a2bf42788add179e33440e9880b242a23545f6803f178617ac459879911a235bc69384ef09da1b343c58bc316fe15e45f68367007e2e942f58ab9144a29c497e86b50d56208c09281231caa02d405e80ef166e2224442892d10d601dc39c82ed03f20c2462a8d2e91ab12a425a8f4f17b1222e6378ca308922f62278c4f10eda000473f92fc89e3005c5e18b7f174a17ac5c9876d00020cac97e84f10e8a50ec5ec8e3d096a398c425cebf0f2d13c60008bed174a2dfc5e18f59129e12f467884a397b238f446d421981b62772016c9cf0431005e00b802d04331f6497e402d939e005e00b80011016002a00bc21917262bf45bf8add178618145f6832b09e22cdc01682fb05d203049e291ad0e8a128c1578c5f11fe32b400b44a397da46b456e8b3706b6206c79e84a2805b13c4415821917262f0c5bf8add0c0a2bf458d884b23b646c41c68b7f13e2345c5e78cd117b200b435c81b507a6014a278c219105613c4a5e939489e320ac1c0821906562fb45c98bc316fe2b743028afd235a3d545e78cd109e2008ea51802289e32e4c58d8d1710962f6450b91db09e1212e71e88170056002a415c41d24dd086610c8f310f7b107493945d183460db4091421995ba2dfc57e8b3706b608643de84a910562f6410185d11fba2bf45ec871d007e2f0c3028be70af613bc36e893d038e319a415c2190fbf183464045d18432127424a860d0ba21db23dec2190eda18342ed90fb032a246c2db849d1f6a174693f87fe843318342e8821921f6176c0ca891b29f508662e88bcf0432364c3348bed0f022f9c97e80cf8c1a31bc06742198c1a15246d7821918de1db22e8c5d10f0b183487d85db032a28ea2e8c5d10edb002c40591b08ba312a457e8cd1179e2cdc30685d1163631bc5ec8d7d0cb7307c4c445d18002054c97e43d987b22cda278c1c70d7231fa224cb37174a17cc22487ed09af1fc404b4449974a2cdc07884b50406373c80889650fde243432d441d80024bf21ecc2e911950b2e26b8bb882b70ba46fd400b82b62f845f3913d17862e4c5f08be7052220341658bd90d820f6420e8afd00163c0c5bf8ba50d1e398c38a84f0883b2f845ec86c1101a2f0c5f382910e2e10745d2868f1cc611245bf84f1896a17ac682441d97ce1f645b4885d17850f665f082cb17b21b044068b9317ce0a4456e841d15fa13c46648fcd1a020f62278c29117ce20345f086c115ba107457e8bb517861a945bf844997ce2f8474c9132883b002c7818b7f174a1a3c7318fe687b32b7458d836717b22e4c5d28cc918fa328c59b8bf51312264460f890d179e1ef474c8b4b01ce396a165cb9317c22f9c1658733226503ae07780eb18110b5e1c683e108a6116c0c48449035d0b2e939880d125a4d246558c8d14f631f43ff8b3715ba2bf458d8ba50d1e398c2f082e928863cdc4b2890d1b7207dc32d415b97c216745e1815b0f0a476c23791d124e624b459b82cb195632344008b1b06960e641748ec3179e0b5c41542cba3b62f6461f8b3717c22f9c1658afc85af33847878ba482b72f840ad8ece8597493440782ae82b71c245e1859d17ce1ccc3a6874b17b248cc71e8afd16fe476c2378e350af617dc1658b1b23e649cc3ec838115ba00fc1b38865018225544ac86fd127224040cc84f12676056c23a86dc85971c24399874b1c7a38d48ed874d15fa48cc5ec8be117ce203c157924d166e49cc3a6851f1a010a46165829107b22e9416b880917450f6620e82d785ae0f6227acb851b062b3a16bc81f05ae08443c98ccf1d2a3a4c27a87fe883b0a44108876d083a17444968dba8ba30a443b685d108391db64099174883b0f6416582910422107464c8f20883b1db440487df083914fe56e85ef0a7d1f7e1ec82d705223e6c4048b9319c249ca3cbcf81259a25723b6c79305ae0b2c1ec84dd17be28845368b351766324c66786cb1d2a12a47cd94d9172212fc2e1889912ba24c44a48d410c6618c4299809f0a321db400382f31b511abe5cb8b29174e2c346588ace87b31abc40483d925a11e561c388048f0b203491946afa4e60f661088c3f04220b5c16583d90d5e0e043c987011d2a1b5c91c80891d59196e5d29367166d14762c989be87b30a4466788091e6d0b2e1088c7d05ae0f6435783991e1e14741cb838d0596) (ReplayFast.packedGroup 6 0x515c5dc409f99520f24175830b194a053400588130b56244417283ef00aa32dc04f87cf10a61e1c52a8ba717722dc45cb8aef1126267a172c45705ca413404480852b09129e1cb8e3084eb0bec3ed8ae106a22af20a6c275107e32a41e484a7107a2d6c0a68bb70f1a369c3d88aef0ea63bc49a48a828f630d9c1a78acf1d0a2ca23c6c1c703a6149c577414d894e20fc41e8b5b1412295413a891119520f243a28f551d324d2463e8b2916e22b3c5cb8dd3080603c41a885f3202a35e462b8d0b1fd606dc48581c71166234429390891fde2bbc435803f1176053409146cf96b23d54593427599520f2413a8e3d24b6388c367883d0f1a2ef43ba881717751e365db8f55204a2ca41cc94d08d9f20a48d682eb079232a413a8e3d1c461e0436786cb24b620f43c68aef13fa0b847ab478d995224c44be83c905d6290c0e98f8d06962b3c4038fa90bc22dc441088a88d9f1ce43a08a631f1a2bda13ac82927ba20f471391ad14aa28242c682750b1a19345db83c9195224c43a286d70db211d40e385a31b4e17841a5880684eb1ddc3c4878b0b56244465483c905d639dc7fb86bd0d9e3a0413a8f4111d11b361b08aee8b5716ac362ca890d1f215c54e45ab8b562a442d68ab119521ad434786c518ad149e2938753072e0b8430d861725ad1b160e3947314f2074c7528aa08d6b2ab4355c85315391a3e73f947314ea0d9c53c466381660c3c0e394668b5b213c54e45ab87920bac2d68663156220e442694990b1a137c3478aa10b562a842c684df155a28a4038806f00da013c4ec804b009a24c43a38731151a36042fe86c3134a1b142c8878d10d6266a347cca920821fe450f45ab8cc62ac42d683c919521b6436b81c708ea369c3fc85aa8cc716b449882fb0cc62a642c68a9d10a60ca442b8a4b14ea2a241cc8fa9151a350c77e8aa08cc718a4a4c85bf907a2a722d6c657153916ae49885a310721634a4c446590262942231c46308c915e6138889a8a7f29dc83d8eba81ab204c29f8be701aa2f3c406913a8ae7123469685b68a97345403e453f90261486005800118b509e61c282791c7913c6a45800a89471c6c3978b7f1f362f6206ac81305ce03548ba42e790264794251800a81ab204c06a82e709cf207c8e542e79026002c2738e3c81ab204c06a92f110262f0c409800b0e9a0b9c6bb40d590260354278880d238113c6a39800a81ab204c5f3881301aa2fac655800a89cf387433144a38e9a479224cc00b15fa0da45f5446f8b6216ac4ee44698d7e0bdc465417f90e6222445e886b08c205fa224d2e125960d0a20ed1b1071a221c1ecc2d706570f845ae83190a4a0214888431194962ef2168cafb17ca2c645ef89ef166902d605a91b085432b5c5b18b311a462e7a0fcc4990a21070e05a8314836b11d474940b5901e02d20aecc25170902d6406874b00160abc05a87bd125a2a3c2258e63231e053c4238b2915de2b3ca948b96829f2bdc56b8b312a522e7a05ac74b0c3a3a8c3de4017a14a053a005c0170016202c8d88017802e02d40ae8b1b154e1ef20aec00117da02d400b8bc315fa05745b48cef1eaa3ea46db85e10c2e2cdc9d38add174a2e4c19582e90182407c78f8e63079229ba0aec001280a2fb205ac017016a185c677800b036a005c05a861719de485a05acbcf02ba2f6435c8afd0e2202d458d81d3002e2f0c55c8a2514e22e4c71e8bb508de476c3de81c317da46c47d48add06ce2acc2fd900505de0bb463f8959090a11f4480886b0f160c4444441c382ba38f48ed8b9315fa2f3c05a8b1b002e00040fc8be703862bf400b80b5163607e40ae8e3d23b62f0c2378b93179e4efc761880f2b1507e61b0836716d2221c56e41c397b21ae438881d3166e0f6417482030b3e237412089890fa6356a0aec15d083a49cc0aec0171e1e005c4438ba515fa2f3c05a8b1b03a6005c5e18add06ce17bc168800121ee2fb45c98f2115660ca4ac582e9129e206c59b84bd176a0e0474b83c2816b005c05a873f1e1e323400b80b50e7e2a2c00b80b529fa50d45d28b691786398c34788570a7e203c5f640b5816a4bf423480b5802e02d43088d00816b2f3c00b80b51f52070a05ac38d179e2f6435c8afd0e22005c56e80b5166e0d6c101815d0c2e27cc0e1cbe70542002a0aecba501e22f0c2f7838d17b22e4c7908e3d08de404473185bf1262137c4df8c3507a60aba05ac38d002e05747fa87d7016a0254055415d871a104c0ae90b7038505761c683451c8a025405ac6171a01005e57e8b7f002e13c456e80b5163620ac1c681f9179e33442bc8bd90d7211240ae893318a634bc0fb8c6d1fea064c20981c382264e5a0aec0b516362bf45bf801709e220ac0fc8cd115ba15e45ec844917860e3425190d5179e1ae45d284b5007e17ac71c84ef09da2f9c2b984750002222c4968bed28f6139c0d0823d08261ec40e18a4f02ba01ac2d685210a95128e5e78bd90d722dfc5d285eb17263c849ca84a3020625722bcc38d1a2e0b460058be7179e0a86405913a83f30e3456e8b7f17860a843998cb903f21882150cba517b21c742248f5517ce002c3528817176907e689a9036816b2bf45bf84f115ba00fc5e18017174a17ac17d8367016a2e4c79094f1018207e45b481a30dfa11bc406832a83f33c845c98ba516fe2f0c6708bed0652))) (q (ReplayFast.packedGroup 6 0x134038804f00de012c03680b9057252e20c6c6ab155a312c3558aad0e7202340478093153a20f455c94990f662054323892d150a2a043ff8d17036e17841cc88af12ba25cc35b8a7518e219d40918a9516724d340c642b980e201bc036804f0096361c15c424384862ac42d58aad0d562ad44fa889a8b57000439c8c8d0d8a2ad22a0caad0ee6361c55042438172090c55a81a104862ad40268071009e01bc025806d017252e418fc6d90e6216aa121c31f01661504046808f0cfe090c54483e106320e2c53a8125115e22cc49889b90e0a2a844068a990ed22a443fd858d0e123c9a3b4c3e7104d1c1639287fa8cff0d2c1b7831907c22a222d5c775155915061218a890a822a7218fc5ad156a0c7c1f08a890487216c54e40b98cfe202c12180b88a8317e430186070bda2a44546876914e90d8623a8fd684872ad43628c8d03e316b455840b990162ad4038806f00da013c025804d03e22ab405c8781296d02e605c867f0db107c605c81f11dd22a820f8ca7d10162ad40f881f7047e237c2d58819150908fe0e98091011a08fc121836106d20d9c3938a89156229d47d48a8c83e319fc7f240b98cfe08c4038806f00da013c025804d13be02e4a5b81f103ea06fc03487f9155a1eb47628704817308c44ef80b90cfe1b5a05cc80b156a19fc35a87ad102e1dc42a080b91dcd226e544889390ba2a72445c82b156120fe42385208ed3452454a467f8cfe2ac4026804f00da01bc038804b0ed252dc39c8aad0ff3202c3fc482b90b22a723fcc78115691da639987688edb180c54e4769956219fe408880b157220e455a46539766386c5d14651978617e45c945218a421db20f9c39705c21d4c4d184e104ce06fc0f944e78c1219fc6a543a7801646fa0e4c7e705c22be20dbc0550016139a0a6ca69143a302206aca69143a2ec4763877d1d01015602a878719520f24175800b00aa2efc3fc8aef06d20c2c0598c5703923ae4861881f239205345db87691412295440985270b5625244888ec7036e1df406a8e8109be0ecc94a858d0b26166c1f7876b170a55bc7a38635017a19d47748acf269a20dc3079069074e1ee48b641b7941229542d5891105d6194432988891dd206dc4d28bb88ff3207c00591c92186053402a8bb719522efc3b48cb48fa70b843a48de31c561f4c3dd8ffb170a4cfc61c47698792207c17d83a1038e369c1b4835306d6557c9bb8acf05c2079c20a8e9b2a9a1baa02ac00b109e01543fc429b8e92378a02ac83f0ed20d2c005884f103e472486182fb07421df43bf805526c620ac22c845302d20a6c1f6482b86960bec17082df15f207b41a781bf06822cca02ac14d00162f2c409852721860bac2a687b900aa0fbc41b86990ad62e84ab3882a80ab002c50e8a690b56244480a805504de05145fb483f8ed2002c4098527029a213c5e58a1d14d2207c8e490c30b562444175881117ba1df441f854d11160fbc80a805504de05140a38cfe91171ee441b86991dd22e84415c82b17a920fe36e86d90e92140c57c9287069e0d9c0c18b331c662b62415c59313491da6005884f0ed21fe64088bdc8ed3002c40985270c8e32a462b828f038e05344278bcb143a29a440f91c9218616ac4a489110efa1da42c685990b362e3c3e98af903923a0443392950ed618d4137867d0cf2301a3e9c74905c21b7c71587eb093a126c2c347b186fe10549a688370f7230c23b4cca918ae071c175800b029a213c5e590c31dd226945ea40d592223b1c3b480d4836f18ac0c281b72529149e5d8884f174d0536365866281ab3a041db400b8f62027c0a6881f01aa002c3ff87532361027e04f814d0a4e1ec45e7800b0f0242645f347b1813e198a293c211013e053449885270cc720440d045278bc22ed45c991db0c9a2f0c43285a315ba18749ca4211813e0534409800b102e278a06ac09f029a2f3c65492130c362b745e1800b0192315c42b81c70a4e2da204fc14d0422204c00580d5013e32a41e4881f05d6198c71e8b9311c632aca2c46638e9a204c30b866325c64bf42dc82e109e31274a094211995208445d388530ff22eba108cca90422409439987b0842332a40a684f10ff21f4c10847f98e8a1ec440047d385ca1b043e9881117b51f4e408944e8f9f20ac5cf42118f9e053404f84f1042232a417587d304ea315c0e386d90e8a20443fc482b90a62e5a3fcc4df0b1a164c9c9860d21e91f4e30d86151e42137a3e7cca90e9a37943d8c34b1d4e315a278c81f0016316c8d64211829a13c404f83c905d608443e692310f9a32a440f83811bca40941728853174e2bbc3d887d90c1a2b3c7c688d68f632e5c2c989a50f0f20445dd4211813e17842d58949195224c41e482eb05f608447aa83811bca2ef45318a1914ca2ebc8128af71496191c5e983672726342c7f5860d173e164c1098631284a3e62108c09f245e1d1477882b6813f027c65182110ffd027e3ff809f04231d14918409f829a32a41e4881f05d60bec1d084a70016204c40187ff06960e643a2874b0616027c46b8c3910a61b9a04fc14d094e002c64087ff0e8a0b9465483c905d6200c1a5830b0166315c0e3874b0e12204c40f86dd093a16d4339816b02e2055c032809f1022396c1088c1301ce1e1c10190c90f1b214c57b478785ca01f4484898d234e48044298bda85cb) (q (ReplayFast.packedGroup 6 0x299451889ab059a0e0452045cd86fe105475d45ad8b5a29a22a0c69925e90dbe404884f14d90ca63058f8a857315045288593006200d41b7868f0b9a25744988a550cfe0ae452c870b0e1e1c445328a451462000427090f71c0a29b451a8a49065228b215cc54114a2164c018803506de1a3c2e68965121a22d44ae893114aa19fc15c802f0ffe17842f38a310e2e1c745328a45285643dc5168a49200a1744355ca35191a29022f3c8010696522c39489ab14690dbe53486ab14da19fc3868a590e3628c438c8a450e2629941b78a710a82294415c85e717f229222f3c5bb0bce41fc326895d1262350423a86df03d228d44288d03036e29045168a3d1bc60b8420781f10f724cfc69f46ab86de202453845bf91b2079c438436f8a8229442c98033006200d434385cd12c226346768a6106de29a441c85be8cff15045288593006600c401a867f14da1a3c2e68961131a1bc43608a61102229c441e8a548d1f19dc52a467f8b5a29a42a08a510b260ae40198031006a202c53086c1000640422dfc80b14d916b652a8843109e29c44048a6c8b57210c52a45418a82203453645418a8229a4409883914e1152e4248a408a83204c538836f94aa211c5328307800220f453642b9806600c401a8709057229a42a08a59190e263c468830714ca1d44522836f14a2204c5388a550bd61a042e5436f857229a41838a650ea2291401a80330e12150452c8c87131e234484b8a54860f295401a80330e12150452c8c87131e23443cc8307146a1ae415c8a690dc200c41b7854b271617342f78677145a2184528454b8b262944409884714e1150615c8a690e1200cc01a87450e9629945228a550bd60dbc4998c53097a1bc43f68fb2860f0ae45348709006600d452c8c871312263c4c8897d0f32239c1838a65063e1d5c52a836f948a17ac73d43618b76179483f431f860e296438486e1006600bc518875b230a3ee41b38a41110e28b2183ca590d721c24019802f0ea21d4c5228a31230a3ee41b381d318a23d4215cc2b90bda295215cc7f523ca29442c98709006600c401a90110d8229844058a6d109e2952121c2cb161906c65f28b1504ea1b9a0c5c8cb060d02465d78001176102360d590a31c5d01c62af87e880df31ec5d1406da3a612fc5d18c93172245843cb404f8bde37c2026cb5b28e62ef2025c1b11562090c55a8001155a012c0c58ab88097023453c81b11562090c55a8001155a224c544839700da01bc02680710096013c6f294b710220242121c1b11562023453c868f0d562a24a398aac847f13245a041f185c20e5485741b58e461fea0d8ca9d0a8220244278ab4831b0f848f7408d811a2ac418f8ab9031a02340f8418d90122ad20c5c8471539024e30d8ecb1aea062c0d8408d811a2ad404988091571024e54e808d156a00044238aac81231dcca5c408d811a1ad2047c0c10bfe332a046c68f151201b4037804d00e2012c02780931b02023c0c68a7d036a090c546871d011a3f5c55284750fb2033c53a8a911c7a030454c8ccb157641aa046c06d00de0134038804b009e024c6c0868f1512063453e81b504862a3438e8935127a06dc4738a85011a2a041c08f55081a0d04a5b81f7047d0236036806f009a01c4025804f01263604048808d069e5582121c06d00de0134038804b009e024c6c0808d011e1d447d48db7125a29d49d38a95150203c4101854a836b1784677806d00de0134038804b009e024c6c085e119462a041018a7d05d20d3c048808d151a1c7412388dd18a6304419980e7036a2a542ed87ff09521d1464394b6836b2a04036806f009a01c4025804f0126360464185e514ea39fc548418d8d1e2a244f886630b7e2ae205cc48d0b65024e0498ab5031a2ac454e880910862ae2049c04d009e01b403780710096024ca5b80b92975063605c804d009e01b403780710096024ca5b804d00e2013c037804b00da52e43bb8ab500021dcc55640938486071c0498a8d036a2ac40c68aad0e5a0ae478a834b20490ae639988e50f32320436b85e106c106360da8ab10002042c55a8a7d031a1b120dac82b155a06d40498a8d0e5e090c0e38f15081226dc3b687fa836b1cc4121836906ba0dbc1b98a7d15022a2453a81eb1c664c143db8ce30fc1024e0498243036a0ae472387b315720c7c55844c3a6f607b215cc0011d2a2a742d58ab4836b1cd41188aad036a2ac474a870305822704496889a836b20ac55640938462132415c8aad1f36222c5488a95011e024c05a88291026526454e86430cee178c35b897512a606d48b942b989861cd4121823105722ac4000810b153a2ad47cd85ab0e021b5c0df918b253e07b22d5c7b3107a2ae215ccf9b0986090c6ec84c9152a12a439a8231152216b455a86d723160ae42d593f700d516ae03281ed037e01742a0cab9063f210c54e42b98dae11d42f390c5101a202454c8ab90d0e34843cb4243809a01c4027806f009601b405c94b904862ad43bb8aa1009a01c4027806f009601b405c94b904860c7c55a424385722ac41218a7d10562ab41b4804d00e2013c037804b00da02e477494b703a61c9478a88df081226dc38285e1101e0134038804f00de012c03694b90d7625f4369847519522a14175859f061a3b3454842b9809a01c4027806f009601b405c94b905722ad400085408573) (ReplayFast.packedGroup 6 0x13243098b0080472954005836f14d1002e01880350046293400584bd14aa00cc524858b0bc60fea005c02f1482253c12b8a5d0016291439f8a5503ba204c6468a51146a29ec52490051f0628b20eec02f1482095c52e800b148a1cfc1b08023149a29545388681005e290412b8a5d0016291439f8035006629242f18f8112ca2434400892d069626aa019c25714ba002c53d8a44805f22b40058a450046293412b8a5d006600c40ee8a3914aa00bc51694fd146a0ba41a683331216234415c85e314f6292215cc031006a172c7fc8681057100be017803103460d5c2f7812283bb077452488ad04ae29740058a4500462934017803114aa178c1838a3529fa28b42e88c9514610c1e0ee8a49115a002c522825714ba00c4804850114590776456825714ba002c522873f00462934017803121f21e545188a2d14aa17bc2e8400b80160c1c5388023149a0c4c2f98a2d03ba39fc2a54313860e29c40118a4d06261a0452a431394aa00d40118a4d0062172c4b089390016137412b8a5d005e15ec73d84eb0e3e11d47728a58860f002c0ee84dd0046293412b8a5d005e00c401a881314a229542c9868f0bd617144b08965127222d473d871f0e5a2964518831f2a2a32ac51a8a2d14820d8c768400b83ba008c526825714ba00bc018803514ca00045368a550bd60c1c53888131a2e294404d834b0b261a3c51685c512ba259445a8123034629041c68815146a002c51e430794ca0c1c52a41dd94aa29240ee8a590906008c52685e50b1600c401a831314ca00045368a93129e12f41fdc5c51e5e1a3c15c4313890617942c58031006a365449a8933126212f42d186a70b8907760ee8a2d04ae2974399831327fa2902189c1dd145a008c12b8a5d085e334a15cc46514e1077612b8a5d03ba0d2c8128a591492120c0ee834b004629342f2858b04ae29740178035057107760118a4d149217942c5825714ba00bc018803503ba29041898a5909063b740608a35071a0ae668b8a650e3e13b415c8932862729240118a4d04ae2974399831306c3323451a41dd8046293452485e50b16095c52e81dd14b21ccc1898a350216458c5328a31114a25847d943138b1600bc01880c1024222b415cc4bd1f65077608b8023149a29242f2858b04ae29740178031006a120c76e80c1146a0774518950114ca1c7c2768933097a0d820eeca490906008c52685e509ba095c52e8033005e00d439384ed126a24f449888e725f60b341898a648047095c52e802f006200d40ee8a591e1e291415c8a2d004629041fd8a310e4e104452485ff090613b449e88b50ba22952208c0231482095c52e860d18de299442e8a5487f7008c15c8a2d04ae29747878a45006600bc0188c950e82085c51a8c7d14720fd452482e90bfe521a011c25714ba32ac15c8a2d04ae29747878a4503ba296451883fb0c1a29545248023146a0e3468b8a650ee62984408881719aa29421fdc25714ba3c3c52281dd14b21c9c15c8a2d1a0228d41b38fb911be25f41fd8a39070232fc52485ff01821ac21fdc1dd04ae29747878a4514b21c9c15c8a2d06ce3ee446e8c11006600c403e42b984ae29747878a4503ba2964019802f0062175430a8875147228d41748a0f14620d3c39381d300b5077615c83fb070229041bd8a3504ae29742ea8a2d03ba28c43998a0b148a00c46408c7d0bc2292452a90091162229442b8a65000229b21fdc2b90696095c52e8733006600bc1fd8a6d000203845328a3114aa3c3c6408a450bc21b6439681c71cf612ec12243fb94720ae41a5825714ba1ccc2088a3505d226ac48588b307f61ffa208c81f0572095c52e810b071a29942088a4087f70ae41a5825714ba1ccc019802f00621784306861514aa29245168fbd024603040d186aa863f095c52e802f006a042c532872d0af628c48b284ea8573095c8128a5c84af16b415c8a4d04ae0c7c52c870f0e222914a418a30863f0ae452685ad04ae1c2463e8a49006600bc0188a8f10021ffc522834b0bc2185438e8a2d1462522c21a8a39146a0ba4a434257857229342d68033006a0c7c36086b914c229642f386f30f262044538879b14ca1d1475287e310021ffc12b82b713e22a3c63e86d70db249244ef8770863f16b415c8a4d006600bc9908989132225f447385e714b20fec33f8a31063e3ee48c28367148234d4516467f87f64c842f38a59132224344c787990b5a0ae452686c51abe19fc52246c586960e144d5467f857229342d6802f006a19fa1fdd3210bce29644c78799057229342d6802f006a28d41fd94830722291433fccbf100629242f08f3487f716b451a93210bce29644c4897d13220ae452686e114620fec51c837b197a1ad465f8611038e29246288a4487f70ae452685ad10ea28b448688e7006600bc018835b06660cd412282f1038e0fea2f3c991121a239c15c8a4d0b5a1b84019802f0062179c51a8435146219fc12281c70d6a28e4199833505e20fee1578de914820fec40a8a708d6b21d41bd8cbf142d19fe15c8a4d0b5a21d4516843514620d2c1b6835b1002200c5208a390e8a147a2f3c991121a263c45985ad0bce292433f8a3913560d2c1a78de5146119fe2d682b9149a2a3c522802f00623c74a458a2d146203042ff930c8bcf243447385ad05722934019802f18fa32fc3a2874d0696)))) (q (q (ReplayFast.packedGroup 6 0x2e6a4d5cb7115de1cb45de49a78e3a2ee2126cd170f660934ab3855f13a5266e7ed87e491432284252498381b60de430789dc92d32df45e086030c522e8c649929322d61ecc25495668aef15dc8f8493b884224ea4b1c1f7153d25464c387b7213a060a3c8c0570f212536137827101d51226299848892832f745898353165d24ae40791ca90e70d141a181f710e523a609788ca91cb1dfc3be845091bb2efc5d091a30cee204c5d848dba3d62fe246ccf710071235631c8635030a192425248bd9cca2be49b58b32917720545a748a9936212f44db898d268e1722452c83d172d226e60f8904912b20f429048939d3202d2284c50909d522364238b148b2b165445e488b9612164c585479b8f364ba2444ce11171122164238b9690e70fbc19a486f96122c144158abe90d70a1c379486789fe1142415c71d1055218e5e480011799075e628828f03ad218603b845090b71e0c57d482b896a080c07885f306b6373c80889650fde41623c1cba316fa2b6c6418b18866b355c82f417f8f062bea0a6c0f106b60cd2025c04b0299035602580d48017002c025817e81d7002c02580ea81f7002c02580fa8ff3002c0258e688073012c005803881eb002c02580f48f5b012c98946918096002c34847998096002c7a3450b8016012c285432d8096002c196478f8016012c81040638096018a0ebc04b03ad1db602595728cab012c32a4759809640ba38fc00b1a49001e00580068e27012c3c7470b801645a2379c00b25d91b7e025800b1a311b16025800b23051ac6005804b1d011aae005804b13ad061600581848d4f012c0058dc8803b002c025801c8053012c005802889c7002c02584e28d1f012c727467f8016012c60b45e780163b7a2eec04b1ef91716025800b1e9116b6005804b1ecd16ae025800b1d1911ee005804b08f503e6005804b01f11656005886e8b13002c433457b8096002c758454b8016012c75b4509801621aa27fc00b10c513de005804b180d13ae005804b112901de025800b00ed130602588728977012c44640578096015a252c04b111112460258c1c88a3012c44244398096368a1e9c00b009633aa1b7c04b1815050e078814286c32d6c4d68b5682770e6409d434d907a2ca2189d51d1da62bc2169c777179a2e44a9a91610da50aee4b18bcc83b70d147c3834083832ecc5e68b7d15b62e442c691610bfe31fa094c1bf14fe1ef409482b925a2076c0e0904e857302a453f41dda4ae2dc20edc7bd25a22f5c0e0c739128104a653f87bd03c6076c0e386e1102a204440482af025204f417881c116ce2bec5e6940b17be0fc4388820306aa2414484896312221024120843920f1070653f87bd03c6198a094ca7f0f7a20249688815102206fc0f181db038e2a2c65e87510382044c30681288383186c094d3cf034204a48b08bf0822731b47fa8423022504f65948b1f10ba215c5988001166904e65dc937917a904be9538b4c82531ef44098983195a25ec60884bf279e4b445d98bc1179a502c6a18a8b0ea22df2066c34d22920c4c15c803b0fea04bc09c80cd21fe0f4c0e087f5231a39243fa91cb0b0a184c09e81290bb104f69b882f10fea472c9b6881108ca080c86f858501ce0ccc4828909121a3d944c689bb027a1fec2548c2b02534a1c02c40cd87160c640668069025e00ec3fa812903de07066ec918c82530d3409781c1037e04a43fa91cb00b20b143fa918c827b1fb468f85948253078c1a6812f0c260aec2eb9049098a2044a918182819b0d3406682bb071604a402c8417027a06b403582d308a504f602c841707161152094c61322920e2c2eb90492aae1764262933d0306500c9a684a50b121444094831a819b0d34309803b07161fd406681ad035601ac15d83610bae04f426281dc86c306b4035838b00b20b4c20b8452857704bc1b0413d86de132427b91070eb103361a686130716124426084c509fe033409e813f020a035c0c1806b05a6077c15d8450892304bc1a6861307161fd48e5918d0bae55ac02c4139825e1fd492340cd819a4cf409c436f8c261774093831a825f20341f0834d0c2645241c5880906de124418d93050b0a209c2a4812f134e486c0e88411832e402a097c613035604bc09385090bb21314351436f901205521a6c34d1012017218fc0cd06350c765c18677170901761a682b9062613ac498836f102600ec1c587f5097e4634876841108ca12eca9c87250a964db418f80b3063a28cc0df805c863f1fd45f7831f109e54ea2a5c4652a721ae452384ed902a4dc225dc7f5097510463fa918d007611bc20844eb85720dbc01d87f51366104425dd18d08df1d1c011446587f62bea208c7f517de54e43fd870521ba0fee4278aee86df186406d91cf21fe125c2db434d869a20341b0434d86261fd40aa834d08962fbc1b791cb00762bf4248880f10164c145a88be11bb227ac5e7436f8fea2fbc225803b06c212444218aef101e202c9828b43177637644f58bb686c31fd48e5434d87161fd406d9590863f2e8c4a88b9086274ddc1838b2885730ae41ae8b2906262cd4183c809060d0c4e15c835d26e90c1e4218b36857300ecaaf425783d611bc36e41dda69a060a01ac7310fc100ce7ec87310cca504c41382df10e100c671987b718c5008e6ec94692609002e0118a71001616ac534402f8e86) (q (ReplayFast.packedGroup 6 0x47248e58043109e204c5d38593031628e43d8937700ba20543d9912316724dc41f7881105e2435c5dd8b711b1a11941ae872f13d61fec5db89b10e62304447c405d8cea1ec49bb8813174e164c9a6804326da086c0ec835306ba2c34aaf805d08360b845b88a9b04ca12d435c81830f7220dc207937105e201ec0efd44513120c9c64341d98cea4d3410d936d0f624ddc4098ba70d0a1a242c98a090ff626dc4c682151bde07640ef8bbb11520bd4179941d0d1d08561f7840f042a0bc49b8426588324cfa10dd36d0e36086c232905703060b8499f421ba6da1c24aa4871b19360b842324215936626c43618c110eb1077e33a87b126ee4d34891883703b24db43c987b909be060c482898903561bac232835d0a5d062e2c9884f103e062c9bb84151a7220548918def03b21e4c9b8936d1776077c586932900aa4cc41b583c9180626cc47b830b061211948bb81c70fa62eda0efc1171d562a7c23281f70e360dcc64787fa8317062c17884ec831703c41af934d031607641f78419185e060c485890d0f7223444dd85c90ff612a438486e30dfe2ee20ecd1231bde46949b6418b81e20d7c7d284df288a0fbc48289b322460ccc3fd86e926d905ae240845080871fd4021816b02e3202427d416b8fea010c8c6415590164662021c17103be17b40219329101e1fd40ec404382d6010c3fa817114a6077c2f68bf317de17840aa82151776062c92887770435062e3308ba70b2616dc23a849b176e1c940e986bb0315086e6b08bb6842b1fd410a415582d61fd40b88a5300860da40ef85ed17de2fcc0598d61176e074c18688f704361fd40ef85ed17de1ddc35d92510cc205520b5c7f502e2077c2f6816b2652203c0ec416b80861fd40b88a5303be17b45f98bef02d635845db81d30fee02cc1b4830d11fa30cc10d80430fea05c452981d317de178435d86d308ea16ca10dcbbb042b202c04641d9902a472a0b5c7f517de17842da41559196164c5d3407b8b26137a021c1df0bda17843fa8bef15de010c2d9807b03be17b42f08bf30fea2fbc577804314ae125c03580d90b6901ee2f08bf30fea2fbc0ef85ed15de010c7a5807b24a24c04046c811239501ee3fa8043265e29fa021c7f514ae010c1ca8a7e80871fd452b8bf30086077c2f68bef0bc205ac03d887100d6494424b85470a221d3c3aa929880f709942f08bf30fea2fbc52b816b02e2294c0ef85ed05b608545de808d1772555403d874f23ca2edc5d389ef0d72164c1f1815516520ba40ec88c909721e744c68cc282ab0f8c16d8e9b02a907665dc86b914120ba41a987f3119224344c6880b08a631141f785370eb101ee02182b1011201ec098408d977a0b6c03480430e863e6c10d81751ef62edc14a81d9091a02340c184c70a1e15742b187711831085613287f514ae2fcc02185e10eaa0a5c10a8060852f077c2f6826517e61fd452b8755284207c416d829724a227bc40b92fe852f202440594bf02cd09963fa81df0bda2d6c428884524a105ae06c816b1c3d05c60ef85ed0fea295c5f78bf30bc205c45778043071e00ec132933682e31fd45f78a5717e608c40b887f514ae2fcc0668a7e84cb3d7c19e4215898e160c28741df972e43b44048843174905c62f08cc51ffa086406d9013237628cc2db817103be125c035407b80860e0c2bf806b1a36123413282151bba01ea132c263052e09922bfc4970afe14421f4c0910d9e02441f48ba91022459a518c09107d20004408917091071ce47ab4881910613aa402cd93146236ba367c80917650cde1cd8804856720441484267902220fa049cab70c2a52b4024809301c5022e0f4874d0722098c13382b322c6022c69883368d2701dc47243e9974e0fa45ac86cf00021a4a367cba707d241ba349c85717650fa6048842f10222eb41f486cf11010fa65d683e901221a4c58589f1110320245d7877517650fa60488e210e6624b41f48bb3102202bc4404693812220445258b6f1c422bb45d5871d04060fa45d9834f012220a45d686c11b86015448289891cc2480437883ef0f260a4425a88370e8a2e54349805887d32e9c3fa83e8949702447108e991e0a2a3c3a58acd172a32344968b0b164e09d440482e917062ecc25f8957079221fa048c5210fea2e9c9ee884701222eca1f4c091108e434209cc089010a11c2007c00f027108de0b783e90635082e27582370415292690091b28067358401940839b3212740414a4786b630b2522c5ab105d290633291a0925f3ccc6d0892f0e761ed4a6a46f79d221bdc03a4a3fa41e560a51ec4b512d928ee13884fe94732b3433b8ace8a37395c81b448988c214cc28d848884b300041bd818d05ae09646104a3588062832518d03f1cb528b603f90c7216d246e7018e5a87d715247e0878480bf18343c288150bb601a41f581111236017a514c2031b82411415788150a410a961528a1f8c360e4c10c4a0d986e2fd24fecb6f0cee2dc24faca6316f2181480d49f384e20eda2dfc74f0b7d1a6634c90b293df01a49e8409d914202724f1cacf158a217453149df81120214a81421384262e7a1d4c897177a2dc4a8f8acf16b62bbc01f83a893bb2ea49a88b2a93b303c46328c7093af09c435849d39cda2bfa4e7c82710e20b7c08f4721939e1c8451f49cf95ee1c445e949a7934e2dc24d6cb6d0e3a) (ReplayFast.packedGroup 6 0x200425f8b910bc2185456d88c301022bec0ec8ef122c215849dc4081869600fc37e80c116320dec1e08b3480bf014414c825117ae20445ef86c1102a204c38487530e8a017c41a8081084a3c740dd84bf02c607040e386b4837732fc19d893e80bf01443a98afb0e8a1c2414c825117ae20445ef86c1102a0abc5b38b7d106e01640dd8b352a26017a0ddcbcd15f63c7410f8b1902c64a245038cbf037623f423a914c843f3c741bd87d7197e087c055405f8d3619d40288745179a1d4c57d829904a22f5c4088bdf0d8220541578b6716fa2f044098b3528160fc41aa8203269624244858c6b081225dc58c887515b6017c302803f097e10f42c7408180a21d145e6875315f60a641288bd710222f7c3608815055e2d9c5be883512762cd4a05934b18d612a458c85d70bbe020443a87fd02223ed49cb42518e721ecc68b89870e0253ac3f1825128190b363d98c6f106e173c621429980a20a645eb873918de261c62187b326a6173c41b429980a21f6437082990c1a31f4067906d19460fac402429990222f7c36080510fb22b6c40a8bc110260fa425f8b910b1a0a647aa89f11e122c6214cc81307d22e442c684bf16fa0144a398afb0e3a20445ef86c10dc22f043ec8adb0c0a20541578bcd0382058c0e386b525e62cd20ccc2b31b4901460cc8051236d06665f2819916ce0e6414c8bd7204a2f343b9881117bd0a6640983e903322d9c73f8b910b1a2df45e085f70dc21f64649929312c22634408926680a301449124199a4a62f02028cadb17ca076457d8b7d1782204c1f480511632323419e8815071a34045eb82af0d4a2e8c4088cbf0a3e2f7c5c88b350b1a4932028cbc116fa2b6c30281d915f600fc5f2872d1c6e204c1f482fb059a2f5c3528ba310222f7c0cc8c7d197e2d2c1c08475166a3bac0288bf483332bec1b382fb1782204c1f484bf1722163480280c105a2256437e8415070222d40cc812108b21154073829922060d1a166c1d915f60d9c17d8bc110260fa439982cd125a2e4440a907306710b360ec8afb16fa2f943968e37067a2c643998bc110260fa43ef8ba31b7217ac0fb86d708ea0e0c56d803f06ce3bac499893d097a239c63882cd166a24b45b343838e661f7c0ec8db90dae12544ef87951d590cf60858be50e66323491143399d4e0fca0ecc74d0672524456d81d91722204c7108b6717820fa421a8b19200a256448092251de2205459a82af077e27b219cc81307d207645c8858d16fa2f042fb84bf1c422d9c649833925262574498885d17ca1384a1f93a283b3204c1f4833d1746164c6498bc116fa1d3419b8adb0c0a38845b3838325262594486948b086a2cd40ec927a87070ce419ec74d18f90ce63a6824d10810c9e56b8bbd173e2cc458a8c7100aa257218ec06b21fe05bc18d42db93e20682109c21317790ac605d80c310cd0a56163888283b30fc443f407b8d0219dc290881307d1017640f805d00f60d8491892fd10ae204440a8b9703b21d140d041d990ae207c97e8675246220445dd81d9209e1b044098ba70b260abc42a880106960a545869329036e1fcc4828901052e3bc47388aef284e289c87b8b71134e03ea14bd56307364aea14ac857103e4bf44088bbb0d82204c5d385930e522a2c57783c10279076640f92fd10262e9c2c982af24621ecc39c8d17106e310c1a587ff0e0212a42f081f7067204f4aa18905121606dc4688b0d0b920464078942680f70174217807b2352148441e804d103e017403d8e632362148441e81d9191a481414a8b97105a05fc14b8a7b1f52206c7138acf055e4ca41b393d512ae30a44968fe8852f01740ec8297125a29aa14bc05d00f6148441e881f02fe398c8d881d9191a481414a8b9714120c8c174834f052e206c7138ea928760abc5db8c0d27aa290c47688ff10421e243c586bf195a1b7a14bc05d00f614840ec8c8d240a398c41e8b97105a4d245678d79120a0e9c5374295972e2ee471e934921ee51cc4968acf16e205fc6418a6a83b3017403d881f2362398c3a2818b902e068203dc05d0cea2054408818b172e1f3c354807b28e62bac14a88370f2607644088b9d17361b04157881307d23234496880116122c941a58399036e2b2c4c48d831ab606845c08bf913590a5602e818b0f9e19d403d9473102a0abc1f78415052a32344008b09069606dc48289fa852b062c02e87cf102207663a290ee80f701ec891418b831619d40ec912300ba204c1f4867704372044a0341d980ba19d40c588371022204c1f486771776164c40a82af177207644fe821514d60bc410d8c8d10021ffc586834b0732185c1e48a39063a385c4ab421b8eae1d44577924d177908569df8381125a083c289834106861f1c50241d99022204c1f4867717761b042c9842f096a07645358ca3070224b42f0834106861c240fb80e72021076625a83e90b2619dc1788775009a35ec577418b80ba2054157841514d60bc41f7881110260fa433b8bbb0b26062c5dc86c1134a232c4ae8989129e07644fe82151f5243dc3a8831d1c2e463c6468c391a6d08563608813177a2fd45778e050eae323435741d990222eec40983e90b2612d46a78d8b1b9e298ca398aee83170174408881307d219dc5dd92bf00f7105c20c81830e72310c86b8d1729ee111c4a2405d903e19d446e90c32ade))) (q (q (ReplayFast.packedGroup 6 0x17fc05e8b6712860d5c0b58bd71c7a1ae438780910b1a075c17a81bb007e080c0028201033e007432585a312aa14e49ae4201a07212bc4998c530ac906ee027805b1722458459a8adb16fa17fc0b581bb163202f457d88f325a1075e027805b172245845be85ff0376014471e80910b1a2f345eb870f0d720d5c5f68a210246137c9f088cb017e2414325897b208a291c10381d68377016c5c880c105d2048a0b5cb3515b602f4028805b02d62c6401592d082d72cd456d8b7d00b62e440278bcd1b1228dc57d40bd955602f2091c05100b62e440278bcd17ae38f435c80910b1a3f1205ecb7d009e2f3402d8b911a022bec6c48b1880b7016c87b821480b7013c5be81230376014405e821500b6201497e80cf8c1a033c1f587fe824702f459a804f179a016c5eb86b903762b6c5d1821f15f6135c41540bd978201445f680bd0bc2328c93040bd80b62f5c028821503762b6c0278bcd17da288497e8ef1194624b487b838115f618343848b7d26162e8c8dc803f0d4e22b44998d27086202f44b0898d0402321c0fb81fd03b603ac3d68b1918da03be0c99396817b01445f68a2115f62e8c0dd8adb00b62f5c0278bcd0b86194c2e5859701ce03bc1a1843907de0cd440b923480b7013c5e6821f15f6016c3938a7b16f9016e0288bed00b62cd410a8739125a498202dc2150e7203fc6468b19009e2f340e982e903762b6c1ad82150e72288463790f718fa17845be8ba3007e03c402d8f4d03ee07ec05e8fe517be54d409189850fe61b4c3bd871f02d5048e56d8ba301e20ba417d835b064622d44738901121a048c1248309142649ea19cc6171bc10c5635c865b1ab506eea878e8503750b462b58345032e22da0ddce7f0376381c30d805105a204541c9841e85a32d9c57d8b3517ae080c0288bed009e2f3458c8315139a1d446358b7c837739fc703873925a10286174889b1859013e02780fe811f277c34f404f811e0284028804f17ae0ce48d88f5528e6323459a8afb10020e643c1404f9c422bec0dd8b350e6601440278091011e2e8c0508bc1191a50ec9a48b191b721f6c56d81f713b106ee399892c809f01448d881bb17ae0b4419c934915b6023c5d180a1178201448dc8bed1eaa323468b8b35163236e41a580f103ee013c03e84a9120e3a544e4879310364a2c41741bb85a20ce49a4808f014201448d88f5528e632340dd433980a247d2168ce3d011e0284a1d408f81422df40288bed042a1d145e0821f15f60b440858b1906722b6c1b380ff1eaa31bc59a860d29d60ba436c8b91038e27041f98a73216a2ecc47b88ff0f26206c13988b3251620bc356808e8673014401642d1842a1d145e0805117da0b4430a8ea324b90b460508b7d043e2bec5eb871d042a1d1456d80ff1eaa323459a8c7d1632080c5c882e91e7a1f4215dcd0125a105f62ff89470b4d03f6346882e81432a3c050821502162c640be91e1172203f459a8ba300a22f048dc94d9043e03fc7d48adb08fe36f480f421f842a014462d421580a246c20becf9b014103f602880a125fa0e047aa80fd145602d2050c74b014224b407f40a180a22fb4050946f24bd028659a8ba300a22b6c07f8bc12372056c30b8e3d1722028480f8b1913e246c20adccef094e224a07fc05125f902863208f79097d014607f80a115f61ca458c805129022e445e08813097e0fa49d28e0515b621944ac88b50bf603044009483041e0d2c1cb9340814303fc028881301422cd4545815b17ae1ffc73886110c2e2b6c25f934f129e20544088c2282b703fc0508b35151601444098a7b1e1e12fc28093a3126225cc496881300a23c3c6498a7b29b212fc0ad8bc0814301440508bd71dfe01447878ba31026324c53d94d9172212fc07f8bc107d22b6c638901f121e2c644ba8c8d02b74b444618d551379028640983e901fe4e940288bc11442080c3ff88010bc2184430b861d0696324c5d184bf17222b6c80f8c7101e22c644ae8965121e32344988949121a25d45b388c31386168c7e98631029a0ccc35b80a102fa11841fb82f30a9e142207fc0510e961d448db408181fe204420a821480bf06fc11440519782204c1f48b7d00a2017c6498ba30b2617ac4088815055e087c57d815b0e121d1439c8bcd2a6a2f5c9498e3f12ca23440fb8203116a08d459a8b19197a2a7c6368b6701ce020456d861b1241056e10f8815055e20445ef8bc116fa017c5d185eb10260fa42c98c9300a2056c5458b1905d60a645eb930b204d0a6649687b318864274a0681d9899a377a0adc05110020d2c3ff821f15f62054157881117be2f045be805f174617ac40983e90b26324c5108b3505e2056c1cc81190c362d9c58c84bf17220efc1f88d8b0af62f5c3d9895e82b7017c5d18b3500a220041a5821f17822df42f5881307d22b6c7048c7101e232340ec896516321ecc380890d02b5087e40a82af10260fa402f8ba30b26324c0288753187e3bc44008b67166a0e6c2be41d9991a017c5eb8801125a0e640ddc85b1669020601f85d080bf014402f87bb00b21ee40c187930532094440a8833055e020438487530e8a0aec78e810f127e1f5c0b14081855e014414c825117ae017c3d78bdf0d822d9c5be881301020fa202fc051053209445eb8b6716fa204c1f48811102a2f7c15786c100be020663e93a50ffe) (ReplayFast.packedGroup 6 0x69c0a088c4833f015c0b18acf01821674245858d20d6038c4ac87451eaa24045948ea72295066e02b8163159e03042ce848b10260fa42c6906b01c625647aa89011652317c43f4163959e03042ce848b235a204c1f4906b12b2240443f8bbd103e0f241758f8d0f022bbc4208bb681c7011c5678b7103e61f5202bc59d103e2d6c02b8b0d01c62b3c245816325f905ae60685a682c70d8c40983e9023b360c43f40e380ae46445de8b0d16b61674a2980e302d61d140b1943f0d9a39c45dc811d15de2ca44b282e9121a28a20b5c59d00ae2c348c88bbd28a6038c4098e1716b60f2c5b88bb702762ee439c8e7111c62edc5868aef16520ba447686bb0f0d038e128861528ba038c40a82af2ac6027c4824163a3222ef440f816325fa09446694163a3222ef42ce945304a21884836405780ae46445de87450247138415b906c80af2d6c2ce81231c7a2ee41f48e1723222dc45db813b177a1634387859d181a28242708aef10ea2b3c245917b007e0db44aa819f0f121e2c49c805708cd04ee5cb805d1389048e2ce812323222ef468b825118de0e4c31041238b3a2edc0158c04823b0174a9e4103a8de2dc41cc81170b3a204c3ec8801204a474c2258b9700ba1d145dc8cf714c625844c68d4f0f0d03fe0ae8b28812346a440891fa80df122c5638ac915a215b4567805b8c864f82028c33112060482027cb2f15822c846cb8b2c803b2c245ce8b9f164a2bac5cd8275146900562c485ad105d001607f8051042a016c00a802b163200143a88b91009e2f345f68a211f522b6c7878ba323c22f048dc801d15f63efc2f495290ca90076a398214802b014400282150ea22fb400a8b19191a498200ac05b17220054a6b8ba31c7a01445e09319097e02442c6804f179a2f5c35c8005042a2fb417d801d15f64a243888c7f08fa01bc05ecfa924c101be5e08b9114422b6c28280c128f2253c44c8c53097a12e480c832c803b00545d1805b1c7a12fc5e08b9100a202442c6804f179a2f5c35c800517da4bf47028adb0a0a256ca3c894f166a0bac25e8b4f18e6039c9cd4015803a0014308805b1c7a12fc5e08b9100a202442c6804f179a2f5c35c82150ea24bf469a880715b60e0400a9478803b00143088b191a0203fa00dc6b90406324417484df003500561748b34800b001405e82151e3a005400e804f00b62e448b08b7d179a01445f68ba300de179425f89c50f2e2f5c2548f4e817b016c5c88051003a02442c68005009e45845be8bcd17da288456d80470bfe02f458c85bd27de03042d3894f12aa25646298c3310fa085c5eb8123293e1ae438787dd05da0bbc0e381d506020bf45a7810303ee21a464386ef17ca12bc3d581f30b12142c5b388f103360ff4167843e82070e1413190e30ea64b4205ec051000a058c002837b16fa016c5c88adb0bfe014400e80910b1a013c8b08bcd17da2f5c35c870f0206262405e811d248207dc43484e117c9047600e8b7d00b62f5c0278bcd0e1e1ae408e40bd803a2df402d8bd7000a013c5e6870f06f61ae408e8a16802b016c5c88051003a02442c68005009e2df45e6813b169e05ac05e8bd703762b6c2de85ff06f60054a3b8a1707ae04a40f741bb80b62e44027953500a200740488bcd16fa05ac57d8727017a2f5c5f6923512f22e8c002813b169e41f407140bd82d6016c5c88051003a02442c68005009e02f42de81bb0baa2e8a0ddcb7d00b62e442f2804f179a05ac57d87272a6a014400e80910b1a2c6425f8db482d7001410b8005070a013ca9a8051003a02445be805b17222f345f68bd7246a1c3c4bc8ba302d618540838ec90cea21ca0b5cb7d009e2f345eb870f00a22fb491a816b163200141c2805b17220074048858d22c22b6c02385ff0182169c667894f12aa1d4c6298c3320be422ca4f416b800a04ec5a78051003a005497e4163a30246c209dc051003a0e8440e411d838e12fc0e040bd809e00148c08cce80db2e445e084bf1a85007602d8e3d00a2013c0028279003a058c1c38d1723610076002805b1c7a460410a400580b6001471e801d00a24bf467891b0800b001400e80510c2a46e402d91e11746013c5e68b7d043e2bec3938b35172212fc03689c509522f5c8d8802b0e722c649448ee705d2071200ec04f179a2df402d8b91166a087c57d8adb1b122c64028801d1c7a205c0158cce803b2f040278bcd16fa016c5c88b35043e2bec56d8d8916321c9c00285e122c201445f6809125fa12fc1c68d4312aa30cc49c8eeb1c6e00ac5eb949f1c16071c08e8b4e800b001400e80bd141e2bea05ec01d000a2cd4027805b172245845be8bcd04621c9c02480bd05d2074c09d816b16ce071496887391fca07dc0dd41c5979a2f7ca9a8fbb05a506ee0278bcd03a60d3c174805117da4114482890909be1024a9a8295048105ae73a80048277013c5e681d3069e0ba40288bed00b62e443f6858d1d121b4c5d98905130a206c48082af061a281c75080b316ce039c09d40bd800a231c58c401d96fa016c5c8801d0bee2f0200ecb35003a2bec05e8b1911e62aac96840bd80b62e440288e3d012216340278bcd17ae2df417484bf27c1007602d8b9100a238f4048858d009e2f345eb86b9000a2fb459a91610462080c4638b1905120d3c0e24005966a013c02d8b9122c22df45e6805115b6)) (q (ReplayFast.packedGroup 6 0x1cc56b95190bc626fc6468d010d7218843a58bc8803f2054015400b805620440d08745000e27c40914007817a024c015881307d216340018657000e02940058aff1622007c8368745102a36dc40085e10c2a41cc4088b0506962afc58986c1134a4ee446f847520a6388456f8203007e1c7480b86da803f002c274800280170294015806f1c42024c00387d904ea2a3c001859d29362044014881307d2163432b87f50016205400f82af0792360c3e286f50c76170456080c301761b049988d7b277223dc257853b0b8901be0528007012600ac40980030b3a207c918906d102a36dc30a83f5012100a605e904f014a001c05e80930056204c1f480030b3a1f647108a8f293603fc569400b902a36c2003c0a5000e000c00580e300e61d149fe94228017001c001800b10a602f4039874527fa413a005c0030bc6001c02e8657001612d43cb847510a63f74039400b8006038c039942b0e8a4ff49be4007812602f402e802b10260fa42c680030cae16748c7802900de2bfc58889e91612215c9e680f124f225744b28931129224342d285a30c6202dc230853300161b2c7108adf10560d6c101800705e60cca005c02b10260fa4001865700ba1634014809300de2bfc58493cd12ba2524318859d231e24c42d185330b4a02fc05b89e9017a4d5c58784df137e0bcc3c5800a80df00a42ce918f012600ac40983e900de03fe13a811c80df00ac40983e90052000c802894f097a01742ce809310ae5304710806f13ba2e62037c02b10260fa40148003200a253c25e805d0b3a024c32b858d017a463c95a88290d72331ca3c4029812602f402e802b10260fa42c680030b3a2b045698abf05d200a407f8ad100de1ae43ab84df12ba215c61f94c081ff00a4710942680532b2c05e8ad3012616748c7805d0056000c32b80290d82204456a402990260fa42c68ac115a6278455f8abd04ea00a410182e9284a137c3f988cd119636a49dc895d12d6253c25a86830c6216449e388110a66001c3cc8ad5113a09b4134803880530ba4a1286b91436074c26f87f311964ee425c88df12ba2624480894f090a1a0c74793c7005102f60528733017a32340859230817b1ccc07f805d017a024c01580030b3a207c09d8c812876214c92187b31c02391a09dc13b017a167407f805d0126000c40f839d1a2e214c921413b817a03fc02e80930006195c0528e2122c6215c93c40ff805620440d0813b0e82282c09d802b1c4203fa09dc0a50e6604ea0a5c7b3059a106420b88351886447c08888aa827700ac409813b102a0abc408859d017a000c0498f0f293632342e0881f204a16a43d98775036104ee0158f0f01ff094491840bd9dfe02f4015859d01c601cc3d98739059a238c9e9883729ce04e4a0640e390a6000a05ec0030056024c77f88e301fe20543d9873919e242c459e409381c6024c01580bd0207050409d8103106d050689c805882771efc3e08183224e4502081c93b09a20cfc2ef40bd812600ac001859d017a463c409881f10ae4b448c08d170696205426d40bd8702328c87986208127040c1bd80bd069600ac04980e30b3a188404085e11026000c40f881510ae136a081c02b0126038c2ce80bd0c42020440087512461038e015800310a6038c33140ff90a601ca040c20f0101038e1c38efd00e502f605e8ca3005620540158cbd1026000c2ce881f1de21ffc741865d0ea2024205ecca32461024e04980a58cc600aa04fc01909a9024e04f87d90125027e04f802b014a02f43a5892d16c6204490140bd80562044052809f017a388491d40bd80061674a4d80a5013e00ac4098e43247624b440a8ca30a3e0abc2e08775162a1b9c1b38af6814b215c001409f8056204c001859d103e52c43a28f551b6e200478e834b102a024642b856880af2c140608ac680572254001c003043646b4001c0571b6e00ac5e1859d000638f470b83e900ba2e5c02b87510ffe50ac40085e1159e02441a58b5b013e0dec40a8b0d265233a204fcacf172e167471e83e9221e28245948c2501e24f34a3084e112ba259457790c912622524486814d2a763504318863306660fe405b80bf08c20bcc2ca814a8123443c048402b8006167471e8e17221e017402b87510056496c048cc8d125a03fa015c81f0179000e02b87510006015c0158bc318de310c27c89bc8057496c2ce802b07d2443c02e8b9700ae1d447d48c8d187241ac4a784bd012100ae2ce910f00ba2e5c02b881f1026206c01582af161a027c4ae92fd1f52463c048c7511f522b3c6a3892d1651015e2ce805701220e6409d80a51a2e38f2052c0570b3a024470b87d9027616740818c0d176e038c5b891d3172e017405287391e2e1e5a09dd2990207015c0488399103e040c77e91b081c7015c048839925fe3bf4a0340a58b3a38f45dc8e170275024605280911779029602b80a5161a0e342ce848b159e2dc450487cd13e2345ca398bb7181a32cc71e8bb915de0fa470b86b9007e16348bd8c7f129e25540e381cb0f1224e46f4855120720abc385894a814b011c2ce848b159e015c5b882fb02c6066c290819f146238f440d82af26520f2404f88af120a02945948f55042e2edc0718aef0fda467a052c2fb1462206c99482af018210bc1a889ed08163a842018e6111ee07dc21b89a31ba62bbc6658159014a) (ReplayFast.packedGroup 6 0x299c2db8d2d1036203c7a280191032021421481e1127e064408841e1810a206c40785b71032080469e811193de09ec36e83170775037e131820101be3a640f0827d022a08b40888087032a135487d422d8c1a32220f0c0df1d321834131820103c2344c72d891b0221078606f826b03c209dc40d8e99102a183413182012a2a08b4044808509aa1a8c2eb426b84d6098c40a8e990c1a01ac24e802d1a2509ae06f82630402205474c860d14ce396c48d802d0221037e306826b254a16d406f866b000a20549258c7c81bf09ac95280df0c1a203ca4240df84d64a9430685b704c6037c63e426b8c1a098c49f85db0ad63a6426a426385a609ac131873304023e6c772849518fa023a04dc09b0e0d0bd649b8ccc85e701745018b9685a732ac16942938c1a0a4c2db84a108da1e12169c80f102a4bf2135c80f04d60012167c81917162e3440782cd8eea0012006c00d0002001215dc83d00090a562c9928f0b8d0a4e30694fa851b2034144c1a10009080640a820084d321745cf420184d2080213cc00123c509d600280010e42218c5e2871715e109a6134838104d63bf48d6426d830e06ba135c819034109a640f92610a41098e4078249800a205410f4239800a087e0018e2684372c345c28aef16e24fbc567421586222e32102c0030403203c00241f3855e2d320ebc52117d5075628c851510cd02e643880b8839311d43a486d6838b0d1404a8e4483831d245a241bb86f227dc4ce94a8836313140c141a7936230446cd8d0e833f0fa45d88ba71086149c3678bb4833751ec02c416386ea0d020acc981065d05363bd80d38ef2114205cc0b901a504f645487fa82770b841c48452824714fc083823917fa44bc2b385de823b010c3fd40d38b6616d424b80d300d503fe1708453049e378c0c487b681ab013c599880926ed031602793771665013e0628b35009e03543318b3681e7033c402404f809e2cdc06ac0c5069a2cd2027c0d5009e3a64590404f818a2cd45948813164e191c36580d50b3a03fc596804f15c203cc560803f0e3a181408e874518fa2c947b98a6b096a425c4ae8961129224e43188d6f1ede122438e84b50c0a1b043b18d04823b2cd44088c1281ff2ca40918b3100022cd441e811d166e06843d980fe8247048c4298b2882472cd4404942f16510476594883d10222cda07fc001166a000c5918739009e042c7cd8fd91d2a42d4748899b1d5e3ba2027c04f195604f2027cb29009e2cd409e947310a62cc2027c0ff1e06013c4068f72809f03fc7818a6b027a03fc7818b2500022cc4079839710160ce402740ff827a2c8c0018b29166a00041cb8e21100203fc40892a081ff1d4ca178b3081e7035473f813c81ab2c8c0018b35018b00045948b31108e202459b40bf8d8248aa05ec753066d02ee3af86c11eee559c5ea4099901220448e680c5101246344088bdd013202fc53f8441077a204c5f48e5f177e327c419840f082a04bc5998b4d26c615341f78bb1085e02f45ea80bb0d3203545bd8ad901c60a6c57c40e384061c74523835b007e24144848911081226341d983b1048e45fc0a3826b0de502ee50e8b8f0b1a1fcc46788cd123232b405d40d58c1e0864213938907da157c03a40c590222f74404918d106629fc9b186c11eee2f543988f432acd0266408880901322f548e680bd901246344198a7f1b1a1054057409990222f74404918d17d220cc4098a7f081e2d3420a812f16660fbc8e688230efe026456c829b15f2291c482891107660ec413880d4813320245f488231022473453f83ef26c6103c5a68415166604bc8c688131cbe2f744198bb1177e287404c8b17036e25744c480bd171e35845bd90971742183c21384a90abe15940e440bd8b1a4cc405e4099901220448e68bdd106a2efc64f883314fe4d8c1c591cf063202640f581e3260a0c7c265911c8133204c5d88ba10b2629fc20a88dd081e2d340978b3326c615341f78bbf143a2e3c27e8bef09be1fcc46788cd1b524ee44ae89250af6117c2e3868301223dc41e980f30132227c451807709fe1304102828d1139026653f841516662e845f788131762164c46e840f025e2d3426f895d0b8e03cc5df88cf124a3dc4656809907de287427e88cd0af626fc414842f01c603144e883c910bd038e5f784fd171e2ec45d0859311ba2efc50e84df119e23344df895d195a24942bd85c7013202447b880f309820f1406240c384de218205fc81317622e842c98a7f082a2374221840f025e2d349b187b9017e4c2433240bf877a2ec41f78a1d17d2397c466857a817b1fcc466894f123202ee2c683b3076215ec0a28147029209ac13782710cf21aa423d40b7971e16344d240a586e63bba049c42f00025152048c5150c9618c2037c60b1e9501560018b55246243dc40f92fd00062d54037860d16ae2d4c5af8b5b10260fa484b895d00aa21fa037d23128a641b440891de808320ac5e2402b81564c5a00fcb1301822b52005c6bb00a5001e1748bd300e62b5c5e48af703a61ae4149914a8007207c003800b0006007c30882ba803f002c04980e3166202f45e98003000e00ac40983e90b1a029413e8af7291a080c00f82af05e220441488bdb0d823cfc900402991020102001c00b000e02f4049802b0006207c02e801f10a60abc40983e90b1a16745e98b9f1662))))) (q (q (q (ReplayFast.packedGroup 6 0x4941f8928325462d8487b87732551049644b8097055e013c178810b01d630b4484898d02d604940c8416b9aa2207c000829104ea356a092d0f725a1045646a86450c6903ae05480eb00260014a1192d1022a09443de41159e1e001400180eb14f62e02075c0eb01520642075d43701d6042e40887bc81d703ac077ce85064103ae00980eb0bde17ac5628ad5158e08b47cd919314c503ae0cf85bb021603bc10b837b23023e745158a33016601fc22e819303ee278c00992371982004c97b948903461dcc0ce8af714322de401f8125116222b42048939097a09141238d6f1ff2072c16480ea81df042c04b801300f616ec106804f033e164c15780ef045a2d84aa28ac481df013c0cf8593002601ec2dd80ef1a8e4acc3b98a628217067c2c9801300f6042c08a804f01de351c4f140ef802616ec04b82af0fea259448682a1108e03ba08ac733151503be6dd81d68027004c05ecdbb0f79004e0f08001000a000c5c280ef017a045c04b8b9700ba4bf4409819f21ee004c2c98b7106f617cc3954013800200140018b8525fa43dc0778013017a045c5ad839d022a04a639c829881df03bc3de4113946628b472240ef81de2e1400180ce81e7285c0e28129015503be0798013017a045c5ad8097197e20044018b970e12178430b8b711b76000439c8745000a2ee45db805d0e5638fc08a81f718da044c07740f38f7a204c0cf85930b1a2e5c65f8b8481c31e0400240138f7a202407980e1002600140018b8519761d4c8db40f381c2004c05e8117012e0e4407980051e062e145138c3911fe32b43de8813033e520c2c6848b02d503ce0098003170a183484c929901c3004c070874d000a000c63e8b84802709dc3a9880104ee00040028013172e025c1578385072203cc14b4277972e004c5dc80bd177a09dc3de8813033e164c0678b97012e0abc001805d170a43e45b885f319ee25740db8781161a10d45db42778f7a02f408b8097172e4aec48588d1120a013c409819f019e025c1578003036e0bcc5c28b0d2a222dc2009cb97017a045c5ad8a09012e0abc3a087bd1026067c408859317761ffc10b8c950bc2013caac92bb26522c3439580f1120a242c1df801318521a1448888d1170a0ec41d9948104e205245b88fef0ff102f605e800114c62d6c3fa884904d720240eb41439022075a05ecacf16b6001405e81431772000c5c2861b107502f6567800500062e14a8a80bd04d5050e56780050dc2050a135cf9114c5050e0018b850c36025c1578e85118e050a08ac093172e2ee45b88b0d159e12d42f98263177a04542f984b51026067c2c98097055e170c6cb895d177606dc134c80b0009098e409819f0b26025c1578001000a01740db94ee8127098c42e809317a5098e131822d04d1098e42e826304d608b4531426b9026067c84b8961131a24e425a85eb10ae0014000948d15ee00fc277880b1d660a446b8426396f208b60008857000907860008005022207843a28c7c8403051c1da41e18002001433187bc833b298c1b68af680fb204403e819d03c218341008803072e202457a82cd15ed08060f082011e063212100d2d103c31834000906d0511067603e8b9715d606740009473284600120cecb9d173e060640482cc822b0174067407d902201f4067c809000901f61188323012e0abc03e8b97019e2b3c73f81150287558c079cb0d036e2412067c60d134e080c1188097055e0c8c08b80cf085e06741d440cf96e200fc1ad81170c1a269c5dd832316b6050c148906d01e501f6101807d03c2045c1ad8857019e1c740c041e18c1a068442b86cb20da298c0f0898917ea390c73f8b6083c3298c04b82af036e24743ba81e0833b41b40d040cf8c1a080c04b82af022e0d6c42b8181007e033c5b08d011626344c0db8e5b120a371a0c0c60d012e0abc1788b531a02344c5828e5b036e26d2067c323100a18340a1829120da033c8ef41438406025c15782f124022644473890d048a0ccc0e380e7045a2fec0d0407d973a2db44d6807d1612215c5ab877505b62e7a06fc2f1033a03b420081470666241c447407d8d82080c1188097055e0bc419181b7069e237c482898900fa30b46df92af0aca50745fa81811cfe12cc03b8acb11de00fc7d140978fea203c0028097107a20540eb409784d609f44078005000609dc100804f02860ba406f826310322e5c5dc8bbb170a2bbc36090f71cfe2dc404b8ace84fb203c0028815235909ee404883e84ef050c13b8263101e001402a947304f5050e13b82630402037c027827d00020014001814316ae2d7c58187bd16aa138440990f7022a2b947d68b5310562b120a1c0df04fa0004002805d0006098c40c8201009e0b3c40a8d01191a148471385e10e121d4441e91f9172e2ee46078bbb159e050c5b842cf84fa51cc00080050006098c10080df009e48145888b0715be204c73f90f7111621ba152c1330a4909f6407827b902a46c213bc42f04d720543de42498002465a102c95d212d07865e38a1f15a9037e40c80df03c2203c06f8819199d0786000828881bf037c0f080010491078610280df059d0646002811180064fc206fc60d01be006424a8f4514ce044436b874503c2203c0c841e180d20a920c8c9270ce5044630680df092a16dc10088151036044486085670d45044606f84950c1a) (q (ReplayFast.packedGroup 6 0x39fc0074081812e0abc02784030c1a4ca4586800709ba003c5678d13100a0d4472d85b101ce0a4c19884a7120a24240db898d000a202ca52404d833e020400e8007001e025c5c28b0d17724ca45cb8bbb1cfe164c25a8acf012635cc003800f085e025c1578bbd009a00045778005036e03ea049cbb9000e1374007842f134e1c540268aee810300740cf8007001e025c1578b85161a2ee45cb880b1cfe164c0028acf00ba06dc2f9895d19ed00760cf8007012e0abc001858d000a000400e8bbd161a2ee438a8081172e12d49b288c08103001c0018005000200745de8bb90e2a025c9948b0d001e16740cf858d09ba0abc3ec848b159e30e43ee8bb71c42202c57782cb177600fc1b383810d824cc44d288ad1312048443b828a803b000c002880900060014290880b108e000c00280010b3a067c2c68097055e2f4c10a8b1517b64d544a740138006211c43140078026001c5b58003000a000406e4007800e007402793bf001e0e044008ca30e7e1844040401d8026001c05a80930ea2202400e4093a82a325c4148f21001e323404940b5801e001c414801328de1d2c547892d191a3c840278093819e463c04b82af000601745c08ac9160e02a46a340078026001c049801b0169024e710800e800f004c049820f001e24b400380bf01d638f42258521001e1d4400e88871cc6042c08883e307ca440c08c83ef024a202c6a882912121049604b82af05d622349944119801e0e041a1826d1b0904460078381104e047c881806905c5042e8c78e3d0896067c007838106820d141f780e70216044484488852b31044671e895d121e24c44e4813528b60852085ce3d033e025c1578b8111122c1c175829481d7003c1079449083902fe007838121e5024e0098007012602fc0028013043d02fe39f804f0a42004c0078097055e00044068887195605b43ff844b1cc6053c4238cd7159e54a45774093800e003c00d801d110e36ac71e8e630896148404b82af009e100c17884df212225743cd8e9c800f001c00dc0010471001e00780931e1e38f40cf8521009e18445558d01123e16340038847161a2bbc5db81d300362ee2003c0071629024e3088ca3001d007600280031bad004e00980bf01d600740078f0f0a42185c085800502b620f4049410b801e43dc78785210c2e025c157881f101a202c7818e99194609d40cf8093009e19ec9278011108e28fc57b401d94f603ac2908617001e43dc0858d010039042e007815b21c9007604b932b001e0abc4058e7f19462aac00e40eb8c2e003c3ff870914f63a64a2f8d011946013c87b88110522493c0758af717920c5458a40eb9d3220448cc880901c3214c00240bf8026003c5b6860d017e328c02780dd18de01f45ba40dd817e20445bb818116f102fe2908b71107a0014000884716f1004e0098b7114f6185c00790f710060e041cb838d1d32024c409819f0b262ef45db824310160382049c00f21ee185c4018381012e0e34839804f072e0d2c04b82af0a42100c5de8bb915de48fc50688c08027004c049800f0c2e328a049c093000209ec5bc4093801e39fc05f85bb000a003c00980dd012624b4289889481bb001400780131eaa214c5bc40bf801e51cc710809384420012009c00f1cfe013c0078097055e1fd400990f70c2e024c406880b1d323404401834b017e100c13540bf833e013c04b82af05e216ec66688e1195e464a049c617001e43dc04b82af0b7600148d88813033e340442983268027013c0498097055e0bc403d87f515ce004c56389f901e20d6c05f819f0b263fe4a94895d12ca075c4a4890d1ee230bc155840110222ddc40480050c8e18c43bf8038817f204c40682bb0a41024e0079473072e0ce45bc883f001e51cc1cb833916f238840498b72815306dc4ae409b80fa2e6a047c6d7092a023a049c781019d022e25a85931b5101563588114801f003c3de40138bd60492007c80925a20004002800327e2004c3de873921ee31f40078ef10251003e000800500261ce43de8c7d21ee2044007809b049a0682009c7bd01160004002800f0026025c1578813033e43dc05485e10c1a186c02a8ef1009e50a4823807d0b2612d413189d280ab003c009809300aa27fa054c001000a41b4331408b80020642007c08b0726003c00087c3000a02a4088400f811603ac0078e050726279c87e400f81160464054810b001e00140018e0e801f077438480a902160a44045807301d6004c932885d001e487443a8b5706c202fa054c08b01ba543c024408b8152022c3de810b01e7202466740a989c202a2045c0a901e6011c3a69403011502f6409819e815303cc08580eb0026025c15780a9000a02f40f0816b009e0bc442b904f16c21b04a84416b821602a400280bd29620682092c5ef158d03ce09280f30e960e44a88855503d237d40c84125824a000487b8190824b03cc9688e991012070a079c0f301d62f14085828901d6042c13c40f381d6064c0cf81250b3a05ac1bd820f01e505aea328193033e04942c6810b009e03ac6a88097055e0bc43f9890d00060014000816a8327042c1464125824a4e7c0858b8b170e06440009194824b18a408580eb012e04941c8951119be357c56485e1089639acac44125821604945748af115ea43dc76d416ba6b64d7c3b99342824b013c04b82af0216) (ReplayFast.packedGroup 6 0x3c001800709ba00340bb8153191a1384289804f071a345c04d40138002001404b82af001e000c00384dd001a05dc0a98c8d09c2144c02782f1071a345c68085e100ba27c400992b512ba20447b24013800200140078003000e1374006817702a632342708513009e34042f0805d071a345c04b82af242201f2001c00f001a0e34003808f002600044f88c8d09c2340468b800510ea1c242f08e3d000601742258b85170e2e045c48e3f03ee057c54f88948027023c007800d071a001c039802d101a323468083e10fb2112c38485e10102148400e80910e82004c02986b925d1004e040801d0a4202b40094091801e003401683e11a02023c1c68090815b023c016800f001a0e3468083e11c4202465ae81330635023e007800d071a023c001800500020b5c0488e21065502460478003000a202404785210122004e0098bb681230034007808f000600146468521101a067c2c6800709ba1c241f0848b071a014c35d88c1108e0004117408f803a00040028e27001e003400e8001000a27c43314051850e1004379401d8fea2e3448f81d7102206045c5401b877a0132006c00709ba007405a800f015a1f64245880d033e0034655808f0a42006c04b82af024a553c48f858d017e202c3999025125a0d2c0278c4108061b6424f81b3037e1f24381829f0952024433d868b0d1a15644d58a09187213dc01f817d00a211dc07485888123003400384dd003a006c0478521001e02d4655880d033e02b43ec8125123e02fc399892d1882127c0d986d9038e013c04b82af080640941a5880b05221634aa7848b105e27244e3895311f6252463a8215037202444238efb0cfe2c3205fc58d2832211c10d8bb6815b003400780b5101a023c290801b003a001c26e8097055e50ec056804f080633344238154815b003400780b50036001c26e801d2876328c3108073015a055205ac08f003646c2047c01b003a0206404802d800a000c46b401b801a1ce400e800709ba003c68b8c6f125a0e64310814b00360076006800f012e0abc0168e7f003a204c4068521000a20f404087391a2e24b49028b97159e0d2c0278211120a4b22040c01d101a001440991ac803b067c00e808100020014331800f001a1ce4496804f0002001473f802d000e025c1578521240a20f40db8acf12ba0bca040c01d001a003c6558007033e00b404b82af011e328c2f080b5052202045cf8a6314322c5457b8bc904262f6c2c982eb27221aec00288090a4255448488e772662233414a84ad096210144e388f7132a25343488eed0bb902060568080816b202c16a40ad8fea214c423826b0009023e00e819f005a025c157804f011e202c056852108060bd2056c19f1012023e027800f1cfe00b40038097055e00148d887cf00ba0c9c2c98853161a2b3c0db85f31f41020600e9198809b047c413402d801e183401680051946013c00688090a42025c1578403000e137400e8803069641cc6378f031982202c148880d033e553c1538011108e19ec4178bc9138e1aec76a8b14805b0074331800d0c1a31bc8d6401d801e0034399800709ba388463e892d011d0036003800f001a204c4068e3d0a42001400e94731cfe00b40268f55009e20f45868bb9172e0204577404d801a0074016880d000a02b43ff805d009902b6007800d101a204c00e802d1c7a39fca3980050a42001c04b93990cea0134651804f271a481441e817f172e02066418ace809b001c26e800f001a38f400e947319662034409802d1cfe00142908097055e17849c69205107a05fc5048b97159e2edc1b38a43096a1a9c47b402d9c7a003c73f80ac803b249c006c7f5033e0074026802d160e020405f80b50cea19ec33c81d71022033c079800f10220032067c00f102247f45c58097055e0bac5c48007085e38843ec8ae915921c7406787cd00023d54002804f02be06dc1e480e313121bbc1f79324819f2e2c0c08b8c817f0134016800f0bc2001c26e8e75293502d600e804d005a02d405f80050cc6007401680052412013205fc001171a099c12440b5803a01340168b0701022e2405a80050002202400e802d171a20fc02640b5960e067c003800f085e025c15781b711be24d44c4920910221f6471085c115922ba43ba871d007e0d9c5c684311eaa013c0af941d01be091c12281cf0de5020604b82af05d62e2400384dd08962e048e98e6b19ee25744d281b704d22e2a016c7f5016a075c404800f0fea02d40eb8e7f005a01340cf8097055e001404080bf009e033c5888b9b15a606dc74f40cf805a01343fa80b503ae003c73f8005010202fc0279473033e001c26e8097055e01f42c9909712ba06dc4378ade81030134429819f01020b9205fc00f125a3bc428940b5809a0aec04b82af016a013c201802d009a00044238ccc816b067c026867b105200b400384dd001e02d4000880b125a1c244238b9f0b2627d205ac2bb009902060038097055e2c545cf81b7040900b6007860d19460204016804d01021484027819f0cf6183400384dd1a26396c07382bb012e0abc20180011016200c148834b1ab220ba040c60d0b76001c26e800f1cfe20446518c7d1a26013c40283eb00fa20248368bd11a3a0012026c01d000e137400787f5009a16ec5c28bb90c1a02040eb807d1946013a040c60d001e02d46518080816b))) (q (q (ReplayFast.packedGroup 6 0x424404800482131ecc0f095670e62427411186d728d2060c2369239021213cc45c94f4852f025c008800f0f660784ab38731213a088c36b946908da0a4c26981831bb201ac0688e5c852715ac89141d99012204449d84211066108c14980970022003c87481d8852724ec2118833084210544048811052643a496881d9aace1cc40ec42938342471a148c949097a11a417c8f711f12075402a428d817e026c3b9807285031b043d08c5c83cf1d2416e95210fc60a040f3829c85030af4140428b8f6636340574171961a02042fc860302e10a265868081109e202458c4287882a4d3469c81830f26043c1e695790bbd09f63dc8d388177023404885930d0e023c06e86431b961e5c9dc894f095209cc05d8793105d09ee0838bff05a23b2213cc2eb27b509de11186d0824729dc15f8bfc8033006409140ff8e7a03fa118c73b046103d625a80f480471cd401142758c5219ca136c629103909a631486a284cf18a433742638c5219b212cc6290a59094e314852a833f18a434e415182a2067a128c65f033d0936330819e8493148c0cf42478d2e067a122c80d033d090e40d819e8473006426790be803b1c3c00e42338e220c52091c379024503fe1c480fe846301a437b415da21e057207ac5f101e901b6314806c845f164c51e40318e7600c2116c37f09c9002630780088203183c08042218b2625b20a0c1412211087e0c58d7c84371d2482a40a58e5e029210bc0691481008601082b0842b1cbc27342138946075a108c72f08750326064849880c31d0c0304025804a1e3a107c14b000908363048d4a84170dd498b4205a2de025a0f0c7b32169077e3348f9483bb494404b41dbaa9203720e7d53900e5070eaad81f2837f4dc40f941b9a6da01ea0d1d0ed0121067693e807283334c3c0f94193a56e02fa0c8d0dd012d062e72681d683033944070417f88da462a0bed55f01c105b63db816c82ef18fc0cf4171960e3584582416d8e7a0dc20b5cb19012e0d945b3400da67a0032000c0011ea5026600080988177000405d40b7800202da0afc00111b5056e000894082ab00041ac4153800222f20a7c0011255052e00081708287000446e413d800223a2097c001025d04d60008626809700040254133800229fa094c0010c0104960008ef68243000431241198002472a089c00109f504460008f60821700048e140fb80023cb2079c001218503be0008d4c81d7000465040e98002327a071c0010c3d03860008af881bb00045df40cf80022872065c0010c4502fe0008bdc816b00041cf40ad80022cca04dc00117c5025e0008be8812700045bd409180022e82047c00117dd02360008b8e8103000458b407d80022b6203dc00117a901ce0008bca809f00043ae40418002023200ec6b90b2600dc2f884b5003900b62f884b50279007626f81de802700045f48813033e19d402c80431cce2e8a008c0012399003e0008fca801b032c058400780024722002c0012319000e3dd818280031fd400181430006202c000938e800700140068c95000e0004667800d000600140778001001e0e341ec4007801a00142d7800e800b001c0008bd300222f140098005101646ba009c00700222f140008d108023001c000802d05ca0012003c001000e13743708011046200743ad802d271e004c000800709ba004411886e1003a1d6c0168005001e0034001838d0fea075c65f8b9f102243aa009c001000e137400882310dc200743ad802d000a004c38e800f001a1fd42dd85f300ba01040eb82e7033e164c4158cf7009e258454f8811131a07dc1598a488083000400384dd002208c4370801d0eb64e3c016c003001a003c1f08768803b003c646800c80230044009c0130a420004531800f000639fc4238ace80270004531800f000639fc40480e1159d0046001800f001a0e340088013003a204c0cf8593197e2baa00ec01315de000441f8af6802700440078e21003a004c0078e21003a00042c991d5033d0076000800f001a000c1c68813033e20242c98cbf21c9004608b86e1001e0034001838d000e1374008801d191a01f465f804f15d62a7c20a825321aa046200ec01100271484000800f001a000c1c68cbf2895004608b8097055e004c29080110806013c00e800123610076007800d04b23232009c001001a20240028013003a1ae401684350f1900b60009228803b001c25a85f3001e00342dd8809000a017467b8961131a257464687091026067c4a480130c8e18c4aa38097055e18cc0a38da5183604b411985530415004e007800d0b762024002805d191a1c24003800115de38845db86b90331004600385f30dc2004c04988290002001c8d88011101a28f40cf401390520004003807b2176243c8d8801113923e9a000c01300020014007800d13e2062a009c00f001a000c000800502a6067c0098521003a164c452401d801e00341c68d1700261484000800526d2003c001800d02a6004c2908001000a22940098521001e003468085e1191a1c240018001000a054c02e838d1a2e001c26e817709c227c400e804f0226076c0fb8e3f240d007600384b5001e000c00681530a4234042f08001000a01744f88097055e0bc46d4883d0d722eda009c19f001e00341c68d170006001c26e817709c232344f881530a26013c00e859300262b440208af0803b) (ReplayFast.packedGroup 6 0xe403b819e80d304cc1f0818d1ce6091407f882702de099c03481ef20a229dc99641b386960d9c75d807c833f075c3bd86bb01ba067c3b181b3119a25ac12286430c6106ce2c68244833f0374067808704890566138815882c71aec13881cd02b3081c44e40878b1a190c466909112d6101420388d90c6101de1d086cb0b3a02fc0eb86bb019e1fc409782eb010201dc000813307c23c041ba818d104e03ac122864102de099c0848069138e20bc1f7816313b64142027c0e7020e013a03bc6cb03ae1aec09983a1025e0bac04087f10b3a037406783e11e020dd40c6882701fe03ac122864102de0424133895d00d241440f78345265a039c53b804f9e5e024201cc1d90d960a3400880bf011a04cc40781f3009e00e4413887105be01dc09782eb0102473c1ba804c80ef1b2c1468133011a004405f81d9009e00e4413887105be190440781f3048a03ac0eb877b0ef21aec06e80cf00ee02048e7804d06960dd40568403010e20bc4e489c7122225244c98055119a1dac14b408788060b7c3c982990fc62414118815880ef1b2c1468011026602fc0ec804f0072209c320808d101e07cc12280eb03ae1dec3bc80cf010e0f1c22880770f4a1d9414986ab0b5625bc0a38919077101de413887105be19a440781f3048a03ac05f81d70d7601dc39e89a928264244497825a80ef033c40781f3078e129417d882710e20b7c320824501d602fc0eb86bb033e01dc48a8911132e271c3b785171489067e122827107460614848407783e602fc03b8517188e26644cb8925139618d41d2882e80ef033c252845103e602fc36585ab077205240a38077053e48b40d9818503aa311ca978630810f209c43882df0cd2190440781f3048a03ac0eb877b0ef21aec06e80cf010e077c07081d303a20c2447e88f7132e10dc49180550a2e1dac0cf41d18696114c1f781d083bf075c06789a903a1021e3d287650526518c0cf4039811a203c0f9824501d6075c3bd877901ba033c1de882507c2020417580390f261e943b2819f122e24940438d8d01c1067e1db83b1028a16aa043c1d30ec61d943d387a505d61dec3bc86bb0526192424884510b5613dc10081471226045447d819f117e08ec83b403985d602340eb877b0ef21aec06780870b26074404884050806101c49780ad012644dc07081d30e4e067c01c891312d6085a043c1d70ef61de40678086833f25fc47d86d31faa0c3a01cc2eb028a0eb4260803911461dbc4ca88fb1b4e0c3c1b38fc6810f0bac35d81d1046a233420284070521013e3658011051a0234099880f03e6091407580bf03b2075c3bd87790d760374067807b0002067c02783bd07c2199404082eb010e02b40e883ef080a101c0ef8235119a0a4649289951ee200e43b783ad0c71077e3bd87790d76033c2c985990b3602440ef80930e1e08b44c4867120be07dc21c8cdd01c108b64a48993044a18bc3158054844b25244888217876e1dac138811483a320bc84889c70b3224441d989d70761021eac18403138e424414889111d8e166c2288a3b0761013e0eb800100f6203c0f980eb0d9602fc413866b10e219a416f804f010e0214ad0866702ce01d438485870a061d5428385b701c228fc056822d041628bc916404f904e21c416f866b00f6203c0f9824501d61aec3658217011238ac38481d1044a06bc02684571a520df41f78081009e0bac859909104b7164c0484225a39e3b2c1bf80810122114c17585932669074640781f301d602b40e88a3f08ae114c0708395035d085e413887105be19a4335807b101e07cc12280eb0d761b2c0c18217044a02442c98255015a04bc84d4255847a45e2112c2df0c1617642eb822501c21c4451f80ad1d9608f476b42258306428470687a91a7e13cc0f89104842f0b7ca098587009e1f9c90d89db057a096c10b419f8d960044146808d026609140ec819f104e21c416f92dd1de609a20cfc6cb00220a340468133048a07640cf81d7000201ec40781f301d602fc06e80cf077a19940ef80930e1e0a841348085032a56840cb82a71bc609540569583080627244e3829104490a9e03d81d7017e03840278a3f02ce02b4226834285434b742c0856f05c2013c3f0429d830a129214cc949122219ec3d287a70eca1d8c1498649092213dc0a386390fe20ee214bc7f10c5e0ee202ac76f0c6209c42cc805485271e943d387630c6a051c0a2886084031d9410086aa852325244888f71028a54c2112c993129224443bd86bb044a1fc417c82f703aa1dbc1d78638844b1de43bd84a509221aec1d883b30ed609bc13881470d62061427b8479095611aa0ecc6cb10120042084c94902121464318419b896e11f43cb41099292137c7e982f70d61040e2e68d3906ea066a01bc103102a2024408828903b2448414b8109006e001408ec7bf0526559a01bc0bd199e06845e695350322029c31e8bdf14422d3c5d1877b0ef204745be8bc10086164c4d989b1006e19dc14841098512204440481d9052e448440a80bd0212333c0d08bcd2a6a064405387b317be2d3c5d18afb0ef61de414c8b7d0be200dc3fd82f905ee26cc4db894912720a740c1822525c23db41a4837921710a7605e8593144254b456d803f1a4e13fc2288bc10cee3dc214ccba30f6602f472384a9023a26c425e916b1781042614481d92242)) (q (ReplayFast.packedGroup 6 0x161c033918704a9022e049809101f6022a04dc809012e208c03d80dd015a02ec4048097017a033c40a81f31ac2024c38e809b0f42145c14085750966156c4c7409b8e3a080c323877d0efe1b0406389890dde026c3b2896f12320edc1d8814509221b12063c77d0efe1b044d28225045a05140a387a30d2502ee04c88090d8202f406e80cf0cea19f433c8837102a057c3c981f301261c743728d5b0b32166c3168989122227cc3fc409fa69a09f40c19141021e08a404f85de816f35843a482e109e21b5a04dc6c10e3a080c8bf86ef05021d8c31a8145028e1a4a006d15d092a183c8ae8cc50a9209d4935816503c60032043c9290ed901de04793b880470044039800103ae01dc00787311dd207843d986d72ace021c2af8022810f266c3f2824b1d5d01de00880730002075c17d8037001e012e8b187311dd207843d986d703c645641139567023a53943f2802389e63af2007c00103ae003c4048096800300440398829000201dc040802303c6012a027c73116ca1b5a011c011000201dc04080731052008c0f5804b9dd2044a011c8290226004400c80bf0046023400080770102031c07480730176012c41487310dae11d4043809b0286013a04dc7310dae261c294826d016e03ac07b84c902fe336c04d824702a205da07bd0bf2992043c10540eb8e62261c36b94a7056e05fc81d408780e61cc436b847501d203ac122858d010e168a027c8290122162c6a093b9129e1d9c4918631009d03a606e86570c86091404b40bb811a037409485f7011e08fc0494077905201dc0a781f2816f08e466c824712a101de02580e1002201cc0008023011a02fc414801901ba044c099804f0e623ba42c6867b0c861b5c0e3847500ee02440478dcb010f4ee44a787671f9101de06e86430cf616340438077015a168c9dc8403129e1d844364087984e3d740d983f300f9012e02588290225012e008807300021cdc01188290032037405f813305c2046441e829b0fd638ac02587b71d7a338c01a83ef29a619940d4845680970b840398737012e36344f286d72b021ed4122847502fe40ec05d4001802201cc00c802300960004043404f848a0462000c0bf00f61b040008829011a03742c6867b0c8602dc848895d02260464099841b05c21d24407808102ce07cca3c840300fa02b40278d448097012c0f980c79052053a025c0bf01ba0064011808d00f60004070804b010f0914085404b8d82033c2c6867b0c8623343f99091010e25ac2038405051e0a147e986310292146428b8439113a012a011c0230215026e3db87e08047203c0998829002201cc011807b0066044a011c245004604cc0088073105202fc04d8113135e209c33283e5093a16e436b8a2f0381026e4148113104e35843328093093a16cc76086d70bc20244384822e804707cc40f8133002201cc05f882900320374067864107ce21c4126808105060f8c33d802300fa026c03d80010226211c0f382df01c2047c6b08367016a024c077803f0e3a031c38e803f0d8222bc49a8989138e10c43768d2b105e12bc0fb87ad07de424a063c6c1195225244c989a51a161e4429c85351dda403431a826f04e212cc2a54023804601ec04dc033041d00d639b8e1c804721c41f1824d006a27244e3898b004500d63cf80dd0cf620a4417958302260fbc05682df1e25008e3cf86c101ba0934438866b0cd2137c2c9809101d2026c6b0821b05be024c07094130e3a05843768d6d0159006609987f10fde004403980dd017e033c01a81d1011a01fc0f9812f05d6020400c8097001e1dfc3be86570836031c01180f70122050c084895d1ff2039c45c811881ef173408c4023811a03742fb808f01262ff453b87470046500c83d4019825e07cc175808106fe0bdc17882f9011a045c06e80cf07c239cc0c681bb2a8202cc0f1831f08ba124c2c48019114e02440a1808f048a1fc43218d37129e12f44918ef90c6605ec07b41d1806a004403981d100fe07cc09782eb06fe020480980db21fe12742dc41d1806a07441268251048607cc09790d305d602020e8c0350fe21fbc008807300fe07cc09782eb06fe020472b821907ce260c2f08619012e40dc04881430126003c384873100f609b44b1812c82c31c2439881d0806b00d403f812e824316140fc403583b200d404082eb03e6205408c4035806a076404b800f002201cc17d837502c2095c72b812082c3098c063c0bd023100d60ec8097001e004403980c7010200d41ee83df0243046420d8375006e2a7ca3d822900be259c54340c785d607cc03fc815029d00d60ec8097001e004403980bf06ea3c0418c81e328f600d403f92a502420584063826d082a1152090c5771bb2124c6e68f450242043c2e981e480ff0dd41e188b904d900d620d8375019e090c0f982f905ee077c2bb81e9254a01fc10581c50b021ed401a41e99bb2124c6e682491e8a04847ec84730ba639120efc15701a2239422e84fe83b30044039880f03e60bac04083e1104e00e60c681eb03d2078c739837507c20f9c11b831d009a37342a492a50dae07141a287312205004636580110072203c0f941d19b3e01ea0cfc5e11d92023a07fc3d51b1a279441387b5158501de2ce80dd025217dc724809280731b2c0ec8011007203740eb867b048900e605f87790ef61b2c008828d03b2) (ReplayFast.packedGroup 6 0x2cdc1be804d05720ef433283090a62073414e40b98ef626ec0b180d2805f0ae4170860f072a01dc017827b0572183c0178411048a203c404925504d202b42eb845b194e2094760402f8572114c22c8665104a3b047c98545024e1f9c7ef8c3c8037027c15c814b00f6203c405801f05c200bc05c82b906fa210ca9282b905c22c345dc8bbb16e22b3c9948cfb06d626cc4db8ca9131a34ac0fb80bb038e006c184402f813e052c122880f1016007c40480931086549400c80ef0ff626c46089073181e2b3c594840b005d02e605c8755047a38b4859407b803e052c40482b900f6202c6a8807701822f0c0eb8bcf16fe2e4c9ca8bd925865494061907d2b16091402dc58d00b5030e5f08b1b144a075c00c8b370ff60ba44d9897d12621dec6288779039a1b7c32c814d0bce137a060c09f1c260ae40a5807b00ee027c961801f018241f4122952501850306060824480ef01dc04840c390862edc2c68b0d17722dc49948b430d721f746b388c9060a30ea060c843176e2c345dc8b7116521ae4227407b803e052c404807b1016024e15c82e10eaa37cc3328e0d02ce209cad082c32a6d01ee00f8809057201ec0eb8b1b16fe2e4c9ca8add17b233ec43c836b018226cc320809280f70914405801f0002203c709807b0b1a5494094817d02f6210c5a18b7118721f72049cca902a9007e15c814b05c2202439e801f125e31344c38d8d03061e4c0b980930202065c99f40938e7a0ae46ea8019101e41cc122818505c203bc000802f16362f3c5bf87230ff626cc4f2941327b2151441383bd027d00be00c9073033a015c017807b00e6210c0778a09168603ec56784030ff626cc4d88ca91222137c139877b1a160c94417862d0ef2030c1dc402f8d76015a00fc14b0e7a0ae4170801f005e13246f98665008e1edc3f4951b0b06060a023c6671de604d200fc809031e38540c782b902960b8439e804700320614404801f180203fc6c68f6320e61e4c3db8093267e0fbc0d48b1b179e2dfc5f08b370d76113a0d4c19d0b1a015c35d84df212226cc0978f8e80af210c5dd401fa5860ae4170873d008e061440482450b1a015c58d8bcf16fe2cdc00f844e80af015c0cec843176d015e2c6801f00f60064039858d05d2113c02b83ce803f3cec35d8b770e46120c00f404786fa28440238ce4831f052c00081859b8a0ae20bdcbb7170e05ec568417d97722e24569817b8c8633d20bbc5f9028504fe6548f970615035e1c581ad01ae04fa091c12300be29da0b0c23d089101de083816100ee35140d841618c262ffa05cc2b906fa182c15a8261017215ca0afcb29159e31645cb415b86fe09ec7ae4155a676209a0a9c58d112105462c981a4819f19e4067414f97762ca45dc8b4305e226920a4cb230bf22ca20a3cb8b0bf22eea0a2d0db0e25050e0e9858d0d761fec0d289b305da0bbc4be89310ef61b4c098802481d71fec92c89b30c8232a474340158e1a1e7c3438221097212dc0759177069621cc0739089052a243c17b82f913920052075c9b31362264c26f827308d220bc202840701d504f65fe837904f504c62c6864f274104be2fe81b4824b192c010411f8b1a27aa08ec0210619044e4be893109be0c0c628410b8b1a12147d541099d6a2d1a082d0691a763e4a069c4ff01a503ee5db872316e102e603280b881ef1dec22840eb85f20eac62385190a2e1422074c6770cf62e92070c72316fd03760c284ea819f19f427b401f95aa007c1b586a0817f1cd426490be8177097412f8755008d024e0d582e10fd6504c3758547032e063c0bb40198032026c049880b023102b62229255085a209c561921a80ef06ac03b409f9016000204dc811000102666fb86ef0dda0824285409380320002048c0231c19006600c83530512022e58d807b90862c3203bc1050c2638ba00cc15502a602b4856807b00322cc4170874900ee2cdc001c26505c2378c715800280f7067403b8b371022056c404915680ef02b4039c8431651018659480ad060e018200cc0ad0f9a0062030cb35109e02b201ec3e529a5008e0f8875505c20b0409887b500c1006659481130512216499c401186d205f2007c73112a10006007800103ae202406e800103ae02f4045808d0c86163409980bf00220064011807b0d8201cc0498747007a0b8420d8de31c5602043dd905703064cfca3c807c807b01cc3a384dd012e02f4046858d00f61b0401e8091013201dc40a81f28133020440a85cd03e6054c09e86d9079223dc6f6409180e601ec360846f0079021e6ec9469220101de3be80dd011a190c2c6807b0d82033c0488143024a023c03b942512d6121c7b88086807b1d1c06e80bd011a190c09480bd0b1a00f2049c0bf012e1df43bf800103ae02f4045808d0b1a04cc0088019004601ec360807301ba024c2fb80990ec602ec070871d0dca267c0568091102a17340f9807d0136027a063ce2b1d79026604b809901771d2417086d70fd61514a094099902a07cc06e80930bee02f4321807b019e0264070409b80b220c4a3d81030696360c04040998b1a1b0446788c92772249423a84770c6e1b7435881c704e207f40de408b8266004403980b70002075c04c8133002201cc40480bf004601ec36080bd0032038404d88151ac2019c0a1808a80cf150404f80590d3620c494382d90206)))) (q (q (ReplayFast.packedGroup 6 0x2edc5778b29161a2e1417488c10b1a074c39286bb0b42050a005c09f0296008415c83751012014c73980b3031a202c1f08245001e010c00581e303d6209c3208039063a0c7c6ec85430a924ffc2398d650e1212a400a80e910862e9444c8b92802b2e5c5dd8bb9178608bc5b8400b82960ae4010824506ea014c00781530086203c4048e730166202c1f0801b002a00ac189802f10862f3c5f08b9300162dfa017cbb717762e140058b7080570ae41ba801b0e7600c431e8277005500560a980431aa200540748843179e2e945128be116a22e4c5ec86430ef2412c0cd894f124611a43858f7101ed00566a88043176e28245cb8b4317762ee400a8bc2801f052c01082b906ea014c0c683e1003600bc4138039024638cc007405385720f848e789ce805f052c01080690572008400d8375031a39cc1f08123038a02ac9968237104d008604f814b004200bc029807b01170a24023407b8296008401780530086202c15c880f048a006c008807b101200cc4218ba517c22bf4ac58bd90b26300a03dc01b0022052c010802f00a6010c15c880f048a054c03d8ee91aca071c404847510862e9457e8b512b162e4c075864318f21cbc56e803116fd01ee029880b101e091400d880900e9014e021880b0572203c122801b15de2e5c5a18b0d26522eec1b4859318062ee40198ee91aca2e140e3847501d61cbc5b8803105522b3c4ac89011ab900be4048053005e011e4218b1a805f014c0a5880905720084407880b048a006c008802f006635844218a2517c22bf45a8958b17b22dfc109804718061fec4d989b7136232a44a4898d1dc645fc140857900f6342c56e860f02b501ee2cc859b0b12152c0ea80cf022900be404880b101e091400d802f00e9014e0298b0c80eb00444218be115fa562c5c98bd90ca2015e2c68c0280a7202c15c814b0042203c9948b4310122f0c00d8aef141200441228bbb00a600cc6078bb91ac22dc402b85e102b603ba02bc6c10e36300c3fd859b0b3226dc4d8898d04e63e7c376917f0502162428585ad01f9014e15c880f2652006c5778011048a2e142c6802f177200d4601402f8572006c0078ee90826043c6e881ed098638cc0328e4b026900864078809013e022c122880b029600bc404809f0f9a006c15c842f002200845e78a2517862f8457e818b16a2562c35d817703a62e4c0238705136626dc6548d6b08121dec305860f0ef22dfc56e85dd1ac63a2c10840478bc2181c0ad8adc8043027c00d8011048a202c017880910862edc5778bbb16864ca439281d30d76011c5c28d670b3e00842c6877b16e2262409493311e3625ec47b8c0f17721b4c77a8e8f1f3e0092023cbb710162eec35d809f00362bbc392932916860044122802f029620243e682b9085e00f438285e11daa26240ad804501de24bc6078bb920be1bb40fb84a9227e176c2eb82690112160c2b78a5f00ea04340fa929a807b1aec0e98a09136626dc6548d6b08121dec6d3860b0c1e1de41e38b71159e12ec01f88f51f610086175801110862edc5778b850e4a074c38289b3126232a47448ff709be0c347718ef51d1e1af4012853d004100d62f08129033e2ffc083837f05a23d72017c80f048a202c04f88090036008c0218843179e2e945f08b1b09322bf4ac581508047010c5db8aef17762e5c586932906d2054200fc1530086006c00f8bcf17862c6c24c8b9315fa562c32190ab0e09007e4218b43161a0bac00d80110086210c5db8aef172e443c5c2872503a61c1407589b308c612146548ff71dc6047200dc01f0572052c00d87491802275440582e11c560a6c12280c7007a37cc01a866504a6202441380930b7e099c07287b71cde059433380b0803f0ae40a5801b0e9230041708e2b06fa08f42298ce30cc9006e011814b0036007c01e802f10122e9201ec809015900be404802e806b024415c402f803600bc021801f0032052c01182451016164c15c8bcf17862cdc5f08b1b01d20ba435d88cf09be23444d994430ff60244070402f804609aa00fc023003620245d280230036052c15c82e106fa20240eb8bcf01762f643868245178603a408885931016354401783e1003e04ec5c9823d00a638ac3aa8b7e805f052c023859301762f6415c82e12b160a546d480e7096a351403d8b7e8047203c04f801b006a052c414802f015a006404f801b048a067483980c310160ae401e80570d761cf434385930086137c6d4895d136612a43fd86ff108603ec011815e815b0ae41f08389049e04ec4078189018202b2061c245013e006c017880f0086030c2c980348187006483984330339030615c82e10eaa37cc04886650099014e15c83e100a502ee89b82b880f71d540b3404785720df41ea840d13b500be15c814b101644dc122880f013e006c017803d90862ee2017c043005e00d64218b96805f354402b819d0b26210c50480151685007e15c82e107c2473c026401b8572052c1708809003e006c3a4880b1802031c03b80930296007c00d8749057230041708e2b053600cc3db80351d7a00f4023401f90120ae41f083890276093c407818906361494152803b027a02b200dc14b10120ae4170801f00f6202c40782451aa200bc00d8e7d1786075c5128b1b179e2b745ec958b16a2181c064870d0ff626cc65484df0d861dec685859b0172) (q (ReplayFast.packedGroup 6 0xce005866317ad003e00581cf001601040058039000a001c08d800e804b002c2c995351782009456d400f8256002c01c8289000a001c40a81bf05d610bc3d987cd017a00542ce8a2117be2f0457d9289032200cc7998b7d0c061c140d289b3136e1de43bd8ca9001e10242ee803f007900ce00581a303ba0542010c00b13624cc445d40158016001400a801f813600e200ac00b1c4a002c0e780470016007c00a92c3003204cc019836b00222df48b08bc115b61c8c0268bd70d7200e4010805b0179013610e816d0826451a00fc00b039e00549618033007202f4408858d0342002c5be91612a6a1c8c09781131365005600581cf001600540998019069600cc008836b0eaa0b8401c8811082a3a6c13090cf02ea444a00ac00b1c4a002c0e7800b000e002c019801f002a17e45e080478cc600e200ac039017a20440d0800b0b1a2f5c5e08bdf22ee190c4d989311fee1dec09880150b45007e00f81291c92023a00fc73b006600e405e88110f6620542c68047009a007c4d98705109e378c577404d80162f7c0d28de315f5011e00582eb241500e600581188067002c144811880431fc417e82ff1915007e0db923d09bd006e5e68839179d003e0e986bb12fa32a43bd86d31b4e0c3424083c71142028a005c80b001e00845a482450002008415c800f07c20bec005801b085e052c404880f00a6473c1a5801f179e2f0c59b8afd031639f45a88add0c0e27ac3fd89b7136210244c68c110ef600e4019403d91e23ec201cc021057220242c98ba5001e0f848e78add101e2d4400d818b15fa002c59b8bc3144a2f3c029834b0f9a10bc33a8679005e00fc7c7892f0c16364410f40338c0e1fec4d9877b137222cc4d88c11136e263449c8409132625244f58593174a16642cd86bb144a1f342ce802917b224bc5bf803f005600bc28b8575042a00c627784810aae0152017c5990b360bc4017832f066207fc0fd80ed01b900be20083ff0d8a1bcc99185888057192432286b3013900a6178820320be30b48bf80df0f421b1437985890396090200fc843176e28245778b2917762d0c00f8acf0d760bc420188eb172e24bc5b880ef041a27ac4d8827318220c9454b840b03fe07ec06e4021901600044048020804b19dc4df4021803600a415c814b001e0f8401088270c82002c012880f1016091400d802b17862cdc5c98be116a20d742c682f118062f647748731009e35940f1847519b642fc05f84a901d21e5c5d2402b8042002c007807306ba210c15c814b07c2209c3208025101e202c122801b170a2d0c00f858d1dd21cc40278d6503c607ac9ff847519b64c142d180bf159e253c5cb8c112591008615c800b001e0094407880b048a006c010802995de210c57e402180422f3c59b8b9317c2047c5a8402180e600844218b851776047c5a1402582520334961400f9016003c00040158b220092007c00b00360ae40a5800f1016203c00a88090066358400f88430052180c5bf40298036002c0a5800f10160ae44078015101200cc00f8d6120e6091400c80471086289459b8afd1cfa084c5a88bd916fe009e3fd8c03136e26c42cd8599131a30442bc858905021b14616401f95de2ca45dd8b43003e2f0a00ac14b001e203c122880b0016006c00a8129011e4b0c0a48171028e070c404823f0ca201d4577801f8a1a2ee200ac01f01162024013801f0296003c405880f001641cc1228019003601d47748d65038e11d45128b3715fa2e4c5f08b510c8616341f980152772168c56e89b30d8e1b244a789591a92248c4808b7f1dc63bd4747823f03aa03a427140279086007e0a5800f1016203c0059073048a006400d8aef16522c345c28bbb168616346018bb90e6202bc6b28bc308ea0054482895d13662a5c6a481f716e21c0c26484a91c362e5a00ac58d126232a41ed8ec70b4e168c7718124801f002c0078809002a1784021801f0c06011c303802710862f3a013c14b101e41cc40480190036210c59b8afd031639f45a88b7f03a61aec4978d6b17b2237c4828989046630b40138c1500471e842008028803f005402185bb0bc2002c0a5800f101e41cc122880b1012006400d8bb715de2ca45868bc317762d0c0e9872508061aec2868d6b177224144e3892f1d420c9407780e7022e30f42ec84cf09a219d41348105105e05cc05980f918d2166c98840158016203c83982451016202400c801b004200540118843174a2bf40a88e7c802b002c00c800f1012203c0109073002a007c0234021833a2f3a00fc0190572203c83980151012006c4218afd031639f45a881d30e0a1aec4d989b71ad632a4204860b0c1e369c5bf80b515ba0ef46b182c70099005615c814b101e202c3e6801b085e2edc5778b0d17762d0c38287250079003e1228809001e005402182b90016006400d842f103e00ac5e78ba5144a2cdc58d8afd03162e4c38282e903a6190c4d99259003e32a424283a100c50056404800f005e0084007814b1012002c00c801b00562f3c57e818b1726005438286430b1a410c4d9939522a100860078809004200be42186508043002c00c814b1012003c010875f0036437c3e6881f0ff626cc4be893119521a540158bcf166e2c6c5c982e90262042c0a2402b9086003a010c01b21be210c00acbcf17c22c6c57e81771725003e00580190036) (ReplayFast.packedGroup 6 0x26c48868c49126212f4059815320d6234a013cb1d167e2cec2c9802680f700041c5800880e3000420a8a9f1172040c08785411a7d01be0008375082a2a7c62481f728f648043c98d3902062802034c7551935019e00083752806035c2bb86d709260ab202ec747006a032c022812100021d1c1ba90ff0aee37ac151403580020dd43a380868033020c000401180020e2c307821880070bec000c20f026600d4001803910220a2400c80110001006600180190696105440a82e100d23a6a01ac0391022000c01a81a1014100d601c8811000200e4001801910220a241b58011005a5274026402d85c217343d8826525ba11c2013c7190059000e00181328043191c5c2400b8e8e182c194849b00de05bc28885850145000e01c8003013500165e88a15173a2cbc5bb941f15ea17c407a87fa8007008400580390512204405e80050086009c0a9800300360104029805500660ba43218677203e013401a803d0f661cc4ab384a9109500d600d86770d82300c6d4800f0122025a001c021008600e414480bd000a000c3d988152ace12a4039805d00f202a470c4003807202f4408828900424dcc013800b000601dc0a98043109e2ca457782e91805000e0028039017a20449b98003006a379c326884f00c201740ae40278042010c01c80bd000a009c00d80330b2619dc033803d1f36046c04e8023001e234498e406780720a24005805305d202f4010801b0b26204402a80050d8236a46b08096804f008402180390512001401388151f36046c04087fb109e2bbc3978b70804f001401c80bd102200849b9800b004e02dc03b86c10156213c5cb8b2916e2164c01640358086213c03b807300f2018402e8acf0d821472013cd610009008601c881100020084005803910520a246638811017a0014145802700820154019803d0b1a190c2fc86c118064ee40e4800e804f00e44088289102a00849b9800b017a009c03c83c9006a1b044278061170a2b3c2c687ca804f00e44088289102a00849b9800b1052331c05e8005000601e401a884f170a2ca4577858d004e17846014035909e2ee2013c1b713122414360884f15de432438d8333193a1bc2001c74905c2000a010c0391022000400280391ac2002c1448811017a00d4031805300aa00cc0118603004e046c3a482e1007a1b0438c87fb0042166c03388310fc5019e4db898d0e324d3402783ef20ae20cc03881a6809f150441b81830f2605cc04c4027806a00cc00280391ac2008c301881100aa002c0298815000e018c4148289198e02f4007872f0ff626dc49c8027007a1ecc03340278e5e009a01ac005007200d4398898729d6016459c8182806b001401c8d61001620a41448cc7102a204401a80ef109e01e40ed80a6806b358403c81b7120a26244d980b7006a1fec0558076806b064c0c0952b0d82213c0308b712192159419984a901ce30f2005c039102200040058039000a00d43d987312ace1b5c0bf87e0806b00e405e800b006a054c20a8811102a0a24002804f007a001c03d805505d6300c00782e106fa114c034c45900d205a410d404f882a205405e804300fa02043a387fb109e01dc03c871b170a2bbc6c182e1159e4cfc64d84710f6100d60058039082a204440a8289017a17340a08035009e01e404682eb007a010402a804d00661b04215408d806a01e442784f4801700e44088001000a00e4144800b015a2054046800705d602f400d8593007a204402a86c109be2574021809d1806268400740ad800a00e420a87b30e62448c7cd956729ce54fa046c00500720a2400584151022205405e804300fa02043fd884f00ee01cc03c871b1776164c1e48aef0d8209e4170837d0166114c22c8aaf00d205a40514081936606dc9b7407d808601f43fd884f03b501f64d989b1036e12f40848b428017358420a8141102a02dc005404f809e07cc040807d1b060232055c71b0e322b9a053c1b71b1d019e7cd8049001e008c7ec8731130e42d4ab38ebd0952266c0358eaf0db611d47b7804d0c1e06b406c8a23026d0016002801e8017002c033400d80160032051c00b04e90286005816a813f002c10240138016004a036c00b00d902760058968812f002c98540938016029a004c00b0011023e00581dc8117002ca9a407b8016536203cc00b037d01de00581b880eb002c9a940738016068a034c00b230d018e0058a2080ab002c5ef405380162cd2027c00b012d01360058ada8083002c5c8403d80162f5a019c00b1781008e0058b7c8037002c5d1401580162f32007c00b15f5001e0058b4e800b002c0028bcd0cc6002c00d8005801e00e4019800b000a002c35c870d00720a2400a8811000e20540df804717822f7c01e88df131226cc8bb85e1040a010c30186070b9a2df4062941d00ee2bec60a8d5b0046028201ec00b00720a2440a81bf05d6011c35c80bd002a32a426f8593034601348bb803d02ae0f1c685830b15b602cc30785b5008216da026c00b0072001c05e86b9051220540df82eb09be164c0d1804717821c3400a85e1040a180c76a8b7d00ee2bea01ec00b000e02f435c828905d6137c2c981a30b3620445ef877b0d8632a4510842f136e02e44c680c5082a1504143805900f22bec9448779007901062a48274807b002c5ef8a21017a26c401087f10612018c1e385790539))) (q (q (ReplayFast.packedGroup 5 0x16344d989b7136226e402089491326102449c8c11116601ec3bd804d007e00ac01785170cf215d40188eea802700041ba84151172448c88580e70025012e00085b90b6a1b546274045808a1cc40f08027009501260008375008a0124398806702c2261c071404ba9d6089a010c64d004101168b18000806f03cc00080050072204401b804b034100de0018005006e00e2013c0010f660dd445c8d3922160654a268fe2800b001410740178002036c30c8f8a801700041c5851a800b04cc000842f000a00f401c881100aa001c3e680330016008c00b841b001e0114026802700a6080c01f86030e321fec10889b71362102449c898d18220294218917f00a23982013c03d0e32009a022c0230c061c6440880550d8202f4014805305e2080c02b80110036164c33b812c8053000440880550d8202f454f88b90b9a07dc073801b012e2b8a00bc0330c061c6440880550d82001c03180bd002a1fec4d989b7136226ec498898d182212f40368281212e006c038807b00a6013417889a51d8e166c00b83ef0d8a16240ac80290396003a014c0010712395c1e881af1c960214027401785e2398419880ed06dd002e00080331022015401e80bd002e013404f80290836003c022805900a60bc402b800b0df2006a02bc05700810166000841b00e2358402e4029807a005c04f804d006610bc40880550d82018c3e680bd002a1c348bb89b3136e26c4204898d18220164007877b00c2014c4f58d5b05e230b42cd85990f260fbc4b8802880c300041ba8a9f28f608a402f806f01290166000809f1022015405e82e11d5601a40298075004a0bc409d83d1003626941ef81af030e163472585d90c16010200bc0010076033400788b90b9a1ec438d80e7011e04e443d8012801b00041bc80bd001a0dda002c133000a005c38d8076802f0004023841b07f5001603b8005008e00e440880bd004e016400b80430ff626cc4278b970b26053a02cc0010072011c0028027083610bc40887cd01de1fec4db89b1137210244c68c111166213c03c806117762bbc8648b71159e0bc4a0e803f185a0844052828102f221aa00bc047007200043a394691bb201ac20d8811017a1b5c36c848f03c608ac12c80d104fe005c162818300b21ee426285830ae1009e000841b10220dd420a8a9f00e251ec0fb8043140208a43fd8d39280626dc3c98747131a2922002c0010716011c20d8039102202f403e80cd0102086400885e101aa00143fd86c11366009c17884df0b2601ca040c039102202f496187fb1366213c5c2858d029d01f6000838b083602f454f85cd0f6200d4021867502721fec114805f1366) (ReplayFast.packedGroup 4 0x1e5a005c001002a001c01c80bd00060d2c06d80170432004488685e100160664009803701aa0d7457585930cee216457b881105162bd49558af280170004008801701b622e454f80310016377424e804b0a8611cc37d82290112136200ac039000e000c40880928013213c00940078002000c0168007004e002420d884d1b5900260018007005a00e43318026800f083c000803b001200b401c80bd1022046c20d92c30342001c00a8041007a014c011803305e2016a004c0190072002408d820e801300b401c8003102200bc000802d007202f4001834b007600240238007002a00f400d8053003a008a004c009000100b60008039005a3aac107402d807200b4107403795ce0d745904031800215dc0329304805f0684013402b801e0d74029402780a60d7c0264025801e0dcc026401d85e20072009caef06ba2ca2002caef06e62b3a001c20f007202f401b80030036164c0028007004a008c2f881330046046c007872f0026078402282230515004e4088055002a1fec4f589b100a612f400940258266000439d802700a6033402685f5009a03c440880bd0066009463881e112ca07dc4868aa28007083c0998003006e001401c8a5b00461f344088055017a001c031842f023601c4007805305161cbc01982f1002a022c30181a50ff6)) (q (ReplayFast.packedGroup 2 0x4cc00380030002009442780048003001c01c8003002a0024007802b001a010c00580230e5e083c000800d1c6622e43d880290272531c01e944d2acd002e01a820e8013000c0038009041e00040038039002a003402180bd0016008454f803500921ec433a813900be1b7423a884f00e601dc5c28b71096a) (ReplayFast.packedGroup 0 0x1f00fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2449881 : (runProg 6 (evenMask 217) (s2449881,get4 s2449881 0) p2449881).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1084 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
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
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1602 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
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
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  intro h54 h58 h59 h64 h112 h122 h123 h125
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2449881 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z3100 u122 122) u123 123) u128 128),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z905,Z3919,Z905,Z905⟩,Z1546,Z2239⟩,⟨⟨(R u71 Z309 71),Z3351,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1056 u69 69),Z3985,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1705,Z2388⟩,⟨⟨Z504,Z3570,Z504,Z504⟩,⟨Z1274,Z4049,Z1274,Z1274⟩,Z1836,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u7 Z703 7),Z3780,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1408,Z4113,Z1408,Z1408⟩,Z2040,(R u54 Z2764 54)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u64 (R u54 Z3172 54) 64),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z937,Z3935,Z937,Z937⟩,Z1578,(R Z2271 u112 112)⟩,⟨⟨(R u1 Z376 1),Z3415,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1116 7),Z4001,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1742,(R Z2431 u112 112)⟩,⟨⟨Z551,Z3619,Z551,Z551⟩,⟨(R Z1321 u122 122),Z4065,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1881,Z2660⟩,⟨⟨Z752,Z3830,Z752,Z752⟩,⟨Z1428,Z4129,Z1428,Z1428⟩,Z2132,Z2818⟩⟩,⟨⟨⟨Z163,(R u64 Z3269 64),Z163,Z163⟩,⟨Z973,Z3953,Z973,Z973⟩,Z1614,Z2329⟩,⟨⟨Z437,Z3463,Z437,Z437⟩,⟨(R u71 Z1155 71),Z4017,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1774,(R u57 Z2499 57)⟩,⟨⟨Z580,Z3663,Z580,Z580⟩,⟨(R (R Z1370 u89 89) u123 123),Z4081,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u70 Z1938 70),Z2682⟩,⟨⟨(R u65 Z824 65),Z3875,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1484,(R Z4145 u112 112),Z1484,Z1484⟩,Z2188,Z2850⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u64 Z3290 64),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1000,Z3969,Z1000,Z1000⟩,(R u1 Z1647 1),Z2361⟩,⟨⟨Z469,Z3510,Z469,Z469⟩,⟨Z1207,Z4033,Z1207,Z1207⟩,Z1801,Z2594⟩,⟨⟨(R u70 Z664 70),Z3721,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1386,Z4097,Z1386,Z1386⟩,(R u71 Z1993 71),(R u54 Z2701 54)⟩,⟨⟨Z878,Z3903,Z878,Z878⟩,⟨Z1520,Z4161,Z1520,Z1520⟩,Z2223,(R (R Z2906 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u125 (R u121 Z3132 121) 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z916,(R Z3923 u112 112),Z916,Z916⟩,Z1552,Z2243⟩,⟨⟨(R u71 Z313 71),Z3375,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1071 6),Z3989,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1718,Z2395⟩,⟨⟨Z512,Z3577,Z512,Z512⟩,⟨(R Z1291 u58 58),Z4053,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1847,Z2647⟩,⟨⟨(R u71 Z720 71),Z3786,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1412,Z4117,Z1412,Z1412⟩,(R Z2061 u112 112),(R u54 Z2770 54)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3211,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z947,Z3939,Z947,Z947⟩,Z1583,Z2276⟩,⟨⟨Z391,Z3425,Z391,Z391⟩,⟨(R u7 Z1124 7),Z4005,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1746,(R u64 Z2441 64)⟩,⟨⟨Z555,Z3635,Z555,Z555⟩,⟨Z1334,(R Z4069 u112 112),Z1334,Z1334⟩,(R Z1901 u69 69),Z2664⟩,⟨⟨Z768,Z3839,Z768,Z768⟩,⟨Z1436,Z4133,Z1436,Z1436⟩,(R Z2143 u58 58),Z2823⟩⟩,⟨⟨⟨Z190,(R u64 Z3273 64),Z190,Z190⟩,⟨Z977,Z3957,Z977,Z977⟩,Z1619,Z2333⟩,⟨⟨Z446,Z3477,Z446,Z446⟩,⟨Z1168,Z4021,Z1168,Z1168⟩,Z1780,(R u57 Z2506 57)⟩,⟨⟨Z599,Z3686,Z599,Z599⟩,⟨(R (R Z1374 u89 89) u123 123),Z4085,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u70 Z1949 70),Z2686⟩,⟨⟨Z847,Z3883,Z847,Z847⟩,⟨Z1488,Z4149,Z1488,Z1488⟩,(R Z2194 u59 59),Z2856⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3320,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1011,Z3973,Z1011,Z1011⟩,(R u1 Z1659 1),Z2372⟩,⟨⟨Z477,Z3517,Z477,Z477⟩,⟨(R u57 Z1220 57),Z4037,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1820,Z2604⟩,⟨⟨(R u70 Z673 70),Z3735,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1390,Z4101,Z1390,Z1390⟩,(R u71 Z2000 71),(R u54 Z2707 54)⟩,⟨⟨Z886,Z3907,Z886,Z886⟩,⟨Z1526,Z4165,Z1526,Z1526⟩,Z2227,(R Z2910 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u125 (R u121 Z3142 121) 125),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z924,Z3927,Z924,Z924⟩,Z1565,Z2257⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3382,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z3993,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1724,Z2401⟩,⟨⟨Z521,Z3591,Z521,Z521⟩,⟨(R Z1295 u58 58),Z4057,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1851,Z2651⟩,⟨⟨(R u71 Z727 71),Z3792,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1416,Z4121,Z1416,Z1416⟩,(R u57 Z2074 57),(R u54 Z2779 54)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u125 Z3251 125),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z951,Z3945,Z951,Z951⟩,Z1589,(R Z2297 u61 61)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3436,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z1139 71),Z4009,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1751,Z2450⟩,⟨⟨Z565,Z3647,Z565,Z565⟩,⟨(R Z1345 u59 59),Z4073,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z1905,Z2674⟩,⟨⟨(R Z789 u112 112),Z3858,(R Z789 u112 112),(R Z789 u112 112)⟩,⟨(R Z1450 u61 61),Z4137,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2161,Z2835⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u64 Z3277 64),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z982,Z3961,Z982,Z982⟩,Z1634,Z2337⟩,⟨⟨Z453,Z3486,Z453,Z453⟩,⟨Z1187,Z4025,Z1187,Z1187⟩,Z1789,Z2557⟩,⟨⟨Z619,Z3708,Z619,Z619⟩,⟨Z1378,Z4089,Z1378,Z1378⟩,(R u7 Z1965 7),Z2690⟩,⟨⟨Z858,Z3890,Z858,Z858⟩,⟨Z1507,Z4153,Z1507,Z1507⟩,Z2203,(R u54 Z2862 54)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3324,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1022,Z3977,Z1022,Z1022⟩,(R u65 Z1679 65),(R Z2378 u112 112)⟩,⟨⟨Z484,Z3546,Z484,Z484⟩,⟨(R u57 Z1229 57),Z4041,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1825,(R Z2618 u59 59)⟩,⟨⟨(R u70 Z679 70),Z3756,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1394,(R Z4105 u112 112),Z1394,Z1394⟩,Z2005,(R (R Z2749 u113 113) u118 118)⟩,⟨⟨Z895,Z3911,Z895,Z895⟩,Z1535,Z2231,(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u125 (R u121 Z3149 121) 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z929,Z3931,Z929,Z929⟩,Z1570,Z2264⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3390,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1097 70),Z3997,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1731,Z2425⟩,⟨⟨Z533,Z3596,Z533,Z533⟩,⟨(R (R Z1317 u89 89) u122 122),Z4061,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z1869,Z2655⟩,⟨⟨Z739,Z3808,Z739,Z739⟩,⟨Z1420,Z4125,Z1420,Z1420⟩,(R u57 Z2081 57),Z2809⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u64 Z3265 64),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z959,Z3949,Z959,Z959⟩,(R u64 Z1602 64),(R Z2302 u61 61)⟩,⟨⟨Z428,Z3443,Z428,Z428⟩,⟨(R u71 Z1148 71),Z4013,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1763,(R u57 Z2490 57)⟩,⟨⟨Z576,Z3656,Z576,Z576⟩,⟨Z1353,Z4077,Z1353,Z1353⟩,(R u54 (R u6 Z1921 6) 54),Z2678⟩,⟨⟨(R u1 Z802 1),Z3863,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨(R Z1454 u61 61),(R Z4141 u112 112),(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R (R Z2168 u105 105) u122 122),Z2840⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u64 Z3281 64),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z990,Z3965,Z990,Z990⟩,(R Z1638 u128 128),Z2342⟩,⟨⟨Z460,Z3501,Z460,Z460⟩,⟨Z1198,Z4029,Z1198,Z1198⟩,Z1797,(R (R (R Z2589 u113 113) u118 118) u122 122)⟩,⟨⟨(R u6 Z635 6),Z3715,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1382,Z4093,Z1382,Z1382⟩,(R u7 Z1978 7),Z2695⟩,⟨⟨Z872,Z3899,Z872,Z872⟩,⟨Z1513,Z4157,Z1513,Z1513⟩,(R (R Z2219 u105 105) u123 123),(R u54 Z2875 54)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3335,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1051 u69 69),Z3981,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1696,Z2384⟩,⟨⟨Z496,Z3564,Z496,Z496⟩,⟨(R u57 Z1235 57),Z4045,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1830,Z2627⟩,⟨⟨(R u7 Z694 7),Z3763,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1404,Z4109,Z1404,Z1404⟩,Z2022,(R u54 Z2759 54)⟩,⟨⟨Z899,Z3915,Z899,Z899⟩,Z1540,Z2235,(R u64 Z3071 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z3101 u122 122) u123 123) u128 128),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z907,Z3920,Z907,Z907⟩,Z1547,Z2240⟩,⟨⟨(R u71 Z310 71),Z3353,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1057,Z3986,Z1057,Z1057⟩,Z1707,Z2389⟩,⟨⟨Z506,Z3572,Z506,Z506⟩,⟨Z1277,Z4050,Z1277,Z1277⟩,Z1837,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z709,Z3782,Z709,Z709⟩,⟨Z1409,Z4114,Z1409,Z1409⟩,Z2043,(R u54 Z2765 54)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u64 (R u54 Z3173 54) 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z939,Z3936,Z939,Z939⟩,Z1579,(R Z2272 u112 112)⟩,⟨⟨(R u1 Z377 1),Z3417,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1118 7),Z4002,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1743,(R Z2432 u112 112)⟩,⟨⟨Z552,Z3620,Z552,Z552⟩,⟨Z1322,Z4066,Z1322,Z1322⟩,Z1883,Z2661⟩,⟨⟨Z758,Z3833,Z758,Z758⟩,⟨Z1430,Z4130,Z1430,Z1430⟩,(R Z2138 u58 58),Z2819⟩⟩,⟨⟨⟨Z187,(R u64 Z3270 64),Z187,Z187⟩,⟨Z974,Z3954,Z974,Z974⟩,Z1615,Z2330⟩,⟨⟨Z440,Z3469,Z440,Z440⟩,⟨(R u71 Z1156 71),Z4018,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1775,(R u57 Z2502 57)⟩,⟨⟨Z586,Z3665,Z586,Z586⟩,⟨(R (R Z1371 u89 89) u123 123),(R Z4082 u112 112),(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u70 Z1940 70),Z2683⟩,⟨⟨(R u65 Z830 65),Z3880,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1485,(R Z4146 u112 112),Z1485,Z1485⟩,(R Z2191 u59 59),Z2853⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3317,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1001,Z3970,Z1001,Z1001⟩,(R u1 Z1649 1),Z2362⟩,⟨⟨Z472,Z3512,Z472,Z472⟩,⟨Z1210,Z4034,Z1210,Z1210⟩,Z1802,Z2597⟩,⟨⟨(R u70 Z667 70),Z3722,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1387,Z4098,Z1387,Z1387⟩,(R u71 Z1994 71),(R u54 Z2703 54)⟩,⟨⟨Z880,Z3904,Z880,Z880⟩,⟨Z1522,Z4162,Z1522,Z1522⟩,Z2224,(R (R Z2907 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u125 (R u121 Z3136 121) 125),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z919,(R Z3924 u112 112),Z919,Z919⟩,Z1553,Z2251⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3376,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z3990,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1720,Z2396⟩,⟨⟨Z513,Z3578,Z513,Z513⟩,⟨(R Z1292 u58 58),Z4054,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1848,Z2648⟩,⟨⟨(R u71 Z721 71),Z3787,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1413,Z4118,Z1413,Z1413⟩,(R u57 Z2067 57),(R u54 Z2771 54)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u64 Z3219 64),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z948,Z3942,Z948,Z948⟩,Z1584,Z2283⟩,⟨⟨(R u65 Z396 65),Z3427,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1127 7),Z4006,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1747,(R u64 Z2443 64)⟩,⟨⟨Z557,Z3641,Z557,Z557⟩,⟨Z1336,Z4070,Z1336,Z1336⟩,(R Z1902 u69 69),Z2665⟩,⟨⟨Z771,Z3840,Z771,Z771⟩,⟨Z1439,Z4134,Z1439,Z1439⟩,Z2154,Z2824⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u64 Z3274 64),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z978,Z3958,Z978,Z978⟩,Z1621,Z2334⟩,⟨⟨Z448,Z3479,Z448,Z448⟩,⟨Z1174,Z4022,Z1174,Z1174⟩,Z1783,Z2541⟩,⟨⟨(R Z601 u5 5),Z3689,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1375,Z4086,Z1375,Z1375⟩,(R Z1952 u118 118),Z2687⟩,⟨⟨Z849,Z3884,Z849,Z849⟩,⟨Z1494,Z4150,Z1494,Z1494⟩,(R Z2195 u59 59),Z2858⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3321,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1013,Z3974,Z1013,Z1013⟩,Z1661,Z2374⟩,⟨⟨Z478,Z3519,Z478,Z478⟩,⟨(R u57 Z1223 57),Z4038,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1821,Z2610⟩,⟨⟨(R u70 Z674 70),Z3737,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1391,Z4102,Z1391,Z1391⟩,(R u71 Z2002 71),(R u54 Z2710 54)⟩,⟨⟨Z889,Z3908,Z889,Z889⟩,⟨Z1531,Z4166,Z1531,Z1531⟩,Z2228,(R (R Z2911 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u125 (R u121 Z3143 121) 125),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z925,Z3928,Z925,Z925⟩,Z1566,Z2258⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3384,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1084,Z3994,Z1084,Z1084⟩,Z1725,Z2419⟩,⟨⟨Z522,Z3593,Z522,Z522⟩,⟨Z1307,Z4058,Z1307,Z1307⟩,Z1852,Z2652⟩,⟨⟨(R u71 Z729 71),Z3803,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1417,Z4122,Z1417,Z1417⟩,(R u57 Z2076 57),Z2806⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u125 Z3252 125),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z953,Z3946,Z953,Z953⟩,Z1595,(R Z2299 u61 61)⟩,⟨⟨Z421,Z3437,Z421,Z421⟩,⟨(R u71 Z1142 71),Z4010,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1752,(R u64 Z2451 64)⟩,⟨⟨Z566,Z3652,Z566,Z566⟩,⟨(R Z1346 u59 59),Z4074,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u6 Z1912 6),Z2675⟩,⟨⟨Z792,Z3859,Z792,Z792⟩,⟨(R Z1451 u61 61),Z4138,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R (R Z2164 u105 105) u122 122),Z2837⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u64 Z3278 64),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z984,Z3962,Z984,Z984⟩,(R Z1635 u128 128),Z2339⟩,⟨⟨Z454,Z3491,Z454,Z454⟩,⟨Z1191,Z4026,Z1191,Z1191⟩,Z1794,(R Z2565 u58 58)⟩,⟨⟨(R Z627 u69 69),Z3710,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1379,Z4090,Z1379,Z1379⟩,(R u7 Z1974 7),Z2691⟩,⟨⟨Z860,Z3895,Z860,Z860⟩,⟨Z1508,Z4154,Z1508,Z1508⟩,Z2205,(R u54 Z2863 54)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3327,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1025 u5 5),Z3978,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R (R Z1687 u105 105) u113 113),(R Z2379 u112 112)⟩,⟨⟨Z490,Z3548,Z490,Z490⟩,⟨(R u57 Z1231 57),Z4042,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1826,(R Z2619 u59 59)⟩,⟨⟨Z686,Z3759,Z686,Z686⟩,⟨Z1395,Z4106,Z1395,Z1395⟩,Z2011,(R u54 Z2754 54)⟩,⟨⟨Z896,Z3912,Z896,Z896⟩,Z1537,Z2232,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u125 (R u121 Z3150 121) 125),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z931,Z3932,Z931,Z931⟩,Z1571,Z2265⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3408,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1100 70),Z3998,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1733,Z2427⟩,⟨⟨Z534,Z3598,Z534,Z534⟩,⟨(R (R Z1318 u89 89) u122 122),Z4062,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R Z1875 u5 5),Z2656⟩,⟨⟨Z745,Z3813,Z745,Z745⟩,⟨Z1421,Z4126,Z1421,Z1421⟩,(R u57 Z2083 57),Z2811⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u64 Z3266 64),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z960,Z3950,Z960,Z960⟩,(R u64 Z1603 64),(R u125 Z2305 125)⟩,⟨⟨Z431,Z3445,Z431,Z431⟩,⟨(R u71 Z1150 71),Z4014,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1770,(R u57 Z2493 57)⟩,⟨⟨Z577,Z3658,Z577,Z577⟩,⟨Z1354,Z4078,Z1354,Z1354⟩,(R u54 (R u6 Z1924 6) 54),Z2679⟩,⟨⟨(R u1 Z806 1),Z3864,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨(R Z1475 u89 89),(R Z4142 u112 112),(R Z1475 u89 89),(R Z1475 u89 89)⟩,Z2170,Z2841⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u64 Z3283 64),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z992,Z3966,Z992,Z992⟩,(R Z1639 u128 128),Z2346⟩,⟨⟨Z463,Z3503,Z463,Z463⟩,⟨Z1200,Z4030,Z1200,Z1200⟩,Z1798,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u6 Z638 6),Z3716,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1383,(R Z4094 u112 112),Z1383,Z1383⟩,Z1979,Z2696⟩,⟨⟨Z873,Z3900,Z873,Z873⟩,⟨Z1514,Z4158,Z1514,Z1514⟩,(R (R Z2220 u105 105) u123 123),Z2891⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3337,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1053 u69 69),Z3982,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1698,Z2385⟩,⟨⟨Z500,Z3566,Z500,Z500⟩,⟨Z1269,Z4046,Z1269,Z1269⟩,Z1831,Z2630⟩,⟨⟨(R u7 Z697 7),Z3775,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1405,Z4110,Z1405,Z1405⟩,Z2028,(R u54 Z2760 54)⟩,⟨⟨Z900,Z3916,Z900,Z900⟩,Z1541,Z2236,(R (R Z3076 u58 58) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3102 u122 122) u123 123),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z909,Z3921,Z909,Z909⟩,Z1549,Z2241⟩,⟨⟨(R u71 Z311 71),Z3372,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z3987,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1710,Z2393⟩,⟨⟨Z507,Z3574,Z507,Z507⟩,⟨Z1283,Z4051,Z1283,Z1283⟩,Z1839,(R Z2645 u123 123)⟩,⟨⟨(R u71 Z714 71),Z3783,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1410,(R Z4115 u112 112),Z1410,Z1410⟩,Z2049,(R u54 Z2766 54)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u125 Z3194 125),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z942,Z3937,Z942,Z942⟩,Z1581,(R Z2274 u112 112)⟩,⟨⟨(R u1 Z379 1),Z3422,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1120 7),Z4003,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1744,(R Z2433 u112 112)⟩,⟨⟨Z553,Z3625,Z553,Z553⟩,⟨Z1328,Z4067,Z1328,Z1328⟩,Z1890,Z2662⟩,⟨⟨Z760,Z3835,Z760,Z760⟩,⟨Z1431,Z4131,Z1431,Z1431⟩,(R Z2140 u58 58),Z2820⟩⟩,⟨⟨⟨Z188,(R u64 Z3271 64),Z188,Z188⟩,⟨Z975,Z3955,Z975,Z975⟩,Z1616,Z2331⟩,⟨⟨Z442,Z3470,Z442,Z442⟩,⟨Z1158,Z4019,Z1158,Z1158⟩,Z1777,(R u57 Z2503 57)⟩,⟨⟨Z590,Z3666,Z590,Z590⟩,⟨(R (R Z1372 u89 89) u123 123),Z4083,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u70 Z1944 70),Z2684⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3881,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1486,Z4147,Z1486,Z1486⟩,Z2192,Z2854⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3318,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1002,Z3971,Z1002,Z1002⟩,(R u1 Z1650 1),Z2363⟩,⟨⟨Z473,Z3514,Z473,Z473⟩,⟨Z1212,Z4035,Z1212,Z1212⟩,Z1803,Z2598⟩,⟨⟨(R u70 Z668 70),Z3724,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1388,Z4099,Z1388,Z1388⟩,(R u71 Z1997 71),(R u54 Z2704 54)⟩,⟨⟨Z882,Z3905,Z882,Z882⟩,⟨Z1523,Z4163,Z1523,Z1523⟩,Z2225,(R Z2908 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u125 (R u121 Z3137 121) 125),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z921,Z3925,Z921,Z921⟩,Z1561,Z2252⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3378,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1074 6),Z3991,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1721,Z2398⟩,⟨⟨Z516,Z3579,Z516,Z516⟩,⟨(R Z1293 u58 58),(R Z4055 u112 112),(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1849,Z2649⟩,⟨⟨(R u71 Z723 71),Z3789,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1414,Z4119,Z1414,Z1414⟩,(R u57 Z2070 57),(R u54 Z2776 54)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u64 Z3221 64),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z949,Z3943,Z949,Z949⟩,Z1586,Z2289⟩,⟨⟨(R u65 Z399 65),Z3432,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1129 7),Z4007,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1748,(R u64 Z2445 64)⟩,⟨⟨Z560,Z3642,Z560,Z560⟩,⟨Z1339,Z4071,Z1339,Z1339⟩,(R Z1903 u69 69),Z2666⟩,⟨⟨Z777,Z3841,Z777,Z777⟩,⟨Z1442,Z4135,Z1442,Z1442⟩,Z2156,Z2833⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u64 Z3275 64),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z979,Z3959,Z979,Z979⟩,Z1624,Z2335⟩,⟨⟨Z450,Z3481,Z450,Z450⟩,⟨Z1181,Z4023,Z1181,Z1181⟩,Z1784,(R u54 Z2547 54)⟩,⟨⟨(R Z602 u5 5),Z3696,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1376,Z4087,Z1376,Z1376⟩,Z1958,Z2688⟩,⟨⟨Z854,Z3885,Z854,Z854⟩,⟨Z1500,Z4151,Z1500,Z1500⟩,(R Z2196 u59 59),Z2859⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3322,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1017,Z3975,Z1017,Z1017⟩,(R u65 Z1670 65),(R Z2376 u112 112)⟩,⟨⟨Z480,Z3522,Z480,Z480⟩,⟨(R u57 Z1225 57),Z4039,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1823,(R Z2615 u59 59)⟩,⟨⟨(R u70 Z676 70),Z3739,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1392,Z4103,Z1392,Z1392⟩,(R u71 Z2003 71),Z2712⟩,⟨⟨Z892,Z3909,Z892,Z892⟩,⟨Z1532,Z4167,Z1532,Z1532⟩,Z2229,(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u125 (R u121 Z3144 121) 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z926,Z3929,Z926,Z926⟩,Z1567,Z2259⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3385,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1089 70),Z3995,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1727,Z2420⟩,⟨⟨Z526,Z3594,Z526,Z526⟩,⟨Z1309,Z4059,Z1309,Z1309⟩,Z1860,Z2653⟩,⟨⟨(R u71 Z730 71),Z3805,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1418,Z4123,Z1418,Z1418⟩,(R u57 Z2078 57),Z2807⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u125 Z3253 125),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z954,Z3947,Z954,Z954⟩,(R u64 Z1597 64),(R Z2300 u61 61)⟩,⟨⟨Z424,Z3439,Z424,Z424⟩,⟨(R u71 Z1144 71),Z4011,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1754,(R u64 Z2455 64)⟩,⟨⟨Z574,Z3653,Z574,Z574⟩,⟨(R Z1347 u59 59),Z4075,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u54 (R u6 Z1915 6) 54),Z2676⟩,⟨⟨(R u1 Z795 1),Z3861,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R Z1452 u61 61),Z4139,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R (R Z2166 u105 105) u122 122),Z2838⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u64 Z3279 64),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z986,(R Z3963 u112 112),Z986,Z986⟩,(R Z1636 u128 128),Z2340⟩,⟨⟨Z457,Z3498,Z457,Z457⟩,⟨Z1194,Z4027,Z1194,Z1194⟩,Z1795,Z2583⟩,⟨⟨(R Z628 u69 69),Z3712,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1380,Z4091,Z1380,Z1380⟩,(R u7 Z1976 7),Z2692⟩,⟨⟨Z863,Z3896,Z863,Z863⟩,⟨Z1511,Z4155,Z1511,Z1511⟩,Z2214,Z2866⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3328,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1027 u5 5),Z3979,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1693,Z2382⟩,⟨⟨Z493,Z3550,Z493,Z493⟩,⟨(R u57 Z1232 57),Z4043,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1827,(R Z2620 u59 59)⟩,⟨⟨(R u7 Z688 7),Z3760,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1402,Z4107,Z1402,Z1402⟩,Z2016,(R u54 Z2755 54)⟩,⟨⟨Z897,Z3913,Z897,Z897⟩,Z1538,Z2233,Z3052⟩⟩⟩,⟨⟨⟨⟨Z35,(R u125 Z3155 125),Z35,Z35⟩,⟨Z933,Z3933,Z933,Z933⟩,Z1572,Z2269⟩,⟨⟨(R u1 Z370 1),Z3410,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1105 u118 118),(R Z3999 u112 112),(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1736,(R Z2429 u112 112)⟩,⟨⟨Z537,Z3602,Z537,Z537⟩,⟨(R (R Z1319 u89 89) u122 122),Z4063,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R Z1877 u5 5),Z2657⟩,⟨⟨Z746,Z3817,Z746,Z746⟩,⟨Z1422,Z4127,Z1422,Z1422⟩,Z2117,Z2812⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u64 Z3267 64),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z965,Z3951,Z965,Z965⟩,(R u64 Z1607 64),(R u125 Z2318 125)⟩,⟨⟨Z433,Z3446,Z433,Z433⟩,⟨(R u71 Z1152 71),Z4015,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1772,(R u57 Z2496 57)⟩,⟨⟨Z578,Z3660,Z578,Z578⟩,⟨Z1356,Z4079,Z1356,Z1356⟩,(R u54 (R u6 Z1925 6) 54),Z2680⟩,⟨⟨Z814,Z3866,Z814,Z814⟩,⟨Z1481,(R Z4143 u112 112),Z1481,Z1481⟩,Z2183,Z2844⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u64 Z3284 64),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z998,Z3967,Z998,Z998⟩,Z1640,Z2348⟩,⟨⟨Z466,Z3508,Z466,Z466⟩,⟨Z1202,Z4031,Z1202,Z1202⟩,Z1799,(R (R (R Z2592 u113 113) u118 118) u122 122)⟩,⟨⟨(R u6 Z650 6),Z3718,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1384,Z4095,Z1384,Z1384⟩,(R u71 Z1988 71),Z2697⟩,⟨⟨Z875,Z3901,Z875,Z875⟩,⟨Z1518,Z4159,Z1518,Z1518⟩,(R Z2221 u123 123),Z2892⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3339,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1054 u69 69),Z3983,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1701,Z2386⟩,⟨⟨Z501,Z3568,Z501,Z501⟩,⟨Z1271,Z4047,Z1271,Z1271⟩,Z1833,Z2639⟩,⟨⟨(R u7 Z700 7),Z3776,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1406,Z4111,Z1406,Z1406⟩,Z2035,(R u54 Z2761 54)⟩,⟨⟨Z902,Z3917,Z902,Z902⟩,Z1544,Z2237,Z3098⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3104 u122 122) u128 128),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z913,Z3922,Z913,Z913⟩,Z1550,Z2242⟩,⟨⟨(R u71 Z312 71),Z3373,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1069 6),Z3988,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1716,Z2394⟩,⟨⟨Z510,Z3575,Z510,Z510⟩,⟨Z1290,Z4052,Z1290,Z1290⟩,Z1842,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u71 Z717 71),Z3784,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1411,Z4116,Z1411,Z1411⟩,(R Z2059 u112 112),(R u54 Z2767 54)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R Z3210 u118 118) u122 122) u128 128),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z945,Z3938,Z945,Z945⟩,Z1582,(R Z2275 u112 112)⟩,⟨⟨(R u1 Z382 1),Z3424,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u7 Z1122 7),Z4004,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1745,(R u64 Z2438 64)⟩,⟨⟨Z554,Z3632,Z554,Z554⟩,⟨Z1330,Z4068,Z1330,Z1330⟩,(R Z1900 u69 69),Z2663⟩,⟨⟨Z763,Z3837,Z763,Z763⟩,⟨Z1434,(R Z4132 u112 112),Z1434,Z1434⟩,(R Z2141 u58 58),Z2821⟩⟩,⟨⟨⟨Z189,(R u64 Z3272 64),Z189,Z189⟩,⟨Z976,Z3956,Z976,Z976⟩,Z1618,Z2332⟩,⟨⟨Z443,Z3472,Z443,Z443⟩,⟨Z1163,Z4020,Z1163,Z1163⟩,Z1778,(R u57 Z2505 57)⟩,⟨⟨Z596,Z3680,Z596,Z596⟩,⟨(R Z1373 u123 123),Z4084,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u70 Z1946 70),Z2685⟩,⟨⟨Z845,Z3882,Z845,Z845⟩,⟨Z1487,Z4148,Z1487,Z1487⟩,(R Z2193 u59 59),Z2855⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3319,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1003,Z3972,Z1003,Z1003⟩,(R u1 Z1653 1),Z2365⟩,⟨⟨Z474,Z3515,Z474,Z474⟩,⟨Z1213,Z4036,Z1213,Z1213⟩,Z1814,Z2601⟩,⟨⟨(R u70 Z670 70),Z3733,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1389,Z4100,Z1389,Z1389⟩,(R u71 Z1999 71),(R u54 Z2706 54)⟩,⟨⟨Z884,Z3906,Z884,Z884⟩,⟨Z1525,Z4164,Z1525,Z1525⟩,Z2226,(R (R Z2909 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u125 (R u121 Z3138 121) 125),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z922,Z3926,Z922,Z922⟩,Z1564,Z2253⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3380,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u54 (R u6 Z1076 6) 54),Z3992,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1722,Z2399⟩,⟨⟨Z519,Z3589,Z519,Z519⟩,⟨(R Z1294 u58 58),Z4056,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1850,Z2650⟩,⟨⟨(R u71 Z726 71),Z3791,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1415,Z4120,Z1415,Z1415⟩,(R u57 Z2072 57),(R u54 Z2777 54)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3237 u59 59) u61 61),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z950,Z3944,Z950,Z950⟩,Z1587,Z2294⟩,⟨⟨(R u65 Z405 65),Z3433,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1130 7),Z4008,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1749,(R u64 Z2449 64)⟩,⟨⟨Z564,Z3645,Z564,Z564⟩,⟨(R Z1344 u59 59),Z4072,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R Z1904 u69 69),Z2667⟩,⟨⟨(R Z787 u112 112),Z3854,(R Z787 u112 112),(R Z787 u112 112)⟩,⟨Z1445,Z4136,Z1445,Z1445⟩,Z2158,Z2834⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u64 Z3276 64),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z981,Z3960,Z981,Z981⟩,Z1627,Z2336⟩,⟨⟨Z451,Z3483,Z451,Z451⟩,⟨Z1186,(R Z4024 u112 112),Z1186,Z1186⟩,Z1786,(R u54 Z2548 54)⟩,⟨⟨Z607,Z3707,Z607,Z607⟩,⟨Z1377,Z4088,Z1377,Z1377⟩,(R u7 Z1962 7),Z2689⟩,⟨⟨Z856,Z3888,Z856,Z856⟩,⟨Z1505,Z4152,Z1505,Z1505⟩,Z2201,(R u64 (R u54 Z2861 54) 64)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3323,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1019,Z3976,Z1019,Z1019⟩,(R u65 Z1673 65),(R Z2377 u112 112)⟩,⟨⟨Z481,Z3545,Z481,Z481⟩,⟨(R u57 Z1226 57),(R Z4040 u112 112),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1824,(R Z2616 u59 59)⟩,⟨⟨(R u70 Z677 70),Z3741,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1393,Z4104,Z1393,Z1393⟩,(R u71 Z2004 71),(R Z2726 u61 61)⟩,⟨⟨Z894,Z3910,Z894,Z894⟩,Z1534,Z2230,(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u125 (R u121 Z3148 121) 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z928,Z3930,Z928,Z928⟩,Z1569,Z2263⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3386,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1095 70),Z3996,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1730,Z2421⟩,⟨⟨Z527,Z3595,Z527,Z527⟩,⟨Z1312,Z4060,Z1312,Z1312⟩,Z1866,Z2654⟩,⟨⟨(R u71 Z732 71),Z3806,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1419,(R Z4124 u112 112),Z1419,Z1419⟩,(R u57 Z2080 57),Z2808⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3262 u123 123) u128 128),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z958,Z3948,Z958,Z958⟩,Z1601,(R Z2301 u61 61)⟩,⟨⟨Z425,Z3441,Z425,Z425⟩,⟨(R u71 Z1146 71),Z4012,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1760,Z2457⟩,⟨⟨Z575,Z3654,Z575,Z575⟩,⟨(R Z1348 u59 59),Z4076,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u6 Z1918 6),Z2677⟩,⟨⟨(R u1 Z798 1),Z3862,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R Z1453 u61 61),(R Z4140 u112 112),(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R (R Z2167 u105 105) u122 122),Z2839⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u64 Z3280 64),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z988,(R Z3964 u112 112),Z988,Z988⟩,(R Z1637 u128 128),Z2341⟩,⟨⟨Z459,Z3500,Z459,Z459⟩,⟨Z1196,Z4028,Z1196,Z1196⟩,Z1796,(R (R (R Z2588 u113 113) u118 118) u122 122)⟩,⟨⟨Z633,Z3713,Z633,Z633⟩,⟨Z1381,Z4092,Z1381,Z1381⟩,(R u7 Z1977 7),Z2693⟩,⟨⟨Z866,Z3897,Z866,Z866⟩,⟨Z1512,Z4156,Z1512,Z1512⟩,(R (R Z2217 u105 105) u123 123),(R u64 (R u54 Z2874 54) 64)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3331,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1035,Z3980,Z1035,Z1035⟩,Z1695,Z2383⟩,⟨⟨Z495,Z3563,Z495,Z495⟩,⟨(R u57 Z1234 57),Z4044,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1828,Z2626⟩,⟨⟨(R u7 Z691 7),Z3762,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1403,Z4108,Z1403,Z1403⟩,Z2019,(R u54 Z2758 54)⟩,⟨⟨Z898,Z3914,Z898,Z898⟩,Z1539,Z2234,(R u64 Z3069 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3158,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z935,Z3934,Z935,Z935⟩,Z1573,(R Z2270 u112 112)⟩,⟨⟨(R u1 Z373 1),Z3412,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1110,(R Z4000 u112 112),Z1110,Z1110⟩,Z1741,(R Z2430 u112 112)⟩,⟨⟨Z550,Z3613,Z550,Z550⟩,⟨(R (R Z1320 u89 89) u122 122),Z4064,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z1879,Z2659⟩,⟨⟨Z751,Z3823,Z751,Z751⟩,⟨Z1425,Z4128,Z1425,Z1425⟩,Z2126,Z2817⟩⟩,⟨⟨⟨Z161,(R u64 Z3268 64),Z161,Z161⟩,⟨Z972,Z3952,Z972,Z972⟩,Z1608,(R Z2324 u105 105)⟩,⟨⟨Z434,Z3462,Z434,Z434⟩,⟨(R u71 Z1153 71),Z4016,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1773,(R u57 Z2497 57)⟩,⟨⟨Z579,Z3661,Z579,Z579⟩,⟨Z1365,Z4080,Z1365,Z1365⟩,(R u70 Z1935 70),Z2681⟩,⟨⟨(R u65 Z821 65),Z3868,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1482,(R Z4144 u112 112),Z1482,Z1482⟩,Z2185,Z2849⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u64 Z3286 64),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z999,Z3968,Z999,Z999⟩,(R u1 Z1644 1),Z2360⟩,⟨⟨Z468,Z3509,Z468,Z468⟩,⟨Z1204,Z4032,Z1204,Z1204⟩,Z1800,(R (R Z2593 u118 118) u122 122)⟩,⟨⟨(R u70 Z661 70),Z3719,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1385,Z4096,Z1385,Z1385⟩,(R u71 Z1991 71),Z2700⟩,⟨⟨Z876,Z3902,Z876,Z876⟩,⟨Z1519,Z4160,Z1519,Z1519⟩,(R (R Z2222 u105 105) u123 123),Z2904⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3341,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1055 u69 69),Z3984,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1704,Z2387⟩,⟨⟨Z503,Z3569,Z503,Z503⟩,⟨Z1272,Z4048,Z1272,Z1272⟩,Z1835,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u7 Z701 7),Z3778,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1407,Z4112,Z1407,Z1407⟩,Z2038,(R u54 Z2762 54)⟩,⟨⟨Z903,Z3918,Z903,Z903⟩,Z1545,Z2238,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2449881 ok2449881)
