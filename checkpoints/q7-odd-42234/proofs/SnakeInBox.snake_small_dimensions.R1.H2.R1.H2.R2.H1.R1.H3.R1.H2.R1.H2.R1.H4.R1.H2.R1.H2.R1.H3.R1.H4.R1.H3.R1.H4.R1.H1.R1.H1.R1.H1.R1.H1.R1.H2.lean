import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1835083 : Store4 := (node (node (node (node (node (lf 1335443) (lf 1468229558850879559) (lf 958515) (lf 1335443)) (node (lf 10805829783) (lf 120960776315076) (lf 3260711) (lf 10805829783)) (node (lf 4228243495) (lf 123710025162911) (lf 3408231) (lf 4228243495)) (node (lf 12953526455) (lf 62129453998121) (lf 105565196386356) (lf 12953526455))) (node (node (lf 13825851550) (lf 1477237858288402505) (lf 7986667575) (lf 13825851550)) (node (lf 11476983971) (lf 122060220711062) (lf 3424567) (lf 11476983971)) (node (lf 1080969475564880044) (lf 123709622460577) (lf 3473779) (lf 1080969475564880044)) (node (lf 1414164371881738282) (lf 15638012073) (lf 109964048269376) (lf 1414164371881738282))) (node (node (lf 118209782161559) (lf 15906513101) (lf 1958111) (lf 118209782161559)) (node (lf 100617059360931) (lf 15101272279) (lf 3424585) (lf 100617059360931)) (node (lf 31339772698647) (lf 128108474179749) (lf 1474612) (lf 31339772698647)) (node (lf 12953575599) (lf 7449927759) (lf 126458065109076) (lf 12953575599))) (node (node (lf 101715094462613) (lf 123709085573321) (lf 3547567) (lf 101715094462613)) (node (lf 101716705222823) (lf 1558297154291384346) (lf 3359067) (lf 101716705222823)) (node (lf 104465886920854) (lf 131407143297191) (lf 117657945423896) (lf 104465886920854)) (node (lf 106115288670369) (lf 111225898279995991999184944) (lf 106115288670369) (lf 106115288670369)))) (node (node (node (lf 11275534473) (lf 127007486189767) (lf 811091) (lf 11275534473)) (node (lf 14966579351) (lf 52232641470487) (lf 3457321) (lf 14966579351)) (node (lf 12819226791) (lf 14967038111) (lf 3539303) (lf 12819226791)) (node (lf 101716973658265) (lf 128108608659625) (lf 123157382692916) (lf 101716973658265))) (node (node (lf 99516339626131) (lf 128107132035271) (lf 1900728) (lf 99516339626131)) (node (lf 125906229469349) (lf 48934106603545) (lf 3359035) (lf 125906229469349)) (node (lf 1482805) (lf 1013431976446263456) (lf 3309943) (lf 1482805)) (node (lf 532541) (lf 1630363545496207434) (lf 125357211287616) (lf 532541))) (node (node (lf 118209782210711) (lf 1695823) (lf 8657969249) (lf 118209782210711)) (node (lf 819750800968704162) (lf 14564368585) (lf 3375445) (lf 819750800968704162)) (node (lf 34638307581975) (lf 1892455) (lf 1736788) (lf 34638307581975)) (node (lf 864796144030826654) (lf 16175194319) (lf 126458199326806) (lf 864796144030826654))) (node (node (lf 7969822186296669536392) (lf 1080987069898670284) (lf 3162391) (lf 7969822186296669536392)) (node (lf 8560118009301034123400) (lf 761941) (lf 3408225) (lf 8560118009301034123400)) (node (lf 31339772813337) (lf 1071984270166769830) (lf 131951596797976) (lf 31339772813337)) (node (lf 869299194036617376) (lf 132507192074449) (lf 869299194036617376) (lf 869299194036617376)))) (node (node (node (lf 1679517) (lf 127008023044291) (lf 958565) (lf 1679517)) (node (lf 1297089473536073758) (lf 103367511432038939215052822) (lf 3375413) (lf 1297089473536073758)) (node (lf 35737416622121) (lf 106390194929471084095537232) (lf 3408241) (lf 35737416622121)) (node (lf 12953526425) (lf 15638257865) (lf 105565330604086) (lf 12953526425))) (node (node (lf 117110136348821) (lf 119310502109321) (lf 15571026104) (lf 117110136348821)) (node (lf 1026919682631049378) (lf 53332287332425) (lf 3440961) (lf 1026919682631049378)) (node (lf 1387172460663054386) (lf 1876069) (lf 3416479) (lf 1387172460663054386)) (node (lf 106115557138589) (lf 925805) (lf 117661166649416) (lf 106115557138589))) (node (node (lf 1253401) (lf 14027448519) (lf 3187075) (lf 1253401)) (node (lf 57727649128487) (lf 14564270233) (lf 3490133) (lf 57727649128487)) (node (lf 93696104730989123407757334) (lf 61029808136231) (lf 1884262) (lf 93696104730989123407757334)) (node (lf 96716463925156082222497824) (lf 1080995317645164718) (lf 131956428636256) (lf 96716463925156082222497824))) (node (node (lf 87421711769747) (lf 1744981) (lf 3375385) (lf 87421711769747)) (node (lf 12685025453) (lf 123160135041180) (lf 3514795) (lf 12685025453)) (node (lf 35737953542185) (lf 57731273498697) (lf 109962437656616) (lf 35737953542185)) (node (lf 117111747289283) (lf 1085498367919587504) (lf 117111747289283) (lf 117111747289283)))) (node (node (node (lf 148439304618014) (lf 1646665) (lf 7852564533) (lf 148439304618014)) (node (lf 864779649745649816) (lf 122060287959238) (lf 3506485) (lf 864779649745649816)) (node (lf 132504104607919) (lf 123710025212065) (lf 3506545) (lf 132504104607919)) (node (lf 4228358171) (lf 15638241481) (lf 123157516910646) (lf 4228358171))) (node (node (lf 1237015) (lf 1663051) (lf 1711438234930348092) (lf 1237015)) (node (lf 1324087980348211239) (lf 123709622509781) (lf 3547567) (lf 1324087980348211239)) (node (lf 103366442524820) (lf 1603345245998456930) (lf 3539325) (lf 103366442524820)) (node (lf 4362592311) (lf 132507057823917) (lf 131954818023496) (lf 4362592311))) (node (node (lf 1261056277933662230) (lf 16040714439) (lf 3416479) (lf 1261056277933662230)) (node (lf 10920940896786848227366) (lf 6376022043) (lf 3424599) (lf 10920940896786848227366)) (node (lf 104465954168998) (lf 108203214782563847118569510) (lf 100065759117336) (lf 104465954168998)) (node (lf 96718788228420168508112928) (lf 62129722695761) (lf 96718788228420168508112928) (lf 96718788228420168508112928))) (node (node (lf 12684861589) (lf 1531287650886656082) (lf 3490073) (lf 12684861589)) (node (lf 15906349229) (lf 6376054863) (lf 3424613) (lf 15906349229)) (node (lf 106115288719541) (lf 57731273269289) (lf 125355600674856) (lf 106115288719541)) (node (lf 954875284611965122) (lf 1085497268139327664) (lf 954875284611965122) (lf 954875284611965122))))) (node (node (node (node (lf 1597587) (lf 1468229559387799623) (lf 974947) (lf 1597587)) (node (lf 12819112095) (lf 120960776315028) (lf 3375401) (lf 12819112095)) (node (lf 7449468967) (lf 15101321423) (lf 3424615) (lf 7449468967)) (node (lf 12416639145) (lf 132506789404901) (lf 109963242962996) (lf 12416639145))) (node (node (lf 10134659219) (lf 119310502125765) (lf 1684411688424226870) (lf 10134659219)) (node (lf 99517145063587) (lf 1777753) (lf 3473719) (lf 99517145063587)) (node (lf 3691421747) (lf 1013431976714764496) (lf 3506547) (lf 3691421747)) (node (lf 1414164371881738266) (lf 8855486620552901755048) (lf 116561118134336) (lf 1414164371881738266))) (node (node (lf 100615985488019) (lf 14832738501) (lf 1958079) (lf 100615985488019)) (node (lf 127005338427555) (lf 14564384969) (lf 3457353) (lf 127005338427555)) (node (lf 65424767508503) (lf 129757943210180) (lf 1490998) (lf 65424767508503)) (node (lf 12953575583) (lf 16175194343) (lf 131955623329876) (lf 12953575583))) (node (node (lf 119307280507029) (lf 132506252353743) (lf 3383707) (lf 119307280507029)) (node (lf 128104984289447) (lf 1810525) (lf 3391835) (lf 128104984289447)) (node (lf 1515577) (lf 130857454854342) (lf 123155503644696) (lf 1515577)) (node (lf 7121298999747529801888) (lf 111225898279995991730552880) (lf 7121298999747529801888) (lf 7121298999747529801888)))) (node (node (node (lf 13423018121) (lf 127008023060679) (lf 811059) (lf 13423018121)) (node (lf 14966841503) (lf 103367511432038939215151174) (lf 3506473) (lf 14966841503)) (node (lf 16040452263) (lf 1008928926440472734) (lf 3359083) (lf 16040452263)) (node (lf 12416622761) (lf 16175145191) (lf 125356405981236) (lf 12416622761))) (node (node (lf 117110136283283) (lf 128106595147913) (lf 1769656) (lf 117110136283283)) (node (lf 125906229502117) (lf 53332287348809) (lf 3391803) (lf 125906229502117)) (node (lf 1387141674337476658) (lf 6913040483) (lf 3449251) (lf 1387141674337476658)) (node (lf 499765) (lf 1630363545496207402) (lf 126456722931776) (lf 499765))) (node (node (lf 819742003801809042) (lf 5436465223) (lf 8657969217) (lf 819742003801809042)) (node (lf 1035923583082487970) (lf 14564368537) (lf 3391829) (lf 1035923583082487970)) (node (lf 93696104730989123407855654) (lf 57731273482279) (lf 1753174) (lf 93696104730989123407855654)) (node (lf 1581121) (lf 16175194287) (lf 131955757547606) (lf 1581121))) (node (node (lf 7969822190145161576584) (lf 5839167571) (lf 3227927) (lf 7969822190145161576584)) (node (lf 8560118009301034107016) (lf 6510321749) (lf 3440993) (lf 8560118009301034107016)) (node (lf 35737953558569) (lf 130857387475110) (lf 98967321215016) (lf 35737953558569)) (node (lf 869298094524989600) (lf 132507192074417) (lf 869298094524989600) (lf 869298094524989600)))) (node (node (node (lf 1679533) (lf 127008023109831) (lf 958549) (lf 1679533)) (node (lf 123705863954585) (lf 122610110881991) (lf 3391797) (lf 123705863954585)) (node (lf 62126769446953) (lf 106390194929471084095537184) (lf 3441009) (lf 62126769446953)) (node (lf 12416524441) (lf 15638257833) (lf 109963377180726) (lf 12416524441))) (node (node (lf 810733705035423890) (lf 8560262138234951729288) (lf 7852630077) (lf 810733705035423890)) (node (lf 1368103) (lf 53332287332377) (lf 3473729) (lf 1368103)) (node (lf 1387172460931489842) (lf 13134604257418583777378) (lf 3441021) (lf 1387172460931489842)) (node (lf 105565801316524) (lf 893029) (lf 123158724870216) (lf 105565801316524))) (node (node (lf 31338296188951) (lf 14966989007) (lf 3252619) (lf 31338296188951)) (node (lf 1333096279248805926) (lf 8265118743802991411352) (lf 3539285) (lf 1333096279248805926)) (node (lf 105015777091751) (lf 108203214782563847118798918) (lf 1966192) (lf 105015777091751)) (node (lf 96718788228421268288241712) (lf 1974385) (lf 126459138850916) (lf 96718788228421268288241712))) (node (node (lf 10805813397) (lf 12544308438262711230546) (lf 3408153) (lf 10805813397)) (node (lf 15906250925) (lf 1826911) (lf 3539297) (lf 15906250925)) (node (lf 35737953542169) (lf 57731273498665) (lf 116559507521576) (lf 35737953542169)) (node (lf 125908377182403) (lf 8892402629997261095088) (lf 125908377182403) (lf 125908377182403)))) (node (node (node (lf 1433759) (lf 12101532535098593321030) (lf 7852433461) (lf 1433759)) (node (lf 1008894837821505688) (lf 122060287959190) (lf 3522869) (lf 1008894837821505688)) (node (lf 132504104607913) (lf 123710025179345) (lf 3359091) (lf 132504104607913)) (node (lf 4094058523) (lf 15638241449) (lf 125356540198966) (lf 4094058523))) (node (node (lf 47830836387863) (lf 647243) (lf 1711438234393477180) (lf 47830836387863)) (node (lf 1324114369164197927) (lf 119311441764553) (lf 3227975) (lf 1324114369164197927)) (node (lf 101167217803412) (lf 1603345246266892386) (lf 3383707) (lf 101167217803412)) (node (lf 106115691372719) (lf 131957301805228) (lf 117661971955796) (lf 106115691372719))) (node (node (lf 10330573028833030774806) (lf 16040845519) (lf 3449251) (lf 10330573028833030774806)) (node (lf 1333122668064800809) (lf 6375956507) (lf 3473751) (lf 1333122668064800809)) (node (lf 104465954168982) (lf 131407277777095) (lf 105563317338136) (lf 104465954168982)) (node (lf 106115691389105) (lf 70926084186161) (lf 106115691389105) (lf 106115691389105))) (node (node (lf 14832345237) (lf 1531287651155091538) (lf 3522841) (lf 14832345237)) (node (lf 8707709976289488486564) (lf 6376054815) (lf 3457381) (lf 8707709976289488486564)) (node (lf 101717107974297) (lf 62129454227529) (lf 126455112319016) (lf 101717107974297)) (node (lf 1026932878649893058) (lf 974965) (lf 1026932878649893058) (lf 1026932878649893058))))) (node (node (node (node (lf 1597603) (lf 127007083520195) (lf 974931) (lf 1597603)) (node (lf 14966595743) (lf 118761551593620) (lf 3408169) (lf 14966595743)) (node (lf 11879702695) (lf 15101321375) (lf 3457383) (lf 11879702695)) (node (lf 12416639129) (lf 15638257893) (lf 116560312827956) (lf 12416639129))) (node (node (lf 84672462880915) (lf 128106595147973) (lf 15638143161) (lf 84672462880915)) (node (lf 125905424130211) (lf 53332287348821) (lf 3506487) (lf 125905424130211)) (node (lf 434227) (lf 1013431976714764448) (lf 3539315) (lf 434227)) (node (lf 1548349) (lf 7315677227) (lf 117660629778496) (lf 1548349))) (node (node (lf 118208171532435) (lf 15906480325) (lf 1827007) (lf 118208171532435)) (node (lf 127005875298467) (lf 14564384921) (lf 3490121) (lf 127005875298467)) (node (lf 34638307680279) (lf 129757943210148) (lf 1572928) (lf 34638307680279)) (node (lf 12819292335) (lf 132507192058063) (lf 123159664394326) (lf 12819292335))) (node (node (lf 101715631349911) (lf 1008921229322191048) (lf 3162383) (lf 101715631349911)) (node (lf 128105521160359) (lf 6510321749) (lf 3440987) (lf 128105521160359)) (node (lf 35737953558581) (lf 130857454854310) (lf 125354526933016) (lf 35737953558581)) (node (lf 869299194305118384) (lf 111225898279994892218925104) (lf 869299194305118384) (lf 869299194305118384)))) (node (node (node (lf 13423149193) (lf 118211393151171) (lf 679987) (lf 13423149193)) (node (lf 1318945) (lf 103367511432038939215151126) (lf 3522857) (lf 1318945)) (node (lf 16040583343) (lf 1843297) (lf 3391851) (lf 16040583343)) (node (lf 12416622745) (lf 132506789404873) (lf 126455917625396) (lf 12416622745))) (node (node (lf 117108525703317) (lf 119311039013061) (lf 15571026104) (lf 117108525703317)) (node (lf 810742502202319010) (lf 53332287348761) (lf 3375425) (lf 810742502202319010)) (node (lf 11363716799950966136882) (lf 827491) (lf 3375485) (lf 11363716799950966136882)) (node (lf 4362575925) (lf 1941613) (lf 131954281152576) (lf 4362575925))) (node (node (lf 963857191877664914) (lf 7449731147) (lf 8657838145) (lf 963857191877664914)) (node (lf 1035927981531652258) (lf 15101272265) (lf 3424597) (lf 1035927981531652258)) (node (lf 93696104730989123407855638) (lf 65427989127207) (lf 1835104) (lf 93696104730989123407855638)) (node (lf 35738356162593) (lf 16040911055) (lf 125359358771296) (lf 35738356162593))) (node (node (lf 7969822190145161560200) (lf 696403) (lf 3277079) (lf 7969822190145161560200)) (node (lf 1400875) (lf 123709890928845) (lf 3473761) (lf 1400875)) (node (lf 35737953558553) (lf 1908841) (lf 100066832859176) (lf 35737953558553)) (node (lf 13356277955) (lf 132507191877809) (lf 13356277955) (lf 13356277955)))) (node (node (node (lf 13691617436) (lf 963883583378350274) (lf 958517) (lf 13691617436)) (node (lf 123708011454623) (lf 122610110881943) (lf 3424565) (lf 123708011454623)) (node (lf 1369155862660497448) (lf 106390194929471083827036192) (lf 3457393) (lf 1369155862660497448)) (node (lf 7084382990303170461848) (lf 128108608430249) (lf 116560447045686) (lf 7084382990303170461848))) (node (node (lf 954848893111279762) (lf 8560262142083443769480) (lf 1711438234930479196) (lf 954848893111279762)) (node (lf 30239724216359) (lf 48933972287513) (lf 3506497) (lf 30239724216359)) (node (lf 1387172460931514421) (lf 13134604257418583777378) (lf 3473789) (lf 1387172460931514421)) (node (lf 105565801316508) (lf 7584194661) (lf 125357748158536) (lf 105565801316508))) (node (node (lf 48930482233367) (lf 16040730831) (lf 3285391) (lf 48930482233367)) (node (lf 1333122667527872550) (lf 6376104011) (lf 3359063) (lf 1333122667527872550)) (node (lf 105015777091735) (lf 108203214782563847118798886) (lf 92369177608216) (lf 105015777091735)) (node (lf 96718788228421268288241696) (lf 62129856946257) (lf 131956697071716) (lf 96718788228421268288241696))) (node (node (lf 12684894365) (lf 1531274456747122770) (lf 3424537) (lf 12684894365)) (node (lf 12684992677) (lf 6510338135) (lf 3375461) (lf 12684992677)) (node (lf 31339638497305) (lf 62129454243913) (lf 117659019165736) (lf 31339638497305)) (node (lf 125908377215173) (lf 1085498367919390896) (lf 125908377215173) (lf 125908377215173)))) (node (node (node (lf 1695903) (lf 1477237858288345158) (lf 7986798679) (lf 1695903)) (node (lf 1008911880453079196) (lf 118761685827734) (lf 3359031) (lf 1008911880453079196)) (node (lf 864788446912544936) (lf 123710025179297) (lf 3391859) (lf 864788446912544936)) (node (lf 4093992987) (lf 16175145161) (lf 126456051843126) (lf 4093992987))) (node (node (lf 47832447000599) (lf 14027432133) (lf 1711431637323710524) (lf 47832447000599)) (node (lf 127005338443943) (lf 14564384981) (lf 3375433) (lf 127005338443943)) (node (lf 1499191) (lf 1603345246266916965) (lf 1245208) (lf 1499191)) (node (lf 106115691372703) (lf 1957999) (lf 123159530176596) (lf 106115691372703))) (node (node (lf 1261056277933719577) (lf 1712209) (lf 3482023) (lf 1261056277933719577)) (node (lf 101716168335525) (lf 5570650139) (lf 3490135) (lf 101716168335525)) (node (lf 101167352037526) (lf 131407277777063) (lf 109961363914776) (lf 101167352037526)) (node (lf 106115691389089) (lf 62129722499121) (lf 106115691389089) (lf 106115691389089))) (node (node (lf 14832607389) (lf 1531287651155116117) (lf 3178785) (lf 14832607389)) (node (lf 3288719403) (lf 123710025162959) (lf 3506533) (lf 3288719403)) (node (lf 12416639157) (lf 62129454227497) (lf 131952670539816) (lf 12416639157)) (node (lf 1630279) (lf 958563) (lf 1630279) (lf 1630279))))) (node (node (node (node (lf 13020446866) (lf 118211393167559) (lf 974899) (lf 13020446866)) (node (lf 12819095703) (lf 1761367) (lf 3424553) (lf 12819095703)) (node (lf 16040468655) (lf 14967038159) (lf 3506535) (lf 16040468655)) (node (lf 12953526453) (lf 128108608659657) (lf 117659824472116) (lf 12953526453))) (node (node (lf 117108257235091) (lf 119311039013063) (lf 1900760) (lf 117108257235091)) (node (lf 125906229436579) (lf 48934106603593) (lf 3522871) (lf 125906229436579)) (node (lf 450611) (lf 1013431976714698912) (lf 3252619) (lf 450611)) (node (lf 4362575925) (lf 7449894987) (lf 123158187999296) (lf 4362575925))) (node (node (lf 118209782145171) (lf 15906611405) (lf 15973728446) (lf 118209782145171)) (node (lf 127005875364007) (lf 15101272277) (lf 3539273) (lf 127005875364007)) (node (lf 30239992635415) (lf 127558718357668) (lf 1638472) (lf 30239992635415)) (node (lf 12819292319) (lf 132507192058031) (lf 125358687682646) (lf 12819292319))) (node (node (lf 119307280490633) (lf 1080978823360118984) (lf 3244303) (lf 119307280490633)) (node (lf 8560118005452542083208) (lf 794717) (lf 3375457) (lf 8560118005452542083208)) (node (lf 31339772813353) (lf 127558852591782) (lf 126454038577176) (lf 31339772813353)) (node (lf 869299194305118368) (lf 132507192107241) (lf 869299194305118368) (lf 869299194305118368)))) (node (node (node (lf 1417373) (lf 127007486173379) (lf 13651122103079349665842) (lf 1417373)) (node (lf 53330676293657) (lf 103367511405016791359471638) (lf 3178801) (lf 53330676293657)) (node (lf 1450033) (lf 53332690051105) (lf 3375473) (lf 1450033)) (node (lf 12953526441) (lf 132506789404841) (lf 131953475846196) (lf 12953526441))) (node (node (lf 117110136316053) (lf 128107668906181) (lf 15571026104) (lf 117110136316053)) (node (lf 1026915284316102818) (lf 48934106505241) (lf 3408193) (lf 1026915284316102818)) (node (lf 11363716799950966136882) (lf 843875) (lf 3391869) (lf 11363716799950966136882)) (node (lf 106115557138605) (lf 7584194661) (lf 116561655005256) (lf 106115557138605))) (node (node (lf 963870386419851410) (lf 6375989319) (lf 70926084087873) (lf 963870386419851410)) (node (lf 1384489) (lf 15101272217) (lf 3473749) (lf 1384489)) (node (lf 93696104703966975552176150) (lf 57731273252903) (lf 1867876) (lf 93696104703966975552176150)) (node (lf 35738221944865) (lf 16040911023) (lf 126458870415456) (lf 35738221944865))) (node (node (lf 253979) (lf 712787) (lf 3293463) (lf 253979)) (node (lf 11879686309) (lf 123709890928797) (lf 3490145) (lf 11879686309)) (node (lf 31339772715033) (lf 62129454243941) (lf 105564391079976) (lf 31339772715033)) (node (lf 111063963566275) (lf 1085498367919587536) (lf 111063963566275) (lf 111063963566275)))) (node (node (node (lf 647215) (lf 1035941177416278210) (lf 7852564565) (lf 647215)) (node (lf 123708011454621) (lf 122609976533143) (lf 3473717) (lf 123708011454621)) (node (lf 1369155863667154990) (lf 106390194929469984315408416) (lf 3482023) (lf 1369155863667154990)) (node (lf 4228358187) (lf 16175145189) (lf 117659958689846) (lf 4228358187))) (node (node (lf 954862087519248530) (lf 8560262142083443753096) (lf 1711438234930479164) (lf 954862087519248530)) (node (lf 56628540153895) (lf 53332287234073) (lf 3522881) (lf 56628540153895)) (node (lf 103366442524836) (lf 1603340847951945826) (lf 3506557) (lf 103366442524836)) (node (lf 1564735) (lf 132507057823949) (lf 126457259802696) (lf 1564735))) (node (node (lf 48932092846103) (lf 14966972615) (lf 3318163) (lf 48932092846103)) (node (lf 1333122668064743462) (lf 6241804363) (lf 3408215) (lf 1333122668064743462)) (node (lf 105015642742935) (lf 108203214755541699262988326) (lf 98966247473176) (lf 105015642742935)) (node (lf 96718788228421268019740704) (lf 62129856913489) (lf 131956831289446) (lf 96718788228421268019740704))) (node (node (lf 14832378013) (lf 12544308438262711230546) (lf 3473689) (lf 14832378013)) (node (lf 15906218149) (lf 6510338127) (lf 3391845) (lf 15906218149)) (node (lf 35737953443865) (lf 62129454243881) (lf 123156577386536) (lf 35737953443865)) (node (lf 125908377247941) (lf 1085498367650955440) (lf 125908377247941) (lf 125908377247941)))) (node (node (node (lf 1695919) (lf 12101532535098593321030) (lf 7986798647) (lf 1695919)) (node (lf 11208532131) (lf 999917878962077846) (lf 3408183) (lf 11208532131)) (node (lf 1080961229026328744) (lf 123710025113761) (lf 3424627) (lf 1080961229026328744)) (node (lf 3422904347) (lf 16175145129) (lf 131953610063926) (lf 3422904347))) (node (node (lf 1252047979033116695) (lf 14832771277) (lf 14020102020550485573692) (lf 1252047979033116695)) (node (lf 127005875314855) (lf 119311441764505) (lf 3408201) (lf 127005875314855)) (node (lf 34638441930775) (lf 130307766132933) (lf 1376296) (lf 34638441930775)) (node (lf 12953575607) (lf 7584211047) (lf 125358553464916) (lf 12953575607))) (node (node (lf 88520954929301) (lf 62128917192777) (lf 3514795) (lf 88520954929301)) (node (lf 128104447402149) (lf 1558297154291384394) (lf 3539287) (lf 128104447402149)) (node (lf 855785096552431766) (lf 128108608413863) (lf 116558433779736) (lf 855785096552431766)) (node (lf 106115557171361) (lf 111225898279995991999184976) (lf 106115557171361) (lf 106115557171361))) (node (node (lf 2080595991) (lf 119311307415701) (lf 3227943) (lf 2080595991)) (node (lf 3154468903) (lf 15101321431) (lf 3359079) (lf 3154468903)) (node (lf 106115288719529) (lf 57731139051561) (lf 100067638165556) (lf 106115288719529)) (node (lf 56630687899719) (lf 958547) (lf 56630687899719) (lf 56630687899719))))))
set_option maxRecDepth 524288 in
private def p1835083 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x116426584f704f20ce433bc5490a9e0af41c2842c8ce719dc2a886730a82189c2418463093a19e6093814a8c4f034c06b862706da18e42a24677898a035c241848508c6116424e84ff0996052c205840d06ae09e40fe8549057a0a72262c36d0989194633985410ca2154433ac3930cdd19ce0918131029619c62f584908cdf062c214466d811e1512328c1270cd215340a58651093a0af4231854909920b9413e466b88b21402328c14b093a118c24881310a8218fc32f83a10736151c2a7832b0ca119a6160847e8ccf05e40ad4663860e0c24010465d877a0d9200bc039002e197401e86628ccb060c21446638a8614fc059818302b9126e230849a8cbb19742a580170cbe14fa330c18f023603a232fc36d0c8d19762a580170a7e015401c864707420e6c1cf83930a8e153c2a985510656195c329854c8cb709e432cc45f09a1195e047825f0a8a08840c784bf08b213dc30c85490cab0af421546538582194420c8541031610aa328c33909ee116425f821d03fa0a72327c2790c9b13ec28b84ce8c9709e409884d10c9313c424c46478a4e1514322c18f0851190e25f86418a62132a31fc18b085918f62fb84968a4f023c2a684818582109a15cc2b908ff0bfc14d445585ce10e205ac54f01230cac19c401780a600e404880b506da005c01e8543016618a42a084bb024a124423184a90c5e15140d38455034111b6163842688ab06dc0b040bb803202ec23381cd8a4e11fa00bc0b506da0244059805300fe00e42a581cd0a8600fc314846b08da1504229845508ce1204092834f0922118c2548017003204040d081a70a8a18be0c08428802f0db400b80bb098b0de42328546839b02cc1b680b70c7a154209ac429084e061c15e85410a92106c09840b5812202cc0298039016a00f42a181cd01b6121422c8493097504ae0958401026912ee31485410917049423ec1ab0255073605981cd0a850d2e0de81bb004102d604880b300a600e42a580b50a8618a42a0834f09261164242834b01b50d3e09281310256106c0d385490a8a0af41a6c18108550d2e05981cd8c52150409282f90c5e118c1a581b7039a057c0c0854485f3043c04682f88697043c04684a903420be60d281cf0a8a06040f5420381fe122a05ac54b012202cc02a805300fe051c0a480b7016a154423e861f0a8e043c2a58551011a0d2c00c846708a612ec101821d097a12fc23184590952124c17c81a08697092c25e84bf08c6116425484930342043c04682f9834a073c2a281eb030e1504098841b083215242a78289857a067e1c28426833b087407fc45f09890246059805500a600e40cf819d012203fc05b854305f20db41a58379069e0d342a386290a8204ac248846309aa146c232854b0c820a24207841b0c7d1906145826b0c7f1524310c2c9084d1196161842685f3150c0ce819f00a600e431040ff812201fc07f819d033e02cc02a80530072154431f8543017611fc240845308aa119c2368019007e0be4137862106da18a42a0812b09221264231845f09aa134423283fb04f21524214842703020b1c2a2808f0a99188606d848508b2124c310463f8aa202cc02a8053007a152c23e836d0c7b187c2a383810aa618ee1e183648c73061c214447d8a96154406d848b08be131430f85470496087400c8203022f119c29384ba812301fc0ce819f01660154029803901a202442a181170a9609bc23e841d0c5e118c28d832f081e18a42a0812b0836106424985490a9e116425f86330c6f151c31ac1ff043918ce16486318732109a317c4910c4304ac314854088fb09bc2a180ff0166154405d847f08a6119c00c823b05f218a42a0812b0922124c24b849908c6116422e845f09aa142c25f84fb09a218841c8846507f6100c19c82790a9e15240fa836506860ef41d683a888cb0a2c187c1fd06cd045e2a180ff016600e4143803f08d611b4229845508ce120400c80bb04760cbc1e086290a8204ac2488493092e1264231845908ba117c27084ff097e13ec268862105860a740fe835307f6101419c82790a9e15240fa811705020b8c16f42f7838e0714010409180fe03fc06880b300aa014c01c803d016e024216cc26d04f1092615d829c822f0bcc17b829b05721532048c54b0aa206740cf861f0a8e092400c846508ce1144229847d091e12ec101821d097e130422c845b099613ac3138091022e097c31782f3061e0b6430582750a91092612584bf08b2124c09582490a8118be224862e8493023431382488c5f0b9c18842498492043c2a2818703d218b60e181c1004118ae2a1862982fa0572313c08f022615342a982c10c4b0e2c213462387620f7a310c5470497087412582208c3f082c1c883668c3b124430dc53b09fd186620b83388c2f0cac19a461580d201b4040809c8c270b3c215461180560a0a307c1af00291836136840e8c170af414d4609868e0d1412283b90029181e1a38345048a07e2300c2590c01181619683af0755180e29d850a8c03043401045ff877e173a2fec4ff0a76120a2fdc4a30bf3145c28245f788ba13ea2fac03d029917ce05b814a8be3135423184c88bdf124409745ed877e0d522f5c53b093917a627f83528bcf0ed42f2c1ad086d178e10582988bc310741a945df88b614ca2eec235046608f413445db80820a722ecc0bf06cd) (ReplayFast.packedGroup 6 0x36c19c86b3090904fe12c83f681fb082c1b1403f827e152c00b8039007e06dc0cc86890a8203f408a816302ea14fc214842b06da0e841cf839b05820af42a385530a9e15342a4825f082e0b643218220822b0174095829f08e503f601c813f007e06dc34485410332152c15180570256124c22c84850856060c29f82b90aa2131406b80b302c100fe09f854b002e00e401f80fd02c6045433d8544828f0424010411582c605cc0bb85410a7e014c21482c1057a0b0c1cf854d0a92151c2a982e504ea097c22784cd062e116c27540fd80ba11cc22c849309960d3c2a0805305820af42a6854901a30b9413a407f85ca152201fc07f027e04f401f846f08ae14a4235845308ce11a4228848f002e00e41518057069a0a8c2a5813d0a8a014c2a0834f024a069c2488493092e118c22c845d095213fc285851b095e13ec0d081d503a203f400c823b01a20fec201842307820ea41ed8553022a131419c854f028b0e5c21340d184760a8c15c8551065e0f041d483db022a05142a481d7053a03440fe8352828b106c306413f8a96005c2a1827d0a8a051c09f8149028a151423e805d08e611dc22c845d09261224261813506da1af406b85470a7e08840c7839f0856154c160825f0a9911f62a282a30d76150434b848508b2124c23e469785461afc2a382b70a9a1204215836d031e1a5a35fc4270d7b0db41d086968d77061c215449d826210ac0c38540853f14c42494147802e00e40a1849d0282051c350805d08e611dc22c845d0926130c30f8547026a0db4352821d0a9a07f417f82c1053d1a961b686a50d730884358c25f0aa5187e161861e8d5704c42a0414380720fec2028407083e050c2a882b900ba11cc22c8493099604c413c85410a921a9e0c3865485730a8c35582a305720a742a6820b0d4d127600b86b1093a058c0b7853f085210ac32b836d07420e6c1cf82c1057a15442a3854f0aa615342a486b784be105c35ac32b04420ce425f86b38a6213da24ec05d08e211cc2318459093a132c0a58401081a09e42a482bd0d5d1ac615180570d5f10ac2138187031e0db42a0853f0246035c0a586a98bd6120a23cc4f108f109f62a1854b002e00e413e86a90372150c34a854a8d57152415982b50a9a151c17f86aa8d2b0a8c0b681d70a920acc23f854c83af0a8c15c84270a9a0db415b8547073a0e842a9853f089e035c08984890d2a075a356c39d084d1aae105829e895b127429d84ac8d53152c13e854300721a8230fc61f084d1a9e15b85468d430a8c213861f0a8e0adc15a86a08c3f02cc30f86a68d4b0e2c1cf86a50aa11a9e2a883a10d4b02dc29f46a3874218fa350c5490ca30ae42a6427d8a8605b400b865100b909d613a83ff04f9194601c847508b612c40d486510d3f06e40ea4651889a1942313c2c105350f561b680b701b61544089838b0aa5005e01c83d5007a005c2a28543037e189a34ec68b085210ac2a4836d0592035c2a3853f043a07fc32b85508d330e7c2a946278c4e1512069c0e301a614fa00bc08f0a9a0f5401e8543002e104c20a85490a820b1c029c17d0855005e047854d07aa00f42a1801700aa014c01c86930a821a6434dc1ad02551a66249849908b2117c24284d10d161524163842b084e060c1b6869781ae14fa34ac45d09651a4e314817d085610a416382cd06da15242a3826b04f2132c22c8485097e035c348c21d0a7e07fc05f85508d1f17e41aa468d8a921a2e13582788d1305f40ad467f835210e233bc45d091119ce20784910a76146a1eac54b07aa19cc2a285058a0a194e20a85408a0b061c329842a87ab0f540db854b007219cc2a285050c4f150c0c0815a8a0b151400b805500a600e40a285050aa2195c29f86270a8204c4249849908b2117c24284d101ae0b6433f46278c4e061c2158485057a11642a484cb05b1195e1c986448a0b15140db86690a9a195c29f86770a8204c42498459090a141233bc1870856131415e80d70a92123416c846109a5195e046818f03d2046c2a9842906da0e841cd85470a9e0cac32b46738a9600e404786518cd21532323c5310a5d0f562a5801700a600e432883fb08020f542a886470296150c339854503021a242a08419083619da344c6290cce031c0de802104260a7415082bd04b6152420b854f0cbf0e141b14647893a118c24186470a7e035c1b68627084e150415e841b0a91191e1c986468ca70af4293c4130a910f56328840107fa0fec2a5801700aa014c01c868302961274231848307aa14fc282c4c501ad0f560a584a308ba141424e846309ea12f432f83550a4e15140c7842907420e6c1cf85470a9e154c11083d5066d149e32f808f0a4e15341d0839b0a8e194c2a746518a96005c02a805300721944341c6830a851a1e15e842c8cdb060c3364673811a023c339854c8d0b060431486670212032c000809f026e04ec0d8865500691a0e334854d011e1514340c1810cf706fc0ad466d817e0572328c08d0ca2100c2028407083e1544336853f0ce6153404785450cf6150409884930932116422f848509a2035c13c867f86da152433ec2bd084d19ee0c3867b06da10a2339c2c105fe0ca414f832504a2082c11f84270716099a336c3930cde1504098849908be134413c8549057a0ae4216854d031e19b2328c6510ce614fa33dc0d7090a)) (q (ReplayFast.packedGroup 6 0xdfc2bd446b86e20dcc2b8446984120d8a231c3cf079a008222ec3c306c5116e15f829c88b30e341b244578a2e130a229c3c506c5114617a831287bb0ecc2a7424b81ea00520a0c18d0851015602a824b07fa0fec0b180170a7a00e4214842b06da0a8c16582d1059e0b142a485470a9a152c20d84170a82153c1cb83850aa6154412f81ff044212f423184ff06ae02cc0a0862a8497005c29e83dd06760db415182cb05a20b3c16285490a8e15342a5824b0d150f760b18428839f0b142164055802e14f402a854107ba0fec1fe841b083215242a782cb0856005c29e82cb007206140c881930a86151429f84530a96109c1b68399070a073c2a38551090607fc2284453884e0a741b68385039e07f42a8848308a302dc23184ff06ad0f7600b853d00aa15041ee854b08a610a41b6842b05460b4416784510a8e1534125c4cb099e116422e84bf09f6092c1104453830a06440c985430a8a14fc09181310926126422c845f090a13440e7842708a30a8c165868c87bb005c29e82c50856005c29e82c500aa15040c281910326150c2a2853f024604c42498459090a109c0e7c36d039d0f562988484849702d4358419d816e0de406b4055802e14f40ce824b00aa08ea1a7c52b09b10cf62fe80d680ab005c29e818d085200e416582d1059e15242a3854d00aa034217cc5f1051509d629d84d480ab132c267845908ba114402a854284970a8c11dc18d0855073e1ea80d6833b005c29e818d0a96057e162842a81b7044c06d41358c3613d205ac36d07160e5c05a8550821f07fc1a940558912130c11d4017826a00f42a180550072005c0b1819d0a8a057c2a081750a7e10a4087865706da0e6c25f85510a9e066622c832b083213dc19c415f807204d401e8543002e01540ce81988257097c18a411186ea154a05dc4ff0a7612f200bc055007204d401e8543002e00ec05d81110a8a0604095805d039e1504092815f0a9a0b1c2a4826b0836192a0afc18108520db40af83fb07fa106c20c85490a9e0b241cb83850a8e154c2a8825f03fe088425e84bf08c6116427f849306ae02cc25d415f83020494214836d02621244249849908c6116422f84a9090a12fc268869d067a02cc29f815f01b606dc17c81a2839f04d401e85430072015401d80bb022206660698544825711cc23b845908ba124c24484c30476150409281310852106c20c836d0a92153c16482c7072e151c35c854c82230444047854d058e1524095854108361a2c268845f09321a6a095c6290166104c349411180ba11dc22e8489098608ec13a85408177150c05d811100a61504215842703060db429f812b01b6121422c84930d3504ae1b681cf022604ac2a9849707160e5c22e85510a9e13ec20c80908177150c05d8111869a151205dc05d08ee117426184890a8610ac213819903060db42a3853f0496087406b80db022207fc05d4275835a045209ac54b00aa00e409a834f0a8a0cec1618547057a1524160854d02c610a41b682750a8205d420d853f0cae0e7c1cd85510aa6153c12f86b484eb058c214836d069e151419d82c30a8e0af42a482c10a9a014417582750996116425f822104be154c1cf838b0a7e1a140b78542869f0cec1618547057a1524160854d02c605b40bb85430a7e19b4214855106da0e7c1cd85530d6e153a19dc16308550ae6265853109d104d62a5805500720ae41618547057a1524160854d07ba15141a782eb04ea132c268845908be12643418451085204d40c3833a88a312fc242836d0d4a035c110853f04be1a6219dc1230a810ae62a5805500720cec15c85448847106c098849908be134416c42b98d7615041a6854302460ae422e84970a0a127219dc54b00aa00e419d854908fe15341eec08f069f017423984590996034219dc2b908ba11dc02e808f0ca10ae6213836d053a07f424484c3043a151c0cc86bd0c3e150a0ebc1ed042d07460be842c82930cac20883b5067501560eb805482870edc00a405788c2123202ac54b00ae0a8c0e885450d7615041a68543024601540a48697090a1164249841509390156151803900ae01540a186a10d5d07462a5805700720d3c2a182b903a10bf6295848683a307442a682a300a601440cc8547056a1524305829d05fa085c00181ed050a0a04177803283a30a8c15b81d0869f152c0dc805500721a8434a40d583ea0d0a069c1bf0ccd00fe2ef8494802f00fc01e8543002e075c01c80d302c606742a281bf01aa1a240af84630a8213fc0ba84290a7e0e4c1a7841d0aa106760b1817302ee150429f8629017e10a42a8836d074210742a3834f03fe067428343db8bbe13321e0c0f7015d0d3e1b680b3017e0e841cd85510a8e153c0ff832b06ad03560b18051097a03542a081750a7e0cf6087842881ab13d425e84830c521a2402980b3037610a41b6810f0a7e03541a7855107220e141c585470a9e154c11083dd066f0cdc1fe833c869f0d240658001013e04dc09d81b1006a0b2431b410f86da195c1d086370aa1034e02e847708ba1224261823b0a8204540d281a90a8a06040df81e502be043c05980d3085109f605f8364847718a40be80b308520db435e80d70d22151a0ebc03d0a860a8c157805703a3151c0ccc42b00a6109c0c181810a820db41ce8391073214fc2a285530aa2153c08984190656) (q (ReplayFast.packedGroup 6 0x1ef61c380fc86b317e41ac47bb8352023c0ea47b98d3a14cc24a848a8f6f12ac0d147b58a6e13bc18947b3872e18ba02cc2bd0596158200bc01700b1126624c847900b11ec60fa82808f5f19cc24547ad8bf214823d5c533099a03423d4c08f0aad18c632f82110c0d13461688630893b134424e47a789c213d419a47a5858a1d7a3d1c21300411e8616182008f3f06440c085588f3b15942e3879b8322057a3ccc2d104011e5e1cb84288cb7196c24c47958b520e142d5479384be0adc1884791856609da3c7c2f30072182a3c6c2b704411e2e15f878980820a6a3c3c1a7025d1e161a3834301ee02b23c1c48d04c91e0608981d28eff01040ad477d822607623bdc5a10302164a3bcc385072e1da412f85d68eef133413c477581921dce002809f0c0d1dc6273864a8edf1dbc2de82a70b651dbe15282ab0b5d1db626682768ed707fc3614769870a0e642db4431832210c23b3c25904291d9612882648ec710ac0c081850ab51d86165875f830a10aa3aac2cb0ea908061c88426822f045c100475d8b9a0bd42e3475b89c2132413b4759822614c23abc18508511d560c8842a8ea70bd42c3461f8b7a0bd42dd4253834e187a11ac25304ae08d23a8c1b90352074a3a7c56f06fa16b23a6c031036204e23a5c3b30b351d26061836a8e8f0e341b147458ad2159c311855c8e870abc2f44741877e0ea239fc32d07660cca39ec3b10766175239dc08900991ce631b814e8e6f1cdc2b6816d0aa91cde0bb816b0ab11cd617385cc80f70a1403d82808e67011c0ad472980021ca2398c69d086a1cbe1da858a807f06ac1da848b007e10da34fc163031a05f42b4859f011e1a7a396c557030a15fa395c36f0af51ca60158727827604e407a80ae8e4b0b24390c3910859187e092861782e204b22f3c1b902d6074a29dc399085914c620f853083b3023c0bb81d88a63049c0dc816b016e052c25681d28a57105c390452586e6185a247c417091d147e153861e8a3b112c2f3451b8a56147a278c5310a39138e29884e2895714c425544e18a76146a25cc53b09c111ee25c847a89bb13c426e440f8a4a103a291c523081d147e28f840e8a37146c20745218a42103a391c24700291c86196860c89970dfc26546d1876a1b4230bc4190c2d0ce620b8338826b0cac09a448f86e2123a30fc4170c3d179e20885e68c47112431146f988421be2262c41109891c460c987108e3f0e6c322469d882a1a7238ec3990cf51c6e1cd842c8e330fc412a83f8861f02cc18744958a561252286c5310a19145e1d8843686430c841fc45158a2a145c27647178246108401e8169029e18dc14847158c8e135a260c52b0982087a389c32b0b7d1c461d082d1085d1c3e17384348e1b00f42af449b893610da385c081009d1c261b387078166053a34bc39b085113fe34b84fe8e0b07a40f2870380ea026a380c3e1086e0ee6323851082870ee40a146ff817e056237ec37d0bbd1bee06281608df300f4157828e8c47097c1df83750c451bde152849c8deb04ec09b807900691bce12082648de3113435c448f8656123a377c16b0ddb049c0dc814a8dd70e7c33746e984da0ac4247451d8a3a103a373c2b10dcb09b413946e385861ab2370c41b083216fa306c60d066617dc29046178dc2185a315c421097712ec31585e88dc318f4096413586a604d419946df881e18ac14546dd857a0a0a19cc2730c9a0ce2361c41d0d851b6e299843c8db30ecc21a43e582260f9236bc5370cb2127236ac413076a1b4e2488434899b14ac26646d1882211241bd86cf886a1b3627b833489f314ac27c44758a5611d2362c1230d72059436246cb86560dcc19c46c98a661b1e29584c08d8b14cc250814c894f12e425346c385160d4c360c5f909b51afe35b84b28c970aac32546bd870a0d9235cc1ad082a10e235bc5170a2919260548389068d13462688649025d1ad61d784668d6304940974467865a0cd200cc467003113be27884ee8a5f0ec421a43d587aa14ba357c08f0bd21a9627383128d4306040f4469d835610e2273c27509cd1a6e30d852c8d3310e424dc539093604b234bc53b0a1d1a56017806c8d270c4c21c86918c8e13a2346c18500d51a2e1df832f06a51a16091812c88bf117c277445b8082116a30bc4190c2d1a0e162823a822f045c00c467b858610b2336c08f062519ae05b83548ca30ac4325c25f0621190e05b840f06aa19ac28e44a18a561282281c52b0a05132e20b812d0c7a186222fc4cb08be146231bc4dd09e21292315c4d70a62147230fc41d04d607fc17cc2f9093917a621085e881b3044c06c45fd883612722f4c03d0519177e08983e0896f112421a412b811e04aa230c461096d14a6047817700b9142e12f844907c91416093814c89f710f427bc5df09f113660be813689ab097c1ef44cb889e097c1f244c5876610da261c38b085112ee093840e843700f40a740bb8176086a254c1ff04be0f7c287853b083a17a224ec26b04ed125e3278332892707fc14544918a6e196413b448f8666193413941b58c7a0cd20d9c1b5001e06ca246c241047a0d0a244c3c701860d92243c17f02b1114e109845289070014108836308ff0d9c1e380c888fb173416085c688df11bc23e857106fa16d223ec38106f615e223bc3c707ed11be2ea85b906fe15f2235c46b0b6e) (ReplayFast.packedGroup 6 0xeae1d5850d0a011a2e197868a91c706ec0f44497882e125a470c2e90da5237e02282a0814b029430342bf805e0afa46ec40507f609ca457c3870e451d260638161115e0a5c3a4407b85ca1e42019c28500f600ca104c3cd04110e3e1e1838e91b3084400348af91b622bc23188d9000d236e0e3883a91b308441b548d787ee0fbc079811c91ab0c24024836105410fce0a183f291a70f0c22348d18226212a467c0c7119b1e8c15047bb83521eec257864708a91bd600a81f7050102be37a8035001e02ba465c0ef023d23261288214918f031c0e281588c1f041408f41b18362183a11dc14104760b441d148c5857a0a62461c3a10592060c21646ad85921ab2460c6b5117f18f4245467384a6106419586728ecf0d943b38366917b104420a858a841308241b448bb878611641b18209028d185e13782f509250afe15f8284864b01d43fc40f581ea02c2122c40707f6185a07cc0a90fde0d1c12280f8847f0c94194823f04cd22e6414885e911b05741b3888d06c922de1dc83de916b008c02548b382160322458c2ed05de00523d8c2ab09251c8e0fa87b106860d1c03d87228d8302dc1bc8356885f063c217429183fe0abc20e85e10d820a42457c04702c122b6001804c91570e0c1b24207840e0a62454c2670645229e1608298914b031c1b248a3897e087209ac1ff06e204d2450c26b054e123a44fc1270afd2276135889b8ffa10d244cc16502e215b2298c581035214c244bc16d03721eea44ac37106de16e2448c32b1121224e2c783bf0b1922461a9837306de15f2447c2e705d216f2260c4c10a651a2e3d6868a85730acc04782b90f2102ee05d83528ce319c440046858d7214cc24a8684911b021c30041498a6613e40a4488b82160082444c0490535206e2c8881b0ab112de17384b690170ddc405486d889221b241bc41b106d18c61c286308d6b106435a480b883e202a426c3b510991b3e20886ce90db0dec436482b889620aa42ec3bf10b918d6154863488470494211449d88361272096c419025917c620d85f08f7711343dd46318f7a18c201fc419007d21d6225887487530cb41d4483d82e220f240dc1731035210620a88408f23106c3c846d988221b622f0c3750bc11f5619687d4910f104c16c42538832094a234c469004122160c287c69107049c3eb48818002029c37a487f882a06b4342c1650d0921f60a082d290f71bd442d8001105d21e61cb863890ef06ac24d48758352179a0c4c189027510de20a81ab086d017623c805c90e7200c284450583721412438c001013e1bd2437c123029d21b620882eb0d9d11661e1845890d7053c434c6a901ad219e1958354906f05cc41b473f88221cfa432c3850851218e01c868890c30e0406dc17701b5217e0d484368bb30e242ec485d86ea0cbc424485b8276008c37a40e582c203940ad46cf876a1b3a369c3b108261b4a42cc2eb0a5d1f5620b837b0fa9215e209862305d61444323852e8a4b059c29245f589e2127c2fa4855805e0a0a0dac37f036a094a429c39f0cc90ea61d783a8905f0574417815a81f304ec09b807901f1214609d8137068a0d1c03c824501f303e400a484f872618fa2fec2a90bf92136208884b88961c02424c2af0ed5211e15e8280908b1044224803e90870d941b18205018a001a3e7c1210842052c0a680b7007a159a298c56b0b1a15fc2c785810b12044c22785308243172420f87ce81e303c40904841835a10fa127c28f049e0a3241fc39d107d193e1668200885f0e7c217413188320dfc3278130907f0b34213463586e618d241ec1a7024a149241dc04902c1186608281e8826304c42058618907302040f4483785d6206c2068790906b0b1c215483384de0bd414648318d820a3a417c109019520b608580ca9057105408981ad0e0120a632384ae904f18dc147482585c60c8a411c2a90bd1208620982e90871207e08983e384be0f8a1c7c38f06c920761c9842c903706b420a82eb025e125440cc5330de1205e1cf8194893b0aa424e4815816e07fc38b4813873a10ba098c37f0261126e20a849a902303241b546718ce204ba401c4a7029d12960fe88030949203e0c88612901b07fc37c480b877e0cbc321480985ea192a3fdc2f50ff5201e16086ba8cb7039c0758105024104c620d86190262102432d4805832610aa2f3c1130bcd200e26e86f88bc307fc19785e0900310842fa42b985720c4a3ffc3a108591ff6270852c8be30a9413585e90be21e420eac7c903a91c8e07b87228ff7113c3254493883a124a2f0c3bf0bc11fe601781388bcb10542f247f7883a0a3c3fac6c106ad1fce253840e80af015c06b47f183521d623f7c0a906891fb620881ad02e204b627c8495066a102c096460d882e18323f5c17d02b113fe27f83e082030534080814e8bdb0cbc2f647e9853a095c0eb47e7858e0d32365c63d0d951f9627c83368fc7049424cc0550262126429e47e180b611ec26f46c98d9208823efc52d09720b7a3eec6590a451f6e196851a8fb308940f681fa8d6b0df435a47d7865e13c23eac3af06651f4e1c5842c8fa31b1c11047cf816e19e23e6c691062d1f2e3da869c8f93118427942bb85760a023e3c2d10a751f16323849e8f87097c2b847c18d3a1efe34883108e430b44390468d80820b1434645e38586178a060c0c102b1)))) (q (q (ReplayFast.packedGroup 6 0x1f3442049e5865627924fec1230ff927ee0c3834d0696056418e8619004127e61cd863e93ef02a442880cd81d6039c08280cc939b19044e64739807a1ce24fac50312d527ce28086c093e314cc26689cc93df15bc45d859093db062c1d0842893d715942cd89e98bd2279e31b8130934f0a941758413134d27961b786ce93c7023c3da49e190be239421a49df831e1ffa4dbc39f136d27761d0842681d3063c074842e8de70fdc1f8c6f307e1276e0c8881385a2204a332c1930d2d09a61d086648483090413449d9873a274a4ebc563089a156a4d6c5a3089a16f2435c41d10d519c60918670930300044d64951889625423a4c1c50e9124061b8890091770ddc45d486b86e221aa0d1c12703451eb620e87ac8c07112c301489d882622723ddc44d0f750546210815092d7239c4b54671883619c24b2c41f13011d261e78748836b10640da4731917a1cc209ac4170269240620e89648cd7107c33548bb883e240207ac2b501e9043e20e810e8d83107c360438d871a22ea43bc12510ed215e22488568ddf107c377407b84da01ea30bc2ab0c2d27260e589c891fb095c47e493d927a16724eac5bb0b46157c098859493a70b4421349d187f21c6413249b19362163a386c70d0b75053620f814c939f273c1bc83750af9273e2dc83770ae121460538850939b0a9406845fd8d3a0f6c2fe467182d219c24e5c2cf136d27264e1816d0aad271e0538606938b064c3e34987895a04c2190c2cf086107ae0be84288263049c0b6898681eb05d409840e9823603a4075809f01ea02c40f580f70641270e0b281690ab518762eb858f0b3e15f4195841f09160dcc30e866a938316fc2c2803f0b8526fe0928540937b11342a249bb90da102436a46c580721b124dcc2c5136f064c21649b586e61cfa4d9c19105a6109a4d8c581089e16224d7c58b0ad61bf42c049ad808e20ba4d5c2d10ebd26a60b381750ab126761d8899c934f1b5c33f47ad8f5a043a09ac41d026906f600d81bd134b032c3f549a3921a1c9a4d0c44b10bd267e45b8434933b15cc46885a2933716f422485c28e1700bc0c682cb0e152666093854282a31be401e816f02a2137a4cbc2cf0ebd259e26e852290d715cc2ca89670b0a21ac2af44cb824a069c26549958582152a4c9c217010e2646001804a8c0706a42ef83b90875143e301850e913b0bac44e498f8bae26362d6859f0dde15f24c5c5c9077e172a487c01d121d26261df83a8930f06e440049858b3216542bf87910ab10f4600e801b07a11d061978740922f245c21a8439076a06a42d649838796070422349818dde17ec360497f92ce19e42ca421b8b82259c10d4525824e06ac292495792ae16d24bec2530ae5255e2e985bf12ae171a4bdc5c10b7625942d74979803a007c1e481c9088d25de28683a892eb01cc03a813892e704942704971899217f20a8c4a702a100d6000803492df0d2c0ad48d18352234238ac7150de124fe49f822092db020411f496b8aea17242cb80b711f125a62de825f0b5d259e2b980b70b292596195810e92c710442ea49618afa163c2b481750f711b863708585082e162a4afc5710b6e164c37785a089ef13dc39f47ed8fda14ca4aec5cd089217524adc2a70552157210dc5950436157a4acc6b30e7d255e13584929297163c2e885cb0b86252c2cf85f10ad1255609187a687eb0f2c1fa486b82ce00f443549538246202a4a5c94b0b8525460d68516898b1cfc27b84c4929f0d542e448158b72172c2c78569055e20524a6c5d30af616ac129858c8d971b2c12949038b5606e42ce484d822621323b7c76f0b62240c2dd494b85d61742377c0b70ddd252648c8438928f10d41d8867f0b59251612b821692870ec41f049418762163a49fc0ff0a3124f62e485e90acd23be2dc85690b3e23bc37c493b8abe15cc3be85a28347068c0dc85448243165c2d281b9024124e62c984930b3924de2e085bb0b7a1ec42d749358b5a06e42cf49339266165247dc8fb0af124ce0dc85a2913f1a742c74437886e1622394c125113d1c2e03687290e1601a2498c59b0e96119a1fac11907e924be0dc85a8925b1b6448b492b830e04e2494c397073a07ea493c32d0b8d24961d8859e92470efc41549218d3a14bc2c7491f83ba0ca248ec5c30b7a113c2d1491b824e202a48cc1ab0352160248bc67f0b51245622486ce89ff044c22583bf076213fa090c597024215d2014c5d10b9e16644808576804b00a40124017802e14f2148c5bb0b2a16bc2e0855f0522170a489c5a50b4216ac2f085ac9223163c2c685830b12215c2c2490f803e0722486c023000d242e0ba848a805700ac003490990ee163a483c1ed042923ae47585ad089a1742482c58f08961602408c3931021240e15885c4920302dc2f648ff8b5206b42c547018b2215b40d48113077e0ec438048158bae15f42dc859f0ad220542e54291807a0a4247ec293042923ee08985a880d716342c385e10b0500de034806b00e600da47cc32f06a923de2e1826b0b9523d619785c091e706c40bcc179026d08be1178225053123c63a2856291df175c0ff85b891db0cb419785d291d7112c22485a691d323a4475855f055a16f2475c2a50552158a474c5c50b760acc2b048e791ce108420f85c891cf165c20e859c91cb0bac2d3445d8716117206bc17101ad) (q (ReplayFast.packedGroup 6 0x2621f1c1830e350d46089837504be023c18b84eb09da0bf436386b701b2087c1a883e287df0b2c01882bf10aa0bc612182f086d3197c10887bd070a18c404f80dd0159089e084854d06d20bcc261818b02fa04241c58639084e0f0c223845d121e180400d88d7044e1bcc132c265002604721b4c38b0c72003c08483c5098606341b483ef125a109c15185330a6e1334277831308b2023c33e86e50b450fbe261818d078a0e2c2b0866d084e14cc33e82a3099a1b942af4369898606340c5817d078a0e2c31c83ef0ab2109c1e18421054609bc33685330a6e0d3c277828b062207f412e836911ae04141fb466d898606340078565078a1b621f7c4c302fa0f141c58639055a1e0c2c883c3084200f433688330622135c12e864707de0eb43874783855a0f14047831309d2191c33f466d89d60d3c543463b950e1592313c09f004512261ff8411051a159401e859a8907169c2cc81310ac50f161e2847f82fa130a057c2e70b89008e3938023015d0f16084838b0c720f1426186ad031a19f417385a70b32158c2d985c504de279c37c81fd08b90f164478109871607ac33783c5000a0e2c1e183650212032223bc1a90b210f161c5866f0c72120421382cd08ba011610a88c9003e01121b0c26f04da16ea007c00f07860e0a007c38b001e029c1a389ff0912001431c84270446181c33e88c9042a01161e288d6801f003c1c5863903d619bc2138045040a083c1b082c70f060fcc1e188d688b315842e2866d0b490d861c5863b001e0e2c33781eb008a08140a0842709060b4c0648361021304241f98a31088d10ee17485a2801f0e2c4ff800f03d6109c022845905920b3421d4459919208541f980c90c1110ee1c589ff03d601142138141001e0b4c11383f3019211621f9ca3308ed011623f8382801f0e2c003845300e2003c51580211116082c51984810de500960d4843a801f0e2c22989ff001e18e400d8045023a237c31380250f7a1e0c1f94071871618ea012c0710049189e180862691bf01141b080c911be022c3444a89873e18fa355c4950d55251601988b4825f106409747e9857a1fa43054033803a02240eb88c480070a1401980230006182c4a2829c950f00f421082ad1065009e1658026950b027c3b3412d86fa0ed4096474d942a16cc15a85628e330224185438784da223c13b4325870e0d0a116c25504b60ca2036c1870e9900c6018818d05960c94036410787f20d0c00f8107045a0fba1fcc3430e320fe4116c22d0f0529ee0b981ad05d212724cec1fd0df1217e2c885a90ab6049c53d47ef90be234429985790ae213e43ea43a5933a170a1c4c3890fdd06861d281a094db29b42e54a83854608043b74a818b2a170c2b98a7f835221d4414843a94fb10842c94a7b8b4a209e2108801065a1fca386c5bb0b2a1c344ea8421104d29e626e828e87070e0c1b14a778b5616dc40f857a94371a742c64a199432173a123c3431436091a497c92f0b3529d6047855c913b108444e4a738b421f542d448838c8e19fc441859094e30e1451546df824e1b7a537c1850e411d3e3a785a894db10842cf4a6b824e10843d346df88421b7a1cac17d118d02f61ca80bc94d317342c486b50aed299e4b485c2941f283c2de40bf817e0822532c3b50b1d298e2ea85cd0aca15e447d81d90b51298628188ba94bf06ac2c74a5d8a2e163a52dc1ab0b19179e2d085930bce15c2376c5990dda169a52cc2530c7a1ad205ec0bd06d1295e04785648a1f143c1d44a49949216b252ac3930851294e0b885549123107c4484685835a1a1204ec2cb113d01ce04e807300ee0a0a528c6b3066d009e0138284949f10442e34a4d8f8a04c2525c2c90d4529262b4859f0ba2172c4c3c987112d139e2738314900b0b2c4024a47889a17342bb81b50b1129162d5855b0b4a16842b786c10b21290e2e7844d0b5529062578896947f105434c46c183fe107405b816f007a21cc36041f9842a28aa056c6070f0a02b400981f8911b02fc0c1888d0dfd02be0578726940328042d14a3d831a1c8251dc975013924ee2de893b0b8528e61e6820f06c5280e5018428946f135c1454a3584ae096c1b14a33820e04141b24a318636109a47bc58f0b8623dc2ea85690afa03d42dc4a2f8426229a300ca2b028e18041b24a2d8b16048c2cd4a2b86ce222c1b1460986ca09641b3443f8e7a23b421f86cd0c11184e0c68612945309441944a2786ee177a512c377105528062d285910ab6208e13588229397171c2da85d30b3628042bc40e9873e03a44e5800a944711ac2a740f781ee02c2510c0050f09287e1678805143b0e8c2134a1b868e03dc1a1489f83261c6a304c73d0c121752382c731113d0eee0c08a07004206ee08c81bb0e09091e12383ba8fff0b0c3ff4a0780820614503877e9433169c2cc86ef0aed285e1cf89b8942b28542d782b30ab9285615882b70abd284e2d4859b0dde15e20e7c18d039d28462d1855f02da16524fbc39b031627da507c5cd0ba21f542d94a0d83061ffa4e7c9cf0bae15ec1c085b69417215c2d04a0983061a5a397c72f0b1d281e0a3815c8fbb1f743c84a05873e1912501c19105a5212e0c887c68c13174c2d4857906ee044c1df884a85f309ac17c400f801e02ac3044a0183fe1b024ffc39b031603e21f1c37507c5210644285668f9b) (ReplayFast.packedGroup 6 0x22cc01b404f883e0cbc3eb89f2804f00bc0c6800d0062009c341870b03ee1fe4125813a804f01a40c682cb0d2a020401382bf009d05ae0b585da89a30e143ab819f0cca0e1426882cb02822a6c3b986088d330b2c21545db835a048c34c4297800a084438d408b830a0b143c485db01161ccc14b408b858a176c10987890116281a14bc8d9052e1bea51fc08b0c011ba60d68a3e85cb0b941bf86e893a30ec420a899e8c2b00bc30a40f7857a2a22058c0f70162004c4e84ab7937215642bf81730b2120762cc82f50b2d096e1658193103903f612d80fc885f10bc07482d287ef0d9407083f6956b0dec24b47e58fca166a559c19314a92ac63888a1e955f202c2b54aad8b02048c405856e8d73019411f40a587360292307c88f0c1e1ae2555ca150a4e09ca355c5b90ad2163c15a842288b31aac2994255954608b6116825508b12aa65518083047d21362c789190ad621342c5427b8a66133413d4a53954e156c5298556954f2a9c0ba81730add2a9e2c081770ad52a962ab82e90f712a8e11f801101312a862d1855b0b420ad44fb41718b8205c42db4817884e205c2154a9f91d614cc4a448df911e161446f8919153b1a4441047918b46169c3c8855a93ef168c211858092a716642bb89530ba1272642b856885db163c176858a9387149c13c49b99392270c2c049a5873626e44fb818b134929d62e9841d0b8d29ae2c6841d0b0d27ae20c81250a4523ce2b285550ab6094c2ab47638aca15543b186730aad1fd60ff87f509251b063608586816b138427a80b48e77174c47985b68997056c0ac84cb0e75271e026810b0997000406541718b1a174c2d5857b02e2132a4a6c1b90fe523ce2c6857b01ea159a471c26d0b7d23861368572867b0cf447c467791da13c206bc4a30cee02dc06b48a98b6a160c2b885a10ce616da3f2c57f0ada16542ac80f50b251d3e2e3826f13d51ac6136858485730ae42c344bb824a15aa1fcc49508321ac21fac5870b121d4c2c089e90aad0fc6196858a87db161c2ba883d0b49010e021800687831ca424a8a6b129904be2bf812f0b350c7e29385bb0b2a23d425d40ef87f203bc1a2425b85860e4410585e304b61d3a18ec7e50a250bb62c187d50b0901de2be85710aaa15cc15a88e0802308fc0088077115106ee2be87a1089215dc160844b0ade201c3cd856b069a1e1a0a1c01b0375046604087de80eb06fc0ac80750606111c46983c91116032c04a809f03d223cc43d83ed05da0c9a03ac1bf01a604644c188e30182079417f831f063a01d418c83f507e2050c1e0885a91c70464471466d8cda0d8a22fc45f10850756047816d03a9196e17a811c87131fec28a881e81e7062c054838901d603cc054865a906300144e34029943217ec01446af94ea1682182c35514ed047622786ae820f07fc41840ef820e03bc08e430386060c1254dc785085206543cc871b015a083c483481f8702207a2ecc1fd0bb1218e0df886295330e5c0f54a979086023c16a831488a3157c2d185bd011e26b449d84b509de223c22848c9858a16ea0eac1d510850c1618280208fa31f44275413f842a232409f4a7994f2148a510c6911011182630483670ece241c5104a95824a1a2a501c3851406067a0b0c08301020582548c5fb0cd51fce09387f30cf101f63a686e311d100b6016807d050501a6165818d005e01a23b8c7710c2d26be14388e70baa16d42e985650b3607fc2f0803d106126963ff800a92eb048c24c45f18b4a16042c885f10ab5248628a83109087113c42148df8b1e155c2c489b10b02160c421c25f144d1e4e2778792870f0d3c26683610ede0e1c49b460f87b6221a0dec17d105e006c04389a481570b1421282bd11020e1443d81bd01561f7c0df87eb0c1e07a23efc97501351ed617387df0e1d1d3e14e88df05311bd645886f4886f0cdc2a743d98e7a2484173843687af16ac2ce81310acd0ae62b085750b6216ec07a85c6848b0db41b181fd04fa2a44237884301fa11a40e3804302b61a240b18181030a1d3c223864f05e6109c47588bd0f6a0b241eb83d906c2223c4e082450572161a122c3d905ce0ab412243d98aca0df42aa43d78b9a0df42bb424584de0bd454a85330a6a14dc24a834f0d6e13bc145831106260f5c1ec808f135e15540d68244952b28ac47f84388f6b172c2c785690ba20ab417a808f05ce1ed435c4a9382a610a2548c36d114902f61838309041602f4010477f824e165a0bdc17b0efd2a3e17f844688b311641914a8d813e032205fc1c5038e02fc0104a8b84be1124173899e8f0f0bfc09482c1145e229c213842b047e0d6c1c9819503ba111a22bc26f0f590c3e1c0867708ae0364187821c8dc304a4370878694d7128428d832b142528ee1df85c293d7171c4f585a894670ab435745dd855a09bc3574235846a1772518c5650ac2157c2ac841714d528ae2248411076a1c3a513c08f056e0c5a4f3c3af0b6921be1df8a268ce70494339447988f2137402d828d011a0bcc11f4661873e198231bc63710dd06661b98198925b062c2614611850a090c36e43f18112184402642658de6099446b43c787e628cc1e383f091bf0a5c0448a2a8ccf061c3f586671173031401148b3831a1a343bf8083147522361c9888c8f0722e43a8471b8cbe19b645983668c630c8c194845980ee))) (q (ReplayFast.packedGroup 6 0x5bc147824f0202045a233c075132a0b041638361059a107423384a5097714042f08546894b149c4cc87d688cf265420e834900ea0b041638361059e0a8c3f581eb02fa1a24059836d0072216c06f809f0196042c22382f3051a136c2fc85ec881f19d4418866c87e710842078a79094e07f4384407580ea154a10dc5b90ad2170c293831b10ca0e1410d816308161aac33a81eb030e20c42cf89350cda1294400431b85d20f742ea81a10dca11bc26686750a66297c21e421b8ad2170c2938865070a058c355867503d620c42cf8a6d0cda049c01e81fd14f106861d986e50c9a119a03ac31b132a0b3416782c705820a8c10d83f30b1a1bac03a81270b3a07ac0be84ba80eb0c6c15182c1058e0b3c166899507e6163412585c106c2149c03a85ab035210bc1cb81eb11ce0f5c481849f0c8e12ac27881a1087910be1ee86d7087901d637582c70b820b3c16081870c7221e403a836d11da174c1ee88e70c190fce2b385c102520494211852102ea16ac2bd871f085d0c6e1e189c9088e0e2c18d83f28a43170453d85668437265416082c706c2149c16682cf05461074197821b0a42058c0be818113ee15040928973034e17ba290c349132a107419782c1058e0b3c166821b0a42033c1b0842906da0e5c4a689710fd61a24313887a92e316142c1858b11430f7417488a0929b0cbc20e8527024a25cc27884f50e7e159445185b48a43265416782c1058e0d84151847110a6149c2b98555119e14844b989708a4315ac21484bb90f61fac34483970c4d11c60b1817d0302060c4fb856b097615cc53d855484370cbc20e83610a4e0a8c10d894d09c214842388163002d27762ca856d084619bc2bf494d8e52049c375856c8a4310741a4852309ba1e241798447077a10a41b6839f0f5a15c210dc32f083a0d241b085270436253405b81270a46148426e85f90f120bcc22383bd08520db447c494d8a4e164c2ac859506f20ba445186410dc9086e067832f083a0d241b0852702c625340c3872909c2103c26484a7110e086a4a6c0cf065e0d244a68591024e29124a6c32f083a149c2a18905816e253244dc2c1058e16ec16685b10a4e0a8c18682e911120f7423e86e5099e13342fb85330faa10f42e581ab0212161a444c2cf0582158416385bb059a16c41518865070a058c2118587021219d40c3817d0b9615d42d28597048212cc43a477f8efe202c2cb436f888e0f2c4a083cf0b1a0ef42c5836f05820b1c16685870b0a04d42c1436f888e0f3c2c683cb0b1e162c1b7857f0e52250400d801f077a109c41c83a10ad62abc46886b104de16042c381e5901e079241cc42b084e0e8c50f8011047e063c04c470b8b1e07040e28581120a1c2c2bf47e7859a277213ec39304f91a06173826f0f6a0e9c44d45e58a860d4c3f3862f069a281415e8143871606040a181bf0d02056426580cb088e01341f5883886a71ab43b0859b065a01441ee85930d3206440c9818d0b2215b40da872c85f716d42b885a10bca160a01dc26f05f600ec146430186022222081c35702060d4a55dc2bd030a05f40014ab98ec210c41cf802695370ce42a74a2585961892503c19509851d263a4866282af055c1b5471584de0b9c38a828a93c306fc3f549c98606111a4ddc2b11375270e1b486bc934f0b1c312465b84de196a4aac17d02b218a404388ac92a305f406281590c52021c026493b87020f92187c2c9040109060bb830e806f0b1401b40d584820352218c2cb0861248e17386a585ea1a9430b48a3855e07fc45147ed859610b22f2c7ed0bc908be17f829883cb0b0c240866905fe229c1178229050a0ca404088b482ff06fc0bf81e490c3149c296843c8ef30e143bc85ce8fdf21844218576863f112c3f7408b91ce0c7a01bc08b006d237e47588de8ee7072c3b947dd883225521c3c527070d02ae40380aa874b149c1d2441b88361f72445c44d134d036e4e780da8f130a1c3c4416b883205aa3fac41d0fe9075622781d4823b0ab408e4389889e0e22020c44f008112a61ba84a88f9b247449d4417889a1f32172c41705c9035e1bf80d680fb09c403e4685882a1a1242cc3771245207e20989e0896f149c25b40a5800a02922f9c41f0be51b9e20b86e688c7104c42c4351889e207a025c41512a10006000804a809b0004026426b84d609c44e140db8af6159c2eb80db0b5508364e48562803b149c2e08a3b0749001e0038309060e051c0ad829500a5001e003801d02b60124445844682f70ec4468404782ee0362020c17706a100760e38146800f007c00e8041110205ec023885b000e02a410680cb08c6197a467c2e90ae505ee020801d1102233c34b882e808305ec02081c50cc60b1414d49f38b6210742db49f18e3e23aa4f4c2e710112606512856c927309b42d1474d942a1d342de490b8b4a27c4387450b8772142a46cc4d50bbe1682415c5771056169a3f8c5b30aba164c2d082e70cb70ab432d478991ce24f449c828d092600f42ae47738b96112c34a47579502168a39bc1b90f751cce39b855b0ade05bc2c8471b8ba215a42d689350f751a5634a85968e17044c3c146fb8b32169c2b189e90b891a562e485750fe21692332c56911a215522edc5270abe168c3dd85bc857f0abc4f4424b85d217020f8c90b0ae501a60f881ee806f01040c2800d1302) (q (ReplayFast.packedGroup 6 0xa3c12785b10b7611f4493821c849f0a8c29383610e52058c212824f051d0cce16082c706c20b34167855d0aca0cb41bd83af14610a3e2e585690b3e175401e832d07e5042e03a803b05820b1c1b082cd059e0a8c432810b121e065406e8889049e086a06ec38507860e3c32f80dd120e0d1a085c3850382195c085426b891a099a03ac2c100ea152a10ec3af156906be2ae85a10b0604940d38173093903fe29385c10b5e23d42c2812508ad01d601d8075038a071c01081bf036e0b0416382cd059e0a8c21781af04c60f2446b836d072e087407f85c10b5e16fc125c959114503fe10e80ff0495087610e856684970f7447685270b6a168417481a90d9a10f207fc3dd11da149c2a7833309fa196407f86e5049618d446741af86c2273c00e81af0c8209aa0d7c4af09ae14042888913035211c422581af0ace15ec0bb8780835f112c20e81af03d605f41d18881105e00e414781ff0ae20ec44374471939e175c2b488a30b7110be504818310a610bc39e842906da119c52885d488cf191c3598527134229cc2d1442f8a4e140448981a908ce1704125842e88cf151c2338901114228ea233c5e10ba90876293855d0abe15941748371034101d601d81b705820b1c16682cf054601d410e8473093e135c2a1846713fe1c7c4dc801688cf0d8423385710aaa20342bd4467824e239c1b087cf02c61ccc0b783d5085221e42b385530aba0db4233421d843a150a16cc2e9089619fa10ec55105820b1c1b08527024e239c3eb40758582239c16383610a4e0b3416780750b6a174c2cd856503fe049c37c80df8cee135a03ac2c1007606dc1638527059a0b3c151807501be0874320847105b21652238c2a305820b1c16782cd007606dc03a80df043a239c1b08527024e19da10ec49f097e08742ae85930262049c2d08801140a05bc2b8421d83fe0dc410e40df91ce0d8429385c10b3a092c09388ed0eb501d616088e7058e0d8429382cd059e01ac03a85b70b3a0dec09388ed0e7a1e9a03ac2cd058e149c44a80750d66024203ac2c1058e0b3c16683610a4e12ec035c8e70bae167c035832b024e259a035c8ef0b9500ee4ca82c1058e0d8429382cd059e0a8c03a803b01be01ac23881af0b1a17042b3824b14b605d42178a090af506be2a08527083a04940d581af0b5e0cbc1d882e909c221820d7c527083a12940d74471822e1294238841d03fe145c2938a950b09145e2118540894b0f4c4e7837b06ea28242e9406b86c2239c394806b022e11dc1ba847088ef045c23384718b1a108c2e044678a4e06ba035c72911ce0f4c1b0852702c62adc1ea84670d2e23b439e89af0cee138426b85010a5a1e2403582f30356111c21e8645077a0db4174897a88cf0f4c293857b139e15c40d7c1ff0d15037e01d8075132a0b1c29382cd059e0b0415180df049e10a44328a5506da06bc1ea8579119e06842b943d59352155c0b7857e835f06bc146424f87a6149c1518163084a093c4ee828d0cae2464550844b08ce0f542ab8a4d14b9119e29389d50f8a145a1eac1b9089619c4552428d8ad6108c2b9424f819e06bc061c6090216007c00d80c303f229c40f68784835f045c1c0852702f616fc460858482f70ba40d0811f8846162a085c7750c11037e01d8075132a0b1c29382cd059e0a8c06f8163084a0604550847102160ef408b838102f5045e2c184230b5d042e45289c881bf10a40ac88c7022d00ee4ca803b084201d41638527059a0b3c16082a30762037c33a810b090a127c08f81af0e6627542c9856d0b220ba41c088d1034203641de859b01661af20d7c1eb02fa1a244a883850045047e33a8527030e18e4432836d0cce093a085c6750a4e1acc32389a10216061c31c886506da199c498410b8b4629cc2c88101870a07aa06fc03b08ce01d41e982c70a4e0b3416782c10496239c3f581eb02fa1a2442d80df013e06f406588ad003e042c4868447027227ec0d280db07aa10f201dc4670aa20b1c03a803b09ae0a8c16782cd132a190416083610202221c2d741018cea149c32383b113421904359810106620cb43ea84f10b46049c33385948203149c1d889a104d616fc12085a2807700ec32386b305460b1c16782c106c22654080846700ea149c16683b1134206bc2ce85930b2a16443ea811e835f119c2a882c7059e0b341608361132a01d423382a3020200ec35985270c8e0ec44d0812709e20cb408f85ab0b42168c2ad8a730f2a1be40fe840e823f18e40c382cf023e21942b2403b85460b1c16782c106c22654080846700ea149c24f84af007606bc2ac85670abe19d41748555070221d40d0855b0aca09060c38864835f127c01d82a3058e0b3c1608361132a0404233807507a6149c16683b10aa219d408f863913aa06bc20781fd0df215b423b859105d2090429a843c835f11bc0d7859b026216a208fc2a3058e0b3c1608361132a0404293836d070a047c22382f30bd2093e2ca859b035f0ba40d0411f870a10941b6867500ea0ec423383d3058e149c16683bd079e0f34010811f074a0c7c2c88795024e14aa08fc09503ce07a40d7811e82031fac0f5817d0d1200e442d828d01be027c1798023088e2194416403b88ce265416082c706c20b3416782a30b6e157401d81010b260e543f581eb022f0d744e441018b6e19d42b88127007a) (ReplayFast.packedGroup 6 0x10441ee814d04de04da0a6c5750b96044c2258782826f10440938421026e0cb42aa855309e212bc43a41378372049c413412f824e239c2e485ab0ace09bc098849f082219da04cc12706da0d241958a450372104404c85550aea035e137824e813306e41a48127016e21a43e74087808e00d4215818b02c6109c1b680530c261aec2a7883f0722013c01a82ff088e229c14d8229010e18c2027c411009e240c49a80770372112c38040778ade16442d2826f1235013e4738411009e15bc2d585910b4a02dc137832b0fe5013e47384110ee6013c03a859f0afa175c137832b120901d620883b51341013e0d485330a721284230898f0896074c089856d00ee1552023c0750aa205ec01a842b02c6109c1b68137013201d42a7832b009e203c0c783a3008e22f454788e700d6035c2c985970e961794295886a81af239c06b857507ba149206bc32b04de1eba035c57f0b06155c360856a809f153c195817b006a109c09b804f0afe160c2c0806b073e15ac4b281fd03fe08bc2c3406b8b0205ec2c181370afe01d401a8a1f0aae02d417982ff0b0e09bc15f404f8a9e05ec01a842b02c6109c09b809900ea013c1cf8ab1016a0bfc035826f0b9616940d383b50896126a035c8e7083201ac195841901ae0cac20c851b0a66147206bc5a10b22156c20f852309ba20342d240b5888e243c554404f8a9e10640bd80350856058c2138137013201d41d1819501ae02d417f8a8f0cd20a640db803903fa04bc2b785a1009e1642097c419034e04bc24f83dd107a05342b6412f853e19dc20f812e81af00d42158163080a09b413781b505fe2a3c334829912f206dc03081d7050a25fc47085950b46035c2d741b58b6204842d2859701ae15d205ac32b0746239c20c80b482f722f43f38035084e0e74215816306da04dc04c80750a9e23b439e815302f616342bf858f0b0e2abc07a81e50d6105ee45f833482a700d4213839d06da153c14388e70e7a23b445e826f0f4d051e39e88ed117a054a09bc09900ea153c01a88ed117a109c215834d132e0db40b18183026e071422382f305fe05540a3839d0e7a054e07a826f0aa6054c460857a82a710743d34147869a060c0aa836d117a23b409e8153028d05562e483b307d9054e137834d117a23b40a985ab0af616dc1ee81b482a70d3420e87630a4622a415784dd0925051e2c68a6b0e5a161c2c1826f09e2228a09bc3031392071c010863104c609841d140998e52101c20680750a9e00d409e81250b1a109c215834d132e0ecc1b681830e5a03d441f88a901320714547824b07d902661d983031392071c0aa82f70536098c1f68323065225c4177809881eb1604449884c80eb26fc01a8075069a10ac0b1864f0c4a153c07a873d026e160446085ac826f0cb42a08a59036a16e203ac03500ea10ac0b186250a9e03d42bf810b9182167a03ac07501eb00d421383930a7d01e6210852a80eb04f42a7803500f201d419d80f5006a1894041864f006a1894215866905fe28bc35c878681eb00d42c386250cd20bfc3978087145e22f4385802080eb10842a7803500ea0fc4213862504de0db439788bd0f4d01d6210854f006a109c312836d00e901e62a78035088e0bfc213842b0c4a0db40b185410106108403c40839182172a03cc54f00eb1cf4137832d0fb9011e0e081c300420c0c01a8263123e10aa01dc5790b5223ec22588750d7e0f8201ac08300ea03d433a803b036e0b0416383610a4e0b3c4ca8035037e011c2af85950ae616fc196812702de093a023c083058e149c1608361054601d416680f50cea09e42668533099e17dc2648275007600d40e081c300420f340c381bf02121cf44ca846f06360ba4199843d034a04dc546833706d616d44ce859a806b01d407a8109059a19d4041846f05820b1c1b08527059e0a8c01a817d12a2008c31480b3008e168c2d4843b0341011e39e846f0a4e01e42af85c30ae6119c242804680f309e4266853305b20c6a03bc127100100d615182c1058e0b3c1668361007606dc03a80f5021219d4041807703fa042c01a890f0392051c1e7836a80ef1ccc293885f0e7a1c340d4831b0896119c03b84af0f0100d601d801b084a01d407a8675059e0b1c08f844306d62a3409b813b00f200d208fc4431021042e0db873306c2149c42f890f0c02006c085844306c5042e39e846f0a4e07f410a870d000a0c6c064865d063d020e03a80f5021200ec16682c7058221941c2817d030e103c4878601147e09ac4838083048e0c9a07ac07500760b3416782c7054603d40df81c5038e00841e6827d14a62a84085886502a61af2085c3dd051a045c085811f0b7d042e293832d06fe06d40bd858481eb042c03a803b036e0b0416383610a4e0b3c10e83c30716130c1b28163016603d42ac85610aca0cb421087f281eb01d410e84c302c60e2c08582c1058e0d8416682a3051e16542c9857f13ba03d42cd428f807601d410e838b07860d8c0fe84c302c6042c39481b705820b1c1b08527059a0b3c151828f0cae2a8438682b9034e19c444d42b98b0e0fc401e83f2843b042c3948075007606dc16082c706c20b3416782a3043a295447b83330fca0a3e147816f02d215aa147c2b90a4e093c24c83f0849f10842fa421d82161ca403a82c1058e0d8429382cd059e0a8c1868163084a))))) (q (q (q (ReplayFast.packedGroup 6 0x35c1fd8527082222f44ae85cd0d760b9c15e85c70eba192c275834f1066218c244411f80220a8c15b86bb01ff1734086858881af00441c2839306da042c2e680d7021a162435d80ff0b8a0af42de826d092d03fe0c382f300a20044143826f0c561664069895101fd04360ba88c081af00440288447036e06fc0e081c30b3205bc093810d01ae1712086c021088e23341098001023d042e224825f05ce1b2429740ff811222b44d140fb84de1d0a07ac2c70d7502d600888eb012e0e1439e8393011a0db42a980b501aa15dc2e685a714b2162206ac0d50af20b9c19686ce81ab0b9c06a85a90b4203b619686d081ab22f408982fb0177142c29740b5812e0e14046839306da1534050c00d014215c42bc856f05ce0cb44368a2b0ae614dc01884ef10861552050c8eb0e7a0b9c00680a10b52168419682e51456097c2d1853300621b1c3c6855a8143044c05080b508be151a05ac5650aba28ac12f83b9127502860068031096e026629984f9086d00c60c682cb00621852020c2b70081025e2a983bf0aa102360468552812b13dc21a409380220d340c081bf0586111c265815b003e1c62046c399072223b41b683bf0ba600442ff808785ce2452041c385052d01e600888ea80ef07d41cc82c9046e08cc12880d480cb15b42c983510b21012e1e38264808f17ec2f9403587f21b6a00ac8b5132207ec1424013905221d2008c03500220514213842b0732004c00a866900ca020a00ac0110026265c01a81450aa6184c21383990736067c00a80470aa21ca41b6804b0b0601e42b5404b865e0efc027841508ae15c2023c0110026265c01a81450aa6184c2158191084e0e6c19887950b02105403b40158022004c3098587006a109c1cd8575033e172421581910b4a05140278552802700d40088145084e0e64025808300260d3435d81cb08560e6c1b6819f002a011c4c5408385fe0a64514823e8097004c01a8011069a1aec0e5842707360e641b6842b033e05140ee80950096111c1de801505320a6c12c817a802b1ca402385cb0b9215d42c3896b076206ac20a8501002a1dfc28682d70e81011e2a98729008e1542025c035002210ac00981df03c2025c046834d0d761ca40e58163084e0e6c1cc836d033e051417982ff0632205404186f505020cfc1a080fb01da021c13780470b6e159c025859c808f0cbc1df806b082a011a043c5c90aea165c197898b07620eac45d408391ce2054394852706c20a4404185c90efe15d2041c95b08ed012e157803d0fc217a2023c32f04de1eb42b8880b0ef50056473832f076201ac20a843d0a66140c28d826f12d5004e0088035084e0e640cf814500260bfc00a80b507a2095200ac2ff002200d42138399028a0c044538aa304a218c2009c0150026004401a842707320db40cf8145008e16b42d085a51226156c1df81ff04de107428382af0d86137405d82f30df209742c8863100360f440e389c8808f004401a842707360e642158145008e15f42ba85710aaa17840ff826f0a02141c32384dd0df215b40be804b0ad5011e0088035084e0e6c1b6819f028a011c2e5898b0226013c22585871286014c4fa8512808f004401a842707320db40a280470b720efc089804f0896160c4a180530a2629842c9404783fe004c0088035084e0e6c1cc836d033e05144b281ff008e01e42c780530b3d01e627f85e0808f049420a8046809f0ec442c4047883a09bc34587d708e1005601a8011033e1542009c0350022067c1978550802300d42a78047077a021c02780830d76184c029842708560db40b1818b012604241e783cd06061cf4009832d0021004e39e83a5002602841b08411024e005403c85a4802b0c7c332814d0552086a009c2e9074900460088015002602641338824813302640504015802a22c4191823d050102862c8859f0c0615b204cc41102c6049c366843d035216942ad826f007a10842d082af08f2148a049c083006a10ac0c58163084e014c30986bb009e021c2a78543013204ba041c04f010e011c1de854f006a1104213836d010623b407a83cb07920e7c1f383e907d600841918329012602541718817036605540b080cb0142027c07d88b102e203fc1ee8135035d03d604180350856109c0238441009e287c1d183d1031e08b441c4083806a10ac21380470882013c1e183cf079a0d741c9823f0042058404980950329013e043854f006a013c35d89df085620fc100834d02c61ca40a98587010615d2027c0870a9e00d4213842b107e08043f3836d02c603d43098053009d03d60aa8147024a03d2043c03505fe04dc10382ff006a0a6c09b87e709020e4401a8047010e10ac0b182ff077a153c1e88021021a1cf445381fd04520c8c19482e300ca18c4403834d117a0dbc08581ab0c3a10f42998503025a22442bd410b821615b209bc035008e120404382ff026e0f3c1e6866912da008209bc035008e120404382ff114e09641e88838810f0bfc1e583c907d2008419480810535011e01a80470d76184c0298087026e0bfc22388a7016a25e414d8109132505ee4c88216826f011c01a80530a86021c02380350856062c0b1842700a6184c35d854f013204bc08480b505e604dc2d0855b0b4a0abc137832d082218aa09bc035008e014c04386bb0c26153c213842b0316058c04c812f0212) (ReplayFast.packedGroup 6 0xec417a8094817f02fc0c186fe8087015c0508097010e010c08e80c50b4e15dc31c862f061e2a0c3cc858907aa108c2de411d812e021c1de83ad0e7a197c1928223084d03160438553012e028402b80430a7e031408e8527089218bc48585a2823b112439280d9030205f445e85a90b021ad42fb85350e1d03162a984490086015c04b808705ce03142c88639061e10a42bf85950bfa1e7a062c30f05ea10842248527024e1a02021c057012e154c22580430aee0ec417a82e7018a15b45378555055a023c18984e90c8e28ac25b80d90af1031617382f50762112c210865b0aaa28f42b58415012b048c34040438aa6112c02b80970226010c0628a3d012a16242cc841511320ec43c140958aa60ec402180c5012a154c25b8533099a223c293844b0dee2a0204ac5530896015c050809701b228f439e88bd023a0b9c225837d0129047645e875d145a166c2108680818b010c0e58057012e154c399811d01b2153417380c50822159432d859a818b03142a9410b855a042a08ec0430aa602842a6888f11d20d84293810b05ea047429e410b889620742ac89e30a5d0316089844b0396251c0d485330a72128423084830efa1d442ac404380ae025c0438043038a071c0108a930411010e04b8057077a021c53785530896072c1b18365114a11a410280c5008606a4344810b01b222f41ec85330a7213e424a846114d21df4479410b8352154c22581cb01420d8444788e90da6114206cc2c9115d02ee2dd86d50b8d015e02b80870aa6025c05080bb11d6036408585b10b8a165c05785a50762097c0978587023e002c2b0884309d213b432386b7145624ec2e380f30ae904be2d280af0d09047e057818d0fda1dbc36985ba821715342a383bd0aa6025c02b80bb010e23ac06c810b05ce1fec08f84e907f6108432389250e1d047e15582f505ce1fec275834f051607f41b1410b8b4e1684173859105ea0aac404842109d613a41a7864705161b640fe865f0b51036602b8553012e028447583ff06c209bc2d885c5015e169412f83b10a5e14d429b86b709de24ec421857504b6158205dc3bd012e028402b80d904fa1dbc1b0855311d6223c05d86d30b7902ee4478527017616942d082f50c961a4429740bb911e1dbc085888f0a4e02ec2b9857508c61a443fd40bb82260e041d880ba82171b4c2d740d98a8e153402b83bd010e025c47580ed04fa02842a9825f021603642aa856113d20ec409a84ec8217015c2a240d9856e154c12f83bd010e025c13e80a1089e023c06c857505ea0c5427584e9069e191c13782f506c607f414583fb01ff0ec438740d98aa6113c15b825f012e021c1de817701b2017428c873d127501760bb808f056e017206cc3810cbe0d940fe80b301b103b60c287ec80af02840438057017b26cc2144057812e195c0438097086202842a983bd017a197c1b281fd016603540c0818701ae241c12b8447036e015c2e285990ac616cc2bb826f02a1015e0c083bd06ca197c0c380d7120e007c5468345075a1ca421880570ac21e7c2ab842105ea112420a868081af0d1c04f878480af067c15181870302058c1de83650166197c0fe81cb00ae16c43bd80ed0b05015e0cf82a3077a0d94059865f03fa097c06b80570ae9035e1de8365016607f406b856d0ad603b617a871681af097c1de8365016607f402bc381043e015c26340bd81ae154c05e85630aca0cb41d7811e817b035c0508553010e02f42bb85790aea0ebc31c862f01da1ca42b6841905ea1084224868081af11bc05080870c7218bc06b40bd8142021c05e80ed8c7218bc213858707e216242bf8753054609bc45e862a817b11bc2a98129017a173415b88bd01fd02f6043862f025211bc0508553017a04bc2e240bd8aa60b9c07640a1810e19f40088097014203540c887a1017a063c237818702c6154c293874d051a045c07f85630aca21142ab40ff821603fa06ac087085102f6043867d077a021c04b80a106ca10a40c383688143021c2148161012e021c1de80a1017a0da41b240bd814200440b0888f0a4e23ac0a680970aa60ef439e815301aa02f417681af141e05ec1368aaa835f23ac2668533086905ee3a6855f0b4625a40478416817b02f42f140d5829a0044475816101421cf40a980970aa6021c1de8009032a091453480d504160b0c11a85e282a7223c293817a814300440b0888f0a4e23ac0a68553012e0ef40a9873d014205ee2fb85350869054e008888f0f7a062c0be801102a502860c581610022154c04b87a1141e11bc0504161810e19f20a9c1530ab615642aa8155876229fa0a9c545076206a401285330a6e14e417e84ef08c21fbc2f340d9843e080c06c414d810e0b14213414785ea177209bc6a901b104d635b893a81af16e42da85b113ce164c2c1826f01ad04be2e685990b1209bc1d780d7865a10843ee40b5856a125a046c7930a6d021e04b83930a7e02d40088097070a1cf4046836d010e0ff4204832d074e16d42ea895d0b9a1ed4387825f05ea14cc363878d0f39021e0088097070a02341b680d70b7216cc04385b481af02d40088097070a1cf404680d70aa6047c2e6856308221d540c8888f0b7a283c13684fd0cb209cc151842a823f047c2b287550a4e12dc2df88e30a660ac43bb411f85ce1b4206bc3bd0aa60e1408f80510022)) (q (ReplayFast.packedGroup 6 0x188c2b842858a2614442818647076227bc17380248503051c2b3857b0b6e16ac04a8a7680bb051c1fe83fb0502128c4af83b109aa144c28c850306aa159c2bd805d0b550a061fe83fb0d6e17e418241d18a4e0af40cf81d084cf25143f44257882216d20fbc4110b9907462938655002a052c07b8147030e258c03c82328297149c0a5818b0ca9052e29388bd073619f207bc527057a004407b809d005a22f207bc25d0a4e009c45e85270eaa149c12e8027002a004404484150a6102261448526802b097429382bd002a285c013814511790056293801501ee194a00ac1f704ba149c15e873304ae22f400a81fd01121f4c1c581d081130964130814708020ff41fd824b016e0d5c28484a70296104449740158a4e0af414e801501120a6212ec527057a09740a28527057a0d34133427d8d6e188a133c527057a014c1334279882a155a135c4150b05099e008822f0a4e0af412e83e3045208b40a382638086091a12ec527057a0972130c4110b35080e20a82e70406160212ec053117906f601581bd115900ce01987e883cb0e640f2424384861f6400a420587fe10542c085570b0e1d4c1024259882215e212bc52704ab0af40a241f78a4e1ab435380c50cfa22f40fb81f3125109461fe8147008619ac28484a7080205bc05b83fb00aa053a127c4110ac9092e20885d2848f105417389410c061602122c2ad0f11011e02388ba847f0bd42d9423585920a8c2e280590b4a16c422784d50a2a08d211ec51509a908de1fe83fb0bae167c2be8a9113190196032859e846b097c54b420987fe0ff43b54131855e00f409885a709aa082441941318262128c35b84d50bbe15da119c4110b6a16a42bc85650022173402e825f0a3212d41f2843314c507460e8820a83cb0794293422f882a16220fcc01f003607e2116c4150ad508a620a858e843f097c49084d4825715842d2812b0b6108762e684190b1104de39985d10dda169c09b8576843718ec2cd42098d6e136a103c3f50afd029e053856e83eb07d41be872a83eb15f41b985d6828f0db40fa88bd0cde1044103859b117a15e41048187031a159410d85d508de01e41bb85d30f42293c0088735028d086e45e8209040e0db4293820b0d5a288a105c411031a15940c385a90b36149c1e289a70b9a11340a3867d0b8d051e2e681470b5108261b68527085a0b2451184c308dd081e45e836d03d507d60fa89ff0ca5081622682e71465080e293809d0aae023c1ff83fb0b0e1d4c0a383130afe13ac461834f0b06185c14585d90b1907d620a836d0a4e081415182c9058e0af4165806b03e908062d883810b9501ae20083ff07fa0fec31c862f0ad616242c385570afe0f540358753007a17a42c684df0c12129c38341f58a4e081416382c9082a07d403c8209089a16242bb800f03f507d6293820505960b1c1648415040e08040fa82030416029a101c41503ea08041b685710afa07ac101420b8a4e0b2c15e82c705920db41ff81eb04160e043f885b0841715a42e5820b0b3d081e29382bd059210541b68209040e15ac2c183790b1a18241e180d7070607cc022420785960af416382c906da003c0f582070aee15542ba820b0ad9081e10381fb042a0de42ae820b0b2508562b3859d04170b9c0a342098b4216042b78379001e16aa0fdc1fb0b65081e2d883790b91029e2d083810b59015e2938343068a07cc05387670cda015c546420586da109a101c38104be15bc2aa856d011e0adc173831709e6118444b42018b6615dc1c085d083f70de42e741f58ad6160c1c0858e81bb130c1e180dd070609441fb41e58592079209dc0a9109e062c324827f027507c624f82db0f6d0796391852683c306fc22341df87ae17220eec26f0b0d075e38985c0829305242e441c78b0e160c2ab81b586f207fc05b803d055e05bc37c87f709be102c40141398b4e0bd42d240a383fe0a9c17c407187ba10d2031c011013e018c47580711485018e0318349014e028c0da84f50bd626f450c40638692027c05380a30c5205f40298063009a0af4293888f038e06a42a2406386920b2c0318527111e04e40d281c787ba13ec0da404d8c521fac0e3804c83a7166422685908393166c2cc856d05ca164a0dac1b3089a15dc2e689b50b9d06ce2d585a9136a15ba02fc05f027106660c884c283270e04545417b8d0605f432a887a82c321cc1ab40a1814216220a9c58f02521aaa074c7530b1102c607480b082a30bd44048a7d0515053636a859a8237047424f408580221532039c5a7140a1742017c2cb0f161a340428072805b064c01787f910aa0a1401682f081f30e6c07c40b1831e046c1cf86610dd603ac04f80b082930cac2e341358b9611242e24133883a16aa097c5cf0892175a094c12907aa15b40b48554823f07c42af411d824a0a7c0d584150265042e2b485ad0b3e04c42e540d98732119206ac1491455018603087e880b7023c0bb805a8113022445a8610818b0af431286a70005005615e88c5053a022400a40bf83321402050c9530b9d025e49f84d4812b017428c4087947a009a02bc01f120d010e00880a10a96153402180570142025c2a980870cae02fc06a81930316031404a85910ab20b9c0854095812e015c02180d5031603140c986570aa6153404a8544818b149c06c88bc812b261c21084490aae) (q (ReplayFast.packedGroup 6 0x88c10582a305660f8c2ab85530ace013c2aa42238a9a11340e58221082609c44ff817d03521c7400388210fd614cc0db82fd0f76036c106c20d0ab9082e0e5820b0a9908862a68271028a2a641cb87b30dc610a43d282a302c6083e550820b889a0bac20987ab129108261758413040a1ea4349420584e2183a101c7ab00e107c62c986e70b3507be515854e83db15fc378859083c7088c06b405580aa20ca0edc5570b0e15fc4e684d710450756317807882db14f40b682710a4e1cda0e8c527093102d62cf859b0ab2164c2ca837b065a02d2061c71f070a11b406140b584da02d2023c5ad0b2216ac2b78127008d07361958642818b0af40628243084d03c64aa89a2817f0cac05f866a8127024c0df801101e106c604f80ca808b18bc00883c308ba2294132820f0089062620f875a81831e940be86890caa03040114001800226444d140e180220e2c1e184c308a60d941e386f301c209920bcc3c30c4a111c149845c82b305642b585810b12091c4684159823a1444073882a82ab15a42e885cb0b3e163c0a5ca870153047426b406781520e4c31f80f3068e04ec1188066828f0e2c261800f0416089a09fc205045d041e2a682f50a95041645b802481d703ac46940f1935606043178269028605640ad83d1138d03ae0e081c300420e2c22e838d098628e40ed813e81cf236426a8570812f097c04b40cd8b8e28ac2e540c7891602e631e873e814b225c25686ee80d7211c13386dc80cf029405489f900ae002c033818880bb221416283e3001a00bc01b405781520e6c0c580e701d6041407980f109b2033201dc08f0d2500b61c28639033e1c7c220865f0d7a23f40f680d6803f139c3d8401b803e006c18540198032073405c402b950a0d1200ac527002a18cc16488bd0d760054015839d0a4e18cc4b188bd14960b240a380430e7a014c1308411007500ae00a86210a4d00560a38527002a0044015822f04d622f401680570eaa09e415b841505ce1d4c02e822900862504034405d872e01aa02bc02b005a08b4008822f028e015c131822880af00b401588bd04d6004411780150a4e05141cb82a3059610a40778279032a0edc02b841505ce161c2c081070b19015e1e1801108ba22943b288d6805b00ac45e8011045e0054293809d0e3e00b4429820500b900b601588bd0e3e0044117826b0a4e027413c82b7002a27c4101402b802200540a3802d054600ac4ff86eb03ee052c12b402b805a004400a81470a4e0ff41fd8057018e16c42e28a4f1532010c09a85cb04be0ec41ef82350a26278401585030166253a063c05702fa149c01682cb0546004400a80c7098607ac0a1839703ee095c127824b0263104439a85a9020f113404786a4818f004400a81470086031c083813905ea15dc2e883b105aa180a083c011005a010c2a380570546051c069802b0072041c098410f876201a6224821e80570054293802d0596015c4a8817d047218e406989e100560e141af81b100d2268a063c1470086004401685470546082402b817d0262031c43281f6818f104402b817d005a0a8c06388650ba9031e021814708920ec4173821e80af149c01682cb054600440a383ff07fa0fec02b8639018e043c2c9855d047e15c412b87690bd221e405b84db00861a3a087c0c700ae18e401682a3002200540a3810f103a098443c8385008608242ce410f818e015c0c38527005a0b2c1518011002a051c1ff83fb021e07dc12c824f036a092c261814b8086258c39e841108921d7439a821e821f18e4293802d05960a8c008814707fa21e41c280430262043c0838503007a144c47841318262175a083c3ff07fa0fec083810e8263173c09782e705ea0ec410f40c780ae18e4293802d059600542b08597149e15d443c838504a2172202bc527005a0b2c008801508021ccc044803300ae06a406385610b2e17142ba80af112e06e425881d50942172c00787ce818f015c00a80110a4e00b416582a3006602240638599103a074c2ac82e7011e248c189859d09da003c35b804300c9015e00a80110a4e00b416582a3006602240a3840107fa169c09c8a4505ce003c1c28057008601e452483ad043d031e00a80110a4e0b2c151840107fe06a40dc80c7090607c437d40c78a4e0b2c4c3853c8067164c2ae85b10b66261c2d0402d8022005429383ff0d76014c01680330112051403c8a4901ee031c3f840f78b2e16942ba80af02a9031e00a85270022014c01686bb006602240a28a4900f2010c0a383fb018e158c2cc83b10261031e35d85270022014c0168015006602240a280791492010c0638281050a188a063c0150a4e0044029802d0d76067c044c1f7149e095c15584110eba1d3a019c527005a0ff454489ff109e010c03c8a49049607dc52782570e7a12a2015c951111a11fc0be82390a4e24ac0bc827f005607bc4aa820f018e25bc1a58021119602040f1402d859600b40134029848a1e24155855c802b149c15e825d002a03dc0a58029045209e4135808900061fa401988b50dba0b8c0e88011089208ba0e8c05d045a08a40a383fd002208bc02182b704be088425f84bd0c8e186c3358a1a8113022445e405d882a15fa014c0150a4e0af401486bb00f100a60a580f7002a097429382bd028e0fec00886bb00860744014823700ba0a041428065016e) (ReplayFast.packedGroup 6 0x130c024894a8043006c138800111d2041c002854d05d6008438f804b0be2113430781da8097003c03340218726006c138800111d215341758413004224b431c80790405008600d8271000223a4083800504da153417584130cae17c4226849100e10006000801b0a9a09c43d08a1500420f7417584130cae03840d780d0804300041c980fd00021c7c1c9801b001603840798005156e15341388aa111be1ca40b6881a800300041c280628003001400d804b01061e8413880650c72061c00083cd079e0d6c331802103860a8442d8081119607a2000c1870d761e8405380010cc60c240e0836b0fbe1862000c187088e0a840e18000814f084c10888fd0c5a111a041c179038607043d1845c80cb0f742a68271142a0014209804302a611bc05a8a8b0aba160c0b4811680c7012c138801b0a9a00143d08a150c72020c3038865015a058c4e1809f022e0a341e1836702a607f4224846304be0e04260404b800a006c3d080e100f21ccc2a682eb0826010c4a3871b0a6a1adc032816d076216840538a8a80371e64025827100c6154c1e1838b02f22acc05e8447146a006c13240638a9a0bac209806308920f4c162879b00be109a031c0ab0176134403140bb832210a2055c2710ede0f4c021854d0892001413682eb08260db41c283dd0176053454581270b6a0cb444e406384e21dbc1ee806280bf0e4c1c2804300e20ee402f404b800a09b42a682eb082609c43cc8ab30096154c0218449015606443cd84291406041c541807106da0f7405d821f029a14cc21085b5024e1f6a055c54d000a1e64559804b0aa61124021826d05d6104c4a385330a6a14dc1a786b709de02aa02fc44900bd02ae2248ab30f32110c055805f86da0e1402f40ab95661e64213836305460b140fe815101ed012e1e1838b0332243c02540638a9a09b4175841304e2008e24884b6800b001401181850a9a104c432872114aa130c021846f07ba154c545854680bf0f740734023800a008c027c74900be013c223405f879a0f3c01088d511b5001e1ca8663000e0bdc1e6804e800f05f444686890fd6001c45c404f85ee084c0ab82a0804700142a682eb082609c4027802300be251c113894880bf013c474844d00f211fc261816313ed013e0c0834d05a60e4421440238a9a0bac13888e904da104c2484005800a013c138802305a6024c151854d05d6104c02f816302fa1eac03186f113ed018e2c0844d1291017e002804f04e2008c16980930a9a0bac209826908520db41cc839d00f2018c21f404f80460b442a3802305a20a8c00281070a9a0bac2098271009e017c06080ab12ae135c32380da81830bac2248a9d0ca1017e027802305a20014083854d05d609c402f85530892039202fc1a5030a0f4c0d581a9015616a42c581bf01a6017c0f3404f809e0014083826d0a9a0bac20983310dce132426684b90a660b8406d819b11da1382027c023054615341758413009e030446e84cd0a66036e1ee843c8197159c20e8560812709a404940c1800a030406581ab14d5032e0d2817d0352032c0df81e70232034a060c023000a0b444f9802305a200140278a7508060a8c136854d05d621b42a9885308d60ce2027c023000a041c2a682eb04e2030422480db05a6014402780e58ca20e1c27540db8a9a001401182a3018201241cc862f0352032e09985a48183008c151800504e202ac16982190732154c027862f1532214c5358aa7084502ae0c287970aa501262248048809f02ac20e88410b6d008e0278005069a008c2a680c100c706a403140c1869a01e4083854d05d6104c06084e90aa6194448c81a902fa14ec2d040c180f2191c4a340ab8ac222142d8404f800a1534011834d00f20124152854a80931eac4104023869a00140298919020e15341388853084e1d7c529839d11d22a842268208800b15343d28005069a008c4298427073a01f402980ca804700141a687a5009e008c50680530a9a0124031c5ad0b5203542d5404994a601e42a682eb082601242998539099a11842a98541035a20dc531812d0aa9012603c870f08721bc453288fe804700141a680790f4a013c2a68271142a008c136854d05d6104c0d484911041008e17585ad0b5226ec2d0400585861e940278005004618bc0df83a301ca121c02480e302fe1c0c3504023809e0f7400282a304da153417584130155001616182a30f4a15344298005060e0c2414a844507761a24065400590a60b0c15187a5009e15340028983038a03040654005809e0b0c4298a2307ba23b415187a50a9a0bac2098271000a0f240f080cb02fa05ec0d886290046018c038853309f211d40d983350aca14a42bc40cb84e2294c107400585ee008441d804901960a840028216815706bc13b404f809e1e6c02e404f8442153402780ab07321c740ea862f02fa16b42ad858100f6133429984628157013c110854d01561c7c06d85aa81570884021854d0826273c05585d70b6e082e1d88a8a815715341388a15009e088410680db0c5e0d34055820b0892215c488857102ea045a105c58f0d5605d42be40db941616b2027c2210a9a0bac13881cb089a013c0b1871d142a082c4ff81a9104214cc29b82fd09de036c106808f02ee0c5c3e1857c84171534138804f02c61c7450a81cb044209b417584130eda2a7a027c2210a9a)))) (q (q (ReplayFast.packedGroup 6 0x11cc2a288bd011a288c008818515761fa401c809d019215e42b2805b0b69032648c84c4813b173c2bb86cb0b990236143801114861954013854302fa0f744768545089a291c2d9407b826a0232013c0270a96151c0648043057a004403d86bb085619f40c7836d0aee15f4116820a80c30af4141884700c201aa03dc0c9002201e42a2854d05ce010c20f807b013a0444067409d83720af409e873d134a027400189410d8a1fa2067c0250a6a1adc26a855280f7273c2be825f00f5032615e8427073e14fa03dc3b10209009e008802705e6041c05b841f024e0af430588c50cfa0cec01c81fd06da053c03d84a300860d6203dc0b7019e107c0938145067623b45118160804f033c008813d0192171403d85630eaa009c50c811b0b1101ee15e801103f602dc067841f027a014403582e300f6072c37781a9026e127c0a2864707ba07dc21e407b802205bc02882bd03f604f42d380db0086051403d40c98a960af4067813d01ca03cc50e80c90a8903ce0a2855301de140445d40ef8aa611241d880a281cb1bbc0d4844d093e1d640518553028a0f7206dc0b7083e0cf206ac3bf021d034e2d281390b5616b42ad85a104de2172068c2150b9103263cd807a818b1cf444780010b86266c533899e818703fc34d88ba805700ac30481f9019100f62b185b30b8a00f431b80ba8183289450340bd8aaa2a1c2ba40bb820e03ec2e240b58b5216842d385ad08220dec54540ad86220c4c12f86ae815709bc3ed40a78a4e089c08489ac814b23942d1409b83ee093c527824b0262095a040c0810135028e32384e305ce1c3c1ff801505bd02462c0856b0aae160c02dc2b700b501f60ae8871105d01ee062806a80cf174c00085c10d3220141a9818d0af605ac2c640498002152200dc1b50ba5005e1ea81290ad500161c284810c5e030a000c0110002154c209854d05d609b4224827b08c5000600b801b0dc6041c1ce863904e2276447486eb00020014136854d05d6104c024853300ca16942c8855b0c560cbc2d54065889a19fa024c73304e212841a781211116280200dc01704e2006c0248145072e21f2024c01b002e01243758001000a15344768a2304e21dbc13682eb082609dc26484cf0c3617dc04889ca8093000400b86eb144609c400d876f0a9a0bac20981a10ba5006e00b868300fa1bac000800504da15341758413003623b41ee81c9024e06242e9857b05ca16da00dc0170d061bac00080050a9a104c43c87330036159c48187bb0b55006e1cb801710f20514341807d0dd600142a680ef075a006c002854d03a616442b68559103e14cc23a852880371ccc13684130036008c0ce855d014a1682011c5550e6e15ba00dc41f024e1f5c24240178a82006c011871f000a005c3cd812901b215341388a1508261f8a011c01b002e00142a682eb04e201240a286e3058a008c55b8aa100f62062024c01b002e00142a68049058a227c2a1806502ca059c2b7406585d6028c091841308b10126024800504da1534175841304e2285455b897500cd0126024801b002e0014136854d05d6104c138871d02c60194033807b0a66028e378854480f709b42a682eb04e2133424a887f0f21019e0f683db1309019603c8553138a010c0328591124a2602032c1230dd22ab2024c0010aa1008e0028542803700042a8801b0a9e153406a85528037150400b8001000a09b4476812500361b8c011879b140a0f7439d841f0391008e00b80010a82153417588ed000a049400d86e30046133429986f103da107c2d5402384da09c40f88aab083e285c0b8401b84da153417584130a3614cc0d580da802f0004002826d0a9a104c00d801707a6008c15287ab03dd008e47385970b0e03340a489fc802f006c00b80050002239c136854d05d6104c2a980230092165c2e385870292169409184e113b6132437385b08093008c00b85530036001400088e7020e153417582a50092019403380718152185a033c26d05d6104c2ce85d302460cb43ad40658a8e276c2a240498b1a162c4ec851f0b05008e00d8005000209b42a682eb0826008c2a0854d054a1134102402391ce165c2c3814902461ff4378401b8a9600042a885410a9a005c002800111ce041c17584130146006c2a989d90a8d006e2a6801b0a8a212c2a3401b88920a9410240178a8214f413888e9000a153403d84d308f6006c0948016803714f42a6807b099209d40838271000a0bac26685330de2280438f801b0043086c2e3401b8a7a153403d84c904ea041c138800505d609b400088e9127a239c1958125083500060248021003609c400088e9020e001413684130046252c26181630e5201942ac85610aca155c210832d0f5d01961368413084615fc2c3806387e218aa011c02107ba006c138800111d209b42a682eb0826008a024c001003609c402486390d760e4416940498042006c138800111d2041c002826d0a9a104c0248227089a074c4eb85a50b52012e196862a80430e140108639001e012603c801b04e20004474826d0a9a0bac2098273099a14cc231855280430e140108001020e006c002854d04e201240cf8a03009611244a583c30e8e078c455404b8002006c08380050a9a0bac0ed804b099a14cc34e404b84e223a406840498042006c138800111d2041c002854d05d615040ca85f1035a) (q (ReplayFast.packedGroup 6 0x3400089ad0a4e223c2e085af0b4619fc299834f0c2e16ec50b80368027003c00380130e2206343e3823a8027003c0a0800d000e0db400980010039004e1b6800d0aa602141cd852700861cf40008a8b0b5d0036007801100622014006400f810a003c0c58013009a011c011868700f21cf41b6854505ce02640124023810a01fc0088007004601340238085142a014c0218057123a17042d78a670abe16fc2e18a2706e20ebc11e4057810a003c0268047000e008c50a88ed0cde0db41368a9a80a716ac2d085a3127202942d485ad075e123a026c6eb001d011e007818b0046002c1cd885100ad004e009800f0316008c003808500221bac069810705ce03e439e80a309d214443a2808f06260ab4020c2b70b6100ce0218085002216c42e385cb046a143c26a4013801e1bac03c400f8046001c0428011001e00dc0198543024e010400980d10b55004e0088085000e008c00780370066150c093804111ce0b9c02a8107004e09bc009802909ca135c16f8015110501062268a43065e2912019c00f15320f740038023144602141738011006e014c151809b00aa05f4064804d013e13640d280990879003e0038551000e000401189cf003a00cc2a9808505ce01e40118007139e010c008800f0082018425986b70762039a020c0d30b6215d40208560801f0214173807900460a1c17a800f0ee200ee156855c8067021417380790022150c013828705ea00cc3b88a48804700ec1cc89ed03d61ccc01186ad010d008e023803b03ca1ccc2a18085002201e438d80c30045011e00385508077001c2a880010076011c1648052808f05f402d403b800e004401d818b14961a8c3ff855f05460d8430f808a807714fc01d85270d5a00542a1800711da010c023866b06ee258a023c543083e001c28085090a1a129c4c78989142500ee2a180b7083e049c003803b037224bc49986ad03ea010c49a886701121404255850d0752181416e8197034500ee3998543024e001c04285f3093e191c043803b05ce033c03280468113107c2d481cd0add01d652b85a880bf021c0008a1080b7149c008888f000226b42d181a90cfe14e423080550ffe19ec1ce87cc80ab149c0088001135a168c33f853709de02142af808f11d2041c189403b810a004408386ad05ce01e4524869504de004c272853305be005448b40138a860214250834f03be02f454386ef0ab5003e04282e70022041c00785b90aba16842b880ad0f92016a007c08505ce1dc42a94007801e021400880010076001c2d885bb0b4a041c02580db089a06a42b085cb056e04ac27484f30c8e118403a877d0b8e04ec2ba4007807600440448393001a004c0be88b30caa001a009c03b01120e4c006838500aa01e4000808500220b9c00980310aa616fc1da8756802702141738089070a0e4c1b6805500f200ec04a80130b5a08cc02f409581120e4c3998655010d02260008085039e0254044818b0d0e149c2d1855f126628443dd4095839e05f434380068113073c399867d010d004e3998087010a0b9c2a180790352004c1fd83ff002a022444b855510ea1a7a044c4b1095e128427185050f1e0b7a009c08505ce1ccc2a1807900221c6c01180130cfd021e00080111266176a02ac0e100771e84000800f061e16ea007c08500220a1c0078527111e000405385a30b8624740d480650a6614dc29c84a109de118440485af147a1f3444689d4801f012c00783fb0842150c0be8865009611fc021817d0e4a223404282f5002211bc03c873d05ce02d433281a90075012e3b0825b010d003e042800f055a0aac187855c801f0214007804b111a05f423f8725008601542ad85530aaa1574173838880ab010c04280550b5215e42ea85b5012a0d4202ac46f0086021402a8553075e113c18e80e680ab010c00885ad075e02d2025c675001e0c3c04282f5050e1d3c2a1826f0022015406d80890096156a02ac54304de021417a828701ca17a405e855b013a154a007c085001e0c3c080805501cb021417a828709be0d3c25384eb021601e417380ac81b7130c22680da813b049c1e9844f075e010c37e85130a22027405540db82fa051a067c6ad01c200da022c38b0089032639381bd105d0136314804d01e1027600a89768123004404685c50b9e16cc2c48563083a07fc157826f0022041c08e8a36811b154404685870b62158415b808f002202bc083844d0f95023617a841d011a0aac0ff80910e2a155a048c08f05561134491408d85ea160c2ae81a7055a023c13582e7089a1a4a01dc2ad0075019e03380370aa601f60088037139e010c1d8815880cf00dc03c4061806e01e401b85530a8a01840068011116615542b8855105ce210c13e84ec80c3003400888b30a7a016e08981a903b100de2a8805b04aa000400885270b4616f44d6857305ce19fc299847509421bbc2a180370abe1d34294405b8002003400880610a4e168c2de89ad0ae617042d785bf05ce19fc2998475092a128412986ef0b0a150c459817d00fa157c01c805a80c3003400882bd00c20fbc03385ab0b9e15ec2b3824b02ee1cdc029854280cf1954030828702fa009c2a14061811a0a1c0088919117a01842c4858d004e11542a186550a66061455d84750fd200e404840618caa15140468287013a150c0ca806105c6009c033409d823a) (ReplayFast.packedGroup 6 0x3410c800700060af43128011117a195c1a6842b07ba010c237872902c600740dd895d003e11244608588803f031c2c7401d801a21dc4848a8b0b11003e0038003070a10c40068219000a1c7c0cf867d0c5e0a8c304854301ae07cc01583ad001e108401685750b8a03ac021820102aa04d404b400f801a08640018007000a0e14218867d033e0a8c43281630c5e150c394871f0c1202cc007811b001a08640018007000a0e14218867d033e0a8c43281630c5e150c394871f0c1202cc00780d703e600ac1d68679036e00b44698043082a047401e815509ae064c05e400f8b0e03a40ee855708421ce42f440038002152400387550006003c186801d003e00bc2a180250b1a17240a58566804b000c007830d000e1d5400e801f005e239c2a18a05001a0864013826f0c2e135c08e81c70ad5007e0078449061a007c097401d801e0b9c001830d020e003410c80070eaa008c014802f003a007c12f8771004900be003862f10a6050a014c003001a08642a180090006239c2a1800f05ce0c3408380070eaa003410c826f0052135c1a78647023a13ac50d8809038e0554502856a804b1f042c3401f801a163c03885ca803b003c173800d0b1a17242eb811d002f13a44044003801e0c3415e8287001a08640038755069a19f4001854300d60db4121802705c61de40a2858d0bae04bc02189d0801f00040068219000e003c14380110b7a173c15e8027069a150a007c0110002001c2de85890b9e17143aa8563001e003408e88a2801f173c0068219000e072c0fd837500e615da006c547001a150c4d58007030210a41a683910586024a006c01f000e0044006801d07420e441ce802f002e1aec11d82a30002041c0074017801a007c00e839d07420044012813d002e0b4419d402f858610ac006801f003a0e7400382c30d7600440b18024803b274c232801c804b00044cd89c0803b001c31c801106c2007200fc007001a212c1cc80d90c721504003842902c618bc31c8729002223a40e8401d91d2000408385bb0abe161405485e88027001c0c0815b01021a82007c3610a4e16ec2af81d70c55003600685470592001c35680110d7610ac3198163001e17142c385cb108a171a007c2c9000e109c1b6830f0c66277c35d834d0a861ab40218551001e15f42ea80bf0b1d003e164800713be14fc1648007069a150c35686bb0e52277c319830f0856058c2a8841f11da010c213836d002219ac05b85010a121acc32384a714d2053c01c8249044a0aec17184490e610036006800f002216ca007c30f0592001c356842b0302063c0c38633002209bc10e80a0801b001c006854705920d32006c0070eaa151c16480070d5a150c2108127061a0a1c18786330d7609bc1738155117a11243828533069e146c543821b0656159a004c0270b91001e2a28013010a007c22780070a860b9c34240078002003c0278551001a154c00e8009000e0dd40178585004a168a017c00f000e003404282bd07c61cf402188bd15150096042800f0012086400e80250abe023c50a825f141216fc0428011111e0ed420b40258306057a00fc00d0aa5007600482190692003c00380668013007400488c30a8d00260038349001222f448c800d00f2021400882e708aa14e4230801f004a298c4f28960804b003c00880ed005e08ac22d401f801e0034003807d0b710026006800f057a001c00883e300ba002403b8066803b0d24007800d0b8616bc1618a0d0ae60ddc006801c801f003c0244013800e1502007c007001e230c00980250b060214003800d0b1e097c2c382ab002203a44d8858103ba007c04788050aad00960068079001a154c00788050026003c461808500462824012854b0a8e09bc20e825f0c2e007c26e8075065627aa012c00f030610a41b68a090856230c006808500220bd43ae83af0065004e007888d0aa1003e3b08545000e150429f8013000e294c007809104de18cc0128567019619cc2b24025810a069c04782ad0229004e007800d000e02142c385610b4a15d42e581a7002602442588633092a094c2e3400f861e003c1c2836d0049008e01180410ac100960068043000e00442a980790e7a0562011c2ab0075003e07684270546003a009c44f0ef9003e00680850022154c03c810705ce02b407784e8801b00341c580230d5a19f4009800d0716008c33e8a25001e101421382a3000e02140088543040e108408e856114821692011c00f001a0e2c21380010046150c02f84211191003e00684c302c602141738001000e00440078585135a1ee2011c00d09860214173818500aa1e84070400f801a0e2c356867d001e004e4298044801f0044006838b0cfa041c51286ad084e0a8c04282e7000e24642a180c10e5204fc06e874f07ba10f42998539015611842b088970b49003600686ad001e0af41658007010a02342a2400f810a0b9c00686ad000e24640a28427085622f41cf8163006e003c47383dd087a14cc25083c104de0482007c007010a15143b0808c801b000400380110a4e161444789ad0b4619fc0928533092a00342af8173001e0514370400f8002168c00880070b0a26b444785270cfe14cc24a800d00aa017c1618853006d003608e84d70002003416282d106c2187c49b400d800205144db897d0b7d001e0428011000e003c0c680131026))) (q (ReplayFast.packedGroup 5 0x12407a85cf001a04bc1738a211455003e002800b0b92001c000804901ea173c00682ab0006175c12f82190e3e273c09782e70fa22022005c00700021a9c02440098092001c00086a7000e000402480f5020d00160048003001a00141bc80070002012407a81870d76195415181070b96171405780d48013000c006800500120de40038001009203d414382af083a041c13781b50926150c26d89e10bf202cc02188f8800b0014004c00d0006154c0038001009203d40c387550d7619542b18059020e11241738770800b14fc00280070e3e000c0038001009203d40c3800d04de19542e585c5015e0334083807a800b01441a480070002012407a8187001a08640028639004e19542a1857513c206fc071806d002500161438003000e000402480f5001a041c00282e700120cac00589ff0afa11243b8400b85ce001c000804901ea0a1c0838003001a17544ae8770801300340ff82af000e000402480f5050e041c24984db0bf2107426b863906da138c00282e705be0054170806f10921b7c3fa8103049a0062002c0070002012407a8287020e18e41b6800d000615dc38f85cd0656010c4244003800e00040c384c30092003410c8ab90dd618e443c86a701ea050c2a188e7000a09bc0018565003615e2002c0070092003410c800115721a9c07a86390dd6050c2a1818709860022001c411000e0124006821900022ae435380f50c721bac0a18543024e061c26188e70d760a8c08388790006037c49e40038822001c024800d0432000455c86a701ea18e437581430a861aec1518107030e130c013832b03fe1b7a000c011000a003c00180070cae002c2a1888f000216144cd857302ce1ee2005c007000a000c0c0862f10ca0db40218005001e149c0068219018900160028003001e003410c8007098618940c8808305a50016001800d0432001c002800f0002001c001838b0642003400585730b0a16fc08f837f0171002e0068219000e000c1c5832100161c7c058400f801e22f400180070eaa00740078017134e0e2c26186250c5e058c1518543020e0f740128543001a047426b801f0176158a00fc11d09ae06ac17380350041005e0088553002e112400380030cae1d5400785890b9a15dc0868562802f000c0038657003a000c00b89a7020e001c007838b0c5e150c31282a3117a289400f80258b0e07740318556803f005c007800307ba130c0b18876802f154c00b8163106a005c003801f0b1215dc0ba87550ac5007e006825f003a003c0068219000e041c3aa82e700461efc3824017803e0074006803f076a161c00881070b12028c1738016803f003c2a7401d801e) (q (ReplayFast.packedGroup 1 0x402480050096002c0068219010a008c0018043001211bc39e82e700d2154a003c001000a09040034005800a003c2e9800b0b92000c2eb80070002) (ReplayFast.packedGroup 0 0x140008675000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1835083 : (runProg 6 (evenMask 217) (s1835083,get4 s1835083 0) p1835083).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1332 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  intro h2 h60 h63 h122 h123 h125 h128
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u9 := (R u2 (R u1 Z5 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u6 := Z247
  have u70 := Z248
  have u14 := (R u6 (R u2 Z258 2) 6)
  have u22 := (R u6 (R u2 Z259 2) 6)
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R u2 Z3895 2)
  have u67 := (R u2 Z3896 2)
  have u8 := (R u2 Z3899 2)
  have u72 := (R u2 Z3900 2)
  have u124 := (R (R u2 Z3933 2) u60 60)
  have u127 := (R (R u2 Z3937 2) u63 63)
  have u4 := (R u6 (R u2 (R u1 Z36 1) 2) 6)
  have u10 := (R u6 (R u2 (R u1 Z40 1) 2) 6)
  have u18 := (R u6 (R u2 (R u1 Z41 1) 2) 6)
  have u34 := (R u6 (R u2 (R u1 Z42 1) 2) 6)
  have u126 := (R u127 (R u125 (R u121 Z3132 121) 125) 127)
  have u117 := (R u127 (R u125 (R u121 Z3142 121) 125) 127)
  have u109 := (R u127 (R u125 (R u121 Z3143 121) 125) 127)
  have u93 := (R u127 (R u125 (R u121 Z3144 121) 125) 127)
  have u29 := (R (R u2 Z3911 2) u93 93)
  have u45 := (R (R u2 Z3921 2) u109 109)
  have u53 := (R (R u2 Z3929 2) u117 117)
  have u62 := (R (R u2 Z3935 2) u126 126)
  have good : Claims4 f s1835083 := ⟨⟨⟨⟨⟨(R u65 Z31 65),(R (R Z1769 u3 3) u33 33),(R u57 Z2918 57),(R u65 Z31 65)⟩,⟨(R u71 Z717 71),(R (R Z2164 u105 105) u122 122),Z3503,(R u71 Z717 71)⟩,⟨(R u7 Z1127 7),Z2415,Z3786,(R u7 Z1127 7)⟩,⟨(R u124 Z1408 124),Z2666,Z4050,(R u124 Z1408 124)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R Z1825 u4 4) u34 34),(R u57 Z3015 57),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u65 Z830 65),(R (R Z2222 u105 105) u123 123),Z3575,(R u65 Z830 65)⟩,⟨(R Z1213 u72 72),Z2479,Z3839,(R Z1213 u72 72)⟩,⟨(R (R u29 Z1450 29) u61 61),(R u124 Z2693 124),Z4090,(R (R u29 Z1450 29) u61 61)⟩⟩,⟨⟨Z510,(R u70 Z1947 70),(R u127 (R u125 Z3251 125) 127),Z510⟩,⟨Z935,(R u124 Z2255 124),Z3654,Z935⟩,⟨Z1330,Z2583,(R u2 Z3907 2),Z1330⟩,⟨(R u127 Z1569 127),(R u53 Z2818 53),Z4117,(R u127 Z1569 127)⟩⟩,⟨⟨Z556,Z2042,Z3339,Z556⟩,⟨Z982,(R (R u45 Z2299 45) u61 61),Z3733,Z982⟩,⟨(R (R Z1374 u89 89) u123 123),Z2639,Z4022,(R (R Z1374 u89 89) u123 123)⟩,⟨Z1630,Z2881,Z1630,Z1630⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z1778,(R u57 Z2926 57),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R u71 Z730 71),Z2183,Z3512,(R u71 Z730 71)⟩,⟨(R u71 Z1153 71),(R u127 Z2427 127),Z3792,(R u71 Z1153 71)⟩,⟨Z1415,Z2677,Z4055,Z1415⟩⟩,⟨⟨Z453,Z1831,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),Z453⟩,⟨Z886,Z2227,Z3589,Z886⟩,⟨Z1269,(R Z2486 u128 128),Z3856,Z1269⟩,⟨(R u62 (R u29 Z1485 29) 62),(R (R u53 Z2721 53) u61 61),Z4095,(R u62 (R u29 Z1485 29) 62)⟩⟩,⟨⟨Z519,Z1958,(R u62 Z3278 62),Z519⟩,⟨(R Z945 u67 67),(R u124 Z2263 124),Z3707,(R Z945 u67 67)⟩,⟨Z1339,Z2594,(R u2 Z3917 2),Z1339⟩,⟨(R Z1581 u93 93),(R u127 Z2840 127),Z4126,(R Z1581 u93 93)⟩⟩,⟨⟨Z577,(R Z2061 u72 72),Z3422,Z577⟩,⟨Z1002,(R u62 (R u45 Z2335 45) 62),Z3759,Z1002⟩,⟨Z1378,(R Z2645 u123 123),Z4028,Z1378⟩,⟨(R Z1638 u128 128),Z2891,(R Z1638 u128 128),(R Z1638 u128 128)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1786,(R u62 (R u57 Z2951 57) 62),(R u70 Z278 70)⟩,⟨(R (R Z763 u8 8) u14 14),Z2195,Z3563,(R (R Z763 u8 8) u14 14)⟩,⟨Z1168,Z2456,Z3827,Z1168⟩,⟨(R u124 Z1420 124),(R u124 Z2681 124),Z4064,(R u124 Z1420 124)⟩⟩,⟨⟨Z466,Z1840,(R (R u124 (R Z3104 u122 122) 124) u128 128),Z466⟩,⟨(R Z896 u66 66),Z2234,Z3616,(R Z896 u66 66)⟩,⟨(R (R Z1293 u10 10) u18 18),Z2541,Z3875,(R (R Z1293 u10 10) u18 18)⟩,⟨Z1519,(R u62 (R u53 Z2755 53) 62),Z4103,Z1519⟩⟩,⟨⟨Z527,(R u71 Z1991 71),Z3318,Z527⟩,⟨Z958,(R u124 Z2269 124),Z3713,Z958⟩,⟨Z1347,Z2613,(R u2 Z3927 2),Z1347⟩,⟨Z1608,(R Z2855 u117 117),Z4143,Z1608⟩⟩,⟨⟨Z607,Z2117,Z3432,Z607⟩,⟨(R u70 Z1097 70),(R (R Z2379 u109 109) u126 126),Z3763,(R u70 Z1097 70)⟩,⟨Z1386,Z2650,Z4036,Z1386⟩,⟨Z1724,(R Z2907 u128 128),Z1724,Z1724⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1799,(R u57 Z2955 57),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R Z786 u72 72),(R (R Z2217 u105 105) u123 123),Z3569,(R Z786 u72 72)⟩,⟨Z1198,Z2465,Z3831,Z1198⟩,⟨(R u29 Z1431 29),(R u124 Z2687 124),Z4069,(R u29 Z1431 29)⟩⟩,⟨⟨Z474,Z1852,(R u62 (R Z3181 u61 61) 62),Z474⟩,⟨(R (R Z919 u3 3) u17 17),Z2250,Z3620,(R (R Z919 u3 3) u17 17)⟩,⟨(R (R Z1318 u89 89) u122 122),(R (R Z2565 u18 18) u34 34),Z3879,(R (R Z1318 u89 89) u122 122)⟩,⟨(R u29 Z1535 29),Z2792,Z4109,(R u29 Z1535 29)⟩⟩,⟨⟨(R (R Z551 u4 4) u10 10),(R u71 Z2003 71),Z3331,(R (R Z551 u4 4) u10 10)⟩,⟨(R Z976 u4 4),(R u45 Z2289 45),Z3719,(R Z976 u4 4)⟩,⟨(R (R Z1370 u89 89) u123 123),Z2619,Z4017,(R (R Z1370 u89 89) u123 123)⟩,⟨Z1613,Z2871,Z1613,Z1613⟩⟩,⟨⟨(R u70 Z676 70),(R (R Z2141 u10 10) u34 34),Z3437,(R u70 Z676 70)⟩,⟨(R u70 Z1103 70),(R u45 Z2393 45),Z3778,(R u70 Z1103 70)⟩,⟨Z1402,Z2657,Z4041,Z1402⟩,⟨(R Z1741 u66 66),(R Z2911 u128 128),(R Z1741 u66 66),(R Z1741 u66 66)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z1772 u3 3) u33 33),(R u57 Z2920 57),(R u65 Z32 65)⟩,⟨(R u71 Z720 71),(R (R Z2166 u105 105) u122 122),Z3508,(R u71 Z720 71)⟩,⟨(R u7 Z1129 7),(R u127 Z2416 127),Z3787,(R u7 Z1129 7)⟩,⟨(R u124 Z1410 124),Z2674,Z4051,(R u124 Z1410 124)⟩⟩,⟨⟨(R u65 Z396 65),Z1827,(R (R Z3024 u60 60) u63 63),(R u65 Z396 65)⟩,⟨Z873,Z2223,Z3577,Z873⟩,⟨(R u57 Z1220 57),(R Z2482 u128 128),Z3840,(R u57 Z1220 57)⟩,⟨(R (R u29 Z1451 29) u61 61),Z2696,Z4091,(R (R u29 Z1451 29) u61 61)⟩⟩,⟨⟨Z512,(R u70 Z1949 70),(R u127 (R u125 Z3252 125) 127),Z512⟩,⟨Z937,(R u124 Z2257 124),Z3656,Z937⟩,⟨Z1332,(R (R Z2588 u113 113) u122 122),(R u2 Z3909 2),Z1332⟩,⟨(R u127 Z1570 127),(R u127 Z2837 127),Z4119,(R u127 Z1570 127)⟩⟩,⟨⟨Z557,Z2045,Z3341,Z557⟩,⟨Z984,Z2329,Z3735,Z984⟩,⟨Z1375,(R (R Z2641 u113 113) u123 123),Z4024,Z1375⟩,⟨Z1634,Z2884,Z1634,Z1634⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z1780,(R u57 Z2927 57),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R u71 Z732 71),Z2191,Z3514,(R u71 Z732 71)⟩,⟨(R u71 Z1155 71),(R Z2430 u109 109),Z3801,(R u71 Z1155 71)⟩,⟨(R u124 Z1416 124),(R u124 Z2678 124),Z4056,(R u124 Z1416 124)⟩⟩,⟨⟨Z457,Z1835,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),Z457⟩,⟨Z889,Z2228,Z3591,Z889⟩,⟨(R (R Z1290 u10 10) u18 18),(R u57 Z2490 57),Z3861,(R (R Z1290 u10 10) u18 18)⟩,⟨(R u62 (R u29 Z1488 29) 62),(R (R u53 Z2722 53) u61 61),Z4096,(R u62 (R u29 Z1488 29) 62)⟩⟩,⟨⟨(R Z521 u67 67),(R u7 Z1965 7),(R u62 Z3279 62),(R Z521 u67 67)⟩,⟨(R Z947 u67 67),(R u124 Z2265 124),Z3708,(R Z947 u67 67)⟩,⟨Z1344,Z2598,(R u2 Z3919 2),Z1344⟩,⟨Z1587,(R u127 Z2841 127),Z4128,Z1587⟩⟩,⟨⟨Z578,(R u57 Z2067 57),Z3425,Z578⟩,⟨Z1003,(R u62 Z2341 62),Z3760,Z1003⟩,⟨Z1380,(R (R Z2646 u113 113) u123 123),Z4032,Z1380⟩,⟨(R Z1639 u128 128),Z2892,(R Z1639 u128 128),(R Z1639 u128 128)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1789,(R u62 (R u57 Z2952 57) 62),(R u70 Z279 70)⟩,⟨Z772,Z2201,Z3564,Z772⟩,⟨Z1181,Z2458,Z3828,Z1181⟩,⟨(R u124 Z1421 124),(R u124 Z2682 124),Z4065,(R u124 Z1421 124)⟩⟩,⟨⟨(R Z468 u66 66),Z1849,(R u62 Z3176 62),(R Z468 u66 66)⟩,⟨Z898,Z2236,Z3617,Z898⟩,⟨(R (R Z1294 u10 10) u18 18),(R Z2562 u34 34),Z3876,(R (R Z1294 u10 10) u18 18)⟩,⟨(R (R Z1529 u93 93) u126 126),(R u62 (R u53 Z2758 53) 62),Z4105,(R (R Z1529 u93 93) u126 126)⟩⟩,⟨⟨Z533,(R u71 Z1993 71),Z3322,Z533⟩,⟨(R (R Z972 u4 4) u18 18),Z2271,Z3715,(R (R Z972 u4 4) u18 18)⟩,⟨Z1353,Z2615,(R u2 Z3931 2),Z1353⟩,⟨Z1609,Z2859,Z4147,Z1609⟩⟩,⟨⟨(R u70 Z670 70),(R Z2138 u34 34),Z3433,(R u70 Z670 70)⟩,⟨(R u70 Z1099 70),Z2382,Z3764,(R u70 Z1099 70)⟩,⟨Z1387,Z2651,Z4037,Z1387⟩,⟨Z1727,Z2908,Z1727,Z1727⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z1820 u34 34),(R u57 Z2956 57),(R u71 Z311 71)⟩,⟨(R Z787 u72 72),(R (R Z2219 u105 105) u123 123),Z3570,(R Z787 u72 72)⟩,⟨Z1207,Z2466,Z3833,Z1207⟩,⟨(R u29 Z1434 29),(R u124 Z2688 124),Z4070,(R u29 Z1434 29)⟩⟩,⟨⟨Z481,(R u53 (R u45 Z1866 45) 53),(R u62 (R Z3182 u61 61) 62),Z481⟩,⟨(R (R Z924 u3 3) u17 17),Z2251,Z3645,(R (R Z924 u3 3) u17 17)⟩,⟨(R (R Z1319 u89 89) u122 122),(R (R Z2566 u18 18) u34 34),Z3881,(R (R Z1319 u89 89) u122 122)⟩,⟨Z1565,(R (R Z2803 u117 117) u126 126),Z4113,Z1565⟩⟩,⟨⟨(R Z552 u4 4),(R u71 Z2004 71),Z3333,(R Z552 u4 4)⟩,⟨(R (R Z977 u4 4) u18 18),(R u45 Z2291 45),Z3721,(R (R Z977 u4 4) u18 18)⟩,⟨(R (R Z1371 u89 89) u123 123),Z2626,Z4019,(R (R Z1371 u89 89) u123 123)⟩,⟨Z1618,Z2874,Z1618,Z1618⟩⟩,⟨⟨(R u70 Z677 70),(R (R Z2142 u10 10) u34 34),Z3439,(R u70 Z677 70)⟩,⟨Z1105,(R u45 Z2395 45),Z3780,Z1105⟩,⟨Z1404,Z2659,Z4042,Z1404⟩,⟨(R Z1742 u66 66),(R u57 Z2914 57),(R Z1742 u66 66),(R Z1742 u66 66)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z1775,(R u57 Z2921 57),(R u65 Z33 65)⟩,⟨(R u71 Z721 71),(R (R Z2167 u105 105) u122 122),Z3509,(R u71 Z721 71)⟩,⟨(R u71 Z1142 71),(R u127 Z2418 127),Z3789,(R u71 Z1142 71)⟩,⟨(R u124 Z1411 124),(R u124 Z2675 124),Z4052,(R u124 Z1411 124)⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1828,(R u124 Z3098 124),(R (R Z417 u89 89) u105 105)⟩,⟨Z875,Z2224,Z3578,Z875⟩,⟨(R u57 (R u29 Z1223 29) 57),(R Z2484 u128 128),Z3841,(R u57 (R u29 Z1223 29) 57)⟩,⟨Z1481,(R u53 Z2707 53),Z4092,Z1481⟩⟩,⟨⟨Z513,(R u70 Z1950 70),(R u127 (R u125 Z3253 125) 127),Z513⟩,⟨Z939,(R u124 Z2259 124),Z3658,Z939⟩,⟨Z1334,(R (R Z2589 u113 113) u122 122),(R u2 Z3913 2),Z1334⟩,⟨(R u127 Z1578 127),Z2838,Z4124,(R u127 Z1578 127)⟩⟩,⟨⟨Z559,(R Z2059 u72 72),Z3382,Z559⟩,⟨Z986,(R u45 Z2330 45),Z3737,Z986⟩,⟨Z1376,(R (R Z2642 u113 113) u123 123),Z4025,Z1376⟩,⟨(R Z1635 u128 128),Z2885,(R Z1635 u128 128),(R Z1635 u128 128)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z1783,(R u57 Z2928 57),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z739,Z2193,Z3515,Z739⟩,⟨(R u71 Z1156 71),Z2435,Z3803,(R u71 Z1156 71)⟩,⟨(R u124 Z1417 124),Z2679,Z4057,(R u124 Z1417 124)⟩⟩,⟨⟨Z460,Z1836,(R u124 (R (R Z3102 u122 122) u123 123) 124),Z460⟩,⟨(R Z892 u66 66),Z2230,Z3614,(R Z892 u66 66)⟩,⟨(R Z1291 u18 18),(R u57 (R u53 Z2493 53) 57),Z3873,(R Z1291 u18 18)⟩,⟨(R u62 Z1494 62),Z2753,Z4098,(R u62 Z1494 62)⟩⟩,⟨⟨(R Z522 u67 67),(R u7 Z1974 7),(R u62 Z3280 62),(R Z522 u67 67)⟩,⟨(R Z950 u67 67),(R u124 Z2266 124),Z3710,(R Z950 u67 67)⟩,⟨Z1345,Z2603,(R u2 Z3923 2),Z1345⟩,⟨Z1595,(R u127 Z2849 127),Z4140,Z1595⟩⟩,⟨⟨Z579,(R u57 (R u45 Z2070 45) 57),Z3427,Z579⟩,⟨Z1004,Z2366,Z3761,Z1004⟩,⟨Z1381,Z2647,Z4033,Z1381⟩,⟨(R u65 Z1670 65),Z2895,(R u65 Z1670 65),(R u65 Z1670 65)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R Z1794 u67 67),(R u62 (R u57 Z2953 57) 62),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z775,Z2203,Z3566,Z775⟩,⟨(R (R Z1186 u8 8) u22 22),Z2460,Z3829,(R (R Z1186 u8 8) u22 22)⟩,⟨Z1422,Z2683,Z4066,Z1422⟩⟩,⟨⟨(R Z469 u66 66),Z1850,(R u62 (R Z3179 u61 61) 62),(R Z469 u66 66)⟩,⟨Z903,Z2238,Z3618,Z903⟩,⟨(R (R Z1295 u10 10) u18 18),(R Z2563 u18 18),Z3877,(R (R Z1295 u10 10) u18 18)⟩,⟨(R (R Z1530 u93 93) u126 126),(R u62 Z2764 62),Z4106,(R (R Z1530 u93 93) u126 126)⟩⟩,⟨⟨Z534,(R u71 Z1994 71),Z3324,Z534⟩,⟨(R (R Z974 u4 4) u18 18),(R u45 Z2278 45),Z3716,(R (R Z974 u4 4) u18 18)⟩,⟨Z1354,Z2616,Z4015,Z1354⟩,⟨Z1610,Z2862,Z4149,Z1610⟩⟩,⟨⟨(R u70 Z673 70),(R (R Z2139 u10 10) u34 34),Z3434,(R u70 Z673 70)⟩,⟨(R u70 Z1100 70),(R u45 Z2383 45),Z3775,(R u70 Z1100 70)⟩,⟨Z1389,Z2653,Z4038,Z1389⟩,⟨Z1733,(R Z2909 u128 128),Z1733,Z1733⟩⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R Z1823 u4 4) u34 34),(R u57 Z3013 57),(R u71 Z312 71)⟩,⟨(R Z789 u72 72),(R (R Z2220 u105 105) u123 123),Z3572,(R Z789 u72 72)⟩,⟨(R Z1210 u72 72),Z2468,Z3835,(R Z1210 u72 72)⟩,⟨(R u29 Z1436 29),(R u124 Z2690 124),Z4071,(R u29 Z1436 29)⟩⟩,⟨⟨Z484,(R u70 Z1944 70),(R u62 (R Z3183 u61 61) 62),Z484⟩,⟨Z931,(R u124 Z2252 124),Z3652,Z931⟩,⟨Z1322,(R (R Z2567 u18 18) u34 34),(R u2 Z3903 2),Z1322⟩,⟨Z1566,Z2806,Z4115,Z1566⟩⟩,⟨⟨(R (R Z553 u4 4) u10 10),Z2011,Z3335,(R (R Z553 u4 4) u10 10)⟩,⟨Z979,(R u45 Z2294 45),Z3722,Z979⟩,⟨(R (R Z1372 u89 89) u123 123),Z2627,Z4020,(R (R Z1372 u89 89) u123 123)⟩,⟨Z1619,Z2875,Z1619,Z1619⟩⟩,⟨⟨(R u70 Z679 70),(R (R Z2143 u10 10) u34 34),Z3469,(R u70 Z679 70)⟩,⟨(R u7 Z1113 7),Z2413,Z3782,(R u7 Z1113 7)⟩,⟨(R u124 Z1405 124),Z2660,Z4044,(R u124 Z1405 124)⟩,⟨Z1746,(R u57 Z2916 57),Z1746,Z1746⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1777,(R u57 Z2922 57),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u71 Z729 71),Z2170,Z3510,(R u71 Z729 71)⟩,⟨(R u71 Z1146 71),(R u127 Z2425 127),Z3791,(R u71 Z1146 71)⟩,⟨(R u124 Z1414 124),Z2676,Z4053,(R u124 Z1414 124)⟩⟩,⟨⟨Z451,Z1830,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),Z451⟩,⟨Z880,Z2225,Z3579,Z880⟩,⟨(R u57 (R u29 Z1229 29) 57),(R Z2485 u128 128),Z3854,(R u57 (R u29 Z1229 29) 57)⟩,⟨(R u29 Z1482 29),(R u53 Z2712 53),Z4094,(R u29 Z1482 29)⟩⟩,⟨⟨Z516,(R u70 Z1951 70),(R (R u127 (R Z3262 u123 123) 127) u128 128),Z516⟩,⟨Z942,(R u124 Z2261 124),Z3660,Z942⟩,⟨Z1336,(R (R Z2591 u113 113) u122 122),(R u2 Z3915 2),Z1336⟩,⟨(R u127 Z1579 127),Z2839,Z4125,(R u127 Z1579 127)⟩⟩,⟨⟨Z568,(R Z2060 u72 72),Z3385,Z568⟩,⟨Z1001,(R u62 (R u45 Z2332 45) 62),Z3758,Z1001⟩,⟨Z1377,(R (R Z2644 u113 113) u123 123),Z4026,Z1377⟩,⟨(R Z1636 u128 128),Z2886,(R Z1636 u128 128),(R Z1636 u128 128)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1784,(R (R u57 Z2929 57) u61 61),(R u70 Z277 70)⟩,⟨Z758,Z2194,Z3545,Z758⟩,⟨Z1163,Z2439,Z3826,Z1163⟩,⟨(R u124 Z1419 124),Z2680,Z4059,(R u124 Z1419 124)⟩⟩,⟨⟨Z463,Z1839,(R (R u124 (R Z3103 u123 123) 124) u128 128),Z463⟩,⟨(R Z894 u66 66),Z2232,Z3615,(R Z894 u66 66)⟩,⟨(R Z1292 u10 10),(R u57 (R u53 Z2499 53) 57),Z3874,(R Z1292 u10 10)⟩,⟨Z1518,(R u53 Z2754 53),Z4102,Z1518⟩⟩,⟨⟨(R Z526 u67 67),(R u7 Z1976 7),Z3284,(R Z526 u67 67)⟩,⟨Z951,(R u124 Z2268 124),Z3712,Z951⟩,⟨Z1346,Z2604,(R u2 Z3925 2),Z1346⟩,⟨Z1601,(R u127 Z2850 127),Z4141,Z1601⟩⟩,⟨⟨(R u45 (R u29 Z596 29) 45),(R u57 (R u45 Z2076 45) 57),Z3428,(R u45 (R u29 Z596 29) 45)⟩,⟨(R u70 Z1095 70),Z2368,Z3762,(R u70 Z1095 70)⟩,⟨Z1383,Z2648,Z4035,Z1383⟩,⟨(R (R Z1687 u105 105) u113 113),(R Z2906 u128 128),(R (R Z1687 u105 105) u113 113),(R (R Z1687 u105 105) u113 113)⟩⟩⟩,⟨⟨⟨(R u7 Z297 7),(R Z1795 u67 67),(R u57 Z2954 57),(R u7 Z297 7)⟩,⟨Z781,Z2214,Z3568,Z781⟩,⟨(R (R Z1187 u8 8) u22 22),Z2461,Z3830,(R (R Z1187 u8 8) u22 22)⟩,⟨(R u29 Z1430 29),(R u124 Z2684 124),Z4067,(R u29 Z1430 29)⟩⟩,⟨⟨(R Z472 u66 66),Z1851,(R u62 (R Z3180 u61 61) 62),(R Z472 u66 66)⟩,⟨Z907,Z2241,Z3619,Z907⟩,⟨(R (R Z1317 u89 89) u122 122),(R (R Z2564 u18 18) u34 34),Z3878,(R (R Z1317 u89 89) u122 122)⟩,⟨Z1534,Z2791,Z4107,Z1534⟩⟩,⟨⟨Z537,(R u71 Z2002 71),Z3326,Z537⟩,⟨(R (R Z975 u4 4) u18 18),(R u45 Z2281 45),Z3718,(R (R Z975 u4 4) u18 18)⟩,⟨Z1365,Z2618,Z4016,Z1365⟩,⟨Z1612,Z2865,Z4154,Z1612⟩⟩,⟨⟨(R u70 Z674 70),(R Z2140 u10 10),Z3436,(R u70 Z674 70)⟩,⟨(R u70 Z1102 70),(R u45 Z2384 45),Z3776,(R u70 Z1102 70)⟩,⟨Z1392,Z2654,Z4040,Z1392⟩,⟨Z1736,(R Z2910 u128 128),Z1736,Z1736⟩⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z1824 u4 4),(R u57 Z3014 57),(R u71 Z313 71)⟩,⟨(R u65 Z821 65),(R Z2221 u123 123),Z3574,(R u65 Z821 65)⟩,⟨(R Z1212 u72 72),Z2470,Z3837,(R Z1212 u72 72)⟩,⟨(R u29 Z1445 29),(R u124 Z2691 124),Z4073,(R u29 Z1445 29)⟩⟩,⟨⟨(R (R Z500 u3 3) u9 9),(R u70 Z1946 70),(R u62 Z3184 62),(R (R Z500 u3 3) u9 9)⟩,⟨Z933,Z2253,Z3653,Z933⟩,⟨Z1328,Z2579,(R u2 Z3905 2),Z1328⟩,⟨(R u127 Z1567 127),(R u53 Z2807 53),Z4116,(R u127 Z1567 127)⟩⟩,⟨⟨Z554,Z2028,Z3337,Z554⟩,⟨Z981,(R (R u45 Z2297 45) u61 61),Z3724,Z981⟩,⟨(R Z1373 u123 123),Z2630,Z4021,(R Z1373 u123 123)⟩,⟨Z1625,Z2880,Z1625,Z1625⟩⟩,⟨⟨(R u7 Z697 7),Z2158,Z3501,(R u7 Z697 7)⟩,⟨(R u7 Z1122 7),(R u127 Z2414 127),Z3784,(R u7 Z1122 7)⟩,⟨Z1406,Z2663,Z4048,Z1406⟩,⟨Z1754,(R u57 Z2917 57),Z1754,Z1754⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1835083 ok1835083)
