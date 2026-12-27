import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s2223197 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1515577) (lf 1810593) (lf 17046741118)) (node (lf 117110136316053) (lf 69823350956091) (lf 1941613) (lf 131953878499386)) (node (lf 14966579355) (lf 8560262142083443769480) (lf 136904768684216) (lf 14966579355)) (node (lf 129204361715875) (lf 122060220711062) (lf 3391803) (lf 129204361715875))) (node (node (lf 188423) (lf 136901614297257) (lf 1071984270166999238) (lf 16643981329)) (node (lf 118209782210711) (lf 140200551833759) (lf 1080994218401956012) (lf 131954818023496)) (node (lf 1351717) (lf 5436448843) (lf 2089213) (lf 1351717)) (node (lf 15906218149) (lf 16711885013) (lf 3473751) (lf 15906218149))) (node (node (lf 1417373) (lf 103916399583387) (lf 62129454227497) (lf 105564391079976)) (node (lf 50029859659795) (lf 15235326147) (lf 9372026984762366017742) (lf 15435874404)) (node (lf 127004935774371) (lf 7449862223) (lf 3219847) (lf 127004935774371)) (node (lf 62126769446957) (lf 999920078253801626) (lf 3457393) (lf 62126769446957))) (node (node (lf 1187977) (lf 103916399665309) (lf 1117024664621465768) (lf 102266795671606)) (node (lf 10805813403) (lf 98530627489893313900199942) (lf 991333) (lf 139654083887216)) (node (lf 6789194545579406164104) (lf 120960776315076) (lf 3227925) (lf 6789194545579406164104)) (node (lf 103915996881045) (lf 69825364451407) (lf 3408255) (lf 103915996881045)))) (node (node (node (lf 1204359) (lf 66524816023607) (lf 15772475619) (lf 14362402902)) (node (lf 1237015) (lf 69823216705591) (lf 68726792478821) (lf 109964048269376)) (node (lf 1318945) (lf 58829979607107) (lf 16980353213) (lf 1318945)) (node (lf 1053937981860438178) (lf 48934106505241) (lf 3375425) (lf 1053937981860438178))) (node (node (lf 1237127) (lf 136901614280873) (lf 1908841) (lf 92369177608216)) (node (lf 7896026205551422750854) (lf 35738356162593) (lf 69826572574827) (lf 136353669906516)) (node (lf 99517413531813) (lf 14832738507) (lf 17114800321) (lf 99517413531813)) (node (lf 3154468903) (lf 136903762026649) (lf 3490139) (lf 3154468903))) (node (node (lf 253969) (lf 855787295844221082) (lf 66528037642313) (lf 126455112319016)) (node (lf 102814874558611) (lf 1017924579749298371) (lf 1974385) (lf 16912449636)) (node (lf 127005338427555) (lf 14966972615) (lf 3482023) (lf 127005338427555)) (node (lf 12282405043) (lf 14832853205) (lf 3408249) (lf 12282405043))) (node (node (lf 1204243) (lf 106115557138605) (lf 1925227) (lf 12214632502)) (node (lf 10805813397) (lf 127008023060679) (lf 1024085) (lf 10805813397)) (node (lf 1400875) (lf 990910679573102740) (lf 3522847) (lf 1400875)) (node (lf 846776247694688404) (lf 17114587355) (lf 3539327) (lf 846776247694688404)))) (node (node (node (lf 1597587) (lf 66524816023593) (lf 15772442787) (lf 16643981319)) (node (lf 47830836387863) (lf 106115691405495) (lf 132507057873101) (lf 126456722931776)) (node (lf 7084274890716363292816) (lf 120410282221763) (lf 210015244632126) (lf 7084274890716363292816)) (node (lf 4094009387) (lf 119311441764553) (lf 3162439) (lf 4094009387))) (node (node (lf 40134926082057) (lf 9150449853405433495704) (lf 57731273498665) (lf 117657945423896)) (node (lf 7969714099905612644488) (lf 106115691389105) (lf 69826438324327) (lf 128657222615126)) (node (lf 56627600613411) (lf 15906480325) (lf 16980517057) (lf 56627600613411)) (node (lf 12819226795) (lf 52232909840411) (lf 3424615) (lf 12819226795))) (node (node (lf 1302663) (lf 1548349) (lf 136904835915977) (lf 138549740404776)) (node (lf 120409073868947) (lf 918844288368394372) (lf 13577312605488242360368) (lf 136354877866086)) (node (lf 8486285992611741450374) (lf 12396576851988690042896) (lf 3244301) (lf 8486285992611741450374)) (node (lf 12550856883) (lf 121510733455517) (lf 3539321) (lf 12550856883))) (node (node (lf 10403111059) (lf 139100905971869) (lf 130307900334251) (lf 136351656640566)) (node (lf 14832607389) (lf 8486430125394151096454) (lf 696373) (lf 14832607389)) (node (lf 10994520702001000833058) (lf 1540279456911376406) (lf 3326251) (lf 10994520702001000833058)) (node (lf 1396149973103861782) (lf 122610245099727) (lf 14362386518) (lf 1396149973103861782)))) (node (node (node (lf 1122437) (lf 101717107974313) (lf 1612349146718330918) (lf 17046757502)) (node (lf 100615582834835) (lf 105015911309471) (lf 139104396091597) (lf 138551351017536)) (node (lf 11476967587) (lf 129207314768067) (lf 17114587327) (lf 11476967587)) (node (lf 15906218155) (lf 16711885015) (lf 3342667) (lf 15906218155))) (node (node (lf 237585) (lf 1414164371814563866) (lf 66527500755017) (lf 136349643374616)) (node (lf 1269787) (lf 1597507) (lf 131407411994831) (lf 139652339056726)) (node (lf 56628540203047) (lf 5436465227) (lf 2040001) (lf 56628540203047)) (node (lf 16040583343) (lf 122610379350219) (lf 3457387) (lf 16040583343))) (node (node (lf 1695903) (lf 106115557187765) (lf 136905372803241) (lf 12080414772)) (node (lf 981886983818403986) (lf 1630279) (lf 16175145137) (lf 136355146301546)) (node (lf 89464347826477860678582280) (lf 8855378520966094717072) (lf 3244303) (lf 89464347826477860678582280)) (node (lf 12550824083) (lf 139103053717709) (lf 3391869) (lf 12550824083))) (node (node (lf 83418980840616371656237060) (lf 9298023808194401632412) (lf 1071986469458690218) (lf 117660227125306)) (node (lf 10805829787) (lf 128107132035269) (lf 1693419987324829752) (lf 10805829787)) (node (lf 102815948431523) (lf 122060287959238) (lf 3473719) (lf 102815948431523)) (node (lf 855785096552530086) (lf 1827037) (lf 16643981317) (lf 855785096552530086))))) (node (node (node (node (lf 1204357) (lf 31339772813337) (lf 1777873) (lf 12080701492)) (node (lf 117110136348821) (lf 69823350956087) (lf 62129722712165) (lf 136351925076026)) (node (lf 12819095703) (lf 1663051) (lf 2072701) (lf 12819095703)) (node (lf 129205167055019) (lf 1777753) (lf 3440955) (lf 129205167055019))) (node (node (lf 319495) (lf 136901614297241) (lf 1071984270166999206) (lf 16644186232)) (node (lf 6715326495144419672198) (lf 9371810785588751483038) (lf 1135039063399170220) (lf 136352864600136)) (node (lf 95119098552483) (lf 6241755211) (lf 17114833089) (lf 95119098552483)) (node (lf 15906349229) (lf 14564368537) (lf 3490135) (lf 15906349229))) (node (node (lf 1679517) (lf 105015911276699) (lf 66527500738633) (lf 109962437656616)) (node (lf 50031738740763) (lf 13624729795) (lf 9372026984762366017710) (lf 15704342628)) (node (lf 100617059377319) (lf 14966989007) (lf 3227907) (lf 100617059377319)) (node (lf 62126769446953) (lf 120960977551514) (lf 3482023) (lf 62126769446953))) (node (node (lf 1319057) (lf 139100906021045) (lf 1080992019110232232) (lf 105565330604086)) (node (lf 10537361557) (lf 118210990497987) (lf 991317) (lf 138555109113976)) (node (lf 8560081976655523119240) (lf 120960776315028) (lf 3162391) (lf 8560081976655523119240)) (node (lf 846777897163571364) (lf 69825364451359) (lf 3441023) (lf 846777897163571364)))) (node (node (node (lf 1335431) (lf 31339772715033) (lf 15504007363) (lf 819207)) (node (lf 30238247673875) (lf 69823216705583) (lf 68727060930661) (lf 117660629778496)) (node (lf 35736342749209) (lf 12175256455500821782594) (lf 139104060407996) (lf 35736342749209)) (node (lf 1053944579064430763) (lf 66526426882073) (lf 3440961) (lf 1053944579064430763))) (node (node (lf 1368199) (lf 136901614280857) (lf 62129454243941) (lf 100065759117336)) (node (lf 1253401) (lf 11806208975238779568176) (lf 69826572574823) (lf 138552693194836)) (node (lf 774711505958748292) (lf 15906480331) (lf 2072825) (lf 774711505958748292)) (node (lf 11879702699) (lf 136903761928345) (lf 3318163) (lf 11879702699))) (node (node (lf 385041) (lf 855787295844155546) (lf 66528037642281) (lf 128654135607336)) (node (lf 120409073885339) (lf 117111478853827) (lf 13577312605488510992464) (lf 17046683748)) (node (lf 127005875298467) (lf 16040714439) (lf 3547567) (lf 127005875298467)) (node (lf 12550840499) (lf 16980353243) (lf 3424633) (lf 12550840499))) (node (node (lf 1234000593027235859) (lf 106115557138589) (lf 1630363545496281162) (lf 126456051843126)) (node (lf 14832378013) (lf 118211393151171) (lf 1024053) (lf 14832378013)) (node (lf 58827831877675) (lf 1761367) (lf 3309863) (lf 58827831877675)) (node (lf 846777897163456660) (lf 14967070879) (lf 12080685108) (lf 846777897163456660)))) (node (node (node (lf 1597603) (lf 66524816023577) (lf 1053968771877191842) (lf 16644104312)) (node (lf 47832447000599) (lf 106115691405487) (lf 132507057873069) (lf 128655746220096)) (node (lf 1335331) (lf 129207314784459) (lf 210015244501054) (lf 1335331)) (node (lf 11879686315) (lf 136903762043093) (lf 3211591) (lf 11879686315))) (node (node (lf 6198790635083801870468) (lf 1531963) (lf 66528037642343) (lf 10201366552)) (node (lf 7969822186296669536392) (lf 106115691323553) (lf 69826438291535) (lf 131955757547606)) (node (lf 56628003282983) (lf 15906611405) (lf 2072769) (lf 56628003282983)) (node (lf 16040452267) (lf 1558297154291458122) (lf 3457383) (lf 16040452267))) (node (node (lf 1433735) (lf 35738222026797) (lf 136904835915945) (lf 139649252048936)) (node (lf 837756402579759250) (lf 954873085387358340) (lf 16175194349) (lf 138553901154406)) (node (lf 8486322024707362447494) (lf 14027448521) (lf 3326221) (lf 8486322024707362447494)) (node (lf 12282388643) (lf 14832804045) (lf 3187075) (lf 12282388643))) (node (node (lf 12013756563) (lf 7084401006900703232156) (lf 131407411962027) (lf 138550679928886)) (node (lf 8117414157133615939732) (lf 1646665) (lf 2039929) (lf 8117414157133615939732)) (node (lf 96218878664867) (lf 12617996333166656798742) (lf 3359031) (lf 96218878664867)) (node (lf 1396146674501730326) (lf 122610245099679) (lf 819205) (lf 1396146674501730326)))) (node (node (node (lf 1220741) (lf 101717107974297) (lf 1612345848116068390) (lf 14228267092)) (node (lf 118207768879251) (lf 140200551866551) (lf 139104396091565) (lf 139650862661696)) (node (lf 15235063971) (lf 981897982156300482) (lf 140203773386943) (lf 15235063971)) (node (lf 12685025453) (lf 136903762043081) (lf 3178833) (lf 12685025453))) (node (node (lf 368657) (lf 105016045559979) (lf 57731273269289) (lf 138548666662936)) (node (lf 32437673631771) (lf 5033746499) (lf 131407411994799) (lf 14630551642)) (node (lf 88858040197222780681601030) (lf 5302214727) (lf 3162371) (lf 88858040197222780681601030)) (node (lf 8781505959783715651750) (lf 122610245001371) (lf 3375473) (lf 8781505959783715651750))) (node (node (lf 1695919) (lf 106115557187757) (lf 132506789159081) (lf 136351522422836)) (node (lf 981886983952621714) (lf 56630687899719) (lf 1859763) (lf 138554169589866)) (node (lf 89464347826477860678565896) (lf 1744981) (lf 3293455) (lf 89464347826477860678565896)) (node (lf 1482805) (lf 139103053717661) (lf 3416479) (lf 1482805))) (node (node (lf 117108525670547) (lf 9298023808193998979228) (lf 1071986469458493610) (lf 12483067962)) (node (lf 10805829783) (lf 128107668906181) (lf 16712016089) (lf 10805829783)) (node (lf 129204227498147) (lf 122060287959190) (lf 3506487) (lf 129204227498147)) (node (lf 855785096552530070) (lf 1827033) (lf 16644087928) (lf 855785096552530070))))) (node (node (node (node (lf 1335429) (lf 35737953558569) (lf 1777825) (lf 13422878792)) (node (lf 6641530511650192507012) (lf 69823350956079) (lf 68727060930667) (lf 138550948364346)) (node (lf 14966579351) (lf 58829979623499) (lf 1711436585126035516) (lf 14966579351)) (node (lf 129205167022243) (lf 48934106603545) (lf 3522875) (lf 129205167022243))) (node (node (lf 581639) (lf 136902151184565) (lf 1044962122311188646) (lf 16912449553)) (node (lf 7895918115861830975622) (lf 9371810785588483047582) (lf 1957999) (lf 138551887888456)) (node (lf 99517145063587) (lf 7315529805) (lf 17114800369) (lf 99517145063587)) (node (lf 8707709976289488486564) (lf 136903762026697) (lf 3539287) (lf 8707709976289488486564))) (node (node (lf 1679533) (lf 105015911211163) (lf 66527500738601) (lf 117659019165736)) (node (lf 50031738707987) (lf 15235342531) (lf 9372026984762365821102) (lf 16107044964)) (node (lf 127005875314855) (lf 13893198023) (lf 3350935) (lf 127005875314855)) (node (lf 8855301943827497320592) (lf 122060489179290) (lf 3252619) (lf 8855301943827497320592))) (node (node (lf 1450129) (lf 139100906021037) (lf 1117020816129196200) (lf 117659958689846)) (node (lf 12684861595) (lf 127007083520195) (lf 991285) (lf 139654620758136)) (node (lf 8560118005452542083208) (lf 118761551593620) (lf 3522841) (lf 8560118005452542083208)) (node (lf 846777897163571348) (lf 14967070935) (lf 3473791) (lf 846777897163571348)))) (node (node (node (lf 1597575) (lf 66524279136281) (lf 15504007331) (lf 1106020)) (node (lf 47830433718291) (lf 69823216705567) (lf 62129722662989) (lf 119859653066816)) (node (lf 35736342732825) (lf 12175328513094859710530) (lf 2089087) (lf 35736342732825)) (node (lf 1053944579064422562) (lf 66526426767385) (lf 3522881) (lf 1053944579064422562))) (node (node (lf 1630343) (lf 136901614182553) (lf 66527500755045) (lf 105563317338136)) (node (lf 48932092846103) (lf 11806208975238779568160) (lf 62129856897071) (lf 14362116182)) (node (lf 810740302977712260) (lf 14027432133) (lf 16980582593) (lf 810740302977712260)) (node (lf 11879702695) (lf 1794139) (lf 3514795) (lf 11879702695))) (node (node (lf 647185) (lf 846779546229620890) (lf 62129453998121) (lf 131952670539816)) (node (lf 120407194820755) (lf 117111747289283) (lf 13577312605488510992432) (lf 128658296356966)) (node (lf 127005875364007) (lf 16040845519) (lf 3178765) (lf 127005875364007)) (node (lf 12148170915) (lf 121510733455565) (lf 3449251) (lf 12148170915))) (node (node (lf 10134659219) (lf 139101174472885) (lf 1630363545496281130) (lf 128655075131446)) (node (lf 12684861589) (lf 127008023044291) (lf 827477) (lf 12684861589)) (node (lf 58827831894059) (lf 1540282755513507910) (lf 3424553) (lf 58827831894059)) (node (lf 1499191) (lf 14967038159) (lf 13422862408) (lf 1499191)))) (node (node (node (lf 873787397950718084) (lf 94300641405253634983526424) (lf 1892455) (lf 16912449543)) (node (lf 47830836371475) (lf 106115691405471) (lf 139104127639757) (lf 131954281152576)) (node (lf 2886000675) (lf 120410416439491) (lf 1720444884026638398) (lf 2886000675)) (node (lf 11611234469) (lf 119311441764505) (lf 3162443) (lf 11611234469))) (node (node (lf 7379382255801213173892) (lf 1414164371881812010) (lf 62129454243913) (lf 128653061865496)) (node (lf 7969822190145161576584) (lf 12953559225) (lf 69826438291503) (lf 136353804124246)) (node (lf 56628540153895) (lf 8707854109071898132676) (lf 2040049) (lf 56628540153895)) (node (lf 12819226791) (lf 1558297154291458074) (lf 3539303) (lf 12819226791))) (node (node (lf 1695879) (lf 35738222026781) (lf 128108608430249) (lf 105565196386356)) (node (lf 981871590655615122) (lf 954875284410613892) (lf 16175194345) (lf 139653412798566)) (node (lf 8486322024707295297670) (lf 14027432137) (lf 3162383) (lf 8486322024707295297670)) (node (lf 12282388627) (lf 16980353237) (lf 3219847) (lf 12282388627))) (node (node (lf 801725406134829203) (lf 9298023808194401697964) (lf 129207851638955) (lf 139650191573046)) (node (lf 1302559) (lf 114912455614661) (lf 8121032793) (lf 1302559)) (node (lf 102816082665643) (lf 1540282755446259734) (lf 3408183) (lf 102816082665643)) (node (lf 11437260579666835849238) (lf 140202699612367) (lf 1089636) (lf 11437260579666835849238)))) (node (node (node (lf 1351813) (lf 136901614297269) (lf 128108608643271) (lf 819217)) (node (lf 118209782161559) (lf 140200551866543) (lf 1135039063399416012) (lf 117661166649416)) (node (lf 15235080355) (lf 1053955576194228418) (lf 17114833145) (lf 15235080355)) (node (lf 15906250925) (lf 136903762043033) (lf 3211601) (lf 15906250925))) (node (node (lf 630801) (lf 105016045559963) (lf 66528037642341) (lf 139648178307096)) (node (lf 50029859676187) (lf 13356277955) (lf 140203773485263) (lf 136354072559706)) (node (lf 96218610196643) (lf 6375989323) (lf 3187075) (lf 96218610196643)) (node (lf 62125695688749) (lf 122060556427466) (lf 3408241) (lf 62125695688749))) (node (node (lf 927837191354318982) (lf 106115557187741) (lf 136904835670185) (lf 138550545711156)) (node (lf 1286173) (lf 56630687883331) (lf 1851570) (lf 136355548954736)) (node (lf 128104447385737) (lf 119311307415701) (lf 3326223) (lf 128104447385737)) (node (lf 103915996995733) (lf 1826911) (lf 3359103) (lf 103915996995733))) (node (node (lf 117110136283283) (lf 1564735) (lf 1062978719843958954) (lf 126456320278586)) (node (lf 10671579287) (lf 128106595131529) (lf 16712016057) (lf 10671579287)) (node (lf 129205167038635) (lf 118761685827734) (lf 3522871) (lf 129205167038635)) (node (lf 828762948696850582) (lf 1827025) (lf 16912449541) (lf 828762948696850582))))) (node (node (node (node (lf 1597573) (lf 35737953558553) (lf 999920078052524192) (lf 14228185172)) (node (lf 7822122132367603810436) (lf 69823350956063) (lf 62129722712109) (lf 139650460008506)) (node (lf 14966841503) (lf 58829979639883) (lf 16980484285) (lf 14966841503)) (node (lf 837765199746654370) (lf 66526426882121) (lf 3350935) (lf 837765199746654370))) (node (node (lf 1122439) (lf 101716973658265) (lf 1071983720075411622) (lf 16912621692)) (node (lf 7896026205551489900678) (lf 1581121) (lf 62129856929895) (lf 14227898452)) (node (lf 99517413499043) (lf 13758980293) (lf 2089209) (lf 99517413499043)) (node (lf 3288719399) (lf 119311307448473) (lf 3391835) (lf 3288719399))) (node (node (lf 918828892453732484) (lf 855787295844221098) (lf 57731139051561) (lf 11275108392)) (node (lf 120407194837147) (lf 15235375299) (lf 9372026984762097385646) (lf 16643981412)) (node (lf 100617059360931) (lf 14966972619) (lf 3449251) (lf 100617059360931)) (node (lf 8855301943827497287824) (lf 1810525) (lf 3375481) (lf 8855301943827497287824))) (node (node (lf 1712273) (lf 139100906021021) (lf 1117024664621220008) (lf 119858981978166)) (node (lf 14832345243) (lf 118211393167559) (lf 1024101) (lf 139654889193596)) (node (lf 8560118009301034107016) (lf 120960574849172) (lf 3490079) (lf 8560118009301034107016)) (node (lf 828761849185206420) (lf 14967070927) (lf 3506559) (lf 828761849185206420)))) (node (node (node (lf 1335443) (lf 35737953443865) (lf 15772442819) (lf 15436144742)) (node (lf 30238650343447) (lf 69823216672799) (lf 139104396091627) (lf 12885721152)) (node (lf 10805813401) (lf 120410416455883) (lf 210015244632158) (lf 10805813401)) (node (lf 1417261) (lf 14564384981) (lf 3547567) (lf 1417261))) (node (node (lf 1122313) (lf 7084382990303170461848) (lf 57731273498697) (lf 109961363914776)) (node (lf 84628054252200188107210760) (lf 12953575613) (lf 69826572574767) (lf 126458199326806)) (node (lf 1368103) (lf 14832738501) (lf 2072817) (lf 1368103)) (node (lf 12819243183) (lf 51133398212635) (lf 3359079) (lf 12819243183))) (node (node (lf 9961593105864873607174) (lf 855786745484361882) (lf 136905372803303) (lf 136350717116456)) (node (lf 120409073901723) (lf 117111747322053) (lf 13577312605488510795824) (lf 131956831289446)) (node (lf 6715398561535624495238) (lf 1712209) (lf 3195149) (lf 6715398561535624495238)) (node (lf 12148170899) (lf 139103053766869) (lf 3473785) (lf 12148170899))) (node (node (lf 10403094675) (lf 139100905971885) (lf 131407546245291) (lf 131953610063926)) (node (lf 14832345237) (lf 7896134315035445444742) (lf 827445) (lf 14832345237)) (node (lf 58827831861283) (lf 1540282755513507862) (lf 3457321) (lf 58827831861283)) (node (lf 1396149973103861798) (lf 14967038111) (lf 14228168788) (lf 1396149973103861798)))) (node (node (node (lf 172037) (lf 106115288719541) (lf 1612349146718330950) (lf 16912539772)) (node (lf 84022336846697872777953286) (lf 105015911309487) (lf 139104127639725) (lf 136352327729216)) (node (lf 11208532131) (lf 129207314800843) (lf 1720444884026638398) (lf 11208532131)) (node (lf 12684992683) (lf 14564384969) (lf 3195211) (lf 12684992683))) (node (node (lf 7379454313395251101828) (lf 1414164371881811994) (lf 62129454243881) (lf 131951596797976)) (node (lf 7969822190145161560200) (lf 12953559201) (lf 132507192090831) (lf 138552827412566)) (node (lf 56628540137507) (lf 1695823) (lf 16712081601) (lf 56628540137507)) (node (lf 16040452263) (lf 1558297154224209946) (lf 3391851) (lf 16040452263))) (node (node (lf 1433759) (lf 68723839311931) (lf 136905372803273) (lf 117659824472116)) (node (lf 981886983952629915) (lf 954875284611965060) (lf 16175177961) (lf 131957099724906)) (node (lf 1384489) (lf 132505178579145) (lf 3211535) (lf 1384489)) (node (lf 12550824099) (lf 14832803997) (lf 3375485) (lf 12550824099))) (node (node (lf 1220629) (lf 9298023808194401697948) (lf 1071986469458690250) (lf 105565599039546)) (node (lf 86441664369572614550798358) (lf 128106595147973) (lf 8120901689) (lf 86441664369572614550798358)) (node (lf 129204361732267) (lf 122609976533143) (lf 3424567) (lf 129204361732267)) (node (lf 105015777091735) (lf 140202699579599) (lf 15436128358) (lf 105015777091735)))) (node (node (node (lf 1613957) (lf 101717107875993) (lf 128108608643239) (lf 1187940)) (node (lf 118209782145171) (lf 140200551833775) (lf 1135039063399415980) (lf 13422592072)) (node (lf 8338730055520019054755) (lf 1679437) (lf 17114833137) (lf 8338730055520019054755)) (node (lf 12684992677) (lf 14564368585) (lf 3424599) (lf 12684992677))) (node (node (lf 9887797121271134814212) (lf 103916399648923) (lf 62129454227529) (lf 100066832859176)) (node (lf 50031738724379) (lf 13624713411) (lf 140203773485231) (lf 138553095848026)) (node (lf 100616656707747) (lf 7449731147) (lf 3195139) (lf 100616656707747)) (node (lf 62126769446959) (lf 122060556427418) (lf 3441009) (lf 62126769446959))) (node (node (lf 663569) (lf 103916399665325) (lf 1117024664621465800) (lf 139650057355316)) (node (lf 6241624093) (lf 56630687948871) (lf 1024121) (lf 138554572243056)) (node (lf 128105521225897) (lf 121510330671253) (lf 3424531) (lf 128105521225897)) (node (lf 103916265447573) (lf 69825364451415) (lf 3383707) (lf 103916265447573))) (node (node (lf 117108525703317) (lf 35738356244535) (lf 1071985919098699946) (lf 128655343566906)) (node (lf 12819095707) (lf 7969930299079227113608) (lf 16711884985) (lf 12819095707)) (node (lf 102816082649251) (lf 999917878962077846) (lf 3178809) (lf 102816082649251)) (node (lf 855784546461073558) (lf 1826977) (lf 16912523388) (lf 855784546461073558))))))
set_option maxRecDepth 524288 in
private def p2223197 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x73426e45d3881e137217fc2cb05fd173620584208897110422586c680c3073426e811b03c5006603080188b8b122c31f82070c51122e10782050c551216242848b0d8516b604f81fa8b570afc16685968b1f003c0e7858e8b53010c06945a7805a00ac213459788ee15c4251458f80fa161e0f381e5033e00721dcc31906260ee416883608b0b0e942c0c4510a0115ce13f8205055515c623b819908fd15a613f8205026a07bc2b982aa886710cc391456788561cf200ac5f1002915962f785708ac717fc2b445618bf6159a2afc6010ac915762f68562835717ac2b040658bee157a02ec5f50ab9009e0d58064803300640134033803200ca01ac01900690036006805c8017002c02e40098012017200ac609002915c630380148ad3185c00a45678c2600522b2c6190029158e30280148ac3180c00a455f8c1e00522aec60d0029014e029801480a3014400a402d805a0052015c02b0029015602a8014805300a400a403f8b0e00fa2adc5870ae1013e2d5804e8003171400045538b8a15822a8c5d50b2d150e2e9856280d7173403543598bb6169a1a8c5db0b0103de2c780f685e3163c2c242ef8b1e159209dc5ad02750b862d685a881ef15a407b413b8ace03da035c55f00d5013e2ad804e807f154c01f41378aa200fa000c5430001025e20887128047008c09b407380e61db2010c021012d01e6011813a804b0094170405f80be0d4200bc01700f1064e112855c80cb01940c942d3805a1d0200fc01f0ea5071e01682ee810b00b41784037803e0b4a013c027006d019e03383588037006c04240878036021a088c065038d018e03181108067009c0194035804e00d216bc02d0e1d028e01480a2814b00a405240a78052029a0a9c02b02a5053e015814e815300a405441c580ca07120aac02b02a90546015815085ab007c16a42d1803e0b42095c01f05ad007600e812a825b00740964797864e1e5a13bc01f04ed064e0c981c48f83011413d47bf8bba14422e1c317081212e423b420384061c122dcc5c30b7116de2ed85b68f7b124424980468f7705f412345558aaa013a3dcc19903111d0e3a182468f6f177426647b58e3a1da23d9c195048d1ec6258850e8f5f061412347ad85c60de22efc7ab0d5116be2ef85ae8f571384353449f849e091c0728556893b1274022849e8b23174c2c847a9828a07e23d3c4410ecd1e9614482368f471bd428887a18502198a250c043008212823bfc0930efe0dc22c6c40d0b190dc6049838906e116ce2d985108b6316c42e685e30a211e7e1ed83d9008d0ad615a82af03f11e7608382a28f37081413f81ee89e313c427786a68f330e4c1b1438182060e022aac5d30aa91e5e15f831c8f2b006c07687388e8b17d43a286588f27074426e45b38b6617923c8c47507891bce1c886f28afb163c2be478f88ea093a3c6c07301a51e2e38485a08f130e3427c45c18b8617023c3c1cf09b91e1614085108f0712ac16d87490a1d1e0604982070ed20a0c3bfc57b03e115662ac804e8efb0b6c3bdc36d0b4216ce2e185b3082d17762ee85df8bbe16ea313c081016d186e30d862709ce187a30dc3d50c351de625384168edb1db426e477789c2187a239c473049d151e2d885470bc6143a180c2e908a20e6c1804775826a10623b9c2830e6e1d2a3b8c5e30aef17342bb476f8bc6168e2e685b08af7168c2d6857a8edb003c00884128ed7070c0ac461b8c3613b430f476981260dba3b3c1c309991d9608d84dc8ec712a4287458d829610922a5c54b0b191d8616d875f8962105a3aec4e70c4d1d6e25884188eb30f741de454f812609fc0f8454d8a9e013a29ec54d007d14ee29e853a8eaf05ac0b783b5076602fc0628309060a1bfa2cac5d30b2909de15f832705a909d613b804104e91d5636384c9087e1ba417486a28ea70cbc16a46438ea61d5432184410d3d1d56226843f0c8d1d4e36286a1088e19323a8c26d03c91d3e1ca837c8e9b04fc0fe45d78e3e175a3a5c2830a251d2638e836c8b3f17342cf474584e209bc3a2474785b6105a3a2c499008d15760e5825903c5151602785450ab91d0e26d84788e830af4178473f8966143a393c21d0a011c6639387188adb17342b6473989321ce239ec4ab082d1cee0e8829b04911ce624d80468e6f178c2a3857703dd1cd616783608ae715cc2ef85888b97151c2e5473388ba1c921a0c51306821442398c28303dd1cbe0e582488adf072410e81fa8a9315242b7472d87e20c5c1e2472b859a0d822ecc5db0bb11c9e39385f28e530f241df472789ce14ac2fe472584521402391c4ab09f21444390c5c70e3f177c2ee471b85d21c6a38ec59f0b9a178a38cc7190bf11c6e1c8837c8e3313842f94717839208740fe471587260dea387c34b0e1d1c4e0c2847e8e23120c236470f83720172386c32b0332011a385c5790e13170c2d94137826e04e429fc53f00011c1e06883be8e0b024c0f8470388121372380c2670df5155e23c847f03460cac023454f8aae150601f85410a9d14ee29d80008dff000401f853b0ba6153237ec5df0ae51bee24b8495008d1be618b86f787ea0ef237ac2890a211bce17483788a7f013c29f85d50aad1bc62ab804e8ddf0b0415f84768ddb02041b246eb89c21a3a374c42d0d8e1b4421586dc885b10b436084330d8910b6216843d0d9d) (q (ReplayFast.packedGroup 6 0x18ae22e83a504421402106c20d0c5a0824315420d84260834331418b832e062a3adc4b10a8e1d6a443c12503c5221635b888389ce1ab20c0c1810015220627086ac84bb093407f80d484b7097412d804690ff099c43ec265008d21ee43a865a90f3035402380ff04ca21de0bc824690eb138432c487389ce202627586588c3f187c40448118c3e2042001c61f00051cfe30f873e893f187c24f400b8c3e002a004c61f0011003630f800c8f7b187c3de47458c3e1d123cac61f0f291ce630f87388e1b187c38640338c3e00ca01ac61f0069011e30f80468aaf187c2ab46fb8c3e1bea380c61f0e010f4635f87f70dcd0f3630f83d1079a011a438c08101d60d8a437c213071613e2436c1a103d11c3e30f800d0e1d21ae198833306cd21a637082830d29029e1bb80a68b6712ac21a85b284c3187c1304867833e03c413c4865834606840f548638c3e1bec23c42d78c3e07f421282d7084521861bd85cd80da028a0dbc4db084a17340a7c1b7029d217e1b18367073e0b4242ec61f07a60f5c02346ab89da1aaa42dc5150ede106242cc3cd0785215e141851490ab11f423b81b3030d1e2e23b847b082206c40c3443b89ce19621b9c2db071210ec3c5837285870d14161831a90a70044052484781fa211a074c0e900c5214608380ff077d213e1738378909b1964273865c909705a4236484987320de2423c07101a5211630f80090e7d210e20b843108561932420c14303f109ee076827a907f187c005800d0012158a16bc10305ad20f60db802a907702841bd402b8c3e00aa057c389015d208610388208b5b07542d644c38c3e038c02344c18982016c26140af840a02ba2d5c2c10b5517de1a685f6887710d421d483989621442409c411102520de1c787c88c470d1431147db80e21f6a032c61f0016002400680648ff701c43fd48358c3e0024006800b0b4d00ae005802a9067072404e821b03f920c600880d2905f095c2a4482d8102089c0f3482b82320072414c2630a15209e09f81f8904b004400d47e7839213723eec1c90fb91efe08b801c8eef08142188135083216d42be87308ed712a43df87a68c470b0c042461f8eee187c311475d801e034a018c0310ed506fe0df87e681ef0a1c07b461f8eba187a411c4a90f0920861418704903f0c641de42c5858a021240ec0d104991d76295875c90370b0416a481981a20f0a2b5c2c105a102d61608804815302dc05a806d015101e60408362809f013c2b58078902f098c0e582468f871bbc3e148158bd2152c15547f183fa1fc40fd4813830a11f2408c1cb03c6098612f8261008d203e229872485c30b842f3480d87121df2405c39306c1202619980f1008d1e7e03e808301a90bbe17783be8c37186c3cf47e783821532001c0030fcd1cfe001873e8057000c015449f8006127a029c00300a5014600180508053000c0144055800601522f7c0030bdd00b6001802c8b4f000c2d3479f80061e7a3dec0030f791ce600187388e1b000c38640478006011a2abc0030aad1bee00186fa8e03000c380480781e2039c125480586620b42401c3df0a1d1596001856490030c9c18d47fd833607122b2c3930bdd039607280d286e30dc42b245618ffa15823ffc1e503d208a400e47fd89c2017225dc3550669001620484bb00091fee07e80a48ff30f7c3b141ab835615821b7c3df06dd1fde1ef85128feb0ef41a684768fe706bc0e247f1836a05423f7c26303d11fb61ca83648fd7060c12747e9883a13723bcc1b9054917d625485108b4b03ec054428f88a61402047c28f011e07c22d0c4e70ac5001e0038560835713940d5437189c61582003c4df0ac500160c184788007001c002800306e2158427085f48ae713ec2034549838615ca1b8c003000a001c29583710ac510ee16d8778870b0e143c0437189ce17d2177c34707850aa61c7836283eb08ac0acc08103c902be09a809305b610ec01883710b4216942a482ef0afa056405782a903e91f9e1378271008d1f9606583c28fc709240cb824e8ad3095c2b447e181f2101a0b8c1a9022a05c23efc72f049a06c43dc43b98f9a0f2414683bf07720f0a3eec21d03f11f6e07e80a28e7f002c006802887c30f8439f47d986fa0d2416947d7871a0e2435a47d587be1ab23e9c3d507921afa3e8c43d0c8d1f3e17b82bd05a11f361e48362838f0b0c1a281c68f97166c02f47c987aa0d8a3e3c6910de61a2a389c1d30e2504c609884188f8b0afc3e1c32705a11e861c883608f330e541b1476d879e0d8a3a9c32707851606214850087570eac2c047418502144a39ec799051a0efa391c72307790ede0e983b588221372191c3b506460eda391c10107851c4e0a381f8851b038c037801a85170a3414586f08e1f002c2b046ff89621b42314c69b04fe19d230cc5cb0b05185e36284a90d85184e34984a90d2905ee208817b08f100ae00680090055183e1a3879685e30bc42f4460d87ba022438a460983860aaa303c1350eb5181638e850e8c07152c2f44601851207c22ffc28d05161532062c0c50dfd15a60e1856882ef05dc23d449f830a127a2fdc1b3036e047a2fbc05b068e11fc2b881868bdf00b4014837c814f041405345ed8bde17b22f8c2810512198a2f7c5130bd61e822f6c6770e961982242c4850dae122436245eb8512144a2edc4110bab) (ReplayFast.packedGroup 6 0xcbc1de45658cfe0a04349455f879e007a2aec3c9003d146e1de827500b21e5a20fc41f09b909fe13f868e896312c425584a90d9912c636784b10dad145e11281e4834b06c40d781a486e305f423e434780a60a92101c6b70cba19cc101863a8037072c00d42af82062112133c1cd039e17ba096c219117904ae10d88bc80cb040c07f805103aa01d2003c00707920192069c009107e01ce005889c80cb001c1e586a6803709840f4400781a6001c285826504ce08f43a98046800f146c157885101a60dc4095834700e6006c2148007059600562d0805c800f21441a383dd04fa1f1409683c3094a0d342af8245001a11f42ae80070812019428b85e30b461d1c2b280148a3714641b8412b855e034c039801b037206c4457812b025a136c06883130f8a093417d826106c601ec02384e984ca1bfa1b8c85101a601cc00d881f0e0e0efc029805d00aa08f428584e7107d0abe0698073003609dc2748819077a04ac096851b069a003401b805506e2115c22884c6825b11ec12283c2825706e43778052800f002400340d380e6006c0958851025a034c2858275055e146415140d3825a006c039812b10a209d4069801100120bbc1a682a10eca1e2a069c12d003601cc09588510df20a8c06982cb00aa14e445140d38f8a0f0c0698043008215ac42a46f9825a006c03988510df2227a3c5c7c30f160b4213ac3bd077e1f141508764825b006c039812b037206c40d788bb0dde1f0c189805305f60d8c03e88bf08ba04b429c852b04e922fe1b1807d103721d42fbc6c709de196a095c27709d222ec09583bd0bee0d3440d878b808a1e2a095c27702560f0a45dc1b902ee1e2a41cc76f1071228638388bb07790d1e0048347103120d6262883484eb01f403d8275034a011a37bc6e50db21a8c35a86d110720b6c3b7875e80e7006c42880731132034411e850b11760ef437b8293117d1bde039801b1132034445d83bd047a142c121885111821bdc15280530582137237bc29d0dee2282460c297117f0f9c45048bb8f2e0afc02a407380e6214445d889905421db417d87c507f60ef245dc07310a2226c1d088ba917b07240f342eb871e0baa45bc8b70781228e451883e85d70dec1bc8845013e0bac01648bb913222de1508362915714d444d48a980e20292452c6db09621b4a44fc00d0012227a1b9c8bb0246139c34f86690d861b0435683730c6516a633d84e10d05057e11381e480e7057c13b84e900e61a9c2d482a30a5a13b23a8c1c90ea116a613b84e90dee22a4095c00d001216a416a407384ee0f0c3538057025613b422880730bbf039428544ed8bbe138e27684e30d8d0a8603788aa825700dc09580110b5109e6021804504f1006e00d8851001622dc1508899047a142c45286ff09fa0182452c2a1114a2262150c01b10a20a8400548bb8d4a1b6c36986b70dbe18ec339837381260dca45cc1c30d1d22ce24288b30d910a8615088b7882222ba150c0570542004c007889901a622ac021876505a122d60bf811e8543057c15048b38db6120c36f48b190521a9a303c6470d821b0c33488390ede181a457c1b9036211e2150c01305aa09dc02182a0915b14ac35348a98a320f02150c2a109d3041c07f83c08543003c06983c2853f0a8414f800a8037006c27488a905f6016400782ef11560d8a3b0c1d30ec2020c09380469157038c06948a980b2006c009800f05a2010c06982ee8ecb0bec1b1476184d2085c0f142f785f60bdc1bc44e98036016c02c8013001e0b5413b804301a61d8415184e90a5a1a9a274c01b00b6016413b800f00260b5402180d30ec20a8c27482af0a151d861fa83c08037006c0eb80131152115c16883270dee1d943b042b185621b9a3b0c3bd07e20f7440982ef047a142c0eb844f08ae09f421484fd03c622ac28985e30b4621cc35286b70db61d8436948ab90e61b9a454c2ef114b08f4285889b914a204626f889a8dff21cc08843458dfe1b62187c6c309621b02159c8950dc9006e1f3801a8563139c365412389ce1b1200dc1d70246057c177823d01960914009800f077a0c3c1a282d1008e222417d82fd08ba0d8c3b2801a82231b24054c4ef0cb9006e02d8059034a044415882b30522064c054801a8ef712c43bd415f84ee0f0c11e850b0d4d048e45582ef047a142c065824503ae22b416780471152075c43d8461024606940af881110e522b622f8467081a050408f8125114d22ae1f388ab09d313a445448818d8a138436e46ab91021ad2353c4e90d561b22274c4e709d21a9a455c8ab061e21fc28548ab878208f4285487b881a1372278c4f110f522a644d86e2914f229443ac4e510e9229636384e70dc5228e26f870e9143003444fc83f113b139c02e489b89c21b223f7c1cb0fdd2266177879707850e561ca80788fdb0e54062808106c60cbc30d80030c1304a40f540c581021fb205fc0bf018908461088608909f0e4442748978b961e22449c3fb07f20d822afc8930abd225627086ca911f027c447455f820e0d340dc8009001a157a449c34d020e06e4005484b9096091a3d4c1c904321ea200ac00d0012002c00a489183920864135484183920864420488f881a102c014488d874621741b1437f85ce0dfa135c14503f909a61358269008d222e1df83bd01960c4c023488987260de23ddc2650f75))) (q (ReplayFast.packedGroup 6 0x18a043c06f01c6021a36ac22d0a011976241876a80cf019c32e46a98dbe12ac37346a78d8a12ac365463f8666128a1f4c3e90d9518d624e85f1800a177e1e483a106c116e6036858680bb002402e40b3810208ac1d480b28b4b08742ed81c90c5e13743f8840f00d9168600880a2861f0c3c36545618d82139c36944ad87920ef220cc521113508fe35887050c6907ae0948276827b1ef409e405d8016003402e415d81a21e4411f409b844e02dc0ae81ea8053026c01441a78e1217042568419034e1332298c1690e21066e0cf819b02c10f3643283cc8a3f1b7c34c85a50d09099e3d682668a37139c35b44f1874e01e226bc4d70a1513660d8824889ab074c41344b384be04a40e581e2893f10440eb849e85bf12cc16f8416896f0a6414b819686af0d5c19a44658006142a099c133096a106207cc1951055038607c80e100c511861c7836085c7027c171802c842319bc31f82110cc5116e2dc85e48133026401443f587920f021ddc5130a1e1184255835e809f013c37242658d4a0b6c35b423f83b220720cbc0090e1d04f618b84b708ed048e397824d03620622072c5f10709006e00d81cb032a04f2065c19708f9005609186de800b00141e5800507921a9a002c00500220afc16080150a160f0c39184dd047e039200ac265000a0afc160801501961a9c1d0851a866f0d3426242d589ce1a7a13fc4e70d1d099600282c109ba072c37f40cb800a0afc00880cb11360f0c39185de836709fc33d41ab8a160b3443e40cb800a226c41480cb059a13c2065c005057e0f0c065889b0ac2011a09ec261048d033e289801f0ec61182027c67105061a5a015c68f0e9619a200fc6930e9619b200ac72305aa06cc0064005800a14ac2d040078a161bfa002c13d000e00ac002804f003e0054067401f90260eec00f40cf819e06ac10fc4db07761e3a067c0cf064e21fc453414983ae1eba09ec0150a16229a067c3c3048211f200fc1d7003d013e00280150d52229a002c21f000a033c39f811300560054003842902920f7430783c30e461684132815708b6142c298824109aa136409e800b066e0fc415988750c22188436c86970da21bdc14282870506013c3ad413d827a06ea132c5a10056052430783c30196001400a846504ca142a0a4c02b0e7e075c00a80070291087e00a86ff0a1600ac0038015000a1cfc36a860f0786032c3a9845e82ff12c428740cf819e005428f86fe819f00ac10f80cb019e1cfc0eb8005002a001c22f86d507ea002c0bf82470ea71bfc132c265008e0b3c27846d583ae05260a486d48e7f00ac00a88a10c1e06ae40c81aa8dab0ef41df83270196011a274c66d05061a4a002c02b000e13a42e180050daa075c0c2800b019e093a36ac4e9081200ac00a81ab03b21372354c02b11161586132850a89d300ac44c80d109d2158233fc76309521eda274c40d03ae13720a4c17909d2091a063c1d7081a031c0a4800a8c0f075c029805500a220d22d0c0150dfd15be36f84a90dcd1186434866e86bf1a44141866a803f061412740158056001c0e5801f002a0cbc1af83cd04c21ecc00d43738cd21a3c141860685f3072c26e40158056007c33f882903960e843e6807d05f221ec00a42f9803e19fc1d087cd00fa020c00383c1005620a435487c50b4211841ee82f90ade005441488130a6a0dca354c1cb059e09840238877002919fe01588291135007e00f88b10055194e27086d8818f22d4005402b805614ac06342f985f202922b4c6d30d921b7c32886990ce612ac3bb455d8ad21b9a063c02b0d4e157406384510f8a194a33bc14d03f1194e1d082758dae1f32063c02b0a6a00ac35383a10f9a157406380d38f8a1b5a063c6ff00561a9c1d087cd00fa157416786770ca6031c13a85db00a6034a329c6d711321e5c1a1c0590541019e0338059068622da2b4c6870daa1b84329869b0ad219d233bc527005518be0e4821d117a18a626e811b0b0d180e273867a8b4b12ac3c2455f826a1e6a271c6030f0911861f283bc87ff16943eb838b0d390f061d1807880e301c401443858c521a1a17cc10505f10bee141867685f303f41e042d5862e1fd213bc1c90432078a063c27507d6031c1df4275862e0f9c1de421f877e0f0c1fa8796830322e4323402b9136157c01587230f8a0bec17c83eb0fc20efa015c89b0abe19fc015850b04ea0fec3e686d706261cfa01bc62f112900ae33f821f1136157c0bd800705aa00dc13b818100860bec17e83bd07861b5c230878d108e0f741f383e50a6600ac1ff80b109c61b9435a86a90ce21a5c1c286388e7f000c40d406d80da00a2271c4e30f5519fe44d855f0cfe13b41fd86ce8deb19a42708670836711dc0d9847c87d319ec37a8668843f15741f485a1077a0efc17d82f904ee101c07c8274818f015c26380c6830310242e1801f05aa09dc022847d0e46060442a402b8056050c0fc81ff043e22a237cc12903c5198627386688a37146c44c86cd06c505ee297889a819b19dc1418660818f031c066817b008d1bbe1be84dd013e104401446d7877a1b341e1417b82f60142367c8990eda1b3608082a08c5f13842f745a58c620e1c317402b80121cfc01581fe8b1f1a141448672816702dc2c785a5016519fe1de851b04ed19761e0840701f222da2f7c67b05021a3a2d0c7c505a2) (q (ReplayFast.packedGroup 6 0x1ca078c0f108410a4645684ec83b3060433f41cf85c20eca0e6c1cd039e01420b5c48702d611b20e2c5d50f0e01420c9c7470ede200a0c1c1d900a105de02c855a820f072c12640878e161dd2016c1cb005a1c0c083402d81ce072c0c184d9048e0a5c0dc87db010e07a40f2802d072622b2016c05b03960ed426e837d003a15c4207802d008a0c6c0bb4087839613640c18247052e1f6c14e805700de038c04381c507ca1c52083c1cb020e078c0f280f9048e093407f81930011041e07381cb043a0a4c07c818503d21374207805100da01bc12482910012041c26183808523016414882a48527091c12685c301fe1f6c004829187ee13fc1bd419380de038c04380d507260fc42d2886081cf072c0c98259044a03e40f28247052a09341488293001201bc07180870fb603541c9837d01ce0b9a31fc26103be0d8c19783648bf70a5c3f542d585aa1a922e1c24d048e03fc15244c58956200a03dc07b00a10ffe40f870700a105460e4821d0fe2015c08181510fb90dde20582ed06f20fb41be837706f10f5e1ff86b50c720e24351434b81060f5c1b143378bf60cdc262834b06f115c60d0801c869b0d343c641418282047a14ac295048d12a637286b5021e1af21c0c1070701015625486dc80a7138435d405180a201540298008862f1b9431c86bd0ce21a0c35a83df0f6a17aa09ec3df0d7d039e396831707e20ef407384b90812170c2b8813d0df618fa220c6c908821942306c083008d181e04083a30f9118163fb871d06dd17b61ef87490fed169e10c84b30c3620a21fac77107e916261ef877a8ac71ab434787650cf5156e02d82a489870dec1cd82c4894f0cc41b043c581061bea12ec36106c60cc426141c58396035426c82a50e5d01ce0e5826304ba205a02ec4a70c4500360ce81c48013002402e400b8df6142a004c00b00120034039852b0ac50d2609a8736821f0dbc1ef8604816301fc08780b085cf0d2417383c4884b1ce4041883686ef0ddc082878c829f139c35f40f1829e1092065c61f01e2103c19782bf0196011a282c3df0f0509561d087cc803f144c28785ed003e09f425281cb0812127c2e987870b4d094e12a8252870b040c3ee40e584fa091c066c38501ca0332277c66705061a32235c2570a0901961ae8064870f116439242d3870e0b4c02c85cc84f71f8c13d824885f7162438f858b0aee17b430682fa86ff0df41bc810506fd0fd63d180cd0a210fae0eb846a870f0e4c3ec871486ff1734051836300220f64168434787da0dfa185c2cf06d10b263d783e88413136c164417184d2182402340b7810608ac1d48871016d04e6269850a8177226c299820907ba204c1d686e9068e17e430886210db21b9433886dd009e1a5c36386d1094e120c1af851510b619fc3c885e10bca04e40e0833b05760d442db85c10e22132c190830b0b32156c2a2803f02e202ec12a87a4868f082444d84ed10260f941e586e907ba0acc1fd835f10ea138403c85e30d1e1ab431985cb10dd0826276820911360fec36742099102226c1f583e707ca0f241ee881311260fec30788990f9a206415986f5068e065c06785e30aee172c35583f50d8e1a3c34f8209070e13e21fac4e109de1a5c32d882107ea18e21a3c2cb059e181c43f84c30a1606640d08247018e0d1a326c2070c71112e2068586831306540c441b3836619a2222c4430dba1114362444388961f44327443d832e1b7436284430d41065e21e81970d4510f621e881c84a7094c2a04445888a193220bc4170da520ae232800310d910e6360869f0d5a10e43a3482784821c34285481d88921a7a0cbc43f0d8d017602e84e1032d204e293841889131b6436384890dc5200637586968feb074c43d47ed8ff607fa376c7df0dfd0f361d48079010208ac1e683a904561bb400285008fc309fc34c47df874a1cca3e1c7c508f61f1405a847e845308a425947c1816a00121d5c22b07551ede34c82830ce50d361a4834d08411ece0be849308f11eb637387ad0ce51ebe30b86ca8f5b1a64141861c8f570bd4203479b80861f023c8c4a905c911ae0bc824c88b712a424182e588d6116c28841b785ca06da3c7c2830e6d1e36212883d08411e2e009881f1141157e2af863a8c4710dc3b3461d8dce1b2436f86990ca2197436d455f89ce18ca2a6c4b10a2102be35b86d30d4a18ec32880af0ce505762f9860b0c3a1532053c6850d3219442af8672805b072c26e83b5005a03440ae83f3014e002403a81df09b3136412643b583ae0ed21e2c37906f6188c1e246f784561bda17dc1f10c020bea3bbc22d0ded1dae24085071095145641c875e89d3120c3d3435f8a2a0d7c28a87b109d10f163ed83c48e6f1cdc28843738d821b143658647086e0dca28ac4b10a290576068815d078a0c4c13045af8b5e1d9a16ec2dd082d1b5622e86d486330c6423f40738012003403947698cc219ca3b2c6330cd215ee3b4857b0a9d036600780d88c0f076430346cf879e1b3a3adc2270fd9033e28680ce81b321e406c4753839a21ea0d3c42b034d181e26d86068247072c09146cf8d9e1d42119c1cb0fbd04ce21881328037011400d41b7802606da072c23301c91d461e783608e7f085c3a843ff89e60ffa387c2bf1001187e0d1861e85c70e6c1bd82e306f11bde1ce85008a9f081c2a740fb81f6) (ReplayFast.packedGroup 6 0xef41e1825107ba02e443a86cb105209b4178c67b0d1e17bc11b82f10e8105d640884e10d7614bc1488303079e0ef40ba8331112505d643a83030522141c1e7872307860ef427983e707f6002413a825d096a05d40e582ef017515061c786ac80cf0f2403342d181a20b4202ac19b00a90e2e319838b0d59105e16384dc80ab015436c4001800215020aec1e103be059a046c6d3009603141328547082d00e60ae80390119094e01c8252837f057401c81be817f057401c80be8517057401c828a8aab00e40ae85fe80030574000453b82ba14ea2a2c15d00721bc22a0c15d0072156229fc03902ba155229ec15d0072151201fc039007d04de01c81368a3f00e42a044ef807214f2263c15d00721d5a011c039004512d61e78465078b0f143b6444b85960142213c3c91159107607f85ac853f2174306885e83f30a7c0fc43ff839a0e9c04083fe85af074413181588587149c0c2415d8586057430842c38a561854273860a82bb13843054145839205143d4821911220b5c2dc81e4827b015c02c82ef0b8501361618596809704f435b4049909a1f7c16a403d810220b4094888c80770b2c1b04039883a188401d803d0092012c026803902ba139c2958624883b00ec01e80490096013401c84e102b90ffe165836487eb061415943ed808e217439a43d38ba60142168c8a10c1e0f0a051c6f30e36041405140cb86c60d9406582d0876f0f3c28542858a1e0b842884133826612d414285b08733221414983df029d0dce31b86950cde153c35942e185c213ba158c18309b906de0e481b7039906ae20487e680ff0d8c1b0807f0df606aa013c39311120df40828026830b14ac15841538396174c1b98347030a127c0a9811e86e7072c208863f00a207a21b7c5dd09a10bbe1238299052e0022046c091011a14fa175c21d10e50b4e10e8110858b088c1cd422989b6103420580510895087e26e81c588161034028419b8a56066a0dcc38906dd066e293819b0ade149c27387ae8337149c31687ae82ab19440a6c4e70c8d03ee1d085f10a0103562fd862e814f07442e980a6818b1aa436940a78f260edc1ff80d101aa0f0c177800910a2087a042c1cb115a09541e485df0e5221ec3c5806e80f30034320402d883a03ea013c5cd0b420b441b2400d87320d2c03c8035001a21241be83ed07de0fe444980090552173410e81c90e4e009c231814d0cee16e40dc8426804f050c42081af02c204a40928047059a027a006c52b073214e403c852705b2003439385010e4a0804013808507a6029c06282610059031629383990e4e14ac392853903b60dcc27387ac814f1da426780cd0aba029c3f082d5002a095c0ea85b30a3d021640582d30551009e1cc800d06ee07340428027055102161cc8377039a0f4c1688365004f21ec028400d873201e401a84fd018a224c1b2836110ba00341d580270bf6118a013c1c90df2066c0a1813f05d500362ef83d305860e6438a808910ba14ac29384fd0a7200d4430805900ae0b1407d84630abe021411481290026133c0aa8161038a131c006802708f507163b482b109621f8410383f50c0103ee17681c4818b01e43e782bd07a60cb40e680c507da0b1426e40c587320d2c29c871501f615ca03cc3990c821bdc1488079018a0fe41e987cf1111190629586fe855f03b412541b983720aba316c4e70db5189e20487928c071d9c2eec5dd10050dce32c85350e4a1c9c1b945d98d1e133c2f7825705ca1e142f085d906a211ac1d78236890b0fb442743ab87de20ea0acc21b02b103f6281848509be14d4244407180e203f4007407180e203f400842b7824e07a213cc3e3050e144a0fac3ab016502de10e858503920a3c1d4812b03ea00640cf80b70c4e011c15b852b04f1175610e81c903f21c5c0818852829708740e4814b0ba917ee0e487f509ba102c02845d583f21c5c08180a48b8b176c02842ff8752209203ec2ff00f9133e301852b0d090e6e1d4850085d30e6c399803306020ba41fe884888931334267844900bd16e6205840d00d90b1620e82c485f70b641ee837883ab07b417d407d80fa1bba0e9c1cd0b7103560e885fa80fb074c06a405180fa0142064c0c900a1027e04f805081a30344028406f80de014206ac1d500a101a603480508023004406a40db8022036a007c00f01a916b600780da8147003c05140a5801e02922adc6df0dce1b4c35f86a50c761adc282c3890a0915263db86e68a3f19ac32486910a9219f2057c0af0d310e5e2e2862d0c82082c33143478f0e174c02842e187be1994141868a814f1b4c053877105c1075e2d684d500a1060e0eb8182832b0e5c1a3407381de186c1e7807d032a01ca276c4db03fa04743f8439d816e011a059c019073a02ca095c081025513662958014873b08ac1ce840180f2100431344c3914a139c18744878f62121c3af44bf8a561bfc148852b093a177c00284bd87421c92250c3c907420f943bb87250e79121e1ee82d911110ece14883a10765108632a82830cbd0ece2958381901e1bfa147c3a9045a0a3a110c221051d09ce02184a108c906d6076819f03c209ca0a9c1b502a50d26255878e85cf0a0c1a442e18a3e1b4a152c4bd097e002214ec37906fa0dfc08285cd06c90a26144870480eb01d402842938faa1aea126c1cb04c61fbc126806f01c6)))) (q (q (ReplayFast.packedGroup 6 0x3c20adc291028a0ba403c41458a4e00ae27386330056191a09cc09907420a4209bc0b10dfd048625c847e81bb143c0c240b18a56026600085f700020a4444d80b1081a102c02880dd0d6a026439f80b88133037400080b108121b6420682910816014426d889b0d8e1a5c06f8099020b193c08a83d910d604144148682822b0a44028800303d200741ea882a820b14bc29086dd0dca0a0432e409985220c0c44d80b10132000406e86b5081a102c028812d028a1ea44488129000609f404487fb0c3621641b186bd070603a6302808a8133102c20684db04360264135822881bf000405c86b481bb02c420682910816014441b889a81b313740e480b88163226c00082910162036441b86b481b313740e4889b0173000414883d50782148429980950c7102c600084dd03920734181889b0522020431c80b10d6a072414883d50a4214cc04a40b185220bb410482cb06ba0a7204ac0010ce21b941818697009e20842bb85e30e961fdc1ee83bd0d79023e148861b0a120ada017c5d708d5008e0118001005e14ac2fb402f80460004295802f01171484372407787aa0a42017c02305220f54011829106060004295802f08861b74363864f088e1a8c03b800308621b44214850b036e0a4424d8739010607a400e87bf081a04e4211407787b212641678356805f008c2958303052200bc00183d9011610f416783550a0e0cd2017c001004614ac04780770d6a022c29586970a1a10a414886dd087a1ba40a28671009e00bc31c88210aee0f541cf85e30a1617d43fb86d9078a1af2017c291010200ba047c5330045022e297802280ef008c295800100ee008c00080858a5e1b7203bc2910a5610a42648755032e1ba41c886f30e3604141a685b90f91008e21482910046226c37f84bd09ce01dc44d86ff0c8e022c112822b0c6622ac3628643086e1b0417485270057221427386c50d1e19a437f889b0d9620842bb858b0bc620bc01584cf07ba0214149408b88520a4428083a5011501de44d80770dfd022e29a864280ef0a4421483a10e4d01ae16d877e807f1a7422686b28047000437180230da60a4437f86c9085610bc21880150d4a19441d283868047000437182910d92008c1d286a5087e005a011c6ff101e110400bc5350029000626f84e10d920a441ea85330a421384347806b007e19a401188750522005c1ca8633042609b424085f302ea1b2c141874b0ee6178c2f085770b6e07c4047808b071e0d2c37d86c30f5e0c24183846d03520454000406b90ea0a4400b842504d900fe01188750522005c136842510ea0724148839509ba00fc154838f06c20eac1bc80b501d21eaa01fc87509c2025400186c50a421b2c0e4829109021374154838f11260d2c16086fb008e014436181a1081a09dc21681d88047138443a8291002e0e54136802307ba0a441b5854105520d841d5837901d20af420382f51009008e0ba83b109c21a3c00b826d007e14bc270866902ea0ec419e83dd10ea0a4400b83950c66084c13685f3075a1b1404a80b10f420e4437982cb06c6099c360805100ee020c06c86fb008e1b0c1f583090a421b2c16483e30692178c011808b00d502c6270887505220e54319821309e61a7c21e87890b8e1c7c154852101061b2c37d82830c2e144204ac2910662118201fc4e110ea0a441ca86330d1e084c27284f304a21d1413180030cf606cc23e82370d3e10f444b8582802f05d41d684e109e61564299801704da05d427982b30a5e1384347887504c6072c1db84e10d8a1ab443a84f30c660e2c3c08669007e143c08785e30112172c2a3886e807f143435386170c4e1b0200bc4f3002e0aca017c3ff02bd005e270867b0d5a09b424085f310ea10e400b86c3091e1bec28386c5012a178c2f2856d0b3e170405c802f007e0cfc19d833906da13d4265402f89c21ab443a829105720aec0e6836d06ea07a40f2838309ee13d41c580890242089c05885330c8e0604017815a8173138443a826d0cf610e400b86c3012a17841ac85070df605d41488323017203cc202834a812b19ec28985eb0bde1cfc334403f81ba05d418685990b2a154401f859b05161fdc2f085e506a2170404a8239032208da04ac0c30a7a12bc0de8448802f14bc0ba8305060e0c24234850d09c219ec356826d090217cc272829106b61b143d787630bc617841a883590b6e05ac23684c702da05bc1d785550156037c2778137012a14ec2a9801700d5037e06f853305e1155635685f30c660e2c01c810e8873143427086ad090217cc43a817505220204041863307161bec39c86c30d8a1ebc18483070ec6043c2f085b708da05b40b78038876f0a4404084f106ce07a40af88050342004c00e409589de155411c816d02de14fc04a853a84db21d44148175075a138427982910a161194128826d0d1e10e41d88559072a11f4319869f071a084c270867b09e6148429786cb087a17bc1db455985260aca21cc4e110ea142c136882909e610e42f782b38a420aca2a3c6e91122110a23ec2cf0f4110e60ba84e110ea0a44285826d0d1e094423288290cf617cc18185210d961d0417885e30bc20ebc2d1835106b208d40b484c70d8611f423d8409096a103c252805106ce0b3c1548438896b104423e43b7846e186427c417589c20c0c148881102ea014c40983cf076e) (q (ReplayFast.packedGroup 6 0xbe29a8000804f00940008027005e023c27385370d1d023e29b8698805f009c0168157004a00040158023005e023c31d86990da6082c09a80910d6e024c0f985790e121dd429480c4812307b42948185018a1cdc37f80e70b1d023e01384e70d1e021629c8000805f008c000819b005e1dd438485e50b6a15f409a8027005a0094042808789ce14e43474085852218ec34c820b03e6022404986b70e2a14a41ee80dc805f00940158560804f0094000802b0046009c017819b002a158445985af0ee900be013802d03da122c01280010056008c2928561026a061426180870e61009e017802d03da122c0ab8025000200ac011830305221bfc2b08135010a15d42bc83510e121dd420d84a505b2023c24984910f7a020c29286ff0122133c15381ed05220614141809709b6073423f820902d20b2c11a802704ae02ba04bc6ff0522174c04b861f10bd025e3ff81e9023603e423f40918396025c13087fe811f07b4148847708f6136c207841102d203e402881e90b0e09442928185050608d426784ff02a5021609a87310a4a0612017c02d03da122c0128001005600542b0813506920b0a016c025000200ac011801785220ea437f822b01020e6c00b836306ca0cbc0168269010a05c2016c6ff0522020400b83a90daa0d8c1b2832f0ad613740e584cf03920f1c115839b08b20f34293885d001a06140168399011a0eec3f080cb01fa00ba042c0eb0135005e00b82910dfe08ac1cd80810992118c1ff862903cd01de115839b059e0bf41ce40258a56000600085f70002226c04284190992023c44d800100ee1af401586d100460a4437284ab07aa14cc34b802505e6064c22f86b5106e0e3c3ad8361069618e401a80910a16077c0f0815d02ca06b43fe40918662000c023812903d606743388163040e04bc1a440258002226c299869705220f5401586d10dca12ac04786c700ee1af42fc802306061a8c1cf84f10c7202c424080b9000602ec16580910d6a20dc14f8051031e04a40f584970332044c338804f0db20934288851506120c1c18286830bc2009405f83510b26094c3d2409189560f7c40185e30bca179c2d180910acd02ee1b0829081730a441ea839f094d02c61ea8465059e12ea048c2bb0676170425584cd034e132c0e0832100be166c2ce85910a7e147c01280bd02160a1c048813a813312ac301408f913614cc000864f0d8e226c03b86bd00561b4401182910d2e023c20c86e50132142c240817b0dba12ac31186030b7e16ec35a85a30e3e0e3c2b382fb0a1d0266000889b00561b4434b86e504c61a0c1408251052214bc30386dd0c7212ac0e18785041e205204ac3f7109d023e14883d5113501de44d800110261b94148802b06060f3c1de83dd0bee01dc0e588290fca1bec39c86d9096202ec0bf85e10b6e1dac1f384b680ef0a441e78303077a0fec058402b800200ac2fb86410057026401584fb00560a441c780768117049409640779136000435a829100ee071406c40778002226c36382910116072439f870309ba1a5c36c840d08160414045889b00021ad403b802b07060c0c14887a9112209f404487fb07aa0f0c07486bc8117037c44d407780560e8c148406783920562015c29100ce181c015402d844e1822015c02b0132000403b86b5005a0df404581c9111e1372045c29100ce0264015800100ee1ad41ea808b05220d8c1b0850b06621f3c3a9844b06fd022e148800307b211f41b1829d03ba1fa203bc02b00ce02e4000802b01320dac03b83d708aa193c033829107aa14cc34b852f0dba008c18181c9022a03c441486bd0a4212043728603094a01542048097068d01de047836b00ce00ac04c80010116072c1318095083e03c435e807709ae04dc37284a90c0a015413e840902920d1a09bc29b0fda1cea04ac06705220f5401580670a66000431c85210129022e1b58001005618e418180670d0602c435e81370ce204e434b857b07be022a09cc523062d04de033836b05220f5408ac1150f5222440818136822b072404c841f022a07fc14884dd0b720d8a09bc291014a214c090c05106c5045603383030162072404c8291083e045409081f704521372090c1c9024104560e487fb112204540ff40b185220f3c13a408f800200ac31c806701320a4404480930ce2072420f889103fe07f410b86970162023c09080ff022a0a843b6412185221374206840b00a201d208ac0ff083a035c06d80430229023e13e80010056193c0e4830300ce1b1c04c8263096e041c14d82990dca03c404786dd0cba1b642048120811f0a443cf84d707b20f6c0478011022903c614883cf0ea21e4c381840d08160b42058c0010056085c34b827d0c9e019c3638099052203e40d880b104c61fbc14d80830dca03c430d84d700161b7432e86d881e30a440bc805108161e4a058c1c90e061374206818c80cf226c015c09906060a442288453089e02c4295802b01aa02ca015c291045200ac06a84dd039a0bb410482cd004d00ae1488229110a03542938539030a00ac2a483970c7619cc34c86a509ba0be43bf80930712073416c86050f02082435f83dd059a019a058c4fd01330264058813702721404393880f04020894115853502b618ec07881b709ba204c20487ac81e319cc14886a50a4e01e42a487ad110a1dfc20485db05b2) (ReplayFast.packedGroup 6 0x174c26e80710492025c1d0812106c200e42b5852b0a721e6a04bc04d02fa2172038c04d0092127c2e9817d00de09043ff80710123186c37f40718092127c26e85d300de01340be82410ffe11c4003404d8092127c026807109b60c640c140718ba60344127404d8092127c048804d0ba601bc127404d809a024402484db0396060c23f82bf06c20ea4412828d055d01360488049005e007c1e388070132011c04d81a30df61ef4123824b002e136c0e58071051a149c23f804d0a721d3c0c284eb0842025a04dc49f0e8611e4130887f04b6136c207806f04f50246050809101330ccc194847a812301240508807008e024415888630f6616ac04ac3a106c9024602480470036136c3dd807c809300bc0248243048a03fc2e983b501a201bc0648099012a028404d851d0df60f640bb8090813700bc04c809b0a4e05da050c36306ce0e943e1409b813200bc02482450486174c1da80d100de032407f8095047a026c23d886b008e06840f486fe81370c6c387832906cd02660248243076a174c037823d0a5a145c37f4097860600ac275865707be073c3fb40498a5601f40e585d3009209642e285168093072c2e9802f076a0be42e280750206012404a809702fa08ec3ff4097820e11ec4358260812b0a943bc404988ea041c1308329064e0d9a017c291005e01241e480a680fb21cc00b40498a56005c175802f0a560a4402483a50a02115c31a4049852200bc0e884dd0742177c3e08500805f149c00c818500560a4427983a10a72139c01782210a6a1a3c03e86470d8a202410e85850b0201e435686030c4e0152017c2910a7213ac27383a10a06061401581d10cb21a3c36085350e4e1a9c36284290092191c04a80990ece221401785a50d8502562d280fc8093196429a86c50d8206143158049007a01e43198505110901f631380fc80f7133c341403b830a1b9201cc03b0071014e01d8120805700ac02986bc80db1bcc38d82a907de173202fc72b024100e61b08363059e01ec023401f8cc200662958017852214d400b8019003e0e4c01c845304420ddc03c80a30de61c6c03683f906c500e600f8019002e00cc016c0790de60ff4180401f8a7200e400c802d00720e8429386e70d6e006400b863b0ce61eb42a480930812017c22886a50712181435f801f0771017e204801707421adc280822f003f0be423485270a9219cc34c86e7002e18ec267854f0aee178c3fb801f07a21f4c1ee8255103e1d4c028403987420e0400c402d81aa1bfa00cc5390032005c293803905e600b201cc0950ca2149c36486e70da6006434c81330dbe070c015842b018a005c31d85fd012e210c098807d0d6e0e64262836f01320b7c16e85e9064a00e402f859b0a7e14ec060810b01ed025e37386d302661b7c0e1842b018a1c242d185e50b7e0f8413c87a709a214fc24687ca80fb149c37382d5074a005c04a86510d321b7c0e1856900661b24369842b018a0b641bc83dd0a1e17942e087a709a222cc1a7807c812b1bb400c80170a4e00b603c855a8033149c373801905aa03140168095093a03ec29c82d30ad1025600c82d50bbe0b2c12a85c50dfd00b612a80170a4e1b9c3ef85390c56117414686990a9219cc250872904060f742bb85e310ad006636486df0da610ac29380c5002e18ec1798079084e177c35b87c507121d643be401780320a3c00b802c809702d426e4019822200643698527012a088c1d486e7079a0724040812b0b0e049c08b88330e2e1f7435b804b011209f41e885e30b3e0dd4132807710ba0da200cc09504460b141d484510032100437f40958a72025c04a85270dce044405984570ad1025e0fa86fe812b1b241cd822b0151024618d847a802f10a400b408f80020b92046c4e10715021605b80b2805700ac35d402d845a0e6a015c52b029d009e25584350325009616d85888047139c347876902aa05142938561030a1a9c173400d8aee0a22002c0930aee167c410868903721a32000c025005a1b2400286a5004e1da401585610dfe000401183030522149c1d08535030a0314393800d0a36064c231808d0fa612fc3e680a70dad00b601286ff000200ac2b08005005a008c181829109ce18cc34f85350a4e00340c286a7110a064c40686bb07ba12b2035c5db07a500be2df85bb0b461c7c243400580020a440138025000a19cc315802d00561bfc10e81c900d613743f881d3005e0b0444982e280d700040138025000a19cc14883a50dfe1c9c22b81c9043a18ac016802b00d61f7438b827d020602942d28061056a187404a81f880d7009401380050ce61bfc0e4811d09b900161488001004e00b4012802b09ce1bfc33487df000a00be0e4821d0522137431784ed005e01440a88852805f029408e8384800b1bfc14883a50e4e115c0e4821d0fbe139c2d284dd0c5e1b0c0cd849d116613b4041802f05960b3c17b80050826011c35d80610ec2047412f87dd0bb214640c2402f81421bfc14883a50e4e115c459849d09ce066c361821d1016149c29c85f107f212140c286bb05c600242ec82970e25009e01286ff000200bc0128085004e00b401582910ac205543ef808f09ce18cc34f80790d1e081c442852700d60a0c0c2408f80020a44012802702aa1f7c0158561010a00bc0f6802d0c761a6435282070a4e00342a4806b1109))) (q (ReplayFast.packedGroup 6 0x8041b080050112072401e81fd027e01441638403066900f63f3801e800f01bc107807100760a040038033007a0182003c03b0072007c03780050112083c0388891005e02b400380e8800b01bc00f800500e601c410780310256020403383a7033e000c30d830a80e7080400f800500fe186c0e480650106029a032c1e506ce0b3c0014005902601bc00f81c904020014019803d09ba0184038822909da083c04e803080c3030400f81c904021d6c01a806104c6000c032836701161f14166809f019607f40a180b280cb07240da80db00ca02fc0284061803e072426e820103ca035c1608460807b007c03781c9040200f40418081006200d4107807100fe186c03982630b4e01840f1800b01ae08cc00b801080ff09bc0f5407380de007c01e80810062083c03880830392080403981e303d60494023838f00bd01ce037801f007a0204018820f00e2080400181b500e61182032c13f00ca1352039c1c906ba0b3402f81d7027e01960fe8161020606bc151403d8392080445e81e5033e098c00182710c361e641b1836700620b3410780710116075c04f806501a201d2002c03b005201bc00f81c904020dac07483df000a0e0c04883d5007a04ac04082d700ce0da42c3807101f201ec00187c50e820cc429785e5096a00fc2e0807f00aa13a2002c36b0392043c302827d050201ec13182d70e5e205c0f281e30ff6038c07c80731122002c00240e9807600a40378201018203a404180810062083c038852f007e02dc03d80db05020c0c22d804d001602c400140b78106030413184b3016e035c023832b059a224c06540e981820d8c073c3670f8a0fec065401f8c0e007a06fc10d037d03761b1836707f60c9c06540d7839a221c02840bb8176032a012c383071e009401940bd8176101a05bc0b71051021e043852f01ad005e02b8017014902ce05e80b30011036e06586cd00550366307879706860322061c2350472094c061854481af013401f8483005103560c5811e815f02bc260400f875a003a008c3ad0021034e1d680da81a30eb406b402b878600aa065c3bd005503261df802a818b0c5401540c1879e00aa05fc311005502f61f9802a81770f9c01540b987ca00aa05bc3cb005502ce1f8802a81630c4c01540af881a0cda050c0a10ac502a61088048814f0e7c1f640a5852a04f2051c1d105dd02861c5802881370f6423e4005800a0d1204cc0051035025e0028444812b001421e4091800a0f5a043c0050911013e002804e810b00142d4407f800a194a03ec0050d5501e600287d680ef00141184071800a193a037c0050d2d013600286d880930014338403f800a1b7201cc0050d4500ce00286b48063001431c402f800a1b42016c00508bd00a600286c6804f00142334023800a1ba200fc005041a19c432686968037001444d401984fa1e740d28481112a138400d4015800a0d940f281e90582046c0948029013e08c2006c801000b14e40028290800f0b6c2f640058a6a001400386410032140c3ef80791109001e00283a1000e19043ef802d0032140c293818507420014320880f0fbe0b5401584d909ce009c3604005803209fc26c8015001a190c03c8007099e00642818527030a0a04011802f0056001437f821d039202dc0a5858700a2175409788830fee178c0aa82d50abe15b40184005805e00ac00384cf0a4e00640c2801509b2008c140800d00f2140c00f888309d61fdc21d85e3010a00142af402f800e00341d0802d8f9a0f2406985de802b006413f800d0032140c0aa800700320e84100850108c6140c102820f003e1bfc05b855e801b0e8400c8503000e190400687e1029a0814107801f0abe072409581590102219c0cf807706d1003600c85030a4e061400685850fc2001c26780150047095c140814d09ce070c36082ab0d4e138a006c4d90a4e001c320821d003e08ac26780190a060614011888309ce0554006868e8047001c2678641043a007c00c85030a4e06140ea87e1105e0532006c4e7105e18cc006858a800f00640038086802f04640c44007800e139c00c400789e6001c293803a800f006400b800701f9005e017801f0506143400b800700371b0c187808e802f00644398291000e14ac0e58017074203f400d802b043e1f3200dc53509b200bc00f8527030a001c1d9852b002e14d429c819b0036033c2f285c104fe0a0c01186430ece023c32540238a560a4429c8535005e0ecc0fa8397002e0ba4011401b875a149c0c282910a7214d401783b303ea105400383dd07be00b42f285c100360ba43e3829305c21ac4322865d0d65006e29c8535000e066c1d9801b0d161914359803f0ecd006e00d8290805b00bc2938185052214e429a800703360ecc0fa8033005a0a1200dc53500f1001e1488049076a001c026806f007214ac42e801b00f900e61da8007009a01bc1d08362800f00e402480970ba6072c003846f0496068c30f870100e20b3426984a280e30d9c1b080ed05fd001e0248039012e174c003807f012a0b34038804680ff012401c8097000e174c0e5882507521bfc03f85090c3605f4125404d809a174a003c0490072025c2e981cb012203b4077800681230e840248039012e01042e981cb01220d8a04bc18308e60ac2038c4db03060afc1b84039807201360e586408073012424f804d02fa) (q (ReplayFast.packedGroup 6 0x44006869b0fee1a2a006c2ab001a0ab2008c4f90b8e1c7c1a083f4801f18c43fb863c801b042c06f400b8dc21fdc359400980060f64131800b001a036c05f80510ea615341fa40078a420004138826f014e0004003800d0a5e000c1ec831f04e2098c00a8005012a0084066809109f217242e383510e3e1bf401d871900121fdc219800f08121aba004c69b0c7a002433a400f8a220d043fb84a5095e1a2c33c855702d2030a006c00307b2098c05880db0015001e000802d0a5e001a004c6870a9e1ae2003c00104c6033400183d904a200540028095000e00241c78361065a0fd400f854d07ba17a4203854b02120ab40064009812a024401884f8800f0004003883703ba087a003c00100060f6404a8263019a094400a8005012213e42e385d10dfa152c003800b0056036c0da81dd038a00241fd80bf0152032402881ef054204bc02b80d480170f6406e400980060f6413181b50056036c1fd80bf01920144150801300ae062a003c091003900061ea80010016020c00380108003204c00880010102001a000c0110002001e1ea839f06c500060418011002e026c0238391002a0f5429787a100a60b2c09381cd03c602bc011800f00020eac2428009028e05cc08f80070a1606740dd81f700320dea000c52f002a00441ea889500da0334258800109c21b0c17284810a15003e0bc83eb014a003a011c3d50f42026c0238391017200ac01283eb01961f6c0ca8796802f004400a800507aa0e7c029802300560234017852f0052025c00b40318b8e1c7c27082c8805f00441ea839f002a008c015889500fa0f7c27080a08027004c0e681c5028100ae06d80d906c1008e00883d5073e014c00981cd0106008c053802582f20fac05280a301c2003c1a980bc8047001400a83d50a5e00441cf80530106029c00981cd008a049c0bc83eb014a170c007805b063a031c065802307ba023444a84f90e420d7a008c3d50a420044285800b0106010c01281c903d2079410c80350ae10096008850b091e181c0058083106e01040218015000a00941b1836710be10141fd80b50f8a03cc06582f9012a024427c85c70e3e034c02b81870f86129427083e8802314840084027880e0f7444a801f810a009c2f185cb003d009e3a086130a1d007604a801789f2171c38f83f5002e00aa008c01d0392142c008804b08c100461fa8015000a007403380910a5e025427c85c70e3e009c008802b8d261a2c3fc8694802300740138015000a019c048852f012a13e42e3871f0b9e17040088017802e1ac435988230cf1005e1ef87f70e8215943fc86808023142c29782730902072400b8011100a0d9c02887530962200c35886b30d5e01743224011802608cc00880570f720292013c015000a019c048850b0a5e025427c85c70e3e09cc0e48027005620141b3889301b60144064832b0eba016418e402b882e032c01581011061009e285852f04e6005c013802f100a0d9c449805101961c340e388170b1a09f42a6402f8a1614bc1398013046600bc05188270332032c1fd825c805f031405d401d803a003400a80050a1614bc139860707ea025404884f90b8e1c7c37e802f019e0f7401880cb0e1a00cc066803900770dcc3404033805e072c0728033007317d411f866c806718dc410866e80630f7c067402f8d62199435982830be9007e27c84e10c660e3434f401d872a0e3c1b0850b100a0af414e4015802a072400f801d04c6000c284802f059e174c2e28366805f204c01d852f007a0f04019803f007200c40d5802f0a0a02c406d80dc807b07240358836803b005400f81c907aa142c0058497092a020c0f481e50432007401ac01310bd007e1ea806f002a14bc00f826300f61484043804d00de00ec02a80348053049413b401f8a4200ec02a8087009a007c014852100760154026803f04e6005c03884e90cba16f413e85b70a62205a00bc5210392086403f8277024a079406b8123002e004405b401f806a01ea00ac607002a0f5400f839f00a60094016c26f04e2029a012c013039a002c04181e903ca049403b401f80620054290804f00760f540248039003e020c00582630006008401980790126181405880da80430e3c2ed805e803f00e4290803b07aa20dc01980790126181407387c8802b0054290803a800f0e44003871a802b021c026804900de0a0c2978055011d001e0e28014800b181c002800704261baa003c00509c218ca002c01f039208040028089000e04ac033819f00421efc0fe4021800e020400f80670256067c30d827100060b5c0558005011207240f681db02ae13c4092821506ce15fc166854300d201d401080f501a2204c074400780de007c0e482010062083c038807f000e000c023808303c9001e100801f00de00c4107807100fe186c0e4802503ca01941318006804b010c100801f00de00c4107807100fe186c0e4802d03c6049402f80a7003e01bc018820f00e201fc30d800b009a00140448891005e00a41008039085e00f4409803b004a02da01ec031000f01ec4098006805b007c0378031041e01c403f861b000a02240e48201005a00f41ae874d00bd00b613181b50402007c0378031041e01c40028089112201fc0e48795005900d6140808e805b010c04481fb0fe6029c01a802d02cd00f600f806f0062083c038807f0c36) (ReplayFast.packedGroup 2 0x6c29982910132181c409800104e209bc053852f0002098c00a8003006e0022001c00100060f6404a800704e2098c00a8005071e00f41b083ab065a018c01340098002000c04a831f04a20054002809109f2171c2e8871f0a961c64004800b001e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223197 : (runProg 6 (evenMask 217) (s2223197,get4 s2223197 0) p2223197).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h105 h112 h114 h123 h125 h128
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223197 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1375,(R u128 (R u112 Z2477 112) 128),Z3938⟩,⟨Z463,Z1538,Z2753,Z4086⟩,⟨(R u71 Z727 71),Z1850,(R (R Z3102 u122 122) u123 123),(R u71 Z727 71)⟩,⟨Z1043,(R (R Z2222 u105 105) u123 123),Z3591,Z1043⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1410,(R Z2641 u123 123),Z4009⟩,⟨Z519,Z1579,(R Z2802 u114 114),Z4109⟩,⟨Z845,(R u6 Z1909 6),(R u128 (R u112 Z3293 112) 128),Z845⟩,⟨(R u70 Z1102 70),(R u112 Z2261 112),Z3721,(R u70 Z1102 70)⟩⟩,⟨⟨(R u70 Z277 70),Z1462,Z2660,Z4035⟩,⟨Z593,(R u65 Z1676 65),Z2853,(R Z4147 u114 114)⟩,⟨Z928,(R u7 Z1978 7),Z3320,Z928⟩,⟨Z1178,(R Z2326 u125 125),Z3829,Z1178⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1513,(R Z2695 u114 114),Z4063⟩,⟨(R u70 Z661 70),Z1768,(R u58 (R u57 Z2948 57) 58),Z4164⟩,⟨Z998,(R (R Z2164 u105 105) u122 122),Z3415,Z998⟩,⟨Z1312,Z2396,Z3882,Z1312⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1382,(R u121 Z2525 121),Z3960⟩,⟨Z474,Z1547,Z2758,Z4090⟩,⟨Z739,Z1869,(R u128 Z3200 128),Z739⟩,⟨(R Z1053 u69 69),Z2232,Z3614,(R Z1053 u69 69)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1416,Z2647,Z4015⟩,⟨Z526,Z1595,Z2808,Z4120⟩,⟨Z882,(R u70 Z1940 70),(R u128 Z3297 128),Z882⟩,⟨(R u7 Z1122 7),Z2265,Z3739,(R u7 Z1122 7)⟩⟩,⟨⟨(R u7 Z285 7),(R Z1477 u125 125),Z2664,Z4042⟩,⟨Z612,(R Z1687 u105 105),Z2859,(R Z4151 u114 114)⟩,⟨Z937,(R u71 Z2002 71),Z3335,Z937⟩,⟨(R u121 Z1246 121),(R u112 Z2356 112),Z3859,(R u121 Z1246 121)⟩⟩,⟨⟨Z368,Z1518,Z2700,(R Z4070 u114 114)⟩,⟨(R u70 Z670 70),Z1780,(R u58 (R u57 Z2952 57) 58),(R u70 Z670 70)⟩,⟨Z1004,(R Z2169 u122 122),Z3467,Z1004⟩,⟨(R Z1320 u122 122),(R u112 Z2411 112),Z3886,(R Z1320 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1393,(R u121 Z2532 121),Z3973⟩,⟨Z481,Z1561,Z2782,Z4096⟩,⟨Z786,Z1883,(R (R (R Z3233 u59 59) u61 61) u64 64),Z786⟩,⟨(R u6 Z1065 6),Z2251,Z3642,(R u6 Z1065 6)⟩⟩,⟨⟨Z161,Z1426,Z2651,Z4022⟩,⟨Z575,Z1618,Z2817,Z4127⟩,⟨Z902,(R u70 Z1950 70),(R u128 Z3305 128),Z902⟩,⟨(R u71 Z1150 71),Z2291,Z3787,(R u71 Z1150 71)⟩⟩,⟨⟨(R u71 Z308 71),Z1481,Z2681,Z4046⟩,⟨Z625,(R Z1742 u114 114),(R Z2884 u64 64),Z4155⟩,⟨Z947,(R Z2033 u48 48),Z3375,Z947⟩,⟨(R u121 Z1255 121),Z2362,Z3864,(R u121 Z1255 121)⟩⟩,⟨⟨(R u65 Z405 65),Z1526,Z2733,Z4074⟩,⟨(R u70 Z679 70),Z1795,(R u58 (R u57 Z2956 57) 58),(R u70 Z679 70)⟩,⟨(R Z1025 u5 5),(R (R Z2194 u41 41) u59 59),Z3525,(R Z1025 u5 5)⟩,⟨(R (R Z1345 u25 25) u59 59),Z2419,Z3920,(R (R Z1345 u25 25) u59 59)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z1403,(R (R Z2616 u49 49) u59 59),Z3978⟩,⟨Z503,Z1572,Z2793,Z4100⟩,⟨(R u65 Z824 65),Z1895,(R u128 Z3247 128),(R u65 Z824 65)⟩,⟨(R u70 Z1093 70),(R u112 Z2255 112),Z3670,(R u70 Z1093 70)⟩⟩,⟨⟨(R u6 Z255 6),(R (R Z1454 u25 25) u61 61),Z2655,Z4029⟩,⟨Z580,Z1640,Z2844,Z4131⟩,⟨Z916,(R u7 Z1962 7),(R u128 (R u112 Z3309 112) 128),Z916⟩,⟨(R u71 Z1156 71),Z2304,Z3806,(R u71 Z1156 71)⟩⟩,⟨⟨(R u71 Z312 71),Z1508,Z2691,(R Z4056 u114 114)⟩,⟨(R Z631 u69 69),Z1746,(R u128 Z2903 128),Z4159⟩,⟨Z976,Z2060,Z3385,Z976⟩,⟨(R u121 Z1261 121),Z2372,Z3874,(R u121 Z1261 121)⟩⟩,⟨⟨Z447,Z1531,(R Z2748 u125 125),Z4080⟩,⟨(R u71 Z714 71),Z1837,(R (R Z3077 u59 59) u64 64),(R u71 Z714 71)⟩,⟨Z1035,(R (R Z2217 u105 105) u123 123),Z3577,Z1035⟩,⟨(R Z1370 u123 123),(R u128 (R u112 Z2464 112) 128),Z3933,(R Z1370 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1378,(R u128 (R u112 Z2478 112) 128),Z3948⟩,⟨Z466,Z1541,Z2754,Z4087⟩,⟨(R u71 Z729 71),Z1852,Z3158,(R u71 Z729 71)⟩,⟨Z1045,Z2223,Z3593,Z1045⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1411,(R Z2642 u123 123),Z4010⟩,⟨Z521,Z1584,(R Z2805 u114 114),Z4110⟩,⟨Z872,(R u6 Z1914 6),(R u128 Z3294 128),Z872⟩,⟨(R u70 Z1103 70),(R u112 Z2262 112),Z3722,(R u70 Z1103 70)⟩⟩,⟨⟨(R u70 Z278 70),Z1466,Z2661,Z4036⟩,⟨Z596,(R u65 Z1679 65),Z2854,(R Z4148 u114 114)⟩,⟨Z929,(R u71 Z1993 71),Z3321,Z929⟩,⟨Z1181,(R (R Z2327 u105 105) u125 125),Z3830,Z1181⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1514,(R Z2696 u114 114),Z4064⟩,⟨(R u70 Z664 70),Z1774,(R u58 (R u57 Z2949 57) 58),Z4165⟩,⟨Z1000,(R (R Z2166 u105 105) u122 122),Z3422,Z1000⟩,⟨(R Z1317 u122 122),Z2398,Z3883,(R Z1317 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1383,(R u121 Z2528 121),(R Z3965 u114 114)⟩,⟨Z477,Z1549,Z2764,Z4092⟩,⟨Z745,(R Z1874 u5 5),(R (R Z3209 u122 122) u125 125),Z745⟩,⟨(R Z1054 u69 69),Z2233,Z3616,(R Z1054 u69 69)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1417,Z2648,Z4017⟩,⟨Z527,(R Z1609 u64 64),Z2811,Z4121⟩,⟨(R Z894 u114 114),(R u70 Z1941 70),(R u128 (R u112 Z3302 112) 128),(R Z894 u114 114)⟩,⟨(R u71 Z1139 71),Z2269,Z3756,(R u71 Z1139 71)⟩⟩,⟨⟨(R u7 Z286 7),(R Z1478 u125 125),Z2665,Z4043⟩,⟨Z616,Z1721,(R Z2880 u64 64),(R Z4152 u114 114)⟩,⟨Z939,(R u71 Z2003 71),Z3339,Z939⟩,⟨(R u121 Z1249 121),(R u112 Z2358 112),Z3860,(R u121 Z1249 121)⟩⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z1519,(R (R Z2721 u49 49) u61 61),Z4071⟩,⟨(R u70 Z674 70),Z1783,(R u58 (R u57 Z2953 57) 58),(R u70 Z674 70)⟩,⟨Z1013,Z2170,Z3505,Z1013⟩,⟨(R Z1321 u122 122),(R u112 Z2412 112),Z3908,(R Z1321 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1394,(R Z2537 u114 114),Z3974⟩,⟨Z484,Z1562,Z2783,Z4097⟩,⟨Z792,Z1886,(R (R (R Z3234 u59 59) u61 61) u64 64),Z792⟩,⟨(R u70 Z1086 70),Z2252,Z3644,(R u70 Z1086 70)⟩⟩,⟨⟨Z188,Z1428,Z2652,(R Z4025 u114 114)⟩,⟨Z577,Z1621,Z2823,Z4128⟩,⟨Z905,(R u70 Z1951 70),(R u128 (R u112 Z3306 112) 128),Z905⟩,⟨(R u71 Z1152 71),(R (R Z2297 u41 41) u61 61),Z3789,(R u71 Z1152 71)⟩⟩,⟨⟨(R u71 Z309 71),Z1483,Z2682,Z4047⟩,⟨(R Z627 u69 69),(R Z1743 u114 114),(R u128 Z2887 128),Z4156⟩,⟨Z949,(R u112 Z2042 112),Z3380,Z949⟩,⟨(R u121 Z1257 121),(R u112 Z2366 112),Z3866,(R u121 Z1257 121)⟩⟩,⟨⟨(R u65 Z411 65),Z1528,Z2739,Z4075⟩,⟨Z682,Z1799,Z3052,Z682⟩,⟨Z1031,(R Z2195 u59 59),Z3572,Z1031⟩,⟨(R (R Z1346 u25 25) u59 59),Z2421,(R Z3925 u114 114),(R (R Z1346 u25 25) u59 59)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z1404,(R (R Z2618 u49 49) u59 59),Z3994⟩,⟨Z504,Z1573,Z2794,Z4101⟩,⟨(R u65 Z828 65),(R Z1900 u69 69),Z3257,(R u65 Z828 65)⟩,⟨(R u70 Z1097 70),Z2257,Z3689,(R u70 Z1097 70)⟩⟩,⟨⟨(R u6 Z256 6),Z1456,Z2657,Z4030⟩,⟨Z583,(R u1 Z1653 1),Z2845,(R Z4133 u114 114)⟩,⟨Z919,(R u7 Z1971 7),Z3317,Z919⟩,⟨Z1158,Z2317,Z3826,Z1158⟩⟩,⟨⟨(R u71 Z313 71),Z1509,Z2692,Z4060⟩,⟨(R Z632 u69 69),Z1754,(R u121 Z2943 121),Z4160⟩,⟨Z977,Z2117,Z3388,Z977⟩,⟨Z1269,Z2374,Z3875,Z1269⟩⟩,⟨⟨Z454,Z1533,(R Z2750 u125 125),(R Z4083 u114 114)⟩,⟨(R u71 Z717 71),Z1839,(R u128 Z3095 128),(R u71 Z717 71)⟩,⟨Z1037,(R (R Z2219 u105 105) u123 123),Z3578,Z1037⟩,⟨(R Z1371 u123 123),(R u128 (R u112 Z2467 112) 128),Z3934,(R Z1371 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1380,(R u128 (R u112 Z2480 112) 128),Z3956⟩,⟨Z468,Z1543,Z2755,Z4088⟩,⟨(R u71 Z730 71),Z1860,(R (R Z3182 u61 61) u64 64),(R u71 Z730 71)⟩,⟨Z1048,Z2227,Z3596,Z1048⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1414,(R Z2644 u123 123),Z4011⟩,⟨Z522,Z1585,Z2806,Z4111⟩,⟨Z873,(R u6 Z1921 6),(R u128 Z3295 128),Z873⟩,⟨Z1105,Z2263,Z3724,Z1105⟩⟩,⟨⟨(R u70 Z279 70),Z1468,Z2662,Z4038⟩,⟨Z599,(R u65 Z1682 65),Z2856,(R Z4149 u114 114)⟩,⟨Z933,(R u71 Z1997 71),Z3328,Z933⟩,⟨Z1213,(R (R Z2328 u105 105) u125 125),Z3854,Z1213⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1516,(R Z2697 u114 114),Z4067⟩,⟨(R u70 Z667 70),Z1775,(R u58 (R u57 Z2950 57) 58),Z4166⟩,⟨Z1001,(R (R Z2167 u105 105) u122 122),Z3439,Z1001⟩,⟨(R Z1318 u122 122),(R u112 Z2409 112),Z3884,(R Z1318 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1385,(R u121 Z2529 121),(R Z3966 u114 114)⟩,⟨Z478,Z1550,Z2765,Z4093⟩,⟨Z751,(R Z1875 u5 5),Z3211,Z751⟩,⟨(R Z1056 u69 69),Z2243,Z3619,(R Z1056 u69 69)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1421,Z2649,Z4019⟩,⟨Z537,(R Z1610 u64 64),Z2813,(R Z4125 u114 114)⟩,⟨(R Z895 u114 114),(R u70 Z1944 70),(R u128 Z3303 128),(R Z895 u114 114)⟩,⟨(R u71 Z1142 71),Z2276,Z3763,(R u71 Z1142 71)⟩⟩,⟨⟨(R u7 Z287 7),(R Z1479 u125 125),Z2666,Z4044⟩,⟨Z619,Z1724,(R Z2881 u64 64),Z4153⟩,⟨Z942,(R u71 Z2004 71),Z3372,Z942⟩,⟨(R u121 Z1251 121),Z2360,Z3861,(R u121 Z1251 121)⟩⟩,⟨⟨(R u65 Z396 65),Z1520,(R (R Z2722 u49 49) u61 61),Z4072⟩,⟨(R u70 Z676 70),Z1786,(R u58 (R u57 Z2954 57) 58),(R u70 Z676 70)⟩,⟨Z1019,(R (R Z2191 u41 41) u59 59),Z3510,Z1019⟩,⟨Z1322,(R u112 Z2413 112),Z3916,Z1322⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1399,Z2594,Z3975⟩,⟨Z487,Z1563,Z2787,Z4098⟩,⟨(R u1 Z804 1),Z1889,(R (R Z3236 u59 59) u64 64),(R u1 Z804 1)⟩,⟨(R u70 Z1089 70),Z2253,Z3661,(R u70 Z1089 70)⟩⟩,⟨⟨Z189,(R (R Z1450 u25 25) u61 61),Z2653,Z4027⟩,⟨Z578,(R u128 Z1626 128),Z2824,Z4129⟩,⟨Z907,Z1952,(R u128 (R u112 Z3307 112) 128),Z907⟩,⟨(R u71 Z1153 71),(R (R Z2299 u41 41) u61 61),Z3792,(R u71 Z1153 71)⟩⟩,⟨⟨(R u71 Z310 71),Z1484,Z2683,Z4050⟩,⟨(R Z628 u69 69),(R Z1744 u114 114),(R u128 Z2890 128),Z4157⟩,⟨Z950,(R u112 Z2048 112),Z3382,Z950⟩,⟨(R u121 Z1258 121),(R u112 Z2367 112),Z3868,(R u121 Z1258 121)⟩⟩,⟨⟨(R Z417 u105 105),Z1529,Z2745,Z4076⟩,⟨Z686,Z1826,(R u58 Z3066 58),Z686⟩,⟨Z1032,(R (R Z2196 u41 41) u59 59),Z3574,Z1032⟩,⟨(R Z1347 u59 59),Z2422,(R Z3926 u114 114),(R Z1347 u59 59)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z1405,Z2623,(R Z4001 u114 114)⟩,⟨Z510,Z1575,(R Z2800 u114 114),Z4103⟩,⟨(R u65 Z834 65),(R Z1901 u69 69),(R u128 Z3291 128),(R u65 Z834 65)⟩,⟨(R u70 Z1099 70),Z2259,Z3690,(R u70 Z1099 70)⟩⟩,⟨⟨(R u6 Z257 6),Z1457,Z2658,Z4031⟩,⟨Z584,(R u65 Z1670 65),Z2846,Z4137⟩,⟨Z925,(R u7 Z1973 7),Z3318,Z925⟩,⟨Z1167,(R (R Z2323 u105 105) u125 125),Z3827,Z1167⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1510,Z2693,Z4061⟩,⟨Z633,Z1760,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),Z4162⟩,⟨Z993,Z2158,Z3390,Z993⟩,⟨Z1301,Z2382,Z3880,Z1301⟩⟩,⟨⟨Z457,Z1534,(R Z2751 u125 125),Z4084⟩,⟨(R u71 Z723 71),Z1841,(R u128 Z3096 128),(R u71 Z723 71)⟩,⟨Z1039,(R (R Z2220 u105 105) u123 123),Z3579,Z1039⟩,⟨(R Z1372 u123 123),(R u128 (R u112 Z2469 112) 128),Z3935,(R Z1372 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1381,(R u112 Z2483 112),Z3958⟩,⟨Z469,Z1544,Z2757,Z4089⟩,⟨(R u71 Z732 71),Z1866,(R u128 Z3199 128),(R u71 Z732 71)⟩,⟨(R Z1051 u69 69),Z2231,Z3613,(R Z1051 u69 69)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1415,(R Z2646 u123 123),Z4012⟩,⟨Z525,Z1587,Z2807,(R Z4116 u114 114)⟩,⟨Z876,(R u70 Z1938 70),(R u128 (R u112 Z3296 112) 128),Z876⟩,⟨(R u7 Z1116 7),Z2264,Z3735,(R u7 Z1116 7)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R Z1476 u125 125),Z2663,(R Z4041 u114 114)⟩,⟨Z610,(R u65 Z1685 65),Z2857,(R Z4150 u114 114)⟩,⟨Z935,(R u71 Z1999 71),Z3333,Z935⟩,⟨Z1214,Z2329,Z3858,Z1214⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1517,(R Z2699 u114 114),Z4068⟩,⟨(R u70 Z668 70),Z1777,(R u58 (R u57 Z2951 57) 58),Z4167⟩,⟨Z1003,(R (R Z2168 u105 105) u122 122),Z3465,Z1003⟩,⟨(R Z1319 u122 122),(R u112 Z2410 112),Z3885,(R Z1319 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1392,(R u121 Z2531 121),Z3968⟩,⟨Z480,Z1553,Z2781,(R Z4095 u114 114)⟩,⟨(R u112 Z778 112),Z1880,(R (R (R Z3232 u59 59) u61 61) u64 64),(R u112 Z778 112)⟩,⟨Z1057,(R u112 Z2250 112),Z3620,Z1057⟩⟩,⟨⟨Z141,Z1422,Z2650,Z4020⟩,⟨Z552,(R u128 Z1617 128),Z2815,Z4126⟩,⟨Z898,(R u70 Z1949 70),(R u128 (R u112 Z3304 112) 128),Z898⟩,⟨(R u71 Z1144 71),Z2285,Z3784,(R u71 Z1144 71)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R Z1480 u125 125),Z2678,Z4045⟩,⟨Z622,Z1730,(R Z2883 u64 64),Z4154⟩,⟨Z945,Z2011,Z3373,Z945⟩,⟨(R u121 Z1252 121),Z2361,Z3862,(R u121 Z1252 121)⟩⟩,⟨⟨(R u65 Z399 65),Z1525,Z2730,Z4073⟩,⟨(R u70 Z677 70),Z1794,(R u58 (R u57 Z2955 57) 58),(R u70 Z677 70)⟩,⟨Z1022,(R (R Z2193 u41 41) u59 59),Z3512,Z1022⟩,⟨(R (R Z1344 u25 25) u59 59),(R u112 Z2415 112),Z3918,(R (R Z1344 u25 25) u59 59)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1402,(R (R Z2615 u49 49) u59 59),Z3976⟩,⟨Z495,Z1571,Z2788,Z4099⟩,⟨(R u65 Z821 65),Z1892,(R (R Z3237 u59 59) u61 61),(R u65 Z821 65)⟩,⟨(R u70 Z1091 70),(R u112 Z2254 112),Z3663,(R u70 Z1091 70)⟩⟩,⟨⟨Z190,(R (R Z1451 u25 25) u61 61),Z2654,Z4028⟩,⟨Z579,(R u128 Z1629 128),Z2835,Z4130⟩,⟨Z913,Z1958,(R u128 Z3308 128),Z913⟩,⟨(R u71 Z1155 71),(R (R Z2302 u41 41) u61 61),Z3803,(R u71 Z1155 71)⟩⟩,⟨⟨(R u71 Z311 71),Z1485,Z2690,Z4053⟩,⟨(R Z630 u69 69),(R Z1745 u114 114),(R u128 Z2896 128),Z4158⟩,⟨Z951,Z2049,Z3384,Z951⟩,⟨(R u121 Z1260 121),(R u112 Z2368 112),Z3873,(R u121 Z1260 121)⟩⟩,⟨⟨Z421,Z1530,(R Z2747 u125 125),Z4077⟩,⟨Z709,Z1828,(R u58 Z3068 58),Z709⟩,⟨Z1034,Z2214,Z3575,Z1034⟩,⟨Z1354,Z2425,Z3928,Z1354⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z1409,Z2624,(R Z4002 u114 114)⟩,⟨Z516,Z1578,(R Z2801 u114 114),(R Z4106 u114 114)⟩,⟨Z840,Z1905,(R u128 Z3292 128),Z840⟩,⟨(R u70 Z1100 70),(R u112 Z2260 112),Z3719,(R u70 Z1100 70)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1460,Z2659,Z4033⟩,⟨Z590,(R u65 Z1673 65),Z2847,Z4138⟩,⟨Z926,(R u7 Z1974 7),Z3319,Z926⟩,⟨Z1172,(R (R Z2325 u105 105) u125 125),Z3828,Z1172⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1512,(R Z2694 u114 114),Z4062⟩,⟨(R u6 Z653 6),Z1763,(R u58 (R u57 Z2947 57) 58),Z4163⟩,⟨Z995,Z2161,Z3405,Z995⟩,⟨Z1307,Z2394,Z3881,Z1307⟩⟩,⟨⟨Z460,Z1535,(R Z2752 u125 125),Z4085⟩,⟨(R u71 Z726 71),Z1847,(R u128 Z3097 128),(R u71 Z726 71)⟩,⟨Z1041,(R Z2221 u123 123),Z3581,Z1041⟩,⟨(R Z1374 u123 123),(R u128 (R u112 Z2471 112) 128),Z3936,(R Z1374 u123 123)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223197 ok2223197)
