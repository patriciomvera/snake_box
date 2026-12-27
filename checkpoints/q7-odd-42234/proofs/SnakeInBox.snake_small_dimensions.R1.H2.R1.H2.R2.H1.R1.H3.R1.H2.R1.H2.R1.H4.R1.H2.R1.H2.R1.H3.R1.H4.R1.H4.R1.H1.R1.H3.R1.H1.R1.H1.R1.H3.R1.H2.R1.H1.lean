import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2438425 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 15906709681) (lf 286739) (lf 286739)) (node (lf 1035927981531660455) (lf 128655746220096) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 69823350956087) (lf 52233044189259)) (node (node (lf 47832447000599) (lf 70927023841345) (lf 47832447000599) (lf 47832447000599)) (lf 12685025453) (lf 9445602263833815416992) (lf 123710025162959)) (node (node (lf 120409073868947) (lf 3195173) (lf 120409073868947) (lf 120409073868947)) (lf 12148056213) (lf 128107668906183) (lf 61029942616103)) (node (node (lf 123708011454621) (lf 126454038577176) (lf 123708011454621) (lf 123708011454621)) (lf 9150418326558640242840) (lf 7449731143) (lf 130857655943338))) (node (node (node (lf 13423149193) (lf 2072825) (lf 13423149193) (lf 13423149193)) (node (lf 101716705222821) (lf 1884262) (lf 101716705222821) (lf 101716705222821)) (lf 106115691372719) (lf 999920078253801626)) (node (node (lf 819742003801809042) (lf 141304358772929) (lf 819742003801809042) (lf 819742003801809042)) (lf 7449600047) (lf 1459208065542299714) (lf 1843297)) (node (node (lf 12684861595) (lf 3309881) (lf 12684861595) (lf 12684861595)) (lf 104465954168982) (lf 58829979623499) (lf 1908841)) (node (node (lf 11476983971) (lf 128654135607336) (lf 11476983971) (lf 11476983971)) (lf 104466222637210) (lf 1513254010252525640) (lf 130307900350637))) (node (node (node (lf 1543675923) (lf 70377133539388) (lf 1543675923) (lf 1543675923)) (node (lf 10994736874783114616866) (lf 136354072559706) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9371810785588483047582) (lf 139103322218715)) (node (node (lf 101715631349911) (lf 3293443) (lf 101715631349911) (lf 101715631349911)) (lf 1369129474381430828) (lf 56630687899719) (lf 123709890896033)) (node (node (lf 6375596059) (lf 3178833) (lf 6375596059) (lf 6375596059)) (lf 35737953542169) (lf 981897982156300482) (lf 15638257865)) (node (node (lf 125905692565667) (lf 139650057355316) (lf 125905692565667) (lf 125905692565667)) (lf 68723839311925) (lf 12470404365078690807826) (lf 69826438291503))) (node (node (node (lf 29139004497941) (lf 70377267773502) (lf 29139004497941) (lf 29139004497941)) (node (lf 1417261) (lf 138553901154406) (lf 1417261) (lf 1417261)) (lf 106115691389089) (lf 69825498701911)) (node (node (lf 1269787) (lf 3326223) (lf 1269787) (lf 1269787)) (lf 3691405347) (lf 963883583378350274) (lf 7181459491)) (node (node (lf 35736342749209) (lf 3285391) (lf 35736342749209) (lf 35736342749209)) (lf 136902151184567) (lf 14832738507) (lf 61030211084363)) (node (node (lf 56628540203047) (lf 1523770) (lf 56628540203047) (lf 56628540203047)) (lf 106115557138589) (lf 136904298930391) (lf 140203773485231)))) (node (node (node (node (lf 1335443) (lf 17248886961) (lf 1335443) (lf 1335443)) (node (lf 31338833174565) (lf 1638472) (lf 31338833174565) (lf 31338833174565)) (lf 34638576148511) (lf 52232909905995)) (node (node (lf 10256777031044749778962) (lf 70926889590881) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 15906349229) (lf 5570601027) (lf 140202833862815)) (node (node (lf 1286173) (lf 3227943) (lf 1286173) (lf 1286173)) (lf 34638307680295) (lf 114912455598217) (lf 495453140528414758)) (node (node (lf 1008911880453079196) (lf 139648178307096) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 34638710399003) (lf 14966989007) (lf 59930565189677))) (node (node (node (lf 147339658756124) (lf 2072757) (lf 147339658756124) (lf 147339658756124)) (node (lf 101716705222793) (lf 2080894) (lf 101716705222793) (lf 101716705222793)) (lf 140200686117023) (lf 1810525)) (node (node (lf 13745439023113) (lf 141304224555201) (lf 13745439023113) (lf 13745439023113)) (lf 16040468655) (lf 125907840311491) (lf 576514084926357536)) (node (node (lf 14832378013) (lf 3277119) (lf 14832378013) (lf 14832378013)) (lf 1515577) (lf 12175328513094859710530) (lf 66527500755017)) (node (node (lf 55528088969251) (lf 100067638165556) (lf 55528088969251) (lf 55528088969251)) (lf 1548349) (lf 14027448521) (lf 15906676941))) (node (node (node (lf 1812127763) (lf 17249050813) (lf 1812127763) (lf 1812127763)) (node (lf 102815948431523) (lf 126458870415456) (lf 102815948431523) (lf 102815948431523)) (lf 35738356228129) (lf 139103322218701)) (node (node (lf 88520954912905) (lf 3211529) (lf 88520954912905) (lf 88520954912905)) (lf 11879702697) (lf 12027736546106405347394) (lf 9445746397716005191840)) (node (node (lf 10805829787) (lf 3277139) (lf 10805829787) (lf 10805829787)) (lf 66524279119897) (lf 1679437) (lf 128108608430249)) (node (node (lf 125906229502117) (lf 1490998) (lf 125906229502117) (lf 125906229502117)) (lf 68723570810909) (lf 47834326425623) (lf 17114718443))) (node (node (node (lf 99516071190675) (lf 141304358887615) (lf 99516071190675) (lf 99516071190675)) (node (lf 7315234859) (lf 139653681234026) (lf 7315234859) (lf 7315234859)) (lf 106115557171361) (lf 52232909938767)) (node (node (lf 50031738707987) (lf 3277077) (lf 50031738707987) (lf 50031738707987)) (lf 92484965266054652776169490) (lf 1035945575865442498) (lf 486445941139456068)) (node (node (lf 53330676293661) (lf 3187075) (lf 53330676293661) (lf 53330676293661)) (lf 106115288703145) (lf 15906513101) (lf 61030076801067)) (node (node (lf 100616656707747) (lf 126456320278586) (lf 100616656707747) (lf 100616656707747)) (lf 9298023808194401697964) (lf 136903762043033) (lf 16040960233)))) (node (node (node (node (lf 1122313) (lf 1071986469257216176) (lf 1122313) (lf 1122313)) (node (lf 3837174995301750325256) (lf 128656283091016) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 69823216672815) (lf 423388948615217178)) (node (node (lf 118207768879251) (lf 17249067261) (lf 118207768879251) (lf 118207768879251)) (lf 3288719399) (lf 3615931174303144902723) (lf 140202699612367)) (node (node (lf 6241361947) (lf 3260715) (lf 6241361947) (lf 6241361947)) (lf 279253966913945638) (lf 128107132035209) (lf 128108608413863)) (node (node (lf 2617548835) (lf 105564391079976) (lf 2617548835) (lf 2617548835)) (lf 279256166205636634) (lf 16040714443) (lf 68726792429613))) (node (node (node (lf 13691617436) (lf 16712016089) (lf 13691617436) (lf 13691617436)) (node (lf 8560081976655523119240) (lf 126458199326806) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 140200551866543) (lf 68725718605901)) (node (node (lf 252215324504653832) (lf 17248821441) (lf 252215324504653832) (lf 252215324504653832)) (lf 12819226791) (lf 125357748953282) (lf 123710025212065)) (node (node (lf 8117414157133615939732) (lf 3195205) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 66524279136309) (lf 129206509478091) (lf 66527500738601)) (node (node (lf 55528894308389) (lf 1474612) (lf 55528894308389) (lf 55528894308389)) (lf 68723839311931) (lf 15101206733) (lf 9298226494919463764140))) (node (node (node (lf 5570256915) (lf 1153060608667254972) (lf 5570256915) (lf 5570256915)) (node (lf 129204361715875) (lf 139653010145376) (lf 129204361715875) (lf 129204361715875)) (lf 4722659250934311747616) (lf 1135028616763637916)) (node (node (lf 101715631349897) (lf 3260685) (lf 101715631349897) (lf 101715631349897)) (lf 12953460909) (lf 127007083520195) (lf 6913040483)) (node (node (lf 10671579287) (lf 3342685) (lf 10671579287) (lf 10671579287)) (lf 66524279021593) (lf 5436448837) (lf 128108474212521)) (node (node (lf 1026919682631049378) (lf 125356540198966) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 106115557187757) (lf 51682885550102) (lf 16040911055))) (node (node (node (lf 98966248267922) (lf 140754603065534) (lf 98966248267922) (lf 98966248267922)) (lf 4094009381) (lf 141300197728417) (lf 69825364451359)) (node (node (lf 102815008792731) (lf 3162395) (lf 102815008792731) (lf 102815008792731)) (lf 270246767524986916) (lf 468414498119122952) (lf 15638241477)) (node (node (lf 10625756967207516225564) (lf 100065759117336) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 136901614280857) (lf 8707854109071898132676) (lf 495454789460115498)) (node (node (lf 127005875314855) (lf 139650460008506) (lf 127005875314855) (lf 127005875314855)) (lf 9298023808193998979228) (lf 136903761928345) (lf 17248936169)))) (node (node (node (node (lf 145140367032329) (lf 811091) (lf 145140367032329) (lf 145140367032329)) (node (lf 92919941079177) (lf 1753174) (lf 92919941079177) (lf 92919941079177)) (lf 106115691405495) (lf 122610379350171)) (node (node (lf 100615985488019) (lf 141304358969569) (lf 100615985488019) (lf 100615985488019)) (lf 4228243499) (lf 111063963566275) (lf 8265145767599913156766)) (node (node (lf 6241361941) (lf 3309873) (lf 6241361941) (lf 6241361941)) (lf 105015777091735) (lf 8560262138234951729288) (lf 1071984270166769830)) (node (node (lf 3422871587) (lf 119858042454056) (lf 3422871587) (lf 3422871587)) (lf 105016045559963) (lf 8781650092566125297862) (lf 16980484331))) (node (node (node (lf 1695903) (lf 2072701) (lf 1695903) (lf 1695903)) (node (lf 1400875) (lf 139652339056726) (lf 1400875) (lf 1400875)) (lf 7084410014100092207262) (lf 12839366271999406604316)) (node (node (lf 84122774184073) (lf 3195139) (lf 84122774184073) (lf 84122774184073)) (lf 1450033) (lf 47833655337027) (lf 123709890961617)) (node (node (lf 4228128799) (lf 3227975) (lf 4228128799) (lf 4228128799)) (lf 31339772715033) (lf 120410416439491) (lf 15638257893)) (node (node (lf 95119098552483) (lf 126455917625396) (lf 95119098552483) (lf 95119098552483)) (lf 68723570860077) (lf 5839151171) (lf 61030076833839))) (node (node (node (lf 10403111059) (lf 70927023595583) (lf 10403111059) (lf 10403111059)) (node (lf 1053937981860438178) (lf 138553766936676) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 106115691421873) (lf 53332690034767)) (node (node (lf 7969822190145161576596) (lf 3211535) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3959857203) (lf 118211393151171) (lf 7181492323)) (node (node (lf 14966579351) (lf 3178857) (lf 14966579351) (lf 14966579351)) (lf 101717107974297) (lf 7315497029) (lf 136904835670185)) (node (node (lf 30239724216359) (lf 138550679928886) (lf 30239724216359) (lf 30239724216359)) (lf 103916399665309) (lf 118761685827734) (lf 140203773485287))) (node (node (node (lf 30238247673875) (lf 140203706269886) (lf 30238247673875) (lf 30238247673875)) (lf 11611234469) (lf 9445602264933595545776) (lf 123710025195735)) (node (node (lf 120409073885339) (lf 3178785) (lf 120409073885339) (lf 120409073885339)) (lf 270246767524872212) (lf 119310502125765) (lf 130307497435301)) (node (node (lf 123705863954585) (lf 117657945423896) (lf 123705863954585) (lf 123705863954585)) (lf 136901614182553) (lf 7449747535) (lf 130857723322570)) (node (node (lf 127005875364007) (lf 119859653066816) (lf 127005875364007) (lf 127005875364007)) (lf 35738356244511) (lf 1117012018962432152) (lf 17248936113))))) (node (node (node (node (node (lf 548883) (lf 17248919729) (lf 548883) (lf 548883)) (node (lf 1035927981531652258) (lf 136352327729216) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 69823350956079) (lf 52233044189211)) (node (node (lf 47832446984211) (lf 70927023808609) (lf 47832446984211) (lf 47832446984211)) (lf 15906250925) (lf 1597507) (lf 140202833862871)) (node (node (lf 837756402579759250) (lf 3227941) (lf 837756402579759250) (lf 837756402579759250)) (lf 846777897163456660) (lf 128106595147913) (lf 61029808365607)) (node (node (lf 123708011454617) (lf 128653061865496) (lf 123708011454617) (lf 123708011454617)) (lf 9150449853405299277976) (lf 7449862223) (lf 1941613))) (node (node (node (lf 368669) (lf 2040037) (lf 368669) (lf 368669)) (node (lf 97318121808009) (lf 1917034) (lf 97318121808009) (lf 97318121808009)) (lf 106115691372703) (lf 122060556427418)) (node (node (lf 963857191877664914) (lf 17249050873) (lf 963857191877664914) (lf 963857191877664914)) (lf 11879702699) (lf 1459221259950268482) (lf 53332690051105)) (node (node (lf 14832345243) (lf 3277117) (lf 14832345243) (lf 14832345243)) (lf 101167352037526) (lf 58829979639883) (lf 66527500755045)) (node (node (lf 93469629776035) (lf 136350717116456) (lf 93469629776035) (lf 93469629776035)) (lf 855787295844155546) (lf 1513262256791076940) (lf 139104127639757))) (node (node (node (lf 1812111379) (lf 68726725247036) (lf 1812111379) (lf 1812111379)) (node (lf 10994736881380318609451) (lf 138553095848026) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 9371806279240076607646) (lf 123709890977949)) (node (node (lf 119307817394327) (lf 3326211) (lf 119307817394327) (lf 119307817394327)) (lf 106114751783085) (lf 56630687883331) (lf 123709622460577)) (node (node (lf 4228112407) (lf 3211601) (lf 4228112407) (lf 4228112407)) (lf 66524816023605) (lf 1053955576194228418) (lf 15638257833)) (node (node (lf 125906229436579) (lf 102266795671606) (lf 125906229436579) (lf 125906229436579)) (lf 68723839311917) (lf 1761367) (lf 13503516619794991923246))) (node (node (node (lf 1243008891927830546) (lf 576530578674532414) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 3288703019) (lf 139653412798566) (lf 3288703019) (lf 3288703019)) (lf 106115691323553) (lf 53332690001951)) (node (node (lf 50029725442067) (lf 3178773) (lf 50029725442067) (lf 50029725442067)) (lf 3691405331) (lf 1035941177416278210) (lf 1876069)) (node (node (lf 53328528793625) (lf 3309935) (lf 53328528793625) (lf 53328528793625)) (lf 101717107875993) (lf 15906480331) (lf 61030211084331)) (node (node (lf 10846928735012546469922) (lf 117660227125306) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 139101174472877) (lf 123709622509721) (lf 140203773452495)))) (node (node (node (node (lf 1597587) (lf 15638077617) (lf 1597587) (lf 1597587)) (node (lf 22542605918217) (lf 123158724870216) (lf 22542605918217) (lf 22542605918217)) (lf 69823216705591) (lf 52232909905947)) (node (node (lf 10256777044239291965458) (lf 70926889590849) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 8707709976289488486564) (lf 5033746499) (lf 122610245099727)) (node (node (lf 2214830107) (lf 3309863) (lf 2214830107) (lf 2214830107)) (lf 34638307680279) (lf 128107668906181) (lf 468430992672604198)) (node (node (lf 1008911880453079192) (lf 98967321215016) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 33539064487963) (lf 16040730831) (lf 68726792478797))) (node (node (node (lf 1417373) (lf 1876149) (lf 1417373) (lf 1417373)) (node (lf 128105521225897) (lf 119861129461846) (lf 128105521225897) (lf 128105521225897)) (lf 105015911309487) (lf 53332555817037)) (node (node (lf 18143619768329) (lf 17249018081) (lf 18143619768329) (lf 18143619768329)) (lf 11745452199) (lf 125907840344261) (lf 576514084926259232)) (node (node (lf 12684861589) (lf 3309887) (lf 12684861589) (lf 12684861589)) (lf 35737953558581) (lf 12175328519692063703115) (lf 66527500754985)) (node (node (lf 55528894275619) (lf 102266661453876) (lf 55528894275619) (lf 55528894275619)) (lf 35738222026805) (lf 15101206735) (lf 15906676909))) (node (node (node (lf 3422740499) (lf 16980484317) (lf 3422740499) (lf 3422740499)) (node (lf 129204227498147) (lf 128657893703776) (lf 129204227498147) (lf 129204227498147)) (lf 35738356162593) (lf 139103322218653)) (node (node (lf 119307817394325) (lf 3178765) (lf 119307817394325) (lf 119307817394325)) (lf 12953460911) (lf 12027736550504854511682) (lf 9445746397716005126304)) (node (node (lf 10805829783) (lf 3178845) (lf 10805829783) (lf 10805829783)) (lf 35737953443865) (lf 5167996997) (lf 16712016101)) (node (node (lf 810742502202319010) (lf 117659958689846) (lf 810742502202319010) (lf 810742502202319010)) (lf 95507501207548606221221916) (lf 51682885648454) (lf 16040943823))) (node (node (node (lf 99516339626131) (lf 141304358756543) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288703013) (lf 138555109113976) (lf 3288703013) (lf 3288703013)) (lf 141300197728441) (lf 69825364451415)) (node (node (lf 10404224882845128286226) (lf 3211543) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1482805) (lf 1646665) (lf 486445941139456036)) (node (node (lf 53330676293657) (lf 3219847) (lf 53330676293657) (lf 53330676293657)) (lf 106115288703129) (lf 14832738501) (lf 495455339820105802)) (node (node (lf 127004935774371) (lf 128655343566906) (lf 127004935774371) (lf 127004935774371)) (lf 9298023808194401697948) (lf 136904298930377) (lf 17248936173)))) (node (node (node (node (lf 40134926082057) (lf 1153052362329948336) (lf 40134926082057) (lf 40134926082057)) (node (lf 3837174995301750308872) (lf 136352864600136) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 69823216672799) (lf 414381199000682522)) (node (node (lf 100615985504407) (lf 141304359002337) (lf 100615985504407) (lf 100615985504407)) (lf 4228259887) (lf 13356277955) (lf 140202699612319)) (node (node (lf 4093911069) (lf 3309867) (lf 4093911069) (lf 4093911069)) (lf 279253966913945622) (lf 8560262142083443769540) (lf 131407143297191)) (node (node (lf 2885984291) (lf 109962437656616) (lf 2885984291) (lf 2885984291)) (lf 270248416591036442) (lf 14966972615) (lf 13429720636300764741676))) (node (node (node (lf 385055) (lf 16712016057) (lf 385055) (lf 385055)) (node (lf 8560118005452542083208) (lf 128657222615126) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 140200551866527) (lf 68725718605853)) (node (node (lf 252219172996694024) (lf 9482770506747171569856) (lf 252219172996694024) (lf 252219172996694024)) (lf 16040452263) (lf 125358017388738) (lf 141302345490641)) (node (node (lf 1302559) (lf 3227973) (lf 1302559) (lf 1302559)) (lf 35737953558569) (lf 120410282221763) (lf 57731139051561)) (node (node (lf 55528894341157) (lf 117659824472116) (lf 55528894341157) (lf 55528894341157)) (lf 33539064504365) (lf 15101206729) (lf 1957999))) (node (node (node (lf 3025491222364862709779) (lf 2089087) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 129205167055019) (lf 126459138850916) (lf 129205167055019) (lf 129205167055019)) (lf 4722659250934043246624) (lf 1135030266232406172)) (node (node (lf 119309428072601) (lf 3293453) (lf 119309428072601) (lf 119309428072601)) (lf 12953460905) (lf 118211393167559) (lf 7181475939)) (node (node (lf 12819095707) (lf 3277151) (lf 12819095707) (lf 12819095707)) (lf 94298575369917379513745432) (lf 6241787981) (lf 16712016073)) (node (node (lf 1026919682631073957) (lf 126456051843126) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 106115557187741) (lf 122609976533143) (lf 16040911023))) (node (node (node (lf 98966516703378) (lf 140754602934462) (lf 98966516703378) (lf 98966516703378)) (lf 7315234853) (lf 141300197695665) (lf 69825364418639)) (node (node (lf 120407194837147) (lf 3195163) (lf 120407194837147) (lf 120407194837147)) (lf 270246767524986900) (lf 468418346611163144) (lf 15638241445)) (node (node (lf 106113677910173) (lf 102264782405656) (lf 106113677910173) (lf 106113677910173)) (lf 106115288604825) (lf 1695823) (lf 131407546245323)) (node (node (lf 100617059360931) (lf 109964048269376) (lf 100617059360931) (lf 100617059360931)) (lf 1564735) (lf 1117015867454570696) (lf 16040927441)))) (node (node (node (node (lf 110512261243017) (lf 811059) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716705222823) (lf 1785946) (lf 101716705222823) (lf 101716705222823)) (lf 106115691405487) (lf 121510733373595)) (node (node (lf 118208171532435) (lf 141304358969537) (lf 118208171532435) (lf 118208171532435)) (lf 7449468971) (lf 1613893) (lf 9371954918371161129118)) (node (node (lf 6241624093) (lf 3195187) (lf 6241624093) (lf 6241624093)) (lf 101717107859607) (lf 8560262142083443769480) (lf 127558852591782)) (node (node (lf 3615787041520735256611) (lf 123156577386536) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 103916399583387) (lf 1712209) (lf 15906726093))) (node (node (node (lf 1695919) (lf 68726792364093) (lf 1695919) (lf 1695919)) (node (lf 58827831894059) (lf 123159932829786) (lf 58827831894059) (lf 58827831894059)) (lf 9371810785588751548590) (lf 105181121531399715726917660)) (node (node (lf 101715094462613) (lf 3219847) (lf 101715094462613) (lf 101715094462613)) (lf 35737416622121) (lf 56629748359235) (lf 141302345474265)) (node (node (lf 6375612447) (lf 3162443) (lf 6375612447) (lf 6375612447)) (lf 66524279136297) (lf 129206509461699) (lf 128108608659657)) (node (node (lf 99517145063587) (lf 128654940913716) (lf 99517145063587) (lf 99517145063587)) (lf 68723570860061) (lf 5839151123) (lf 69826438324303))) (node (node (node (lf 84672462880915) (lf 69826438225983) (lf 84672462880915) (lf 84672462880915)) (node (lf 1053944579064430763) (lf 139653278580836) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 106115691421857) (lf 69825498701915)) (node (node (lf 7969822186296669536392) (lf 3244303) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3557187619) (lf 127007486173379) (lf 6913024067)) (node (node (lf 14966841503) (lf 3195245) (lf 14966841503) (lf 14966841503)) (lf 136901614297269) (lf 7315628109) (lf 9150634525732254580904)) (node (node (lf 56628003282983) (lf 139650191573046) (lf 56628003282983) (lf 56628003282983)) (lf 139100906021037) (lf 999917878962077846) (lf 131407411994831))) (node (node (node (lf 47830433718291) (lf 2105473) (lf 47830433718291) (lf 47830433718291)) (lf 12684992683) (lf 9445602264933595545760) (lf 123710025195727)) (node (node (lf 102815008776339) (lf 3211553) (lf 102815008776339) (lf 102815008776339)) (lf 12685090997) (lf 128106595147973) (lf 15369543845)) (node (node (lf 123708011454623) (lf 119856968712216) (lf 123708011454623) (lf 123708011454623)) (lf 7084382990303170461848) (lf 6375989323) (lf 130857723322538)) (node (node (lf 819750800968704162) (lf 123158187999296) (lf 819750800968704162) (lf 819750800968704162)) (lf 69823350956091) (lf 1117015867454455960) (lf 16040730801))))) (node (node (node (node (node (lf 548899) (lf 15906513073) (lf 548899) (lf 548899)) (node (lf 1384489) (lf 138551351017536) (lf 1384489) (lf 1384489)) (lf 69823350956063) (lf 51133398278219)) (node (node (lf 47832447049751) (lf 70927023808577) (lf 47832447049751) (lf 47832447049751)) (lf 12684992677) (lf 4765294659) (lf 123710025162911)) (node (node (lf 981871590655615122) (lf 3309861) (lf 981871590655615122) (lf 981871590655615122)) (lf 1499191) (lf 119311039013061) (lf 61029808136231)) (node (node (lf 864779649745649816) (lf 136349643374616) (lf 864779649745649816) (lf 864779649745649816)) (lf 1531963) (lf 14027448523) (lf 68726792478821))) (node (node (node (lf 630813) (lf 2039989) (lf 630813) (lf 630813)) (node (lf 128105521160357) (lf 2031736) (lf 128105521160357) (lf 128105521160357)) (lf 140200686117047) (lf 120960977551514)) (node (node (lf 963870386419851410) (lf 17249050849) (lf 963870386419851410) (lf 963870386419851410)) (lf 11879702695) (lf 112713432342723) (lf 53332555735073)) (node (node (lf 10805813397) (lf 3162431) (lf 10805813397) (lf 10805813397)) (lf 855785096552431766) (lf 58829979607107) (lf 57731273498697)) (node (node (lf 1351717) (lf 138549740404776) (lf 1351717) (lf 1351717)) (lf 103366643761306) (lf 114912858317001) (lf 139104127639725))) (node (node (node (lf 3422724115) (lf 17249050861) (lf 3422724115) (lf 3422724115)) (node (lf 102816082665643) (lf 139652607492186) (lf 102816082665643) (lf 102816082665643)) (lf 1581121) (lf 139103053766861)) (node (node (lf 101715094462601) (lf 3350935) (lf 101715094462601) (lf 101715094462601)) (lf 11879702701) (lf 56630687948871) (lf 9445746397716005191888)) (node (node (lf 6375596055) (lf 3293521) (lf 6375596055) (lf 6375596055)) (lf 31339638497305) (lf 1053962173398221003) (lf 136904835915977)) (node (node (lf 99517413531813) (lf 105565330604086) (lf 99517413531813) (lf 99517413531813)) (lf 68723839311901) (lf 52232641470535) (lf 13503584176538449985582))) (node (node (node (lf 1243022086335799314) (lf 69826371108926) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 3020251173) (lf 136355146301546) (lf 3020251173) (lf 3020251173)) (lf 141300197744801) (lf 69825498701903)) (node (node (lf 50031738724379) (lf 3195157) (lf 50031738724379) (lf 50031738724379)) (lf 3959840803) (lf 1035945575462789314) (lf 59930162520101)) (node (node (lf 53330676293663) (lf 3342703) (lf 53330676293663) (lf 53330676293663)) (lf 136901614297257) (lf 14027432133) (lf 59930565173323)) (node (node (lf 10847144907794660253730) (lf 123157785346106) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 139101174472861) (lf 136903762043081) (lf 140203773452463)))) (node (node (node (node (lf 1597603) (lf 1153052362330144976) (lf 1597603) (lf 1597603)) (node (lf 3837174995301750325284) (lf 125357748158536) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 69823216705583) (lf 423388948615282762)) (node (node (lf 87421443301523) (lf 70926889394241) (lf 87421443301523) (lf 87421443301523)) (lf 1433647) (lf 5570617411) (lf 140202699612375)) (node (node (lf 1946378261) (lf 3162411) (lf 1946378261) (lf 1946378261)) (lf 30239992635415) (lf 128106595131529) (lf 495453140528185382)) (node (node (lf 1008911880453062808) (lf 100066832859176) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 34638576115755) (lf 13893198023) (lf 68726792478765))) (node (node (node (lf 1679517) (lf 138555109966004) (lf 1679517) (lf 1679517)) (node (lf 6789194545579406164104) (lf 123159664394326) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 105015911309471) (lf 68725987057755)) (node (node (lf 18143619751945) (lf 17249018049) (lf 18143619751945) (lf 18143619751945)) (lf 12819226795) (lf 112163609419970) (lf 576514084792041504)) (node (node (lf 14832345237) (lf 3350935) (lf 14832345237) (lf 14832345237)) (lf 31339772813353) (lf 113813212455107) (lf 57731273269289)) (node (node (lf 29140078370853) (lf 105565196386356) (lf 29140078370853) (lf 29140078370853)) (lf 35738222026797) (lf 123709085556937) (lf 16980484301))) (node (node (node (lf 5570224147) (lf 16980484285) (lf 5570224147) (lf 5570224147)) (node (lf 129205167038635) (lf 136354475212896) (lf 129205167038635) (lf 129205167038635)) (lf 35738221944865) (lf 1135030266232520908)) (node (node (lf 101715094446217) (lf 3195149) (lf 101715094446217) (lf 101715094446217)) (lf 106114751766697) (lf 113812943986883) (lf 9445746397715736690848)) (node (node (lf 12819112095) (lf 3195229) (lf 12819112095) (lf 12819112095)) (lf 66524816023593) (lf 6241755211) (lf 15638241481)) (node (node (lf 1026915284316102818) (lf 119858981978166) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 95509714830349899919622172) (lf 51682885648406) (lf 16040943791))) (node (node (node (lf 99516339658901) (lf 140203773386943) (lf 99516339658901) (lf 99516339658901)) (node (lf 4094042157) (lf 139654620758136) (lf 4094042157) (lf 4094042157)) (lf 106115557105825) (lf 52232909938719)) (node (node (lf 10404368998033204142098) (lf 3227927) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 33538661834789) (lf 44535120453701) (lf 468429893160960036)) (node (node (lf 10625612834976808796184) (lf 92369177608216) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 136902151184565) (lf 15906480325) (lf 495455339820105770)) (node (node (lf 100617059377319) (lf 136351925076026) (lf 100617059377319) (lf 100617059377319)) (lf 9298023808194401632412) (lf 123709622395033) (lf 16040960209)))) (node (node (node (node (lf 145138219417609) (lf 1153052362061512880) (lf 145138219417609) (lf 145138219417609)) (node (lf 97318121824421) (lf 138551887888456) (lf 97318121824421) (lf 97318121824421)) (lf 96111964126363120197550110) (lf 423388398255423514)) (node (node (lf 118208171548823) (lf 141304359002305) (lf 118208171548823) (lf 118208171548823)) (lf 7449485359) (lf 13624713411) (lf 140202699579599)) (node (node (lf 6241394717) (lf 3178801) (lf 6241394717) (lf 6241394717)) (lf 252231819058266134) (lf 7969930299079227113608) (lf 130857454854342)) (node (node (lf 6644080675) (lf 1376296) (lf 6644080675) (lf 6644080675)) (lf 279255615845777434) (lf 16040714439) (lf 13429788191944845393964))) (node (node (node (lf 148439304618014) (lf 16711884985) (lf 148439304618014) (lf 148439304618014)) (node (lf 8560118009301034123400) (lf 136353804124246) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 140200551833775) (lf 68725987057741)) (node (node (lf 252219172996677640) (lf 3162371) (lf 252219172996677640) (lf 252219172996677640)) (lf 16040583343) (lf 125358017413317) (lf 123710025113761)) (node (node (lf 2214846491) (lf 3342661) (lf 2214846491) (lf 2214846491)) (lf 35737953558553) (lf 129206375243971) (lf 66527500509225)) (node (node (lf 10773132750418941878306) (lf 123157382692916) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 33539064504349) (lf 1008921229322191048) (lf 69826438324327))) (node (node (node (lf 10134659219) (lf 70927023726687) (lf 10134659219) (lf 10134659219)) (node (lf 129205167022243) (lf 128658162139236) (lf 129205167022243) (lf 129205167022243)) (lf 4722659249834531618848) (lf 1826911)) (node (node (lf 6789122479188201341064) (lf 3326221) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 864788446912544936) (lf 127007486189767) (lf 6778806339)) (node (node (lf 14966579355) (lf 3318163) (lf 14966579355) (lf 14966579355)) (lf 106115288719541) (lf 7315529805) (lf 16712016041)) (node (node (lf 1368103) (lf 128655075131446) (lf 1368103) (lf 1368103)) (lf 139101174472891) (lf 122060287959238) (lf 17114718415))) (node (node (node (lf 98966516727957) (lf 1153061708313116862) (lf 98966516727957) (lf 98966516727957)) (lf 7315365933) (lf 141300197630113) (lf 69825364418591)) (node (node (lf 102814874558611) (lf 3244315) (lf 102814874558611) (lf 102814874558611)) (lf 252230719546621972) (lf 468418346611146760) (lf 128108474179749)) (node (node (lf 123705863954589) (lf 105563317338136) (lf 123705863954589) (lf 123705863954589)) (lf 136902151184553) (lf 5436465223) (lf 130307900137643)) (node (node (lf 127005338427555) (lf 1572928) (lf 127005338427555) (lf 127005338427555)) (lf 35738356244535) (lf 1008925627905540248) (lf 16040927409)))) (node (node (node (node (lf 11275534473) (lf 679987) (lf 11275534473) (lf 11275534473)) (node (lf 97318121824393) (lf 1835104) (lf 97318121824393) (lf 97318121824393)) (lf 106115691405471) (lf 122610245001371)) (node (node (lf 118209782145171) (lf 17249067233) (lf 118209782145171) (lf 118209782145171)) (lf 4228243495) (lf 55530236715075) (lf 9371954918370892693662)) (node (node (lf 10805813403) (lf 3178809) (lf 10805813403) (lf 10805813403)) (lf 105015642742935) (lf 8560262142083443753096) (lf 1071984270166769830)) (node (node (lf 11208532131) (lf 125355600674856) (lf 11208532131) (lf 11208532131)) (lf 105015911211163) (lf 53331750412365) (lf 15906726061))) (node (node (node (lf 13825851550) (lf 70377133670492) (lf 13825851550) (lf 13825851550)) (node (lf 58827831861283) (lf 125358956118106) (lf 58827831861283) (lf 58827831861283)) (lf 9371810785588751548574) (lf 12839492372788972978204)) (node (node (lf 119307280507029) (lf 3227907) (lf 119307280507029) (lf 119307280507029)) (lf 35737416605737) (lf 47834058006599) (lf 123709890961569)) (node (node (lf 2080595991) (lf 3195211) (lf 2080595991) (lf 2080595991)) (lf 66524279136281) (lf 129207314800843) (lf 128108608659625)) (node (node (lf 125905424130211) (lf 136351522422836) (lf 125905424130211) (lf 125905424130211)) (lf 35738221977645) (lf 6107586627) (lf 69826438324271))) (node (node (node (lf 1220629) (lf 70377267904606) (lf 1220629) (lf 1220629)) (node (lf 1053944578930204834) (lf 128658296356966) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 141300197744829) (lf 53332690034719)) (node (node (lf 7969822190145161576584) (lf 3260687) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3557187603) (lf 127008023044291) (lf 6913024035)) (node (node (lf 8191210140627843104918) (lf 3309933) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115288719529) (lf 14027432139) (lf 1925227)) (node (node (lf 56628540153895) (lf 105565599039546) (lf 56628540153895) (lf 56628540153895)) (lf 139100906021021) (lf 122060220711062) (lf 131407411994799))) (node (node (node (lf 30238650343447) (lf 70927023841401) (lf 30238650343447) (lf 30238650343447)) (lf 15906218155) (lf 9445602264933595480224) (lf 140202833862875)) (node (node (lf 120407194820755) (lf 3277089) (lf 120407194820755) (lf 120407194820755)) (lf 103915996881045) (lf 119311039013063) (lf 1062977070777794724)) (node (node (lf 106113677893785) (lf 123155503644696) (lf 106113677893785) (lf 106113677893785)) (lf 9150449853405433594024) (lf 7449731147) (lf 1071986469458493610)) (node (node (lf 1035923583082487970) (lf 125357211287616) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 35738356211759) (lf 1794139) (lf 17248919785))))) (node (node (node (node (node (lf 141841429446674) (lf 17248886993) (lf 141841429446674) (lf 141841429446674)) (node (lf 26940786663461) (lf 139650862661696) (lf 26940786663461) (lf 26940786663461)) (lf 34638576148527) (lf 51133398278171)) (node (node (lf 10256632915856673923090) (lf 70927023611969) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 15906218149) (lf 5033730115) (lf 140202833862863)) (node (node (lf 981886983952621714) (lf 3211559) (lf 981886983952621714) (lf 981886983952621714)) (lf 34638441930775) (lf 128107132035269) (lf 495453140528414790)) (node (node (lf 1008894837821505688) (lf 138548666662936) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 34638710399019) (lf 14027448519) (lf 59930565189709))) (node (node (node (lf 630829) (lf 2072805) (lf 630829) (lf 630829)) (node (lf 128104447385737) (lf 2064508) (lf 128104447385737) (lf 128104447385737)) (lf 140200686117039) (lf 122060489179290)) (node (node (lf 1253401) (lf 17249050817) (lf 1253401) (lf 1253401)) (lf 12819243183) (lf 125907571876035) (lf 576514084926357584)) (node (node (lf 12684894365) (lf 3211583) (lf 12684894365) (lf 12684894365)) (lf 104465886920854) (lf 12175256455500821782594) (lf 57731273498665)) (node (node (lf 29139809902627) (lf 139649252048936) (lf 29139809902627) (lf 29139809902627)) (lf 104466155389082) (lf 14027448525) (lf 16980484325))) (node (node (node (lf 5570207763) (lf 17249050845) (lf 5570207763) (lf 5570207763)) (node (lf 129204361732267) (lf 125359358771296) (lf 129204361732267) (lf 129204361732267)) (lf 35738356260897) (lf 139103053766813)) (node (node (lf 119309428007063) (lf 3178761) (lf 119309428007063) (lf 119309428007063)) (lf 106114751783081) (lf 12027664488512367419458) (lf 8302034753247350751392)) (node (node (lf 6375858207) (lf 3342673) (lf 6375858207) (lf 6375858207)) (lf 66524279119913) (lf 1053962173398212802) (lf 136904835915945)) (node (node (lf 125905692598437) (lf 109963377180726) (lf 125905692598437) (lf 125905692598437)) (lf 68723570810925) (lf 52232641470487) (lf 16040943847))) (node (node (node (lf 86321931657363) (lf 141304358887647) (lf 86321931657363) (lf 86321931657363)) (node (lf 4094009387) (lf 138554169589866) (lf 4094009387) (lf 4094009387)) (lf 106115557171377) (lf 69825498701855)) (node (node (lf 50031738740763) (lf 3227925) (lf 50031738740763) (lf 50031738740763)) (lf 3959840787) (lf 1035945575865450695) (lf 59930162274341)) (node (node (lf 35736342732825) (lf 3252619) (lf 35736342732825) (lf 35736342732825)) (lf 136901614297241) (lf 14832771277) (lf 59930565173291)) (node (node (lf 96218610196643) (lf 125356808634426) (lf 96218610196643) (lf 96218610196643)) (lf 7084401006900703232156) (lf 119311441666201) (lf 9372022478413690945710)))) (node (node (node (node (lf 13020446866) (lf 1153052362330144944) (lf 13020446866) (lf 13020446866)) (node (lf 3837174991453258285064) (lf 126457259802696) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 69823216705567) (lf 423388948615282714)) (node (node (lf 100615582834835) (lf 70926620958785) (lf 100615582834835) (lf 100615582834835)) (lf 3288719403) (lf 6644359235) (lf 122610245099679)) (node (node (lf 4093878299) (lf 3195179) (lf 4093878299) (lf 4093878299)) (lf 34638307581975) (lf 128107668971721) (lf 495452590436827174)) (node (node (lf 1335331) (lf 102265856147496) (lf 1335331) (lf 1335331)) (lf 279256166205636650) (lf 14966972619) (lf 68726792429645))) (node (node (node (lf 1679533) (lf 2039929) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034123428) (lf 125358687682646) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 140200551866551) (lf 53332555816989)) (node (node (lf 252219172996694036) (lf 141303956119745) (lf 252219172996694036) (lf 252219172996694036)) (lf 16040452267) (lf 1026932878649893058) (lf 123710025212113)) (node (node (lf 14832607389) (lf 3178821) (lf 14832607389) (lf 14832607389)) (lf 31339772813337) (lf 120410416455883) (lf 66527500738633)) (node (node (lf 55528357437477) (lf 109963242962996) (lf 55528357437477) (lf 55528357437477)) (lf 35738222026781) (lf 14027432137) (lf 16980484269))) (node (node (node (lf 3422773267) (lf 16980353213) (lf 3422773267) (lf 3422773267)) (node (lf 102816082649251) (lf 138553498501216) (lf 102816082649251) (lf 102816082649251)) (lf 4722659250934311747632) (lf 1135030266232520860)) (node (node (lf 119309428007061) (lf 3244301) (lf 119309428007061) (lf 119309428007061)) (lf 11879686313) (lf 118210990497987) (lf 9445746396616225063072)) (node (node (lf 14966595743) (lf 3277149) (lf 14966595743) (lf 14966595743)) (lf 66524816023577) (lf 7315497035) (lf 15638241449)) (node (node (lf 1026919682362613922) (lf 123157516910646) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 106115557187765) (lf 47834259308566) (lf 17114718439))) (node (node (node (lf 85772108734610) (lf 140754603065566) (lf 85772108734610) (lf 85772108734610)) (node (lf 7315267629) (lf 139654889193596) (lf 7315267629) (lf 7315267629)) (lf 141300197728433) (lf 69825364451407)) (node (node (lf 87421711769747) (lf 3277079) (lf 87421711769747) (lf 87421711769747)) (lf 33538661720085) (lf 468418346611163204) (lf 15906709733)) (node (node (lf 10625756950164884652056) (lf 98966247473176) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 101716973658265) (lf 15906611405) (lf 486447590205374506)) (node (node (lf 127005338443943) (lf 138550948364346) (lf 127005338443943) (lf 127005338443943)) (lf 9298010295745849426076) (lf 136904298930329) (lf 16040960177)))) (node (node (node (node (lf 145140366901257) (lf 1153051262549885104) (lf 145140366901257) (lf 145140366901257)) (node (lf 101716168335525) (lf 139651399532616) (lf 101716168335525) (lf 101716168335525)) (lf 96114251527134608856825886) (lf 122610379350219)) (node (node (lf 118209782161559) (lf 17249067257) (lf 118209782161559) (lf 118209782161559)) (lf 3154468903) (lf 13624729795) (lf 140202699579551)) (node (node (lf 4093878293) (lf 3244337) (lf 4093878293) (lf 4093878293)) (lf 279253966913847318) (lf 8560226109437932765320) (lf 130857454854310)) (node (node (lf 2886000675) (lf 117659019165736) (lf 2886000675) (lf 2886000675)) (lf 105016045559979) (lf 16040845519) (lf 15906726117))) (node (node (node (lf 1433759) (lf 1153058409375531192) (lf 1433759) (lf 1433759)) (node (lf 8560118009301034107016) (lf 138552827412566) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 140200551833759) (lf 68725987057693)) (node (node (lf 88520954929301) (lf 3187075) (lf 88520954929301) (lf 88520954929301)) (lf 8781505959783715651750) (lf 1630279) (lf 141302345490593)) (node (node (lf 2214846487) (lf 3162439) (lf 2214846487) (lf 2214846487)) (lf 66524816023607) (lf 129207314784459) (lf 13282128667113555558440)) (node (node (lf 10773348923201055662114) (lf 125356405981236) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 68723570860085) (lf 6107619411) (lf 61030076833871))) (node (node (node (lf 10403094675) (lf 70927023726655) (lf 10403094675) (lf 10403094675)) (node (lf 837765199746654370) (lf 136354743648356) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115691421881) (lf 53332690034775)) (node (node (lf 7969714099905612644488) (lf 3162383) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3691421747) (lf 127008023060679) (lf 6778806307)) (node (node (lf 12819095703) (lf 3342687) (lf 12819095703) (lf 12819095703)) (lf 101717107974313) (lf 6241755205) (lf 15638012073)) (node (node (lf 56627600613411) (lf 136351656640566) (lf 56627600613411) (lf 56627600613411)) (lf 103916399665325) (lf 122060287959190) (lf 17114718383))) (node (node (node (lf 1237015) (lf 1153061708313116862) (lf 1237015) (lf 1237015)) (lf 11879686315) (lf 7121298999747529801888) (lf 105784551419033653416149022)) (node (node (lf 120407060603027) (lf 3277083) (lf 120407060603027) (lf 120407060603027)) (lf 270245118056103956) (lf 114912455614661) (lf 15906676933)) (node (node (lf 106113677910169) (lf 1245208) (lf 106113677910169) (lf 106113677910169)) (lf 136902151184537) (lf 6376005711) (lf 131407411765419)) (node (node (lf 127005875298467) (lf 117660629778496) (lf 127005875298467) (lf 127005875298467)) (lf 35738356244527) (lf 1117015867454570648) (lf 17248936145)))) (node (node (node (node (lf 13423018121) (lf 6577340466) (lf 13423018121) (lf 13423018121)) (node (lf 128105521160359) (lf 1867876) (lf 128105521160359) (lf 128105521160359)) (lf 140200686117051) (lf 122060556427466)) (node (node (lf 118209782210711) (lf 17249067201) (lf 118209782210711) (lf 118209782210711)) (lf 7449468967) (lf 55530505183301) (lf 9371950412022486253726)) (node (node (lf 10537361557) (lf 3211577) (lf 10537361557) (lf 10537361557)) (lf 104465954168998) (lf 1663051) (lf 130857387475110)) (node (node (lf 11476967587) (lf 126455112319016) (lf 11476967587) (lf 11476967587)) (lf 104466222637226) (lf 53331750395977) (lf 130307900350669))) (node (node (node (lf 1204243) (lf 70377133670460) (lf 1204243) (lf 1204243)) (node (lf 10994520702001000833058) (lf 126458467762266) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9371810785588751483038) (lf 123709890977997)) (node (node (lf 88520954929289) (lf 3260675) (lf 88520954929289) (lf 88520954929289)) (lf 1369121227842879528) (lf 56630151028807) (lf 141302345474257)) (node (node (lf 4228112411) (lf 3342667) (lf 4228112411) (lf 4228112411)) (lf 35737953542185) (lf 129207314768067) (lf 16712016103)) (node (node (lf 99517413499043) (lf 138550545711156) (lf 99517413499043) (lf 99517413499043)) (lf 35738221977629) (lf 6107586579) (lf 69826438291535))) (node (node (node (lf 29138736029715) (lf 70377267904574) (lf 29138736029715) (lf 29138736029715)) (node (lf 1053944579064422562) (lf 136354877866086) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 106115691389105) (lf 53332690001999)) (node (node (lf 7969822190145161560200) (lf 3293455) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3959873587) (lf 127008023109831) (lf 7181459523)) (node (node (lf 1318945) (lf 3342701) (lf 1318945) (lf 1318945)) (lf 106115288719513) (lf 13758980293) (lf 61030211084387)) (node (node (lf 56628540137507) (lf 109963645616186) (lf 56628540137507) (lf 56628540137507)) (lf 106115557138605) (lf 123709622509769) (lf 140203773485263))) (node (node (node (lf 47830836387863) (lf 70927023841377) (lf 47830836387863) (lf 47830836387863)) (lf 11879686309) (lf 9445602264933327044768) (lf 123710025195679)) (node (node (lf 120409073901723) (lf 3293473) (lf 120409073901723) (lf 120409073901723)) (lf 12685058197) (lf 114912455614601) (lf 1892455)) (node (node (lf 123705863938201) (lf 125354526933016) (lf 123705863938201) (lf 123705863938201)) (lf 9150449853405433594008) (lf 6375989319) (lf 129758144315562)) (node (node (lf 1035927981128999074) (lf 126456722931776) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 35738356211743) (lf 52233044189267) (lf 15906709713))))))
set_option maxRecDepth 524288 in
private def p2438425 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xec45004c958ad216d2649c7d7007932464468bd6991f0ccc646c2df07ea0c42645c7d7086221c2644c7d71029321e21b8872990b0b6416b89c2990700f4564869710e532060ab85dc98ff1b443698a5c98fb25a446b4c7b892a150a63cc035010e23744b088ee98ef0b641784c758f0a20f2639c7d910dd31c63688727186131be08986a898db1b643da8c2a97031ecc5c04c6b85ae0cc41894c6987e6217a633c0770bb9303e0058059181d319600584dd01421772631c37308ed31860508c5f80b20e8262ec89115f9316e441885c98b307ac38b4c578f66217a62ac3fb10bd314e36986ea98a30c3c3864ac386262b0c1884c4f91b600d2626c4c10b9d312e370881e90ef109443b4c498f66204a623c16b111e1aa2622c00b0202303a621c5b7183931062178870987f068412c4bf78da22fda61ec3f310c130ee36c870698730b5c1784c3787e621c260ac4b7182930d63d98870986706c45734c3183621bb2617ca9d102530b63c186e8985707743844c2985ae207a613c1b105e1309604b835f01b9308e04b80dc984321f44204c1f83620be260ec0810b99306e3d9881098330ea41784c178c521b2a60ac7b30e0d2dde4438b7682c7058c3554c1383ee1c7a608c1f70e35303e2a1862696170fec5854c0d8a861892605c7b50e0d3026330885c980f13043854c058f6a1c22601c3550901300624f86e897ff127425c84f097fb16e445b4bfb8f0a210a5fcc785107d2fde0ee870a97eb0b7c40f4bf382ce018405748b992d622e25f8c16915432a8401a4bef84e209ac22a4bed81020c525f5c2d706252fa63b8876d0a9e149a5f3c7b516f52f960b283ff08a52f8e03082f297c305ac3554bdf86860b641d582f097bb1d2438a4bdb919600a25ecc6cb0caa21925ebc3c110812f561d4884097a70edc4204a9d8f66217245bc8b715392f4626085ca979f0f045e6c88b10812f2e01a87c311be25544b1493b92d224ea1f5c4950abe12ca1f4c3eb00560fa25aac5b116a92f261ae8bc783e208d257dc3e515f52f163e981f50e2d2f0e1ae831e9783060432586c89707137c5c14bbf8ade00c432587b0972f05ec3618b96977b15ac2564bbb89ba2edc38a85dd0fa61f445dcc09f00792ede00684dd176b1c5438d87d303f52ece2b584b297631f4c40a4baf868a004c05a4bad975a283c399899e975b1c9439389929757175c27e85dc9753052c0ab847c9557191c5554ba78b22161440a4ba5884e1f5c43b4ba38faa16a440a4ba1884a21ca5cfc373030603725cec5ed0d992e6e26a871497331a043624b97902a2e563e98ae097271d0438b4b9185a611e25c7c2b304692e3640b82a910192e2e0dd8b8983ce08ca5c3c1e906452e1634084d30bb52e0e3e887149703075438f4b7f83ee0c8a5bec40b16892dee200885e96f31f2456a4b778cc22dca5bac3c115ed2dce200886096e300d420a88dd12c224a25b7c4c10e0d2db63cc8b6b8c82214259ac57716692da61b48b1e960b0da45824b6786d20b4c23b495792ae231601a88c511c12d961db839096c7124c2714b618f7e21725afc101074d2d763d4803096b719544304b5989ae17625abc7ad102d2d563d48816965f1eb45974b53884a2c225a8c6d1103d2d3e3688706969b1b443854b4b88320c825a4c1f10e2d2d1e21783a0968b19844304b438fc621ba5a0c4d70e292cfe3e0885e967b07541934b3b856200f259cc66f0f76219259bc8830cca1aac59ac57910b92cce2ef85d6966319e42eb4b2f8f5e00c2387c7b50e1d23c64b488f0965b056c2204b2b90c2160c42f4b298d2a00f2593c68310e523ce4b588f2964b21f44304b238b96160442e4b218cd6218258fc2d308fd2c763ea85ab10252c6e1d8884096331a2c58bc53d0c4d2c561ea83a096271f3c4384b1183e20c8a587c41f151d2c364418b0b8cb62182584c35506412c1e34785dc960b0b4c2404b0387560e3a580c37515ff0b4c11a4afd8f9e21ba57dc3e300612be634685dc95ef18b44204af5897e1c1a484c96712112bce26285cb0b061c1a578c4d70e352bbe4b3893895db1b6440f4aeb8b6e19a426285ca922323dc4b0891095d30b641db82f095cf1b443754ae58b2a2b5a571c2550f012b863e8803c95bf1f1c3c04add90fa217a56dc6d30f0a1daa56cc78515a52b5e15a803c95ab225c4374ad38782220441f4ad181f2040407f8ad1001e092412780310a5e00f2568c0f901fe14cc29c8031048a00f2567c53f04aa003a566c6d30ee12b2e2c8861e959310cc218803c958f1f54562c89110dd2b0e04280831583077c0f08a819502001a55fc0f107412af6219869710f12aee02e82f4957304043114ab781020c4a55ac1dd06212ace43683a095631a4c348803c955f2244556c7c910e12aae3228030955310c41d34aa78ef61e04144856300612a960d281a295471f843ef803c9543236445dc0291176233254fc1ef056d2a7645a8006953714fc3bf4a99800e00a445a896911952a5e3858a48952b23144a347a38f4a1e8c0184a938a7a2a46348861e951f0f3c1d04a8d8816217a545c3c1107d2a2626b85d4950f1334542c53909312a0e1ce8622950300d445c896b11b129fe46c803494fb12543bc4a7b812e176253cc1f10e3529de1a189c494eb27141a6898c94e729c44e28343135129c619883371359) (ReplayFast.packedGroup 6 0x175404a858900790c2650c8a8713920c2455d87511056208c4d88a2505ae0cc423a8b8f145232fc67d8b909a13077c36e870899b31d442f3801b02fa336428e4cfb87520f541e983d105e2289c01881a5095620fc3c186fc971f21c44398d010d2a006c64182c7171d11d61698751105626c454389c905ae208c512833108ea22c467683a907a60f441788b5d0062069425586fc88eb179c00d80db01ba017423a82f5034a08da55dca19157633ec67f8a251a0228a465f82d30eae11e4683c3a907aa0f4c1e88a27006234162d7883f0f06205a681ccdd0741340643888730b2e1a5c3418c83058e11e423f83d3030d33fe3ac85e5106d33ee55d8a1f115a28943ab889f14520b4c67d4cfd8f6a217267dc8b1143a229c513887b19da0ea41e9847107a221045fc8031199218a43168a230f66286c67985370c3d33e655e8b2910f133de32d8c5a99eb09541cf4cf38caa316a677c597007933b61d08cdd08ed33ae26785d899cb195442e4abb8612286400d8ced0bce006c06e8a870dfe11d42388757046a08dc0ce820305560e7a184ca871392286403b83090ea220ac4d882d71046289455d8331062a07541698479045e333e1d48c61834a0bc255dc751150e272441589b105ae01dc55d8977065e0c540ea8c5f05a608d423b801102be02ca55dc82b13621d442f3801b1046289419882d7062a075411a823308ea069455d80de98bf0ea42378cea86132a1c4e48a1f0da2333c5128ce5145232fc6308cef12ee0cf462f8a2705a61d5c184847902960ea41e9883f030e1e0c678c5b3102d317e1ea847b18be052c0504cef98c2006c676c2d30eae11e411b8235079e0f44673c19d03a1318654389c9143e333c5128ce514521b446738977067a3184184c75705a632fc54389c9199211dc3d983a9079e1c2442f89b103aa0c24675c2f1034a08ba630c14b08e23182674c6550ba9339e50f86d11432179c00d809105a61d5c11b8235034a067400784cf0a32126c3764ce59432227c671c87110e61a543eb8c8299c31a3443c4cdf83aa08b2667cccf1431330e2d98181198533760a4811d030d3366255803099af05ec07f815c998f331c3834a8799b20d745a58a87144a0c7c0f488ad19ae208c3aa82d3106e11e40618825024e0f440c381d10bd6007c11b4cdb875220fa66cc35d1696052c66bc35d150e28944568b1e999f1d642f28cce99ab1d6441b4ccf915a20da551c4d90ba92a1e1ae831f03da2d2c5438a19013e00f4551887b197e28a434a887295472a1c50c835d063e07b45a5809f007a07c451081d5199e28243948aa30f661c2436c8cc58f96288a551c35d063e07540f88a211696027c0f6803d154628a40f4809d001e13644178cc50e121b4436c8a1f144614ec3bc86f7093133161ae831f03d22d2c04e800f03da027c01e81f114421ed451182d30a7633143bc87970f3220b2667ca8714320d7418f81ed1696027c01e81e9013a003c26c81f11442333c390872305a616a450f84a70932144c2c88ba70a72177c40888a7143628743c18a2719a718b441e4ccf86ba0c7c0f88a2103d22a1c50c81ed1696027c01e809d001e1364669882f03aa2a8c51487090f66333a669c6d10db2287c51184a719a314ec24c4ccf86ba0c7c0f68b4b013e00f40f481f114421ed451182d30eae16a466288151022229c3cb882c95471a545514a87950e28a41ae831f03e228840ea8b4b00ee333c5048729098232ac32a88790f661c32667ca8714520d7418f81ed1696333c390889f05a611fc5d1814b0079333e5438a2906ba0c7c0f88a2103da07545a58077199e056444f8872999f00f46678aa390f21ecc55187090db2288a667c6550d221734665c5b714352a1e1ae831f03e228846658729150e2822665c35d063e07c451081d5169601dc5438a0909821c2c663c8190b9d2a1e1ae8b4b063e07b40f48cbf150e1ecc0f88a210f6a288c1698cc51362170c41780770eae331c4bb8ccd143a17dc1a48cca999b22c42d98814999719842e884b71992057c05986ab0022166c28d4cc988fe11dc45383a907a60f44513883f00621e0c2d78810998f1d5c1ae8b4b063e07b40f482d3198a023c00d8c99001e08dc01e84cd197a16a428b824d094e0742662c3cf151e11dc1cf8151023a093401e8cc100621e6c3bc4cbf90f621f451382d307aa11e2543c35d063e07c451081e903da2d2c54387210e461ca41698a1f141221743308cbf143a060445885b319872d7440b4a87863e075442e86550cd6286c384870d0da21b642608a1f14462824543803d01fe02641d38acf0c4d2a1e29e86270202003c2538a86998314c429d8031001e0f4c07a83a0997f1954330866b143a286c458847b07a60f4401885b10c7e1b2a65ec3a7073e04845534cbb86520cc44d883cf08ed2d763d58b5c99730d0c19889f50832272265bc87b1106214464f8a1c926f25a449b4cb583e20c7a659c1f1178532c616f840b072132be546885f195b0fec4e2443d83ee0c9a21dc43d006e10ea655c4c10ba132a6468896111fa232c4b488d710c221741508413006a2cdc2c0816d194f02042e84c6f8c6e31bc4204ca58826328e33a8860994313842c385951021327e324864b00611176235845d063d0f9e016802f07cd32760ad843e99371c8c3854c998846024c1904c9793d6)) (q (ReplayFast.packedGroup 6 0x27241e78b671056057c50f8b3709061e0c3c28a23073e33b4126825504a605dc01e8cc10ef1120e1e78a1d107a18a431a862d143633b4547839f02ee2b4408082390c3e19543458861007a10442098253049e00d4511800f11b21b4c241896b0ede24f4293406180c20f241794d2b88222a82694cc610df9349e08c82f29a4b343c01e4d218c3e286a68cc09b02b9343e07d83a091a700a44aa88d29a0719ac2db85ca81f703ec0074cf98bf6175a570c62d143511d61848a8713920dd423a88ad1042289c3aa8ae114520b4c23c847f07520f3c1e983d1136200c467c887f143a060c4bb801f065e342a67cc2d314320dd441b85690f66217460486550cd6287450d86bd0d86187c2b1881699e31b0c40b4569901e15a440a4b6b905626c2570c8ad06ea21c4439859705a6324c3a8c14f08fd11d61ba8309115a208c3aa82d3106e11e423f85e10bd220941e88cdd08e7007c1d38d17046d0c2654389c9088a0814275830906520dd41b98369144a25dc4d882d708e611d4514875101020c4c2088413003230742db8a1b05a62b8442e887d1106289c50e83d5171e2daa570c30906ea28941b9897706d226c454389c905ae11cc10284eb065211d4514875101020c4c18a81d50eae0b4c3d9848910ae333468c8a2080331984339803511ba235c4b0896911fa231c00c80b1016601840b84751840a2a1c4e484eb06120ca41ba8a2506e625dc1b489b108e611d4514875114421d241698ae111b721f44418a27143a0f5446d847c95c3341c23e88b511b716cc666817b17622b823a8ca190ea2081454389c909d60c241948375144a0dcc4bb8369136211cc23a8a2905a61d5c46d887d1106289c50e8b8f19e1236e275897708ea28a468388b50bbe16cc46d8816971f0f54597818108f9236e3c188db07520f5441f8a2691b711f446d81810e0e2d7455fc6d1143d236e25b8ce910b91d461028a87139213ac184832906ea28941b9897706d226c4239847514520b5c3d984891442135c5ee44898f6613ac3da8a2305a61d5c666880f143a1e0c3cb87991106287c51386d10912207a23ac2d7186a11d404083150ea20c4a45cc8b9000d22d6681847c8ea3020443888730caa30742e885b90b7616dc50d8ab10fca288468484c5000e2b0445a813912d202cc463801888eb338c50c4473950e2724184836913620b5c1b98977065221ec46d8a1f0ea211d41848375144a0dcc4bb8a8713920da44d8847308d60ca443d88db143e1d4450c8abf05ae13ac1028b8f1442227c51488b1143a217442f86670cca104401a8cf911ae0c3c4b488c7003202c402f8ac10db61c1c246881e99f30c54679c70d00ee12dc42e86550bb9317e03b84b70bb52e3e3a884d70e3607540f78cf8957f1ecc44f8a2919e624e63d987b514461e5c3bd824d1022094c2d785a900622afc01e48db86120ca454389c906d226c443d82d706e625dc3ab88db08eb020418a83131272227c51488b108e924e60ea80810f66227c514885b0ba212dc3828c5e91b71d5c1848329150e27241b489b110f611ac23982d709d6286444f88a7116228a45138a1d171e217c42e841108261954332803511b6259c49c8d211442135c2ee80771a1d34863688707103e131e24684c6971f1ecc5c78cf3968228825c7c7b309d61b443df87c10f6a207c51184890f061e3c3c888110b5e16a41cf8253049a00f4018813302122a82244c83f107a1ba41e483c70c6a1224499c0290942233c4b3893291c3094c1cf430985a62a1c4e48b8f105626c46908977065e0c243a888e108f211fc1d4815f1a1633cc4118a249a470ea41cf4d2191c2006c54389c9171e20ac4d882d70ea2208c512833105a6333e23c8ccf046d337e4b58930971f0b4c54389c906122e3c4bb808111c211e423f83a9079e057c4d882d7065e1d6451282f1062a33cc0d28cde8eb32a1c4e4897708f20f3c4d8832f08fe057c1d480810eb2342c00880b2971f0b4c5c74d1f8eb217c441b4b8f8036238454389c908f20ea41e789b105ae2e3c512833105e2069468f4b8f8eb22e3a68fc757046d347625b85d09a37015c08f80729a33287423a86610f66174425b87189a2f067c0e84d1580360352470c2d311c1344e0d0839e9a170b5c630823698bf1c7451048e1950e2724184875711c20ea41e7847113620b5c4568a2519760bc462f81a503aa08dc18a801b152b02044bb48e190f62a1c4e4830909d611dc0af88ad144a227c51488a71162289c50e8c090cc22cdc6528b4505421aac35480350c6a238454a85a099e7004400d897701020cf40594b8f803608dc11a8825033a07441428279073d11d66048a1c86132a1c4e48a190612288426b874908ea20ac411871b0e2a26c451281d503de1ecc16b833119f22e3c514831500ee17642ee85df19e6287267cc31500ee17642ee85df19f228746798a2888eb28641848a2109ae342c23a85d90bba179c2ef82d308f211fc1e98d11829e061a23aca191a160c245108a8705a6135c3a4847908fe11d41e783d307a2052c05081870012177c0e885d5045e1a040f7803c9a170b4c6854cf990ce33e2687c71b1a1b075418a4d0b90f6287c50c830914421d2423a8d0b144e22c467683a908e22fe466487c71445342e1ea88a919d92aee5fc8a2288eb1d2426b85e7003608d428d81ef0bb2) (q (ReplayFast.packedGroup 6 0x34c401a88d911be25ac4aa88cd12c634cc3e185798f1a1e2c014448d941222c450e88a7144e227c51482d30f660c243908a871392123451187b50f7a1eec51087370af220444658d1303de33141cf48cb846a006c676457985a615e239bc20506d226c4697803511b2235c4b58969119a256469987850e6d15e624181ef0e3213fc11a448d8f660c24390848d0af22882352c17d19d915e61cf82530905123644f8a29115a289416983090e421c8c49c8a1e89071c5c38a8d1309aa1344692447582aa0e82184ca87139211d4512848311960c2465f887d11060da45138a1d13620b4c1ea8b8f05ae11f4428818102f6209c32086b10d7a331c1d08a1f1436041451180590da6175c40f830f8b6e2862184c8cb09062a1c4e48309141231f4194837306d225dc4d882d30af2123451383d508fa057c45a8b8f030205ec498885f08260c3a246c57905a611d45128309141231f41b9897706d226c454389c90652232c241885d0caa1a9450e848d07520f4c23483d1108200c431485ff8b621b2a246ca8713920c245048475144a232c63e832906e625dc1b489b105a615e43528a1d10be104c42e82d7090611f40af818102f60c3c54f893114421e0c41e8d390bfe288a187c2d71a7a288c5ca8a210db22bb43848707091a0c3c25f8ac11a7f017c05745ff8c52195436c8aed0ed617fc28f8d209a7b1f3469dc7cb007924c6409880f0b6216ac1128031007a0914145457985a631f41b984830f6615e451383d508fa22d45c788130d8221422bcc7b305a611d45128309141231f41b9897706d226c454389c90652232c241893107520f4c1e8883f00621e0c2bc88130b622872498c7b305a631f41b489b11196120c23a8a250612282454389c908fa057c4988a1d030205ec54f8a210f6a34e45114a9f8e8620542b4880f0b5600c401e827d153d34e66678813073e16c4685c24d0061333e3cd879d0061331e3d18851193e32a6126839e98fb120c54389c908ea28941848c7d143a0b4c23c847f07520f3c1ea83d307a2060c4d88a270062007c16b83310b6220fc1788ccf0f0606943a78743102608b450f8a210f660754372870898fb11d451288cb09062a1c4e4830914120b4c23c847f07520f3c1ea83d307a2057c4d88a2700620b5c198893105e220fc2a482731a5e34dc42f8b371a5530d663e80349197120c54389c91452232c50e8b27143230d41b98cc712ed30d623a8a25061228242418a29119628745938a19150e2724169847908fe0ea41e78183136225dc00f83310102342c61a8ca89197232c2418475144a1a844448a2705a60f54686c47906e622d2662c27d04b1232e5148483150e2724465837312ee331450e8b271432331e66385b71436338e33e8872998f307432a8872998b0c245048a2911960dcc4bb836913622a1c4e4832909060b5c61a801f0d420b4c6718a1901020c540ea88b507520bc40d2823119531d0c51089018982331a465c483150e272423a8a250612232c4d88331120228745938a1905a60b5c23c847f0752060c1788977003e06940408d0d04592406241830914122e441ea8a2712021e0c169847f02be32a450c8cc50f661f243e78d019446288461dc4c11875331643a88130caa166c3554ca985a611fc680817710e6322c594490189060b4c66d84789197120c1e78b9089072a1c4e48475144a0c24504887b05a6227c45388b11452289c50e848306520dcc1b4897713621a9635285799a6e0b5c69782050af2217c42e84110cca00d446c896b119a240469c8cc110820f1c01485550ab21ab427a80ab015a0c5417a8191036d15e616b8d2f1262232c33285790b021a9c279883b015a0bca465c2d71a621ecc3c18d37006a236446f896b12aa23344b18d391982287c420874f078e2044014859b0ab21e2c35384ef0f86216c38283108d4b34bc69988cb12d2235c352885f10ba104433280348d4b34cc465896911ae20f416b8d2f0f6624c469886a5006a1efc2c08a2109e61d0c0558d0d0e2d120e54389c908ea28944538a2710f60c2450488b1143a227c51482d3088a120c50c8c090cc231bc6548cc513620b5c19889311a66057c6608bd508ed331644f8a29150e27244538a2708ea289443d8309141222c450e848314322d14208866118de11146548c091a5e0f3c5b3882b02be287c59b86ab1a7200d42cf883f11be00a44aa827112c62b9c37586d30f85120e54389c908ea289443d889f145222c450e88a7144e34bc1698d3b10be21742088665006a23644b588cd090626c416b83311a6e34cc6608841078e00a41d4855508ee057c3564cc18c6a20ec014827305e1120e1698a8713920f3c5b3882b19822a3c1cf8a1f055e05242418785198a00f269dca87139211d4512887b113e28a44588a1d114e289c1848a091a5e0b4c22287b3198226c416b83311a6234dc498815f08ee0ea441f884105e60bc431a86a504e600a446588d112d2258446b88fd006a05b42c080ad09e524c669b82d7066234c43d98d2f040a2cdc01a88d911ae25ac4b488cd1262231c69987831a72287c3a788110b361aac356885b0c6a20ec251831305e602a400a44a389e613d424284a29a731e3c3c880289a6f18dc69ac3c9108134ce41f883d07920f1c31a80289a630a8414f83109a5f104c696c66710c1330650e82d3150e) (ReplayFast.packedGroup 6 0x2a1e2608d0291b7220c43f88cb944a12264108a2688d7288424680190832272420f8a290836107401e857307e611ac50e85ab119a289454388db06e60da44bb89b110be0b5c1698a210f66232c2448815102628243a78783143e1b44374886106220c4c24e814500f301e456048db8032106c20e803d0b560b4c20f8a2907e6236446d885e950f006420c89c919720cf44d88977079e060c58248db8f661ed44098ccf144523661e9818109012336169837510461d5441b8737104a17bc2f5801f046e08d41438ce688d7006420f8a2907e611ac42f48b582fa1202235ca210032107c514841b083a00f43d987b514460fcc5a288611432196c23547598b2e162440a4737901e162c40b448d8032107c51488b1143a12343a1841d10f6106c01e83f317061b0e5a28a188af314f43ed8778891b0064510887b083e28a420d841d007a0fcc4588a1d10be2d1443087b30f6a286432d8a2308d7286c29e8b19073a1e02197c01b0a350c2629e859882e70cbc55b401985a605cc00c887b0612287c4118a2516261232184c173003221ec184872108d628943978a091626236c514446b82e6006443d83090e420dd43ac86c3104220dc23f8a27157628a443f8b97143905ce510801902e6208c512846b091b28a443e8473904e289a235c01910f6208c51288710fae1f54439803d0d122874686888907aa289a0b9c7371412006443d8309143e1c8c3ac8a2480330b4c00c8a090e6e2884235848d06121c8454389c90af211cc512872f143e1f3c3e887d3172a32fc51488b506d226c416b885d02e60ea41e983d105e22d7401881a5102e159437e417388fa05cc0bd8b5d143a205c32d85b51436159c56848b588d600645048737144211cc3e78a29172a15e4246847f02f6053c0a5817719f222d2239c5790032282439b8a2108d60c24390837508f211fc411882507a22e540a4817708e515e600c8a090e6e2884235848d150e27243e787c7172a229c4588a29144604cc5138a1d10be217420886650cb600d450d88d901fe25ac54788cd136234cc69b85788e6f0c243948725144a14264118a1e80330b4c00c873706121c84683401985a6142439b8cbb06d226c41b98977065211ac2468a871392006423e4abb8fca2aea00cc7cf172a28a45d4814f0032135c2ee4cbb8e6e2e4255dc7e3007a053c43947378e6e0c242358509075211bc1ea8a27115a2a1c4e48a2508e232ec55d8a1f079e26c416b872119f52aee3e38aba8e6f142437f84eb08d612341848a871392227c45388b10f8e28a45138a1d1446331c42f885d0822199439b4cc78a1211ac5ca82d308ee05dc676401989d611141028a190102217433a80190822217a568c3a1073e2b4407f8cef0c3d330600d80de8a130c242848cc107520f541e983d1144e00c439082d31a09330e55d8a1e9983142451083090e423304512872305a6287c23e8cc31a1933061ba8b908a132a1c4e48a2108d60c2439088ad144a1c8c3f58a1f197e14241d483cf07a60f444d8803105ae12ac6944509891a0c244568a251162227c5148a210e46287c45a846b0fee0b4c5438a1d08d61234184872107420e7c157850906e6217432a865b1436040407f80a1007a16542ee450988ee33b400d8cd9038e08da235c48d06121c84235850914123304510887114521b0c512872f143e0b4c407881516ba0f4c23e8181116a2e0c64a46c38e420dd441b871505a6203c40a847f0d86161c64a4cc186121c843948725144a287c169880f06ea2d741e984788a130b4c28483d107a600c423583090e4215a245aca1d181228623acc37519fe347c3ac8a188a130b4c23583090e4222d2235c2d3091a0c2439088ad144a11ac50487291442227c4588a29143a217460486550cb6286450d8b830e2e1c5428481ef03d61374238803d001e03fc68c4cbf86622daa284c85d1812196c50c8a1b17061c5c0f7803d090703fc1d0446b86121c84241846b08e23322241c50906121c8438b81ef09051a963358a1a8a13227c5148a87139222b4512848d114e22c45138a1d0a120ca41b489b105ae34dc42f885d1a5e1044332865b006a286c46c896b119a34cc660878310820f1c014878b14460e7c3bc8ad1074114261848a210e46287c23b848d0e4232fc51186d90d4a20442d785088d4b1e0c5ae811d074608e43b6450988ee204428481c70d4a00c2284c2370a121bf265fc797073e1de44088253049a16142d7803d02e600c2246c2d3091931f610a8716953f047423d448d891a1ecc1848721153e0f4c1e8856900612a7e24687b306121c8423c847d06ea289454f8a090e521cbc5108a1f0ad2203c40a8b5d030216d45c7c5870e292a7e18487210f66123445ac47906e6333445a48cb8f661c8451087b50e46203c5118797143d12363d983090e422a1c4e482d3115a289424683a9079e0f4c235847107a226c465d803105ae232c504872f143e2d7440885651a51232e3d98cc8891b227c51488a7144e22b45128a87139222c450e82d30f660c24390848d09d61cbc50f88cb06520da44d882d71a5e34c44ac89391445256669b87bb006a23644b588cd0af234ca49cc7970ef22044498c58511af15742da48cb861222b4512848d0e5e287c4588a1d0e52227c51488a7144e2a1c4e482d308ee20ac0af89b105ae0cc469b8d2f166e)))) (q (q (ReplayFast.packedGroup 6 0x380e63b8d7f034e2a62700c5bb009217326ffc2d91afe0bcc461804311ee03b26fecd7f117537ee47d8a7f166a05b43554df990be0b641db829b071d37de4788bda8ed31da41204df58bd236426f9c823148d37c63a98836964719cc5914def8ce62d826e4c6651b911e963d289b09bdb1d045a04deb921a29fa6f4c6d70daa22e23d2c7a5143936c61d5833f1b7236c26f3c049011537960d082569b4728144b08da29bc70ddc2f48b8f012e175c190868b1bc3108401e4ddf8756192a6eeca0707ea276a6edc09716b13766345803c96b3179c5ac4dd789be00f26eac0e10c45374e14a829f0419374614d8aa09b9f21443118dcd875203841c84dcb862634c46b280889b932cd4353491181da24441204dc78da628ca6e2c5e50a39370e125877a9b830eac6d3c16508a11e966d384890f4a289a6dfc14f08f936f600982109b771db42a787709ae7004c27a47a594520b644ca8a25068e209c50f81b10e6236e41d483ab076a0ecc4fa82f500ba35cc32a86670cca1e9442f8a8d07e610341c389c914fe30d445d89151b32288c3cc88510c8e2aac16882c108fa11e4106835f03aa061c5d483269b331b4c3c3876c8f4b26544138a1f03621ecc6ba8a231b3228846dd88510c46187c3d287a301e603dc29e87750a7e074c00781a303ea00f26ccc1b10da22b443e08d989aeb1b4c3de8d749ae70d1c4138a1f03620b6439882f500ba36e41d589f5075235cc42e8a230f6636ec3cc88509b77212c55587790ef6186c29e853f04ee091c125800f007a2ea402d410b85b20fec1d5810a9b7306c463b410b85e60e44227864b08a2010c08582bb00c6239c6274db798a6288a6dac58f11b1369e6d389b09b6725042d04da79b4e2872672c7b319c936c64138a469b5f1ef442f4dad89ae1d046d5c7c70e29369e51488cb1b4e196c50d4da9868e35fe16c8d7e9b4f26541a38a1b144e218442e87b3104e287c0d8873118ee35cc1d483891446364e3cc87791b2621426d2c827143d368e4118a589b4320845124d9f812e03626cec5bf1179366e1fd88609b27147c6c94d998dda29fc2ac88ba9b2f1e54014895e9ae706c436983470dd635cc63b4d958e6a28326c9c6290c21364604b85d69b1f1b7c6c6c5bd103d362e0ed81d7150136263158d878b3e1a9a6c2c15f08f9360e1af8d81812e0c826bfc3b31afb06b41784937926e24ba6bdc40b062535e62ca84e09aef161c2da4d758dd629fc3c388ba9ae7218442e87bb0f0e1e241da8d71881e10345504d6f8da6207a45fc063117e23a2074c0e9153135b647388ce9ad7291c5178657147935a64308a289acf0b6440f4d619ac203aa6b2c8ed189d358e0b688c311f935864798a7e9abf26541a389b09abb16dc2e64d5b9ab60d341a1898a9ab726441a389ac9ab321841fd89f49aaf355c19d83471351355e4c583311319355665f89c892c30eac4b04d539aa6355451d866b1459355632d86611455354e5288a390cae29126a8c2df0621353e526862d1481353634a8d4b8d2e00f26a4c5890b26146a6a3c3f51a8b0ec42274d4384aa32f2282c5050a1620426a0cd41131a0d444b84d41867a0cec4b64d39892a1892699c9d50f0a2742694c3510026084a68fc2af0566068a68cc1f50e3d345e66787789a0f00ec2c7878112aa095a682c7410e2933fe2c984e8980b1b646024cc9995a332267dc3fb08162712656c861197e32b2676cced19f329a43c28a5a99df05540814ced94d2331c52d4ce798fe33663c286e8999327745b989c2998f1b4c3744cbf8816218265dc9e913a60b7c205838e97ef296c4d38a6317ee276a65cc0370d3932de3f887fd0ef1326e0ac80a498f7291c3168a3c986702741904bf384ee1dea4b5c02d020525a640f870b0b93172418a4949833e25224b3c1b115d1258616c833f184d256e29f849892ab1de413e8780929b05ac1a58454929309e40e54945835e2b9a49ec87f181124b620c8b14805324b40144007925a001a01ac955006923064aa88c0924b25544a248ff92aa23fa468c96111a1230e4b088c2917f258445f48bd92ce22f2481c967120523b64b388ec91cf259c47342e992d60ba248dc96b12b5243e4b5894c921b25ac49e48e592d6243a46fc96b11c923764b4892491ab25a448645c192921702174c91b05d100d646f803491a3237401a402991aa00a2467c8cf0051230e4688028800f230c00348c19182001a45fc8bf000d22f645e800697cf1b4464d4bd986822fca5e0c88517cd1c3e36c870e972f0de468f4b8f86be3262568c72718652b0644f8ba4957722a45e048db84f2345a46cc55f18f523362f085d48c9705ac1a084508c1304bc329848d805e0fc2235c01b01b9089629e861e8033006420d841d007a123411282d3172a1d0c5c7881488c3137c38f44578d961b140c185f8844b123400c84191392107c514841b083a00f41f98a2105a611ac466837508c20da422b8a251362220c50e85ab10fa289c46c8883143a0894597864b17b1089643e8a2711b2220c50e82d7196e205c40988510e9e089469e8641143e0a2c5118a1b04722b34432860915d923663d987b510261e6451148cd88d60b4c510848d0032107c514841b083a00f446d8a1d0b56233446c8a2510fa289c1ea8b2f0902205c40988510eae2b942cb86410d7a282450d85d51432) (q (ReplayFast.packedGroup 6 0x37a6dcc3e9139225dc1af818308fe037c140812b07dd36de451838510720fa445885b3139225dc1af818308fe1b3c140812f07dd2db65b68a24973319bc5b04b6d91460e142338839070e0fa43508d93014e00745cc88a2870f119c45183871b6d2aee1a38db88a9b0edc1a28b6c870f0fec4fa840b07e622c455d83b705b21a841a28a251b5239942a685df17a620fc5f18ae910ba28646f381a7070d38863e387169c2316dc40f4de98b7222e26dbc3fb13ea119c41c88a3105a22c420583f30d4228944e48abb1ca600745cc8d939b5215325ccc8b10b661d3428e86f70956205c16880310302398c3674b6d9b72287a55dce55139125962d58b988a9b0d145128a091cca21745e98e111c423982233c489015d0ece2338b54815f228c057854d144e28941d4834707651f0e337885c8a9b289c51288a507f60fcc41389f5143e06c439887c310a21af42a647c38f061e646db454d88fa0b4464f448f8b621b3a177c2d108f902be51283fb11460d1c0578655144e27d455d8b2f05de0ece6dc8da485df289c452834707f6102c1f982d907520ed41d982ef104e287c0d8873105ea017c4288641143619bc7118d711bd21bac2ac86ec815f0d1c45180af1b7211ca1c4c2d110250e1e2db85cd0b96123c2c08e22815f0fcc20583fb075202bc177ca2712ee27244fa88a51ca502be42e838707120ecc1da840d081e0b6405782ef1c4635c446289650a9a20642df85bd1172069c0cd8d8b0f8614843b7855b0c210bbe42e87b307120ea43dd8a27144622946c940af87f60e140578a2713ea286c50c88a50cf23932057c85d07660ed41d4834707f6103420782d90d422db471188c511a200d44b288fd123205c416080af1c120bbc73787c31b6211ce2398a1e9cdf1cac10687031b1616e440f40af85ea02bc0d3848e96db21743dd8a271436288c4528b6c9cdb0e3c735c19304ca0902734c195036d399e14d8a7e8ec70e3c3b1885e9ccb2f4c1db883f0ab60d1c6938d710cde379a6cfc1831b3d398e3148bd29cc318c43198d709b3f0d7c6cf4e178b6e2f4c2e5885d023218c426084bd1c2d255e4ab86769cbf125c2c684e09cbb13045044e5b8d0a3966340803c9caf06c41074e5592ee394e0c1835f08f530960c185e31849393655d86411c9a188c0bd810300b22cc2728c8c7002d393e109820f05220b02726c6410cf21b22725c029128d38ae48980491c5539261a3833f1405391e2ef8a889c8b1c1c40c85ca9c8718dc1dd88409b0f31bc6c38bda9c830a5414f82109c7f09cc41f4e3d877220fa70cc09d001d385e206840f118a35c44b283b90f8638363c6883e9147228c4d84e07884637826fcc5e71b2137ce36e81d70e11368e24a855f095d228e0858a28897312e46d146c385260842085c6c30216228c4cd88ad13f625846f948a3932a228c08586c31c2e37e443086610caa381c1968e0c9bf321841a28df89c2f0fec45689f49b4716e42e548a39b461b0c08588a31349368e08586c3114622b46d14e058bca2a226fec34517c637f26ffc58d0a85374671e861e8217042c5124d3f91ce018a085ca1d02161e961a389948217042c6ff87a50bfa34fc4308b2b0cce34dc6e84dff8216381470b8dfe9c0b381470c454d8c1e153430a4db18f7636c271ec1550c4938ee0b688d111f9154e35585530d51388639a80131c4138e60fc871e891f01ec45c85b9103e123c2e54e378a3e1de271ac1f3063d38ce0ee8d509a4f0b646934db183621cc46ba410b8216293c6d886c29c631cec5a04db19c6236c44cd4e31914e27ea693c3b51a4d38be2ad88ba9c5b0eac1c84e2b84820e525f1c2d9076a2f8a085c9950d86042c43083fb1c4e289a714c2390ef5042e36186670cca289c51283470216389e45389f49c4b0ee441f8269071d388e207840d14fd1b0e36189b09c432cd42c084f29c3f053c34e4e1d8f2225126bdc2df1af5386e430840d081e210441e86a71b920ee42aa8aa093330ec40b584508f4b385c4cc46c38d862872301c3910c062182361c6c30f4a386650d8e178c5a2f4a361c6c31451385609e804901d9197e0a3865f14fd384e36887270dd91b0e3618a1c9c230b641db8bd3107e156c6bf80611c1f18e4705c8c3129d379e2ad863912a235fc01446c38f4a379c36189949ba30edc5e9883f0c6a0b6463b838f10be09cc6e84de38086018a361ce0b1c1a0cb419f8345139227d44bb8de30d8538364308df99a6e19943338bd30c6a35fc45d8df914fd35b66b680629c1717f46ffca25068e0b641db8bd31a6e0e4443086350cce37fa6f3cde71329361e31a8d869bf717442e5804d010d34fe1fd840d081e0b641db8dfb17a634dc41f8c7705e618d4139805f1a7e230c5ed88d310ba23dc46a895d12b203b43c98393035609026fdc3b717a634dc41f8c770c6a09cc6b14de78f4a379c702834507f6102c4e489f512ee378c6fd8a189c1301042dd85cc9ac722ec6b18a7e9bf719841fd840d081e0edc5e98d37107e18d470488bb1bf538263c885089bcf1e9470283471449358e3328dc9166a18d46b186aa9a7f1034205840f05b2199433086a311a229fc47b88ef117609a41c980ed1bce34fa703c9c912ee37d450c4e058bfa2f4c31a8d37081a103c16c83b718ee35fc6ff81a71176234c1c98a7f12261994120895910b9) (ReplayFast.packedGroup 6 0x1cd46944c0b8db2302a70ec7271c393d7e3e98f5e9fe322045eb4fef8fb21c7a74ac35d1d2937961558de49f5b16347d64f37833e3cda6dcc0591b712e6e5cd803c9e3b016478e4fed86aa109418f4feb85be2bb261cc40b1aa12fc61958c3882cb05945f84fe985e20be416e80629fcf1254256421380260d2c1094fe5885e0c7a7f1c09706b20c8a7f0c00b02053f7e43f883c9fbb19945b04fdb88023d027ecc19f03993f5e47480629fab09543bd4fd383d20c7a7e8c00900e50a4e228845505260afa7e7c7c9113e3f3620f88709f9700342594fc985ae0c520c8c6d703221baa7e3c42517852e4e3e78b929f8b1f0456e829d1f6905ce16b81729f87028c7b94fc184de09d422a4fbf8ab615543564fbd84da0afa7ddc8871f73199c7dbc40510c13ed636887089f67074c0d14fb18da21c9c6154faf910e196c5b94fad892e138a7d5c11508a13ea600481029f4f21847d2c1430b993e8e3d983f315b93e861e1883f04de11527cfc337062d3e7602e807701ad3e6e306883d0a3e1e0c3bc4f9983420e9a7cbc07f0cea17327cac7c115b93e4e1d8883e9f23100455b4f8f8a7e187a53cc73d14f13e3628f861e9f1709bc2274f89864e087c1904f8782020e927c2c7850dd53e0e306876110b9392e72585a09f0304043124f7f81be037402a80a49cef146c73b851c9efb00d448581e29ef710647bd811f151d3dee415802b08320d54181831f073e0e840d0811d039a085423b4f798762270a7bbc2d3101d172640e85c89eeb270c4f88c6d13d53dce1918ee306413dc612a877e9edf0f5c1ec80309edb10c43f0887898a739142e585d10f7e20642dc85bb18a53dae34780fd0c453da62b7812f006136762de8d9c9ecf1f4434085989ecb1d0426b85df1ec71c542ea87d31cb53d86172881e9ac31854306813f022235827afc7431ebb07bc38b4c018f1e300246ec3b7078e105446e8bda9eb71a5c7acc42910e53d5e44a8f558fca3d4e21388709ea3229c16988169e9f2104351c6a308a13d3642f8b2b1dda0a5453f4f4b9e9228144428a6e9e9321f44458a069e8f16cc45886ce9e8b00a44af87929e871b947384b8188162a345c083109e830b5c19583109e7f28c471989e29e7b19ac42e4f3b8abe150279cc12102053cde13c82569e67049423e4dd38252061a295c331187112462958490928b1b4479889451ba63cca79ac5b30e82145a797c5cf0afe17324a2cae7128a3cba799cd8b14fe083413788ba9ba7076c6e987089e6306bc797c1a915313cb60d582db05e93cae04f83209e530d94793c755106d3a463ee8e909e4b1f644384f23912221c2790c0131ae615d42784f1f8f220f0c41f4f1d82a2028a78dc7ed0d953c663a18b489e2f0ef40d982f89e2b0754789c077064d3c4633e8eba9e1f0af40d7820c9e1b025c6c885dd0bce138a785c3c51e1318cc4204f078ce22182782c09f064d3b1676281fc9e0705ec23f4ec585663b12780c47b101211da77dc5b71df53bfe3da885e9dfb127436a86ec9df719ac2e648c78b56203200ac8c700293be644888729def16dc32b85cc9deb14f43e587788a9b1d1c2a64ef38c3e3bc62cb87789ddf1f7c34888789ddb04e409d88609dd721e43f888729dd30d7c04b8b4a9dcf025c2f18b309dcb10bc43c4e8d913e3a32771c2b103f93b861af818308ed3b7e16e881e9dbb0c7c193809707053b6e44f842510e13b6614e8ed8833306640c882f09db30a4422745758aea168a76bc6ad0aee168276ac783107d3b4e30e877c9afb0ef46be4ed1877a0bc4135c26b089d1c760f7871c9d9f223c766c3bf02d21142765c7430e2d3b2612983a69d8f15fc3834ec585561dea761c5e30bad3b0615a84409553094c5544ebf878222042274ebd8d0e3aee44e886e897b19cc25e85ca9d73245415f4eb790c22cac4ab4eb5915a37c2759c1fb0e2d3ac631488409d5f1eec61a4ead88260c4c0a288609d57155c41e4ea9873e0aac12c4ea7882601f418943cd879a230c4914b91914e2e42726c5ef1c9915f62be8487890e149a042c0850b993a96461892307953a8e07f86270eee0e9a750c6eb05e21e0c1d488509d3f0f541cf4dc187f23702696c40f1a593a76449886e9d37179c2eb4e9983de0b1c15b4e97876e20fa74ac1ed08420c92749c1b3077a0bc2698c4111a62217a748c2530ef53a3e20083109d1b10945894e8b8e6206c43754e898d0e2b1a743c6d50dae22da742c7990ef13a0e20f889b10e5314e385807f1b151e860d98c528f3f1e843cf80309d0300b401587b09cff1cb43854e7d8ea6147273dc4c3098a2a0273cc5b30a3539de24984e89ceb16cc3674e73874209ec1d34297852e065c11f4e7190360bc2737c14f03093996217839e9cc3188c313812f0ac200c272ac3c70f2220fa729c6d705b6207a70bc8bb1b25379e34a87e310f136e60a880a09b2715fc0a38a7e96db0c4c14e83148a9b07c41b2823288cf017c16e82f2870f119c451838716da364c512854d1b71364e1c2883907d222c45128d931b730d1c5e98d2705b20edc179883f1b521a846db89770bc628645048de71cca385a6dbc5ed12ed364e1db883f0f0636a43508d930b661d3440687b31cca21725b6c467076e2db455d8a2496db287c5b688a3070a119c41c838707d222c420583f31b6e00846dc4e4d8306))) (q (ReplayFast.packedGroup 6 0x45e61588440a2ef054402c80a4a2eb00b401783eea0d322c483444098e463ed2203c407081229fa8b9c145016545c60ed87b90e11123e458848ea2df15942b586cea2db108423f516b85a61d0c11a51699026203415182770e9e0b528b3c3a907be21047a4cf49140622045365165894a145c8b1c55d093145860dd9042973b16cc5ce515f8fb221e28aec7150e3e1cf40fd5149838a0c0a891c73d0e2d03a607280e8a217135c8855107856207ea881c68318b941ae44f88709a97023c1c1486982aa0e9c23a827b04b1219e434869520d621ac4338d4b03f20c9c8a485d31a3141ae43486950d2e1f3c835887090d3440c4348afca20744bc8818435086e375a881d12f10f21c4c843486990d221e4883843d22961772434c435086e21a48918dd7001e440c8adc31d0e3d456647880eaa2af025c1af83249e471f5c791515583da0c9a8a9c437007945463a490c0a29f1a1c74e514d858e08b2594d12f0d2e2ca2881c03d09b2440a860c7e321812bc60f88af09d971f3c765514b89ba003a883c09f220d2ca6594912ea293451c84391072272003a8a3c4371e0945161e08450a287137c8a0c42b085a00f289fcb950e3d44f604f8423064d44ee21184211bad44e626e871ea26f10641d0513583e20d743a18ff9196544ce1538812a263165c0ad8ad6a25f02742ee512d902a203414182d4a257240c46751298f9e227c43a51278a7e4262892c3571969448e0fb803d0fc61182890c1270309447e4fb888f145944764458a60a23707e46eb85dca233010404551178faa3fca296c52d0b32159424c511587c2061a2bacb1b072218a46ea44f589e215d427a5113834a0ea4181511186ae4072058c351002602c2887c3510026083a886c71703f22e6a885c7490e3144262c384e0a20f1f8c3f2803ca20b00842f980daa20735342ee508d8cfe4232880c7cd21ff0b244084eaf8f7a3aba87ec7431ea143ee2148870a1f3220c08550f79916400c43850f590121ff414543df87c20f7c01850f383aa07747f189d0a1e3188c30f80f91d7f14dc0184e2f91021004381885e84df0f044408ebf08a22b4c5eb826f1e9a045471750ef92aa3792876c36706ca0072875c3db19512c9e4498b26a1d343a44ba833712e143a61a7833d138939be3678e6f0d89439e13d825a9af31c5c6bc871aa1cb0edc16c860317a50946128803ca1c7116c43686caa1c31c7c38b873b09c1437e3f28870a1bb201c36450db87a60f4401850d98e762e6a86bc3dd07b600c286ac419063d434e42f8b2b17953e2e13a8f8a84d709c413550d18f9a00f2867c7790efe0abc69d50cda19a26743958a52a19b1c8c398899ea19709d475250c9873e0e8412690c781f200c2862c72303662b9c13a82f0a1871d043e890c189aa1c6285fc7cf17261c5426a8b3aa17b1b4439186e898470d8c6114f858da63e1285dc28503a142e61b18d80a16f0d0423350b58d2600f2859c8b911760b6c6be50b190e23fcc19350af939e077452450ad825e0fb2855c289050e0c0a854c8df11f5429e3d1877aa14b17542ee85e701413c6e3f58f1a9ff30c8c38d8ff90e2d428e2c890a18c4e2be430f909f8246408284ec055014111d60ad8474a137002c00484b3005e074284cc77f0ef20abc12b5097855a095a84acf4b14d539fe0ee8e7e9e4f0dd44568f26a127163424b8540a123190c311508f801a14ec12c508d8a6e00c4321908b81e6188a844c7470e2d2bc63a48af0a10f02741935085837a347a841c0370076138400580a2a1031f9443c502182a240827b3c4df0b563d9a83fc739105941f639c8716a0f703e41d25079849a1dea83bc681200d41d63da89ba9feb1d5c7fa507382b641c60a98622a0df22c47bb506d886e41ae21a803ca0d3060c36650678faa21ba832c757102d418e1628812a0c310a482fc427007941761688480a0b707547da484b90960e2464f505995f6214282bc8251361026e04d800ea0ab055c02d4b3f881a2cfa829c08d001d41461b0904f82b2056c190504d84ee0b52825c6b50302333c409504983da2f0a027c04f01d5411e39f903ea08b17947d6504383d608ca820c1f90e2d40fe0ad87170e2a164c59d503d850a0e7a81dcbdb11aa08fa81cc4c10f6a2d3a81bc67b00793ec63da8fb099b31b4c66c50358a7e1382819c4c1169d40c63a985b30bd63ad4362837706ea0074817ce7d0a36124c5d9472589821c945a7502d8ea617ac289502b93560b7c4d450298ac2150a813c9e70362263a812c6270c3e048c08150238056194a810c05902052b865708a1ca03f0fac313861f024615ac329501d83da0c7a80dc1890316049400d80da997b094c65e501982560fc280bc365074e06840fe501582b23fca809c435201540462148433140a0eac4f7500f8d2a40363ef886ea0171f8443850098d2a401e26985d4a00b0b5c55b50038faa00f2800c6870d12324a7ffc4e91ffb146428d856509653fee44c8b270bc21a0c2eb886f0baa3fe60ab8ae49fef006c11b4ff5803608d27f9c2b300793e4604f85d69ac721fc6b14b8185be2e02057c2eb015d23761e088dc870f0bac1c3410b85d6042a673c3351f211e863ae8ce68c9f1e243d0464d8c9a00b432740af90a602ba46ec3c911b90e1e10283868217214c0854999911a26626bec33f1af9341e2cb8d069a53) (q (ReplayFast.packedGroup 6 0x1ef455051df93b6270416b91de9bb33764220815702b6176a6ecc42d1bb21752922c68d248a2b944375249a492293c535888f14090c2634887df061149269238a03111a2932923c889111627ea922c68d0ba9490e43192418de22eca91fc157007948f61c08480908f1bc4423523b927a278a91ccb1b13e948de3218030a467288c9198a28a46b21f451452339dfe288253bc03914ed48c64f1808112e5489645189e09a0f28d44eb89bd02e62612423c84710c6489430b922102b62ecc0068d07007948be0ab8153245b016c007522b876e0ec44d6522993de27645308e331349489e4f38b1b13f944ce15a9132a3af475c52788871409475e440887f13f5409e8e288a313d6279c4f790271f0929de01d844290db00e40a988d90c4d211e43183eb23d62ecc0058a7723ae189c436815b1556211c01e843f0b2e47ee16891f2908f0ad415388471025475e431856b096a2ecc8f583eb07e6126c39091d7244a056c8f691fb007947b615382b50caa0fcc8f6522590c60fac5d9800b14ee189a8ebc00b14ee189c436c15b10d621b43489133007929de09181530205218e378886314ee0fac3bf839d0c49218e3788862844b089401e486394ee218c8eb522393a20cf44bf51d787d6475c910803d1a0e187a910c2b50ef129de3788a76a4172ae4905861ea43f00f42c78f80a43b3bfc4f482d9076e1d8c74b521b94ce27645308c6d134948662ee85d50bd236e290bc87d144d3dd64f48f75131d40de81b91c49fcf157c7f35215a042188279fc9cb1e7e265a716c2d91c59484e06b831901bd484645189f0a41f280477f89fea41b00ec21c520b892a003a813d027135541d683a89b8a073295c5328a13146a40e452f5209937e28dc0b98986a40f276c19889c0a40b296c51c8a172066298a901c9ab204e464a900c0590145468e43e91a2a3ff299c8ecc7b514c1470628385650b6929de8e083eb14ee187c8ec886b10f619548fcc3f31ad146a652d8a690da646a28ecd1d910a147de31291bf8202003a53bca7723f247dc1f591d707e6126c39087550e7e00f430f867b0caa209463891bf10c247f643f8a1ca3f347dc1f591d707e6126c390918b23ea00f253bd1c107d60fcc15a8431054e189430f839923f2214443d86551ad129c653889d70656280a538ca7114ed47e68f5849b0caa47b6390881310f62a928e0c3eb23ae47ac8f691c123ee10fc01e861f0b2e229c8f9845910a147de1f591d723ed47061f591d707e6126c39091f9238225ac01e861f23f71d4c8fa51f987d647de548803ca3eb195433d91f1a36a469443051eda3d60ad415391ed23e247ce4538812a3e300dc1f588630c4a47b430f91f1087625ac28582a7056a00ec8f591e70936475439088130e821d5c43d88a518fe1a742ec8319204200ac09081cd060626c445189e7204e1bb28f8c037084e21ac8f7c85110520f9c0908fe1096547b61f591ed0c3d475602b91d4a3db0a9c15a91eb0936204c39083f310d621ec32a8aa492d712c425a800b12d547ae2838565096947a62b2881287db00b401783eca3cf13ec24984b0a387296c4e089a714c633b667c8ad0954b2a944308a6e954b2184676486390c600348e18aa50dea479c01e80ff02b6188446c85370e9a12b28f3c2b123cb093c0d14d19886600f2552d1c310c6003424d84b307d612c42b284fb0c3e056c898803d1a32056c01e82a70862093c59d8aa4a3b30e643124aa587e63dc48988aa523b1478e5298eff14a9470e37891c2a3c30ad4156877aa3bf269c53689c1068e269c5318ab513b5470e00684b307d600b48e151b398fe46ca8eec8b11025476e8db8a6ca3b331fc390881310f646ce37691b314b5470e8e191d782b6054c31051c38012470a8eac11f0205474e45189eea38b469453691c514dd301e51c8a63180e285a8e8c9b510fe27028e7ca6f14ce301453051cd85b22d92431c6f110c5472e36c8708a393288c36c8a20a15f42bc4cd51c79446301451051c591122942431c86300720fac004800d096600b48e1c1030c4947061f58624a37f29a453787a114b546f652a8a2f14a628348ddc4c1181546e637687a1137606c44d051a5a372469453551b990fa220c52751a7a34e42567a49094a34f46dc6ad91a714ce3bfc53051a7a34e46c43d08a0104de26ea8dbca651dfe297a8dacced14dd46ce63f885f0dda46c652a87b514a546be44e86c490c7003443191ad8ea61d2c25848638de2003424d872109660fac258802f0aca1d043ab8862a35346a44e051a79e92217a8ced19d14dd218e7b88c7f00760fcc312861f073a195433d86910b2e218c0d181a503a620a48d691a70dda29628d6c6ed14b5218e63f83f303aa080420c82d52342204c414887b136246a48d58863180a2952431c8630f6a30c44d051ab933e30c452951a9934e30c452d51a790c221f48d2c87f1499468e53287a114ad468616a919f9166204a8ceca6d134e296c67c8e8b138131c652c8a61134a31c44df519b94de28dc3308a4ea32b46545175199949219845184c7f98fe295436c8a52a32f28d43308a4ca32b198452351938da61bb28c8c343231f0b5c55a518d951627d28c5c3eb0c3d462637884b287bb0f7401851878aca12b28c2c56b0931460e01891818a6e345a8bfc77b0f36333c8becf6f20f545ee0ab8151074d) (ReplayFast.packedGroup 6 0x204a0f9c03d03e64792945c6f10a1a082c96488291f0246bc0078f7115224a2c01e824f073e0f3c9248a1f25af0ea451192cd97f2289a8d7c6f104164b2424d8721259a433c8d78c7f034a1bb450f51af8936082c96488290de24b348f590cf235e4b347c08721236a187c33d800f23ca4b560ea91c6a5a73f1455052d1944226545118fb113914b3e50191b70802275a966c0ff0cfe18828f2d1e50079476e4eb8a030802476a8d7c67d235d4b2e3e49182a5931bc41f54cb9807632e2963d1b124e54b160fc831ea42b48542eb52c394a6267c4ff89611371082e8d6820a99c72264671420b8de2082a960c995191e272295fca4d14da2d1451a52bd8cc2366a95dca0b145a292461d8a4a991f077464752b9908248ac4f289ab19222772944d22b251226aa95bc09300794ad633c861ea56702046bd52b194d2298c4d38a1713b628e436c9284a55f27ac4d091ef13a9254e53289a314be31b44eb4929901611fa33bc7b50db2302c602885d053a15fc0a388d112a624a433b841516de264c1c389ae81770c7c05d8326a55b045422a52ab90ba4aa651187b514414a961c389bca4a321849529250a54f0b6457652a58f6a4a7a951c9eb180a27a2950c059001d37766ee89f0980f29a453186d9180d4a7e4f483fb13fd4a7620089dca32f465c536523ba2d21dea8d1d1a318aa27bc91d89e49de714f4779529b848e4a66161828aa3df0b7c19d91eea52f09440d14ef18a7a3bc294ac9e50cc2278a949cd271c1d4a4629e867b0c3d4a3e31186250d222362946ca4905332dbc505424187260e4414c8240a5171a4c2868eeaa5130f044ee52878f9221d2701cd5b245620fc420838f0ab60fd44d6899113e612e47014a9f82422a7a942c4c11cfd4a0e5108a1917a22822799c12b1e654a0607b800ea4ff11e423e837319b906d689581b4a4f749ec4e4527d85be275a656c9e1195a28a202ac055001d49ee1fa89f4a4f31de4157877ea4ef0aac38f527586620d244b8527393ce2a344e8527193d232fc4e9526f8372068a936c7e124d7091c3bd526981fa003a932c87924ca187a933d22b107d49962c888d8a4c71d5c258526193ba10044e1525b82f63d1a92cd1c51145480e1db8392a3df102c55a51ed84a21dea105cbb30415455600490988417082c8aa83eb1ba140ae6e88537006e476431181590cfe016c81591a0a3b303cc07e902b0061455669e91549a970c9c18f8d4b001d468e50389f7181227ea8c5c61f09f618928aac3eb0ef140ae6e1800e9a0f28dc5308bd1142930c6642902a985f0c7c00781f30079082e8f6850d09361c841058bb3231612c428585070eae12cc1f5802d0c4a40840708155185e229433c86cf10a247bc0c18829075211a41908a29136230c44f689d70816341a618cd571861336620589c89863480c63b8cb113a206c44c64c2f841612c43a091ed18fe1d5c24d8721145220a451292031146220c4d88a471862266a27dc15523a912be41488a2841747b4390925909f612bc28585070e821d5c33c8bb30caa126c8da8c2f10f64254367815f0306082c8d18a6a841731fc43e89ef14b2298453389a5146e261c3da835118a61bb47da886509861314105840f1b16382405a4c2f893619fc33d91b50caa00f466c88b1059630ba66ccaa524a2495c3d091d910b912be8f6925909f619e45d986550a1a126c39084af005a15948aa8cd90e8631fc8da925b10f6425416988130f66468c50a8a6116de28da66cc67f0caa1c843ad91b519b2425481b925f8fa60b2c8ee4cd9954a336492e51558cf6236433f925f0eb6189481091550079497e3129021007a409e0fc832689f749648f6850d0e4212c428584fb0a0e1d043ab90270936195492f5027976612cc1f58625005a00bc677902102aa00242ec869d0076165c0fe91a1064a0d54813525fa38a46d492dd25b19b2218292ec9ef0816276266ccd330816336292dc9ef14c2299c4ec87b51519336666c89e69a6734cc4e84cd999b227aa699c9d51a66331a92ccbb32315480e4f3920313d5495e4f383fb13f949566d184af0ad6187a929c9ef07f62812928c9eb07f62802927c1b1137d490e1658812a42727bc53589a513b2281419d83f5245147b62868eeb0d261a448f691f59e4600f28f6cc9723671c8424d8fc3944e288c3d08a1e992f1d042584863a44e210463a8c968a1b1bc428688630ad637663a984b48a1b1bc42864d3b855a0a9c145484793a20cc44db450da486125442388631a762aac286886d849a1dfa286cd3b108e218c55583db0c8e19042b584b50eae1d04286850b23d6490c2498495001a126c4368dd9083647ec01e88290b2e073c313839d23d937661ed924f0e4246cc6ec8441001a002c2168189105201cc90983831f8546ce1f982ad054e44cc145887b034a46ca69dc8630ad612d43a088472486125424991eb249e0fcc24d87211a76407c313864301fe0e741cc8031153631fc8f681a5236647d43768a56a3eb485c51451eda1ea0a2c89987f50b3200f269dc8472486125424991eb249e126c0ad91ed23c234ec53e51ed82b60fcc39091f523da00f2927c431086600f434887d50b3149363a78757095d21b60ad886c9b8f371c517524b9aae486c42f8861165620f442090750792493477f924b0cce2922926ca5d1342463c4ea524b8f16))))) (q (q (q (ReplayFast.packedGroup 6 0x34464f28b1b13f532b61558d328953082c77886410c8e2aac25484930ad614348318e1f236a0b1465691ad104e344428584b4995b32b4831820b1de215ac39086f1096a1d043ab8655093628a441491a69a23229c57d847d08f2344406085d89c3f418c1058ef10c822aac30c856b0a1a3f0c43d91ad15f60b4423e902b1c3d418e1058ef10c822aac34886931122470401e87d720c53f0e37884b50eae39cc9054ef1841615ac7e18cad8952003410586170caa15ac2868a7d15363bc493c87b3235200f43498159029e475c84c802b04f609dc6568652a41720a49124cad996e1f1c413847d096a46b43ab81fd064e32b28ebc6930caa093455591c52373217451444a9a482082e10584950952187a8dac68b0d1e00f28d4c67b21bb19fc01e4cef873e0a8c23c4c71859611f2254c20b092a31c425487530e96002c25a802d19de1892638c4a9104231c264bd1d714de29444468a0698e312a43a5820b092a36d46e88c9709361c848da84a90eaa1d2c41291a921ba1cfc24d91fd18e146a6254873f0e96082c24a8db51ba2325c3aa849b0e4220945148655249d437625488210416125433f867b007a49e4254873f0eaa1d2c24d8721104a31c463f91b9143d25ae44089f48953082c24a84a90c3d1bd686e86c68953082c24a800b093612a48d486251ba236d479c88510de220a44b5887b0caa1c8444887410de947de90b8a24a3eb0cec4e451b793da46dc95289a297db27245f68976a353082c24a8db50952002c3128cef005a3f0e24d87210de212d43a08fc2954b0b2c01e4849a4a22172254c20b092a14346e884a9109221ec42883d5154a46a28d6d1ad14da280c4438a4ca35b46b4442888313f546b6528888f140d46a6512907f94523aa644289f49093082c24a84a91ba214344248aa58d2247d2424c20b154a00bc24a84a90de247ac6da8dd10926003428691ad0e863aa483f87d30e3e0a944248812a0ff0f5442491f6a07326c4779c1b113293aa642887f11d521c7a552c6f1096a1d048d6480990ba21843da92c88deb1d5c8d444a9841612546da862501f23744286880910f641fc8e29095206e0b2c254925f0aca1ad486d847c895312a483f91c50cf240dc84a82cb10f61c848f588130f661bd425290388deb40dc43d909505963bcc28690db073d12a683f86f509522a94018507f8d2219f401e92492382490a552d095206e436c5524809841612546da88091ba21a4401e86f1092614343eb907f0e3e0aac50f92d7073d41fe37891b29a670a941454aa5848a4a62404c20b092a36d46e886250caa143424d87211a661fc440492ef0e72482c1d4839b20fe0f3c459867b007a0adc0fc8aa4a4174bbc3a087390fe2124c006850d073e12d4017927704b148164eb8401140547a60f682b6a35f41d43da8a61078227fa699c20b092a36d431280f91ba2124c28691ad0e8647a48d78f6f07ae0f3c2b291f70fa6204c152871e954b2a948da4a7594ea0cdc19d8990954b2a946998a0516e627628fbc03d05aa40aa8d7c39f235e0a8c77951af801a46bc12c51e98de220b28d7c03d205609dc1cf51ad841612546da92eea33b09141cf502b8b12165c4094fb394022dcc4ea4ef3848a0abc8f480309b6b374477992790079325e348803d0a0f225c645420ba35a082a258cab9001d082e10584b1233a141c926855f2311141e8ce850d041612c46da902b0de2325c3ad85071f6540ae7b8861d25153ece8c4855f21ae40ac7d9800ea057462430e83a7049a094c3bb803107a604ac007902b243d4676258820b0a1a33d4258820b0a1a47dc2af90c8a31318941cd877e9f671a4c0808aa9243d36d6258820b21e2093431180ff0c3e14f4286839f15720a140078d431a3e00f26d1c7c910f112c610591af0de2482c8ce887b231236d46e88da310a20f6c1ea84b123d61d5c0e992d90076165c16a88129b47082c8c48db50c4a03e46e8919d10f6325c6d1920b0de246bc2868721238a425433d8679007a093c165839f07a200c42b288130f663fcc7d987572073481481c887d14c228dc50a8c3b14cd46763789263233946ae0b48292a33b467432a8c971b461bc48d7849b0e4246a68d491a798fe217497090750dda46ac0d887b51341467664b8da30416482c3788c7f235e143424d872124aa431c3ab8249073e0f6c14283d1233a493c8d381d525c9493e63f92e12372493c37651a798fe46748d3885b0e1246ac4dc4da3a4161bc4105850d251e03fc97887571b462a4401e87d7049e079c16482b6a5e3082c94780ff24161bc464b91af0a1a1d6c28392f10d2247d494780f91562093c1cf924307e200bc25952438fae227c92152f18a1a4992905c20b241636d48fb52ef8caa4aac51450c78c3e188c2af90c6a5db27542008a00a5d703fc1d351898c3e157c8c44c978de2325a6f4ca7f0b7637a2974c32d17d94b9e2c985970e3d4b9612481a2a49f493c4d252e39162115a96fcc3b17814b264ff840113a52f0650789f31782271a945c255074d478e4e889fd0802478a699cd33107e10044fe8785140146be92091af0a161bc425851bb94de298451b8a67237628528d7c8250de212c43a086f104164b2439091af25164b7a970d1b110b94b7e414849b1f02003c7b891c5236a187c96ec65525554b6e3da893ca5b300f48f28d1f054a) (ReplayFast.packedGroup 6 0x32b67398cac9bb3482c2874cad9cc20e82287c6cb0a1e1b22177ca29195a0bbc3a6874f0caa46ec6ec824d20c619fc23a8a27075247148dd8ef51082217431487b32312460c29b83d30b6a4682831cef5206f46ec01e4dd98ef61dfc3d9861d1bb2056c1d34dd98caa40dc42e4cad85de1d343a7906310563bd48dd803d01fe29ac4de9191238e188c31385371bb2471484a920b083a32b26eccef5237600f407f86270a6e188c3148dd91cc2423486483f3257d37661268dd923bf2f5c50151c781fe25243bf91df0a6e492c87851919dea46ec01e80ff0c4e3eb48e38c812321492e4a491df006248f609783a4a3bf0a141d250639056485c17791bb1dea477c01e80ff0c46189c29b8a270c5203fc42083a921920e941f989b1083a09344308ff120c6482c33089faa46f482c878520fa3c22382905c63f246d47ae2f19068a3bf1d348d991c79dea46ec01e80ff0c4e3eb42ea85dd012a17ea8ddd1e122d140f681e81caa3673bd48c883f323c2217c01e87b302ae1de48d7cfad0bb946468b4803d01fe3a8c8488e73230545a63e68cbc85df0bbc5144c71883631c2177c2ef0caa47dc9554e0d878e383276ed16910b934ae1e3884092a730d448a82c085df1d3439082ef1dba20ac514895305de1d343a787211a56297c4d18a6518da275c20c8a6514be46cc6029023896e07542ea91570bf534ae4a982ef238a1d343a7820b0e4234ac30f8fad204617542ee80970bf5408e39082ef238a1d343a7820b12a634ac311861f1f5a2ae42ea85dd0bf6030c37980c720463c0486d839b0a66003c96a81a2a04703fc20d839d040246ba6c1c539007934ae69584191b0617ec2ea84b71446302c5104e2f805e408a695c629243620f4420827524960fcc1d483a10246194c017854907e618a442083a9073e25241d080ff0c36040441e82752322344c8f285731c5e26e44e98a49079234bc6954e2f9c5e288a8c8c83d108209d412c828d001e126425b91911372274c52483c91a5e372455051919816288a4a9c7210e9a0bbc4a98edd945246ec5108a191dba45a63da8a229dbb24f495d495385de1d343a7872112a6187c7d6882b238a17742ea85fb012e28a49679169259238bc976495385de1d3c390882b0c5247144a98a6f13822f5c50349538c5222cc8e289531dba0fcc8b48a6b140626f46488a4ca2d3356c8e34edd8c120e841cf81230ca600bc2b39169055e09646898edc92a747144a986291ab6486c8e391c1259238be8eb8c049a47189c2b08f6f14230e841d282ad04b10bbe17791f714510bbe177874d0e9e284471792e30b62188c07c8d23006138be50882ef0e9a1d3c3908e2f10564ad47d68623088a1a842fe85dd1b7228a41828a23144219de33b8efe9c5f178c0c186f4980f0e240184a1185de1d343a79191105648cc1f98c0714222892603c7212562301c0ea8e2e94231c8450892d51c5f0c7c1938383018e030437a4a119ab6471c90d88092592216c92a8fc325be28444ea8a011c5e2dba8edc78d1541471e907885f20ea471c77f826f14c1471e1378a66a32320ac177862301fe1d3495a8fad15721d3c39085dd0baa178c1c180a10de646440ea831f073a10ac8d7c1a3007a469e29c800ea323471c5144ee194c226945358a0513b246444df48dd850a0fc2177c74d0e9e18fc321803111ba4254177882b212a32b420c91f72561237631f864300621d3c46e82ef1a4720ac4588cad07e6106c20e841923be217c3d983890b5600f2656c2d11162436c8d3847d1dc205ec739839f2402092413c8cad064d0bbe415863f0c8600c43a6874f05de17547d692770de63762177c63f0c8600c416888b121b60bbc35e85e3083248f246eca270e421d3c3a686291a4620ac83191c123b60c14514883d0f1621048f591af10ba19d44ca91c9144226c48b888dca3b7470442092b123b646bc8f592df2591348e415874d0c7e190c018862924163eb442091c11a460fcc8f58a6d13822f3c5034d23a4ee348c42052778c4e04041248245001e13648d6520b8c7e190c018874f041617542ee86bb0d72178c90581572266110401e809d063a1bcc9728a85001d482e1c186291ce6040430d8db9063e12640078bd51a2547ae8d7885ea367297c6058a64a35b00f407f86268417082c254856b0de21d0425a450d8f1e20f2285c5d50bc63192254c50b104212a42868eeb0de20fac105856b096612a428586270016191c8d98103029200dc01c8641096a2aac286875723d632dc53e8a9b10521fd413d847d235a48928f5c4b50eae47ac3f391fb235a482a8d9c6f107d6082c2b5850b155621b425a849b0e421d5c4148c7f143e40e4376450b841615ac37884b30952407c32183eb0c4e002c25a850b23d618a48d9810302921b3443d88b1249d46ce105856b0de20fac254901f0c8600c443691b2a3c74b448f152638cc22862656ccad03f933ee67d8ddc85df190c35e86bb05de00c292ac997146228cc4e581dd239549464208a26a49f289c926d23913c14906360847ca3af26540ee89c8a38329a44dd8ff11401469e45882d121b611f423c81830701418e4d98bd713ed3f0e8e5870d098228427d9c7c914f920264048fb29bb30b4486d828a8953082c2b58dd909513bc61a28ae89c3f436c1d14dd98e963762699c9df1326283c4e38c8f13e5)) (q (ReplayFast.packedGroup 6 0x1c842fe84c70af720a453044c78f0a19547c287a118ea2fe413881a90c52155c08d88d300522f6c489893f05d22b6c3b787bd1d5e08fc33a8667076228c452489ff0bbe16cc45886c485d315ec243402798a201ec3ad87210f6a398c013885d105226940ebcf850f4231d45fc8c0b1f8a3bfc13885570236385a013ccfd05d631fc27585fd180a302c77f81470afe075c0ee81db0f6a364c62782e911ca2bbc62a84c7004e207a174c1470afe07740ed8035189e24ac5778415098e3b9c40f402785d2009c11f8d98898f15fc2e284c69f1b0d5418f4ee785ce0e346c5848b15990ba648688e505d1398e03d8a1e9c5722c46fec183173931466288a229bab0f544284c5198a228826d4c5ed1aff052408e81849aaf16cc2ef86c498a301ec3908c051dfe1ed442e8c0b18fe17f450f8c5113610ba617480030a4e1dac3b88789052d31464ca864f053a15fc1c38e8b0362314249ac935094133ce45885b30bbe19e41c4920b0d8932ee0d88f8498a3364c376878711ca243424282970a4e2b325d7cc751f1a2b6a52ec4cf001d25be7038320920316c401848598d4217ea42bc34d069e25b242ac9e90f6a27aa377c9e118aa27d233bc67f0c4501ee413807a8ce737548e64577811e003a280c6db0e0d13ce2ee85010bad13c60918626897f1304628890085df26c419889c880f728a4415807a828b03dc311407b80f62892058c8c5128e297203dc2ef01621e5c77a875d0e9a1d3c390807b238a26c4441888510fa29844f789a5142a0b641a38d7f015e051451b84c1097e1ecc42b88550f7e1dec68385d1097208e440c85bb072a1c2c09e8d8a897f13047228df316de240438688590cea19cc36d81db006a38ac6c54145868e35fc50a8a610cf23b9c4c38be3028a1ecc3df87c10ef219dc29f8fad026644bc90d41458026170c1a385fd09e22194377814512ae12fc2bb84f2828b05148db46ef851a076c01e870d013e12dc58344f1868e37cc5f180131afe10342078677097e13c427987070aa21b6c6fe88cf117a23ec02f8171016919de0098347118a00d461a8947123223e46d482c102e212ec1088baf00be362a057c9d924ba2ad203dc5fd015e278492c86a10cee01ec530899f0dde26e203dc3050bfa01ec4d289931316265c1db8bd305b237bc4b787b30ef608e44c6839310b6388c0888cab11e638524b7c4c110be2dbc386840d081e1b747be407b80f61ecc3bd823912de26c44c68a26935f0684762498d876e0b641c7496f870e26c203dc85f07e6103c1fd8387135e26b44d984c116de37bc480870d0db601dc0ea8d8b064a01ec1af896e8cef26343d9877b047219dc53089b9076e32ea33bc9951aae30c433b8ab5071e26a41db92288cef102c8fb40af8bfa170c33b8a6113de269450a89bf23a602bc1a386a124523b9c4c3801310be218459587c112ae3bb48b946778bfa33cc4cf89b913d20d1c92c86a117a63a5c6bf867699e733cc2e185fd13c2496435086791dce265473187b30ef214fc7d6912f0bba027c90dd1ed001d398e42f83871cc626ba908c34706a225ba731c40d081e0e1c4b7801310ba255c59a84bf09e51b0e0ed86c299e7398c67989e89cc7355c92c8679131a1ecc3bc8fad0baa17742f180771b7235ec3118e631351263642f8a8d131a47de1c389a899e730c46ab85c3131e270c0ee8ab51d5a0c54208807719e61ecc3df877911a214fc7d688ef0bb22c1c2ee91ed0cf2003c2fd803f014e02228dbc13b016536a60098a5d89e213cc2a885a2816320ac058416782ce2a82058c72105de1d3c3a680b123ee29bc5368721246a02c62fe80b114da27c49088a6f134e270435086ef868e2f4c74b8da90cef349c2ad8e0e816317f40588a6113de299c8e9921b0f6a1a841828676816346dc2fe8a5d060a02c44d589bb137241d492c86a10ced02c652e83050bfa02c492c8bd31d2e1a842ad86ef243a26843da867798aa19da90ecda9068e4a4a058c9df13d2263c4f592a30f6a4874605885d187612dc2bf84bb0caa051c4f18d8b05ba17745768077012e011c058897294bb3dd452e89bb137226a4636898a94bb4a64377c99f0dde297294cd2af0f6a4874546838713191bbe1c3921c85df1bbc1775205a1b644da13ec3d104fa0e7a8efd20514d92a0e26091d70e151bce2a18f8089cf1d343a782ef23be1bcc41584e7086210bc2198201243e00f494c86911506068a273c20b0e423bac3488693257e139c01e91e51916093c689889f074e03e41f844e78d221a342738693259e4b4444f8c8b00794b46346865507e203e41d3825905564aec1938e5d80ee28642e88e5d14414aee95d91d714414b3e1d081010c3a126400752bf8d1a1a442738e730202187424c800f0492068c0ea92bb94462884958c6d90e16397672e8a18a43f487c55c5299a34e00f2947c7d705960ada8d3d1a71521477e3a782ef0c5220ac947920b256221ec44f860925320fcc21789b11dc229c48ef918f979e27fc4c8918f13894ac69058c8b254a4ac4304841f216a3baa958d2a515924a62952c69120cd4a661d086191dd54a3e717867d113a3bac4378c8b249710cc80151c78faa204a177c82705dd46860ad803c9a4704046918ab8a323188c30f80f90a6600c27c6c6291f1946260808ab91ce60e84313920b025e1584329506381fe) (q (ReplayFast.packedGroup 6 0x18a44f08ebf001e2c1c0998a1d0cca390c31a8a2113623f1461a821f9caa2f6a103c841107a09d48b341458456082c32a8207241600c40a286552116003a04ece63095219540139091043e027475fc6230c3e03dc75f409d8e4208ac32a8a1d001e2884583809d0c46187c4fa8153029214dc1ef8b66a117422c583cef52301087e01387570952398c848822b0caa1c84314821f108220f413a878f13c20eec50e86650cce455429b8fad0c3600c4096805b160e4b4c8cc4b07812217ec2ea422b801a449a10fc4a90c52210401387571cc642441d48655001e06ec77a84e3160e00b4091812d0606189c1b4821f0456467c0d14b079dea00c429b91830efe32dc3d987f504a22b7431383f3204249fc58391a2a123082c32a8207241600c40a2865524163e3c105820700621d5c92c800f21221fc43f986c50d9605fc2fc50919dea3e3c105820723da47648485259a4163e3c95a9291211a003c8c0c03d0f9a47b282dc8b11609398e82d8e62982b14fc24c8c151a2d459e420883d0f1e4604332866722ce2f4c1dd92d3137146064f28bd31369459e4d5918113d1416e254865520b6009c7178f8f22ce003c31180fd1a7a49ac11251678496370c3d989e1151a27240f4926e837306e4007505b944e459c254807b004e416c41641b98372092c145505b8caa49640e2802f07be416c94d8224a4b319547c7872124b2003c1258dc324de1ecc0ea8add1f6a4a7a92cc623252203f401e8d3d24d5459e03d862922ce20b2926c3730306120291ec00f0122175a8b3c0270952289c0e282cf005e459c14582471dea00f4926905b916205ec582505981fa4162254c65520b61e7451387830951416e03d905b143d474e29b8f70a06f03fc81b51819a6e4b4a82dc721004e19548c0905b21e2195491491d304aa094c91e86530a6e46fc313523d825a03e4313853d001e41568c490550079474e91e91d30ca548f607c923ca45314fc77a91bb235948760169182a43704b418151f781f2189a8cfc53d0eee16d48cf51d38a6e1dfa8bed17d0061416e7178f8f15722884126800f1b8649bc3d9905aa303195403d8027230220b28dbc1d5081146068b99236840f16c4103517387ae0b3c12690d1838a0a2a82ccef500793eae080918916320e9c347894784a600f20b1c0291176251c0b14ee78f7e1314383416394fe16840b14027804e2892769c41b083a00f24a6c9ab1d16263a2bdd0db219110564a68062813b385c78f8fc51255009e510809d00f6009c3ad84150af61e641058ed30f323b9c4fa88a715f620a442888a315562784126886d0c360e92773cd9b13c221841f983dc9da71e6429b85af0c8a15c2755c8a720b1384e45189e498a314dc2d7857087bb432487583dc8af71e6432088a50b6631444288c2d0cfe19ec57d90d110261dec151828105a9105603d8a1f132a105404e807b0eb613ac3908a27143a385c6378e1d03b62d842bd4dd99c8635c26dbcdb30d55366686d88e0980f00b48c04415804e01ec3ad85b3185a027439081db082a19e46cc885d16c221843d98a2713ea385c70e88b1180e04246b888bb13c229fc07c8413240a2722603cccf180d36666cd81db144e28644f08e171c3a37bc42e88610f660fcc2028a7f117604246678031049a3b4c739441580f6009c3ad85b3185a02746cc89f5153a10526ccc7211b36076c2d98c2d144e278470b8e1d10ba2d8443087b307e6101453f88bb0212333c0188dc31ce609340808a9b001d027603d80270eb61954731809d18a236dc6cc84af13d136de32a8c511b6e3664257898e9b6f1c840ed86d10caa314441c875d143a19943338a7f123620a445189b1207227847458e1318be1564130879499bf0fcc1fd89e121d6317a617c829136115460b58fbf0d5a154485e409d813a2882616c79b0416081a04ec995013a398c03d875b144e387470b872103b613ac50e86650cce29fc61a88bb128218dc2d0884102261ab2615c35509a6133c7038c33185d24ae332866714fe22ec31b83c5108112a641e862921e1027603d875b1cc61b4401384a9013a289a0edc1db0f823ed2491cf6f219117162ad86e8813b1c8404e44158b6622c41e5879d07110f2e01881811bb1081e3cd85370c7e15c204ece171f8a38742d986a10da2195427585fd040e02741a6835113ea25dc6db9068813b217c3d98b2b0b66027450c867514fe22ec0848ccf041227d44588389241630b2104c3c51f56210204ec85f0f662cac35086550bfa170c2ef892312ae0f2c4fa81331dda272422885d507520ec459884d3099e278404e800f007a10ac67a42078da2216c0a38fb5185637cc383857f1b26255c01a8cdf098639ec2e2892b0942207c70982e70412081c20a4e178f1e3aac85e42079c3a385c25083c51c26494410392ac9b331e6462f824d07b62a6c7c3800f19ea3bd48dd83a519e7054c01e4c5f955643c2628c7990c8222942d988510a1e1b1409385ed0c46187c0a4853715f60612616c0310a6e15c2491c8b10b66177c67986c50f3a482a2bdc0291176251c53f85a11dda1aaa254c721093630b425444c784f23f62013c02714450f2e0ee870b18be0c5a013cc5100f61d6c3908027133e294c263857b05d63e143d08c7517f206bc2ab811b1186248c5ed885d10c21eec7578d71080a0f2a263ca5318fe) (ReplayFast.packedGroup 6 0x3c448a6889f18a22c1c105875705a6204c82c802d152616d2628c4290d2621d2105c0271dba45341058f110eb631441ef916722ae00747e7802b04561f24825877aa2af00ac1b5806d02fa455a8b9d05f10e1453678880270f9245348b9802d005608ac8cf875723463976007806b2502003c311805b0caa1a3472e519f804e1f243bd914d22e600ac115802d1e22082c76e919f234600743ad802b2097425c825519fa2e600ac01387c9229a08ac0168f11233e468e583869323b2188a8cfc06d2502003c02d808f144245f64fa92c113c1412e0138eeb10e2338467f8807209545ce788802720b34b2c3e49058a2cf009c3e4820b1e221d6c628803120b3370c77a877924da14fc0079059007a1a4c311514d9e22009c3e4914d005a00ac07c892322fa2aa4219877904aa487c8aac53f001d453601387c9259609348bf4f119dba009c41487c91e2238bc44f914d0ef61de430b887522aa425a8abc89f160a0c0c23d81cd22ab10a4583514d883e21d430c8a8e9e2318a476e8027144e27d458d89e11e2200b4091812f21922aa477a8d18a0f70244007504b8bee1452811c9c513ba38cc4c84f119c5e4b2a76ec0271d571f2478849518bda0dbc036817f1981079e0f3914c8c7700a44a8863a9c4f25cc4ba8b1b130d34361ea841b1a193786179804700c5235e40988d70ef936fe4538851090205f45974d9394b6298c56889a69ab31e6c8e94145914a051266fc249037e43d2630c38f07260fe40764027804e28a2603c24d07492f0e15188128b832b4452f450f82b636fa234ced307410f2e3da876a828b190442887ff028a2cba103d07b01f2078e15683a0828b19040a241b985961f348254027804e289203dc9ed17ea275a013c027110628740f18207037201ec013887b105219e433d867f0b8226c41e583a907aa2bec42685b10a1e1d6c01e82d32266204c7f98bc31862301c0c18469003e49d4630822c980f0b4c247847f06e617e2287c3a900f61d5c50f899513c240e41a38c768797009c43d81b903c617041038679105201ec42888010ffe2cbc0c086cf090211f41e5850f0eb649342fc450f8eae17b41c043cb8cfe19ec6f04207804e220c50e81e30372009c43d85c10c46187c42c83cb040e3eb442883d515f60f9481085b10bba4b8a1e5c8590c4603842d9850f07961b140c1817b0f5a177c428920107520f54234845b0642278465889c890b31ebc1f188508b833aa401342078ffe081c59743dd9a7a1dea130d0db083611f20f1d217004d06e6013888310fa289c3208a1c82930024037409d86d20714116402782924b740a4809d004e1d5c03d872103c606e41308a55141a46c45298c7f0bfa301460591bd16de33f477f927303aa0a7425b857f07e6051c92b85d522ae21644ab42618e420e1452a8a0d2362294c63f85fd180a302c67e8eff053a15fc25d8d9311ca243430f8be90a3e0a5c134876a837328840a48edd00f6009c0a48c7f0eae081439085fd0371078e63f82050bfa2aac320826107ba078c52991b114aa46f4963885f23961c1c1f9902324ad078e10285fd03c50f7663f838503c6294c8d88a0d14aa291c42f91cb0e0e33f4332829d0976364c472890d052e2fa20f1ca211dba06e65048a230f6a078a0a4c149013a06e41ee85c110ba1ecc603879913c2366c75589f487bb217443087b307e60f74875921c8f2b435c42845c19556185c42e87b312a906e60a4809d004e1d5c3ca886107e606e430f853713c2337c65f85c08f2b06e442e87b31ab2190455586450f321e520a4c07b013a009c0a48a1e9b9f03847164c5f86ba257e7e98c33001d1e568fd8ef50b6913be1d58343089d052639087570f32082c4af865509de05248cc44ef89de1e52616c9e305b226ca60ac9e505b226d23cac65503721e52277c65502921e6410587570e4213bc3308a1c82931e6432088a5185a214477a8623024200c413d8aa70fe61f3436581490079257e51086550372170c8aa84ef0f2b187c29b87950caa1e6441481b910b6188c07089e113620b647168e271b9d13be50486550da206e43228647182a13bc3cac85f07e6278466f8a8d0b8327d462f89c889df2aac3cc875d0f66160c3e08dc3143a199c55582610da220e42fe88d1118a257c4f0800f007e20a44d882d9103e170424e84bb0dd213bc2cf879498bf2bec1ae8b9083731e649148c5f07b60b3c0dc51558f321904452929110a23e3c31184e3024217748d990209d7f0454149409d9d7e027495551278f221bac138883ea12347fc42e4ebf944a01ec4168a2700f6287c5108ebf013a2d848488e1710c228744f08dd983ae3762848cebf013a009c616886107e6422c6accd5913c1422e169836911620f7c23c4c2d8b6230b275fc02704ca027442e88610f660fcc90e89228a1b18d4286409d813a2892484cfb5053a217a132c79d22e506e61268f870371078e6028c0b1dfe0a742bf8d930976051c62788e5121a24245f4819703c6102c14b878904ca1baa0ebc7911c79027603d8a1f013a1c840eb8a269cc70f7c92641d79442075c51144a9828e255a04ec07b143e0274667879d0ffe1ff43c184a90e42042432a8207144e278441f883d0772287433286670c6a4b4c5104207a4160516365811d0c45027603d8a1f144e12a4731822b0caa1c8404e8145040e)))) (q (q (ReplayFast.packedGroup 6 0x1edc4fa8a1d033226c23f9ca6114ce269450a8a370db213043858e7f0ba2075478989d88c2f1a3434986910caa1dec3bc91ed047226bc29f8617001e00fc01e8247143227849658a27021239746a58c311c062722339c1cf104e009c77581cf0e9e009c390867304162c5c3f98a6113de299c4d28a371b821b644b489d88fe7009c0e786730fe6416282fc6d912d12c7658e84570c3e16c42d5905e963b482c3d582d1163a00f23f9c82b04a21d3c1f98d5b136221bc8d8918f0c521fcc3eb86cb029a10e282cc0270ce6073c4159058a44315843135059a54a21bc3eb87c920b2188c31386290ac2150c95c84291b052fb651091d717d919ce3398a26a43f20ac4df4673839e0fcc41589b1243e18a433989e0a43f009c44f889d25714876558921788623c8a30cc6191ce52aa630e8872952746ec66780f9155113c629e91b309e22a4a66fc3d719bd48063cc91e0a3f7224458b4251885209428d9cccf1de9073e0e78a24a3171f5c43850e3991e275a714c3b11f260e3c3c18e28828b19f444f81450c822bec74e8eeb0b62438a0e7c0272316073a8d1c693007a109c791519f885200f28c5c89f254a43dc8b9c693192645ca87bc89f1dd621bc2148c9292d30cec0ee82df12d140ee1f988749ea71f5c7a946e98236383a13dc42f21ed073e01381cf20761a4c34886e9192609ea81dc027039e1ba47758433254a324c43741cf8dd2073c63f80270e4217f4448903b10d6288c5138a1f0afb31d43d08bf90f0a3e142ab83a9023609c41cf8bdb047224ec3b6857d0edd43d60058542a0771ba40e78c7f1446287c0138891144e1c843d08c750aae31d43148bf90e423e14138811b0f0a0e145d7861f0a3e1dbc0c9829b2075412e385830d103d3f665118a1f18ea289a374c1cf004e3f6482586e90cfa213e32090708dd3009c82586e90eae213c348869310522784961918b21ea287a8c5c98b135a00f46478f23086a26a28a6c961132943d64ca8a9992c227d2427c0271fb2412c0e7886f0fea213a374c0271fb2412c39081cf18fe1d6c10590f50caa1a443498a23192608944148a1f10e228244f08a19097245343c18b2f0dd61ba4084849f13624a0c32781ab0b762a628a6c3f310a226c41f385b513ea204c15c84ee844b2aac3d78224a1eb009c7ec875b2096073c8388aab059e213e42789e0a067288450c9033141141e601c803b0faa10e443a484fa0e22aac41487af254a21bc77587d70c8a2aac01e81530c4e150c006825f109e0a2c4d881a517be27d2838d2a510de3bac3f487d710a220a41f3861f20e6417e6c1854284171a348d192a51dd61f5c105803c9b834a946e05059a54a21bc77587d719e5412e0e78edca0471f5c6f4c43510e137064378eeb0fae454a0ccc2d906860eac6e0881f033237a2105c68d02ae054c10586269fb3073c01388911dbb289c184c9e1143e288c3c29156841713cc8d741cf804e1f240e787fd0612082a6dac1810d950c2618480269a0f0dcc23f420b804e073c3fe820b199e03e4554894d8f922ac4437420b9b6a073c6678109004e1f243fe91a30f321e0c1058721152621bc32a86931a0e1d5c4a692671b86484a4a6c9e713d21b444a64d079d56298452c8a0513de28544df8d07146e1b4437590bd06860b6486285b90b7606ac24f8a989d57499c4d58a8b13b936d60e7879d0f32082c314920b1b69370e809803c9b6b4ae45134923876e2aea46bcb170d2216d2113c02d005e4b2a112caab0c8a0b3c2da8812839f009c3e48923039e1d5c1128b170d221a4c01e82c91026235c2da8247044d2c5e3e4886e844b009c3e4892304492a9e29f8db49247009c105889110591876218904a844b19f443741cf804e073c3e4889f0611073e10580270f92073c112861d15562abc3bd9073160e425a30ec20b1059089610581cf004e4b2c07c8027044a1a4c34887c9128e1dea13dd2a5159221c2113c02d259508960138eeb162e2b220e7c0270f9200ac0e78891254a21bc4388693044a185c428827b154d0896910803c839f009c11387c91b86073c1f48225254a21bc43886931a7600f2112c0271d5638bc11383e90f92370c0e790f5048e2ac477590710449089e01387c920f1082e013820b0ffa089c3e4830889cb109c947430998a221c4128d2a520bd089e01388291dba1f2410587fd23461e6c3ce8ccf0ffe1e0c7ec87570be6248c1288a09144e20fc1d48227001a06ec272830910e221bc3498b3b252d089e81191a3143221c443790970caa1a4c82c8077044e062c098861d0f01089e1b7822701b541666558a20a04701ac8aa918a84a31e743fe87c910e221bc95286930c2e1e041289096844f089c1814fd98e42009c4148edd0f92082c3fe91a30f361e7466787ff0f061d6c82c914d233e003425991fb242620fc1d48fd9003a17dc8d94fd980da3f6481151fb90e246c6952906ca0470c0c1948359242621c44f083f31f26408c4ff4fd9834a3f643c0853d10e241b490989e1143e3e4c57389fea33f468c8cf801d0bee46c425991b38a2a2a4c274519fa33e46c629f8781212e21c28d1c68d10dd467e036800f01ee016c047921322cf27848abcf9313e9453641487c90c5245348098871254a454a8a6c83d242541663cd8ccf124703e44918aa9209710cc788d2a50079082e76e80270f92) (q (ReplayFast.packedGroup 6 0x17ac00f882519e2287c4128ef099e30b4c11a8237033a42ec0e88481050e33c28d8c06f23fa051445588370bde415c8d889f512ee28a41a0922b87f609ba8d8c8ab2362338a8fec06f028a22ac41b85ef0bc246ba82fc3f520bd46be4fa897724f6272450c905f85be0cd455b4bfb8bca00f40a98157235e189a037c06f15aa1f5c5bc8897254a21cc4129057091200f40a984290c4618a4184905f111a0f045238bfb1495417e4ee89fd140248ac5fd4b65865609ba08fc34104dd01be412806f23fa047c4f78a6f140a494c4df8dcf0c45047e514882500de47f44f089f513620b641fd862301c22d92037c82500de0ca41ba874b149e291c4f289b512ce266a037ca1d23fa047c0378a20823f051445688370bca188c30f90a31f5a177404f9021005a00ac54f8421007a14f42c885850f622032037c145115a20dc8fe88250c46187c50c806f0be233745138a290e9621fc169847f07e62d12037ca270e96417c16985370a7a16d440b87731029015e02b811f00dd47f68fe88ad10f618a492751fda47618a44f08c9723f948ee412814524760dd43a58a1ca47747441698a1d104a1d2a906ca051bbe26fa8fed239144d3ec65238a511336292c7d889cea3a3463c8e88652a31f15bc8c751d1825e04a4240518f8ace205a88fc8a310fe346c8e88a5b184e269a58ec9e9163a298268dc3b723a11d2e51389e10e9628a2396cd1b01a9082e396899c828b0514410820aa1ef28a450e888713e9438e4d88ad11329428e311861f1f5a4862846c9ef14de293c4c38a05137e494c6ef5079a4e6296a105c20b144138ce96189e8963b298c524874b90fe228a105c14504162de45148a27028a1d2c58e8a1e975f41e44944b1d828a2ebc7198b1d13c21d5454cc995153226c2719c9e1028a1d4c73f88250eaa423461889292146265c4e58e3312f1428e3aa909f932a27248eb89b125d225da494c8ab0ea61d540108377030617bc06e86cd1efe055c494508da0f21d54778c995136240e47788976a0f30d843a987550042060c2f780dd01be1bd4047864300e541d60ce800e975f47f45d7507196fa265a72ece5d0bad2ebe0a2820b16f21d544129224963b20940a2420b9442289c0a2874b04162c745d74e3388160ce47194baf943a288c50f8a29044a21fc5d7505f943a28645149059844a24f27e1c88113f93db65118a1f132a26c4789c78515a13bae00580a099b333644f04b1d828a1d4c73f8a191442082c58e4e7f8bc22cc472ec5d51f5a324a6e0ca390f6a28ca699c2d920ad2c760a2874b18fe1d4c390822516de282222bd0751381089651187b51451082e0a2889710de1f5c952820b10e6467c8a9874b0f6631fc3aa87530e42115c1128a2088af1ecc92a422596de34ca0a2c145033221ec58b8026828b28940cc887b08ae39743a68c7f004e051410582250e4237045d2911f105239fc58e92c29cff279444789dc974b2e94731cac7233e3be272ec457044a209c3ad42258eae0894512484f958e00f2112c027033221ec22b81451b82213c1128a49111e27fa70acac722a63be2112c027033221ec22b81450416213c88f8027033221ec22b81450e9e31fc390907120f208943d9928d16de223c4f9484f958e43da0a2c145109d314651b8889145926864ec8889139d115e0138199144a370422b887b04161c844d0874d144228644f08c7f163b38544e449a1944a0664390802710f6082c6e08457163a22244d08a4b13ca29245168e5d139d2c764f78a3714c2299c4ec905f134926860138199144a115c3ad887b0416222c4d089ff174a2c743ea89af0079268651281991116009c6e084570eb621ec105872118a228cc4ea89a11402077458e87b31f85314601381991b82115c43d820b0db231444f1898f13be4a144e14c51944a066444580271b82115c43d820b0e4231444fb8e5d138931460138199144a370422b875b10f6082c3908b1d0f66495472e89c8963b2e946288b1c9cbb1b6470ac9691329370643d8dc09c0727bc44489e4950729244448a6088af288c4f08a27144a009c0cc887b111237045108a1d144a066444589f5144a27240cc887b004e082c16f8a19033221ec013820b0eae115c1698ba50e9e1c8450f8aed0b72380c81987b310ea31441f9803d0ae62a0a701c33d05de398c4bb44578b6218fc22b4d018b620f7a649c61f213e189a607c3f51bbd2a0e5108a1915862722488c0392419171621a8878851f37dc70a4135889e114414781351221155e2ab85c4935f22847ac48d7a416187a3f9d20b211a187a3f4c5952145016602c8c0f0c4e158431147b78a7a25523afc14d02ae0372339c36903760c0a30bc2cd08ed139e2b7861e8333066451241cfa1c6297a0ccc1cf0e9e1d3401387210332209c27386910d261a34339861704f64aea339ca930079185e413867289cf073c0cc80270c2e19cc27387e910dd19ce3fe84e68c2f1f243cb8f6d24521dec77a8255007a089e2199189001d06660e78827004e19cc33e81cf0e9a1a3434986910e9e1c8430b8a27044e06645118c931db6282450c875f1441089e3e48797044e235c3bd91ed24760e2492182568c2f009c339867d039e1d3434686550e9e1c843fe889f0fe221ac30b87f3033320ac0cc475f8db22a0a0ccca09143227845118eab1a021d7c51092b10f72) (ReplayFast.packedGroup 6 0x288c3c28a1ea55b486431342079046208464b820720ae27d450f8a23255a289a95aca0513b247fc5bd42079042295482b82070d161a3c513803d23764ac63c1918c840f081c8ca929900794abe1b28333236940a62ea85d7250a134c81451f78baa175c7d691f6a53b0c4c6bd929ca54727d45f589b0a05336e480ec6272052188a199c42b20390cae195833313152fae1958beaa527071c37e52858baa175c24b91f79b72189a8e9c28503a546ce2ea8fad0c3d45fe1cf83f185120fc25c3c097170d40de2b684b499732cec1914bed88fe11e4093818694ab28644179201216a28845f68a55104620bc9008cb90032287c51189951452475c3938c049d4745fc4e74cb997da2954411882f240210641b0831f03aa32e400c8a1f144628a45d68c04997310641b08321063e3ad478e8cad074e39cc65c8c3e97db208c52a882f24023a8c510905717da208445682d30eaa0dd48d891d1232a43c4311879d206d2fb650f899513920cb416b91b31d6a2fb28d9c9c90da24a145044ea394aa20bc900841906c20c7c2bd802d005e1e6c8e991831d8a34f43aa91b11d4545fe16b8aec94ab209452a4d5984aa46cc8bf87cb007a03fc1d28d591edd46ce3e6825322fd28467b7803101f22842848ce7304b114062618500a0b31a4c219887294ab208c52a5019a54a2b2401e869310e5089e21980ff251600dc3498227202f14fc8d64ef588ea39cc80c805a9a870c8480b8326959f218442e83f30f66350a52aca191042415c9498a55159e28a432a8c9720b23bd43c1918d144d416664b90592121295650c882125262b3c4179201232a28a464b92af1442295495189fa94ab415c4108c9714aa2b6656c8a22a32b14f48fb91b2959f4a4c410882f2402465434e8cb908ea05540ac815b0c120e9c739862507e200b4095805b159d46564109293192e20bc9009299145200f41039195255f47fc8cd885ca32b416450c4a55a32a33f452a52ad87822fe2951d2db1401416651090591439081e8dd879d199e43c43048206a537296c53189a723862b443c191baa53300dc07f86230c4e15843048e2f0ca60e940969031159f2b3c2a1800d04b14a4e4179201216b141c44b92a5216a225c28392919a3221ca947cccf23b945ce2f78f7e84a3227c12892a522e5094644f825110e548069008a24a51b08dc11982a5040548069009056a50725fc60e89d0a4ff1e0c4075267886a4962900cb971449443e3e6880e9de348047914cd586ea33525cbca2113c220845cb4e758bd639d25cbd10f172e19f433d867f0caa0bac7789266a4e73db43a985eb0b663c9c937c01d1ced3db6457835b03060ddc2f78eb50eaa00847bf80df01ba023c01e8073059610847994ef1807a289c28482cb115e1b8c7b68ef106b6060c1bb85ef0eaa11fc01084211efd3bc6371801f1de21d54678c37519e23c9a7b6c2cb0ea617ac6668f270f9a3db25c6c8ab0ea616cc5c64dc38592370a933c9f51452289c4408d9aa36322b41ba82d30eb21a740ad8750992b205464a880e972f288488791b1172d402e213900aa36346c44f04eb586ee17c475a51b185d6208493388ad1432289c8d8922b11460b4c3aa875920a21a72933c6910d2600f42139259912e462a5f8c32b17e20bcc0d588bea2fb1e5c8f04b97a21e12244f08b971072325c32a89f521c7366c5144b97a4b20bac3488693172d370e3aa880e972f225c3e488711b8640bc21c82a71046287c5cb875522f92e5e40788150f0632545cb90e2a4b3208c901c309239727d44468a1c865f17b42d9832ea21f01bc5124b578b5e2d5a70dc87f1c3525663de8958897f1ca425f4551911e154270bc87d1c2d43e639a910ea0ab1a8487c486982b621a278fc8811e3d3dee1ec8f7a928b1c9c4a24d758f7635d26ecc87f1bb124ae443892a92b321fc4ac4b6588022d921fcc88f07f133c64588cf092d31cac4b45031820241527a7c8891e9d34361638d0c870f214c1c3492992520d6a285c4dd0a1533be20d8cee90d300dc434484b9162212a7e2c8ad20611ade3918fc483731adc0dc44f18d2213c20edc72703b545c636c9170a1431a3485050bf8e8242fa767c3431d9d26be34489ae813b0b3404e508f85b2480a6cfc5e31b3d40b62d9902c9fef07e46eb4cfb870a33ea42cc8a710b13a7633e8e9c85d3152c1744a7185d629c279dc03b211d121e2a58486892b125479d4f6985123da26d3c3731fed0fe61fc8da68f731ee40f091caa35716ec5ef83ab05b2223c1a18abb218a06ac5fe88e3122a46ac03152558f2e3bd2921c043048148ee63f881ea08b175c82285dc9f633ec4524406f904201ba54aca95143101be411806ea457287443f8a2897f721bc43992a50fae2fea8fecff304692ff62dd8bfca36328a450e89c910fe2df21bcc5ef06f10dc62f78371106d0de61bc8836a177244443c502fa4f627244fa8977066a39fe50e89f5133225da037c06f144d0db645585b306da20da1adc8af0bde0ddc41b406f80de0d6c85d436d86da1b3436281290296061254ccc31103d0db645585b3173a1b14068902e86b722ac510835b06c240c41b6837506ee30c484f8e7f14310d6e4f0832913ea0d6c82b8ffb245628a21adc9e1143e0d6c4f091af143e27841b8837915310d6e1ad8365153142ee4f0806f028a22ac41b91b10bde))) (q (ReplayFast.packedGroup 6 0x46a4112422985560a941d3847f03063c72112c3610832016c412832b175e0d6a057c823104a208402d88ab015e19ec33f82250fe617ac3a985b3106e39dc153822906f6034473a8619241508a63a982a71ab208a23f9c22500b602bc33f867b0caa208c412905710421fcc8d48a27253625ac4048c3d22d11fce112805b015e19fc33d86551156208c41288210eaa0de400f803d05922fb43f982a722f23b042d882311b860a1c3d847f385921d54411882510422c743f98e811b852fb68b483f3175a05cc4b58860844b016c057867b115608942f587530b6620dc8768e76844b016c057867b0cfe2b648d492c31046082c5108509044a40ca56ccfb100791fce1648b1d101e15a45f687b0815f02bc514882120ae289c4fa8ad90a110cae6568f1d064102be41188251042016c8ca80af246e09343ce91bb0ef61ecc3f98379144e0cac01e867707e633b21bcc8ab0eaa0de23f9d195007a19dc3f983f3049a1e745d6877b02e61ecc67640af80b64b0c057803c9f630d941994fab9a7a333c3be4f13915e17ac66a835b24dd08a63a98229007a205440b82af1d073a048bf42a79d820a9c2204d598ea608a401e87cd102905ce51c89db138205cc4c44bad94de276450284012411082e5d6820b1419347e11c82b69a3727244d882d71432427c5104929925219fc52a4cf191561d546788379003d082e1058a5299f327fc4c88a0118da2712613d1c1108621043c28fc28657281c52d89db1382269c1e0832b05ae309a676c96b10bd33ae16a827705020e7a642c28703a12fee905919097db0fc48ce4b1d806e00ec1578ff3074e0e7c11880f911b90a9e153881494ab0ddc0c191728f3f09343cf877e90673bb422846778cee03fc8c4928b001d19de01b8039202d02be07f842d1ce6482c33b405b94aa016c346806f1d06208441280af112e2fec9228872840f107c43940af80724a6202dca55040e016c037868b0d1e208482b882510462fb42f288ad0ea620cc7938b1d244a02bc4d38a6f14b600f456882cb0f06443c67c40af963a02bc43f8fb11336291c01e87cd15a20b2c93f4bed9046209482b882114aa016c037868f0d16081c4198bed163a48946428ceb13e229444d38a6f13b60cb488f4ceb990a02bc43f89e5139e266c5238d1b065a309a057cc8513b2269419680ae97db22b41ba8f2705a61d542f48c95003e47f2419c8ad06c232e401e8831859610845f643dd85661e0202dc20714aa0f7487888310bca20cc345868f104a208c4568eb50ea6007402d8ceb007a093c20d82cb073e436c1e88d1f0ad1016e347868b0016040401e8ffd03c6174c02d483394aa20c42f28d5907ba081c75a90289063356441090f107ba081c52a80211e261954345868f115a415c4128823144e3ec482281ff1f56002c8da841b059633b415b8c95106220cc677847f21b60f4c1cd81870a6601cc06d86250ba64612676c7b319da46e27d5c4e31f56003a822cfb1144e00f420d824f073e0ea46618ced90fe298c4d38ced14b540c61128a209f5722b4080803d03c6106c16583d3074e0abc64a88311066176423f8091030d3c4e41090f107ba081c52a90a31c5e209441181d31e2600247d5841d083608040d1839d0c4e41147d680a10bd217527d5cf13001a35644118c7f07ba20845138207115a295485185fd195a03e490c865309c616542c3856f101a1c84284922b0afa288a789c82114aa0f748518e2f1ab2081c789841d083600f412c8fab001e360c26c92ac9f5704047308f869e2735644118c7f07ba208410388ad14aa428c71791891ee232b400780f92432194c25b84d90ade159c01e82cb231e204c39087b30e0e28826acc82107ba081c52a8d590bca3ad478985d7200e4a146dc8fab195a002420e80a09a3f074c68f4fab801e01547d5841b2061356641090f107ba081c52a88231ab23c4e345868f007a384e20d91689ab329548518e2f1e26384c00682551ab246540e984e3034648641008e6103c5384e709879b2452003a709ca551c26428a878c019040d016e02d83d300e93dc601c803701fe46b412c85611c3d3c4e7d58101083a106c58c803c9c27194c2bdc0f922aa189a1eec207083229541b08b4b013e0c7c6c083dd0d1600f415282ab074e3374456847e87bb081c20c83dd1042208c82b8361063e29545a5809f1b0232b466e857b144e384c43d847f08f60b2c1d490db007a14bc30f86291e26292443f8a629e27210c67c887f1e25384e1ee820708322084411836114aa3604513831f0af632b466e88ad08f61d2e1d48cc28af715ec017853721e215bc7b88ec487bb295410383611696027c20c8c33255e0ccc7e9803d001e14e4313861f01f2208432985670ade22b41698755102d081e52a820700de1954410874b192e208c82b868f07ba0c2495a8a6e87bb325c7098c97231a1e0c4f08cfb131a08e41ee4e13999229ba3a5c821192e209410392b10e96384a65cc09706ce32e2958c821192e208c412905714aa081c037868f0d160d9401e81ed063e4ac41918097211b0c2484652b1807a325c963908d25624782967c2c9259707b411a52c7812e32e665c8d80a5374a6c53741e383c60e9294dd29b00793c4e4cd8a4b1e26291a961c42b22d14b0640b880d05520b5295fc655101133ae00780a119d5081e4128206a577) (q (ReplayFast.packedGroup 6 0x278450f89b1132a43c61d58abaa1db10c4791882c9d071d0c7414d1f8572347a86ec6d31acd1c763a4871c8cbf402c92443f791760fdc32f50c1806e00ec1bd915ea067200c81950bb948e222452c50059ba611f2538c9bd146a26144eb8a7120093dc644f886e90c7389c4318f70a16b07c48605063a0c6189a2e0cd830b81428e3a081988b8326f452b85c113453f5e1b1801b259d058e08c8e0f1186058c7eb509f859247a2848c0390a7a4092539ca7114e626f2831c58d092e4072235c37308d530f63698c3d1acd414600e8516a08b3e3c30f86230a6e03cc66791d88e4b28b43928a46a0670a8c3bd502986b20c8280bd11d13fd3f0e16781c5046d306e2cd8c1a9beb37d44df4a0d8e461ca45064fb1859e08dc14388109f57389c95c8f71949e48344f74ca18d1a00ec26f8cd7225e32827b6c0fd20393d7626f87149deb1f6477a853f09c23fbc59d82ab1e4a1ff43bd4ef597da32dc1568f2485170b3423b821705153ace44f8f549d071f947ae4df593de38b4502436d86da00f2631c17718c50fc6195861d074e0e7c07c83f1091a370e2da88109b07299452b878514d5356639787311325346e0f7912299f313442894ced9926150c80e802d2041338e43c8153203a189c24b871499af1f8c85d4cb58f9e2b52656c435204d32868128d830fe6003a622cf1d064d30f60d58bfc984f1a445a147dd8fba3d72606c1f106ca2fee7fc8cb497db1f743c04bafa16a05ca555c0ff08662eb2396c43121bd1bce3f2800f09a21c5235ac4312101182624686090de507d6555860882e705cc35a867f00de1cfc396868f2362056c07f803720a207d43e3928b1d6507d603786b502e619fc07f815b0e7e2e5c4108655175a07d43d98a29144e48ac42e4bad806e233235ac06f02e61cfc5cb86b512532f1401e46b58e5a01bc39f88ad02e62e5c11286b50d3a13741bd8929175a003a35acb9721ba1f4c1658bb10ad21ad41304ad98ad612d246bc27704b11cb60b9806f0e7e20845cb872d001a2f1401e867f01fe056c23a928b104a18242468c0c8e5b01bc0b9873f172e208441288d70f8e139c8c180f90e5a19fc56c4b1d940a10044ec472d86f61cb401e48d780de05cc58e803711ad2c7639f8825172e20841bd8b1d001e00f45d6c32b16bd2c7639f8b9706f6002c01e8b1d0fa60cac30e88ab10463a0c4074b978b26165c38a4b1d8d3a452c1124ad982b62b64007853f1ba218241d04ad982b2056c77a49298d3a375c11248d781fe056c466d091074d1cb63ee82530f022d7c8aa461d85520a9438b432b85560abc38b4173865601bc0b9873f11561f442d5820b102a203414188d68af7137c466445986b622bc2f5851b19aa00720b9c32b00de1cfc30e8173001a2f1401e80ff203905ce037832b0c3a22ac39f8459001e15ec5fd863f02e6436c1688929007a10745d48cd682e70cac037861d08b2003c5fd872d125246b424b817292531cfc01b824506f60e7a0b9c72d00de1cfc195861d08b2117c41088250e2a089438d87b30fa603fc1d083f3085a07ec1bc8bad19da05ca396c06f0e7e0cac30e84590af618a40078bfb08be208441288ab07520a047b4880f0fa600f48d6882301fe125c656871b07e610b40fd8379175a309c0b9461d8f8e48dc273c24d0f3a1dea22fd14b11991166080861d15710cae037873f065624a4004800d178a139c01c87d1170602bc5cd871503d607dc0d09109004211040528825115a2054231845f08b220dc1d2872d0be925ae3898810891b00b4246492980de1cfc27387d104161c5431384db237d139e410832b00de1cfc27347f38b221634609467784920e9230ed2211889139e1bd841d104a4a621bdc22516762b9438b432b80de1cfc1bd8b8306550dee410918900de1cfc1bd803900761f44057820b17361c5426d8587001e07ac0d08d13074e03e430e88ad21b6139c406461d8e7e33ac650882507e10dee037873f06570dec30e88ad10424624037873f0656003c2bd8e2f1ee2089401e84d105961f4c64a437b80de1cfc1bd861d978a1866831803c86f720848c4806f0e7e0cac007857b06f6125c8d686270fa603e438b8653054a15bc2b388108af7187c31180ff044a125c007432ba3120cac2bd8cce86f72084717806f0e7e1c6c38a87d31fe6096407f88250c120e8a1b6c4db15090cae33b8e91007907d638b81f503424bac01e42258e363fcc38a420b8b22163438a40af8e2e165438d406f80b602bc44c867d19c6187403740af80b620bc82b80af172e19e403740af9046016c05786790bc2233410588af1f8a19e42eb822523663eb431f920b21b649dc1cf8419083647dc01e81830b0e1b32105c05b015e19e42f085d71046082c3a9836c844b03fc0ab8cac841702bc02d8679119a1784411882520ae20848d98fad0c52190c905862724ee03fc11291f706f23eac1058a2723860cac1e08cf88657309c8e1422580b602bc33c88cd1f5a189c07f85e12366482c93b86430c5212dc4119057104237d40c288ab1f561b3463f85ab15b2082c112822993ea3fc4514422594c229bc8ff8706815f209402d80af044a08a433d867f24e6208c4128cf11eda346a114c0af00b6208c7e280af044a209402d8229004224a468d4229815e208c4128cf100b5089602d88af08320d845a5831f0452) (ReplayFast.packedGroup 6 0xfc331803c832f00fc0d384f1032e48043ec886f0f6e069c278803f032e48048af83f30fb227b402986b50c32275c50182df23f638a453547b78a7a2b7c3db8cb71bca1c5a0cbc03f034e13c40cb8a938fbe3bbc29e87b70f02425c0049090952303b40c98392928b10a42184619a33e457a0cbc03f00a6069c0cb91531b45065e30c84f1034e1d7402985fd032e467c30c803f034e17f43ae84f1032e10c644f9286832f2874513819713c227244fa927b076210c2427c1a103f51f8650e89f51362377c4bb46b5a2a6457a278c1a709e21ad4219805300791ad601f8da3034d18660d3803f23f5069e12881a687ef369c0ce820287df233c5ed88bd07de020c5b642e58f9e3dc20d3c1a7144908ae3e78878834f08ac30c81a70bfa287450c8a27144627d44f086b51442472458d86350c6e3b74172834316d50b961d8883f05ca1e341fb8f4e8d6b289c4fa89e100a600fc3e78879086e00f435a8b1b0c52082c54846b58e723b7230cc1a700a600fc772842f0faa18620d3c22b0bfa069c147c9e124f60a3a0d3ca190d6a08ac0d34663955603fc006901c834f00fc50e89f513920cdc33187e1109e0fcc5b58a2713ea287417583c11e9e069a427c7d510f11f86029803f15921862331ca27144628842fe8a1f0afa12e463a87231592046c33146b58456014c01f86b519ae1f3c43c84391dba1ce467146b5943208ac01f87cf10f20fcc50e8a27144627d44e48ac9066e082435a8a1f0cc631d4398872f0c5226545048ab9234e07ac8a846b58f9e41f40ea8f4116d5198e2b98a23144e17f450f84b90f0a31d43698cc7078618a431a8ab9234e22ec0148bdb031e24fc5fe8487010a2b6c733876e8457014c01f8e630455174601f8ac6845708ac01f80531c2913be13c8258845708ac029803f09de174490044ef9446286411584ee8ba3224482c884e89df00fc2fe8a1d144247244fa89c9066e20a44d882d70ba227841fa8d51191e359c1d58ecf1da213bc0f082bf187a24522e8cef9158e2b222e2c8731686467a2cdc1f122450fe6049902887df30d445b80831e5d0a260f580ae80a700fc029806f0fca2b52029ca25007e0fe414483ef0fc217145608053143233842bac3f3144e27844fa89c905be15d21f7c3f9051200fc0298a1915821f5c2e28ce107e60fba2bac3b10ae90fbe2fe828f944e278451189f513920ec416f8337041220fc3c5878d07220a3c1894053807e170c029859b07de48022cdc053051200fc2fe83f90b8628745108a2713c21f5c56085c513ea49ec4e483b1066e3d3c0cb86d905c913163688bf488630cdc7a743f9807e0fbe21887d710f10216331808480a70a242e18037007600fc84086b50fca109c158805321c23b7484082b1006e00ec8608b931de90a2601f87d7158908ae01f8c5c80a7002c38f8497204900fe5588053007e49640b1c06f0fc21a4c348868d05620ab41bd8fef0f021d1481a403f80a600fc0b18a270456287421387e10caa227c1658199051108ae759803e82c72254805403f845617440cc85fd0caa1a340298a9324022d7c21a828d0d26287450c89f51442289c4f083b10b360fbc26284c3098231bc58d8f930c5218d43c18aa7160e003c01f8163136244444158995143e0d341fc894482c70ec416c834305e62ba413981628b371ca4391872b1412287c4ca87971fae44044bb859b17c10fbe3468a19086a19542e5881907dd2d7e3ae8197943227d451389e113920ec493d833705be0824712838f072235440cb8e0102691746778805287df174478a870a845728940298ef10fc22a4c348868d13ea289c4f083b1107e1e0c936877b07de08ac1558b9309c10fbe4fa87e11fde38e40ea89c924f60cdc6a84289901e20543c1859b16bd014e02984270fae41aa093c47908fe436c1ef8289024e0fba5afc83f0d560ea46c240538fae014c037904724b1014e3468a1900a632b432a85fd16be287451191c913ea28844f08a2705cb0ec46378f930f1a1e2c5ed8c3d103e172c17382e5178930f6478881d0b762ff411e8c6096bf014c3468cad240220a450e8a23239227d451089e113620b6440f8da505b20d0c1d582f317be1c8c4b0864f187a46ac48a8b5e995b28943468a19242e014c2fe8cad105610c42beca23239228845138a1f0e4615f2656c65500a6485c0d3ca1d144647244fa8a211362289c1e08343107e1e343c58c6f1186234c5ed88e91232069c40f85cb05ba0b6c5e2c4c3116d069e40e85bb17fa0bc417981a700c62d7e0b582928de729243948a0a8c132834507872f14a50fc64158a1e80a71f5c34880530e722f1438b81d503f20fc441586f30c1227844fa89b1139249ec7a043f180a620ac348869300a61ce43eb871703f20dec7918f5f06fa0fc464d89e1205e289a029cf7f1052014c8518bc50de63b743eb843102022d7c1d082a31ede16bc4088f690ac63e02029cf7f10523b74346805303f23f947bf8cad06b21f5c8418e388973288c9668a1e80a710c4791868d1d0619545128a1d1432288c50f8a09132a289c4e486d31ab21e1441f86eb18de0ea413881a9180212e41d08d871e6203845fe8e0901060b8c0294609801610c40808f230c12078a7bfce8321da443a64dc0210d1a17cc34986911efe062408e8125005a04a4882862521ea326a887ca2513ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1542c58519099a133c01e80a5058e4b2a348c00d037620ac5c4803d0d1a134c7fe458b80aa12941ef8031059a1eaa046c50506e6006c3a48863011a00f426a86b50a3601a42c58b4916820292046c74906e6006c8b08505011a055c0bb800f19821344036851b0a3215941ef8617006114161b9801b0d221d248b0850500721bec3f583de8a0b006c1b986910e92218c05e85e7007a135428283df128a1c6c18149458e92218c01e84d510562f24052800b096616a428b45058d221d2400d85050fd1218e0f782c704691fae046800f09a2459237dc0bd0d221d241b9801b22c2030c18186fb007a02340ab800f08ee134438dc2150e351fa626a85a50a2d141605e86910e920dcc00d9161094a15b4007857d05a62e5428247e58a2e1f7e2b688108f6f2b84420469181860dcc00d82d30eae3fd46d3819d0f560f7c0dd87b7001e129400d87570b5e1a4428b47b786e6006c04787570b5e1a440dd85170ada0b4c40882350566080a3d5c6fb046a11dc18e82028df700ec01b82c7046a2cec23b46b586e6006c660851b0a3205f42b2869387be4524018469186e6006c348809109a6133c04a800f171600f2348c37300360b4c11a8da7033a13a45c7808f03da00f4266868c89d3080c01d803709d11a3600780a50cfb06ec0f482328cc715b440b44e989d2197e00580a48c33055c221457d811a05dc68a457586920b7402f82f485db3e140d5864f0da631d45fc855705da0f2440f88cf1b3a383a1b6c58b0b2e1b3219ac8291e950c662eb809500790a3e3698c28847f075438c4139827204dc18940a1847e1dba01fc03f0cfa028465a806e81ef27144ba82df01ed094619a898481fb1e745f9880e814300fc33e80fd01422c5a07eca2501424a9401f825101fa00f44d789f481fb0c641b680a104a20a3c07e803c851f20e4222888b051d13c63c5878d119d13862178872897326441a889748633028418c8a2686db0944050901886330c64128803d007e19f43208acb1d390c6601f867d10e619048394251807e19f405087d710dd065e213847882c71f9443740a1913a00fe01f887b0142065c0378f250fb221bc0b18ab0832f065c050803f10f625320cbc03f10f6028432f8ef1014300fc43d80a10d1a21bc43982b50c323c42050c03f10f602840378c27032e00f43498cb4832f21ec86f87e5208e2b52050c0a1032d08ae0bb8d0683eb08f41c7419998a228d20cbc03f04a24922050c0a1007e21ec07e92a5204600f207ec693190d0286410803f10f602845d280a10d22468a050c03f01fa028462e8196814300fc41480fd0142065e9008189943a223c4fa40a193ea00fc3488693007a21ec86f82b107e642fc765837d13c2326c538888f014103f601f887b243a2aa2029c41f162500fe029803f01fa2bf40374145892e1382081c747181903f644b805281ef2adc4fb40a1945a273c4fd905f12f9014e512819700a600fc07e84f101421fa46708199084a2a4c0fa8145020603dc57c90a11652025c18e85850a72003c11581890346096c13b82238f5620420c4c6fb037a414207bc03f0fd2338421281f5028a00e402984d30b1a13642c390250c3e189c6498e2f177a03dc5ae88110dfa0b5411082150645040e050803f032e03f43f48ce1033210942788a9303ea05141f9803900a6407c0c48af921422ca404b83190a5e16141158517003a040c31186291c5e42b432987b1025a2044111830310c5040e00e80e123aa3ce40818e811022088c18183091be906263f48ce1084a07d401c84d30b1a08ac812861f0c4e324c0048e2f215a475407b882d03123f8c1ac830301aa086477141f5807232820ccc03f032e03f405087e910de227c2ba40a181fa00fc05080c78faa3b92050c0fd014249540cb80a1018e2be403b80fd03321f54670419987e620ac4d88c6b1391040639c8714818f13c407e819700a600fc26985950b1a137c26c858719c2187c313841f033238bc5de80f903ea2d7437e8811037a0b52050c0fd032e02843ef853d16323bbc57180f902020e740078ccf1535028627885fd06da028420f857c8143065c01f86630baa2be41b684f1203e03f401c882d150a07d400480a1214a031c05e8c7f144e288c5108a1f141a1e1425c91130dd5198e1b684f101fa065c029803f096e16542c684d90b0e338430f8627083e066471780f9073a07d4329856f10220b5441681bb034607542e8ca2117ce287a1b6c19709e200fc80f80fd0072014c6f384df0fc6309c1b6841f15f217540fa8009227e06740508715105a031c05e8cdf06060e6473041f580a600fc0078ab91c5e096469181f51f0d15d63f4891119c113c62e880fc844f4a8c4e440fd80a600fc01e80fd044e10dc6d1422781fa00fc029803d128a089a115c5fb1cb9089e115803f00a600f407e8da3044e15d2115c03f23f603f20d3c0951d3503f601f8053032e00f40d3861919c221cc278822b028a1fac331809f15f2175c35a87b71c5e2a9c26784f9203a1bf407e9075064d2a9e5b184e30bf620ac37e800d2172072a3dbc09f15f218647b592651ba21bf424b9075228d1ad60cb803f00a600f430c8873113e13c40d38edc8cc7065c01f8053007a1864439889f034e13c4147c5fd051d08ae01f819700a600f4115861982ae054c8318af889e300fc77c41a780a6) (ReplayFast.packedGroup 6 0x303e502898713b226fc5278c0f13dd39462c787789c531af41f146498c922bea192c2cb23e5030e06183249933326401e4e159792286a4e6c9cb0b6e2732522ca390b6e291266cccd9145138264e08a5b13e2281c4b089a69beb278487b88a29be300e401b87e69bcf3a246f3902322a5262e4c782d91315379e7918ccb1df13776438815b10dd2b5601e809d0fae2b526e8c123074136d64f882d91381026604c800e9b4b0acc152880e9b47226c7e64d8d830622c42404831806e20c267dd02319f5361e165842708fd11be408846f101909f62b78f6904f9361666a887087c7327c1f1905c9af30b2c8b64cfb974226bc67d4d6d8306348e2f686ce9a0f22a44284cfb8d0e00f2671c15b0139338616a881080d701ac0074cd789ee461a665c687199533562cb809c99971a2401e4cc18b26056401e4bfb83e21d0c5fd4cb78cc6359a65ac00d1af1019605980b500820192542c03915090f6616f82d713de0f644df4caf8cb62172656c77b0b221dfa230c7db08c132863bd87810ac6150264dc35d1695324e2158ec8990f00e401d843e99030e941cf81530881318636c8a4a84fb0e8413e8123006112c67c784b098bb21ec6f84c3d84aa0e92614c9cf197e2792613c8b11b69308e36d8d8c981b13747b147ab8bb21eac2ea4be1972e08923b9c56321261dca5e4c65b14392f1620e839e9763262419e89da974b17742eb84d70bf52e7e0ad8c8097171d0c169822e8ee71dcc38a4b898f8e1e6c408855d0ef12dae3cd85b110192d7e86d841d08f92d666f28e20968307c43a18e2096531b2c36485b30bf12c7e72d85dc963307745f34adf8fa2227c6398fcf0b1e4b9c8778ade962f13546824b078e8607ea580c8a11ea92bfe4f182df13952bf61ac8d80929b17b400d894c95f306740fd4ae58356000479682f1022e35b2571ca07007e27e256dc435086e42d401e4acb8036364404b8c23029e406a3b2c7650c192ae642e82a110c12ac61b98b1e955700f4343900c9553276c79e89ca94db21c45364aa78cc6207a54dd283145d2a4e48888710b2e21ca542c03b088129e644d900b201e3d6c01e4a718f1620f21e6c2f505e2045c13a83cc8e1b004c05846c38f2e1dea2bfcb610f7e15fc38644bf83ba0cec395870910360c5418881430db61c346f984bf0102020c73d88b71ca21b0a52ec6130a9e20f22e5c5b70cd635842e5848b0a5128ae1a1826e92d7372471d86a8929b16cc3ab851a928b0b4c3ab8ccc90c7195465f47558eaa2c023fbc5eb0ea639e23f5c5b30a291f96015824d214d171e2e388648fbf04bc32845658aca15ac3654091812a0244494800e8f57174c0ac82248e37179426b87450baa2e5c11281590bb11bee5ac8ded012a2e52057ca7909ba07c439e80af0b36421c007843d210a2ee235ac8af0bd6335234ec6610cae276c01f89cc8d3308ec1c74691945a28dc3168a2a8d1b124c5da4663945200fc2d245f1938a3de44ec45d1874a0e7c0a98ec08b4b332c50c458b9bba33ec930457d9aa248c418b451793922a5418b45058b624b0227eccfb1aa113a630e8bb0899b32bc930885e89572b8451343f79b220c8c19086850d022cea1eec4970577082c2a14167889e114415d8166859b37941ee428b82b20272142cb4914f2108c57240a589a2129c28b409380360dcc431808d05a645ac6d3803d02ee024c015828704f20a140e3828b09021d7c0ab80d500e6426c052871309fa3ec2052c5170fee3412049c01b011a0b4c1b9916b1b4e07ac04981771792218c01881d1014a41d426884a70a2e0b34115848102ae04ac06a42cd8fee4572052c37300ce15f2049c02d005e16bc0e884ab16ba25ac28b408d86e6006c04684cd01261d244319161059a00c4169916b1b4e0fdc01e817701aa01a405284d120e90fde2d787e90fa21f7a166c0930e920b320f3ca1f0e462882049c0930be20dcc0f384b710560b4c7fa81d50ba228920f3c1e700d213341b9801b0eae0b4c11a8da7033a02920f3c4cd07ee079c01d808d06e6006c3498d150eae0b4c2d282c70a2e2c242328662899b02341b9806d02fa34521fbc08d00360dcc0bb80d5006e1d5c1698da7058e0bf42118c62858f0dcc00d83f70469079e1b9801b03ce01a401e8693058e1d5c11a8ff30b5e1f920f3c75700360dcc0f380a586e6006c7e18031003616bc28b84a5001d024e04683730036036c049846b00d205dc27484cd03ce1414052858b099a0234235817700360dcc3a488630079162e3ab8e770a3215947e18030814b1d5c046846b00360dcc06d8069099a05dc0f3800f09a200f474a80a48a0b29742ed42cd838a0b346d344cd811a006c1b980db00d21d5c1b9801b05a616a411a8da70a360674266800e89d3006c27487571a9113a6046846b02ee006c1b980db00d22e7c04e81e714ba006c046846b02ee2e7c27441e78376079c01e44e98bb20272101c4cf099a027634c803f0d39024e1b9806d02fa3302047c09d006102363ab808c804f00fc013408d811a141400d808f007202544158093001a3ffa049c50506e6023c0bb8cc1011a024c00d80a586024a32047c08d0a0a0dcc00d80a50d6a13a401e84d3099a1a34004808f04062bfa274c5050d6a02341b9801b058e369c11a81bb03da13a40488a5c814b02342828373003601a403680b70d22)) (q (ReplayFast.packedGroup 6 0x40fc4374161880a05848a2405b9c0e4b1401e40598bc217a4570882500b22ebc4f0922b11450166570805b0c521d1c4118f5f170601648da803d0f8e41127d8c7c70ef539c6035922c9c7f0f1c71f8e708f8719c461a8eaf0f852b8e32b866115c53e9e031800124853e46195904d10213e3e92388409a5718b4695459d8cb218ac2ce86a69f0f4aec66941639126058a7b6cccb2521226631988ce8a0f208c283900111312fd61d483b7073e278244cc50711320ad492585070f9e2fd482b89e105b2214c7fd8d338cc648ea5fac7c90a0d226644c8872954f0ad491f4507904a14245fa85071ff62a9c3688a20954f214c553450791323db461885071a6627827c0c86f1bd2332a5facbf51132411c4374bf5913221c221bc17b007910d621a84368a0f22642834ab787e62ada396cbf5138d058e0b1872d199501fe2db866d00fe173233ec2b910250cbe00d867d0b6617b4197851d092601a42bb80da9cdf1a147c847078e160a7c3834cf192ae20ce20288328a9b00b42d8856b1cdd141e2838ccb09c104de35a8cf08097195c316884104ea16dc2e6854d0d52207c307813700962f6c1c591589eff22c41698f798b66419269ac6331a693d2e2d58f4a9ee322747b6cc8b1ed7332c43747fb82f622c43fd85b116bd120e20e84829bd716a401e45299bd614a238cc74303e21c627b1c7d1162d302643e8c089eb721f479e4f5580ee2f627a5c89f238d1f9e40787370fcd24f6757893c918f22c45ca88c71e953d3e78e8b089e972e5401e82cb101d312e1708c4a9e8306ec5c54b1186c62c425f0c5d90baa02545f04f398ace16d2797cf5f0079024626e84df01212c4604b8b109e4741ac66a8ba09e2b17b47a34f118cea3e9a77ad2bb144d3bc67038afc9ddf1f548354edd91620f7c23d847903023b3e16880309d97332c43a4ec98e8216a44064053913e014a763c65b197d3b067bd835508322d2c5478eb39d6605440044eb3a54205440824e9d8d4e1aa42aa816496c32d843df8ec69d373fe418f4e578bc6395a0b8ceed02e13a2619882d71d592bd63df8af49d071f1c73fce2101fa379273cc74305a63ddc40888b1126139de2008a2a8ce319c47db4e67a0d621bc34390608f4f21343d34ab1830622c45584e5786be0fda5cdc89f1d661f3c87d8b9a9c0b050c4304ddd8b6622c42748b95173532ce0f88cb306ba3fe267cc3f3015d33ce2c78ce299db055c0514cb983060d7c23f4aaf9bce1f243cc8aaf23c2377421c4b698b060a5461a4b539fc62e140f68e5a95af0b4c44f842516a62b5c5b4814b22292b5e212835d08f11e9e16985b30eae251440b87990f4e1ebc5978bbf184e06042cb850f15ae11f264ac7c1192932d689281f10e863fe2550ce170d6e2a82651c40519453256201885e886f10dc8014c5d82d62cda619c6671dda1aa2142c73d050a32ca5d6cedb171e445c7e34acb86c6179c56547558eaa404c5cbcccb10e5242e48581e48d3305ec365440785be22f445c8c4f080e1a62038c07124592e162f18d9082cf0d2c0b34b7b910a2dea598c82f070d13f618284fc8d1b00343464b0b8e5631b2443c88716152c763ec8b9a85530aa48194aab81f62eb207ac7c71a2d03be3ec8778801f03d4007407181de003a033c067001d01a6034800e8017002c0384073801601ca082c00b0209041e00581068013002408240a38012028a521c9a521f2285211ac369046920d65218a4f0cae28da3fccb1d14dd05ce0b989a88f57293c502816b130d1d56809843715551a765138e7f13c1187e2eb85dd0bbe138a2fac4a719f117962ef8b848af715bc23d847902520a0c018454d8226046c35443f7812e0fda22fc63510790dd60ee832d0e4e395a1b2c0771df50a2620f847a84b72f5c82b423386ce17a46c88a7b04b630cc119425b8bd229ec26f8d9102b632e211ac3e108ed08ce8a585d3087908860ad837a842b05a435541d1972a1c620b9c9ad0802270207bc9cf0d3a272a02cc06f0e8e208401f882500b20dd445682d31ebe03dc0b986b523624744311861f19ba2e9c679847e82e73c9c67885f481ef01bc7af810305a622b41ba8f270e8e17842f28b8323a2007c01e8c950eaa1a3c38992190c45016603780f704660164702910b0d1e2e5202cc06f104a03dc081874700b20b241b28059003e085411082c9007e05cc167825b0466068a02cc01f0466209403780f70e8e08d402c800d051224a4347803f02e620d467685d680b301bc0e885e10cf22cc422f857b00b1074601f817310420742119c06f104a03dc081874703d607bc1b2421580de209407b81030e8e0b2410a823303d60d96037803f02e620845cb8b8322960d943d54215807e05cc037882501ee1d1c410821521121fe441b83658bc2074664b908c81ef20940378747007e05cc07b801f18ba0d940f8854d178e32d413f81d098bb30c44fa8a29143225dc67389c881ef01bc01f81731042398c7338c970bd6040c62e858b144e0ca444080f69ccf20844128e6300de1d1c01f8173211a17ac45585b3106e040c73387b30999399e38b821b1029398e01f8a28972f398c01e8dd7172e399a731c68f1cc5399e10592ac9cc7002c01c8f6c9ba7120423c814d1ba503de07b89dc9a33137438a416390e62d0c0b18d1884030ac41004e618d0621ba72ec69520cd) (q (ReplayFast.packedGroup 6 0x295c743821e82eb0b6440f8e9725761d741db82f7108204642ad8c7700b20bac0ba8a571e8a0d1c4238269132a2d041c98a5300861b7436d88be82eb0edc42081191d2e156c16c8e551186234c47489131f4d039e1db88410c663a5c2ad82d914f2039a074ce6b1319039e166881e81cb039401f83b702ea3a5c4208783032a039c3ae92bb0dbe1b845748d2709e203a450d46e1913a0ca41a3899505a61d3c7a5880f0fae00f42148f0281d3156c1db82d901d229e440f46df80b22892344cd871995065602c8a250dc21a241db817510823a5c2ad82d906862f7c40f82f31a4e38fc7a18195119e3d1436f87670726010c45e46e18d120edc0ba88411d2e156c3c180e5113a00fc16c89f9103e1fb40748a010ef608e4370903b071d1b8616c80e5113a05d474b86890fda207c66588af10e103a6370878d01d122be3c183f3131a47843b38a008fdb1f243e78a0115da27fa344c9f5076e05d44208e970ab603943508059144a0d0c5ef8d2704e6383c53c88ce844311e48ba812682eb05d41db8a930f06210c31480e510a601643318a250d06222c4fa8ac104421f5421b8f1a8443039442981750fda198a0bac2d915261a2440f888b00b203941db8783108605d444e82211cce22ba4b3c6d1145d22be4ff86d90da2398c3cb89fc84432a4c344888b01ca22bc3438ccb0442039444e8b1284433d7c11084270e72264449189fc915f039416c8a93076e1e0c42181751d751a2616c805901ca0edc3c1884302ea227401f87ed115e259c344886e915f297c4578a65103e1e5c3688a5692cf039444e89670d0e2d0a4b3c0e5113a016401e8f5f134617a4072889d10a6016439c8a5712ce39248308a6c8fdb227473041758c5222743e487cf0faa1f5c3f68ccb007a1b2c0ba8b5d24752a4e02c8a2515261f543eb803d11162e5c21489f4972f2a4c07287d7113a2e5a457c8af14812a4e61b80e5113a016416c83851cc23e04733803f1cd2222c4fc89f70b6e2bb440f89ff0da62c4c54989fc9cd300fc5208a350b6e2bb440f8a5f0da62c4c52b8a9390de2a4c0ad8b3b20f930de0728059076e0b640738e63113a1f243bd8239186e0e3a731ca651116280211dc89d1cf904de3e4877a81cf039444e8e7d1445039650e83b700b200fc7318e690c5a210c4448839249221ec16c813714ca1e2c73f85731dde0fcc4c691cd0476039407391da915f28d44578a5e9cff41844398b1314be21c43eb8d4d115e28d209bc3b700b200fc7318e690c5a210c3c18839249221ec09b4e699482222451d4e63807e0edc3db4e5189562102074cd8f0ece03a253cc6071b3a064c84741378f9221c43e490611cba04da074c0e9072522be2db8aec859b09cc8958e68826f0b344374059826e208c02c83b7107228a428384ab10862f4c3c192bb10f6472c5bc87c914f243ec728809c859b21c41f9815b131a027411c858f0ef904de7318059826e22bc02c806f10a60edc1c2922b1d2e1e0c28486e319861f1c456873f1cfe1dea09bc509115e016403782eb0dc61cfc1ad813712ee0b341a28994915f3b8c4fa40599dc627d4429883900b212ac9158bd2859b3bcc5744059859a214c50d88af05b20e144118a1f00b21cfc40f86d314461f1c6d58e830f022dac84942cd8a122884771885305b21b4440f89f5143601662d283b705b20bac02c8bd3245617847939039132a31dc17b832d068a01744e48d9f12ed016645685a5076e20e416c82eb070a12ac303805907223c9c1f99039132a0b3463b834512ed3b8e16c8ad307f63fc43c1898d239a08e47c886e325763ec4510806f0da23b8c50d4f919fe20fec8e6811115a6156c16c88811c4a234c4ae87930eba208c95d4f619fe20fec8e6811115a6156c44082d90216207c35086070c713b8e303881e9cfb26bc69e900b1ed539d63a18f769cd31b947344e09859622c40c18d8d08fe3da48994ddd805e00ac3284bb39fc63b8c6c04937860620de41581cc8fef0d8c78e47df93b60cec4d347458e72009a352c743004d13262f385150a3a135c01344a1899224dc250468d8dae3d822e8c1f1045d164696292b70641045e0898117016915362008b208a231a9450c4071813601c2259cf910ef502ce0b5834b01650dc60bd8b5e86cf1d142f580c50b663ad44118459003a3774268851d1766496a166c35b06ee060c23f847b22ea0a04018812f02561b3c726851100410a9e3bd877f0b2215020e9c39f0ba23204158871681a345041cf40cd8bd6147428d84931f8d03163a988ab0b660334062802f0ada4b02062c0cd0a9a17ac3a988ab106e16cc0628e750d8a03440bc817f1a921fdc01e8493171a2d7425940c5819a17ac3a988ab106e15341b383710b662084283882317661a34249806f0fee1f7c06280d10bb21b34704803b06da44b2066c54d0bd61d4c45588370b6620848168e7d01a21b3c366859310463fe406684e9225a00f43e3867f0ca200ac74092c0819b1d4c45585b30bd620dc2a68e7d01a21b3c7fc8823205a1b342c980c5019a0d9c1b888210a0e01bc84987df0ca200ac09192c103a63a0470484cf0d0a48b401e82a725160b3494b4e098caa1a7c01b8475225a38243d98ff29ff300bc2b792c09fe7162c432454d8b6622ac3a985eb003a1fdc28e84930a9a3f1e41184b29f6f2b6c89245e990e2) (ReplayFast.packedGroup 6 0x471422285ac840720bc8e2844504060ea41ef83cf0a6e16b431489e105be102c65f83910caa03843104203905e4714222869f143228743308b7d10c227841f98483159e43241d084b1237e080c252895a8e2738ec6db469f905e471431485ad943228745138d2f0cc211ba209c2fd139228a40538445105220bc6a991c5095621842098a27143a11be55c8c6f12d50bf6458836b108e20a444c85ad117e1d8c3f68d6d0ac215bc2f6818322de1b3401787f508de144c1b68cc10d3e036417e87c719fe003484c42fd85fa439c6f884d10e26068c03447f586d620a444c85ad1ada060c2f686cd0caa15842b78741115e1de469e87f502b611fa45fc36b0fda20a444c85ad030617b436686551ada15842b783cf08f6107401e85971d921de4457ca2714522884511887d19f922662f683df108e060c046836b0b663d1c3b18651105601b444c4847908e38aa44cc30301b2131c8bb83a4908f0dac33d867f0fda00f23fbc41b073e0a8c23b47ed8bda060c2d98e091e8d1e9e7888b708e8b47d43a2476786d61a2645081830d1237f23b1c5ed030622c47a390691c1211ec3a38ccb14ee056c34f47478b6641a47048e5a8e8b02344ca46e583063c52370cac100791b7e26b85df0a351b765c786db972a4432361c74909ae179c5f046c1914233ea352c87110de47846a6460386c62e1a2e8c74109d116ee12a824d01f603c429a80308b7300dc01c80d1190115e63ab8f7689eb13d4081905714521d1c71081d513923f6c4fa44f58e8e1f6444b85e889e321ec283887310de10cc3ea8ad488cf225c08543b78b561d643624393913a3dc464587d51ed90d1e1698346870f1e9c7bf434786e63fd2166c00f006109a618f87f7064d08866a68cd4843f2d6c36541b78ade312442f413f8e9e2d52085c7cf0bd103b695d883c81d32a7c75940e79dae1aa202cc17b0d8234f48ee405186d63632021c0430c6618c44694043908220f41e2878f11a500460728a29008601441db805901ca00447a4884105d641546ad810b068e180a021c051076e016407280111e92210410280431a4e01861a189f48087016407280111e923a5c1db88410ab6010c13982d911860b3447b80e680a3016407280111e923a5c1db88410ab6010c13982d914060fec4c691cd0326044446988c312ba253c030881f0c0e01441028f6080c309cc37287670f25009e2a78f44802301645128027088a010c0d28059076e0b6443e8e9710821e0c139855b01d218dc31981111a4e0d1c1c8908f065226541f9819305a609a410f8a3b0d4a360411b8da7044228b40088a0b0de6018452381b70dfa241424d892509e903a643e8e97076e21042ad804304e60b6446188f7070e042c10282cd01cf207c07380510002064c1c78393081e03b2028c0431d2e09cc1db88410ab6234c48988cf1206230c47b82d9036e2fe4120805101da00cc09f80e8870f21f43508347070d01861398bf90dca090440f89130b7616e44604027804e01841db8059107246947284061804e1b7c2fe85790dc6016441c91a50216081474b83b71082156c021827305b228744bb80611a6e0d2423384f11186240c47b81b71a5a2a422bcc5fd0dbe016441c8027234a3a5c95d875d00c30edc4bb834908ce3a5c1db88410ab6010c13982d90692018446188d31c1e3d1447b89130356090469680ec84430d742e840278dbe15e401386a1076e20e41c2887d10820d1c11086039a4e0e1a110c8b105d60ca493a822113290e1e02183b710823a5c2ad82730d42039c7074347808621f474b8273076e21042ad892316620d1c8e68d271e8a1b6c1c345798d42010c1db82d90dbe21f474b88410ab609cc2bc892316620d1c69387631e8915e643e80590af225b407386a512f5039e0218e9704e60edc420855b01ce22622bcc04310fa3a5c13983b71082156c16c834900c2383c07388ce804f1b0c36f857300b221f474b8027008621f474b8273076e21042ad82d912ee0d240308a1b1ae2180a013c7830e8a009c2bc92ba8d8722c435086df10fa3a5c3c1873705a6010c43e8e9704e60edc420855b05b225dc4ca8349166201848728e0e85ef1f1c361417581aa03642f6802080bf060c02f8d8c8087039402c82d9076e31dc17b805d008605d451246db8c0e383a110c2d31c0e11fc110817b1efe00f400f92ce82eb20e48e28f4910f60ca41758347069221f44ca920713120b4c6cf86db03063634703805f0d4a1d3c3a18a4514b62d44531405f8b561cdc40a87591ed23c6a021c2d9076e0bdc63b8e971082156c08c805f0dc605d402188c31e8a23a436f8349103e1d9c6f18392870f3a5c02c82d9103e0e1c3b3898c84d30d1c4ca83310dc1010e16c83b705ee3a5c13483930086389409f83f31082046463b88390dbe0d1c5ef83310692265403188e311e203b42fe8af70dba1b864e789c5156249d236ec97713ea12ac36dc2d3043f22c465c4195813200f20bac2d9076e0bdc42081191d2e31dc02c804702ea09a47128393027e181c07688f511ce06520bac0470232156c46188e90329017e16c83b705ee210408c8c7700b2017c0238175032b018c1a48a2482eb0edc4208e970ab6039416c88e311d223c44618e5504d2389452d8393081e181c076405f85b20edc17b884102323a5c2ad8c7700b2207c0ba834900be)))) (q (q (ReplayFast.packedGroup 6 0x6fe4b38a30834f020419c8316832f27ec57189f6818b0de475a80c4822735646ca899c81cf204c89982d4817f0c8c676831e817349f44f640b7a4e2298a042c36b010a02dc0c185e70e8e3d1a05bc0b7079e0f7c1d480851052044c25585e713921d14046836b105e20ac17f89e103b20b7c37d80b901be036c073847108b601dc01e80bf2316471205fc841062a26940ee8a6081730ea42f380a70b5e1bec073803d01720b2c05f84710bb2175c2818c890d35039e4f0882f2012401c8e28655108232fc53740b98b8620bc01e81ff038617548e28266816f044c41480850bce170c4e48745011a0dac053882f016e039c18181a7096e135c269882b032e032405c85d703fe11d434b81be83ff00f434d81c3913e361a0cbc02d0386175c06e81770d3600f444f82cb032d070e25b85c3014e20bc04a85d31d6600f456081e3037d069e1b580e7060602dc04288290bce023441782030baa176432a80b9034e0a244158ffd0e4216bc28a849b0ada157c3a08f0107e6080489881a30ef20ab46a691f0834f12948b1851481cf02dc017808d106e070c0cf819d034e0c0405b802d022620a404285e70b8627243a2808d06d6029c0ec80e709ca35320ecc177012a03620d3c19f038602dc0168113105202142f385c313921d1404680a7105e17540d38a89096e00241d2818f037d072620d83a2837f47140ec418f913e397437040e7831e00241d2869b0b1e165c9738781082502de08980850bce07240ff80b701ce06fc0bb869b061635220dfc0b7010a179c2ec80e7016e021408981c903fe179c046836b012a1a6c6a485890172144c181828706d60c0c089802b04fe09e47598477074a29da073c0b701ce021205bc085022607fc41485e713921d14046836b096e135c26784d3048a0adc0be80310bae02dc83d81bf06050ade41791c50b860dac053882b03b2175c04a87f7007909161b5869b0ba605dc0ad80d908ee01b476741ff86d607fc6a68427056e05f401882c304890ade6a6842706d6227c23d4287905607367e581cc83ff179c2ea81a7056d072604285e7039205f40bb803103fe0a1c2ea82b789a61b82143c17d00620dac6a682c3084e091644f847883ff20a441791c502ee044c04285c313921d14046836b014e1d043a682d103fe11e4122869b007a039c20d8267896e0762122c5e709a6039c1018287205507fe16887410e8a02143908829105e471408981770bce2724046836b014e1ff423287f103fe039c32a869b0b1e080c13c877d048a0e7c7ba4245997e28a2101c203060507fe3f8874d0e82170c25b84d303b200f466f824503fe0ada0e4c0850bce0dac0e484cf09a6140c14480dd01be0254036803d00620b0c0df847709021ff469d41c9905202142f3836b105e072443d91c50baa361c6a641c9810a179c2ea836b0caa07246a684271e0107268fc8f0082270dac0e4826707be02142f38829105e00fc8e28113090612c401e85d50caa0b2c23b83f3007e20bc8e28d688963179c34585d48907025434785da882720bc8e290cd1eea01245144113807e02142e189c90e8a023405384b709ae20ac0ec84830225099e0e48829105e00fc8e28266851301a483d80d884cf00bc04285e706d620bc85185af04ce0f3c24187f7022646d4289856b218d099e04286fb0b5e20bc851803f010a179c2e189c90e8a02341b580a704ce03641448513096e20ac0ec4289805a40842af856b0c49099e2d7882f214600fc2f385c3014e20ac0ec84b70a3602e42ec41d9a19a2fdc0ec82df151a32fc20580491d5a160c000c0011b9507664f489e71632263a024c2df151a32fc2058d7b1a623ab42c18dcb006a01340248913103e32c41ca82670ed10726414882f007e471404285e71392023485181d9051212dc26b81c9016e20ac8668bf70bae218c4f041c982ee0214269803d0596133c26b84b7105e428c0ec817d007e179c4e4808d06d6104c1ef8031060642ac0df81c913c241ec86680db09fe20443d98a8d17ed104e04284d7096e20bc85181d902fa179c4e4808d0b5e104c32a85d7017e13242af856b2429104e01f882b13c2433465f8bf6851300fc8e290a303b2179c14485af0a360c2e05f85d8851305f42f3836b07be194c0188289060606fc2ec80bf204241ec69c85188513179c101c0b70bb107660bb811303b246d407341d9879e02341b5841b03c60e7c1228253049e284449b91bf01924592089c3cf099e134c01e841b03c60e7c12791be81cf179c2ea408590521d144e48203007e02341b580a7088a0c2c3b384ab020a104c14483f3084e10a401e89e10ae616942758d5103aa430c8578f3f010a076461a89410962009408980e6896338ec25886a883b307640f0899e851300fc20983a9113e12ac23d847902be05dc165803d0faa21d432a86a91439041644f803f06d60f3c587841f05122a7c23c817705a204140048069126d12c650d86571439104e25592508617080c4e4836b0d120c2a144c3cf05110c2e43d808d18a220ac1858a830f9e1d042f4430b85fa42ec43d86d1097e1ecc4b48fcd1c050bf64d288891335080e20982fd13921d14053844509d620bc5148829238a080c2588a19144632941858d31143a289c3308c090c6e18d43dd8eaf0e250c2e50c882f238a287440e8661168a0c2c2e644b1905e) (q (ReplayFast.packedGroup 6 0x227c0c78f531a99063e44f8f59031d23a60eb8aa09183048400448bf910632fa45acd3121a522be4488b12802b130461a8015016122862aa85591ae5226e1b18bfa8dc316cc44e86e091330fd444c46b3901e1acc408489985be0ec46468d47071e075468f40d181a206660cc83a6912f0d7c2c842a79a160a9a2ffc8b10bfe145209fc2d3027d01e66bd8ea700f121fe2d9874d101921de39591710db221f45b08c6d1dfe33f40a38b7090eb0b343bc45bb9162212c4288c27165d0b36129824d0b7600f42988f3b0599213e169836908f109b6138826d1a51211e3c788ba8fc7228458089af1cce1f8c01e48438da22d8455048378c5215c2417ce5b170920661698d8c832306441708310901706641cf48039df22b1c83646b5885e1f5466a828b02aa1ad23fbca63007e28fa214ca3d007e296a02ec7cf00b9099e5138bd713e9017641591230e761c5468d90d902ae10a4413882314e6054c26887f700ba10cc61889b104ce0bca3fbc1eb24591cf65ca907c837b06f439e90428feb2c844d947f18f8e20423b2cc331b922dc20eccc3303b11486316860d0a421d923f6c6d31c211d963168cd30eca012a3c5c6d11c211c1e3688b4d0e0e3df23afc78319a51d4e63786a7107a210470d855521951bd640c8f9a89731bcc25c46b590d23e6419344b98f321f242e6886e87fb215c25c41e183c20ff418843ff87fe04e4228408f8b5616c4458908b07be2c140a681811676023a2f0c5df0bc1192e0ee8f9e8bdf0d446de45eb83060d641e78419116211ea2f0c4d70e8230446068e190bb114a619b82d705e63b44635864b119e010469f451380de1222213c427085200f444e87d51ccd144632d8c468a0f0dcc45a450586aa16c42d58e071db9130e169924c88ef11dc401847a84d71c8c7c5826b15cd116616e80ea86ef18d43c58fde80df208c03742299392475c7ed406f8a0e28a4510806f13ea08a41bb8b6513910dde455850714523ca42f585e1141228642d2851117a108a62838a1f00de286c11486310c6628a451089f5110226540ed8e1d17b60d6e3388b99186908a62838228834710044e4412d8cd61b4462981db1dce3e5c30684c30a5101ce2f7806f00420ddc726835b030603740968159034601cc72c414584160512189c04106250d9e017850484031dec8268812825b037c37a86cd1bba04b448041a3915617bc1ad818306ee03740d182010ebe056423f880b20d108061bb81831156144c52a41a38bde060c1bb80dd1c9a22ac01c85ab14aa41a4367858f0b262b6409684991fa215da066c03d0b561a048f540738306025c1658d8d08fe474c0958201055a068c039907a818b1d4c2d980c50d6a3f141b3801d0d021a140668dc486cf1d4c2d983671f8a11642c98f12819b033401e856d171903a61b0841901d20c8418f83d31d664a2c64981fc8ed30d8420c80e906420c7c1e883d31d660e9c1558c3e8ecf223458d465991d6196432e8a7f01122db23b1c8970de7322c72e8c828cdb225c58944ffa2b61772278c873209e361213dc89704f6138225fcda311360d8427090d51696165c80a446f877635c20c6c12503190d9e35a8366886319c455c8a7e86633abc5ed42fd966a11ba122c2ab109d08ae122881e833b06740fe40b3802602ca085c8970e7e042a103c4b7169d06660908eb281cb20e432a80e50332065c64b8b7909e227841d8803f10462b8495d8842833348ac43d865510e621bc3ea906081cb20e432a8287033249248e28889007e28ec07284ff05ca195443d8ba1134200fc51d8ac11506081c198833b136a265441582d31ad608ac368803d0faa21d420f8e0305be3842103c65515820bf4541887b1742268401f8a3b0cd219b42db84bf08621d8c1038a4b04060b8c17087b91cf512fe1f9841f056e0b7c701422b885208aa17eca8310f61cac25f82fd20c200f4169822a897f2a0c43d87210de61cac5d182d305f90ade6118ac2840f19543b1881e81cb16dc444887b107212fc4d08425056e081c89487630f66380c541876701ca26d23b3c0a715ae3fb417e81d50e561c2225fc0a710f61d9c16f82d71c0626d4587841f00a60f3c66e887515062c143d984bf05f91d9e19e881f156e1d8e894843118c22a0a392ca0b0e4a29223a3c4d919a1001e40d82db05ba1bb40038934823b1d5c2d7851c81af035c08e922c8e8b234c48c44d589aa16a428d471396d2114a197c757065d1b863a087cf0ba244b234fc1b105ae0cb41784371a3ba16ac2d8837100791a6e39f87c7101d03a61b08b4b083203a489b468990fe14322edcbfd17b5173e4a4903c84f710bc933827b02b205546a145cd90e233cc3bc45ad807600dc04e451982f2414c06b451595f6341a289cd790079140e3d68850816b05ac1a580b3223202d227fc97b0cae25f20a5c14b0641139632a86211aa5132670c8f72896310ac71a448380761f54670446f986a36ca232c42f188a2d1a18dc31b2459106e25b810088272e0c5ca904100790c2e185803c86f301340444317835a0f1c29543159ede078a185c42d11990bfe3c383cc858749d417842b7913e21da144c78d0f162f6a143ca4d146a465c32b803f148109e630a86111b3a18bc467426788524a24808424585ae0b7c4df8b0f13dd080e82585ce83ff092c01841d990fe11ba0e1cabf1441) (ReplayFast.packedGroup 6 0x28d42db828714d6353c30641998a76163409bd07b0bb903463cb8136818f22743aa40a38332028c43d8c4109c2034411040a380de0664051803f14360e4c1e484ab018e1f5c77286550b5a025c1968a6b1b060dd2063c42f007e093c1078fe506b20bec5a3846502a23534063803c879301bc051882c873700fc50d86551a9a357451b4199814606641cd8393007e12ac7ec439b885e21ec589437599a629320ccc06f085e0c8419381d5014600fc50d81990342344c0f483a706ea0bec0aa8ee509c20e4c3d9887b073617020ccc3c9085e0c9c0cc81fc879301bc051842f06420c9c155839f05f620b2196cec101da28144c38c47149d034601b803b085e00fc62090b1055e0342110c15919960882127c8cd049e202a0ccc42f01460c841ab8c9b064e07a41e4821b1f120e4c19688691a9a1ad40cc809c87933a04662917e865b01bc64d8393249210bc1908357064e07c4051803f14363b9419692bb02050cb652c832d14c10e8e0298ceb10210e6e63f90cd0e1229847c38a488333162440840a380de0e6c732842f01460c9c155819f1a2633145a380e1144e00fc50d885310560e4c20f8ae103e23e2464d86fd249206643318a5d1446288450e81030db2012c50c439b885e028c19383a303420aac1cd88cc87470ea40518a2707921174379887b144e0e4c1d483a288bb0e4c217832708ba107c15985ad1dc911761c9842f074e00fc1ba815509c221ec1d1441f83fa1f3c0808ee50b2621a401e43c980de0e4c1d48c9b24920e8e01f87b6833335342eb8ee50bba13e43ea8b62814710bc01f80a303320e7a051c06f014610bc01f824f00760abc15582a31dca31047f283a3074211747b885ad1c3220ac2e98097091a0e0c2a2874f0932129c37b8dc2874700fc21780a3049e0abc77282a300764a84759802d0a8a0e4c2d685d30932129c37b86f11b85093e466825900563aca051c42f007e0e8c12780a2874745ec1ba40a384720e4c51380a31dca0e8c04f90028747289c0518ee509c221ec01f83c90d220e8a1e4c7b300ee00fc50d8d5d1dee292c1d186010ee21b643e78a48874721041d48b470faa054401e40a3807e10bc1078fe500ee19540ac8d4d19aa028c620835f06b221ec01f8a1b1aba27dc4d9869117ad0dd61cf88c1074d0d1637e882b0b9d0cb603787b314d646dc19342ed90ea1dea14bc2530856427a13cc06f24923eaa12dcdd310a1090e49a85c4821713c4439810b063e0acc6a6410b90de37a46a6406f9042289c03789e1104a00444d840e9807e286a039c2790c561842037d05701d2272416b810b00de01cc5d785a52392207a0cfc19f09dd01be0378823021628844ca8a1f0e4e1d8c514806f021601cc07489c914462884636899480df042c00c824300de1222121c01913ea2ebc50d8a1d01d227243b18faf1451066e489829682171224085819b13ea2ebc50d80e9139228a41218faf1439090e0cd89f51452090c0398a23104a26c4350888105da1422121c19b13ea03a44e488251362090c5b28a2884871c84233419b83361c6c5048019132a20944d88821144e01cc51185090e6632ea0cdc82501d227245d785a500e6288c4d88823018b0a3c50f40739046066c2448073003201bc039801909e901ce0cd8baf01d201cc51087c711561cfc5b58715068a1c5a039c19b09121bfc039806f80de415a039c19b104222ac50f899501d21bfc4e48825018a26c40398a0912ee004c1ba419b975e286c3ae80e913920e144108a27143a096c00c8995065a475c4118a1f104a1b444d8903905ae3f3c514922b1c2a1a7c1e483c71846207c34485bf17b6235445b819b1572090a196c82306590d1612290930f010cb65d78821144e096c51083a3145238549158acf01d227244108a271442096c50f87c7104a26c416b8019132a0cb481c82f1068a2fd4122873f0e2d0e8e3ec8da286c3094c748877317d90d164108a2704b600645d78a1b01d20fcc20f8ed3220e28a49158461067f2c8450c425b9042289c8e589f5175e12ac12d427b848a441c1d142338ade15843be420f83420664689410399a620fc4da83c113f503a65d78a1b0206209482b89950a1240e4074827b13ea0d8425f90d5169628a40ea8077041e3bec50c420f84661c6c4bb8a09068a004c399820e84f703a4081882120ae208c13d8a27145222045d78995067e0f04222866d115620fc137878325760fcc7488ceb0d3503a64108a27175e415c07489f500de19b62558c91143903a60818baf115a03a43b4427b885e19b413d430b807200dc18541039042040a289cb990861040e5d78a270032040c8e584ab04b627d2081c8251362040c289478d86863a4a10ac6a7042a155c5ed445f87820d0c4478bd7107e18dc31a878d04de22ec7dc840312b90c6e39186d10686431413581b305ba216c37688b9090a2d3a189c5a10d4e085431e408b877e2f6485b808a819f025c6c885dd09ba450c6c08327087a033c18d80fb1fed01267df845e808b0114189400196560b7c00080488d470fec44786a31b3525a6269803c8973224425c496785ba22f24aec95b0cca29fa4adc95910b9253e16987430eb124d67ab8d4c912b319c63545c5912a3d5c2e24925914e0f5420f8ef910e233540aa8ab2924710447ca4905895620f2481c63514e123de3c68e3c831f))) (q (ReplayFast.packedGroup 6 0x13cc3ad413d8f92043c127807b088a00fc09e9093005e1574670413d8f92093c3bc411d80de03bc127807b088a002c3e484d30b1a161c3ad877d102209dc241410f8f92353443c810f023a2b24127807b088a1f243bc84e7029d04763e48d4d10f201ec222811d0f9221e407781bf017201ec005803f20da15cc2ee84ab0279053e2c28482827b0fcc03b809703f6111409e814f1f1e27ba09ec06f088a492471389e100de11149248199075a0ebc5278a5914c226943d585510166392c356410f80de1f246a6887907e621bc077824f037e02e403d84450016201c3ad810f1faa04f4279809703f6215c34e41fb80de268c4c2834b04f1053e03784452492215c0cc87ab08a104f66a68879023b2e7c21c410f80de1d6c6a6887907e6111401f84f30baa2e7c03b85e7031600f4255864d0b3214ec70c92a100aa10e408e810f14c2269432589d8821f14ec2988445021e3e3a08ec06f0a7614c4222924914d62104087c3a9021d03be12787c9007e0ab47ea8e9101de2af46a68dd704563b945838fee81df093c077851f037e02e4107806f0f920ab412780ef023a397c7f78e911faa05143a181fb1dca075439083850a3e06fc05c807b088a4924005803f14360adc5278a59146e20d450a89a50b6e0d3430686151e1e0e6c6c4862f027a38046fb80ea823b01bc12782ad1d221f247ea80ef00f611140df80b9007e2c5c5c987411a0a2c742688ac9092a424c6878879171212342ae83a31982053c10e821b023a17dc0348d14856f02e412787c9055a3f541768e9101de06fc03d8445007e05143a18e5f1fde07ec5a383a909563e3a0a2c1450e290ab60df80b900f6289c0378445249200fc2558b1b13c10aa6037882c84f301bc5268a6b13da26644c2424f8f0601ec0df80b9007e093c0df8a2683670cdc39190bd0da21bac16b8e8b035606cc40f8c2303c216fc6ce88b911ea245c46782bf0c5615442a58be50cb203ac308424f80de1114924890484570d845c1803c8277353443588e080f701bc00581bf0f9200fc50d813b1406295c76d818f018e28d452f85b70da23f3c03d42039c6e083a0dfc799112202e43e48ac50d4a173209dc9f51f9e002c05c87c9007e286c4fa8edb031e031c09d8a49139e28b452382a713c904ee4fa80c70172063c3e48edb001600fc50d813b13de278c70189c313d2279c2db86570da2207c6698c6f05ae2bdc3c790ca8277214c0c78663017200fc25580c70f923b6c44f800b10de195409d8a831342131485d413b807e286c30780e1027629844ec8a590da208aa09dc60f0dea2bdc1c5881e818f063c44f80b90f920b9456f90fb013902e63e4889d018e02e443840c7847622741c98aae81730e4c05c823b113a031c3e4891101a227fc037803f143602e43e4889d1cc208ec063891101a228c42db89e913a60b7c52f90170016294c53083f307620cdc09d803d026620fc10487910f1e207c36a86d707dd04ee05c87c9113a08ec063891101a227a453083b100de02e411d8a5f202e298476a91e081a300fc639815b19962cec1568fef17da125c65040b980de1f2444e8e61018e002c01f8a1b01a22b2405c80d1159227843e4889d1cc228643e4800b018e227411d83f301a22b24557813b1cc200fc50d85b7037e18a48d785b3113a17b436786c502fe332c6679132837f06fc16f820316a227f2101c2df03322d4452c41bf93b227142f88bcc8277398409d419991162c6a09dc06f007e286c4298279017204ec50681bf0cc606620dfc6ff103606fc57582b68333080c0cc872d13bd080e57f881e83331304101413b80de093c05389d913a2275c4e285f1139a270c4e389cb0da2222c22884c11c2206646268be702760b9c3348ed918f109e64e4803f143609e419b89dd13fa27dc153c2df0f1509e6037803f143602e605c8a350f16295a127c24f04a301bc87489d704a2280a127c06f054e093c13c89d913a2275c4e285f1138625c44e386d1141a222c22884c103323844626813b01562f9c346866905ce1c1c5ff8d8a849f272c1278a2e854f01bc40e85b7146a28dc4f189f70762222c4208607072109e61278a9b13ce28bc33482df056d093e368881f0afa2bfc16f830d189a277a03dc06f00f5066640f872d17a22bfa068c7c91d79002e005889d0f9203448be8f6a81a3002c44e8aac8017002c7e7800b09720342087c131054d0346415806f007e12ac92482671361002e00587c9007e20ac413886f095626c443d889f04cd002e037800b0f921e5c3bc858f013a056c413906b2492043a005c7c90f2e1de4068818f0d4a21ec448800b020e043e01f84ab249d041e55e8fd504a600f46a6819880171e5c3e486a51122063c3bc80d1007e002c43c917d020e10bc219839d072e00f40c5853b0b1a14c42ee864d054e427409841078f92002c43c83f30f2e1a94448818f007e20ac255827880171e5c3e486a5112221ec0c782210ef2034401f8a1b0eba195434b8d4d0d2a21ac0c582530552091c155810f0e9a2044326855d1056150401883e90016041c098410f8a3e24c4408874f049e043c4c3897312ea0bec58d424f80de0bac1c189e1063e12ac5e98c0e821f487c37182fb1f1e20f43088d11049e09d408786a713e6167c7a242fb8c5a20ac4da424f988e3442110c06f1449083e037803f1436) (q (ReplayFast.packedGroup 6 0x1a4e39c84128d2313e429480308d1f3cac01e468b82f62e522cbc8b110a2327c35886af10960b442cb8e0708f919fe00889e08cf713c4690413f916204fa33cc4f90a523b3c33c433980260ce4108467991621cdc40b8ed3248119b607f85370af919a62d5852f0d9509de13b82c519011966638803c8ca303ec0ae4411882230d2326c74f11620b4c0bd8b5516bd192e1ef85b123d5125e24b8dfe824314ac690857d0242408459985dd092e3eb426f85428c8f37342be4645976a089404f83e885770d2c2be8561057518fe01e8929065618fa2facbb70bea2eea321caab119a13740a881550bb9010e1698043171519062f8857c855f1d3c3f3880f056a0abc1cf46378a9218dc6dd46218a9e188231fc55d074d18de11c90d7073d189e44888030d6a3102312c65b0ea5188e20c839f21aa33bc23c8d1311ad188629f80308c373eec308cb2b14fd067e01b819f08cd18063dd866510b917f653f890d0da62b345f480050916302c38787271ef917ee0678097204e17c20fccf5f085607e40fd831e8bf33abc42f45f7914e37522fac5f10fa641022f9c0ef0ba917c629e84f3007913ee69084fb0b0117be60f82928bd32274765411d823a261a2e9c7390bd103463ec8893229e0344792437591220dd44014083810622e2290c8890b6e14822e7cb3b0e7917363a08e9a8b8307dc74d433581d20cd22dcc39700790ac67f182b115f905fe0bf85290d8d169633a8e051955012e444804a8b3f0b6c57240eb8c6e03aa2c6d1cb22cd1626444890282c322040b042ed9faa0bb2219c18f0865161e015879e8b0b17f432840098bfa00222a2c5fd0a8915062fe85408a8f17f42a345818c4a286a2bec623143515ee9348a1a8abb46fc50d4559a502286a29cc5391435153e3238a1a8a97186c50d40f381e6286a07cc0f9143503fe07f8a1a8a6714cc50d453f8c8a286a29ec68f143514de33f8a1a8a5f19ec50d452b8cf2286a294c643143514263208a1a89f318fc50d44f58a7a286a279c68b143513c62978a1a89df14fc50d44e18a6e286a26ac88f0a5106de2b381b681d7223407544c591163e8225fc6891bb112e68e592b888df0ee423744ab884a3c8a02fc8b100bd0d063a086dc82c30d040b0411d94860472253c35f193104be0978dd0821f2f0408744a1a396463224ac7350bdd122624284a089070d645d94467978a16e2232c88519290cbe1ac832e88bb1aec71444218d822b5a1f1c8a907c5024e3a48092875b1084824405d875a0172219c393124910be7038896883f1d0426a43f78e923eda1f7c74117350fa61aa896e87933da42bd43af8e7617d21c3c8a9070d0eb63a48ada87470da434940a58e7602921cec5e307ed0e6e3ab8fd6872f177c83b42cd84aa0b321c5c8911bcd0e0e0058a288703268409d410798a2041a177c2ef04410dfe2498cd686fb2e5478c4375a04635321b1c85d0f661de21b0c6211435018603089b08697189c50d432d8e5213047228dfb0f7e1f046b2430d885a0c8217dd23714350afe5c28e5b03da0afa172c5dd0b0e2eac27142bf812e0d8c1914287863e0d541ae88a280df01bc14342b780de2e92156c06f1651073e03781ce852f01bc770427980de477a127c06f25c508ae03791c4843b01bc6a5421b80de4922107c06f2129080e03785f283f701bc1c141e180de29320dfc06f140506ce03785f6831701bc1bf414f80de0df209ec06f070104ee03789d6826301bc459411d80de29aa087c06f1425041e0378a34820701bc2fc40ef80de17ea05cc06f137901ee0378984809f01bc3ad404384620dcc00f403f813e2dfa005c7c9001602e40df807b049e03bc0218203007e286c4298a27143e2884037844509563e3c1e183c524922c6c41e86630f1e1b445ed881f11e238dc30686130282013a075c1690d51010e3e4824f055a1bcc03d81bf017203ac0218fb30e8d03ae037803f095611149248ac910f2047451340438f9202e403d8445049e0ab4021810f04ca00fc0df864d0d2a21e455e8fd50ef61de417683970a62041c018818b00d604c2021c06f055a04ec1c28221021e08142e180ef037e02e403d84452492002c01f8a1b0eba03ac037844514e600fc50d8103008629245ba89b8820726a45ba89ce8087111401f8a1b0206214c3ae814f108218b4319863118f626d43c88f4305ae010c46789630279053e1e089b0827b1c8c40f81e11b3a077c6848be70b021f12075c06f088a29cc9248a4f14b229844ec89bf0e461b4416b881f184643142df81e1027a0efc0d98d970c5615442a785590dda06ac6ce88b911ea245c32c82bf00e62f94075413d8b7e0b5c29581ab1b3a245c149816902d62fc209dc10f0f923b9414b8d4c823b2f5409d410f8f92043c08e8cbd00de01ec0df80b9029e04f45268a4f0332279209ec06f023a00fc50d87c9001602e40df807b01de043c43c8655027a053c0fd8afd041e29ac3b389ec841f311c4c3819912e507ee03781fb137a26fc0cc89aa83f701bc2229249257201bc53589ef14b243c44d2414f817206fc01f84aa827b01bc14684452492484c09e8d4f0c5a29d44f28899139d04f609e8b1b107a27944f389e9131e270c3c881dd17ce10242c08e9c827b01bc4f681cf13450476087824f23c1043e03780ef00161f246a68879021e047401e8157027a) (ReplayFast.packedGroup 6 0x479c10e85330ae1043e33b8509165e213407c81e30d2a15f2054c221145227d4087814102e602a441482ef0eba08f42c58c311392221405884cd165619c4232929d0622313c0ef87050e061c046ce904a847b272441482ef080206164428799114a217c3d984e7193e19f20a0c0a910521e643ae88a50f8e1e7c3bd858b0472209c4f08e830e86050452d89a7140e25844e0414193ea278461886ff05de22141c78395099a332459583ab02822f2c69889a88163221433888b4815328a405880a913ea22142c59232816302a42c5810f1452209c05889c913ea0cdc44286ff099a33245958671030a206c69883dd21a5061651189e10f7a0b7c627881f1b3a182c11e40b1914a20a4284852b03ea15f40c28497016217520c2c3e70a0502a651480a91d5227d44e48401246505ce45285090a5607d42be8d571f5a1a5c058c5dd0bc636e2054c829104e043c0b98ea90d4227244fa840110be2cac43086710f6619546f682ef0b86288c5048a1f1362089c3de872f0da60b5c44a8c4f103e12dc4768d9d009a022479680a9016105ce45285090a5619dc2be850b01f2157412485b10d8a1b2c2f18184821f209c83f810f02e628a44148c310b16218432a833f0f32229428488510c8e27820b9c17314510d0e3cc88a50a1208c43ca4173821e1e6445288290f560d0c1f992c902e643ac64f885121ae08c44e4840105ae27f43c589f68687043c430885f0caa1ecc273833f06851eae08788290f321f1c3bd82390f3e1e9e2c589f51862278458189b08f3f1f1c3cc88a51d22139c64f885121ae16c45b583918e860802087c827021e20a44d88ea914b6198c4ed828f14d1043e51483910f3e142408785b3114a4afc3bf479f901219ac50c477f8d8a1b2c6d4857c8efb288c1eec6d3143d0e463be810f0e8220a42d988a5072214242668cc90f661954682880d1a421eb41ee4391872233223bec10f0e8227d42d988a51ec613a401e86770efa1dfc896477d821e16cc452874109d23d8c01e867713ea1df43bfc7b310be1004554477d914a13a44068c59109a33140e946778a1219b2087ca2920fe19dc4fa8809246631fc97692c90802216c0878a0d16de272a3b9c9db14d20a3c4e04677945220a44fa82ef0ee6162c6648655072214244f0857d1a42038472f8e2d170226a21c8c3910ced1dce4fa81a310520bbc4fa885f10c21ecc32a833f114a14242be80f9165e19f642883a921ae113c2d8867c8ee319ac65f476f866e276a3b6c52b17091bd685c842b105d1a5e29585d488a7114c7de84508d2b14bc01e463b89ae1c7472d8e468b7f2f6c31d866b0d2d1676649803c886b14dc01e4407807a03fc2be43ff8d423ada15fc995057e25da1fac7a30de90d0e284843509c213bc86b8031059203e461e41f58a5610d2020c3f5075601041ff83430b7e16f42ce81f5080d18f616d896680830eac1ff83431896363c2ce82f317d6010420340879a063bec25b8077010e1c64190848b814e07ea001c003091635820b2cab910ba1a5c32787bb17b6059431786a88b1f06ac6ce45358d52154c31e439f8a6a1de2118c4e10de216020f6c1ed04610e4633589f713c6371c1d583fb1ace182c1c842498062435c124858f073e14ac54285431a4119de0b987f48a47296c4ed89f1147219dc534438d85ce0e3456685250a462a0233bc2df0fd9184e79e885d0cb628b22c7c2490cee119c004453b903a184a123cd3d1a2e429c29d82470079151634a85450072163c63247698cae196c51c46a58a721a923b3c34d1336265c95e898e83d3281c1a689a6817f07a405f40f790a6162c430806f032e0cdc07b47639b6a38420a3c1471f4913560fb80be86870d0c76684d484d309a41d0475b90c21eec15087a6872330b41c889e28c7b382c31e475589ea3482040c0811df51d2650f81c30dd51d1e0c08463251d1cfe27c869107be0b443ce80590901149e3b7876d0f76149a117c22d045e1d5c00f473d89c21dfa11ec23d07291cee40087fd08f11cde73c87788e6713bc3bc472d9b562e246bb87f080bf1d0c1698ab120de017c5ca8aa70d0a3b0a163c2c71561116e453845b14ee110c4288f39226511ae0bb846a8e4f32b42a5c24d10da3b4c2a58e1e8633178c74883188e37178c18c469f8bc6396c34f923c8d5f13d42c386ae8e1f3a447ea877909ea13bc2708ed3007a436c6874709972a1c5235ac7db0d691bd637a87788def1de427386f589c200c218cce5b06311bc607f8d3d05d9024e04985788dbb22a428488508daf217460d86a68dab2f8404885d68d770b4c59788a70d7511ae04a85e708d51aee1f285068d6b13d43bc46b1828a25543488d208d5f1a44356c4f50d4b14bc690469f8bc630320ecc65b0c5a07621a3c4e11a410b1e4588afb07ca0f5459786490b6229dc89991a10bfd024e1a3875705a60acc16387d101251a3e07c8580886b1424690431fa58a1a3a164c55d0af90a9643984351f01030645285b322660a947bc881305660302152c8a50b6644cc16482a5018316cc4528829064e0c7c0fd80c11a4505460a8832681a700f45ca8e3881871b2c362912101a6030a2cdc03b0b561f44409880d05021d0c16a427f807600e43e8873921b204042cd881109b60b5413f8bbd0df91a76017802b0b091a6e144869795721f0a34ac4dd0931))))) (q (q (q (ReplayFast.packedGroup 6 0x27c59e820c811323bc04440b9809a011c0b28a28809b209c026406f85ee3d7c79b404d804a011c87b804d037e04d403781f921c62782037c04d008e078451481bf004a04d40fc89e107f643dc41480b91bbe01ec32a806f012e36442ee85e703f2278451483fb02763eb46e7834a827707e410e89e0826b0134514804721ee09e4430804d027620a405c82d705de09e4514804703c206fc01290f70caa01bc333813503ea089c4f081cf07560e3c2278c550536098c5b48eb8844f1e6437890d7180e03020fac0250f32011c87b87c703ea36b43bd877913c224c445187431ebe316440882cf04ad04d632a80a8809b27d45148025009a04d40fc83fb13c104d6012804d03f2011c87b8a1d13c20874510875d10c219943338465006a244c09a8c2e843b2d0425741f98f321bc40fc853f046107e664990d707420e94216824d007a00c427a854f0d1d0306054857d0a9e00c2026ca29008e43dc0fc80c1009a27d210ac57d165a0e82026c0250f321bc40fc804721ee20a40308a1d1f76287c4e48a21038626c42008b7716e611941358fdd05ae2fac766881f10be195430d804d0afa22ec6e586290aa107e641480250f321f1c3bd82390f4e07d601287990f8e1de427087330de23a447ea86f721ae0e84596854f059106be7568eb6818328744fa89c91442100419b89e10dde32fc6478b7d167e34b42c18001186a03020d5c3a50a9e14fc685419b943a40c46574165943a27d47d789c882431cac4ca40c182d62454229408b8f66106a012c8270442009451440878da61e24060402593ea287c012808b1446011c87b8671157221743dd88d111de33f43698b7310c20fcc3d98a1d1442272441489b1010e04840b589771622376c50481131b120592090cab90f86250442e87bb0d56154c2d0872f02c9021e4d889c9143216dc76f8086804b011c0458025024105065258cfd1491048687b92aa804b00944fa40c1835e1baa059c2fd0d550096060808b008e43dc5118b731392009402390f71b3621844f083f3105202cc0d540259432011c87b8a1f16e6272441c8d9b10ba2ae46518b4513c21eec75788d107e625044a588ef105204840308024824320e43978731062626542a481f121ae09a2012c9b11d5e24543dd87b313921b4c37f864f042a04846fd84b70e32265481c8db1232600942768488824305ac6238535023604642f740b38bf607e42f8408b808e2f244fa808b0182199c3328047105243dc5118a1f144240c409089b108121c8c1c28b7b10be100c3278035033617f2045c9f5143e050406086670cca198432a80b31052022a0d5c0cf056e07e404f8b95007a37b426f85f28117011c87b8a2313621b4c42f86ef07e6100c20088d1186a272447780cf12ee18dc10e808b17b62654398864e8167050406086670cca198432a804710b620a43d990f714461b4c3de88d111de06ac05989e11bea2c443f040b38356033c4bb82b71bda3c6403b8a09016626520d5c9b1044e272403b82d7056e207c0538378830b35ec0008077014e0ada0a0d2630183011c50e40a98a7e0d1a023c221145202a402380c0826b0b641d58e6d17bd04366278a7f110a394c391878d06361c1c001863c808f209c41489b100c227d4442875d143e07d451081c3028227841fd82d907562f7c6cd8d6704d638b41c782f30356011c305810d0269050650f8829136201844fa888503ea288439181c30f321d744528385068646ec3388b9908ca061461a8a7f189e0fcc48a890d21d6327c42883a921ae050440f858f05e105062d88549143e27d416e863d0b96286472d8d570d9628240a0815f1dfa08145f7829283eb20a44d889f50f3e2d048a689e0818328a441380c113e9038e3da866b103e1a34432840d081e0e32060c0c101c6221409041ed873620ba090d0310ddd03064fa8121110a20a405480c101c631fc5118a1f144226c4818872310ba19545c289770c9e302c9198465096e0fcc3e185dd0c6e3d545ed412181c6030444290311e7a2862061ca2114322a1c50440c181c631fc05488a510521424060852b03ea15f46ab8b850a3e3eb400f8d7f0bba19a4365809f007a16c42a1800d047a04844288783190a1ffc40281ed1c66030c1e58a00847b1424452810f0f2903064fa80c101c6030e44285091052212432a857d13c203841fd8c551c5a115a060c50901c602a4452810f0cee214486b80c1018628044fe89ff13ee27cc3da87231875030e2d8888501850506027836681831424452810f10a2435c2d886770efe14bc060803c8187287c5109031081221740ea86550afa0e6406140e381c602a2073c5250a75038e4fa80e3110a20a450f89e113620eac55d86ef132a1ecc78c40e381ce20a41c286a11072288c50f89f513621b4c442806102820fcc202840301c61784504872f0c9e1f0c10e899520723a2c77e878717b60efc1788c1f103a18f408c8c4f0cde3e0a10ec74303e23c1420940e388060fcc44286d3143216dc335821d132a3a2c42e87890f0e3e0c3b087bb0b7e35840718614843b07c41b283268283221450f86ff0d4205042e185e114121cbc338885f165621843d987bd189e195478c8aef170a265481c8efd09961c344bb4141910a0cfa073c829114a142433b8b951e32043c42883db21ae166c8e985b106ce07cc06980e70e22) (q (ReplayFast.packedGroup 6 0x9445382d306ba09a41c3805f0a120eb401e85ab0a5e093a03bc0a91442052c0548853206201da054d135004901de110814b0152052c071822100be20a437f807681531bfc02f885302c6286437f860918fe02a414c4163804a0eb41ae82d3114e1d5c5ab87e715f61aec5c884811c0e33743ac8ba70695052e012835d05a6229c0b18d3d0846052c23f416384d61e6401282d3114e204c2bc89311d09038e012835d07aa10645c840a98cc2316a03bc85300ee28b46e08cf680ef31fc42985b700ee21546b3845680ef16dc03b80a9136e359c4f340a98b6e33dc07189e48127060c16384c280bf20a441381731452009445381690d76024c054816300be05cc95482210c12287400c8a1f144628844f088831f6a3bfc0ea83f3050e3362049c1e1012502a60b98a2900be058c0b480a9004a36841b986bb02e60b4c4538a1d0032220c32d8cf710c21ecc1f98cd912be11e41cf8afa8153087401283730d7605cc16988a7008e073c2f880a915f636fc2838481172218840bb845b048e34f404b82e523e505a60b98a2902e6017c0b18169043a08b459787af004a0b4c3ab88a716ae2bec0c2862104b60adc110824314390ade1ae83ad090217c466e857c84b7009407c8d0d0c8108b601282d30eae229c5ab8afb0af21f9c4288df1056a40120c2c169030a087601282d30eae229c5ab8afb0f3215e47a88d3d1752143c5d5416982e628a40b180ef00be05cc0128169045a088410e8a1d0032090e5118a2119b2220c77f421d804a229c1ae821d106217c42eb85d51f5a34841a5854f204108b60b4818582c6017c0b98221143a40c467b416982c603bc02f8169039e17c42eb85d5030a027c7d68d3d1d09073e3cc80250f9a49e4498832482d300946d0879902c605cc16988a702d20d7412d8afb143a220c32d8cf710c21ecc1f9839f12bd058e0b1802503061aec1b985e307c6123c28a416382e6058c5144173831e00920b1c17302c600941ae805f070e090c110860918fe007c16988a71362006450f8a231442073c4f082d91816301425b81d50baa08b422e81a50dda04d4573429b804a0f54311417380be0094121817305de214c00c8a2319b22724510897713c230c46c78311167201e2121c025070e017c169823b04d605cc1218a2884d700943cc82d3114e0d741d682691a7a00f42d591f284d305ec211847e848700946d086090f32070c1218d3d23e61de42d885ab0a823eb428a8eeb0d721762121c02505de1e64453803902f61a1409c85ff18622784324881f08fa16f41f98a09139228844bb8d5115ea01e202fc05f0e86009416988a704861b0c26b8b5715f609a45ca88150e3a37aa134cba90a1e0ada121c05f0e86009412182d304720bbc1108a1d145200644e4888313c232fc33380c084c7291c4e889e711063b1a03bccf71495017e02f802505a61d0c1c3823905de089c12188a7044228a44d88019143e288c4bb8cd91412272416b89e10da61cbc3278be31d4e35ec61c807703aa010c0d286ed1aea1bac4328783026a195487e86b90bad017e01286bb06e6017a124ced308f908f6012817b0a1215f42ff80f3165d08e61ae8b11003e2f1a113c025114e1f1c3cc8e74843b00941ae83d5083224b41998fd31d3e337430b825881bf0dac0be806d01bd0836703831e840f152c27a858683f3381c2c841f5804a106474f41e1812e07842358e9512d107862f38a7a839f25dc1a489b0808f00941ea8046831318a42be407f80fe2dc2068c4ef0695011e0c480d1241e073c2f8847519aa011c3f283f4839f1d5420341858baa175c7d68db9069503062e18cbf151a102c32a8184808f00941ea802b01f21a3c06084f5008d03460c48025108a1e8c68680d10d1e13d401e4189804a153c29f87a3006209343934169943a006466c8b0c82c700941d68e5a827748444ca4139804a22a476990eb1d3e327c0688946818b031401241358f061b9c086cc1910a1034601283d5083a21441d080f10f45031629b80a90afa145407987a2813b32fc5c086551cbe3482012c827004901ce2af85408083197409c86a8804b0884020802510a601cc1ba866280e701cc0e1809d1052010401289b100160dd43138d6713c101ce0128041018a01cc50f40c590a6219c3314073905200944d8889100161f3c6208a2321ba2782020c02500160314414809d00c200944d880e9144628744fa89c903120b5c020807313c1031641480251362214c3318a23018a272204ec221004a0e2c012800b013902e60e1881e813b027441480251362224c05c8683164e39841f987b3143e28843918207112a272205cc09d18fe20a401288530cc60e4c54c409d804a058c4148c3110a602748818662813b287c01280d11ade288a039c8910de501363438ccb20da4442023c475013900961108a29004a011c87b8799009a02e4414882700c228744fa865b10ba2ae4586875d0ce2221c4d88a1f00e6372462386a908622f2c0b4844711e6237c368810d103a3782086c60f08b2207a039ca1f1362196c317862b021a207430386050f1a01cc45d859f18ba10c2086c62b0c5e221c4f08a1f136219c432d885d15722c3418281351442070c5cc8513103e237c45d82dd1e2e0ef408682bd082904d61f9875d0dfe2d047488bcb132a40e42b98b23166e1cc401e8a190896) (ReplayFast.packedGroup 6 0x43644e87cf00161d042f685b30ba220544068ccb05062efc36240f5800e289c5a0801901cf272473b89f481c31f1c3a187dd18b21a7a062c52b0bad02e63978a0880ef001c15440598a56391a023c3d3049101164678efd1179009645882d306ba09a41be400981fe19b47398690800f209c4148047132a368405c8a1f000e009400480e113c203143cc823b1152011c61781b101ce192464f82d100b2120423e83f323c201dc4e48a77027a1c6c053830f05b231dc17a83b5008a018c4718e871acd01de0128c9f05a21924454879900b211f403b859708461ae469e85ba81cf009407089e105b206c43cc88a9021903860128799027101de01288a90b2e1b342d58e06800f08840238995000e02e403b8a1e8173011c3d28c2e80ef288c004873100ee278428480251152011c36989b120720b647504007800e26c407082d70012009451481730fc6198c05c40e18012009451486c11391001e0238995000e287a054ced3007a017e0bd847a800f02a401280091152001c0c1805f07aa31c44d880e1061e0a3c51140e1804a060c45485e30e36396c2d5836d0b75017e0548a23060a30c40048025000e060c1778047136227845858a21036235bc18785e30df60bd46bd80211f39001e18282ef0012288c0738c2f05ae25dc02f84eb004a0f544548d6f000e0c3c070839708d1039e1828c31008e007400486d312ee2c2c708805f144228642d987410dbd02a60238995143e002401280a91152039c1ea89c906be188a073ca230152011c6af80090da61cc40128183115226c40d886ed0dd627244f0835f05b20f8c09a40a9808e26545118977001202a450f80470276017c27589b10e62021c36981b10dda1bac4f0878705b22f8c6c7893280bf011c09d89b10e62021c3698025088a06c402f86ed14122f8c24f810e8153288c4bb89c9143e011c09d80a909d6009449680e1115226c4003c6d30e6200941ea8385088a20e40d886eb0f061e1c42883cd0c52039c00340a9870a011c09d89b100bf1cc404386d3004a111441c81b10dda282437590f91a52127c24e829105820f3431e8916801320a41108827008e02a40748009143a03d43cc802507aa1bc40d585f6801302a40748a29008e002405480e9143a0bbc01284451072220c45189b1143e265402f8a2281eb278445188831451038e44186008153002401280e3061e02a4219800b18621df440f40a9945202a450e40e382e628a450e81730153009400480471106196c4518b0d10ba0fcc3d980a90f323a143bd89e1059a2c52054ca2305de011c0128445107226c450f899500bf27243be82d720720bfc74540099052209c01288a7008e0884071837501ea02a41ea8419125a07d4774805f19ba236c638847d05a20964689913d23ca002409785f70f0620045c1814b138205444da414b8296364c0a8c8830335052e523899b15a22922087c8d30026246472740f581c6011c012879901520f5420c892d03ea17dc67a82cd04a6048c74280f51a7a07f489e40a981c60dd4054822081c7009445380e3021e0f5420c892d03ea0a6c1af8f1d19ba0c9c638847d03420b4412c410f821e038c1108025114e0c14023814b084a3b6c4d884ab16260c3c3d9813318fe433450f8a21103e30b44c582dd0a023ed45798d8a829705440a58a5b147229a46da87ec82a3291c5258a2d182a1fb20a5c047004a11144418769114627ac4f185b70eb6184a087c0e30442011c074805f13c2228c4d882d9143a220c52d8a690cc635ba071c221004a011c005879901520f5420c892d03ea17dc67a82cd02463a1407a8d3d1d8a0542054ca29008e038c4f280a91145038e0238883244902a64418a1c81273d8c3a084d7044a17d4608853d0af60aea02fc025114e0f5420c892d053603e407f835f165e061c2fb847d05a21882023c82700be00940238093015220a40718a39139626cc11d87e305ae34ca071c0a9004a024c02380e30b6e043c0b484330fc630c491d410f804a08ec51440e38126011c02f80e90852031403b89c10cc6043a054c093008e0e2c135814b1052017c51c85b70152298c53480e31b6a2bb2049c05f10522864023809302c60e0c2db8025114e017c0c28433186248ec2e288af129e338a0c2c093008e058c1c181698b6e1dcc52d4163808e03a4514410f94d21b4c6b389f08127011c01282d300be0d740878a39008e017c01282d306ba043c0548093070631fc41480e30ec5043e01288a7100610943a884aa812702a4071804700be03a441484290fee27c44e086d1196d011e0128019008d01de01283d5021e1b72023c07702c6214c049882905de017c02389cb13c62a546bd404782d219ac2db804702c6214c03b80931862207c0c286d3250506164ea8c1d130505a6023885300ee058c0498025070e0b4c453805f105214241778c3113c2040c0b487431ebe0edc01e85370479024e01288a7012505a64298c7f103e27246bd840b2062171a0b1c22100ee009402f801902c5011e1138a2100ee009441482270f32017c02380c502d204e609c85f70b561f2c4254169861e30c405c40c5804a1e6428486dd10b203141f28d3d07e9011e012882900ee088402f8047061e00646188b5104c5011e110805f00ee011c0b1c9e1143228744e48661117d01de054805f004a01dc1c380c30297))) (q (ReplayFast.packedGroup 6 0x60408c411591621ce45ca811502332d74406880f0b623b3a08ac8b10a520f4c334865880b31ce42958b8300b217d406280ff0cda0aec29487c70f2e1bda062c7390b9e18fa02cc739170614ac02c8f5f007a03fc336834b0a521a447f38b5d2525011e1108a29136201bc023820f027e031451082e50d4227d450c8a2307822a2c5eb8e0d1bde1194651855b006a383c48c8119022a0bcc14982db05ba1cac09c40c594420b94037813f008e0e3c03b85c3041e1a844fa903123920f040628a090e52217457a846519e1031629585df10be10044e48df91cde1a5c0628135072e133c3488e19038207ca09fc047071e01bc03b87970d5e46ec01e813f05b227fc5e786290cd904fe0378077071e011c09f82e50eba1b8c35089f50046286209fc7970d5e03e4295857d069614a434884ef0dee093469e917b0c3d011e510838f070a111403b806f027e011c103c2e5132a21dc511413f8f2e1abc76983951a7a19b427c82070d21011e09f874f008e436c2948b5d0cf10a1695382fc839f14ac3568d211f5a13bc2ee809f230238620a1c87d05c903f639587291325011e169813f1162436c1578b5d030219a402340f5916219a4703847e81571e5c123406f84422874055806f05ca1bfc115862d039e2f3c4d8406f94520b9405580f500de04c403b8739136212843c180fd1446117c4fa40fd8f8e03f207aca2900de02ac11582e500ee1ce4177828513620bbc03b80f502850a165c18f5f0be200f407f857d0c52099c4d8421185120e1c5ed406f80de2872105c0ff0616003415d406f80de0b92041cc4b010501be22280ab0dfe08ac03781cf82d628a2037c077015601bc0e780730e7208ac1058a29136201dc0a1ca23143230243308b450f66256408081431a39082e5c185f51da618fc01b853d042101ce39c87c705ee1e5c38787791292082c37e8a7d00e5073e115806f244905ae316865b10ba2ae46198dc91796256c3a9406f815608ac514807705a61ce40e7806f003205aa108cb831da600f407f834b0afa04bc2b082bc82d705ac4d58e43050a0a5a0b5c285042101be16987390f8e1e5c3f8816b0e1e01bc37e84f717b90a5e10889ab135226ec6968a8d11ee0ddc19842118022270c1c089ea82d71ce43e389388157088451480ab045601dc371816a83570dcc14b416b82d62872055ca2904560eac451844500ee26c41728a1d144227844ca872b1a6e21dc7ee8a23035627248eb89231d120c5c7e48c3517b6254c47c8635042220f47df80ab02d906ae222830503560e6a1d5c2211452287403b839f04561b8c0b5c9b105ca28844fa8267094234dc7ee83c108be11947dd8635186a3d1447184c504e605ac7f442ef871a0bba1cfc019071d0e6e3cb841901f20e541d387b30eee0a7442e43998caa0e421cac0f925161dec3bc86f70e66094c27a83d31a490e4607c834b09ea11a21c7c9b1071b278400882e4870334dc1c0404b8096334a1c0ce0d06ee0e020d5c65b0c5a06aa177c9ad136a0bbc4d592890d4612e21c5c66d01f21ab42ce437180761f2c1b843878c6220f20fac7c71d221de40fa893107210e065ed8d2f12b2217442f8665082109ee89b827b0e3e118489c8dd71da6343a1bec67f1195001e003869c823b001c08e4379800e1612051c0070145099e003826686eb001c77a4373800e1fe21b6c00707b1049e003812686cf001c2464365800e473a1aec0070701041e00381068693001c46e4297800e0a5a1a1c0071c5d0cce003919a8457001c1154325800e497210dc00704350c6e00392528627001c1f6420f800e083a17fc0071d010bf60038a668263001c09842f5800e2762178c00714090bbe00389be85cf001c4c342e5800e289a16cc00714c10b360038a6e858f001c50a42c1800e28da15ec0070ca50ade00387b08553001c4d242a3800e27ba150c791108d008e5e78ad30ab6004443e8a2b1bde328c2328a7f186a2434487891b11f21e4c0118fc104e618e40b785750b9509ae458826a853b19541a5429b81f20e840f18ed30be20a6627a834a85231c8c09d8e170da2449c1478eed080a08243a28452851f1c8c3688b610276210c01a83c512323afc420426ba3ba0dc42d88d9884c721f412dc24904b30eec784424990fa075c39186d116c2385c5508d711e0d091e4588d3d101a203c2d58aa4848721f41ad8f0b17b501fe03f8b20847b20741738f111cf6231453f8d03127e124445c41f583ea203211dc1450d1d08b62018dae84031e0c95d87c70ef61de407e874112622f0c10040fd8ef603f440782a305a9089e2778780843b18b45e741cf8cb6073a0fac9310ef107963c1872d2575073e669862d0f061b5a0dcc5b70cd63cf45918f1115722f2a0d6c7430f064aec3e3906e80c7008c0d682bd1afa0be422a82dd02de42a403141478b6e05cc0a38b20836319c43e18eaf08062b720d5cb0d15721d920cdc181008d061e45d8ea5120e0b7c2058c391a6206440f2418588163ab445a41638026058a0b9c1511d5e3cf20b8c7c70b661d04259416982361bac2ab82711c1d058e45d88cf11f6239c0b8806482a316dc5908f3d1e2212f41508bca829716cc3a0880c82771f0448441399816301477f829d1cf503e607c8ccf0de104d629585df0b66355c363857d116235fa087c5df0b66355c36781b91cb5) (q (ReplayFast.packedGroup 6 0x1ce0bd88b1091e0ab40aa920480cf01dc0378023001e22c401b80630846009400e87390b6602941c78073155610f42e08f1d226e0ecc90240638e722e5488690410202040c01e84db0b26442436286cd101a04a45ae4037804a22c40c1835f1af200dc01c842e806f1ce45ca803d0e2e04042d581f709b620342bb8b5d00ce05d2015caa91e7a2a344f1400f80ee008c0378063041e003c055802b00ea07ec09a89b1006e09e403d88ca806f01dc037802300c6083c00780ab00ea00ac0fd86850e722eec09a89b11c8e00dc51480ad0f661c5c0ea824501521e0c5ae81d3075220fc17882f506da3a3a056c20f10be039c1b940a98e72091457c86fd095a0d9c0e9407b945206fc08f807a80eb01dc03780230012018c107800f01561ce43428e47003e00ac056818b037a00dc054879716ba1ea466280af0f661fbc03a82370df21512057c0f11a32026c916812b08cd02a600f80ad031606f401b80a90f661f1c03a84dd173e190a03ac20f013603ec9168075024a28a4634815c815b10b405740a98e722e0c68c8c5901f6026c9168075025600b42a084ad0dfa1de40cf402b80ee01bc0118063041e003c05587390d0a391c51489e101522eec0fd80ad00561e0c75582e4815b41f43d984cd013e0c8a015c0a903f6075427e89c9013e07dc190922f00ea00b401584ad03961bf2054ca29041e02a43d984cd19f2217a054c717169207542c58c3106222722007c0770e722e0c5ca803d0d2608941bd89291c62346438b8f5f0c3a0cac0ea8021029e02a405680c516ba003c1d340c58e7220441bf8344815b26c4056878313c23a5c17240ad986226c403b873910220dfc37e81a50442047494482c281531ce468c85e30122036c2eb806716ba1aca031c22100de00240118a29136201dc031868502f600dc458873917060e34769864d018a2eec0398547015a04f405483a907a6436c2d8856501ae2d7441b40d798420b92056c09f087a1942055c0370e722e0c38d406391621ce45c18b95007a1a4c112837b125238c468c871709d20b2c7af8da50b6200845ae81271e6604f42f1809101ad008e1108063015600240378077136228a41728a2113ea1a843718a191eb61ed40114063945226c45108115015a02ac107838f001201bc17286a10232039c031848b0269046601b803900ee1d3c07389f5013e10b45458321064e1e0c10b8b1f16c61bf208aca2105ca26c40378077015a02ac107838f001227d408c811503f604fc09ac09f0619045634281148233177c3a685b30231045604a8b32815b28a44d88a21015a0454055800900de0b9407e820f0d4234d45cc899500c627d4504826707821194338870d0c6242dc53f84bb216502b651081150156083c1c7800900de0b9435080770dc604d45cc897713ea2824133816107822a2c23287290c6230d4121892f1282131413985a305f202b425141358dea039a08ac9b100de177c03b874d0b6602ac107838f00120454510813503f6007428d84d3099e00f409c813f845227d209cc4b1099104d617285b30e9a177c4fa81199a6a2f3c545846506b618a4318878305122f6c5118fc12202057c72d86c6822b288403b806f015604541c78119055206ac39580970bca00f4215832703aa0acc65e8364823301dc037800901560454053820f0d42018e4fa89950782210431884650ce2018c12141158e9a16cc0f6894d09a600f408a811905b227fc964826e8233083c07383731dfe0bf208ac797220102ae51489b1001204540618115071e002403780ab083a1a1406282e500ee19340bd88b1088a0e14371887d1a6a2884103875d0f2e04d408c8c16826b28244ca89770e52210441e83c711423d1208cc41d02f622c42d887fb21b60bb423d920502790316342817b1162178c04a91eb0d9205742d8812306f102ae1728115071e01bc43e8119144201dc00c88b1018a02ac69e81350f2e1de439082ed06e214c490282b9141226544e491d7067225da09acd3d116200f476982cb03362d7413541199162178c0c180cd059631c413083a91d62123a08ac2e500de01dc1c78009022a2884037805900ee193443e83851162111450c82070cd61e5c54e887e822b28843a680ab018b11141c28019040d01660bd88b10b661a142ef86cc808f27a44f18a8713bd002603b80470e7201bc1c780590012083c08a80c50a6e03fc08c866d069618a42948e5f1fce0b944208b5d0dfa0ea40bc411981fe14dc01c8077001216cc33684f90a521a445ae834b023200740b880a50a85046639c82cf038e1fc446c86fc818b045439c8b95018a0464294869116ba04e40e0803c823303145ca813f00b21ce42978118818b2e5400487390b6603143488223058a0b3c6758f630b9d03162d98135003a029406241359e5e430c29786a503d60b2208ac00900b21ce408a853701fe04d4336834b0a52397c7f38b5d0dfa0d240bccdab033d04d60bc80ff0a6e00e439c85b30bda0ebc0bf86c716ba13e43488e73085a04d43f885430695045639c8b95022a04e401e813f0a521a445ae81c1858a203c35f8810827f2e5439c803d00b2046411d873916ba187435941398012016439c85ab0a5e0464294869116ba088c13f8135850209da08cc1451a4104562d985ed075e03167b180c48013045420e8008822b22c439c8b95022a) (ReplayFast.packedGroup 6 0xb44018803d0ada1fa209cc8b102f614dc156412b80062514345905a81833d9445887c702961e0c667883d030218a41568a2913c2218c4e4405f80fa009c0309235000622c41aa813f0e824aec41f83a90db6108c02f407d800601f4074800b0182086c037882b2575030603e83ef004d01f600180270e8201f4060812b105604be115858d0f0604bc2c58131004e480c3e3880f07060ae46648d45032d04be11589f1252a3322060c00300fa04c4013858d0f0603043a087c7168241044078bf305a904ae001807d004e36b4060c82b240501f6001822b004e1d040a7808500fa04ac097882b027228a495989c880fb000c1158027029e02141158027145227844e48d7b12ee01f4060414f80c2050e001813f068204f40d9874101da4aec314806f1966007420f83e91e3a0a2c2be413f80061d041aa85c11b563d8c36d84d101320fa209ec0030e820d542e084d715e204f2049cdad012504f60018b830c8904e61158a39145a28bc4e58aff03ae34b43448e43081634c445d8610825f08ac4c4897d12e22df44bc412b845627c44b992951386278c42e8c1d194e1ecc25b823f0b91049e31480ec809b227402682a4804f0b9403080270016049c094d2bb13c200448ab4127804e002c09386c118fe03a4095830f103e04a44f0412b831e009a094c2df1391049e013800b023f4aec074811180de222450e41078116279c07ed1271d4903ee2f28b3a81cb00e42978fa906c102b600188b106aa00b40c085291dba19a470340a981fa283c39a899e800321f403985c3014e27242058001151901e604580a8804f009c030c82b0005009e1728a29015a083c0138a5324ae279c4fe80fb244e3e4c77f8f8b0ab63d12013c0ad041e009c4f489ff253e0ec4228883f01f60a847a6844e804f02b410780790da21c8c89386b713c2098c01380e500c2210c4fa80fb87f60822072c9f7145a0ec41fd883307fd02b61729235143e28a40728079015a03ec4f489d30ee228c207dc0ad04c62782056ca2101ca01e43688723224e2d8408386a113c203ec0308aa10776210405689c8820f1c8c368912701af035c4f040fb820e272a05bd199016d039650f8a211452278403c80030e461b448938027143a385c13180fb25760d5408c88b10a0a0b4c168873f04c61c8c70b86d1224e009c07d87850f062d8435b8a19132a01845508a7f02120eec47280311082138408885710ef2126c3d98df3047a0902057c3f31c0e218432a875480f30b9491a82e501ca170c05786a1023e294c52d89e713a201e4083c40b05be041c65f411f9452047c51041079a622cac083411f815e1a8407285c30d6e2784131811e8243000c45892bb06d20b4c047873f0d32045208fc9c919b20b7c0d740af943e28a451080e50b861b4439186b7224e2d844f080af004e273c61482df020f3ab44ab40e585ca287c5148a21020e083c07289e104c61db4368872316c2449c70b89f512ee0ec41fd82911066059a083ca1f144248d4083411d80b216e2083c10714510466001850511620d5413481158f064aec69e8812820f03943508e1713c2098c07880fa8203000c2ef8e6f18561a5a078c00325760d5445880f10e7e043a07dc7230da2449c41e86e9107d03c600188b106aa1e0c95d873f039d039607282e481cf000c1aa822b0e6613243bc877b09ea0684703828681cb079c5148a1f13c2288411581d701af009c50e40cf89ea166203cc07304c62e644e8907905be102c61c8001184601e2062c1d7004e266c8f789ce815f08ac1318a490cb602da056c111196102ae045822b14b6291c054c62d0c4902960eb802681170bac0014083819e17ec21585f080f70f4465440778a560bea03ac27b04a60722039c40f1e0d01be6698a1c80cf018c126869080c719b4356803c80c319d42078860800708844d880030f4a0e7c030405d93c64a544ef80418b4a0cb201bc4cf09a6381c62f40279c8634b4421400380060882004c7cf113a1b842d9805d0ba23b2a001c00300120e4c1c74011911627d2007c62d143900261728009000626c407489f5043a2872004c2210012000c3f1800f0022000c4d88a2101d20c3c0138aed05ae2722013c00b1445008e2138ab08013003c0088003113e26c400580e900ee0c3c00482f505fa0b5c57682d90f9e174a004c00f000626c400580e90046014c004402380ee1b8c00180e9001626c40078023002211144298037144200241c2830f1d4604840134037800603a400589b100320022013c6d90c5a22242c48d2b1a6a012c45d89cb132e249c16b87b90082105c55a4025820e0d740728c4312f9008e5258a330c5a222432b85b719a631bc69580270c19004600189b10016028c1be80031d1a000c074800f061e002c05189b100220b6414282a280231b0400580a3001203a2007c18f0005002600889e513d6278c32b8520800728a41108003004a003c0048023041e0b041b98b208047039c4d84003945211141c78385001e008c37f80090442050c1878a190cd62c8c0dc8f1116422ae477d8d0300062dc40418a7e804b00941078023001e002451486ff00ee00dc1608f3d0116340a01bc9b113ea28645458d350cd61a6c0dc4025801e01dc0118739001201bc4588025006e018c0bd842300ce040c1c78073025e0de413e85b10ad61b341a281590879)))) (q (q (ReplayFast.packedGroup 6 0x23a2067ca1d000608ac415802b13c228a46aa8665004e28a4001882b0056021411589e11aaa195433280cf01a21ecc83c84bf10bd0346001800d015600fc27184e10baa17741ef80bd0ce5033e063834b1a420d0c0918ccf2131031e2778fad026d00fe1a5803f1a4102ae27984f506961d5401fc1231a2d00de33284be8057000c4f08445000200dc015882b000600fc57e83f3145201ce5868a1c807f08ac055809b007e01e41a889a68057000c01b89e100020ca4015809b105601ca04fc4f3154501ce001822b219a01cc2b984f3004e1f2c27a80e70eaa0d2c0918cce8137266c1a8897c80e7381c02d8f8d055638d40ea82b30992089c0138a290afe2882015c003006e27841588fe3012e3bc4241802b0be207540d085730152177425b8fad0b2a1e044158072806f000c4f0822b088a20ac01b80ab04b2015403c8a2880ab29241248a50806f000c415800113c200dc30483ad00b60b4c19485f100aa03bc2ea85d709b2257c70c831d037608ba02ac003075a17c402d85731fc6025c30181d50bba12dc26c859500d248b42ac83a3005e379402a807398fe009c54b405584660d1a01bc003075a016c41582d304561d5c01b800f143a03b43af805480b7000c5dc83e880ab16a43e58810806f000c0f080370eae20ac1d685f10bba027c01e85730b52016c02a87b30b8608ac0138a49148e29440a086b709522b7202ac00300b60b4c408859905fe158c29c83a302920152013d2bb0456390c076883f1452288c31a83b91a5a009a02dc7cb019d00fe1158981131225f47218248806700cc14f849502dd000600082e4804f2f6c6b885f88003000c41580008023038c02d400180020044000803f0611000600080e9007e009c3f192bb02210026001835506462c242ee84231fed000601f815f246a111401f92bb0012009c37f80c7022603b404d883f07760ee4514800101a218c40398a09143205cc5ed409d800622c41b5805103060b2c168866908f600f40ab853701aa093c036890080b7000c1aa8505049e14dc297805a800300fc2228009018e044c04d80ed00020344316809d12ed0346004803f018e1114089809b01a203b2071c0030a5622c41aa85050d9605ec5ca80d3063e3b742788f6681a744ec27f400181da044c01092bb01a201bc61280011451034695d883f07720eec5148a1f14461b4c0b4855701c634b45ed846f0bf1031e0138743001232cc06380b98172287a063c027040a111401f92bb00121bfc04d883f07760ee404592bb107e288c4e48a29143e2824663849f030d026e95d80ed107e046c4f589e70da6155c083403f801628a404d803f0016083c4f091570eba009c37f923900e627d441d86ef07f6366c2278583052a2f2a01fc03f004e031c04d875d00121bfc514887d00e328245148151143100fe01380c70eba00fc0bc406b8006333c3e387431ebe2e0c62c8d19007a01ac038403f800600fc3cd83df199e009c063844501360d5406888b103023b7460184231002104a01fc027018e48d401380c7007e1d740a5403f8006009c06387c7088a026c1aa80d1116214141c4925f0ef21dec12b803f0fe647b204ec08b001218cc3188a091452278450f809d1329034601386ff045628a40b58a1c813b075c0b1409b8006027419a809b0f06459a04dc15d004e026c00487c70ef21dec72f8155004e1f1c0ae80090ef2397c270877b0d6a027404d80d101a627840798537025d0576001809d066a27840ae878322ad0576013809d013603444f0852b0f8e1ad43bc877b09c203cc097c57d0c5206644fa40f38e6603cc018926b049615ec01e40f38e6603cc8f6855881a303a409882010b19026e001809d066a009c3e380e900122d043a183830876026c0978cc90caa1ac2065c7c70e861ac204dc7430f8e1c5468c8f5f18b2375c2f8809b0af6175c0ae922d0afa032c35e818c813b03a43ae8009004e034404e8161024a05e691a814b9452009c37f89c902962782092c0030f360f7c3ce8ccf0f0600840748355015a08ac1018a29107a037c31484d5126e02bc092847682c303440048027013a1f1c3bc877b00fa397c0aac2450e3d02760688009004e2d041c1887d029a1e0c41e8629001221f401389c9013a27820a6c7c70e6d03460749235004e034401380e90eba1bfc4f089c91452052e16f8184821b000c1ef836b060601a403681fe81a3000c074835500fa1e0c3cd883d07be18a451480af0e762e0c18f407d80060d5403e86b503f101f600183550d6a381c1f48f8d258a0c7c78e81f7007a02640ac80d0805713cc6fc40098006009c3a0807d0b6600ac0aa800b0f9e227437080090ba218ec0a5881507ee043466585e9050610e40a68bbf055905560b0815482eb20ac1844155800600ac013815500fa05c4415815fa576057a0aac15502c31e0c0b04167800616cc2f6882b06de006c7e1851d0ada0ada0aac0031056055495d81618056057e10791668183000c2d987410bda0dbc00d894d22c2107c26880c100d214620aac07d0b66009c3a087f1059e1f1c5ac877a81832e5487f803c80bf000c0f883570b9900ae03e80270fc648d4001882b0006009c03e805f010a03047b292bb01da20fc314811b075204ac00e89e10772053c09981390c62288c5ed8a291d5e00aa0a7c741172a231c66682ff0596) (q (ReplayFast.packedGroup 6 0x1dbc503400d800e0034000801593ea0d344ca400d800e00340008977069e27d2006c003005608140068007014e0cbc03086091442083c51489f5143e11943688b61141228643508ca3002900ae003800d000208144fa834f057d00360008007005607a4107800d00021d9c4fa400d800600041fe848305622bf40068c87193a3c32015c007041e00ac166831b0082011e19988608083000c0158001000e0bc41a782e705b22b2c1588fe315fa0b1c0ea843f0e522e7c25b8b4d08e500ae001802b1056079a015c003000e083c5108a2907e216343c880d6800f0b940018001000e011c02b802b1a821f7c04280c280570004023802b016e21f402b806112ee0d444cf899d04b6263a015c30500ae001c053802b145221f45108a19141219ac020402b80ae00ac0238a290dca01840c188b1173a1954000887d00960ca43c18375015a15841b140ad80060f7c76e83791c0e01b465684c70605015e0018047000e00ac45880010652015c6a087df010a060c43e8021014b02746c6847f07be0fcc0db85b1043d027600182cb05a20124348809d1a02093a02bc001008e0ca40158055016e001c0308057014a02a64ce835112fd015e0018055015a22c416582d100921a4401882ad027211b401e84f106c2039402b8936814b433443e86a1023220f4052883e80ab000c28288b1030635e402486cb09f21a441ef82d100a101262978434808f000c003802b000220ac024805501522ec405f9223008e3dfc3c1804a808f21f412d80468153000c02a80491056001c0158ab107e6016c53189f113b628e41538a5a80b721f419f40558006012441582d3005622c4000832900aa2ec402d80af0b661d5c05440bf93020cf44e940bd80060f7c845905b14ee0ad421b40af800600ac415805500b600040248bb110fa0b4c00388b10652182400f808f107e0ea482d884f02f629dc2218b3b056a08bc3a381a518fe1bac8de405b80060b4c45887831efe007c04781210a6e045202ac0030092001c01588b100020ca40428ab110320fcc1f083df09f216c412786550a6e110c8998ccf164a298c4f889db0cc63fac534404980060124415802b05a604640258a28809300ac0038a2900060004194882b05a6046428288b110fa012441e883f0c520ea4127805b109d012645889451efe1ecc0248c690791012600180491162336c4278e070a5e0152054c87d107e0ea4054405b8a5e381a024c00305a6060c40c80f509f20f7a003c003005622c400083290092001c6a087df010a178c0c1887d0042016606e8095019a0b2c240847f07be0fcc0db848e800f000c024802b1162000419485051cae02dc0578061000e013c025878306ea046440682cb0f96016a003c0031cae00742ef805918561fac05e80070ad60f7c1bc81cd243502f600185df00b230ac72b801d0fd622c46ab89651cb6381c71a8edd094a132205bc9a706a22622057c00300c203c4080804f0a5602b428288b100020ca443e883d107e18a41d486cb01520b2c168846300b600c47c684f101ca07f2054c8151f4611e2052c1c302d1012601580010652012402e807393920cf44bb405d8006178c0c18ab1103201740ad844307be16c4704848e80bb000c3258818809301245144055815a19ec00183a300ae15f2024c00300560b4c41581190092012e43e883d0c66278450f824914410126001887d075a016c41582d3023222c441e883f0c520ea4356884f07e648ca015c02b009601540308003045600043ef8d41010a02a405b89e100920cec06289d080ab000c025802b045608144158055010a18240248a1714c627c452889db1472296c2608e4305be1b44385881f224e30040ef85da8093000c11580850c12029c0248a49148e273c6148a2d14161c9409d8ca50b06005202ac00101a225cc19e89c28093000c045822b016e3f742228001014e021402a8e43167e34b461a8e3b123a01241a98d6305be102c712405580024a544f1805d13be21841838caa809700ac222807300c208ac02a87690c5a334c03c86a714c628e452d85550da2012a02ac22b148e279412c805480e728a4001882b00e608ac00090cd015e026c4f080e306a2267c052899c815f2874039822b0056000419489e101ce02bc270879b171e433a057c0af09de13d40018e07094e0fa471a8576815f000c1ef8445019e13ec0578d2106063e342d6819c80e728745148003105600ac1158001065201cc4f080e7017e03cc05e40bf89c200bc3cd80bf213103ce27784f500060eb405f819507d1039e11580271fba288205ec445017a033e0458629057a048c14e8752817b000c0578f4f0b0101ce0458205060a111400080a706a6247448f892111fe27846968e4302da2cdc0248c3511762cfc0eb8a52805708ac2228001005601cc6a080a70fbe031c0ec80bc818f266c19d89ce817b0184001822b00e600ac0008d41010a02a44f080bd1492291c0628a50817b000c039802b0002350404280a904560ca44f08a291aaa19543328027006e1ecc05e4037a0f200dc42f40bd800602ac063800d09c600fc2ea85dd09c2025405e83df23da0c0c3c181a50e91031e063803e80e7000c01589e1000220ac06880cf1452336403940d184562ec406889cf067a25f2068ce431a5a038c19e89d301a22742071cd2d1c8626044bf80d19fba) (ReplayFast.packedGroup 6 0x1dd401386f68043008400c820f006100de12a8c3d1ede1e6c39e4031803208144fa8a1f143a272419b829114421b0c5bb8a188043006427582051596017c010402f800600047b785af000203e43cd84e1101a33941a5402d800203e41d083f3085a218401e8655053100ae001800107523dbc7c78cc30f3618a41184021841e27d45148a1f143a286451086610522218470b8449080a100c0594019800620ac172800300020054082836b079e006401081130056060c458805118e211ec1f9841d019a027402d8a28805711140008385003e00441158023813e28a200fc08b045603b46618a1f1412046c51186d3224e300475240198006000400a810506d60f3c222808508323dec1a085eb219a08ac00c807b19ea333c49b8ec5017500660458001070a4aec0768c7f107e287c2ab811b01f9005600c80008023000c000822b079e03e45478a2907e60e64430400980060f3c14d4007843601ba000c003105600040048015000200440048041000e002c094401180060044026800680230b94003800b003d00260008011000e008c3608008804700440008009000e10940008329113e042a008c0010046004403940238006001c005802310560b9400fc11f000d0046001800708422eb4003400d932a0d444bb4009a3ea2652003c003105600040068009000e083c2c5802b0022007c53a82510082007402b88610caa032c184401f8006000453a8251008203840ba401d80061d0c4a880c1199e059a008c00100120034015858b041e001c09880f7000600440008a7504a220ac000832918ae000c3a18d1918b201a400e83130ad231f4181401d8e86007440a880d059e01ac15b401d9eba16d2008c00114ea094436180f6801b000c4158003001a002400080111a82021400e8183116200843ef804b10fa0ca402b80a4803b0044004800113c2003406387df009621f44e4833b20e10046001800d0012001c00083290e860b4c00888b1005a2ec400e887d005e007c0478815102e2e5405e856f02f6040c247402f80c206b466d812a805b000c45882d30e860234558881907be16c42b4918f172a056c1274011800200240398009001a001c0308037007e08ac16980010652080c0238a2900221ecc5ca885f07e61d2c6314011800e018401b8001065200240068203008e00fc95d8a29045600c401685630ade00440bb804301b245dc0ac8054802300c40038061006e00041948009001a080c0238a29005a15bc2b182d30e8615a4008865f008600ba008c0030062001c030803700020ca4004800d0406011c01f92bb145200b42b7856305a61d0c2b4822b002201a4017917700de1602017c00301b2036c238830304321c5a016c03105a6001c3a188110ace00e401b8e7900020ca40088009001a080c023802f04ba00b4030803f257608ac01d8177008603648bb828b00ab01bc1b04043807e4aec115806f09f500ee1158743007a07bc74c81d107e644247f084e510c100c6001800700c20024006803700020ca41018047045600443a183df00620bfc15b83a3057a07147e18043019207bc23b8443028a0fcc0ad815306c2286459085228063000c1ef82d3102216d401d8a7704be2d9c0be90d10061011e00182d30e860534667806d02fa08d406c87dd0c3100fe11582cd064a011a01bc00300120214000800900e5009e7388002801b000c0048001065200346a087df010a0084025802710fa22c40c185e300b1009e001882b00060004004800d018e08ac0258d41010a008400383290fbe278422286ff1aaa01e432a86670cca009c01b875d0f8e02ac01f8bcb09de1384146803d02ee025406a806d0602333c086877a80970aa419d82f4801b0004004800d00e500e63e885a71021007617a833d05cd0036003800900020ca402e822b14521d0c006809501221c22006c0010652004400682e48023000c0f58f40801b000c03082d3011a1d0c0f2800d1e5e004426e8d1919ca1772008c00300d248b4037857a801b1d0c5c1400980020024194800717f60052004c003105628a400380010652012c004913500aa135400e800d10fa00e402b9135002201f40934039800604fc0a7803908460fa476e8099094a134479a4055800e0004194804b00120d0402a82e500af001c37f887d13c2096450c8a09143e01c40a381d704210026001820d0fa2137c3408c130012034c70c852d1db9012e514800310560b94003804b226a08ac222800100ae026c054814313c201e4721868903ae22ec0568b2b004e01f6092807c815b000c1f98e23161215cc6e48f1d0516062202bc007009608ac222800106520d0404f805710c2000c32a91350682008410180df03f21f445c7822b015a1fcc7d484e5007e049a056c0030caa037c5c781f9015a036c2bb90210a720d2a056c0030caa01a48ea84db0a7214b415e84e480af000c000832903f20fcc7c68b0903ee015c2bb409f80f2287202bc4db0ae614e424c9037096a01f42a489e108de330a025ca29000e0004194804b0456015c00680070096000411584450652015c04d80ad01de01e404f83f3227633a4430409f80060c7c7c68b09013e07dc70c40ad827a001a02bc0031b022e3c7f1809707e6218432a911a80971d0c57882d304710036154835105cd001e003800d000227d419b89c880830bc419b82f48057))) (q (ReplayFast.packedGroup 6 0x643c18ccf107e20f4084863104da018a00cc02d05da3f5403a400f810e011a001c0010006003c00580a310f603a437983931112005c012400f800603a4032800100164aec051883d001e006444e86f3061d000e00192bb00ca007401c8445111601a441e40398006019401c401d807e083c026801d1451013600192bb007e083c02a40498d42014200ec065003900fe0328003088a00e600083851452081c51040038eba019400b804d00060c3c514887d007225dc50f8a21132a28642228e1700d204b201cc01700020e144bb8a29143e070c5108a191dce04ec040807e8007000407c8003007201bc3484003807e000407c8017009a01940168e13072244dc001865500920fcc11588611392269c5318989147207740d3404d80ca013c107806d00d220f4420827513ea28a40268a1e80d301a4514406d800203e4036807700df00c4603406d809e00fe5148065007d013e91a800100ca1114004802300da384c41e88410f0609d408e8065088a008c00b804f12ee091c0068a29143e28844ca8a0902662e640098117154101b60008009088a005c314800f0c5a18c43198977001a28a450f8a21132a22c40878a091c3a018a032c065002a000403680e90726001a036c00b00cb0054102801712ee083c4fa8a29143e01945104067802e25dc00789f5143a14445144065869e0a42031c08b02c50176045806480b7022c0da404781163a92001ca8f000500c61eb8002805b0f3c0014017800620ac00b4019a19a4aec63f883d0c6218cc40f8995143e27245108a2323ae3e143d082e3169a12147984017802e00041c982e5002e002c00c80e9000f4aec0034021834627d200dc6910071005e03082e514520064107801b002e044c0168a7500421a840008031008e210441e80ed07521e0c13a805b0f8e0bb41d083f3150a2c8418c8a1880b7287c00c89f5009b2884338804c808f0064053863313ea18c450f89c91e3e19c44618bdb08022dcc47e885f02de1c4a018c001008e044c35080010c5200e402e402d802e008400d802d1452000c00c820f06b200c402d86ff143e31d41ce807080b7000c1ac839d00b500c60018019041e0d64000863313ea18c40348a1f0dfe3c7c5ed81b100e23f8c04b82b1026a3fdc58f402d8036005c08980210032083c51486a10002018c0168000802f006c00c820f00ce00c4514801909d6005c37d806b93ea27242a68a18802f000c00c8a75014e4334034805b107a170c95d875d002e27f44ce8a5313a243cc3388923173210047478f9f11a20b8c0444017803229d44208275014e27d433883c50542210c46492c9133e434c00b8e4110bd00c60338021003600641078001006201ac514805ba19a0064034884100b627d450f8a2107861014026406b80060d647f18d81012e04d407d406993ea18c44ca8a1f144238740ed824280cf008400d8019041e019c514801900d201ac41e80ed0f0605c2035c6a1000218a401c92bb107e016495d805080d300040348047808e2102034c0010c52478c01cc0390005019e000802100360064107803114520004033802d908203b41d480f9192600b2033d0cd0d420004031c6290716017695d8051107d01664ca8731143d011e07683a9008703e40f18067074900e607c8046806300c400140218032083c0008131004200e403787832576010c51440398036008408980190262083c5148039007e29d401b82011986288c50f803d8052272201cc01b0042044c00c820f145200041c2803b0072007c0768cc314460f0c50f8a0902361b4c6008083143a2f6c50c8fbb127900e61078038804328a400c801b041e008401e801902c901361e28842807b000c000803d00631d04018403d803200f2010c0190262006c107802114ea00fc1008741107e00bc50f89c9144600a439889948053022c369883d023600041c28cc70aae449c01488d31d4a24fc489840116e62dec17481910f7a028201fc20f007b433400e4021800600040108721219a00c636d842d07f1008600080190076330c1d480210e821b6c23a820a8043006400ec9f5132a287c50e8a211f76076c70e850d0062210a00dc2e5003600641078021003a28a4102803f007a1d0c00c89f5139210045b98b210caa013450c40578362084201fc00316a6226c061401d8042006c00c820f1452000c00e832f040a00f600c89f5143e272451086711e3e0cdc14740219452008405c8021003600f400c8131040a083c000806f007e1e0c021c1f50071006e1728019041e010c00d80b90002012c95d80558d4220fc0768051943e1df40b4404d8bc61b52025c00304ca03e434880478b02018c27083148037000c021836f00361d5c00e85ed0b6625347e1851d09261a441f5804719fe3482023c52b1a41010e1028019004200f45148041841e00dc05c803f81164aec0008385107e007c07683c50786287c4e48a23066e10040c886d31f0a155c0da40378002009c015c00301f200da013c20f000203e401583a503c60e841f98b2d08822b741a581570f66009a01ec00300420dbc00c820f1452000c65a80388077000407c8c93005600b201cc60913ea287c5048a1d0386288478f868915ea3eec09d8aa1006324ac0754021804228a2017c003000203e401b800101f2083c01783a503c60e8459684410696055c3bb802789de) (q (ReplayFast.packedGroup 4 0x48d4004800d257620fc076811b000a18c44fa83c31452288c0d88bda800b003495d883f01da01240048017001e0ff400692bb000620fc076811b00020e145118a29143e00147c286d3198e25dc01480870352155c02388bb17b623ac49d80111432328c5fe8eaf1646121c3b540119392170c0498a09143a004c7dd80b4801f003495d883f01da0814002c11b2576288c5148a1f1f0a1b4c138855717b6016c49d80050326149a006c00900061bfc00b875d001a0ff4007806712ee1a845148a1f132a27d40dc8f1f0ce228646d68a0900263c2c008883d107e18c445d88cf11f6239c02e8447089a217c01990d280231e3c00982a1119e250c4738f2100ba1b9c109844b1e99003e00180010f8e139c004802b003628a401d8026801b005c001875d00121bfc1028b41070609440068a1f13ea2724010806b1e3e08240588dad10360b841718a091802016c022400d80060e0c5a08001009600da004c001070a111400492bb01da20fc08d8015001a18c450f8a23001e2652006c009257620fc07680490012005400b8003257620fc2228001070a007c5118a29143e050c6a0803c8013000c37f80010eba1f1c2738009001a006c51481b91431003622280230021002600a80030f8e005c2228001001236b40118a090d4200345148977132a) (ReplayFast.packedGroup 3 0x11082e500c2000402c8002800301840048001000a001c0744005802a001400592bb041e03b441f89f50c660f0c51480571445002e00280150012000c1c18b41001636b405c400b841e01aa002c0030172001495d8015041e0024102805f01da20fc31483a90016005c128820f00121bfc4bb89f51452288c50c8021139208b46518ce70a2e2cac01a82e11215002e004805f00061c8400084d7001603fc3844005802a081400480030e4200041c1800516820104098802e8017078c10a400980c2079c001c06100060b92002c01b0062010a001c00501d2000c000800780160e4c0298006800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438425 : (runProg 6 (evenMask 217) (s2438425,get4 s2438425 0) p2438425).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1314 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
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
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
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
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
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
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h42 h44 h56 h58 h59 h61 h106 h122 h188
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3917 u42 42) u106 106)
  have u66 := (R (R Z3918 u42 42) u106 106)
  have u3 := (R (R Z3957 u42 42) u106 106)
  have u67 := (R (R Z3958 u42 42) u106 106)
  have u8 := (R (R Z3993 u42 42) u106 106)
  have u72 := (R (R Z3994 u42 42) u106 106)
  have u120 := (R (R (R Z4119 u42 42) u56 56) u106 106)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2438425 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u120 Z2898 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z949 u67 67),Z4097,(R Z949 u67 67),(R Z949 u67 67)⟩,Z1541,Z2278⟩,⟨⟨Z484,Z3268,Z484,Z484⟩,(R u70 Z1097 70),Z1639,Z2413⟩,⟨⟨Z625,Z3489,Z625,Z625⟩,(R u122 Z1315 122),Z1833,Z2601⟩,⟨⟨Z781,Z4026,Z781,Z781⟩,Z1425,(R u7 Z1977 7),(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u122 (R u121 Z2973 121) 122),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z988,(R (R Z4117 u42 42) u106 106),Z988,Z988⟩,Z1565,(R Z2324 u105 105)⟩,⟨⟨(R Z521 u67 67),Z3300,(R Z521 u67 67),(R Z521 u67 67)⟩,(R u7 Z1130 7),(R (R Z1715 u2 2) u42 42),Z2435⟩,⟨⟨(R u70 Z667 70),Z3586,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1371 u89 89) u123 123),Z1860,Z2647⟩,⟨⟨(R u65 Z830 65),Z4043,(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2034 u8 8) u56 56),Z2786⟩⟩,⟨⟨⟨(R u1 Z370 1),(R (R (R Z3181 u58 58) u61 61) u190 190),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1027 u5 5),Z4137,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1585,Z2358⟩,⟨⟨Z559,Z3325,Z559,Z559⟩,(R (R Z1187 u8 8) u56 56),Z1754,Z2476⟩,⟨⟨(R u7 Z701 7),Z3689,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1387,(R Z1900 u69 69),(R u120 Z2679 120)⟩,⟨⟨Z878,Z4062,Z878,Z878⟩,Z1494,(R Z2086 u42 42),Z2824⟩⟩,⟨⟨⟨Z433,(R (R (R Z3234 u59 59) u61 61) u191 191),Z433,Z433⟩,⟨Z1057,Z4156,Z1057,Z1057⟩,Z1619,Z2388⟩,⟨⟨Z580,Z3390,Z580,Z580⟩,(R u57 Z1231 57),(R Z1794 u67 67),(R u57 Z2506 57)⟩,⟨⟨Z745,Z3823,Z745,Z745⟩,Z1408,(R u70 Z1940 70),Z2703⟩,⟨⟨Z916,(R (R Z4079 u42 42) u106 106),Z916,Z916⟩,Z1519,Z2255,Z2847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u120 Z2903 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z953,(R (R Z4102 u42 42) u106 106),Z953,Z953⟩,Z1546,Z2287⟩,⟨⟨(R Z496 u3 3),Z3276,(R Z496 u3 3),(R Z496 u3 3)⟩,(R u70 Z1103 70),(R u1 Z1649 1),Z2418⟩,⟨⟨Z633,Z3501,Z633,Z633⟩,Z1333,Z1838,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R Z789 u72 72),Z4031,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1431,(R u71 Z1993 71),Z2760⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u122 (R u121 Z2979 121) 122),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z994,(R (R Z4122 u42 42) u106 106),Z994,Z994⟩,Z1570,Z2329⟩,⟨⟨Z529,Z3306,Z529,Z529⟩,(R u71 Z1146 71),Z1725,(R (R Z2458 u44 44) u176 176)⟩,⟨⟨(R u70 Z674 70),Z3610,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1375,(R Z1875 u5 5),Z2655⟩,⟨⟨Z849,Z4048,Z849,Z849⟩,Z1481,(R u120 Z2043 120),(R u120 Z2791 120)⟩⟩,⟨⟨⟨(R u1 Z379 1),(R u122 Z3197 122),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1035,Z4141,Z1035,Z1035⟩,Z1593,Z2369⟩,⟨⟨Z564,Z3352,Z564,Z564⟩,(R u120 Z1196 120),(R Z1769 u3 3),Z2484⟩,⟨⟨(R u71 Z714 71),Z3703,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1391,Z1905,Z2683⟩,⟨⟨Z889,(R (R Z4066 u42 42) u106 106),Z889,Z889⟩,Z1500,Z2185,(R u120 Z2834 120)⟩⟩,⟨⟨⟨Z450,Z3246,Z450,Z450⟩,⟨(R u6 Z1067 6),Z4161,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1625,Z2393⟩,⟨⟨Z599,Z3417,Z599,Z599⟩,Z1237,(R Z1798 u67 67),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z755,Z3866,Z755,Z755⟩,Z1412,(R u70 Z1947 70),Z2713⟩,⟨⟨Z926,Z4084,Z926,Z926⟩,Z1529,Z2259,(R u120 Z2886 120)⟩⟩⟩,⟨⟨⟨⟨Z141,(R u120 Z2908 120),Z141,Z141⟩,⟨(R Z976 u148 148),Z4108,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1552,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨Z504,(R u120 Z3292 120),Z504,Z504⟩,(R u7 Z1116 7),(R Z1661 u161 161),Z2422⟩,⟨⟨(R u6 Z642 6),Z3522,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1344 u59 59) u155 155),Z1844,Z2630⟩,⟨⟨(R u1 Z795 1),Z4035,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R Z1451 u61 61) u157 157),(R u71 Z2000 71),Z2771⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u122 Z3092 122),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1000,Z4126,Z1000,Z1000⟩,Z1575,Z2337⟩,⟨⟨(R (R Z551 u44 44) u140 140),(R u120 Z3310 120),(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R u71 Z1153 71),(R (R Z1743 u66 66) u106 106),Z2465⟩,⟨⟨Z682,Z3633,Z682,Z682⟩,Z1379,Z1881,Z2662⟩,⟨⟨Z860,(R (R Z4052 u42 42) u106 106),Z860,Z860⟩,Z1485,(R u120 Z2051 120),Z2804⟩⟩,⟨⟨⟨(R u1 Z386 1),(R Z3208 u125 125),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1043,Z4146,Z1043,Z1043⟩,(R Z1610 u160 160),(R Z2380 u106 106)⟩,⟨⟨Z570,Z3376,Z570,Z570⟩,(R u120 Z1204 120),Z1775,(R u57 Z2490 57)⟩,⟨⟨(R u71 Z723 71),Z3749,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1395,(R u6 Z1918 6),Z2689⟩,⟨⟨(R Z896 u66 66),Z4070,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1509,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u120 Z2838 120)⟩⟩,⟨⟨⟨(R (R Z471 u66 66) u106 106),(R (R Z3259 u123 123) u125 125),(R (R Z471 u66 66) u106 106),(R (R Z471 u66 66) u106 106)⟩,(R u6 Z1074 6),Z1629,Z2398⟩,⟨⟨Z609,Z3441,Z609,Z609⟩,(R (R Z1291 u58 58) u154 154),(R (R Z1823 u44 44) u164 164),(R u122 Z2581 122)⟩,⟨⟨(R Z763 u8 8),Z4017,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1417,Z1952,(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z933,Z4089,Z933,Z933⟩,Z1533,Z2269,(R u120 Z2890 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R u57 Z2926 57),(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z980,(R (R Z4113 u42 42) u106 106),Z980,Z980⟩,Z1561,Z2306⟩,⟨⟨Z512,Z3296,Z512,Z512⟩,(R u7 Z1124 7),(R (R Z1687 u105 105) u113 113),Z2430⟩,⟨⟨(R u6 Z651 6),Z3550,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1354,Z1849,(R Z2643 u113 113)⟩,⟨⟨(R u1 Z806 1),Z4039,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1457,Z2005,(R u120 Z2781 120)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3158,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1004,Z4131,Z1004,Z1004⟩,Z1581,(R Z2351 u42 42)⟩,⟨⟨Z555,Z3319,Z555,Z555⟩,Z1163,Z1748,Z2472⟩,⟨⟨(R u7 Z694 7),Z3645,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1383,Z1889,(R u120 Z2674 120)⟩,⟨⟨Z872,Z4057,Z872,Z872⟩,Z1490,(R u57 Z2078 57),Z2819⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3221,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1053 u69 69),Z4151,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1615,Z2384⟩,⟨⟨Z576,Z3384,Z576,Z576⟩,(R u57 Z1223 57),Z1783,(R u57 Z2499 57)⟩,⟨⟨(R u71 Z730 71),Z3793,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1404,(R u6 Z1924 6),Z2693⟩,⟨⟨Z903,Z4075,Z903,Z903⟩,Z1513,(R (R Z2220 u105 105) u123 123),Z2843⟩⟩,⟨⟨⟨Z477,(R (R Z3263 u123 123) u125 125),Z477,Z477⟩,(R u70 Z1089 70),Z1635,Z2409⟩,⟨⟨Z616,Z3469,Z616,Z616⟩,(R (R Z1295 u58 58) u154 154),Z1827,Z2586⟩,⟨⟨Z772,Z4022,Z772,Z772⟩,Z1421,(R u7 Z1968 7),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z942,Z4093,Z942,Z942⟩,Z1537,(R Z2273 u106 106),(R u120 Z2894 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u120 Z2900 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z950 u67 67),Z4099,(R Z950 u67 67),(R Z950 u67 67)⟩,Z1543,Z2280⟩,⟨⟨Z490,Z3270,Z490,Z490⟩,(R u70 Z1099 70),Z1640,Z2414⟩,⟨⟨(R Z627 u69 69),Z3491,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1316 u89 89),Z1835,Z2607⟩,⟨⟨Z784,Z4027,Z784,Z784⟩,Z1427,(R u7 Z1978 7),Z2753⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u122 (R u121 Z2974 121) 122),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z989,(R (R Z4118 u42 42) u106 106),Z989,Z989⟩,Z1566,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R Z522 u67 67),(R u120 Z3301 120),(R Z522 u67 67),(R Z522 u67 67)⟩,(R u71 Z1139 71),(R (R Z1718 u2 2) u42 42),Z2439⟩,⟨⟨(R u70 Z668 70),Z3602,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1372 u89 89) u123 123),Z1866,Z2649⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4045,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R Z1478 u125 125),(R (R Z2035 u8 8) u56 56),Z2787⟩⟩,⟨⟨⟨(R u1 Z373 1),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1028 u5 5),Z4138,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1586,Z2359⟩,⟨⟨Z560,Z3327,Z560,Z560⟩,Z1191,Z1760,Z2479⟩,⟨⟨(R u7 Z703 7),Z3690,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1388,(R Z1901 u69 69),(R u120 Z2680 120)⟩,⟨⟨Z880,Z4063,Z880,Z880⟩,Z1496,Z2170,(R Z2829 u56 56)⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u42 42),(R (R Z3236 u59 59) u191 191),(R (R Z443 u2 2) u42 42),(R (R Z443 u2 2) u42 42)⟩,⟨(R u6 Z1060 6),Z4157,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1621,Z2389⟩,⟨⟨Z587,Z3412,Z587,Z587⟩,(R u57 Z1232 57),(R Z1795 u67 67),Z2541⟩,⟨⟨Z746,Z3824,Z746,Z746⟩,Z1409,(R u70 Z1941 70),Z2704⟩,⟨⟨(R Z919 u3 3),Z4080,(R Z919 u3 3),(R Z919 u3 3)⟩,Z1522,Z2256,Z2849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u120 Z2904 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z954,Z4105,Z954,Z954⟩,Z1547,Z2289⟩,⟨⟨(R Z500 u3 3),Z3277,(R Z500 u3 3),(R Z500 u3 3)⟩,Z1105,(R u1 Z1653 1),Z2419⟩,⟨⟨(R u6 Z635 6),Z3505,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1334,Z1839,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R Z790 u72 72),Z4032,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1434,(R u71 Z1994 71),Z2761⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u122 (R u121 Z2981 121) 122),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z995,Z4123,Z995,Z995⟩,Z1571,Z2331⟩,⟨⟨Z532,(R u120 Z3307 120),Z532,Z532⟩,(R u71 Z1148 71),Z1731,(R (R Z2460 u44 44) u176 176)⟩,⟨⟨(R u70 Z676 70),Z3611,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1376,(R Z1876 u5 5),Z2656⟩,⟨⟨Z854,Z4049,Z854,Z854⟩,Z1482,(R u120 Z2045 120),(R u120 Z2792 120)⟩⟩,⟨⟨⟨(R u1 Z382 1),(R u122 Z3201 122),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1037,Z4142,Z1037,Z1037⟩,Z1595,Z2371⟩,⟨⟨Z566,Z3372,Z566,Z566⟩,(R u120 Z1198 120),(R Z1772 u3 3),Z2485⟩,⟨⟨(R u71 Z717 71),Z3742,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1392,(R u6 Z1912 6),(R u120 Z2684 120)⟩,⟨⟨(R Z892 u66 66),Z4067,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1502,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u120 Z2835 120)⟩⟩,⟨⟨⟨Z453,Z3247,Z453,Z453⟩,⟨(R u6 Z1069 6),Z4165,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1626,Z2394⟩,⟨⟨(R Z601 u5 5),Z3424,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1269,Z1799,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z758,Z3868,Z758,Z758⟩,Z1413,(R u70 Z1949 70),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z928,Z4085,Z928,Z928⟩,Z1530,Z2266,(R u120 Z2887 120)⟩⟩⟩,⟨⟨⟨⟨Z161,(R u120 Z2909 120),Z161,Z161⟩,⟨(R Z977 u148 148),Z4110,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1553,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z506,Z3293,Z506,Z506⟩,(R u7 Z1118 7),(R u65 Z1670 65),Z2424⟩,⟨⟨(R u6 Z647 6),Z3524,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1345 u59 59) u155 155),Z1846,Z2639⟩,⟨⟨(R u1 Z798 1),Z4036,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R Z1453 u61 61) u157 157),(R u71 Z2002 71),(R Z2776 u56 56)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u122 Z3093 122),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1001,Z4127,Z1001,Z1001⟩,Z1576,Z2339⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3313,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R u71 Z1155 71),(R (R Z1744 u66 66) u106 106),Z2469⟩,⟨⟨Z686,Z3635,Z686,Z686⟩,Z1380,Z1883,Z2663⟩,⟨⟨Z863,Z4053,Z863,Z863⟩,Z1486,(R u120 Z2054 120),Z2806⟩⟩,⟨⟨⟨(R Z391 u137 137),Z3211,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨Z1045,Z4147,Z1045,Z1045⟩,(R Z1612 u160 160),(R Z2381 u106 106)⟩,⟨⟨Z572,Z3378,Z572,Z572⟩,(R u120 Z1207 120),Z1777,(R u57 Z2493 57)⟩,⟨⟨(R u71 Z726 71),Z3754,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1396,(R u6 Z1920 6),(R u120 Z2690 120)⟩,⟨⟨(R Z897 u66 66),Z4071,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1510,Z2214,(R u120 Z2839 120)⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u106 106),(R (R Z3260 u123 123) u125 125),(R (R Z472 u66 66) u106 106),(R (R Z472 u66 66) u106 106)⟩,(R u6 Z1076 6),Z1631,Z2399⟩,⟨⟨Z610,Z3443,Z610,Z610⟩,(R (R Z1292 u58 58) u154 154),(R (R Z1824 u44 44) u164 164),(R u122 Z2582 122)⟩,⟨⟨Z768,Z4018,Z768,Z768⟩,Z1418,Z1958,Z2729⟩,⟨⟨Z935,Z4090,Z935,Z935⟩,Z1534,(R Z2270 u106 106),(R u120 Z2891 120)⟩⟩⟩,⟨⟨⟨⟨Z187,(R u57 Z2927 57),Z187,Z187⟩,⟨Z982,(R (R Z4114 u42 42) u106 106),Z982,Z982⟩,Z1562,Z2311⟩,⟨⟨Z513,Z3297,Z513,Z513⟩,(R u7 Z1126 7),Z1693,Z2432⟩,⟨⟨(R u6 Z653 6),Z3555,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1356,Z1850,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R Z814 u145 145),Z4040,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1462,Z2011,(R u120 Z2782 120)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3178,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1019,Z4132,Z1019,Z1019⟩,Z1582,Z2353⟩,⟨⟨Z556,Z3320,Z556,Z556⟩,Z1168,Z1749,Z2473⟩,⟨⟨(R u7 Z695 7),Z3661,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1384,Z1890,Z2676⟩,⟨⟨Z873,Z4058,Z873,Z873⟩,Z1491,(R u57 Z2080 57),Z2820⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3231,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R Z1054 u69 69),Z4152,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1616,Z2385⟩,⟨⟨Z577,Z3385,Z577,Z577⟩,(R u57 Z1225 57),Z1784,(R u57 Z2502 57)⟩,⟨⟨(R u71 Z732 71),Z3811,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1405,(R u6 Z1925 6),Z2697⟩,⟨⟨Z905,Z4076,Z905,Z905⟩,Z1516,(R Z2221 u123 123),Z2844⟩⟩,⟨⟨⟨Z478,Z3264,Z478,Z478⟩,(R u70 Z1091 70),Z1636,Z2410⟩,⟨⟨Z618,Z3470,Z618,Z618⟩,(R u122 Z1308 122),Z1828,(R u122 Z2587 122)⟩,⟨⟨Z775,Z4023,Z775,Z775⟩,Z1422,(R u7 Z1973 7),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R Z945 u67 67),Z4094,(R Z945 u67 67),(R Z945 u67 67)⟩,Z1538,(R Z2275 u106 106),(R u120 Z2895 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u120 Z2901 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z951,Z4100,Z951,Z951⟩,Z1544,Z2281⟩,⟨⟨Z493,Z3271,Z493,Z493⟩,(R u70 Z1100 70),(R u1 Z1644 1),Z2415⟩,⟨⟨(R Z628 u69 69),Z3495,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1322,Z1836,Z2613⟩,⟨⟨(R Z786 u72 72),Z4029,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1428,(R u71 Z1988 71),Z2758⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u122 (R u121 Z2976 121) 122),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z992,(R (R Z4120 u42 42) u106 106),Z992,Z992⟩,Z1567,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R Z526 u67 67),(R u120 Z3304 120),(R Z526 u67 67),(R Z526 u67 67)⟩,(R u71 Z1142 71),Z1720,Z2450⟩,⟨⟨(R u70 Z670 70),Z3606,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1373 u123 123),Z1869,Z2650⟩,⟨⟨Z845,Z4046,Z845,Z845⟩,(R (R Z1479 u89 89) u125 125),Z2038,Z2788⟩⟩,⟨⟨⟨(R u1 Z376 1),(R u122 Z3195 122),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1032,Z4139,Z1032,Z1032⟩,Z1587,Z2363⟩,⟨⟨Z561,Z3328,Z561,Z561⟩,(R u120 Z1193 120),Z1763,Z2482⟩,⟨⟨(R u7 Z704 7),Z3694,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1389,(R Z1902 u69 69),Z2681⟩,⟨⟨Z882,Z4064,Z882,Z882⟩,Z1497,Z2181,(R Z2830 u56 56)⟩⟩,⟨⟨⟨(R (R Z446 u2 2) u42 42),(R (R (R Z3237 u59 59) u61 61) u191 191),(R (R Z446 u2 2) u42 42),(R (R Z446 u2 2) u42 42)⟩,⟨(R u6 Z1063 6),Z4159,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1623,Z2390⟩,⟨⟨Z590,Z3413,Z590,Z590⟩,(R u57 Z1234 57),(R Z1796 u67 67),Z2548⟩,⟨⟨Z749,Z3825,Z749,Z749⟩,Z1410,(R u70 Z1944 70),Z2706⟩,⟨⟨(R Z921 u3 3),Z4082,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1523,Z2257,Z2850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u120 Z2906 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z973 u148 148),Z4106,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1549,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z501,Z3280,Z501,Z501⟩,Z1110,(R u1 Z1655 1),Z2420⟩,⟨⟨(R u6 Z638 6),Z3517,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1336,Z1841,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R Z791 u72 72),Z4033,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1439,(R u71 Z1997 71),Z2762⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u122 (R Z2998 u106 106) 122),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z998,Z4124,Z998,Z998⟩,Z1572,Z2332⟩,⟨⟨Z538,(R u120 Z3308 120),Z538,Z538⟩,(R u71 Z1150 71),(R (R Z1741 u66 66) u106 106),(R (R Z2461 u44 44) u176 176)⟩,⟨⟨(R u70 Z677 70),Z3613,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1377,Z1879,Z2657⟩,⟨⟨Z856,Z4050,Z856,Z856⟩,Z1483,Z2048,(R u120 Z2793 120)⟩⟩,⟨⟨⟨(R u1 Z383 1),(R u122 Z3202 122),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1039,Z4144,Z1039,Z1039⟩,Z1601,(R Z2376 u106 106)⟩,⟨⟨Z567,Z3373,Z567,Z567⟩,Z1200,Z1773,Z2486⟩,⟨⟨(R u71 Z720 71),Z3743,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1393,(R u6 Z1914 6),(R u120 Z2685 120)⟩,⟨⟨(R Z894 u66 66),Z4068,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1505,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u120 Z2836 120)⟩⟩,⟨⟨⟨Z459,Z3257,Z459,Z459⟩,⟨(R u6 Z1071 6),Z4166,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1627,Z2395⟩,⟨⟨(R Z602 u5 5),Z3425,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1274,Z1800,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R Z760 u8 8),Z4015,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1414,(R u70 Z1950 70),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z929,Z4087,Z929,Z929⟩,Z1531,Z2267,(R u120 Z2888 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R u120 Z2910 120),(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z978,Z4111,Z978,Z978⟩,Z1555,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z507,Z3294,Z507,Z507⟩,(R u7 Z1120 7),(R u65 Z1673 65),Z2425⟩,⟨⟨(R u6 Z648 6),Z3545,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1346 u59 59) u155 155),Z1847,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u1 Z802 1),(R (R Z4037 u42 42) u106 106),(R u1 Z802 1),(R u1 Z802 1)⟩,(R (R Z1454 u61 61) u157 157),(R u71 Z2003 71),(R Z2777 u56 56)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u122 Z3094 122),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1002,Z4129,Z1002,Z1002⟩,Z1578,Z2343⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3317,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R u71 Z1156 71),(R (R Z1745 u66 66) u106 106),Z2470⟩,⟨⟨(R u7 Z688 7),Z3641,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1381,Z1884,Z2667⟩,⟨⟨(R Z866 u2 2),Z4055,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1487,(R Z2059 u72 72),Z2817⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3219,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1048,Z4148,Z1048,Z1048⟩,(R Z1613 u160 160),Z2382⟩,⟨⟨Z574,Z3380,Z574,Z574⟩,(R Z1210 u72 72),Z1778,(R u57 Z2496 57)⟩,⟨⟨(R u71 Z727 71),Z3756,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1402,(R u6 Z1921 6),(R u120 Z2691 120)⟩,⟨⟨Z898,Z4072,Z898,Z898⟩,Z1511,(R (R Z2217 u105 105) u123 123),(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u106 106),(R Z3261 u125 125),(R (R Z473 u66 66) u106 106),(R (R Z473 u66 66) u106 106)⟩,(R u6 Z1077 6),Z1633,Z2401⟩,⟨⟨Z612,Z3445,Z612,Z612⟩,(R (R Z1293 u58 58) u154 154),(R (R Z1825 u44 44) u164 164),Z2583⟩,⟨⟨Z769,Z4019,Z769,Z769⟩,Z1419,(R u7 Z1965 7),Z2736⟩,⟨⟨Z937,(R (R Z4091 u42 42) u106 106),Z937,Z937⟩,Z1535,(R Z2271 u106 106),(R u120 Z2892 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u57 Z2928 57),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z983,(R (R Z4115 u42 42) u106 106),Z983,Z983⟩,Z1563,Z2317⟩,⟨⟨Z516,(R u120 Z3298 120),Z516,Z516⟩,(R u7 Z1127 7),Z1696,Z2433⟩,⟨⟨(R u70 Z661 70),Z3581,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1365,Z1851,(R Z2645 u123 123)⟩,⟨⟨(R u65 Z821 65),Z4041,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1468,Z2013,(R u120 Z2783 120)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R (R Z3179 u58 58) u61 61) u190 190),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1022,Z4133,Z1022,Z1022⟩,Z1583,(R Z2354 u42 42)⟩,⟨⟨Z557,Z3321,Z557,Z557⟩,Z1174,Z1751,Z2474⟩,⟨⟨(R u7 Z697 7),Z3663,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1385,Z1892,Z2677⟩,⟨⟨Z875,Z4060,Z875,Z875⟩,Z1492,(R u57 Z2081 57),Z2821⟩⟩,⟨⟨⟨Z421,(R (R (R Z3232 u59 59) u61 61) u191 191),Z421,Z421⟩,⟨(R Z1055 u69 69),Z4153,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1617,Z2386⟩,⟨⟨Z578,Z3386,Z578,Z578⟩,(R u57 Z1226 57),Z1786,(R u57 Z2503 57)⟩,⟨⟨Z735,Z3816,Z735,Z735⟩,Z1406,(R u70 Z1935 70),Z2700⟩,⟨⟨Z907,Z4077,Z907,Z907⟩,Z1517,(R (R Z2222 u105 105) u123 123),Z2845⟩⟩,⟨⟨⟨Z480,Z3265,Z480,Z480⟩,(R u70 Z1093 70),Z1637,Z2411⟩,⟨⟨Z619,Z3472,Z619,Z619⟩,Z1312,Z1830,(R Z2590 u113 113)⟩,⟨⟨Z777,Z4024,Z777,Z777⟩,Z1423,(R u7 Z1974 7),(R Z2750 u125 125)⟩,⟨⟨(R Z947 u67 67),Z4095,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1539,Z2276,(R u120 Z2896 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u120 Z2902 120),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z952,Z4101,Z952,Z952⟩,Z1545,Z2283⟩,⟨⟨(R Z495 u3 3),Z3274,(R Z495 u3 3),(R Z495 u3 3)⟩,(R u70 Z1102 70),(R u1 Z1647 1),Z2416⟩,⟨⟨(R Z632 u69 69),Z3500,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1328,Z1837,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R Z787 u72 72),Z4030,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1430,(R u71 Z1991 71),Z2759⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u122 (R u121 Z2977 121) 122),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z993,(R (R Z4121 u42 42) u106 106),Z993,Z993⟩,Z1569,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z527,(R u120 Z3305 120),Z527,Z527⟩,(R u71 Z1144 71),Z1722,(R (R Z2456 u44 44) u176 176)⟩,⟨⟨(R u70 Z673 70),Z3608,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1374 u89 89) u123 123),(R Z1874 u5 5),Z2651⟩,⟨⟨Z847,Z4047,Z847,Z847⟩,(R (R Z1480 u89 89) u125 125),(R u120 Z2040 120),(R u120 Z2790 120)⟩⟩,⟨⟨⟨(R u1 Z377 1),(R u122 Z3196 122),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1034,Z4140,Z1034,Z1034⟩,Z1590,Z2365⟩,⟨⟨Z563,Z3351,Z563,Z563⟩,Z1194,(R Z1768 u3 3),Z2483⟩,⟨⟨(R u7 Z706 7),Z3696,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1390,(R Z1904 u69 69),Z2682⟩,⟨⟨Z884,Z4065,Z884,Z884⟩,Z1499,Z2183,(R u120 Z2833 120)⟩⟩,⟨⟨⟨Z448,Z3245,Z448,Z448⟩,⟨(R u6 Z1065 6),Z4160,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1624,Z2392⟩,⟨⟨Z596,Z3415,Z596,Z596⟩,(R u57 Z1235 57),(R Z1797 u67 67),Z2560⟩,⟨⟨Z751,Z3854,Z751,Z751⟩,Z1411,(R u70 Z1946 70),Z2707⟩,⟨⟨Z925,Z4083,Z925,Z925⟩,Z1528,Z2258,Z2858⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u120 Z2907 120),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R Z975 u148 148),Z4107,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1550,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z503,Z3283,Z503,Z503⟩,(R u7 Z1113 7),(R u1 Z1656 1),Z2421⟩,⟨⟨(R u6 Z641 6),Z3519,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1339,Z1842,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z792,Z4034,Z792,Z792⟩,(R (R Z1450 u61 61) u157 157),(R u71 Z1999 71),Z2770⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3052,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z999,Z4125,Z999,Z999⟩,Z1573,Z2333⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3309,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R u71 Z1152 71),(R Z1742 u66 66),Z2463⟩,⟨⟨(R u70 Z679 70),Z3632,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1378,Z1880,Z2661⟩,⟨⟨Z858,Z4051,Z858,Z858⟩,Z1484,(R u120 Z2049 120),(R u120 Z2794 120)⟩⟩,⟨⟨⟨(R u1 Z385 1),(R u122 Z3203 122),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1041,Z4145,Z1041,Z1041⟩,(R Z1609 u160 160),(R Z2378 u106 106)⟩,⟨⟨Z569,Z3375,Z569,Z569⟩,(R u120 Z1202 120),Z1774,Z2487⟩,⟨⟨(R u71 Z721 71),Z3746,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1394,(R u6 Z1915 6),(R u120 Z2686 120)⟩,⟨⟨(R Z895 u66 66),Z4069,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1508,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u120 Z2837 120)⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u106 106),(R (R Z3258 u123 123) u125 125),(R (R Z469 u66 66) u106 106),(R (R Z469 u66 66) u106 106)⟩,⟨(R u6 Z1073 6),Z4167,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1628,Z2396⟩,⟨⟨Z607,Z3427,Z607,Z607⟩,Z1286,(R (R Z1820 u44 44) u164 164),(R u122 Z2578 122)⟩,⟨⟨(R Z761 u8 8),Z4016,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1415,(R u70 Z1951 70),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨Z931,Z4088,Z931,Z931⟩,Z1532,Z2268,(R u120 Z2889 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R u120 Z2911 120),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z979,Z4112,Z979,Z979⟩,Z1558,Z2304⟩,⟨⟨Z510,(R u120 Z3295 120),Z510,Z510⟩,(R u7 Z1122 7),(R u65 Z1679 65),Z2427⟩,⟨⟨(R u6 Z650 6),Z3547,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1347 u59 59) u155 155),Z1848,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u1 Z804 1),Z4038,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1456,(R u71 Z2004 71),(R u120 Z2780 120)⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z3103 u123 123),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1003,Z4130,Z1003,Z1003⟩,Z1579,Z2345⟩,⟨⟨Z554,Z3318,Z554,Z554⟩,Z1158,Z1746,Z2471⟩,⟨⟨(R u7 Z691 7),Z3642,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1382,Z1886,(R Z2670 u56 56)⟩,⟨⟨(R Z868 u2 2),Z4056,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1488,(R u57 Z2076 57),Z2818⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3220,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1051 u69 69),Z4150,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1614,Z2383⟩,⟨⟨Z575,Z3382,Z575,Z575⟩,(R u57 Z1220 57),Z1780,(R u57 Z2497 57)⟩,⟨⟨(R u71 Z729 71),Z3757,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1403,(R u6 Z1923 6),(R u120 Z2692 120)⟩,⟨⟨Z902,Z4074,Z902,Z902⟩,Z1512,(R (R Z2219 u105 105) u123 123),(R u120 Z2841 120)⟩⟩,⟨⟨⟨Z474,(R Z3262 u123 123),Z474,Z474⟩,(R u70 Z1086 70),Z1634,Z2404⟩,⟨⟨Z613,Z3446,Z613,Z613⟩,(R (R Z1294 u58 58) u154 154),Z1826,(R u122 Z2584 122)⟩,⟨⟨Z771,(R (R Z4021 u42 42) u106 106),Z771,Z771⟩,Z1420,(R u7 Z1967 7),Z2742⟩,⟨⟨Z939,Z4092,Z939,Z939⟩,Z1536,(R Z2272 u106 106),(R u120 Z2893 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z986,(R (R Z4116 u42 42) u106 106),Z986,Z986⟩,Z1564,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z519,(R u120 Z3299 120),Z519,Z519⟩,(R u7 Z1129 7),Z1705,Z2434⟩,⟨⟨(R u70 Z664 70),Z3582,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1370 u89 89) u123 123),Z1852,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u65 Z824 65),Z4042,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R Z1476 u89 89) u125 125),Z2022,Z2785⟩⟩,⟨⟨⟨Z368,(R (R (R Z3180 u58 58) u61 61) u190 190),Z368,Z368⟩,⟨(R Z1025 u5 5),Z4134,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1584,Z2357⟩,⟨⟨Z558,Z3323,Z558,Z558⟩,(R (R Z1186 u8 8) u56 56),Z1752,Z2475⟩,⟨⟨(R u7 Z700 7),Z3670,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1386,Z1895,(R u120 Z2678 120)⟩,⟨⟨Z876,Z4061,Z876,Z876⟩,Z1493,(R u57 Z2083 57),Z2823⟩⟩,⟨⟨⟨Z424,(R (R (R Z3233 u59 59) u61 61) u191 191),Z424,Z424⟩,⟨(R Z1056 u69 69),Z4155,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1618,Z2387⟩,⟨⟨Z579,Z3388,Z579,Z579⟩,(R u57 Z1229 57),Z1789,(R u57 Z2505 57)⟩,⟨⟨Z739,Z3817,Z739,Z739⟩,Z1407,(R u70 Z1938 70),Z2701⟩,⟨⟨Z913,Z4078,Z913,Z913⟩,Z1518,Z2254,Z2846⟩⟩,⟨⟨⟨Z481,Z3267,Z481,Z481⟩,(R u70 Z1095 70),Z1638,Z2412⟩,⟨⟨Z622,Z3473,Z622,Z622⟩,(R u122 Z1314 122),Z1832,Z2594⟩,⟨⟨Z778,Z4025,Z778,Z778⟩,Z1424,(R u7 Z1976 7),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R Z948 u67 67),Z4096,(R Z948 u67 67),(R Z948 u67 67)⟩,Z1540,Z2277,(R u120 Z2897 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438425 ok2438425)
