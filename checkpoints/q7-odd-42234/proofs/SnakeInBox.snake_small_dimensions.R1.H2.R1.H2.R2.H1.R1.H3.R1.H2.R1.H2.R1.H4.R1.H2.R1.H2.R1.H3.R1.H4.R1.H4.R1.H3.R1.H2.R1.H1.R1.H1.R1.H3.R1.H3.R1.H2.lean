import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2398879 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3482023) (lf 155655) (lf 155655)) (node (lf 89462576903014139050622984) (lf 125355600674856) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 140200551833775) (lf 139652943691934)) (node (node (lf 1319057) (lf 3440955) (lf 1319057) (lf 1319057)) (node (lf 1433647) (lf 14227783764) (lf 1433647) (lf 1433647)) (lf 98530627489893313900199942) (lf 136904835916005)) (node (node (lf 50031738740763) (lf 3285391) (lf 50031738740763) (lf 50031738740763)) (lf 12148056213) (lf 1695823) (lf 132507057823917)) (node (node (lf 106113677893785) (lf 12214255623) (lf 106113677893785) (lf 106113677893785)) (lf 855787295844155546) (lf 712777) (lf 679987))) (node (node (node (lf 73733) (lf 3326223) (lf 73733) (lf 73733)) (node (lf 6789194545579406164104) (lf 128654940913716) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691323553) (lf 7181459491)) (node (node (lf 1220629) (lf 3342661) (lf 1220629) (lf 1220629)) (node (lf 12819226795) (lf 17046683734) (lf 12819226795) (lf 12819226795)) (lf 128106595147913) (lf 136904835670185)) (node (node (lf 1286173) (lf 3473785) (lf 1286173) (lf 1286173)) (lf 31339772813353) (lf 14966972619) (lf 69826438324303)) (node (node (lf 29139809902627) (lf 16107044871) (lf 29139809902627) (lf 29139809902627)) (lf 68723570810909) (lf 12765570287955625001034) (lf 2039993))) (node (node (node (lf 79791760533807327459983364) (lf 3227941) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 102815948431523) (lf 138550679928886) (lf 102815948431523) (lf 102815948431523)) (lf 5570650179) (lf 61029942616103)) (node (node (lf 7822230220957683957892) (lf 3408215) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106114751783085) (lf 136354877866086) (lf 106114751783085) (lf 106114751783085)) (lf 12175328513094859710530) (lf 131407546245323)) (node (node (lf 12684861589) (lf 3473791) (lf 12684861589) (lf 12684861589)) (lf 66524279021593) (lf 5839167571) (lf 131407411994799)) (node (node (lf 8412526037914533249156) (lf 14228267092) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1564735) (lf 8389369947) (lf 1720444884026638398))) (node (node (node (lf 647185) (lf 3178801) (lf 647185) (lf 647185)) (node (lf 4094042157) (lf 125357211287616) (lf 4094042157) (lf 4094042157)) (lf 112713432342723) (lf 57731273498697)) (node (node (lf 3825410069) (lf 3457381) (lf 3825410069) (lf 3825410069)) (lf 3959840803) (lf 5436448837) (lf 68727060930661)) (node (node (lf 10805829783) (lf 14630469637) (lf 10805829783) (lf 10805829783)) (lf 136901614182553) (lf 5704818709) (lf 13577312605488510992432)) (node (node (lf 127005338443943) (lf 10201251864) (lf 127005338443943) (lf 127005338443943)) (lf 96114251527134608856825886) (lf 1135028616763637916) (lf 139654890193136)))) (node (node (node (node (lf 548883) (lf 3227913) (lf 548883) (lf 548883)) (node (lf 97318121824421) (lf 136350717116456) (lf 97318121824421) (lf 97318121824421)) (lf 9371810785588483047582) (lf 778273)) (node (node (lf 1543675923) (lf 3277119) (lf 1543675923) (lf 1543675923)) (node (lf 7449485359) (lf 128657088397396) (lf 7449485359) (lf 7449485359)) (lf 127007083520195) (lf 132506789404873)) (node (node (lf 87421711769747) (lf 3441009) (lf 87421711769747) (lf 87421711769747)) (lf 11437260579666835947558) (lf 7449747535) (lf 9298240007367613317292)) (node (node (lf 1335331) (lf 12886007872) (lf 1335331) (lf 1335331)) (lf 35738222026805) (lf 696393) (lf 2040021))) (node (node (node (lf 1122437) (lf 3227925) (lf 1122437) (lf 1122437)) (node (lf 8560118009301034123400) (lf 139650057355316) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 12953559201) (lf 59930162520101)) (node (node (lf 29139004497941) (lf 3162443) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040583343) (lf 131956025983066) (lf 16040583343) (lf 16040583343)) (lf 1044949476249747652) (lf 9150666052578913616040)) (node (node (lf 6241361947) (lf 3219847) (lf 6241361947) (lf 6241361947)) (lf 35737953558553) (lf 16040845519) (lf 110620845065368920025317422)) (node (node (lf 29140078370853) (lf 16912449543) (lf 29140078370853) (lf 29140078370853)) (lf 106115557187757) (lf 122610379350219) (lf 208915598770236))) (node (node (node (lf 7379454313395251101828) (lf 3227943) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 129204361715875) (lf 12482953274) (lf 129204361715875) (lf 129204361715875)) (lf 13624729795) (lf 13208364209916567142438)) (node (node (lf 47832447049751) (lf 3391835) (lf 47832447049751) (lf 47832447049751)) (node (lf 106114751766697) (lf 136355146301546) (lf 106114751766697) (lf 106114751766697)) (lf 129206375243971) (lf 130857723322538)) (node (node (lf 1302559) (lf 11275378728) (lf 1302559) (lf 1302559)) (lf 101717107974297) (lf 6107619411) (lf 140203773452463)) (node (node (lf 56627600613411) (lf 15435874321) (lf 56627600613411) (lf 56627600613411)) (lf 35738356211743) (lf 6241820749) (lf 140203773386943))) (node (node (node (lf 1302663) (lf 3195187) (lf 1302663) (lf 1302663)) (node (lf 7315365933) (lf 136352327729216) (lf 7315365933) (lf 7315365933)) (lf 117111747322053) (lf 66527500754985)) (node (node (lf 101715631349911) (lf 3424615) (lf 101715631349911) (lf 101715631349911)) (lf 33538930286643) (lf 100344827939109294114947140) (lf 68727060930605)) (node (node (lf 12819095707) (lf 15436128358) (lf 12819095707) (lf 12819095707)) (lf 1531963) (lf 121510330671253) (lf 16175194349)) (node (node (lf 127005875298467) (lf 131951596797976) (lf 127005875298467) (lf 127005875298467)) (lf 106115691405471) (lf 8523604059) (lf 139654621692096)))) (node (node (node (node (lf 1597573) (lf 3260685) (lf 1597573) (lf 1597573)) (node (lf 97318121824393) (lf 102266661453876) (lf 97318121824393) (lf 97318121824393)) (lf 35738356228145) (lf 6913040483)) (node (node (lf 1812127763) (lf 3408193) (lf 1812127763) (lf 1812127763)) (node (lf 4228243495) (lf 139652204838996) (lf 4228243495) (lf 4228243495)) (lf 1035941177349128326) (lf 128108608430249)) (node (node (lf 120407060603027) (lf 3391859) (lf 120407060603027) (lf 120407060603027)) (lf 105015642742935) (lf 7449731143) (lf 69826572574823)) (node (node (lf 2886000675) (lf 704519) (lf 2886000675) (lf 2886000675)) (lf 68723570860085) (lf 598041) (lf 2072757))) (node (node (node (lf 73735) (lf 3162395) (lf 73735) (lf 73735)) (node (lf 58827831894059) (lf 116560447045686) (lf 58827831894059) (lf 58827831894059)) (lf 1597507) (lf 13134568226422340206628)) (node (node (lf 86321931657363) (lf 3342667) (lf 86321931657363) (lf 86321931657363)) (node (lf 35737416605737) (lf 126459138850916) (lf 35737416605737) (lf 35737416605737)) (lf 1044949476249747592) (lf 61030076801099)) (node (node (lf 6241361941) (lf 3441021) (lf 6241361941) (lf 6241361941)) (lf 35737953542185) (lf 7583965263) (lf 132507192090799)) (node (node (lf 88253503491431971867082756) (lf 11274616849) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 103916399665309) (lf 122060556427466) (lf 1711436585126035516))) (node (node (node (lf 9887797121271134814212) (lf 3457321) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1053937981860438178) (lf 131953878499386) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 55530505150531) (lf 130857454854342)) (node (node (lf 100615985504407) (lf 3408225) (lf 100615985504407) (lf 100615985504407)) (node (lf 8855234388183685070992) (lf 138554572243056) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 129207314800843) (lf 1941613)) (node (node (lf 6375612447) (lf 12483338298) (lf 6375612447) (lf 6375612447)) (lf 136902151184567) (lf 6107586579) (lf 9372026984762365821102)) (node (node (lf 56628540203047) (lf 16912449553) (lf 56628540203047) (lf 56628540203047)) (lf 34638576148527) (lf 8389369885) (lf 17114833089))) (node (node (node (lf 1695903) (lf 3473717) (lf 1695903) (lf 1695903)) (node (lf 15906218155) (lf 13422477384) (lf 15906218155) (lf 15906218155)) (lf 8412634141899923931268) (lf 66527500738633)) (node (node (lf 828746454143238280) (lf 3391851) (lf 828746454143238280) (lf 828746454143238280)) (lf 33538930286629) (lf 15906480331) (lf 110016824881924623630434348)) (node (node (lf 14966841503) (lf 16643981317) (lf 14966841503) (lf 14966841503)) (lf 11584834534455804051498) (lf 6376054855) (lf 16175177937)) (node (node (lf 8486322021408760414342) (lf 98967321215016) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 140200686117047) (lf 8523603999) (lf 3195139)))) (node (node (node (node (lf 1335443) (lf 3211535) (lf 1335443) (lf 1335443)) (node (lf 128104447402121) (lf 12080300084) (lf 128104447402121) (lf 128104447402121)) (lf 11806208974138999439392) (lf 7181492323)) (node (node (lf 10134659219) (lf 3178821) (lf 10134659219) (lf 10134659219)) (node (lf 11879702695) (lf 15704342614) (lf 11879702695) (lf 11879702695)) (lf 128106595147973) (lf 128108474212521)) (node (node (lf 120409073901723) (lf 3375481) (lf 120409073901723) (lf 120409073901723)) (lf 855785096552431766) (lf 14027448519) (lf 69826572574767)) (node (node (lf 11476967587) (lf 15435874311) (lf 11476967587) (lf 11476967587)) (lf 35738221977629) (lf 52233044189259) (lf 1135043460841767092))) (node (node (node (lf 1122439) (lf 3211553) (lf 1122439) (lf 1122439)) (node (lf 10994736881380318609451) (lf 126456051843126) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 6644342851) (lf 15638241477)) (node (node (lf 99516339658901) (lf 3211601) (lf 99516339658901) (lf 99516339658901)) (node (lf 91880723694654925561987088) (lf 138553766936676) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 58829040083011) (lf 13355938164705535475754)) (node (node (lf 12684861595) (lf 3359103) (lf 12684861595) (lf 12684861595)) (lf 66524279119913) (lf 114912858317001) (lf 140203907735759)) (node (node (lf 99517413499043) (lf 12215001142) (lf 99517413499043) (lf 99517413499043)) (lf 106115557138589) (lf 120960977551514) (lf 210015244632158))) (node (node (node (lf 1417373) (lf 3244331) (lf 1417373) (lf 1417373)) (node (lf 3288703019) (lf 109964048269376) (lf 3288703019) (lf 3288703019)) (lf 55531042086981) (lf 130857387475110)) (node (node (lf 819742003801809030) (lf 3309923) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 3959857203) (lf 139654889193596) (lf 3959857203) (lf 3959857203)) (lf 1679437) (lf 59930565189709)) (node (node (lf 4228112407) (lf 14227767301) (lf 4228112407) (lf 4228112407)) (lf 106115288703145) (lf 5704933397) (lf 62129856946257)) (node (node (lf 96218610196643) (lf 100065759117336) (lf 96218610196643) (lf 96218610196643)) (lf 69823216705567) (lf 139103053766869) (lf 16980582641))) (node (node (node (lf 270353) (lf 3424567) (lf 270353) (lf 270353)) (node (lf 12684992677) (lf 131954818023496) (lf 12684992677) (lf 12684992677)) (lf 1630279) (lf 66528037642281)) (node (node (lf 32437673631771) (lf 3178861) (lf 32437673631771) (lf 32437673631771)) (lf 11363446580124630417428) (lf 14832738501) (lf 130307900350669)) (node (node (lf 4362346521) (lf 17046741118) (lf 4362346521) (lf 4362346521)) (lf 103916399583387) (lf 712789) (lf 16174948529)) (node (node (lf 26940786663461) (lf 109962437656616) (lf 26940786663461) (lf 26940786663461)) (lf 105015911309471) (lf 69825364418591) (lf 3293443))))) (node (node (node (node (node (lf 286727) (lf 3547567) (lf 286727) (lf 286727)) (node (lf 89464347826477860678582308) (lf 126455112319016) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 140200551833759) (lf 778333)) (node (node (lf 1450129) (lf 3522875) (lf 1450129) (lf 1450129)) (node (lf 3288719403) (lf 119860995244116) (lf 3288719403) (lf 3288719403)) (lf 98531217785703672605851654) (lf 128108608659657)) (node (node (lf 50031738707987) (lf 3309935) (lf 50031738707987) (lf 50031738707987)) (lf 846777897163456660) (lf 5436465227) (lf 9298240007368016167116)) (node (node (lf 725166411895472272) (lf 12214919222) (lf 725166411895472272) (lf 725166411895472272)) (lf 103366643761306) (lf 991319) (lf 203416228479026))) (node (node (node (lf 172037) (lf 3391763) (lf 172037) (lf 172037)) (node (lf 8560118009301034123428) (lf 131953475846196) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 12953575585) (lf 106993846205060452603936802)) (node (node (lf 29138736029715) (lf 3211591) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040452267) (lf 125358956118106) (lf 16040452267) (lf 16040452267)) (lf 128107132035269) (lf 9150666052579048063176)) (node (node (lf 2214830107) (lf 3506553) (lf 2214830107) (lf 2214830107)) (lf 31339772813337) (lf 16040714443) (lf 69826438324271)) (node (node (lf 55528088969251) (lf 16107233392) (lf 55528088969251) (lf 55528088969251)) (lf 95507501207548606221221916) (lf 12765570287955625000986) (lf 2072701))) (node (node (node (lf 110512261243017) (lf 3309861) (lf 110512261243017) (lf 110512261243017)) (node (lf 129204227498147) (lf 139650191573046) (lf 129204227498147) (lf 129204227498147)) (lf 6644392003) (lf 13208364209916567371846)) (node (node (lf 1237015) (lf 3424599) (lf 1237015) (lf 1237015)) (node (lf 132503030849709) (lf 138553901154406) (lf 132503030849709) (lf 132503030849709)) (lf 120410416455883) (lf 130307900137643)) (node (node (lf 14832345237) (lf 3506559) (lf 14832345237) (lf 14832345237)) (lf 94300641436780481776779288) (lf 6107603027) (lf 140203773485263)) (node (node (lf 8412526040113556504708) (lf 704529) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 35738356244535) (lf 6241869853) (lf 17114718431))) (node (node (node (lf 253959) (lf 3211569) (lf 253959) (lf 253959)) (node (lf 7315267629) (lf 126456722931776) (lf 7315267629) (lf 7315267629)) (lf 117111478853827) (lf 57731273498665)) (node (node (lf 88520954929301) (lf 3539301) (lf 88520954929301) (lf 88520954929301)) (lf 3959840787) (lf 6241755205) (lf 62129722662989)) (node (node (lf 12819112095) (lf 15301640197) (lf 12819112095) (lf 12819112095)) (lf 9150449853405433594024) (lf 51132995510293) (lf 13577312605488510795824)) (node (node (lf 127005875314855) (lf 125354526933016) (lf 127005875314855) (lf 127005875314855)) (lf 96114251522628260181950494) (lf 1135028616360984732) (lf 1144052860462170304)))) (node (node (node (node (lf 9518817198302440767492) (lf 3178765) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 101716168335525) (lf 138549740404776) (lf 101716168335525) (lf 101716168335525)) (lf 9371806279240076607646) (lf 761937)) (node (node (lf 1812111379) (lf 3309887) (lf 1812111379) (lf 1812111379)) (node (lf 3154468903) (lf 131955623329876) (lf 3154468903) (lf 3154468903)) (lf 127007486189767) (lf 132506789404841)) (node (node (lf 102815008792731) (lf 3457393) (lf 102815008792731) (lf 102815008792731)) (lf 11437260579666835947542) (lf 5302214727) (lf 1957999)) (node (node (lf 2617548835) (lf 13422878792) (lf 2617548835) (lf 2617548835)) (lf 68723839311931) (lf 991317) (lf 2039989))) (node (node (node (lf 1220741) (lf 3277077) (lf 1220741) (lf 1220741)) (node (lf 8560118009301034107016) (lf 102266795671606) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 12953526449) (lf 59930430971941)) (node (node (lf 46732801155093) (lf 3195211) (lf 46732801155093) (lf 46732801155093)) (node (lf 8781505959783715651750) (lf 136354072559706) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 936859236700815496) (lf 1925227)) (node (node (lf 2214830101) (lf 3375485) (lf 2214830101) (lf 2214830101)) (lf 66524816023607) (lf 8781650092566125297862) (lf 132507192090855)) (node (node (lf 55528357437477) (lf 16912539772) (lf 55528357437477) (lf 55528357437477)) (lf 106115557187741) (lf 122610379350171) (lf 208915598639164))) (node (node (node (lf 368669) (lf 3309863) (lf 368669) (lf 368669)) (node (lf 129205167055019) (lf 125356808634426) (lf 129205167055019) (lf 129205167055019)) (lf 111063963566275) (lf 131407277777063)) (node (node (lf 84023517438318590189256710) (lf 3490139) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 132504104607917) (lf 138554169589866) (lf 132504104607917) (lf 132504104607917)) (lf 129207314784459) (lf 1071986469458493610)) (node (node (lf 2214846491) (lf 12080685108) (lf 2214846491) (lf 2214846491)) (lf 136901614297269) (lf 5839151171) (lf 9372026984762366017742)) (node (node (lf 56628003282983) (lf 15704342545) (lf 56628003282983) (lf 56628003282983)) (lf 69823350956087) (lf 8389369941) (lf 140203706269886))) (node (node (node (lf 1433735) (lf 3375413) (lf 1433735) (lf 1433735)) (node (lf 11879686315) (lf 138551351017536) (lf 11879686315) (lf 11879686315)) (lf 125907840344261) (lf 66528037642341)) (node (node (lf 6789122479188201341064) (lf 3457383) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 31339638579237) (lf 14027432139) (lf 68726792429645)) (node (node (lf 14966579355) (lf 15704342533) (lf 14966579355) (lf 14966579355)) (lf 34638710399027) (lf 14832803989) (lf 16175194345)) (node (node (lf 127005875364007) (lf 136349643374616) (lf 127005875364007) (lf 127005875364007)) (lf 140200686117051) (lf 6376087583) (lf 138555110064320)))) (node (node (node (node (lf 1204359) (lf 3293453) (lf 1204359) (lf 1204359)) (node (lf 128104984289447) (lf 105565196386356) (lf 128104984289447) (lf 128104984289447)) (lf 35738356228129) (lf 7181475939)) (node (node (lf 3422773267) (lf 3440961) (lf 3422773267) (lf 3422773267)) (node (lf 7449468967) (lf 14630469718) (lf 7449468967) (lf 7449468967)) (lf 1646665) (lf 136905372803301)) (node (node (lf 120409073885339) (lf 3424627) (lf 120409073885339) (lf 120409073885339)) (lf 104465954168998) (lf 7449862223) (lf 62129856897103)) (node (node (lf 6644129827) (lf 1106006) (lf 6644129827) (lf 6644129827)) (lf 68723570860077) (lf 991257) (lf 1876181))) (node (node (node (lf 188423) (lf 3195163) (lf 188423) (lf 188423)) (node (lf 58827831861283) (lf 12214517814) (lf 58827831861283) (lf 58827831861283)) (lf 4765294659) (lf 13134550210374361710628)) (node (node (lf 99516071190675) (lf 3457357) (lf 99516071190675) (lf 99516071190675)) (node (lf 62125695672361) (lf 128658162139236) (lf 62125695672361) (lf 62125695672361)) (lf 1044949476249731208) (lf 61030076801067)) (node (node (lf 6241624093) (lf 3473789) (lf 6241624093) (lf 6241624093)) (lf 35737953542169) (lf 7583965261) (lf 140203907735783)) (node (node (lf 88255274378863047984037892) (lf 12080021521) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139100906021037) (lf 999920078253801626) (lf 2072797))) (node (node (node (lf 1286289) (lf 3522857) (lf 1286289) (lf 1286289)) (node (lf 1053944579064430763) (lf 136351925076026) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 55531042021443) (lf 130857454854310)) (node (node (lf 100615985488019) (lf 3440993) (lf 100615985488019) (lf 100615985488019)) (node (lf 8855301943827497320592) (lf 139654083887216) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 129207314768067) (lf 62129722712165)) (node (node (lf 2080595991) (lf 12885991488) (lf 2080595991) (lf 2080595991)) (lf 101717107875993) (lf 102157552558725185994768402) (lf 9372026984762097385646)) (node (node (lf 88858040197222780681601030) (lf 17046683665) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 34638576148511) (lf 68725718556749) (lf 17114800369))) (node (node (node (lf 1695919) (lf 3522869) (lf 1695919) (lf 1695919)) (node (lf 11879686309) (lf 125357748158536) (lf 11879686309) (lf 11879686309)) (lf 8412670170696942895236) (lf 66527500738601)) (node (node (lf 828750302635278472) (lf 3441003) (lf 828750302635278472) (lf 828750302635278472)) (lf 33538930286613) (lf 14027432133) (lf 139104396091627)) (node (node (lf 1318945) (lf 16644087928) (lf 1318945) (lf 1318945)) (lf 11584834534455804051482) (lf 52232641470535) (lf 16175177905)) (node (node (lf 8486322024707362447494) (lf 100066832859176) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 140200686117039) (lf 69825364451415) (lf 3219847)))) (node (node (node (node (lf 1597587) (lf 3244303) (lf 1597587) (lf 1597587)) (node (lf 128104984289445) (lf 119858847760436) (lf 128104984289445) (lf 128104984289445)) (lf 12953575613) (lf 6913024067)) (node (node (lf 10403094675) (lf 3195205) (lf 10403094675) (lf 10403094675)) (node (lf 12819243183) (lf 16107044950) (lf 12819243183) (lf 12819243183)) (lf 110514274869385) (lf 136905372803273)) (node (node (lf 120409073868947) (lf 3408249) (lf 120409073868947) (lf 120409073868947)) (lf 104465886920854) (lf 14966989007) (lf 69826438324327)) (node (node (lf 11476983971) (lf 15436144742) (lf 11476983971) (lf 11476983971)) (lf 68723839311925) (lf 52233044189211) (lf 2039929))) (node (node (node (lf 1237127) (lf 3277089) (lf 1237127) (lf 1237127)) (node (lf 96218878664867) (lf 128655075131446) (lf 96218878664867) (lf 96218878664867)) (lf 5033746499) (lf 128108474179749)) (node (node (lf 117108525703317) (lf 3342673) (lf 117108525703317) (lf 117108525703317)) (node (lf 91882494582086001678942224) (lf 139653278580836) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 58829979639883) (lf 13355938164705535279146)) (node (node (lf 14832345243) (lf 3383707) (lf 14832345243) (lf 14832345243)) (lf 66524279119897) (lf 132505178595529) (lf 140203907735727)) (node (node (lf 99517413531813) (lf 12482723857) (lf 99517413531813) (lf 99517413531813)) (lf 9298023808194401697964) (lf 122060489179290) (lf 210015244632126))) (node (node (node (lf 1679517) (lf 3260715) (lf 1679517) (lf 1679517)) (node (lf 3020251173) (lf 116561118134336) (lf 3020251173) (lf 3020251173)) (lf 97926090784102505085681668) (lf 1908841)) (node (node (lf 819742003734659206) (lf 3375461) (lf 819742003734659206) (lf 819742003734659206)) (lf 3557187619) (lf 5436448843) (lf 59930565189677)) (node (node (lf 6375596055) (lf 14228168788) (lf 6375596055) (lf 6375596055)) (lf 101716973658265) (lf 51132995624981) (lf 62129856913489)) (node (node (lf 100616656707747) (lf 102264782405656) (lf 100616656707747) (lf 100616656707747)) (lf 69823216672815) (lf 121510733455517) (lf 16980582593))) (node (node (node (lf 401425) (lf 3211577) (lf 401425) (lf 401425)) (node (lf 15906218149) (lf 136352864600136) (lf 15906218149) (lf 15906218149)) (lf 56630687899719) (lf 62129453998121)) (node (node (lf 50029859676187) (lf 3195245) (lf 50029859676187) (lf 50029859676187)) (lf 11363464594523139899412) (lf 15906480325) (lf 139104127639757)) (node (node (lf 87045020344130017658339344) (lf 11274616839) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 105015911211163) (lf 5839167561) (lf 8892402629997261095088)) (node (node (lf 31338833174565) (lf 116559507521576) (lf 31338833174565) (lf 31338833174565)) (lf 140200551866551) (lf 140202699612367) (lf 3326211))))) (node (node (node (node (node (lf 548871) (lf 3383707) (lf 548871) (lf 548871)) (node (lf 89464347790445215167578120) (lf 128654135607336) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 7084410014100092207262) (lf 6376104017)) (node (node (lf 1712273) (lf 3178813) (lf 1712273) (lf 1712273)) (node (lf 3288719399) (lf 125358553464916) (lf 3288719399) (lf 3288719399)) (lf 98531217821732469624815622) (lf 128108608659625)) (node (node (lf 10404224882845128286226) (lf 3375473) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1499191) (lf 5436465223) (lf 9298240007368016167084)) (node (node (lf 864779649745649808) (lf 12482723847) (lf 864779649745649808) (lf 864779649745649808)) (lf 104466155389082) (lf 712729) (lf 2072825))) (node (node (node (lf 303109) (lf 3178773) (lf 303109) (lf 303109)) (node (lf 8560081976655523119240) (lf 136351522422836) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 12953559225) (lf 1876069)) (node (node (lf 29139004465171) (lf 3227975) (lf 29139004465171) (lf 29139004465171)) (node (lf 12819226791) (lf 126458467762266) (lf 12819226791) (lf 12819226791)) (lf 114912455598217) (lf 9150666052579048063144)) (node (node (lf 1946378261) (lf 3539321) (lf 1946378261) (lf 1946378261)) (lf 66524279136309) (lf 14966972615) (lf 69826438291535)) (node (node (lf 29140078338083) (lf 16643981319) (lf 29140078338083) (lf 29140078338083)) (lf 95509714830349899919622172) (lf 12765570287955624935450) (lf 68726792364093))) (node (node (node (lf 6198790635083801870468) (lf 3326245) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 129205167038635) (lf 105565599039546) (lf 129205167038635) (lf 129205167038635)) (lf 13356277955) (lf 13208364209916567371814)) (node (node (lf 47832447000599) (lf 3277145) (lf 47832447000599) (lf 47832447000599)) (node (lf 106114751783081) (lf 139653412798566) (lf 106114751783081) (lf 106114751783081)) (lf 129206509478091) (lf 131407411765419)) (node (node (lf 14832607389) (lf 3539327) (lf 14832607389) (lf 14832607389)) (lf 106115288719541) (lf 5704933443) (lf 140203773485231)) (node (node (lf 8412526040113757855876) (lf 1187926) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 35738356244511) (lf 68725718605909) (lf 17114718399))) (node (node (node (lf 385055) (lf 3244337) (lf 385055) (lf 385055)) (node (lf 4094009381) (lf 128655746220096) (lf 4094009381) (lf 4094009381)) (lf 125907571876035) (lf 66528037642343)) (node (node (lf 101715094462613) (lf 3359079) (lf 101715094462613) (lf 101715094462613)) (lf 92484965266054652776169490) (lf 7315497029) (lf 62129722662957)) (node (node (lf 14966595743) (lf 15301910628) (lf 14966595743) (lf 14966595743)) (lf 9150449853405433495704) (lf 12544200348022960848916) (lf 13577312605488242360368)) (node (node (lf 100617059360931) (lf 126454038577176) (lf 100617059360931) (lf 100617059360931)) (lf 106115691405495) (lf 1826911) (lf 139654890193088)))) (node (node (node (node (lf 1204357) (lf 3195149) (lf 1204357) (lf 1204357)) (node (lf 128104447402149) (lf 139649252048936) (lf 128104447402149) (lf 128104447402149)) (lf 1581121) (lf 663585)) (node (node (lf 3422724115) (lf 3350935) (lf 3422724115) (lf 3422724115)) (node (lf 4228243499) (lf 136353669906516) (lf 4228243499) (lf 4228243499)) (lf 127007486173379) (lf 136904835915977)) (node (node (lf 120407194837147) (lf 3482023) (lf 120407194837147) (lf 120407194837147)) (lf 11437233557518980268054) (lf 7449731147) (lf 62129856929895)) (node (node (lf 2885984291) (lf 14227767303) (lf 2885984291) (lf 2885984291)) (lf 33539064504365) (lf 696345) (lf 2072805))) (node (node (node (lf 1351813) (lf 3211543) (lf 1351813) (lf 1351813)) (node (lf 1400875) (lf 105565330604086) (lf 1400875) (lf 1400875)) (lf 12953460897) (lf 59930162274341)) (node (node (lf 46732801187861) (lf 3244363) (lf 46732801187861) (lf 46732801187861)) (node (lf 1450033) (lf 138553095848026) (lf 1450033) (lf 1450033)) (lf 8560226109437932765320) (lf 59930565173323)) (node (node (lf 6241394717) (lf 3391869) (lf 6241394717) (lf 6241394717)) (lf 66524279136297) (lf 1712209) (lf 140203907735787)) (node (node (lf 55528894308389) (lf 17046683655) (lf 55528894308389) (lf 55528894308389)) (lf 139101174472891) (lf 121510733373595) (lf 1711436585126035516))) (node (node (node (lf 630813) (lf 3408169) (lf 630813) (lf 630813)) (node (lf 129205167022243) (lf 126456320278586) (lf 129205167022243) (lf 129205167022243)) (lf 1613893) (lf 128108608413863)) (node (node (lf 87421443301523) (lf 3318163) (lf 87421443301523) (lf 87421443301523)) (node (lf 132504104607913) (lf 139653681234026) (lf 132504104607913) (lf 132504104607913)) (lf 120410416439491) (lf 129758144315562)) (node (node (lf 2214846487) (lf 12214255621) (lf 2214846487) (lf 2214846487)) (lf 106115288719529) (lf 5839151123) (lf 9372026984762366017710)) (node (node (lf 56628540153895) (lf 16643981329) (lf 56628540153895) (lf 56628540153895)) (lf 69823350956079) (lf 6241820701) (lf 17114833145))) (node (node (node (lf 1695879) (lf 3391797) (lf 1695879) (lf 1695879)) (node (lf 11611234469) (lf 139650862661696) (lf 11611234469) (lf 11611234469)) (lf 125908377215173) (lf 62129454227529)) (node (node (lf 720660063086346376) (lf 3178857) (lf 720660063086346376) (lf 720660063086346376)) (lf 33538661834789) (lf 13758980293) (lf 68726792429613)) (node (node (lf 12819095703) (lf 15704563818) (lf 12819095703) (lf 12819095703)) (lf 34638576115755) (lf 14295802005) (lf 16175194321)) (node (node (lf 6715398561535624495238) (lf 138548666662936) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 106115691372719) (lf 8523604055) (lf 3162371)))) (node (node (node (node (lf 1335431) (lf 3326221) (lf 1335431) (lf 1335431)) (node (lf 101716168335497) (lf 109963242962996) (lf 101716168335497) (lf 101716168335497)) (lf 11806208975238779568176) (lf 6778806339)) (node (node (lf 5570256915) (lf 3522881) (lf 5570256915) (lf 5570256915)) (node (lf 7449600047) (lf 15301640278) (lf 7449600047) (lf 7449600047)) (lf 44535120453701) (lf 132506789388489)) (node (node (lf 102815008776339) (lf 3473779) (lf 102815008776339) (lf 102815008776339)) (lf 104465954168982) (lf 100949364644900102929465414) (lf 62129856897071)) (node (node (lf 87650737709102135901454371) (lf 15301640199) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 68723570860061) (lf 12691900401952093700120) (lf 1876149))) (node (node (node (lf 319495) (lf 3244315) (lf 319495) (lf 319495)) (node (lf 10994520702001000833058) (lf 119858981978166) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 5033730115) (lf 13134568224772871192612)) (node (node (lf 117108257235091) (lf 3490127) (lf 117108257235091) (lf 117108257235091)) (node (lf 62126769446957) (lf 131956697071716) (lf 62126769446957) (lf 62126769446957)) (lf 1663051) (lf 58830516477995)) (node (node (lf 10805813403) (lf 3506557) (lf 10805813403) (lf 10805813403)) (lf 66524816023605) (lf 7583965257) (lf 132507192058063)) (node (node (lf 95119098552483) (lf 12080783412) (lf 95119098552483) (lf 95119098552483)) (lf 139100906021021) (lf 122060556427418) (lf 2089087))) (node (node (node (lf 1417361) (lf 3162411) (lf 1417361) (lf 1417361)) (node (lf 1053944579064422562) (lf 138550948364346) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 55530505183301) (lf 1071984270166769830)) (node (node (lf 711652314142883974) (lf 3490145) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 8855301943827497287824) (lf 138555109113976) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 981897982156300482) (lf 68727060930667)) (node (node (lf 4228112411) (lf 13422362629) (lf 4228112411) (lf 4228112411)) (lf 136901614297257) (lf 1744981) (lf 1974385)) (node (node (lf 88859811084653856798556166) (lf 92369177608216) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 69823216705591) (lf 68725718556701) (lf 17114800321))) (node (node (node (lf 927837191354318982) (lf 3359031) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12685025453) (lf 126457259802696) (lf 12685025453) (lf 12685025453)) (lf 8412670172895966150788) (lf 57731139051561)) (node (node (lf 828750302635262088) (lf 3457387) (lf 828750302635262088) (lf 828750302635262088)) (lf 11363464596172608782372) (lf 14832771277) (lf 132507057873101)) (node (node (lf 4362346527) (lf 16912523388) (lf 4362346527) (lf 4362346527)) (lf 11584825526706189451290) (lf 47834326425623) (lf 16175145169)) (node (node (lf 8486322024707295297670) (lf 102265856147496) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 140200686117023) (lf 69825364451359) (lf 3227907)))) (node (node (node (node (lf 1597603) (lf 3260687) (lf 1597603) (lf 1597603)) (node (lf 101716168319113) (lf 125356405981236) (lf 101716168319113) (lf 101716168319113)) (lf 106115691389105) (lf 6913024035)) (node (node (lf 10403111059) (lf 3227973) (lf 10403111059) (lf 10403111059)) (node (lf 16040468655) (lf 16643981398) (lf 16040468655) (lf 16040468655)) (lf 128107132035271) (lf 136905372803241)) (node (node (lf 837756402579759250) (lf 3424633) (lf 837756402579759250) (lf 837756402579759250)) (lf 1515577) (lf 16040730831) (lf 61030076833871)) (node (node (lf 93469629776035) (lf 15704342535) (lf 93469629776035) (lf 93469629776035)) (lf 68723839311917) (lf 51133398278171) (lf 206716307046456))) (node (node (node (lf 1368199) (lf 3391779) (lf 1368199) (lf 1368199)) (node (lf 102816082665643) (lf 131953610063926) (lf 102816082665643) (lf 102816082665643)) (lf 5570617411) (lf 1062977070777794724)) (node (node (lf 117110136316053) (lf 3227987) (lf 117110136316053) (lf 117110136316053)) (node (lf 91882494649641645491191824) (lf 128658296356966) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 58829979607107) (lf 13355929156955920744490)) (node (node (lf 12684894365) (lf 3408255) (lf 12684894365) (lf 12684894365)) (lf 35737953443865) (lf 132505178579145) (lf 140203773485287)) (node (node (lf 125905692598437) (lf 12885426193) (lf 125905692598437) (lf 125905692598437)) (lf 9298023808194401697948) (lf 1810525) (lf 210015244501054))) (node (node (node (lf 1679533) (lf 3309867) (lf 1679533) (lf 1679533)) (node (lf 7315234859) (lf 12885606464) (lf 7315234859) (lf 7315234859)) (lf 97926681079912863791333380) (lf 62129454243941)) (node (node (lf 1253401) (lf 3391845) (lf 1253401) (lf 1253401)) (lf 3557187603) (lf 5167996997) (lf 68726792478797)) (node (node (lf 6375858207) (lf 704517) (lf 6375858207) (lf 6375858207)) (lf 106115288604825) (lf 6241820741) (lf 62129856716849)) (node (node (lf 127004935774371) (lf 105563317338136) (lf 127004935774371) (lf 127004935774371)) (lf 69823216672799) (lf 139103053766861) (lf 16980517057))) (node (node (node (lf 663569) (lf 3359035) (lf 663569) (lf 663569)) (node (lf 15906349229) (lf 138551887888456) (lf 15906349229) (lf 15906349229)) (lf 56630687883331) (lf 108807751456828358694338600)) (node (node (lf 50029725442067) (lf 3309933) (lf 50029725442067) (lf 50029725442067)) (lf 11363464596172608667668) (lf 15906611405) (lf 139104127639725)) (node (node (lf 88521357631641) (lf 11275395112) (lf 88521357631641) (lf 88521357631641)) (lf 104466222637226) (lf 8120885333) (lf 811091)) (node (node (lf 31339370061861) (lf 11274993704) (lf 31339370061861) (lf 31339370061861)) (lf 140200551866543) (lf 140202699612319) (lf 3350935))))) (node (node (node (node (node (lf 286739) (lf 3211529) (lf 286739) (lf 286739)) (node (lf 89464347826477860678565896) (lf 131952670539816) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 9371810785588751483038) (lf 778321)) (node (node (lf 1204243) (lf 3309885) (lf 1204243) (lf 1204243)) (node (lf 4228259887) (lf 126458065109076) (lf 4228259887) (lf 4228259887)) (lf 113812943986883) (lf 136905372803303)) (node (node (lf 10404368998033204142098) (lf 3408241) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 34638441930775) (lf 6376005711) (lf 9298226494919463764140)) (node (node (lf 864779649745617040) (lf 12483354682) (lf 864779649745617040) (lf 864779649745617040)) (lf 1548349) (lf 8120885321) (lf 2040037))) (node (node (node (lf 565253) (lf 3195157) (lf 565253) (lf 565253)) (node (lf 8560118005452542083208) (lf 138550545711156) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 12953559217) (lf 57731139264549)) (node (node (lf 46732801122323) (lf 3342663) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040452263) (lf 128657491050586) (lf 16040452263) (lf 16040452263)) (lf 128106595131529) (lf 9150634525732254580904)) (node (node (lf 4093878299) (lf 3187075) (lf 4093878299) (lf 4093878299)) (lf 35737953558569) (lf 16040714439) (lf 69826438291503)) (node (node (lf 55528894275619) (lf 16644104312) (lf 55528894275619) (lf 55528894275619)) (lf 106115557187765) (lf 12765561280206010400794) (lf 208915598770268))) (node (node (node (lf 7379382255801213173892) (lf 3162407) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 102816082649251) (lf 116560715481146) (lf 102816082649251) (lf 102816082649251)) (lf 13624713411) (lf 13208337187768711561254)) (node (node (lf 47832446984211) (lf 3359067) (lf 47832446984211) (lf 47832446984211)) (node (lf 132503030849705) (lf 131957099724906) (lf 132503030849705) (lf 132503030849705)) (lf 120410282221763) (lf 130857723322570)) (node (node (lf 8117414157133615939732) (lf 11274616837) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 101717107974313) (lf 5704933395) (lf 140203773452495)) (node (node (lf 1368103) (lf 15301640209) (lf 1368103) (lf 1368103)) (lf 69823350956091) (lf 68725718605853) (lf 17114587327))) (node (node (node (lf 9961593105864873607174) (lf 3309873) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 7315234853) (lf 131954281152576) (lf 7315234853) (lf 7315234853)) (lf 125907840311491) (lf 62129454243913)) (node (node (lf 88520954929289) (lf 3408231) (lf 88520954929289) (lf 88520954929289)) (lf 1482805) (lf 7315628109) (lf 68727060930637)) (node (node (lf 10671579287) (lf 15435874309) (lf 10671579287) (lf 10671579287)) (lf 9150449853405299277976) (lf 14832804037) (lf 13577312604388730732592)) (node (node (lf 127005338427555) (lf 128653061865496) (lf 127005338427555) (lf 127005338427555)) (lf 106115691405487) (lf 6376087639) (lf 139654890127552)))) (node (node (node (node (lf 1335429) (lf 3244301) (lf 1335429) (lf 1335429)) (node (lf 101716705222823) (lf 100067638165556) (lf 101716705222823) (lf 101716705222823)) (lf 35738356260913) (lf 1585318752055590944)) (node (node (lf 5570207763) (lf 3375425) (lf 5570207763) (lf 5570207763)) (node (lf 7449468971) (lf 138552693194836) (lf 7449468971) (lf 7449468971)) (lf 927851487757353094) (lf 136904835915945)) (node (node (lf 102814874558611) (lf 3359091) (lf 102814874558611) (lf 102814874558611)) (lf 105015777091735) (lf 6375989319) (lf 69826572574827)) (node (node (lf 6644080675) (lf 14228185172) (lf 6644080675) (lf 6644080675)) (lf 33539064504349) (lf 991305) (lf 2072789))) (node (node (node (lf 1613957) (lf 3227927) (lf 1613957) (lf 1613957)) (node (lf 32438613270563) (lf 109963377180726) (lf 32438613270563) (lf 32438613270563)) (lf 7121298999747529801888) (lf 13134568226422340206660)) (node (node (lf 83418980732527781374738436) (lf 3293515) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 62126769446959) (lf 139652607492186) (lf 62126769446959) (lf 62126769446959)) (lf 1044945627757707400) (lf 59930565173291)) (node (node (lf 4093878293) (lf 3416479) (lf 4093878293) (lf 4093878293)) (lf 66524279136281) (lf 5436465229) (lf 132507192090831)) (node (node (lf 55528894341157) (lf 17046757502) (lf 55528894341157) (lf 55528894341157)) (lf 103916399665325) (lf 122610245001371) (lf 1711436585126035516))) (node (node (node (lf 630829) (lf 3424553) (lf 630829) (lf 630829)) (node (lf 837765199746654370) (lf 128655343566906) (lf 837765199746654370) (lf 837765199746654370)) (lf 55530236715075) (lf 131407143297191)) (node (node (lf 100615582834835) (lf 3375457) (lf 100615582834835) (lf 100615582834835)) (node (lf 7084346957107568115856) (lf 136355548954736) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 129206509461699) (lf 130857655943338)) (node (node (lf 4228128799) (lf 12214902838) (lf 4228128799) (lf 4228128799)) (lf 106115288719513) (lf 6107586627) (lf 8855513644349823500462)) (node (node (lf 56628540137507) (lf 16644186232) (lf 56628540137507) (lf 56628540137507)) (lf 69823350956063) (lf 8389369933) (lf 17114833137))) (node (node (node (lf 1433759) (lf 3424565) (lf 1433759) (lf 1433759)) (node (lf 12684992683) (lf 116561655005256) (lf 12684992683) (lf 12684992683)) (lf 7822338331541218279556) (lf 62129454227497)) (node (node (lf 828750302635278484) (lf 3359083) (lf 828750302635278484) (lf 828750302635278484)) (lf 33538661834773) (lf 14832738507) (lf 110016382146554406048989228)) (node (node (lf 14966579351) (lf 16107217008) (lf 14966579351) (lf 14966579351)) (lf 34638576115739) (lf 120960574849172) (lf 16175177961)) (node (node (lf 8486285992611741450374) (lf 139648178307096) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 106115691372703) (lf 8523604047) (lf 3187075)))) (node (node (node (node (lf 1597575) (lf 3162383) (lf 1597575) (lf 1597575)) (node (lf 128105521160359) (lf 116560312827956) (lf 128105521160359) (lf 128105521160359)) (lf 11806208975238779568160) (lf 6778806307)) (node (node (lf 82814444134824463330082835) (lf 3547567) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11879702699) (lf 15435874390) (lf 11879702699) (lf 11879702699)) (lf 5436416071) (lf 132506789388457)) (node (node (lf 120407194820755) (lf 3252619) (lf 120407194820755) (lf 120407194820755)) (lf 101167352037526) (lf 14027448523) (lf 69826572574799)) (node (node (lf 11208532131) (lf 15301927012) (lf 11208532131) (lf 11208532131)) (lf 35738221977645) (lf 1794139) (lf 1745077))) (node (node (node (lf 581639) (lf 3277083) (lf 581639) (lf 581639)) (node (lf 10994736874783114616866) (lf 125356540198966) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 5570601027) (lf 13134568226422339960868)) (node (node (lf 117108525670547) (lf 3178833) (lf 117108525670547) (lf 117108525670547)) (node (lf 62126769446953) (lf 136354743648356) (lf 62126769446953) (lf 62126769446953)) (lf 50032947060803) (lf 13355938164705535475786)) (node (node (lf 10537361557) (lf 3539325) (lf 10537361557) (lf 10537361557)) (lf 31339638497305) (lf 101553901283135817486237712) (lf 132507192058031)) (node (node (lf 99517145063587) (lf 12214255633) (lf 99517145063587) (lf 99517145063587)) (lf 106115557138605) (lf 999920078253801626) (lf 69826438225983))) (node (node (node (lf 1679505) (lf 3195179) (lf 1679505) (lf 1679505)) (node (lf 1417261) (lf 139650460008506) (lf 1417261) (lf 1417261)) (lf 55531042054213) (lf 127558852591782)) (node (node (lf 819738705199775878) (lf 3514795) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 3691421747) (lf 139654620758136) (lf 3691421747) (lf 3691421747)) (lf 1053955576194228418) (lf 68726792478821)) (node (node (lf 6375596059) (lf 13422862408) (lf 6375596059) (lf 6375596059)) (lf 136901614297241) (lf 5704933445) (lf 62129856946281)) (node (node (lf 88859811120685952352403462) (lf 98966247473176) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 69823216705583) (lf 121510733455565) (lf 17114734785))) (node (node (node (lf 139273) (lf 3408183) (lf 139273) (lf 139273)) (node (lf 15906250925) (lf 128656283091016) (lf 15906250925) (lf 15906250925)) (lf 8412670172896167501956) (lf 66528037642313)) (node (node (lf 1269787) (lf 3539307) (lf 1269787) (lf 1269787)) (lf 11363464596172608782356) (lf 15906513101) (lf 132507057873069)) (node (node (lf 4362346525) (lf 17046683653) (lf 4362346525) (lf 4362346525)) (lf 105016045559963) (lf 12617996332616565440534) (lf 16175145137)) (node (node (lf 1384489) (lf 105564391079976) (lf 1384489) (lf 1384489)) (lf 105015911309487) (lf 69825364418639) (lf 3260675)))) (node (node (node (node (lf 873787397950718084) (lf 3293455) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 128105521160357) (lf 126455917625396) (lf 128105521160357) (lf 128105521160357)) (lf 12953575609) (lf 7181459523)) (node (node (lf 84672462880915) (lf 3293509) (lf 84672462880915) (lf 84672462880915)) (node (lf 11745452199) (lf 16912449622) (lf 11745452199) (lf 11745452199)) (lf 114912455614601) (lf 132506789159081)) (node (node (lf 981871590655615122) (lf 3449251) (lf 981871590655615122) (lf 981871590655615122)) (lf 35737953558581) (lf 13893198023) (lf 61030076833839)) (node (node (lf 1351717) (lf 15704580202) (lf 1351717) (lf 1351717)) (lf 68723570810925) (lf 52232909905995) (lf 2040041))) (node (node (node (lf 1630343) (lf 3178789) (lf 1630343) (lf 1630343)) (node (lf 129204361732267) (lf 136351656640566) (lf 129204361732267) (lf 129204361732267)) (lf 6644359235) (lf 1892455)) (node (node (lf 6641530511650192507012) (lf 3424597) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 97318524526761) (lf 131956831289446) (lf 97318524526761) (lf 97318524526761)) (lf 12175256455500821782594) (lf 13355938164155175485482)) (node (node (lf 14832378013) (lf 3441023) (lf 14832378013) (lf 14832378013)) (lf 66524816023593) (lf 1080978823360118928) (lf 131407411994831)) (node (node (lf 8412490009117514285188) (lf 14227767313) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 9298023808193998979228) (lf 6241869909) (lf 1720444884026638398))) (node (node (node (lf 918828892453732484) (lf 3326251) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3288703013) (lf 119859653066816) (lf 3288703013) (lf 3288703013)) (lf 97926681115941660810297348) (lf 66527500755045)) (node (node (lf 18143619768341) (lf 3424613) (lf 18143619768341) (lf 18143619768341)) (lf 3959873587) (lf 7315497035) (lf 68726792478765)) (node (node (lf 10805829787) (lf 1089622) (lf 10805829787) (lf 10805829787)) (lf 136902151184553) (lf 6241820693) (lf 13577312605488510992464)) (node (node (lf 100617059377319) (lf 116558433779736) (lf 100617059377319) (lf 100617059377319)) (lf 96111964126363120197550110) (lf 139103053766813) (lf 16712081601))) (node (node (node (lf 1187977) (lf 3391803) (lf 1187977) (lf 1187977)) (node (lf 8707709976289488486564) (lf 139651399532616) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 56630687948871) (lf 132506789404901)) (node (node (lf 50031738724379) (lf 3342701) (lf 50031738724379) (lf 50031738724379)) (lf 12685090997) (lf 8707854109071898132676) (lf 132507057823949)) (node (node (lf 106113677910169) (lf 12080701492) (lf 106113677910169) (lf 106113677910169)) (lf 104466222637210) (lf 5839167513) (lf 811059)) (node (node (lf 57728185999397) (lf 119858042454056) (lf 57728185999397) (lf 57728185999397)) (lf 140200551866527) (lf 122610177917086) (lf 3449251))))))
set_option maxRecDepth 524288 in
private def p2398879 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10c631801f00ea121c23284ae98fb1d8463dc7a916432dd44834705870a0df409c8b208e030c741928a17074e10ba37fc7010dfd1c0e381805d0e0931e631886370c2a116a63bc6110e22191263ac7df0faa2a2c5488be3171a1c441e08a8718e7078c1894c71923e23a43224c6f83c62f025f7c66f17dd31b658487bb078e28b2635c1e9063517e61ee85f90f7931a659682f48837109420d831298cf14d438686670daa1d7a632c65f0f3a2d843234c6387de034418a4c61949e0e2c5324c5f864e0b7c1e18308922324443c14b8b807a2e2a62ec2d905ae28aa5b3c1ad16ce301262dc9a700e9316630886131579315e493881696cf2d9c17a4c55888e135a5d8c643176218ba629c7cb18a30fac3f54c219842273a627c2d905e931361fd831a989703cc07a809901b5312616b8b28988f1b5c3d34c458cba18ba45fc91f117d310e48f88de987f0b5c5e6831f187d2ffe308866317fd306e3708b9d18361e9a620c6190e362ff261fc93117ee0c2a61ec01b013a225261dc70b0d9130e604e837e96cb2d943dc4c3797ea1ee261ac1dd0ca530ce4288b770f3930c61e08312985f24344854c2d878e1eea615c6d31853184c318481b9036019a46ac8d711a9309e36a87a6984b006c08d88949847176456f4c1796761ae2029c053182e30862c189c4983f0e1c3d54c1d87221eaa3f7caef0dc21fba60dcb53125530663d581ad126e2dbc17a4c178f12273a60ac75f182724e4608c93b1209303e5db87aa981b2edc3dc4c0b8fde1e72604c70d0c32190a603c2d705e90d961b180bd06c930160d68b5097ff06b4319405397fe014a601c1f90ec12ffe5ff89c098031b443174bff8b161e144e74bfd839a19125fdc3cb17660c245fcc93f17ef247c43c4bf5927e015e48f88e880a7015c02985e297e706b417e4bf188f212aa5f7c2b70ec12fb638787b897d72cbc3184be983d2196244ac4d70b75200e401889497cf135c2dc4be58e36190a5f1c5ed0f711ebe3d78af795ee237a5f0c71b0c892f7e22a862e97bb152c3f64bdb818a0f0c1854bd98dae1ea25ebc6130db211643174bd58c261b4c335862e8fe324a43f84b1f963e019a5e9c2d706152f4636b8b04979f0e2420b4af9866a0b641c482f4923b1a44328480b901601423f7caf912391fb63f787ec979b0e6c3d5490381560bda394c0670e52207c466890297972d9c31847bf878e1efa454c92711510ef622384ed08e90eee1de805907752f26308861315821cac5644bc7869a078c1144bc58e6e2f0e0f3865297830d3418948ef89f211d22efc5df11de27e43378a7291df19ec3368a00900b2a5432e8a968bbf2ad453c8675140d17762ef85dc8b3f1ebc495880511de243c35b859f0f052efe245865096871cdc5a14bbd8d12194a410c87310421e725ddc3d517192ee60e38652976f2d8c4954bb58bda2ece1e587bc9187247c4614bb196a6236a5d7c06707be222640e890111112eb623d8642910b141c4424821900624923fec0670ffa20825d5c39106e52ea62a485e70b452e9e39287b8974b046c1c246ff8dfe017a429c80310a5213e48f884e97472d8c46d4ba1973e1eaa5adc027004a2d6a5cfcaf710dd2e763888b9b8c22190a5ccc6110c8d2e5e30887110cba19125cac6d70c692e4e1f283149723078c3294b8f87f60dfa5c6c5ed0f792e2e152807497132e1c44848858a121ee21d2c88507492e1e497886c91bb24bc46e4b8590ea24ec44747ff8ffe2472418c92710612e0e48e891f11252e063de85130f752dfe0338107103220ce494883296fb1b8432e8b5096f71c5c3dc485187161eaa400c80110a12de63d58b7792362dd6497892c96e72c4c4354b7189a616ea5b7c80310e52db640289390f752dae48d892f10da0be25b4c63316cf23844384b6592322d8e49d893896c32d4c48c4b5f923a247c4844b5d8b821eaa5adc6110c65212648b884896b30dc443ec80510f92d5e012802305f1229648b88a4965b2cb4436485b9202216a5aac2d907220bd25a9c93b11c92d46308863081bf0b5c49c893f100a1ffc435888f10f20bdc20b80df06152d3e1418234969b22a44938898966b149c59a4b4b8e92149c03a4b49849a1b3a5a3c6130da61ae25a2c1dd0d1e195a5a1c73500e92d0639586ce967f184c36b86b6967b184c36b8b050d6e2cee4958b39927623ba59bc523166b0aa403a4b338c261afa598c4f10b712cbe46e8b2d925e246a475c90d11d52cae08d85b491c320044704b29818a0c2a593c5290b612c9627e86c68bbb177402f4b2387fa0e12590c6c90d9e09f4278805e963f206458ec0510fe71fcc4064b1b8e1a19123f6c7ed00152c6626986cc962f002c02887ed124e202a58ac919162724ec43a46fd8dfa205a588c27106f91bf649388b68df71bf437d805e961f1344586c5fb0b612c2e1d3837e96130f543dd4b078dc22c161cd87a89607121c580c4cd08952bfe0e781d115fb002c03387f11252206257dc81900cd2be63d38af78ffe24c257ac4470d8d2bce1a980f295e319943ce4aef8cd61e72576c78f15bd2bae19a8a2c95d32a1c3328a8a95cf160c2c78a7095cb0cac5168335141d0cae192832b14252b8e5718ab7158219745674ae395c62ac43328ab495c7197c3358abe95c3160c54a4adf95b62b762c5858315012b6e54685791539) (q (ReplayFast.packedGroup 6 0x7120c2c081030907c601e81f083eb00f40fa41ef807a07ba23ac02f08e911c6017847088ef00bc23b41c3805a070a0dfc02d037d070601681c091e300ac63848ed89da31521dec02f077923a613582d291bf05e41998416913f05142f1888980ba0efa439c4d10b61125624a875e90df0c24380cbf90f75035e06b8ade8307134439f86c681af1e1c06b83eb15221f7c54587db151e060c4c789c107ce0fa403a8a850dc21c04406ca6f0eaf160454047018d1e0f044c789c109162a045c6893d125e24b43d385bd0b822a0c3288b37164d060e0c18ade8cfb2e3454043ad89a214aa0c1ca8701ae0f9451883eb15220f0420681f7137e25643ef87db15162a3c38887bb127e24f44a0891f125e243446f88e9125a242c64c87110cba31dc30886e116a22e740e8875f0c5e1ea41328535113d035e0c18a6f01ae163c54640d781ae060c5378c990ce219b454587df1519088e48688f48307060c56f41bd8c9e12a20c1c183075a2a3c1d38a17084e10941c380d70cb61e1c11141838cfa2a343ab8c911382263c0de870116860b34217817f03051d5e33e8a8d01ae2a2c3358a85101a256c4e0898f01ae1c040de867d151a2a2c3358a8510de1d5c21682c50f2a1d1c03a837f18e2059c0758c8290df19f46494757885e1d5c406c78d0fc11d5e3a38749197d19f63ea87df0fb62a3c3c38a910cfa27045408be312822434485893d125e24b4545895b150a1b843ab82ad0f4e182c3b14769808603d23abc35f18fe060a0decadd14622a1c380867d01ae196c4e0895b0eae2a34574865f0fae1f743b48a8515222a3c43781bd070e0e9c1d583a9142e017c16b846b0c7a067c17a8873112e24dc4a287ab0c061ee20dec0d70eae2a345748a870cbe2a14380876d059a035c32d89c112b632442178183008622240de822a8eaf2a1c06b87df1516197464c470181ae203416682c5084e2a2c476870114de19dc3ab8a8c8e03256c4c780d70cb623b440684270e0123b640682cd1516035c5438ae90cba3264546486f864a327a406c80d15bd206648f886e8e03270432981e10e01205e49788f0901b035c3ef8a8b198a1f6c547835f01ae196c4e0895b0f0e31fc0c18387074e088c50b467d8cfa2a2c3ef8ade8dbf32cc3908067103224a44068cb10dbe1b74028467d8e16035c32d898f1382256c33e82c5084e32f454887110e1e2a1c5448757151a19dc40b8a6e8e03194c328886d0e01205e1be824d0e0219423abc65b131e27044ad86530ca221b4662870189161224653467d81ae1d5c32d8add146227044ad8cc1070e0e9c1d683ab08520ea450b8a8f00be0b5c6468a910e1e2a243d48931123e21bc33e86770cd61c0417a8a6f150a067c37c846b0c7919f666083ad151e035c3ab83a7142e0e1c6468a910f5224ac49d89390e2e1c6456e8a31084a26fc4c68a8d195a019c40b892711da330c3888a8d01ae196c0fb8a6f0cfa1894111c223150133063858cbd15221c445438cbd0eaa035c6608a8d0fc219ac3c68a849983035c32d898f13820d7c21786530ca207846608cc594de330e3368c989983122c65fc07502be0dfa65ec75501ae196c4c789c10faa2a34574867714de1f2c329865103c2122c03a8cbb82d60dfa65cc6f50dee017a65bc24506f9315e62b8066996b09c41284cb38ba20e843d54cb18f521e9c1d0839f0b9e0142657c29505260c22656c3dd195717c43de4ca981520e8417b4ca780ea329c1bf481380a223344094ca7822a007a652c6d50f51328e2c78a6e994317045414c9f8f2a285a60ac535182a2f8a06bca8101ae31d263dcc7b0ebd32765f68c9b976e309a64cc7871509325e3088a84913f10cc44f47f18fe2002a44fc7610ebe0ae4270886708b6233444f47f3857201443f98862992b014422d880f113b245c44e40d781ae0d7c649ca8d19230d746414c8f84960df244dc929113531fe3508c8e98e3026c09b80c0989706640e140eb808603aa436c19b06f9035e43680d7150210b443c8c398b0a277a609cc130ec121e602180f290eb17043d3486d90da1e1c56f422395ba28c416b8a8512b61f7c6478a8b13be1b8406283230f5224c448f886f10f20bd4186819f038e088a436cadf1912324454040d795ba263c436842d084e30e462580d690db2b745188c710f2a285c16b86990186263c3c38a8d064a1e7448d8919125e24ec4368875061a071c1148c7f008610bc0b080d898e3324c213898f15ba30e406b842d1897010c6388c4a9927322456f8a8501862b74518898f12b61f7c3ed8a8b151e1b8464789df01ae036400c81610f1610bc50b838707520b5c19187a9038624c4111891f038e21e41864c8f808608ac114878b191d32464ad85850f16277c021822b0452323e0cb81c304f209b41be4c8d8faa2b7a645c70b0f9532263508ade98e3059c1bf48898d32010c0c08c7109650f86389871500ce22241f04c878e361ee237ec5370dfa019a642c24d06f9060e1bf8183085d31fe1c3842705ea067c111418382be04d40c14c7188d6017a56ec34d17262b7454687d518e22a42608c7df1515239660888e498e30d3418981e3150e076c0ef81c7150231c463ac58114dd31c61a68a810b0a277c4c789c112b61a8463f8a850fbe184463a8a8b127e1c4432e8c709907164c4ef4c818a922a0a63fc34d019e) (ReplayFast.packedGroup 6 0x81a68bc37301ee16d268ac2890526080a663c30b195e331c0654b898156237c5c482f69a27090c3644d118a821e0a1c7c2d9071e343e05682f69a1b005c009803c9a170bdc09283729a131ae426f86be9a0f20cc42b823706ea022c0834d058dc614cc3af4cf5835a184429b872719e9340e0bd860e904306b43398821189d340646e8cff835a18da0a5c945100624f4434893f10320b641e3838902952dfe1478b7e99fb14844764cfb8e5619422e6c823128917262e685c91639339e16c8ce699f310e422e4cf78aa21fd267ac63315f6139458e4cf38de2014447f4cf18a6a1c3c3af4cef857a081a676c58f14fd33ae2a7888299d3072c0e48afc96cb2d943ce4ce7871a33960d482f499c722a44054c758af231d2670cb8d11be337e401894499bb0adc198841482970bdc1b988df082e048c045814b020e02bc414883499b70f541854cd98c321c6c4418cd7927a1ee266ac52705a9334e1ec83d7163d334605787f71055333e414880e999b18443098a4d0e7a293a665ca950bce2a8a664c2d91105331e417881a998b267c441893c998705ec3fd883a915b1fd44564a1b9436179c50c4cc1907205ea65fc6150c2e2bf265ec897098132c6658833f066a27c2658c9f70672284a653cca7065a0ce45074ca793e20c944f949178712245a557caaf0bd217b45494aaf9542179c5574c9f85be0c22649c23f0d9532462e08aaa9907146c29284b098ff09343824c778b0627f2638c5330a622c7a632cc6513e60d044ec4c65865e0cb44ea4c6394761b5c51b4c558b822aba625cabb0ce6283260dc2a3054e0672602c1e70cb12e5655b8ac918b22e525f0cab717b22b225d8c24d19721b225ceccb90d8d2d9e03985210d9e24441274b4f8d12194206cc16f01b12d2e0bc860e968714942394b378c322f8259ac5c1154d2c9e1e383d5145926be4d78aff959a1b5c55d4ae98e1a1ada56ec16b023926be56689a3157526ae62c89a78dae18ba4d1c6130c5d25fe4bf8ac70dae2ad24cfc3d50f79266e0378600932f01b4034860093271dac3b786c6931f05bc06a498b88d212aa4c4c4630955256e4b6895a930f05bc06d407f8cde19e455b404780fe011a4c1c98313e60ca44ea4983867a0c9c4ec497f8daa1b84559497d92e6273c02f49799412294c5128953156d25d62c989e292df1704551405580320a7c12780550025247e51b8927141d014e02985d7123d25b62c1859313c125a62c188d892cb30743d386e11439256e54e858513d5255e50c85831449254e1c886e1124e2e7c3d4495180b604724a7c03f007a19624a4c6110aeb073444186470aea0c3249dc6c712221c22497ca3f118e066c18949298cf21e72493c1ad16a9247e2d485db1222017a48bc2d9066224560d682f492270f0c193841492231b1c13886ce921f05e419e8418921b2e1420a490183562d4247dc66316cd007e4b7801e91b3257c48748d792b62432466c9531201232e4a788fa919325d446c48c792e6235a45ec979119922d64b688ca9167255c464488d9296231a247c9691179020e4b288b480eb2524459403992a22232014c029007100b6016848e80930a5c041404780520122022c029008900c60148046804301dc0188020802f005c03a4015802a01d2009c01300e9007e4d1801e921f264c00f490d931e007a480c989003d23ee4c1801e91b326ac00f48d7934e007a466c9af003d232e4cf801e9193262c00f48c792fe007a45ec99b003d22d64cb801e916725f400f488d930e007a035c06b003d01a6034801e807f00fc00f403d807a007a01cc039003d01b6036801e807700ec00f4051911a0142005c88d0015217e446885e908b22344224067919a019a3fcc8cd0ff122be46688ae9023240440847fb92021fea3fbc9010fed154e48b85528feb245c3fa4841922e2102417c917105d20a648b88289013245c40442e592520b92455c92911f5225e49488aa90af24a442b48279252209a42ac92710a9211e49388468f07247c3c14883925e24420cac92f0329025e497809690ff24bc4644869925e21fa40ec93b103920f649d88c69047225c441451591ae145240fc8d7119513a648684e88f07244c3c1481d921e1e0a40ac9150f05188e46c86228aa722f42a94515916a1452274c8b309d10b9643482e4832b20f40ca40979046025a033c81f00cd204640e806680a32054028480f901e01423fdc81100a1002e3fd800a8ff31fe400547f78fee002a3fac7f5001524e632e8c1a81bf0c8c06f43e18e220f82496c6111761242e01a8afe91df184463248e986c221e229fc34f18c514de3318c04890b00fc5a540cb8066032a15ec07b05790aee03d82ba82f701e40bd40af804602ba15cc07b057106c601281b0836700940d941d5806a07520e9c03503a5075e01a81d6890300dc2404483806e121222fc03709051176013845c88b7009c22d4041804e117a010c0210081124603e8536891f09b46254083810623a2017c02f11dd11ce01f849085ab00fc24740bf805e11ca024c03900910216042853e805700ac05f40c180560302168c08305a10b3e04182ce830f020c16a40818102061a022c0390089011e01c804684b309645a748f5807e2cd206ac03b01a9036601d80d883e700f40f941ed807a07b206dc03b01b511be017846e85a7020c16941c5805a))) (q (q (ReplayFast.packedGroup 6 0x1302638c07d00f2183a5f0c5c1183904ae03e8c708247012c16c812b02460bec5e4c375034208da5c4c33317112dfe00284830f0a273e547897d8af22a7a4b9c5ed153d19e668680d30629117e2bc8a5c887f10fc22f45c995f620442e4883b1a05163e2c68a5a8aa70e2466e44e9878e1ef2241c78900090e3616c838d09d1010669d85b0800b010456d80411a6227344d28971097200145558c91125e30741ec83d712562d8c54e87b90a920dbc28a4005808228246988005066e15541c882d9090624fc49e881916ea21a460e8cb30b9e154c685867906e5154e0208d310f461f94504800506420cdc4f5831d090624f45ba8c1d0b7a173c1c887a9196624fc40c8c430aaa27344b887e105b20f042c78793156e06b45e486ed05f6220c407808f105202ba241c5970082282469887a30fca00141908337097215544f5831d139a26943f0875507220b643de87b907820f641eb870b0aa63074498892b126a310c40c887d11aa163c2eb85db12fa2a7412b85810c4606b417d897318ae120c45b804d02561244307497385961ee438587bd0782273c4b988850e42183c5648173197210bc13786c88aa701045048d310f461f940028321066e12e43dc870b0f7a0f0451f89eb063a1f841c882d90b7a173c2e88a9d0b0229ec2a98931188620642c745538f262adc4e689a5139e25cc4b887a917c21b443768b1d1a0e14045d38ac10d12194c364819b03d614fc686400595b628240028c91183a24c440c89270a290106020833918ed010663b8adf16fe34c2002c5550082154c2aa804100092dfe1c8882116fd170e2c58a8e81ff170c07f4d439592184c55b4d3f8712237a07fc0ff0b4534c656f8d3f1a61350605780090112117c2bb4d3f95da34f62c18a9e9a7705ac2dc4d0398e2340a69cc17b102220ea69bc1eb0cb134d60f283129a6704dc04d802a9a631e3c56a4d2f8f262ae2696c78f153d2c5633481cd0f3a2c5464f4d2b89ce2c725c4c2d91711349e2c589fa9a3308b43644d0b87261ea412e83709a0f0f641eb8afa99b71bb44804ccf85be336a65fc0b7028d0dbe498892b107a168c2d0810306de143465f878299830e2c0bc8416995326d40098017002a2232650c58315412e562e58ca096ff160c69449799556160c549492f8b8217a460e8153976e1ef2048c1530122041a435c6110cc618ca42dc1551a4d1bf6548839110421b763c98aba8d67005403a467992e2273440788290f262adc0d682fb011602ba31ec015118d154e16c83910db900162cb82d9072218f4498892b103221f45b18b57189e339c17b837306e22e343dd87bd0342022c14785f1020e20d441b882910b602bc11b86b30f06154c00286790b26273231ec2d9072230743d485cf0c7a25e437e87bd127e24f440c886916ae0bdc49383730ff6022c41580af0b26188a37ec60318391b7665989311256206443e8d0a8d6b17b454046ad99662e7c65446798bde17c416c83910cf224c4495881910fa2d8c17b837306e21eec0518b7e8cf317bc2f882d9072230743d485cf0c7a2c744098afb11fa19e43dd893f127a20644348d2706e519e616c83910e460a3c38c83710dde220440c89268c7b0b64435460b999e02ba2c7ca3f139e2a742c08a7b0f262adc0d682fb014215bc22684630a7e0c5418980cf125e231c0f481e5172a346400a44839022120c4158007015d14be38d8ac089d306a417d44b98bda2a72220c3d707b20b641c885ef0f6e206c57d87f5163a341c25c86dd0c3e1ada100c6af046d010602089cd014b160c4e1404187220b64100893110320bdc62781a1033e249c6738b57126a23544958b6310fa24cc11187ff07ae0f642cb86230f3a160c0208679009a1744052812b024a0dd44c8858f0882183c44286fc88831ffc3ce865b0b0617bc3db8067103621743fa82370c3e1e0c22086b70da22b7c5738a9508da18f2020c58313220e444988819189e068449382d905ee339c5ab893511aa24ac5b1887d12660f5c1ec80410b9e180c6938b1d10161ee41ba8afb10aa1c8411b40418b260f1c1eb83d900822c7441c8afb02f617bc442860e8083164c1e383d707b20b641c880410f72120c29787210c1e341c660448390222bec4158d07015e023c04587830d660dd2020c58f0b260f5c1ec82d9072217bc30388110ffa2bec41588a11a0e02bc36e8009011e022c020878306ea1ad4274420187ae0f6416c8391183a32cc3d485cf12f2080440c87ff16ae313c67382f7124e068458e88130ff6228c41586030c16188c2c980af0012023c3c1800109062bea311ca8d0a2b1e4c55b44838f3a160c2c786690906188c36f86ad0f7214544a14979872227344df88210f26271a100c20101ba256a100cd2b12f208042c1897092f3160c4d24201927e2f8c38585ed183a173c1c887a919660f1c1eb83d906d22b7c2c185810f262adc4bc81ad124e1bb44388b1d1002201c4318afb00420af45d3820704022b0432d8bb89a570e445408a9d104234a63c98a949a4f0b6467382f70ff6022c41b81069a4b0b64498892b10321e0c43e837306e2064c3598237009606a40838b59814e0bea435cce704ba2d644354d23815a0bea690c6170c2a1fc22a2c5450a8e1fc268fc19b049d2e261c48b889a3b15045504d1b94da0f0c5214d1989a21b3a03bc07700f6) (ReplayFast.packedGroup 6 0x1c4424a87b90cba184437084550a1e01f4484890718862dd431787a70866125c45185710901125e271889b0aba116a03ec711092a1ee42878455006e1eec472815d0cba1844370807d0ebe1ff445384970c5e238449986050f4d125e28784330bda120224ac7110cba1844370893f127a2504621805716ea30bc5a8862f16b62e5c33e87a70f5201f43b082650316138c1428133163a204c431884305722c140d844558e22197430886e108aa1ee449f8941188630bc24a862e88ab11ec4e187110cba1b8422a84970ebd115601b87110cba18443708909120e24146218b7516c62d443178b5b0f4e1ea43dd826508aa04cc4728b1d16352396388865d0dc20a441438b9711ca1d8258dc50f02ba2bea50ac043095d274e30c8b1a936b19cc3ce4977802a005c01d4821867220824a5c72b0ca524be2f98a9492071e3c69748c5965a0bda461c18d04b608da45dc66b140121c60c781b290b72db4495484f8f12326241dc92b107a168241cc823126d20461998902900f126422284708ecb19bc3ac475b8892147c16a4759835a30aa37ec7b917da1c4455e46ad97aa181e5d18bec8ac3238440a407d80fa01ec3b2407780ee06b44e345598c2620722a3c6191105120e19c833114d107fe0ff8a29090615642b085470fbe284c1e387bd127a2dd430388508ac307fc51485470ac117262e883950f55158624187a30fce07fc2ac8a29144615842c485c887270e4c2cac6e90f51158650a85610b2a1ef233ecb970dc2300c5a8467994321e24306c579142d15861e083d5141e0d442b087b90b2b24f45ba85950c0f172c2e4c789142d16563c389648ac326d44a5870b0e22287c34686530ca207a40f58489091619e401e455983fe255a2a3c5ed1431120e0ff8a270f0a07fc5138a250f1e162c50b42b3839a327a102c61d03921912100c44709da11c20ffc2d9000a25dc4d689d3141a08041c8848315ae1564198833714da1f7c5698547157606b433786e10f5224c44998c43109e2064617853719fe18c417d8ac50c2a185c3c48a9108ae11640ff80ad014e29fc40387f50d1a00844078cdd05661c2c5dc82048ab328342418ad70a8e2aec4938b6f126e30742e587891521151e50684830f0e2b5a284c8d50c1d120e19c858b0df908060028ad9040228343ed8a6d0fb22b4c15b83310712274c4bb8787157606b448b866f10e22e1c61788011122081c487841902ee2a8430685810ece008437186e51012203a220c179015d08060028ad704020e362c58a9086df14cc272875e840300143c78ad881970224065419383260802117c81905ed07fe0d68b591a41013605080f0800b0014241804d13f5052e2f689fc809b15e44fe400596fe0e4400282d90906013449781ff0fbe052c2e58c1d125621f45b183730f7a2e345c087bb02ae0dba0a5c92f14b60cc40a5867c83ff24bc1c881ff0be217bc2f6822f0b9630744958b630f760dbe4c889c305b224ac43e8371051e0dcc4988819118a019c4088afb10ba20dc69285470a8a041c0d08d22845f1ad40ffc3910f7a24f45ba885a83af2e7c60e404d878e013422f8a5a809b1f7c02685ed02f62a044e189910bda2a6c16c8391183a24c440c892b10fa24cc1118c2f0f6e075c0ff822f0dd20acc3038762845f0b6460e892b10fa0e441ec80ad0bde341c41985e9014e041c1ba89311032231449982230882064c2ac878283ff0bec0ff81fd035a181c3b28d3a83af0b641c888c50bd22d5417b8ce7071e0684053844082f7172c5404123973e0bda026c3910d5a2f24498893511862354638804d0b82048c01b8033131a150c2bb8990824724ac5b187b905b224c440c88c5126a235441e887d078e0f5c1ec879b0246150c07f836f0f0616842e48d4508861ac40278cbd1a0d048e3dc8819078e0f5c1ec82d915162fb438b8594809b2f2416c839112622064621804d131a26846a386e1035a19bc17d856119fd01365e4893511aa31c44958b630f7221f449888c31032213c1e383d707aa0f641c882d9009a012c02781a9071a048c0bd80a70af216242848d070ffa206c69c883311762024424860f020e008424883750e220acc3ad822f03ae0812284c717153505ee1e383d707b22a2c38b87111a0e1ff469c8827114e183c0578535150215346a0412387ae0f642e58a8b0e2e1c4468387fd104e229c0578a810a9a16046a0404d979224d446a8c7112562d8c3dc82d9072224c440c88c510fa310c698812302f6013405682fb034206b42c485091a8a341a284c8bf113615143c18cf90ac905ee3dc82d90722206446283c707ae0f642e481ad05f6029c2ac87831a4220e4683817b0a12183a2e4cd450b9234ea091c7b905b223141e383d707b22a2c5f687171a0e204442b889b10762a046818581009a048c307875b0eb21e1c54281ad18f134c62e88d309a8f1e1c4ca4c71937e172c6384d458e2e34ee3c38ab49a63173c2e58cd30e2e2a2a5e4c39110b730743d485cb15161b8464c46ad87220b6419b86ad1262206449382f701563262356c2d9066e1ab41eb8391183a1ea42e785cb0b8225644df898d15161b543748cd310261c5c42e87b9127e24f440c886916aa216c5e44cdd85661ba43b048c58046009417d45959022341c4628857112e16540918d388b2b183c29a85330b2a15243c185a10886)) (q (ReplayFast.packedGroup 6 0x270412587049c4705041df4e21845a1b3a5b9c2a90e9d2ca65b98b289c3f270400a80170026232270ec4731c3712bc25884f308e938660b688f49c2f2a5452e8a9b13fa0e6c370833111f53856021822a9c27010c1144e11854e3432707ca311c1b16344ec4e0b8b1a2782686c9c11a192526331894887c31b841f04e0985ce3812703c1f71c050016173800493571aac4d54c49864631225e4c6db17911d364e0813700bd1d2e3a580730e9938160fb81fe8eb319b43ac4cbd866232f2701c7b503fd31f63708c7c9ba319b46e84afd806e2bf2002c7b5000933a601a8ce897d70ce45f54da18c2636826b9c3311ae5003e198800e96cf14a45b34be58c322f9266dc66319b5365639b8d94963700dc58d4d858e7a1962302c4350c09064e12e81929a3f0a7c68f41998332361228cc4af0a3212ca700c9c1002a004c00b848e9bff1e2442789fb148e2a2c19889529bfb270400a8013002e23325dfcbbf1bf535de04e8d769bf727040098017002a253a6fcca410f0a28fa6fbca0903c62b026fac0b5013d2e2e4e08b8a9a1b00546864df387aa327a6f8c39b180f0c7c6034def85ba02ba6f6c5ed17d933c61fd83128cf719ec6784deb872235326f4c38b1225379e2f78ba69bcb0e443d44de3879636226f0c24d0d91377e1cd89391bbb24c43d44ddb83b60c4a060c019018137661ad80bd0ed1375e20b8419050e0aea6eac6a10965374e16b830c9ba3115c2e58daa9b9f0fc45e04bbd8e662ef2610c7270f760a446e649c5981e1eea4e0cc21138a15e44e04dcd8c2219126e5c1e91b9307140ce4dc7867e26d26e2c22b0452065c0e14dc38bd22eca4e0c789138137061cd82d705ed36fe2ea87aa9b7b066c1c24dbb87b61eea289c38b0f51141e28385130ebd36e626985b09b6f098c20a42178636085c18a4db582360e0a6d9c6d70c6136c645c84909b571b846d5862e9b5f339420b4dad823616e23acc53508ae1d7c3ac862e9b57238449987a69b5321b40f64da787b61c643e04da581ea03cc04c80da8eff18cc3bf82f89b4712c45bf84b2841311cc22486c6837f0f940df8137161506fe3ca805907ca0d14181831306fa0dfc0cd8135037e08242174bcb8cea06b45e589169b431b4c35b4d9f849a1b326cec3af0762017a6cdc3fd0e8a1f2a1cac7a70f561b9c1ca880a9b3313f40a2805e99ef153c67b4d979886206447286329b2b1a2c6c9c1e10ca526e64dc80150026005c46546098c12180c3d54609926e200c304841697031eec5c0815105122bea6c8c027004a18da6c7c489007d23fe02888ff0ddd363631488e49b172bbc5978bd4985330a42da4d8985ae0c7c1844497828200aa159ca9705662922006c00d092d25de00689769a1b00346864bb1801a2ec263fc00d18fd01ae006806a932f00344cb4b9d801a2e72029c00d00a501a600680688077003401d406d801a01b201ec00d007900fe006803e929f00344a746ff801a1bfa382c00d0e0932e60068cb88bbb00342ee405f801a017a37dc00d0df50f8619083e0992b2dd444187a7196610dc2e785cb1929361e27684d49b0b09b41274901801a2402634c32505ae31a43ce49018e161c444a7848e83570e6c3d841a38c2206ac0d18d831b09068e5a88901034536166748afb0406098c58e4d838396345432241ab8356068e0d18b169b030d341f28c729aff003401e803b05ae0b644658c4d007135f60d382db05f135ee1a683189af325a446341d783ae2d5267cc74119f135de0b380d49aeb1a2c5c84397872e06bc17e4d7387120b6447d4d5783de0a9c6ab4d718e361eea6b7c779045535b623c88ee9ad7186c30e87f49ad316c46b3c5290d8d35963a185fb0f9505460a781510f79353e3b587ca99cb2dd4448495f85ba220a008c5c50f55003e1cb8ce4801b0034008800f1a9e235c4af87890b06231a6b1c5cb1839358639687ea9abf1a2c3294d5d908206ca6adc50f0c8535664488b751799355e14f86c89647092c5914d5587360f2c16b831f127e251440c8bf710060bd418481f983f2354e1cd8414879309441c140c985ae0c7c1e480c90615343e1cc8d0e979f0c7c1e18bce9aa31c3c3dd4d4f8af2257a6a6c1230f51352e0f686589a931c8462b415b87ba0c2c0ad87bc9a8f1bac67f8d4589c61e9a2cac39f0b2935062f487bd0b460f0407b837e96e72dcc17b4d3b8a1a34e621a84be983f307c1bf4d318bfa16c22b0c66f0ac134be475892115e134961ec8caa9a470784683c2c50555340e156852d0ecd33e612586c899cf0f2c1844beb8ce606b45f5879c99bb185430b87ec92270adc4894cbd835a19bc15b8905112610520b0c0f501e205840c24c718d1a0b52615c81d125530a629085b8980705a42024bef82ca06125e4c1af18511c1e02d80590e0d2ee634d84b295fb11f423f8afc972f044c2dc4b7f888a11ca5b6c38504de0efa5afc37f04de0e121f0c2d70cba184429b88fb039a236c1cd8b5316261914186830902b20f825acc75f16be1e72596c28b032208d249cc39b066206b4482490997de1d6646e89068ac3184c2b08758920b310c40c863111cb1dfc17a467d87f60df2302c4dd08b515762b0862e892f16d42dd814509de017a24ac39f0dda1ea222ac61705b6220a03ec6e10c22197438884950f7201f4321893900ae2424302875e80fb) (ReplayFast.packedGroup 6 0x7432d8475077a02fc02e84f309321a3435086fd08393c565688ad9153e2b2c55c86d30c5e2e8c6f64c5998b22acc30c8ab08dfb367c2dc837b0dfa1e2c0e246fd80e61bf25eac57915411bf62f2819d038e07cc1f287850cf21bf456c8acb186e2b0a37ecf150e9624f437e842188422a823a5cf191515084e31c82128aff2a7c547857f13d910862bc8a90883b367c3a5852a842730a41bd837717aa147c00e84c308e2044c02f84a70a46084c348895b083a065c32c441d80e601c413f819d030e107421081e91b493c6e5638a07156a2b3c5118d518c262faa5eacadf18520ddc3c7811306f6314403983c1089a367c2d885e517aa129c234805f1e2e0f045ea8d5104271a940da827f042606726a8c97f0bca0f0432d869112b635440cf8ca10f7a24fc621863715c32b8455b4ca199422b5a6a8c019033a09fc0f48187083a10844c380f2982b2e8c3174bd58cb61a8c35481dd033a067c5ea8ae715a92f5678d8bd511b62d8c5738d5097ab25fc4d78bd50c6e2acc539870f182935465648d5115ad3c6e54d8583159d3c662bc8a9a9e2f2b4456c8ad515961ab455c4bd5953a2a5454d8bd51531314600e85fb1e2e31443c3801d0bf63c5c62887890bf60ef42d84c399e3215e461c4f199c162a0278bc5b109863c3a78ac97f16ea3c4e58287a70b96296a788cad114d62b2c55c83351b153c3e3c7863908e93c3618e8325062e26e2785c05f09962e72784c167013a036a5b0c65f1b9a2d843ce4f0787a20f4c57d46658daa1c3430c86650c861ae440b88e69e0b072c38f86449dbf005476f4f03859a1a2c1144f01985223b42dc4e6b836e39aa77fc58314653bf639e87ca8d0b194432c868503d906ee0dd830287c7222c1f14efb8d0a194a77cc3bd09593bde067836692131d9436989089deb05ac1c283a504de0942779c3911bca3bc641c83729ddf05e41cd8b071bad3bb60ef831a9d731d1c75c4eeb81a20c626afc7331abd3ba626986c69dcf0e6c20b4ee59c22195a771c3e506fd3b8670c8c6e9dbf004c00b88bc9dbb14a40b882a900293b6e420880e9db3134c74f4e6d9cda0df276bc0170026005446c4d538452089c13982d29a932dd443a428b83d6100418941d587f61f2a0c5c18b0516096c0ea4d2b8e4635225c0c34f1725211e0f1831687731ddc3b7827e876f0ee41db805e84c716d42d881130996017a0eac1d5108e06ca096c39b112624c449f8d53082e2c145e68263170204b46954cb7876632da76ac1e31b9d3b4e2008e94986f1c6c61b8b3699ab194c66a86569da31f6c54f4ec99d920c4a124c24900293b3e48d879c9d9b0eac1d4805e876b0ed41d9805e9d97184c5ec86d7182d3b261a7895a9d8f0f941894db784d236da762c72f0e62004a6ccc6c70d9a0a8c39786b28cd3366450086691561366632f8673140527064e08d98801b27040064977938225da5d8c9c1176131fe4e08c7e973b27045ce401593820052009c9c10025005e4e080168dff270437f470593821c1265cc9c1197117764e085dc890b2704242404593820112018c9c1006123d64e088f480bf270402f46fb93821bea761cec315721e1455b4ec38f1a1e1c56a4ec18cf228943ca8ab69d7f27041be837f048a044c02f4ebd8cbe06bc5a8826905e93aee34487351d73122c32a4eb7938234340098017002a00fc32a4eb58c22197c3174eb39382176c2eb805e9d630cd45784eaf862603a418d4db38c2636ca756c279038518f64e080170c79316e4e085fb0bfa316a6cec9c11b393aae2e58c469d531a342544ea787821f2a359c9c1002e1aca70cc9c1062e195c70c865299772c843af48538276390a207c3fd06fa0a8c3e543a582e232ea130c321039a198c30881ad0c66236c4718b531626214c5b78dcd0c8e0c241868d8304060bd417c851102b20984207812f18ae0e92752c2a703d93a8e5fa8dcc9d43175c2dc4e9f8d9a1b1c151824e9d3b270400a8013002e00e274dc51f0892135274cc01d099e094274bc68f0ca53a563a487ca9c87059c7214e9382e23a4a306c60d14313a4e0b485b49d23044c1c14e8f87822e32746c2450d913a2e38d8a209d131a7c7094e8780863692197c32f141d3a161c58010908f211c41f48ad846622b2741c67912ad3a060b6809e9cff0d843b44e7d927a2c2273dc0cd00d139e608b8c6b00d139de60687a69ceb07fc5084e7380fa288a738c16f02e20c52737c093020939b611686b89cd707741134e6983d6194a733cc0d188d399635084a89cc7065c68381c4846b202c42a82349cc3144c72fcbb709d11ca65b1883d0f7a1ee42d082950a1a1ca272ec1e70339396e3cf8652934f184c4d34e5994220b7c50746798f1619e272bc4ef09ad39565318a6714c2296c52e86110b961b84729c5411ca330ac3d3498594a2292c4fa8a4d137628ac4c283e09c9f292c0d689f4923f247c4f94e4d82da10126ffc7891bfd392e2dd85b102760472719ce330951392602c85e29c8f29443708a4a9c8b16344eb4e43813a0472720c6e11c7f28745e68a608b1f163c4ee4e3d9382004c4bb4e3b8c2231126ffcdff14b538e624d849f09fd38de2c48a789c6b162453a4e33889211ca718ce2f0b7616c409d84f50bc538be28b84eb010938b61de85bb0b6204ec27c85e29c571e14714c789139d389e0ef83129c4b)))) (q (q (q (ReplayFast.packedGroup 6 0x118c4cb4f8b840216e408e80591d3d3e267c280471eae25447498b0f002e004c3c48f8792d218f27c2cf371ead3b7655b8ad715aa3b745604951877a372c7c1895116ce16c24a8c3bd12a13e0e15486c69eaf18e47ab4f6596563d942d84f81802614846d64f3594a62b2456a8acf1e6a28927bfc7ab0b962a246528a8a9efb0b647794f7b99da2b5a7bcc7511bf53dde5298ac9159e289416c86d51de50ace51982b313f93dd6658879c9ee7294c51282d906e53dc616c838906e50c3e076830f01e93dbe5328d7114c53d6e03984049eaf011c7ab8f5b1e02046c7b285b11ee20fac3cf8f6e9ee33d5c7ad80471e02046c7b2878f1d2611347b1865b07fa2c3400b8e1f1bfa22d404186130dae18bc4708933160a1e5c6544f6f932e3db62318f3c9ecb23b4223806c9eb73d5c3c78f571eb63d943c487e09c9f393c508467b94e62acc500867b15693dae5278a4b1492294c52885ed0d593a2e7458a1e9ed3290c1928a289ecb3d947ad8f57078211347b487df18b2196c6508f2915ce1a7c3cb8f4312ad3da63438f678d123cf2222c49908893d967ab8f5b1ec71e243f24445888a0b527b0c09d01a93d7e565871b15853d6e3e38f5a9ebb293c5258a531b1629427adcf571e0205a409b80470b6223b4276844700e611c40368255094e044402f87970f123d647938405083e108c07a895a9eb31ddc34f87d703820eec13f4f578f3e2b7a7aac1c104fd352e3478d4a95d70cac51f831f14d10cae1958aea97a72fdc3ff879d17a628fa4a8c5b9002e004c4a884749e2b07fc5234dd195722b2c3098f1494ff2aec5488acd14fe2b6456986131ba10c5e5c58e3d083e0c5a09bc09b026d3d4e317855d11c21a4c49985129e9f25fc3d44edd80fa2b3a31dc9af15b116de52a8a2714d6245c505446f8b162a12023c46f0f12011a10fca6107362872023c21f08de1e3c0238e93002a0ff41f387e4843f011c749801505422e2c10f863b0339161e53e8587153d087e79b846f0f12087a2d9c2b714c1087e237806f054a0a8476e819d033e006402388ed1c9616dc2d983c1089a196c780811d026e04d402c878f0f2e071410f87690bca3d3a7a8c3251b153d3e7948c591e9a1ef449f8975188618ca7a6c59313dd3b76037801d003211c402d8edc9e6b1b546f245b7855216dc24c8c048b6f011c476801d0b6e11c276ec11d1e011a0e4bf8f4d157116ce79b804711da1f1c2d8446f808e007479a8edd0c763d247a78015023205c42d988ed0996093423786c90d061a543a94f4f854a3d2e123819c9e930ff41ff80149dbb3cd4023801d0782113432d8475077a02fc02e8d9f093216c40b88edd002a2e2c12383fd07ee30147a586a10d362d4c3c88dc896a7179462c8b531e921ef449f8c430c5e25fc7a6cacb0da62b427a5c171002a0ff41f3824717161f943c8819d038a1a7c3f44f4994022ac45598a371ae22fd46204b53941a2b645628acd15a6290c4d781cd11b62d4c4e94f4793fa371c52e4f358c723cd27a2c1ff03e6294a79bc2a905421b2279ac01d08ea0ef42dbc05b0b6d3ca67948ad68b6f16dc6e5c17102d216ca2dbc019023a16e2023c44d008e16dc79a8f3708da372c26886c71dba16c26e5c07100e6102c20380190782196c614811d026e016409a878f04a61e5c3c48e831b96316400c8ca11e523d0c0ed834d0ed2035418b4f43800a29544fa8a4b1e56293a6e5c6911b953d0679f81ff14ae292c526807d14a104de09b811c9e6f18e479b4f3f83fe295279ecae714f6160454e4f3b83fe294a79bc071008e007400c847100b604746144f358b6e011c0398071003217ec58785b11852130c28f8523023a016409b81350f1e3cd4253846d0f2e1e2479b8f3b0fd61a9420f876912b53cee129869f0fae0714202819d06223c7a79cc8dd10d22e8c5258bab85b22eaa79bc01917d2036c78f4f35803a18e42384f3394a2299c5118b8913d13cc6545854115353cb65448619150d3c9e1f887ea8b6f18e42db46939492150452345b7808e01cc038801d00320f04226865b08ea0ef405f805b023a1a4c2038adf0d361a342db85e50a521b1c62c87db1e2a25fc21087bd127e24f46218b750c5e1e9c790c5cb15091a4e2fd85b6808f18e43498789008d2e8e62c82138c6626ac51081ad1409011e349878f04260f04226865b1e423c9c2908d9f1942011c34f868b15ce3ca2023c69318521e3c79385211b3e196c1098f21194217941bd807300320f0479683e5130e107c3de893f0ffe011c0cf8ba30f2e07ce653879c808f15b40ce81f30d12011c797c0f112b53cb63c787e497472b2455b8ad5153a36cc5d18b8c9e4f084c3498c2906ee3c84089837b003a196c2d884c309a211c4344869f1e4d3cae36b8bea9e4f017c3c783c1089a32843cb87e507ca0b2c13f819f1e4e3ca65648ab715822b546b88ba313553c9e62c8ca70f3a246c48c88dd16c618cc792cf230f7514be2978ac89e472acc38d8ab09e4330a40898071003a2c342618471094e00641fd80db07d606142b68f1f81da256a349c213003a2b7c34d8693017d107620e8ad89e3b162c543441d95ae283455d8aff17d628a2109c2130f121072130cab9135227445618a0b1482289c16b826092e725cc56c4f198bda2a52628c5ed152d1bf656985ed1535107631c821318a2) (ReplayFast.packedGroup 6 0x113432d8e471d3e1e5c31b4e9f830617f43e18d850d920a7c6fd4e4796a6238c3528bd3008e113432d87971dfa18de79f81ff1e76292c4fa8e4f14222944723863706722cbc4944bd3830600bc23a83bd00ba1b3402082491d3d2d4e47180471f462f4c5a949a79ec2269a5e9cbd30fc13ebe57b8de497a73e8c56f8f6b0ada3c042fe85fb18c211145e986a3094e3d84784895b01da03c409a835d17dd3d860ef831306360d4c7b04bd38e92078432c4b5391c61aa424c84a70d4a011c5a98adf0f2e11345e94b5395be15b43cb84691e023dac63087490cb2301414f829903d601ac0e087eb1e1204445a9805e9ed71f2c76285b0947b28dc03e8a3c9d8b148c4764bd3994207fc7b54b5384fe10a478f48e397a62d4c471878f08ea0ef402d85b10b7201043638ec515b93e9e52283cb14552f4e3b58bd311c6113432d86c709960ef41008f990f2e1a240ff8a53149627d47278a11149a0ce47d34fad87220dd27d5c2490d913abe08681171d5e017a77bc31b06263bdc01d4fa994da2f8c52e4fa78f3a3e96597886a9aaf355c70f4f4d8b623d342dc4f9f84021a9c39586c697a73e8c5e94d5780261acc74e863d1952020c7c5882097a71f5c6ab804711c63e7c79e869f094e1cb4226865b162a1b1c6a783bd0bfa16bc3cb856d07760d8c5e98da5028e0364785809f1a2622347d288cc97a70d8c0b9808101e2030c7d38a53141228fc5348a2507860c9c5e78bd311253e9e72c8ca703e6246c48c88dd170e2c4c7d38a4b13ea393c4358a4c9f4f247c18583c314c227dc4938a129d5f344c0344d57808e238c7cf8f3d0d3e2c3c39687d71a9e17f44c986c9077a16bc3cb856d07763abc7858d13047e355c4bbc01312ee0c6a757c059028e347c75780809f4b01d40418039071620844634e5998ba39627cfc6890402264a797ca991e5e2e327cec3d51461238e57688e29e9b05ac09b4f458f1e02fa794c78f077931960f5831a934f004c4bb8d0d0635238e7d285e511c6011c226865b1e7a129c344869f18b23e746328f4d134e1e5c7a24c65889a17946328c59005e11d41de8f4d00b616e479489a715ba390c3ce809b063a03c27cecc591f3e31640178475077a16e402d8add1c8605ac00c860100e607bc3f28319068a3e9a7a6cad7083a1e5c1c64c6598ca3d3456b4c659e52269c632879c934f246c48c88dd16c63e744d387bc9f2b29541ea8a40934f3e541ea89a69f4b238c27c86890d3e31647d24fa79e8610727d2ce2d1f3f32843cb8f429f3b29545618acb14821c6c58449a7934e292a7cacf95146d269e4d38a4e9f2b28ec63189a29e87255c0ff8f4314a53e1608b801289f3080423884f90b613d6652a83c714d53cbe52783c714c93ca65298a3f07aa3ca269ac1ad144d2d4e2ec802e91c73cf4471869f094e011c3eb8b5298c317ec2fe8f2496df004c08e4b539a9e17f456f85671e0204dc784879706c63cba58aca5515aa282c5208a6b065a0f0c58a48e38f9e21cc0238d4f0bf617f479280471ece196c79e869f158e1e6422685671e0211a4471806b013a044418d805f053e3d62471cd35063a255c5708ba316a6238c5278a0516de249a5a9cba30dae238449089330f3a37945294ac78f2e2b7a439cd3d15a911de56483eb8b162a2218bcf850f56311c63040478c72011a0c3c1870e221c3c55e4187957e1c6c5634047808e159c18b8f9510e62544223801d1f3a011c27c844d0cb611dc34d86a10d1a061c1f580590f0a178a1f5c3c10bba017c08981450b760f245a94187803a0ff41f58f9f030e16ec09d837b06ee017c13f878b03813e8e27c856708e93e8662c89311266310c111862f15662ad45748ab09edb0a8414d827e87930fdc1e44af59eda2b7a439c4470d9a3cdc57a837b0b7605c4439463b956e2b24309863a9f3f0ff42fd80169f3b2b7c2b380469f3728dc1928a1c9f331a5c34f847092a305c44a84f97953e289c5208c4913d93e5602385671f290eb62fd874307593e560238639005d0c5e31c83169f272f8c52448399f1620e460e4f9194a6307451247c98036134c3e44f8f8b1a27ba7c1ca8d18cf162453d4b219642319a5b3c19d00d521ce2948016862f0c5c02388730b523e0c0b88567005e00745b3801690e7011c2b388729f1b17b473b483990720dc27c5c3910716284a7c4c6111b55260e658898314d12c5652a8a4115862b5458a8a0a9f0b292c4288a60862f011c2b383169eaf36944ad4f2598b6374600b8dcb802a265e009896892a301c40b488ed0b7518ee55b8ad51b562b3a18bc0470f66011c27c8477005e0ef42de83c1089a196c18b8adf0d361a346e886830c7521ce1de802f00361f2615485ba8c7731643d389311256310c5b1863b0c5e3c9218bc01b05521f1c2dd42a9827605a408e40478c7221cc1548e93062e1f247c28f811eae011c4a8846300da18024a8c2010b720dec36648738f8e1f2674983171eae011c6dc8b2b04c616c412282010f921b24035806d08163e1a3e4cf57062e098c12287c50d910aa618b8f57008e0ef46e58dad0b620aa436387c90a52005c05f88d700da102c2c5863c88171a6c346875285530aa457a806a862f18e418b440790e6004a18bcf85008e3d5c7498f89062e25445b38012862f102c20385b109a20c5a4a8c0471eae25447498f891f16)) (q (ReplayFast.packedGroup 6 0x380465489a7003e0cac7da8b2f15e1232e31c8fff018a02fc13182450b6a04642d884d10436011c226865b06fa2cac1d482790fc631fc60d80148fc7231c4468083091e01d47ba81ad1f4913e639687ca8403076415540c595da0804062841d8d3e3cf2062c0c50c723ffc05f88cb19fa16e4089821b09f2011c32d86a70fc6316420e85e5089a0e1c4d78ff913062b247fd8ad4935f33f42dc81130752017c23487989197031405f84f9008e232c120837d076634024c1cf751236237462c8ff9042634d4319447595862e8c5584201843618e435180c5017e13e4023865b040233f42dc811315da17942268f1708ea3d3c1c387e386fa090402f846915bd11d6498892b18862d8c4d781870f7108063f188ca818b13e431c80bf008e3f4408c8f0d018a1a7c1008b0d002a1cec12381d9058e0aaa062cf0d017e13e431c821b1ffe011c32d86a7094e3c3c3e78fd1022604641b4844d18c21cec123837d070e1f5c0c283bf00ba0b0c23a82ab0aaa071c0f28f0904c211142b680ed1ff6188c4c18a1d146e2a544f181f3018a24645898dd29e1f011c7b54f0d817e13e431c821b008e1a943518fd102323dac2fd801503b2044c56f846900be06d48064e4795922b547fd8ab69a030ea43f248cb8b6216d4276811300bd1aa66588b6489f3086c05f8fff008e196c7b285e519fa36b4463888d091e22d418c900f117a1c6c5b24319807600f418e83250632232a10dc0bf008e086c0c18cf90c721aa427c824d002a240608c83848d531a243458f9e89f3086c3548639017e3ffc32d84f90d5a179448086911e8924064808f291b591ab62d884ed1e1d13e610d86a90c7202fc67c81831ffe196c3568691040213e46d680410d8e1794463888d007a00ec45e870b1e1a2d92356c21b0d5218e405f8cf91ffe113432d86ad0bca240408d8dad1f020ef40b7856d013d2406463888d003e22f403a890112530ce45b246ad9656231c446801f00ea020c46483391a0224a2354c183008e391c24c82d484373d9c10d444595922acc5108a05147606b4634421b8c7202fc023844d15be3c0408c811b088a1ab43548691043613e2609cbed0e1e304a10dc5e503ba1a443c78f7b1e2e404c00a8f4b048e086c1be82ab070e1c2c80850138a4a14a432c5011981a3d3a354cf0102261aa4234805f0fc709041be83b307521f8a356c44d1eca179435644459ed617ec222900f002a1d245a9500f80d631827a5cf4b03ce0052356c8c70106007c45a86ad11794036120819c982f1b5460b8ca4841b08341554d359a6a282a680c6e11a02246a6a8cab91416289c6a88acaa01701ac03680691ef1402653183cb14713f8e7f18a8aa00f205c35c500587363292801c24d07093ffe3cb8ffea003298436b8a649fff1e2c56f4ffd8b962a227fdc9ab15ee2f627f9cad514162b0c535871b1fe53fe655b8a0114c23c8c7f94ff7802a07947a54ff5959229946e38a049e973d2c00a4ff3867e2d923a9c72d1e150eb636386370ea502fe1d68785017d2da62bc8a96933701cc4cd40bf817e1e241d6469b83d60c4a05fc63916d20eb405f869b0d421a347a0878b07593fc64f88bfd141d3fbe7a68f0111da01c409b4b69875a3fbc5b486810d1a1e2405f4fef8f9a0eb24c2c98514213e265588a0314c6245c50f4b69875a1e241d6844d0cb618e405f869b0d421f545b48f889fdb291c7f5c57914913e267f58a85151e2a1c7c48a8a9fd725f42bc8a95152e3e2454d4b699faa1e2c5b48a85151e2a1c5458fe193f6296c50b86e11ae52da67f085cb1572282c5358a270c2206b45b489169fd331d47f3ca710b122a027f2cfe1150d05ee0bd8a9e9fc7172c5684fe18b962b0a1d6c6390759397e72f88509a4f1e7419f8d269fbf1f5c5344c5f839a317a7eec7ab1f1628445e68a449f7f3e2c7df8a109fb7034471e40e58626039418d4fd994a200145114fd7813a00ea68dcd1b14ad3f5652a85cb148d3ea625c8ad69a3b34745484f939f5230b47c94d6989a235a2160c2c104fd3f4e124819c9acf13446b34b678d9238445b387529fa316d42dc85fb11d93f3e1b88fcd82aa041a7e5c37506e60a3411b4fc9821a017a7e3ca4902f630727e2c01302223f0e78f805e9f7f0e6c5224fbd949228cc52e83c305653ee63648fb900be3c7c5b74fb980b20444035824e91c7238c51845b38b662802602c2df147d2d4e6fd8c05129d2316462879c8133026401d48e38786296a1d6caed075918de36382a30d99128e192833b13b10eb647183ad0fc111c60da8220880f08fc7dc806a875b101c4718b530c6e11c435184a30932129c02383ad0bfa3e8c7de856d0f2e3efc7e0cdcb18b53efe78f85fd0e8a3eac36386c900d6070c2d78d1f052e1fac04f822117820d7406c4fbd88ea0ef402d85b90d8e1d145b74fbb802a25a27dcc1d903393ede51b8a1d064a0bda7dac0131c3e380400a8083003e3ece3708eb4880f238c20387e09f6306d40ce4f8781da03c41ae8184880f38b42b384069e3f1d1411f86c89d432adc56a8ac11f122b3a203cb530c6e11c447186a30932128c1d68e2d094e011c2da856d0f961d14203815f02ce3c7a74fc6e11bc9101e2038bd3802a3e1a238c69103062f4c100847109f21b1c750805b0e8205ac5b74e479d3e3bf231bcb5311c61aa4352849917a6) (ReplayFast.packedGroup 6 0x1e3462c87550cb601843d180ad139626744b58ab3157a2884502878f1512068c3ee8a64834706b419c879d12362374319845317d6139449088eb1002360c492880312322d8c5c382050e4a068c1e782e483470ce462b88f90de2012c75e82dd03450b966db86f111f223f462b881302a20e6420b4205835a0ce43ce891b11ba18cc229892111d620046c183390f3a248447582050c86191448c8b6312362d943dd850f02ba2c6c674854512bd02b603080ad0f1e3c72056c0610fba01843c6865b0f1e3dd449088eb166e24645b18d7105221c6c3548be50a1e00d4400891b102e2e1c46e8cb118b2165c2378b5b015a26cc4f88a13142e2c6c6208205078e2f5c42b88970a8a220c004c2e5001212fc35b86bf0db62cb2056c29102ba143c01a8bc90ac626c44fb89fb18ae019c1e58bd71016212c0568d7d03a5158e5e482910a1e01dc7048beb035a1b62030c78d0cb6158c2068061135227445618ab91596282c7af8a2706721e745b28b61124224640e581cd11d62d8c7f98be480c3158c206878d18b21a9c32d8adf00c22acc55e8a211332281244dc79d12322d8c49088eb16ca190c3dd8b1b0866226c22d4999835a0ce43ce892111d620046c1891b16ea2fac37586ed12d6272c20684930eaa32cc103c813101e219c40482bd040e164c010406198b23cac4cc83050aaa316424985970e363c1436b806111ce24f45f287b90ae227f45f58a1880c323745ba8817042636cc5ad8c4717b22cfc27182650266181444c88a1115201440308d38992b1b5c46e8b751792084c6d98bd905da3252782c71b138e26545008a1d06721e745b28921123223ac5b18be51e0a3fce6b8850f02ba38245d74cf58e4a33d2795ca03143e3cac5584c3191ce246c49e8b370f3a35c40e3831d186126660f9891b11ba26645018a1f15623d0e0d68db2933307cc49088eb1236329c62c871b16ca179478b8a0117fa28da2b1c78d18b2196c2cb89991eea246c49088dd102e23ac2b189d115862ae45658f5914d6282c7f98f5f144e2cdc5f28d3506d20f345e48beb0a1e1b6658d86330db2215c44b8433165a12fc59945638cb61e347ba891b170e2dd446e8cb118b2158c7a18ab314ca28845028af504260e6c0d685bd089a0bf4808c0a10add3d0e32d878d1eea246c5ba8bd10e361aa42f28f191e2f205c5ba8c471e8a2cfa2b1c65b0f1a32c47ba891b11ba2dd45c3856317a21c6c354881713320f0462c8f431e322f6436b8f168ac731645598a65144228145448af504260e6c0d6856305f92f4650f8a6317a22ac2807c58b1515175611189408ba717542e9880aa01b02ac7d24ff9819e00ea7e8c61b0c853ed650b832514613e963c98a8c812320cc0484f9f87220b641b8434186720d044eb4f999d9a3b8a7c1cecd0b721b0c1c14b1187522c427bdceb30b69366e08983be961b112c03544cd899a2c323c6c78d1b353dbe1c282ab023200527b3c58315313d962da85b10226131c02f4d9b9b361f82604cacb18122b427a2c5bd096a16c2794c11b16562d7c1bf85bb1d66051427785e29e2f0e1c736400d96be00341bf4f0f960601b231ec0130c79323e79b8c8e9e1b3cdc76fc7311c493a2e268872f0d8d366e3c98d9a9c93315c43082bc9b371a547c18695091d1336266806c9b33133400b4d7980ba39224ccccb11eea24643ff8b63133135a63fa885893333dbc3dd8e8b1ad235c44e4899912ce04b45614d69939626744b5812d15953406436832a994709e41df4c6195822f94564467b926224cc6218c2f0c6e19ea5ffc017023216ea5d6cac114122adc5ff8a2496cf29a41cd8a2486570cac0f74b27964e346a57aca21179a2992578c275055529f63088bac935f260c3f549a39d9a091464281c105963b3413f49839d9a0e02494c36101dd011e3cf804686570a7c195404795be159c02348cb927224c245ec5ab16be3aca1d6c683075a2b423f1c38706f90eb65658a7d151e0eb455c46398d1a3fa231bc6371346288231bc9a319fe2812160cecd0582017a023c79f008d0d9e1b3831489db0e1c7a7448f8b16328a1d6c6130e1e1d621d5ca17035a27ea023caf5008d0cae14c827e858308f416043198b1229ca10dca65176628ea062c0411ad218dc00b40bf858a0802023c79f018a086c05f8fff008e196c19583190756260c27687e3091e1ab46bc43ab84360c64062832b1ad20eac1d687c30d8d0eae02380bf135e0caa18cc0bf018a0c641d58f9909da16e41bc876b0d950eae18c8047017e031419587e30c72086c7ff865b07551f8e6cf85af20050eae226898309da0ed445e872d0d5a1b243f182450756017a45ec9830b5e0e14122805f07561f9218cc32b0bca031405f8fff008e196c64288bd1f32016c02e84ed1b5a0104463888d00d601b418c879d12322d8c3a98f0b1dbe1c2c3dc48bd843618e419580c5017e3ffc023865b089a22f435687d70fc522f62f2892909da3afa247c9830b5e400c2f28385048a092c02f8141091e232c7c0448f918e2234247801f117a0c643888b64935f16bc1bf49299b5a01043638d99118e223445e870b1251260e2dc83790d99232e0b7809e8d5b17f408d8b231f010cae062821b017e3ffc023844d0b6216d413186ad09da1344122863911963e641be824502322cac1d4827916ce04646cd80150c7a))) (q (q (ReplayFast.packedGroup 6 0xee2354c1c716c117760c682348b873a4408982a185420dfa2c9c2d9103915ce11e837c8ae332e43988c928ac7292416c8a188a8b1e5c512417598fe05d446386f71972134c7598b9689cb069c7e5449197922bdc24a44598b9e1bac3d3400f801e16ea21ec06d09ad0e763a6856e872f1254405432d9d160cb400a436d803a3b621b5c8cd1bfa0cb63988faa8013107400442cb836a090c13f42b189a624420fdcf291d02004a0a7c4d31d163c345ff414b822616ea025c14f0c1d00265768008804322e401040378f222892004c0090f1a2adc56a80370b2e196c25c8ac115921c6c4e6897103f61ee45fa8c60806f00240258f3b0fca1e3435380090096282455b8a2502963ea40ae855515aa2b0430889cd12e2124c32d8ecd006e24fc49e8c4316ea2eb466d8cb31a8e0144450845b086e1e0c16b8ebf07ca28fa0bacc7f1dd2231a0a5c04b0f1a1e62025c79700122b6a010cafb092205d4307400f9b3e046c46340098f1a1a9c32d800915be05740108a01001e1b4437986f719722ae47598797143a0ce43ce891b16ea2c146f28a610096292a007c0210f1a1a9c0048adf02ba003c2ec8791065a15c2007c78d004228045588995138e2b7c2aa80090d561a9c3aa865b15722b1c50e81ff0672292c3ce891b123224945ba8b8716c6200c659814b16ca00dc5d387bd0e4e29841e78afb160a0e6c5e688271156173c37781a90562003c17e890f1bdd052e3c6865b004228045638a1d06721e7448c8b6300122b7c0ff8a4b0d4e05742f287e505961c2c3dd83c1134602b6759826280432b7c3c780208097044c7c1402182961e34353800915be196c0108a030f2e07fc50f8a4d06721e7448c8b63006e1f92010c65b0f1a1d54353800915be05740a5804b00421e5c0ff89f51d9a00dc49f87ff03e60f9475f40378f7a0f041cb40218cb61e34353800915be052c3cb80210f3a0ce44ab402183fe1d540ae804b081a124c490891910022d8c1b587bd07820e5c7278a111e7e0ce449088eb0396184401b891b11ba2d6c4008b7506da336c0568cb301ba204c010880e872f0574103cecd1d7d02b622c85728097012c4a3897b1362282c4fb87971eea32c435489f112361ffc3928727025a2dd41b683cf073a32cc58f404b8c221554249879703fe3dd465886a91236248448c8923124a1c9439388dd16ea20044758b6311aa200c5ad836b006e012c5098a6b035a32cc6a38495040d00864338809004233ba025c7bd07822e1c46e86110d560f3c57d8c57104e22ac45b80ad14aa289c69a8beb10d6158c27282dd1d7e1bc41c3804b05620e5c48780ae815b23741b68cdb0159052e3c686a700122b7c0ae814b18a1057637a84cb0a7a11a42eb84fe82971dbc0ae814a87bf1e5c7ba415d95be196c0ae893f0ffe1e7419c81c98f2e255a0aec78d00122b7c32d815d1b8e1e7419c81c907be1e5c73a43df8ed60b2a0aec6110f1a002456f865b1236248446e8b7511d62d6c01b81cb0fca10342a285930f6e190c5fe897319b60db40ae85ed13850576287815d00ce222c21e83de85c70b8c57e45938c2224844758037123623745ad880116ea1eec3cb81ff1e7e0dac5088cdb196617c467a45738b26276a2a2cecd05961c2c3dd83c11d7d0b2e76685e50f2e151413182cb048a344c7aa45459d9a3acc12285450d950cb61da86f30ed63afc7458993191e0cb47498fab09a63e04041457183fe292a2b1c61117d60cfc6e3891b11ba2e1c17a800f10d60e642728cf28a0b141432145458b5a0e0a22cc91b123223745ba836d16c6336c2e48ba719a61ef221ec5c919a50fae45b8490876732dc2ee42879a2a1eec143829104050e76376839d0f51072e0e587271b990db65ba88dd0dd6351475a4037806e00d4323436b93660ce403b432d8de60cb412283b3163236d40418c851d163c341c1816900290cb62ee826285cb132c27f4061874236fa004c06100121e5c1f542058cb611346008046815b2c7424885d102ee183a03cc4590dd618ba004c06100121e5c78e400980c21e34353865b0b2e1c6c0568009128e26c40a587b9127e015c3ff8be503f6282c3ee807913ed07ee3dc893d102e2dd449f8c431cce36cc4d58bd9167e138c13281330a16338c69c40798f2e349a004cc590926002419f80790fba29742be879714b507262f68a5c80f30cb438d81c90bca01e44db89d11e2e30c20e4c71b0f7230dc49f81fb188636cc0d1c7970b8501e6196833f0e36316424985970392239c49e8be51ae2068c46d88e1167201e20e4cb7512e6180c62340798a1e15c403c828d1666342421d8481097e225c45140798a1e00dc0ae80671036222c45283df00f2120440a843b06da1afa0d1cb3717ca07ec2b88db3153d00263c8879d12322d8c49088eb17ca246c49288030e362d840e58b6500121e5c0d140798a1e15cc21e8480801335c40ae83c10a1e23745ad81c9039a072c0e3871b17ae00242068079136e0d14189407982ba143c40b81c9039a072c01a8b1b00ce1514445888307be0b8c1b68ce908762cca004c3c1102e00d4173859700122bec03c807b137a274420c8c2d0dae0e1c73689ba8013205c5ba80350a8a220c004836906d62f647ac4009912e215c00441a38f3a246c5ba88dd0e362a3c4df89ab188e138c44d40ad8f1a01843cb846e80c3) (ReplayFast.packedGroup 6 0x1d603a8ade86ef2afc5588fe50dc21e9a07ac4cb164901d669e800f01ea1c0c02380750d461a941bb870b0e9e01bc1dc8703008e1a0c62c865b0b7a175c3d380851262015c3db896d06d6190a1bbc00f0fd600241bb83f50f950dde00787eb01ea1c0c023807500120ddc1dcc2650b690dde2ed85d7112a0b961f987ca84df0c9477f40f58012003c35286a300ea1fac17280f484330b2421740f58f961d146e880f51b7216d46988473022e043471784cb0d821b14034805f008e08647d840f58f961d146e88eb30bae0b24042896d06ba010c0bf80f5085e15a413e826f09562c64239436d8b06292210cc21909550b963f583f505c90dae0218bf080eb003c03a8703008e1a8c352800906d61f2c28e85270956010c4b6436b80e21fac172cf27083e108c149ce8712d9099609b856e80eb003c004874309a201d4062893a847f003c3f540c589fa16c203ac4d100121d0c3634039818a2b02007c075001e00e4546869518cd08de1ff8f2900d106e60af813516dd05d608880130986017a0a7c4ef0b7501d60078695091e00e63c9800f80121f3c00487d70072002403a800f18b6053c5638a6915aa2adc56486d70cb62894582893112721074504414f8ede3c320a6cc5b0e760ff40ba88bd0d59003e00487d70012003c6a7402791ba2dd440b802682671344404400f95be002401c8075026628fc56a8ab715822a7400782d70a89003e1fe83ff0c7a1dbc0078ac90dae14041e08133029a2cac2da85b1099a044c1bb837b0986017c1dc81b9036a28945b38a0915d623ea0a6c6d70c2216f46238e51126224dc2a5881917ee200c3cb8a69147e27344b88a2516ce2bac61f8d89082e0bdc044814d1215003e268814f001d01d600487cf00121f5c03a419199723a2a03ac07515bd031662f8a3e80eb01d401c8ad5156e294c534838b17b224c440c841d09c5021e1c58b7510d2144c1b886d11a3101d6004803915921cb45608ab70ede099447380870bfa1f1c62d832d00ea1a9c3cb876f0bfa0cb4023872d0776070402980c506d501d654e87770ede196c34f8a7b08f62e640e382ab047e3acc1b68074810f002401c8ac909f200e456a8a6915921dbc0048ab704ca239c43b80470eea1cb45298ac10322021c5048e8b18be28fc20184010c79021e54e86110cb61a7c53d847b14fa2e641498797010d064606282e5161e16d47578f370c79021e5298a2505b20f0456489a512e216f475987c91f2220e412b8d13118e24c40c880870f0608dc2a58d6884cb1dbc3968a5315aa29a41c58b75170e21a442885bd018a09942fe87c718b60cb403a84e394120f7e48b854480eb1dd43b7804705ca1e5c1dd807484cb16d43cb80f70d663dca01cc0090fae00e211ac339124d020e00a8017010504ce1fd8d4e80732b1c01c4027988e26ac5ec86d71b66009c2718387026609941be880b045a22a435c8d3b0d7900e656f8009046a1f1c3e7876f008e1dd4316803918b2196c1ef891b1242246446e8b7511d62c4c79e84930d3e32c47b385dd0aea3d9c658892316ea237462c8bd11b662d6c4ab8c95035a26c22eecae11a7a17f42fd8bd91b66311c1c3819f0b7a0dfc33e85af022613fc02f8d01047a25da11acac71e7a1a7c004862d0ed61f3c01c865b03aa24547ba891916262484475891b19620da462c82350aeb2ac45008a95143a28dc16b8574846b23247ba891916262484475891b1962248c2de85b1096a3dd448d881716ea237462c821317a22f6436b8db31e2e08d401384e302661af4132871f13661772464cf7512322c4c49088eb12362dd465888c916ea311c491cac3144e2a7c5208a0b05ae252248acacb144223f6532839b088923e63cb848e919b3ff4565423597922f444d58bd90dae2cfc6d98b5b09c60e841cd86bd0e3e069c4de8234919338fc55c489596de005c44a462d95be00243e783df12362dd43168d3c87bf196c79e869f07bd18b601c879718b2196c79e84930d3e3dd4658891b15c22e1c46e8213119208347c586d70c5a313c51048c991ba084c0138a1113763254527488d862e3f547908ffd0dae144c7558a5a8d670f046a740398ede00e2159c3fd18fe01aa106cf8b0f5100e600487d7007102de0098e9d19521acc0418391104101d603580b70eee0acc11f820c80733cf400487cf158e01d41dd88fd008e1cb434f80390bf617f419681c100a603146ab836b82ba01ac15980b780be02dc2b742b3847e0ee201cc8fd02ba01d4004872d007236e458785b51d5e0cb47dc40398012353c47e8eb300121f3c563807507761a7c3968d1303820ee411f85bd0cb63dd448c8b1312362dd465883c10f9200e474580130806160c159407580121f3c20e88fd158e002432d8f751962233448d8eb304c62e1c35680c5161e17f41b5832d111a020c03a88c9073623e2062c4d3018923f600487cf158e1e6247ccd7f12292336004872d1d1900e6464803910a2233245cc58b0f1e2a42142c8eb185e1c546e682850ec122de69c88af915e219a455c5411115226e14f819b03e9002657680089117332466b4857823601b2425c057166d205604284aa9013244405647b78b062a5a004c0090fc11e36699856e8e9b2a2c03e8a8e8de72a6c03e8a9e8de3023c057400980123282377cbcd0db716f42b746d98bb20e320dcc2410372)) (q (ReplayFast.packedGroup 6 0xf1c61689271101211653383c710891d6636987589103220450c496d9a7e2e14624496b95162a245908f7e85971e1c165495f8a9a2f72380c7d508410ad65438a91142e28c454582b513be1c443808c48815702ac1918b288a8f1c6c2a3893d0f7525262bc8a8686530ddc19489d6928f15e45234915942e296c1c58f2d1efe164c4954909896212cc5bf85270d8b1a9c3e5469391c628c452d89df06522a0452d8a3113be33045c2857b85be0ca45ed4377863e0c8c4ee42cb85961f54715878b128e00dc3498a4d150e0ddc54b89310b1a15ec40c89e514ea242c7c44693928e00dc36286930c220c0a349c947006e1b143498feb05b219e2362ca85122a18ea349c5cb1fba24c43c186930a821b147f3890b1211251e3e982ca924f344449f492395b22a7c4b988aa85970b2c3c58f41006e24567f4890d9872242e02188c99c5a38c4259474d8e9a2a12457c333015608be117812c85971f7c1658fe5115d0b2e3c587df059629545478ab915b22a7c4b98a6b144e18443bcc54109d2332449e42cb8f161f7c3bc80371192242c2e58fdd1fd224ac5b1887d0cf23e4c16585b51c5a16c445b870b1b7203dc26882d91f5a11cc11684a90ee21b22485c8c9148e2a0452d8a1705b20e2c1e38b8d127a21a468b48c994ae2a445368abb1a3a28a416c85cb179a184461547798fbe1de42de88ae9047198c6d947798fbe35e42de803711921e2c3d08e2d116e1de441148b79fd623223bcc1ff1fd2010c5dc84af0a761de4239822b003a070a411c8230c223e3c45b82d9121225f245bca19144e22dc50948c99192291a484cfdd12621e0c2a08e0a91ef15e451948c9951e2a445408a5b116f17b472f48af949a2b0c5628c511cbe298a440ca49150229745c489e090a72a5450c8a5d13fa242454c48459e662a2a41cc01b0d6616ea411ca611496287455d8a8513c60f1c5c44815951220262bc8a988ffb15e452d47b38af228c23c8c3c1189115ee2bd8a868eef2da454346ad921a36221acc3590d42196c31d86ad0dc21ddc7ea89f5148a284449c893103551dde35085790d8b286416c8e168d5b29445038fe31446299c0d6833103ad18ee5458fe1148d13861908952886f13f43844411807e01b440a4187830e1c3456643c599761e9a041c01301050e3e55a8ab31e422a5464d8dec86b32a14181c57915290b8e3c581fe85c3065c01e40378f3e00da165cf2f0e363e4a15acf9d148d08fe550871b153106c67918aba81f32a2438d8a9081eb0c8451240758b62214c2dd40378aea01d4560800f0012196c352803701ea0ad401b87d1001103d601b80090fa200dc004807501ea1d0c3a2863d07ea05243858ac1156e184400786a514a62b3c4e689710cb62b5437081b11b7216d42d88117021a059c26586c1118e085c02f8189153a28fc16482df05960e1c3d489311266015c07c8782836301d455b800f159e2b543708a5301ea00243a187450c7a05243858ac10c2227344b8865b0b7a1e9c498893300ae06c45128797151a2a7436282850c860b8417141b18cb6003c56786e10f4e2b044988c4316fa052416c81a70dc21e9c498805712662b0430889cd12e22a7472880f9850a190c2a68afc806f01d400781b10b2e196c5678a530d4a07dc53480f9156e2b2436980f50e162b044d28971047e16d42d8878f01ee12d42918a8d091e1d3c47988f7102e0a0462188191046241c5a887610ebe097c01b8f71078a10441c7812a847f165c32d8075001e2b3c52986a503ee29a40d88c2301f106c611f8791047e01d407a80090e8a1d0c31e8a6915822adc308800f0d4a294c51282d9036216d474980f702ce1e3c10b8a8d147e1b141e188811ee106c6611823e81eb01d400786a50012196c07a81b10fa22b0415acad5081a2adc5678ac90da61c3452981f70b2e3c5c4838761055a0ad42de85b50b6212d459f88f30446310c4998b7d1e6a32940cf8359070e0c0c09b83f502be10ba15acacf15921c3455b86d30ec21d7c56a863b184e138449889331886088c5be848f168e097c35641b18012003c03a8a530b2e196c56786a503ee03d453480f91d4e2adc56486d3158206c42da85b101ee12d424788f710463dc401b41b180ea165c32d800f159e294c35281f701ea29a43d980f9956e2b243698ac10e1a18444e689a512e22b54289838b18fa24c44998e47182e0abc15a8c43185e088c1198b7d0ebe123c27084350a0634e4458884500a21ff400581b1078a03e416e8ef281eb2bb403a8ab7001e2b3c56a86e114a6002432d87cb01ea2c3c2da842301ee05a451f871f0c7a0fcc53440f58f962adc5678ad50dc2294c3558ac10c2216f407a87a71d42107c49889331256108c621887d16fa0a1421b8a690eeb0fcc1fa863c886f0e2c21b476b8b96394a38fc2df0716144c1e18ef0886f26944b88a3f05be0f0c1b983710f0606344618437012a35a2362cd1115390abe157871518f914ce22d85330ecd1ace29184d68d5b140c11888b705711a9e0388f5a8d4710043e5407595da01d234aca1d0c22287a316c5230e9d1776038806f0e9d15d63c98ade8a03027461e85bb09de16d227cc53f0fd5138e7e38a1880eb01d456f44cd9f563f14035448f8c322ba203ac79300e911ee268891088473c9c3e5441f89a224ea20ec16302da03ca1dcc8af0571) (ReplayFast.packedGroup 6 0x28f618f832713e1274e2c48a2e937309e40e2499b8f461f9a4a4c29d045109f613e83be8de71e143f3414b82961f540a587df12921e1c54a8aa1152e052c3ed86f292d7048c3d5494982961f7c0a587d502961f6c3c385790e99052e3c5814a9273181431a423782f600547a482368e9b1d3454344378e1210dc59849159a1a38f462689b892172d7c128447d88fa3f4221cc47d0872190a306c2d70f05052e3c387850296183246cc3ff046d05ee0bd811b164508de08c900300de17f411b82b389a62ffa0bdc74504960acc26986ce8297273c0a5817b0fcd216e350890a84132af442d8e0082f708241818209029623640bd8a9714ba2a6c7f38bcd0c221b8432e8931126636ac49c8c43185e11344fe8b7d0b1a1a840cf89e100860d841158d03096523662bc82088eef0b5c6154209829608245408a87150a1ddc54548d79af210da42dc3fd0e8a38923bbc65d0dc2296c1cd8611131a26fc4ac82af160e24c4621805712722df44fd81a70eee28c41fd835519e20c540e381df13a6216c6b28a8890b738f42fe81428eef015c5fb82d701921e0c2a5854d15fa1fd43218713103514861d28b5f1c46027a277c8190c75054e3de87b907821c2c63f414b84121e1433c87d309de01cc0a585e50a5210840a9817b15022a5c52e8a9f179a24ac5b1858d17661ef464389e114660f0454c8357062631fc0f788810323162453841538f0a19e43e9814b09de108429085e504121ddc0c88e8b02261b442dc889f06fe0f044e781531e251dde3bb894911ae15e452d80f915120e6c5f1823f976e2f620a5c4ef0f0a1f4c33c82091c5a216c0a58421122a05ec5408a9714ba2a5454f8a99179a08fc36b893112562cf42c48c4316c612d453885370b1a35c42dd8b0313fa27841e0811b12d6236248ac7850fa613bc104814b084224543bb496b86c2376a0a5c4d10296064242dc4ef00e601c43c287d30cf20824204800d022606440c28c5910b6232e5488d1d15b2290c57f85cb05ae3942277c7d30f0a0824277860113360e940b5816f02e2227c1c28b5f0b720efc02d8141013e25aa277c7850fa619e4104814309de10844be83f7147a00344d389cf122a05ec54b8a5d152a2a644fe8bcd0dae198c46549158af2245246bca611e323c8455988d7190d24565438a8501f22a245f18f17127913be104878502861f4c33c84ef12fa07ec51e885b939e3fa448a857902f62a5c52e8a33179a08fc1e5885a947b3c3437b8cb904c6227c2e149159502296c5188915176a0f2c1cd8d550b7a037c4fd85b513be23c473f497d86b215e476b44ef8fa610820fdc185027a170a0a1c06f023216d42dd84ef113e35e42f18383028607ec4b5c96b09ae0074128496b89a6093403449159502296c5478a3115222ed446bcbb7179922be3798a94908b28f4520474d8e9a2a42104c20915bd204616f8cc48ef308ac113829903e91dde2bc8a8e841319e41048ade8eaf01146d142cb94c220444f1420984121ddc16586110af2138e3c38a948597184464c420984121dda15ac93d09d1082616585e505ce08243ef87d5056a2a8454d87110f7224f45ba84e31da10ad62bc87d50fbe17941738a4715162a4438887b9127a1d5c5ba8a6f0fb61de478a860111020ad23bcca8f072237947bf86d11acd0ad60b8816f05ce3c5415a835506290d6600980170ef108267f682cb06b222bc173820903fe21147f4888180861a84641860102de0594474484585ce2f544228711110122de3e68a9e9167004c00b8015116508261658209115e1f344be48af84121e145474779802a235a31dc31f180e0bdc0d38cd08aaf1c345444359859608241ac87d914a90d661658359041217943e987d914d62a7c3bc8ad886b308243ec8a8e84133fb445787a30fce22bc104878705b239544bd8f310a822a5440286e10aae3d4a104c5fb05b222bc17388b718721e1c5458a5b0f462a1431d86e10cba3fa47a98359008611343e184af0966082427b8084916f26344ac8a8115160b9c7c589151efe25ac544893112661b543868c430446123c60b823312be22643028c45193122be3d188af1faa1f4c45b48af8bca1f4c4578ae90a8225ea574c7a302f62a8472f8a5c915f0b642f2859714b62a444df8a8112b2397c2748e61078e16f427385d1127e24f43c18b7510d215345d58d0b01ee202c2dc88310a42041c0a4860085970b2c56f46e58dca06bc5a84723873622ba36fc7230dbd276e1f88ec8872b0e4c1ca49cb80863e1a33dc9db038502ae16b80aa876305c44e541878eaa061a0dfc3b1037d177e2ef867a95b70ccc77741fb823607ea53ec97f1f41295e3398dde94a3364463c46ad863e1ab2149c29315cd10460148410949f18945d149db805a398a157c65d055d0a1632e828480f701ec72449d180de3d824e5c06f1de9271e6ff867893830b9c70341cb8cc6072a4dec5691fdd26ee16c8dea8ae301642b842b38e8a0aca0c3c63f030d26de16c8fac8f931f246dc49ab86d22c9a194c40d065126a61738aea934701cc74c499d8f2e3a0a4ccc4dd1a71111e2238d86932709f44e0497b85b2172c6158c1c8f830d7470a43cd879a1c9c3e049778bda321a4b9c08b1f9522ae6158fdc85971e14165488185b2220452e85ed115517361e38c2d0b9a3dc2493ca8114b6277c2bd8a309103))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3864639429d89a6392a131c02f053a17f41ff8262853b052c31c829c85970b2c50e429d805e0a742fd814b0d7e1a1c00983fd11e91afe00a8f490e922402343cfe9005e0a742fd814b075a1f0c75b43ad8e9201ac2448650853b00bc0a58521075a1e7c14e45d58c261d621d6c14b005e148400c811b1656004c2dd84d109861f341d6452187fa3a5214ec521002a052c017874705391486017814b056614841d98e95002d14863a3848d0ca110de2ea86be805f14843ef802e86f701bc42b4207978a0052017c787005e1a1c290817102320dec3ed85e5074a081c5af8387099610dc02086c70b7a1c2c4e784210de7303c3dc437b805e1a1c0b8852102961bcc03780710ea200741bd8c7112011bce017890b0d0f1e7c34346b58b5e131c4c146878296232c0174521805e052c37986870fb22224290801d178a005408c8171074a400c3c5889f08ce2f9a290c14b005e1bcc34388890fb21e2c466872b19f6115c78581130d6a148437c82b28d6b0ecc35a8eb6919b052c01786f3119a242e037811902e2215a47ac64d1749233634388cb8c02222629285290ca114860b781710a41215e48583848d6b1d0412586cf174a134c01f464d853e0a8c32945e397ba2a2a165ca85146e0b2a22bc2450dee1b221bdc01d003201bc1f4875117b5053e08d814f165500be0a5837b0d0e00bc22b8bc511ea01c45e881e90fbe10222efc64f0ef5119e02d888888af052c1bd868711ea1cd45ea86510b76123442b43c994522b3455d861311950eb66bc85e304a205146da437b805e1e141e488f50782052c3c58e3114e21e1c34184670d1e1a3453f83ad06f612d41c784571fc62334309870f02850dee0a5868f0f0e0dec326864b0a55119e7168e3102962f445ea81dd0b6216f458084578d0629fc1d6838f0f4e24ac2ef8b63121a1ef422b86b486f71e2c2d885bb1af20dec6e4440b8a46147c5f443c991ea01cc017814b07920f94205852317aa147c6a5440b91ea052c3c28a710b6216ec6bc81130236017c036840b08ce12342254a7182961e1c53843c9829600bc47a87850f1601cc03884090f0e29c4205811b165635e444f83c894e3060c26888d70b61053e0a78c2491eb00bc0a588f507d229c41d948f591ea29c631c814a91eb1e14017814b07661e2c59243b397922e2c47a865282871adc2ea87ba805f00bc0a58687028601c40398735053b2efc7f441438fbe052c3438143178a0054131c1190019050e3ec8f2902961a1c13182b3053a050c2248bff0b761cdc08986530bc60a6427e84f50ef50ace01e803f0cad0a762d885b502322f24224803e84c73ca4159872b1972253c0898b7082871f646bc814b0d0e195c32887371c22094408c878b113e0e02017c14b02861f6c7948263053a1e1c1d9840b005e1e7c5e8402f803a00bc3ed886d03ba3b3427a8a711603122c7544a7194e229fa205c14b201638b41d3c48d16010a76131814b02861f6c794840b0f0e2ca400e829d0d1e1a3453f82d514e22f6c1be82a30ea10a7600e814b0fb635e43c38bf512020b543278751053a306c151837d074e2ee40e24b298816052c0a187db1e52402c31c8bf50df312247f4440b84c6052c0a187db0816235c31c82b288171f6c34082b30df2081a131c14302962cac1318be517e2402c20585b096332a6456588cd1f1929c61d6838f0d060e1c1d38b191256177c5b1890d08ae2a045458ded151124365388a791bda29da205c0730a462f54261851f17d21a3c7668da90cb1098e0a187db1656052c2d885b50232098c7bc840b2016135c3c58f4b00ba1e1c0e2868f121a2d12205cb291eca0ea41be426382862cac0a58db904c60ea4642803d007e253c035865708163fa20a1c14300e601c43c3814b1fd21a342458bbf0a3a2ff43c28f29180200740178ea8980338b47874bfd8286052c7f4868d17aa16c2356c2b70d590ece0c183b311ad2fc603980711b3216c251bca1d05ae28da5f2cb2b0e7e36e463f806c82871e1c0a587850f163ca40a18fe90d1a2f9446b889f05660df47bc8bf5048e363a5f2c14b1fd21a3400681130f0a1e2c0a18f2917e23de45fa8b29091200fc1be8ca31cb90ace79482b319f2005c00a803f17c92fd632b8651054e1d425f8cf2902960acc6dc8fe90d1a2f9401f8c7f0e8200525f2cee516a52f763878a889203194c0f3819b12023ada5edc65916a6066c4804bb9977230e25ebc35518e52f2632b8e110ca12d1634782d5168a2f225eac5230a3e19425e8c6530a4e195a5e4c2d5007a195a5dcc6a106c2384a5dbc11902da00325d6c35515d12e8e2da85bb1f462e5e28f84a897133dbc1be838504ea366a4f4c9e913d92da613e837c96a3186435c4b3d8f7a2edc3d442cf859e09ac13a837c966709ec0e145738ae6017a598c27104fa0e0a594cb2b048e08f47b2806a915f22bc54b49e993ca27a403e89e2908b290c4228a38964f0b5c18f896a85670acc08c8f29200601a2159c06f00e20aca592c07102852c8e50f8a29144e39cc50e40f981f22a1a590c2c7163f077c1144af58b962bd2150c2a107052c6e36b8a20843724ac5b1821a96331eac3d488cd0dae3c8257acaf51d5629843d38bcd15ea1b5c50e421b843640243de421b990e086a581c4b1095e13cc0424afd9a1a354a575c5bb1cae16d2574c3f71c4d) (ReplayFast.packedGroup 6 0x124c2aa83f30b7a3acc2ec8ad50e06311c49889331256310c40c8057185e1d94504843914a60e441b7847d0eea100453483bb147e301c0cf8f6c88fb1d2434881e1057e0aac3f5826d0f82256a21cc789093a316a1f9c78900562adc5128ac9159e316c5bf84930aaa11f4529878f15aa3cd449889331256310c02b8c2f0eca28241b7874907e50dbe1c88ab7159e1b4c3098a9d134a25c45718ac11ff618c4386836f0872116c31b889887e71e2462d83f316fd11f63c4802b144a2b2455b8acf0c262a7462d89cd16fe124c2aa859706d20ff43c78ad50d6a1c2c3a482a315c62b04248802706fa239c483838708fa37346828ffb1d96116c596885f11411ad63c48ab7159e1b4c62d83fd15aa26bc30989cd16fe165c35a8ae315821c344ad802711ce241c321875f08f214b42b946b58f12316c1fe85fd0bf62dfc3e186b50fd526be3098ba51b5a046c11684b506fe1af41c3822312662f623e1c8c707e630044dc8f4a80571f0c015426f8c0a2d344cc4209956208240138ac280571e5c01585d90d061c0c2fd85d7010a16ac75985bd0bfa2dfc3c489af00262e14137844d137a011c4ed844d12b62b844ab8b2f16522332597c2bf03c2010c1148225063a0d740cf8f5d03ae3c42137c95b016a09bc594c0cf013d26be2fe85fb135e2c364b68fba935f00ac2ec86830e0617ec2eb80850b7a2dfc3c489af089a118c023806b1786276e62c8ae31b46256c57080431e3636ac5fe49af8d0616f44d784010fd62c3462c8ae112ae276c5f581df18ed2c36632869b069e263a4d7c95b04df1a0c5708957119a010c25584b308f2196c34887b7135e09bc3ce49af923624845ba88eb0f4e3022466c683194e3c6c3f78d50893b1e241fe89ae805717f42fd802b093918de30988cd0b2500ae3cb802a89db11245a143f38d22364a015c02b0bfa2dfc3c4878f09da2c3422689bd1e02044404e83f31396256a1f9c6831e360fcc570866b15de2cbc31b43f3863a32c465383f306292c36276878908352ba65658613157113b63c78683005617f42fd8b7f0f1213b42318a5700d62f0c62c8a7f12b62b844ab8043143f2fac63b44ed8f1213b44ad49f5943e2b0a33dcf4d0add1996244844a89db00ac2fd8b7f0f1215bc7a680bb1c5e13b420080e503d6077c0f2803d0d4a112425444ed9c5e1e3c34187030cca135c02f801d089212a4255865b0086070435281f31e36196448d8299053e23745ba827f09da2f22332ce2f0f1e1a0c263806b0b86079c329865b0d223c6c0f98957123623745ba8bc91bca0db22e1cb430ae712a425580430d4912865ba89f4805717f42fd802b093b25b46e5402b8f2e2ca41fe802b1d9a10a62e1857280570ff43c48b7f08d200ac2dc84c7070a091c035841b92b602fe05a856e80570ff4594805d0cf62dfc234878908362b8c62c878f0d06308c2fe85fb0b5e046c015844b161a01ac1c383791fee02fc78d8bfd03e6111448d8b75194900ae23484ff0a5a016c5718c590d0611e424e8e390ade00ac57089570f6e2fac250837d070e10942148ae91e362ff447a8a0489431a0c116829f052e089478d8bfd0cca2812214c4250852369220dc78f07fa17f42fd8b7f0f121fac35a841b09ae3b3460e441b8fd6017433d8f4b00d6046c5d282a1053e1094214841b053e193432c84a11ead1ad623184890cb2112c14f86b498471e3c3814c1d9b5a30040354abf922e2822172c2e50b6d287e55f8a1f149a3a7c5584c179b7216c42da84cb021a32e475740ad8e5a115c0564b298f1e2ca2607cfcd06e92456365826b0ef518b6207862c8a2f0fec48a42758236053c41c85bb0a2e1dec13582751b69245618281d516be1cec39c811912291e965c38b751cb22c5418b89f50f4a2b945a282f716352c362fd85fd18020ff4150811b06fe0df42d78b0d04a1300600a82471e920df25fecab9144e2fac5054bf5822e2baa5edcbdb17e31cf477e87891d66176423d8bdd0fd60fd46fd4bdb9dfa1cf458785b517b605a46fd46778cee29ca5f4c07115f92f9e3368ab697cb2b443358ab884170b24217820b04fd2f7674a83f30fd52f6e3c48e9507e616de3c787ea862f2e1c5ba83170b6e2ae252bc0471e021c1c08e49f5841a291452589f514ae28425e8c7491b25138655b8ad51412294c51f84e114492f264818acb14161d945134bc59eee2b525dcc5fb0bfa37ea47ec8fd188e28821d3c3a7002d2e161fe88bc935f3acc2eb85d90b5608f44d748fd988e23f25bfc7891e792dc65648ab70dae2b525a2cab9043e3eda462c39b118928f651f8ad5144a28f45b38d4c96531e243f5491f923e28aa593c48909512c9603a84d715d6016c7214b0183c2195220bc177082d2bf63e5816915d616ec2248650959b01bc3e5816915d616ec00e84491a951b163a386c482470b5c1cd81228817392c6cc840b087929fe5bf8b0294e335dc18d4983866227524b6c5fb0bfa005a4a4c39b164d24362c28a969217310c5be41338bf61d0c09941ab8026005c0144123824606aa47ac70d18f523360d3895e919719bc6d5489f95fa38444a444ef863e0e2c6f28d4d0e3e24c409284ee8eb327b42c28a9e8ea329041e187508df30f0c37c475194aa29ac52089ed144e25b454f46f986162e1477346bf8e82364a20fc73f083d1a1e0f183550c73)) (q (ReplayFast.packedGroup 6 0x1e3c2d88e2f0056132c6dc8b0f017e104411b8bdb006e09be23984a884ab1d1417240458f2617ec02285d7010a00ac5bf8789047a014c39e874512da170a11ec78912b5026e4d48ae51449011604d804500562dfc3c48793047a256a129c1df1b9e1faa11ec56f1e9a134c71785c2837b1004776417589460cbc4eb409b80561cf45dc80450bfa17ec3c4895b017e15bc33d80bb09a6132c4a7805f04923eac13d8e5c808b1e3c2fe85fb00561e240bd823718b625b44cb402b8f2e08f40158b7f0f120114226846d08c605d45648acf156e289430986d30f1e3cd44988c430c5e38ec3b28ae317ba026c2118df70e8e18f459289510635026e3c4817516fe00ac022846d156e28942268ac9159e1b4c309823d0f1e3cd44988c43153a1d9431a81af125621f44998c2f15aa294c16c8a3f0f0615342a5809b01ee159c2da4175808a159c11e878f16fe0114236844d00561e242d884b51d8a108c1f9817515c629f47a789570b060e445244175805616c402288ed0a3e2dfc3c78ec508da1c0c0238650808b1e4c11e8b7f09261e242aa859702ea16f42ec8683008a2b245678ab7144a2b545298f35072224cc11181bd15c62b04386848f11ea140c13741bd8f12011455b8a2515922b3c0ba85d9047a3cd44988c430eca282449982230c261a0c015863f17ba06f42118df70e161d1c35b863d096a100c03a8d7b0fd506f63c4804516fe00ac54e8ab7144a2b2456781750bb208f479a893118861d945048691125621f44998c2f0c26294c56a86831d66095c51f85930a9a152c04d80f70b76045c71784a88137294c5128acf159227344d289711eee26dc38f83c107a20f4c11987cb0fea1c2c432881b057214c43b1404582ea08f40158b7f008a00dc04d8e2f0b5a12a408bc51f08922baa04dc04518b205d42ec86830bb608f40158b7f0f1216ec03a81bd022e026c4ad8ae112ae272c50f41bd847a00ac2dd8045037a392a022c1750bb2175c2de802b16fe1e2412a85bb1c5e011400d883909ae108c1548ba2808b05d401582550b7638bc5bf87890bb22f7411e85d70b7a011400e84d700e22e8c20582a8808b05d401582550b7638bc5bf87890bb22f7411e85d70bb616f4787843d112a12244c484a90d22094c27c804484ab2dfc015878902ea17645ee85bd04aa045c009874708462efc154c69104a509565bf81750b5a19942ed823d1c8600ac2ec87890bae16f472582a90822057c63587eb04a60ea44ad4253919a2b820bac23d00561e242d885b5096a03dc3c7868302ea2b2455b8a2515aa294c7bb861307220f0464583b482eb00ac2da823d02ea09940dec5dd02d21f2a0bacb7f005616d43c785b1047a1e245ee817500ba01640de83a716de0474359851f17aa006421186590d2207b20dec02b0b6a08f40ba80591c8601745bf87890f1e2f742d88e2f00e205a40af84d70f96007424487eb0e1609540de8c6f063614fc022864b095906f62da80591c861e3c34187030b6238bc69e856f1a6612a41d4865b1e3607040f9891b12422dd46178f4f0ec20e1c156827e82eb1e2401585b50f1e2f742d881bd022e05d20dec02b0b6a0e745bf823d005616c42da87890f1e2f741b582531c5e016c261811d1c8606e40b487cb0fd615bc69983a9038a067432581bc87530d7443c436b9e1e0dac02f843d021a005a1b5c05b098e01a408e423d8f2e1e4c11e42bf96d61e72120c017082108f60158b7f09261e242aa8597047a2b245678ab70c261b4c3c78ad504822b8c560870d1e2e241c3af853104de16f42d884b5076a0e1c3168c5284df184c6138dab1266088c1378b3e84831e2456a8acf0a42314c38587470c7a04642da85bb0b7a12d46138b3b167d08f60158b7f0f120ea475985d70bb2159c629840f057e08f41fd8f290fd63b34214867d0e9e0904787423d8f12256c5bf802b0752175c2b387890bb2314c759840f057e0dac11e874e857f1d1c04282be881f0ffc08c8b5e87e72b2c5688ab9144e3d44520436b8a4e14742b942c18b5a04645ff8fba847b2dfc1d485bd0bb6175c2ec878915c601cc0428eb3047a0ff462c86830e060dac16089310fc61ec2160cc430ffe1e747cd8ae5058218c21b5cad1144e2904561836b064a34ba160c19f05810dae62c868317fa2b0c1b58c08875300ac3c485b10b6a1e3c6298ec50f1a00ac2da81190f121e3c62985b10a463844762870b0d0638bc25a8b2b16fe15bc15f8c5915c61d3c5b9840f01ca0e1c3f583a91eca01ac60d819f06de0ed45108c6914750ed635b8b3b1e9d0dbe5138c6914810afe2908485002a06ac255402b8f261e5c3c4802b15922adc56786d30c26316c5bf836f089a0ed42de8eb30bb22b543818dab0f4e011c4658ae3126228243a48c43057e078431a8655033e126c11243b586de33f45bf846908c611343c4802b156e28945648acf0da6184c54e89a512e2165c78083b514a60b641f98ae3158218bc2ae870d125a236c46e854d0a9611fc59c8907091e2d4468288ad097d0fce3c4802b15920dbc2268b7f08c611a467e8f01076a294c07b8a25156e2b3c62d87490f1e2b5479a8bc5126224ac1e08c4310fa1d944db87eb141208b469143b5956e17f42fd8dad0226231c02f8c01070e0ed413c8ad51e962b8c7fd436f8f1200ac55b8a2515922b3c62d85fb16fe) (ReplayFast.packedGroup 6 0x9e3cb80270ace00e204ec5831e8d00f60218224804f00a43eb80290bf617f4013801316fe00e478081110f9e00f404e8cfd1e9a1e2439d8bef03ca256a007c689001d0796234805f058611b407680ef1396129c24d84a5063a0d8c69b877b18b21b440e0866917fa03643ce41c1944a294c55b8a69158235cc50440d98942246a01cc7930f2e00a43eb878912b6009c06c85ab0ad6027c06180190bf617f4009801b170a00a43e783bb1d660b0c2de878916fe033c01c8bbd0d1219346ca81c703820c5c4ab8ae104fe21dc48d89a91fea1b446e98613147e2fac4f94039801e2d0c2578043062e07ec43b8a5314d200e450440d98f12106c013403d803600a43e7811b1b5a0ff41bf84d70fae119a013c7970bfa17ec3c48f2516fe009c231878900521cec035803d0bb63acc2b482c3047606f43eb8bef01b2256a0dec40103ca0aaa01ec0290fae1e244ad80271e0203dc5bf846300d600a439d846d089a1e243e785fd007a26f452b8add1786016409a80d903e207940e2819d045a06f45048ab715aa2d9c56086631c8d06f63348f75123623744348475037a293c50e89b7149506f655c8d35053903664c3804781de03b40218362807b2dfc014873b0bfa17ec3e7878907fa3004089824704fa0efc5f78b89008e0b0c0f281d90ef60d8c2528da4804f17f42fd8789004e2c3462d40278f2600a43eb8b7f0052009c2d480d918b21e2400785db0b7a1f3c2fe8555007a06f44b889a5159228945298ab715aa2a745b88a691582311c16c88ab0a9615346b9893114122fdc0f38a3f03e2256a0f3c2d90af613ba0dec0d90b7a07ec0f381f1131e06f20f3c1e712b507ee3348f75062e246a0f8c35300862c820f3cbef130e15ac03bc9cb06c603ba01ecb85004f00a43eb80290f122dfc03b800f0f9e009c01e81e7144a294c56a8b71135240444dd403d80521f3c1dd8b7f0f12100401e898f037a0d9a01ec56f1e9a02ec07284ed03ca00f40ef84a90382131c3b8832b00bd079e0148789001e1f3c5bf895b0ade02847a684ed095e010c3d2866912363dd203bcbbd0d12079c1d640278ade009c69984970541009e1fe80290f9e02ec0138b6d0541009e05d80a107fa17f42fd80290f9e2dfc3c485970b5e036400781fb03e201ac5a18c01095e0e1c65180431fee19a47ba89211002246c5c38c5915ca11141208077004e34d41b741f18f1200a43e783fd014207ec2d7801d086207c422541fb9592289455b8ad516e22d9c5608bd91262310c29b8a0913a228fc4d482d71a9907c623c8c5907fa00a43e785fd0bf6165c0f889a701ca19a465881c7040907c623c87890b5e02ec05085fd03f60ff4014873b0f9e2dfc24985550b2e08243348f7503e20d9448d8da5170e127c12082130852017c1bc8af084272b943348f751242200403b891b18b2136427f86d104262ff2120ca371689084e5ba88dd18b2084c6c8863111fa116c2e8889d048101de4d9807713610906013880f144206a4502420995ca31640148789001e02ec05083fd0f9e17f42fd8b7f0b2e0b1c0218da30a7a10a41c38ca3044a071c102820915c2197c55e86d7158508263db88ef1206287451b8d4c840b1e7448d892111d6191c4e4820881b319945de81e700d500de51e8a6880571b845ac40298f2e00dc0158789005203642b38255161e3e142da40d980522dfc01b846908da00ac3c485fb0bfa0214009817b0e8a1e3c2b6893b0b5e027c061824301b2033c12986a50ead0366236878f08d2021406c8ae1089a090457189570f6e18441028da3008607cc48d858311ba2a6c7d98a9e840b011c10286d111c22484499879d064a29046f28a2a84e3010c6d14243848609bc384827704e20aac0e381e103d60b9465382a90f3a2b84335832f8ce6281a154ce59123624645c38b13061a247c520426f808e1934364424397160ecc403865882671b8451140bf956a278c50085b3121e2982014cb7f006e11a4231846d089a00ac3c48029017e2b8c099878f0ace15b412a85b10b6a2f4c46c806904de3a4c0af81670482090c3e5870b0d821fac4ad80ef0a7e0ea418e8425085607cc13f891b1242067c46e8b75170e23ac4fa829d130a2d5434a8ff0853b2ae44358a0a826704cc1974241959e2adc56a86e1048109be7e48f7a817f2dfc234846308da00ac5f88efd0e7a2c3c74983b3100e2d4a014c78912b61e240158037089a2dfc2368463008a1e3c05f856d15c617f42fd846904de29fc0148043002a09243a286c90da21c2413d82411fa607940f9891b11ba2dd44fa8eb5120628746f28a4a84df11a4231846d008e1a94384827b00b2101c71e89ca80a717f42fd80150e8a014a120cacf144a294c55b8ad515823ebc71d40bf8bf605ec11b896918b501162fe85fb0e7a2d4c5dc894f09322f0a01bc7970056011405f8bf10bb2175c7598b7f0552090400d839d006e0a743a1808504dd0a7601587890b6e1f2c23d83f50025090605f802b008a2fc42eb85d90552090401b8b7f065e0214254847909661e243c98ae31d6616f4239829d05621c2c3f5836b12b6010c29f81f305c90e7609988d900250dae48d892116ea23ac4fa86430c222ad4525896515710cbe03884d11c950b962708ace848300ac5bf8133046e236412042a980561e2412a40bf8f2e01142da878d16fe))) (q (q (ReplayFast.packedGroup 6 0x3c2fd85fd12fa00e6007803902f61d14014814b0fa61f543e68081008e021c7f48feb139e1a3432686c90f161b441068937100615e452e8a33153637a44fe4087801e052c3a281eb1cb5011e01c8029001e052c04087cd0faa1f4c3a2817b148e2a2c52d8a8f13f6021c0f580470ca6285c340833112a62a12043c00f0052052c01c87d514b61f4c545808113f605ec52387cd151e0e2c3a28a3111c60b7c48980871121020634786be807300e43ea8028807300e43e9802880eb172c7ee4055948e1a4c54740538712208201cc0290f0e003c3a58039101200e4007802904c6052c3c587491fd21a3401f8e691fd615e450c8a5d152a27f451983890da60f0c65e4039801e00a4131814b1512291c3c58038808f0d2c145403994b61d2450b838900721a0432981c703d6078451888e30d5a27ea01cca1714b61d2454286130da600e4537868d1cd2296c50b838911c632f44fd803f83c23a5a01ccbcb13f61a3c5e84029801e2b7a013c6911601003e01487d70f2e014c7598029004e1cb42ed8cb91a260ac401f80390f122dfc02a800f00d21f2c0b184031c9a256c05a8046801f009c3c48b7f0052003c01f80530e5a3acc2ed8cb9008a14ec268891480ab02b40144053804e2c3c3c4803f007200a43968c17008b374431e403f96fe00a4013815d007e176c08e403f8f2e00fc01c85b501ee009c6dc80290e5a1a8c3eb817b00de01cc5bf815d0f9e1e245128a5315aa29a451f83c31efa1b44266403f96fe00fc2368789005200e42da80271b721cb4351800f008a1f5c0bd806f00e6057408e84cd0f96016408881350ee20a9403589091fa6071410e8292808b01bc03983b31df900e601487d70f2e009c0148039008a3acc2d4857080732dfc01c84630f1217f42fd8fc0808b00a43e7805307762dfc01c84630bfa17ec013815d0e5a15b408e8045010201d40a3806b0b5e092436740458052009c5bf815d023a00e42b687cf00a60eec231846d0f1217f42fd800f0e5a01145128a53156e2b5453482d900aa0cb4266806b028e37d40b980c3019e26a437c8a3e80ab1b443b885131262206448b8a090d7e09c2022c029004e2dfc0ae811d00b21cb405b803900a6118c23687890bfa17ec0078045065a1dec26686c904de01ac0e184a51bea0154067822515ca19a40f989191626160c7de40458052009c5bf815d023a016439680b7007215b43e387cf00a60eec2368789001e1b440228019022201d404f81c30b72030c07380e9019e1b0c1158ae50556071c154809d15c101165bf846308da1e2401487cf0bfa17ec396804500d6092410081bd0cd22c5406c81f2823b32e47e140b78ee60a5c364405396fe00e423185fb0f1200a401387cf029a05ec11b839d12d100e62fe85fb0f122dfc014800f004e1cb43e78039023a176c75980530f2616a465c82b10ae21b2c62d8d0d1c3e06ac0cc826b044a02da08ec7890bfa17ec792803f804e1e2401f895a80eb044465f403f805215bc05d8cb91e3e1d4a01cc5fb0f1200a401387cf029a05ec11b839d12da25a2013c797004d00de334879c804f00a43eb8b7f007e11b401380290f9e1e2401b89bd00721ccc762873b0e7216c42dd8075037216f40f3823d00ef010c0764039847a00fc01c85db0b7a00dc4de8b7f08d2118c23680270f1200a400787cf0f9625440c2807708020c3c44a849b094a010c29581e70b5a3ae420583111be901de3538b2500ed00e63c4895b16fe009c01f85b111da00a429d807300e216d407b851f006e1f3c236844d0f12003c2588043177e3dac01c866907823a0c6588d3d0f3a3ce448d4037807e009c0148789006e3b1439d87390b6216ec0a78119040900de5bf803f08d21e240148027001e075401b85db1d6615a40f281fb03aa00a43e78f0901b62cc413a4037804e07541b48b7f007e11b4226878900521f3c00785b10b6a23b428f8bd50232044c29d8f0912b601dc25880a10086098408e8a2516e228fc16b8036823b2b94334879d123623745c38a4f048100fe01487d7007e08f208bc1e31d7100fe3c98b7f0246175c2ed85bd007e047401387890052003c3e78117026e225420187cb0e661db413881e6826f14ec25984a90086122c0f3411796fe048c2de803f0f1200a400787cf022e1ccc0f380430eda12ca08bcb7f024616f401f811d004e1e24014800f0f9e04dc5f481e7142a07040b481170b75070601387ca826f10143e54123807e00a4013878916fe003c2d885b50ade070409b81690f961db43998e32807f00a43c987d70f12256c013878916fe00a40078123007e04640f285bb022e1db42544123829e046c0e085ba807f009c0148b7f0f12003c08e803f1d66145c2ed85bd0f9e081429d84b30952036c4ab8ae10086122c03b89a90142048c69e86690f3a2ddc47e4205802e18f41608aea83cb0ffc3e5403f8b6216d459581191b32070400a84d7007e06ac29e898a838314ec5cb411d8f1200a40138b7f00e601bc39d87d70382176c0f286a3023a006c2808aeb026e07ee4ad8077830a01da08ec7930f122dfc014800f0e760704037802703ca392c2ed811d022e19442de87d70f9e079c50a895a83cf07ec01c41e58052009c39d83fd0f95048e5128ad516e229a451f89a90245070601380290e7601bc2da87cb07fa099201ccb710381) (ReplayFast.packedGroup 6 0x3c3ef8fe900862204464436f803601c45fa436b95d22a3c52a8923144d015616b833100a90d9e1988b07073603ac498436593d227ba19ec33d13ba260c4eb433d867a0cdc19989f6867b284c19e89f086b31d0c3a2804486530ca41bb8a1280eb29ac03a8a5a869717a45414147954a150c54340d3838a29244f08a1914ba28cc0a38bb2813f027c034403b81a600ea197c92f15450cb65ba887f0f56168c1c380f707010cae50286d7140104ee27e89930275082e1058650862f286450d85ed001e28a2188c529019d0c3e292816f00890c060f1868b0c710b961a98eea85c31cbc398804485ab197438985050ebd01b6038806c85a31fc42288b1c858f1b2436784f109a90b0e1a68b9282d30e0c1be816908110b061ff83fd00890ade2f48e7682770dfc588813b00bd0ace766837e856323c40bd42ab8b820aa641d8874854b186c67542a19aa601bc44f4213836a084c7d8428389e23a6c141429d87d20df214ac73f0e820112149c3e900890a2e3878ace85071b04328427f95ae22e43f28ad719da1a2c395826d00b6256a13ec72b0dea1dec27586c6821b04342dc427583c61a2c4a54271951a1714555426f8e6e1cd4022426d89162d3a132c00f1525098613582d084ab069c0038d7d05ea04bc305425394da003c52f41178802100c08b8044806b20f44954033806600d46e9898084931ee414a87bc848f14d42e083c48487100c02242418aae2a2a036c073081101ae2a485a280d301b40358069008908f62bc8a928477010c6ea423799062c0a118c6e110e908be2f484e8844b19cc7a1421d974e1c942878648843309dc169412d866a04b2109c26b04490116022878912f908362f98bfa84173a9432b420989761c7435b420596f21e72100c5ed0bce290c0078a3483fb24146ee41fb870e1bca0fcc23106e107ce62a8ad883cf2a7c2e08a9283cb2d8c6e141b99a3a003c05cc1b901722a020e2cd1b13563e9a0e1cc631481070657f8ad8837b2a8c55686d7154d06ee51a83cb14bd06e605c8c80836f29ac2e28a5a83570e2c3d6418383be373a0bdcb5f1c460dfa0aecc6d1f4e1eea0a3ccdf1a7d03ae0d6866f0dc22412073cb95155a16fc54740c5873608ba059c68f0d0d02c60b780ce80b7010c1ae8183059a3c0c3e08d0d02fe016c13d826d04f21074105405b808602cc166835d1e061f040ee805b178e060c02f81c301620b842448465095a1db434240b186ba02c4062405b80b6017429e81c308d61bfc2ef84ac81c7003c3f040d986ba010c06c822881670b9c33c80b300860d7407880bd15bd033e2ff800f0c0103360c0876881671e5c0594009801e0022059cc89016502e62a18541152502ce0668043016601c40bf87951bb202e400e8e1c81730d74059817f0ed20334068804306021de2059c0cd06ba010c059876902ba02e471e8487028e006406781f5085a08a205cc15d019a0d7402182c50f8208a40db81df01cd02ce066835d008602cc05c80e301d602640bd84af090e38f406d8197858a2c7a0bdc09908c20edc02f82c902f503361ae80430d22060c0668e3d0916057425880b30a3a2e4406d40cd8d220d740218e6b019a05b40bf80690ed2122405c84b1095e13cc1db821900bd060e0f082c5045105ee0bd8229085e0c440fa417b80e601bc1628229171610ba0aec35d00861da425884af030213cc1db81bb00bd039e0fa807300de039a0a7c8af1541051e01d80eb81b606dc0ed822681cf11cc00d80da818b03340bf80ea815b0e6c15b8d59082901561cd83cb179a04b449b881917ee200c17a81f919cd011e52989bb144900e63c4814a80532b7c3c9802915da2b52014c029081a17940078597008e2b645658ad115722f9401c404780521e3c80780470cd611ba023c46f008e10342f2859708ee00e63878bed0072184c3698b65127e24f44a08c131886205c61786311b422d1c3af81fd04be140c4cc82830771011e007838c8073184c3698c1517d900a600787e8803f041c7e540158e8a1a8a009c2cd0f81003e0148787001e00a41318039008e052c0098efd0e7a1f540a387d3003e300c00a868d0ca616d46bc88d71a3e1b2200fc0e709a2060c062841e802b003c01480470296004c39e82631dfa1f2400a82d50f3e1942009c0290f0e004a00ac00f04c6052c3ea86c48027007c3e28015028e00a43e98013001e098c0a580471c5a38c402a807102ba2c9473c8aea80ab00a43e98047001e051c7188e2d003e005434180130faa01c4131814b02ba2c9457580f702be02b43c587a11cb223c40778054815b02b452d405580aa053c3a8871f1c1d05763468b26829f29245258a55199a1daa00fc0290026011c00f40ad94ca291453086130159053622482d4803f1f2c2018071001e052c5668afc8027004c014800f029600e43e28015002f1a345df4015801e3fa2009c029001e052c01c80470f961f4c3858747003e004c00b80150d1a0aca0a3c7cd005104de08c8aea824719fc328411d8726174c1ca41119ac21f2a074c19b03d9039e77e873d080637ea06cc7c1032e07d205bc10706e9007e009801e813b0274567832f1569027603f88bb1411020e0418acf156a19c453c4083813a2f9c53d401f86b2005c00a88b3010622d42ea801e815b29ac51682df0ed6297204ec66b0ced021e7178ef8808f)) (q (ReplayFast.packedGroup 6 0x273220fc59d1105106e5ba8d62882318a443843f7801e10241fb8ad68813003c0dc43f78db21f821c7c4810a16143c2d041f3908606ca0a0c1f30f562b62086c14502820434269809e87031a6c7ed8314828f00740a3430f883e1a0c1c78e67163106ee3dc81bb0f750aae2d186e10f4e24ac5b18931117e1ee43de82490e2e055457d88970556137422984c08557232c2b2808b1a4106ee1c081ba848308c44858930828f1b24366852309a9045e1be83f907ee0112026c2d7103900fe20f8117154222dc08b841f154208dc0a3879f0e161f5401f8241146500fe3c5811714ba00fc4fe808714320d9c271403f822e297420f8aa1001e2a4c2e08087046e051c3cf870b05560d84021803f0cf2354c3288bbf129207742448e7b00990aae52e8aa113c21e2c0078a930b822864211842a822f045c20f81b98f12108208bc79f028e08dc1558e2b010e107c3c481170faa1ff208bc679001e1e240dc8117085624c43d982d70f06102417386d50c26104208bc11717ad0aae155841f0f121c043fe42ab9c5608dc0a38087083e1e7c385830f140a283400789ff055609044f942ab8bce1b543c589f105ae0aaa187ce2b010e1e2418786d5081315e4544430f861e1e2c7158087083638ac204800f08231e1c208441b86ce19e2208caa3199628dc1558ab2881701cc03780cf0a411026715840d13350c3e715840d0f461f9c11b81470f3e1c2c120ce69177e1e842018e710f9508de3c48fe883571b5443a41878daa06aa0a3c087083e061c0a387cd0811051e043841f030e08dc3ea8146846f1e24043870d101209020a3c147121a27920a3c087157a1b5420f8187001e10e43cf870b0cf210441b087890482051c20d840b0f0e010c62c897b1ca2293416b8a3907f62eb40ea8315061e08da20dc78908511046501808708360d9c3c38410835737a467281aa88732cd42e0870d154910ae5e69005166910a62c4824088470ccc49a893711aa200c385839b02f23b9c20c83c10eba1f2c2f2860e883f021c3c4870f1012178a20dca6714ca1c34531424184822a1a208cab115661c3455a440f94be17045354187830e2b12205ca750e1a29da204cac315a21c345654407969a1302202c72b0d9109fe312879b1896197c13f8ac487fb1c3c6d042898ebe1d9c12f82890fe5094e2f385ed04a50fce057800712e50fb63c4826287a707fc1ddc26305a10ee62e3880e87670e1c1c8837d05a102ae1c480aa86df380c168435b926224fc65686de855717042a482ab0d6239420dec93d12ed06c63d1834516e21e243d1834516e206f40d886d71029081e1ad836e83cb0f3c65541c39b5e1eaa0e0c0b501e106f63d1834516e21e243d1834516e225fc3ef9001040e070c1d981c107da1e2c1dd8af5037a079449543b392fe1e8c1a287d316e10d162c183b8840f081c1dc432f87f20dea103c58112fe081c39a826d07a5081e1e98345040e0ee44bf868907e60d5c18a832f07660fe416843f38f46160c5b8420792fe1a241f9848b09120d1406882071ff10fce1f980d1068b0d142c283b887e725fc344826f0ca10f2629d84b0804f078c75d868918e6211c0b6804504de0a6c5908027093e1dea197c7a3079207041dc85ed065e172c3c483ec865f25fc72f87df200106c63cd87a30f120fb40a581bd0b8a0f241978a6103620e6c760432f8fbe25fa0d8c7a3038206c419786f287931f4c4bf43bb801e1e2c131802f067f07fc168432b84de1dea0d1c1a30772068c195833f16e215f43cb83ec87732a6436b8a94867f0f2419f432b83460cac19f868307720eea1f6ca890dae2a121e9ca770dae29ca0d1c33f0d06282c0d18a2707730ce41dc41a3867e1a0c3ef81a316e10f461f683ef00890cfe19f8a0b07a229aa19fc32b07a6298419f83311d810f4e19586d714ca0f4619f83310cf22dc21e4c7df0d050eee58d8a1c87731f7c5b8434593ce1b5c4f141bf837e0d141f28b931616006e00d81670031006e7eb816700350ede0478440876b2e9c3928d5a875b386418943a78d2200221cec1a70c6504b61e5812c872b17d41e787bc872717dc5bd436d83c60c6a168c36d14a629243c4894683f33484318862f034e0b42084c2df0fea1fc440d8f0703f100ee01d8109013d0b4e01182d281a71ed406942d58c220b52056c3310159082630c820886f704541bd438d8cba1b9208fc73d0d8d043e0b78bb680d3043c0344109821201a208ac11500d102d605a80688237046c034401b8036047a00cc019023d035600c80d481b7006406d41b7836e297a00ac07300de033c00a438380862bca1c0c5f314660f2c52e43798d7e08721bbc67914490ade7ca8f96843b011439f8bbe8397179c37e800f1551056e2e082b680f7198c0e6884d10ee239c49e820302b6072c10e807a864f21946eb4299864e0a62169c5a30b42049421a8b1685330e6c16b8c1884332e8417a40878f121d2a024c22b044e012414c82d3043201743668e9b010d09662bc885281ff2264450885518ae1fb402882590bd6154407f436f817a0582194c32913b2283c1998a2c84030804519436b8f1200be0a58c391fd200bc385803f06dd00be0a5800f01661e2c1bb802f0f0a0daa1b7c68f001e2efc329865103ba1224034888106dd0dae1e4815d127a2dd4446836a86ef052c3478c390f0a) (ReplayFast.packedGroup 6 0x2dd46f283910f56139c0138267004a10844078075134a0b640a084090006220a000cb7507221eac2e88b751bca0e443d584e7004e099c012842110d20b643fd880f102620dc420885d000a07dc0a088830002023c0018007031a0dc41ba83d9020d000e0138b751bca099c1c887ab09ce1084012881310ba203c42087fb106e21a416c81b317b23f2c04a810700ca055421e40018002018c00181b316ba2f6400f408f804e2dd46f2826707221eac2738025084210241dc4027970e0b641c882fb0046313c030842110d22dd46f287ab09ce04c405b8625011e03843fd88ff106e20ac013833b11061abc1b8837502aa022c0948106804f10840308b7507221eac6f284e7170e0b6417d8023016e189409880e111fe023c11a807510d22b5c0138a3f11060f540c9402785b201d41c88b8705f602dc013811d201a27aa013c23500ea2b5c4d2842100c22dd41c887ab1bca139c5c382d905f6008c05b86250262038447f880b011e1b440538c4f063a21a41e383311f3e2eac2a38a090466022c5608df70d2e1fb4013843119a9047606e8305046a01d456b8b7507221eac6f284e7170e0b6417d8023026210840708b1d10f6047462741938d5e3e7a070cb8705b20e4417d8b750f56157c5c382d907220bec4348b751bca09741ba808b1a16055405b87ab0262313c3d180e1067602bc4128831020e165c3c980e681c301d40708a8c823b27041a140e18f2602da047c0b70c4a2e1c16c839105f62dd43d581311bca313c03a842110d2156c04780e104ba342c1ba81550b3a041c41a8829015e0cec31140e1811e156c09884e700461fec41580af06763e9205bcb8705b20e4417d8b750f5604c40118c4f016e156c047811d01c202ba08ecb7507221eac6f284e7046a108443482d9104a20ac41887fb092a09746858abb06ea0f642ce8106816f2e1c16c839105f62dd43d581311bca139c0118c4f00ea108444180b70676028c4d28ab719ba0e5a05bc2d911062dd46f281b10d562e1c1c882fb0f5604c427380a70046313c030823500ea108443482e7023a2adc4ca8abb11fe0ce47cd825d1a1631dc13a83751562022c30e861b0fee1fe441b882b10ba02dc094c011015d04765ba83910f5604c46f284e70046108443482d9092a11543fd8813106e20ac42e83f31f9617140f940a7970e0b641c882fb0046313c0308075084221a45ba8acf134237943d5833b09ce04c408e81b1156a107c35587fb1026202c415885d07e6156c0538422823b01841c88b750f461eac3c98fe280c310844348b8716ea0e4416c8de50f5632942ca84e700c2155408e85c70252313c17d80230ff6204c415885d01c20fca094c11d10d22dd41c88235194a16543d58de509ce10842e380251026217421c859d1086018437082d9110610444e086dc823b08d41738e05023a064c5ba8de50dc20e443d58595194a21a4094411d96ea01d46f286e10a2a01865ba842100ea10a44b88235151a047442a883100c22b5c13883910f5637944348b8705b227041eb82fb0ab6029c0f98883016e0dca214c27116ea08d46f286e10b2a0e4465287ab10d2064c2148a91138204a61eb8129136e10e40c68d5d10b10f5e0128b751bca1b841c887ab09ce1654652842110d20b643fd8813028220dc421885d110606cc21c809507ad10a60c9802516ea379437083910f56139c2ca8ca5084221a45c382d900c20474409883110aa210c21c81f305ee0ce40d9800707af06347e741f396ea01841c887ab1bca21a416c855b014e220c083815503e5064e5ba8391046a1eac6f284e70b2a32942108869170e0b641738c4f05f60c7419c833b004604c463b87fb1026203c41b882b10ba0fcc2ad80a7110607cc1e080b7135a3da46398d6b158902de1eb83d9032602da0f9cf9f175607cc0c9427196ea0e4403a82350f5637942738595194a10844348b8705b2165c00885c704e22a444ac898d0ff6204c407882b10ba27042048c4f05f60cec1f9440996ea0e443d585c71bca139c210886905b21024214443d91863e7a21cc39105b20dcc4db828d118510a60a0888288372a142e28aa2881f184454a44098b3a33dc0c689b6846b003c5ba83910f561e8c07382350f2625ba11ac00f00ea10844348b8716ea0e443d182d90812106c5558961046a32cc6f287ab092a2f6427385cb163a204c407886310ba20a43eb840f066a2be417b862b07e61e745c18ada88372dd45f0440996ea0e446f286e116ba2aa203ac07508121e1c5ba8de50fa6106a211ccdd1105106e20d86e117c22a8a20fc4950dd22ad20a0c2671db6104203ac40900ea2dd41c887a302811016202840980ea102220dcbe1155107ce032810680eb1e245ba8d6300ea2dd44278e9f182101d60f98b750f460b9c1b48074880b2dd41c887a301ce1eaa0f9c86916ea0b6458283c7179a1b447cf8bab045a07cc21186250362106c2028789150e052c308841f1505108e20d884e83e72dd45e68869078e2eac0948b0509ce3e7c16c8d0b08422e1c1c881f30046022c409880f1016210c42e88291062021c5838423189e0ccc0578e850ab6041c03281931105108e0c681b3179a04a41e382e706d207dc7ec90050aa6230c44780650e322d8c083859b0f7d07ce17b82fb066200940c6808710262c1c0f94421883626fc052c0a50f12)))) (q (q (q (ReplayFast.packedGroup 6 0xcd46c58a98812b0d4c0788161012a3fe20c0c13f0f362b7c4ad8ae7030a039209fc0c50f36256c573804306a62b7c05d835f01e205cc3cb813f0302255c2b78a5d066a118c3c78ff9153e079c6ed839b0782070a072c04306a6065c02281df04520b1414d80e502c106163cd895b15ce010c1a98adf083a03441b682e501e603c454b8793038e076c0bf80bd152a02d452e895708c60cd46b684ae818b1e6c4ad8ae700860d4c56f8363074e06140cb80c5008a07060688382832f010c1a9819700be1464231820703b63fe40e04207844e09cc114419788d214e4259418583be08a414d8312818b1e6c57383a715be256c1b1804306a60314022819703090316573879b12b60d4c021800f15422b7c1b1895d001203440bf8a4901e22974103878f078e02844ab8563153e0cd40624165990602c4067816501e50d8e2ed80bb06be04d40be85b51852033a102c5ed066a1e6c206839b0c120f041e58a3312b6180c1028bcd12621ffc1b1835318e62a5c3c9865f15290d8e7a38d2886bf0d4c3b4435b835a0b5c19082f511f62e1c376807a851708f43c48a8284f32d8c5da42439d461eea037c07300de033a0e9c21d1092074a0c3ca3314ba2a7c4fe8a9903ce061a10ac8a50439072e02888a083531f540dc419d80ca1f143e3852a821f043c260410d839a04320b8c3fb14e22e3a09bc1cb1535043e44b823280432d2c26d85030b220664010410d9b862fe467340658802090a020c03f051500a60d4839f18d100365648a21064a28ea004c009003a0464037810f00820fa4006802910ad0106007878f1ec500ce0d887a680131e4c08c800f001201042da8f7b0b7a17645af82450782058c0b683f907d200cc1c383af132609e43c4899d0ad61b244d4809f0e1606740868759138a2b5c55d80650409043607780ed042a0d8a020c00902e205bc014c8bd021a0102004c78900e204dc0b888bd0082135c27584b502320e141bd819b045a3c041d2838702de05942f28793001e1e5c3c7831b08ce32845708f3d12b60ea407a8009095211cc480870b06b62d9469e86731d962812004c65b00121a2422280290d063c6c3878eca86b72b5c5648d43086e1ee2145c28b15910d0e56a8bd9156d043608c837f16be132c801810d00bd0cee45388a3071a069c02880fd04750ca654e8fa90bce003c55540f5994e282407a8a3e84a7110c129883685f70e6420b42d3992e2a1a165c40f152d0ade0608ab082d31f7c3a64099991e05a2047ca0300fa2802013c099011e009a155c08f198504b604c808f02590a8604c808f06b503fe04c808f01fd042604c808f021107e6047809903f101ee04c807a852f02640478bae8513026404782d284ab023c12a40c58132023c062427f8132257a13ac0990c75008604c808f004109c604c808f1a55099e04c808f0e51098604c8cf684bf026404783e082570264095425d8132023c663400b8132002a129c0990fed08ee04c87f0846f02643fa423581321fb2119c099011e2bea10ec099011e206a106c08f0132315a033c099011e019a0f9c08f0ff506ee047881280a3023c02841b7811e203a0ccc08f1639064e047880a831b023c04c86de8313094c52e4055811e02644ae8a1913fa297454f8055146505765048ab715aa2b245b88ac10f5e208a0a0cc0514a504c6348837882530a5c130410b8f3626d457040c1811e02642e285430dc20aa43d3892b16c620f45f682aa8133030404c89a481f70d1443a40c18f1226342bc89908133160c4c84081849a091408a810b0992017a019c06f00e2045c0b4401f8092020434787870f0a19e43c58789016600cc11b821d01f6007c38586510ca612240ee8c3902fe39ec1d4401f8372007c13181291102216a00fc07106be06e434781f70f362abc3dc893d1872010c0bf841d1606029473f83a9091223c404c837f031203044e782d10242007a094c2d1015624fc49e8bf700ea0ada07dc7df006502ae58482010f71029621382290456077475640338d1e00cc024878519f61f9a019c78500921e24059878b0cf21e1c0dc868f014a0ca4055894b038e00cc1f6857f0172383c2c782d706520e6c6f1887716ea2e1c44187a91b1a0b2a055c3290372021c07d870b0ca6071c01983ed026224c45fb858f1bc6383a019c2d1038a31740198a6b148227b454780ab153d00ce047807510ee249c6f98033145a253439189d881f7021c2bf80fb127a2dd403a83bb025102960528236826304a45568a6b14822a7c16b831f041904a608e81b7160e106a08ece410f4d03ee0dd826302b902961b0868f0086122424580a50e56193c15040a580860d843478081043a10743c4878b0f0a1e1c024865303ba39ec47480f102fa0ac43f38b9d19720ef4364823b033235ba024c68f001e1cf43ea865303ba02943c483610fa61e1c3c58fe9009203860168b330d9102963c48c388093010c024408f814a023a05bc2cd06ba3a22034c06900bd029e1648470812b0b240ed8470811f26fc2bc89c280cb09fc3358ad280c7000c19c8ece804f097c14482b910c222a462b84c101f617ac2d2400385ce08d40ff806503ee009c012842110d22dd41c882d916ba37943d5826709ce1fec0a088371106018c0018007031a303a032cb750b91018e5ba83910f56009c4348f9f175606342ce8002803f) (ReplayFast.packedGroup 6 0x2563d1858d06c901563c3803d0d1a00b40dc85550b9600e402a80990f160dbc13180950916122406287b902a61c2c32982c7049607b2062c55503721e1c01680550f160dbc131828b127a2dd404382310605025610586510cae066c385873f1c2207ec14e40558fbe00f601681b90f46172c3c5857900a900b60dc87a30aaa172c35087870cf20b9c07982630516150c01680ff01e20d84021801f0fce365401980c5125601145b1883d012a10746a08b5f10ae0ac401e83be81ff00b40dc855501e6098c14585e90f0e1f7c00f80998b9615543d1830e805b06e43c387a3005a1f7c036c579115d00b60dc855501e6098c14585e90cf20b9c3c386a10b9603c41b08043005a086c019402d8a861554016801d02a6093470d893d08e601b4196402d8ef23ab4599802d013103ce168867903721554202893d0072267c47b40f18372172c22f8bcd0b1a3834495827913c102ee02480ba81db155461c40e98aaa3fa2071c11506fd036e1ca824904650336442820d07d502ee007873d0ca619442458489058e021614f80e880731e1c05d8039010a06a205dc7df0071021605a80851e3102d63c480390faa06e455782630f16052c00f836e810b04dc37087b5155e1794042836b016a1e2c18b876511b6238459c893307fa3d143d340398f0e00e4557818900ea02d43e9813719960d9c3c58316815704e400d4075807201d405580bb03ee00e41458aaf0fa60624308878b010e0c5c370865d160e0e6c498893312560abc6218057185e38ec5be8b5b0a0e069c2f5821d04660984066860d0176074c32340cd886608ec16e881c81571e2c01c8aaf0166080402480850fa600fc31f81f70312021c18b86d5073610ac498893310322fdc111831f1be2370416b8b570156368435b86bb0316187c310825b061a06cc0448235107d02ae0428039155e1f4c01f828b0b32167c30980758f0e332a01cc1890f46003c3f381b907da0b44066820101b61a7401c878b062e01d443b893d1bc602ac0e3870b12963bec1b540db87da036c16840cd87da0b4406680db801e0b8a066c789017b02cc0a540bb80ee2a5a05ac07713f9021654c80778bda179c0dc800f051500a605d802880c70d340f18ee08013160c004403d80861da4078817d01b500ae34f853d096500a61ae80cc802707d444d87310d9100263cd895b15be2b9c03181c91a5a037451982d7064a1e4c00489fd152a02f401e810b12322d8c490880112362dd446e8673035a31a409780a1044a00a41cd801300562a6201eca95152e0b2c0e680f280572a6c52e867312ba1a244a587d7038e2a84101828708b20af40dd8866802719cc3708cff089a1b6c3f7400994660b5c1928793152a010c004878f153e00f405080bb00261a4450a84b3091214b405a81dd0426194c02f870b0a7a2a6c335802a80272a7c54a8a970cbe1e74462891b14ba2dd45c382f9033e018434f801280c32a7c54a8a9b029e08c4132403d953e0c943c98a950ade018454b865f0f3a246c5ba803d153622bc11883f7152500f61928793152a15bc2de8a9f00c22a5c32f879d12362dd46238a99124a200c49088eb0ffe010c173869f142a146423c847311de2e6c00e81c70e16038401e40618ade16f40218691142a12cc28c848909ea021402d80e314ba357c329839b15421c2c10286f2801328cc1928793152a11342b680771536362c5778a99123623745ba878f153e01843708231149238ec5498a97001204c203bc44d14660c943c98a9501da2a5c165865f0f3a246c46e8eb50c66067c03b40f3864a197c3ce89191626248447582d70c8e2d841848dd3195e14440ac80cb105e087203bc6d114660c943c98a95152e197c3ce892510061ffc3c78a9f036200f40e3889b18762d8201eca9f0d3e010c192895d0f3602dc01e8a5d055a0e6c0968419082a2a840b983c1022201dc64180b081db1a7c231804314661e4c06280e300b61e3c52e8d5f12962a7c1cd8aa1068a0f2c1028b3c81c707840ee8691008603140228e7b01da057c04f40c589160f2205ec9fd0ce606b415f409582be059c07940638f362b7c4ad8ae7012a1e5c4ab80bd13fa0ce43c9878f152a2a7c33989b5035a018c48d8a4911ba2dd45c38f431532031452e834f0a7e0f9476382e11dbe31fc022826d03dd03161cd82fd11ca0284319844d0ddd02f63cd8adf039202f454a879b1536025456f80c50f1e038c0f340c593fa0ce43c787ef153d02f63cd8574812b2b9c249879b12b62b7c1a9804303021a7c348869915362a5c54a80950292107406882e501e603c40e381db02fe02f405a8a5d12ae10c419a8b6111de1c4c38a82150901025604a8ae703021a64348869f027e03143cd895b00860d4c56f80ff01e205842b7878f029e17841f8818309ea376c022898b090e3fe207fcae703021a6454a869f15361a441658a970cb6031454981f70f362b7c4ae849312b6162c05e895701fe10343c78a9f03ce1b8411882410fde36ac4988933035e069c1758783185e0a14130854f0aa2219411a82b9113214ca005c00b114103fe54a8a9b15262974758891b16ea08c469640a78e1a123c5a88d050ec203fc302409595ce060434f8a9b0d322a5409f80c50f36256c021835315be1134234846300be025405e80b512ae076c0da8221014e09ac13b8a5d028e)) (q (ReplayFast.packedGroup 6 0x2e4057830506d2039c036892b04623042003c0b1009e1e147148011109e27ec33c836715161f4c71481b90022098c4fd83670c7e0da405c834b12b202bc0738bcd000e24ac5b1839504cd02c63c5804f0f0a38a4008884f075627ec13180af0cf22a1c33180b114b60e6c1b380e715162f346ef893112561bac3768819107a0cc410c87d31b2e2fcc3c082dd05b62abc14440b18f0a38a400887870faa05a202ac7d301d9001e64e8bcd07360cc449586f316c620f439080070b46168402a80db01fa12f40d0823a809f1e141aa80b10602098c714801101ae02c43e981b90696039c52d80af06aa1e2c33c839b179a013c379892b0e1603e45b1883d0172203422b87bd1a820f041df813d05621da2058ce2900221e1c5428a8b0dc2035c13180e70f4e24c462180570fce38a40088787150a1b841fd8bd7150e184432e8e3b089a0d541fd831517ae2a1c67881c70c8a191c385847903aa02c47f4851b1cc903c60088e2a8047008c01282fc81db06e456b408d833236c2017c08d005d03a616e8236803304e400c40e5822e02ae055838481030d3c1c04069849609140408045098a268c03440c587ce0a4a060c6eb033102fe01480e502fe070205ec63105e21ea205dc0ab06f9023e1c482d91126224440c886905ee0dc47b8828f02ae022c092808e815f0a2c4bc402187f61ce418880b102d60082053c06707c502263c48a3100221e6c6fc4055979a2e7c1cd821903ae0bf43c082db0b46168437981250a1a015203cc48f041212f40534061926224ac43e883d0b4616840808103097a12ec3c18621021100861d88dbd0635001e06d882710662f3449a88d5125620f449888190f7a0f3c124839b00aa001c16d810505ee0bd42d280af034a008202acbcd125620f43de83cf04920e6c06d821d106609842d1803d12d60b74082404f83ee0e6c00887870f12213c00f8a8713be01f45ca834b02f20ccc5e686f3038624ac49a89370e4e1c941e7859116c6235440180671696106443380cd009e0aea01fc0110f12296a01ccbd5029900be044830a803f052c00f802e805b140c28683c480231e2c01f8011005a003c14585430f461e1c01c87550af228cc50c806105961dda01fc555187200b407487d50d1a1f4c02a803f06c2010c0b287cb1d2a1d1c6a9864f160500fe01680e90d1a1f4c0438011017600fc3c5878704b101560748011005a1e8c34687d3010e02ec00787d50f8a1944329848b17160ffc0b1816d05a223a42bc8186802300b402a87c700aa03b41ab80110f3e22241c04055802203b41ab802d00aa1d1c032838080ab00b402a80111da600b400884030aaa005e00b8fe880ab1f2c0164039805a1f4c043401180aa00b43ea8039001e0a2c2a185cb0f161e1c33c8087017a02fc008892b10fa20f42d084b500f20f041fd87c505a225ec7cf8e2118b101e62a185cb002224ac41e85a30b4224c402b8c430626071c2c4857905962a5c4ae8a95100a2e6403c824108760cec1c740bf8736087c53180bf0dc218441768e50817b1e1c3c5802d0faa01541ab8355017902fe5338a610482298a05ec02d001e0a2c05e8a6714c2298c50989f7035a090205ec33d005a003c14585cb017a24c449b8803010e39141cd858d017e03ac4ea40bd90ea1eac5e68133043d026636a824680ab1f4c016c055037215543c58679005a0b44131828b0fbe026422f406d96c620f43de806d0f7102662f485430b961e8c5e6839b126224ac37988bf16c620f43de8249072a16842d18d410782143407b8467041a08cc5af88991066225c02f803d024215940828589086a137416e845d0ab2130204ac5e916c620f43de82491bce168c0aa829680db09242d085a302aa143414b402d8cf201543aa802d0b9615542028d63127a24ac036883d0cf20b643c3878b037207fc692881d016602f462c828b0d5617a42d085a304ce092422181031bce184430e821d12c608da036c78b0aaa150c0ff80bd04790156016805505a206e43d1878b0f0e07fc059806c80ab00b404c892b107a06e43d185550f161e1c33c8055060a172c1b482630516021c2a185e90b42168c25a80c1012a1ef43dc824902aa1c2c38b893b052e103423340c18f4606e4131828b0bd2168c07b8ee30fcd026604385550cf2358c168826305161e1c2e587ab070e1e2c08e823106a22e4c1f28ee3076623c400d8135085e04a42c683190ed2278a02ac5cb0aaa24f45ba887f080a1eac168838704c60a2c04385430bd2168c08e80f71dc500b63c3802c807b022c0928104805b00b401e8055051602644e981b90bd2150c20685cb018224fc49e8b7510fe1e9c3d585a10b46137c0938269063216244aa8a7503761844443878310220b5c1d140c1837217a43dc87df1c6a1c4471b409980aa0a2c01e802d0fbe06e42f485cb012a38dc2c4895514e6030400f89f8812b00fc606803280ab1e2c2aa814b00aa007c1b540558aaa0f4a01ec02d0372155401e8055047a098c0e28b8d0321023e08388330465015601e81b90b1228bc6e18a58807b172c49e8b750f56162452c839b0cf100b601e8055005a1f7c0dc855502960a2c2f487a30b961e1c3c5884516460b5c04a80dd010e023c190809900fa1c440e6810d1cee258c37987b910de1ba437383a112860f6c1ee82ab0256142204cc967056d) (ReplayFast.packedGroup 6 0x122c56086110f060b642a2401b800e00643c987d714d2001c5048ab7001e02bc3e78ad507162d74498881907bd00661a9869f0086059200bc007003200bc1fd800f002e1a0c01f801b00da008c0248ad515d22ff45e080108093003c1fd8019007e006c0368cf1063a00bc00b86830092016400b801080b3001c00780af1b9e02742e08c0a8093001c011800f07f6006401f801b00da005c01780af159e00446e7809d00d1008e0078017004500fe007801907f601cc07282a3007d00de348864c802f006400b804907f6003c00d806d19e20d2417f8170802f001c00c8049002e1ce402280d112b5005e003800f07f6006401780170092006c0368cf1036200dc05781d502de008406a800912620d4c55b8ac114122894621853680931cec01f403787f6003c39981d502de01bc067801b00da404a00cc009003100860d888748033001c017801907f60c6c0f58c6b10ae03dc56a8b7100422b3c0f1809d001e02bc0348023837e0042010c007001e02bc3998c9103aa21d42f2892b153a20f40354019800e0fec18a831d0636071c017800f015e00840cd886d03b60e1400c838705fe05ac0ea870b004600dc55b8c91141228940d6815c804301241fd831b03de0b0c010801080930fec024831a8037215c00d80ba80430fec0178315068e0b0c18d81db00ee083c10b80750762008402c80ce80ef1c1c65a8b6880eb001c16183fb062a0d4c1a3831b03c60c740178369060a003c05781d50e161ce40228149004606c443a89310ffe01dc5b3807480ef1e744ba865f0f6d008e55c8023158501d6003800f015e1ed456a8ac9156e2dc45608a69192227ac3d48ecb02f224cc0e18223051a08240534069800e2b545648ab7141228940d58af71e8501863eb82cf0ef500de62c80370cd2246c4908b7511d6191407d8ac280b3146c3bd4055800e2b7a024c2a7007f01bc0ea401b90ae094402c801a805f001c2ba401986fa00641c24023800e1c2c56a831506360c74354401f8d9201a43634017800e21ca008c7eb000f005c3ea87870f12007c00380170fbe008a003c78b002e1f6c7148011150206e400382d1142e07fc00181e3127a3a3c5e0401f8112007c714878900222a040dc800705a22eec49e80030cf1008e3ed8e2900221d3200fc7db002f005c52e878b142602cc044800705a2007c0dc8bbb00aa24f200fc03f002f1e6c00f80ed002e1f3471480110f122a0200bc017005e1e6c00f80ed001e02bc2a480b30f16001c72c85790f0e1e0c3c482d2802f001c16880b301120f0c33c831f005e2fdc64f81c710320e2403d868f002e0d843c48c4f033e089c0218c74802f1e6c00f80ed00f6012400382d1016602241e18679063e00bc5fb800f015e15246248077071220640118075010e279c0308016805f001c168879b003e03b400780af0cf20e244988b5d002d007e00382d100f61e1c017893f045e1e2400f80ae805f19e40598089063e001c1688389078602b405085e90bde00bc4f088df01be023a017c0a10be217bc2f480ad0166022400382d107862fdc33c831f0f1639641c4881905ee00bc66780dd0f1209740658a810b9a20b46878090814302b405980890cf20c7c3c580071cb22fdc1688ccf01860e2440c82f7014201ec4cf80d3128a0d844018bcf02e603ba056c679015a02cc044831f000e0b441c4881907862fdc3c58e5905ee00bc01180b1177624f44a2880305f602d461c855504ea152c30a8cc8816b02cc0448679063e001c1688389177625144018bcf02e620645fb878b1cb2333c06182f7014224a403d40ad8f0e02cc0448679000e0b443cd8a95177624f40018ec280f71e2403d800f015e1f347148011015a296a047c08f185902b60598089000e0b441e180750f1600442e08a8b142e02b44fd40b380ea001c16887890cf20b64059814b0172021c0788a5b0f0e0b4c542878312621e145838e28816701d400380b30f0a38a400889c681630f1c67040758fa6001c168878b03fe06e43ec8e290022001c168878b0f12285c52d8003127a01d427440ab80060ad203dc78b00f5021600780ae80c30b7c1c586d50b8201843d6407b800e0cfa01fc03f002d01560018e2a807b24fc1508be2800f1e2407880071c55005e3e68e28800f005c3c58a170f4600f452d8263015e001c044879b01ce2f344958b631b86015200bc00701121e2c50b82d7007a296c00b8a8915164014495884f002e2a2413186130172207201ec7df000e022406b878b142e0b5c13180b913f6005c5448a8b0ac2326200bc78904c602bc003808906d21e14714801112b200f420680d713f6005c3c38a850f16184450b83ab05ae0c8412f8a8b0fae06e41ad83a1073e01ec46e8b75170e0a94441886b08b215440c98051046a228412a859108b5005e3c3800701121e2413180af0f0a38a40088a87007a1f540dc8a850156039c3c58a1705ae035c4fd83210756086400b83b3010a396a055c70b0e56056c3708a8a81171b4425a82a8802f1e2401e83e7018a0fa439f8016807b1e1471480110f12296c4ac8263015e039c003808906d202e405a8a810f16285c16b8bcd07360c7c4a48931125608645fb8783107a03240c785a30b42022c129803c800f1e24003406d833602ac436404f8c0e3d0a003c2630f0a38a4008800714b61f540dc884f0696))) (q (q (ReplayFast.packedGroup 6 0x152039c0df018901c667c8de10d8e037c06e8099018a011476680e280b7016c03880728093012401f402981ee00a4068831d0172026c166808f00861a7c6e2827b045503de0868175020a0dda070c5f30a921aac02c80690f4e39dc72882a912561c2c38c87170c2a12d45b1893b0bf213640874029811e00a407080d102161c0a070c09b00521f44004831d013602e40688029010a04341bb82d700d2034c02c8231125603841bb82d700b20214118892b008610b40bf8359107a021401f80230a9212d440e8611122200ac3488dc481c3021402183a9007e36942a483f502de207477e8611005501f62a4803e8053026c05c810d01a2034c00480cb00fa01a407b80b901a202d401f80cb021a0ddc16b809b01c2220c05886fb0052015207bc03f0a8203ea070c93d17da01b437d8579005200e203ec04309260ddc16b806900ea1b4418e80590e06027c348803f016a01f4063893d0f722eec5c6870b05a20f0463f80e104560b2438484f70229031e3b588dd16ea220c24a87a908b232cc2a5805105e2228404bc45b0c6901f605a803f00fa124c16b8075063a1df430a8617022e2dd46a484950f4e1ea422c8cb3036e16f4179823702ca03cc06380f7012d045e3be88c1127a0e4c6568b8d1b4e087418388a5087e15da08ac4fb096502f646e8b750179044e05a8b3c81a3043474183250f2603f40684111816e1a7c16682a701b21cd402d40738d3e0b34039853b06560362086c00900d5042e3e8809a821301b40348059016a3272083c3db04190416191803482071f7402c40ff81e202ba00bc2d705a2005c03540ad80aa02b43c9801c815b03fc0564101866e00d207fc55500a903f62bc803e815b189405680fb8f1e00e2050c377014202246ba807681f307a41d64025804a1d9a00ac7810029007e6f0801e815f16e405740f58b6202ba079c5b5015d03c608d80ae81df175c05740e7822602ba072c119015d037e26880ae81bb134c0574099899602ba013c6670eaa1e8c3868099010a0192012c025004d013e337804e814b109405240db9b2207e202dc69100b502061e8808080c71a4403140d78d3e07c2069cf9b003903467da803881973da407640c998ee01da061c26f1ae902ee5138059066a29aa000c99f000224f2003c0070a5d0036003800c8137001c04d40b9800e03d204ec007013902d600383288167001c1a140b1800e350a041c0070105011e0038046815b001c5b840a7800e2d9a050c0071351027e0038edc8123001c79d408f800e3cf2045c0071bed02260038482810f001c25c407f800e01fa03dc00712b501de0038a0880eb001c4b8406f800e29a2036c007159101ae0038a3e80d3001c5674065800e1f82030c0070fc90176003879880b3001c56a4053800e29ea01fc007153900e60038a8c806b001c4f5402b800e2b0200ec007156d006e0038ae2801f001c0078ade802b16842d381571cdd003e00d87cf00b21cb400a8009000e1b1c26784b5003a003c56a802300ca324440f801f058224d460f4015800e00ac00d87cf00b21034017872d001e1e5c01c800915aa2adc5048a2519220a6401a8a3f1bc200541fd81ef1ded00e6003895b000e07dc3cb800f015e00bc3e78059005600fc206872d0eaa002456a8ab7153a2d9c5128c910c2215243d58931126e1e0c401858105b200e453d82d106a61a7c021816503a900fe0038009158100e6003840d16ce1eac4988819144a2b043088971147e026c16b8c070f06069c0d7806904c205dc1934035800e103401a8a25144e28443348cb1186500d6003840d006a3f7449888190ffe00e455b8abf14a500e63348f74806b001c56a8a551572014c505402b800e006c396803f1bc2007c67c811f096a1f3c007802b00721d6c3458d8503da2e3c1c3800915aa324401180350f5500ae00d803f19f21cb408f800f04da2ef43448b4f0582111c74d827d09d60184108802a807300e4328403f800e006c08f872d0d92003c01f8d1f00ba3a6c5a78f3c80cb001c0078ad514a63244011803510a100fe00387cf00b200bc0078bbd1abe252c32d803f15aa2adc5298c9114f6282442889311032162448b8545151900fe206800f015e161c01f891b16ea23e47df8b5c807f23e47ba401b801e1bdc01f801b0ede0a0c4a58d1f1681006e003895b000e003c057802f0f9e1b4401f80650012006a032c009000e2b5455b8ac119222a740a0861100931524728401b8036294a01fc009000e1bdc0178ab700d601943088ac1000e003c057872d0f9e2b5402c8c91065200fc563804880d7001c00780af0a922a72034c007147e153c2a885430f0225c42068b67144a026c14c8df104ea069c0d7817904c20c9a032c0070f9e2b5401786d100b2003c64880af10ea24ac41e893118862adc37b86f50e5a2a74194803f0b4603dc03281d5171e367451280491582160429b8a7b1412001c00c895a8093001c54e840d0b02012453d4065800e1f3c56a86d1001e32447288a3f05ae3ffc5124059800e00247ef404984da1a245a7840b05823adc24487cb022a05bc0718e23013d00fe5a4808b1bc1008e003800f015e2a742a4832915aa32442d0401b800e3cf4003800f015e1cb43eb8a69153a0ca456f85490f262adc00d87cf0f962b540328c9107162d7429d8931125620f42d084b5033a) (ReplayFast.packedGroup 6 0xe8402dc5850de1001e168865b081a00741828031052e01dc0a4867500b6001a029c0ed016a1ee4385805d00b200fc31f804705a20ddc00f804d00da196c00e8075031a05242fc806b0062016c03b8675000f03540294003807e02d4076801d00b201d42aa802b0c22198400180ad00da001c4bb8e67127e24f42e785d118862dd440b80b3092a2cfc0c9805101ce228449c400380060b4433180770cc2184432d803f016a03b402c80750aaa025437686eb0c56019449f893d10322fdc5ba8cb303e620ac031806b05ae220c17c85490de21e44077406380c6014a032c40d0f7a0f0403380ef19660e842e88549125601cc10c40038cc601dc33080530cb603b402c800300d6018e05f807a802b0194004803f016a03b41bb801d00b201d402e80150c7e011c168801f009a01b40588049126224ac6218b631b663d0c12487b9034e01dc390803100d60b5c2fc881d0466152c06c4049803a0ddc02c805d007e18fc00f804d00da12440588075016611646598193009224fc49e8c431b66069c031404980b2007422c837700ba00fc31f801f009a01b424880751966064c454887501660e1c05887bd0f7202341e0818d00d605240188ee300b601dc1be80f11e8608b421888db16720122026c7550d5601344958b630f7a0f0407785c10a92040a00fc0590da202b4038872b0b82152400f86c7096a168443f881f127a24d43de87ab07820e1c1bf404781da0ddc02c800103fe00c4035401586ee016403a8555005618440238369002a0254036800712ee24f45ba80a8812b0da4206804d12562d8c3de83c101de17042a48e5100e70b5c04a404d8f4e21d42de8072802b0da4308840d00b201d4056801512562d8c3de83c100ce03bc2e88549009a025200ac0590dd61bb436b80ad06d2184403a8cb30326215400a806b05ae042c11c80a3127e24f43c1827f034e03ea051cde70bf2083200accb301821bac37683690eaa155407b85c10b0200543d540678dae0da43aa840d01de1604033404786ee016416880470dae1c6c051410583c21d041f3824b1a0d03461388dbb04190236656818d0f721eec2f781068007000c43b80d10c8237ca033c0c10bd2170437586ed1bce092404680670466233c082404b91a624fc6f38249009504160a8860e820720f413381550b450316062810881c3031407040bb818a02ea011c0c5004502ce06280b281eb03140d140f3818a05ea04fc0c5013d036e062893a80b3031402c40a982b612443088459188e32cc2de81bb0332217405485e50bde17c407a8233096a050c59f8291109623ca054cc87186e24f459690068147184416c80030722034447d88e7127a07f41da8b37184234940d381d280cf17a45b187bd107a1bac37685c100a203044588233195a05540798094802b07cc41b81b70bd2184400a88d111ce24f41da8c2100971ef4046804b0465005644e861111ba0054152888308b60e74130401590fe2e1c46e801505de0bb4302877e808f0314308837700b201d416882d900060e44473893d076a3084692821d00ce08cc414885d014602a43d4804703fa24c449588c30f0621f44db81250de102a61c882d90dda030465985d1125625ac10c887d024a1392051c0c500b20ddc168839100ea02a406087a9008e07f449880a3035e310c06d40c18dda0302054c39105b21744054896a80e700a40778073015d03de04c80291f3103ce2a785c109821692077c0290566026607786f5013103a62e08094802303140084061818a0182038c6d100e206c2073c1a70c4e018e176827f110500c6031803081cb02c400b881c81870e7c0d7890480bb031402e4065818a0192018c0e50062078c06183ef05c901c63958070802f031416c80168053039c65c802881cb0b343458bc681371a4405f4045813603cc072804481b3153411d403b8076033a06ace690ca22efc244832e81a70b6c07440cb82ee0eda05bc4cf016d031e3718bde8173037405b4099813202bc014c02901ca0b82020c6ab00d203b40208ded111624fc1688c430f061d9416b80771b0201aa05bc4630cc9026e06f80f480b70f940f4831306360d3c06a40498d7a1ae439084be8053039c0878bb101e1004e385806900821c44038802a801b026c05c810d01ee00a4004807506ee0b5c02482cd007e040c04280cb020a160402a808f0f26016c34f80b701b2034c01581d90fba0164009800d015a031c4bb4105801202d4081808501960124086837705ae00a407b80b90136023c3be805b022202dc015889b19b21b2403641038136012400481030172026c02482cd001200a407b8105011e016c34f80b701b200ac0ec8619002601b2082c009013602e407b802900920414015805b011d0416017863f00120ddc08682d7007e15243c1893f1262045404d80b901ee01243eb80cb059a01d418e80d3011e010c34f80d904563714140819f04ae00f465984591bce041208ac009007e026c086837700921f5c06585f30001043e06e86c682170f6c39381d1048504160dd81b7033221741198239195a24fc49e878304c203ee0e7819481a3000c73e40498136002406880ed191a1e4c00480d101da0214062805900d204341bb82d70052034c3708231125620f404280590b82012401180b10c2212d408f802a818f031c49e40d1818a1ed403240c58f1e)) (q (ReplayFast.packedGroup 5 0x1dc06b801901560b44003806d047e25da003c007127a2dd45e685bd0b820112003c611000600343aa81e5079a1ef45d38153046608741e084130026001c2e08549126224ac49a8783107a235406985a10c1e12dc066400b89260074308805d01da0ddc03a80590006003400580c903fe198c168801501ea01b405e81bc802b103430883050eaa03dc04a85c10a9203a437586ed125632cc00387ab00960ba43c1400b8d3e02fa001c02f000602140048377003a016400a8069046224ac41e800b010601fc00d803f0046152425a80e50e7a004448880250d9d002e00a800b0021009e26e8435080e1812005c00900b200741bb801500d2000c04282311256002c03e80e48017002402e801d06ee000c00a8069001600ac02c86e1010a08c449880c3125620f462180750aaa1cf401f8023011e160425a89110d9e036c26c8025035a03ac52883a10395009601f873d00ee24743488131006e122461a83f5049e1614071803500860292005c0590dc202141188931018624ac41e8933044630bc62180750aaa0a145be8e3b034e002c036802700f1002e02c8085046224c46218b7d034e015c4998c2f0dc20b5429b8e3b050a1844206892b107a170403a85550d56009401f80230a922ea430284350f06024c00540258a6a031c2278024802b002402c8003010a17041bb801d00ea01742aa8755001e02b405880170066394449b85510a9e200c3eb806f014e353410c81ad035e069c130823510ca20940658dd68007000c0304013813200a40798b5f06fe017c0a28045015e037406f803a800700240768377003a016403a805d0aaa02d401f8015000601a404f809d01061b84336800105a2360403582d7002601b405880c51bda010401e85cf0ba224f42a58c4316ea02cc24a80510326228407380968027027c6c0806b00b2007403486e1007e02d4076810500a602e4009893d16ea1ea43d383870b7a01141d280cf052a037c5a480fe80271ef43dc81530782004a029c059003a01a437085c101c1004e3858705002602e4361813b01fd001e24a845919660662000c0590722000459e806b078231ba001c015001200fc05a80ed06ee007402c807500ba1554001863f008e0b4400f804d00da02c4003893f127a310c40c8b75102e02cc24a845919660e1c02881f30326228441580e70c6a014c03582d71106016c17c4053803a01742aa803107ca01dc1be8675045a181435e40078012017402c80ed016a00fc1bb8015000618fc02382d1003e0134058806d003a01d42aa87bd04921ee4385872100a624c440c800700d60b5c2fc878301a208742a5854d104a08dc0d38d7d05ea) (ReplayFast.packedGroup 4 0x3ffc0028011005e002c0048005000600340348059003a000404285c1046224c44958c43107a00fc01185811daa01640028069003a1b8402e855506ee01dc04e876519fe00b40134001801201640028069003a1b84001800d00160ddc07680b5001e001c03b8d8100020b42007c08f001202d4076801d00ba000c006800b000a0c74034837700b2026c03b8091009e3b1c5c9808100da07a405b8ff8801701543c9800900b2002c042802b000a000c0348377003a1844118824112560bac01f85491039002e0048005013e1e4c07e8038800f0d040808376800b001c31f8003001a001400480bb00de029c050837706620ccc395873304de01dc0458035015a03b417283c1022500163eb80090006001c006803101920ddc19b8035063a002c33f800505a202045c080f90e6a3fe42468122800b00240018007001a00c41bb800501d9002e00480ed0006001c006803101920ddc19b803500b218fc18e805d003a021c0d6804705a202047638b81007e1cd40f48ff9003e1234026865100da196c6d98af70091001e01780071d06003c042800318b2002c00480bb0042005c498803f0a921e0a005c7d7000f01ec01780090056023c00e805d016a00fc076837700ea0164001800d0926002c044806f014e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2398879 : (runProg 6 (evenMask 217) (s2398879,get4 s2398879 0) p2398879).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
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
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h44 h48 h58 h59 h61 h107 h112 h122 h128
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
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
  have good : Claims4 f s2398879 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3335,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z972,Z4041,Z972,Z972⟩,Z1578,(R (R Z2433 u107 107) u112 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3593,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1110,(R Z4113 u107 107),Z1110,Z1110⟩,Z1768,Z2675⟩,⟨⟨Z596,Z3823,Z596,Z596⟩,(R u122 Z1315 122),Z1958,Z2792⟩,⟨⟨Z777,Z3949,Z777,Z777⟩,(R Z1478 u125 125),(R u48 (R u44 Z2228 44) 48),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3390,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z998,Z4058,Z998,Z998⟩,Z1621,(R u57 Z2506 57)⟩,⟨⟨Z421,Z3641,Z421,Z421⟩,⟨(R u71 Z1150 71),(R Z4131 u107 107),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1835,Z2693⟩,⟨⟨Z633,Z3862,Z633,Z633⟩,Z1377,(R u71 Z1999 71),Z2820⟩,⟨⟨Z847,Z3971,Z847,Z847⟩,Z1500,(R Z2297 u61 61),(R u128 (R u122 Z3091 122) 128)⟩⟩,⟨⟨⟨Z163,Z3491,Z163,Z163⟩,⟨Z1035,Z4075,Z1035,Z1035⟩,(R u1 Z1658 1),Z2601⟩,⟨⟨Z472,Z3718,Z472,Z472⟩,⟨Z1191,Z4155,Z1191,Z1191⟩,(R Z1875 u5 5),Z2729⟩,⟨⟨(R u70 Z676 70),Z3884,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1395,(R u57 Z2067 57),Z2845⟩,⟨⟨Z895,Z3994,Z895,Z895⟩,Z1534,(R u48 Z2332 48),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3545,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1071 6),Z4095,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1720,Z2650⟩,⟨⟨(R u44 Z543 44),Z3780,(R u44 Z543 44),(R u44 Z543 44)⟩,(R u57 Z1234 57),(R u6 Z1918 6),Z2764⟩,⟨⟨(R u71 Z717 71),Z3921,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1421,(R u44 Z2132 44),(R Z2881 u64 64)⟩,⟨⟨Z931,(R Z4022 u107 107),Z931,Z931⟩,Z1558,(R Z2379 u112 112),(R u128 (R Z3311 u112 112) 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3353,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z978,Z4045,Z978,Z978⟩,Z1585,(R u48 (R u44 Z2442 44) 48)⟩,⟨⟨(R u1 Z370 1),Z3610,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1120 7),Z4118,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1775,Z2679⟩,⟨⟨Z607,Z3828,Z607,Z607⟩,(R Z1344 u59 59),(R u7 Z1968 7),Z2805⟩,⟨⟨Z792,Z3954,Z792,Z792⟩,Z1482,(R u48 (R u44 Z2234 44) 48),(R u122 (R u121 Z2975 121) 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3415,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1002,Z4062,Z1002,Z1002⟩,(R u128 Z1629 128),Z2548⟩,⟨⟨Z433,Z3661,Z433,Z433⟩,⟨(R u71 Z1156 71),Z4136,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1846 u108 108),Z2699⟩,⟨⟨(R u6 Z642 6),Z3868,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1381,(R u71 Z2004 71),Z2829⟩,⟨⟨Z856,Z3975,Z856,Z856⟩,Z1509,Z2304,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z190,Z3501,Z190,Z190⟩,⟨Z1043,(R Z4080 u107 107),Z1043,Z1043⟩,(R u65 Z1679 65),(R Z2619 u59 59)⟩,⟨⟨Z493,Z3735,Z493,Z493⟩,⟨Z1200,Z4159,Z1200,Z1200⟩,Z1884,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z686,Z3906,Z686,Z686⟩,Z1404,(R u57 Z2076 57),Z2850⟩,⟨⟨Z902,Z4003,Z902,Z902⟩,Z1540,(R u48 Z2340 48),Z3257⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3555,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1077 6),Z4099,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1730,Z2656⟩,⟨⟨Z559,Z3787,Z559,Z559⟩,Z1270,Z1926,Z2768⟩,⟨⟨(R u71 Z726 71),Z3928,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1428,Z2161,(R u128 Z2887 128)⟩,⟨⟨Z939,Z4028,Z939,Z939⟩,Z1563,(R u48 Z2385 48),(R u128 (R Z3315 u112 112) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3376,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z983,Z4049,Z983,Z983⟩,Z1592,(R u57 Z2490 57)⟩,⟨⟨(R u1 Z379 1),Z3615,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1127 7),Z4122,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1798 u107 107),Z2683⟩,⟨⟨Z613,Z3835,Z613,Z613⟩,Z1365,(R u7 Z1977 7),Z2811⟩,⟨⟨(R u1 Z804 1),(R Z3959 u107 107),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1488,(R u48 (R u44 Z2241 44) 48),(R u122 (R u121 Z2979 121) 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3441,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1019,Z4066,Z1019,Z1019⟩,Z1640,(R Z2563 u58 58)⟩,⟨⟨Z448,Z3670,Z448,Z448⟩,⟨Z1174,Z4147,Z1174,Z1174⟩,(R Z1850 u108 108),Z2712⟩,⟨⟨(R u6 Z651 6),Z3876,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1386,(R u48 Z2019 48),Z2836⟩,⟨⟨Z866,Z3981,Z866,Z866⟩,Z1513,(R (R Z2323 u105 105) u125 125),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3512,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1053 u69 69),Z4086,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1699,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z506,Z3759,Z506,Z506⟩,⟨Z1212,Z4163,Z1212,Z1212⟩,Z1892,Z2753⟩,⟨⟨(R u7 Z695 7),Z3912,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1408,(R u57 Z2083 57),Z2856⟩,⟨⟨Z916,Z4011,Z916,Z916⟩,Z1545,(R u48 Z2345 48),(R u128 Z3294 128)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3568,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1093 70),(R Z4103 u107 107),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1742,Z2661⟩,⟨⟨(R Z577 u108 108),Z3803,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1280,(R u70 Z1941 70),Z2777⟩,⟨⟨(R u71 Z732 71),Z3933,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1450 u61 61),(R u44 Z2175 44),(R u128 Z2899 128)⟩,⟨⟨Z948,Z4032,Z948,Z948⟩,Z1567,(R u48 Z2392 48),Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3384,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z987,(R Z4053 u107 107),Z987,Z987⟩,(R Z1613 u64 64),(R u57 Z2499 57)⟩,⟨⟨(R u65 Z396 65),Z3632,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1142 71),(R Z4127 u107 107),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1828,Z2689⟩,⟨⟨Z622,Z3858,Z622,Z622⟩,(R Z1373 u123 123),(R u71 Z1991 71),Z2815⟩,⟨⟨(R u65 Z824 65),Z3967,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1493,Z2278,(R u122 Z2998 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3470,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1028 u5 5),Z4071,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u1 Z1650 1),(R u122 Z2581 122)⟩,⟨⟨Z459,Z3690,Z459,Z459⟩,⟨Z1184,Z4151,Z1184,Z1184⟩,Z1858,(R Z2722 u61 61)⟩,⟨⟨(R u70 Z667 70),Z3880,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1390,Z2038,Z2840⟩,⟨⟨Z876,Z3986,Z876,Z876⟩,Z1519,(R (R Z2327 u105 105) u125 125),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3521,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1060 6),Z4090,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1710,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R Z525 u107 107),Z3773,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨(R u57 Z1223 57),Z4167,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1905,Z2759⟩,⟨⟨(R u7 Z703 7),Z3917,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1412,(R u44 Z2121 44),Z2862⟩,⟨⟨Z925,Z4017,Z925,Z925⟩,Z1550,Z2361,(R u128 Z3301 128)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3575,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1100 70),Z4109,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1746,Z2665⟩,⟨⟨Z583,Z3810,Z583,Z583⟩,(R Z1293 u58 58),(R u70 Z1949 70),Z2785⟩,⟨⟨(R u48 Z758 48),Z3938,(R u48 Z758 48),(R u48 Z758 48)⟩,Z1462,(R u48 (R u44 Z2224 44) 48),(R u128 Z2905 128)⟩,⟨⟨Z952,Z4036,Z952,Z952⟩,Z1572,Z2401,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3339,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z973,Z4042,Z973,Z973⟩,Z1579,(R u48 (R u44 Z2436 44) 48)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3596,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1113 7),Z4114,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1769,Z2676⟩,⟨⟨Z599,Z3824,Z599,Z599⟩,(R Z1316 u89 89),(R u7 Z1962 7),Z2800⟩,⟨⟨(R Z787 u112 112),Z3950,(R Z787 u112 112),(R Z787 u112 112)⟩,(R (R Z1479 u89 89) u125 125),(R u48 (R u44 Z2229 44) 48),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3403,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z999,Z4059,Z999,Z999⟩,(R u128 Z1623 128),Z2511⟩,⟨⟨Z424,Z3644,Z424,Z424⟩,⟨(R u71 Z1152 71),Z4133,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1837,Z2694⟩,⟨⟨(R u6 Z635 6),Z3863,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1378,(R u71 Z2000 71),Z2821⟩,⟨⟨Z849,Z3972,Z849,Z849⟩,Z1502,(R Z2299 u61 61),Z3158⟩⟩,⟨⟨⟨Z187,Z3495,Z187,Z187⟩,⟨Z1037,Z4076,Z1037,Z1037⟩,(R u1 Z1659 1),(R Z2615 u59 59)⟩,⟨⟨Z474,Z3719,Z474,Z474⟩,⟨Z1193,Z4156,Z1193,Z1193⟩,Z1880,Z2736⟩,⟨⟨(R u70 Z677 70),Z3885,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1400,(R u57 Z2070 57),Z2846⟩,⟨⟨Z896,(R Z3995 u107 107),Z896,Z896⟩,Z1535,(R u48 Z2333 48),(R u128 Z3245 128)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3546,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u6 Z1073 6),Z4096,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1721,Z2651⟩,⟨⟨Z554,Z3783,Z554,Z554⟩,(R u57 Z1235 57),(R u6 Z1923 6),Z2765⟩,⟨⟨(R u71 Z720 71),Z3925,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1423,Z2135,(R Z2883 u64 64)⟩,⟨⟨Z933,Z4025,Z933,Z933⟩,Z1560,(R Z2381 u112 112),(R u128 Z3312 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3372,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z979,Z4046,Z979,Z979⟩,Z1586,(R u48 (R u44 Z2446 44) 48)⟩,⟨⟨(R u1 Z373 1),Z3611,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1122 7),Z4119,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1778,Z2680⟩,⟨⟨Z609,Z3829,Z609,Z609⟩,(R Z1345 u59 59),(R u7 Z1971 7),Z2806⟩,⟨⟨(R u1 Z795 1),Z3956,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1485,(R u48 (R u44 Z2235 44) 48),(R u122 (R u121 Z2976 121) 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3417,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1003,Z4063,Z1003,Z1003⟩,(R u128 Z1631 128),Z2554⟩,⟨⟨Z437,Z3663,Z437,Z437⟩,⟨Z1158,Z4137,Z1158,Z1158⟩,(R Z1847 u108 108),Z2700⟩,⟨⟨(R u6 Z644 6),Z3873,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1382,Z2005,Z2833⟩,⟨⟨Z858,Z3976,Z858,Z858⟩,Z1510,Z2306,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3505,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1045,Z4083,Z1045,Z1045⟩,(R (R Z1687 u105 105) u113 113),Z2627⟩,⟨⟨Z496,Z3739,Z496,Z496⟩,⟨Z1204,Z4160,Z1204,Z1204⟩,Z1886,(R Z2750 u125 125)⟩,⟨⟨(R u7 Z688 7),Z3908,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1405,(R u57 Z2078 57),Z2853⟩,⟨⟨Z905,Z4005,Z905,Z905⟩,Z1541,(R u48 Z2341 48),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3563,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1086 70),Z4100,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1731,Z2658⟩,⟨⟨Z574,Z3789,Z574,Z574⟩,Z1271,(R u70 Z1935 70),Z2770⟩,⟨⟨(R u71 Z727 71),Z3929,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1429,(R u122 Z2162 122),(R u128 Z2890 128)⟩,⟨⟨Z942,Z4029,Z942,Z942⟩,Z1564,(R u48 Z2386 48),(R u128 (R Z3316 u112 112) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3378,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z984,Z4050,Z984,Z984⟩,Z1593,(R u57 Z2493 57)⟩,⟨⟨(R u1 Z385 1),Z3616,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1129 7),(R Z4123 u107 107),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1799,Z2684⟩,⟨⟨Z616,Z3837,Z616,Z616⟩,(R (R Z1370 u89 89) u123 123),(R u7 Z1978 7),Z2812⟩,⟨⟨(R u1 Z811 1),(R Z3960 u107 107),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1490,(R u48 (R u44 Z2242 44) 48),(R u122 (R u121 Z2980 121) 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3443,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1022,(R Z4067 u107 107),Z1022,Z1022⟩,(R u1 Z1644 1),(R Z2565 u58 58)⟩,⟨⟨Z450,Z3675,Z450,Z450⟩,⟨Z1176,Z4148,Z1176,Z1176⟩,(R Z1851 u108 108),Z2713⟩,⟨⟨(R u6 Z653 6),Z3877,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1387,(R u48 Z2025 48),Z2837⟩,⟨⟨Z868,Z3983,Z868,Z868⟩,Z1516,(R Z2324 u105 105),(R u128 (R u122 Z3196 122) 128)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3515,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1054 u69 69),Z4087,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1701,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z512,Z3760,Z512,Z512⟩,⟨Z1213,Z4164,Z1213,Z1213⟩,Z1895,Z2754⟩,⟨⟨(R u7 Z697 7),Z3914,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1409,Z2086,Z2857⟩,⟨⟨Z919,Z4013,Z919,Z919⟩,Z1546,Z2346,(R u128 Z3295 128)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3570,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1095 70),Z4106,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1743,Z2662⟩,⟨⟨(R Z578 u108 108),Z3805,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1281,(R u70 Z1944 70),Z2781⟩,⟨⟨Z739,Z3934,Z739,Z739⟩,(R Z1451 u61 61),Z2181,(R u128 Z2900 128)⟩,⟨⟨Z949,Z4033,Z949,Z949⟩,Z1569,Z2394,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3385,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z990,Z4054,Z990,Z990⟩,(R u128 Z1617 128),(R u57 Z2502 57)⟩,⟨⟨(R u65 Z399 65),Z3633,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1144 71),(R Z4128 u107 107),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1829,Z2690⟩,⟨⟨Z625,Z3859,Z625,Z625⟩,(R (R Z1374 u89 89) u123 123),(R u71 Z1993 71),Z2817⟩,⟨⟨(R u65 Z830 65),Z3968,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1494,Z2280,Z3052⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3472,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1031,Z4072,Z1031,Z1031⟩,(R u1 Z1653 1),Z2583⟩,⟨⟨Z460,Z3696,Z460,Z460⟩,⟨Z1186,Z4152,Z1186,Z1186⟩,Z1866,(R Z2724 u61 61)⟩,⟨⟨(R u70 Z668 70),Z3881,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1391,Z2043,Z2841⟩,⟨⟨Z882,Z3987,Z882,Z882⟩,Z1529,(R (R Z2328 u105 105) u125 125),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3522,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1063 6),Z4091,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1715,Z2647⟩,⟨⟨(R Z526 u107 107),Z3775,(R Z526 u107 107),(R Z526 u107 107)⟩,(R u57 Z1225 57),(R u6 Z1909 6),Z2760⟩,⟨⟨(R u7 Z704 7),Z3918,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1415,Z2124,Z2865⟩,⟨⟨Z926,Z4018,Z926,Z926⟩,Z1552,Z2362,(R u128 Z3303 128)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3582,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1102 70),Z4110,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1754,Z2666⟩,⟨⟨Z584,Z3811,Z584,Z584⟩,(R Z1294 u58 58),(R u70 Z1950 70),Z2787⟩,⟨⟨Z760,Z3945,Z760,Z760⟩,Z1468,(R u44 Z2225 44),Z2908⟩,⟨⟨Z953,Z4037,Z953,Z953⟩,Z1573,Z2422,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3341,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z974,Z4043,Z974,Z974⟩,Z1581,(R u48 Z2437 48)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3598,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1116 7),Z4116,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1770,Z2677⟩,⟨⟨(R Z601 u5 5),Z3826,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1322,(R u7 Z1965 7),Z2801⟩,⟨⟨(R Z789 u112 112),Z3951,(R Z789 u112 112),(R Z789 u112 112)⟩,(R (R Z1480 u89 89) u125 125),(R u48 (R u44 Z2230 44) 48),(R u122 (R u121 Z2973 121) 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3412,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1000,Z4060,Z1000,Z1000⟩,(R u128 Z1626 128),Z2541⟩,⟨⟨Z427,Z3645,Z427,Z427⟩,⟨(R u71 Z1153 71),Z4134,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1838,Z2695⟩,⟨⟨(R u6 Z638 6),Z3864,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1379,(R u71 Z2002 71),Z2823⟩,⟨⟨Z850,Z3973,Z850,Z850⟩,Z1505,(R Z2300 u61 61),Z3178⟩⟩,⟨⟨⟨Z188,Z3496,Z188,Z188⟩,⟨Z1039,Z4077,Z1039,Z1039⟩,(R u65 Z1670 65),(R Z2616 u59 59)⟩,⟨⟨Z484,Z3729,Z484,Z484⟩,⟨Z1194,Z4157,Z1194,Z1194⟩,Z1881,Z2742⟩,⟨⟨(R u70 Z679 70),Z3886,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1402,(R u57 Z2072 57),Z2847⟩,⟨⟨Z897,(R Z3996 u107 107),Z897,Z897⟩,Z1537,Z2335,(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3547,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1074 6),Z4097,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1722,Z2652⟩,⟨⟨Z556,Z3784,Z556,Z556⟩,Z1237,(R u6 Z1924 6),Z2766⟩,⟨⟨(R u71 Z721 71),Z3926,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1426,(R Z2142 u58 58),(R Z2884 u64 64)⟩,⟨⟨Z935,Z4026,Z935,Z935⟩,Z1561,Z2382,(R u128 (R Z3313 u112 112) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3373,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z981,Z4047,Z981,Z981⟩,Z1587,(R u48 (R u44 Z2453 44) 48)⟩,⟨⟨(R u1 Z376 1),Z3613,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1124 7),Z4120,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1784,Z2681⟩,⟨⟨Z610,Z3830,Z610,Z610⟩,(R Z1346 u59 59),(R u7 Z1974 7),Z2807⟩,⟨⟨(R u1 Z798 1),Z3957,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1486,(R u48 (R u44 Z2236 44) 48),(R u122 (R u121 Z2977 121) 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3424,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1004,Z4064,Z1004,Z1004⟩,(R u128 Z1633 128),Z2560⟩,⟨⟨Z440,Z3665,Z440,Z440⟩,⟨Z1163,Z4138,Z1163,Z1163⟩,Z1848,Z2706⟩,⟨⟨(R u6 Z648 6),Z3874,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1384,Z2011,Z2834⟩,⟨⟨Z860,Z3977,Z860,Z860⟩,Z1511,Z2311,(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3509,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1048,Z4084,Z1048,Z1048⟩,Z1693,Z2630⟩,⟨⟨Z501,Z3756,Z501,Z501⟩,⟨Z1207,Z4161,Z1207,Z1207⟩,Z1889,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u7 Z691 7),Z3909,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1406,(R u57 Z2080 57),Z2854⟩,⟨⟨Z907,Z4009,Z907,Z907⟩,Z1543,(R u48 Z2342 48),(R u128 Z3291 128)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3564,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1089 70),Z4101,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1733,Z2659⟩,⟨⟨(R Z575 u108 108),Z3793,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1274,(R u70 Z1938 70),Z2771⟩,⟨⟨(R u71 Z729 71),Z3930,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1439,(R u122 Z2163 122),(R u128 Z2893 128)⟩,⟨⟨Z945,Z4030,Z945,Z945⟩,Z1565,(R u48 Z2388 48),Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3380,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z985,Z4051,Z985,Z985⟩,(R Z1609 u64 64),(R u57 Z2496 57)⟩,⟨⟨(R u1 Z386 1),Z3619,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1130 7),(R Z4125 u107 107),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1800,Z2685⟩,⟨⟨Z618,Z3839,Z618,Z618⟩,(R (R Z1371 u89 89) u123 123),Z1979,Z2813⟩,⟨⟨Z814,Z3965,Z814,Z814⟩,Z1491,(R u44 Z2247 44),(R u122 (R u121 Z2981 121) 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3445,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1025 u5 5),Z4068,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1647 1),(R Z2566 u58 58)⟩,⟨⟨Z451,Z3686,Z451,Z451⟩,⟨Z1178,Z4149,Z1178,Z1178⟩,Z1852,Z2719⟩,⟨⟨(R u70 Z661 70),Z3878,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1388,(R u48 Z2028 48),Z2838⟩,⟨⟨Z872,Z3984,Z872,Z872⟩,Z1517,(R (R Z2325 u105 105) u125 125),Z3211⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3517,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1056 u69 69),Z4088,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1705,(R Z2643 u113 113)⟩,⟨⟨(R Z522 u107 107),Z3762,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨Z1214,Z4165,Z1214,Z1214⟩,(R Z1900 u69 69),Z2755⟩,⟨⟨(R u7 Z700 7),Z3915,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1410,Z2117,Z2859⟩,⟨⟨Z921,Z4015,Z921,Z921⟩,Z1547,Z2348,(R u128 Z3297 128)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3572,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1097 70),Z4107,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1744,Z2663⟩,⟨⟨(R Z579 u108 108),Z3806,(R Z579 u108 108),(R Z579 u108 108)⟩,(R Z1291 u58 58),(R u70 Z1946 70),Z2782⟩,⟨⟨(R u48 Z749 48),Z3936,(R u48 Z749 48),(R u48 Z749 48)⟩,(R Z1453 u61 61),Z2185,(R u128 Z2902 128)⟩,⟨⟨Z950,Z4034,Z950,Z950⟩,Z1570,Z2398,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3386,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z991,Z4056,Z991,Z991⟩,Z1618,(R u57 Z2503 57)⟩,⟨⟨(R u65 Z405 65),Z3635,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1146 71),(R Z4129 u107 107),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1831,Z2691⟩,⟨⟨(R Z627 u69 69),Z3860,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1375,(R u71 Z1994 71),Z2818⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3969,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1496,Z2283,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3479,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1032,Z4073,Z1032,Z1032⟩,(R u1 Z1655 1),(R Z2590 u113 113)⟩,⟨⟨Z463,Z3701,Z463,Z463⟩,⟨Z1187,Z4153,Z1187,Z1187⟩,Z1869,(R Z2725 u61 61)⟩,⟨⟨(R u70 Z673 70),Z3882,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1392,Z2049,Z2843⟩,⟨⟨Z884,Z3989,Z884,Z884⟩,Z1530,Z2329,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3524,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1067 6),(R Z4092 u107 107),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1716,Z2648⟩,⟨⟨Z527,Z3776,Z527,Z527⟩,(R u57 Z1226 57),(R u6 Z1912 6),Z2761⟩,⟨⟨(R u7 Z706 7),(R Z3919 u107 107),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1418,(R u44 Z2128 44),Z2869⟩,⟨⟨Z928,Z4019,Z928,Z928⟩,Z1553,Z2363,(R u128 Z3305 128)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3589,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1103 70),Z4111,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1760,Z2671⟩,⟨⟨Z587,Z3816,Z587,Z587⟩,(R Z1295 u58 58),(R u70 Z1951 70),Z2788⟩,⟨⟨Z766,Z3946,Z766,Z766⟩,(R (R Z1476 u89 89) u125 125),(R u44 Z2226 44),(R u57 Z2926 57)⟩,⟨⟨Z962,(R Z4038 u107 107),Z962,Z962⟩,Z1575,Z2424,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3352,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z977,Z4044,Z977,Z977⟩,Z1584,(R u48 (R u44 Z2440 44) 48)⟩,⟨⟨Z368,Z3603,Z368,Z368⟩,⟨(R u7 Z1118 7),Z4117,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1773,Z2678⟩,⟨⟨(R Z602 u5 5),Z3827,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1328,(R u7 Z1967 7),Z2804⟩,⟨⟨(R Z790 u112 112),Z3952,(R Z790 u112 112),(R Z790 u112 112)⟩,Z1481,(R u44 Z2231 44),(R u122 (R u121 Z2974 121) 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3413,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1001,Z4061,Z1001,Z1001⟩,(R u128 Z1628 128),Z2545⟩,⟨⟨Z431,Z3651,Z431,Z431⟩,⟨(R u71 Z1155 71),Z4135,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1841,Z2697⟩,⟨⟨(R u6 Z641 6),Z3866,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1380,(R u71 Z2003 71),Z2824⟩,⟨⟨Z854,Z3974,Z854,Z854⟩,Z1508,(R Z2301 u61 61),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z189,Z3498,Z189,Z189⟩,⟨Z1041,Z4079,Z1041,Z1041⟩,(R u65 Z1673 65),(R Z2618 u59 59)⟩,⟨⟨Z490,Z3733,Z490,Z490⟩,⟨Z1196,Z4158,Z1196,Z1196⟩,Z1883,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z682,Z3905,Z682,Z682⟩,Z1403,(R u57 Z2074 57),Z2849⟩,⟨⟨Z898,Z4001,Z898,Z898⟩,Z1538,Z2339,(R u128 Z3247 128)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3550,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1076 6),Z4098,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1725,Z2653⟩,⟨⟨Z558,Z3786,Z558,Z558⟩,Z1269,(R u6 Z1925 6),Z2767⟩,⟨⟨(R u71 Z723 71),Z3927,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1427,(R u122 Z2160 122),(R Z2885 u64 64)⟩,⟨⟨Z937,Z4027,Z937,Z937⟩,Z1562,(R u48 Z2383 48),(R u128 (R Z3314 u112 112) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3375,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z982,Z4048,Z982,Z982⟩,Z1589,(R (R u48 Z2459 48) u64 64)⟩,⟨⟨(R u1 Z377 1),Z3614,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1126 7),Z4121,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1794 u107 107),Z2682⟩,⟨⟨Z612,Z3833,Z612,Z612⟩,Z1354,(R u7 Z1976 7),Z2808⟩,⟨⟨(R u1 Z802 1),Z3958,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1487,(R u48 (R u44 Z2240 44) 48),(R u122 (R u121 Z2978 121) 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3425,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1009,Z4065,Z1009,Z1009⟩,Z1634,(R Z2562 u58 58)⟩,⟨⟨Z443,Z3668,Z443,Z443⟩,⟨Z1172,Z4139,Z1172,Z1172⟩,(R Z1849 u108 108),Z2707⟩,⟨⟨(R u6 Z650 6),Z3875,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1385,(R u48 Z2013 48),Z2835⟩,⟨⟨Z863,Z3978,Z863,Z863⟩,Z1512,Z2317,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3510,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1051 u69 69),Z4085,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1696,Z2639⟩,⟨⟨Z503,Z3758,Z503,Z503⟩,⟨Z1210,Z4162,Z1210,Z1210⟩,Z1890,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u7 Z694 7),Z3910,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1407,(R u57 Z2081 57),Z2855⟩,⟨⟨Z913,Z4010,Z913,Z913⟩,Z1544,(R u48 Z2343 48),(R u128 Z3292 128)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3566,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1091 70),Z4102,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1741,Z2660⟩,⟨⟨(R Z576 u108 108),Z3801,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1275,(R u70 Z1940 70),Z2776⟩,⟨⟨(R u71 Z730 71),Z3932,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1440,(R (R Z2165 u105 105) u108 108),(R u128 Z2896 128)⟩,⟨⟨Z947,Z4031,Z947,Z947⟩,Z1566,(R u48 Z2390 48),Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3382,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z986,Z4052,Z986,Z986⟩,(R Z1610 u64 64),(R u57 Z2497 57)⟩,⟨⟨Z391,Z3620,Z391,Z391⟩,⟨(R u71 Z1139 71),(R Z4126 u107 107),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u44 Z1804 44),Z2686⟩,⟨⟨Z619,Z3854,Z619,Z619⟩,(R (R Z1372 u89 89) u123 123),(R u71 Z1988 71),Z2814⟩,⟨⟨(R u65 Z821 65),Z3966,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1492,Z2276,(R u122 (R u121 Z2982 121) 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3446,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1027 u5 5),Z4070,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u1 Z1649 1),(R Z2567 u58 58)⟩,⟨⟨Z454,Z3689,Z454,Z454⟩,⟨Z1181,Z4150,Z1181,Z1181⟩,Z1857,(R Z2721 u61 61)⟩,⟨⟨(R u70 Z664 70),Z3879,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1389,Z2034,Z2839⟩,⟨⟨Z873,Z3985,Z873,Z873⟩,Z1518,(R Z2326 u125 125),Z3231⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3519,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1057,Z4089,Z1057,Z1057⟩,Z1707,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R Z524 u107 107),Z3763,(R Z524 u107 107),(R Z524 u107 107)⟩,⟨(R u57 Z1220 57),Z4166,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R Z1901 u69 69),Z2758⟩,⟨⟨(R u7 Z701 7),Z3916,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1411,(R u44 Z2119 44),Z2860⟩,⟨⟨Z924,Z4016,Z924,Z924⟩,Z1549,Z2360,(R u128 Z3299 128)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3574,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1099 70),Z4108,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1745,Z2664⟩,⟨⟨Z580,Z3809,Z580,Z580⟩,(R Z1292 u58 58),(R u70 Z1947 70),Z2783⟩,⟨⟨(R u48 Z755 48),Z3937,(R u48 Z755 48),(R u48 Z755 48)⟩,Z1457,(R Z2196 u59 59),(R u128 Z2903 128)⟩,⟨⟨Z951,Z4035,Z951,Z951⟩,Z1571,Z2399,Z3323⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3388,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z992,Z4057,Z992,Z992⟩,(R u128 Z1620 128),(R u57 Z2505 57)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3639,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z1148 71),(R Z4130 u107 107),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1832,Z2692⟩,⟨⟨(R Z628 u69 69),Z3861,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1376,(R u71 Z1997 71),Z2819⟩,⟨⟨Z845,Z3970,Z845,Z845⟩,Z1499,Z2287,(R u128 (R u122 Z3089 122) 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3488,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1034,Z4074,Z1034,Z1034⟩,(R u1 Z1656 1),Z2594⟩,⟨⟨Z468,Z3710,Z468,Z468⟩,⟨Z1190,Z4154,Z1190,Z1190⟩,(R Z1874 u5 5),(R Z2726 u61 61)⟩,⟨⟨(R u70 Z674 70),Z3883,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1393,(R Z2061 u112 112),Z2844⟩,⟨⟨Z894,Z3993,Z894,Z894⟩,Z1533,(R u48 Z2330 48),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3525,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1069 6),Z4093,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1717,Z2649⟩,⟨⟨Z528,Z3778,Z528,Z528⟩,(R u57 Z1229 57),(R u6 Z1915 6),Z2762⟩,⟨⟨(R u71 Z714 71),(R Z3920 u107 107),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1419,(R u44 Z2130 44),(R Z2880 u64 64)⟩,⟨⟨Z929,Z4021,Z929,Z929⟩,Z1555,Z2365,(R u128 Z3308 128)⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3591,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1105,Z4112,Z1105,Z1105⟩,Z1763,Z2674⟩,⟨⟨Z590,Z3817,Z590,Z590⟩,(R u122 Z1308 122),Z1952,Z2791⟩,⟨⟨Z771,Z3948,Z771,Z771⟩,(R (R Z1477 u89 89) u125 125),(R u44 Z2227 44),(R u57 Z2927 57)⟩,⟨⟨Z966,Z4039,Z966,Z966⟩,Z1576,(R (R Z2430 u107 107) u112 112),Z3333⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2398879 ok2398879)
