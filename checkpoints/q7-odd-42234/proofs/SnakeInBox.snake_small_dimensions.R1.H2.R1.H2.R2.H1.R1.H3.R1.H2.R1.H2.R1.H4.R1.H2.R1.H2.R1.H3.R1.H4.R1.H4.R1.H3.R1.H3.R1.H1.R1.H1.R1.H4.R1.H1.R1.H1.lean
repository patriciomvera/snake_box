import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2458785 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 101716973740197) (lf 14966972619) (lf 8121147447)) (node (lf 101715631349897) (lf 136901614280873) (lf 1810589) (lf 4722938507100450308158)) (node (lf 55528894275619) (lf 69823216705567) (lf 128108474425509) (lf 138548666662936)) (node (lf 837765199746654370) (lf 1630279) (lf 8781713157805590528170) (lf 1638472))) (node (node (lf 1433759) (lf 4353683833214512447510) (lf 1802388) (lf 141303956185273)) (node (lf 981886983818403986) (lf 103916399648923) (lf 14967038159) (lf 2105473)) (node (lf 1026919682362613922) (lf 140200551833775) (lf 131407277777095) (lf 102266661453876)) (node (lf 3288719399) (lf 1035945575462789314) (lf 1135037413930598604) (lf 138553095848026))) (node (node (lf 10537312403) (lf 31339772813337) (lf 122060220711062) (lf 8255266875)) (node (lf 12819112095) (lf 68723570860085) (lf 17248805073) (lf 3195139)) (node (lf 127005338427555) (lf 141300197744825) (lf 66527500754985) (lf 119858981978166)) (node (lf 1450033) (lf 1044949476249747592) (lf 131407411994799) (lf 139653681234026))) (node (node (lf 118208171532435) (lf 66524816023577) (lf 1126021967331803290) (lf 4722929499901061333052)) (node (lf 12953329821) (lf 139101174472877) (lf 15369789635) (lf 3285391)) (node (lf 6789194545579406164104) (lf 13624713411) (lf 1117020816129425608) (lf 136351925076026)) (node (lf 12550840499) (lf 13758980293) (lf 811091) (lf 12550840499)))) (node (node (node (lf 13020446866) (lf 103916265447589) (lf 16040845519) (lf 7986798679)) (node (lf 828750302635278472) (lf 136902151184537) (lf 16980353181) (lf 141304358985951)) (node (lf 95119098552483) (lf 106115691405471) (lf 128108474179749) (lf 102265856147496)) (node (lf 3288703013) (lf 56630687948871) (lf 1941613) (lf 119861129461846))) (node (node (lf 10134659219) (lf 105015777091735) (lf 1761367) (lf 16712007864)) (node (lf 12684861595) (lf 105015911211163) (lf 17114587295) (lf 70926889590849)) (node (lf 56627600613411) (lf 9371810785588751548574) (lf 127008828350631) (lf 119858847760436)) (node (lf 7449600047) (lf 3837319128084159971336) (lf 9298226494919463764140) (lf 1867876))) (node (node (lf 12147957909) (lf 66524816023607) (lf 66526426767385) (lf 16980599003)) (node (lf 14966579355) (lf 106115557187765) (lf 140752388325584) (lf 3244301)) (node (lf 1035923583082487970) (lf 106115557105825) (lf 57731139051561) (lf 1490998)) (node (lf 106114751766697) (lf 129207314784459) (lf 140203773452463) (lf 138555109113976))) (node (node (lf 963857191877664914) (lf 101717107974297) (lf 1567303803656044572) (lf 141304224768237)) (node (lf 3422871587) (lf 7084401006900703232156) (lf 15504007331) (lf 3219847)) (node (lf 8560118009301034123400) (lf 1017924579749298371) (lf 1117020815994978472) (lf 117660629778496)) (node (lf 12282388643) (lf 14832771277) (lf 2056371) (lf 12282388643)))) (node (node (node (lf 13423018121) (lf 846777897163571364) (lf 14027448525) (lf 70926620893241)) (node (lf 102814874558611) (lf 9150449853405433594008) (lf 69825364451407) (lf 140204578824383)) (node (lf 125905692565667) (lf 140200686117047) (lf 1044961022799544484) (lf 125355600674856)) (node (lf 15906218155) (lf 127007486189767) (lf 68726792429613) (lf 1753174))) (node (node (lf 12013723795) (lf 855785096552530086) (lf 4353854988144777773078) (lf 8523849851)) (node (lf 14832378013) (lf 9224227824150620029082) (lf 140202699612367) (lf 17249067257)) (node (lf 10847144907794660253730) (lf 1581121) (lf 1044962122311188646) (lf 1474612)) (node (lf 16040468655) (lf 128107132035271) (lf 61030076833839) (lf 128658296356966))) (node (node (lf 47830836387863) (lf 35737953542185) (lf 138003676373211) (lf 17114816699)) (node (lf 8191210140627843104918) (lf 103916399665325) (lf 140752388227232) (lf 3244303)) (node (lf 26940786663461) (lf 141300197630113) (lf 128108608659625) (lf 105565599039546)) (node (lf 105564995944616) (lf 129207314768067) (lf 1144045712696787118) (lf 105564995944616))) (node (node (lf 18143619768341) (lf 136902151184567) (lf 14832853149) (lf 141304224522429)) (node (lf 15235063971) (lf 9298010295745849426076) (lf 1876069) (lf 105563317338136)) (node (lf 129204361732267) (lf 125907571876035) (lf 131407546245291) (lf 128655746220096)) (node (lf 6863008549520194945170) (lf 15906611405) (lf 8121131109) (lf 6863008549520194945170)))) (node (node (node (lf 1679517) (lf 846777897163456660) (lf 6107619411) (lf 4722911483303528431672)) (node (lf 120409073868947) (lf 4501284810151336230938) (lf 14967070935) (lf 1153061709118554302)) (node (lf 125906229469349) (lf 105015911309471) (lf 4353927054535982596166) (lf 136350717116456)) (node (lf 12684992677) (lf 127008023044291) (lf 139104127639757) (lf 126458467762266))) (node (node (lf 29139004497941) (lf 855784546461073558) (lf 14899929286) (lf 8523833451)) (node (lf 8117414157133615939732) (lf 1548349) (lf 9371950412022486253726) (lf 141304224751809)) (node (lf 100617059377319) (lf 106115691421881) (lf 66527500755045) (lf 102266795671606)) (node (lf 12819226791) (lf 128107132035209) (lf 69826438291503) (lf 139653412798566))) (node (node (lf 100615985504407) (lf 66524279119913) (lf 999920078253801626) (lf 9372081034554964132026)) (node (lf 10805829785) (lf 139100906021021) (lf 7181475939) (lf 3227943)) (node (lf 128105521160359) (lf 9445602264933595480224) (lf 136904835899593) (lf 125356808634426)) (node (lf 3557187619) (lf 1053962173398212802) (lf 958547) (lf 3557187619))) (node (node (lf 101715094462613) (lf 106115288703145) (lf 139103053766861) (lf 1139548160517701820)) (node (lf 12013887651) (lf 69823350956091) (lf 4280113054993776934948) (lf 125354526933016)) (node (lf 102816082649251) (lf 125907840344261) (lf 131407411765419) (lf 139650862661696)) (node (lf 4279914871868140961812) (lf 14027448519) (lf 7852564533) (lf 4279914871868140961812))))) (node (node (node (node (lf 1335443) (lf 101716973740181) (lf 16040714443) (lf 8523800679)) (node (lf 720660063086346376) (lf 136901614280857) (lf 16980353229) (lf 4722938507100450177086)) (node (lf 29140078370853) (lf 69823216672799) (lf 130307497681093) (lf 139648178307096)) (node (lf 1053937981860438178) (lf 56629748359235) (lf 9224444023324234301610) (lf 136352864600136))) (node (node (lf 1695903) (lf 4353710855362368028694) (lf 1605780) (lf 17181909224)) (node (lf 6241361947) (lf 103916399583387) (lf 17114587351) (lf 70927023841401)) (node (lf 1026919682631049378) (lf 140200551833759) (lf 131407277777063) (lf 105565196386356)) (node (lf 7449485359) (lf 1035945575865442498) (lf 1135037413930598572) (lf 139652607492186))) (node (node (lf 12147925139) (lf 66524279136309) (lf 66526426882121) (lf 8255135803)) (node (lf 14966595743) (lf 35738221977645) (lf 17248805025) (lf 3227907)) (node (lf 127005875298467) (lf 141300197744801) (lf 57731273269289) (lf 125356540198966)) (node (lf 97318524526761) (lf 1044949476249731208) (lf 140203773485263) (lf 2031736))) (node (node (lf 118209782145171) (lf 66524279021593) (lf 1810525) (lf 4722929499901061201980)) (node (lf 12953329817) (lf 139101174472861) (lf 15369789603) (lf 3342703)) (node (lf 8560118009301034123428) (lf 15235326147) (lf 1117020816129425576) (lf 138550948364346)) (node (lf 12148170915) (lf 14832738507) (lf 811059) (lf 12148170915)))) (node (node (node (lf 40134926082057) (lf 103916265447573) (lf 8781650092566125297862) (lf 7986798647)) (node (lf 828750302635262088) (lf 136901614182553) (lf 1826911) (lf 141304358985919)) (node (lf 99517145063587) (lf 140200686117051) (lf 130307497435301) (lf 105564391079976)) (node (lf 11879686315) (lf 118210990497987) (lf 68726792478821) (lf 125358687682646))) (node (node (lf 10403094675) (lf 101717107859607) (lf 52232775721031) (lf 140754200363192)) (node (lf 14832345243) (lf 102816351084699) (lf 122610245099727) (lf 141304359002361)) (node (lf 56628003282983) (lf 9371810785588751483038) (lf 131407143297191) (lf 125356405981236)) (node (lf 11879702699) (lf 114912455614661) (lf 1135037413527748780) (lf 136354743648356))) (node (node (lf 12147990677) (lf 31339772715033) (lf 1794139) (lf 16980598971)) (node (lf 12819095703) (lf 106115557187757) (lf 122060556337312) (lf 3260685)) (node (lf 1035927981531660455) (lf 141300197728433) (lf 66527500509225) (lf 136351656640566)) (node (lf 97318457409704) (lf 120410416439491) (lf 1144045712696983758) (lf 139654620758136))) (node (node (lf 963870386017198226) (lf 136901614297269) (lf 1810651) (lf 141304224768189)) (node (lf 11208532131) (lf 9298023808194401697964) (lf 15772442819) (lf 92369177608216)) (node (lf 8560118009301034107016) (lf 1613893) (lf 1925227) (lf 119859653066816)) (node (lf 12282388627) (lf 15906513101) (lf 1859763) (lf 12282388627)))) (node (node (node (lf 13423149193) (lf 846777897163571348) (lf 14027448521) (lf 66527500640313)) (node (lf 120409073885339) (lf 9150449853405433495704) (lf 69825364451359) (lf 140204578693311)) (node (lf 125906229436579) (lf 140200686117039) (lf 1062975421309026468) (lf 126455112319016)) (node (lf 11879686309) (lf 127008023060679) (lf 139104127639781) (lf 136353804124246))) (node (node (lf 12013756563) (lf 855785096552530070) (lf 4353827965996922093590) (lf 8389615723)) (node (lf 12684861589) (lf 9224227824150619963546) (lf 140202699612319) (lf 141304358969537)) (node (lf 96218610196643) (lf 4722659250934311747632) (lf 1071984270166769830) (lf 136351522422836)) (node (lf 11745452199) (lf 114912455614601) (lf 69826438324303) (lf 1884262))) (node (node (lf 47832447000599) (lf 35737953542169) (lf 138003676356811) (lf 16846250203)) (node (lf 1318945) (lf 103916399665309) (lf 140752254009504) (lf 3326223)) (node (lf 97318121824421) (lf 7121298999747529801888) (lf 136904835915977) (lf 109963645616186)) (node (lf 1466419) (lf 981897982156300482) (lf 1144045712428351662) (lf 1466419))) (node (node (lf 3246879172297385738248) (lf 101717107875993) (lf 14832853197) (lf 1153060609606910172)) (node (lf 11476983971) (lf 9298023808193998979228) (lf 4280131071041755430980) (lf 109961363914776)) (node (lf 102815948431523) (lf 13758931139) (lf 130307900137643) (lf 1572928)) (node (lf 1482805) (lf 8707854109071898132676) (lf 8121131061) (lf 1482805)))) (node (node (node (lf 1679533) (lf 1499191) (lf 14832672917) (lf 4464643554372395663416)) (node (lf 837756402579759250) (lf 105016045559987) (lf 14967070927) (lf 1153061709118423230)) (node (lf 125906229502117) (lf 140200551866551) (lf 4353927054535982596134) (lf 138549740404776)) (node (lf 15906218149) (lf 127008023109831) (lf 139104127639725) (lf 128657491050586))) (node (node (lf 99516071190675) (lf 1515577) (lf 14899929238) (lf 8523833435)) (node (lf 6375596055) (lf 35738222026805) (lf 14967087313) (lf 17249050817)) (node (lf 127005338443943) (lf 106115691421857) (lf 57731273498697) (lf 105565330604086)) (node (lf 16040452263) (lf 936859236700815496) (lf 13503516619794991923246) (lf 1917034))) (node (node (lf 118208171548823) (lf 66524279119897) (lf 1126021967399051418) (lf 2072701)) (node (lf 12953329823) (lf 106115557138605) (lf 7181492323) (lf 3342673)) (node (lf 128104984289445) (lf 9445602264933327044768) (lf 136904835899561) (lf 126456320278586)) (node (lf 3557187603) (lf 5436448837) (lf 958515) (lf 3557187603))) (node (node (lf 101715631349911) (lf 106115288703129) (lf 139103053766813) (lf 1153060608667254972)) (node (lf 15235113123) (lf 69823350956087) (lf 4280131071041755185188) (lf 126454038577176)) (node (lf 129204361715875) (lf 15369576645) (lf 129207851638955) (lf 117661166649416)) (node (lf 4279896855820162596884) (lf 14966989007) (lf 8523817079) (lf 4279896855820162596884))))) (node (node (node (node (lf 1597587) (lf 103915996995733) (lf 14966972615) (lf 8523800663)) (node (lf 828750302635278484) (lf 106115288604825) (lf 16980353181) (lf 4686022498755334094910)) (node (lf 55528894308389) (lf 106115691405495) (lf 130307766132933) (lf 98967321215016)) (node (lf 1053944579064430763) (lf 56630151028807) (lf 9224435015574619766954) (lf 138551887888456))) (node (node (lf 1695919) (lf 101717107957927) (lf 14765555860) (lf 140754200363192)) (node (lf 10805813403) (lf 105015911276715) (lf 14967038111) (lf 70927023841345)) (node (lf 1026919682631073957) (lf 7084410014100092207262) (lf 128108608413863) (lf 109963242962996)) (node (lf 4228243495) (lf 1646665) (lf 1067481769849749676) (lf 126459138850916))) (node (node (lf 99516339658901) (lf 35737953558569) (lf 48934106505241) (lf 17114833147)) (node (lf 10671579287) (lf 68723839311925) (lf 17248788689) (lf 3350935)) (node (lf 127005875364007) (lf 106115557171361) (lf 66527500738633) (lf 126456051843126)) (node (lf 106114751783085) (lf 120410416455883) (lf 140203773485231) (lf 2064508))) (node (node (lf 118209782210711) (lf 106115288719541) (lf 68725718605901) (lf 4612235521360850026556)) (node (lf 864779649745649816) (lf 139100905971885) (lf 15772475619) (lf 3252619)) (node (lf 8560081976655523119240) (lf 13624729795) (lf 1049465172316979368) (lf 139650460008506)) (node (lf 12148170899) (lf 15906480331) (lf 4501537042519412064306) (lf 12148170899)))) (node (node (node (lf 110512261243017) (lf 101716973625493) (lf 184723389923404) (lf 7986667575)) (node (lf 87421711769747) (lf 7084382990303170461848) (lf 52232909938767) (lf 141304358887615)) (node (lf 125905424130211) (lf 106115691372719) (lf 1062977070778040516) (lf 117659019165736)) (node (lf 11611234469) (lf 127007083520195) (lf 68726792478797) (lf 126458199326806))) (node (node (lf 12013707411) (lf 105015642841239) (lf 48934106488855) (lf 140754200363192)) (node (lf 10805813397) (lf 7010609527555859234970) (lf 140202699612375) (lf 17249067261)) (node (lf 56628540153895) (lf 9371810785588483047582) (lf 1071984270166999238) (lf 126455917625396)) (node (lf 11879702695) (lf 128106595147973) (lf 1957999) (lf 138553766936676))) (node (node (lf 810733705035423890) (lf 66524279136297) (lf 52233044189211) (lf 17114816747)) (node (lf 14966579351) (lf 106115557187741) (lf 140752388325536) (lf 3162383)) (node (lf 1035927981531652258) (lf 141300197728417) (lf 136904835916005) (lf 138550679928886)) (node (lf 105564995961004) (lf 129206509461699) (lf 1144045712696983726) (lf 139654889193596))) (node (node (lf 963870386419859607) (lf 106115288719529) (lf 14832853197) (lf 141304224653533)) (node (lf 11476967587) (lf 9298023808194401697948) (lf 15772442787) (lf 98966247473176)) (node (lf 96218878664867) (lf 112713432342723) (lf 131407546245347) (lf 125357211287616)) (node (lf 12550824099) (lf 14832738501) (lf 16779067570) (lf 12550824099)))) (node (node (node (lf 147339658756124) (lf 828761849185206420) (lf 14027432137) (lf 4722911483303528562776)) (node (lf 120407194820755) (lf 9150449853405299277976) (lf 69825364418591) (lf 140203773386943)) (node (lf 99517413531813) (lf 140200686117023) (lf 1062977070777794724) (lf 128654135607336)) (node (lf 12685025453) (lf 118211393151171) (lf 130307900350669) (lf 138552827412566))) (node (node (lf 801725406134829203) (lf 828762948696850582) (lf 4353854987594686316566) (lf 8389615707)) (node (lf 14832345237) (lf 9224218816401005428890) (lf 140202699579599) (lf 17249067201)) (node (lf 100616656707747) (lf 4722659250934311747616) (lf 1071983720075411622) (lf 138550545711156)) (node (lf 12819226795) (lf 128107132035269) (lf 69826438324271) (lf 136354877866086))) (node (node (lf 100615582834835) (lf 66524816023605) (lf 122610245001371) (lf 16846250171)) (node (lf 106113677910173) (lf 139100906021045) (lf 1859683) (lf 3178789)) (node (lf 128104447402149) (lf 9445602264933595545776) (lf 136904835915945) (lf 117660227125306)) (node (lf 3691421747) (lf 1053955576194228418) (lf 974965) (lf 3691421747))) (node (node (lf 88520954929301) (lf 136901614297257) (lf 16980353243) (lf 1153060609606910140)) (node (lf 12013854883) (lf 1564735) (lf 4280131071041755430948) (lf 117657945423896)) (node (lf 129204227498147) (lf 15369543875) (lf 131407411962059) (lf 136352327729216)) (node (lf 2213861519564692815892) (lf 7449862223) (lf 8389566565) (lf 2213861519564692815892)))) (node (node (node (lf 13691617436) (lf 4353710855362368127014) (lf 1802436) (lf 4722911483302723125304)) (node (lf 981871590655615122) (lf 105016045559979) (lf 17114587355) (lf 1153061708313116862)) (node (lf 810742502202319010) (lf 140200551866543) (lf 4353900032388126785574) (lf 139649252048936)) (node (lf 15906349229) (lf 963883583378350274) (lf 139104127590605) (lf 1785946))) (node (node (lf 10268876947) (lf 35737953558581) (lf 14430027926) (lf 8523833403)) (node (lf 10805829787) (lf 68723839311931) (lf 17248805085) (lf 17249018049)) (node (lf 127005875314855) (lf 141300197744829) (lf 57731273498665) (lf 109963377180726)) (node (lf 16040583343) (lf 8560226109437932765320) (lf 140203773485287) (lf 136355146301546))) (node (node (lf 118209782161559) (lf 35737953443865) (lf 9224371956933029609626) (lf 70926889492541)) (node (lf 106113677893785) (lf 106115557138589) (lf 15504023779) (lf 3277149)) (node (lf 128105521160357) (lf 9445602263833815416992) (lf 128108474212521) (lf 128655343566906)) (node (lf 3959873587) (lf 7315628109) (lf 974947) (lf 3959873587))) (node (node (lf 88520954912905) (lf 136902151184565) (lf 1810637) (lf 2089087)) (node (lf 8338730055520019054755) (lf 69823350956063) (lf 130307766132963) (lf 1245208)) (node (lf 129205167055019) (lf 15369609413) (lf 9224444023324234498250) (lf 125357748158536)) (node (lf 4279914870218672078868) (lf 16040730831) (lf 8121147495) (lf 4279914870218672078868))))) (node (node (node (node (lf 1597603) (lf 99517816152213) (lf 16040714439) (lf 8523800631)) (node (lf 828746454143238280) (lf 136902151184553) (lf 16980353229) (lf 141304358985967)) (node (lf 10773348923201055662114) (lf 106115691405487) (lf 130307766132901) (lf 100066832859176)) (node (lf 1053944579064422562) (lf 56630687899719) (lf 9224444022773874507946) (lf 139651399532616))) (node (node (lf 13825851550) (lf 101717107957911) (lf 14765555860) (lf 17181909176)) (node (lf 10537361557) (lf 105015911276699) (lf 17114587343) (lf 70927023808577)) (node (lf 1368103) (lf 9371810785588751548590) (lf 131407143526567) (lf 117659824472116)) (node (lf 7449468967) (lf 3837319124235667931144) (lf 1135037413930401964) (lf 128658162139236))) (node (node (lf 10537345173) (lf 35737953558553) (lf 66526426882073) (lf 16980599019)) (node (lf 12819095707) (lf 68723839311917) (lf 17248788641) (lf 3178765)) (node (lf 819750800968704162) (lf 141300197728441) (lf 66527500738601) (lf 128655075131446)) (node (lf 106114751783081) (lf 129206375243971) (lf 140203773452495) (lf 2080894))) (node (node (lf 819742003801809042) (lf 101717107974313) (lf 68725718605853) (lf 4722929496601989447740)) (node (lf 2617548835) (lf 139100905971869) (lf 15504007363) (lf 3187075)) (node (lf 8560118005452542083208) (lf 15235342531) (lf 1117020816129196200) (lf 109964048269376)) (node (lf 12550856883) (lf 14027432133) (lf 2056419) (lf 12550856883)))) (node (node (node (lf 11275534473) (lf 103915996881045) (lf 114912858317001) (lf 2039929)) (node (lf 120407194837147) (lf 9150449853405433594024) (lf 69825364451415) (lf 140204578824415)) (node (lf 99517413499043) (lf 106115691372703) (lf 1062977070778040484) (lf 119858042454056)) (node (lf 12684992683) (lf 118211393167559) (lf 68726792478765) (lf 128657222615126))) (node (node (lf 10403111059) (lf 105015642742935) (lf 4353854988144777773126) (lf 2056315)) (node (lf 12684894365) (lf 9224227824150620029098) (lf 122610245099679) (lf 141304359002305)) (node (lf 10846928735012546469922) (lf 9371806279240076607646) (lf 1071984270166999206) (lf 128654940913716)) (node (lf 12819243183) (lf 110514274869385) (lf 69826438324327) (lf 139653278580836))) (node (node (lf 1237015) (lf 66524279136281) (lf 122610379350219) (lf 17114816731)) (node (lf 14966841503) (lf 139101174472891) (lf 1153043565163184288) (lf 3211535)) (node (lf 1384489) (lf 141300197695649) (lf 128108608659657) (lf 139650191573046)) (node (lf 105564995961000) (lf 129207314800843) (lf 1076488969238724782) (lf 105564995961000))) (node (node (lf 963870386419851410) (lf 106115288719513) (lf 16980353243) (lf 141304224653501)) (node (lf 12013838499) (lf 9298023808194401632412) (lf 8634112179769926238370) (lf 100065759117336)) (node (lf 102816082665643) (lf 13490495683) (lf 131407546245323) (lf 126456722931776)) (node (lf 12550824083) (lf 15906480325) (lf 8389599349) (lf 12550824083)))) (node (node (node (lf 1417373) (lf 846776247694688404) (lf 114912791199944) (lf 4722911483303528562744)) (node (lf 120409073901723) (lf 1531963) (lf 12913148743045081579550) (lf 1153061709118554334)) (node (lf 125905692598437) (lf 105015911309487) (lf 1892455) (lf 1376296)) (node (lf 15906250925) (lf 127007486173379) (lf 130307900350637) (lf 139652339056726))) (node (node (lf 1220629) (lf 855785096552431766) (lf 122609976533143) (lf 8389615675)) (node (lf 14832607389) (lf 9224227823600260169882) (lf 140202699579551) (lf 17249050873)) (node (lf 127004935774371) (lf 4722659250934043246624) (lf 1908841) (lf 139650057355316)) (node (lf 16040452267) (lf 128106595131529) (lf 69826438291535) (lf 138553901154406))) (node (node (lf 118207768879251) (lf 31339638497305) (lf 1126021967399051466) (lf 16846119099)) (node (lf 106113677910169) (lf 139100906021037) (lf 6913040483) (lf 3162407)) (node (lf 101716168335497) (lf 9445602264933595545760) (lf 128108608430249) (lf 119859250413626)) (node (lf 3959857203) (lf 1053962173398221003) (lf 958563) (lf 3959857203))) (node (node (lf 84122774184073) (lf 136901614297241) (lf 14832853149) (lf 1153060609606779068)) (node (lf 15235080355) (lf 35738356244535) (lf 3984965149814424109092) (lf 119856968712216)) (node (lf 129205167038635) (lf 13758963909) (lf 131407411962027) (lf 138551351017536)) (node (lf 4279914871868140961828) (lf 14027448523) (lf 8389566517) (lf 4279914871868140961828)))) (node (node (node (lf 148439304618014) (lf 4353710855362368126998) (lf 14765555860) (lf 4722911482203211497528)) (node (lf 981886983952629915) (lf 105016045559963) (lf 14967070879) (lf 1148555359906676926)) (node (lf 1026915284316102818) (lf 140200551866527) (lf 128108608643271) (lf 100067638165556)) (node (lf 8707709976289488486564) (lf 1035941177416278210) (lf 139104127590573) (lf 136354072559706))) (node (node (lf 99516339626131) (lf 31339772813353) (lf 122060220711062) (lf 8255266907)) (node (lf 10805829783) (lf 33539064504365) (lf 14967087265) (lf 1157564759124410560)) (node (lf 100617059360931) (lf 106115691389089) (lf 66527500755017) (lf 117659958689846)) (node (lf 8781505959783715651750) (lf 1044945627757707400) (lf 131407411994831) (lf 138554169589866))) (node (node (lf 100615985488019) (lf 66524816023593) (lf 1126020867820175514) (lf 4722929499901061333084)) (node (lf 10805813401) (lf 139101174472885) (lf 15772459235) (lf 3342687)) (node (lf 128104447385737) (lf 13356277955) (lf 136904835670185) (lf 1523770)) (node (lf 12282405043) (lf 14027432139) (lf 974899) (lf 12282405043))) (node (node (lf 101715631349909) (lf 101716973658265) (lf 2072797) (lf 4722938507100450308190)) (node (lf 1351717) (lf 69823216705591) (lf 128108474425541) (lf 136349643374616)) (node (lf 129205167022243) (lf 1026932878649893058) (lf 9224444023324234498218) (lf 126457259802696)) (node (lf 4279914871868140847124) (lf 13893198023) (lf 8121147479) (lf 4279914871868140847124))))))
set_option maxRecDepth 524288 in
private def p2458785 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12b434f48d78886235a4e3c55b0c4927162af86288c57157c31549c3894210e2401c1190dbd168e15b82af0152200a2d0c5a10036168a4e0c6530afd26fe09e82308fe31fc434089bd85f21cea4ddc9bb0c0e18343cb49bb8e7e18143a749b98f7218143c649b7828608e24dac019002e16924d9c4750cee26c622d8457033a02a4411801c8bb317642ea89aa935f032c194c0cf08750c9e1948021064d26b624a8682922f13a448b49ab80a6111421949a98906121400e49a7868e0cf411849a58032006c17449a3819e0caa4d0c30f00b208ca4cfc4db0a3526760ee82f70439266e086850e93330774305880c932f182c28c49958c1617924c9c19505d126460eb81d50e71263e0658440931b10642f2498b89ae13643d847ed8c1a1fb24c4c10509e91b3637386cc930f0d841ea498583ae07da4c1c609085d26060ea880e92f318cc4bc497f8c62197a4bec1e70bd925ee31e87f092f3162c32f49778af611824bac631127925ce021821292e318e4340496f8af60ada4b6c033013525ae0ef85ec924710644914969826e14ba4b3c5ad0d0125960f0896389be19542f649618a9a14ba4afc4490c392576322869692b707842f649598d6e188a4abc4dd02321544288495585f21a024a9c4d909e91b46368801e92a31064218494f8b5e19fa4a6c2ff0d0523ee31b88fa929707844a4c6510bd921ee31b887a928f0b0433249458ba615f24a1c1e105612506024808a927f12f4313493d858a17dc331493b8caa202249cc1d503ed24de17a85ad0d3124d60218216851f0a3c0248292907317e40828838926704142fc81f69263041427c492f8aee0ada496c58909e524ae1c98553078124a60ea85e4924f04140fb4925820a13da491c4d70bc92486272857c91f3182447c491f820a07ea405c60d101524762c584f49237179c48cc1430a69245e0a18530922b1924237867692271914339491189de17b2487c5af0a31243632886989217014c0ee821e921309ac0ef8210920f16bc28d490585ee087a481c58b0cc11fb632087ec9203075410f48ff85760cd247ec5fd0c351b1e363801491f70b0433148f9870e10ba47bc31106b521e6329887885db162c27942eb85da005c17540318062019a47ac13d02d12176171885c91e70fac1f3850c91e309b411848ed91da23be241859d0ce523b643a88eb8ce619d4242885c91d3208c1e948e58d2e1a6c18a883091c323843d448e391c616742cf88e491cf137428848e588f60074171867691c719cc33a82e108f523863c085490e2d201e05f80cb06b111ee23d880691bf0b7c10948dd872214b246dc0470902109a453c443114d23660e4816a91af14fc30a48d58c7a1a0a469c4a1071e10fa468c5f30c2d233e2d6867e919b151c30b48cb85f61a02463c607118d23261418626918f0bec34148c5891e230e17c86829183137c2f648bf84b6222245ec04b084122ee0e383528dbf078416482108da71b7c362c01f0d8a1b4a41fc5f7107d22e62f5857e916f0bd434148b58476189a459c35f073d22c632985ec915f09ac31448ad85aa19e2455c2df0ced22a6251869a914f17fc30a486586222192452c4d70a3113ee26b851c89ef13dc2eb84fa910f0c1444348a3827a14ba445c1e70636222a450c4b5113f171c34b489d872614b242dc13d10b5226e0dc8026913309f43134897891619fa44ac4990875224e1bb841c9123077410e488f8abe21521fac68307ea1a02446c5ef0c31222e32882b0911317cc30c488783ce08ca442c48f0d05220e35b888184d6189a43fc37d003921f60ef826b046521ee15e866290f312ac1e7846090ef0dcc20e48758b3e0072439c555050e1892438c0ed030521be350867e90db1af4311486b8ca20c2c3fb48698c92116a433c48b087521960ef82650465218e251843a90c311ac22d485f89161a1242ec2e10039216e0ef82670469216635c862690af1adc3134855850218a2429c37b08fe107236cc5f10c35176e2f884f8870b0e1428c41ff8dca1b620fac1f50bb607fa428c6b9109f09c4313484d8a9a188a425c5930c8e19d2424c6a10c45211e1c98530891b182420c848d071210ba422c1df04d608d2421c393087921062f9861a907f075c16081f6907b1a8c30b483b83aa08fc0fd483989ae13d241bc6b10c4d20d6021842090670b6c00e482387c6208a418c407105120be2e48407004d20b609b85550a6120ae35185fb0d0120a60de8026904f17dc16286a50cc120961f281910039208e1f2867290430a8422d481f89d217b240ec4e30bd91b0636080009037092430b4819806217b240bc31f096e1a7a40ac03703f5204e15880cf08b5204604c845a901f014c10f480d825a0872405c0530861202627285ec900f11e400e480585b21ff2401c57f0b0e0674400c3e500391ffe27583d10b091ff62cd859900391fee1e787f98962115a3fbc1e105920ac23fac5f303ed1fce2f587e68fe3181c17f86808fdf0b1433046e9872610e2367c6090a311b0600f86c10dd21b3a3f6c1dd0bc91fae1b183610af9187e13980888c3b187c2ea861c8fd3017421e47e7827a14c23f2c04308451f8e08582148fc3012421147df823214423eec2550e751f6e39d87d984be1c1a3ebc73d08861cfa3eac7d30e76095438f47d38486092439147d18f861f3e3d485390f65) (q (ReplayFast.packedGroup 6 0x122c47587bb11c61e7424786230f2214dc2a684390f660e0426d85af132d28ee51d88c295db121433b4aeb899a134c1fd8416950f11fc5434a3b9476259a574c47d06fd07ee0fd8ae7806e2b8a51dc6bd14752b9635e88ea95c31af45424a3b8c7a213c51d496792ce1c5a56dc4a514c71284013496792ce298a43ac59d10e92a4e05684d294c71f0c3c082591525259e53189671185298e56d8ae114c5243e26d890e953b191c54e4ae388fe1082471c64911c52b8624587c30f8a096457087910c2e150437487b295c30a5c24782e30f39298e56d8a6295bb11bc24c84cc94c718f43e187c50d060bd417f874914c61bf4071826f06ae0b8442e89a9082a134a531c63d04b2185c531867f0a82151c22385ad0f661ea43c8846989ba11a256dcadd15b62b843e18a930f01230e31e88c30ee52b7656e8adb12cd2b8612c82510ee9259e3e182590c2e1f0c12c877305762a643d482f90c7a14dc2a087b309ba2b843c8896711392b86247879d15bf11ac5564add8c7a1a0c17c877315b71aec3e24a8183d22a0256cc12d11212b5e20e8ad586c22b4e1f0837e94cf299c30b444d8dba10921eec64707b90a660eb844d05312b461bd8422959310ec210802915912b3e2a68628959b0be446a4acb83d20022564c421083a1b74026835f08b6116400c8653158f0ffc1ea4ab99572115a562c1eb0bd92b0e01b891e9583013c10f4abf83d22af627685ec9577032401a4ab98192117a55bc1450a692a0609f82308dbb029c015804c8d87029c21244698a9e22721eec5930cf1040e0ee8a808147075c16088fb0cc20f74081846901460a62234c4690d861b7255ac05d046610f40f481eb083a0d7c0044ab388c623ea558c03708412abe1bd8514955b0dec20e4aab86ea1072171c64908ea19cc33b82e3136111ee32486770cea167c23d4867843e1a0c027886695531de417b874e954f07a40f58008954b01744214aa3857e11042558026857f0e6c0134103857e040c4c24aa189da05d44e04a9f89be165c2894a99820a2612171c2e310ba208c1f7845f153210924d8c6490cee26c43394a9d8ffa19d254dc401130d26ce32484750cee19cc0ce89b3152e02cc00e882308be2a660158a38952f11d42104a9594ca185a360c05d087504a609581290d812a4e2a5861695231444286819b02392a1e5438420951f01741194a898c8e164c54489a90ce52a36096890695171d3c47687789513167c26f86470cea06640c785130afe16141ba840311d12a1e20e80370a0a07e415c867a950b15643114a83851218b2540c2ff043d29fe203839c94fb13742a6852c94f70dd41b44a7989ba143253bc1d7131929d613b862694e7154c3114a7189b21792475c64714e2122424387fd11d529c632386730cee29be17187fc94db0a243134a6b90460da41f783ed0ce529a615c898494cf299c12f82550e09299e38582590e452996532824d04b21c7a532c70504861c1a531c2590c31281615d8a0494c318f451ac9bd1469297e0b8858294bb12d452dc4b7004d29661fd84050781295e17b82bd066529560bf85a294a7012c16e821294a3294438382630ddd2946127824d0dd5293e30a85fb0c021d3a526c1b7037603f2525c1410a6929260128401148f161c4818180948b18dc319875c948710142008368948303340364a3f888a202a483c4db0c06241a51ec2f905fe1cea4dec683129a26f251bca370f82162c3d74a3b929a1d2251cc0c9013528de3e08a330f5d0bb64c582ec946b1d444638738946713642794a318f76162c3d4494d8c0e2532517c4ed145b078c2f64a2b8c6e18c43b24a2989d617b2513c0cd00d128961bb83ba9447139c2964a21842608640f1811e943f011c2104a1d89d6286e27680089433108c05a841c942f07942f6444f88e6113a50ac0630465284e1b083731421283600181e5141928462be89030b55235e07688d6941f041441f444f889e11dc481801c941b010c505c2150426066408f4a0987a20f24227837f0839281e2a98628940b075c128892693f7156431449038afa06442c348ed8c1620f246bc18d023920f60ee82f7048a2032373c5fd11ad1b9635d88ec8dc318cc48146d78bde20f2365c1ab13f51b0e37086c280031b9400046c98dce1b5a00ac6c900291b0e365801480031b0c0004a038a6e150438b81190a7e1e041bd851109c2138c0048043084a17ac10b80b70a2a06741f8801c8b4719542d148b98caa22e24d5c60d1355240e2fa8902907b17ec41e4a018c9619da4dbc1e9136d268613789a091f717dc47d48398a7a20e23fdc6530ff520b6274882c904317a441049ff8c9a2022413c631104d20ae318882a93bb06344ee49fd84fa1b7a401c2791005205e32888168fff194c3ff498787c2261a4fdc18b039927e60f389be93ef006c17949f5801a02224f9c3cf08ad27c61cd853493df038c26949ed870e123c20c898293d70f3c27285bf0af9271e14386bd138d27a6006808a93cf123c33f49e5822e143a366c177055d007e366801e93c706440c141a98352069c10e442f891e106421749d983aa183402989d893c3156c31449df8c62198245cc8b9055d2776076812293b703d407982ae93b3090411049d7857219824eac18d055d274e261835293a3105426549cf82fe0aba4e6c36b09f1272e1c584389393) (ReplayFast.packedGroup 6 0x9b45a14b0d83ce2c3253dc4e114f52f561ff8bfc8a07140c5ea4b9381da2e4a580c02f160130ee1df83f90785237646e8026970700bc5c14a0184ee27ea167c2cf140130e60ee8220986f0994188823091230bfc4484939847a24e261ac12d043930ce0f685ec98631ae43394c2f825a136c5944c2d83ce0c6c1184c2b80060132614c6570bd92dc631b8b70984f156c60e4c258092308e13f8214984300b42f64b718bee2dc260fc2790421307614586288cbf17bc32f4c1b83ce258a60cc0f5028d305e076811e982b04d41184c1384fe01244f44c118c8a1abc4554c0f83aa0882606c31111e106962fd85b9105606946024c0b88422266536889900993026002804c980f018c01a4c0589ae146a601c1df160d3006325897c97ff03ac08f48cd84be17c44664bfd86ca0e7a5fdc5ef0c292fe62fb8bf7858a07540fc4a1386ea284a5fac6310d052fce13b862897e30c4434d4bef857219925f6c26d137d2fae04c8be98cae116a5f3c637057a19825f2c3d108ad1f9e2a887e686cf0d9c1cf43a386ce0e8a5f1c6ad0ced2f8612d861697bf08e40ac823297bb026415a4bdb8bd609b411942ed8bea0bb25ecc09908bd2f5e1b1837e97ab0d8c5ce4bd38a7e186a5e8c08b011200a40374bcf80921082438c13702c91fde1828265002e2f3405380ad0fee0ab41a98655035621c41084bcd84ca084a5e5c5510b552e163268b8495a71fac5694b6d846a2db411949718c0625c25e4c65502fe16125dfc215042202cc5df4bc783c22f161088bc385a20b4c00e4bc183c6138c10a82110a1e144405983ef177f067400e4bbd83da2eee0f780089773155442a4bb785020a0c0074bb5837a0cbc01185d091f3111447c4bb387e202dc00e4bb188ae116432b80bd014a026a5d7c6470ffa0b9c33b4bad8cee19ec2f484250a16085a2ebc5d709f12eae09d852e975317241898698974f078c5d2c1e500112e8e5d087770d4e1f325d0c6a30d521de259ac1e509ca078c00481df03c2291c1f2836106ca14d40a389570b552c4659a845a843b075411e821c8baf175c58849999332183410e821f025a014c37d49998f1a26643aa4b9f816e02ac1594b9d87de0dfa4f3c63b13cd2e6e1f083d2839b06540e64b998152026a5cbc37d08492e5634a8440972706340c04b9185be0cfc05880ad0cee17a41094b8f815602725c6c4e50b7a14d25c5c213042e0a0408f49138d5a244a5c4c6bb11d527e6136830513f12e1e03282329683195427285c116812e162de8698918b190c4624b83818a01a2502c5f914092e060328238886310642184b7f817e0d6a218c48f08612df629b861c96f70c6c48648858c76221257ec55515f92de618889be96ef04f44df8b7302c12dd622b84090af92dce0d781cc96e30b043304b6f84aa185a5b6c1b90291068606d84ca81d306940d040e781d2039c0fb41a183420cca5b5c6510d3d0b0e23184c883130b0c0fb8189066524160ea823d12092da60be82b696cf06f41964b6582fa0c7415b4b638c8e202247fc23d05ee23fa5b0c0bf00dd2d7e2aa8628892f1a0c1fa849693b304b44ec4b5d8bee19825adc1470a6916ce2d9801e86070ffc29a40bb8c0e0c0c10f80bb0d052d6623f867696af07744074b55867e13325a9c4b308ad2d4618a86b509521a6a5a7c30b0d352d3616482ae969706c40e54b498d5a25725a3c5e906161ad45a2c49d0d352d0e09c830d046d2d060be857e92ab18f44aa4953820a254a59fc4190fd9219e3038866967b04b4305851a96770a2c31348e58bd2128c4724b39858a07e2493c2c5124d2cde35e88988d9f14ec26b83870d9d2cd6200845e9667091c407c60d101d2cc62cb859500392cbe02482128b53006400b85a88fdf17dc3f74b2d8c1210ca594c60916512cae17282e700392ca61c385430a392c9e16b82d9135200741f78672936726cc23a8b258cee19cc16b82d916470fbc00e4b218126117a58fc2c503ed2c760c882b496370ac40c782b6963302f42654b1792860ad40da89e2962b04642874a3b89aa28ec2794b1389ea2c462f181f69413194c369846b0dba116c504845e916b11fc3398677033a22d400e83eb0992134c1a28b0f8186039245ac0af016622d2586c65106360aba585c5970b2a084410a8b0981660072583c26b046123964728438960b12d42e3869e96071acc5364b01818a019a57fc4e709d2002257ec13d04ea059a57dc421084602dc43f4af994a620ca523c5e90bd6291a57bc0e301152bd621e840511652bce22484450f2528ee1b5841c8923124433f48fb805201320fdc717014707ec0518a3a85331af453640a395ea2bcc051825104ae08fc3b986fd0e921af453a40a3858218f447d829901452bd631e868315e70bfc17c874915cf1dcc561c6bd109d2ace0ca81ca947728ec0fd4a9988c61082543c02300d128ee3e1825905822a643d481d703f200dc51d878106f62acc2134a3b84b2152c36b41fb83f61c5a4b3c0e3099922d635b847f084e134c26683fb07ce188c1da841683f7259c51d81fb0f8a1adc45a8a8703ae2b0c15d8ae703f12b0e3b68ac315c52a1e0eb86b7150e188a578c19d05d107ee0fd87c495df1084211847d132f0eb4471c35f06fd1b4e2358420892f1b4c24b41fb8d7a213c3a4823f11c61ea408281d703f5238e35e884f0e92))) (q (q (ReplayFast.packedGroup 6 0x1a246974d37896e12d468281451a6e17ac0f48d469a6f051411c8d4d086e292a682c1eb004e0514640468d894634143468d669a0b34dc682832106460afa682cd3703d61a7c2958c808d1b1a3434f8d53136e3554220468d86420c8c34689f1057e00242738d05045e14d26b3c8a118da1a6a6b2c05d04de08da2fec5fd0f65245e2fe89170f65358e00881609ac3128c21c4d5f827208e26aec0051a9f108c50c804c8fe7155c1c687f29a1f12f420e4b95894e2d2248bcd150bf6343c09e89171a9e2e045ca800309d227c401283210b92342c4db8cbb0a6a14bc0ae843701fa05b46a8cc91084234740264b95827a353c5c08d4d06420afc6a88b9515fe14d25cac321057e2e526a7c1eb03d2353a6adc95f0dd935665c08d4d06421a4415f85349a0b009c1ca8d04998f171c66349178aae04f41c989170fe614cc6a68b959aa62e526abc059046d353e6a78d55873200226a7c5eb027a14d46a78d5380ca34226a8cd37096a009a6a7c4a3088135365c08c811a122bfc6a3cd4700112e061918b809a970afc4e180268fcf13743f34d49861e0c3415f4d47873214d26a2c26d1645350e18282b09a83128469fc41709a534f603180089a77210c0318afe9a7330fc5f648298812033c4144d3780c6110269ac1c9030917ee2fd87c69a670c3c18680269a6317042df80269a2b17ec68a87c69a5f0afc21c4d159a2a343c696c06510c534ae25b80650a561102694c1df04ce26fa68ac5ff0f22345443149f1828613a401385c713e1349e0a28d25857e11024e4c64f139134562fe8d150f65345e0ef826718993456687806303be342468a8aff0a5e14d41cc839b072610dc004802716d633bc1908c7704ce09943228d17022603f468dc16d1a36085c691cc911a3a348600e8d1f86fa107268ec019015a346268dc2ef003202bc05b8d19882e132a68acd0f028a009c15f8d149a2f183c2b44d15896a10e2689c4a7004d34460c981ca9a1f17fc3c84d0d99221082685c145064208c2684c5c70b92009a683c11b177e144a682ca5d08812dae18d8b6a990b127c6424d03835a072a2d9c5b50b6534061378886964704f411a4833804a008c00e809d079e073c2d0819e8d930b744194189884210740598b2282a3011c00e410788b6115c04983c9003903a616280e9066617dc0fb818902a204c4364810699ff195416b86cc97c711fc3228be299fb157c13a862899f7099c0ef8bbe99f333e437882490ddd33e6130824f0e752c3e2698b0f099133de320863f0ead33d609a800899e719d43398cf1890e2caa677c321028a31dc2f4823099db04342884ceb8216084253fc52f14fe14c2674c6bd0c4d05ee0bd802699cf11fc4894ce58b921a62671c143026a159a670c2cd0596007266fc54f11b9337633c8cdb85b2336616b801c99af0b5c4d4428f84220a3c10b4cd585f22212669c09d003a031c16b8cd182e60aba667c23b0c2d33362fa85f70e55332e01e84209993332438885410f49332629c85470e252e3e15a82af018e2e3a663c3910a6511de23b84730039331602480b10841330e2f4823100f608e257cc04915f1247626c891c998306640914cbf82c2211c0084cbd83ce194443184a300c6019434f8439080e009c64a81b7056e02a404e4cbb84e62a3a65cc4e7001132de5958675196b066c10b491b880a102448d4cb38ca615f2658c699195f2ff411c4cad9352169a655c3ef07e21092654c119162a14441f78bbe994f1f1c17d8772948310dc5204ca58bee07ea651c4cd09a20fa420b4ca1894619444548697063e20c421c4af9965e085457c8c9f833202dc1774a21833a066c10c4045808a09ec5104c9d8ffa15fa61fc2350a6230fc2974c9b8d521dca64cc43b192f00a40334c958ca20c7415781b70d3d24c629e84d70bf224c2649c5eb0a62288c0dd8146992311f4240801c991f07ac001884504d600a450547a388e6117a3d0c7a10f9a18d43d147a18c6218ec3d04c8d8f8a18c43e341818afa160c27681b503012ebe5d7867297472e8c3e44c8b86f62ab4286851114320fc4644c19b0039321e1ff836507a532161e4801d08e2023c22d4c838aaa14ba423c557108d3206031823898ff04345264c7d83da002263dc021004a0e7463cc00500d131de2e4869e98a303146284c75815a0392639c54f0a5d31c62508c6f871e10e236ac7330e4e110c0718725001a2f42364c6c90da9206e300881a98db0c8c190802698d7038c2684c6980c20022633c4170991319609c88f098c705142974c6185fe1a1262fc199055d31762d788a4916f18c445b4c5b84e208c262cc6310cfd315e39081dd0e3d31561f183d498a708f4128870698a300bc04d4c4f8d3630fc34b4939820a24e2626c1390461312e05982f2980b049c6024c498642310a623c4b5188b170c34b4c438b8a1a62620c1bd0b9d30fe0658830987b00340b54bfd8376009a589c0650875028e0a780a2929f180c4a742ed8ad60bb24c0c2411301243e301890e942b07ac50a45cd814e00722e5c5cb004a17324a7c639129d29862fc8b1294270d8c5094a49852e29823f8c63d0fe12606306898088a31024524444f88a2113a4bcc5f512f125c62d7897096cb19545b248858c0a2212218c605086125d63528974949713a4525494d8c7a25325e4c4ed179127ae32989ea9687) (ReplayFast.packedGroup 6 0x362c3e14dbd868236f26d5c02b1b55370e3028792948b29143b186410f7d37063138dbd867e134a6ddca310cc136de324864f146d35fe667816094cf17ec53349259762132a0a8c01900360bba069c0d30bb6009c0a886571afe36f44924d7f89c614246db492582a2034c2ed8027063a195c6a3829f0cf2261c22b848b012607b418b8307035e06d417a836b124a207c6bf8dbb1aef35dc3e24dbb9b7235cc29b8d919b2235c63418d709b73364c3a7860b0f7135fe40f8d7f0aca0ddc00e810f033d364634187cc924b054406985db004e0c7432b8d47053e19e44c3845709160c5c18382f5174235cc6e087c682a3034c2ed8027036a06f444d815109c614244e0892493b31ecc38b87490dfa27643c84d8b8d461f1a3d3c7a71b0717bc2fb87328f4f1f242f987348bb7033c063845b08b2194c4c3415182a213b43298da682a336ec0da81b90042034c001836b0a6e261c6e381510f4e24942ed855f084236ac6a3862f0c92360c3508627041a049400b8899009a09dc1934d839b06122c17a84991b15360e3d787cd0bea28da2edc021037206d40a889250006034c4c387a706ee0ed46e38dbb06d636e429b86490bb61a845d085630212134c070801c8bb70bd46c085fb0c5e03fc245898b0d06176c3d74925800636e448dc5e712351e9e492845882a3371c06989871b760084003800306d60dfc00c809b1a8e179c0a885610f4e1a842b2815d0c4d1e9e17a85371b8603fc32485371b061e9c4c58d909b8703fc3248dc29b8f06f46e383ad1495371e0698987037a0084003800306fe006404d8459149612641ce4dc594621f126e1c7af0f8224743e64dc18d0636fe2fd86070e9536ee3278dbb1b7b13b46d34dbb8c9e00840018db9924a351a6dbc1ed037236d60bc80fc9b670c746d8c31f004d36be67c8616919b17ec46687ae9b0b136427c47a78f4a25c43d34a37946e1f326b9cd731b09233638e88cd0ef136b6515863d0ec5369e0de81b50afd369605187329b0b36143e64d938c06181c3a24d819b021f2a0a8c1511a6b033c063845882a3009c44d8151036a246e2f480fc82a3000c04d845e81a7034c6d38d93076e0eb41bd837702a213b432983cf0afa20a422b415180460094197832b000636940128023000610846d5891b093610842f3843902a22b0c2b1415183d2000c09a826d046a34d4084815100d1246e2f389191236100c22c4dab814e026a6c9c0d31b4e364c284849b1b56194c4f94dab8046009419784e3030a0cac561807783d2159c6718dab04da08d4008807708412b2656484389b5707a42b38ce304da34d607e8d3502c136a62fd8614830b07a40128023000627ac0a185ed01fa246c0c28017013611641ff84031231364e01180d3000e000c1bf801907c2026c6c94da781a6008c001864f1b4b2c44492c09b014e10822c5c7bb0f521f1438b858b1249368e29a80f50bd9368626483430995367e324885d0cf136763648d9b84ca08426ccc3ad0871365e1da84ca9b2b19e419e86729b27126c22c4d918bea13e26c7c7c10f9a0bb43d74d8d89f20bb439781050e2935c66668a36937335c44dc87969b1726e43414d898c2a361e2f785f10f59361631886390f7d2e8e13d8b2e923b17d448e4ba197422e8a6c1c7bf12e21eda6c0c7bd12e21ed26bfc28119d531763e387b30f761ea43c88d7913723172498c7ad0f6e1c6c498873493071e443d98d79130535f63e38d7b8f66241c3dd4d798f660e1c3c0414b829603f24dcc6031371262e4c587a709b61e926bbc7c71aeb1a943b94d738c6218cc3e040d383da195c40e80d29ae318244dc40d381a6195c0038b111ae60f1422a83f706fe132426583431ae135ce32b88338936115a22ec4e91865034e0f68657103a12c422e80d3061607b432b800316220aa414f809308ae17b41e280f117ae157c4194a3b94761834305878c94771cfc304874488bb195c22e83c519b9117632b845d053e19e2069c1ed01a6138c4a440d38cae034c14f8b1081a712c432b80d3113e158419bc3b50991034e25886570a6e115c18586a1096207b432b802305ea0f141e783f716221b4c15485ed099631d42e6804901e2034c0cf81c10f861cc43e285f3146228ec3b68255066d35c61e281ed0006195c22d82a9053e024c33c86bf0ab2157c2f680f1106535be63a84ca9adb032c06282b69ad70314017806e8b07105c26583d5176116062c185e70b0135a600c801b05e12f963298be495db046413c82188dcb1aec57686e497a717ec12d8bd28b63137421e843b080a0d9a095c12b0b62146a6b3c3e707da134a6a9c1c7061a0d6a47ec5f111f9351e5888d2f930e117a696c47508f619cc2c98875015202cc588845f130e10925d0cba10eea1a943e543bd86da0ef41ef83689a4b0f9c20b4d1587da1b224f8c5bd13e133be08a821899bf10e421d839b0c03016c01345fb8c0217ec3a449f18c9a1a7a48bc5350a6613742b4468d89ba1544297468b873610e2344ca5d0dd117fe26e8cde8bf717fc2fd87908bfb13742a78c8a8bf717f42fd868d0bce17a4344868b0d260c841918d2513e208bc6ac46938d3a354c11c8d2b1a4d1a2e25b84b50d261a3c69b80268d1317ec68a89170bfa1a342f4860f0d161a246968d2f028a33bc11c805d0d6a0a52696cd2d0bf534be2fd85fd0d1a)) (q (ReplayFast.packedGroup 6 0x15a429b8e6b0916127c24d8499004e370c0a28a6594ca1f1a735c3b51c660cdc26589870d7e03841a7802501c6013400180290466051a732c56906ee0ed42b1846b0da6012c021801d1cca148c7348e33093617440db8009021e246a734c403130d39962f483b5075a0024732810f08a60cdc26586bf069e0d341084e678cfe38d2732c00914962494731c49f1ba93986235864f1c52351c21084b31b55397e3d785f10f951ce63a882fb0e71397621e8e5b8052002272cc4ed02f6270272bce4d0841395624f845a98af023c04a8c570039394e00e8e5180820022727c43d0bda018c50d4e4d88ae391422f4e4b8ca6116c2e6802b18af2a8400449919322315a724c231001204fc0134e4788ea390e72186491a8e2a5c722c0c91b55390e3248e289c831bd422186f294cb299471fc761129a1d2a532ce3d14a22f3c5324e3d9742185a71dc145047138e625584af142a009c54080089c6f314422f47d38fa61f7438f4b618bd22f7a506c08b141a2d840434e35974228da719c459099602f46ef4e31999e08ca717cad506fe0fb422b4d818ec21dd417c8d809c5b1d7417c87709c571d843a582ff1b0138a622b833b0046261a713c6811c4b1ecc2d787ba9c4709f4109440b8936102a090c1e1024113e607f84f90c2e1d0c121872a9c4305dc2c24e1f977a17b270ec4ff0bd904860f6812085370c2c18e81cf053625224f9c1e113e5386e065802685370a9414d819e8eab1d543cb4ba58bda28bc5d241818ca600141e881809c331a9c3b94e17913614d270ac5ad0a69384e05a80b7042d34d60118d349c23099c6f94aed8d922bb21a0c33f06821342707c0fd001131ae35a8c6a9c1b1f14705cc9b0f8538161348df29c03032c063800903d600d26feca2f0011378616082bd0e45034e23580d29a6b00941974ba19b0e1eac2fa87c88303060423044f389e61ea2228c4d1067e189a0c0c0ab018e026a069c0d31742194c0c0845109fe369c1ba85db1bfa194c22d82a712c527ce5e1821688a3176c0c08de108a236545d080d31a6a27ca6fecd95001127ce56a882913e511466f0848b03022e8432980d305ea0dac0de8307063a06d418b8da7168211444f98db90bd602641e48ad5056a0ed46658bc30842010400e82d7161e1a8435f855f12622fd43e34df9902200226f0c0d31742194c0c0881117ca00224f9c6530b020aa422f4451837a1fac00441818302034c2ed8ba10ca613fc6d389f308a2009a4f9c6531b4e194c4f980269b3f031c22d418183022e842ed8653004e375c5884d3586de0022569c49d0677375c22d418181a62e842ed865306d606f40da81af1b4e06043f58ad309aa17ac27283c900120edc1d683b5199610846d580430052010422d843d003a122c24e89b91a6a157c090819f06762c3c35b8e0086771af419d4d35884200a402181b90a6e34d43398d9f0d420c9c11a8dd3847636f43b087cb159a1dd26dec6170be617c43954d35808606bc0dc85371a6a0c9c6de85631b8e058407f87c30f4e13e430b8743049e1be269ac029008606bc0da81b9061a08d4700815d052906060de8a5f03012e865d08d350cae13fc6e98d469b43195c4088bb508ad3656013840117b3195c5ec40e981ce03a269ace051a6a19246ca4d359c0a34d45d08dfd06f60df46d08ac3065e009420b8dc18d7a37026d0cba106fa0dd46fe8a451c0a142406982f50a6e371c6d08dbf001224d43d38de109161a0c6df87cb1bf2185a6f0ce051bfa34d46d08de0926b1b240f289349bc30cbc0128de09b3b077c6ce4e098f7e1d343db8a8d0e352a566df8a951b4936fe2fd8dbf0f9536963b087cb1b4a1c625fdc5fb17f5371e6e387c496ab0d045aa4e078d92085a702cd35174213fc6fe8327065600944c38e050c9219e422f80a9158a026a702cd351bfa0cac06981af036a2e84284837506fa380e00484211c03010c02082eb033e00723aac755194a1c9a6ffc5fb0c2d37f65d084ff01a6193c1ba8d470bda00cc0044d358046261c69a4de38f9a180c3db4dd9804a0c925d0cba10cae034c6a38099054e00241b185ec965304b45944bb586c200225d0c5db174219246a38dab152d2e862ed82f51bb22e846d0832f176a00940dc8de30932379c6fe86bd084236ac6a385e70a6a189c1438dbd076a15926fec48b13761f1c52287c51b8e1a0a6fdcd55087936862ed830d1baa36826f9c1df042933366668df29b43176c6ef898707ee36826fcc74f04861cda6fbc80f0f2937d612b8a0e9be71eb42fc8734911b17ec4464ded887635c621c802700c60e540044ba19bb229142ed80d305ea0dac29b832b064e00940de81b91bc6122c24c8de7174210846d58d470bce14d44dc8d711b2335dc6c84d71884221145e7804300d12e860128de7148a0dac29b8ba11b861f146f685611ae20dbc6f8c4211bdf010c0044ded8a6a179c6f5cd471bd336ac3694de7875a37726f2c75f16e21cc22edc0230bb5378e01280211bc3261c6efcdd708b137761af839c9bb700bc0344dd98c9e351c0638dd79b5610826eac49b004d2d6e2aa8b5a9ba70a9c2f647dd8fba1d2c11e87748fbb1f4c3ee4dd183be237a19dc33b09a5373e5cc86789b9b02a46284dcb9b9618f431c875c9b971d9432087c09b8717ec6e187ca9b9317ec3da86030f95162e2c587309b8f) (ReplayFast.packedGroup 6 0x1e411c41a19c822bcc223877a82ab1a0c71685af149d01de0d086d515a6070c03b815486a310141cf41878932377c4c383ff087105561bd8dc70a1205541be85830aa21f1c21084f91b56351c2f488f1030e377c4c383f7004a132c07080e3069e0d44026801102c2000c0a648f18d92307a2c1c37b02aa142429b8dc70f8e23c42c187a691e3371c478858389f2160a478cdc71529160e1be89350d92377c0c3858307ee2ed426581e3069e084227cc48b1cd905561bd8154830f061c264415586fa1f1c6df8dc7148a055473e8187882e0fdc6ef4185893236620aac48b146901de0d086d515a6070c28484ff01a605541bd81850ace061c1368a1500122a0403b41878ace1afc0c3805d0da6126411bcc750999061e5538bde830b142427f80d3030e018c00481e9030a261c0138a4d09f210dc6ef4187974a2a8a0aacad303421b540e180d31b7a061c2a88155084236ac4788d4682ab1f1c6e18dc70a6e1afc6c08deb0bd205543d38ccf0936377c1fb8236999f009c09c8cce830f2b4c6e38dc30386034c27f8509034236f41be81871b3a1e9c6d28567154e38c47238e589ce31d7c0fd87308e5f1d740fd872e9cb3159c6e18dc70a6e009c0a28ccf999e08c2718c5371c6132ce0178008830f2b4c0e180d309fe14240d08dbd06fa159c0c38cb31c8f0614701ce5b084132ce35f8e70830f070c06985090daa36f41be8567136e2e940e781871c052e964db8145001207ac11c4aa995521d92483c907149f1d6c17c876e8faf033452741a183861f5c011837b06fa105c0d047d783862b4c36a837b0046261c1be84170fad293e06284588faf1afc24f87d708b11b5629b81c309fe2b4c72386d50aa2371c3298ba5149d1f5e05e84ce8dab2b4c72386d50386142427f80d30a6e36f42b3837d1966374c6e386530bda1f5c32985ed16ea36fc5d387a703e2396401385ad036239dc00e80e106a608ec30b87610f9625ec3a54b758ca62dd2659cdd30ca620cc2f68ba70fae07c401380f901ea39640d8819f1966007473fc0471a1939f635f84c896eb0f3c5ba4e7782e239d60e2819e9ce705ec68c45d38ba636aa738c417046f10842698c7500fe00f403a823719c600226e6c1df04ce084236acad3038614dc7238dcd0daa15446e3837d0d92293e3d38a948dab37347238ad3038613fc29b8dbd0ace0df436486531066374c1cf843f0bda1b543ebc02d08411b563298e7108b6122c4198dbf1b8e07c472c85ad0daa1d843e487cb0c6e19fa36ac7a71b7e371c21080b3009a293c14287d70daa090c468443f893210fa738c0a912d9373617581c309fe22c65d388b0887f116c6e6843e9c8f194c0e184ff1c1f2a9c2f64dd39066194c24f85d308b536f61bd81c29067194c1e788329a3327045fe8e0e8343127c0d04cb380220a440b04b538f021bf43a48d7913552b4e56984b30c9e116c5a983e1038602f4011837b1a312b4e3278ad2984312745324751858a1d42444c5fb11111b9e3db87950dce1e12524c9871cd212c434e48698ee60bdc3a444f9804e292c00441c3838611d432484f915722b541da849f163221a22bac5f903f113e60e184750c92034c29b84f91ce219e4339833b17121a84245849b09321b4c6e18e4d01660f2456a801d16560edc0ca8199031e15d42b18c211cb2327472d85eb17be32cc3b08a490f9532ce50e8ccb19f236f2610cbfd1ba605822bac1c308ea192427c833b0da639341e4849b1ced13e672381c389f2194c23581c3093e38bc22d83b51631070e27c8e711b8e11ac3298ba101a614dc73a849b0932370c65985610ac61f0c01383b7076a3084276800906ee10846658e4d008601042ba857b003a070c0df81390c2a185c7398727088e1bb2610c46b0ca6009c73c83c90f86370c6e38ba1084239ec0dd81b10c2e08ec0b08e7d003a042461080089cfb02b405984d306a61afa73dc6531cf20f2472c89c102e2394a73cc57d036e1612659c4f91cea126c2358cb30ad20ddc73bc02709ca170472c89c102e2394c2104e7589f211ac329833a9ce7090c12d86ee9ce311ac329849d1c5e116c1da84cb1cdf02f419d4e6d8e9225343af4e618fa6185a71ac1711c6a0022725c5c514bd38d609980fc98af396400445d38042174c62b4e2b8ca6115c1e784210676392c6edc0210ba532ce329855713d6139456a837f1c5e32cc3d185c10192009a467c8cf0f8d33d60138b61827208c411c82731bb5299634f8e6908ad13e60698a6508d638a47308dc7148a0dac29b85e919ea155c2108dc916c213e42458e6b1c6913e62ab8dc913160ddc1da83b71b8e2e841b585371c660cdc26589870d7e03841a7834d06a2038c012801d1cce1f1c0268e2b0006053427c81609ccf04541084cc3893210e25b0c3b516c223c401486bf0012134c19b8135198612645134cf58bce0dfc1f38cf49bcf1eac51987bc99eb158456a8dc7148a0dac29b8e330916127c24d8499004e379c6e1813b0a6a16b473348f18bd22d84478802919e91f763ee87309cd7389433f415596c217a4133823102aa04d400480291c2129960698e6114ca11ac7144e6583c6207a714ce291a8e39142104a658ad20ed41d685630a6e179c2f48e6508d61b4c73585351cd238cc24584991b86299411c8231005201e45134a659b8e2992735cdc70ac6)))) (q (q (q (ReplayFast.packedGroup 6 0x195c22a896e939f07b44e74a1b949e0f8432b8a4f08aa225c5dd82b702ee05f400e80b30012286c6ca4bb5977a0ac2527c65708be0a8c2c2489783da225a50dc0cd006926f64b680730cae034c408845708b6041c1e78177137a05dc04b8657102220840cc8a1b1a3126f663e82ae92db26f4039865712da1a843398dc692db293c4b689bd00e62ed432b843f01a6307c54d8ab9186219e4039865701a610fc527896d176a26f460f8a9b08be024c2b08ab918620b5c1bb801c986307b432b8ccd1ae61f146dd82b918430abc0bc8dd4983f07b432b8bff02e60abc16b81950f86158c0848561076e372429b8ccd0bda03dc6bf49bd80e6034c4de4bff8cae115c22d83e1012600725dac07316833684550ca9b160d293e039865701a6293c4f58b41154207b40bf8027012e0ada583cbd900112a86527807309ca195c540c00903de17b2527c0730cae351c04c845d001128ae0f684e908160504013496d80e6195c27f8d47013225b24eac17301f926f632b8c2092db31f42f64945994e1d22458c76f05f61d1244bc17f056d10fe039865701a6078421f83ed083611dc5e189d513e510fe039865703c21b4c021843f103e002221fc8970da6010c02580d30e4201cc32b894511622b5421f80090a6e2f2462e48b183c222c24a2c1e11c39241e0f082c91745225e06980730cae241c21088970086251456a85691c5e2ae424d800903c213a408581370815251621080430096078432b88b0920f108444b80430096078432b856111630ddc5e1801d055e05cc004489783c2195c70e440b9b6a009a1d6c77f08861e3203bce251ae619fa039c07700e6192423a818680e701dc0398bb501a60dac29b846b0da60eb42a9855515aa0dfc72683e70ca6102c2c547d78bd218bc29b8d7708a61f5c4dd8a348faf307c2e9c1450461102e3698e4d1c66122c2e9862f08162cdc4dd8d77146a114e32987af0f9a17d46db43ad8da601cc2358bb50a6e0eb456a837f1c9a0f9c2e984528e5f0a1c31344538ca631721d6c07708d62ed41da855f075a114c0c286bd1586134c07187c713221cc43af87170f221d2437e823f0bb30bfc4074453875a01dc2af83b50da611ac5da8d770f8e114c05684cb093226e439a4453976a01cc03b855f075a1f1c6bb8ccd076a1b4c23580d306d614dc3eb83a10bb217a42298945066e132c310807504661cba3ebcbb500ee157c3e38dad1aee0ddc1da86d308d6034c3298e2b1ba620cc2458499004e26e451a8c1f1c1e2a042f587639cb62db21d6c077166e1b4c021846b179e0ed41d68bb51aee330c4dc87c71b5a1d8c1d08e25128a225c71947638012194c51747358f8a028c3af45d98a6e35dc2ec8a4e8e5f26f470445d99aee14dc60f85d90c5e17a43298db7046208cc0938c5108b2122c71c89b90e5e241c6c845d992da38dc119440b8036077c1358b07166e2ffc0a8821080e72ed403b84ff0a9a156c039864908ea34b433c837d0bda30c43508421074202cc016801d001207a45508db9150e16b43f8875e830f1adc339407388d601ca051cca50e6101ce1be80770ab2156c2a684ff176a1f5c0c3807308420e8456180a308162a2c2e9c4991c65028e2ad854d05322762039c65315862dd420b84210ba6116c03986a109a6126407189d880e72dd41cf8cc30ca62dd42e9845b091600dc6dc84170d7a374c26980e3004e39ec2d680730ec61edc3c2871b0f2a1f3439a874d0e020e1c2ec80a280e736e451587550cfe1c743c387370e9e1c0c005823f00a6111403941878fae0df403b855b0a9a13fc5da85371aee22c40c38a4f937a38243e649bd9b722a1c3af8ca50e5a1c1439188ed0e3d0e867268d47130e0bae0118daa830f01dc5da84ff0a9a156c3eb8e0f0bd214241be88b105d6034c21089bd030e0e82205cbd508a610e20c3c89500ca061a1d0c4ff0a9a383c2e585590742102a4dec047007a09dc27c801d00122a040798a4e881710842f4837d0ab21b744a28a8b08b2102c24f8c7509a6188411980291c9125164c3845300460fdc6b7492580f2189a458cd770ca6383c5ba84210ba6116c24587c51b7228ac4de47d786fa01dc28487d704fa1b245d382108faf01dc2ac854d0a1213fc5da80d30fae22c44a2855906fa2494545c41700460fec6ef49258842010c522854d1b7235dc2ad8925091626f63af89bd150d25163298e7916ea2512458c4ff1162261c011840107ee10845e7804b01ca132a543c7650f722a2c38e47d790fa077c1358df30bda01240218653150e1f5c0c38068950f194c2298bd5130e10e45434c1f8c4209dc5874bb581a61c8403b4ba58e2e283c3984b458f4a1c4c3b78a050e592b4e3b98acb940a1cc2551c5f517cd20f638b8773107a1d2254ac7110eda23b43a14a6783be09ac6f985ed01e2282a4ecc9d90e61293e0e7819e92db117c55c896c8e43193c3588b448dab2e9c70345839bc21d44390407788d601da0e1cc9b0f8901de0e18e4300ed10fe24c845683871f0c21f81c30aa201dc29b86490cf219cc35086bb06fa2cac36a8a66887f070c569807706f6142427f85370b060df43e186490cf22cac21f86d58be61cc221fc6490ce619e442e8dd316ea0e7c21f8b2b1b921a8436a8dc91cc11b565ba861503422a5c023803d004e00745658e348b070dec2b344f98462) (ReplayFast.packedGroup 6 0x20cc5f2886108ae0f240c28791088e1bf4071800d0116022405385cd018a009c72d8c511ad607240998bba830b06145504d95848624025b7c4ed01f91afe35f8dc718421f0c5d085611b92365429b8b6e9b2b11ac62f86d3083a012c1da8b0e96df1dcc5b787309b2309543764d8f815a02bc10949cb93962e9a68cca2101a527560f689d48f731ebc3dc84d71cbe34626c0c1ed056935fe0da82b085c30b8433d4d6f99c20c1c1ac4d6384f204540b04d4384da349660a8a1500110cce15d8255066530560f48c148b2333842c848f183be08c2319c1e100360b4408a88f11b9a18ca68cc92d1541341e06c8daa99f70b4408a81e10421299623b8a6508ae0f242e6841e98470a14071835c807700ec61141078ca6041a66ccb2b0ced295627681ed14a920460f78810871316dc1c48518820f11dc08348bd88ee22f24efcb2b0cf1164632982b1055e024c66c42c78b220b1c4ef4cd982ee0072668c3c907e524b629b836b125a034a60bc18d182d2eee0b983170cae2eea667c0bd014a039264dc06307160022585c01b1a0d054667d81511b99097e12f82610dd51d8e23a841c8db70154004440d83be144c10a84e109c61d8a1edc50716150ea622b846108e23142110c24b04410e9e36286db074e0ea41ed840c98bf11ac5e74c5d8a0a034a039caa10a0a01ca605cce1181530c664687da98432dd42828aa090570bd44154c0b83ce350a319c6330f95299623b845a8ff329943fc4bff8f0a0e1c3ca4bdd86320c5c0134bbb83da0adc0df8097004d2e660f78bdc902302645cc88108e3713241a684ca823b317c08e46158c2a18742f7871b04c61c025d8c11b13e52e6658d847696eb034c550c46b083929961e58008949f0f2c0134a4592860ad40da8182947b009c04b8460944f02fc651499f947a2aa23c7c70d0f1a1e3c39f812d133d20864f981e1031a20824e9c4db0a3922660c785848faf1c5c3d98749025a35f23a3c7c50bea1ea2229c7170f8a1ea43af87311bea1bf221fc1b70e8d0cde2e48ab681a711ac039c073000a0d841b1833701a60d840038da1000a2ec41b783731516132a19bc6490cf2117c55c85ed05422e62069c43f01a61c8419b807306c20d8c467843f01a6398c012836f06e6105c1ba8021148a122c002836b0a6e12642108e2911321a8431086bd08a6274c2b2853708a617a424c848b0fae011c51382331cd9226644c84d293a715543d249bd8812174219bc07306c2195c22f8093087e034c3908337137a35da19bc07306c2195c55c849b004e0d8c46780d3087e1c8422f809309160cda3d2c9b91cd50cde1b1835f06d614dc1ba836f06e600743d2816f0aca17b41508121033e06c419b47a58aaa1e923d8cce10f6200724dec6bd000a302a467c6530295226600284210c4e02b444c807f01c910fe039843f000a0d845d88d9706c211640038da1000a2ec46eb80231a4a132a21fc07306c2001421f88cf0c92117c55c8dce919f26f403989d306de193c24c8dc3093e126c01383750c5e122c1b1835f0ac215a409d88cf0a6928e62f48c6493a71274039836108be10fc0028a39014a006455c80d306ea274c35f8a4f076a134a527c6bf093634fa4e9c005147202945cc89d306de15a24e9c5370916126c24c80271b86071c1a9823b04da274c3e349d78bf638f24e9ce3d1c7d05560aa867e92db1f0c3eece190f8d10fe3ee807306c6195c1b0845f087e19e248ec67906e633623eec9bd093a01cc1b083630cae052c22f8ab90fb920865e182ae8fbb0dac1ba8ba11b8a14dc3ee85fb1bcd1f761ba87c5174237146b989d701260dcc00e837506de15a41b58ba11b8a034c29b88211bce195c24d802702de0abc0f3861703c21f72410c1c90936009c3d8815d13a60d523edc9450d051ec60b78e748e8f06cc29a46338e960bec3ba44f3820a247222ac7db04920934385443f854217b219bc1ad0a69061e3b888c70e8d052e55c8b751cf2009a039c0d300e6195c4b681870d4219cc21f881108ae2ffc34d8455066e36844c38ad503da207c0b980250a12052a22ac0730cae034c6bb80090596273a21fc0730cae061c3508673149e2a6c5ec843f06d614dc00481ed103e38746668dc5131613ca0c3c96d00e6195c21f80d306d611545dd82b9030e115c22d8da117fe20844c382a3103e0b5c0cc8025029638bc666855f126229946b98dba829713fc2ad814a830f25b40398657030e01cc5dd865708aa2a6c22f82a101262ae44b6843f1542207c3d884b1004e387461480f101ee30c41b58c210abe24c431987ba9863333415c836b1842157c6dd893098430dfc2b2801b05e62c0c0e382871ac51ec603986571776115454d845f05422a8440f848b06d614dc70e87a59ae6363c712867f1bc6180c3d882ed0f49052e4be814a983f01342104bbb88aa01cc32b80d3177636845ff81ed19a12eee32b8a9b15722a840f68c2088ab01cc32b8455149e204422b845b020e208404b8199079e00242768e72949f034c0398a4f160e034c0398a4f0cae25bc540445580e6195c06989cf08aa37e250dc2ab0b09115606980730cae273c22a8b06937b12746e3496d92da01cc06989bd149e2eec50d896f160d2eee069807312da26f45278b0712da034c03989bd149e115632b845517760ac2527c6571792115444b496f8bd6)) (q (ReplayFast.packedGroup 6 0x5f449684eb1d030f442c34e7b8d0619fc17a85ad14a937de31b863d0f99088609682209ab304645e0816b02ce06b40a64c5b83a6316c4c84d379bee1c02315c2870c551f063d785930f8134b62af862298870c4c6214c3d8392045c61e49058c0e2412669c00319a532062f38d58916b1adc45a440d89fe1032624c3211a6d011616e8044858f1a941634bd38be62f4a467c3d1119d06265d98188975f19346244b858c8e2eba544c1eb19011fde16987f691df34b454447bd8b7a1ef4272864d170a228434b84b71cf51b9635d86e511de217273ec5bd0c9a1ac434b849d09ca129c34c80cf1cf7226c29a8027036a161c6d383e5190d39e633e87da8f4b19f43d24cd399a60282206c4dd08192476325891c8c2b17ec30a4a4583c229126d7c5fb1b5d2d860108b6091a317ec468487b8d4a21ea69bc5c91a6d368e2748da29a3b02d468e4be78d4a2f9a65bc01b196d011600b8044834b14e40d245d78bf2175a58bc1e1162d0e263028388858f17d41634a3d8cae28f2410c01b10410e8620d83a09b3f033c6cf4d898bf63622205c1ed081504ae26d812a97a711245e94c858ca63212649c007192532f618d8cbc936719244d94ddf8ca6377a6cac5fb1b2924b62e2892c9ac707246b148cf89d6233a710c6551c411fe632787f8830306045f24e4b8c9a392a0c4c19d03112466274891898e713746394d5384da354a47ec53911f932b625186c0993b0fc46564c7f89c631fa623c64d188d2e463238c9c8207181c08147f783be1fda1a1c34317212c9e3258b2691cb1ad4472499f828a0afa45fc5fb117d21062fd88408c3717ec30d46198bf6186214bc297133d39be1988e6e9c9312647244e0989c638226dac6491b6928e61868a38939f19544e748978caa225a6e8c2651ba1068630781a09a5b192469648ad8c9622b25cdc36117352ece0ce8bb2987b0a1461e4e7787ca169264dc43b193610e22a1c7810a861c5a73ac1191b992f060898bc09ce70bfc4c04e6f9c66091c3764e619cf22e4c2c24e5f850627ea72ccdd90d3d392621d84390c9e1ac46274a838d7a2a0a723c6b10c45390e09986229c83134426480b11c7302fc0724b3385ee2cca719c23d04821bc2599c1dd166537de12382f703ba37da703c25303f114ee29d82ec9b7b381c3af4133826638cc3248dbd0d6e11bc48a8673033a38e417480af099938e648a846f0c92217441184569b7b38cc09986490d6e11bc48a867316560f946de4e2d8e2e38b43dd4e33984211ac5508e3915aa034c1f78a8b951638ca3c7ca3b0f1d38fe4c086ea9c7b08fc12b86ee9c7311ac55080d3076a168426586531cde218271bcb710e6d376e128883e952b008c6ed4a2d87e216aa3acc4e31459140654a8758881b140427e840c9c6b16845ba43df87be105a718ce5b141538b65468748968b013c596475b968a1d6a506c04905062832715c257130938a61358a2f03be299c2f68b6d09d6396a70cc00500cd26c623a89b09b6b16746da47b99bd61ee2707c46b08ad088602982209c13167c08885129c0f20f43d94df9823238426ecc0231bb10f2e01180050796026c2304de384c21bb26e7c5371bfd299608a8dcc82670224327813318ba29946f18deb1b9d37d620185ce9be7101c2018369001137ae01180210b9d379e35a8bf09bc704cc62e80890c9e1a7c2358b9894cb04cc62e80890c9e2b7c53285669bc315e407e4a6594ca045c54f4ddf879e240a6ebc6630ebe0af43b9433b84f2042c10c41338ac20224327886108d60cec05e8132867711ac327833a9bab0c540134dd383920d4a6e7c46b117936f61f884569ad704b44e94ccb86261a72408c64f063e20440044be1817a009a5ccc45b084a031c6d54107879e041a56bcad708ad2776190869892ef0a141ad492d863a295400448bd88b61f766d58424829713ac1e8814a8fa702644bb8b988f7b193c25686968f730c54259869c8c2f015c004408998421ee430b80890f861ed635087dd05c711bc16782e28c2f185c61087a88c67393421246178c2e17c46108561011211d42fc87330f6a19242b186d31542012c06983ef13ba16943de8e290c6625c230bcc210c2e1ea235fc0171179185e3e18089125a185c23786bf0c921b4c55086dd1a8d1afe6e48089125a185c35f85370fa51afe376853717121afc39147d397c21bf230bc089184215842b187d30c2d2b7604c80088fa70a14006846f0d76038c2668add0936127c5e88d53004d185e3e18b7518421584044846f0a6e37242b1892d1ad600346658aa10c2e0ddc1b7823b0fa61694004819b032e36de09a81609b6b11e43394dad87a20022668c46f19a1365e0cc819502c135ae0448b751a2a1ff268cc3c919b5345602386d299a3192433c4bbb8ffa19e2496c089184215843698aa1009627744c5892c93bb11bc32487fd01a619e4324846f175e2cac337841519a11afe1308616820f240c083408981121f1a215cbcf00921f8468c8476830b1f845e78d151745022661087a90f6602243e2413389960ed455040898d7e371c61087c3174215842b18dc90a6e18c40998d890c2e19fc11d846b0b5a389404488330932127c3c884470dfa317c071800d17a2009c1868139038e06fc4ee81608267135c29b848b1b12185c04481850f2210ac28c4089847611ac2d68e250ca6) (ReplayFast.packedGroup 6 0x193c4308de900e611ac3fd881088f7046c54f444f8d5e23aa1e5c26904650eb6059818080e7127423580730d420eb432783ca875b127403986a1136200cc7064073893a01cc327846b08ae2f54661864f093a0eb435a846b0797115c03987b9079622f47348696883f36a41efc53f0f010f2e35a864f08d6115c1858a4908390eb601987c3075a193c23586d3074210721d6c073093a0cdc1d68c5f0f8a0784327846b08ae0f7c16883cb16d632546fa43df893a0cdc1d68c5f0f8a193c4308b8303c2024c04b846b08ae00741e283cb16d60c6c65743cb8bde06841cb43ad8f0200cc24e846b0c9e218422b809707be0f2c19b87a700e60eb21efc1e716d60c6c2018e6917fa08c467a8239052a01e420f43ad8faa0eb429f8dfe875b0eb444643cb8066127419b87a700e61b9a1d4c76704aa1c92100c4e30222143a0c0c875003a19e40cc850e820f0a8c412867881df26d4578407380e603bc08384ad030211ac4f884e50c9e1fec22d8b99018e3174759418181de01cc25689f1020e06043278e2f08d6225443080cb0fb9041e2de84e5095a193c7608107102e009a077c073095a193c44a8861198603141cd8399105e03bc6d989c880e7193c039846b093a21843fd8be513e2031c1ce889b171901ce327849d00e60804235833708ae137475589870a1a3a1c4004201893a0804327846b10c2115c56a8b9918ee1a7c2e38be107be132a1cbccf90c3101ce235807308d612743278ad6866f1ab44d84303866e14ca100c64f093a0804619846b1b421072100c201006615a424e864f1d8211ac430845717d6025c57f8a4f0012292c09b85c70605071616581c506a5089626e837518662a02100c49d0c9e3b04235886108ae2fac04b80271d5613a43fc41f182761a32019c0330e4206e62a98e468067392401940ef87520f5462a801918a100ce3908b550c9e089401984e50b7a03bc0dc84b1096607c40138ddd087e29f4768857e837316f4272864f13e20f2c0c0839d171a14b46d181b916b507c601980ef0e4227fc2de84e50c9e12c4259844f14961094726802d1b5903be39089ff0c9e22c444b81ef1dba00247708e82806708943908b550c9e20dc1cb84dd0a9a17b423d80ef06ea07c41e58c551bba3b2c0198531004220b460c41f1896212cc76540ef9d22144423b820101de109401681f088f7193c39084dd0bda153422e847b12b607bc00483751d2214345488477184e1094743804c872f0e5c5508837044a1c8432789b3147a3b7c7178005000e139c2f68c93050207c251ecaa1072e2b54390864f096212cc6ee8e591cad0e5e5508ad5106e1c8432789b317b23b0471784e7072e28f25ecc837154226cc327872108ba2b5425884b31bba39645ec8cb89367188406989b30b4132e665c8eac9cb311cc23a8bd70b42034c7564b07827614ca562c1e113e60b440c682b48797171c72c433789ce0e72112c64f0e423ba441b827704d6089426e8ac51d9a0022112c8370e42193c5508ad5160e08942588ddd066e11cc72b433797ae0cdc770422595aa193c76f8e2f09ce0f2c63685ed0d3608943108530960f2b5432787211dd225f42738bd708e62c1a774c1e9103d3b9e5c182389dcb0c8434f4ee384a21baa40ec1e910393b8625884b3004d198e16286629dbf0d7c7174edd8c9e12c42e183cf020e11842758adc9db7137c6454ed98bea375a746c02717fa3a32390c6b10e413b5e01e84229c871d2459987909a6f1ddc69b874c9c1f170c01347219c1e390c390864f1dae127434b4ed78b8636ca721c49d1c853b4656a85030b0d383e3278ed109621a5c2018e0e9dab0a0467d4b298ede1da43b3870b16521cea769c50301a53b46327846b154212744c384569d9f26cc3b14ecd86ea353a5aac46b093a1c845aa88368bc32ca41c385e113552eae2e08baa9d970e747564ec98b1214346e24ec78b82161a1e5c46108ae02ac1e54a4b800e009c1ce85c914953b161418a069d870c746724ec1863a31da1cbc5c7072e14b275fc405081214b2496c92d056d3af60d881ad0a5d3aee0d981b70a5d3ae625e862293ef00644fb4eb788060ffc48c4eb582e60ad2759cead113620c42974eb1837a1742757c5310a5a06ec2e84ead8a622ff4296482d873a20b40044eab88060ffc2964ea98a5e101c29846679b8a199a753c283106d3a961fc84d09197232c3b9407580ea132a5fac94517e93a8e20984ca8b4705f42d14ea197060ada74fc00715213a760e28d6e9d372cec74cc5650c45200674888010a193a46288819b0a19232e71288ca94830fc42d347d3824a2932257c05d04ee3a2c54740998cae07842f688b1001202643e984af1482009c01a820b1afd30ce2718c329aff35fc15a4abd80ca009a458c1ed1579061e0c388b10d05253e21c843b17aa3a420c3c94f030d30c66dc8c309ab3156c1408d58908b211444d887c9d2f150c3d94c5588c2315422d4c4d83ce0c5c6264e95847a09143824901847a2402749c32d055d3a4658084609d1f10e45ea84569d1b06c40b44e8b913608d2744c3cf08bd1f4e04c86570fa611841e48bc29d0f006400b85a69b6b144c069850e925b2c6c0c1447b8d5611ec6da8cda902336cc4088027112f24b40f7809916c9204604b8897004212cc74188109d0b157c60e4e8387a228f2496c6570b8a))) (q (q (ReplayFast.packedGroup 6 0x9e451089eb945a16ac481c3ef0849023e329808f08bd1f7607187dc90f321e41e786530956115c05585bf09ca27ac48187fd14591e2631e86430f2e00cc3c44b3396661bea5d4c6b5175112de25a84b70726176c013418b8316072a547c269151d3bd620e842106ee012c00e4ef38bde37fa2a2c5451bfd3bc617a8d949abb0e7c4598d5c95272a4c5874eef8bd2363c0724e2f9c5e1322776c04f10c53bae0248c25022a3432772c04915c52be62f48bcf0fc20fb457c4ee1809e10ea76fc63d0c861de4019876a89670c8419184b3004d3b763468c7f027a1f9c41880cb046a0e64553463388ee18ca018c43d094a00c2766c4a303e61ac434584390c46189c65185210aaa0a3419f869c9d832d443588c431c27009c622c4a718892ede325848598aa21d424282d90ced13162ac89fb06f62a145db83c3098a2ab254ec6470cee121454e45018bca135c28044838c8e244c2bf8581090613ac1e94cb79bb21a64204869a971f0fbc20e41298d6e04a258bc0250659212e13582128bc722143ce45b980961ff20edc41d08420fbc2e6412985aa192c33b812908ea076a094c2d50c9619d433b83f10252078400185b9153a007458b802b196d16e600b80b51715076e16a864b0cea19dc0f08b8f032226a20ecc1e1013a35fc19689428253078416a864b0cea19dc42588750b3e02ac7098113148900062f181d903b6000409486d10b72146a75ac6ad122633c433a4c7d8aa231f2402c80518a931f626e8530900b201463e49b3941226ca749c5ad16792fde2fb823d17ed28965f1847f033a244a4a7c41514490e3e202838f129d3a2e6d68422906b033441a80689d0f0f9c1f684ce85670acc2f482ac93a311f44e84e8383be32a272cc437019a3ab272bcebf1d5a033421e4ced83be078c0188d5519d931fe3f38399027a154426e8ea90d1a2a2400481e9136e31fc55e4e4989921344717c0b101c9381e13a89e09bfb1af43154899976602dc27583ed06c2226400e4df586ea10945d985129bd309e467d4b4f8ca22d3a6d6c3ed0841248632689209553139439cc65512b50a5e55482970e71368e3a082fb0ed5357e252843a9577181c340406180c22aec21d4d2d95ea22cc0118c969a5709dc3608ab500ba1fa40f48405135e3a2a5aec13918191d465b8875116b9312e58d8c4b05612c96325847f164933d65e183770fc133ce0338ced819a10e265ac6b71969335e73c8cc98c0e1d2264ac43d0872033464a404d8032006c02680030245331e6578c96976b192c66d8bb48fe31fc439c8680920325143b9873112021d22662c1ed1d6932e6733801c996b34b431186271676156c2aa828104ea324c65a8af595ea10ea65acc95195f008c06688b30871325664b806708420014243837e9927108c6a78029000a0d4621d8351087931f633b859b135131de08d801c98bf03ac53f4c558c96315262bc64b0d6e315633a8cd70ce518962aa862498a30ddc21348a389ba228c3f3830f106130662f5836881bb03744f44089806602225f0c13b038e05a25ecc0250042071c0b4889b06a52f563648cef00392e66085813502cd01be002806e877b179c1c683bc971b17a42f389bf027a30fa5adc6a10d7a2d563f78778968f13742a7850c963319cc1f584d2962b0ff420484d0960f012c578c0171a192b5e05b8420957332442124a8180960a0c662808a94e31adc67946018c0210ea527c1e104262f1c0258c8881eb03d42f485eb1d5214bc2e0856f1572009a3dacbe3122602cc43a463989ba17b2083c7c50c72192423a845b08ae0b8c0838ad50ec5041e23a864900662a8454b898707c20dbc1d080a70056008c0128cdb18fa041c74946398f8600cc31c87b51b8d18e63e2863905c71aec1714639891600cc3e387bb0ee61d2431c88c69497091c37f4a498236143a2c7c5c51dc916362a88b14802b16342c78014947b0c6c34d49f58e16098c37849c981c61bf24d8c5c90d2d25de06b89768c9f193c3c848eb9a562e0245ec74904861cc244bc4e9141506360c681828797077c1e5468d827a1a321e5c059079521863e188970f5120963e187a90a8a1e023ecc2490fb119063208a708ff713942aa8baa8ff3281438b464f8c1a1d222edc557160d03be33b80ef0ce50f7e1ef87b28b230d6403f8354896704f4663449d83062c3219bccc91bfd01ce190813f03d208e2019c0330c9e1fe4235849d10c20cdc22b83c900e61a8470684cd01b637a41858b470b2101ce327849d10c201cc01586d281371f446ff40738ff2193c24e846b17ca37f43fc864f093a21840398adf066e11ac3fd8be501362a8401380090bb627c424e83370ff211ac039864f10c202f426686b500662b7c3e187d117422afc259409b8c9e00842e2809b001213b441248978a8e1c5a416cbb319691eb63d688a50f6d026e01088970135209600c8017142216ac1e88c569023157467648018642357a3fcc0730c9e11ac24e886115be0cdc22b85a11542261c069802308260ffc26484cb07821ad405280e500fa1b4a256cdeb09591f7614289f48fab14dc30a47bf89ba25223dcc7c50e620b043af47a78576381a07dc0fb0bd91c86274852e8dcf1efc26c87ac8a7f0e341b444b38faa37fa258c3130b8a1a72256c0c70d3d01ce039846b0ff6193c24e84570792105c4308b19093a) (ReplayFast.packedGroup 6 0x3aa42988a7f1bba3a7a43cc6b714e9202606080bf04711d8644287908957008c58b438f904e1daa194c1e1056907662bf84030b09026632a81e1013220241944099871e19540f0817d1afe0abc18b81bd1602076410b8213004a19540f088b10bda10f408f876109d6026400d83d314bd07660f086551afe05f4157831716020c74010802b014e22540ec43298caa078419482110426305c15782b5018e12ac0134329871e19540f0826b13fa305c0bf82170bda13ac0048e5b00560ac443c8329004d21e60118879065927f632a82af056a29340638b01004e21e625a843a895700ac053809d095638a464c438f8caa07844fe82c904fa305c10982af06120ad41828307004e00ac0538b01013a10f443c838e95e709b44434aed8caa0c5c5b44ad7808e2b5a54fc39b1d7e10e2537ca83160e1cdc31186a1127a1de252dc28910b1293e5c28cf1153927164e28010949b0ad415780c70659291e4da8674914322846d988a10d36339452d4a4381560072516c8df08422aac7284a218876366421180291a9d27ae2358be893832f945f58008937b110c6c4498f80ee19540f38a29131e1e843418e7b05ea002402a8232931f28a45f98aa118421b4c06983ef06fe2afc72d8e8516d924d60ef8e050426282c08782ee91b3077c1358b6d0042032c0a48c02915719540bf8d8090ff2704643858090230dec40848078dfa111c3c847e5804e05040bd85c1037d1e0e2748141149a14ba36ac4e7073216ae72b84388b530dfc3f28008855b006c0b98bc30559141e21e8e59087101860d087930dfe11143c140438a0e1bfc26e85fd0f062c1c57988df0b52006c08d85e900c216ac21185110a262a8402188d88b57141c37f85fd0f062bcc03085a90bd22c1c46f811b003613741ba86d50c721f2c0c88197033a2efc02185ab0012218c07e8143026e0a4c03386b5100d1b561ba85070dfe17f43c18af300c216a42f48b0711be046c00d84dd0aa2317436a40618b5217a458388df0236006c26e86530caa2cc454f858d00c2143a283c4dd10fe153c2a881a10b522c1c2f488df0036046c28386530caa2a7c030c3751156010c49a8061042a0a4c04f8c06915700240ba88aa91bf324469045078a0e21fc2a781a10b5217a42a884dd0036046c28980d306ea1b5646f8ae30daa27cc10a82170cb20a4c0c788630456246c64048df803617a4021841b001222ac079816d11be0e6c20b894d804e250e252843b122f02fc26548df8872245c25189bc8a0f21fc2a781a10b5217a426e85050a0e1f2c20e8aa1008632741f888d9832222ac0048d5506d210e420083d6915703f40a1852519e610f243fc4dd0bfa06842d485e9160e18e459887cb008616ac2518863087235541cd81131a46239c00d841b082e132c26480bf0d6a03923e5c421105a327231cc50f0a1a046c43f45ab8b5217a42fe84dd0b5600240898bc111ce0df42e8852d0a5e0e6c0a181370282009c20b8293094a1b5406d841b0995174652689bd0ba2101c21c45ab89ba001c1ba85aa8b53137431c8a170b511f266e38dfe8f3f26a42648b850ce60fac2d247618336047a357cebf1d59113e2a8844e8b5333b42d4430986120aba2dcc309004d16ae6aa852d1be63aba295cd550a6a14ac44d45a983c637ea2ccc749049f093c37e452b819e263a227c4dd19510e863298e4c868734cc69440b981720b8e06a820787de0fc420e415b80a610c206ac27914a61b2465c40b984f2078c0f280b900120354171834306ea0fbc2d48bd50092081c0ad434385c602e406a89570b410b8e05c80d503ca078c2f5800904f20b8c4ab89b5074216945ea819b00920d0a1d0c3f1089d0d0e2d281c902d6058c008813b071a14fc2968eab0ba200cc1eb42e384f20dd41f789b50b4a2f540cd804902b502e60ef81e10bd209e429b85570aaa154417183ef132e14ac05c89b517aa0e84024841b182222ac64a86a106860cbc2f887a8817316e405c452b8aae15441f7837f0b422f2c50980b90a4601240088d6285c7155c0f281e305c6006c1f283f1084a01241038011089e14ac60c80088a5715442d082790a4a14840b081c71669113e2f4833b8d7622aa171c5510aae07940ef81e103c609e4364833b0b4226d42d2800917aa072402480111ac614942918c19089e14ac17183d68a5734d435d8354889f17ac01986af07ae290c4ae433b8d9215442aa85570a6e07940f185e904f2162405c804b00921ff400e8011174207246b1813b0a4a002460c83cd004e0cec20e43438f961e7c3a587610f26123c4a6433b88c6036c5a883531b8e033c21c832f0f9225fc3e5432f834236a206ac0b9040e078c02587fd0092010c27282790012056c06a801d039205ac008838d0a7e15bc296415b87de0dbc00e801111b103562728bab00360f9459a83690a7e14ac0088166817313940ad8bab017232ac13c8a2115da16aa05cc15b04f2288427286470b261ff453785991352237c10c833b149e07940048b93084a0dbc1af8ed10a6216fc0a98bfd01aa02e4063835282b709e45108943068628b422787fd14de16644d48dd1043202e4527815b06a6031c19749438aa209e451085c1027627ac51084e50b3226a429a899708490d0e06d8279004e16fc51686470ffa29bc1a188df014a0cec4a181e500120f345234a2d8aa2)) (q (ReplayFast.packedGroup 6 0x1cc40ea852b051221645678ccd0f521d9438b8013047e041440a8af68a5707ac3a4873103aa1f1c3b98ca7047a14ac42b8c8d1aee219a295c1eb0e921cc43b9823d03aa0a2c38b852b09ba2bfc3d48057020a17e421e8b1f0a3e1752295c28b03d614ac0f5828b0e2e1cc43a481d50ee608f442687a9020a17e458f87c50c5a192c70f839914d6336c5ac452b8e621f1c03186a10c4214ac3ce852f0ebe32942eac9590f8914be32b8a9f1c3e0e64283452b8d421d243988773047a329c0ea87c70c76219a294c93d17ee118c55841eb84ee1b043f4839b0a52033c0f585eb095d14a650a852e83d71fa41cd86c1019e12bc41881e903d614aa092ceb31d523afc1178d2680c71f1c30387490c0a1e4430187b30bf61f0c294854d00c6049436084390a4a17546018d4f132e00641f68c1e8bab1f1c30287910c061ecc09284390736181c3a4843b00ca009c29480631aaa3ba429286c1036a246c2ea841d1a9e043c64845d58a521f1c30187b30bf61f0c3028791024a10e429286070e92018c6aa8ee9073610ec0328027036a246c07f854d0f5214dc2ee85d5139904963e386050f2212843e3852900c617ec3e186030f6615342aa86050f22181c3a481b9024a14bc21e80650f8e181c3a486050f22180c3d9852900c617ec3e181b90aaa1534092852f0fd21ea438b85370bba1754013814518061cc408289cd1a9d14be6aa8437136d049657f80cf1136009c0de81b50a6a14ac1cc84371dd207a4422891b095e04946a740638bf61f0c30187b30a9a1ea42aa87170c0a1e44303874900c610ec21e84050a4a323c54487311a92033c4b987728a531f1c30287910bf61f0c30387490c061ecc45786290e6209d413887170ee614bc031843b087a10143a884dd0a521ea454480cf12e7009c18b862c8ea31f1c30287910c061ecc30387490a5e018c21e843b080a1c742528d048e3b033c759452f8f8e18143c886070e92180c3d98aff153e141c6aa81430a5e1c7421d8829136d1c763e386030f662bfc30387490c0a1e442fd87c3153e141c6aa81430a5e07a41cc862904ee22bc6a782750372019421b8d310ba204940888d50824b0dfc00d8124837317ec3e181b90f8e180c30286070f661e443a48553072610f40318aff15f906e62fd87c303721ecc30487910c161d2435884a31c8e29d44408a208c5b28143af41b98bf606e43e145338aca11664d885a116ea26c42d084591b8a18fc314828b05020a1c39886d3154211ac36e8d470f8a195c3a8445980661a846bb8aa1050e034c31643918bd625cc57f41238aaa09d4091430397761bbc38f82530e75055e39182fb0e6d025604a85550c461a845af8275050e2ee43b280330c7e1b4c550846b0dba39a422c848b19ae1f1a04acb5f0aaa0c0c6418157004e2e4c297852d026e0e34004809508d6127c38e4157872214cc0ab841307812e4e2f38bb90eca2e4a641cbb90eca009409d8c830bce2e4e3698aa108d61b7469743038aaa33b45c9802502760c0c6414ced97721d9424c846b15912e4e5dc87650da62a8423586dd15aa398c22c4afd97262272091cafd11ea064c0914cb996e21d7a439c6bd10e532a60ee8866993b09d45af47e385021f8a64ac399144532060598199041e0ba2633c8c70e9118fe31f80331ae626c635b8ece8c4b0a2c312489f8d36227c4d88db0926f3a1474d480d863a1d3a017c1e7063628f434c84091bd6173c65881b7161a0adc16c802f0139146e30587730e621c5c3dd8e9503aa04b454684db0f8e203428d86450d5624da2ebc1050bad316603d8ca29823008c06d84a51945301e5f28bf1962a0ff47174beb97ca2fa60608ca284af095c3788ee30dd9095e5f4825704a61c2a5f4c72304ba1c125f2cca30162039231fc79d0c7e1eea5eac5c30b8a009a5e5cd4109992eee7378e330e4527162ad8c1d1ab20a044e24985826e211a450c64b0d562282499c6551c3d22d645a86268ea71bb447c87268c83106432047098e12075c38245498bf204144c28a610e1215243a94035806a00223cdc5f90bc91d7634c80cf12b90c5618a835881f302ac5cf82b101f2060a02fc05f00111d6e67b875d0c861e6a280c9910a021d6a388c9910eb624cc40687050aea1c42499c71f0e8624cc3834b938aa60e4c37484090a0d2e166b389968163328c00c80b118cd2da623f8c9508392cd62478c58962f2fc45a88d12918b1f1c3af879d118a1e424d1c9a30656132c0118416952f191c5dd4a9183be366a541c2df14df1aec33d4a4785ce291a52fc6b71191230632388c0949326a4489403f807e00222cfc59f14911d3e253874e93fb0a0c5674431809e10c241fc28113c11f061ab835d035e072a3b2c55518391d3e25480268e3b10744c384588e0709cc6ab43ad800e13a453f42418eca13c42b586230d421f0412084df03e614341be87030f9a191c4fe8475152e0eb41ee470389be143c07f82410e3a1d943a787031506376c3bc474f8eca0b042fb84df0a1e03fc1208e2b0e3909063b284df1c0e1d3c52f850d0a1e0df41ba80ff022e043400e80090082108423184890f9a37dc41f8a6f0481297e31186a10eca13c42b587c18b121f045b887cc8483090438149fd89be14342878e6111ae2e6c201857e83df195426f88b112c62a440f78375001108961128a908a63) (ReplayFast.packedGroup 6 0x24c329859708ee117c1e8829b977a258a145c0e30995054e01385bf11b900a614586c905b608c44328349035a340c3a78b171a5230540a9869d1d0e179c3268deb17fa37cc0148214851708c41aa81ad0422054c68841eb8bf6151c36c41b985be02e433a40558172163201dc42b0e9200ec39882990ee601543ce815f8da600dc5fb89b10f89015601d842b0e920a643b981eb0f66182c02a8e470f8e18ec0af8791091e21243ed415f8c461a840dc4055890a1f1c02a828b106d015624287c702be01540f585650a0a142427f86b102be0df459d871708960a64215874900aa1e040f587b30a7a32442a187bb053622cc6178d610f210a6e38b87730e921ecc253829b0ca223b43af429b996e0a6c34d45438c9a31145cd8e4b0e9e009c06c8ca28a7b189c02a853b00fe108229dc4cd09a6129c20b4485853200ec215874900aa07ac33e84850d4235dc59d85370f661c5c2b28a8d11de1eea242c7730e920bec3b081b98c761d2417d8731047a0754433415f83721f1452d81b90f8a057c01d8731085601540f587730e921c5c3d9812d0c1636f410e864b194e1aac2428e98837306e401b84228373108c01d87310bee10ac3a4815f0e2e08fc0ea804703722c0c59c8772837310ac0f587b300761cc40af81b90bee01542a18ed70e921c5c39887d7143a2cc428980ff107506e601d873108561d240f587b30e2e04b402a860b0aca188c14c8773043a1ac4653415f96761074231842b0d4206e43e28cb50ec61e440af879c8373196c0dc851b8f8a18d464681e580661e720dcc03b0e6217dc14c86630ee5057e35086b90d5606e201dc04908460154144803b00920a0c3c081eb0f660dac0f285e903c6189c5e7885500120fb40af82190ce222643e287bb0a7627843d4415f822a057c540801c83cb01241418c25165e1f8c08a800906e62b5c00e403b800600140f28ed700762f3c08c83ed0b510a260098289119110ae28d8a750a7a10ac3c8453d8532193c3e381eb0f661824214851b14ea2a843ce848f10f21dcc3e386a104ee07ac4c788c48a3709dc41b82770c52146c28486670e6221e43e281eb00aa18b43c8855b0f66182453a86a10f8e329429e875e8ccf0124702453d94ea21e40f582770c52146c62e879d00aa18b43c887c7091e1ecc30486a1131d146e53a86b704ee20dc3d481eb00aa18b43c887810f661f1c28d8e250d9d146e02a81eb14ea1a8414c87730f8e1d1c3e28ad50c5a1e4429e87bd0a3518b602e8af48a7b28745eb803d1b59146e3af82f910f62214231879d07421082215cd0f0d810ede56a8a13173a15f2128c98d0f21015614c8e8500a906e63e389451109015628d865b0ee61c5c1db80550e9218b40dc842b0f521d1c29e866708c62f3c12887308a7b07ac3d9853d09ae0bd43508e931219199e215851b0cb61d1c3b9862d00661e7431a83b70cc6199c398442b8c5a156472341b98e2e07ac3d980550e9204b43b981b90855199e14181e11cbe196c5978049179e0ae45e18a0b07e20f8c5e486668c5b1c5c0f587b300aa1d24096877303722514215c42b043a397c398442b80aa146c32d87170e921dcc1db87a90e8e0944398828303c233d45974251848a07544934055876e1c5c28d81eb04ee28040f380550856094439846258ca230b418d86b10d36243425484a717f909463d481050ee6094416281eb0f6614f45308a310caa1892215c1eb0a36196c1db862d0f2209dc457842b0f3a232435081b91d4e1f1c247898e8c5b079c02e8a8f11a62f721dbc3b70f8e193c0dc81eb1b790ede0dc81eb1b7a146c32d8a010e8e06e43af8d75194a1cc445782830ee621ec2318049126a109c1db8a808a371f1428d8a5f0e61146e3e286b70f8a3a140f981b903d61ecc53a86230e9214dc6de851b0a561f1202ac00300aa2db2312c1e7143a17b2295c64b100907ae312862d0c4a1d9442c801303d60a2439841eb8eca18942ea865b114214ac3e386310ee61a8403181eb0f2207cc42b8e710f521d442a6879d17e6123c63348598eca18942ea865b114214ac3b986a10f8e018c0f587910aa63b145f987311ce2251442c48a18d7a189242cc7510bc5215e3b987650e2e094408286250d42175403187c70bf207cc73881eb0f2218c416287510f3a123c63384f117e614dc5308815946213943dec65512f91d463698657006e00f45fb8aff12fa1d22316c6b70f89189653a874914da1dcc42687a90c4e08ec14582830e2e1cc40ea85f9020a2c7c3e28a7311c218b432585f918ae20142c489530f75175658181eb0d6217543e2862514e6004c42687bd0f521dcc38b86450ea2162433a82b9102a1d2449c8ea70e6120562ea88790f891d462ea87c510f207ac358862514e6004c42687bd11c21ea438b8e7d0f7613644c487508f7b1ea42fc8a750ea3283439845d58d6207ac3c880330f3a106432d86350c9e213473e87a90e8e23243dd873109b21752327c6b114e917763f787728bab193c297c9290e9114ae3e285f70e8e27f439841eb898e07ac358852f0f8a14ac2aa87170a9a1ea429b84c703d623243de873109e61eea297c52b0aaa1c5c2a687a9098e07ac35588a111921d7c5818ad28a57188c26386b103d5131e2a9884315fa015e02b8afe83d707ac4648bb900260a261418bcf098e25020f5c1eb0e92))))) (q (q (q (ReplayFast.packedGroup 6 0x92e3d4824b1c8e15543828e7d1c8e155438a84d900661c3c10d863f0bf2175438686258c1a26322eac6b114e6189c43184a30d163164766424b829e086c2ea8e95049608fc58187228bab1cc40a7821b0d621894322895d0c4e1d3c5d485d50519189644f875f1cfa1ea472385371b8a1d5450786e6894f1ac4328831b0c4a28f448688a904ee12a43a784a7036e2882535c47f0c8a1ac45ac83a70c4e2c94530ccdb084e01fc58c4a5f8c7e190c18e875e94b711fc077479f94622dc22cdc1290d622cdc4408645196e29c4753874f12ba2fac3cf898f0b36173a479c8f3082d002e74b87b30f3a1bf43c087bb0e2e18240054a4996a61e42510c65103ce3a84658424b9c7a1bb4125871e943b148c1184a178d6220624cec12d133920666728818942b1ac43138e470aca3a6c0588ca3050e039244fc6b10ca2227c761874e941b157c723451d999a014633e80631ce1002e00580508a33129458943ed87da2f5a0d3c51d034e1462505c269165d281601e8086940332444b349fd8886186a1ffc40507fe115a217c605085d25d6231897493cf246469e822f09ce14d2357c1af004d016e224861a80af10f421c805b00ae1aba4f0c74f0d392736250868a849b09340f540c5939a031430f49cd9966031400248f78d6a23da18ac0db062916de61f8230870b16dc1c2449389260bf434149c389161ba24d6c54d10d9263e35b8a7292e73b141444953841a046c2858ab89273143c31c811b0226150a49acaa1192219640878175123524ae0ef8ee90bda139c6f74929819601a2493c99f047124865588bf6920328bc6f748ef966e10745838b0f039f0f9c3b1412b8d7a29ca028c12b00a106b60ba819f123606b40e745478a8e1212476ce831bf22f04246c4e11bdd10ce2518863189e10e21d3c6b10c8a22d2028c445070e10643048433091a01441d348dd8d623a6a11bc41700460fec11b48cb81c609bc1ad4837815e14ea3adc8370eb5120e54e80331492063c5ca8482918b18f43af48c3974e085a450ce4710c6128c35884391b320ec421184d1017e325a43dc88f001e1306539892b0726130421c4879862209b41aa4859822e26a242bc2fd1359212624584371c2a19fa41dc55111462fb241bc0331b9520ce3568547175e20663a7869a900b139c2748e5a86cf147c1b347f3966218e23ebc5e7008e21d4286837d06ea1f5c00e47e38bce0e4c2d547db95c611fc0238aab10ea237c3ebc2010079023602f808d00691ed62108aab00791d8e20b83f9138512fe23e8c91097a12fc74e45df8d56191434c40018bbe00023a9c7530e591d862fb8b388eaf18c446547558bf22622017c033005d1d462fa8d8c8a93053c2a440778cfa01da0c3cd93030d1b665538e4e895b018c48040c9819212b2367cba71c6114ce29980888a7b150454641e383c614f2156c1ed05591afe30289e68d6711fc3da4671806632f2327c1e715d902860ef8a8e813b16f449040918fe62a9a004c091001102360468008807b00f4004402d805a0022015c02b00110016002809c8007000c050461f80060272033c00300cd01a600180688387070c6ff460b8d5a2fc45a445a99bfe150438b4597890210840568bca8693193435a8348871f1a846e38baf0c9a2c5a1a4cbaf162d0906006861e82f705ec2ad8349166216a41208c1d1926381c57a8481198e1082120c17b0b52156c1a480410b2e2cc42ca85930b1219c424085430842076c7038e47016622ac3d08d770f8a09041c78727104e1da21c7c60b091e0e3c394460b94761f6a2d4c55b1db505ee30585930f8a137c2ca8b31008216a432787bd0db2164c35f86b30692165c3a8854302f61b3a3a8c9b90eaa1d442478729194a1d5a367c0030902108469584391aa202b41fc84ca82f7193c0f484df0b2a2cc42d487bd09021b642c986bf0d66122c3a886cf083a1294250850b15ea05ec11580fc8ea326e439fc8c30ebd1b66561864e8d9f286428286288d7f1a846bb8a850ce11ae601d86fc8d67193c2d483490e6e164c3e680410f421624359884f1aee2d52359c5890b2601043e687370f422d6a327c60b0c9e2cc42ca86718d7a1204331c0e115d5193e2d483490c9e0a5c17a8b310902165c0c489cf1459193e3b98db90f661cc438b8c350e9118ce0ab871e8b8719343598c430d2e1a6c2e18dd48c5b1acc427460b8ab23b6a035c81900d516a63268349166216543588ec1090a151c41b8481150a0a3406f853a8a8f19345d783231c25150e2408a2c863b19343588485063e0c74709453d822603f2242c6b10c9a1a6c34c85c50e9d10ae50b8a290011107e247873f05f61da21a4cb071661054e5d58152828337943e2408f9c6e1f32020c593166210ac0208adf011e3454030814081eb194c26f8a1701e9050656f80331b8e1f143e187b30bde107a07ac7590011023e020859708ee194c24c8aad1d1d0106020859708ee194c59884df106603d40478485004d03d62cb8477106601046428573004e050420e84df18ba142c07a80fc8083165c23b8349166214f40048041084114f632983d106ea18ca215c59708ee28b4598853d0d7e10aa29ec5970b2a1734369448582f63b1a215c59708ee194c22d848b103a1b4c59880ad0b2e11dc4198349006616545568c21082e134c3508e6d0483090439b43499662) (q (ReplayFast.packedGroup 6 0x1b43168e470ab6156429b86b10c4e213419f80db01621a742d680df087210ec20384d481bf1e3c35c87170f021ecc2f0874881631ac4036800b0c5a21342518b371c8e156c4ec40818c9a3b02005c06d1c8e1564358884d00160c7424285470c9a05ec26f8dd91b4e1d3c5f5400b80da391c2ac86b1109a002c25180810162120c6f58c068163128c0368e470ab21ac428c843917ca0fe472440818d623282005c79100661ac4036884d1c8e15642ad800a80db1ac401987a901be092c0368081166e3a9c44080e11cfa227c2e485c70c7e1d7c3a78beb0d3619146e281b1016213643dd40b18162057400d8121082e0b0a0d8c6b101be03842e4874f01023a9c0368b370b8e2fac34d8645113e1d7c440824b1a6d0486090874882bb007464884c907ce1072090c5f503ba199415e876b0c4a1da2070c0810d62189c1408e4700da1592040c0e10d6202043138e4701be1a3c326806d11ba15946f5828717e22852070c6b10102189c72380df0d1e17a403685c90b8e148c2aa8ca3004e202406c80db0519020603680df0d6202042e485c7142e1d3c013802317d1020635880810d361ac43138e4700da037c46e8565050e2fac0118bf081031ac43138e4700da12a446e8565050e0204210841d18ea359c29d408180da037c3a788dd0d62189c723856502ba171431f81b70362118c1d38dc50b4233343e28c9117de067a036c7a901022834070875f0e2a038435886270476283404080df00da1d3c2e4824b05ed0386070808101be01b43a781b70d1e1a5439886b11c8e3a9c0f082af05a20b4c64884bb161d03863d485f903e61ac4313823b1c8e14dc50680df00da1d3c2e285c9131618fc347824b0066038408287130e1a1c3c30484190a5e1794253870881c317e427a85891b8a315433a8a690ebd020658183a70496037c036874f0b9218b451d86b10c4e391c29b8b030c562cdc2e2863f036e06c40dd868f0d2a12a42d680331b8a16840408c5b037902060078081177a048410f801901c235ba10fcccd000a1ec4159841506da0ae41a284d30776118c1c086650f59020615782b7059a001430f891080db092c06f86b100da2cdc5a785c30c4e29cc316899101021a6c32281bd909e1e42040c34108263102036c0df076206f417a806d04961ac4723862714e6283411d80810b36087c2ea8547153a0c9451d828d0572030426883b9010600dc38845d58d6231046f58dd914ea182a10fca6b0103391c29b8a0d0d6229cc31383b101be1ea410f831d1b660c7c4c58413162a101c724808111920eec1b587511261087e35886270476283453980df0762092c3d485d50a8e087a2eac75f18821c544408dd88763092c3d486b10d3619443138a73141a1d7c11d871505ef220410f406d8496037c3d486b10762140434d865114e628343af82f70e2a3a9c440806c8a0306f470d43b181be1ac40118413162a392403d86268497218c1258e470aa61ac406f862709460bdc21c83b109a201ec724862d11410bde6f580cb0909092e35880df0946092c2e485c710c6289c013424b8d62037c25188630872101c6278a150c9a37aa06fc6b10dce037c59b8ea71102092c17b84a30905135670c839e85ef037c35888810e92092c06f86b10c4e0a0411d88811d4e2cdc373875f0f5200cc26a85011cfa0bdc3b587690ee2106426c87ed0bea0e9c3bb42f78d621b9c313823b0ebe1e4435c82f716ad14063af878d16661dba26ac75f03ba145c26b8b2905ee140417b851709a9092e35886e701be2cdc4408e470c4e0a042a98ea7049608ec10f44bb89760ed420e45018dd6203c38644d583ba2662125c6b109461a7421c843b0762032c724421f8ebe21a451d821f0e161dbc56c873a843f28ec3a48717133a1eca06fc80d04961ac437380df043e1354280878d0946218c34e80cb1bb22852280c24b043e135406f877f101a1d1401987990d621b9c20c8501126e120c37d848b147d1406019824b043e1e6420c880d0e8a183435886e70e5a13543d485f914be140226ac24b01be391c35884d50c4d087e06f86b10c4e391c125821f09ab0a1c2b2421f843e037c392880d0e3e00cc394824b0d621b9c74d86ed0906122c2518727083228fa10fc7a901be1ac440685d504961b9c019821f126e120c24584a309aa1e4420c879c89ab28ec2fc84d70ebe00cc26a874114be179226ac4d70bf21354358862704760bdc2ef877b101e1bca2efc5f909ae177c3c489948bbf00cc3cd8643147e1bda26acedf132a1cea241c69d1bb22faa10fc0df1c8e092c2b240df8d621b9c45486450bbe2e543ae80270626296c3588627141a203445485df0c8a1d745ca802706260a34125895d094628ec0da82f50476391c29b85d50dce1d7c3d48033153a120c2c487fd1766037c05984d30772020c027806f11d2161c26a821f0e0e1d54396470790721c7c4ce8722843f087c38348a9941a1ac4313880d11521934760890d80760a32454cccd141a391c29b824b0f52262c6e2871713121cc2427c63f00661e742148a3b131633344c6480d8d621b9c3af87a90c4e213c13a87158e621fe43b945d58d621b9c2ea89908dcf1944486880d0d2d175625385d50ebd092e44f875f049617560eb873084971ac4125884f0f5217543b9889f15961d7a125c24b0e91175672385550e2d) (ReplayFast.packedGroup 6 0x1f1400f83270a9a155429b87a90e2e13cc163cb370e61007e3e28773064e153400587a90f7635dc6e2863f0f3a1f1c2da800b00c61f1c2fa897f058e119c232801f0d8d0cfe3028856864f3894192c00b0f8d0c765ba862885ef24ac53342c38ca6079c51482c285db1f3c6c3860f0f910b0e32987bd157e270456e864f08be2c440138d9f12dd0af621c843d094a3862140c54d14f1092e1258d7f08b6117c20080268497025c40942478a9636a2115cd33004e374c09c8d96844f155c47a41cb80ba14643608b4314c50656188826f01c6232c1ab81951a06072c5a582310bd2277200fc493003e16cc24841f58f52087c0fa87c4843f2b0c3b9803b0d6e22d4313864b04ea1fe43af41f58f761ea4561821f0dc1057e3b982c503e600ec32b8aa108d61b4c0fa815f0dba1c5c3a48d4719fa381c50441f58cae1ae412981f300762a8423586d302be00dc36e874903ea351c4be810509be1ea210cc6dd1895037e005875f03ae17dc0f987730d7208ec10f80630f8e07ec3b082750e9212b403888fe805b00b410c8aab1c0500b621d843d080a089c1bd837506fa2bd400885b10a9a1c7411584211ca200b400e8d5f004e38ec06f422b8a9a3ae2113c43b083a3ae42a685591925086623187730e6218fc49e4215837a046c57d842304260dd45d341bd842a06f410c42238bde17c42f987770eda06bc391421f8cb607460058d768383077c42541bd8bd637d45d341af835e05c64d482e502e106be0d7887500960b9c212850b06ea230a0d7c1af083906c6271848c835f108402486f100960df41bd837513be2cac00e8767174e179c33d811b0b3e08443508537047618844af877482e312244d48875023605c410b85eb174e06b61ba851282e326a408d848910ea106c2898e090919053632882b681c3195c15b40df8a9a137456782bf1d7a0a3409d808f822e0592040c9451c4d013601d808101be013425e847d090210ec21c88fb11c6108a026c08101be1adc35e86a100760044005841d08421b74070835f06fe006400d804d13ee30ac72d889508762bd46af87a109160afc0a68555193a1fec09d8dc502ca2dcc36582b30ebe335c047414d883a03841af8421007602041bf80191856396c57a8d5f057e037c005802d173a2b5447087c70e621af46af841d06be1adc3508171051a18a428f851d083a0dac0a641718d6e1a844cf8239062e20c40da87c50ebe16043cf40e180760204210841d06d6037c35b86bd0d42002c21c843d02c2128425280190166009c64b8bd701c218a42838275044e3a5c2f687c70f8a33343d482ed0f76195402840e1806e3334350862101c2313439886fd0ebe075c3d3877281c31b742b28ab7087e170475882b30f8a37146f240df8076037c21c843d094a038404c8c971d15038606f8439094a12840138cc3087a188c29b8627010200ec0058ac304ea08ac2b280e108fa120423f8ccd0f4235dc0b0842306d62f5c55b85c1146e018c4244161981230ac72e40e1807610742108c7509a6359c3b140df8c4e188c040803b15de037c56182750a32159463a839b073214946518027154e10dc11c831701c22e1420e40e188fe114a06fc6270476188c29b80810076037c1b5835f0836265c6968b9d0032359c1f385550a3e2c3c1a2867b01c20536499858a81c31c5c3d487310f72175a06fc6270476188c040803b0016324c550841d143215541cd85210a3e0e6423e8c9108fe30ac14683d31cb600b4608843b0bda009c25f865902e216042c487170f521cc43dc8548810300ec00580810c46189c4778881050211f4648847f0aca02644cb851f073214942118ba71bde08342f689d51269026621c843d094a325c70c837f08450206583803b0022020421c843d0942129425e8d0f004e108464b826b03be22bc04c8565028a174c40285010a69026609c8d17035e058408a810b003a0dcc69e40818d6e1a8459b803b0016037c457862910aa08ec0708081029a11f40d681b1178602620d8c00b115e1adc3a48db90d422cdc3e287570f8d06b63a4875f052e32a4543414d883a34b421040e181be18a436a839b174e038420e842106fe08346f783e702431e0c4a640e18daa2e9c42a8629047622bc35b86a1160e2cdc01d800b08c611ac25e847d19221e8421d837f009e0314211820b041a37bc64c881f135e0ab43af8297126a196409381ad0b121f1c070876d1db21dda070c0e10e862a8c3a640e18c0e088a06fc6b7160e00ec008800b0c42037c68784231542107421d8c91018a048428c814d0aca1a2c28f83990a4a24ac01380e11bde0c5c49a414d83be399c6cb8139026a37b2090caa1160e10ec062804f19221adc00586210d422cdc0088c99004600844d7836701c2159437e839f1daa0454003875f029a05840e0874902421f343bc824714ad04863b982470205038664886b700160e642928ba71bde17b4156893481bf14dc35b8b370076002c1b5899706be006c23e83e707de2e9c2108b751bde037c25084a5086e0d9c1cf88450bda155429281d101c21ce42058dc501fe13dc3d440e1864e1f9432c40df960e2cdc21d8e3909950206005862f0f42126404040db8c621fba040c46b1d1d01b66bb8c30801700ec358806d1c8e156c2ac884d00162cdc316808113b202c625184391d4a328a040c00b0102))) (q (q (ReplayFast.packedGroup 6 0x10741bd837d10ba1de422187970d4e1da23bcc7670d4e1e1a3b8c60f10a601846e787da8edf04146c240dd850a03721e1c2730db608d2120c0590481064e00682730786007461d836f02d204d436d8a0482d3059c0c9816887870ddc20783c28beb09cc4f441f7820a17d40ea823f03ed1ca620e87290841048e2aa8275171a3ba4091421d8c0e087208ec8d702391b4660c8bbc83ff07845a6412f8da207fc097476b89ba317c28742d985b20f723b0ca6319311d7642e8a6e8ea30b7c1fb47418bce1564645473b88fe1adc571841d0c4e01fc6b38aea8e5b21b4146406d8cfa01b42458e408e53331c57a413b953e04dc09d8adb004e31a421d468f804e0c5c36e868f1ca202cc0bc82b28d1f17a40b088fb124e0e7a1fcc26b02362f120f4c1e90d1d0efe5538d3d16d90e8e1bd83bf07860fe41d18c8a8e4332bc57a45df89161cfa2d9c55d155a16cc43a85de896b11fc44944b1896a31ba020c04109611c7e0858e108e3b077c505427f84fe33ba38ac31b1dce222a389c80508411c4601280211d9517e639885f90f5119b63368a1f0ff9048e0918cfd00211c3e00a8aba8a7f139c29f41b985be02e40dc867b0bd2121c06a470d85f6219a0dec04904fe04640de47098f8a17dc39847078876347447d408f832e023a1d6c13707590856024826904291c1613388ec8df731dc6ce46f7826a365a376cc9108391bae08c855d155d1216640851287ef05c4242434f88d61bac1ea83f700461324265834f18e91bae2358a8a82c700941368d331175042608481c902c5083e10784208dc3042c26746df8df2111c3c5407980f2108a14dc65706ea0a6c6a346c78936115c1fb84ca8d63180c602823482ff05fc5b742d985b20b5c46f424b8cae092a357c72708321ca234cc70d1c7e1c1234bc79517ee1c9a34ac791091e1e7227ac4f50f5d1a3e11a8929046118ce6488ef486bb0fac587415b8d721e74222815a82a7155c27281528357031421e418b8356062a0f5c71703d61ea20c2c4f317450216279818480df038c5d385e904f601bc1898085162a08141ae406f8bd223945a8806e8c5f033c25c44f3974e0124279435d8bd21ad45a8835d0d5e0d5a266c6b509461332316c11b0922144a315c6ad144a11fc5f18ee5083a2b5c59382e88c4b09b476e460d89461ba22e0c4a30876170430b85c902761c82305c5570726015a304cde7062217a450e869c832b1ad40ca45e589421b022f0cc8b06f606c421145df90b22aba043c04918263bac006827f01b22e9c0ef806f010d175e1bd87e08bab077c09e8d2904ce216c61f880504251716010802303ea29322e1cc8714210d2e1a5816902d604dc66045c194ba337a2dac731111e1e022d9c37b1431167e2e38b948b371ad4058458b82e210941be83751656230a2a9c1b1084914460d885108a93003414280e30fba2f4406680cb140207244bb442f8322076a145c0e304da15743ee800d13d230f402c842f003a02cc05a8bd9004e104c52c828a8a8f1014699454384ce157447645358d6a0c445ae89e08a5f077c77545218c8e20ca28fc50d154d07060ef82df1b3503ae0ef8c36814f078448481c1180621f4075814911b2396c01281b303ea0acc32b80a7000914361b7841c8a0f0e6415e4501809e210a27bc0e3128113ce1b7842289ab29446ff44d183be2f321f6c4eb07a20fb446744cf84f21b7a25fc01d1922224a086c50d0a1e0df408681170a86007225dc10d022e28b2259c3d1177912c626f8db489531ad462184a8894f128c35a84b1094d12b632686b50b7a0c4a254c64d0d6a0c4c5a88e0e894f193435a8c4716a2009a249c0b707fa133a189c6990d2e0c4c3a7449188360852246c6e91086033403344898a1a3a442d344858cf62eb4241c04b10e9119e32b846b012e3952232c1991611114e3248add08be3464125441f883e19fa21fc6fd1c861dca20fc681083e368a217c41506f20f0a205c55315f91006210841d008e1ff448e43ed9c4211da1ddc04904290ee62728932843f00f4210421b88fe19ec571841d01660ed4587807f09a5080e59a879083eb2f74157415f804a008425c41318cfa086c39187270e5218cc352888482432a644bc4103896634a2073cdef0425037e2f584e909ce37bc44b40db88420fb42114039913a00b642186e9100a007e25e8420802b0c9400a821f0f89005600f801510da1dca00ac03b1c4a007c2d680150e6218a40168791192a21ec5d38b07009a29f426e893911be0e6c4a987cb1d2223cc20d81211bdd00b633e8331002a1cc400f88af128a1d2435286b900a6178c712801f0c52005439886d3040600b41b38c28805b007c00a8731115e1d24314823b02061d7a00ac6b904a60b142fb86a506621eec2da867d00c6389428b801f0c5200b40a782750e9225145fb821d0072039c09880db03fe0052016c331003e389431480df02be1e7435c82c503e61a9401d85ad051a07d453e84dd12c20e040a1802d0bfa1e443c083b1888a10ba1d3cc290da60d9e27384e91bdd087e4ac801f86ce007c4d883250f3a38942a987810a9a1ea435c86b7009a1e44247844510161d2410f88810e610db635b862708fe192c5928b5914c222d21b3c325003e26c43ce84191c4a154c2a68341809a1e42041c03d01050c9e26c8754803f0c9c2a68e350f76) (ReplayFast.packedGroup 6 0x20614f803480031e7400080810f522b0c32d81d1193a1f1c2a688af03de005405380630405029e2a688af193a17f41128bf309ba079c28c89cd0daa16ac092868f133e343411c86a71a790206561817b01021cc413580a7192228b40898d1f178d029e0f3801b07f102063d480019586196c3ce87c70c7613c400086550cde029c67e804d03a21dcc4dc8080814f00043ce8ac30caa19bc0bd84f10cb61f1c0e88731088a22bc3c885650a3218cc63882d1004e0c5c053466f89e2179c561865b0f8e074403b8791088b005435f407788160132000c4f10f3a1f1c31d8ae70d4a19bc222800105ee1cc440a87ee80032b9c56180010e6219bc4dc865b15ce11143e386a50d2a01dc2788e28888b1f1c3ce8cfd193a1e0434a87910d72106422289828cdf2b9c2788519158600ec0268cfd18e2003c01384c1062e00043988c03108a06cc2ad458b93520e12200c4010841142e212858b06fa142c4ef455382e20df42a941ad89c206b2318c2c903c2085c1098279023d180e05e83588b730994478450d8152187a1c2c50d0709045e2ae81168b2f14346f84401880200f22adc1e703ea08761ff82b681d308740ea80e88a530c1c2dc43138d6a2ea45a88529062507ee35a85e903f62ea45a885298b8e009a288c6e9108610842528c96899b012468682db04fd090643b8df081af035c12044af8d42278223ac55d1db5114e1ff82ae805f192c35688330dce00bc34d85c90e9d08be1178c3e880716142bf8a9508062ff21d8c4e310210e8600c8596870f033448b4385883a10841bb8e5282971954233814b177a2b740708b1102fa009a0d0c52b08ea06845de8452834f135c27d81a7025d08363148c930846083428841a188ea068433788ce83032aac210841d007a011c3eb837d09c606021c1c23b19f23a0c12fc25f13e909d65c182b284af038c26640018002086a0fdc5e9062507e646d8874822f045c557417b8ee600063d98257001605ec000827503f607e43a441fb82f6002c3e3860304ae1a942fb81fb0ebe0e1400580010f8e180c12b86a50bee07ec3af817b04ea19540f38a2911620e0c3c883a113d61e042b2879d070e2fcc1d886fc87070e0c3e343a183ce19540f9865b0c9e25d4210803d1ca2312c18c802701ca3a8a1c2c6551162079c514800b0f8e180c35281f30cb6122c1c18975084222dc6254383805625d4210427580161f1c30186a50bee07ec3af865503e6013463888b104ea079c28c8c9b1452009c25786d90c9e1b742108aef1d7109d635286310e92314c0ea870c84af002c3e386a50c62095c67e85290e91095e00587c70c0605ec00086a50f0201343c8838704ae1d2413a862907061e7434a84190e7e079c44282f500761bf45ef844516890e0e2358aa10da60b0c17ecad50741095e026800b03f307e4235892083f31f1c35286310d2a231a0bdc00100161f1c51888268103116400587c71c4e01dc17d86950e9233f40264001800202042ad817b09be0432040c00b0002381c6dc87c70d4a18c404040018d6e1ecc00587c70d4a17dc30181fb0ebe07cc60d86c7058a00ec3dd825700020bf44b8400189b61c5c3018421155a00dc3c08e9703f2243c1c2838300011b1e00589750f8d0a6e2358aa10cae0a6c5558c3315b91ade00587c712ea24843a442bf960231a415f8eb31d760aca342cc4914b9157e1cd89e708810cc66048b9c84371f1435b821b0e76157c198847f083a108411bca9307ce08da2afc7c506da1f1410d87730abe013456189590a9a1a12358c00b0f8e217c21c46858e7611fc394455f8f8a26c43ce855f08321e422afc7c504361d7c3b9855f166e002c39d87c715ce1a1439586f90f1639cc3a14685801626ec4d8879d171200543e3863d0e7626b43c8848f18c21bbc39e88f90e89157e278800b13621e745c487c70ebe013456189bb002a1e44247863d0d8e1a122acc8850e4d086e01d87c512b2157c38b87c50d62214444189590ab21adc313898f0f521ecc39888390b12086a363c2ff0e911ac64c7800b12b2157c3588b890f6614dc71687c68d63002c4c786b70c4e25642af828d02521d7c3d98db9107910c621886b082ff04d40bf45038a0617b2067c0cf11351ace610886c877f2c1c13588df077e0dd458546a7822208040c8891a8c5f0f4c2c0460f89ae2cf22c8cab306ad12ce270894a844b117426e854d04490ffe05480c484971dcc12487488343191c23a8a9701262c84259824a81bb011c06e415f84da024409e8d38818711fc059819d171e0072044c1a10c1e16440618089104a37fa061cbe308fe334433c867b0c961aec3af87c70f22026e3b98cd50f39022623f841d01121ff4023880681130dbc1f7809b0cd206842c88be30bf6183c4da88070b4a3b9401e81970336064406180890ebe37fc29b87310fa21f1c0fd8107801a21c2044c03d08fe196c3078cc5177a334c08381f509360ffc363845700fa3adc04483c081872f8c1da84130756183c6ff87d109d23aba04dc1a10b222f8c23f860f122a2a7433b85e7083a030c1da841307563abc04d40c3900e134c26480c302be009c03e8dcf14b1164623f86a1153a19ec4da860f17c611fc350867b083a0fbc48a801d12da065c40389ef12ce16441fd862e834311fc3b886a10d4e19ec43a804710a60682353c6b308fe)) (q (ReplayFast.packedGroup 6 0x181c59b812903a201ac31f8e790896122c000874900161f1c3038129166e07440358015005a25cc007863f083e1a04260850708761a2c21c82f5160e013458088df09ba153416882ad057d00b6439855506da01e43118095005a102a04ac5550eca01ac0008011009a141c26e813b021a081c04785a680f31554311800100d618fc350800b0f8e26ec00a841f00d60a6c04a406b81b6031c32a88b100d601e45de8933005613942bb82af016a0db464882cb10420b0a05ac655116201ac03c80e0815b1a8420f407980d6031c32a8a2909d60aac03c858506c202b45cf86c2815b01ac32a8a29055613ac03c858506c2078405a842280f301ac32a8a2905420aac0f080c70b1204c45cf83f10ffa2cc400e8ccd032e01e405686d30d7a180c00240ad8f8a118c0e8800b029501e6063806b0caa28a41558131173e078403c80371812106c55080ac829725fc3e34131883a195451481e106e60dbc1ba81310ffa108401b8c0902960a6435087c50caa22c403c800100161f1c4dd80ad1382122c5fa414b8caa28a40f08c0901b6189c3118b3b00fe15942df8d3e826301ac15580c70caa055a035c0db018e05dc0358571056606745d9841d06e60074068c0b3084101ae32a80c701b605dc514806b01a2108c1b981ab0039034632a80c701b605dc0358a2903c202d601b8c090caa28a403c83ed015b07840008749015a02d411e8730816b02b400587c70532086c0f080010e922fe409840ad8532086c0f081d300021d2439185f702f61d94112870b0eda08fc48f406b8caa031c06d817709d622c403c85ad0002006457880b3016a011c05682b3029619e4035817d0f3a1f1431a8a1906de002c3e389bb0132009c068848b082e21bc269409988120ff4265407981b6031c32a8001116201e404c800902ed026650c801700320dbc1ba835f1cfe02620bbc65503b501e60c486551162036c0638079003a3a2c0bb81a103b72ef44978932834301e400e83730dd905de32a802b145213ac1e38a1a80f3062432a88b1018e05dc03c841d084206840d5c5eb177a0d847104079818e06240d586550002076c58d85eb177a388444c8365087a10e415e8079127d076e063818903560b2c16b82d10caa0a8451483b9058506ae0bb8655055e0acc2f58bbd1c421ffc1b281aa8313195406d80c70ada15c42b781890bda24cc15981571662076c368838b0099076e1b7804c82af005c5cf81da81b7036c0ab8bbd0bd605dc32a82770afa1fac1e38a19003909de0ab8bbd053e0d7c13b841c853f036c2b98157177a17ac32a8a7b18320dbc1b683b684331a5c3b44157818e295406d81770caa28a42f6896302ae0ac413b8df1083a0e145eb836d13ee086435e8d6684ef036c0bb8c9084330d141a6862682af036c0bb8c910caa031c52a8a2901c300ac21040db818e295432a80db01c217ac7408bbc81c319545148add01c1036e0638a550caa036c0ab81a1945200ac15b415782ae19542f58bbd0b0e0d8420e415781b61e74063865500021d242318b9f0342007410c819d0ffa2cc415782b30f8a17ac0f080c50dba002c2e18299087a1f1c6bb833902ae0cf210cca550caa22e42bf8bc319b633842f584eb0056312a06dc42101b606861f883e30b01036e063865508422e7c06d8ae519c20abc0d08bbc81b7195406d893317220686509842281b7031c32a801d104217ac2728cff0585031e32a800103420a9c15480c714520a7456e802b0012036c13b842104320cb43fe8487095618ba10cc00101b6086406d80010caa068415482a714520a7456e802b0012031c13b85ed09ca0a7c1528581195600740cd821705850a961e98b9b07c6109206dc65503420a9c14e85ed1452258c659802b053e0bd400087490a52388c06d8731054a1e4206dc8d301b50a964c086b8853b19544584219801612aa0d0c6551162086432a8001053a0ca451484eb054a06844d782770b0e0d841b2841d1432108c21c843d02c212f449241a186da19541948a29054a13ac14e81a10f3a00043e286350792161c2d68277063e07443e389bb083d0f263e28329053a08640d082f506c20f346d987c7083a118c0e8833d8f3a156419cc635127a1dca194c36d06510cb6355852a86530a7449984e504320b0e10187c4853b0b0c14e833d0672189a161c5290caa28a427583cd054a161c41483fd0d7a114214ec0010e9214a410c8655177a0ad40bb8d0d05ea396c01e829d07f632446e0429d88761cc437e89810f21086632a81e11452086416489011c45086632a81e114520004458873912ca240401a80cb043209dc1618177053a2e2a161c655065216046558bc284ef2f545b342198caa15ec1948bc307c60f8421241a18caa0004019846704320cb40d081b506522f0c1e487a2843319542948e89079e11cc23b846119c205dc41482b50bd6377a0d0c655116206843e2846b08be0f4449984e5040705ec39840018002080c23582c2840700044d881e70cae080c138827704d60fe410c86d287f3080c135800104ee195c2338317004e0fe436e86d287f311ac5884203800226c410189fb1c6a18a2101c00103ce195c2f68aa11da618a20f7c0170152127205bc0b705e500060058000829b194407989db07fe0532091c76502450006000821a824b39ec73540a783ce195451488b11a79) (ReplayFast.packedGroup 6 0xa5204ac0690066025203dc92d0306005c06240698636079c328803300da05e4034406d9ada01c2034c6510eb219443a78de716d605cc0f3803306360534616806900b201ec036802680d319443a78de70d962dac0768173013637ac3388068813700040f38033063605346168295000e34242e388eb18fa154438a839d02ca02dc1d9838681331d3c5b54095996603140558aaa80f32aac36d4071855e143415b406d813202dc07c861f111501ae3a7869e80c71d3c4f840418d8a1b8a01dc001091637240aa88cc807300042118213042e0d8c07881150c2e34f414940158002088c3ba400b8016378c391400b84aa22fc3784001802a2cdc00a800b00021a84536803b00720e944368aa11366189a005c015008200e40058ac30f8e1e440ad87488003000400a887300d501362c8835a808300ec01c83a5009900ee00089ad0029000601d800100720e9400a86b30532282201dc00100720e9400a86b30a6621b2000c03b002a002c3e38ac31b26002c3e380150d7a00e41d280010ebe189c5368ac30476324c3a4899115ea0bfc560403b8f3a00e400a803b00161f1c02087270d5e0a6424787528083002c3e380010ebe075c00a8a6d1586189c3a4823b050e0bfc4cc869880731e0400a8ae1002a00e4138800104fa1d24143875f04361cc438b82c103ee1ea201dc6bd002900e6674801480632e9c4e5838b0061005610d865b03a200043af821b0c6e002c3e380150076010401c8e07184e1d2414b89910606219c0314039802a00ec02080010ebe086c31b800b0f8e01e40918b5f0eca15543a482970476188c3038063009a0e4c01c85ad0d61018e10d80010b06196c00587c70ebe1da439386f50432241403883348083223c41f834080770054000803b111e20fc02086d308d62a8417e8458808300043af800b01361f1a01dc01500161f1c000803b00f2048c14b85e30eca1b4c23584590dba28243298e5502a500ee00a800b0f8e000470382970bc6381c3a480010ebe086c31b800b0f8e11ac25d80410e1d005610d865b00161f1c0008063002a00043af800b0f8e1dcc17c80a3012a01b401d874880db1ae400587c70c0a0004485875e807722bc61085e2802b028c036806b002a1e7401d879080d7000410d865b00161f1c031c0630e69005622580a300da00540358790802b00043af800b0f8e1dcc17c806d043618dc3a486070f220054387403b984218a4550837d08d62aac36980010076126456480f5069d01ae01d821b0cb6002c0008b0703be22bc13588df081a006c2f6876300d61962051c06d009a086c32d800b0f8e000401d87730e8e1e44051805104d622bc2b282f7016a1e7418e86530b4102d6000875f001633543e3406d80da1dcc04ac6b904ba1c5a036c09500da00043af821b0c6e002c3e380b5140e18a43b982f900c61a0471386830b5a122c0998695087210ec4e58d9907161b3c20e84ed192211f40878175177e21fa05ac0010ebe0254135874903ba002c14b8283043618dc3e388670147000421f875e812b01b410d865b00161f1c000851c80f3080c10d406d843613142fe8202802b086c32d800b0f8e013401d84df002a2c1c46f801b0ec601ac3f9847b0a9a2bd4394806d0c421242035cb0711be046c26f851904d6077c457896b159e0f6c77783bf0c5a05d407e84cb027e2b6a00ac0010ebe002c3e380a30435002617f8866800301ac004821b02f61af4397800900d601e400081f3002a276203cc06b0436002414c817a80d701ac163877280ef03b40c6406b80d6002c10d86a50f8d01ae19280010e920bec0048001002a28ec035863f1c4d005600a807706da074203bc015001201ac00087490016086c3e38db90ead005603b806b002a01e400480010e9221b429b87b30e2e183c3d4407980ee002465a87c5009a0e946fe817b0b6901de01d807706ea108c50c800900d618fc0008c09025212cc3e380791932122c59b81d1030d01e603b83750012138450c84231812256c3a0820d1556357c011895b0e82078405f80cd1922328c3108b0a80ef0024000807718661d0403c89c505120d440338023019a0e7c21c407980ee30cc3a08009000200ec6498af50e42019a03bc0771cb6108424080771cb63a2c00e8bb100ee396c2118617177a000403c80950a6e3874328800900021f1c03587490f661c5c0968d7a812b1cb43144079801232d44e382c280ef002421d843d080a0e7c542802d86f6343a004c001005a01e403b8589016a031c26e85fd0a9a0a04287837d06ea235c06980e10566002410085cd14861082004c0b5005a01e403b8589018e13742a6850f11ae00042fe828106ea034c07082b30c46025400480da81c32a7c4d78eb281b70314015801f0875034e26e876b0a621c440a340c780ee01ac06340b580d601dc05a80c79462086a05ac0770b1201e426e854d0502143c1be84650332338466d80b70841025603c802d0cae089203bc079005a01ac000807709ba02540268a070256131c1464077800201e40168077135a2434567407780d601e40168077012b025429b80ad8e2e1eec39883270f51025604a80010e92002c3e3860700d6005431f862310da02b204ac36d001601ac32b846b15420a6c22e8da11682168424d84e706be034c757407983c201e41d3879c80f300043a4800b0f8e)))) (q (q (q (ReplayFast.packedGroup 6 0x2840218d290d0a0514013806510ca11042928283016d00fe13e864501b61cc412380b7007e371401180250b8e17fc10a84af011a17bc1444215842a0182144cd2904d236a2046cd2904d21e543c28443042a185201fc0db04fa19146e2827d0bce1624398808d0b92009c144854f168e0dc41bc850f022600fa144c731048e02342e480270796010c13e86870bce34a432280b704d20a242dc81230c290a261e580430b9234a42c485230a1e3444141826516fe2192141c2690706048c30e42698e2e152c3c0408d8e6209f42f382471a52036c32280b7011a2adc2968027095e14dc1e580430c2902360ef808d004e318c0a285d30a9e08e41348c7a811b162469480b700420f2c2578043011a37743ea8ec8811b153c5a38c73071a0de42878143007f046c00e803f0119091e05b827d06461a4419083110c8a036c3988dc50bfe19142c487c505061dcc3c087910d5217bc2218246850704ec38b427d84fa0a0c2cf8c6c850f31b42e386850abd0a0e13e82818d5a206213ec0db04fa13746e2427d92d61cc206dc73103be27fa031c15500c500b66a980db0059091652e80651ae1036e2f48a391342009c07186b5162a14d2062c7d9018a091406d427789d2050c2db41f583ea172a014c2650051030e0618ce680df1ad403741ab845206aa017c31b005d09c622584b884db112c32c40038896000a135c44b0c3d0016225800484bb112c1eb424b88960f4a11fc44b07b1027e225809e847b117c3ce423788ae1e72117c45b0f3908b656e879c8127024c3ce4097812e1e72115c4790f39089e24f879c844b126c3ce422389321e7210ec4710f39086e237879c843311b43ce420d88d61e72105c3cf0f3908261e2879c840719243ce42018cae1e720fbc6530f3907d627485d08053077c01441ef883608da061c0c317c507b61a3834a83c703d46eb403189e600c2037c1df00dd076e35a860883a709b411541d18032198a0e2ccc90fe106ee34286928367332451a417182e2142a0d5c22d045d068655383c2811b2a9c046418d861217120c4c01b1589061e1868c6482ff07b40bf405589ba0152081c5570205057e2ab815e82fb181c448417b8c9a12a20bcc1e703e905de35a831481bf137406f416984ce2e620adc5511145055e18381c482ab13945d5414d8dbe02620a5c24b016d052627181e2828f13a44c2412b8256048a09dc4dd0b1904ce326858e8123003404840cf9976033c09940918aae04f4048822702d22dcc4df413380ba09cc11a400180022182098c00112d904ae000838e82530004412406180020182021c0010085048e0008e0c823b00046df410d8002371a07dc0011b9103e60008dc281ef000414740f58002382a079c0011b4903c60008ce281db000414940e180020a5206dc0010e31034e0008774818f000414840c580021d2a05bc0010f8502d600087928157000439940a980021bfa051c0010acd026e0008560813300043d54095800215a203dc0010ac501e600087d080e737bc6f88ae9084501b62fd892280d31aa47794033800233e43a58a4b0ee900b63a78de6803f007c18d81e70ca200cc016802100d208e403981b3028a0abc15b891101520012034c02d004a0c6c32880330ab606dc5b584a300021f0c01680330ca2009418d855b036e2dac03484bd036630b40368269106901b601680330ca2009418d855b036e2dac03486b5097a079c0368b6118961082036c0010ca200b400f8033004a0c6c2ad8069036630b411d86a1174221846ff40698042009418d81e70ca200cc5bd8cb1036e156a016c1e700660c6c016865100d203ec03640718002275a034c92d00f6114a016c01f0636079c3288033047200b409e8135125a032448881ef000900b60f3831b047219442f680f70292149c04c401f8636079c32880690472007c4ed8b0d036600b43df8148805b000403481e7063608e4328801f13b62c340d989e300ee222c119823b0f8a04f45ef827315e6032428a8e0d00d61f0c0138409080e11041bd80611119007e0f3831b00d208e4328801f01e606cc151892c803f079c18d8069046608e4328801f033a169c1f7802d136e04f4038807911cd00b6000865103ce0c6c15b80c9005a007c2c482b90f8a146c2f680951c1a198204ac65103ce007c18d80a300d208cc11c8bdb068e340404a809b1441028e27e85ec805b000400f819d0b4e0fbc52081e7063601a411987c51b06082c212401f80d2007c016807183ce0c6c11c86510a460514035402d800201a40f3831b003e2f7c32882b7047200cc064856700e2052401281bb196200b45b5401f8002079c18d8651056e02a40348233047608e43e2801f100204f4133827315e60324179806b1c1a009c20484070882045c0308001111a1f0a00fc1e70636194415b80a900d208e4019809b01460324038800517fa32c4015801f16d5028e0f3831b00d2194411989b709ba01e4287409b8636079c32880330046009403881490b8e137475f8b6a812b079c18d8651056e08e4019809b00e202540128b050291026e0f38651019223ac40b409583ce0c6c11c8bfd09462daa03cc209023901a618d81e70ca200cc034821d055d01a60f380330ca20c6c034807b036e2dec0d980950562269c6168b6b02de12f425180791a2e312c57d407980f200040108c791be2) (ReplayFast.packedGroup 6 0x201c1cb40c7816e11fc0df81ab083a001c5718011018e073c4a18c75192e132c21e8adb094235740f4853704d23a340f841e9854236bc2f98d5b0e49073646887368357001c15081aa837f001c2fc81291b5d06ee4da8330835701840c6c8890e61005600a842482e308bc00a8d0e821f080c23f8cdb05d6208c593844d047900e6101847f15c6088c36e822e800f00e4003847f0d42293c08786451dca0b4466c8a4706b9043e09880068073001c23f86a1039a0fda003c0071656121c5e78007021e00e201dc001020601e201cc00705ce0b9425f803b007103963e382f90ebd00ee0038b2b090e00ec17382d5016e107428c83e701ca0bd20a4c75f0dfa1d245ab8790807700ec003810f9656121c17386ad06ba0b4201dc00700762cac3238487035503de1b385ec804b0094210403b800e00ec17382e5097d00ee00382d50eb60a5c05b85fb0076389c3e3403b800e2cac2438ae3040a0d9c20e85ed0cd607ba01cc0071656121c0e68170800f11fc0f48be31dca001c5714015847a2a6c11740078096005400384b5003a02dc23f8853083a165c1b7810f0f8e2e9c10881f501ee18ec09c81490a3229946388027027e05b407e891b007219e40cb81bf045200ec21d4149816e005423f87c70bf6144414b8e268273192c0b98cc5031a09aa07bc47f083a12d400e8203044600941158cc5046e2c044698986814308fc1de825c811b05243c8400788fe02dc00380250bf605643e3402584060284046841c800f11fc02580b70272192c45680f7004a001c0dd80010c3908ae0b98cc5031a05e4667826b08260a32003c139016e192c23f88ad01ee00542cb804b000e12fa012c14d0be20222003c007174e043c0b9818d149a00945158079035f201c30e401588fe2f8c11581af0c96005438e80b715c6012c28c841d01ca073c17ac4cb09161f1c179c5fb0e7d08ae00a871d00c202dc09c861d0a6e04a4382826882b305643b941af802a077c33c8503083905663c8848f0455005600a8159179e01842f485e7016e04e417983f701da19a40d742f3802a2f3c0b8c061016e04e4094861c82b3005405b81390cf203dc0948ee500c218720a4c63b091e335a07bc48302e1005600a80b702722f3c07b81290e92206c30e85f10df211243be40f7883a2b8c02581b11556237c43a863906fa2e9c08d80f704221d8c0ac894302921d820d7c04b16fa18e200ac0b7027200540d7876d0a8a1d9a10dc04918a107a65838a96839b2cac16a859d06fa154c24284248377192c5f181df04ce0bd46e6810b04260ac452281bb000a086a0d5ca2f048105ae5148901042d00e642183670071027e37982610ecd00d600c81df0e3e10941b98d3d1a4a00d4700809e82cf077c4df8b2306ce155c0d541399dca0bec23f820f03d2006400d823b05e602dc12f84bf00220bec0ef8b7711be004404d816b02ce04e40e642fb816e0bcc38e82f78ee6098437e41e9816e0bcc0ef823b16561c7410982110096007408a825e82d7004404d816a826b04d40f442f585ca2992144c2410039086e025821b04060b5467d82890cee0ac400e83e506e6343c11b42f39dca00ca062c0c508aa034a0c8c19110b90bae21086dd047a08bc1f08d0e85a3191475a42cd8b4a0b0a163c6e90d12172425b42c3803a26a421080b30cf10b067588e16857f1b0455a85470fd106462438190857b0dbc29f42b583fe0b24159826b0401023e025813b0aa2255c1be8375003a37bc09b808e85632e9c6758dee81cf17ac27684eb01cd0ab62748968805711d401540cb81ba182c2ab800d01c6032c3ee41ed8d76308c33d81c91351032e5e880cd0196274400e854903da374a155cadb0c010a9e07186a1054e0432154c20710b9050607185a10d760a8c2d283eb02810a9e15189a90d7605040e883eb00390a962e481f0854707240ce8c22854322f405b40578aa20e6c02b420b8416089411b42999cfe237a12cc2cb059a237a0c8c41d01c61aec6b341418d7626a4269411784b21c5a015c853155a15746458ad10762179c2f584e10056324408b8191033a162415a82a10bfa0a640a042a18aba0dec37587df0bd606c4212882d14810a7e12d86fc816b02d412d86f4853715742fe800d07450a6628d82990aba0ec4350810d02461ecc3dd81e5155a136c6458ad108c632442f385eb09c206c40e4811700561c2439885890322067443c82b50ebe251c3ca8b3f0e990a662d9855d19162b441d884e11cb610ec245829910c61f1a14cc51b0cfa389407d810d0cfd0a563468eb118fd05266f78b07029205b446f42938ba62af41194291843e018210ec219043a0072147c0051965089e002802a812f080404b8227045d0a3611284ca8513086c456428786ca2b1a141c47f1a3e1d72076c213042e0464076427d89c6266a123c4dd0aa22792115cacd0ebd085610180a08377008403b818c8267080c33a86730456217206dc5e90ce5028611b8e450479023654d898705d608ba034c4e909ce00f2032c4e91c3d00fe01f86450c9a371201fc5890e6200fc75a8dc5094604ca01fc03f0e62297403287c50d8201946e2834900f202dc37e877304c201a2032c5891d6900fe39881df01b609f42f386450ca200fc14381bb0d0e371423482870d0a077c4e680650b7235345c081490226346c0134065850e)) (q (ReplayFast.packedGroup 6 0x1e044f687b2812b077c0018265038206e404a8277023d01a623f80030d7602d420e806910a60df41d080af90ea1d72034c0b5019e17e415080b308fe107457180030d7602bc071806909a6359c3b183ab076a16aa057c5f905422b8c06c84a5192e210c05740d9939a1ba438340cf88fe10741b5800317120cec54185e90b12081c06a80ce81a711fc0018a83040e1074288837f07322da2067c0010f521eec2f88a32816b000c35d847f059e02d4067807901a60a842fc861a81a7000c35d847f059e0cec16f85e9174603163a4824f0189033e00186bb08fe0b3c06780b581a20a844c880b50f8e1d243af87910bb21bf205ac003050602d43ed40d18ea2000a067c0c300061aec23f82cf1712033c2fc89910bf61ea43dd875f0c821e42067c0030d7611fc167833b05be06e42f48ba314a203163e387490ebe0bfc0a440c380061aec23f82cf1712080c09986e516b2067473b885d042a240a059c0790c3502be094861a81572c0472d8189148902a60ef8267089d026613582268127068c19940918a7216bc47e823b0861014602887c680fb03146ff407b8a6e01e41c984e50b55019603c800100bb0e4c37481470aae129456d86d5087a176c5de8cb31a7a06dc5b382b68083024c00e403d808216ea003c12718f9000e00380030d4201742958a9d007a11fc51280d105d1017602e803d0c8a000c350800708fe030c213837b164a296a02ec0030d4201745db8007007a11fc5f18a25134a20dc174405d816e017401e864500061a8421980070e6201d403c862b00c9017601e864500061a8423f800705020174077406580c2210202ecdb30b8e1b9a01ec131000500be2d487b2804b135c3218a76803310e421d839900ca185a005c1bb0ffa02cc54e4003800e11fc001800b17c600bc51289130d5a14844d2801d0b4a02cc0578ad1134a14ea005c00308fe002c5718519083a00643f485e500ba0d7c0138aa7007a04fc27c81b5004a214c14c85b1022203f2012c0030016006402e847f083a1fa41af8aa70a3217940138ae3007a04fc11a823b09f20c5c36080cf000e17e40128aa501f602640794025916602540348eb28033002c571847f083a000c28c80070dba31d400c885315560df40e781ef154e132c460848b15b61284012807d073e397440e8669016e01ec04882f30399024629b827d04d101f626e8145052a038411a8231086e0b02012c317176900660058ae30006146463a800708fe107401b801900fa31c428f836f004e02442fc807b013223ec69e8017004a0e4c0a384e90fa6246204cc843004901f6003800300162b8c28c8c75003200dc03e809181a602ac04c80a90ebe094c0eb82bb0ae901f609480070bf237fc03dc77304c2364200ccae30dba11fc20e851903ce01ec60081cf06c62f5c265801915b630ac47d8161062e193c49384ee808f09cc048400b800e000c005807b08fe10741b78ae30a3e03e43e3807d008e00f425f80d90c8e2d8c54b87fd09da05d4640840301f90366005847f01f2000c003807b031e1f1a03ec15900f901fe39886fd100e22fa03ecae3000e1b7423f82030bbe08ba03dc47f083a0dbc1bb8ae310a6147c3258cdb0cf203640d98047007a04740f882cd020e04e40cd81970826089411b84cb050e01fc03e83c11b6e01ea06cc41d06de0ddc0f486dd03e1002e00580b6816b14140fc400b82e6000c23f80b500162aac5718181083a2a9c01e80470a1213fc1be80f111be03f40b684f9065603644d1400b800e0184005818c816b05cc23f8229000605cc325817108fe001c08782d900c21cc43e38e250d7e02d40c6417189ba25f2087cbb70c9611fc08783dd0cf205c4049887482e7001c09485f90f2237fc45383a8823b01a44be41078c9619e42178178811b109456a823c80eb09543b94003800600e623f80c30841009603c8dfe800701d401c808d000611fc210841d06de00f402384b5003a191c0d987fd09da05d42c2857f03b2092c11186e9045e2a546d54003807211fc046842100ea10741b7803d008e12d40838025000607d2083c01d0c962ef466d817302720abc11184ab07aa08da046c0b70f8e01d401c8007054211fc429808d023a06cc23f800715c6224c20e8047003a0dbc54b8199007a264c468853700f2041c00041b38a56191c449866d19b904760038730811b047423f808d031f0564012408d800e17e403a82a108fe2b8c4498cdb0112186203ac0b7007211fc003808d0842107402380750c8e2a5c3fe822b134a0ba40c781b31556137c2c281d90496105c11184cb1a0e08ba0d9cad517ae161203ac7c7007211fc0df8297000e023420e8421023a08141be875b0366389c24589cd082e01d421d41bf88fe00e400382a1045206fa046c7c708fe00e4046821104522314003847f07ba26942c984df1556191c57182c3007a05d42bf85ad038908ae23f829d0801023601c847f04221f1c114808d004908a6325841d03020df42828cdc8423001c102c2a1037f17e4063c1291bfd00e605b80c7000e11fc0df8ae3155a00e436e81f503d20a5c2fc8daf0e621d2403c85011b2907d6556841d06de12d408e87c70c7607c414b8cd71386389a0f8c64b19b62ef41668b1d0cf106fe0638853000e06fa0f4c6dd03d202cc16b8c2b0b1507a654b88ab002e162a0dfc5f90357) (ReplayFast.packedGroup 6 0x110c3c085f5006e037406b800d0c26090c11d80ef060a0804036848b13a233846e9804080db049c15083050e62096c37e81210f22110c3c0820d0a3e035c2fd820d01c2043c058811100da16b42d1802681df1f1c3c087b30f52135c39885fb01821d7c07781d7071206940a0812f020207f2097c20d029e1ecc0d3812f070235f44a7811103a600720a0c49506022352093c02d0282038c0a281270056166c3e3414582821e44221829b0f01049e093802c82831bf4224813f80561e0209cc28b0f02072c22187908267045c2d4412b818200ba093c02b07be1b5a092c079018501060208c0a82470f7c6ff41218542045c0e58074823b0c645c340fd88921862059c1d705fe25ec05981a901f901b6275821e808f011c182806d072a350a088c1f7041501b60f38af3030e2af2001c00304d900e601c806c803f000c00f410f80720492086c0390cbd041e0018bfe820b000c24440fd8072125a07dc003193d03e6001812a81e7000c57c40f1800626f2077c0030f71039601c81e281c300e43d240db8006048a069c00302a1034601c8cd6819f000c3a340cb80060432063c0031b89030e0018d888183000c38440bb800635a2059c039017502c601c867e813b000c3a6409780061dda049c0030e0101fe00187b680f7000c3ca406980060bc2032c00305dd018e01c8664805b1ea4001803d0e8e1ecc29c802d0385016618d8b6116c900b601e80590e621ecc29c85fb0d6a018c01684a310c6239421c804f070213ec45281270b5a303434e8ef10e9100b603180590d6a00f43d988fd0f22201c22180e3005a1e02031c09500b21ad403184a3169e2e943af40638006025401e80590e621ecc26b85390e8e23f42d48717100e04140ca874903aa1d5432e87f4805b00b42a44059800600f4176404783ce061c023403d8f52000c02c803d021a000c256812280b3000c02c8731007a1a843a3809501ea1eec26c806502521e04420844913fa1bf4031879080cb000c01c8731062619443af81d703ca17ec3a3860d04a1018e07180b080b3000c086803d8006030c04a803d0e621d1c6ff85370252016401c8cb90ca20c4c2ee405983ca1624518809d09ca16f40aa81531d56018c296874f01820e344e8824a808f2b6c21c403d8f8e000c3a380c7008e083402c877301861cc428b80690f2201942b5803d012e054a01ec0390bf61d7c072895507ea0cfc049803c80cb000c01c87c50e6201643b982c50e8e36ea02cc0c3008e000c3a3805900d2031a02cc0030e8e37fc03f853700b204a2023c7a90f8e000c06587470c3237fc04a80c30ee604a4023807b016637140328be70ebd011e2fd8791100e123c0238bf48197025406180030e8e37fc29b812900b201fc03d86d5028e210c3dd8e5b0241016614280dd0fba00340658be100b2064c01340c380061d1c0444071800601c205ac0791de502be24985ce815b08ec1508b79022d025600187c481230a8408b825b02be04f427484e703421bf2044c0011bfd01a611186e88073146c001c003016d002631e8008800700e4001404d87be36a2005c2691bfd000e3e3800b00061aec23f8853083a07441be80ae8017000c5c4808900d2000c35d847f0186024400580e304de0afc4b384d307f634cc13880210099002e000809500061aec23f85fb100e2b8c005841d01b638941bb875d136a05841c087a9114a1eca048c0690112025423f80030d76024405680b515c6146407780db18e228e401340b580d2024440340ad88fe000c00580cf00c1024623f80030d7602d2044c09101120344056847f083a2b8c044807900061aec06980db096a21743ae80e1136a16940b0819b032e0ebc4cb8165024e35f2069c0ef0bd211fc00182e3150502b60018b8900d2000c35d80ad100e1e442a484430f01022603480890be217e423f80d3179e0532044c091011202b423f841d06d6034c00087a90f761c5c3b7873081a711fc5e780d2815b11fc000806900061aec403879101c6110c2698781082a02143ae858901590386001814103d90226034874901c20a8400186bb08fe0b3c3af80ef0bce1074571808902fa049c4238781039e11244e484d28113000c35d88070112038c6b3885c81df11fc00186bb16b20aa433940e180061aec0dc40d18e921eec3d9853d0e2d01ee03d8128816714dc3f1812881232e24001406980061aec23f809110a601a41d088df10ea0b82034c00301221b942f4885300d2030c068883b0165034600180910d76034442982690f221cc43c085f3022e27f2048c06900062e2435d847f01222b8c28c800b012a036c28f84b518e221743ae85a51a66009c0cb818706aa08ec0f540db883a0e840e784c909a6128407188b302c10256571847f00062a0c0e0804b040e3222005c51915c611fc0018b89139a34cc01381450b72359400584b510861d744da88fa8017000c4e68d330a32009c0a28d650b7211fc20e8ae30d760e8400588fb01b608e2048c0031712025403480c308fe1f1c3d487bb0f221ecc059851f0121033e28f815f0e26351205ac191028219ea04ac0950bf201a4061800308fe17ec3e387910e62123c4a8804f016a147c6a2811703d502d600186bb08fe01a409488411b52045c12d8d450dfa0a9c06d409580d2030c00186bb08fe2a0c0e0819b0c660254059c7c70f22))) (q (q (ReplayFast.packedGroup 6 0x1c13d83ba801f000c0118129001d008e0018129004617bc017803900c100be00180230082005a011c0030252020a001c0170bfa000a007c0f51de5000e00180f50bde0224003802f001e008a017c02f0c1a005a017c0070006003c034802f01ea17bc02640698f8e000c00780f5002e1ba424580d0809b021c044402f81ea17bc0d54023800603d42f780870355003e00180f50bde005c044800704ce155c0b38e110baa03ec1074003802e17f400380170006003c04281fb0c1a1ea440387490c66006c1268068801f001c081802f001e03ac0a181df04ca342c43281e501be1a244ff86cf12d60af463c8023019a076c050403180862232001c0070006032c2f780170bfa02e40444003811600bc06580170bfa28c4026800301220314003803101ee028e03784208123001c0ef826514a617b41c882db097d01d600381df1a7617b2026c0070116005c2fe8a31005e032c03a8091041a2c1c02684bf014600040d740a3800e09e42ab813702110246003848d00de165a03ac0170bfa032c03a800703be0d0c06a820906ee103c10c83f28117032c2f780170bfa022400380170aae022c5d38b07097e0e3415e8a23006a0b6c0e48579033d022e003855704f2139406a8a5308fa0ddc20a8241006a0fcc09b8de10559020e0658ef280eb00047794073800e324410d801c80df118c086405b8baa001a00bc017012900a600380e304f61ad4188802911ed00be0428006802f17bc00b80f50246016c015801701ea17bc017405b802e03d405a4037979e001a016c00704ce04d200bc0070bde00b401b87b31406005c01c878100b61bf200bc037005a17ec015806d00de001c35a80170df6006c25f406f8f661d7c3a486fd0e2e0774096822118723bb43c84037800e00b435a85ef0bf601e403a87b30e9200dc042861b100e128c2538031160e10e40ae87bb0702006c6b5806981aa1c5a01cc007009209ec071806f01163bac0094037800e1ad40f287a90f661d7c3a481dd00721e4443184330b36304403480371c3201ca03ac00700f21ad42f781df04ca0c44529802911960d5416d86fd097e016c3c0406d8bae001a030c0610c3501a6003827b01e500b604a802d0f8d019e1be801b09be165425f8057800e18e42898119014500b601686d700a714dc1ef85e1000d005e003826503be005c16e8d8f1cea1f02028c96b000d01362cb8006806b001c08a810b19220a22013c00704ce14640ef818701aa2b6c013847d006a10e420883950e360ac2016c0cb00f201c200cc219112500260f98007816e1cc404a80190cfa002402982c5000e01d401684f100a2145c06d80c1128a03a43a44009800e01d401680510bfa015c26e80db0182013429b8269075a1a343f384071bba1864748800900c1015e02b8019800e01d401680510bfa036c00c87c680af001c03a802d00a217f402682690d1a31fc2d6882a80a7001c3b9404d800e01d40264051816e1cc4028800700ea036c0954051800e01d401680db018200ac091404d81b603046ff403d86222fb2006c2cb0d99002664887b4800f02dc00680090e6207ec056800903ca01443c88419001a0c4c328875f007a07ec35a85fb018217f43c084430c3609a4152883b0e9e1d2402686fd00a626ac61c8381000d0146004800d09461ba4020404d94020a8c12340418d6a128c4e684391822009c4178cca803303043c086191bfe110c224853704d21e4437e86d50b810026398801905420024065800d0122045c14f80e3008204a43c880f10f01006600c80cb0182002c00685fd0079006600480cb003101062a884dd13f204f4346815b0fce1c0c53f8ea906be34c401381050176058a00cc00d007a03040a286188013002411d82a10032045c3984019801a18940e5813d139a14646998293004e349460a85eb038e0e6465f84391982058c26183548013003401e80cb0182002437e85fd01fa1e02004c0cb00821d243e38019001a00f4060800900a2038c2fe89cd0532096400985290556005c0b78021056609ac0028cb3010500263a48731001a00f4142805701c60a6400482ab02ae1d7a00cc731001a10a42fd80b30ebe0134100822300310136111820d01b21082020c00d007a189406580c10bfa002a01bc0bf00cd00260ea8008801b025400680cb0e621ecc01b80410e2e150437e825b005a03045e9861b0f02201c5568ad110c6120447d40418e621bf412d802d17a604fa01bc00d01961ecc3988041006e045c38b81950e9204b439885410f22032c2fd80c1181e186c21689d302f61eea01bc00d0082038c0608285006e0a8401681450056013201bc0cb0d4203e4188802511ee354c1ab81c9095e1d3c01b4041801a1ecc39880cb0bf632b425182a10e92010438b812d1dc2303a020c00d019632b4150802d04ae128c63583e9008101361ef861a808300ac3b14037815e01a2012c349003d003606087b30e6204cc006873101820094150825b0dfa00dc145804c806f00340924025831a003639887b3018204cc39881270542096c37e8139001a0d24063801f1971003609382a10e62096c37e813902421e44221878101ba038c2fa80d70fba00343d987a90bf603043e38037004a1d7c20c848f009e10d4070810f0702195472d894f000a302a01bc7c70e62049c12d86fd01c60a8409c81210f22) (ReplayFast.packedGroup 6 0x2606d8dae800f000c00686510012001c35080f50616206200ac037007a00a404b8948801b032c003c0cf001e0034003801709aa003c0018037009a02841828887182e09d2003c00d000e033c0078003002e005426a4017801a033c0078016802b00f401b8063009a02841828887023a305c15980dd051d003600480cf001e003400a81ab001a033c0078003007a00a40458057008d00560078003007a009c0398069005a0c6463c809b00fe011401c8034801b0024067800f000600346d7803d006e00a405f8091012e011404d837307320da41f180cc801b0024001803d004e313408e8d4a800f0084067800f000e13540018a31001201bc00a40078012008400380cf001e000c00681ab007a02fc0488219019900361008027002a25f404b821900c9001e0018201001e003405c80ab00ea210c00c84e700ca001a012c0d100050086001803d1276002200ac20100a202e405d84e7045a005200bc25f1bfd003601e82010156037c05c84e7045a0232004c00d01b6002400b80030ca2079401e8037013a0c2c05a8c170092012c0c581770131003600b8009001e000c006801f14a23bca009c651007a0362006c009002e003c06780130006194401e80370616273c006811f01b1005e00480cb1de6003c020401384be0cda004c00901b6008400480cf001e000c009801f1b5d004e0108009002e033c00780030356194401e80270026014418d805909d608cc035805f17a900860048017001e04c437e8791088e2fea004c003007a00dc01480bf015a015c03680d5004a00240f28651013a0c2c00280b5004201da004c0251316000c05680ff0012033c03886a309e901c60018029007a015c0458017019e003c023c4bf065d0096001803d006e00a405f806d01aa195451440178012000c00b8025008e036c0078003003e033c6d74047800600f432885ed09d6036c06380a2804b00f432885ed03ca00dc01480bf00ae027406b84ef0192001200bc003007a005c0988029015a015c01a4017819e003c00b82f71bfd005e0078003008e16640384009802e00246c5802501b500263518a3100121f1a012c1e50f2210640078003007a00a40458057004a12fc524400980061954007803d001217b427580c71a1a218c580808680db022c06240179462033c0078017100e030a00bc00f0006005c2cc8dfe802f195401e8027002625f405384eb01ae08cc0638080801f02540078003007a02bc000806d04d1003e00b85ef001e036c001803d015e01f2046c201010e087404640ab807a08042f640078156001a06fc0f7000d02a6054800681bb0ad4003403b8076001a06cc16b000d035e073800681ab0ac4003408f811e001a01fc0ed000d0026004803e81a710ac00340d19552001a066c241000d031e4808006818b18c400340c1889e001a05fc6e1000d02ee1b380068173399400340b583fe001a059c4d1000d02c62a18006815f3bac00340ad899e001a050ca91000d027e0d88006813b21ac003409b9bde001a04bc391000d024e09d80068087010c003409181aa001a045cde9000d02266fc8006810f0624003408599f6001a041c821000d01fe708800680f727cc003407390b6001a034cd29000d01965e1800680c71fdc0034061978e001a02bca53000d01564018006809f255c003404d84ca001a025c04b000d012610b8006808b084c003403d83c2001a01cc2d3000d00de16480068063046c003402f8226001a015c119000d00a613c8006804f099c0034017800e0124333871d03323432009c007021605fa007c007120e000e00380030476003c00b825f0066011400780db004e004c02a40278006003c00b8013013e112437e4013800e000c00780170066097c11d8029019e004c01381350b2e118c0724029802e003c001809704c2024a013c00703be12c46368c151a2e09141194017800e000c0078037000e06f400380170006003c01b4017800e012477580171a1a108421185e9174e226413f4017800e00c4001800f002e28c406780491a1a108413f8463005d003e00780030082001c00980850071003e02680070026000c11d81df007a294c06a800f0a86008a007c00703be035400d80030476294c009802910ca013c01e81e5004e003c049807f00f6111c20c8b2d097e041a007c007004e004c0ef803d0052035400d80030476294c432804f03ca003c3d986110f2212fc20c8d791659003e00381df007a01e406a801b097e003a013c013004e0792014c0290027001c00180130056097c01bc4550cce1c7407d8036808b04646fc85431cea034c0d6804b002237bc37b80648057000c00982f70006004c018814a802700ac001801300831bf41318716802700ac001823b0082004c27b80068083001c0368185008a0b6c039402b809a001c0158d29061e0d0c0ef8d450152032c001823b139a010452980d5026a31e400d847d097e0a4402ac12917f60252015c02b009b000c2cc8041899a001a015c007008239d436482dd0056008a020c007000600c40ef823b14a6035400d847d097e026c0088169048100c629780068047001c6fc81b106fa081c02b4017812e092404e400f8bde0cba005c00704f2113a001c095004603d400780030bde005c0058007037a00c2017c2b900c5008e003800f000617bc00b805504d2008c021861a8047)) (q (ReplayFast.packedGroup 4 0x400280030bfa09a2000c00300020012001c00b000a04a4003803b0012000c2f7800f002a0b1c06d81aa800f17bc004800f0006032c003804300aa02a41cb400b800600ac0048093009e0fbc03d800f0bfa00440474007800a04a406585ef001e001c00581ab0012001429b8003072616ac2f3805c8017001409480090a6e000c013805b010a00e425f4007800a001c09440098012014c002400980f20012003c003007a022c0148057097d00160058007000600f43df80950006002c006801f0bde00140078008801b00140058007001e000c01e84df002e003401f804b00ce00740188012801b194401e831b0019005e032803900cd0016003800300aa002c328830b016a062c04e803703ca1ad40bb8359014a09ac002809b010632445cb801c801b273c069400b812a032c779823b000e003c001803d001a005c0608a5104be009400540179de608ec003800f0006005c12f8033005602c404480610096008a00bcef3000e003c001805500322942006c007001a08ec003800f0006097c015806106fa086420e400d800608ec007803d006e01540228a51013e0032005c03d001600dc026830500c602cc0508017110e174c0178d111cb6060c1a982b3017a001200cc003009a018c46f8017803600c4030400d840225f2003c0070129) (ReplayFast.packedGroup 0 0x5b80950012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458785 : (runProg 6 (evenMask 217) (s2458785,get4 s2458785 0) p2458785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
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
  intro h56 h105 h106 h108 h112 h120 h122 h123 h173
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u173 := posOk (f:=f) (i:=173) ((endpointIff z 44 (by decide)).mpr h173)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u205 := (R u173 Z3733 173)
  have u207 := (R u173 Z3735 173)
  have u213 := (R u173 Z3739 173)
  have u214 := (R u213 Z3763 213)
  have u178 := (R Z3782 u214 214)
  have u179 := (R Z3791 u214 214)
  have u185 := (R Z3840 u214 214)
  have u188 := (R Z3863 u214 214)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3931 u56 56) u120 120)
  have u66 := (R (R Z3932 u56 56) u120 120)
  have u3 := (R (R Z3971 u56 56) u120 120)
  have u67 := (R (R Z3972 u56 56) u120 120)
  have u8 := (R (R Z4007 u56 56) u120 120)
  have u72 := (R (R Z4008 u56 56) u120 120)
  have u140 := (R Z3432 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3595 u214 214)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u171 := (R Z3718 u208 208)
  have good : Claims4 f s2458785 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1297,(R u71 Z1999 71),(R u57 Z3003 57)⟩,⟨Z570,Z1416,(R u112 (R u106 Z2368 106) 112),(R Z3233 u191 191)⟩,⟨Z854,Z1550,Z2571,Z4030⟩,⟨(R Z1051 u69 69),Z1746,Z2749,(R (R Z4109 u56 56) u120 120)⟩⟩,⟨⟨(R u71 Z311 71),(R Z1346 u155 155),(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u122 122),Z3096⟩,⟨(R Z631 u69 69),Z1460,(R u112 Z2413 112),Z3264⟩,⟨(R Z895 u66 66),Z1578,Z2626,Z4049⟩,⟨(R u7 Z1116 7),(R Z1796 u67 67),(R Z2800 u120 120),Z4138⟩⟩,⟨⟨(R u106 Z454 106),Z1378,(R (R Z2222 u105 105) u123 123),(R u57 Z3123 57)⟩,⟨(R u71 Z720 71),Z1488,(R u112 Z2469 112),Z3319⟩,⟨Z937,Z1620,Z2656,Z4068⟩,⟨Z1163,(R Z1850 u108 108),Z2845,Z4161⟩⟩,⟨⟨Z513,Z1394,(R Z2328 u105 105),(R Z3180 u190 190)⟩,⟨(R u112 Z781 112),Z1522,(R u121 Z2522 121),Z3823⟩,⟨Z998,(R u65 Z1673 65),(R Z2694 u120 120),Z4087⟩,⟨(R u121 Z1249 121),(R u70 Z1938 70),(R u57 Z2926 57),(R u121 Z1249 121)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1306,(R u71 Z2004 71),(R u57 Z3013 57)⟩,⟨(R Z578 u108 108),Z1420,(R u106 Z2374 106),Z3240⟩,⟨Z872,Z1563,Z2583,Z4034⟩,⟨(R u6 Z1069 6),Z1763,Z2753,Z4123⟩⟩,⟨⟨(R u65 Z396 65),Z1354,Z2170,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨(R u70 Z667 70),Z1468,(R u112 Z2418 112),Z3277⟩,⟨Z902,Z1583,Z2636,Z4054⟩,⟨(R u7 Z1130 7),(R Z1824 u164 164),Z2804,(R (R Z4149 u56 56) u120 120)⟩⟩,⟨⟨(R u106 Z463 106),Z1382,Z2243,(R u121 Z3137 121)⟩,⟨(R u71 Z727 71),Z1508,(R u112 (R Z2482 u108 108) 112),Z3375⟩,⟨(R Z947 u67 67),Z1627,Z2663,(R (R Z4073 u56 56) u120 120)⟩,⟨Z1200,Z1886,Z2850,Z4165⟩⟩,⟨⟨(R Z522 u67 67),Z1404,(R (R Z2351 u42 42) u48 48),Z3186⟩,⟨(R u1 Z806 1),Z1528,(R u121 Z2529 121),Z3868⟩,⟨Z1002,(R Z1687 u105 105),(R Z2699 u120 120),Z4092⟩,⟨(R u121 Z1257 121),(R u70 Z1946 70),(R u121 Z2941 121),(R u121 Z1257 121)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R Z1317 u122 122),(R u112 Z2039 112),Z3071⟩,⟨Z612,Z1424,Z2396,Z3252⟩,⟨Z878,Z1567,(R Z2591 u122 122),Z4041⟩,⟨(R u70 Z1093 70),Z1778,Z2771,(R (R Z4128 u56 56) u120 120)⟩⟩,⟨⟨(R u65 Z408 65),(R Z1370 u123 123),(R Z2193 u171 171),(R u57 Z3106 57)⟩,⟨(R u70 Z674 70),Z1477,Z2422,(R u112 Z3296 112)⟩,⟨(R Z921 u3 3),Z1587,(R Z2644 u123 123),(R (R Z4059 u56 56) u120 120)⟩,⟨(R u71 Z1146 71),Z1831,Z2819,Z4153⟩⟩,⟨⟨Z481,Z1386,Z2305,(R u121 Z3144 121)⟩,⟨Z735,Z1512,(R u112 (R Z2486 u108 108) 112),Z3385⟩,⟨Z952,Z1633,Z2677,Z4077⟩,⟨(R (R Z1215 u72 72) u120 120),Z1895,(R Z2856 u120 120),(R (R Z1215 u72 72) u120 120)⟩⟩,⟨⟨Z528,Z1408,(R u112 Z2359 112),Z3200⟩,⟨(R u65 Z828 65),Z1532,Z2541,Z4019⟩,⟨Z1034,Z1722,Z2730,Z4097⟩,⟨Z1263,(R u70 Z1951 70),(R u57 Z2948 57),Z1263⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z1321 u122 122),(R u57 Z2076 57),(R Z3075 u188 188)⟩,⟨Z625,(R Z1451 u157 157),(R u112 Z2409 112),(R Z3259 u123 123)⟩,⟨Z886,Z1572,(R Z2615 u179 179),Z4045⟩,⟨(R u70 Z1100 70),Z1786,Z2787,Z4134⟩⟩,⟨⟨Z433,(R Z1374 u123 123),(R (R (R Z2217 u105 105) u108 108) u123 123),(R u57 Z3116 57)⟩,⟨Z682,Z1481,Z2434,Z3303⟩,⟨Z929,Z1614,Z2649,Z4063⟩,⟨(R u71 Z1153 71),Z1844,Z2824,Z4157⟩⟩,⟨⟨Z506,Z1390,(R Z2324 u105 105),Z3155⟩,⟨(R u112 Z772 112),Z1517,(R u57 Z2493 57),Z3501⟩,⟨Z986,Z1637,Z2687,Z4083⟩,⟨(R u57 Z1225 57),(R Z1904 u69 69),(R u57 Z2917 57),(R u57 Z1225 57)⟩⟩,⟨⟨Z556,Z1412,Z2363,(R Z3209 u122 122)⟩,⟨(R u65 Z835 65),Z1538,(R Z2565 u178 178),Z4025⟩,⟨Z1041,Z1731,Z2742,Z4101⟩,⟨(R Z1292 u154 154),(R u71 Z1991 71),(R u57 Z2955 57),(R Z1292 u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1298,(R u71 Z2000 71),(R u57 Z3010 57)⟩,⟨(R Z575 u108 108),Z1417,(R u112 Z2369 112),(R Z3234 u191 191)⟩,⟨Z856,Z1553,Z2573,Z4031⟩,⟨(R Z1053 u69 69),Z1749,Z2750,Z4110⟩⟩,⟨⟨(R u71 Z312 71),(R Z1347 u155 155),(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨(R u6 Z642 6),Z1462,(R u112 Z2414 112),Z3265⟩,⟨(R Z896 u66 66),Z1579,Z2627,Z4050⟩,⟨(R u7 Z1120 7),(R Z1798 u67 67),(R Z2801 u120 120),Z4139⟩⟩,⟨⟨(R u106 Z457 106),Z1379,Z2231,(R u57 Z3124 57)⟩,⟨(R u71 Z721 71),Z1492,(R u112 Z2471 112),Z3321⟩,⟨Z939,Z1623,Z2657,Z4070⟩,⟨Z1190,(R Z1851 u108 108),Z2846,(R (R Z4162 u56 56) u120 120)⟩⟩,⟨⟨Z516,Z1395,Z2329,(R Z3181 u190 190)⟩,⟨(R u112 Z784 112),Z1523,(R u121 Z2523 121),Z3825⟩,⟨Z999,(R u65 Z1676 65),(R Z2695 u120 120),Z4088⟩,⟨(R u121 Z1251 121),(R u70 Z1940 70),(R u57 Z2927 57),(R u121 Z1251 121)⟩⟩⟩,⟨⟨⟨Z161,Z1307,Z2005,(R u57 Z3014 57)⟩,⟨(R Z579 u108 108),Z1421,Z2382,Z3241⟩,⟨Z873,Z1564,Z2586,Z4035⟩,⟨(R u70 Z1086 70),Z1774,Z2758,Z4125⟩⟩,⟨⟨(R u65 Z399 65),Z1356,Z2175,(R (R Z3103 u108 108) u123 123)⟩,⟨(R u70 Z668 70),Z1471,Z2419,Z3291⟩,⟨Z905,Z1584,Z2639,Z4056⟩,⟨(R u71 Z1139 71),Z1826,(R Z2805 u120 120),Z4150⟩⟩,⟨⟨(R u106 Z466 106),Z1383,Z2276,(R u121 Z3138 121)⟩,⟨(R u71 Z729 71),Z1509,(R u112 (R Z2483 u108 108) 112),Z3376⟩,⟨(R Z949 u67 67),Z1628,Z2667,Z4074⟩,⟨(R (R Z1212 u72 72) u120 120),Z1889,(R Z2853 u120 120),Z4166⟩⟩,⟨⟨(R Z524 u67 67),Z1405,(R u112 (R u106 Z2356 106) 112),Z3188⟩,⟨(R u65 Z821 65),Z1529,(R u121 Z2531 121),Z4015⟩,⟨Z1003,Z1693,Z2700,Z4093⟩,⟨(R u121 Z1258 121),(R u70 Z1947 70),(R u121 Z2943 121),(R u121 Z1258 121)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R Z1318 u122 122),(R u112 Z2042 112),Z3072⟩,⟨Z616,Z1426,Z2398,Z3253⟩,⟨Z880,Z1569,(R Z2592 u122 122),Z4042⟩,⟨(R u70 Z1095 70),Z1780,Z2784,Z4129⟩⟩,⟨⟨(R u65 Z411 65),(R Z1371 u123 123),(R Z2194 u171 171),(R u57 Z3110 57)⟩,⟨(R u70 Z676 70),Z1478,Z2424,Z3297⟩,⟨Z925,(R Z1609 u160 160),(R Z2645 u123 123),Z4060⟩,⟨(R u71 Z1148 71),Z1832,Z2820,(R (R Z4154 u56 56) u120 120)⟩⟩,⟨⟨Z484,Z1387,Z2316,(R u121 Z3148 121)⟩,⟨Z739,Z1513,(R u112 (R Z2487 u108 108) 112),Z3390⟩,⟨Z978,Z1634,Z2681,Z4078⟩,⟨Z1216,(R Z1900 u69 69),(R Z2857 u120 120),Z1216⟩⟩,⟨⟨(R Z551 u140 140),Z1409,(R u106 Z2360 106),(R Z3205 u122 122)⟩,⟨(R u65 Z830 65),Z1533,(R Z2562 u178 178),Z4020⟩,⟨Z1035,(R u106 Z1724 106),Z2736,(R (R Z4098 u56 56) u120 120)⟩,⟨Z1269,Z1952,(R u57 Z2950 57),Z1269⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1322,(R u106 Z2161 106),(R Z3076 u188 188)⟩,⟨(R Z627 u69 69),Z1455,(R u112 Z2410 112),(R Z3260 u123 123)⟩,⟨Z889,Z1573,(R Z2616 u179 179),Z4046⟩,⟨(R u70 Z1102 70),Z1789,Z2788,Z4135⟩⟩,⟨⟨Z450,Z1375,(R (R (R Z2219 u105 105) u108 108) u123 123),(R u57 Z3117 57)⟩,⟨(R u7 Z704 7),Z1482,(R u112 Z2463 112),(R u112 Z3306 112)⟩,⟨Z931,Z1616,Z2650,Z4064⟩,⟨(R u71 Z1155 71),(R Z1847 u108 108),(R Z2829 u56 56),(R (R Z4158 u56 56) u120 120)⟩⟩,⟨⟨Z507,Z1391,(R Z2325 u105 105),Z3158⟩,⟨(R u112 Z775 112),Z1518,(R u57 Z2499 57),Z3696⟩,⟨Z990,Z1638,Z2688,Z4084⟩,⟨(R u57 Z1226 57),(R u6 Z1918 6),(R u57 Z2918 57),(R u57 Z1226 57)⟩⟩,⟨⟨Z559,Z1413,Z2365,(R Z3210 u122 122)⟩,⟨(R u65 Z837 65),Z1541,(R Z2567 u178 178),Z4026⟩,⟨Z1043,(R u106 Z1733 106),Z2745,Z4103⟩,⟨(R Z1293 u154 154),(R u71 Z1993 71),(R u57 Z3000 57),(R Z1293 u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1301,(R u71 Z2002 71),(R u57 Z3011 57)⟩,⟨(R Z576 u108 108),Z1418,(R u112 Z2371 112),(R Z3237 u191 191)⟩,⟨Z860,Z1561,Z2579,Z4032⟩,⟨(R Z1054 u69 69),Z1752,Z2751,Z4111⟩⟩,⟨⟨(R u71 Z313 71),Z1350,(R (R u106 (R Z2168 u105 105) 106) u122 122),(R (R Z3100 u122 122) u123 123)⟩,⟨(R u70 Z661 70),Z1465,(R u112 Z2415 112),Z3268⟩,⟨(R Z897 u66 66),Z1581,Z2630,Z4051⟩,⟨(R u7 Z1127 7),Z1799,(R Z2802 u120 120),Z4147⟩⟩,⟨⟨Z459,Z1380,Z2232,(R u121 Z3132 121)⟩,⟨(R u71 Z723 71),Z1494,(R u112 Z2475 112),Z3328⟩,⟨Z942,Z1625,Z2661,Z4071⟩,⟨Z1191,Z1880,Z2847,(R (R Z4163 u56 56) u120 120)⟩⟩,⟨⟨Z519,Z1402,Z2337,(R Z3183 u190 190)⟩,⟨(R Z786 u72 72),Z1525,(R u121 Z2525 121),Z3854⟩,⟨Z1000,(R u65 Z1679 65),(R Z2696 u120 120),Z4089⟩,⟨(R u121 Z1252 121),(R u70 Z1941 70),(R (R u57 Z2929 57) u185 185),(R u121 Z1252 121)⟩⟩⟩,⟨⟨⟨Z187,Z1309,(R (R (R Z2035 u8 8) u48 48) u56 56),(R u57 Z3015 57)⟩,⟨Z607,Z1422,Z2393,Z3246⟩,⟨Z875,Z1565,(R Z2588 u122 122),Z4038⟩,⟨(R u70 Z1089 70),Z1775,Z2761,Z4126⟩⟩,⟨⟨(R u65 Z402 65),Z1360,Z2179,(R (R Z3104 u108 108) u122 122)⟩,⟨(R u70 Z670 70),Z1475,Z2420,(R u112 Z3293 112)⟩,⟨Z907,Z1585,(R Z2641 u123 123),Z4057⟩,⟨(R u71 Z1142 71),Z1828,Z2806,Z4151⟩⟩,⟨⟨(R Z468 u66 66),Z1384,Z2280,(R u121 Z3142 121)⟩,⟨(R u71 Z730 71),Z1510,(R u112 (R Z2484 u108 108) 112),Z3382⟩,⟨(R Z950 u67 67),Z1629,Z2675,Z4075⟩,⟨(R (R Z1213 u72 72) u120 120),Z1890,(R Z2854 u120 120),Z4167⟩⟩,⟨⟨(R Z525 u67 67),Z1406,(R u112 Z2357 112),Z3198⟩,⟨(R u65 Z824 65),Z1530,(R u121 Z2532 121),Z4016⟩,⟨Z1031,Z1720,Z2727,Z4095⟩,⟨(R u121 Z1260 121),(R u70 Z1949 70),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123),(R u121 Z1260 121)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R Z1319 u122 122),(R u112 Z2048 112),(R Z3073 u188 188)⟩,⟨Z619,Z1427,Z2401,Z3257⟩,⟨Z882,Z1570,(R Z2593 u122 122),Z4043⟩,⟨(R u70 Z1097 70),Z1783,Z2785,Z4130⟩⟩,⟨⟨(R Z417 u105 105),(R Z1372 u123 123),(R Z2196 u171 171),(R u57 Z3111 57)⟩,⟨(R u70 Z677 70),Z1479,Z2425,(R u112 Z3300 112)⟩,⟨Z926,(R Z1610 u160 160),(R Z2646 u123 123),Z4061⟩,⟨(R u71 Z1150 71),Z1837,Z2821,Z4155⟩⟩,⟨⟨Z503,Z1388,Z2317,(R u121 Z3149 121)⟩,⟨Z768,Z1514,Z2488,Z3488⟩,⟨Z981,Z1635,Z2682,Z4080⟩,⟨(R u57 Z1220 57),(R Z1901 u69 69),(R u57 Z2914 57),(R u57 Z1220 57)⟩⟩,⟨⟨Z554,Z1410,(R u106 Z2361 106),(R Z3206 u122 122)⟩,⟨(R u65 Z832 65),Z1534,(R Z2563 u178 178),Z4022⟩,⟨Z1037,(R u106 Z1727 106),Z2738,Z4099⟩,⟨(R Z1290 u154 154),(R u7 Z1978 7),(R u57 Z2951 57),(R Z1290 u154 154)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R Z1344 u155 155),(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u122 122),(R Z3077 u188 188)⟩,⟨(R Z628 u69 69),Z1456,(R u112 Z2411 112),(R Z3262 u123 123)⟩,⟨(R Z892 u66 66),Z1575,(R Z2618 u179 179),Z4047⟩,⟨(R u70 Z1103 70),(R Z1794 u67 67),Z2796,(R (R Z4136 u56 56) u120 120)⟩⟩,⟨⟨(R u106 Z451 106),Z1376,(R (R (R Z2220 u105 105) u108 108) u123 123),(R u57 Z3118 57)⟩,⟨(R u71 Z714 71),Z1485,(R u112 Z2464 112),(R u112 Z3309 112)⟩,⟨Z933,Z1617,Z2651,Z4065⟩,⟨(R u71 Z1156 71),Z1848,Z2843,Z4159⟩⟩,⟨⟨Z510,Z1392,Z2326,Z3173⟩,⟨Z777,Z1519,(R u121 Z2516 121),Z3746⟩,⟨Z992,Z1639,Z2689,Z4085⟩,⟨(R u57 Z1229 57),(R u6 Z1925 6),(R u57 Z2920 57),(R u57 Z1229 57)⟩⟩,⟨⟨Z564,Z1414,(R u112 (R u106 Z2366 106) 112),Z3211⟩,⟨Z840,Z1544,Z2568,(R (R Z4028 u56 56) u120 120)⟩,⟨Z1045,(R u106 Z1736 106),Z2747,Z4106⟩,⟨(R Z1294 u154 154),(R u71 Z1994 71),(R u57 Z3001 57),(R Z1294 u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z1303,(R u71 Z2003 71),(R u57 Z3012 57)⟩,⟨(R Z577 u108 108),Z1419,(R u106 Z2372 106),Z3239⟩,⟨(R Z868 u2 2),Z1562,Z2580,Z4033⟩,⟨(R Z1056 u69 69),Z1754,Z2752,Z4112⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1351,(R (R (R u106 Z2169 106) u108 108) u122 122),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨(R u70 Z664 70),Z1466,(R u112 Z2416 112),Z3271⟩,⟨Z898,Z1582,Z2633,Z4053⟩,⟨(R u7 Z1129 7),(R Z1823 u164 164),(R Z2803 u120 120),Z4148⟩⟩,⟨⟨(R u106 Z460 106),Z1381,Z2233,(R u121 Z3136 121)⟩,⟨(R u71 Z726 71),Z1496,(R u112 Z2477 112),Z3372⟩,⟨(R Z945 u67 67),Z1626,Z2662,Z4072⟩,⟨Z1194,Z1884,Z2849,(R (R Z4164 u56 56) u120 120)⟩⟩,⟨⟨(R Z521 u67 67),Z1403,Z2339,(R Z3184 u190 190)⟩,⟨(R u1 Z795 1),Z1526,(R u121 Z2528 121),Z3866⟩,⟨Z1001,(R u65 Z1682 65),(R Z2698 u120 120),Z4090⟩,⟨(R u121 Z1255 121),(R u70 Z1944 70),(R u121 Z2939 121),(R u121 Z1255 121)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z1312,Z2038,Z3052⟩,⟨Z610,Z1423,Z2394,Z3251⟩,⟨Z876,Z1566,(R Z2589 u122 122),Z4039⟩,⟨(R u70 Z1091 70),Z1777,Z2762,Z4127⟩⟩,⟨⟨(R u65 Z405 65),Z1365,(R Z2191 u171 171),Z3105⟩,⟨(R u70 Z673 70),Z1476,Z2421,Z3294⟩,⟨(R Z919 u3 3),Z1586,(R Z2642 u123 123),Z4058⟩,⟨(R u71 Z1144 71),Z1829,Z2817,Z4152⟩⟩,⟨⟨Z474,Z1385,Z2304,(R u121 Z3143 121)⟩,⟨(R u71 Z732 71),Z1511,(R u112 Z2485 112),Z3384⟩,⟨Z951,Z1632,Z2676,Z4076⟩,⟨(R (R Z1214 u72 72) u120 120),Z1892,(R Z2855 u120 120),(R (R Z1214 u72 72) u120 120)⟩⟩,⟨⟨(R Z526 u67 67),Z1407,(R u112 Z2358 112),Z3199⟩,⟨(R u65 Z826 65),Z1531,Z2537,Z4017⟩,⟨Z1032,(R u106 Z1721 106),Z2729,Z4096⟩,⟨(R u121 Z1261 121),(R u70 Z1950 70),(R u57 Z2947 57),(R u121 Z1261 121)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z1320 u122 122),(R (R Z2060 u72 72) u120 120),(R Z3074 u188 188)⟩,⟨Z622,Z1428,(R Z2404 u48 48),(R Z3258 u123 123)⟩,⟨Z884,Z1571,Z2594,(R (R Z4044 u56 56) u120 120)⟩,⟨(R u70 Z1099 70),Z1784,Z2786,Z4131⟩⟩,⟨⟨Z421,(R Z1373 u123 123),Z2214,(R u57 Z3112 57)⟩,⟨(R u70 Z679 70),Z1480,Z2427,(R u112 Z3302 112)⟩,⟨Z928,(R Z1612 u160 160),Z2647,Z4062⟩,⟨(R u71 Z1152 71),Z1841,Z2823,Z4156⟩⟩,⟨⟨Z504,Z1389,(R Z2323 u105 105),(R u121 Z3150 121)⟩,⟨Z771,Z1516,(R u57 Z2490 57),Z3498⟩,⟨Z985,Z1636,Z2683,Z4081⟩,⟨(R u57 Z1223 57),(R Z1902 u69 69),(R u57 Z2916 57),(R u57 Z1223 57)⟩⟩,⟨⟨Z555,Z1411,(R u106 Z2362 106),(R Z3207 u122 122)⟩,⟨(R u65 Z834 65),Z1535,(R Z2564 u178 178),Z4023⟩,⟨Z1039,(R u106 Z1730 106),Z2739,Z4100⟩,⟨(R Z1291 u154 154),(R u71 Z1988 71),(R u57 Z2953 57),(R Z1291 u154 154)⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R Z1345 u155 155),(R (R u106 (R Z2165 u105 105) 106) u108 108),(R Z3078 u188 188)⟩,⟨(R Z630 u69 69),Z1457,(R u112 Z2412 112),(R Z3263 u123 123)⟩,⟨(R Z894 u66 66),Z1576,Z2623,Z4048⟩,⟨Z1105,(R Z1795 u67 67),Z2797,Z4137⟩⟩,⟨⟨Z453,Z1377,(R (R Z2221 u108 108) u123 123),(R u57 Z3122 57)⟩,⟨(R u71 Z717 71),Z1486,(R u112 Z2465 112),(R Z3312 u120 120)⟩,⟨Z935,Z1619,Z2655,Z4067⟩,⟨Z1158,(R Z1849 u108 108),Z2844,Z4160⟩⟩,⟨⟨Z512,Z1393,(R Z2327 u105 105),(R Z3179 u190 190)⟩,⟨(R u112 Z778 112),Z1520,(R u121 Z2519 121),Z3757⟩,⟨Z993,(R u65 Z1670 65),Z2693,(R (R Z4086 u56 56) u120 120)⟩,⟨(R u121 Z1246 121),(R u70 Z1935 70),(R u57 Z2922 57),(R u121 Z1246 121)⟩⟩,⟨⟨Z565,Z1415,(R u112 (R u106 Z2367 106) 112),(R Z3232 u191 191)⟩,⟨Z845,Z1547,Z2570,Z4029⟩,⟨Z1048,(R Z1742 u66 66),Z2748,Z4107⟩,⟨(R Z1295 u154 154),(R u71 Z1997 71),(R u57 Z3002 57),(R Z1295 u154 154)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458785 ok2458785)
