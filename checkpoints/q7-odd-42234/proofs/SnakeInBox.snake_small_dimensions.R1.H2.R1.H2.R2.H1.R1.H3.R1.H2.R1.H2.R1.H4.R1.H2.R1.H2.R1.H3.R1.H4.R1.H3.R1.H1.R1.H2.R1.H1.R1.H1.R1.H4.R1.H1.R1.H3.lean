import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2223028 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3219847) (lf 155653) (lf 155653)) (node (lf 11476983971) (lf 11275395112) (lf 11476983971) (lf 11476983971)) (lf 4228309039) (lf 53332555767885)) (node (node (lf 9961593105864873607174) (lf 3227943) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128104447402149) (lf 119856968712216) (lf 128104447402149) (lf 128104447402149)) (lf 1630279) (lf 12986944728738332016672)) (node (node (lf 47832447000599) (lf 3440975) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819226795) (lf 123159530176596) (lf 12819226795) (lf 12819226795)) (lf 6241755211) (lf 57731139051561)) (node (node (lf 6241394717) (lf 3424627) (lf 6241394717) (lf 6241394717)) (lf 104465886920854) (lf 64327672045637) (lf 131407411994831))) (node (node (node (lf 873787397950718084) (lf 3178765) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517413499043) (lf 15033491552) (lf 99517413499043) (lf 99517413499043)) (lf 105015575691422) (lf 139103053717709)) (node (node (lf 1187977) (lf 3522863) (lf 1187977) (lf 1187977)) (node (lf 58827831861283) (lf 126455112319016) (lf 58827831861283) (lf 58827831861283)) (lf 118211393167559) (lf 6778806307)) (node (node (lf 6715326495144419672198) (lf 3539287) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 97318323159184) (lf 128657491050586) (lf 97318323159184) (lf 97318323159184)) (lf 5436465227) (lf 1117020815994978472)) (node (node (lf 2214846491) (lf 3441023) (lf 2214846491) (lf 2214846491)) (lf 101717107875993) (lf 1761367) (lf 1657385142991847472))) (node (node (node (lf 1237127) (lf 3195157) (lf 1237127) (lf 1237127)) (node (lf 56628540153895) (lf 12080783412) (lf 56628540153895) (lf 56628540153895)) (lf 6644359235) (lf 6510338127)) (node (node (lf 10403094675) (lf 3440955) (lf 10403094675) (lf 10403094675)) (node (lf 7315267629) (lf 102266795671606) (lf 7315267629) (lf 7315267629)) (lf 99135754527527676485877828) (lf 130307766132901)) (node (node (lf 84628054252200188107194376) (lf 3539297) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 93089501971846011145191444) (lf 16913350762) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 16040714439) (lf 7315742821)) (node (node (lf 14966579355) (lf 12080685108) (lf 14966579355) (lf 14966579355)) (lf 32439015923739) (lf 48934106603593) (lf 17181909176))) (node (node (node (lf 630829) (lf 3244315) (lf 630829) (lf 630829)) (node (lf 127005875364007) (lf 15302008932) (lf 127005875364007) (lf 127005875364007)) (lf 97926681079912863791333380) (lf 122610245099679)) (node (node (lf 99516339626131) (lf 3342661) (lf 99516339626131) (lf 99516339626131)) (node (lf 1433647) (lf 125356808634426) (lf 1433647) (lf 1433647)) (lf 1044949476249731208) (lf 131407277777063)) (node (node (lf 50029859659795) (lf 3391851) (lf 50029859659795) (lf 50029859659795)) (lf 31339772698647) (lf 1008921229187940496) (lf 1957999)) (node (node (lf 725166411895472272) (lf 15301910628) (lf 725166411895472272) (lf 725166411895472272)) (lf 11658617006051033448476) (lf 50033349713947) (lf 141304224653501)))) (node (node (node (node (lf 548883) (lf 3285391) (lf 548883) (lf 548883)) (node (lf 55528088969251) (lf 12214919222) (lf 55528088969251) (lf 55528088969251)) (lf 516127) (lf 123709890978005)) (node (node (lf 1302663) (lf 3375401) (lf 1302663) (lf 1302663)) (node (lf 128104984289445) (lf 128653061865496) (lf 128104984289445) (lf 128104984289445)) (lf 47834058006599) (lf 141302345490641)) (node (node (lf 47832447049751) (lf 3342675) (lf 47832447049751) (lf 47832447049751)) (node (lf 16040583343) (lf 16644735060) (lf 16040583343) (lf 16040583343)) (lf 7315529805) (lf 128108608659657)) (node (node (lf 85837127663781805736280084) (lf 3195253) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 31339772813337) (lf 102762974726248130400632900) (lf 131407344681134))) (node (node (node (lf 303109) (lf 3293453) (lf 303109) (lf 303109)) (node (lf 125905692598437) (lf 15436144742) (lf 125905692598437) (lf 125905692598437)) (lf 4228259873) (lf 9298167940976811344028)) (node (node (lf 1204243) (lf 3473717) (lf 1204243) (lf 1204243)) (node (lf 102815948431523) (lf 100067638165556) (lf 102815948431523) (lf 102815948431523)) (lf 127008023044291) (lf 7181459523)) (node (node (lf 1253401) (lf 3440987) (lf 1253401) (lf 1253401)) (node (lf 3557187603) (lf 126458870415456) (lf 3557187603) (lf 3557187603)) (lf 6375989319) (lf 59930565173291)) (node (node (lf 2080595991) (lf 57349) (lf 2080595991) (lf 2080595991)) (lf 136901614280873) (lf 12617996333166656897094) (lf 958515))) (node (node (node (lf 79790579942186610048679940) (lf 3211543) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88858040197222780681601030) (lf 12483436602) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 13624713411) (lf 52232909938719)) (node (node (lf 29138736029715) (lf 3277117) (lf 29138736029715) (lf 29138736029715)) (node (lf 90673421238059478307651620) (lf 119858981978166) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 99135754527527676485877768) (lf 129757943210148)) (node (node (lf 101715631349909) (lf 3457381) (lf 101715631349909) (lf 101715631349909)) (lf 93091568025196665124454420) (lf 53331750412361) (lf 59930565189677)) (node (node (lf 1318945) (lf 12483338298) (lf 1318945) (lf 1318945)) (lf 11584834534455803985946) (lf 48934106505241) (lf 2072811))) (node (node (node (lf 1679505) (lf 3522847) (lf 1679505) (lf 1679505)) (node (lf 8486322024707295297670) (lf 15704662122) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 117111747289283) (lf 1008928926440472734)) (node (node (lf 117108525703317) (lf 3342663) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449485359) (lf 16912957498) (lf 7449485359) (lf 7449485359)) (lf 58829979623499) (lf 127558852591782)) (node (node (lf 10404368998033204142098) (lf 3539307) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11437260579666835947542) (lf 5704933395) (lf 909415)) (node (node (lf 2617548835) (lf 15704563818) (lf 2617548835) (lf 2617548835)) (lf 139100905971885) (lf 12765561280206010400794) (lf 25636487262)))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 1335429) (lf 1335429)) (node (lf 55528894308389) (lf 13422878792) (lf 55528894308389) (lf 55528894308389)) (lf 4228341807) (lf 121510733455565)) (node (node (lf 1695903) (lf 3506473) (lf 1695903) (lf 1695903)) (node (lf 8560118009301034123428) (lf 100066832859176) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 56630151012419) (lf 1153045214564942032)) (node (node (lf 84023517546408279781031942) (lf 3473749) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3288719401) (lf 125358687682646) (lf 3288719401) (lf 3288719401)) (lf 13758980293) (lf 128108608430249)) (node (node (lf 10805813397) (lf 3252619) (lf 10805813397) (lf 10805813397)) (lf 3825639465) (lf 102762974726246480931749908) (lf 7449747505))) (node (node (node (lf 1351813) (lf 3244303) (lf 1351813) (lf 1351813)) (node (lf 8412490009117514285188) (lf 2031751) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1441185969645944864) (lf 1826911)) (node (node (lf 5570207763) (lf 3408183) (lf 5570207763) (lf 5570207763)) (node (lf 1053944579064430763) (lf 117659824472116) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 8486466154191170060422) (lf 59930162274341)) (node (node (lf 31338296188951) (lf 3318163) (lf 31338296188951) (lf 31338296188951)) (node (lf 3959840803) (lf 126459138850916) (lf 3959840803) (lf 3959840803)) (lf 14027448523) (lf 13355938164705535475786)) (node (node (lf 6375858207) (lf 1187845) (lf 6375858207) (lf 6375858207)) (lf 1116994424628740264) (lf 12617996332616565440534) (lf 1666395640378834994))) (node (node (node (lf 6198790635083801870468) (lf 3375385) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 100616656707747) (lf 14228267092) (lf 100616656707747) (lf 100616656707747)) (lf 46734143692867) (lf 6376054815)) (node (node (lf 29139004497941) (lf 3440961) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906218155) (lf 128655075131446) (lf 15906218155) (lf 15906218155)) (lf 110514274869385) (lf 1892455)) (node (node (lf 828746454143238280) (lf 3408231) (lf 828746454143238280) (lf 828746454143238280)) (lf 103915996881045) (lf 5436448841) (lf 139104127639781)) (node (node (lf 6509830175) (lf 14228168788) (lf 6509830175) (lf 6509830175)) (lf 1548349) (lf 53332287234073) (lf 1925307))) (node (node (node (lf 1417373) (lf 3391779) (lf 1417373) (lf 1417373)) (node (lf 57727112224777) (lf 2064529) (lf 57727112224777) (lf 57727112224777)) (lf 125907840344261) (lf 53332690051153)) (node (node (lf 7822122132367603810436) (lf 3457353) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7449468967) (lf 123158724870216) (lf 7449468967) (lf 7449468967)) (lf 12175328513094859710530) (lf 7047274597)) (node (node (lf 981871590655615122) (lf 3408241) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015777091751) (lf 6107586627) (lf 909359)) (node (node (lf 2886000675) (lf 2064517) (lf 2886000675) (lf 2886000675)) (lf 1135011022429913244) (lf 14967070875) (lf 210014103650366)))) (node (node (node (node (lf 1597575) (lf 3547567) (lf 1597575) (lf 1597575)) (node (lf 88255274414894044026257412) (lf 14362402902) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 105015911309471) (lf 139103322218709)) (node (node (lf 139273) (lf 3244331) (lf 139273) (lf 139273)) (node (lf 8560118009301034107016) (lf 117659019165736) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 98531217785703672605851654) (lf 1153045214430625952)) (node (node (lf 118209782161559) (lf 3408215) (lf 118209782161559) (lf 118209782161559)) (node (lf 401453) (lf 16913186902) (lf 401453) (lf 401453)) (lf 14832738501) (lf 136904835670185)) (node (node (lf 14832345237) (lf 3416479) (lf 14832345237) (lf 14832345237)) (lf 11511025036863824265240) (lf 14765695124) (lf 1657385143260479568))) (node (node (node (lf 188423) (lf 3391763) (lf 188423) (lf 188423)) (node (lf 30239321546787) (lf 10201735192) (lf 30239321546787) (lf 30239321546787)) (lf 4765294659) (lf 53332690034719)) (node (node (lf 3422773267) (lf 3522871) (lf 3422773267) (lf 3422773267)) (node (lf 3020251173) (lf 126455917625396) (lf 3020251173) (lf 3020251173)) (lf 57729259987013) (lf 107598678058756990325784612)) (node (node (lf 84628054144109948558278664) (lf 3440993) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 33538661834789) (lf 128658296356966) (lf 33538661834789) (lf 33538661834789)) (lf 13893198023) (lf 13355938164155175485482)) (node (node (lf 12819112095) (lf 10201636888) (lf 12819112095) (lf 12819112095)) (lf 34638710399003) (lf 14430027926) (lf 1675403389523623988))) (node (node (node (lf 368657) (lf 3490073) (lf 368657) (lf 368657)) (node (lf 127005875314855) (lf 14630920282) (lf 127005875314855) (lf 127005875314855)) (lf 46734412161093) (lf 123710025195679)) (node (node (lf 83417800140907063963435012) (lf 3547567) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12684992677) (lf 116560715481146) (lf 12684992677) (lf 12684992677)) (lf 936859236700815496) (lf 13208337187768711561254)) (node (node (lf 32437539397651) (lf 3539303) (lf 32437539397651) (lf 32437539397651)) (lf 103366241058964) (lf 123709085573321) (lf 139104127590573)) (node (node (lf 6509830169) (lf 14630821978) (lf 6509830169) (lf 6509830169)) (lf 33539064504365) (lf 52233044189259) (lf 17249050845))) (node (node (node (lf 253969) (lf 3309861) (lf 253969) (lf 253969)) (node (lf 89464347826474012186542088) (lf 102264782405656) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 8412634141899923931268) (lf 53332287299617)) (node (node (lf 30238247673875) (lf 3195211) (lf 30238247673875) (lf 30238247673875)) (node (lf 11879702695) (lf 16644636744) (lf 11879702695) (lf 11879702695)) (lf 1053962173398221003) (lf 7047274537)) (node (node (lf 1946378261) (lf 3506545) (lf 1946378261) (lf 1946378261)) (lf 104465954168998) (lf 48933972369429) (lf 7449960527)) (node (node (lf 6644129827) (lf 1187975) (lf 6644129827) (lf 6644129827)) (lf 4228341815) (lf 53332555817037) (lf 17249009888))))) (node (node (node (node (node (lf 286725) (lf 3227907) (lf 286725) (lf 286725)) (node (lf 93469629776035) (lf 12080021511) (lf 93469629776035) (lf 93469629776035)) (lf 4228309023) (lf 53332555767837)) (node (node (lf 1302673) (lf 3260711) (lf 1302673) (lf 1302673)) (node (lf 101716168335497) (lf 123155503644696) (lf 101716168335497) (lf 101716168335497)) (lf 43435608825923) (lf 12986944727638820388896)) (node (node (lf 30238650327059) (lf 3178833) (lf 30238650327059) (lf 30238650327059)) (node (lf 16040452267) (lf 125358553464916) (lf 16040452267) (lf 16040452267)) (lf 7315497035) (lf 7047028777)) (node (node (lf 4093878293) (lf 3473779) (lf 4093878293) (lf 4093878293)) (lf 1515577) (lf 51132995510293) (lf 131407411994799))) (node (node (node (lf 1089541) (lf 3195149) (lf 1089541) (lf 1089541)) (node (lf 125905692565667) (lf 15301640199) (lf 125905692565667) (lf 125905692565667)) (lf 4228358193) (lf 139103053717661)) (node (node (lf 1319057) (lf 3375413) (lf 1319057) (lf 1319057)) (node (lf 10994520702001000833058) (lf 128654135607336) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 127007486189767) (lf 7181492323)) (node (node (lf 7895918115861830975622) (lf 3178841) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3691421747) (lf 16644784218) (lf 3691421747) (lf 3691421747)) (lf 5436465223) (lf 1925227)) (node (node (lf 2214846487) (lf 3473791) (lf 2214846487) (lf 2214846487)) (lf 136901614297257) (lf 52232775720983) (lf 1657384043480219696))) (node (node (node (lf 1368199) (lf 3227925) (lf 1368199) (lf 1368199)) (node (lf 56628003266595) (lf 12214255633) (lf 56628003266595) (lf 56628003266595)) (lf 6644392003) (lf 6510338079)) (node (node (lf 10403111059) (lf 3506491) (lf 10403111059) (lf 10403111059)) (node (lf 4094009381) (lf 109963377180726) (lf 4094009381) (lf 4094009381)) (lf 99135164195684672269221896) (lf 128108474179749)) (node (node (lf 88520954929301) (lf 3375461) (lf 88520954929301) (lf 88520954929301)) (node (lf 93091568025198314593337380) (lf 2064632) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 16040845519) (lf 7315742797)) (node (node (lf 12819095703) (lf 12214255621) (lf 12819095703) (lf 12819095703)) (lf 94902964506261946789871642) (lf 48934106603545) (lf 16712007864))) (node (node (node (lf 9887797121271134814212) (lf 3277083) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 6715398561535624495238) (lf 15435874321) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 97926681115943859833552900) (lf 1008928926708973774)) (node (node (lf 117108525670547) (lf 3162439) (lf 117108525670547) (lf 117108525670547)) (node (lf 3288719403) (lf 126456320278586) (lf 3288719403) (lf 3288719403)) (lf 1663051) (lf 128108608413863)) (node (node (lf 50031738740763) (lf 3441003) (lf 50031738740763) (lf 50031738740763)) (lf 30239992635415) (lf 5839167571) (lf 7449960551)) (node (node (lf 1008894837821505680) (lf 15435874309) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 103916399665325) (lf 12765570287955625001034) (lf 141304224522429)))) (node (node (node (node (lf 548899) (lf 3293443) (lf 548899) (lf 548899)) (node (lf 55528894275619) (lf 12482723847) (lf 55528894275619) (lf 55528894275619)) (lf 34638576148527) (lf 123709890977997)) (node (node (lf 1433735) (lf 3408169) (lf 1433735) (lf 1433735)) (node (lf 128105521160357) (lf 16644243480) (lf 128105521160357) (lf 128105521160357)) (lf 56630151028807) (lf 141302345490593)) (node (node (lf 84022336846697872777953286) (lf 3375445) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8781505959783715651750) (lf 16913170516) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6241755205) (lf 128108608659625)) (node (node (lf 10805813403) (lf 3277173) (lf 10805813403) (lf 10805813403)) (lf 3825655849) (lf 102762089264516544363790356) (lf 131407076245678))) (node (node (node (lf 565253) (lf 3326221) (lf 565253) (lf 565253)) (node (lf 125906229469349) (lf 15704342535) (lf 125906229469349) (lf 125906229469349)) (lf 4094042145) (lf 9298167940976811278492)) (node (node (lf 1543675923) (lf 3506485) (lf 1543675923) (lf 1543675923)) (node (lf 129204227498147) (lf 102266661453876) (lf 129204227498147) (lf 129204227498147)) (lf 127008023109831) (lf 7181459491)) (node (node (lf 18143619768341) (lf 3490139) (lf 18143619768341) (lf 18143619768341)) (node (lf 3959873587) (lf 128657893703776) (lf 3959873587) (lf 3959873587)) (lf 7449731143) (lf 59930564976683)) (node (node (lf 6375596059) (lf 1105925) (lf 6375596059) (lf 6375596059)) (lf 136901614280857) (lf 12617996333166656897046) (lf 811091))) (node (node (node (lf 79791760533807327459983364) (lf 3227927) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 88859811084653856798556166) (lf 13422362641) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 13624729795) (lf 6376087631)) (node (node (lf 46730922074131) (lf 3350935) (lf 46730922074131) (lf 46730922074131)) (node (lf 11879686315) (lf 123157516910646) (lf 11879686315) (lf 11879686315)) (lf 99135754527527676485861384) (lf 127558718357668)) (node (node (lf 101715094446217) (lf 3506533) (lf 101715094446217) (lf 101715094446217)) (lf 93091568025198314593222676) (lf 5436465225) (lf 7315693645)) (node (node (lf 2214846493) (lf 13422362629) (lf 2214846493) (lf 2214846493)) (lf 11584825526706189451290) (lf 53332287332425) (lf 2072795))) (node (node (node (lf 1286277) (lf 3178785) (lf 1286277) (lf 1286277)) (node (lf 1384489) (lf 2031633) (lf 1384489) (lf 1384489)) (lf 125907840311491) (lf 1004422578034032798)) (node (node (lf 117110136316053) (lf 3375433) (lf 117110136316053) (lf 117110136316053)) (node (lf 3154468903) (lf 116561655005256) (lf 3154468903) (lf 3154468903)) (lf 58829979639883) (lf 1071984270166769830)) (node (node (lf 87421711769747) (lf 3309933) (lf 87421711769747) (lf 87421711769747)) (lf 11437233557518980268054) (lf 6107619411) (lf 7449927759)) (node (node (lf 2885984291) (lf 2031621) (lf 2885984291) (lf 2885984291)) (lf 139100905971869) (lf 12765570287405265141786) (lf 25636487230)))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (node (lf 55528894341157) (lf 14227767303) (lf 55528894341157) (lf 55528894341157)) (lf 4228341791) (lf 139103053766869)) (node (node (lf 1695919) (lf 3522857) (lf 1695919) (lf 1695919)) (node (lf 8560081976655523119240) (lf 102265856147496) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 56630687883331) (lf 1013431976714698912)) (node (node (lf 118207768879251) (lf 3490133) (lf 118207768879251) (lf 118207768879251)) (node (lf 401455) (lf 126458199326806) (lf 401455) (lf 401455)) (lf 14027432133) (lf 136904835899593)) (node (node (lf 12684894365) (lf 3449251) (lf 12684894365) (lf 12684894365)) (lf 3825639449) (lf 102762974726248130400518164) (lf 7315726385))) (node (node (node (lf 1613957) (lf 3260687) (lf 1613957) (lf 1613957)) (node (lf 8412526040113556504708) (lf 2064391) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1441185969377509408) (lf 53332690034775)) (node (node (lf 1812127763) (lf 3424567) (lf 1812127763) (lf 1812127763)) (node (lf 1053944578930204834) (lf 119858847760436) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 8486466157489704943750) (lf 107598678076773038304280644)) (node (node (lf 48930482233367) (lf 3342687) (lf 48930482233367) (lf 48930482233367)) (node (lf 3959840787) (lf 128658162139236) (lf 3959840787) (lf 3959840787)) (lf 14027448519) (lf 13355938164705535475754)) (node (node (lf 86441664369572614550798358) (lf 1089553) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1116994424628641944) (lf 122609976533143) (lf 7852564565))) (node (node (node (lf 7379382255801213173892) (lf 3408153) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127004935774371) (lf 14362001425) (lf 127004935774371) (lf 127004935774371)) (lf 55530236715075) (lf 105784551419033653416149022)) (node (node (lf 46731190542357) (lf 3473729) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879686309) (lf 16644489270) (lf 11879686309) (lf 11879686309)) (lf 128106595147913) (lf 61029808136231)) (node (node (lf 828750302635278472) (lf 3424615) (lf 828750302635278472) (lf 828750302635278472)) (lf 103366442524836) (lf 6510223437) (lf 130307900350669)) (node (node (lf 2214830105) (lf 14362001413) (lf 2214830105) (lf 2214830105)) (lf 4094124085) (lf 12691792317210438565912) (lf 1794235))) (node (node (node (lf 1679517) (lf 3178789) (lf 1679517) (lf 1679517)) (node (lf 89462576903014139050622984) (lf 92369177608216) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 125908377215173) (lf 53332690051105)) (node (node (lf 7822230220957683957892) (lf 3490121) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7449600047) (lf 125357748158536) (lf 7449600047) (lf 7449600047)) (lf 129206375243971) (lf 57731273498697)) (node (node (lf 981886983952629915) (lf 3441009) (lf 981886983952629915) (lf 981886983952629915)) (lf 105015777091735) (lf 6107586579) (lf 7449960551)) (node (node (lf 3422871587) (lf 139271) (lf 3422871587) (lf 3422871587)) (lf 1135011022429847708) (lf 999920078253801626) (lf 210014103650366)))) (node (node (node (node (lf 1335443) (lf 3383707) (lf 1335443) (lf 1335443)) (node (lf 95119098552483) (lf 14630469639) (lf 95119098552483) (lf 95119098552483)) (lf 105015844192430) (lf 123709890928797)) (node (node (lf 270353) (lf 3260715) (lf 270353) (lf 270353)) (node (lf 1400875) (lf 119858042454056) (lf 1400875) (lf 1400875)) (lf 98531217821735768159698950) (lf 6913040483)) (node (node (lf 118208171532435) (lf 3424599) (lf 118208171532435) (lf 118208171532435)) (node (lf 401449) (lf 123159932829786) (lf 401449) (lf 401449)) (lf 15906480325) (lf 1117020816129425608)) (node (node (lf 14832607389) (lf 3359103) (lf 14832607389) (lf 14832607389)) (lf 101717107974313) (lf 14295793812) (lf 1657385143260479536))) (node (node (node (lf 319495) (lf 3424531) (lf 319495) (lf 319495)) (node (lf 56627600613411) (lf 11274616849) (lf 56627600613411) (lf 56627600613411)) (lf 5033730115) (lf 53332690001999)) (node (node (lf 5570256915) (lf 3178809) (lf 5570256915) (lf 5570256915)) (node (lf 7315234859) (lf 128654940913716) (lf 7315234859) (lf 7315234859)) (lf 40136939708425) (lf 107598678076771388835266596)) (node (node (lf 84628054252200188107210772) (lf 3473761) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 29140480991253) (lf 16644882534) (lf 29140480991253) (lf 29140480991253)) (lf 14966972619) (lf 16040960235)) (node (node (lf 14966595743) (lf 11274616837) (lf 14966595743) (lf 14966595743)) (lf 33539064487979) (lf 122060220711062) (lf 141303956185273))) (node (node (node (lf 630801) (lf 3522841) (lf 630801) (lf 630801)) (node (lf 100617059360931) (lf 15033171985) (lf 100617059360931) (lf 100617059360931)) (lf 55531042054213) (lf 123710025162959)) (node (node (lf 83418980732527781374738436) (lf 3391811) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15906218149) (lf 117660227125306) (lf 15906218149) (lf 15906218149)) (lf 8560226109437932765320) (lf 13208364209916567142438)) (node (node (lf 50029725442067) (lf 3178857) (lf 50029725442067) (lf 50029725442067)) (lf 846777897163456660) (lf 123709085556937) (lf 1135037413930598604)) (node (node (lf 87046200935750735069642768) (lf 15033171973) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 33539064504349) (lf 52233044189211) (lf 17249050813))) (node (node (node (lf 385041) (lf 3326245) (lf 385041) (lf 385041)) (node (lf 89464347826477860678582280) (lf 109961363914776) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 8412670170696942895236) (lf 12986944728738600517712)) (node (node (lf 47830433718291) (lf 3244363) (lf 47830433718291) (lf 47830433718291)) (node (lf 12819243183) (lf 16913072200) (lf 12819243183) (lf 12819243183)) (lf 1679437) (lf 57731273269289)) (node (node (lf 4093878299) (lf 3539313) (lf 4093878299) (lf 4093878299)) (lf 104465954168982) (lf 51132995625029) (lf 7449960495)) (node (node (lf 87650737709102135901454371) (lf 10200743943) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 4228341807) (lf 53332555816989) (lf 3162371))))) (node (node (node (node (node (lf 548869) (lf 3252619) (lf 548869) (lf 548869)) (node (lf 1351717) (lf 12080701492) (lf 1351717) (lf 1351717)) (lf 516151) (lf 12839366271999406604316)) (node (node (lf 1433745) (lf 3309863) (lf 1433745) (lf 1433745)) (node (lf 128105521160359) (lf 125354526933016) (lf 128105521160359) (lf 128105521160359)) (lf 47833655337027) (lf 141302345490653)) (node (node (lf 47830836371475) (lf 3211601) (lf 47830836371475) (lf 47830836371475)) (node (lf 12819226791) (lf 126458065109076) (lf 12819226791) (lf 12819226791)) (lf 5436448837) (lf 13282128667113555558440)) (node (node (lf 6241361941) (lf 3506547) (lf 6241361941) (lf 6241361941)) (lf 3825655861) (lf 64327672045589) (lf 131407344877774))) (node (node (node (lf 73733) (lf 3244301) (lf 73733) (lf 73733)) (node (lf 125906229436579) (lf 15301927012) (lf 125906229436579) (lf 125906229436579)) (lf 4228358177) (lf 9298167940976811344076)) (node (node (lf 1450129) (lf 3391797) (lf 1450129) (lf 1450129)) (node (lf 10994736874783114616866) (lf 16644374568) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 127008023060679) (lf 6913024067)) (node (node (lf 7896026205551489900678) (lf 3359067) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3959857203) (lf 16913219674) (lf 3959857203) (lf 3959857203)) (lf 6376005711) (lf 61030211084363)) (node (node (lf 4228128799) (lf 3506559) (lf 4228128799) (lf 4228128799)) (lf 136901614297241) (lf 52232641470535) (lf 958563))) (node (node (node (lf 1630343) (lf 3277077) (lf 1630343) (lf 1630343)) (node (lf 56628540137507) (lf 12215001142) (lf 56628540137507) (lf 56628540137507)) (lf 97322144410151951708749891) (lf 52232909938767)) (node (node (lf 84672462880915) (lf 3522875) (lf 84672462880915) (lf 84672462880915)) (node (lf 7315234853) (lf 116560447045686) (lf 7315234853) (lf 7315234853)) (lf 99135754491495030974873608) (lf 130307497435301)) (node (node (lf 101715094462613) (lf 3391845) (lf 101715094462613) (lf 101715094462613)) (lf 93091568025198314593337364) (lf 8781650092566125297862) (lf 7315742765)) (node (node (lf 14966579351) (lf 12214902838) (lf 14966579351) (lf 14966579351)) (lf 11584834534455804051498) (lf 53332287348809) (lf 140754200363192))) (node (node (node (lf 1286289) (lf 3490077) (lf 1286289) (lf 1286289)) (node (lf 8486285992611741450374) (lf 15436226662) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 117111478853827) (lf 1008928926708973726)) (node (node (lf 117110136283283) (lf 3211591) (lf 117110136283283) (lf 117110136283283)) (node (lf 3288719399) (lf 128655343566906) (lf 3288719399) (lf 3288719399)) (lf 43435877294147) (lf 130857454854342)) (node (node (lf 50031738707987) (lf 3457387) (lf 50031738707987) (lf 50031738707987)) (lf 34638307581975) (lf 6107603027) (lf 909419)) (node (node (lf 1008894837821472912) (lf 15436128358) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 103916399665309) (lf 12765570287955625000986) (lf 1153060608667254972)))) (node (node (node (node (lf 9518817198302440767492) (lf 3326211) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29140078370853) (lf 12483354682) (lf 29140078370853) (lf 29140078370853)) (lf 34638576148511) (lf 139103322218715)) (node (node (lf 1695879) (lf 3424553) (lf 1695879) (lf 1695879)) (node (lf 128104447385737) (lf 16912678936) (lf 128104447385737) (lf 128104447385737)) (lf 56630687899719) (lf 141302345474257)) (node (node (lf 84023517438318590189256710) (lf 3391829) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1450033) (lf 119861129461846) (lf 1450033) (lf 1450033)) (lf 7315497029) (lf 136904835915977)) (node (node (lf 10537361557) (lf 3309941) (lf 10537361557) (lf 10537361557)) (lf 3825655833) (lf 102762974726248130400632852) (lf 7449976913))) (node (node (node (lf 1122437) (lf 3162383) (lf 1122437) (lf 1122437)) (node (lf 125906229502117) (lf 15704580202) (lf 125906229502117) (lf 125906229502117)) (lf 1441185969646010416) (lf 9298154428528259072156)) (node (node (lf 1812111379) (lf 3522869) (lf 1812111379) (lf 1812111379)) (node (lf 102816082649251) (lf 109963242962996) (lf 102816082649251) (lf 102816082649251)) (lf 7896134315035445444742) (lf 1876069)) (node (node (lf 31337759301653) (lf 3178845) (lf 31337759301653) (lf 31337759301653)) (node (lf 3691405347) (lf 16644833376) (lf 3691405347) (lf 3691405347)) (lf 7449862223) (lf 61030076801067)) (node (node (lf 4228112407) (lf 1089543) (lf 4228112407) (lf 4228112407)) (lf 136901614182553) (lf 12617969311018801217558) (lf 811059))) (node (node (node (lf 79791760605864921497911300) (lf 3277079) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 88859811120685952352403462) (lf 13422960712) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 111063963566275) (lf 6376087583)) (node (node (lf 46731190509587) (lf 3375425) (lf 46731190509587) (lf 46731190509587)) (node (lf 11611234469) (lf 125356540198966) (lf 11611234469) (lf 11611234469)) (lf 114912455614661) (lf 129757741613220)) (node (node (lf 720660063086346376) (lf 3539301) (lf 720660063086346376) (lf 720660063086346376)) (lf 103916265447589) (lf 6510223439) (lf 7315693613)) (node (node (lf 2214846489) (lf 13422862408) (lf 2214846489) (lf 2214846489)) (lf 11584834533905444192282) (lf 53332287332377) (lf 2072763))) (node (node (node (lf 1417349) (lf 3211553) (lf 1417349) (lf 1417349)) (node (lf 26940786663461) (lf 2031761) (lf 26940786663461) (lf 26940786663461)) (lf 125908377182403) (lf 1843297)) (node (node (lf 117110136348821) (lf 3408201) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449468971) (lf 117661166649416) (lf 7449468971) (lf 7449468971)) (lf 58829979607107) (lf 130857387475110)) (node (node (lf 120407194820755) (lf 3285391) (lf 120407194820755) (lf 120407194820755)) (lf 11437260579666835849238) (lf 5839151171) (lf 7449927727)) (node (node (lf 3422855203) (lf 2031749) (lf 3422855203) (lf 3422855203)) (lf 851282596235411612) (lf 14967087323) (lf 25636356158)))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 1204359) (lf 1204359)) (node (lf 88253503491431971867082756) (lf 14228185172) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4228309023) (lf 121510733455517)) (node (node (lf 927837191354318982) (lf 3162411) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560118005452542083208) (lf 109962437656616) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 56630687948871) (lf 1153045214564941984)) (node (node (lf 100615985504407) (lf 3539285) (lf 100615985504407) (lf 100615985504407)) (node (lf 3288703017) (lf 128657222615126) (lf 3288703017) (lf 3288703017)) (lf 14832771277) (lf 136904835899561)) (node (node (lf 14832378013) (lf 3187075) (lf 14832378013) (lf 14832378013)) (lf 31339638497305) (lf 121510330671253) (lf 7315529777))) (node (node (node (lf 1105927) (lf 3293455) (lf 1105927) (lf 1105927)) (node (lf 1368103) (lf 2064519) (lf 1368103) (lf 1368103)) (lf 1441184869865881632) (lf 53332690034767)) (node (node (lf 3422740499) (lf 3473719) (lf 3422740499) (lf 3422740499)) (node (lf 1417261) (lf 123157382692916) (lf 1417261) (lf 1417261)) (lf 1646665) (lf 107598678076773038304280612)) (node (node (lf 48932092846103) (lf 3375457) (lf 48932092846103) (lf 48932092846103)) (node (lf 1482805) (lf 16644866148) (lf 1482805) (lf 1482805)) (lf 14966989007) (lf 13355938164705535279146)) (node (node (lf 10805829787) (lf 1187973) (lf 10805829787) (lf 10805829787)) (lf 1116994424494424216) (lf 14899929286) (lf 7852564533))) (node (node (node (lf 7379454313395251101828) (lf 3424537) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 100617059377319) (lf 14362484822) (lf 100617059377319) (lf 100617059377319)) (lf 46734412128323) (lf 123710025195735)) (node (node (lf 46732801155093) (lf 3506497) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685025453) (lf 16912924726) (lf 12685025453) (lf 12685025453)) (lf 128107132035269) (lf 13208364209916567371846)) (node (node (lf 828750302635262088) (lf 3457383) (lf 828750302635262088) (lf 828750302635262088)) (lf 103366442524820) (lf 6510223433) (lf 130307900350637)) (node (node (lf 53328528777241) (lf 14362386518) (lf 53328528777241) (lf 53328528777241)) (lf 4094124077) (lf 12691760790363645214744) (lf 138554170359994))) (node (node (node (lf 1679533) (lf 3195173) (lf 1679533) (lf 1679533)) (node (lf 89464347826477860678582308) (lf 98966247473176) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 125908377247941) (lf 53332555800657)) (node (node (lf 1237015) (lf 3539273) (lf 1237015) (lf 1237015)) (node (lf 91277957943850287122169894) (lf 126457259802696) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 981897982156300482) (lf 57731273498665)) (node (node (lf 1286173) (lf 3457393) (lf 1286173) (lf 1286173)) (lf 101717107859607) (lf 102157552558725185994768402) (lf 61030076833871)) (node (node (lf 6644097059) (lf 1187847) (lf 6644097059) (lf 6644097059)) (lf 1135011022027194524) (lf 1810525) (lf 141304224751841)))) (node (node (node (node (lf 1597587) (lf 3211529) (lf 1597587) (lf 1597587)) (node (lf 99517145063587) (lf 14630838362) (lf 99517145063587) (lf 99517145063587)) (lf 105015844192414) (lf 139103322218701)) (node (node (lf 401425) (lf 3457325) (lf 401425) (lf 401425)) (node (lf 58827831877675) (lf 123156577386536) (lf 58827831877675) (lf 58827831877675)) (lf 118210990497987) (lf 7181475939)) (node (node (lf 118209782145171) (lf 3473751) (lf 118209782145171) (lf 118209782145171)) (node (lf 97318457409680) (lf 125358956118106) (lf 97318457409680) (lf 97318457409680)) (lf 15906611405) (lf 1049465172316979368)) (node (node (lf 8117414157133615939732) (lf 3383707) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 101717107974297) (lf 120960574849172) (lf 13577299093589848621104))) (node (node (node (lf 581639) (lf 3522835) (lf 581639) (lf 581639)) (node (lf 30239724216359) (lf 11275477032) (lf 30239724216359) (lf 30239724216359)) (lf 5033746499) (lf 6510338135)) (node (node (lf 82814444134824463330082835) (lf 3359035) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3288703013) (lf 16644472884) (lf 3288703013) (lf 3288703013)) (lf 44535120453641) (lf 107598678076773038304034852)) (node (node (lf 84628054252196339615170568) (lf 3490145) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 33538930286613) (lf 16913317990) (lf 33538930286613) (lf 33538930286613)) (lf 16040714443) (lf 1071986469458493610)) (node (node (lf 10671579287) (lf 11275378728) (lf 10671579287) (lf 10671579287)) (lf 33539064487963) (lf 122060220711062) (lf 17181909224))) (node (node (node (lf 237573) (lf 3162395) (lf 237573) (lf 237573)) (node (lf 127005338427555) (lf 15033573472) (lf 127005338427555) (lf 127005338427555)) (lf 55531042086981) (lf 123710025162911)) (node (node (lf 99516071190675) (lf 3178821) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906349229) (lf 119859250413626) (lf 15906349229) (lf 15906349229)) (lf 1044945627757707400) (lf 13208364209366475784230)) (node (node (lf 50031738724379) (lf 3211625) (lf 50031738724379) (lf 50031738724379)) (lf 1499191) (lf 941365585509941392) (lf 1135037413930598572)) (node (node (lf 123705863954589) (lf 15033475168) (lf 123705863954589) (lf 123705863954589)) (lf 4094074925) (lf 51133398212635) (lf 16980484317))) (node (node (node (lf 647185) (lf 3162407) (lf 647185) (lf 647185)) (node (lf 89464347826477860678565896) (lf 116558433779736) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 8412670172895966150788) (lf 12986944728738600517664)) (node (node (lf 30238650343447) (lf 3342667) (lf 30238650343447) (lf 30238650343447)) (node (lf 16040468655) (lf 117661971955796) (lf 16040468655) (lf 16040468655)) (lf 5436448843) (lf 7047258185)) (node (node (lf 2214830101) (lf 3359091) (lf 2214830101) (lf 2214830101)) (lf 101167352037526) (lf 51132995624981) (lf 7449927759)) (node (node (lf 11208532131) (lf 10201653272) (lf 11208532131) (lf 11208532131)) (lf 4228341791) (lf 51133398294605) (lf 3187075))))) (node (node (node (node (node (lf 286739) (lf 3260675) (lf 286739) (lf 286739)) (node (lf 29139809902627) (lf 12214255623) (lf 29139809902627) (lf 29139809902627)) (lf 516143) (lf 12839352759550854397980)) (node (node (lf 1695889) (lf 3326247) (lf 1695889) (lf 1695889)) (node (lf 128104447402121) (lf 126454038577176) (lf 128104447402121) (lf 128104447402121)) (lf 56629748359235) (lf 123710025212065)) (node (node (lf 47832446984211) (lf 3342673) (lf 47832446984211) (lf 47832446984211)) (node (lf 16040452263) (lf 128657088397396) (lf 16040452263) (lf 16040452263)) (lf 6241787981) (lf 136904835916005)) (node (node (lf 6241624093) (lf 3539315) (lf 6241624093) (lf 6241624093)) (lf 31339772813353) (lf 64327135043605) (lf 131407344877742))) (node (node (node (lf 172037) (lf 3260685) (lf 172037) (lf 172037)) (node (lf 99517413531813) (lf 15435874311) (lf 99517413531813) (lf 99517413531813)) (lf 4228325425) (lf 8265136760400524181660)) (node (node (lf 1712273) (lf 3424565) (lf 1712273) (lf 1712273)) (node (lf 96218878664867) (lf 16912810024) (lf 96218878664867) (lf 96218878664867)) (lf 118211393151171) (lf 6913024035)) (node (node (lf 7896026205551422750854) (lf 3391835) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3557187619) (lf 125359358771296) (lf 3557187619) (lf 3557187619)) (lf 5302214727) (lf 61030211084331)) (node (node (lf 6375612447) (lf 3539327) (lf 6375612447) (lf 6375612447)) (lf 101716973658265) (lf 52232641372183) (lf 958547))) (node (node (node (lf 40134926082057) (lf 3162391) (lf 40134926082057) (lf 40134926082057)) (node (lf 56628540203047) (lf 12482723857) (lf 56628540203047) (lf 56628540203047)) (lf 13356277955) (lf 6376087639)) (node (node (lf 1220629) (lf 3178813) (lf 1220629) (lf 1220629)) (node (lf 7315365933) (lf 117659958689846) (lf 7315365933) (lf 7315365933)) (lf 99135754527523827993837576) (lf 129757943210180)) (node (node (lf 101715631349911) (lf 3424613) (lf 101715631349911) (lf 101715631349911)) (lf 93091568007182266614972436) (lf 1712209) (lf 59930565189709)) (node (node (lf 14966841503) (lf 12482723845) (lf 14966841503) (lf 14966841503)) (lf 11584834534455804051482) (lf 53332287348761) (lf 140754200363192))) (node (node (node (lf 1417361) (lf 3490079) (lf 1417361) (lf 1417361)) (node (lf 8486322021408760414342) (lf 15704342545) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 125907571876035) (lf 1008928926708908190)) (node (node (lf 99516339658901) (lf 3227975) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228259887) (lf 16644522042) (lf 4228259887) (lf 4228259887)) (lf 50033081294923) (lf 130857454854310)) (node (node (lf 10404224882845128286226) (lf 3506539) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11437260579666835947558) (lf 5704933443) (lf 7449960495)) (node (node (lf 1335331) (lf 15704342533) (lf 1335331) (lf 1335331)) (lf 139100906021045) (lf 12765570287955624935450) (lf 7449862207)))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 1204357) (lf 1204357)) (node (lf 55528357437477) (lf 13422362631) (lf 55528357437477) (lf 55528357437477)) (lf 4228341815) (lf 123709890977949)) (node (node (lf 1433759) (lf 3457321) (lf 1433759) (lf 1433759)) (node (lf 6789194545579406164104) (lf 98967321215016) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 47834057990211) (lf 141302345474209)) (node (node (lf 84023517546404981246148614) (lf 3424597) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3288719401) (lf 123159664394326) (lf 3288719401) (lf 3288719401)) (lf 100344827939109294114947140) (lf 136904835915945)) (node (node (lf 12684861595) (lf 3342709) (lf 12684861595) (lf 12684861595)) (lf 31339772715033) (lf 102762974708232082422267924) (lf 7449944113))) (node (node (node (lf 1220741) (lf 3211535) (lf 1220741) (lf 1220741)) (node (lf 6641602578041397330052) (lf 2031623) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1441185969646010400) (lf 9298167940976408625308)) (node (node (lf 3422724115) (lf 3359031) (lf 3422724115) (lf 3422724115)) (node (lf 129204361715875) (lf 116560312827956) (lf 129204361715875) (lf 129204361715875)) (lf 8486430125394151096454) (lf 59930162520101)) (node (node (lf 48929945346069) (lf 3342685) (lf 48929945346069) (lf 48929945346069)) (node (lf 3691405331) (lf 16913268832) (lf 3691405331) (lf 3691405331)) (lf 100949364644900102929465414) (lf 58830516477995)) (node (node (lf 6375596055) (lf 139269) (lf 6375596055) (lf 6375596055)) (lf 833265998702641304) (lf 12617996333166656798742) (lf 679987))) (node (node (node (lf 110512261243017) (lf 3326231) (lf 110512261243017) (lf 110512261243017)) (node (lf 96218610196643) (lf 14227767313) (lf 96218610196643) (lf 96218610196643)) (lf 1613893) (lf 6376054863)) (node (node (lf 46732801122323) (lf 3408193) (lf 46732801122323) (lf 46732801122323)) (node (lf 12684992683) (lf 126456051843126) (lf 12684992683) (lf 12684992683)) (lf 128106595147973) (lf 1062977070777794724)) (node (node (lf 828750302635278484) (lf 3359079) (lf 828750302635278484) (lf 828750302635278484)) (lf 101716973625493) (lf 53331750395977) (lf 13429720636300764741676)) (node (node (lf 53328528793625) (lf 14227767301) (lf 53328528793625) (lf 53328528793625)) (lf 855787295844155546) (lf 48933972287513) (lf 1925339))) (node (node (node (lf 1679493) (lf 3277089) (lf 1679493) (lf 1679493)) (node (lf 31338833174565) (lf 2064401) (lf 31338833174565) (lf 31338833174565)) (lf 117111747322053) (lf 53332690051161)) (node (node (lf 6641530511650192507012) (lf 3424585) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4228243495) (lf 119860189937736) (lf 4228243495) (lf 4228243495)) (lf 12175256455500821782594) (lf 1908841)) (node (node (lf 837756402579759250) (lf 3375473) (lf 837756402579759250) (lf 837756402579759250)) (lf 11437260579116744491030) (lf 5839151123) (lf 909391)) (node (node (lf 6644080675) (lf 2064389) (lf 6644080675) (lf 6644080675)) (lf 1135011022429913260) (lf 14967070923) (lf 210014103650366)))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 1335431) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 14362001415) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 105015911309487) (lf 123709890928845)) (node (node (lf 1187857) (lf 3195179) (lf 1187857) (lf 1187857)) (node (lf 8560118009301034123400) (lf 116559507521576) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 98530627489893313900199942) (lf 1153045214564843680)) (node (node (lf 118208171548823) (lf 3359063) (lf 118208171548823) (lf 118208171548823)) (node (lf 3288703017) (lf 16644751446) (lf 3288703017) (lf 3288703017)) (lf 15906513101) (lf 128108474212521)) (node (node (lf 12684861589) (lf 3219847) (lf 12684861589) (lf 12684861589)) (lf 3825541145) (lf 14765695172) (lf 7047094321))) (node (node (node (lf 73735) (lf 3326223) (lf 73735) (lf 73735)) (node (lf 25841275035683) (lf 10200743953) (lf 25841275035683) (lf 25841275035683)) (lf 1597507) (lf 6510338139)) (node (node (lf 5570224147) (lf 3506487) (lf 5570224147) (lf 5570224147)) (node (lf 3288703019) (lf 125356405981236) (lf 3288703019) (lf 3288703019)) (lf 44535120453701) (lf 107598382910851810972958756)) (node (node (lf 48930482233353) (lf 3408225) (lf 48930482233353) (lf 48930482233353)) (node (lf 31339638579237) (lf 16913301604) (lf 31339638579237) (lf 31339638579237)) (lf 16040730831) (lf 13355929156955920744490)) (node (node (lf 10805829783) (lf 10200743941) (lf 10805829783) (lf 10805829783)) (lf 1531963) (lf 14899929238) (lf 7852433461))) (node (node (node (lf 237585) (lf 3473689) (lf 237585) (lf 237585)) (node (lf 127005338443943) (lf 14630469649) (lf 127005338443943) (lf 127005338443943)) (lf 55531042021443) (lf 123710025195727)) (node (node (lf 46732801187861) (lf 3522881) (lf 46732801187861) (lf 46732801187861)) (node (lf 15906250925) (lf 109963645616186) (lf 15906250925) (lf 15906250925)) (lf 128106595131529) (lf 13208364209916567371814)) (node (node (lf 50029859676187) (lf 3506535) (lf 50029859676187) (lf 50029859676187)) (lf 101167217803412) (lf 101553310987325458780586000) (lf 139104127590605)) (node (node (lf 6509830173) (lf 14630469637) (lf 6509830173) (lf 6509830173)) (lf 4094124061) (lf 1794139) (lf 17249050861))) (node (node (node (lf 918828892453732484) (lf 3227941) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 89464347790445215167578120) (lf 100065759117336) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 7822338331541218279556) (lf 53332555800609)) (node (node (lf 17044108140563) (lf 3162443) (lf 17044108140563) (lf 17044108140563)) (node (lf 11879702699) (lf 128656283091016) (lf 11879702699) (lf 11879702699)) (lf 1053955576194228418) (lf 7047274569)) (node (node (lf 2214830107) (lf 3482023) (lf 2214830107) (lf 2214830107)) (lf 105015642742935) (lf 1744981) (lf 61030076833839)) (node (node (lf 3422904355) (lf 1105937) (lf 3422904355) (lf 3422904355)) (lf 1564735) (lf 53332555817045) (lf 17249042656)))) (node (node (node (node (lf 1597603) (lf 3227913) (lf 1597603) (lf 1597603)) (node (lf 125905424130211) (lf 15033171975) (lf 125905424130211) (lf 125905424130211)) (lf 105015844126878) (lf 139103322218653)) (node (node (lf 663569) (lf 3457327) (lf 663569) (lf 663569)) (node (lf 58827831894059) (lf 125355600674856) (lf 58827831894059) (lf 58827831894059)) (lf 127007083520195) (lf 6778806339)) (node (node (lf 118209782210711) (lf 3490135) (lf 118209782210711) (lf 118209782210711)) (node (lf 97318457376912) (lf 126458467762266) (lf 97318457376912) (lf 97318457376912)) (lf 1695823) (lf 1117020816129196200)) (node (node (lf 1302559) (lf 3408255) (lf 1302559) (lf 1302559)) (lf 136901614297269) (lf 120960574849172) (lf 1657385143260282928))) (node (node (node (lf 1122439) (lf 3178773) (lf 1122439) (lf 1122439)) (node (lf 56628003282983) (lf 12080021521) (lf 56628003282983) (lf 56628003282983)) (lf 5570617411) (lf 53332690001951)) (node (node (lf 10134659219) (lf 3391803) (lf 10134659219) (lf 10134659219)) (node (lf 4094042157) (lf 16912908340) (lf 4094042157) (lf 4094042157)) (lf 48933703852041) (lf 130307766132933)) (node (node (lf 84628054252200188107210760) (lf 3514795) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 33538661720085) (lf 16644915306) (lf 33538661720085) (lf 33538661720085)) (lf 14966972615) (lf 1941613)) (node (node (lf 12819095707) (lf 12080021509) (lf 12819095707) (lf 12819095707)) (lf 33539064422427) (lf 53332287348821) (lf 140754200363192))) (node (node (node (lf 368645) (lf 3195163) (lf 368645) (lf 368645)) (node (lf 127005875298467) (lf 15301640209) (lf 127005875298467) (lf 127005875298467)) (lf 97926090784102505085681668) (lf 122610245099727)) (node (node (lf 117108257235091) (lf 3227973) (lf 117108257235091) (lf 117108257235091)) (node (lf 8707709976289488486564) (lf 123157785346106) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1044949476249747592) (lf 131407277777095)) (node (node (lf 32437673615379) (lf 3359083) (lf 32437673615379) (lf 32437673615379)) (lf 31339772796951) (lf 1008921229322190992) (lf 1135037413930401964)) (node (node (lf 123705863938201) (lf 15301640197) (lf 123705863938201) (lf 123705863938201)) (lf 4094074909) (lf 52232909840411) (lf 141304224653533))) (node (node (node (lf 647215) (lf 3211559) (lf 647215) (lf 647215)) (node (lf 101716168335525) (lf 117657945423896) (lf 101716168335525) (lf 101716168335525)) (lf 8412670172896167501956) (lf 12986944728738600452128)) (node (node (lf 47830836387863) (lf 3391821) (lf 47830836387863) (lf 47830836387863)) (node (lf 11745452199) (lf 119860995244116) (lf 11745452199) (lf 11745452199)) (lf 5167996997) (lf 7047258153)) (node (node (lf 4093911069) (lf 3391859) (lf 4093911069) (lf 4093911069)) (lf 855785096552431766) (lf 48933972254741) (lf 7449927727)) (node (node (lf 11476967587) (lf 11274616839) (lf 11476967587) (lf 11476967587)) (lf 516155) (lf 51133398294557) (lf 3195139))))))
set_option maxRecDepth 524288 in
private def p2223028 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x59a5fcc7070dc92fce1db8029004a076418d89db04e6304444589bf102222945ea478f977a1e3c4dd4bbd8e1e2ef25dbcbef0f521e944f589d3000a04cc09881a901ea017400089a917e6270c08888491002217c0b38bb713762fe40ec89da98272f044514bf98052009460f89bf17aa22944f788110fea222c6104bb7876e274c1d181d913b6304c3e189bf0e2a2eda5f9c029004a0d9c457881b11122fcc4dd86f904f12fce5fc81d9177a276c38c871513962fcc4ef4bef93a627ac0028133026206a407a805d000226a45f789c302222124400885f1832059a60dc3a31839306660d89bb1832278c1db8029004e00940ec89db182226fc1928347114a2044445831b04e530465d8839f06f609846084c19937600a40138c1f183130865b68278983f00a4012839f0f861bbc60a8279170f2e1c4cd4c1b8746306c4f18c1d84b20df260dc3b70052009c0ec89db182630664df8c19064a0d1a60cc8a3182f206c4cd8c158ed21faa609c3a317620dec12a8c11883e302e32e85b697df2fbc60589ba981f1bbc3e14c0d8e0e1f0a605c029004a0c6c13988891813206c4cd85b70c621fb23c7c029004a22bc459881b102622244d0827304f21e3c3f54bef980a26fc5f789e3180f1c3c5ee4c058052009c191834706ce300e5af88a297df00ac0148bef0f5a0c8c4df8bdd17f21c544ef86b90ed230064a286d717ff20444a84bef8052009c1b388af1036228c1a389bf17ba2fe438c87151396277c34d8bee97fb18dc3f64bf58cc216f2002c0f5000a2fd408089c3137608d44f58bfb87460df2456c81911592fd65fa89eb17f31bbc5de4bf787360df25fac9d3000a26ec09980f513d62ef438c87150e1e272c4ef89e30d3607645f989da9227205c4894bf397de1ed44df89ef07522fc63fa87c097df00ac01480250d72251440888ed098e2fb624085b897d7163c5f4c94912ee24425f3c34717cb244c49f88aa97c723b45f0c99912192f7e5e088ea97bb0ea43e14bdb868e1ae45e5cb7b11512ef60ec8bbd13b50a461158290978326744cd488189161b52322c69b0d71001609880f50c8a001408089c3110227aa5dec7bd117b1fd44f74881846a2204441c9c70f9a27ba440cbb1137e2ef419288a3103622f41e983c507ee0e02404c9af000626a41a5c081049a20c403fc991110100160028645046a04c40d480f500ba26bc00089a913a627ac1a589c302222ec4424884b109a26fc40088051012217c418888302ce0c945ea88a3103622f403f808105de10ae1e983c480ff000c4d4807f0df209321a5c23513d609045e089e2800b191411a8131035203d402e89af0052009400089a9000a04044e189eb085609f4444888b103620444cd88a5177a271c0b38bd710be0e0428f880107ee20bc04082f10fd50d061a087a906952ef65d88bd5137d10ae11a89c308520b945d889bf00ba26bc00089a917960204417880110be059c192842b177a0f145ecc81b11792f2e28f8bd71796271a5ebc38117a726c44d58419082e0252002c645046a04c40d480f500ba00a40128001135200144e181111092200442f816713d62ec44df8bd5114a20444458bd304f92f561928029004e0f4c1a04bd3846a2f2e5d889bf064a10ac5de881b08522f2a5e8c9cb179f12942dc4bcd88e61382002c235026604c40d48241047a0c6c0024bcb917a10ac1e24bc98e0e1ef25e1c76f0fd52ece2638ba9902e23ca322c23505d60c6c32282410df2270c0d48ba9077e0f0409880f51765191618d81a905d62ea41df83c1046a04cc09880f500ba26bc0148027000600044d489e31786270c126887f1102220c40088051012217c418884d02d2020408886450ad62ecc37789eb176226fc1a088a31036245c5dd4bc78fe62f1648d899313412ece0148027004a09f44458811114a2eca5e1c9e3046a04cc098810113a600144f58bc197562efe38189ca975f1294374400593a6278c4d7802b0052009400289a904fa224440b88f3175e272c5d684c70102126c41888e79322239a5dec029004e228c5d9c341176626fa5ddc5a9177312043744bb78f6a277a5dac6310b6d2eb6015802517592ece4f58bb1873e0df25d7cbab13d52eb6263852309952eae252870d0dd12ea602f805d000600040b382a3174f218c44dc96d11352e964ce894e97471ecc22d86b897431a6c35a4b9f81d60eac3f18354973b03942cc4b9b8aca1ec25ccc3231336268440d8813114623344598345085e04ac1b44b9785c60a8a5cac8f7132a23725c9c6cb0d92146c23b4b8d8a822e325c8c69d0e821cca5c7c2530e1e1ba24afc99d12bd2e36184809497171d8c5944b89929e2e1e4ce8888970b04240838b7e97070d9c36b8b81916a25564bb895496ff09141238b5596aa00325bec2050d992dee40a894896f304041b44b7784820d9a5bacb71122d2dce408890d0b192dc640d890a96df1b343638715045d2db637787bc9047018c0ed8823132e21b25b5c82f16d3018c400882296cf1d8c36b4b658ffa033c5b1c7fb00192d8600680630ff626544104b5f933a22ba5aec0810aae20b44ca890296b7103c3f54b59894a16d25abc45b15e12d5604087ff132e20ba5a9c0dd06b12d464178080969f04642dc4b4d84b21ba25a5c0eb0b352d2611586ca968f2cd43788b3a968b2c2458b85bf1659) (q (ReplayFast.packedGroup 6 0xe8c4dd87bd00520094377831b0866312413e4c7b93262232629cbc112852f5e5df89db186204a44d5802318ee272c2e789cf0b6e16e432d84af003a111c2cd85970c3603ba5dfc5d118ee272a5dac0051386274c09a813301ea00044d48bbf035a0444425880510620fdc60f89bf135e26a420383ff0102271c28f8bd706f608d41d189bb18a6206c4cd8bb51779315e605809498a700a401380251112228c139842306812efe5df89bb1906278c6298bb29883071c182841e977f0e8c3e1871918f50d8e4f186e30b7100164e98005080a04d407a8c5706c63102002c9d3026a04cc00280f5080a2efa624cc4911192efe5df89bf06462ecc01480270ba217344e589cf0b6e18c43f6899b133e206c40888a3124e0d1c3d387b513de277c23985970bea184c2f289d6977f00a40128c8113760c6c21988cd11a2206c409899b111a31445df827c990730544cd881b063623342194c81984e31ee4e585d1176722f44ed485d97d62e8a322c6410fe1001600289ea8b2700ac014864480bf11cc3634005800a164c63c8101138603d402f83f7183e26fc1c98bb70772220a417c85d091a2ecc4ab405f81ea06a400285930202270c63c8c7b00be20ba5efc769118f1a6c36a485d8dde08d412c87190e2a278c4e589df091a1af634d86d88d6f1adc3d286bc905f0e0c015802507260e5c4df89bb176209643df89e30dde1c644e5848d0ed2131c400cbdf0fd5017e63d8393072e26fc4dd8bb1183e09644f18c1504b2278c11a89bf0706017c4d780031352266c4cf89a11036204440988cd126a22fc4a9885d118e10c44f787f513b618f418987690d0215343cb80810dae20bc3d686a310020f1444b82a4918f0f441a9822b13be217e34d87690de21b5a42ec99b1036233402e89af000226a44e3816717a6217442f851f0ffa2004463882f0102320418984309903017c02e83e098ff09643734c7b804a009c0a088511036266c42a881311a231ea63ec63d0fd931ee219805d135e00044d487ed0fd6193c32382e9188d31e608089c30b8e172409a89eb13b6272c45e8c77805600a401287c118621ef41d189bf0dde1c3438989bb13c6277c18d87b50d3609f435c8c7598ba222a639c4a50dc931ae3f48c4d978224d25dbc029004e00940a0834118ca214a2c9cbb713d601740d480011352164c1ae81111092200442f816713a6001407a8c6b189931c6182809498df243c3418c69902624e2626cc6907260e5c4df8c4d13752dc65b8899a98d3009c012814110a620444528bd5137e2ec460f8305076e31a2635c05d035200044d4859306ba0444424880110be059c00280f5026a27ac4e983b718d626fc5ea83d3114e31242174c6d98ca233a635cbb1183e0c14634c41f18cf071c2db4c39805200943778719187131964cc88a498c719542db4c6197821faa62fc8ed18bb26644a24c5996be222242cc93f10b1313601580250b6e2f742dc86310dde1c642408c298fda272c5d989a49813050460488508b2703d42c98c29176e270c4e98c4d18b131563e087bd0dde1c3462a8c5b982a278a62cc9eb071a315e2db87c10f7a18c437787ed18ab00a4012899b1342206c4098889116609e41b389bb06460ea44df4c4d938631344e94c538ba22f42626c38d13d631344f74c51982a1fb44f18631189f12942dd46dd8ee61b72626c7f513b617444e585b90b6e1204252863113c61fb43b489a1102622cc4a983670f5a1b72625c46f0b2d22be457899d119930a64e985931386001407a836306ca30a2621c7bd187708d45d58c3a985330a46214c4993262342621c38d13d631063de87c1181200a401388891146310261dc9e30e3209044dd4c2993d627bc11a838d0fea276c2e889cb175616dc4f1863104821fb44dd899b0e32206c5ee88cd137e30a42174c278e322f722c9c9c3071a00140138025184e05022c5c58b0f4e164a613c851103622bc61d89ef080a0d9c1958c26987706a41b1836513de215440988d110a2206c4cd8c3b188627aa623c08102d220bc622c99710bd310e42b8815111e214c40888a50052009c3e087bd188330fc4dd83a90e2a26fc4ef87b5068d30fe3778029004a30f618d827c987710cc172805d135e00044d487ed0fd614b4040882f1002217c0b4863713b61fd44f54c2b8b5214ac3f44c219036266c3f6478f874609cc4dd400583b2276c3c7810113860724615800513d622f44f789b1186226fc3da87b713be273c30c87bd0d2a1a6438985350aba2f4c03980750eae0fb43f2413186a21b32002c1d913b61e3c08089c3000a04c44f58c2113dd30e613c89ba986f1bbc12c87150e32278c4ef89cb182a123434d89a312aa1b6261ac02b004e308a610c029004e308461989bf068e0c946134c338fea30c61cf87c0985f11d42cb4c2d88ea01da615c78f0262001408089c303b2276c4f589ef01ea307c4df8029004e30841a08c2987a6309e3e689c698431fd461089bb184b0e8c3e04c238ac6163a610c8a51022222c3fa8029004a308260fc39f06f5306640a888e98231ec4451899d12f91e3e5db878e97e711a42cb4bef8eb201da5dec76f0fd12ede0d4805d000226a41ff840502ce044442f899710911e3e4e98005026206a407a805d000226a44f58bef0f522edc4f18bbd13761e3c1b389c302222124400885f17e6) (ReplayFast.packedGroup 6 0x144db83650f4e1edc3da89cf13be27bc3fa89db0b4e274c31e85d50cf21f0a41bc6c70fbe165a33cc7130e2a1c1c4e589bb13c617142468c690b52245c44445d58c7a00a401283a5075a1eec4e189bb0ba6101418d899b1342206c4098889119a25bc48d827d18d209cc219870313c608d44e58bbb0dce11cc33c87610d8e1cfc3cf45a7800a26dc07a89b11356008c2db85a70f861c4c38a805502a605440c881bb03c5169e07a85b70c6200144db8029004a0e941d689c3137631e418d899b1036222413e8c690e0620da1b2c9eb06ca2ecc49189c317a617543e186ef01ea00a4012837b06fa0fdc11a8c15111a26ec4e585a704f12f4e2ea85c513961f0c37787190e261c344dd89df13c6164c63a8c68924701744df8029004e0c8c1a388a31036266c2e945d580ba26fc00289b70052009c1d283ad0f76270c4dd8323068e228c40d899b080a30143f5823504821d8437389e28ba718f463c436593d601744df80f513a632041b2802b0052009c01285b70b721f0c240853f0dde174c4e584c711da2044452834717a60c8c4e1436593d6274c64080f50f860d942e989cb0b962eca2e9c88d046a30ec1be89c286cb27ac00289d319021f0c00089a906ca174c49187fd18a2211c087436593a603d44f585b70c62320402e89bf0f861bbc0148027004a175419183471146229440d88111802266c44589bb0fda0d9413c45d593a603d42db80050b7214fc24086ef0056009400089a91386043c42387fd124617545e988a5102223b42aa84c497a72f544e38bd306f5320600289b700ba26fc07a8029004e0e944e18323068e228c40d899b0b6e18c463cc4050fd9017600289b700ba22f2637c63d18fa30e65e285a88b47264c48d405d976601742d18c6f000a26dc07a8c7718722e7e00289b701d62e7c2cc4c6f800a26dc1d580f518de273c0758151029e31e44e585c513b61a3c2cc4c7987561f0c07584d70b3e2e7e5cf89ee96eb18f45ba85a8922f267448b4c5b96e21fa22d1c05d0b4631e437780f5005200941b18c1513760c6c13e88890b4e206c4e5899b0e1a316a2d1c005136e168c45ec3ab0f81168e02e8005136e0eac07a85a313862ec445e87c3046a276c44685c51395168e02e85a3080a1fb44cd881b111231e46008c3f137531e600289b718ef0eac3e14c6f8b7e2eca634c029004a1be461e489385b20d5a02ec005136e0eac07a87c10f86224c02e89ef0fea315c4ed8c39939e1ecc4ef87130e0e272c4f1880106c70fdc2028c1f1385017644989d3000a26dc1d587c10f8603d400089a918a2270c0878c1f1762211c1fb82350ffa223443589cb00ba1fd44ed880106c5300637787150e1e30544ef89e306ca1a6c3b48c010b2526be5d289429127274c6348005136e0eac3e187c101ea00044d48c6f1386043c60f8bb1108e0fdc11a87fd10d622344e5805d07561f043fa8c5713b6172c4e7488d8dde1c4c386889318710176377800500ba26bc0148025182a26ec13c888d102623443fb831b0cda10cc0d181da97a32f444f14c6f98d200144db83ab18a21f0a634c005136e0eac3e187c113de1fd44ed8c57139e172c3d989cb0e26277a62bc3ab0f8203ac5cf859898a310143778005136e03d44d889ab005200940118c1513760c6c13e8889111a206c409899b11a23144219805518ab07240a9489393c6224c4ef4c158dde1c5438789df13c6164c6298c14800b00144f54bd18b26277a5dbc48d0da920de5e889e2905f0d94219480f92661e3e040880f106d10963f884330f221a02002c0f5084a04044e1878f000a20ba5d6c5550d0120be4178393137d223e62987e8905f0e0c3e18bb1105e0e5c4dd482f8dde00ac0128c270e1e272c41789e29013253c4ce88ea8f1f001407a8425020203fc3c789c3101207644ed81c9005600a401380250f821ef463b83a30dde272c4dd831b04fa222c4488811102e243447984cb0a8e27bc34c85f50c32162c4e748838f6a164a2d3c02b004a2224448881b102e266c47987ed0b4e131a404c025004e050442b881511e2223c4e1802b00521f043de8c7707461bbc4e589bb175a131c13c827d061e1234404478f9766076401280270282215c40a888f10aa204c49c88d110a2206c4cd89c30052220c4df8bb70c7a1fb434087e907ee101c211854d0ed20dec404878e910700a40128c1f17620e7c1fb82350f8610bc37783d104f20d4c14089ba884b274c07a8883084931261c187c0988731bc2c54bbf921a266449b4801805600942aa86f70ed220042654bb598d223ba441c9b113560e341c98397138626fc4dd8c1f176209542dc85b70a7e071c04a442581ea00144e988830052009c01285b70b7218c43e08c43102a215c4548141177e109420283411769310e3de86ef0b7212040158025111e23c426389cb18ee30e462189c2977f12045df4c29888e12ba5dfc7bd0dde00ac0128bbf18512ed65da89c2977f1ef4386871918ee278c4dd89c304823152441cbbf07fe220a604c77d0fd12efe4e9800501ea2efc5d94bd7873e1f0a5dfc027004a07646044bb5873e26fa002cc790009224e63a8592800b00144f548059032224a002c9d3026a04cc07a89af000226a400289c3176a2efc4ed8c4907ee06b42038111109620141c088310102147c5eb89b11356098462b4c498f82))) (q (ReplayFast.packedGroup 6 0x32dc4d0899f132626644a9892712c22f7c399848117aa16d42b58a549a7f1f645384d3d8de22f7c4a487ec8c5f17143174d3b92921fa269cca391a07340c5204d339a6629c269bc3f706f134d638386e6979b1c4c5e64d339a4a29b2697c76519f232da5e6c0a701422f32692ca59097e029c05187c914d234943838a650ec6349c52e8713149a155438a8a3d0dde34ba698c31b0f4134be31b87e91a5b0c6c695c9a30f4234a64bb89749a4f1fd434b4d258fb21ef2691c48d1a4315542604d1f84561c2c3654d1d87fe1faa688c7411a21346e3b4848d1a3330e43f44d1782020e3466084051a2b33341b44d138f9a2922688c69d0d6920c641880809a1f313433e4d0d99aa0da249ec93f1279342e04189f901d603940904d0989b22932683c0f506d1341636386df0899340e05180a1075633ca680c2050d6933fe48b8934897f12fc5384cfd92921b6a67dc08313f2051405f812099f31e6467bc99b19eb26744b74cf381d60552678c7f70f7933be05180a119db04641d28152897f12fc04380830c2618643334ceb8ec633a635186d497db03d45f64ce7864a0f4c1a14ce586460d0a670c0c719c1338e07a85b887630ec407583b299c3113c2cd4cdf8f6a08445d044bf80d2019425f85ed0c4d337639f86b29993029c0508cc3894a1c3426f4c5b8b9a2ffe0ec867c979703541a34b7184821b5a409c5cb0c5f155433d44bf8c5e332452886310bea1a1432a8a590aca29b43e087bd097e29945e58a4118b629844098a3d075a1c641d18a39149a291406a85cf08b6162c5b88c78902709ac5328a610d361edc37787690e3a204c5228323103709043d886d717fe25fa409c7690f6e029c05083a5147203543f4899b1342206c409890b12a6164466186d498b71edc2b287130e2a293451e876919ba29141d28a3901aa173c62d858c99bb0e0c1918cdb848233662028c7919af0d9c66ac9a11167264c4594bcb870630c445e83a9148a28e451e8405179629843898a4d008e1da46638b870fe52f2e12084050dde1a6c3b487ef0dae25264d089459326254a25fc7bd0dde1f042b2870d0e1e1c1c5268a3d14c212fc40ac74119a520463d9821106862f2c5d144bf8f66116c1c1831b097e08445208c31117a291451c8c790b9e26944898588897f1ecc22d86b7128a25244088815111625c4488827d0f4612fc2c44cd38f9229a2668c3470afe1ae2667c11902a518be664806900ca18bc32a862c999b247c49f88b6999724644cc897e9993021c04185ed0cd5331e377870714ca0904662c31b04f5330e227848109b1330608085aa997f0c6c3cd4cbd88b6162265dc5630b1132e605280a107462f4265bc7650fd1223e34e87410eca223c35a4cb587521efa659c5630b1932c612f86ec995f097c3744cad8fea29b25d6c1d9175932ae3e687cb149229645fec3ff17f9235e4d3842f1033206446b4ca98ee61b52653c765194b18f43f44ca3880a0d9a650c39f06a5327e2aa8798993b15543d14c9b814a02841d1829899330fe41b44c978bea113c2ce4c958ace15a45b04c938d3a1d1c22e86b29923031c1ab4c8f93ea26c404b80cb01a62d82646c40506d1322e19587b099131f2c5384c8783a6034409d47ff932e1ffa642c1d908692dae5b5808099070c8c1b44c818e721ccc28184ee98d30744201843298af0ea414c4c2381aa308a628c3d3085d20864108062987f158c61dc0d50b1930de22d86b2986b0ca43fe4b6397d61aca3fec7fd16c5305624685a8980b03541a24c0188b61acc5f4858897ab0a7415085e50bc605740b284ed09d22d825e9c3ff0fdd23de4ca88f687e31124288847c87df0fc403883ee97a3096414b4bb38a2e144c3634b9f966a1bf45a384a515f126a628c84769247146423e491b921a2a5437f8af2921b1c0c37e8a9e91e71bbc0188033139a1c0436589e091e30e540238140914b1f2c446c6371645205e25186e4900325dc47845d58e7e1b1a213c68b02a50d962078c7c86c710143f54361846a1b9a02ec3ab0f7d00064f5805d189201744f58001021e0d844df87b513be1c541c889ba86c303d45cf89cf0f6627bc4ef87f50e261c1c4ed89cb13c60d8c2e58800800301744f58001021e1bbc1c889bb0e2a1c3c38c89df13c6272c2c98945102225c44f787f513b61da42aa87a1084e3052087c3830f8500064df805d13d600041c187c30dde00144db80f5136226ac01480250046043c4e18c1f17620fdc11a836113760c6c13b888b102224344a285a7139601540a880eb139e170461a4361846a30da087c6ef06c20e2c4dd87150e1e309c4ef89e313961a6c2468593135e1b62000c9d313d601741c189bf0f861bbc00289b701ea26c44d58029004a008c00089a906ca270c0878bb1108e08d43fe88bb073209ac18d8277111622444088817128a23cc2d389cb00aa054c2ea89db0cf31a2c2db45d5800a26dc015802513de315c4e785550b96132a2d3c6ef0e261c345e84365871630044dd405d93d601744df83650b4e1e943da89df0f8200144db80f5074a0eb44e189bb0cf2274c3de86ef0e261c1c61f89cb13c6222424685d48cf31ef42dc86ef0e0e30fc24089e311121756120881b129e1b622d3c7c1000a26dc02e89bf0052009c1d283ad138626ec1918347114a20444458c3f0f790d964f5805d137e) (q (ReplayFast.packedGroup 6 0x247e50e8020921327e4010490193ee0082045c08b004102260448020808b011401040438086008201fc03f004100d601a8020919726ac010408d811a0082020c0410041018e4658062801b232c006487b919621ea427c8cb109d221e4658886810324c4040480b9262202a413c96d104d20364b6880c900f25b440348039322200a43bc99110ed212e4c8884a90872644421481f9322207a44ec997113923e64cb88f8912f265c44b4875932e21d2420c997108122564ca889490fb265443e4847932a211a432c99310c920ce4c9883291ff26644bf450f9332143a222c999088907ee4cc81fa817b266405e48db9332249a45fc999117d20f64ce883c91b32674492483991b220e20d9c8d9036520ae46c882a918b2364462485b91b2216a41ac93f1069062649f8188914324fc495489f927e247a17ac97705e90b264bb82c88f73262c3dc489d93121ee2438c98f0f7121a64c687b88f63261c3d84867930a1ec2432c9810f6120f64be87b09077260c3d84575921215d2297c9010a5d143e47f850e888b236c22242f5913e0bd241cc8a105e90b2644e82c883f721c40fd41b390d206ca41ac867036506264328188817b20e405e4833907602f2415c83d0179020641a8080904f20cc04040639056018a412c82500c520364138062801b2034006480b90160032403c8070019200e401800c9b9f1ea46e74d578f66355a5ccc38917312046380881097d31ecc5f449af8d3626ba600c6f31801331e1c58cc6970b00e45c24b7f80762dfa6a4c0191a911fee01487fa990f0e4c64346dd8d461b726eac3ad0f8934563848d149b4b0eb46d24cdf8dea337a649c7b31925043601c810c83b7026c0ed40db804e036a10cc029043108560148214842f00a410b411180720442085c0390215092e01d824a849300ec124424d8076093224bc03d092d126e01e849a893300f424c44618056118222fc02b08bd155e04f8556809700940254049804a0122026c0250099036601380d89ba71c4c3e14dcd814a3732614c045185126a601989a899731c3c65c49238066248a259c045096512b602284ac8963011425844af808a12ba23dc03308f5015601f80548ac3029c2b0455f814e157a2aec0a70ab903be01780ee81e300bc07840f3805e03ca18fc0a5063d0c86052832083c3028c0f041e581460792028c03f00a1014e01f8052972f0adc5cb4b8d808a2e32090c0410241048e0208122824b010409242638086098a093c041024d11de0198476863b029418e41e38146078a133c04304cd09a6021826884cb010c132447d806611f223cc03308f111fe019847e846700c41194231806208c2117c031045d36b60178dac9abb14446ae43f180660fc26e8c7150f851fee34d86a50d4e003410b87fb132a21ca6e7c7ad065a085435a4dcd85960c726e5c1d9072610ba1fac07507e9372667b87ea9b8f0fdc3f54dc5888e1ba24b2c97712c92ee611a8bb89b872f0465b48a79326229a4b0c99912c120b6416808099d3123467444638992132c21c84629b830bcc17883669b7f190c3f6482980c624c44144dbd8c8e15ac2d44dbb8f561aca4bac97512ee24ea6dcc32302020e241b58ccd0b5d36de2ea87989b6b1a6c58147ff8ffe003246fc99111bd0b9e17382e506cd36ce06383449b631ebc6604daf8e822c1a6d6c0c1031a03ca6d5c7611b5312043724da799ee1e6a6d2c04f02a5368e0808a7c9b432f146604d9f848a1a9c36b4d9d8ee61fa26cdc49d0b71366623386c69b2f18c42da4d95889e151c26c4d938e2a1efa67ac799129f33d44a747c58e321f126c8c56b15fd1d7623886c68eb71d6c03a875c91c726544714d8f84b20de26c6c6ff197d362e195840f078d362612f83809a2b128c3744c678f521e9c0808d151b0110760e18c6688371074047841a9b0f10546c2c6510fd9360e67c8b5a9b0304042e485ac9aff1eb46becd4d0fd535ee36d895392a6264c4d087ea9af32a7456f831b07fe10b26bbc13d0276076454e804715e1187e311862100ed187630e861f00ed35d631d86810a4616a26b9c3a5023235cc0a984d30b7135ce0c881e3037616da6b8c1c7083d35be2df8cba9adb0d5c1a9819701e12e4e5c980330d95300634d8c009ad70e2c6b4c32b1acf0fe41b3497f92fe1ec25c1c6a31705359610f86c897c72f8c2634c71808631c26b1c02f0066166a65ec5cb0aca32f26b0c32506462b026afc7b70f6a2c0a5cdc45b17361acc5bd898299971a6c34e8b389917322c6658cc098eb31d413c482d932a20b26aec44909ed26be36a89af0d65356e040810b106625b44264d59864a0d0a5f4c58917d21ae26abc6f108b613045f185889aab0c8c5bc4d53846a1b626a8c31b0f45342605380a1090212346844d338de21aca487c993121d251e4c98946991332246994855932621526a6cd4d1345353e18d843291df264c47748b991b222e26a6c9550da9352e3c884329a93007425481210b79351e3b18a689a6712fc05380a300ca01a469986270c5a349c5364d339a6629b26a2c5a90daa350e4aa891c9a83029c05089f9010e137c2708465096534fe69488d29a6734fc538861914ba34cc5308a59097e17d431b87cd0f921ef45248a690dde1d043b28d4114ca1c3452685550f32266e4b7899d13361fa26a0c7650e821a744fa80971362) (ReplayFast.packedGroup 6 0xc942bb8e4315360ffc1c883d318fa26844cf89a7114e22fc40c8e49868a0f1c6e5842f02ee02b40d0816901b6210c4304e43864a15dc2b58e43137627fc1ff83d318fa26844cf89a7114e168c43288bf103216a42d583c5078e372c22081f902c605740b287fd100e20fc42680db02160e141a24da19b422882723c6a30ee623fc722c99f0fd1390e2b583250aee0ffc1c883d318fa26844cf89a7114e168c43288bf103235641a285a90b560f1c6e58029040e02ac01e844102ba38aa720c541095938e665b87690f922ce2502cdff16862af45028b16995f1f2465b8b14940b2a946f08e391c6e2cb45918a6d13da1eac70986a30d521aac59d8caf13ee171457c84730e121b2c363875705b6281430f8e3d81d2167a657cb3b1c26269449e89a31a5226842d188b3064a16a42d580f51c821d9471e848116761ba411a8e43195e2b4c1c383669c87120459d86e90dca0c1c70987c914d628bc4f587890a3e14f471f897d01521ffc3fe88e509321c0c2aa862f0f3217ec2fc8745104138f64d2893d134634a4377870915f2155434087a103460c4471e4e418902384c3e48a6b145e27ac1fb8413081e10445698d890eca38f437486e504c21e2428f853d1062200c054897d1c7f11b42264e3d94d628bc4f589a5127a268c69486ef0e122be43178555091217ec2fc879916a21d145b44dff9bc237fc59b8a9f164e2adc1928b351c6226844d388a7116620641ff839107a6372c6ac842d04da0d9c4d587c09c631f2465b8b329bff37fc5a18b17157a37847188e399c722c8a71dc41308222daa71cc3250ad623fc4cf8e37996e384a718c69d1c271f2459f4dff9bc2384c6ff8a9b1bd22aca715c0db1c23201c4224dff9c2238dc2b58dff156a17142e38aad14ea388c55c869b1c3e2aa4715832b1bf537fe2b583251bd237fa715c3b7145938467088e311c5638de55f8e2f9bd22a9a715c3f70ad638ac54789bf140628fc63e8e371342267c4d189a50b46219446d893d0b520cc41998e2f100623ec71c85e30cf6179429384fd02ba20943a484f09c7326fc5018e2f100628fc2fd85f9104a1d2471a4e2f8926121455c8e2315591d2610783d5062a0a743a44e2b87ee15ac1928e2b1bd238ba718c56b1c622a3c4df8a03147e2afc71b83ff18fa26844d289a70b46219449e88190b560cac07a8aa906f60e0c4ec80ff03b21a046ba842f08660f54187882d0cfa141c0c388209c6f1a7471ac7c9157538ce0b28b609c6315ac1928de9154e37fe71788ff1bfd38be34e8e2d8f922a8a715c8ff133e1fb2714c8431049389e2aa84c89c4b1f245684e238e1a1ef2710c09f01361a02705c8db0bca382c2f14e1f874a1f0252cca590032005400b89089c3b24f42d48e079c0e19ea70dc3d31c330c6c4c64e1788c200344704e078882148c2c68589019e12dc2828e069c2b0c9447f4e13953237a45584e11953a37a455a4e0f91b2257c5ea87329c1716a42d58e0b035223fc0b383271c1b200c43047498e920b22705c69b0d4237d2704c7c9160d381e23088dd11c61ff435384989c0b16a42d58527096e19ec49a8bc10fda28842088d5a9c07212c4184e01846a09ea6ffc99f171537f65108dfb91fe267a6fcc69d1bef1f245954df5807a149c24c8df3801a23a26f8c7c9164137be1928be118ca23fc1a38d590d3e1a8406b80cf07b21ff4410860108ba16226f6c4f1100623ea6f5cb0115fe18cc57e4de987fe26546f3cc130fd937966228b509bc72d4447c84f0932b0f4c4ca4de19bbe2c6c3238b0e9bbf18dc31e8b0c914b22945964ddd86560d9a6edc59b088e16e26ecc5350a7e137a6ebc5530a9a2daa6e7ca9d190a29ca6e6c1010b5d35ce18183070405300612e86ec97bf011402085b896cf1a8c5b34a2d945a2e2e1ff87ec946b288465b8ad094631d8c3984a2d98f22b02514c69d0d65289604786669443103c3f64a1d811e19a2332c031005e0d5a331c6650122198a50cc1c5024528565968a8b0ba22be2508cb8b1655283637f8b3480ab028402a4a0994122a441c68a7294130e5c1c58a76940b27b4536807694032a040808ac893fb166c0cc859693f304741bd499d803626724fbcb2d162e171c54549f180e605ba166c04500861bb20ffc1ff0599276653a83a5155126d63788aa093572b341d28a84933b03944ccc35706aa0b6411849978e1a1f0a4cac325072208441a149938f8604646b985b902a213442cd499187f20e2c216498f83b20e5c21a42cd859a08ba4c6c32b07f20e2c1208367115f22bc216498b8646373a4c4c7b31801261e3788bde80432754010498593a2261a4c1c9c5130926064f8898292ff27744c0497d93da25fa4bbc9e912f925b64e68976927f27044b64931937224fa495c9e51261249e4f0892a924b26f4493491f93922492484c9d9123d24064da8908919726cc480403f805a00fa01ac9ad00690bde01188ca812b0bdc6e64055805a0152028c02d00a1014e016805280970264025404981320122026c0990099012e01b804a809300dc024404d806e013200cc0190129005e00b8094802b005404a4021943200824c3ca15004126165048020930728d40104981944200824bfca31004125f6516802092ef2844010496d940a008249fc9fd004124c6514802092572894010492794020082492ca0d0041)))) (q (q (ReplayFast.packedGroup 6 0x19cc3e083831bde0ffc4678c508af718dc31883250af615f454087c10b6e0e0c1d280f515920ffc1b48c03132915f610885cd072a03541a388a911562554489858b08b62bbc71185b5163e12044c3457b8f5608442be857b0f7a1f04377838317b53a3e1ca8be781aa2f9c61d4e738e0e1b2a708c5670ad21ff22a7c6010a9d373e2aa85d10cf51cde5538a9b0c6e2a5c2fb85650e6e38b261dc5cd18751cde4ff89bb14760c9465b89a1133e219445f88db1d1a1aac5ea85e50bc605740b2816309d213ac401882510620f6420883c4816302c439b8b2f164e2ad459687c10f7a37dc3778383064a2a74108869d19c2233c739488f8c621d2607a85b68e6f02c46e78ab7157e2acc71a8a8f0e6e2af23a3c57310051cde31b87c10e6e1ef4377888e8e6f18dc65b89a30e920ffc4d388191342267c1c18737065627640ec8d4e8e6f082445983830d3a28fc50189bf10ca3a342b988030e6e10b4217826d03b20d9c4ec473792c2236c34e83d7104a1d1c2fc84e90e6e0efc2f34dcf8162373c7088e8f166e3a463e48b329d1f37a431b8df11649397621c849a9c23373c7168aa69b9f02c44228e11153e2a6c6e786ef0f7a2a926e7c637154a1f046e78aa11c462a54697c7410aaa34ba6e7c3830d3a27fc4dd83250ee6391c3f485730ae226844cf89a711662514670881916ce1b5410584810ffe16e443f80f519320e0c5488249074a0b941e98dce9c2302c44228e11164a2cdc31b8e5d0dde1ef45a14e11864a38443188637163a2c8c34e82110f7a16d43e086ef09020e0c670895112e232a458f8b5915de1d0473cc5550eca1e62708ce110dde1ef45064e119c223976108888e9c63298c5138b6a9c232cd471887bd0f82268c4d38d2910323844579870d1662397473c89aa9c2315547084ce198ba319435c8ce1068d223611b882c816302c44468b2c9cff04642db488d9cfe02c44464e8d8d523a2e2b888fe9d1308fc11d8b549d0f0f4c1a24e7f816239fc55e4e858bf2153e2a7867a9cb30f4c72c4e83838a199a740c6cb0d8e0b6c1174e7f87fe0f4c3f689a71032396672c8aa49cfb04641bd4e7b84fa09ec0f4824c816321143de87c10e0e02c45928b2f157e2a9c59e86371cba1da456a87e9074a269c54688191cf30f4c73bc31b131d02c63de87070dde02c431885b5090239dc31b8b291c3b1f243b48e1d165539de58f87690f922c8470ec6a30daa28164aa89a31a3902c63de87130e0e1bbc0588a8f156a2ae45568a050ed234b62aa8d2c9a4b09045b340b18f7a1c1c3e080b11cee397c50240b19a4a0c943e083830f7a1c4c38386ef140a26844cf89a3134e229c4a288bf1a52206472a87c91c3a39e43b98e470d462d9c36a803b090216d42dc81c50cce147c1ff83d3068a35641e283c7085a07a4171842f013a02c421f81a116a939e65518af71cba174456883a51511387638386ef154238e459c8e118eca34c2692c3250f7a1c4c38387c11ac628144d0899f134a269c45388db127a206470e85f51a4a187c15a87c91cee19ec708855515dd39de1c18e73876e0f4c6bc4e1187060c944538e55128a1c4c37785771c4219ec33e8e391ce615cc2b88e7516ce00ec1e981d903ae0d146ac80db03d2384273ac55515ed39ce43285e30bca391c35284fd0a42057427888f7104139560138029068d38e62aa8e549c3b1f041c187bd1bff16642cb80c70d7e0d141e887e4940b38e43f448459bc237fc3568845140a2c2c5928b2f157e28cc4f78b190bee0c945c58e078b7e158c4d089a5121e168c70e8864940b281458b8a05157a37845028b451c0d39c65df85889c6f24f433d4e0796462cb419286ad1c6e15ac4d089a5121e168c432893d0b5216ac01e8001161217dc7034e6f8f9239b63b28b3e925323044948bd5078928166f08a0515fa2c3458785f70f7a1c1c3898b1315da39ae3b48c6b102528166f08a050f7939a66b48aca9ccf113c10286ca9caf201c4264a058e26398c5028aaf156a2acc72b8aad0ac617dc2d48e6599fe18ba731ce63160217045784e638b7e17145754a058e261c1c5028aff15de2c7c2b18d1a9c0b2f143f44a058e261c1c2b58a051652346c5784a058ad60c9438986ad140a398c2d485ab00023812731c89f134a396e3b487e89c0b15ac01e848d15d617dc3b487e9134226944878865127a381a502c56b0e0e2c1472a8a63144e17dc4098939126e243c2d188db0b1a16242f285e301aa033c0b18e04908b37fc6f08a05108a2c945978b190ad6396c2e2889b15f5396e72d87bc9cc331f46e58e5f9032269a72eca21081e0e1c1208e5c9cb71c1c3898b3d1a362bea422cde1076e21145478ab515662ac472d85c50b8e2ab453a87131c461f1c55c8383074a27641208a2d07fe397666a8ddc9cb715ac1ff8c7d1342168c2d487bd1caf1c1c3898ab9091a2ab2721c48d1a8921166f08325108a2c6c587856b0f922cac7238caf97922ca2422cde11c8632bc2e285c7108a2bbc44dc7130f79211619285770ad60ffc1e98c7d1342267c4d388a710ca22fc40c83c5078e07e40ae81651cae396c3e38383085a0d1417182b701b6211444d86a30549396e3898a951cb30c6c1c8842c9caf1ef472ac7070e262bd2721cde11c8632be54c8caf1ca7269c40c8e5187fe393e1c88e4d87a6392e18d842c9c87) (q (ReplayFast.packedGroup 6 0x2c47978aa707fe27fc4dd83250fda26844cf89a5134e229c2d1893d10323cac53987cb15363cfc54883a51e8e015454a855518aa2a6473f8e7d023216e420e8f269e7f0c941e983ff117e0f1c0b2815d078a0e1466c8d59068a0bac0f882b91e7d3d1e51e83a5132e374c4c98aa1153e2a6434d856b11fd02c60588f470fed3d461d287c29e9f08d442f4f4d8b7e3d2e2b185a89e87011c7a14f498e1a31ca7a3c3250f960ffc1e98391063610b446888cf119a229c45f8bc1068a35641ec83c70fda1fac5e18179040e06ac31b87710eca286c52b8e9d16a13d1647284969e8738bc2648451093531562b585c50b561a0407a8c549e83236449a4f3f81b620fc44a87fd1d1a0a9279ec9a710323caa79dc6811d0a073c5b54f398aaa38ba79bc7eb0eca3cca79ac5990b2e3c5407784470be601cc3e7853909ed3cce3e78b409e631cfc3664f2f8ff202c2791c5fb1e453cb659f869d16693cae1ff8f2987a6372a793c53f0ccd3c962e285550c5e060434045518aa21d0c3cc4f2382ba1792280c5e50a0217aa790c047098d3c7e0e080c490df209c4374f1d8d02141c33e4f1b84c21bb278cc0f502793c5e12d83789e2b063406080ee9e2722fc4674e5d808e132472e84ca9c4f00f401b8e27141d3c463848c7285930c941a283c7078a033c0d582c89e1f17dc5914f0d9d262d42785c89705493c263a886cc9e0f0c947574f05882610445a84f0386563262780c1d9085d3bfe52080150032005c49f4efd8dde1b224f9c4f111fa018c4f9800c9df706a405981689df31a6c37a86b89def005c4924ef5802e25f2777cad31dde2a2a779c8bf078d38a671480da9de302ac2b785aa8a9315243404eef8c6218f473f8b169ddb031c2cc4005804e0094002813c9dd711cc3674ee982320542773c8ab10b204f2772c4730b2d3b8e2b780b30b553b8623685969dbf0c947548345019e05a261cc569019e1632615c64f185511563278c3918110f06416845516a102c605883c11dbb1f2c55f4edb8d3a2aea76cc76915713b5e3b28aba9dab034c0a04ed38902130222ac82108aa1ffa768c6a10d3e1ffa766c63d1d490f0605883c10f962cba499c39107a60ffc19288a3115631945ec8bc11226233c1e383c50fd61fb4217842d03560bb42968177062a20b45a8878f10d62084622893303b605a432980d50b8615bc659850b0b1d3b263b28b2a87830c941e08ec9154e3b34546839507fe3aba767ce931876159e2b385690ffd3b367668c4916853b36553832516860ffc1e98ecd132a2cdc70f87bd15aa1c1c70c8b3c9d9b228c6328bc118fa1fb458c86310b6e3b2c08c8ad49d9722c44cf8369111e1fb2764c7cb01613b1e40f823b009609e2757c3d31d5d3b1608c8bce9d87097c2558ea09d83026404e827c85d30ba417882749c0720b45a888211d2611742c544558ace11542c44dc186d23704701810c9d7f113c3664ebd948a28e46778a549d77116c35b4ba782d22e9c1524eb993c21d443b289e89d6f1d945994eb588b6162a1ecc3d9041a3562759c79b0f320c446eb4eb18ace1aa44324eaf81aa372c756cc6d068913961ff84e50fd93a962b185aa90c70f4c0e8842e8a1f040453944e59342229c754899f117e0c941ff83d31d4a0f1c1e28d59068a02b40f5816910c2218c43b8803101a085c22b860109ca1d2c2a9850e9d57158c4324ea9864a0f6c753c0d706893a964d38819133e22fc4d088a7064a0ffc1e983c7078a0d1421680ad02d20b8c6f243c181620f04751c7cb16853a8600c801500853a7e39985030e713a766228897054a0f2c05681689d33225c5a84e498eaa1b32717c047099537b63a585530f3115ee10886b6878302c42eb87cb154e0e441e086310c7a2c643de85b701ea15ec6f68b370e0e3a3c59e4ded8f820e4419283ff132a0f4c4518c6516be233c1b48dcb15aa0e9454643c1954e38bc59b83c11715311e3b48b3c8783268c69483c08af7269c40c899f117e2684453832507fe0f4c72443c18f7a1bbc389870715f62cf42aa83bd8ed234c2164c2ed188d02c6058857b151e2afc55e8ab5156618dc55782c918920ef2164caaf156a2acc2fb863705922adc1e08ab5156618dc657ccb71c690f064d2893d0f7a1c4c4098aac877b172c2e687bd0f822ab44ec870d0656336c55c42c98c6e28fc50189bf195e2e2c19983310bee15944d0899f1346243c46d85890bca115c22e83c102ba0ef43fe8821041e1d3418b82c8995f18dc50189bf171617dc2b289a1133e2694487886511b624f42c4869f0d421a742f285e30cf611740b285211bd915ee2bd8caf1659386e38486ca995f02c42bd8b011636159454e8b2f064a312474c8b271c362a0c06a8e9d114620f43e48b2b0d4632ba74ec3251d0d386e3de87c10e0e0e945948e1b15953a6e46289a69d332a741928995114637e441e4e978e0e21163b48b288e6f111c2de457b816221142bd87369d27180c3008b689ca70ffc726457b9ca62e2c31b8aff164615ec7498b1c9d2b1da45ad4e938f7a1c1c58f8e8f8ed234726f7c85b12b12f6e103820d192915f640088568af718dc52b8a1b13ae19043218325042215ec2be8e8f15021f041c183a5159234741ff899507a6228c5af8bd9107a0da46e083c70d3e1a845a880b30ffd15f62bd82110c6e295c50d89d70cde) (ReplayFast.packedGroup 6 0x166c0cd8c2c9dfb005c00c80409dcf192c6044e9d8cb630a274cc5b90a7e30a272cc5c9162d393632587e89bff191c5884d198aca1792630c0bf01dd312630c86091649305e3b784891a3130161028efc831305740c4484d804e00940008e551dce26da396c85b12410a96048812283f3057c72c82a5154e07e439648278b1e0f66489886683f318c43fa89ff14760c9433687cb07fe0f4c6248a9b0c9619343238a9907b22a5c2b28827114631945ec8bc1107a233c1e284110fd607e42168b510eca0c64785482787a60ffc4ff8a3b064a0d1475480d5019e29cc70f8a91180a22cc6e083690fd604344d3884d1032209c189842c980b0ffc46889a1085e10444374a6387263012396c3d307fe0c943f6899f117e0f1c4d38819134222cc45387f50cda31241a2842f0e5a031c0bc80ad03423de454b80d514e6076c70f886b1522211c08683688e5b0f4c1ff83250fda267c45f83c7078a269c40c89a1114e1fd44ff866d068a3564217842d018e05e405681eb057207240d083130e5a2a5c2b180d510ca29cc0ed87fb1c3e21ac548887d04963362396c7f50c32167c34c86950a6a144c3de84d50ab90a9672c832502be3dac1528a3314de0ffc1e983911e690a963fa87cb18920a9463288cf1ca50f663fa86191ef216dc1ec81430d290f663fa86191ef216dc34a80bf032203ba152ce9d0fea0c9460b864b0c9a0a941ec8f6707fe0f4c4ca8e4d068a3c1c5118a5f11a223340678a8511662f0470f87eb1b822b321ecc32507a60d140638f78854b193432583d90fea0c945e48dff18c215941ff83d31c9a356446888cf119a081c43288bf17820f1420887eb0e5a1da41528a2714c63a62630cb0507fe39343b48c61119937fe19287f51bfe1ef260bcf6507fe39345e488cd182e2c7a74ec3250ca2193c3238a1b14ae0ffc1e983911c9a234446788cd114e22fc5e08d59068a0f641e384110fd6081c0bc8b510eca3a727cecc651d953e6e2cc859b0c2e3e662678f97888e11e27cac6090b3115f62be8e2e901f1bfc6884653901e194a7c9c6950d3214d42ae4dff8c3237fa688c2111a213e465f2858e9f1f1fa465b87691671396672c8aa49f1b240c2ab4f8b8cba196c7504e5987220c9472c4f359e6a39327c4cb7b10753e1e01b803b1446084413c4bef813e02743d0441188221dc43f547578eae2fba7c2c1910d313e0e1e6872f0bd53dee3a8803100661b3225fc4bf1ef53e06017803313a218642cf44bf8146029c25f86989eff1a8c41d895519513df63e58b229ef7028c05386969ef318642cc4f778f96295a7bac6a311fd3dce2ab8063120d3dc62f585e302ca05742fe8b6096cb2d944104f6f88ba1d2c2bd4f6d8d3a1d043594e599cb23dae1c883ff1c9a397c3f64e5987fe28bc5358e5907a63cd646888cf119a229c45f8bc107b235641e38f3507893da630c8ee49ecf26545814f65932a2c727b1c6091dc93d862e2848d1e9b1b543d585a89cbb174472e4f2f862e1e8a0afc0b1156a2afc797815f13b318dc4c9c7cb1565057e547831b07fe2ad43f689a31a5227647a6838b15520e0c55a83ff06361fb44d388191ebe29d44d18d29133e22fc4d08945128e269451f8a03137e2ab44cb8dd3181e2ae455b87690d4e34f434d8ded10be36343d0826f047e1d342a68ef90872057c557899303a210c41eb88211c221ff419988649327153411f8dd71d120f5c0ac8333078d057e5568a3f140629044df8ab50aee264c22f8ab111ba20b43fe81d102be041441a49d987fe1fb44d18d29151e0c6c4ec8f4d8e0615547ad87a093b30ffc3f689a710322a3c18d843303a210b41ea83d71ebe268c69489a10b4631ec51f8a03137e2ab47ad8f61155e3d8c37786f91572265c4ec832b19b208d43748bab09023d345584f61955a0c6c51f8a03137e3d847b1c7a10aa6375c5b4881d009609ec11e823f13b2265c55c4f61863628fc50189bf0df21bfc55c8ab7132e3d5c4ec873f065633643cf823d1bad3d7e1cb81d908653d761208ddc8d4f1a9c11d86d69eb71d9471a4f598892144423c4f0187fe3c027abc70900bd3d563e58de0903f207c4124f5390322502164c2c909813afe1028ebe9e8f15942c44f3f890a3b7a6bcc6130b3102c60588d7890df21bc0ed4d79953a296c50f8325076e0ffc1e983911af2234446788cd114e22fc5e083d91ab20f1c1e287ed1e6b2f0c3f5820703560bb45a887651e153c9e36486cd0e2611da783c395180935363be848b1a9a302276fc56d0b513b162db8599017e3cd262ac09f1bad13962d782c9922e23aa058cf2f064a02c45538a3b13fe0ffc1e98c55152e139431886370c8218f454c8e2d14e639fc2db8a9101ea0e14765836918ca22fc45c8ea90592269c3f54e2d87263c1a272c3d307fe27fc4dd8a3b064a1fb44cf88bf11b60f142728a9b0aca17dc5ea8e2c89cb0ffc3f689a710323cac539832507a6267c45f83c5078e26844ff89bb1476175c76f8a9909ca0e0c1c28a911cfe0464762866100aa05440a9819103c5139619283d307fe1fb44cf88bf078a269c40c89a1114e356443182b909c93b161d281191d8a374c2dc8aa1153e120469e4edf8b46229c1e983250b7e158c2d48ee31d4a219422081a903f21ffc401884910c2042c1c28ede98ab02c45538c550c6e1f2c54d4c558aee))) (q (q (ReplayFast.packedGroup 6 0x24ac3b18dc88e5f0c14132460d806600c4739406f806600c4365900b1ef627a4009800f002224ac3b186a313da1cbc49f858300de1bbc38a8713124a273418d8391138a09941bc8381074a1eec49880470c1a02440e2811f036e157469389d513ba171c24685551f7632a2306c013001e004449880f500d607846b189d10b9e03543db813d10a6215c5f08d290f42151c30649c58022003c009872f127e0e4418d89cd0dde1d8c2c1806b00de024c047855d138a0de41c083a50f7603d449881e1008e358c4e885cf01aa1edc09e885310ae2f8469487a10c1b15544ee860d0d312716008800f00261cbc49f83910636160c11a89c50f820e94498804704f622245d28b66938b1d8c3fa89dd0aaa2d9c4a787a08e5f160c0178031073e0d5a177c2ef0e5d23ce0f981e906851cbe172842c8ad30cbc2b488fe8b071cbc4e089c50026004400785830656247c4c0802f00620f9c1ac45838e5e27044e2802f0026004400780310b060fe448f835907ce26022c1c8f30b05392e2e18cc091e71cbc4e083830cc9160e39789c1005e004c008800f0062160c45988d11c9627b22c1c0130022003c4be8eb9138a0d9c11a836901ea1cbc4e0802f00260044007803106ae0ea41d58925126208e4120810113ca00845d58d63139a23cc4e8858318c624244c0856500260044007872f138200bc0188357075224941d58931008e173c1ac83d1119e236c45f88d118f6243c4d989ad00460f9c3fa89c91792278418d83c7078a1ecc22d827d057223fc2c4869f0bb617747b84583808e173c46a893d11a223bc42a89dd03b205042aa8e2f0b061a0a75cc9ed0e5e270401780130022003c0188e4b86ae0d641d483d11c962492397c9c5005e00b40098011001e0e141918fe913721014397836901ea05340e49029134e20646289007123d1cbe75c89d50e5e277481389c4a0571f4c48f50298e5e271475c89d50ba62772813c8b3204726842e95007802600440079006a0370c6c80cc5550f413fc61ee820d06853ed61ee83431f030af42164eb99d723fa44dc8117005a00bc0a6806b0e5e3f1c2db4eb9801e00440098981138a101439789dd00d6078c7f489b906460e14017802d029a03d41b488b313421fb431b8fca903f207c0244d118a521b52397c0130022003c4c0800f0026004468880211d7219544848f810aca18c44e284050f6e0c8c1c289b3135a008c3e687c9139227a41e98ecb18ca22fc46d8e8d11fe35641e286ab05721cbc7b84eb9938a10147c087b7001e004c0088d1100420c8c1c287cd0f921f2c2db89c913d2242407a856506d23ed4459869d13421fac01980311fe134460098011001e26044e28405002600440078fe91372408c2d09019075a249480d89d10ac61edc191838500de00c43fa87cb1212191c688892b04820d9c45888b311fe268434d87f313c23ae47934d118026004400787bd1a2240963e48976a047004c008800f12f940861918385080604241b44ea78f6e0f7c753501f8c9e12242d44c51870a0fe4628501d8eca1faa80dc0130022003c2bb8f8113014066017802d001e05440aa9017836e049a80ac70f0f853fa60098011001e3fa44be501388ae200a804c7ed1786194a7f4c0130022003c4c0800f002600448098fe913ba358c4e887b71c5a4022809c9c50026004400783f92011402e0098011001e26027f4cd6313a203543db8129138a0c8c1c2833500260044007900f068a402c4f08fe920231f043de8715075d403e0098011001e0f4c806d0091301402e6b189d101aa1edc19a80130022003c4c088ab122604a40098011001e1fd43e087bd075e1c644e685cf08b6163c2b28fca9d6b173c75a50098f9a247a803c7cd13013e4610887011f21401613186ec8ef31de44164415882a0da40d787eca0071054800c0fd06d1232640688c89fff358c4c24ffd86d23fee601834489df10ec2774ff991720daa7fbc1090b553fd633289c090371d8c351881a90c70ff44314413882636fa306c0130022003c2fa860d121215942c646458ede19127f9c43302fe10b2283c5050a0e32ea0becff3085e06040be8cb29fe7061c0c18cb29fe3278475c86cc982f193c60b4fef8c6618ba7f6c68b02993fae77480209fd31fd44c04fe7822e078a7f2c69f0d421ff27f1c06d005a00c47f0c29505320be418e4f9188b61edc5d183470f563e427efc3ad0f813f7618d82749dd300bc0168ee89fb70c6c4c84fd9891a33aa7ebc5c31a2d3f560aa8151036e078a7e9c563182a33fc4094d118026004400786ef0e0e1c3c4f08d11124930fe2df81d9187e3f465df867c9f9f1c643e14fcd88ba115c5b04fcb8f9624227e4cf53085d3f1e0dd81e29f8b18f45164fc38eaa1d4c03b4fc187563efe07583549f7b350c36c4fbb901213227dcc493092a2d527dbc3e907d601da7dac3f906d23ece45c87b09f63111c25942a385d607c41514faf84561b227d6c6ff0d3a1d943598fab9b1a3e2662e89709a231ed434e8f891a213ea63d683429f4f2f4c67b8d8c9f4b06ec0f04fa389fe117a5cdc7b317353e867c486b292ff297400b801512fd3e7e350832710c934de42f87eb046a34da7b3c6a1064e23fa7b2c39f06f12f961a28be50b193cd60de8120836306c45a84f0b86d20bbc1b54f0784b20e8c14a40c981920ca41a24c2d8b32) (ReplayFast.packedGroup 6 0x2b6a4f6c31916d5279621c8ede801f003c7db49e1801e3e2a4eec00f1df91d5e007875693a3003c7e149cd801e30b24e0c00f1d8526f60078ea08117003c0454089801e0222020c00f00810236007808c8087003c02149b9801e2f7a022c00f00890b3600782cc8c3f003c30f461d801e18724bec00f1ad924ce0078b6e80ef003c03b466593ea025c4d8804d81aa07640098f7b02823b3c40e804c8b07146c23c42e98c8e1fa2104c2d50639063e0c7816e826f003c09b41b18a4a06c209bc7610ed20b34495406f8aaa360a036c8d31a523272035c5631a2d00ce31e867a806316b429485aa805f08fc17486d68047083c1048b608027082c1938346802303545f5400f8b06004c008800f004627046f78ff50047008c0098011001e00bc1c189ed1ac62744019896d072201ac4de402f80260044007897d1c06008c2c180130022003c01889dd005e26f41d1803312da01ae38c8fe28063160c0098011001e17342df89b900420e9469b402f805e00c2019c5830026004400785cf0b823fac4dc4031802600440078664805f01bc4f082111c06008c2c180130022003c1d289310b9e170c06a896d004230fc49580310dea222c467900f063609f409b84348047160c0098011001e01ac01189331371008e2c1806b002600440078f07001e004c00880231ffd00b63238cb68047035403789e1066a04a401789e500d601b4019802d0026004400780231ef622a46948c191fd224941da89cd17d625b43869006804701bc4f087b5002600440078fcb0046245445689952019008e036802f13ca03547e5806b066a04a413583b5139a01bc4f087b50046163a5f5c7b50e02116c5f58d26939b01bc4f082110f6a004c008800f0f5e158c1a38021115230fc5bd8f911399008e06a806f13c201b47e58211005e27940358335025209ac1da8013001e004422d896d0e1a008c4b8888b006600b4803c4e10a8e01bc4f08211005e2794036831b0dfe1e8413a876106c130fe3868033005a129426e49b38fea1ef2011c06f13c21ed44d9802317c231941a383410f5e0f7c2c7845d187d3f2e0358583002600440078fcb13793fa60098011001e160c7e5806a805f01ac2c180130022003c0178fcb874625f27bdc3dd04260d02798c23501ea0e02701c0130022003c7ff4dcb96a217fc5b449ad81fe26b24e4c16307fa06ca4d6c6491d4924ce1d2897c806301bc4f082110f6a31746328cdf1df20d041a382c707be372a017c0310fa600c42c180130022003c492806b1e0e2724036806f13c21ed44ca8c6513da004c0078011005e358c4e8858300d60e9449888cf0bae26cc4d680231e0224ca017c3d3005e2702018c0130022003c4928909200e272403789e10d36380c03789e10f6a00c2396c0470e59380e70189c0806301bc4f080130022003c4ca8325114620f42b28ffe805f00bc01883d106b13c1e6f789c09c07003c009801100d6160c6f7c39f12f9372e03789e11366008c2868c3f88ae30fc41049d58ad62752693c2111f221eb45d1445388a61a7c35c4c3f935a008c19483270ff901ae0098011001e01ac4be49d58c8e16aa49fc1d902751cb624384c680d7004c008800f00d62774332cbf1130101ae3368665137201ac017802d1fa9199669389d50c7a358c4e88563002600440078665127e01bc4f087b300da03540ec8c3f0c0637bc3408dcb02761cb47664dcb8026003c008855512da151c31e8665127e160c036806f13c200cc01680f501fe0dec1be83f7046a372c46885a3128a16a442f848113ca1c3426d4dcb83b226b40118dcb08660f741898c549bdf358c4e88d2713aa18f4008800f0026199449f806f13c21ecc61f860303b203542c1806d136626b40118939126a250448788551782206409d80f501fe0dec1fb8dcb086619141ee83131c05349e0098011001e199449f85831ac62744036806f13c234dc49880d503b237bc49c894110aa251440c813b01ea0dec1be83f7046a10cc42f831b13ca349c4de4def8026003c0088d37126207646b189d10cca24fc06a8def001e004400989811ac627442fb8fca9bdf01b403789e1006600b40098011001e19f434186310a8e15544b684e109b216dc386848101ea24ac09d8def130d3ba63d78c3a9d73191c3f64e738ad618cc2d5406d80260044007806d1ffd34de774858280db0e0c03789e10b06004c008800f13da199449f8e7312a2267c0368931072a26f4693892b0ed234da036ce7312a227b47838011001e004c1c18665127e160c017802d072226f475c806c9e0f004400780130706199449f858300de27841bc8235072226f4693885f125501b6036802d006218341474eb986ee0542739c011001e004c1c18665127e39cc1c889249ce727b41c18fe300de2784009800f0022349c495869b18ba1ecc3778719139a116c4c086b30e824092693c583005a00c4654c70f1e0d27a62b185ac938b06940d387ec8c1b0bec18e406f8026003c00889ed0c1a24ac8058f7b13d200cc0188763138a1b3c39f8ca91fc601ba654c03100662714367873f20163dec4f48013001e00444f6860d12561d8c2c183a300df249437c831b00de1e6a4e2c9ed0c1a402c7bd89e90026003c008892b0ec600cc01886ef0e2a249418d806f1e621e6a037c011001e004c4f6860d00de0fdc8058f7b13d2)) (q (ReplayFast.packedGroup 6 0x243c25f8a5d14a2172c5328a3d0aaa028c5228ebd073e33bc0238e2f08b211444648205044a09f413c8feb062e08ec07a8c8f027923264be903b00363faa051cc890b2e29440938a610e2a28f40518a39008e331a051c12714c21c5451e870714ca090425f8a5d0b961bbc05180a1075605540a980c701ea0dac3d487ad0f5e1b642c784bb198d0196459885514a2299451e85a1096a028c0508085010601940438eff1a8223c4191824111920dac51c80f5029a03cc2dc801d095d23c651e8087010a020c77f84bf14ba172c75e80d503b223c26a0c3871a8139e665b86372051315e3818e78814b049c5308715014a028462b506581d6418e1d3835698af08ac62b50618b3202fc2db505f880a35b282ac0c710b205027fccff912b123261208323097e29742aa85d1008e31ec45988ef04f609e41b58e2f09920c441038439091641521f0c8c907c136ee5f08c5d1b7541761288378a0b7006c0795059803607f44be4dbb9b76162282bc32306d541564fa8097136203f407c8b54a0a71a840f486b4a0a323fc48c504f8ede1e826a9c9451aa5413600e80eea08725243f84d41872a3af2358c701008e0e5c0ec831b0aaa1a0449c893b18f623bc694827d1c5e1ac464e4cd38f9229c2093ca7119a6049a126c87f049934e670f87c90fed32e616082c70869290608e80c48a9319042a4412794da049c5208d3919721bfc51e4d3994821bc45324d098d361b5a520ca4107fe29268278a4899f718dc3f44a41824e12fc52e86ad0106410c532869b14da413452a863d0fe226844d38947121e168c4a288191ec21b5436b8a4d090208d468487b30f6a33ec5288a41073e2ec4613899d0245342652684bf14aa299434d8a5d014e02846848a511a82136438c844f147a1ae418d82111ebe34e2684c4bf14ba18f42bb85bf1a114136536904314ca1a6c093835d0b423af43f589a1134e251440c86d7046a4134827c7cd14e1413625f8a5d010a020c524841f1e563d945205043824e410c51e8cb914d9410e8218a709d9b16fc766504583fa08c2821c6ad024e09ac53680850106019c3e68a49083e410c1cf837904be08c41a987db0f81410e25f80850106021c77f8dc98f6a057a681c74d10412056202869b0dea09044a986d6824f340c5388127147a291420287c9102a1d045344d0394e2334e3b28cd299f71ecc3da8d0314a1262e3b288159b9236323cac63718f1199622584ae824f29b425f8a5d0d5a33ec52887b3024e28e41d69047117a2f7461387f70dde1c3c5268a650ed21a6c40a9034824f049c3568cfb14a2291420284bf14ba27d404b8085010626c404385cd03b20e343ca86310c82190c31b8a590cca234449c842f08660afc1898b511d261a0c2aa8dd7149a0f7c4c54665948a0e3425f8a5d0b9a22cc47786650aaa1bf422d84c1090216f407a83690656410a332c8a710aa243c25f8a5d0b9a1ecc1358a4d0cca262e38c8bdd14811e561c684bf14ba07642e6826b080a025c4d88c79134226944d38947116624f440c8d370d0210bc21985530a9a0afc3ca90450f2e209480188771315109620289210b46206449c89a10849049e3568cfb14a2291425f8a5d14aa18f42b185bf024e28e466090238b46408a6e6ce93103933ee52284bf14ba3734526855519f629542e2904d1472049e1d68126a09b18f420281d91842342e49a868099f7322405280a1010a019c03485970b3211e400f84470b7233ec68587c304661c3c134828e9b9b32245228405097e297405380a1010a020c0438c270e323bfc3de84df0f860e1419187f709020eb451c8dcd14aa166467d85b70f96199a6e6c63d0b8e2de46668dcc897f12fc538504b8ad6191c60a5049808e3312823c0a3014201940aa8153017e03ca822c9f5012e26c44f6c31313d9410e3e98a488ca303fc32885aa9857245c5e08c2a836710240d94cad8e0630f602383971879175622786c68a5b113c2ea45258a4a14b43cc44bf995a12fa820c7651a3940fe2028b78969b1c2c5a6503d863610d281dc357017e25f20e7c1cf0cf940e6160842ca06f0e04142837a986f1ecc37e8c36a06b155422d87991f121aca819c8ff11622de2818c56b1bf63ae2817c34f0d91049e05180a10106049a816c311046e09ea5decbc11779049e0aa8153017e049a684c0850106021c52885630b52342422785890bee29c4814c7cb14b140960758598a01f1ae43d68346a0170e8c3df50078e821cc27ffcac11a4a2b924c6c31b131a2b443b183ff0fd63fd64d3881908593fae1be872f06f53fa60cc89a9003a03c2789cf1307893f0e1ab8353032e3f0a7f1c35307cb0f8c1f280769f970d5c1a986c90d96065c28d8fc385ba01da7a6cba5122e3d327dbc3a9075601427d4c8a113493e462e48e42986f1d0461b4f8b8a3a066c03b47478ae21d1a0c5c5f30fa606d40c5816e9ebb1e943a184e90e613c1e3f28efd8b3a1b141ac4d27928e229c69386b89dbf095c3734ecf948a005c00a801913053b0e5ac8bcf038a04826b3cae91ace2b52750c02b00521ada701c9b7146e20a26f7c5bf0f6e035c69b8bbf196524c651c8017003200544984d6d86460e141b34d638aa618040194d3783ae180c33e4d278f4a3ea261fcaad15621bdc2468d45185b1d8c55d4bdf96de0d9c1b4824102022a1a5b7cb131eba) (ReplayFast.packedGroup 6 0x116c2e58d2093bb019400a89dc9aab1a6c6aa4d338d3634ca616cc2d1571355637886d49a8f045c2db4d418b9a07647e889949a2709541bc493f81aa0e4c49f41e583c607940c8804f02a10b262df85630de2123422d855505923052672cffb16f133860328017003200544c04cab89ba137c289847c9937070c5c64c89889e1372638c307010930ee08f85b6810b01940424be78f6a2f9a536c7b314d9206e37c881a83f309ac0fc4c398f6a37a261bc7411f5902c619a80b0901f0e3481f4787871235523c2c7b5101d18a63c280930f0d189631280730c512f9e2b58e0a979b15947b84bcb8f6a3382538c5cf1e8529b637e903494d31ed480740238052008a532c03d1f71298619a81f894bb00ec7444a518f6636ea526c7b71c5929264f18e30948b1a748034a3d8f6e2f2a4d6c5c3135928e61c88ff093eb1ed47cf49bd8dfe3dba4d8c7b51ecd26563db8c3a8a9f172c2a7492b887a37d2480c6f71fb123c634e8c36902f1dcc3f540138f6a004a0d8c09f03611d263db8c388ccb1edc75444bf8f6a2652212c43b1f4509c629c8664824f030c79a40a780ca005c00a80191255029640b80a180ca005400c80170599025e55282591675021e0328c70810b005c4de408396163b3458c406580ca29340938a611a82021c0428083014a3bfc0508097072629b46728a38812f029c0938a6100ca29345368bcd14a2021c0428083014a3bfc0508ce51472035404b88a304e20d02053c0a714e109c604380850106029477f83d31491025e0508087010a020c0528eff00ca29340938a61040a1b2c227847314a209c404b833b067229b404380850106029477f87b7097e29746728c9b147228f42e6831b084a233c4c7427194e2228c053cbc11955025e050812714c2019452682050d9611cc52886c911e229a4227873f14da021c0428083014a3bfc75387b7097e297410289f5012e26c46728c9b147228f42e681d901aa3fc418d842510a6233c4b8813b02823d7c0d682711d6635443b38dd6814329b452280a500ca29340938a61014e02845e68749040a1b244788a69120228e482384df075a120451e831b17ce299437c8c891993253c6754be7824e29845228749040a1b245388b758fae2f2252ac85b12292406094812714c229143a482050d9229c405287d720211d2625f8a5d024e29845388087010a020c0328a4d179a294448087490bee40a2480c087010a020c0528eff024e29840328a4d179a29443db88a700ce0f4c68947499a8e12fc52e812714c2021c0428083014a3bfc0328a4d179a29443db8323070a24e45ba8a3901aa07644808be70cfa214c2b1863102761d2452a4b759a8e021c0428083014a3bfc0938a6100ca29345e68a510f6e12fc52e80a70142411c27084df075a113c2408a3d1b8e29946648a550ac62dd46b74dc78636021c0428083014a3bfc19183850df2090413a888916be328a6a3c4bf14ba049c5308065149a2f3452880a7014216fc2e684df14aa28e424084a51ba629941d68a3d0df2090420287691af533960328a4d024e29845edc3a51ba524066328be1010e021404180a51dfe12fc52e8ee9179510966328be1010e021404180a51dfe12fc52e89f5012e26c42c7858b0f5e18043018bdb068d029653680a5147a1094480838b1489334e6e38378884b29b467289a11a8e25142128e7914ca240452280a5147a09040328a4d014e028426f84810db21a8c6698a689cf3109453280a50df228f2212c901024e29840328a4d199210926a3c065149a049c5308d418e2629b2655c4bf19562972212cdd314aa0eac51c812714c201945268bcd14a229146a084bf14ba04040ec863d084a3b32672cce5148a12fc52e80850106021c53887cb0f2a29626a0c065149a049c53084bf14ba29b45e68a510b9a28e468fc3ab1ba533964808a6c998f1fe43f24c898e7e23c46a3879a9203049c5308065149a0e7c6e94069803608944be4067870a3392032c065096a12fc52e80850106021c536806714ca30a437b876914e21f2c6558a590cce268431b85a3128a3d842da8a5480cf049c530806500d211b403384b5097e0214041808719121c1c3648cc70fee1f243e587890cce2fe437384ad03fa41844804cc7998e019c64487e514e1331e25f8cc719df1f6c3fb4cc7824e2f245304069897e29742aa8a510b9629c425f8a5d010a020c04387c90f9629a452c87650c6e17dc635867a80cf29b4033806911e21d7c3eb812714c2019435f87bc80cb29b425f8a5d024e298403286c70aaa019c03488f10ebe29a439f8cc714ca1bdc3b184bf14ba021404180870f3225bc5e08e78998f049c53080650d8e23c43658085010e331c67787890dce09fc3e14cef824e298436388f10d9602140438e8103fa1e243734cc7824e298403286c70e7e1b2c10284bf14ba347c51e8703063632744b98c7b191e31dc51c4c8f808e0e5c13e4065824e2984377806514aa29b438a8707147a299424684bf14ba15542e2863d0ed23d344b78d3091e3049c530875114e10ef65e28c7c84f304641ce837c8477006c07740658dde049c53084bf14ba155453687150e0e28f4532806512e60ef2051c76d1e190196536812714c21c5451e8065071628f42d083971d7901963778a6d024e298438a87070b4232242cb8065128a23bc4598c7b10aa))))) (q (q (q (ReplayFast.packedGroup 6 0xfdc22786ef228e18c48a4cc21225744ac59b51478dde17cc2da91470d221a4c3dd818b01860df28a3cccb18a545160af8ae8a28711ec23f801d13e1450626a851308fd44fe0c5869287e701cc03a83f2a207133c223847a82df1f4c881911b002e0c04043816f227b1b0c101512795f62d0459e8b19151a2b54415c1011055446e0e381bf224e17ca0b7c7cf06020c14047816f2206006c22786ef1aba446c10182050f9618c41fb87ed1342251c59b9129a2521ada89dc3732271446e88d85f2a2731fdc3e051378f6a1ae289ad129166d44ce3b2806e82df1f4c0b75131855a080a897d123225b2cdc5a08c37154d44ae35991298e822d0288eca9f16622ccc5668817129234920b7d10302de1b0c88e91278f9e3572892c7ed0fd61da487d451183f22af20b7d1030a22133c00f844f08fa0fc488f8073223a006c0b785f30f9e005c1848c0107ee332c3e591230c6208143778c210d722cda610cc211285448e59b87b31615448640c908c8a23007c23d84770d86144488ed11d223f071c0df85f2a23b005c04383010405446e0c685989b932ba459b8dc9157d06360c6816ea2331f3c87b511795722ac455a8ca52225445657c8b170b8a2cb2762cec50b69444e55c8ab11576240455651119e4e3a8a887c15102a60644079510d8d461b5a885cb2915c62ae47948a86a2132c1c3518b04a0e741cc54e510795b6158c56c5105899e16d2881c7d32203024c048841ea1ff2ccc5888b311fb22bca845c3a9211543de87b8afa88472cdc59e8aa715aa2afc1918422a1fb2c6431e8b2ea1e343c458850fb965218f458950f99cbe423287bcb1916822cbc59e8ca51201314e58c8b41166e2c2c59787410f661acc6298ca69997332c59986a3166143d658b863d165943ce62986b2a1e318f459350ef86a60d641d380f0a1db43b48778a7d0b8e2c02877c5bf0b862a0a876cb0f15fa173453f50eb8a2611da874cfad0d25439e5bf83669deb005477a4421860a1082206c1551ba20152205c40b081a2d42872c23f0eee1b5a871c5130a321a625b1c7b316c5438665d85890aca2c32864c2532191437e10f8b928a5b34a440087990a5a130286ecb4b01d6166428c861f001e436e113835a903f075c0ec881e9d533aa421950d98e161b9a719c15d1c65429e25290a6a1af1c2480350d58f0a1d047d550d38bee2652868c59b13fa03ba867c6850b2d43362548044a1970e8402a814ca1931c2c37450c78aba1a62862c11d0b6d3c6678c8380862b0b0c18a827c9dab074c76a50c38f061e044ee50c1843242fe43b8824a17b12a425580150089008600c8015002e008285dc39b183942e613089c10b7942de14b829505a60c7285ac39b1a2542ce8598199208e03c2859d0af01e242c66178076a15f01cc0c890aaa15b0fcc0398193033642ae2ae8692a15325f407880710461429e38886eaa14b14cc25650a3a08e1662850c05502a53d9e1168fc30d9931ae25085ba85d707a417582b91ecd1dee635867e8ef31dec3bc509f81ce0d5284ec5990b2e065c28d80769ecf092c7b38216a13710b46368342a1330e941d18050a12f1c6484ac3a30f853e9634c8fa50d2139c62fb845b1ce237a2849c26106f1424610f86caa11f1dcc69d8b66a11b0c6c7af508b843a0d4a844cf011cbe1e52608c4bf0f6a1a6c6084e418dce39043745087855e005a842c25f04a21c7a841c1e10d2540e62748b6a87630d4c1d883589f0312343238aee858f0b1c81c42c385863e027c5c38b065a08e46514f0f9e1e2cb2032c0651f153ede0328fb69f8701947e14fe380ca3f8a7e5c0651f95003e032800e93c301944f0475780ca1d5a4e8c06513a1273603289cc938301944e0401780ca005a00ac0650029006603280188c3f019430f461d80ca1872028c06500a1014e0328052971b01945c6407780ca01da667ceb9164918961d08cce8c2b1a14312461180ca18543088076a10315ac3198c14a0ff064c7df506f81d641ba83ec3a11cf903261c980c8a0f70b6c1ac4ef580ca006477a50798ffe2da41938a38a0ef019430f875ea0eb01941158faf0d96146c7e150739596090459450718f5232326bec7a50ed21bdc6be45158d2a1a5c28a855c87cb01941f2506f9f7e0d5c16c819b07e541b616e82db06b53bde03280191ded326e032837d0dd2326c373506b8b6e41a605f812098eb31d477c4423870e090437a869b0f6a084435c8943129a2d7c40288ad06ce09d42118342a0cf0c1c131504780ca185c30d8076a07f171460a50358fe2252468450298ed2410c42f500f880a1fc2420c8411091401e03284731dca1b1c36589fd0a3a0b6c03b4ca592aa268c3b48ca49a87090437d86d8905712342e489011a8616ba27ac539089613d20acc70f0dcd03365b487ff019a05644154baf8e222eba7fdc11d07013fc610f8d729fa3023c04984ad1f7300740914dbb837a36ea7d6c19103c13e8e3218b509f3f1c243734f7183221a4a7b7c4a10b693d9e43e88729e8721dc10c4f3582360222774c3831bb93af647f8eca9d67103c195836e9d53074462a4be3808e2f8a705c45b1c153a2613086e69cf323fc4cf87f29c6302a43fe4e2d8a7e021a705c6f3135d37d6555832b155137a62df86330cf532661c28c989baf2b841088a929b8f0e141c88a909b77030c0b74d218dfa) (q (ReplayFast.packedGroup 6 0x307c1cf835701d603943e78c310fee0a948f591f702450a963e785ef04e235742da82a49e4f3a8c3618f270f9e48348b9871522d5484e84791eca4231eec1d28fa4a41b1c5438386c32419483e3189126a23f447c2db520d8dde0fcc1a9839f2351482e5988aa1097e2ae2415cad710562b8a904c31f05bd20ae56d8a79158220ac572510387f22b3a731ce6315da440c57e520786b20d4c1d580f0a40b12046754d6b848235aa691cb3d16322cbc6918afaa407397c68e51a9a2ea25248d452019cfa23228ffc379028a0e028fec3ff15ad47ee3f691a10ee647b28fcc53f095d47de32a91511aba14e42da4a35946a32dc57251f5818e0d6234acfad0d2947ce5728a61157547c631885f28187030c02051efa3461faa8f6c3ff15c547ae0e281bd0be547168e287e8a3d30e6c1a951e796522edc57851e59626330454351e3962a330454451e18f420b043cc51df94fa39dc54b51dd962e2c242e18a8aa3b740f45504e559caa26fa83cd07916a1476656d8ac707f22dba8ebcac3182a2b3a8eacb0515fa2c0481f8aeaa3a7388452d50bfa17e08528e8c6b70f36473e18d8a9ea39b0cac56951cb848e041c53251c9817e01028e3cae116b62b328e2c76923872b8c5108ace849f093c10151c196322c2c55f8c23151946fe10d8202a37b023c3c551bb844e0d4a4f8c9f1157940de81b839b06f20a041288043017e462a600c53d1ab90b361668c01227e196432b8016a3732cd43da8abca36f101456051b58b7202fc4dc4df5902a3b3a060c0c106b135866b08df4a3672c5459591a118f946c61bd83790082096c4ee51af881e2b128d6cb2d15161734584501795d2103c56a499d82aa267480b8150a357135434851a995d22cf45a08ad50ee62d6a8d3cae115ca457c34e86b8836b17cc34981b522a146961ff8ae0a3470ffc57451a187fe2b928cfc211157d4676304892282df1f4c0b7519b8ed21d9459c45458cae15128ccc5b50b72197c4ee519796322afc56a8787151946460e189dc82df1f3c0b7437195722ab48c88ab082df05bc2f68370a3273134409460f8c1e01da888cb0b0ac62c621b8c3710d861bbc888846708da1f2c75187070e2a464c8b7519595b22984557519387ee106c1cf88c91cfe463e8c78afb16322cf48c8c48d1af9463e5a08b0b15f62c6459e8773091a158c6bf8f7ea30b021c37651818332066c1ac511186e205bc88886090c264604383847307ee461487b85b50902463457d8d7d1679463638a9144a3170e6c1ab518995b6040453c518796822bec58c8901167944461b886c302de146488851838656206a896c39d06ad0dc63e78370837f070c0df80c501110dc60b785ed02de44b4309860923060dc438c8dc9230b106c894c7f718610dc68c1912902de14647cc912d0c26182420f841b0fee02443e0878906e20e8c376871ca30705bc89691818c262d0a894c16f0a323e6489685b50c26182418483052252119437690f6a2ff1fdc612512982de44b430485191f3216d43088613089e1bbc23c8b430e1a106c17d830107ee1fdc618912507de268416f8b37128e0814894517d87a245ee5748ad5167a3864553512d8f9605bc28c847f089e448c5a18719225944ae62e912a82df1f3c0b7517987ca0d620b7c7d302dd45de4a48816a2eb2d0456a8b3d1a4a2a9a8b9cb0b0f6e2afa8a6d173229a2ac28b9cd6114c22b948838ac115c6206c549514d95562aa455d8aaf151e453455c4fff95c63ffc54940a18f1202828b8cae70a231444552516b95d2298455f511b8b6e446c2da513b8ed22b8a88fcdbb0be52dbe5638b6f153142ae5948b2b1596349454e416f8f9605ba2f8cae7157a0c941e3416fa23e107c0b782fb060217c436190ab08da11d4045859901ca038c1f782df00ed42ae8558631223e107c2f88b430e0e1c54389913b22d545be5748b0b157e45b63db8a60a2d72c2c58c8afb167a158c2e08d1aa2770c1420d865522762ec48b25169a0760df2855d11f083e024c6ae85f30f9603042cc90aa800b00144db511f8122357488f50ab883617c4361816f083e024c18483051aba17cc855801d01860df42db91570dda2d0c3898f2721ee1eec2898690a2cf0c941e983c6a157107c0498d5d060a0c24045818b088e119c23586ed0b6a42ac87b516595d22c2c55f87b702bd17c63e987cb0be1458e812859920d2039486685b8a2c31c3c87b515f9bae2aaa62fcc5f1c5d457666a87f2a2b712344d75155966e1ed455f51538b6e16d44ee911b823a129c02245f18be2446c0b783f7089e1bbc20f841b01260c2418291530c62455432a915716861bb4665915b22932cdc55f87b52291456e2cc8bb1204a03940915157899e453a8aac0930fee19a48aa91570e364566612871ca2af133c23285b9023a022a8aac7f7089e2d0c618870f166e2d0455f8aa70f6a30da88dc0912235454e2f88093011e35748a8c5f3018216628a7c4470959451e5a08773167917c63e985f0a287158c6a250058e1e4012881c5cb161d27c61c28ad28be3451c8a0910307e2453c0df85f1228627c42a28ea30e1a18a24f8c019002a27c423e514fa28e0fc46b885f298a72cdc5a0869d18a506363d98b34818303040c6514d8656158c40d5147a28e3a8a8a5c9a1128e44aa8a3c41b22060c1418486ed19961f2c891914107e2) (ReplayFast.packedGroup 6 0x443250ecb010aaa2baa2a2ca9704822b12050c0c10c12184c0a185190a8a3e642da87cf0fa6028423290f68a8b11b48cf44d58d362eda23fc045008216ea23ec7070e1a11fa224cc3f157106366af8aaf0f662ada0c5cad7152a2bd46b58ac282df063458441438bda03060b7919f003a007c22484471d461f3c3e581430be61f4c2a2818b0182485488291988183111c224801d0d86119c383847d018247ac5fa90f683171f4c2f9818b0d2616d426a85130aba450404880930d861c1c38a80c104ca45cc8a6838106f20e9450e45458892007c3e9801d0316111c23684650b6a11a42a291610e3a4544048808f23d61e248028c1f1e4d1516907869282871f4c318919f0f9e3a8c0b7844f0dde314c049808f0a8a050c334904322464854386914aa0871bbc36187070e2a11f48d48dbb873e480223ec71522c9050e2a28c530c62007c00e844f0caa050c23e8719225d11f68919141226a113c377847f08fa1c3c6dd89a11f1d36ee665921a88fb01d438e823100e60fcc903847c8287119c32a86310e0e050c7c7454598a6023c0498631088e007c00e844f08da11946dd86690b7215143fb87c11fbe0e8c0904545811e1bbc38e854504c21bb47b2876122aa48648d187ee8a8b458c8aa91350a8936ee232846d0c621bbc32a8dbb0e1e410a6ddd13516822a9c8d1898b166d314e22786ef0cae36ec90f8c52a3331bbc2278c53a332314a90fc65f0cc200628ccc70708ce43da6ddc657088e007c00e846d08ca46648b087f7243a1c748028e1f1432307c6dd521d8a861e2232bc6570cb2006290ad13516822bec5858b37242a2cba90dc947128a1acc87f5219a26a26844a38b37243228a455d5219945215ec55151998cc24662821cb4115f62cf458c91a30ee6410c674418f95e62c0c2e78a848183063c060521787f22b828fdd1fb0fd1450e24685c12285485634e876514d9484e5578211152d482665b91a6a3e3101456951d198f22b328d8c5631829469e63c8ad0a33f1f4c050519d9a561fa28a5cccb2336452c3f451578ac6391a8a4c40515a144fe65b87651b4d44ce1548202a263467c553511d880a2b3a845d1d7158d40de56684052239133e00b825b07e344c400b4143934225148c340a18f9609c4751816f07e2050c267870f01423722793c7cf1b774554262c15f23e62b845498aab0eca4352050c70d1eb211e403985190e1e113c3778599204a03943e78dbb223e198432f89b90c62028412e8f65024216e42408a35134223bc57d8aa7151a2cbc2aa8047098936ee2cc87cf226a03948128a1d183e2ba457d8ad5168244cc5974bcb8eca2b9250ed1eb0245248e89a87f718622cdc553901713162d022f7c0931439133e0a18ea307e209c40b7844f0bde3d6423c851912461fdc38e86ef0b321f041d68f1523e2133a491cf5908f201cc28c871d0b3240943e79037242a43da2f7cea30e32050c1388dc902861fdc751871904e230c4258cb3d166e2a9c56a82cd8ed220520a1cea307e209c40b7844f0dde46740a1870d0e1e3d6423c80730a261f3c0da84b10c62195c32c915701420b3423ed1550f9e44d438786ef08fa151651691f31342251c8d38a2914c22ada23ed21121250b367ca87cf036a195c32c80a10c6244d479380e5059a022c3b08d73040a28b44d089a3128e34a48e841439d460fc47ca8271233a113c37781431eb211e438e8513036a18c432b865919c211f4267c7cf1996468c8a4447d81ca022c1f9908a88f72f2c4cf414388f63a8c38c84d507e23e54138919d02de050c07181910d321a4c3dd86570cb233840458f1723ed050e1388ea30e3211ec8aa84d507e23e548ce816f089e1f3c90985ef227e46ac34987bb02860dec8fb447b9d460fc47ca80e501da09c48ce90250e321354267816f0dde3e943dd87cf0c5244fc2a281b50cb246c48d443f184e23a8c891847b0e3248248a292091d4609c423d870d0e3211f403983f12282248c891816f089e36ec8fb52138dde46a46ddc6ef24221f3c1bc837b199608d46dd85f30c6247cc9099148a41b2b34207911ca4133a8c138847b0e1a1c640b786ef08fa3c9c8c6c7cf23513c9e03a839f1eca41141f9835284e31f2c1384e539c9e2a42138cea30e2a1c1c361844f1e4e09c42ca8e53231a47de6b08ae9167a2a9c55f8ad5202e09043b48b5b070e335a8c6c6090e261c5438386ef0f9e17b487b8e7f0b6a12048c687a523362cbc59e8afb154e2a3436a85550ba2255c5d48e2ea2fb468c6be4e538c121fdc618917d06b112c632a81b4854b2a3c5b88aa884e33a8c38a87070dde1f3c8d48ea30e0e1c5479382a50d861c4c23a87cf07de05bc2cc92091e2a12c48fb87f70f820e0c13885f30c622ba45538abf1f1e397c729427184e217bc2da51f798c6047c8fb44b18e0e18a438990f709624832904c0e901be0e948ff807700863c5c1009208a41b166423a87131e2a44fc90785f30a8a19647d686990f760dec05f91b0a27f35742f78531812214c487442a59e4e3a8c38987070d8605bc152920d0f9e1c4c3838599204a03b489f9215a23e198432f9069095e16e289fc71308ea483c383913f21ed483e2ae80910a6a454289fc59901ca40943838713241e44fa906cea30e0e1c4c79382710f9e3574048853b0a6216d42cc902501da078434990f6854b))) (q (q (ReplayFast.packedGroup 6 0x6540f0c1b703c1361e1ca80108adf1a6c45888b5116623fc4aa89a10ada15bc8b186bd1b0e2dfa81ecb2f15d20f4c81e8a8d075a0e948bd503d87a60c941c181d9149a03541fc834515aa31941d188cf207a2a9a935c32b11fe22c440752699c2a267a933c06f0f85499616c8076a4c70eb43e152619e062a4292fc01f046501ae195806a87b31a6c22d83d8a4bb20042654d57891a15546ab525b95c22a4c55590d515c9496655b8741157501be3e5806ea4af04747f54f4d9e9a25bc3d0520f95d61edc55651a987a62e628b7cae1156e2c0c5938a8507fe29321ecc3d90b11262e3a0898aa28b2b8454982cd158144665938a9d059a2b2a037c06f1679382e90781b496df2fd45c08b6e915f0e1c1ca8a76859322bc6b640a393ba0054887406f9d4601bc38a900501461bbc1648e0b0b6e166c3e780bf21a239fc8d44e0b9d4601bc38a80a322dd37260af8aaa85933a8c0378713200a0b2423e911885933a8c037871301461bbc8b98ae916162bec58c8abf064a12342b18f7f1e6501be75182c901464554037871924ae4512037c2c91b9216dc05186ef0f9e1d6c89a80c108fa166c05f90d11cfe2ba457d876900dd372675182c90146382c38c8dc924af11f406092538f9e1d6a88dcb810f0d44161fc91049c170b240519155166e2bec58c869b091a261c4a88ca518ba2cbc050847c8593494c3368ea322361c6405191550dde175c3e79135059216d42408b3716162bec3b48e0aa4a73a8c88d871924631f3c90a51bd88b63e8288dc0a3216745548b550ad812246f2691cae916162cbc5468abf23462932164c9ef14de2cdc5858afb16321da416440a381463a8c3e786ef1a461c548d440a39d4642b41d480a30f9e1d6c060847d227142b669186ef2319348e0518ea3073e348c8028f670c22165a691cea31a46028a7ddc2651ec9348e3e7875b018211f489440a39d46028c38a86ef0f9e46a43e78b410d461da475180a30e2a2a9c3898afb161648c4377839f1cfe348c5468069045a011c2e78feb023a42b4597855524a23eea856ce7f073e446c85690b306a93eee7dd86d4a4631f3c75180a30e2a1c4c3778b0b16322bec5a091870ac6170424686a312ae227c2d680f52462456e5d88c1f046a0fdc8bb8b6681473a8c89180a3166e2c2c3b4915b0e322bec3e791351c16494624085b4a2b72cdc34d80a30ed22ba475191230dde2a9c3e785b7226a16d407a84811aaa25444ac8c5d11721ad41028d2324a62b52691c39f24a118168e489988147448c0518b0b16322cdc53789ef0cda3a8c37785d70ed20b2457d8719154e1f3c89a8b412346262a164c56308b6170426a915b12a21d343a586048147448c75186ef166e2c2c051871924ae2a9a051cb2f163216fc2b1869b14de28cc4f78afb08b612342aa82c91a46355c31d863f11da23ac62e8ba517461acc26a82c50145495e34d8b2f21fa1da43f489a10b462514041885f16e203d411a8bb115a948b600a922c99230814648499d81d60eac4ce485d88b60d541a980c7040a217292ac1fd008531be2468c6ea4a7090475952519cfe2322302cbe10c0a32ea927c01d024149368d78ad88c0b18142c7523195d22bec553923115a93c36574832b15a918160c2860499d3172c2aa8b3b0ec61a8c5358a2f13d62c5c674848d0ac6255c4a28d45175224f44b9863f0c7613243d0855123c2207c1898f0d0d05492e1fc8a4ca493257c4b74ffd820e033c7fe4eab9d562c5a923ccbf1525491656f8ad9155624fc53c524396722b446b58aa2a4832cac0ec8a88a31708ac8c5523f8ec62c4a5bcc3f916f12e9e216842f05c606845d3523d95962b14554899514ed48ee55b869b157148e611391e8a46f150429e844d011928c63518a30a46b06e40e18152a4670e0c1be5231891a35ac5c08d42a45f0cac47f522d802e0064493522b95e62cc458191b1162134265718adb15ae441c60a411382260102172c9551a521db468482e50f3548a60d181daa44f2684912c8b3101d235e46b88169c8b385472252239292261a910c40718a9487e14d89611721486e16c82d5051d48664b08a44a0db41b4308520787c61842497c5470f411816031892f0c093a3e7478ae8a40306440c98354a3df0c9441e497f803225fa8cfc01b01e1466656f83251569463e5c58aaa992b162c2c480d7192945d623e917487c70f8c8dd5175969628528b1c77d092a1b528b0c09b013a10ca77bc0151ded453629186d4827703d409d514b847e1dfc6844cdd807a00ec36c40a18dde113c66e80a0a2833a4c0eb8682a25f2a7c5b88acca257047424e804480df2b540378b2e9ecf01d47b351058656459c64c81a901662dfa87bc96513451d4e36087531f850d6e073835a99931a9436a45258a4a14a46644575801a15d2821c1af034e04fa802c6bf01413c9e59e8ad50ed2403a6afc7ed0fd21da488e4c5392aa45d261fcafb091a2c62491c419082e005a307cceb1681182e305860e8ee702ac06c447d8c12165a138c5c11c85050e3b98d4481831bbc22780c10a32050c0508ea30e0e1c3c23e8f990c2618242da87d30f9e248c8aa9219165e2c648d18c7c81431f2c05082712246113c37787d30f9e332c8cd912b133e47ba138c7cb01421f4c1388467088e050c2da87cf0dde468c8c74bf595322c4c58a8ac70482) (ReplayFast.packedGroup 6 0x25146948d5526274c3459c53119662423c599530f96562bdc54486b11545344e20b8d12a2ef45dc675530d95424c2e3a08d8ca6130e141c58a8e99070e146415307959a1d04568530584521b3a981c681189a3672980caa9159624fc53b47f18fe244743f88d9d22914bfe11486c89b9b0bf414b4c95810e0df2020c04100860df2024c45b0b961554536874b0e9a45044a3890f11de2e8c265820b0092373464a4cd799ae1faa809c90f10ca1624197832d20254bf68cd87eaa5f72cc454f86f9206d1fc68cd87f0a5f30ea438c90b6a5ef01cc038875ea5eb1c5493f50198dee4062979ce6317b643b2978c3271c2d3d4e7a98682a5df0f7462a440188020c4c21952eb8aaa4baa976cad517b62bea975c9ed0f414ba63d68ca29993124c66452e7872607643408797086a10cc1ee83df2443102491052e58f3634fc21a52e3820a200a970c60325bf075433e5141927225cc3d083131f56190c3208b51228227b27d5c9a112e624e47d58680a5ab074434052d38e9a31527d5c7f108521e82017c7691f561d343a5831b07221bc434d894718f6251489b802f130e458c353843908be2374470882d0ffa018c204832907be426a7d5cfab19bd33d63b1855512021bdc67a404d921e2154453804ca5970c4c3cd52c58e32498a035c7d300d5472e1c288b30b4640846b68369239616a2957c7130f8d3b7676e92b2a5030e2c6514edd9dba4abc3e58b3d25aa3ff43188b8b1342168c4a29281073e374c9698afd25962baa940cffd0c622c2c58c8b8b1342168c459909d15aa2bec3899280a55f4b1476e87cb16324b3c957856322463ff4318866d171626844d185a310ca34a484e8333066227bc5198b3715f61da493786f1092a124c61387ff154e241418d8d8d25bb1e843a585569bfb0cac6fe52db8e2e41d2035c06b1d454b66115928325af0a6414a82f904d131be3e48ae880d74b1403592b28f8b1f2c3fb46699032423453a45ef9342168c766406ba53201ac95743bd87521f12041ca851b422b32035cffd0f9617bc6b88abf00d6307c07a8b19165e468c1de808280d718c40358c6f0cd22b545538b8b19aa35aa637c3ff16322cbc57d856318dd01ae8768b1915aa01ac54652c78de236344a78b70a5334b1c94c52d58d463cca969cb19213a2bea968cbc521394b3e34d8b36a5334a6495952cb8ed24b2a94cc7cb25314b3638c87bca5971bdc5db5299a53218c419a917316162c642b183ff1c2a267c3f987cf228d4b265318a84a58f1f2c59e86a30f963cca962c7cb16794b0e3e58b18a5831f2c6704669809e1c646ec8669038a06ec6d25269a4d22e2a95fc763251525b600a8019002e25b295ecfb500494aee1d68d929c570e140338345041638aa95cc763160d4ade63684bea56b1c6480552b38f962ba2958c3d3064a298c25f8a72a55f1f2c58552578a2e157a8e0cc550d010d263db8821104a1ff443b80cf068a0d241c8821684271d341098ba0809b1edc0264e718b7e39c26abc5631aad1ac62e886b0903f0c8c40f51b18036495a012c09b0049135637984d4a1cf1be469250dd874e437216ec06505b93f4e1b48109020e439a026c3930099381e3db8e06819b159c0664c958f6e3252611c7b7184539c62b18e709aaf172c6ab42c9870a0b22637c5c518dd31d68b991c0977b1bd463a464f8c9e2ef2672c5cb1fa5115624a8454903f1edc67242e58de20b920dac60903690096012881e9faf158c7eb50af833242ba206cdd3081937be3018dee9a4f1ed46934d638b7e358a396c6fb0e5907e619a81f894c71edc531514b8dea452a6c3c5cf1b0d439635190e4a197432c0a7493f8b9a24fa6f4c5f71bd132661918c989f8b0edc7e2509d8b8246c216ec2dd21394ab62b290d2a0ef147483b50818b8a42024e0c261138113fe309859689df13fc2774fe98b2a3fa2032c2dd00c94a8e5b4882116a24a8c3fe52ab8136027421a52a98ea21b22953c63f254b074433e52a38eda4a8612186d6a53f1db417786d6a53b101c3bf87f0a21b1ddc123910ca53718f46ce52998f962d0c7fec7cb1ff93e8e7498fa2a52f47f45788aad149a29ea94acaf1155a3cac53d529387a6019a948c3ff1a3a3a6c8b3528f8f6e38528f2d1e5159d4a3657e8a7d22f62b12895c5b7225616d2945c74114d93abe5628aa915963abc53b4da39b462bf27fec06f1ffa16d424087c30b6e0e0c07a928b073e0ea43e7919b251a34744d088b31e062b52946cae315822a4c20282410df235ea945c06f0f8645cc94583a322d54a2e03787c322e64a2c1d6916aa51745cc8d4cae9167a2afc8d18a8d15aa46a4747503da2e62c2c81e8abea5131bdc37c8a94a50f2b546b58aa6a50b08ac8f45283844a3f2a672c0d5071233925b7cb1315321be45b74ffd80de2ba459e8ffd0ed234744d088b325022f5c56a52819ad62f745534ffd967a2c645858ae900de45cc55f832507a63ff47a88a8d14c6228c5e08e8e9ffb2ba455f83d3064a45cc5858563167a28cc56a83f9070a3ff474781f91342269c4538865103235647da87faa4ff08ac1d48fca984703542e1890f114e308c7338340a4fb0e141c68a74a4f708945c95279875a1efa93bca7d07fe49d67958e5f18f949ce62a8682a4e30eb46e9526f8ed228144c3526d873e1efa8bdc32b071a2de2348c6970d22)) (q (ReplayFast.packedGroup 6 0x45844f68b6907aa10b29d2c3d516d14e8e383932ca74300e46ad4edf8e1e3b7a9cfca731b422a429cec3a5132d4e6e7c48c9ca7332b7c2df8adaa72f0c6c55353959cd22b7a94cc79b0e660c3494c539396522c04578909d161d4e465938a85153e473c4c74c8595be321453c5217966e3be4553507ba42e2ada032c06520f54b3e59e92cf0da9424638b9090a71f2d045188b3c9a4b08943664b95950e29dc6928a728a1710945ca84ee8a0b142c282867aa69b2d0434e8b36a42f2b3490b934ca71b2b5c57084d515b54e2e1168e48a7131cfc7d75387961e135459353858f5e0f1a9c1c39d06f54e0643a8b50a6e34dc455f537f84461b229bec3a720e94dee57c86fd16694de665f8aa6a6ef45ec56a53758d7e03029b9cac31fb62a529b8d16715d14dbe12b90d8a6db075c217536b84b242da98fd155154e2cdc5748abf063608441e98fb1864a426a6e6cfb10cbd06561c88a728323078c0c881950b3131c698f8c711b9941b681280eb075641b41d58b4b01821f0a9b4ccff0d013d362e2848d0aaa3d321f1c3a907c5253e4a7901aa417482c571536788da3a027fcc48d04820e3c0808ff91a853b7e3c18ede895b12b4996422f97263a04117807508ed4d9612c83a31936363a9b1cad70e062a4a9b0c70f04b20e8c0ac86e9171a363a854d0a91331392e56d8ad9220e2b047258a78a6bf2cdc9aecaa715f62cbc3588a8ca6b72a5c5758b030d6229f29acc3ab132d480690081e2a5171a749455121952a448453d53579166320a9aac40515a94d4e82f8abea6a314fc2a186e4a69f0bf417c86e686071a243de42ff85fe0c0c373534d96222b343c38a84a69712ac2da46bb928e1aec19d8864a6734ce456a53498eca2bda9a3c4cd0d250fd603983f4a68b4cb40438b8d0dcd4d0e1848788a6831d943a0869d267f1cc487b87ea8087010c02286e8a67b2bb45788ca715ed4cee93e9330a673101498e53378dd21b941838788a66b1c3c12b86e8a6671d945835331880a335a996c6e918e21b9229ec70f095a2e3c99645398a7a14e4372532f8dce1504374532d895a010c374532ba65649a64ee9268a6570e8c6894ffd809e0eb48874edd80923b7432a87d31ff94ca63518732a64f1be465f4363967a2a9c56a8b4106c62524873531d966e2a9c4c58b40a6332cf456a8abf154e1da498483232603090466b52e7864637ea95ed319166d4ad6120876919ad4a6614d830aa52f007c7404edd80921f4c94c8edca50f3f7c38e87bca4d30e8c5fd808706f5491637b9176a4631b2c16d86c686c7466c1b1520d875a37428e1d20d15c147063e59214a31b0e2466b5165928a2dc281ec9e71456299c5b5502993be288c52f8b6a8ebf14743af4efb957e2b541918abf15aa2a34757c3891479325608c83a5192a39f26cdcd9b15bd383651689a11166364a6cdcacb1ad62a726c9d28715d11f1e59e8b370d361f1a64cc11f13b92e9e4dc81211b351f1e3798ba28f8b03540a047978f2e2bac2e68a7a8f2f172c2e88a7c8587076454640498092459416187cb09610b0e16187130af119862e681d90d021e5c219465f89be1374289855e8af31f143de42c38fa6459402492890f96463205dcacd1ad62a7a035ca9315c220545604049a2ca1f4c7fe863100d6012438c8c271ac24b148e289a1134e215445388b3128a20642ba80bb22de043c16140bb8fa645940358049184e4b147fe86610cbe18c46e99011070602ec3fb42c39ac20b0c98e8987090216e407a8c8d260102ee6b091c51342229c05d857595be2c045418ab507a6298a05dd1c5134e20644d2893d133e22fc4d085d70f920b0c05d931c8587493453e8aaf1e522b6205dc8a71ac202ec2e68a7914ea2a243db83d31c8e15e41a240bb916621546b0800501761edc5018aab14ea3bfc55485751a6e0764170900307aa470205dc0bb25c2474c42a8005116635840ec8f1d0d02153416183ff1e563abc2198a03200627b2161c1d90d02153478e92e123a6215400289451166229c6b08a0b15562b945609245147a4b9c75886a3080a400c07c82c3254502ee42a80051166358453c8a7513f629dc54483ff07a6362c6ee8c991a6e3ac47238efb01760914706457595563c0453a40498f96175c03587d31ffa18c48b2804900a648c43fb843f207a364a024c7f704d6168409483ad257622f43e38b2f242a1bbc39180488a9f29f41c68ac4887f1c541d492d880cf4a5c56b4049831a012458289cf142649345818ac5155e2b6434d90290ed249a412292911a7a10fc05d8574809335840248b31238647b45678af5157226844d289a7070a172c22d8555114e23bc49e88190d02132c2a792bc809335843b492b5171626844cf89a3134a269c45388b311de251445f8d29127a20645f78049155a2adc2e5845b0aaa153c26591e1004a1a02024c3ff0ed20f4c94883c50092314464c80671b3e0e140eb80b305862e9a024c769159a281c4e1804915854ad63b489c71416291c56b8aab15c2012634d8048a2cb4ad43e587f70fa630c48b252b58f961fdc98d92b524614c962048c54a6434c845d8532395ae406c5495321810e307a98fc085216d4c768f68a87157229345715289a5122a843818af4a6370e8c6c9404d8b9a013298ccb41157e435455353179656490473a8680a62b466c3f889a11346) (ReplayFast.packedGroup 6 0x3ab619183d31d5914ae46e88e1105a018c29591e0a8130f942378b4aa6af31e42029305a6ae2682830cacb0c6e2b22761cb2f151a2b5455f8ae908523caa077c0ef0b32166c28c8479003a111c6ed8e87824207142da40ef9d0e18c42da85b7017e4344077844700e611e2743c12f1d0e3b0c4514e87825e1f0c1c180c720c2455455f8053165e2a3456a81d9064610141a38433040a0c341498235194622cc4d08e86a0c32334761cbc11d0f31e456a412fa8121f640974dc58f6a3a1a214c8cd178223444598a2d111e3232097d3050852498ca0487c307461fd40978ec300a60e0c5ee85970b321f2c6e29403088e12ac23c807300ea03bc83086310cce023c18e8293046a1f343e48d61241226844d388b31032328c33754038b7216d40e294029b8b09fca068dc508f15036039807501de006c119530588525024982847508da50342cc94130452087c03b80e31371504e3eb86c8a81b187c3ef92fe825f10a43e183a324c65024097930508e63a643ec8599280f50148345305885250242cb861f0fbe4c12756cead18a104be214926317ba1f0c1d1940907061fd4a0385b90b6e120431887c919961f347698a2d281a504c8cd89a1134a269c063812b025e251449e88190b3250542fa93bd0cfa1b543788b26a82747144d089a7128a2064a0a83ff277a504c69e8ab6a82b2b844c38ae2a82750348e289a7103226844538d61282519be3378aca8fe335843f8540781ea10a49318bdd0f860e8c1c194090fea1f243e68ed39ac2466c769911d9a3a46dc3f54ed39342269c45988190fe3507c646866f955229dc7958ac0885350243fa87150e321eec387940721ba10a408c8e7f169e3a6429f89fd09fe3f1c3338ced083a0a1c1bf44298dde1fd4a0a861f0b2e16642278e9901d203d403b851b01821f246658429233622d4459895513421fc431885b509021b5488e87ea8853466ca0e941f283215544b9896f11de2f043f884290c6219bc76985b4a82b1bbc3fa94150b7216d407a86310f92466c3f889a1134622cc694941d283e5066a0c8ab728362b32a0fcab528362b2aa0cd419193d50765568ac3283710146415419a4b21d0498391491905505e06084fea82b01d47cc941488531fac202914915922b0c9838acb0c6e155489f84290ef5501ea049407282b1f642cb540d950e2a1453c83ff1a79501e38794090f761c6438a8e99280e5034a0a861f0fc646eaa0ad4090e321eec3878e99023a047ca0a85b50fea16640769417001e46ec03b54178a3611a406087cd0082199c82e80931ae150562238c29008a024c82e87cd083d503638c870f1d321c54a03811d281a16d47cc80730c4203bc2cc540d8e2a1c643e5870f1d32501c08f94090f761bbc3fa86310cce024ca0687d90b31504e1c98f2b07a62c9ca08c7b50689503608e805301de01cc0388479063a007c3e68233051e08d43e493112336503ca068a86a81f423c8d09034a81b47b45948ab915c61fbca05ce5f1e51502696687bd0f823f7c38a870f07520e8c8fc94071d333a642db5407a806501604881c5185216d2a01d0690242166400e862108f147e62cd90d1017e00742db91f90b71500608085c71ce53b0e7618bcf16b202fc08d8d790cce37642a18283214d340e3a58d02a7ff08b403b53fd803e07f472053fb84b22eba96fc48709162d525d0c5fb25bd20ce21c8496857b155429186750b4617ec2fc8b91146207c415b843d0bba2da44128c5511ca200c24b8ef1106509b65d0879b20a60af413690be9e1f3c3c58453f996062c742fb8b26a7ef2c9459785f716154fd63cb8af10b9e2a0a9f9c4d300a931ae32d8c6aa7e3319447f89b106820ca43fe83df10414f9e35588fe8f7f1c3c3df4c8989023222146c3a501d641943e18281051a0de49f38154a7df3f0407587e327db003c9f5c46f0b3d4fa6387936490bb1ecc42e53e7a46a48029f2c45b0f6631745f08ebb192332442c753e3997e471e67b8d1c9d4b3adc8e34d5b8f1e23a42b18ea50b52356c0048498a7c31f245a153df893e119c26d475d80ee1d5c3ae53dd96123c3c9ec858ca7b72cec5b38b3ea7b315942b18b0c87f7363c12c8c9a861f0c3c1fd8f5ea0ff1c24363463b88e627f2247c0ed075641fc0aa402592222f844008937099600943414081849621fc44287ff010215b431d848f0b5106960d281a306d14f2e18d8ff327954f5e1d392daa7933fcc3d08523279121ee2ab821510f6241a879c69d0e8243cc65b53d5928e23c28decb0b0dde1c1c3869123226a4d3459b91bd15f54f4e1c68a8aa7a308b436453cf8e163eba9e6c32514c525de00c8015002e25da9e5c1db08654f2618d823d10de10ca1b0c36106cd4f1e3878cb4a6ef2c649bb8a8ca78b34fc84653c3913e16b24a7c94f16e11cd64b08734a7832bd480d8aa0a77f113c2c551afa35e4ee29ded1032215366e6cd8b28a7772b2c9d58368a7732c045578f2914f900c64128821100600c40838f0a9d533fcc75453b786321d143cd4f1387a60c941fd829f1e26393a419c10510654ed612c90d893d300f401c89e9142d0c5e3a283170f3500c641687fd020e00c29d9c1d914f54ec64f68432a75f094c9974a0d941a2a929d6caf908b62cd25abcb0116ae2c9a9d5cadf07f22b2a7fbcad711e22b8231fc63f1fed4ea62a892eaa74f)))) (q (q (ReplayFast.packedGroup 6 0x1162b580448143029c7998021002e005400c8041130a3b742b18a59008b191c68d40438a7a25b400b80150032010c05387690cda005400b80190a7a25b402180a7008a00fc05086ef0cbd010e386804281433ccc010863d0a7a25b433686d10fd226844a380a1128a0342050cf330042005c00c8015008a00fc3d387ab0ac615ac4c289090cbe1c4c4938ce1014213fa068cf330042332431e853d12da005c00a80190082232c17b803513ba02143f484551342267c4d189470b4634a42d58a630dae2e144c18bb11dfe26e44938ded0f6a26c410988ff016a2fec1be87fd1dee0e0c1d2882104224fc40688930937319b400b8019002a011401f89b894c725b4336801700320054022803f0d3648b44dcc7130cbd14f67998021008214f405386f70c7a1da46529439176d14f600b8015003212d479989b90a7a24924dcc017002a006402293a3124e1bf479980210c7a04dc69687e892ef04048118ecc88ff159423f466b9826298a23fc589284e242a051c7c912ed010600a801700323bd44dc8021008225b405185c51e5e25fa051c0a30f823bd2051c47f008225b40518019002e00544dc80210b8a17244bf8931130218647bc85970292438c863447f808225b400c8017002a26e401085c512fe3cbc77a40419dea005c00c8015008a00fc020847f0f76197c4d98ce088ff33840518ef50f96388c05392cd1dee006400b80151136249c3de89dd008a16e4010866b0ed211fc4bf85c71262387c6fa447f8c3246ac2cb40418032005c00a847f0082260a23fc019002e005477a8dd3124e265c05387c30e320b3477b40a39dea005c00c8015007e277404289851e6600842e085c312da24c423f81530146072499092f926b23b3c76e8ef7063629641c58647080a31e472f843288ff005c00a80191dea261479980210b8225b42e1893108fe0e0c1d283ab075a3b3c77f8ef70f6e0c8c18d8ffd0e261c3449380a70422090434d8275111631746328cd09ffb3bd400b8019002a261479980210b8624c41d28ecf07563bfc19183ad1dee0e0c01f80450b8225b4655944b1dba029c52c82411f47191c66c4f338032005400b89b89e5f1fd4670447f9dea3cbc05386ef002e006400a8045007e277437886f70df248b44b689250cbe137426f909708e610fc4c28ffd1262170c010830308fd3cbe3778019002a005c0214ec38ada1aa447f42bf8a9210142178433057e10042aa86811f461a0a706cad515d228b4447c88f1e0502de5978f2f15aa02dc70686d1154e1684546838d080a2cbc51989ef0fee42343de8e23179223443778afb26be17442aa86411be502de05b83a9227102de05b87f72021139e3e88b40816f02dc59e870f19e1091e2468ca5130d02de05b87f71fbd02de59b869b22aa2b5455f8385165e2a347978ec3076e3ccc12282470fa60c8c1c2840514de28cc4f78b25285e1e5476588ff26ae2e6446d80b70e8e03f41ee83df10c220c441281670bf2139c2f34f3395aa2cbc2029353116626843ca88171e662c92706cb3d06c62cbc3e88e0d0f9e50baa28c59b289f14642cc542981ea18c49ab4f479e5e2cba761cad5157e0c8c7614f2f8cda2c6454685c728512e760e28b9d024518b60cd862c9e1b506c7a38b249acf3c346b34b658b6607149964a71a6a24cb40e285b8909f0e4418d8211080a31e41918cd91342426c11c8947114e21941ee83df137a0d1c34f8b6480cf2ab43368a7b00ce1f4c57781d58aca17dc0adc6371a8104e602385550bee15946e785e31a3224e449d84e909d621544778d2914e22394474884f1e5e2da40ea815b01a6055c0a08139071e0442797c7451e5d480631b881298bf116c38085cd0aaa317c4784fe78756123c07581511fce05523f3c3ab19da39f40dc92008827155437f86b11c5e23d4477881912e642343f3901a80db0ffc37e8645082610444f6882d10420f543a6806d086151362528cc31e9214dc99b544b97f2419e83386e8a89301442704c99969a12a412c870b265e4ed47fd80431b123fc464c46278a320d648c085950c4d336e195944b289251342e18a9719b62c12a26ca8719b629caa25ca9919b62c4aa24c32b1a2e4e7c66d8a86a88f0e8c6e854458b32166c23a862aa887075c0bd84348a031b5436b848b090e29745a881650ae614045b4544199f618dc71bce37134950fe2fb8ad5025e2b12a1ecac30dee1b4453b8acb0ba215545488a09287a1b4c71785f50bee113c2cb8ac4a87b2b2c475943b978233ee567876919f51b4e18d86f70aaa011c0ec8683127224ec63d88ef1a52331426486d3203150e63d58d1aa86f4dd423e54358a3218aaa19d40115094e961eb93a4a8632cbca17c637164950b65658a8322f62b7aa14ca8d28522b526bbca9d1aee2a0aa15ca81153635de1cb8d76a153266405f90a8a85343f472e8c78a84f2f043ca4e5d934222cc2d18db09be7011c0ec8855116623bc09f8f8b099238bc72e80f9087237ca6d8cdb1101d42265628a7d15b2422457f4dc181663702a12cb0116ae4fd42c4542396221ecc57e4fc59b422b140ec8da115923f14a10c5f71a1d4f663238f4a9b2336449ec8afca36f0ffc8db541d9bba46241b64a0194022c32a0dcafb08b62cdaa0cc405159136469ec8d9097ff29fc5ff8b0e9e3f046c78f85b6a8273a64614809120d1) (q (ReplayFast.packedGroup 6 0xc7657a831d166137be3b482e897cf0c8c3db879508fe37bc9ab89a1133e381c22b81070b46116c5f3517595922aa453b85651a8133fe5758aff16022bf46c88e631fde33fc60a50b194ea2ad4556909d8aaa029a843c40517822d7c3f58d6d0ec21da411a81591651408e556909d15613eee29d85991dc2038e07180889d5f0c8c7574e5b9cb62cf274bc39f1fd6023c0e18fba9d173a5c3838b290e0609ac4a288b318f60c6c7458acb20e60e2c9748b709d1712d413580550fce30c41cf8a83191e081467783529d0f1f3c27a873c8d4b1a947454c71a16e023c6384021843600848df4e59802a097484387830615392612e8d730dcd2d9625483e58b6a196c52042a980ea0aa41f283ce948316e45b285b489f32c5c54585c915f1080654591ab21ae285457c92c11cb214ec03a822d148208042cd86cb0d9a45d407284f884032a2c8d590d715f239645208a152582080497c932d01ca408a100d1ab08da2a2c86b8af91cb2290450a92c10a7608b403a9375040129068d590d7142a4b0429d822d0f9e1f444e88e49279e1b242368e8701ca3c7c1ab83b302e62902743c08905563a1a29dd047216108061008f7922f21f52100c07523562854072859501123a1c10082a70a7612ac2ae935f802a4d4e32e85b7036e1a4a29dc5b5243a1bb227cc2d11d0e0224866844d0b6a14ec27c4e878406097c3718e870b714cb62cc806520ed4be636486c7045a11d403b52c181da186c2cc5023a356408c044822525064ac4373825f04a60eca958cd73243a1e242a085b4a047007c2369022a45b1d9454451aba35a45b48ee91ab0b7216d431881c5246e196c916801502424fec78d87610f062cd45528b3f0e823e9c957cae724d31f345a14a7194e216d2916d1dd235616e48b685b5038a48b491bc709242548b68ee91ab0b7216d40e2916d245a1c44909522d823a006c1d990a8a4274d4499651aba3ba12948b6ca8b1612173c57c51658c6e2c02868c63715e1431e5938637163943063879262a0df3a844ef502b8aca2c8a811d0cd0dca48dc99b500da46a021a800cb1701a22c8a046c6e7265e1e22045cac90bee2b2a044c089011a022c00a4ffd95162c8c5698ae7162e191c7c2c56b1b410f663d983d89e6727842de4f2f8c8e2c9277fc5fd10413bde5718acf22f62a1a77aca850dfe29ca767cb270dfe2a7275fcb370dfe2a9a714c7cb0f9a1f245298adb162a2c3458b88bd0fea1f646f08b0f204a1d9480e8d9115fa267c4d285f711b6258449e8bd510262e445768d1f162137d61ce8e7c9b5f165c2cc846f01da01da205c32b0f321e6c2a582e7081640045a84d2d846a335a670c4af185200748684cd19f0a3e92652c1fd04c530460758f7897f73ae45e289d4830741bc812400784161ed400380130686060c71445678ffe159c21c858e8c4b013c73f81190c4a06ec0f24b8da76a326412c8b4d171a070c1be4bb987461c541fd4b8599aa4472179c7e905e61fb2531c70f14c126365628edd1592298c565898d15a9298e2aa85f70b965102138c5650c8e09c252cc9b30fea1f345608acf0ed244744d38819134225148db86ef0e261c545618e5314b22aa436a8bb709022b1c4c688bd158a3de42da85b901ca1974090498d896a263252cc6a31c4926363fa87c107061ef43778ac3159e2964566871515221da43e68ac114c62aa445e8a771a3a4f8c4d08c7b128a30f43538e251386290c391898d07ae0f543a190c094c71fd43e68ac10f7a1c548b64a598d5a29620a1c647028529665618acd08b62b3c379869b0aee3b7456485650fea1ef43e092870e3a29dc1d485cf15521f2406a930716c527761748ac693731c0c60c8801198a2ee426349838e26374c239889b1f6e13843468ee493032b343788ace92ff0cd40c683d3068625fc958921292ff4b2458140839622020c570496d88b629ea498c39f06a9249e4c58925a11a2a1248fca8716522eb457a4909977e204a18ec31d1025232e252870d16b220566ec865e8d831ecc2fb8dcf063b2efc65e42f78d820d6a165d447087d0a1e6478ebf1c5d029e0ec85d10d05028e63b87e704f2046414393f30b750286579874115ed010e6d78b0280831eb4193832910062974418877f0dad00fe3b19326806b0b5c18e402185960a4a00ac0151de9006630e87e4802f227c2d54015802e005400c89dd008625fc01a8eff26423b3c20289810fea0084493803f278e3bdc4c580a2807f006400b80150042249c021897f13021fd44ee80351dfe4c8476780a70ed220544c289248043010c4bf8017003200544c087f513ba00d477f93211d9e10147998021008200fc3e58a590c8e3ae44d088b30b4636c449883ab02a24abc5e480eb014225b209bc2410fd6335c042c9a10f5a459201ac04312fe3cbc7998021002e005400c89dd010a298c77b8035130604dc17b8d1d123e0e041fb8eb90fa6242217bc9a710323944806403594c63bdc1c88017002a006418d8f330042010c4bf8041119600d42028323026e26e417b86ef258229642b586471d723e8c06889a11346269c08485a31a5220649e485a894c749a47678017002a006409b89b91fbe24c24dcc4051e6600840208019002e00540808787116e22cc44f89a113aa2d6c8158908930b0ea43e0453d864a304217bc9b3130103464ea86471c09) (ReplayFast.packedGroup 6 0x3f161c18c0c99b70a443e68bf521da4cec31e87a7236e31f44d085a31c963b747e28a7725ea336a99dd1b7285a2b7c99d88b3090226848928d1d27871d845fc4bc7978e3302148cac70f9a2b6c2078bf5161e29fc87682bd05223b748928de1161a26942fb893d17fd0a463e68adb081e1c1c14887c916290a461c681d90f521d9480e8cd7134e08d440c908d08662a6418683a905211f8611593cf0eae1f841ad533b8f4e2a0ca168acb116e04049e145878b0e04f25fac7f517921f2499d8b150eca1f3456d92f515322c4c37c8c33158e2fd42078955134640729e4cb8718794cee3fa933b0f81336e5048cdaa67726cc99d86470e261c1c97a87c90f9a1e9c1c1839f0756296466d882aa6771f244d9870723361c4c3e587cd15ba2bbc5908b1f140a240265ac71519694ba65c08b7687870e5c0238ed521ca1ea43d292e914ba14040b283d5053a0f0a974c7a7039a058c0a085850bc922367198821111a07ea973c7a70f4a13ac24887390bd607c471952b98f4a1d1414e8732a1d73d743d286d50f4e17942f18bd502c6059429384ed21d500661168018a2eb039c1ce8354a1d71ccc3a292a281c303841ac4dc381c2022267cc75927a1133626690ea867708d476342bd857a2c248ba8b070eca33e44d18d2906761c1c3878b030086363454b433b96122c2c15e833b13662c0467c89a5127a45d458387650f52370c8608a7d25722bac5d793fb17ba08d499d8ac4a57307642e885550d0218dc3e58afe9b872c2458582bd067626cc5808cf9134e20644d18d2922ea2c1c3b287a9152e370c56284050716335c11a8bab15d6406e381901a9b873d4454b89b3160229f484683ff27e10cee5858b091366370c0c692b9161245d4583876525ce0cea95ccafd160218f415e8dc3031a2abc67c89a5127a268c69489a10b4622cc8ba8b070eca273c5278a130f4e2bac7318a1d182e3c942d486810902074437493a9046a1c0c54b8b4d20be2b126e1cafd161633e44d38819134a24f44d18d29133e25844d088b3161245d45838765057a273c5278a130f521e9c3d283350f9a370c56c87f5160218f49748aeb1cc6287460b8f250d0207449d486fd0e062c0c4388a970f1e4f3c14f873f0e654a7e3818cbea5030eac6064dc380ba49b453e880f158933e65849175160e1d9415e8d1d0fd62b642028ac50f9a45cc891870717ad315e6538cf718ad24be6e189348a8b03d406842bd961233e454b8b0522ea2c1c3d482bd158a439c4ac88b90a890af65848b0522ea4ae415e89a11a3a0cee9f88b0a857b2c2c15e8cf9160a45d495c8c31155e0cec4668bc11a3a4fc219dca971ca24fc215eccf9152e0c6c58286f922ea2c1c4a28b0b19d6120415e8b0519f22a5c37c917525723b7457f8b07253e0cec6e98713196e42644d184df1a5224ba2a2ca97158a15149404cf9a792063415e89848bb342740ec85d90d010af65828b030de245d402192b922461f3456c8edd15fe2c1c4e78a4f14261ea43d387f506762e2c580940f227e0ffc67c89a1133e0c4c8bb88db12c22e4415e8bd4a7bf1c5483a53c9a5ea45cc9e493df22ea2c1495c92e727e31f3456c53df8e2a26ca9e4d2f522e61c548ba8b07241a26cc58093038f2e2c1453e8edd15fe2c0450e81d90c6e4c0a9d1d2270fd54dd69ff83528abf4f7c24f855f0a6e2fe284fc3ab213d4ba656c83ff26b229f48468c27152d4b9e55783ff1a3a269c40c8e51277249c454b4cf999f234728e3d1c720354a7e57586fb0fea0cec50e831b0ed246727e4cfc921394a5e389875c9b7745cc1fb84051b762b5292ac7a5176e2524174523d98f6323a8bac7c91615230e3d487a7078e17ac45088c2a26f1e9499f4d5d8b2e35742f94f7b803e3902763d32f0dd239048a792968dc3007c00d92550dc21b2266fc7b31ef60d1c009834106520f7c7e64c418dea20947638fcc8a1b0e4410886f50d361ecc62e8c6519be44dc7bd83470a1a115c3d793f081470e9473e82791882028a8a6c7f51c3d425638890948ed71bc43b5914d0f31459608085c317f53ece5c08b709ccb0cac7d98ddc9b4b4b9c63c419b81d2066c2cc4cdd86361bfc13a48fb89564d442da428786361c0c6a8873f050d12ce732908083cb013c38c910f1b4a00740f280910966197a44cc69b08ae117401589450aca217c3b4898710ca33743f481f3133e268c46d89611a5234642f18bef0172149c401889911f613c43a0913f17222f545cb506383e61bc434d87b30bfa17fc13688251f9a01fc35c90bf0672418a136c6f104261d34136506383e642fc1918337253e092218ecb310f660c7219dc7f522c907b6135869b0f66159443289470de2164c4a28cdd121e116c5d186b30e9a1d2c0f69063067632f455a41ed83da17dc2ff8a5b217e20944c38329090e200a61ad0150aca1bf422d826b0f661ab43fa8b1913de29bc5198a8d167a1da434d91751342251c4a288650d661ae496781ed0e9a1d2c243923d0bfe340c61a90bea47b116c19d9063157d45d63f487eb0c62101473f8ad4a0c71ecc4a3890f0d72164410280c720c5395e62d8a7488873f3c029433b8f6e251c487886517460cec2c841a98aca26544fd89b70f6e16847e79097070648f48ba832326ae26844cf8cd910ca236c0fa85e30bca110c0d480b31cae04328bacc7922e9))) (q (q (ReplayFast.packedGroup 6 0x1edc76e8ab315720d743d28ed90c8e34ec15240a793461fa202ec0a71a3e01742c38aa7014e16b46e98383073e2b542028ce501ea41c445989a10fd61d843b48f11167933962028ce5116626843f687eb0c621da46278b3c99cb10143d48ca316ee08d45d58b3c8b5b01745468b19057a01742e180a70e261ea43d38bd715aa0404202880f1a2e22dc4598647113e268459285ad0fd63b7424093c294b304040684587814e0b56389927e814f4bd452c928100ba2bec52c82d51632029c05f8a8d17ae0af455380470e0617043d38ad5289604041c784810b5a2474490880110b6161c2634a5980ba0b5458c8afb057a3b745928b3d0b82011217bc63319c90b56053805d15f631dc02982f714b22a9c1d4822b25b20a6471c82d523d1296659e86f718ee09ac52c42f780ba029c63b805317ea0bdc5534bf5875208ac9e7829905ae38e217bc05d014e31dc546839715f61c0c13580bf0f860e7c56a944b080a12a45c98205187a22245e08b5f203a139c70640a780ba2bec37787070e2a029c17b8a59951a2a9c59e87a50ed2296436b8b71046a2b547b2839f11920fdc10293c90fd52e569fb8b9494b325544d18959100a2cf43b48aa7187a1fac1028dba85ef0af402e8afb014e2a342e78715154e1c1c59e86ef0f521e9c3d28b191ff2123456a839f00d23fac07a8a590b59029e15e805d0e0e2cf43778afb0f4a029c58c85c1091a0bdc52cc91d12aa1da45db42f7857a3b749ec8b24814f1c5402a870700ba1bbc05382f709e6296456a4b95a85e39aa52cc3d10e2a2a9c3838b3d1c3219e63e88ae889e722f467681190cf21f9a17bc2f71679029e02e87150e0e2cf437780a70fa20bde5a083630232456a053c05d0e0e3b743ea83ab0e0e017459e8afb014e0bdc366822d044a0d5484f80dd00ee0224279844d090245f217bc2f713a1029e361835280bb1f3402e8bf5172a1c1c38a80a71dba015445e87f50fce1f2452c4b9597ae01745fa80bf18ee014c3e68d771b3633e471c87cb172938e61158fe0972b1f244d98b9528962a0c56f8af1153a2b2c76484a906361c0c5ad8b931342081491e4d9b98ee2fd402987cd0f9226cc76e843f14b12fd602e87cd0e26347c6e989b307063edc1cf83a917ea1f2c32f8815090212843e48d9b01ea16dc33381c103761c4c67c92970fb61f643eb902f0339366e8db82bd0f521e948cd92fd134226944d388b3128a24f440c8d9b191a29dc8308acf0cc21b5240ac8150b69197e3898cc3094a3c4429b865e9aef1f2c02e80a7017e0af44d993f50f9a1f245fa83a907061ea452c944b095243342558b930fae0d3c3638f1f089e199c2db80f5172a2a0c5788a9d2776011c4dc88b4972b46dc15e8b950bee18dc9048e292242269a66dc67d127224dc4a288db12c23c8c8754bf5814e1ef25cacadd15de2c8454d876516fb1c0c8e34a59857a4a245c0919b1aee17dc5fa40bf803e49ea053c05d0f9a1ea43838713014e007c0348383073e1f2466d91b714b24bf44d088b306d203d42db85b90cb612ba053c7cd017e0e0c1cf87c916fa029a5c0cd9b170242aa053c2bd0e264fd43838edd0e2a1bbc3d48b95236e38e44ff8a3b13762a4454e8a7315462a6c54a87630bee15540538939116625141b48ceb1b3e443407e80f925bd38e637787a9063638e41208b77116a22cc4aa88d116ce49042194e39a87a2b225cac7150e0e2ca45718a871c722c7c550910303b242342fb8f5296fb1c1c38a80bf073e099c3e4838300ba1c4c37787cd0f521e9452c91b7083618a48cd92fd1d9626844d1896118f622cc4a28d2903160da47ff80f52486302c2db85b9172a196c2408c29002a1b5494c8aa10e7e2df461e40bf97e202fa7d4cadf14f22a4c56b8a090da535de8db8d76817f02fc66d4d77857a1e948cd92fd1342268c4d288b3128a34a449e8d9b03164f044098d7716e24182714d193146935de15e8aa115362a54684c6371cd5336e3e487071dba1c5438986ef0f9a0af48db92fd233626844d189a511662514694893d1b36062c7ff93c1248640645ca831b213a17dc54d40bf8e0e1c547f580f5017e30c25facadd15de471c54d42918f4e17dc31b91fb1f52178a05fc7c90e0e3b7438a87130dde01743e687db06aa031c15e93f50f4a466c05f86310b6a1204148885710a225545e086d523da4bf2148cd770c6e50aa05fd19b057a4fd48fd89a11346269442a8d29127a35dca1593c10bee39ac9d9867c80bb01741cf829100d2336c38387151d2e3fac0918c31017e2fd266dcbd700b90a4602e839f05224a0c66d80e701ba1d5c0448cf90d8e11ac03b4cdb873e49b45fac7db06a90a463e68bf500ba0e7c9798bdb0e0e1c5476e82910fc31f6c61842919bc20d4c1128feb01ea0af43d387c923f626842d185ab13d234244e983ff1c5101763e691b717ea0af43d3805d1dba44946f089a1134a22cc2d1893d05221c4c38a8e6321164e4c684818b102617dc54d8d6b163d0a4663b829080bb0a441d58bf50f9a1c1c9ac805d2506398c3e487e1289612047aa87a7145a26844d185a31a5216a45878aed162a2a643b2901a85232fd43e682bd0f521e9c8768291236e4cec31e8c7d134226944d385a3127a20644f48ecd0b52358c69b91d30002120466d87070dd208d47e28cd914ee19440ec8d752761) (ReplayFast.packedGroup 6 0x2d0c22787b7157a1d9451789eb14d61ea43d2817507d60d6406380e707fe34744cf88bf12c202f495c872b079a058c0b285dd2546162c8d58b3a81ef01740668b3f168605bc3b2873f0eae1b1405e899f1a3902f60ba805d057a033459f84e909d613b43db8abd0eca28bc4f58a6b0f521e9c3d288db12c24ae4399882105420a7c3fe8e33105a19342f28585017a03dc0818a8b15a6039c89641a580ba3a8a0c6c4fd0a423dca078c2bd0f6e017455e8b4302de1d6467c80f101822c8a078c2bd0f6e017455e8b4307d205bc116807100ea33e4078831b154a1c5c877801d08ed03c602e82bd019a2cfc3db8abd168605bc3b283e91a3a267c4b08f5d134e20644d18d2911b626844a288b3045a0d4c1c183ff06b233e4377807100ea0ad43368a2f13d629ac3d084331fe62da44368905031a03c400e8477096a1c242ab8b3b27b6192c9739176831b0e0c15e87b700ba2af43d48129073a076c0d28ad2819b4f8402ec05d22461f2402e82bd0f660334579818d22461f345708b331d6e469468e89a71032090c3fa8b2703ca4d644938c27153d090e02e82bd0f660334579818d2246090c6198e23077a4bea121c05d057a1ecc0668af31c46079602e82bd0f662c9c75b91230f9a2b845998d1d133e258495c88db134225144d391a514be288c4ef87a716623b7458e90c727f23d741488f2317aa179441084ed09d643ac99481631c6620b43c982431071033602e9123057a1ecc0f282bd0f66017489187cd234a0334a1187a70b82305c25a85d70c8e011475c8b311342267c4d289a70b46236c4b0893d1e7e0f0c59393f91fdd0f0e40c82bd0f6601740c691230f9a469457087f5278e2a7c48d91cf07860f447ed842d159a0e5c8a68a848787017489187f5057a1ecc3e68ae114be288c4ef87a70f922ccc75b8f5d257244fc39f87e50bea17945ea816302ba38cc81482371071033602e82bd0f66063489187cd0f6e46940668b270fea26cc61887c1117a1bbc566838307522a1454f91cf07861f2c58e864d0c960c543e48ea4862b011c52f8a231342269c63d88b3103230f413d8f8b062a086411e938087870af43d9805d031a448c0668b270fea22f454287c107522a7c023838318622b344d986ef0f9a46945708a5f1446277c3db87a90f4e1e945c58cd91342267c4d3823d047231ec4598819187a3c0c8018315043203d407c887318c61f2441687fd163a2ccc275845109061112066c05d057a1ecc89187cd15c215542e580cd03cb1f2c58e41a39c6e2e2a066cbfd0c6e17dc71b405d80ba45cc15e87b7034622e40668a75241a2a3c0f28ab50fea1f348a68bc915562aa46b58ab883cb0af43db805d0786268c694844903ca068c0668a75241a2a3c45c87a92036483c5ed8dd315520e0c2028cd716ee08d45d58ab88787112415e87b700ba45cc3e683c288930af43db805d1eb645ca0d1c2bd0f6e01748b98f5b057a1edc02e81a3156a269c8b989d90fd10f0e68e8aaa8347269c02e9173057a1edc3e689b315561c1c76c8d1c819b0f0c15e87b700ba45cc0d180cd13b22ad2066c63103ca0af43db805d137e28fc50191730fea1f344d98bc915561bbc389871500de2ae476c920f151e1f245598abb0c9a192c68e82bd0f5226844cf894512c21a9c67590e525723d74240848716a216ec07a80cc878701748b982bd0f6e17342e78ab5241e0a9638989b283470af43db805d22e6068c4c9423f85062eba0d1c85b057a1edc02e89bf147e280c8b987a5054a16142fb85ff156a1fd43e689b315561bbc38387130e2a1f0455c8ed9241e2a3c3e483830fd2011c55d89a1133e050409e908f128a236c4b081a3047e4ae428042a5918a216c15e87b700ba26fc51f8a0322e61e9415287cd13662aac8c786ef0e0e1c4c38a83ff1342267c55c8ed9241e2a3c3e48d7d128a236c36b848b090e0f0c55d42a580ba0af43db9173156a076433e8935178232ba0f2c05d22e61f2415e87b700ba16b455a8bb908922aec0f282a500a22ac453a85c322e61e9c65385871342269448785a3127a16a424087cb156617dc6f48dcf0cfa151c907812b277e136a5dcc63d1561112615e87b700ba2ac40f28a750b861e9c3d284488b5b01748b987c9057a1edc55885ad057a1edc02e87a71562079453a85c30f4a2ee4224c7070e2611225dcc05d136645ca2f7c101071e33046668f02854b0af43db805d1562079453a85c322e61e9c152931b0f922aa43e68aab1dae103c5e385ad8c8e264a2c3c5ef194d0a9615e87b700ba2ac40f28a750b8645cc3fa8ab503b225dc31e8aa917723b7476c8ab328421fa20f2c05d22e60af43db82a5151e1c542d68ab50b0e07922d6c7f524f1079615e87b715623b7455986471db22ae41d687a70cda16fc0688d1b01ea07949074587857a1edc02e82a521822a3a152c2bd0f6e017455891730f4e09ac1528aa9229a2f6c55a8e63241e1554381863d1a362ae43838ec704be08bc740831b088e1b943b0919c854b017415e87b715620a9490787030f4a161c55c8edd1db209c45594587857a1edc02e8ab1054a09ac3838ec7046a1c1c02e9173057a1edc3d48c0d13660e0c55a863d19b10a9602e9173057a1edc3d487a70e260a944cb89b307062ad42df85d30c7a268466c85a3046a2eea152c26b057a1edc55c86f9057a)) (q (ReplayFast.packedGroup 6 0x9961bd83791432006c132458587f239922c0cb1f0aca2c1229ecaef0aca2baa280cb1d0aca2c0a26dca9b0aca2a5a248ca7d0aca2a02241cb13211e2c5223fc5b50b72500c0e290690b3511ae563856b159111265888adb15622a6429e8b12888b2c0c56c8a97160a14f45574435a36e2b6c5878a7f15622b1ca058c7881072c44041856b16390f0e2fb847e877f12fc6368f2a877b2c0456c83d321110ece5598565155d00465558ad915c22a4c0088ad686b70ffc56e431595462a547ec8a98818b0314044430fa0f61ed4558917b14e90af676d8ab685232b445958795164109ce6ff8b1c848729d45598aab15622aa43238da0846f1c342528b590a8629020fdd0d5155643543e68abe834316e4390891b166e1fd43e08481181616dc31881a11ef218647d681e58b2e438c7cc41a1950a0e5c579818f034230c43e68ab715c2394419288d1114e25fa0d0ca85072e011c18d8acd075e474420283350f9a268457088b311de0cac26490030a960c520bdc65b269505de4b68a7c82df1f345458b2d1646229457381d91a1e2ff2070cd71083e033634980910ab902f67518b2280bb419c372403f819a017415e80bd165a1edc55e8b4302de1f2c78780e1007e0f441f383e907d6003c3ab81a1151605ec552839b02ee1b3c71c847100a505de02e82bd02de2d0c3db8abd01c202f406687cb1e1e00fc1f5875707ce0fa400781a1165a0f44545817b154a0e6c3e48b3f22d2096404b903b15ce1bbc38b817715f218c42db8ce883430e7489680dd0d9a1b24238846b011242143e4820306f20c04158417b8636263c46a893d213a2be423886cc807f0af43db805d157a038405e816f16861f2c78780cd165a28bc4f591e906b20d4c55280c707060e7418d8a8b235a07643e68ae7007e423421a830f07fa0f541eb8c5518861a0c227893b02f634a439f87a30dde1b2a01fc2bd00ba05bc5a187b7157a02f407080cd06b20d4c1ce87cd15ce46b454580c70f963c3c59688d111aa243c49e858b213a113c57c803f1c362cea0c6c3ff17fa397c7af403f80ba05bc06682bd0f6e2af45a1817b0eae1b2c37781750e7e3c2459f80bd165a03841a9839d151607648d691e9154a0c6c1c187cb1e1e2c8c51789eb0ec600fc0bb92e512e625e431c83d5128a24f4872927282f701740b780cd0d9905de3b1805d017a2cb454581d9235a2d0c3e58f0f164628bc4f58a6b0f4e336a070c05d02de2d0c15e87b7157a02f43e580cd01c21d5c0bb86cd0c4e331a0bbc05d16860af43db8abd001e0f9c0b780e10eae02f43e58f0f019a2cb43e488a50d9a38a42388af8820707641c68fc881c301745a187cd01c1039e1d3835a81c30af402e8ae701c205bc3db8abd16862b4c05e87cb1e1e2c8c5968a2f13d629ac3d387a50f2a18dc3e4899f1c522cfc46d896115f21d945ea871727121cca070c05d057a1edc55e80cd16860fac07080e7076625f2073c3eb01ce0d62025c38b07f20c6c49a8889119a37a4953854d0aa64e9c40e8b51009608f413940f19fde25d480d40cd80ba2d0c737805d1686384c02e82bd017a2cb40668ae70f6e2af40b7822b154a081451789eb14d62d0c3d487a70f4a1f2c4528b231e1e1fa44cf88db12c23c8c2f18bd50bca4ae47ae84ed09d6040a066c05d24d102f602e8b43017a1f3457340bd81e20af402e87b7157a2d0c0b780cd167e1d943368a2f13d629ac3d487a5017a1b1c36686ef07fe08141158aa52082267c4d189a7117e25846948819257232fc3a1817707ae2da43e58b2302f61cac27684eb079a058c7198b51046e07ea0bdc05d057a2d0c05e87b7157a05bc07886cd0cda1b1c1ff822b154a033459f9041133e22fc4d388190eca258495c89a31a521bbc65f874302ee1f2c59188db0f4e1e9439c817b077e16042f44177863601744f58a6b0f520f1c2168431072e05dc0d08822817b02f41ff82bd00ba1edc55e816f04562a945a1875702ea1cfc02e80cd167e1d9433689eb14d61e9480e933f133e268c4b08d29257232fc18d8703031a1e7a05ec05d168605bc3ab873f019a2cfc3b287a507fe407499f899f017a3df2078c05d07fe033459f876501e206964d08d1c81e303c402e81a51646113c0bdc2bd00ba033459f8765145e27ac53587a70f4a347499f899f0e8a1d0c46d89610e720a7c0bd85eb0bd219343258dca82f701740668b3f0f4a05bc3b289610e720a7c1508a2f13d629ac3d3816302ba38cc4108445105a120428f849109062cec57c80f78e124cda078c05d057a069459187b7157a05bc0668b3f0eca28bc4f58a6b0f521e9427684eb09d203c4102822b154a0ffc68e899f117e258495c80f7078a0f340bd810382c6223207bc05d019a2cfc3b28d1d133e258495c89a31a5222fc18d83ff09d213ac276866d145e27ac53587a905421cac719879b0f3e0f1c38183d71ee503c602e82bd034a2c8c07b80cd167e13a4276890f01e2113c3db8abd02de1d9451789eb14d61ea436486ef020601dc238846b07fe41044cf89a3117e258469492b903ca0a843958e33078e0f443cd831b07ae2a944108e3121dd079615e805d145e27ac53587b7157a1ea41e283cd03ca0f44719916d03ce2d4c04441e5857a1edc02e8abd0f520f141e683d10bba47d42c5410380ba0af40668b3f09d213ac2768945121e) (ReplayFast.packedGroup 6 0x1d403884f7223e17d459b8b0b151a2b5457d941b1d961bf42e78a5091571f2c3e98d228d8b1f4c76e88ab0d8a056411a89d91ac21f2c5a08a8d15aa405c55f876523191b1676e897d0d8a22ac3e989d90f961d8450c48ab9dba1c3c9b08c7f0122023c3c446c5803e1c3c86688ab266a1ba412c86c492fb3b743e589d90e1e1f4c04493af04a62e3c373878905fa4d0c0478b532382129487681231b1225f25a9cedd0112094c3878b53175e318c029812107460a5a5a9cedd0e1e022412986e70ec21f4c0918d89143346dc3f58a11934222cc8cb49d9980e3b724c9c7cb15a925f687e803f146a26842d18e4b269a2a3456a911119162c624b6c70719f124fe01f815f124d24a62db8fc70299249e5728adf15262b5c3b2901d19ee406a47bd01d236523165728ad914f22b7c5708a9318be2b5a455c4a90dc90d460cb82d906a20fb2446c3ad0f7d214e381831b0e824e6c3c24839807e19b40af83bd15ae342456e4823903a29841208a92903b1da499841378da22a3c76c8405026d206e5e5925a8e6f0c8c202909a88872a34585844315f5153e7478b3c8a5b2aec4c58ab689233b542ff8b7310a50656248819514e912461c98397151d110e55f8aa71b0e2cda1dec03f23290afe7948e4f14e50ae65468b2f213a2bea0d7ca8d15aa2afc5978b0b24962ba20d4c03f152e2c1c582881b1589040e18d83930fd626844d38c7b10ca206461e83390859019e38a9263020606a43e480668353007c00e8fcf093a0e8c2da85b9038a2e9a033c12f057e1c5493189b300ce22345804067825e1c544d99263057e3b7408192f504fe10dc41c93f500ce1ebc2488565076614f44eb8a1b14ae2c6c06a85550dee1d8c0ec83930352180430181af10ae22a449d893f147a1a0407a82050c621cdc36541af8ec61bdc2b286a31a5225544b2852d276e2d9c245882111ee38440f88c80835307642aa909d188624e449d88550a5a12ec0a040678e2a498c09789b327ea0afc76e92f5107209fc01f8067035e0ef415c81a915010ef66168ab3155a17dc2aa86f72162162449d844f1a5236da15cc1d9255a03541c98aef0b1e1d8c2aa86f7089e1b1c39f879912e621544a28141097633aa0d7c067025e1c544d99263057e3b7408192f504fe20e435193f5007e2a0c5088af1156a03541c986f70b1e113c36586c7040a1cfc0d788a912aa259439884e3240a1132033c12f0e2a26cc93182bf1dba4bd413f88390d4609ac356890b122a257c45680671506276c52d8b1b14222ad41c981af040a1b2439f875726521cc415c81eb042e21dc0ba84e9104906be55a8a3d0f9a4662033cbe1126e245442d89111a521c54931812f13664fd415f8edd25ea20e413f806713ae286c52b8a8115de2acc3b1893f03b2155437b909d20321a042a8852d0c0614a40d789ec80cf2f8449b871524c617dc033920114f5019e38a926325ea2f8449b85f7213a019a13fca87163e2c14594858115ea20742fb854e8207040ca2383bd0f9a2312081cdd1020604bc38a827f17250f06063918a877b511c38a89b3025e0afc081823524c6110c3e68acb156a0c8c93e857518064e52081c12f057e3b7438a9263136600fc3e683bd0886040c6b08b290aea2c0458d88a30aca20f43518df6877b498c1d18fcf00a60a5c85b82fb1e2e3fec04441038f9a04bc15f8edd0e2a498c22183bd078202244628103159229dc5548ac3287e4ab42a7cbbf21390f0615f8443077a04bc38a92631366087c954854f1725040e38a9263057e110c93e87cd077a04bc76e89b3015223143e48839020608145c94103a7ea358401f892711a2040c45188ab12261b3c1fc93bd07821a8c1d9883c8207358401f8823147a040a493c03f121e229c367882307f22934081c1031559231615f8443077a1c5493189b30f92153e09791b71dba3f3c1c18d61007e3b4c41c92fd01ea26844d289a70b6e16e44a2893d103218c4240910b1c8e33ac330849088871c54931843f0752110a1dec71524c604bc2a782bf1dba26cc1de8aae911b4c0c58341a9825e3b742b285f7255a207431b8e6b035229ea439c6371b3920e65958a891642075455d481d950e2c7c59490d315711ede1298bae857f1f3415f46c5a43a1e240488d48857f0afc5fc93350f921b1215fc7b70e2a12ac69a9263094a014c63883a30ec204bc2548b93045626cc6b082bf15be15d456588a317822d6a15fc12f0e2a26cc93184a509522e4c102822b0f6e12ac69a805318e20e0c1d1881d1ac21f2401f8797057e208c51e8aad0f96040e6b08a3d15562aa41fc855503b22acc2fb81030d0618e407e89c91281208e53b8a75252629e2081c5551ac200fc72a81d9147a0ecc51f8a0315562aa45598abb0bee1a0c0818939126e25041ea83d7121e236c40c85890866100422c862713da18d42f142bf894a1e5c4558859000a3194467893d103a208c5238a0b15ae2b0453c81d9057d208e3b088228783319446783d32556218c4558859000a244c4518bd9114e00fc794909b085e0f144fd8a8109222a24189831903ae0a842fb89290c6a0f02411cc65119e228c5e08b5b0cdd207601f8aaf15b20f4c8d78c6d1ab11ede252812f0e2a12a45c9827f1ba11b3e56e8ad914f24ab455546c5a43a16d2313c4eb207116b653c85d115bd162e2468fbd1829)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b843ab853b1bbb4dfc06f4a71a55e103c1958b170dd21b9486482350ec2335c5ad8383134241d44598abd1d661e1c07a8a8b27c24abc1db93371686024429c87cb1c7e037c2cc80c50c4605ca0e0c18715f21c0c55286f716764dec37793e11c7a2b4c5388b3f0eca4abc5ad89a11166103c25584a91c9643649b7823504a600546ee8f35070616dc83a81c1157a03141c480df1515392e3c48ff11c963ebc044932c9c971e247f8808f255e0cac55e8b430f96392c2db86671ef2038c3ab92ff0a75392e07a811306d20e245454e3d95f21c0c55286f716764dec3778c7f1c6e32642a09342830f061c71cd3e1167d2e7e08e80c4830f1c8c5cf8b17030e191c05e4b9f8dde401c5a38b9f16b24d4499b41878dde061c56990070dde4abc59a8b47141a1a741fd839b157a2d0c3da83250f960ffc8188b22830f1bbc95780bd196e267c4b088db117e269c4d08187200e2cd20c3c56b081e0cac3b289eb145e29ac34e8b91148a219414e829f17aa17743da85f5078e2af40c390250c4e2a2c07f81cd139138de59d86ef0e06025c3744e318aba14cc715c65b0b6900be3da802e82071c0c081443b804e10ea136c7b51c550186030826c8f671ecc8094e298b5a3ea2214c35d08512e9e4be8ba68923034c248430f876e0c3a3f8c16d0fe1386e9de8ae28d771ed435d4c158b42305239bc3850e6d1dae34d876a9c332d149ee41438d46050a708c03f2849383634d92c69bff0e147564575a33215d26fac69d257d372e3d98e70997b007c86f4b7986562de2109c7b3197905ae2e692e081cb1bc4109408981ca022208ec16b011103ce08e808881bf037c04440dd81ba0222054c0a90111007600e80f282e300740b8401b803605c2090c01b0241048e00d81229b77009c2b18577007e00ac2c74db7872e3f72369c3970da530f65538c3d15f5369e5398e4f14f136863b493550fd5366e2fb92a49aef33dc64f4d23a85e396a3a9cd230e2a511c6bb875124c600fc3a987d12351364e55f8ad516164d5477d83231f3935de69187150ea627446a48d7724c647e4a238e990dd6186c2cc941320d219742da4d779a4648346918d490f9e1d446b54d718dee3d826b5cb3d164a2bec5468b191abb17240224d498e2a401a691cce9195e1d4439f92890fa22cf43b48e8f19ee4de268dc7e9171644ea68bd255163133a601f87510ea633963e8916a99b715943e88adc916f2a6c95a8b1e802f36445928ad51616465c5468b19116e04042e18647002d33369aa9318998f031c07a815085870b0c5974caf8e26401a60ad1e523ae16ac60a810114f532a630d8fba992b2b7c5658a831b422c3a645c225040532063238405158d1d4e3e8875298e32b8c58f8aa1150e2ca418d818c98d72a7431b8a9a98bf2a0c31b8a808ea71d4497a8c5f0ea64bd43e18c5f873e300a616cae915aa2c6455385ef1519300e59e8d9319aa153a600c7f71c452f2e9978c708b5b16b456b49f993f241740444bc788220c446d34bbb9b860d52127c21f049d1e0600a878101492e9e08c83a500aa46c43f3910e972f191c9688eb8971f123c03b499d81d60eac02a848f169628644ce84751f7e49941ab4a19943222f25b9c0eb2259099e0fe826696c750247df443b8bca178c0bc843b16c1248e1d281191bea3fac4918c6b22712d4e7ab84730fbe38f43ab4a19875640947f38a118d1e33ca4ecc70d094a31cc37487611a5925f61d28e7f169e27644fc897c93b32d3c2558e7f038e32524d7d345265e4d441bb90b892fb43342d98d8891bb071c9a248ab8e1a08da44ac7cf01dd1bae0978cf08c7323744708895105a1ff40318b970c721b162b98f228cb33b743e187cb0f8250dc3fb45799dba50dc077871c8a1703ac7ea40ef81de046c3e591350eb615e43778719018211f4597850b22aa0ea48cd8afb193e25bc5e08f8f0c62165c903806e8a1711f428545a59b3a156467545798f96046c07787c307520e8c8aa8abf15aa0c8c2bc847d0cae113c2d28b188a171f2c59791351996142c59b45a5a26a332c5a08b37228e2cf437890f3135e16947d046578c1219549318bdd1d89142e3e585770bae142c32b90fc8a172cf4378914716823e3c87989a1133e268c4a289611a521dac28546578f962cf43789147168215dc2eb86310a4a16d42408987135e25444a2896112e6142e9c787990aaa142a2acc63124a112b638783a30d8905b693e8a7707262aa20accacb0c7a2b1a077d015074643043e580b701de046c80a83a30f96301c8608f9508fa182478a8c010be61f4c3188655236e284490440ef823640541d187cb0e1e1ef486080ef02b212b400a86e70dca094c24f808902da156430486591ab915663e580b6895b128c375828309be15643fb40ef823603bc0ac84ac81df40541d18c0721821c3c07786550c123b12256c11b0e1e40541d187cb180e430405b8f9508fa182478a8f590be6195c9a886590959056612b81588237046c1d690151db908de11b8c728d8b32a45e882d30465046e76e87d30f96046c3629095151a00fc9a68ae922222c649358ad48d8b046c3e589d9226a2cdc9a68b0b151a444458c8abf15f6506c2e180d50dfa2d8a08dc6c5003a006c3e5913513b23b7438787d3115619545ac8c6326964314029811b1ac246dc00a8257269e405414983830466) (q (ReplayFast.packedGroup 6 0x2a4c37a850d12a225c44cf914b1dce346c3b4831b1b1a19343d0874b16b905ae0248a791dba2b8c56c8add0aca00fc570869b06ba05ac0e785cf15ae0b345558d61107a228c757915f0e321ece4d98ae8859b309c64e41cf95c63b7456e804906ba29e456c8565007e2b8434d89c7148e282c3788769223a0b344d0899f1346269c4a3890f128a21942b48d291032217c6cf90630b1a162406980611f9905ae1ae8adf0c6e2b8c34d89c7141647142e686370bee15944d0899f134a1ecc46d8569127a218468c816b039e059a024cae315c201246118c9d859a2a4a024cc9d15822ba40f6914d174e2b7c0518049155532765718edd15b22b7457089c714162b6c3238c9d15ae330c56083a5212e1f0c54986ef1a361da418d8ae91342268c4d2914d128a34a449e8adf2732452c92387a11b3634dc9694cc395c60d7457481ed228932f6572876315c21d04549925b1c1a0e7c5604c9d8c8e1a6c3798769228531063e58adc98472ba40f6c83915be4acc56e8ae312b626842d181ed00ce2b6c84092c515ad07b657192b315ba20e456f895b134225143b48ae1282a217c240823518464b140978ad703da2b62611c839075a2b8c9c6804f0e3213746e68093216d20e657484598fea3f7a081d06d1db9010676e8ae3288e2aac56c8add0aca010456f85f70c6e350441c8bdb14f101065498aab15b200fc4e38a4714161fd470f87c914f22b9402082a515ad010635183910df20c6c3b485650b9e011c0818491080e1024020845908a2308c45489a310763b9c1949078984734a44aa87a1096e33aa020c5cf01aa15942c7890b12222f045d2883d10023b9c3968040941b1f2c5068adf0fea186470f87c10f7a226c2cb8f790d7e11d4538c7e5032e484434ac55d012214d434a4a0d95ba2b8c54986f906361da44ad89a31a521e8499185470e262f6c239944888c30e44191840526010126336833515c600fc0248add12b6268423092c515c22a4c5ed83911582208e6b0882292b718dc68d446195b204a425a87b515c61bc434d86ad138e291c505894718f6229c07292c51526375c1c889bd08c21ae462080d719bd24b63568ad71fee116c2e0894b122632ea303c82d125a181a46fc5cb0dfa116c3a6831914a225c464e420f8dfa1d341078eba90ff309c02886899c46330c38684a5102a1a242da48498ed22a4c37f831b138e282c3f489a1134626944d389451a5224f440c914b248e1e845d0908d0e9a4c92312caab184e4d6445e8d1f15c61894335c7f515d1189605191448c2310246c245118ee2101c3f544d18c6218f473f8ada839f190c0e744b987421892230c329019e0d1a225c88504950d8637f831b18d23fcc754882d1a063542100c9d125f1070663186550c1247ac8a841a581d21d5c363847508da377403b41878d924be411680ed0b32188c30887d482df1bbc9578187007e2c240b78b3526f62d1c50681a5162e07045698c7f07f61d841d0839b15162af468e83d3064a19aa0e0c32b081e02f4818869d1c7106962528c7327f62ebc3b08ad3046a2d6c4d088b319c63aca0b7c187161200fc37792af034a2a9437c870316762be40e08b430f921f2c67c8b3f16461d743b2856502ea05bc569832b081e2d6c4d0899f1166219475888bf11b61aac2258201162e129402e86e9250608d477442018eca2d6c4d38819133e236c4d088b313d628bc53586471fb60e2c6b483d5047a189c5e6416f95f233e43ae83eb02ea1f2c59185650f922cfc3b28aa50d5a4abc4f58a6b22ea2a2c1008d1d07fe0c6c1cb89a1134e063448785a3103210b421983d502de2cb42fe882511be0cf458b90010c8e04ac2c789e508c105be54587cb164615940b7858d0256400419ec4a507c9070601f8511255d06960c38b09007e070459d86f715f24f8459d8769255e2cfc35181a525b60e6c5698d1d065626845a188650f9640aa0d2cb3b167e1a8c3b492af157a2d0c19287cb1646159443281a4838309ac3568187161200fc37792af13d628bc53586d103821ba43728b4d046a095c3b08ad316b60cac20789a1133e335c48788b30b4622fc1c18eb320ea03d455e93e1167e4cdc90e8b431d62147c2de87cb162e364459186472062042408386ab10061ff4418895b053e1c141e285c1067a3d2c25c858e83834f84368826b0d5a061c584803f0dde4abc4f58a2f167e1d940e084b5094a1c1458b895b0ac60d8456983fb07060e841cd8a8b157a34741e98c2313410d8643e849f094609ac195840f16b626844598eb110ca1aac3fe836101520e0c848821f04a6134414a41c1967e1d94368826b030e2c2401f86ef255e27ac5178cbd038216842548e3d172602a4569820504560cac2078b5b157a26844cf88a711663ac445f88db1d5e2d0c3e58b230aca4a3c35587ff109221fc225810d1d6608d412582e10119112e32681631f050d86368836119ae1e24170824a83832be459f876509024abc58b85c103822b4c5ad89a10b464f6405e41c18da209ac63f809707f6150404683a11b01061e377818715f24dec37b870316762a940e08a7118fe025c71b83fb0a8239041d0914f0896341439d8e55811a36069a18fd1070129c695783b715a6103c538848127c22cfc3b287eb1342168c7518b1715f22c8c3ea856b0c8e36042d48a8b222a392e7bc861901d2) (ReplayFast.packedGroup 6 0x5542fc8860839f2b7c020870f21821bac0e7416b8bf621820aacadf0da62b64020815515ae1c3419f8a7908c62a4c84b86eb02d62b02231cadf14f20764020870d0f7a1fdc4cb89c7141609ac18d805111962b6c2e3863d00d62b041cf8aab08c613142a3868109761f2c49c876115ba168c2b58da90b5113160208997073e2aac38687bd0fee13842398ae10f6a13063e484c488c70c6c0ec897912f624f440c8681131e42341ee9220867f01043698ad9132e0e0c8609359074a2a4c5558d61158246dc18d833f08c615343b78645134634a425dc7a10f3e1bfc39f8f5715c1118e02086d321822a4c18d89c7148e282c2318433085a19cc1ee8b6916a208f466c446391a223344598bc119461e5411e8606867f010463488d11166328c810823517562b6a0aac4b515be010419f90c126c60554991876515ca34e4611433f82aa1b4c56c8a5515be155425a804114f2014c2d681d9067e1c3c3758adb0c7a01ac3408ac1126a0e8c5e0936b194e3b7c572433f8aaa12d44e38a4714162a4c9b193231aa2011c3b8833f128223d44dc84c912b614ac231433f872e011c18d81d910b6201440c8141195a263c65c833f07c105563698ad914aa2b7c2aa84b50bea01044e38a47141625cc4bc897b128e31ec45388ef0b4624f440c8a19137227b40aa8a7903b21a0431886370c7a2b7456d85971d8a16d42278c0709024d8c2604155896a2b7c3698ad900824304549805526c6308c1d2897d09a2303456d868115c20724679815502a62aac8af80c701ea0e4413e8a69097616ba611c041218246dc6378926943312d456f86d315b201042d686770b8a430456d8a9300aa25f450c831b158246dc984843294ab12d456f80410c821dbc52a8c2326c64c8c570896f12f22f0449e900f158232742d683a5181932763b786411782403c56080410c9e152456d81d912fa29e2611ca930ede190425a80410dfa4c8c358896f14f22f048078ac112fa193c56d4a5595be19042aa84b500821c3c86086eb14f216b456d81d90c9e342a369c6d30bee21824dcc64325a9256e37e855513da4bac3d18771105a340a3d9c7070f6523f61cb8047183226e47338cac90c3310457448238aee00fc2c78a5502791b4e02083c10e1a2b5c3838ae108b61c3c2bb84f1807e2a4c042cae9186e20aa008caab0726168456b8041152600449b187c9008e0c6c3e58ae51d8e2b7411a802d170e09ea024c4a50caa16d2020c04909e22b6476e8add00821c4c04285f707832ba44d98ade810b13c476e8add15b2021453c83c115be173443046258c6e343c4ad443f8df22ddc3d68b708783012402087130f6502160428c23152601040248bdb158213c476e8add15c61184323862515b50216020804917b62b046118a9307162b8c12086f90ed231e4042881c808310fc2788edd15ba2b6402483c10bee2ba456f8c3300810f0621f8ad709e23b7456e8ad900922b8c4118adf05ee2b6c1e08c23174d0f0656c85cb15ba159401f8a79213a1b4c49c8a93121e1b3c1e0858c904710fc166882290732fc45744823887e13c4024804115d110fe57184f115b23b7456e8ad7087e327456f42f78bee0bda21fcac1087e20e4549838b09e200fc57188fd10462aaa47ec43f0cd622f221fcae315822b5c0248a7900a60e3437b8cc3087e2a4c023824111f9330e024866b202132762fb8d08863f0aac16f820305f20c7a506c46d16b921260e48cec89e313c44248049141a2ba25aec0f31d312126278804915c621245ae8c9d1ba611cc3898fb7197b138426e853300bf495c02f4c9d95be2a4c560838b0df2090456b899d1c5216b453c85f5008e0764662889120aa16625aec4f115262b041c5884915c61be4120804913062b5c4ce8a79008e23f66628889174a439c3c7484995c613c45498ac1155611863b4846089e321242788ada9093212447e83a91ac20eb453c8ae3158246dc3b493a291fb37440244849a88e01223c7cc6f15c913c60978ae883db04fc0a080f5018e3a642cd404995d2012462041cf94f205ae56d806b8ba6171c31e8e5c80932b8c574816b039e2b7c31b876915c21bc402489c7148e282c4ad89a1133e268c4a288db1a5250546f68481109207b4549806b248e0c6c8a58b4f0e9a1d043d08adb0a9a19d42b58cc90bc6179427888fd00c6055c3c7484995be2ba43b48ae10de229e42e38adb025e491c3a0882b8f922b920b5cae902d62b7c0e7c7f50f7a1f043e4804915c632f41d6812f0e320e8c56d8647105505ae31b8ae30ed21fa44d089450b4622cc574804915c205ac53c8849025e2b6c9c68db1212e2b020b5cae115c62ba431b87690fd226844a289a31a52269449e816b0bf6505424086f11bda168c4e38a47141607b4549806b248e0c6c8a586a7169e1d343d08adb18aa20947398cc925c505ae57187690de237b44e38a47141619f433d81d903ae07442a68a7913da07b43cd8a930e9a452c62a404995b23b7456e804914f2073c0b58adf0bee218631b81d90cfa24d45e08d1a8deb18dc2fb85650de237bc4d0890f113216220b5c16b15822b8c37a8ae90fea45644d946f58ed22ba484b8c330f92496a0e7c16b1582012453c8ad90b9a2b7c0e782cd98662ba20e7c04914f22b6455580d50b9a173c56b816b15823b745718add15c2271c5238a0b212e))) (q (q (ReplayFast.packedGroup 6 0x3d43e0882b0f9a0e0c56a8323105f3c9c4d088b3191920ae3e08383002246dc8fb87c923361fcc4d089a7116620647818e531551206e58a923f16dd1efe18491908f6715ac819478f976615723bed22f15851b3e4578a75071e2aa2335c2351a6919263878c7e8c8b32fc2d6ccf705d1160e2b5864901fe16aa2afc113125113c62048dbe89bb196c7b744c18cba30ea178c6d905e21b521e0c39d1f7d08fe1d2839f23f106f6060847c830306040a041ad86ee1bb20b8ccd506c905ae30b859882b70cb49f340c38b7216d408b92128037030c0de801a8187030c0de817082ab30243be8d1082a3326c1bc413980222b9a020c77d110100ce32684090fd900465748041002202140198c40810b1fd4711403395be04e40a88ad9008202145608011273a29e42e685650bae00cc570816b02aa271c5238a0b07060e7c1d18aab22be1b3c54980d5122a1bfc4568cdf17d104e60208997002100ce00880851582054456c815500822f6c53c8ae900661fd456f823f15564acc56e856502b500ce0d68011808200443d98ad715c2054456c845b0082021456093e909e10046020808515824fa40a88ad915ae04e45708adf010a0104560801112fa2a4c46280332566336a09ccadf15ae054456c8041010a2b04008897d14f2173c2d081550da2271c52381e315264d8c57487c915ca1f2c56e863702723d0440941e387462e32008cad702a22b640aa8adb00222b7c31e8813126a2f04653878e802319ac0a88ad915ae2b6c2e08085220e2b0401f81550082387c53c8ae90f922b944968ae10e0e4c6c9368010835b388c020416b808206b45708707078205ac5748ad702a22b640aa87c915ca1f2c56e8637125e204a0b5c041035a2b8438387ab010a2b040a88ad902aa1b445238a0b096a2f6c53c81e315be1734574823f155626540b58adb0cbe42643e1423f97b61c1c4b6839f20ea4a5c941805100e60fac2af8bba83c706b457087b3008106b634e878e82d718f43d5890b17c22f0448b8c2b126e3b3463e81ad05e619f40ec8d5a80671bfc0428ac102a22b6401f81550082116c2aa85cb0b1224445f08801126e38bc0198a7912fa2b6a042c04102d61c3c549815115b21c3456b870715c2116c01f808482d72ba40b58a7902a22b640f18adb2312170c3e48ae50f961d940688adc83c71f0c0b580411366078c2528815047e01420f1c16b13662b7c53c815515ae427449a8bc106ba46dc80e882a82d705ac63b8aaa82d705ac02088ab15d201041ae91b7218226cc19a81510f9224fa0b5c15115b22ba44d9939915b62b7c0aa89c7141618f45f38c4082a301040a887070782078c0b58051152601040a8870714f20554336805f15ae16b4231d09d039f23f449d416b8082054438381e314f22ba403389b315b62b7c0358ac1212e09649da83a300a62f2a0a8cae90082054438781e314f204bc56d89b315be01ac56083a302a2010438787bf0fea073c1fd8ac082a305448af8a9315c205445558463129a05aa231cae9103220140f18a7902a22aac1c98041063632b456b870d136632141ef846280bf1c1c23984dd09c2128c02f41e382a2010486081e3074a387c6068aab15c21ed457487f50981078e574804103c6388c8608a930fea2b7c8db831b0da62b842c186ff0a9a1dbc69586448da72d4c71141e395d2078c5608041218210143e489268b072b04202804121822a4c18d815115560e1c6b089c7148e282c570915f0f6a1cdc1ee87cb15ba1e5431b89a3134e33646948819047a0d820f1c04121822a4c2c18ae882a301040a881e30ce74304118d3591339078e57480410462078c1d48a9302a2160e3fa87c9236e2f24572898b15c115f667b8cbe88071b2497c822d044a32a21f9c403039a10ca118c1e307523edc1c18151158229e456f81d915260554020831b00d62b6c4658ad726c616b4023909d1272250442a8c7b103204fc4178cc483c720e40a88ac103c6073c54941e38082265c41c85ad14f20544020899715ae2b041c7870315be155402086d1138e282c8db806b211a29546f988d082a330c40a88ca10fb62ba20a8c041073e160c6188997180e4d8c5498bd7022a113c0aa815105b6030456e866b03c505462c18151186201041cf8997180e4d8c5498c0d17ae16540768115089e055403b82310a3611a419f80c115ba078c3fa857d0fa9078e53c8ad715be16b42aa86371c5e2ed46e741518082160c1cf835706aa0b644cb8c07181a08c400f944f08f104561cf89972182387c0758b731f8201540a882d9091e33cc08a807703c61fd41f94607873e0de45d881c31f710cfe1cf825f067d160e61885970fb22ba2268c47d208e1f5411082ab04050cfe1bc8bb1059b070c091415582aa0cfc16684d08afb2f5c383870d0b2e3d642cc839f011211e42c1825f0a260de45d89353083e0c04861873c89a31344574452b93820e02268c04102aa0cfc9f487f517921f2440d433f82aa19ac19f44c983821f5219fcac100821b4c56c81550bea388c3de87c115ae1bbc387838315260cfc4ce8a7909762b6c8c485c90b2e113c02392c10b323e940638547098b15f409e44bb8b2e4b047d283478a2638c219fc0410da62b643de870f15261f041c18bc915c217d45558d6122be1ed42cc80c7068e22a45bd816b8f0a1e3a0aacadf02d6) (ReplayFast.packedGroup 6 0x145607f89c88a170f4c84d44f58ba218cc7928f3a89e71d945a0448f8756123c28541bd837a1f0a268cacb1d922d6a25dc7070d8d10561e8893088231d94522440d8e222f421fac033105a1de472641678c4e17a42f181670c9637921f8c7070e2647e21f2c357045a27341aa43e39bde252442f434788e61c4c65e42a9873e2f5c32c871c84d31d843c88e010dd908ee30f83e90475095607683eb1df908ee30f822d06b2187c11686230eae165436642339522406c5614117979e045c91b85b483c31f4c00841a1981a1f043fa915483332ae454786f9026d00860298121012230a43838c0d075e094c010416b84520a4a04ac01d003605ac04a86850c2e186c2db85b518c23e5c2cd4095803605ac3fa801d00a6165c2cc80c71e2a0664223847900e601d4a0683f5047647242db8e99181618c485e81a10e1e4fa476f825702da0a4c3068095079e00446b092091342229c59b8dc5157d06862cb8199088e166400e801b08f201cc11d91c902d6246c2db86310fea45548b58597089e1f440f04199803a006c2cc8597089e05ac3fa91550b6a16e40ff865b0cba01cc038801520d211e400f823303321f0c1d18b37154e45ac61b84e68333031c8aa80530f7606646898255051e2afc5468011061a0c941e983ff07260d14636842c833309a438e416b803a06842da85b90cba0aa40cc906902d50aa60d085b50cba196c00a87bd0f82006c1d1871d03ca1864134cf1b0ec21e0c95e41ffa09a08ec8da41e5803a165c2cc8fad0d32438c71841a18f820e0c3de801b003a3e6c0d083a309821c747d684ab0dc6145400a85b307020fdc20b81e50c324c7a0d0c7bd003a06847f48f9900e6144c7d241e1a2aa2cdc8798b4083431f043de801b003a47e438783ae8037007400d87bd0f8212ec61883a90c2e411c30c871d03323e6425486e30b3602241a7913309a106662da85b90cba00d6834924f08f2166a00dd2c1003a014c00d85b50b72196c32e8685219e00542cc9069073e2f5c01a871d04c2424c3df86ec806b095485a82fb051e089c10e807708d203ca00dc7f5006a2f5c5ee801b18061f445eb87f517ba4ce200dc0350f862d94255801b0b2e166423c834f0112144c0a3ce4926bd006e5b28bdd12361f0c1c18bd70fea4b0400e86090d0a185c82385b708f203d400d859b011241ac20e82a9236e134411a8a8d15aa0db445a8c1915f6412455340358fea4b0400e80530f76051c867859b08fa165c2db9047003600d426081a10e3a4d2c25486e3002a0664044841709a106868dd921b04aa09448a9403588fa185c27a92c10b6e006c07a90470fea1eec029906b0122023c20e81990e3a2a3425783e3044e007c0088269051e06843c58035012a1cf20d0cad523360e345c28f028333411c3fa84a90dc6022415484d0828f1bbc3fa801d089e3e6422380750c2e144c28d8599037a02240a386310cb619742d984af002a4c8438786df0dc60c840cc87d1055a0fc489a830b040a0fdc0d08c210d6d06860d08a9e8333106c72c87d4828f4b042db81e10d25007600e88bd075631dc0a39025169603ac34786850c2e10347cc85b4828f007445e87f5028e483494080550332300c1d58119183e09e4880900c83334a0490688bd0fea13cc2ae4147803a31dc45e87f5033207fc3878146833306640ffc01d117a1fd41d58c770e3a2c2c76e812915f61fd42d08b37186a2c920ccc01d18ee22f41d5897d0e1e01543fa819915aa0e2c553419992fa1c3c00887f5272e46dc09485a10cda07fc56a83d7146629bc0cc88b311a226842198bc30822271443741999e0603d40cc41ff885a234446788cd116622fc5e08a3314de2b541958f031b1610542a78b5a803b00740ff83e50fea45343e092871fbe0d1c01f87cd236e145c55b8a8f13161f248f9454f9786370228bc011007e298a1a3c7f51ef218640a48699068e165a1f2c01d03fe0f9438785170c162b542028abf0a9e16dc07a8c831166268480e84e68a9f18c4793854f1341182e2608e7f0cb64caa2a7c94511662cdc59e8987090216e45a780f515aa4d546414517803a07fc1f2870f157e004459b89ef14de2bec59e854f24de26844cf84810916121c4598945117e2d3c42f910515a90f9600e915522d607fc00e871d028f25f40a341ff803a26cc9318f51029b42cc0a3d35502271f4498e401da41a00743de8f510a2e0f945b284ab0f1e05340a38685208e16dc08b81ff0225051e3e18b6507ca12ac2cc814701d2037c32e853b03ff00541118e48829b00743e1920d1ea2145c5b283e509561e3c30587bd136601541178b9303fe088c0fe83211a6a18549a993451cb21f540a3868b0b66053482d8dad032e0f3a0a3c5b7028e1a4a30acb93044618544d485b71a8e1b1c3df8e590ebd182e32a8c63028e05143498f950c1626a491845179366333200ed20d00aa00743fa87bb0332046428b413795722aa498481368a2f1c1c666442795722a3c554930903bf090440e4199884e16da00ec707241a015470f86970b6e16e432d8c29095e007c28b801d03be1a1c0cc86cd12660b643f28ccc83331d5c666401d9c3e1c1c0a686990332007430c91f70e0e15763e883628a2f157428b807512651a5e3e08147105618c428a86970a6616d2415c0f51c3e1c1c906882b0f9a2afc90687071c3e)) (q (ReplayFast.packedGroup 6 0x2cf418d856501aa1be41068263128a077430790e50bfe17f4240882109be0fd42a38d2a84c72a9c37c831b14de28cc4b989a108364de20eec90f128a1644644860e83271a1c08e8051000a1c4c01f819322d61f4c5928b0b16322a345a0802d0b86268448785a318ea32246de4193823a00142f7411d8d0e0144002871317ae047402f81931dba1f4c0ce80111a3a2684459937683270474389800517ae1a1c028819306c60676389944c8327047402f8713000a2f5c3438b2515aa2c2c58c8a8d0b862962092cc8128310476389800517ae1a1c02886e1023a197c7a3411d8e2600145eb86e10d0e28243e8811d044a1b2472489d10f0246040ee84670e26089436486cb003e004426686930e7618c469a8b8b046a26844598d66823b1c4c0028bd70fa2004434380510ab61b846e987bd14121f3ca25849f094a128c0c9819d06b204941168077023a00543c18d35046a2c645928ad506563e8a0cec34f1b862744364412580a2156c1ac822d00ee031409281b7011e067413185f50d1a3e7c2708761089e44743a489a0832736441a6862d0d961b2426689d103261a4c3188c2d151a2c2c2e18b188ab7156c23884e08e93243c01f8b0b16322a342e190e08dc31f440028c028d0f347c00286870bdf00fc6724467a8961ba45fc873b0dc100163e6800488371e84773851107ea14247c6420d862e0f741068973114e0d02133c6f91342268c4a28d2921ca0c5c5b5404b934a24f44d085a3121e35bc2df8dbb1ac627943a492f11c0d001601f800500220a940af40058f961c4c002804b0d910016389800508ce1b1c389804b8fae1ef2002c7cd0e2633e43e4822505664a5c1f58d1f1b860d544988321070626cc20d91b7040a05d400884b504ce43b46c88de111ee32544d089a51782215445985a3127a001494689e9009617dc54d8b0d159217bc540426780a21c4c40a865f0942099c314830b002a3cd45cf404b9bc2388433e8bff03b24e7c53b804b15011816091860489e713cc448477981d60f920a2c1451d311d7e0ec8397027d1b7e0e2906928a100d62da85b9038a00d234cc7611a691a5e6b9878a8d1f3cbc58c45ad8b5a1e82345c419082e0052343c6870aee1a2c01f8b251dba1f4c9ac92c522d51a1e5ed86871616260c6e983ad21ae3332345cd1f168215dc01f856500be2f6c38984b525da27bc5198a6f157e0c8c9aa83850fd6335c4d0899f134e08d445388b31d62219446d8f7510323ed47538c830d562cf44ec808d16324b141709021020e29843fe8eff02cd1a1e3fb889a8cd701441a346518e2611cc3e1814b8296166a324c0ff01f62d5217ec64917a20bf49b5460b89e625e22c1c4f311a9153e7a5891917c232ea282cb110f6a2ac2279c397008e1c0c0ec85d10aaa21645d4893d028238bc84e80c7192d11ee36581fd1d010d2e57b8b2b213a2a22148cf3d17f9051e2ca81470111017e3b2805f168109a63088bc50ca1073e62c8cc480bf1d948cd82690ec21f2c23d89b31d9213cc91682910c9209a43b287cb08f6466c4d98ec909e648b4148835d2482132c31b8a6713ce28ac3b787710da22a8c028831b072e073c4658b1517ae171c76b805f1d6e1bfc1a588d1127226844c7868117421844977434b842215ac63d85a313ea09d42c1834a839f1d94551922d1d92466c9a4930f0ba23adc0e7931685230a445689149134e01ac40c8b15211a1bac55144f38f96132c8cd826913663b2431b876f0ee21d943b087c321820e0c1d283ab15462b4476b854f06463adc3358cd888f71f2c265876f0ee21d948cd82690ec200fc999847b13663b242fb84f3162a16fc282939d269239d47f78dcb12723adc2d18bf9090236f2282c5bf0bee18dc2b28a6714560a4456891491342267c4d283c317f6168c46d893d0a0a27940848de30bc513ce99987cb099609a48cd847b13663b242fb86370eca1d844be8f490522464c9a4447b8f96132c9998765233648b423d87f51d92490431b85f70b9a19f449a8941178220643e691a723424fa48468aa288f71ef4134c76523361c3c551847b04d213cc3e584cb0e0e3adc386860b16561fd404a87c1162a0e0c32387cd002230e45c58ed713420eac61888b315122de4568460ba3361c3c23d826909e61f2c38687071d6e0154336860b091e3b5c3da85168a9f0e4410887b50cda0c6c53389e714560a4456891491346269c39b8d2910320f741b0447b89e61f2c265919b0e0e3adc386870f00aa1bbc3d587af0aca15ac999876515462c5404a8ec90c16123c4be8ed70522371c108847a8a2f1f348f944cb8eca2c82134d33304d2145c76b854f0eca132c544463398ba2f8464886b88c2b1f3400844cba3361c1c75b870d15ee116c3878aa30f5a13cc37785cf1b0e011c76b87cd00220cac568839f10ba0f448d08397063610b446888cf11de4f943c684ca84d34ccc01f919b0e0e3adc386870f09e61f2c28b8ed70a9e1d9451589e714ce2c845518af71512116c2e7826918ba2f8447f820f0b1e1a7c35080cb1006162406985fd104909a68cd870f15461c3457b854f1512011c2e787071d6e116c377888b11da132c2638481072e09a2305cb210c6e4c3a2a7c4f30f9a00448cd870d0f961d945908af7117a1fd476486371cea17dc2e581a28a2f00fc27983350f9a1d948cd870f23e5) (ReplayFast.packedGroup 6 0x287c31e84e51c4d12ee51981e313f6026450b8039229a1f343e591b717f6286a0f1c07d0132285c04d8a27006e00e401e81e30c8e18f450d8a1f08fa3e5422780c7046e131c47a885b027a0e0c0de8c0d0f96494a11bc6ef046d078e04c8a17007200f42d7891d183212ec501809b144e00ec01b8c0713fe0e5c0f144bb807a026450b80390b5e247460c809b144e00ec01b8db9140e4fa41c989ff03c71c0c662407d8132285c01b803d142617040f1807d1445078e04d8a270e0e078c50f8237936628ca0f1c09b144e02645e48a171426170401b8039007a19b42aa81e30986113c25d87f70b0e1d4451541e3807223ac48b8ecc80fb116c37e84c711d6245c03e40998136289c01d8037007a026451181e31c46283c11b89fb0d1a27fc38083970d62284c2e7845b098e23d44028cc48d6308dc4fd868d13fe0e5c04d8a2703c6388c507809914461c0401d8037012a33142798a1e8d1b026c51381e30e1e1ef211bc09b144e078c44681e3117a280c04d8a2712fa281c1c28e23141e026451189ff0e023e1c4458c65097e185451941e39466078c3e58a1a83c7026c51381e31156283a0f1c1e3143e0264511809b144e00ec01b86fd046e27ec4be90c1140e27fc1c58795170e331211bca3303c6287c31b809914461ac436089ff025e284a04cc6cb0132287c0f1c7f51465026604c809b144e25f44fd81e313fe1c1c11b8a0f006e00e42e8868d0ebd1b2e04d8bc9144d1a3647e88568133026c5138707146626cc50f80991436281c01c868d0c6e4d5c501468d8d1a0ea44ff809b144e0eac1c1803b006e00e4202836d116a3064662870310fe283a346c09b181a289a32fc65b1cfd026e517809b144600ec3b4885f146625543e689a31a3a282a087cb890db5027e5c48cc48137026c4ff803b007a28cc3e68a0b0ed21be467e8d1c8137026c50b80671465027677582290c3d026e01e803b0132286c2b580390c8e16c448e89550dba28ac3e48a3281331f2c519407d8b4217044f4407b95fa17dc5874079953a41cc662405b97722ad202cc6cb088e2e4a02bcabf184e2bea012ca6f1eee027451b8a6b004a294c03c807b00b201f402b805b013229240878a3b1aba191c04d8a4b0de2425c52f8a4325ea04049ab8a3e813b29ac0878a3b075a303c04dc02514a601e403d805900fa015c02d80991492027404f868c804b29ac0878a3b013600941d483ad074628fc51b8a4314de04bc01f8a4f01aa37fc32f402594d6043c51d8025025e29ba012c78114b60264535810f1476293c76e8a570f06292c0128a5f00ce29ba3c1ca6b021e3f3c51d47818f0229ac3fa8a6e8f031f04535402588b601e403d805900fa015c02d809914921bcc087809f0bee172c0128212813329bc0878a3b14d640540878a3b14d61c3c04e809901360e0c1d483ad074628fc51b8a43080a0c8c21988d110aa22cc4078d6d14a608d44d9812f1756296c52787970f89045e25281168eff08ec2ce8475001e0d623a4c0eb20ca089c851410f94de043c03c807b00b201f402b805b14921be43b48bef12de2f0468e865e8e5f1f2402f46e180aa123a0c8ce7f19da06ec0c8468d8ed216b2343c39f1f9518d669f8432821f29ac31a805900b601e403d807d00ae1a348148687040a043c37f805900fa016c03d805700f240f404e809f1d8231ec4b9805f0e821e72087c05900fa016c03d805700f218d481e868d20520e0c08786ef0e8229bc3e58a570f8202743fa8a5b0c6e44fa346c687040a18d43468a4b14d61c1c02f87030dc2043c76046e1813a027c63d89730f411a36135868d023a29aa346c7090c6a11cc7ab923120ee3b92343ca6b14de18d43438a3f00b201f402d807b00ae01e481e872f12e6251c3c28a5f0e0e2dd4364468794d61a341ab83ab0d0d1a363708687946e29bc53586350f9a291c397839712f620648b0868d0d0d1cbe02c807d00b601ec02b8079207a017c04e809f0f3e2fbc39f87410dde1b2452f46e18c6a29ac02c807d00b601ec02b8079207a027404f83ab132e03ac5258a4f00be1c0c3d08973128e23c452f87071f951a361e892aa8d0f0fe46508a428cbf1f3452346358f9229ba316cb251b7a2c622f7c077208e312a2adc6c70d9211d410f8229195201da0cdc3ad01d63efc812906d0b36066ca1a45298d362c42270ca2f13d62d52266d35111b9128e3e18599070636ca24fc2790e5e39f2233c59507c9106e2a686350cf50fd611d80eb0b390d8e3f28f0701da1d5a1a6c4970a4e14a42f1426382320e0413084c10029083668e8b87195906760ce87f7117a30c405b419d841a017c3e7819d26b221fc3868bd716162a349aa8ad516324594592420d833a4d6443f870d17ae0782092c7e9024a1faa0f0cb0b151a4d5456a8b190fd604042e189a101a222cc592917b03c10676336811d096a3b74585819d188e1fa44d0899f1346251446d8d2913de28cc5378aa7166e2c9459e8ebf259e0c6c65f81dd0f421d2c3a685230aae240c482882d16d217fc0ab8d1883bb452c3bf840712a506763188edd0d1e047459e84b1073e44ac0ce8011124641647b283f70225067659b925124dd064e3e88010823b001401f811d19ca00140c9889b0fee19b408e8687032a014438984b5007e017c0ce8edd157e27bc5198a6f154e2c945858a8d1682)))) (q (q (ReplayFast.packedGroup 6 0x175c31b80990fd11cd627487a725721394362c5dd020909563ab8255007d19fe0e8882c8cc70a7c2a9c2a10c9104163d486c10ffa0f3414f82a10f0204143c54531807e08ec2cb45258d461da429287e91342267c4a289610daa149c51844f78c12154c29884f68aa71824705453580be39b226cc0ed0efd10ee1be837b046a254a1a6c76d259505fe26c87cd15ce19b44528b2302de27ac45f88db12c20d343998e9f0e722be43a284ed09d610ec3f4833113462694694893d02fe17ec2ee87fd079905fe2aa867f02fe058c0ae88ae82ff0f2c1e6817f0ff9136633688a50d521aac65b899f11b60d3421d8af8869b2c8c4b08b91166a2f84336816f13d61f344528ae701722cec29a854d0aa6136439f87570e6605d435486ab069a0c6489f434d90520d3226ccb230cda3d5c83f803f16123c3c22785651ade13642c445358cda229405c8b3b164625845c88b3502de1fa44d189a51a5224f43cc873f1eae2c247878de90cf6136658b8117235910ee5918b2d02de15545a184d9087615443a184e90e6a25c226cc99b23c110ee4f587cd15ce20a413b84eb069a17ec79187af0ae632dc3bd8791133e05fc3ff8ef2869b1b043fe878b0fde0ccc4cf88bf079909de2f585e70e8e17ec36d40b9965a05bc6ce89a1128a33ac24089a31a52267c4b088db211e1d9459184b501722cd45a1874108222e446f6876b227e13b40f882b70cc616d405c8b430f9a2b9c596816f211e36744cf89610eca2cd45c881f1164610442768741134225144d18d290ed60b9446d89eb162e0d342b584e51e4617d47878277204a2af205ccb2d02de36744d0894519d6269c40c85a3211e08d43b28b2301722c5c21d8aa509b22a2c4fb940120022b4c07a8bf7138a2af226cc7170d5a12d49be8abd200e2cb401f8b091e1e012a21dcb2d1b3a26844a2876502de2c5c6648b230ad6269449e89a31a52267c46d85a3121e1a9c18b84d9007e2c245a28f0f1c3235bc6b18d191dc610ea26ccd9d133e236c4f58ee50bea17942f184e910524aba1a6cb1713d62a2c4fb8649200102e625a84810b4202e423990070b721c5c2da81c5154a199c120853515a613645a78050817336744cf88db164627ac01f8b091e1e34642b285e31c8e13b405c81f3069a003447446638c622cb44f587cb0f9a2c8c3318ae70b42125c47287910d8a1b2a4e2cf2b255d27066098340883b022420e8015010e0c04645499580d62c9a4c7c78d0f0525b61ef936c92b736d458245298a522c4a4a9c3f7206925263c586c0927f116c5d186b3058a2312499c91910bd24be3c086c0887f1da4120838b1af63e0480789a11166251421f415381ea269c0a98819039210ca496cb31153e118455b49298d3640c2270c68f224d099e59e868f188e30fc69d92ce804b00942704037806e0094133404b806e012a0b3c025006e059a324c037004a1922493c037004a402227ac037004a13d231cc037004a18e2313c025006e189a491c037004a256a1b0c025006e0d8221dc037004a10ea030c02500c1159e01b8566923b00949d24919806e009483148ed804a340a003c025000d143601b80250a19237601b802525bd102e0128037081501b6012803700d9232e01b80251f99020601b80250101213e0128037109d231601290be806300dc0128030915f00dc01293a88adf00942b7486f804a3f4a430c0252741217601291ca869300dc012834884db00dc1364839806e385a418c025006e4502026c037004a0132017c025006e00ba416c037004a27b2415c0252209194e01280370ca520a601b80251c65209601b8fe487c300941f04821806e00947074747806e1d1a011c037004a008a0d8c0370361203601b80251799202e0128a64900f00947494803806e3b423ffc037004a3c123fec025006e38ea3fdc03718a91f1601b880a801b00dc006479d806e201a3c8c0370ffd1e3601b88028f1700dc3fe4785806e00945a84783806e00944184781804a00dc416475f804a203237ac0251051018e01280628db7009441246cb804a2da2360c02510411ac601b8e068d1b009452e45af806e1fea272c037004a2f52265c02516fd130e16d8fc2897701ac53a43298b7e1bd2166c9c3159a260413bc025006e1ed434d87691bde26844d18947128a21944fa8d2901ca33241948ded16c108de37d8bb683c70df416683788327411c6d740c3a39a2b9a04dcbc11459026651a8637099501f60e38d46807b196c32e8014806f00dc517403b845a119c36640398e221294061403780fa283c04d8a27132e0e0c0c98a1f006e245c5af870d0132285c01d8039007a18f411b85b10b8e1ebc4fd836b1ea2281a01bc85100fa283c04c8a170136289c01d803903c6281c0c98a1f006e27ec9ac8a0306460e14813836a846f00e401e863d0b5d00de01b803903b20e342e3813e83c7214404d8a2700fa283c3868099142e00dc01c90971ea227fc4fd8193143e171c3af419380fa283c04d8a27010a28ca03ec099142e026c513803b006e01f40f185c50b92287c4fd8237218227fc18d81931112331413b8391071608145018b73140d064e04c8a1703c617244fd807d0b8a287c01d8b5f0326191c50d906d1406417c503914d1465064e5e08cb71716064c51541e38132285c25a809b144e00e401e81e313f643044ff87030976) (q (ReplayFast.packedGroup 6 0x17c00880550322288c1cf8c310fb60d4c512c2050022289457b8a9515e647f44c54a25944a2a0c1068a9c944b2df453984fd98d62a8c54d85d1196e313427e4a2392a613dc5be89e8803700fc8aa801b2251287e2db8bb1183e16e40e38e2c83db00fc5468afb165e0b0c02385d1072e07b40a5885710a225545e085a516821f443e7801117fa2c9250dc97312de25145e085a4943303cc7f54a1781123a5c7dc4a13a80a3a624e2c9c51631146628c8f99006904ee2cc8597018e04ec74c4a0f9a2e2cf23bcc3ab0ef1135e1d587c308de135c5c7492d884e06643da892c94170ffc00846058c0a2ec2503c5d10ea1280e5438b29134a269c49e8819211a2a840978c27162643ec2e3891e92d742b420f474f8dea25ac3a749ffa5d2439a4bac975193d2086410896e93f7004402f8a0518e2004402f87a50daa1b5c24082350b6a16e431881c501ea2e2c33389a1220222cc7b29243236e282481b898b24c127de0c68b2a8c0b3d9430381c30c091f8e9f788bc8ef735dc65b41d18f4a1554317877b16262c544e9804103a112b63d291e7161d0a9609782a5068e12b402841d183ae0744457477789d213b40a587a502c620a40ae86270eee4a8231dcd7710e5027638b8ee50c761d5c04e43a781d6187c3f183a68bb325149ed44fd8aaa17620abc43d0a4e34a43b4879b05ca1e6418c84fd0aae240c48288e30f021b2c24b8157039a102407f88348c8b1da432249f58f4e1e9472149ed87fe480c72749e995e61ed455649cd95761ed459943a7874e436a4e0c0890b310ac603a87c9056126ae58c87a9151a2b54347922718f105ae0b583ae92a72a7c3da8a8e924b04bc1d787c2921b2acc3da8b1c8fe32c4454c898b16291d4653f8bad15d913de59387b51569109e56687b51551073e5048af11cd22a0c54e8047039d0bf658e94331599087e150882882cf2cfc4f585351a3a4a444cf882912c24ae20a5c16f02ce13dc377803f029609543e687c9030d052e0b384f70dde00fc0a5821f11363b943ef809c843f13dc0b3814b007e483409786ef13662434008821f0ea2017c3e58d1d1bc226844d388b310324a5417e9447086a17143f842fd807e13dc37789b3121a00440b3814b241a087c3a8805f1a3a269c40c9295134a24f44cf88bf134222cc09787cb1bc2014c21386f707460bf448f421f96da00fc27b86ef02ce052c3ec86c90d8e08a410f847508da01dc0718598921b1f3427b44bb955212ec55847f195062c3c5658101283d109e6f087a7002246dc21a8243192a1fc494a9167140217747f7414b807e13dc37789b302ce052c0288347084e1db2328c01107fe3cac6d344278f92017c0ca803f0f7a1f343eb87d900221b242cc8205018e34741e989c0829713dc37789b302ce1ea47a887c30706109c2d0814b251220243e4863d1d8e017c9048235134634a466c8232829700fc239814b068d109e27b8167084e00fc37789b3121a19442568808884f1bbc01f8f510f521db43698426921b1bbc7a88a910e0612b4561465189ee1bbc4d987c307061ea42028651096a1c0c9448a990f921f2c47d805f18d6335c9ab823501ea023451285b68ca300fc27b86ef1366059c2568a9509ee0c6c377803f080a1f0c1c189b302ce1ea425687c90f96272c02f8af715de1fac66b89a7047a20644b68c69085a0f7431344ad8ca20d1a0b3c4f70dde24948dc89b313d22c9c55b84ad12362a7c48686f90f862cc41c191cf12a604a44d5816711562c420b3c40513be1ea43d3863d0ba64d5c66c89a1133e269c0838109047208f42d188db103224ac728896d086610b42d483dd0cee1f2c58e81671d21254e37789e9156e26cc5938a850f962c741488614895b00fc37789b313d204bc28289ed15e61bdc59890c112a62a1402984ad139927b64d99097258a2b344ca8a8493d300fc37789b30f6a2ad437e86ff155a2a3c84b92c5025e2aa453a806b0a09249627b892502dd279648e8784924b1bbc01f87a90f9a26cc00889e5025e1f0c63b891b17ae0e0c43f83ff130210a44da8b27124a2a7a4dac6ff1369279e37e8a7a93cb279437789b30f862f745eb83ab13d2279c77a49e98dfe2a624f3c6ff1d9e01ac54849e58dde26cc58887c317ba2f5c1d58ef5139b265456649c7895238fa1b7c0f506dd27162468c66933716dc8578c608df71bec5784921807e1ea48bc80ed0112080403b85351a5a44ca404caf10e062a7237dc6fb16511e563ca8cd519451db65478703155913de27b86ef167a1db401f86f7200e2bea3b6c6f1166d13de5a184f722aa301c75f44f796861bbc3b6880902d700fc2718b43157e435c57d8c0d07064fa456a8bc9241a2a343fb935502d62c6408085c918ce2fec9ab8481164a18c471f8f950f9e1f4c3a384f682d700fc5a18bc9241a30341c190d70fee156c9f4935500a62b54546826b0d5a1b443d486571d962c9463288bf12421f4429a92f719ae14ec11a82d702d5248655f87a915d210a49b883d3078a31442ef935719b204ac17583408d332c6408083890f4e43f466089210b4622e44d090570fd208d434c495384a63dea404caa7007e1c0c86b8afa8edb1bbc6038aa70e061db457d423795f62c6461f823710123c823bfc82907991db6803803e84ab00fc11d82548e8f00fc03a80730a751ce661486c68133) (ReplayFast.packedGroup 6 0x267c4d288bf11b6258449e8f2325721b143174147824e18f4336801b0f4e051c53d85c71982168c4d081a10f924cf20d0cafb028f049c31e801b0f4e17140a38a8d1982168c4d083650fd200440b5c7d100bd051e2e2863d02961e9c3e487cd00be004420787f31342268c4d285a31a5224f4660901f0c7e478c4db8f25115d049e336801b158e049c01a87cb0f9a378421a412780362bb456389d30cda052c01f85770f4e0cd458c87c90f961f3458a805f1bc22c34008855509d232dc6c1899f0e821d1446d88711e46018a01ac127151a455401a870715f6006c55f8b190b921a640b581a0824f455401f80350e0e483400d8ec708f611b411a87c30706138c3d493551632335c1b3876111662fe44d090a5229e174c6679351165e1f4c0da403595f6455400d8ccd241a2a3401a8011081e2afc1c489c5167900d68aa920d0fa61f44270401b829600fc3d2801b03da049c01a8147154e2a348aa86cf15aa08048fc8e99142611b407a8121015209540088b3d1e061da47d9425595aa2a9c0a587d30fa22c945a084eb09da095462988b484ab1ea48018f0b06d61e14120823913c61e42100d155075e30320a3c035024e07b400d803f02961ea43e487cb0f9a249402f8011028e1c1c4a9809509ee27a421389cd121a1b3c2aa840f09d213b46c18cd71d961d043a2872b047222fc4ef877e828f00fc00d81ed006a2494093871d23f23a6450990690b321f64808403583da006c01f8035028e1f243e6823b04aa14c42cc81870e0e0ac20a3c01b15aa049c5538035024e07b400d87a9028e0ae450484050402077c5434201807e4b0429d822d00ea138c4e387070402248426442b9857201c454342b982961e943b48b7112aa268c5ad87e900221f4c62f4147806a07b400d803f0572051c3fb8bc90f7a0b5c4fe85970b360d3c366851d0c561f4c037c5ed00dd0b5e01f90050d863a6450990690b324604a224147806a00fc27192c10a7601d41168e3105ae271c38388fb08060804918814726590b5e01f8035258214ec03a8e31045a006c0f682b9071e052c3d482d70f760b742db8e990c624e2c3668f2700be1cfc2be42dd81ea20bc318869085af00fc960853b0806080491882b126590ae601f8c0d0f820f943fb80ed0a763d9c158d4071d31023e4478a20806b00fc01a87c103da025409387f719de1f243e587cd06a6017c5124035807e02540f6801b016e00fc04a812700361f243e691b7006a2c9c54e898b165500d60a5801b03da049c01f809507061f2402f87cd002246dc88e89a31a520b7411a89a5127a267c4b089a111661f2c01a82d7095612a41198f0301ea16dc333808f011a0ae41a7808904060a6c15884790b2e17d41a58b910a062a7a16ec7a919ae08cc0e742d7803607b401a8481007e0254093814b0e3a1f0c1c1803b0f921f2c3e689fa824f00fc09392f5075204bc04a9138857300fc2cc85190b35049e01f812f03da014c00d91550e2a0ae432b855b05ba0c143ea92f70a7608a491882d105ae0a4c23682571d32284c0938421079d095e47d825304ae278400a8f350b6d0c1638a855b13a21d4c3aa873b1952094c86c42b9807e04bc8aa871519e107b601f801d03da04bc906819b22a907b600e801b007e26740f6915512a613dc4f487c90f9a017c5be801083db00fc00d899d003a07b43e487cd00be00448db87eb1342267c4d188b3117e34a409b82af97921c1c0d2c7d9031706942cc4137a36e052c3d481371702490c0c58c9f0e5610aa0f6cccd00e31fdc5e4403b954e2b540a587a90f4a2cf412086d912b222e49aa8366806b00fc2dc80350dbe16d200dc01b288e015401d8071032200fa038c03b09fa2cbc00d84fd007601c42fa82af007e052c0f68afb151a174415c870708c50ae62e8855523f2113c717880112760ae2157d447154d01c603881ed986200ec27e87f680e300fc2cb844f0b32031c01d84fd0036511c0a58aa7032a2cbc03885b701ea2bec2aa8a8d008e174426240718c6213f401d8b2f007e006ca238aa70b2e052c3fb8bc90f7a401403887d100be3e3c4d18d2903da4f02038c4fd0076006ca238aa703da31c201dc4fd007e006ca2384e3003a130401d85990b2e3b847d684751c621a4c318865b0caa005429587d5083a01c41828301061234d43a9873c80e300540a5803f03fe01c4071832104b60abc72c82031a3608144d08c7b145f30f4546441d873e022420e8f168a57005420b82ad073e3c5c04442ad802a105c78a81ff01c6065c15683ce83ff07fc630852b095d00ee00d84fd10d200fc00e94470296411c30d86850c12185c2db803b0faa28ac553819518c2166c23680f3044644cc11a825f16822bec5468b3d008e027c5b34a2b873e08b47f1403b807e511c3aa8a2b073e00ea515c7550fa200fc63083ef0b3611b40798223063d21a601f84c1003a2f2461887bd0f8207948fc9437208e11b43618e9916ba0dd4899820305561f5227ec03f09fa18643fa84c103c913f63e680110f92017c01f87cb0036511c02a86ad0322140c5398a9509fa2a72281c14b007e15dc68e831b1346269c6948819197e1e84728887110d2140c73a8b2a8a07140c68e899f12c222fc1ff831b0f524ae439583c507ae018c70189db031a275a513c06310e1006e01f801b0f921f2c3e6812f012a))) (q (q (ReplayFast.packedGroup 6 0x1ddc2f24137891a050a093c01b1685044e00d89eb0f520f1c1e2815d02c6038614f829d0c4d00ee751801b80761f3400883ff01c200fc00d8caf00761f243e680110f960334093805f0296347418d89a31a521e842a38113026e262c5428b1d031a2c9a09bcb2113ee2a22089c7f50c324b047d240e1803600fc657803b0f921f2c3e680cd184e0cd4008805f096a052c2bb87a9153e2a6c55189bb0e8213b42748d1d07fe26844cf8947117e258495c8b91054220a41e383d7118a018c35b88e108490336008805f141634744d089a7116620640708953212e0332070ce510a590336213803f025e4b14187403b8226006c01d803f195e1c3459e9155184e2a9c0a58127151a0e5c0668ad5073e44e40c9807501c208d43024127807e3f0445e80eb075633bc44990a2822700fc00d8caf22aa044c546812587562d8c0c14113803600ec01f8caf0e1a2cf48aa8c27154e052c2718397019a2b541cf8a1f2272047c0c984dd002a01d407082351eca1efc20b830103821f54261873c81c31da43d286d712b2255440289a31b6e34741028fe3002103363d481de8077006c01f8caf22aa309c5eb87c307060eac7db80cd115600ec24085b90b6a137c6ec81c50606199c83485ed0b31033601f801b195e45543e183ab17ae309c4d580358f9e4ce200dc01b09c600fc01a8125073e049c9f481370e0e03343e487cb0f9a017c08a833f1332022430386e3089a11a43e0800f0fea289465040cd824e04dc383803527d20154092839f0036138c01f91290f82068419f89990112181c371844d0b2a11a40dc80e106f63ee45ce80cc81c300d4092839f007e006c09393e900aa04dc38391290f82068419f89990372022427186070dc61134234859504c20fdc08980e083733eb40dc81b706f506865089024826f00d45eb8124824f00d40928bd7006a049400d814b0f4e1e94093813716322cbc59e863d15f640fc2e285a30b16268411a8f6507ee1fb209bc127003605240d08125007e1de497a81368343052c13341498f9e15e209bc03f024a4b0401a8127073e006c271871d05520f9429d8075145608b47b387d519423f0c2368467059e022439e8d73215a1a5c29b896b04ca43a2093c035024a0e7c5f88125006a00fc093828d0dc1049e00d87cb1bc21f3400887c900be00d4092839f029600fc3d28b8b134225141ff8a030dae08d45d8860703c647243f08930824b00d40928127026e05240d081b5807e1fd430c8f790f82165c1d1871d0e8e1afc53841a1829204dc09387c90f9a1f2c092801b0296378488b87b50022017c5c589a1134e251440c84ad21fe1c543284149826e049c3e680110f92017c3e581250036052c4d98de1222e2e2c4d089a3134a269c4a28d29127a2064256929503a23cac94885dd150104de09387cd00221f2c3e48125006a04dc9f4814914f62bc457782911559052601a81270f921f2c3e68137002204940a48a73151e2a741488a9a829300d409387c90f961f3409b801100be049400d81490d5a140a0a4cde100be052c27b8505139a24342e287e90aaa315c27580d1134a16b43a082c1000224f418884f5150904de008805f0fea4fa45e48953141627b42964127824a00d400d8a8d15f64554093870726ca2a9c763847b089e04dc3b08bf90902453c04893510296138c01f87a71632172479088eb122e16a431690fd0fa618248a84137a2aa1c1c9b28aa7151a2c6455f85c911fa234c4d18e510fd200443e9868e824f311c57d8125151a006c0a584e3007e1e9c3d28b19167a283c7c88b250c6243f47ca86091e2a17ca092c0350036052c7a8812515f6455438381270f9e2c946238a0e824f00d47a8812522aa1c1c57d83a50036052c02f8659141e2c92092c0351c3e006c0a587c90f961f343fa805f1bc200443f489a11346269c4a28d291032049451181ed222612b49e08e510629049601a8e1f0f92017c00d87f50f9637843f489a1128a052201ac01b007e049c01a87c90f96017c0d08137024906864ce8147a04a0e9c45e4137934634a44cf88bf134225144598035028e049c3e680110f92017c0d08137036a07b6157803e836b00d43e680110f92017c0a38a228343049c01a87c9003605260a5920d218243fc3da9112806b051c093803f006a066c4ce4147824e00fc0a38149006b00d456a41498e9226720a3c03f0c321fd47bc85970f8205248718f92824f006c0a392c30036051c586812703421f243e6805f1a3a00420d0c01b028e2c62093c1270036051c5878ac714fe26844598b1913a61ea43e487cd0fea26cc58a80110f8213ac276840f07060d9c1b4900301f2132c5898bc90e1e1fc20a3c1270036051c0d081ed036a051c00d87a9244a2684092805f0fa246dc66741ed836a051c3e787d30022017c88e89a111662de41c18a090f861c5407741b5828e049c00d8a8d03431ea43e487cb0f9a017c008840f034226dc5418a8915021fd44d984eb09da191c3e087f3070626844598f03283a21bc0848107150e1c3c5398239047a263a0d0c7cd00221f2402f87a9101e335468e4147824e052c3d387a514ee2b0c5658ad50f921f2c3e689b300be2b2400886471f222b3c383870f260e4f8c5484127824e051c53b8ac30b8e2b544e1863d0f4e1f243e587cd15a2017c5648011182e13a42768ca701a2) (ReplayFast.packedGroup 6 0x4dc3e6835b0fea2c6c0c08b0d18fa269c40c8011153642345408d1f15de1cbc5be4181826e1f3400881270fea019c54d818115de1cbc5be8b1a8303019c08e823b1dc904de09387f516362acc09b806715361cbc0b38aef203625ec40c8e510c29059e03382a5023904de3978137163e2c340b3920d0e0e049c3fa8b1b150201ac9b28ac882cf04dc58f81270fea378458d8a9b0fd2268c694901b15de04741a386d300a104de09387f51bc22c345598b1b0ed204dc54d831b08c21be47a68ac915de04745ed866a826f04dca238ac8829725142d18d70826f049c3fa8b0d163601ac9068a80824f049c1ae840502962f2458f8b25026e1da40338cb50fd628049828ab28297052c95d8127164a04de3688a9b071604dc30a4127959230c45598b2515924c6c3e4805f1536049c4f6801082972f2458f41378656103c45b41278f9a2c92082c55526d240fa05ec1f303ee0bd203fc78300fe092201dc7690dee495200dc01b007638e205cc38f16ed00ee00d803f017a00ec05c8c11168502e605e803f00761c8c00d8b4323722af43e587cd0c323de47708b2315ce037c27684e903bd00ee01d801b01722c5c391814b0f4e2a2c09387cb0f9a2c8c57386470eca0414552816715f204dc59d818123722af4385818315a64ed404b8b4d0a8239520c1c3890305060600d87a7029602e458b81270f962c8c01d816715f204dc59d8105154a1d943e68b23162e3ff406880f52175059e00d8105154a00fc05e81270c321f343e5803b01723da42cb85992372119423780890326003c11091e91ff9041600d81270eca02e458b87cb1646191c3e68ae7007e02f40828af91ed22cd43a08fa682871ff43f9410580362a2c0a18abd072a011c093876501722c5c3e58b230c8e13a427684eb0f9a2b9c01d89eb02961e9c01680d11342267c07f885518f622fc46d89612572059c2f28105030a06020b3c4e909da0574414902d0c4d050e00d8127151600ec05c8b170f9a2b9c3e58b230eca13a427684eb13d600fc2bb87a9066a00b4068899f01f622fc4b092b902861ee444e879d0ebe1ffc150815d0799050e00d81270f962c8c05c8b17005a267c4b0803b0eca034427684eb0f9a2b9c54589eb02961d045c88bc70aa500ee00d92af0036050c59d80bd01722c5c01f803b024e18646088597237211cc57c848d07fe35f201dc01b00762c8c00d80b909f22a2c1db814316761d8c05e8b170e4600fc2eb86470faa18647bc8f690b2e2cd48dc846508de1d040c98089001e07020a1c0bd003602e458b803f0286049c3e587cd0c323de45918ae70b2e191c0b38b3523721d046088a8b09f2064c23283e90112070611083530706060c569923903a1060e207915d16f1059e00d81270f962c8c27484ed007e02f430c87cd15ce3de405c872321ae3b8427c8c110402037a0a1c7230a69044e7918f41174102f600d8b4300362cb405c90f5162e27ac0a587a70f961f345918ae709d613b42748765005a267c4d188bf11b625840bf8d291e464ae439584e50ffa1cd43cc867517f502e600d814b01722be405e8b2d024e1f2c4528113196e1c940c140bd80362d0c01f8143017a006c05c8af90f961f34725861916462b9c54585971dc21d9423a823900ee1d5c364820504520834552414380362d0c3e68ae70eca347400d8b3516861d944cf896117220a6c3a0814b007e02e457c81130c32165c22789a1128e1adc10289a31a5246e49608c111ef21e643cd8547061a4d4c0b381430c62420a0b3c03f0c324b04608800f00ee0b7c3eb8fa48287006c3b2899f12c22e4414d87410296113c4d089470d6e08144a2803f0f9a2b9c39184690112080c7d38235154a094c9ed41138eca050a05ec01b01722be40a580bd16862cd43a087650226050e59688a50ef5044e00d80bd16861d943e68ae701721c8438d91b9166a00fc30c8f792582165c089807708d2022410e82531a3a080c90f899e822700fc30c859721ba01d411383e91f3247a423f40bd803602f400d8b430bae006c3b280b915f2052c0898b2d114a155465b899f134605fc694872b0f31044e00d87cd15ce13a43b2814316761c2c552803f09c6271c35689eb0aee08e429d82b507fe34744cf89a7117e20640898e5107ae289a0a1c6ad003602e457c814b007e3a8c59181270382186477082390a760ad400d87cd15ce13a4276872313d600fc2bb81ed02860a840b383ff0f72044c1eb875e847300fc7bc801b0f9a2b9c27484ed0e4603b40718201957a077e0f38166828713a4275814303bd07b60a588c1117e25144cf85a482871b4439185df0bba050c7c741df803627ac01f85770f520f341e587ff0ffa0f6c44e41c196461d8c59688730c76060e4cf872b02fd02e600d803f0306435c7518b3b16863da405c41838382006c5a18b3503061f343a08b3b15ce2d6438887650c6207467d38aa48383006c01f900716861f2c0c18b3b16b22f3c19e93511d05060e00d8b430f9600fc0c186190173229405c41838da2060c00d8b430eca1f3457387cb16462cd43a091b9007e12d44f5814b189640940078a8b0fca1fe41ff8d1d0cda45dc4d189a50902365c0ab418380362d0c3b287cd15ce46e401f872302961f7499685971b5e119416d82d10112080c11a8a0527b5050e00d89eb0f4e26844cf894511b6)) (q (ReplayFast.packedGroup 6 0x8460c89550c1e33a43668121840a28ba071c5cf17c6163a04fc44f104603d42db8e9d0b7101965e08b5f011d00860c08afb00422cbc3fb87bd17921bbc38a8b3d188e2a9c5be901b15d2286c273402180421c1c38a80650aba300a032c0210e2a1c1c0c0801d00ca027c50683f0813f4b041cf853b143211b47b340658302007454680210e2a2a9c1cb831b0e0e2cf403292c1044a14ec650807514560f448d18ff51d1d019603284c100421c545538181003a2afc1f884750d8638c404f859903721a4c318865b1ed6133c574409f8042060400e83f10d861afc03287c1151a1c54553839715f6011ca1b87070dde1a1482385b50902027c1f7831f0fa9027e5538b3d0fa244cc3078235013d019626080210e2a1c1c0c087bb073e08fc0f288690d863a64823916b06ea44ca010c181003a1f0c3de80e3003e008426083a3073e2a9c55f80650c621a1432d8599055a3dac00840658f860e7c260801d0b6e16d41ba8065047e338423a85330242411c03b8f7121450486111937f05a2080a032d34b0dce266c86192b10446428a010c0e3030200740c185b70b6a048404881b70f1e1a4c823923126fe00842ca806483071ef43e186850cb619740ef801505fe0974645824f075d038e0c0801d0f7a1f0c02981830d0a196c32e85991dc23eec00a8089236a038c257934f099a07fc1d7822904ae0a4a0c1c7c30b6e060c1d1839f26ce03ca0c1c5b5090216dc07a87c307062b549aa818316ca3cd48e490bd0b32428c17f86170c36085c4d088b319062afc0328402842f40743f58b410ec22744743418383022bec59e8c470dee35fc68687ea83031c4c803818111361fdc38987c307061ab44f7803f16160474135927107460ea456a9355157e0c8c0248183057215942ff85fd055e23344518fb51df61b6c43b821703de3af2024c0491db90ae638981810f8604741d183a9157e2c2c9388a8d01aa00fc0c18565055e242c45185911cce3bea157d355178236843f58b3d0ec231ca154c9d91679060615782a9030204749388a8d16162b5458c9355180e2afc00b881f0fa60ac61e98010855f435c0c042a98302435c6e983a302390a663e98ae883030a646e983a303010a6614c92c51a3e333214ccad516322a340808f47188e07844c18f63157e1a3c9ab42978de225444b888c71b3e1dac3c88f4484031bc434d88ff10763dfc4338fa112a225c44b282e5087222846cf876b276e0802141c05f2579033e06780d71291099654e863d1531095600d913684a71f142254239997e327c54a42098aaa2bd2100c76314624ca46f6879b0c7210920fbc29505a60a5a0e8cb250f9a07420f9c31b09e6323a0e8c35b03a107b62788e5f18d107463e4813b1536060c58e898b164107162e6845b082507066a88f890af5064e87c8b8a827707449f4813b15de4b1454081c116360744387819315fe2b244bb8b0d1f9e12942dc88150b6a071414186670a86429a09dc1d10e1e4d940e08b1b03a21c3c9318a8103b2064c57f813b0c02180c0c18b1d13ae2b24a0c838d03da1904321882d0c6a248a0f6d41903822c6c0e8870f24c62a040ec819315fe172c2aa8183163a1a0449c893511de2f046908dab0fdd07060e8870f0381074659281ed13662c7c58d81d1164a1da40f989431782347430a41f39636064c57f8aef258a2a0409d8183163a00fc13589d703e6309c55941f38ed2173430086030de2013407289a110621b042a686710fda4a74204878083a3074458f41ed963e1c6457781ed03a22c6a0f6cb1f0e322bbc592819315fe060c58e87f50f821da41d194190fd61f244d093d5164107465928183163a064c0e88afe8327064c54082011fbd077e2cb82b10b31064e0ef8b1f27d207dc58681ed0325077e0fb8b0d0326060c58e824715de425c0f64193963607cc0c18b1d13ae4b343e087bd15de0e8c1d486ef0e1e2b24559890d012a2c7c1918b0d101e12342b7413b83062c740c98aff03be2acc10492cd1fbe2bbc54082390e1e2c7c09d8b1b012a1f045868769074613545649419223504ee0c98aff04123f7c54092cd15de174411c870f163e077c5598183163a0e4c84e81d91272215409d8247161904ee3878fdf259a1f048fc813b0746146211cc7bd0413064c57f820183062c7459287f5025e2c6c586820915020eb48608201048e2c7a104c183163a01ac56483a30402091c9f48b1e84033f3c57741df83262bfc0ef81f7825e2c920efc98503be07ce3fa8b2483bf2c346138aef163617142aa8b250f9a00446f081a28327077c58d819315024b1457781f321822c7a0f9c183163a237c2aa86fd0b96275c34d8d570ed22c34536874b106223bc69085591cd5077e0c98a8108b22c920c9c19315660ea459281df17e22c6a0efc19315660ea480a81de83db01ac564406d83b2116c37e8555213a310c49b893501a629445e0874b00d9077e0c98ab3164a0ea40c18b1d163e3f3c57781d19bea37c20c9c1930b9e17345778b1b0e3207064d98b24832703540c18b1d03262bbc75a891116f62c944788df083270e4c5928719096a060c58e826b13ae26cc7e78b1b074601340ec941911a224e44d086831a961faa0c2cbdb288e01540c88ba68307049c5924181995e047209bc22b0e2a0ea414a829905f22fd41048ca125ad049e09b92f5024e) (ReplayFast.packedGroup 6 0x15a4694881912663c3200bcad5151a4d5457d802f16160084a0d803f166e27bc3688017157e301c99c8aa71d7e00d40e8867900df173c2b28047071a1244195806f017e030405b864d0066073407e89c9134d0306325876f0a9637f410686af1b0502fe3b8823d19ad02de2b287850f021e0c47688e717361a7c401849b0196038a037c6471fad00d60108034802f2b5454680b70cda4d540178b0b007e035400b85d70fa600441e9881f173214446ff81cd124d005e0108afb005e2c2c56a8a8d0646035419a838d26aa173ca0d803f03a2005c2b2858f17c23b2a02bc02f161600fc0108b37167a3b7434d81d10aca209a017c02100ae01bc017870f19e222ac04a402f80de015c017802100a21a2404a80b700423afc553802f151a2cdc57d8095165e1fdc0f98c31226101be010806f1d7e2a9c58c8057005e2a3459b89ef072e043c05f833f073e26644cb80c701122bec30380470b9208d46628889112231ec5e0864f10b225cc3088511027a05043c080f503a623b41bd937907ee030429a410f80de008499c8b190fa24d5456a802f151a00448bd88b3134203063e78cce80df01bc58c8057005e2a34010870f180e4fa455f915515aa4d541918787116222cc63289a11d72333c62480ef09461f44158406f80ae01bc553870f005e1fdc8058f4680df43f402b802f00422cdc13587f71c464d7202ec1711e05015e02b805d005e008403784b51ad61c7404a8cf080df015c5538021166e2cf402e81dd06360744378869b188e00bc54689ef01823554353806f16321a3c6f785ad0c8a458c66489a70a12192406885c70aae240c3c0878b02c207340d940c1967a077418d86f1188e25544a289a312e6348c77380331b1a1e843c0874b1f1901be010802f151a015c5538397063601740e88b37167a1bc462389ef090216d431887e91346269c69488191b1a1e843a691350e96148c3e88011234606347f980638aae018c483405780ba07440108b37167a1bc434d8c4700de12d4613909700ae455456a93551b420c8c81889a1163222cc4a28c8317da231a037c05d005e00846b5809522fe02da02ec10f15f604fc02e87f725990176010806f22aa0172037c7cf027e008401780b70eb62f5c06087d300de165a09fc021188e04fc3e7875b037a12c41cf92bc827f008444a410f80422cdc59e86f10d36311c0178a8d096a04fc597809508fa2c6422785c9046e043a09fc4b5004219b444a871d19e1043e44a8aa680e339fc5a786310902488c3f4402f805e3f7c3fb802f2182498c37792c5004200740a48266805f04fc03887d3005d01c601090b2805f008459b813f22622afc0878071074a3d442bb802f1cfe2d3c08c8e7d0a7e0df4043c1c7010d00be0e88b3d154e008458c871d00422cdc4f784b51bde00bc4d0413f821e2cf403883a5004241b40758b7303a2266411081fd04f22ec47b28b190d1e03d41fb856b199e26842d185b1187e44e426b90470b3d043e0388e1f074a3d4438680550fee068405fc02121661f44141407180e20084258407184620534010c18100422c640388707181a0e0c05f92811ea2483455f8ec715aa4d545538323046a0c6c7d182c9164a0f4c14c40bf80e21c1c0108b1903022bec54685c9017e2a9c47e88d31346043c5eb8abf1ca22ba43e987d103a2017c174410f80e2008458c818115f62a342e48707017e2a9c47e89a326aa3cdc66740bf80422c640c08afb151a17240388c0d0746301c56a9355232e04044598bfb13423cdc5924071967a01c49aa80bf0f9e060457d8b3d0dee01c49aa8ad500422c646b5843f241a2a9a038c18100422cf461f8afb00e2468c087813f288e35f48b587790f9e35aa09fc071234606040108b3d16322bec5858edd172e0742087c07123462cf405fcb410302008461f924515f501c601087d30d1e2cf403889a11b3a139a038c021030225143e8918680bb1f4c8b5402183022bec010805d00e22cbc5858b3d1dba2e52038c05d00e1027e5978b0b27ee50bc409405d80422c2c0c08afb13de007454685cf013e1c1c5b28c0d17260e0c102810f154e1c0c023831b11fa32b442b88b511a6268c4488ba9027e2f5c05f8ad526aa01740548f8b07e62f0c24085110f0a131c2288790827f2a340c08afb0e0e2d945c98205021e2a9c0238c0d07062c2c2e78abf045e0ebc06a84c103fa26bc78c410f981a0e0ca2392f51b25027e0c0801d151a014c0108b0b007e2cf476e81d10aca027c135944705962b549aa8da102da2afc1918ecb173226844328c6507ba22cc51e8c8301f216ba04fc02116163b740e8856503022bec59e86f7188e007454685cf007e1ab45538047013e0cd41cb8491030636843f5813f073e0fdc24088c91eca081411a810f1879060e553831b15f61bdc4f789a1134631ec4a28d29145e1a9c9bc87a1058a14247a186da827f311c0c140a7872e215463d813d027e331406581cd0d19027e0c0801d151a2bec5538047188e008458585cf157e0e5406a80a701ea04f44288bc1013e12040c1c5b50c621fa204fc0211616060400e8a8d157e0354553839515f6173c02380a701ea04f442b8edd03a2159404f8182814f06040108b0b003a2a3457d85cf1dba07442b28aa7008e2afc1ca80d5013e311c2db85b90c621204053818383022bec59e86f7003a))))) (q (q (q (ReplayFast.packedGroup 6 0x1a6c0e889a10aca2192005d097002d002600b800b212e005c004800b184e2afc0178b0b009207442b2803f00422cdc56a935506460e14154869b1bf63682005c009002e22ac0178017033a2afc0108b3722623afc5538b0b001201240e885650cda12d401f89ef167a311c0058c5d1362485c07289bd08ae033c286400b8d3625444b8899f02aa452c3f4864d0f02363418d890325b900260178009002e00843e98035033a42ca004c68f03a22c6400b802f161600fc0108b3713de01844d0899f0012251c4a285c3151a002c59e83e3130e08d42408033154e06748988abf1df215fc28640338e32309c02783ad052a07dc92f8caa80171a3c58c8061134222cc2d1802f161600242e18a8d001631ec019801726b22afc386802f22222c2c01f8021166e27bc5539131109e0e4456a8cdd074a08d40a8400b963200bc8888017007e1d84623870d26b2002c3738abf090208d482f85b115aa03d49f483a51d1245ac1bd8419014901860e88b8b05d205ac5744009963200844d089a30b4634a431680090ede12542918b3d00662a9c75f8d308067005c01793e9258a0782004c021166e00bc01f8b0b163207444d0890f013e444434780570b4618b424089a5127a268c6948947002e12d44f780330d961d3418c8061167a1c34004849911c6240c0058d8d0f3e2a9c2ab866d0bee19f43fb8dd50585002e3b086e48013168c316890f128e00bc8888017161600fc0108b3713de002400584570d3e02dc2b3403380422cdc017803f16162c640e889a1121e027c888868f00ae168c31689a31a52251c00b84b511ca00cc3a680610932115c34f858f016f1acc35d8ebf184e2afa030c9ef0ed201841f1409f88ba17f465d4057933e236c4d0890f0bfe16340bc85e48067239458c81d11342168c4ea80f50c5a269c40c89a30d1e00bc8888b0b007e008459b89ef0d82015c546803315aa4d540838109104a20b46fe88651b4a0f841af842c80af1b04487826901f620b43c288250ee2101c43280bd1196163c096812b086500ce4a3802f002e12d4585803f00422cdc1d28033167a12649f4935908ae1a7c8988ebf0d7100ce3b486f10875005e0178b0b007e008459b89ef15f6506c00b835d017207442b2805702520e9406580b7154e0154380809f003a2c6434785c1182e030410780d30bfa17fc36586c1006626844cf890f0b4618cc2c78ef1104900ce01982f30f09034e2b28cbb12162f0448b88d900660bcc4ea85e501662182065cabf00422cdc05b913100422cdc57d8aa70e02015400b8057074a00bc58580b903a21594a0d803f13de032c4be8b190b8203044de86b908a6083c35080cf07222faa060c5650181032e02b8021002e1c747a840b7802e015c05c81d115f600bc5858021166e4fa459e869b0de6311c04f8271016d015e0178b0b017207442b280170042506c57d803f166e2a3402985cf01962afc22180d50b1e242c4888915174a2dec40c93e9167a015c3e3820506720cdc7a783a306f20a3c1fb830d0859032e57d802f16162a342e780b903a2159400b8021283600fc59b89ef073e034c9f4891b154e011c07e8205145e0e5c248888b18ba2f843198ebb08a6163c35088ed01961e2a07ec01701a64fa4553802112362cdc0178afb0172074404f839f16162a342e78565283600fc650835722d240ec0638197233e098460f858f01c60fdc485848117823ccc6678b1881a7005c1cf8afb005e2c2c54685cf017207442b28021283600fc59b8b3d0d361bcc319895101a63d3c8b440d381a602e40e88afb005e2c2c54685cf167a005c01f8021166e1bcc1cf941b0aca1a6c319899f17ae0a046238cd281a702e40e88afb005e2c2c54685cf167a005c01f8021166e1bcc1cf941b0aca1a6c319888b02422322060c9431296245c48989d5198e163a05cc02f1dba005c9f4802f00422c2ca0d803f166e2a9c3e78c37168100d63e7811a802f005c01a80b921822a9a05ccad5004200bc585941b15f600fc59b89ef0e0202e419183870422030406987d303a24d5418d884f017e1cdc347864d0c960f741ef8ecb0f0a31744de86ca813f027c58540d381722b540088021166e08441c38afb0e0200bc585941b07a6349c4688e508183008459b8211005e2c2c01f87ab0aca1ae4592894d0fa622b425f8010817300d400b8ad5005e008455f83ab0f8602e459280c122221f3c00e9214818300bc3e9801106561f3c8de40b9805e2bec5858021166e175c05c809f965e4fdc04f8bbf042502e62eb8017157e00bc1d5826b00aa2b5457d8b0b003a4d5458c838b06361704667815317f502de00e8b18806b2bec0178b0b006a170458c85cb165e007400b4035806a00bc5858021002e506c13584230042008e1d5871d0f85005e56a8021005e2c2ca0d8afb007e2cdc54685cf26aa0e3400b8b3d1dba1a6c37981d10aca02dc19780b9008e09045de80c10922008c2fe858913122444284925c81831cb424388eb174a350a05cc02f16162a3457d85cf002e00d205bc021005e2c2ca0d8afb0b9e02dc76e81d10aca2cdc59e86f30d360e3401f89ef00ae23fc1ec883d01a622c42fe8943194602e4122893e816f00bc58580d50646015a01ac02f16163b740e8856500422cdc59e869b15aa00fc4f78c471b4226844cf89a3134e251c487894510ca) (q (ReplayFast.packedGroup 6 0x34c81283a715a9039e06980e70f7600d407d87151f9e40545668ac3159e002c5658ad5025e091c56340fb81a6039c3dd803501f6374c6068acf00162b2c56a8769046625bc5e08cfb03a2401427f40fb81fa2b52073c03501ce1f0a069cad50f9a034c561889b159a22f45548fdf1522084418d84270f820e0c08740d380162b2c45e8aa91fbe2a443de8ad50f962b240698707159a214c71240d3896a1f2402f8233287625ba01ac0fb159a2b140058acb007e270c01a8acf1dba26044c687690d362b2404590611586159467d92c51342267c4d189a71522251c48789451132236c694881906361a9c61b8d330d72164442f89870bca178c6f687a10e9a02b41378523087a510c4f94035958a03ec069800b1596265c56185550b96264c564808b20c219ec5df803481f7034c6e98ac3181a2632069c38307562aa41d68a91158a2b54005899320c2034c5618005159a084401f831b021e2aa45488ad5000a2b343e880fa821f2aa456091b71ac2142a073cad501ce0eac55483ad01fb2a4456687c901f72b4429a90d481cf06943de40d38016034c072c7cb0115034e25a800b1596204c49d8d290e5e08ca066c47507e9032e01f8b090aca3dd2060c22b0eae003c07340bd9652347c3bc8edd15ea2c1458f85cb0bee18dc59e87cd15c615540d140b989d217f42f140b7978a36f2052c1cd0812235a04fc0ab06d1025601580270b2102165618af5152a460c57b406191b23462022ca7f17b62bb201dcaad01aa29ea01acac304262b3200cc169188a1e1200bcaf11cc60114587400b80121fd40058017006600d400c86190b2e1664017ccd10a261a5200cc01107fe1fd401f8019155a1f243e58af70a7a00bc57a86a3102e267c618877c805f1fd43e48af700220ffc9e38a9513162f245794019807e0064557802f156e1bf422d803b15621f2c0e8864721e638d201dc03b0f96074201dc7f50f820e0c4d9801107fe159401d870f074648ec6b08ebd155100ee55b8a8f131638d2017c017003229d455785cf137e00441ff87f50f96049c1d9802f0f9226cc0338abb0dde1c1c5478ab9008e205c8bb89a10902121c24585b901ea029a017ca7500220ffc5588243008a3ae498d8ab913462a3c010c70711f900663fa8c310fea1f043e487cb03a2017c01f801107fe005c1c183a900322b445628a7713862a442b285cf0e060c6c4c58047092234749f189a3134e1d143a18d2910321bd436587a1086621e41068c190a96073410c902d0f0900661d483830f921f2c0e8805f007e00441ff801706562d6c66b89a1133e268c4d38947116634a440c8f030002006448d802101f226cc38e86d1005e2ccc5838aa308b601ba017c03f1d1a4edc2a8802f1606262c54b402f928e15944788865239e07d47f9894880432a2453e88f1150900661c180110f92017c5ad89a111663c0c00089a31a52267c46d88bf07fe0cac66b83a90f96074401f8017004221940fa802f151229f45398e8d0e064f8c18b8551003100be00887c900be2d6c4d088b3075226cc3839243070600443e4805f16b626844598f0301f200043e581d1133e0cac01f8e8d0752008443286ab0f22268c69488db117e1bbc383840b276e154400c81a880431f2c0e88021005d00d60198009001600d40088335002e1fd44d987150e0e40440da8a60806b00cc00883d3064a0ffc004800b002e1fd401a89b30f96025430c86ef03a21f242cb87c10b32113c1c180c700761ed4a0888a911462dec5e08eb91eda2c5201dc011150a2bcc58882730b92020c7b583a3153d00d600883d3064a0ffc00b87f5007e00ec5428b03031e4b241c980d5114631945e08bd9119e459c7288a9f006a15946128be50bb6474201dc0110f92017c3e581d10076332c024c03f064a347494889a1133e21944b085650bc21044583403b807e298c4d940358f9604ea019c7cd001100be2b28b07158a493426d89ff0b01008638389b280331cfc008882900321cac14f880d0bd2193432585ff125d006600887f507960f341e891b70032328200ec95f107a1cc4399833109da13a414e8948802f007400b87f5250e26cc7ef88bd0f9a00440178a8f004238d2017c7b514c500763fa87c10706453400e8fdf117a1f343e58bc90f9200448db881b03a206643238f6b14c22a5401d8aa0802f1fd400e8fdf117a2a7c55b87cd00223dac3e58272801700243fa808513661c4c38c800b117a45340cc892d005d002e00489b30e321c4c0058c33002e2a3c4a9802f94c2185200bc0090f92002c61989b30e321c4c00b89cd0a2d005e61989b30e26005c010c7650e4614b455b83ff03f5005e3918c3313661c6438987cd00220334530400b810a1fd43e0838313661c6438986ef0f96074425a866d0f9a1f2400891b700be002c40d80170c6200845988aa113162ce2010d1b71a3a26848e188b3128a261c9218481131616ec07a9260802f1fcc4d0899f134626944a388b312c2490c69491c3261a4c542088741131641bc0ab8a728017332c2b586470fe626844cf88b3128a258477b9243225e10443a0801b27c637f45484009802e00bc585803f00422cdc0048b2f18022cf476e8d232862002c37881d127ee2684553819d2262251c44c8ef88017005c6138abf00162b541918009165e00bc585803f00422cdc59e8edd1a46) (ReplayFast.packedGroup 6 0xe5c09489a1134e31ec45388b3103212fca16842d156a0f444988ca1040a09d411a8bb10c0e078c8e440798016005c587803300220ffc00281bd153a0e5c4ed86ad181a2ca4422912506361be44d089a3134e25146948819264e1e842198ff3058e14240e6874f0d46458c01b4017802e303400581bd153a001400b8dd315e2011c1cb803300222ca437d8845036a34741068ab51342081463d8e8b0d0e01e2037ca9d164e00cc00883ff13162cac57886d113b600fc5808b570f9e01ba00bc00b164e00cc00883ff037a2a743e080170fed07764cc8a171fd5074600d921880df01bc08741bd801606f40ee81e5160200240e881e10aca06aa0e8c00b03a200246fc8b2683c3002c0de81d103c20014094826b03ba07947e781f327d2004c1c6803300220cac38780530b0a23fc11a899f216e3b7c26841f3960200cc0088b2713b62ca476e88450d36043c68e85651342268c4d38947121e25144328d291032384442f833312310796005812f2271078601f812f165d07760028129075200cc00581bd001204bc2ba88a3156a0e8c843801283a3063c0dec00b165e06ac0de800b03a22ca458780051aba425c57841d1837a002c5878005025200cc9d5942d1166268489241bd8012002c587803300220ffc00281290f9223dc4d088b327d250b20dcceb903571f2c087400580162a0c00290c1001606ac5878009150600149628af10066004459486f7091a38720d5c0050012002c541803300224304097806716523b7401f8b01164e043c34d8565108a34744d08865065646640518012800b002c0d5800b00122a74541803300220eac00283ff181a2c9c00bc98b1bed001600581b9150600240de800515e23b740878b29153a00cc00887691a3a005c4d08e8b18ed06f600581b916023b7408785650066004454e8b290df22a0c1d5803f0636276c593869b22320ffc3b48d1d1316077405189a1133e26945878de1128a219446d85ad0c8a34f421d8cc90d4e458c19985090e9a03d4414880d101627cc0e58834837300240058a8303721f8c37041b9801606ae54e803300222ad40d581b7965206d67288769240506ae019801100162ad41e98a83153a00240d580130f92134472f8fda8367002c019815f002106ae0198011074a303427b815e83530e7c02a800b0fce008c019801103522a5453985550ba207643b48d1d134a24f4340863124ce31aa0d4c05500161f9c01180330022068453d81a58ed22df20d0c03303520042011c055001600cc0088b291542008c0d081a515721f9c54381a987fe42320d2c00b15422ca4019801107a60e4473b91db10922a1a0d0c00b16524a244698d292782056402f40239542004c1c580330022440c18d800b165206747288f5f15722a1c05e8022833b00cc008832b0851065e24680b6832700cc008801306562f7c781850f23b105163e087bd1fbe0ea40a287150a3247e20a2c5990b2e05140ef418f80ce00220c6cb0522122a5c4a78aea830704bc004418194e6500454c41798cf619f42aa93b282e3168c2b5940110ca1a74544416b962a2c4457687510e821bf44ba410d908204320b4c56b20a216aa0b0caad20362a3a0acc7c90011055e3e5800882ab2a6480d8aec82a7054402f8f8f2622120c4d183e31a524c4a0a8c9b516621be454f414d8b8a174453f4149934226942d1893d1ce62ffa03dcb0f16222bf403d8aed1212084a05bc0b71d7105062b286371cd62ab46a08a7a827f17dc735876901a22bb209ec9df0de2220a09dc5c50dee27d2096c9450b42052c9c34029804e00a41a0412b89da13a44a441278ece4b2a088c37d20b23faa064c82d0f3502be1ef8c870192044204fc0af013d04861ce800f22ea4dd208dc8dd19d5043e0e88b22820b2d645e785990cba41a207ecbf3138102b6829832d06cd00661e9832511a2233c45388bf068a0f148b382ed035602b40bc801881f71e843cd82c50a121b2a073c0091685039647f83330039034e0098ad281171a6c35e82f100fd004e56a800b1596264c8308012809b002c1a34035a11a0ee473b40138f9a004c548803514ee2b048db8192802700d453b800b1596004c5638ad5009a2b0c6138aa90f9a2b048db9274809b00d456a80130016056453b8acb158e171c2aa81d90d0224d45e087cb0f922b2402f89dc8027002c009870f0dd62b1456a8067159a2b2c01a8a770b9a270c0268aa90f9a21fc5608ac301ca01b2026c00b159600d453b81d900261c3c3758ac515aa019c56685cd01aa0134561855508b6310c04587d3158246dc526404d866a2b1456a8067159a002c565801304d600d453b89c3096a129402685b511a224e4318866f18b61f4c04540138026002c56540138026034c07380fb184e2b5455485f51dca2b1c56787cb159211ac2fd82cc81f700d453b80e7158e171c336815903b22b0c2aa8681126a2f046af40e781a604bc56a401395aa034c09780130f9611aa009c03514ee034c0978ac70b8e19b40ac8acf0026076461381051585004e554803514ee034c0978ac70b8e19b40ac8acf138605b40ec867d127224d445385a3178230542d585a9092a124c67d929d03a235243248d79159a031c00940d3958a3b74564800b01162b2c01a8a7703b2173456a87cd0c4900d601a80e7155100d601a80d3133a1f8c56a40d3806a))) (q (q (ReplayFast.packedGroup 6 0x8d42408bb11eca44040e186670b6a048c0ee411582b200145838a7d16062a5c02f87411b1a040e69f81a0801b309c019801100260cac00b8159199612d40028a09020626ec54f8a7315460fe402f89b50e822e0c12281150f6608042b88573001a0a5c4708c5d12c21acc2128a44822b1d040ac805f002600cc00883f904a9040e01991b7141200cc00880130656056400b8b77116a2554665805f02a22dc2041cedd021e001400580330022040c31b87970bee29f41ff81d9010631343f64103800a3b7408786370f2e00cc68d89a5127a05e2080c7691a3626844d2814b127a281c53f40fb806646dc504819319aa28b2078cb051bd633fa04ac1d70cfd01ee4ad85f710260c7434d8af28043005c081810f258a002c01980a3051a36440058e63007e001431b80331a3601ec4d085a323aa48ac2fb83290639005e004872f002e002401080670e0e31dc43f87cb012a0396002810f0c6e1e5c01980110fd2269449e80e10bee05e204cc2770bf2179a04ac70700661f243de87d7030d008600b8009000a00cc0088021007e026463b9359218225f4377801316b626844cf89a3134a243c46d8d29127a08e406e87cf021e03842fb809481c32bac5be8a96812b18dc2b288131a3237f404a8f2315e6059441288ec81bb1f2c02180a1021e17dc9004099802e002443f815901ba1f2c0878005001600cc04c801081bb00243e5810f002e21fc01080050f2e002c019801127d2004c5ad8637134a24f4041817903b217dc53e402180121f2401980110012005c097802110fe001400587cb021e026631b809912de2f045e94099923608e405085550f42473c3a0930e80f31ccc0708730802f005c6038a99000a0024005803300220ffc03c8a7f0f9642346f088cd17821cbc5e94079980e005c0048005001600cc008807912de2f043e487cb00be37845e94079a6b21cbc0aa406f871a076420089e51e0100d61c681d918f226844d289a7116624f440c90030d023c742008f010a9a279200bc009002e00d4383806e806b005c01a870d00df01bc3e140358b42005c005807921da00cc0088157021e00fc002863d180e4d6c2fb8179127224dc4a0890f0b46236c40c8cb321c23464063809902ee116c01a8a948133001400582fd082a4e4203cc5a100f22f24446801700164d6473181571b22043c002863d0066004406e8083126e236c791809881bb168403c8bc9111a4d6400b81571b22043c00281d701331f2448d803f0c7a00cc008805f0132273c54b8aeb16062c1c021901b0d3a25c4072896e813317dc04c80a115ee2a544e58af3197e1a7441040998bee15540788dcb153d01e600b800b0b424d6473183ab02ae364408780050c7a00cc0088079236e2e2c05b8bfb1342267c4d189a5090203d448788db1a5224f47918083039202643e493370a3e14e400b800b0b424d647318157021e00cc03c91b7016e12046c8803f000a004c37286e9060e2fec084800107561f6c1a98355213e32949fe80c701ba4df4113844d00ee113c27d858f15d6248c58140998e1e4282041c6810cfa17dc50e40798f92005c00585a126b2398c1d5803302ae043c02f80d101ea2ec460f90bb04c2107c02a923480df002c01f80050c7a1684019801107060ea41d5839f21da004c8db8b8b065601744d089a5134e00046d181010212243c45985a3127a20642b18f4b14e605f46fe8d631f163f6c22083d50061005e0ab81590066005c010c1150ce5005e0878005002e171c2e28c07151229cc53d899721ae0e7c54280210025005e08785a1000a00cc0088079002e4fa41cf833f132e266402f8089086e01bc07d8a7280df017c002806f153e2bcc305901a80df246c02f80050c7a002c0198011261e07642b58741047225cc4b88979128e168c4b0893d1d4239cc6ba86631721005e03c810f000a18f42d080330022004c041806f1f0a005a037c03300f2001431e85a10106004c08780111f0a01bc5444079821e15ac002863d0b4200cc0088c0721ae017c03c8013013233040c080fb96fa29ea04cc0050c7a381203cc05f0e0e01e42a28c1e80f300cc1fb9101016e120499b406f94e60086019801106561d0402f8d8d12e625c40e88170802f2a24019810f000a309c02f8a7b13ce1d046bb8098800b005c037839f001600cc002812900422c3ca1688b3001226849d587c911ed01be0058021037a2a740198011156a2cbc7aa8f6a804301bc0de802100162a740198011036e2ad2037c017037a00140948021075e0d740058ab5153a0c6c1cb89db0066004436883ff1ca2234446788d318f6229c45f8d29097e15d48b38009164e0a943e58af110121f240878047195a2cac02f815d198a081c07d8f13049900860198011002e0e7c009832b00164eac0de8a9d063600141cb81e300f2073c11a81f31a3a26844d189a7116620641b4843302662eac5788809004201ba0f9c03300220cac54e83970ec2276469a880900dd073e00581bd000a2a741cb80130066004419581e3275604a44ec8809039d078e5949073103901e600b839f0012002c01993ab000a04a40de8051153a00443448af110121f24595805f09a2262c9f189a1164e1cfc7458186802f005c005803300220ffc03c87ed03c33d540044079837a01e40058ecf153a00cc008831b164e005c58783ff000a) (ReplayFast.packedGroup 6 0x37ac0258aeb17b64b14222404b960a3b74087803f000a002c24686f709663dfc70493f6808b010406e8edd021e00142fb8085007e003400580330022011487d8b130b7e057c0d192c50411011602080dd1dba043c00285f70016012c0228de11cd5011604281290066010406e8edd1b2200345768045258a1122025c04101ba3b74087800500660044021803f0c7a0bdc2fb8b8b0652012a042c041001643b4019801101ba3b740878d9100860c9401f80051bc2026c5c580850bee26844d2814910ca24f4000869b0d622ffa06ec04127d202f601f80bb801a06ca051c157021d026e93b8afc809b0f4c192803f121e229c2c4897f1cce0d0a021c00b001a016c5588041155e00fc002803300222e2c0af89a1134a168c49e8ecd01ea306c55c8edd2046043c96285f71cad010600680050016010c84b93e9009a0104558805b155a171437b85551db2052c7d5409987fe3982020c03300220c94026804327d2425c0068005001602647ef9263241a1bbc3fb87cb021e377c5c589a11346251c2d189451a5204f4020908123fa27a44948af280831da4576852916224a440208ded02c605744914099809a010c9f49097001206ac0198011000a18dc080829114f5013602193e9001a2ae40219097009a4fa4042c033002200145898a8723da49d2026c005001600cc0088fdf218248344f190fb16262bd459885550b8a1fdc1ff8b8b03461f2c4d189a5021e34a449e80b70bf217ec4dc84891245010e021804d1c3e3d440068005001600cc008815f0fee0ffc89289a7103202145ed83711c9e2a8454a8a9904ca1da409d40858066004400583ff224a268c694899f11b626844a288a700361bbc00680050a0a254c905863d06363dac3b4879b137e2adc6f68cc90d4e1cfc3a68079282e043a03cc82901310136021800d001600cc0088079009a37241ff8caf06e101e600280790c7a001401980111716397c328407980860034019801116262ac40da8a9880870034002803300f202143838f511d8e11ec2278043156229fc5768a990b061942021c0050086001431e800d001600cc0088b8b1342269c47788190ca24a54547876d1e7229d2042c07900660044005800d000a246c042863d02be254c5058a2313d23dac18d87ed0ede15542e289bf156e268c4d28d29127a1e8c79289b90e96248a042cab115322c4495b8e50809b00cc0068005009a004203cc00d000a00cc008939d21ae01360268ab114fe2a641df8b10809b00cc008800b001a001431e815f12a6282c7b587ed21f229d2021c021017629fa010c5c50135005e5478aad14ea182c0b0400d801a008400b87e30249005e006801700424b141d58dd302b2332c002800b0066004401f8edd021e010c2b286371bfa004c05181531f1e08d44d08bb11eca168c07a83f71d9a1fc2021c0171dba043c00683ab00424b146e9815900be001401980111606010c54b86371f4d00860ac805f001a005c00280330022013476e810f004217dc5828aeb160e1bdc63b80e10c761c540214021801a31dc00b80210e3a1bbc0268edd021e00fc0ac800d025200140058033002201e457a8aeb15ee14f40428ba7008a398c31e915b01ea04fa03cc01700421c74377804d1dba043c0ac805f001a001400580bd00f22e9c0098d09031902f60068017001602f203cc04d002e3b7400580f1000a0084087803300220bdc0d28a9880431bbc38a800d000a01e42aa8159009a005c76e810f0012017c0198011004218dc5e98013134a360c49e80dc80f3005c0268edd0a7a0564665810f007e00340058033002200848688dfd00250136006800b091e01540a3819a803b492403c400d809a005c00683a9003a02860f28082803b056400b8033009a03248fd89a5127a268c69489a1128a168c00680050016017c072810f01de03ec57a8a7b15e62bb405086f10ed6171c00e40fb829a05ac825891e81df01341d4800d00a61c54941813681cb0ea49ef80ee819300140ab8dde81771744576401d999609ac19a8033002218f42b58d45091a124c53d89cb15ee2bcc0ec8113003a006c522896712d2258449e851512e23c74064401d8ad602ec19883330f8a007443c894312de1ad49db8214817715ac0b4886501fe258c03c404d809a002204dc5c714f501360198011009a004c1958a0902b21f2c087800d002e017c002800b236e18dc66b80e518e203ec04d824103be24d45398a950bea4272026c7cb002e002c0198c71000a05643e5810f0c6e003400b928900be00cc0088b8b1342268c4d385a3128a34a440c81a9062a055484081a114f5003602682d500190136028800d009a0472006c159002e00140198011001a2cc454380bb2206309c5508b3900be4f1498540bb802e0034543839f1f9e005c59880171542056459c800500be040c986400d802e05646658005006600440ab810f001a15dc2fb8565007e017c05d839f212e04440a890a903ce41647b283f703861f0c20f82e10c6e346c73c89a1133e0ccc6bf894711b6169c68c85e302c610f4293898e8177309c0ab810f001a15942bb803f02b2004c00b8ccb0066004419587b1117220f44a1886512e6017c0288151248602ec7bf87410f321acc2408d94801b0034613811517ae1bbc0ac805f073e175c00b8ccb000a002c01986371a3626844a286d70daa)) (q (ReplayFast.packedGroup 6 0x229ca0880c70036002c5108435134e0eb440c8c510392053a004c0230002005c00983850f6a00cc00883d3114e356410583f9116600346b09411013e328c0148005003609ac00c800b0c7a02641b2899f134e20644b68009006a15dc136856d0d3e3852004c0170026008c1c28033002200141e98365134e206462881c9114e0004459800d1ac23c0c07a9411018e006c1d6814e8003000400b8013000a008c1c2803300220f4c1fc801b04d600640068d6100162c4487889df132a0d9402e8cd9150a26844cf89a70212041c2d188bf10320f1417781f1258a2bcc2e280810ed204b2000c00100320322000c017001a00cc000801b0032002c90684348003005c009800500460e14019801107a60fe400d826b003200346b0800b0c7a0d9402e89a1133e269c0008109020e336445f881905de0f1400481f1241a00d43e5810f0ad6007404e8020803b168c00e403586ca269c40c838507a60bbc4d085a300ba041c08483f9013643b42b1801c8047005c0068019003600140118ab7241a12ea011c017001a0064558801b000a12ec9628aad048e430455c401b8032003401980171ac2004c0028011236e02ec00d850512a618f41b2838b063602fc7b589a3134e07b44df8ab71a52206437f8fdb1fe60f543fd904f06c1006e01980bd0032003400b8d610026002c984801b00b6066466c90d70e0e0cea00dc0090f96043c019801107a6003400b8013261202ec00d87a7003246dc6b080050c6e2ff43ca93571ed6230c4d0899f134e00040598a9902c6168c45f88db10320f142f18c5105de07c433b801d90ba020200cc00d001600cc008801d007e057c0c780330022007400c86d11dba043c00b8013007e00ec0068d61000a002c041815f0c6e28b43b489a1133e269493189471166251445f86a5127a1bbc03d86d710ca1b5429e85010766122c2c9882a8033007401d800d000a002c00c8edd160a008c13f810f0bee483431b831c8033007401f80bb006600440058005001a005c0098d61007600748db8009218205b400c806722de1e5c02089bf155a29d403680350c0618043208643124634fc0374041806600440058005001a005c0098d61007600748db8009218205b400c806722de1e5c01f8a4d02ee0f0c44a810e80331e5c01f8aaf139e2bac9dc8a7d07a623540ec803505222e6449e85490032347200ec03b002e002c00e86d1008204bc3fb8144808300cc00880170026007401d86d100160fe40068d612612057c0cc819d1d960f4c63288bf00523a5440e9373134235f4459848b090e20aa00ec017002600cc00883f9007600740208023241a0112020c01d0076005c006800b17921c1c47d8a41095200240978925106e062c02a85950c3e188c3ef937f0abd00760208183001a00ec5568017002600cc00883f9000a4c24547831b0012010c6348ff30f96043c3e48033002200344df800500be2aec92c82bd003a406a021c017033a004a020c03b001a00cc00b8d61002600441e983850082060c0118a9f0096504406380428097005c00980330022019445140438076005c00994510b3611e42548ddb285216d2020c01700260e14019801107f2393c46888cd11662f04047403b802e00340058033002200ec0af80410e1a1c4c496404180660044005800d002e00ec0af87bd0fee059c455892c807700ec00587190dd500ee00b803300160034008803f02be4b14020803b035e059c8b74041802e003400580330022004c01f815f258a05b48db8d6113b100ee019800b001a00fc00b8011236e35840028edd021e18dc8e289a71032386c9dc87690d36159473c4017801a002c0198011002e15dc01f803b212e057a01dc017000a15dc01d8edd021e17dc020800d0016010c0118ba70281010e0208017000a15dc01d8edd021e17dc0048067008639fc318831d0ed239ac0388af2808701041d180a10077010400b88ab27d225f400680050076010c5568a8f156e071453a4043806600440068017008225f49f48577115600ec48d8195000a1e5c01f8325109a010c5428a7314f605dc1e98555102207043d5869f0d421d2c3a680cf17d5010e00481ab002e0754002403b808225f49f48017115600243e5810f000a17dc00485770f92017c3838797001a00ec5568a8f08c629d201dc0050bee159400681950066004419285770f2e00fc1e9804d17ca25cc06a803b203629ca00bc041001a001400580330022010c00b8aaf160a0c941e9897d27d222ac53e8797032a477c54b8aeb143a23444698c7b114e23bc694828712fd005e0218041001600cc00b91ed008a3d440c283a50096079438e4045801a002c019910b11a2229c004812f00a2008c1a3920a802f0024020897d27d20144344800d000a1f2c3e4805f002e00140878637000a00cc00886511cbe2f4a021c0430746010400686d1000a002c019801103ca2abc76e8769021e0a4453e818500e22c0a021c041001a010c25a8005001600cc0088055077a06443b483ff002e347472f82be8087010c0228008809701040058f510322134c5a74045808200340198011025e01141528aad036a2a52022c041025e01040068005001600cc008815f12a6282c3b481b50fd62adc4d380710cd1010e006803315d6425c1de4041801a002c01980110082010c19280dd1dba3644042804515fa) (ReplayFast.packedGroup 6 0x8c01f80d30076010c1fc80b1004203241e981330d5a1d143a18535203a335c4d088a71d6219944798348816302c409940b38c961e02058c0d302720fe405d806f004600fc003866d00761cfc07387450e8640744d0899f134e22cc758881901624f3c0088001800206aa058c0d302720fe405d8043008a047418d8f8b191a26447f98433123a1b04436878b01f248a2037c13301a6001c01d873f01ce1864040901d134222cc770859708ea02c400787cd204a4b044e081390176061c00e800d00ee08941a9836922f601bc14280f5006646fc2db82a7007902c609980e7000e00ec040901d1342229c06988b3134e20644cf88db117e251435680b1006a010c01080c90646417c6418f79018e1f340d580a102720f4c8b38e51078a0bbc1a0812b01660a8408d82ea816304cc0038f6901cd01e637c804480bb0e7494180fa800f053401d805d004604ec0588021020204e4081873f0032004c0038075045a1b3436485350e12039c01a847700a2204c21b893700f206aa003c14d00760174011813b020204e40818019022e004c021853501ce1d143a18051035615940038937133e204c20d87ef006a1ff438481750eb9001e0d5804311b6139400341038206004a08bc023002602642e58029022e00d2058c0b102ad040e2fb81028163017401f80b1029a006409d805d0046004c01d80430e7e4f3c01080e70e8a1d0c3e68051035604e42fb83d30279023612c808c82970f441e99285004104ee0a5805d020600ec0088023007e004c2b286371c8d04c601980bf22ad040e0d580e680f31d0c3a280070e5601e203ec78102a101e602188db00f2001a02ec14d003200ec009804301ce04c400e807d0022466c02e89a1133e22cc2d18945117e01440d587cd02720ffc08185f50476187c01082b507a61d0c09d410382063b9401a41038d46010c84080330316409437780210daa2d9c0928481090e20ac5a780d280fb04c400e80e7029a00640a5803b0f9a053c0108013008604e41e9807d0bea187c08182b50c6e1d0c09e407d8272053c01083d307fe435c01a8013008601440d5816300fa00cc0338eb9016e267c4d28485117e236c49e83c51d0a1cac15d8079854201e203ec599169e39fc08c8ee101be12ac6c4807d0221058e0d580510272053c01083d307fe004c06980c917161e544cf8235117e0f1414d85991dc2165c0c5913d01bd056601a8013008600cc0338f3f1d0a20a20a7c0eb04761662098c0e7029a006439f814f004208ec0208130829f039c0a2803b01ce004c0a58f2b07fe0f4c46788cd117e2f041e2872700a21fba098c005001e11d4098859c80bb205c6ce840500b9052e0a7801d029601140b1801301ce43e40ac416387fe055a0a5c14d0032039c0a587cd027202ec192802102a708ac11d91e9185e003a0a5c0e70296054c010414b829e008c0a680e7002600740ec87ad0f52006401d873f279e08ac8cd87cd027202ec1ff8d1d23d2269c1e8800f103210c427d82c10295055e0808138829f053c0ab8023029a006407387cd02720c940108161819a04820abc1610f5a1ea401d80e70e86055a0b0c7450075056602887ec82af1f340a5813882ab0ffc0a24153864a05120a8c7450e861b020a7c10101750186030890a829b1ab4099414b8f5e004c021805103562e2c2fb8137133d05263f98e79133e15c445f83c7043e0f120a3c02101a603241919410828b1f3409c414187ce0f0209fc8db117e3c8c0ae9384827b0ffc09d899f17f904ee19288bf11b60f148b384e5054215c4414413791b604dc27685e2826f236c47f8d19066220a2099c03b0e820062097c70b07060fec064412d81ea313a095c3fd02c60f241e3842d085e0adc15087af0666072c0d3812b0bd50496351877511010476069838b008904563e68139064a031c2bb803f22020f4c73f8087008a0e441a28c65119e3942089c03d1cfd02f617180bc80070c9c00141118bae199a087c5d702e5040e309810e82031f3407340bd856e18e2003c7cb0179000e0018006805f3fa401740ff8aca124202bc56500ad033e71885608173159405c4027804e033a07dc39d093d00ae01588ca81e300ac41c40ef87364b6a072c307243903761d080dc81c3188462540dd8232307206ac04f0e220372043d07d010e035206ec259081a07dc3068d8e81ab04641d0837c8197466c008803b0032367487b8b908003000406540c9800227c2061c001237102fe00090f4817b00040bf40bb8002030a012c0010049028e0008f2c814300040b7409d800213e204dc00122d9026600091ac812f00049ed408f80024eb2042c00126f5020e0008eaa810300048f8407b800217c2038c00123b901be00083b080db00048b8406780024452032c0012109017e000809680bb0004777405b80022852028c001114901360008e12809700041da404580022a92021c00113d5010600087f88077000459f403580022be2019c001162d00a60008b4480470004584402180022af200ec0011515006e000871e8033000459a401780022d1a009c001165900460008b3a801b00049e98ad2801700042ec4009800227ac5738b3f02ca0574095400584760d8a000c0330022001400089a117fa028a000c0190016078400c8009002e004c0118385001a00cc6b088b300223c0c07a800107a6)))) (q (q (ReplayFast.packedGroup 6 0x4ed49a18c98806f02249608c8b054e14ea013cf69006a1f3409c81ab0a6a00ec30c804300221a8c37b85971ef23b841ff9177020212042438b4f236a00bc0f387db10524a440108187250a006a00fc03b01ce007c019802700221f340d581390c8e1d8c35185630aee00fc3a2804307fe02e40508068804f039c0d580e70a6a007c39f806f026600dc02f807d008a00cc01a85c10ac600ec3a1874500c2015c366844f004d01f65a6870b229e1b1a02bc2050066191c29a85c10ac615dc01f80430e060c6c17480d10b5a268402b890f18f6168c36d8cad1b7a210c25e84b704fa163c1c88772804f1f34013813880c3191c27584890a96407c2d1852e80bf1c2483f93370d9211c429a84810f9a06ac1028577027200cc01f8d1d07fe268405b88a700e20484010806d025e339a01bc01f0266039c037803b0e7e024c28f80370a6a01843688d150e1241fc023823500be11c40d581450066191c5e983b70e861cfc4d085a318f61b241028577007e010c0368cf902421d7400e8175072e26b4050882d04e9018607381450076004429a801f006e00cc073813300de1a8c2b18577007e1d1402181ab0c8e018401080ef008a1be41ff80b900d3391c8bb85ff06660cc4249878b02a1018632385630aee00fc72240378e7e01bc099809301ce007c01b8047006600ec29a809b0f9a011401a85c10aee00fc39f80610d9a06ac036820500f9018609c8045006a147c22786c3004f17042b18577007e1d0c3a280430356191c034848500c21b6c3fe88430fe6009c4d08021121e31ec2d1858f13aa031c055835901b21e341e88cad03de0cc40a440618aee00fc2ff815d00c21622013c3250aee00fc0588e791216009c2c7409b8a6a00d40498037008e011401985c10aee00fc364820503561f34036807d8272440410680d1003a03d49c1406980861f3409c8577007e191c6de854f0b4617fc4d08142808f1c2c0464037806600d42e0803b002224044ab889f209606aa00fc03b000e01bc099801f1c5615dc24084ab0942129c00880350dee00dc1fb9176806f00d400886f719d6255c5d4851f01261cfc01b80450036197c00e809b0baa3c8201bc0350dee33ac4aa89a312ae21644a88c650b4200fc1ae80430226007404d89f907360084288924508121e043c18151109602ba00fc03b0e861d1409980e700de001c39f8037008e01a403e80a70c5212bc614801b003e1b341458289050208a43e6837f0566047c1858014814f1bbc24086ad193212a4371804507020de413180f300960c6c692844f025501f601a84810aee1ce464c86c90d8e0114102844f0e06098c00e809b1e4223d44028cac80d3120401d84a5002202840aa9176808f04cc02380f70c52011c0738577007e1f3409c83ff00d1011e03780e70a6a04cc01d803501c601140598047169e0072023c00700de004418d8703006e14d42d08577007e00ec3a187450cda010c2e78397008e029c203840900fa25cc4d087a11b3a152c0d8865301fe1b2a03ec5cf10aa251476a812500f9029e02385cf0e0645dc40b848b090e26840058f31014d02ce003806f0266039c01b803b0a6a038c01a80450e0615dc131801d0136011c131801d072e1b4418d8577007e0d7402187cd0356045409c80ff023e054400a887d05c239ec4448891178221645e99043016504562de838104c200f2071cb4f006a2d3400886f701c62684081cd1d0289038e00e8577114e25145b3823500ba008403ac14500ab052c9e64037800e01bc07385350aee00fc01d874302660fdc345934302720154034803500ea004440b89a1114e251401b86f716ce2d3c0a58235003a01749e6802080bb08ac1cd9168806f004440b89a7103200d4922848b0086011418d801b00da017400e839708663fcc0e6803680eb1bb40d68cb11e363cca034c1390a6a00ec3a18745026601bc003866d00861cfc25a8f110022205c4d089a3134e2514694881900d2025c675823500ea0114036831b04f21e8400e85230aae0e5c4828ff30d9501d638b8d650b72366407940698df21e4c0228b4f02960074216839307064b6c01040558d1604e41fb87430e8a1cfc2408055094a12740089177102e1bbc37c87931342269c0228945103235940a586dd01e610b411a923280ab1204345813907ee15dc01f8035248a00449da84a9008a0c6c3818055023e04641bb837301e6005400e806906020e5c010820307a6081408140558aee0fdc3458139090200d49228011276a12a403a8117008a1c0c18d80550d5a046c227847700e6038c371837d025609e401083ed022a16dc7f687e482570e0c02280350aee010c00e809b0096011c790833511ea216c4028ed5191e09ec36d81e91e85038e9da80450aee00fc37384cd268a097c73f81bf003a06ac063856501c5046e01a80450e060c6c2409245002215dc01f86cd0d8e0814371837d0706040c1e98021073a083400e4103885a234463d88a7191e356400e8279004101d6022831b007e01d423b8102822f011418d803f0c3a26a4081c6cd040a08b401083d307223ec2080c0350066191c3f989a10b4625148258bb7013a1bbc72540b98aca0ffc3f9899f11b602e409b40fb8952113207cd28f0041009e354802680df040403740278d56009a058cbd923de1aa435587290efd01be05d813900de) (q (ReplayFast.packedGroup 6 0xd400d803b000e14d412a87ef1342268c4538d291ab2301464f401b802618dc1ff83d3064a00ec00387590c3e14d412a87ef1342229c7768344802b1f3409c83ff000a00841e98325007600240098033017e31f44d0899f134a168c45f893d00f60f1414e82a102b206aa005c02f0039000e3e68003001200142bb8021003204e400983ff001616840d586370fda26844d388a7103212fc7958045003a12e4064801480071f340058005018600240d580350042006409c801300060e0c06483910726011400e80dd169e046473f8011090214fc0888bfd0de61a6c0e389a11aa60dfa001c005004204e419283d30012004c01a85a10aee0054001805b169e046473f853f022206ec86580c7068a228c5e08bfc800715dc00285a10012004c00a813906ba004c31b83ff00420c942bb8c3905222ff40af801d134226944d38b4f01ba229c4a2893d103212040088fb51d0a218c379869b1a9a000c04540158c6e04e41ff802107a628b40698015052226844cf89a726ae22cc09f8819015601f4431810c802b051c06994271145002e00280c30f9a1f2401080330272028c19283ff206206aa004c0090c32002c7bc84c10b2e006c5a7865f088e005406f825b23fe0c0401b801f0446080a01bc0090016006c30c8597169e111c260865f002a3de406f825b23fe105c73f8087000a030c036401b80163de430c8597001213041ae80051f5a00dc7b48ee100361a4c3e48631007a196c17087cd008212bc8da81e700220284010801d0272001c01d81b5211e0e4c1e98525014a01fa020c26100ae012c1be83790b6601ba01bc00b1ef200242608fad000a18642cb80c70f9a010401b93470b690106002800900163de42608fad0f9a18642cb80c700361a4c01bc6310042006400e813907260c941e983ff1bce5042017c3a101a9002e30c8009001600147b48f790b2e030c23287cd027201b4010803300320c941e983ff005e03a406f804f074217bc10d809e805f0084063801d072650444518bc10371002e0028021001218643e68139064a0f4c1ff802f006e3b847bc818b0b2e037c07480650d8614ec101829b05560f140d58e9b001500de09c83ff0066008401a809d003a06ac3238d5d016e3dac0088481169a0112017c13907fe001401083250066030c0d580472061002600280c901a6020401087c90646010c01d80070a6a407412a8cd71342267c4d388a712c220647da87cd035604e474683d3252207e447982ef001205945188252805b0734048401b8a26033a005c00b162a410456d400b9d7200b48d040058f920014005861f07d208ec91c8045003200ec0aa898a800b001460880050016007400d83e907d617bc0058005003a006c7bc85970fb600ba00dc01b003214d4003803b1ef203b42cb844f0f9a04e41ff8255186e011405880af23d1006e29a800700764a147b48045006a1c0c65f897312de31ec5e08cad040a13643ab92f90f9a006c09c81ab00be00b40194005a04a014c009801d006e001c01d800b008214d4002801901461f3402880a102722f4c7d383ff1342011412a89471a0247a201bc3e702720f4429a8f01119a2f040348bd280171f24003803b0016034c2028535203a09544d08947116600dc30c8c11003a0224003803b0032165c2278d33145200440828084806f002c00c80d3080a014c2bb80130a6a00ec80e899f12c22e4446d89a11166251c00382552682010c0d58051014213a427584ed145244fc69780ad017a117a005c7c90076034c0298405203a26844d388b31032019c608801d001600dc044c033101e01de3e680ba806f034c3e680bb1a0e16da005cc11003a3da4202803b203a26842d188b30c62002c019809d1b61002e11d8f79007a03b477080370eae4be4044823504ba1bbc005406780a6004c3e68041027200141e8800f1e02033400e40538126026c1c1806701ea014c5b983c105b201dc822837c80ef014c075809307822dcc16c861f07d6003c0a0812900ce03d41ae833504d608741cc859d117611a442380a9018a042c0cf810f0355014e0498383003a0e5c02280b100a6003c03b80ed06a9014e07087cd003a04e41ff8053006a024c03380f5072e011485d8011026a065c0d5409b82c200741cb81530089019e0498067013601141cb801d16e603ac1e082d9001e187c9f5409b8706024c03380b10c3e026c07680e100ed026e9f6835480cf019c029c0330126026c075801d00a60e5c02280b10c3e1f3405340b187d248e2053c093013603ac00e8397008a03b41c180a706a648e4057c21d01fa01da053c093013603ac00e8397008a0e0c0078351014e165a04fc251013e4172053c46901fa27e4128809f86fa0a3c0e182fb083d026e1c1835706aa0b6430f859880cf16840d5809b00ce304404e409b82aa2fea049c00d21ba0472048c1d3105901f604f80da80df4d0c8c240698c6e06aa030c109020e0092023c7c90145009e255932f26a208d41b785bc803f14ec07490a2800f1cfc01d800700de04cc07387450e86007c01186190f9a06ac09c802700be00cc32380610122024c02380451ef23b848808f6b0042053c04481231b11018602f8f6900fa011430c85971ef23b848a78f6b0042022412f8cb1006e1e2202fc5350c3205ec7bc84c1002a3b8413080370042015c4f6804480af) (ReplayFast.packedGroup 5 0xbe0088081000600ec80e899f00ee0002016c00f002a001400fc7090679003e00a8005003e003c3e687c9004f000c01f80230066001c01d85350272158c68e89a1133e268c4538d29004e002c01080110d464a3a013c0ef008a0e5c65f801d0dde33e409080730eb9003e00f8015000a19b43e687c902720ffc00180230066158c021803f000e00ec29a901d1342267c4d189a712c234a440c802700221a8c99493271c2a020c022802107764f5c942842d085e01c400e800f08aa13ec016402782720ffc01d901d134e20644d18d291342168c453890f0a6a001c01980030046010c25a803f0e12002c0d580ef19f201143ae831b02ea0fac8ba879f085a01c41ea8dbd0a46009a005c139004201b402a800a804f141c031401f802a001400f80c9001a4f5c08e401f802a00143368003007e008c019808101a61f3409c80bb009a158c021901d003e26844cf89a7004222cc758815b10323c0c8bd8109020e00743c593d710d64f2c022401fa03a269c40c8563133e056c4d088b3114e0c8c8108c8320be1e1c76188651d4e041c3c587c50d4621ac442801f03b6353c125401f862610047f99228802b1f2400187cd0a6a00640518139002a008402481aa802b000c00287cd0272028c00c8535004600ec00384b50cda00fc19a80a107fe34749a0898b1342267c4d1894712c234a464986b517221e649db852103d621ea004c4970492221c47440058f9200ec00287cd00121d940018035027234741ff89a1133e268c45388b3128a34a400f86f70e060044022801b0029007e09c8007197e011400a801b0022025c6758001046a12041928b4f00ba008200dc70b276a3264184808c802b04e401f80bb01a600040088015040a08ac01080c919cd0056385802700b24cda002c7cd00121d940018007006a04e401180331a3a158c2e089a3182e34a4002929f0089001601a80330eca04e468e89a1128a24040088003004617041ff8005169a120405b81aa800b1c2c3b281391a3a26844598003004600fc05d80d3000a203c5a493cf003a146c06040098f9a000c01f8085000e04e4011808f00320ffc514894317824072002c5630eca008402180c90102034c3f583231342267c4d189a71d86243c45388b30b46056c694881902fa3ed48108c830062018428382e70f3d000e3e480030012435c00880050042001c01d919b0d461f3409c832507fe4a4468e8255002900263e480050042001c01d87cd02720c941ff80090022466c68e86a304aa4a4400ad33f134221942f081aa80131f3409c80050042000c00480150356006c1c180c907222e34022401b802618dc1ff802107a6))) (q (q (ReplayFast.packedGroup 4 0x21d444b88f90d96201c10a82a309de035c1ef8188801b005c00c803b00221a8c0038013007e00cc05f929b211e032c89f90f3133e26940f88319127a003a005c0010a6a004c00a80051342268c4598d29001602840038cbf193e011401a801b175e00e4788808101a608d4072800d025a0db2005c005134e20644d2893d134634a44d085a3114e243c4cf80150d5a1b44000803b0a6a001c00180230026010c01f8029006602fc2b185871ac634dc2d480f50902007c3778025006a00ac06993370f9a04e4013800b22020ffc330837b073a0072015c56312c2010c035810702b624ac39887ad0d521e443c680f10f16257436d858f107e1c1451c80d8804b269449e89a31a52155460b879f012a1a0200fc043197e4edc0938799008a1fec5a6863f01a50056000803b0a6a001c00180a3003200144d0899f134626944a38d29127a0284985804512c21cc427187330046004c9458035007e28a435a93b7024e1e64227845703d6148400780fb00721edc0548099004a00ac3218d36801f008c009803f005200cc05f85630b0e34dc47f80b50055001600085350f9a04e40288bd28003000c0028015001e00b43e4801f002200c4010814507fe0c940004031800e1da4077804500f232fc4b78bc10205000601d901d0002267a016c7c9005a) (ReplayFast.packedGroup 2 0x10f4004400f801600ba006c03b0d46001c009803302624a6c67a85630f9a267c01a8139017600c407c40058076002c00886a3000214d400380030046004c021803f0032005c9458525001a168400289a1133e268c4d28947128a25846948a2919261ad46758b67265228c4985879b276e07ac419809511ca)) (q (ReplayFast.packedGroup 1 0x342d081031342267c4d188a7128a2584694932914624c9c022800f06ba002437b8035006212e40108075003900269938c9f0a4a2d9c1a68ceb03e2) (ReplayFast.packedGroup 0 0x1ce1f240008003007e004c0118007007614d40058011000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223028 : (runProg 6 (evenMask 217) (s2223028,get4 s2223028 0) p2223028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h56 h59 h60 h62 h63 h108 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223028 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3320,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z830 65),Z3946,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1539 32),Z2340⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3501,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z981,Z4023,Z981,Z981⟩,Z1746,(R Z2460 u64 64)⟩,⟨⟨Z484,Z3683,Z484,Z484⟩,⟨(R u71 Z1150 71),Z4115,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1914 6),Z2663⟩,⟨⟨(R u6 Z648 6),Z3837,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1374 u89 89) u123 123),Z2134,Z2844⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3372,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z876,Z3964,Z876,Z876⟩,(R (R Z1585 u96 96) u127 127),Z2372⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3543,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1022,Z4042,Z1022,Z1022⟩,Z1777,(R u57 Z2497 57)⟩,⟨⟨Z521,Z3724,Z521,Z521⟩,⟨(R (R Z1215 u96 96) u120 120),Z4135,(R (R Z1215 u96 96) u120 120),(R (R Z1215 u96 96) u120 120)⟩,(R u7 Z1962 7),(R Z2699 u120 120)⟩,⟨⟨(R u7 Z688 7),Z3883,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1409,Z2170,(R (R u56 Z2884 56) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3413,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z907,Z3984,Z907,Z907⟩,(R u1 Z1656 1),(R u63 Z2390 63)⟩,⟨⟨(R u65 Z399 65),Z3593,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1073 6),Z4063,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1820,Z2580⟩,⟨⟨Z553,Z3764,Z553,Z553⟩,⟨Z1290,(R Z4160 u62 62),Z1290,Z1290⟩,(R u71 Z2003 71),(R u56 Z2754 56)⟩,⟨⟨(R u71 Z727 71),Z3908,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1445,Z2225,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3445,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z942,Z4002,Z942,Z942⟩,Z1716,Z2421⟩,⟨⟨Z453,Z3641,Z453,Z453⟩,⟨Z1110,Z4083,Z1110,Z1110⟩,(R Z1851 u108 108),Z2627⟩,⟨⟨Z593,Z3803,Z593,Z593⟩,Z1330,(R Z2063 u120 120),Z2806⟩,⟨⟨(R Z786 u96 96),Z3926,(R Z786 u96 96),(R Z786 u96 96)⟩,(R Z1506 u62 62),Z2294,Z3199⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3324,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z849,Z3950,Z849,Z849⟩,(R u63 (R u32 Z1544 32) 63),Z2356⟩,⟨⟨(R u71 Z308 71),Z3508,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z990,Z4027,Z990,Z990⟩,Z1751,Z2469⟩,⟨⟨Z493,Z3706,Z493,Z493⟩,⟨(R u71 Z1156 71),(R Z4120 u60 60),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1921 6),Z2676⟩,⟨⟨Z656,Z3843,Z656,Z656⟩,Z1378,Z2138,(R (R Z2856 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3378,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z884,Z3968,Z884,Z884⟩,(R u32 Z1595 32),Z2378⟩,⟨⟨Z368,Z3568,Z368,Z368⟩,⟨Z1035,Z4048,Z1035,Z1035⟩,Z1786,(R u57 Z2505 57)⟩,⟨⟨Z527,Z3737,Z527,Z527⟩,⟨(R u57 Z1226 57),Z4141,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u7 Z1976 7),Z2707⟩,⟨⟨(R u7 Z697 7),Z3895,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1416,(R Z2191 u59 59),(R u57 Z2918 57)⟩⟩,⟨⟨⟨Z162,Z3424,Z162,Z162⟩,⟨Z919,Z3988,Z919,Z919⟩,(R u65 Z1673 65),Z2395⟩,⟨⟨Z424,Z3602,Z424,Z424⟩,⟨Z1079,Z4068,Z1079,Z1079⟩,Z1824,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z565,Z3780,Z565,Z565⟩,Z1294,Z2016,Z2760⟩,⟨⟨Z739,Z3912,Z739,Z739⟩,(R Z1452 u61 61),Z2232,(R u125 (R u121 Z3136 121) 125)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3467,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z950,Z4006,Z950,Z950⟩,Z1724,(R Z2433 u127 127)⟩,⟨⟨Z460,Z3651,Z460,Z460⟩,⟨(R u7 Z1120 7),(R Z4088 u62 62),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1860,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R Z602 u5 5),Z3809,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1345 u59 59),(R u57 Z2074 57),(R u63 (R u56 Z2811 56) 63)⟩,⟨⟨(R u1 Z795 1),Z3930,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1525,(R Z2301 u61 61),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3331,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z860,Z3956,Z860,Z860⟩,(R u63 Z1549 63),Z2360⟩,⟨⟨(R u71 Z312 71),Z3514,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z999,Z4033,Z999,Z999⟩,Z1758,(R Z2482 u108 108)⟩,⟨⟨Z500,Z3712,Z500,Z500⟩,⟨(R u56 Z1170 56),Z4125,(R u56 Z1170 56),(R u56 Z1170 56)⟩,(R u70 Z1938 70),Z2683⟩,⟨⟨(R u70 Z670 70),Z3854,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1386 32),Z2142,(R u56 Z2869 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3385,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z894,(R Z3974 u60 60),Z894,Z894⟩,(R (R u32 Z1611 32) u64 64),Z2382⟩,⟨⟨(R u1 Z377 1),Z3574,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1054 u69 69),Z4053,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1796,Z2560⟩,⟨⟨Z533,Z3756,Z533,Z533⟩,⟨(R u57 Z1234 57),Z4147,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u71 Z1988 71),(R Z2721 u61 61)⟩,⟨⟨(R u7 Z706 7),Z3900,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1423 u96 96),(R Z2196 u59 59),(R (R (R u57 Z2929 57) u59 59) u61 61)⟩⟩,⟨⟨⟨Z188,Z3432,Z188,Z188⟩,⟨Z926,Z3994,Z926,Z926⟩,Z1695,(R u63 Z2401 63)⟩,⟨⟨Z433,Z3616,Z433,Z433⟩,⟨(R u70 Z1093 70),Z4072,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1829,Z2594⟩,⟨⟨(R Z577 u108 108),Z3786,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1312,(R u56 Z2023 56),Z2784⟩,⟨⟨(R u32 Z749 32),Z3918,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1481,Z2241,(R u125 (R u121 Z3149 121) 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3479,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z967,(R Z4012 u62 62),Z967,Z967⟩,Z1731,Z2437⟩,⟨⟨Z469,Z3656,Z469,Z469⟩,⟨(R u7 Z1129 7),Z4105,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1875 u5 5),(R u56 Z2648 56)⟩,⟨⟨(R Z628 u69 69),Z3827,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1353,(R u57 Z2081 57),(R u63 (R u56 Z2815 56) 63)⟩,⟨⟨(R u1 Z804 1),(R Z3936 u62 62),(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1530 u96 96),(R u125 Z2318 125),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3339,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z870,Z3960,Z870,Z870⟩,Z1572,Z2367⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3521,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1003,Z4038,Z1003,Z1003⟩,Z1769,(R Z2487 u108 108)⟩,⟨⟨Z510,Z3718,Z510,Z510⟩,⟨(R u56 (R u32 Z1178 32) 56),(R Z4130 u62 62),(R u56 (R u32 Z1178 32) 56),(R u56 (R u32 Z1178 32) 56)⟩,(R u70 Z1949 70),Z2693⟩,⟨⟨(R u70 Z677 70),Z3875,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1399 u60 60),(R (R (R Z2166 u105 105) u108 108) u122 122),(R (R u56 Z2880 56) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3403,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z900,Z3980,Z900,Z900⟩,(R u1 Z1644 1),Z2386⟩,⟨⟨(R u1 Z385 1),Z3579,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1063 6),Z4057,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1802,Z2565⟩,⟨⟨Z549,Z3760,Z549,Z549⟩,⟨Z1274,Z4153,Z1274,Z1274⟩,(R u71 Z1997 71),(R Z2726 u61 61)⟩,⟨⟨(R u71 Z720 71),Z3904,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1431,(R (R (R Z2220 u105 105) u108 108) u123 123),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3437,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z933,Z3998,Z933,Z933⟩,Z1704,Z2412⟩,⟨⟨Z442,Z3620,Z442,Z442⟩,⟨(R u70 Z1100 70),Z4079,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1847 u108 108),(R Z2618 u59 59)⟩,⟨⟨Z586,Z3792,Z586,Z586⟩,(R (R Z1320 u89 89) u122 122),Z2042,Z2797⟩,⟨⟨(R u32 Z758 32),Z3922,(R u32 Z758 32),(R u32 Z758 32)⟩,Z1486,Z2278,(R u125 Z3187 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3495,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z975,Z4018,Z975,Z975⟩,Z1742,Z2453⟩,⟨⟨Z477,Z3663,Z477,Z477⟩,⟨(R u71 Z1142 71),(R Z4110 u60 60),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1902 u69 69),(R u56 Z2654 56)⟩,⟨⟨(R u6 Z638 6),Z3831,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1370 u89 89) u123 123),Z2121,(R u63 Z2820 63)⟩,⟨⟨(R u1 Z811 1),Z3942,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1535 32),Z2331,(R (R (R Z3315 u96 96) u120 120) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3321,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z3947,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u32 Z1540 32),Z2342⟩,⟨⟨(R u71 Z301 71),Z3503,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z985,Z4024,Z985,Z985⟩,Z1747,(R Z2461 u64 64)⟩,⟨⟨Z486,Z3689,Z486,Z486⟩,⟨(R u71 Z1152 71),Z4116,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1915 6),(R u56 Z2666 56)⟩,⟨⟨(R u6 Z650 6),Z3839,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1375,Z2135,Z2845⟩⟩,⟨⟨⟨Z35,Z3373,Z35,Z35⟩,⟨Z878,Z3965,Z878,Z878⟩,(R u32 Z1589 32),Z2374⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3563,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1025 u5 5),Z4043,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1778,(R u57 Z2499 57)⟩,⟨⟨Z522,Z3725,Z522,Z522⟩,⟨(R u57 Z1220 57),(R Z4137 u60 60),(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u7 Z1965 7),Z2700⟩,⟨⟨(R u7 Z691 7),Z3884,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1410,Z2177,(R (R u56 Z2885 56) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3415,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z911,Z3985,Z911,Z911⟩,(R u1 Z1659 1),(R u63 Z2392 63)⟩,⟨⟨(R u65 Z405 65),Z3595,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1074 6),Z4065,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1821,Z2583⟩,⟨⟨Z554,Z3775,Z554,Z554⟩,⟨Z1291,(R (R Z4165 u60 60) u62 62),Z1291,Z1291⟩,(R u71 Z2004 71),(R u56 Z2756 56)⟩,⟨⟨(R u71 Z729 71),Z3909,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1449,Z2227,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3446,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z945,Z4003,Z945,Z945⟩,Z1718,(R Z2429 u127 127)⟩,⟨⟨Z454,Z3642,Z454,Z454⟩,⟨(R u7 Z1113 7),Z4084,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1852,Z2630⟩,⟨⟨Z596,Z3805,Z596,Z596⟩,Z1336,(R u57 Z2067 57),(R u56 Z2807 56)⟩,⟨⟨(R Z789 u96 96),Z3927,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1512,(R Z2297 u61 61),Z3200⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3325,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z854,Z3951,Z854,Z854⟩,Z1545,Z2357⟩,⟨⟨(R u71 Z309 71),Z3509,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z992,(R Z4029 u60 60),Z992,Z992⟩,Z1752,Z2471⟩,⟨⟨Z495,Z3707,Z495,Z495⟩,⟨Z1158,(R Z4121 u62 62),Z1158,Z1158⟩,(R u6 Z1923 6),Z2677⟩,⟨⟨(R u70 Z661 70),Z3847,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u32 Z1380 32),Z2139,(R (R Z2857 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3380,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z886,Z3969,Z886,Z886⟩,(R u32 Z1601 32),Z2379⟩,⟨⟨(R u1 Z370 1),Z3569,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1037,Z4049,Z1037,Z1037⟩,Z1789,(R u57 Z2506 57)⟩,⟨⟨Z528,Z3739,Z528,Z528⟩,⟨(R u57 Z1229 57),Z4142,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u7 Z1977 7),Z2710⟩,⟨⟨(R u7 Z701 7),Z3896,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1417,(R Z2193 u59 59),(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z163,Z3425,Z163,Z163⟩,⟨Z921,Z3991,Z921,Z921⟩,(R u65 Z1679 65),(R u63 Z2396 63)⟩,⟨⟨Z425,Z3613,Z425,Z425⟩,⟨(R u70 Z1086 70),Z4069,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1825,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z567,Z3782,Z567,Z567⟩,Z1295,(R u56 Z2017 56),(R u56 Z2765 56)⟩,⟨⟨(R u32 Z742 32),Z3915,(R u32 Z742 32),(R u32 Z742 32)⟩,(R Z1453 u61 61),Z2234,(R u125 (R u121 Z3137 121) 125)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3469,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z951,(R Z4009 u60 60),Z951,Z951⟩,Z1725,(R Z2434 u127 127)⟩,⟨⟨Z463,Z3652,Z463,Z463⟩,⟨(R u7 Z1122 7),Z4102,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1866,(R Z2645 u123 123)⟩,⟨⟨Z607,Z3816,Z607,Z607⟩,(R Z1346 u59 59),(R u57 Z2076 57),(R u56 Z2812 56)⟩,⟨⟨(R u1 Z798 1),(R Z3933 u60 60),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1526,(R Z2302 u61 61),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3333,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z863,Z3957,Z863,Z863⟩,(R u63 Z1550 63),Z2361⟩,⟨⟨(R u71 Z313 71),Z3515,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1000,Z4034,Z1000,Z1000⟩,Z1760,(R Z2483 u108 108)⟩,⟨⟨Z504,Z3713,Z504,Z504⟩,⟨(R u56 (R u32 Z1172 32) 56),Z4126,(R u56 (R u32 Z1172 32) 56),(R u56 (R u32 Z1172 32) 56)⟩,(R u70 Z1944 70),Z2687⟩,⟨⟨(R u70 Z673 70),Z3861,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1387 32),Z2143,(R u56 Z2872 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3386,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z896,(R Z3975 u62 62),Z896,Z896⟩,(R (R u32 Z1612 32) u64 64),Z2383⟩,⟨⟨(R u1 Z379 1),Z3575,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1055 u69 69),Z4054,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1798,Z2562⟩,⟨⟨Z534,Z3757,Z534,Z534⟩,⟨(R u57 Z1235 57),Z4148,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u71 Z1991 71),(R Z2722 u61 61)⟩,⟨⟨Z709,Z3901,Z709,Z709⟩,(R Z1426 u96 96),Z2214,(R u57 Z2954 57)⟩⟩,⟨⟨⟨Z189,Z3433,Z189,Z189⟩,⟨Z928,Z3995,Z928,Z928⟩,Z1696,Z2404⟩,⟨⟨Z434,Z3617,Z434,Z434⟩,⟨(R u70 Z1095 70),(R Z4074 u60 60),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1835,Z2613⟩,⟨⟨(R Z578 u108 108),Z3787,(R Z578 u108 108),(R Z578 u108 108)⟩,(R (R Z1317 u89 89) u122 122),(R u56 Z2025 56),Z2785⟩,⟨⟨(R u32 Z751 32),Z3919,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1482 32),(R Z2246 u60 60),(R u125 (R u121 Z3150 121) 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3488,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z972,Z4015,Z972,Z972⟩,Z1733,Z2439⟩,⟨⟨Z472,Z3658,Z472,Z472⟩,⟨(R u7 Z1130 7),Z4106,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1884,Z2650⟩,⟨⟨(R Z630 u69 69),Z3828,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1354,(R u57 Z2083 57),(R u63 Z2817 63)⟩,⟨⟨(R u1 Z806 1),Z3939,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1531 u96 96),(R Z2324 u105 105),(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3341,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z872,Z3961,Z872,Z872⟩,(R (R Z1582 u96 96) u127 127),Z2368⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3522,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1004,Z4039,Z1004,Z1004⟩,Z1772,(R u57 Z2490 57)⟩,⟨⟨Z513,Z3719,Z513,Z513⟩,⟨(R u56 (R u32 Z1181 32) 56),Z4132,(R u56 (R u32 Z1181 32) 56),(R u56 (R u32 Z1181 32) 56)⟩,(R u70 Z1950 70),(R Z2694 u120 120)⟩,⟨⟨(R u70 Z679 70),Z3880,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1403,(R (R (R Z2167 u105 105) u108 108) u122 122),(R (R u56 Z2881 56) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3405,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z902,Z3981,Z902,Z902⟩,(R u1 Z1647 1),Z2387⟩,⟨⟨(R u1 Z386 1),Z3581,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1067 6),Z4058,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1803,Z2566⟩,⟨⟨Z550,Z3761,Z550,Z550⟩,⟨Z1277,(R Z4155 u60 60),Z1277,Z1277⟩,(R u71 Z1999 71),(R u125 Z2728 125)⟩,⟨⟨(R u71 Z721 71),Z3905,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1433,(R (R Z2221 u108 108) u123 123),Z3096⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3439,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z935,Z3999,Z935,Z935⟩,Z1707,Z2413⟩,⟨⟨Z443,Z3623,Z443,Z443⟩,⟨(R u70 Z1102 70),Z4080,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1848,(R Z2619 u59 59)⟩,⟨⟨Z587,Z3793,Z587,Z587⟩,(R Z1321 u122 122),Z2048,(R Z2800 u120 120)⟩,⟨⟨Z761,Z3923,Z761,Z761⟩,Z1487,Z2280,(R u125 Z3188 125)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3496,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z976,Z4020,Z976,Z976⟩,Z1743,(R Z2456 u64 64)⟩,⟨⟨Z478,Z3665,Z478,Z478⟩,⟨(R u71 Z1144 71),(R Z4111 u62 62),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1905,Z2657⟩,⟨⟨(R u6 Z641 6),Z3832,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1371 u89 89) u123 123),Z2122,(R u63 Z2821 63)⟩,⟨⟨Z814,Z3943,Z814,Z814⟩,(R u32 Z1536 32),Z2333,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3322,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z845,Z3948,Z845,Z845⟩,(R u63 (R u32 Z1541 32) 63),(R Z2353 u62 62)⟩,⟨⟨(R u71 Z302 71),Z3505,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z986,Z4025,Z986,Z986⟩,Z1748,Z2464⟩,⟨⟨Z487,Z3690,Z487,Z487⟩,⟨(R u71 Z1153 71),Z4117,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1918 6),(R Z2671 u60 60)⟩,⟨⟨(R u6 Z651 6),Z3840,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u32 Z1376 32),Z2136,(R (R Z2853 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3375,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z880,Z3966,Z880,Z880⟩,(R u32 Z1590 32),Z2376⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3564,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1027 u5 5),(R Z4045 u60 60),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1780,(R u57 Z2502 57)⟩,⟨⟨Z525,Z3733,Z525,Z525⟩,⟨(R u57 Z1223 57),(R Z4138 u62 62),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u7 Z1967 7),Z2703⟩,⟨⟨(R u7 Z694 7),Z3885,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1411,Z2181,(R u57 Z2916 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3417,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z913,Z3986,Z913,Z913⟩,Z1661,Z2393⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3596,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1076 6),Z4066,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1822,Z2586⟩,⟨⟨Z556,Z3776,Z556,Z556⟩,Z1292,Z2005,(R u56 Z2757 56)⟩,⟨⟨(R u71 Z730 71),Z3910,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1450 u61 61),Z2228,(R (R Z3103 u108 108) u123 123)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3456,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z947,Z4004,Z947,Z947⟩,Z1721,(R Z2431 u127 127)⟩,⟨⟨Z457,Z3644,Z457,Z457⟩,⟨(R u7 Z1116 7),Z4085,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1853,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z599,Z3806,Z599,Z599⟩,Z1339,(R u57 Z2070 57),(R u63 (R u56 Z2808 56) 63)⟩,⟨⟨(R Z790 u96 96),Z3928,(R Z790 u96 96),(R Z790 u96 96)⟩,Z1513,(R Z2299 u61 61),(R Z3210 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3327,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z856,Z3952,Z856,Z856⟩,Z1546,Z2358⟩,⟨⟨(R u71 Z310 71),Z3510,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z993,(R Z4030 u62 62),Z993,Z993⟩,Z1754,Z2475⟩,⟨⟨Z496,Z3708,Z496,Z496⟩,⟨Z1163,Z4123,Z1163,Z1163⟩,(R u6 Z1924 6),Z2681⟩,⟨⟨(R u70 Z664 70),Z3848,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u32 Z1381 32),Z2140,(R u56 Z2862 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3382,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z889,Z3970,Z889,Z889⟩,(R (R u32 Z1609 32) u64 64),Z2380⟩,⟨⟨(R u1 Z373 1),Z3570,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1041,Z4051,Z1041,Z1041⟩,Z1794,Z2541⟩,⟨⟨Z530,Z3742,Z530,Z530⟩,⟨(R u57 Z1231 57),(R Z4144 u60 60),(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u7 Z1978 7),Z2713⟩,⟨⟨(R u7 Z703 7),Z3897,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1421,(R Z2194 u59 59),(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z164,Z3427,Z164,Z164⟩,⟨Z924,Z3992,Z924,Z924⟩,(R (R Z1687 u105 105) u113 113),(R u63 Z2398 63)⟩,⟨⟨Z428,Z3614,Z428,Z428⟩,⟨(R u70 Z1089 70),Z4070,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1826,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R Z575 u108 108),Z3783,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1306,(R u56 Z2019 56),(R u56 Z2766 56)⟩,⟨⟨(R u32 Z745 32),Z3916,(R u32 Z745 32),(R u32 Z745 32)⟩,(R Z1454 u61 61),Z2236,(R u125 (R u121 Z3138 121) 125)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3470,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z952,(R Z4010 u60 60),Z952,Z952⟩,Z1727,Z2435⟩,⟨⟨Z466,Z3653,Z466,Z466⟩,⟨(R u7 Z1126 7),Z4103,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1869,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z619,Z3823,Z619,Z619⟩,(R Z1347 u59 59),(R u57 Z2078 57),(R u56 Z2813 56)⟩,⟨⟨(R u1 Z800 1),(R Z3934 u60 60),(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1528 u96 96),(R u125 Z2305 125),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3335,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z866,Z3958,Z866,Z866⟩,(R u63 Z1553 63),Z2362⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3517,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1001,Z4036,Z1001,Z1001⟩,Z1763,(R Z2484 u108 108)⟩,⟨⟨Z506,Z3715,Z506,Z506⟩,⟨(R u32 Z1174 32),Z4127,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u70 Z1946 70),Z2688⟩,⟨⟨(R u70 Z674 70),Z3866,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1389,Z2161,(R u56 Z2875 56)⟩⟩,⟨⟨⟨Z88,Z3388,Z88,Z88⟩,⟨Z898,(R Z3976 u62 62),Z898,Z898⟩,(R (R u32 Z1613 32) u64 64),Z2384⟩,⟨⟨(R u1 Z382 1),Z3577,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1057,Z4055,Z1057,Z1057⟩,Z1799,Z2563⟩,⟨⟨Z537,Z3758,Z537,Z537⟩,⟨Z1269,(R Z4150 u60 60),Z1269,Z1269⟩,(R u71 Z1993 71),(R Z2724 u61 61)⟩,⟨⟨(R u71 Z714 71),Z3902,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1427 u96 96),(R (R (R Z2217 u105 105) u108 108) u123 123),(R u57 Z2955 57)⟩⟩,⟨⟨⟨Z190,Z3434,Z190,Z190⟩,⟨Z929,Z3996,Z929,Z929⟩,Z1698,Z2409⟩,⟨⟨Z437,Z3618,Z437,Z437⟩,⟨(R u70 Z1097 70),(R Z4075 u62 62),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1837,(R Z2615 u59 59)⟩,⟨⟨(R Z579 u108 108),Z3789,(R Z579 u108 108),(R Z579 u108 108)⟩,(R (R Z1318 u89 89) u122 122),(R u56 Z2028 56),Z2786⟩,⟨⟨Z752,Z3920,Z752,Z752⟩,(R u32 Z1483 32),(R Z2247 u60 60),(R (R u125 Z3155 125) u127 127)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3489,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z973,Z4016,Z973,Z973⟩,Z1736,Z2446⟩,⟨⟨Z474,Z3660,Z474,Z474⟩,⟨Z1132,Z4107,Z1132,Z1132⟩,(R Z1900 u69 69),Z2651⟩,⟨⟨Z633,Z3829,Z633,Z633⟩,Z1356,Z2086,Z2818⟩,⟨⟨(R u1 Z808 1),Z3940,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1533 u96 96),Z2329,Z3302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3352,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z873,Z3962,Z873,Z873⟩,(R (R Z1583 u96 96) u127 127),Z2369⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3531,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1013,Z4040,Z1013,Z1013⟩,Z1774,(R u57 Z2493 57)⟩,⟨⟨Z516,Z3721,Z516,Z516⟩,⟨(R (R Z1213 u96 96) u120 120),Z4133,(R (R Z1213 u96 96) u120 120),(R (R Z1213 u96 96) u120 120)⟩,(R u70 Z1951 70),(R Z2696 u120 120)⟩,⟨⟨Z682,Z3881,Z682,Z682⟩,Z1404,(R (R Z2168 u105 105) u122 122),(R u56 Z2882 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3410,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z903,Z3982,Z903,Z903⟩,(R u1 Z1653 1),(R u63 Z2388 63)⟩,⟨⟨Z391,Z3589,Z391,Z391⟩,⟨(R u6 Z1069 6),(R Z4060 u60 60),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1806,Z2567⟩,⟨⟨Z551,Z3762,Z551,Z551⟩,⟨Z1281,(R Z4156 u62 62),Z1281,Z1281⟩,(R u71 Z2000 71),(R Z2749 u113 113)⟩,⟨⟨(R u71 Z723 71),Z3906,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1434,(R (R Z2222 u105 105) u123 123),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3441,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z937,Z4000,Z937,Z937⟩,Z1710,Z2415⟩,⟨⟨Z450,Z3632,Z450,Z450⟩,⟨(R u70 Z1103 70),Z4081,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1849 u108 108),(R Z2620 u59 59)⟩,⟨⟨Z590,Z3794,Z590,Z590⟩,Z1322,(R Z2060 u120 120),(R Z2801 u120 120)⟩,⟨⟨Z769,Z3924,Z769,Z769⟩,(R u32 Z1492 32),Z2285,(R u125 Z3192 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3498,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z977,Z4021,Z977,Z977⟩,Z1744,(R Z2458 u64 64)⟩,⟨⟨Z480,Z3670,Z480,Z480⟩,⟨(R u71 Z1146 71),Z4113,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1909 6),(R u56 Z2659 56)⟩,⟨⟨(R u6 Z644 6),Z3833,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1372 u89 89) u123 123),Z2124,(R u63 Z2823 63)⟩,⟨⟨(R u65 Z821 65),Z3944,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1537 32),Z2334,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3323,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z847,Z3949,Z847,Z847⟩,(R u63 (R u32 Z1543 32) 63),(R Z2354 u62 62)⟩,⟨⟨(R u71 Z303 71),Z3506,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z987,Z4026,Z987,Z987⟩,Z1749,Z2465⟩,⟨⟨Z490,Z3696,Z490,Z490⟩,⟨(R u71 Z1155 71),Z4118,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1920 6),Z2675⟩,⟨⟨(R u6 Z653 6),Z3841,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1377,Z2137,(R (R Z2854 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3376,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z882,Z3967,Z882,Z882⟩,(R u32 Z1592 32),Z2377⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3566,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1031,(R Z4046 u62 62),Z1031,Z1031⟩,Z1783,(R u57 Z2503 57)⟩,⟨⟨Z526,Z3735,Z526,Z526⟩,⟨(R u57 Z1225 57),Z4140,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u7 Z1971 7),Z2704⟩,⟨⟨(R u7 Z695 7),Z3886,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1415,Z2188,(R u57 Z2917 57)⟩⟩,⟨⟨⟨Z161,Z3422,Z161,Z161⟩,⟨Z916,Z3987,Z916,Z916⟩,(R u65 Z1670 65),(R u63 Z2394 63)⟩,⟨⟨Z421,Z3598,Z421,Z421⟩,⟨(R u6 Z1077 6),Z4067,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1823,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z559,Z3778,Z559,Z559⟩,Z1293,Z2011,Z2759⟩,⟨⟨(R u71 Z732 71),Z3911,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1451 u61 61),Z2230,(R (R Z3104 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3465,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z948,Z4005,Z948,Z948⟩,Z1722,(R Z2432 u127 127)⟩,⟨⟨Z459,Z3645,Z459,Z459⟩,⟨(R u7 Z1118 7),(R Z4087 u60 60),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1854,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R Z601 u5 5),Z3808,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1344 u59 59),(R u57 Z2072 57),(R u56 Z2810 56)⟩,⟨⟨Z792,Z3929,Z792,Z792⟩,Z1514,(R Z2300 u61 61),(R u63 Z3231 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3328,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z858,Z3955,Z858,Z858⟩,(R u63 Z1547 63),Z2359⟩,⟨⟨(R u71 Z311 71),Z3512,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z998,Z4032,Z998,Z998⟩,Z1757,Z2477⟩,⟨⟨Z498,Z3710,Z498,Z498⟩,⟨(R u32 Z1168 32),Z4124,(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z1926,Z2682⟩,⟨⟨(R u70 Z667 70),Z3849,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1383,Z2141,(R u56 Z2866 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3384,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z892,(R Z3973 u60 60),Z892,Z892⟩,(R (R u32 Z1610 32) u64 64),Z2381⟩,⟨⟨(R u1 Z376 1),Z3572,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1043,Z4052,Z1043,Z1043⟩,Z1795,Z2548⟩,⟨⟨Z531,Z3749,Z531,Z531⟩,⟨(R u57 Z1232 57),(R Z4145 u62 62),(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1979,Z2719⟩,⟨⟨(R u7 Z704 7),Z3899,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1422 u96 96),(R Z2195 u59 59),(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z187,Z3430,Z187,Z187⟩,⟨Z925,Z3993,Z925,Z925⟩,Z1693,(R u63 Z2399 63)⟩,⟨⟨Z431,Z3615,Z431,Z431⟩,⟨(R u70 Z1091 70),Z4071,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1828,(R Z2593 u122 122)⟩,⟨⟨(R Z576 u108 108),Z3784,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1309,Z2022,(R Z2778 u62 62)⟩,⟨⟨Z746,Z3917,Z746,Z746⟩,(R Z1475 u89 89),Z2238,(R u125 (R u121 Z3148 121) 125)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3472,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z953,(R Z4011 u62 62),Z953,Z953⟩,Z1730,Z2436⟩,⟨⟨Z468,Z3654,Z468,Z468⟩,⟨(R u7 Z1127 7),Z4104,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1874 u5 5),Z2647⟩,⟨⟨(R Z627 u69 69),Z3826,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1348 u59 59),(R u57 Z2080 57),(R u63 (R u56 Z2814 56) 63)⟩,⟨⟨(R u1 Z802 1),(R Z3935 u62 62),(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1529 u96 96),(R u125 Z2316 125),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3337,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z868,Z3959,Z868,Z868⟩,Z1571,Z2366⟩,⟨⟨Z315,Z3519,Z315,Z315⟩,⟨Z1002,Z4037,Z1002,Z1002⟩,Z1768,(R Z2486 u108 108)⟩,⟨⟨Z507,Z3716,Z507,Z507⟩,⟨(R u56 Z1176 56),(R Z4129 u60 60),(R u56 Z1176 56),(R u56 Z1176 56)⟩,(R u70 Z1947 70),Z2689⟩,⟨⟨(R u70 Z676 70),Z3868,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1392 32),(R (R (R Z2164 u105 105) u108 108) u122 122),(R u56 Z2878 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3390,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z899,Z3979,Z899,Z899⟩,Z1640,(R u63 Z2385 63)⟩,⟨⟨(R u1 Z383 1),Z3578,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1060 6),Z4056,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1800,Z2564⟩,⟨⟨Z545,Z3759,Z545,Z545⟩,⟨Z1271,(R Z4151 u62 62),Z1271,Z1271⟩,(R u71 Z1994 71),(R Z2725 u61 61)⟩,⟨⟨(R u71 Z717 71),Z3903,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1428,(R (R (R Z2219 u105 105) u108 108) u123 123),(R u57 Z2956 57)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3436,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z931,Z3997,Z931,Z931⟩,Z1701,Z2410⟩,⟨⟨Z440,Z3619,Z440,Z440⟩,⟨(R u70 Z1099 70),Z4078,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1841,(R Z2616 u59 59)⟩,⟨⟨Z584,Z3791,Z584,Z584⟩,(R (R Z1319 u89 89) u122 122),Z2033,Z2796⟩,⟨⟨(R u32 Z755 32),Z3921,(R u32 Z755 32),(R u32 Z755 32)⟩,(R u32 Z1484 32),Z2276,(R u125 Z3186 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3491,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z974,Z4017,Z974,Z974⟩,Z1741,Z2448⟩,⟨⟨Z475,Z3661,Z475,Z475⟩,⟨(R u71 Z1139 71),Z4108,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1901 u69 69),(R u56 Z2653 56)⟩,⟨⟨(R u6 Z635 6),Z3830,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1365,Z2117,Z2819⟩,⟨⟨(R u1 Z809 1),Z3941,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1534,Z2330,(R (R (R Z3314 u96 96) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3353,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z875,Z3963,Z875,Z875⟩,(R (R Z1584 u96 96) u127 127),Z2371⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3540,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1019,Z4041,Z1019,Z1019⟩,Z1775,(R u57 Z2496 57)⟩,⟨⟨Z519,Z3722,Z519,Z519⟩,⟨(R (R Z1214 u96 96) u120 120),Z4134,(R (R Z1214 u96 96) u120 120),(R (R Z1214 u96 96) u120 120)⟩,Z1958,(R Z2698 u120 120)⟩,⟨⟨Z686,Z3882,Z686,Z686⟩,Z1405,(R (R Z2169 u108 108) u122 122),(R (R u56 Z2883 56) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3412,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z905,Z3983,Z905,Z905⟩,(R u1 Z1655 1),Z2389⟩,⟨⟨(R u65 Z396 65),Z3591,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1071 6),(R Z4061 u62 62),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1817,Z2579⟩,⟨⟨Z552,Z3763,Z552,Z552⟩,⟨Z1286,(R Z4159 u60 60),Z1286,Z1286⟩,(R u71 Z2002 71),Z2753⟩,⟨⟨(R u71 Z726 71),Z3907,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1436,Z2224,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3443,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z939,Z4001,Z939,Z939⟩,Z1715,Z2419⟩,⟨⟨Z451,Z3635,Z451,Z451⟩,⟨Z1105,Z4082,Z1105,Z1105⟩,(R Z1850 u108 108),Z2626⟩,⟨⟨Z592,Z3801,Z592,Z592⟩,Z1325,(R Z2061 u120 120),(R Z2803 u120 120)⟩,⟨⟨Z778,Z3925,Z778,Z778⟩,(R u32 Z1493 32),Z2291,Z3198⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3500,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z979,Z4022,Z979,Z979⟩,Z1745,(R Z2459 u64 64)⟩,⟨⟨Z481,Z3672,Z481,Z481⟩,⟨(R u71 Z1148 71),Z4114,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1912 6),(R u56 Z2660 56)⟩,⟨⟨(R u6 Z647 6),Z3835,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1373 u123 123),Z2132,(R u63 Z2824 63)⟩,⟨⟨(R u65 Z824 65),Z3945,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u63 (R u32 Z1538 32) 63),Z2336,Z3319⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223028 ok2223028)
