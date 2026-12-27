import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2458785 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 139104127590605) (lf 286739) (lf 286739)) (node (lf 89464347790445215167578120) (lf 3359083) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 103916399665309) (lf 6376022087)) (node (node (lf 1237015) (lf 8389615675) (lf 1237015) (lf 1237015)) (node (lf 3288719399) (lf 126455112319016) (lf 3288719399) (lf 3288719399)) (lf 106115691421881) (lf 139103322218715)) (node (node (lf 14832345243) (lf 141304358772929) (lf 14832345243) (lf 14832345243)) (node (lf 101716973740181) (lf 138551887888456) (lf 101716973740181) (lf 101716973740181)) (lf 6912860231) (lf 1859683)) (node (node (lf 12013854883) (lf 3195179) (lf 12013854883) (lf 12013854883)) (lf 106115288719513) (lf 7449747535) (lf 9076870067985174806694))) (node (node (node (lf 1417373) (lf 140203773485287) (lf 1417373) (lf 1417373)) (node (lf 6789194545579406164104) (lf 3252619) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9298023808193998979228) (lf 6510256153)) (node (node (lf 18143619768341) (lf 14020102025498287898684) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819226791) (lf 1474612) (lf 12819226791) (lf 12819226791)) (lf 7121298999747529801888) (lf 9298167940976811344028)) (node (node (lf 6375596055) (lf 3293443) (lf 6375596055) (lf 6375596055)) (node (lf 11437260579666835947558) (lf 136354072559706) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 114912455614601) (lf 15504007331)) (node (node (lf 99517145063587) (lf 3408183) (lf 99517145063587) (lf 99517145063587)) (lf 9150449853405433594024) (lf 8781650092566125297862) (lf 136904835915945))) (node (node (node (lf 82814444134824463330082835) (lf 679987) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 102816082649251) (lf 3359103) (lf 102816082649251) (lf 102816082649251)) (lf 96111964126363120197550110) (lf 104576584816600607743361050)) (node (node (lf 1269787) (lf 14093889002892771967038) (lf 1269787) (lf 1269787)) (node (lf 105564995944616) (lf 139650191573046) (lf 105564995944616) (lf 105564995944616)) (lf 14161600707) (lf 123710025195727)) (node (node (lf 53330676293663) (lf 3326221) (lf 53330676293663) (lf 53330676293663)) (node (lf 7010591510958326464662) (lf 128658296356966) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 12175256455500821782594) (lf 130307766132933)) (node (node (lf 56627600613411) (lf 3522881) (lf 56627600613411) (lf 56627600613411)) (lf 103916399648923) (lf 680003) (lf 109412288176133265261609002))) (node (node (node (lf 46732801187861) (lf 2039929) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094009381) (lf 125354526933016) (lf 4094009381) (lf 4094009381)) (lf 140200551833775) (lf 999919527894007962)) (node (node (lf 837756402579759250) (lf 2105473) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12282388643) (lf 123158187999296) (lf 12282388643) (lf 12282388643)) (lf 117111747289283) (lf 123710025212113)) (node (node (lf 1008894837821505688) (lf 3522847) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 66524279136281) (lf 6241755211) (lf 13208364209366475784230)) (node (node (lf 127005338427555) (lf 3490139) (lf 127005338427555) (lf 127005338427555)) (lf 68723570860085) (lf 121510330785989) (lf 1062978719843958954)))) (node (node (node (node (lf 1597587) (lf 1067481769849749676) (lf 1597587) (lf 1597587)) (node (lf 97318121824421) (lf 3309933) (lf 97318121824421) (lf 97318121824421)) (lf 106115557138605) (lf 794709)) (node (node (lf 3691192343) (lf 8255266907) (lf 3691192343) (lf 3691192343)) (node (lf 4228243499) (lf 138549740404776) (lf 4228243499) (lf 4228243499)) (lf 106115691389089) (lf 121510733455517)) (node (node (lf 12684861589) (lf 141303956119745) (lf 12684861589) (lf 12684861589)) (node (lf 103916265447573) (lf 125358553464916) (lf 103916265447573) (lf 103916265447573)) (lf 127007486189767) (lf 6778806307)) (node (node (lf 8338730055520019054755) (lf 3178801) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 136901614297241) (lf 7449731143) (lf 57731273498665))) (node (node (node (lf 385055) (lf 140203773485231) (lf 385055) (lf 385055)) (node (lf 8560118009301034123400) (lf 3449251) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 35738356211759) (lf 8120967241)) (node (node (lf 88520954929289) (lf 139104127525053) (lf 88520954929289) (lf 88520954929289)) (node (lf 1450033) (lf 102266795671606) (lf 1450033) (lf 1450033)) (lf 9445602264933327044768) (lf 1826911)) (node (node (lf 10805829783) (lf 3449251) (lf 10805829783) (lf 10805829783)) (node (lf 11437260579116744491030) (lf 126458870415456) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 128106595131529) (lf 1876069)) (node (node (lf 125906229436579) (lf 3359035) (lf 125906229436579) (lf 125906229436579)) (lf 9150449853405299277976) (lf 123709085556937) (lf 128108474212521))) (node (node (node (lf 14161191059) (lf 2023603) (lf 14161191059) (lf 14161191059)) (node (lf 837765199746654370) (lf 3473791) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115691405471) (lf 122610379350171)) (node (node (lf 10404224882845128286226) (lf 141304358887647) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3557187619) (lf 119859250413626) (lf 3557187619) (lf 3557187619)) (lf 8338874188302428700867) (lf 140202833862815)) (node (node (lf 10625612834976808796184) (lf 3260687) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 9076653869361651826838) (lf 139653412798566) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 120410282221763) (lf 1062977070778040516)) (node (node (lf 56628540137507) (lf 3342661) (lf 56628540137507) (lf 56628540137507)) (lf 105015911211163) (lf 14698586323) (lf 109412288176132714901618730))) (node (node (node (lf 99516339626131) (lf 141303956299961) (lf 99516339626131) (lf 99516339626131)) (node (lf 11611234469) (lf 136349643374616) (lf 11611234469) (lf 11611234469)) (lf 9371810785588751548574) (lf 53332555816989)) (node (node (lf 2214830107) (lf 70927023808609) (lf 2214830107) (lf 2214830107)) (node (lf 6863008549520194945170) (lf 1572928) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 125907840344261) (lf 123710025113761)) (node (node (lf 1335331) (lf 3178789) (lf 1335331) (lf 1335331)) (lf 31339638497305) (lf 14027432139) (lf 131407277777095)) (node (node (lf 1035923583082487970) (lf 3514795) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 35738221977629) (lf 120960574963908) (lf 59930565189709)))) (node (node (node (node (lf 145140366901257) (lf 69826438324327) (lf 145140366901257) (lf 145140366901257)) (node (lf 128105521160359) (lf 3342703) (lf 128105521160359) (lf 128105521160359)) (lf 139101174472861) (lf 794697)) (node (node (lf 87421443301523) (lf 68727732019261) (lf 87421443301523) (lf 87421443301523)) (node (lf 7449600047) (lf 105565196386356) (lf 7449600047) (lf 7449600047)) (lf 141300197744801) (lf 139103322218709)) (node (node (lf 1302559) (lf 1157564758855778496) (lf 1302559) (lf 1302559)) (node (lf 846777897163571348) (lf 136353669906516) (lf 846777897163571348) (lf 846777897163571348)) (lf 126457663258823) (lf 7181459523)) (node (node (lf 55528894275619) (lf 3309873) (lf 55528894275619) (lf 55528894275619)) (lf 101716973658265) (lf 14966989007) (lf 66527500738633))) (node (node (node (lf 1695919) (lf 1144045712696983726) (lf 1695919) (lf 1695919)) (node (lf 58827831861283) (lf 3219847) (lf 58827831861283) (lf 58827831861283)) (lf 69823350956063) (lf 1794139)) (node (node (lf 101715094446217) (lf 139104060407996) (lf 101715094446217) (lf 101715094446217)) (node (lf 1369129474381430828) (lf 119858981978166) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 6644342851) (lf 69825498701903)) (node (node (lf 12819095707) (lf 3178761) (lf 12819095707) (lf 12819095707)) (node (lf 105015777091735) (lf 138553498501216) (lf 105015777091735) (lf 105015777091735)) (lf 1044945627757707400) (lf 13134568226422340206628)) (node (node (lf 125906229502117) (lf 3178813) (lf 125906229502117) (lf 125906229502117)) (lf 94905178124558541550665754) (lf 123159329751240) (lf 1049465172316979368))) (node (node (node (lf 12013756563) (lf 135255098540210) (lf 12013756563) (lf 12013756563)) (node (lf 1053944579064422562) (lf 98966247473176) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 140200686117047) (lf 122610245066955)) (node (node (lf 120407194837147) (lf 140204310388927) (lf 120407194837147) (lf 120407194837147)) (node (lf 3691405331) (lf 128655343566906) (lf 3691405331) (lf 3691405331)) (lf 55531042021443) (lf 1008928926708908190)) (node (node (lf 106113677910169) (lf 3178773) (lf 106113677910169) (lf 106113677910169)) (node (lf 31339772813353) (lf 139653681234026) (lf 31339772813353) (lf 31339772813353)) (lf 129206509461699) (lf 1062977070777794724)) (node (node (lf 10847144912193109418018) (lf 3424597) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 855787295844155546) (lf 14698569875) (lf 130307900137643))) (node (node (node (lf 117108525703317) (lf 1153058410315186360) (lf 117108525703317) (lf 117108525703317)) (node (lf 12685025453) (lf 100066832859176) (lf 12685025453) (lf 12685025453)) (lf 1581121) (lf 68725987057749)) (node (node (lf 4093911069) (lf 70926889590849) (lf 4093911069) (lf 4093911069)) (node (lf 33538661834789) (lf 116561655005256) (lf 33538661834789) (lf 33538661834789)) (lf 1026932878649893058) (lf 141302345474209)) (node (node (lf 2886000675) (lf 3211559) (lf 2886000675) (lf 2886000675)) (lf 66524816023593) (lf 14027432133) (lf 131407143526567)) (node (node (lf 1384489) (lf 3457381) (lf 1384489) (lf 1384489)) (lf 68723570810925) (lf 990909030104334484) (lf 68726792429645)))) (node (node (node (node (lf 13423149193) (lf 69826438291535) (lf 13423149193) (lf 13423149193)) (node (lf 128105521160357) (lf 3424627) (lf 128105521160357) (lf 128105521160357)) (lf 9298023808194401697964) (lf 598041)) (node (node (lf 100065759912082) (lf 14020102025499227553852) (lf 100065759912082) (lf 100065759912082)) (node (lf 16040468655) (lf 123157382692916) (lf 16040468655) (lf 16040468655)) (lf 141300197728433) (lf 139103053717709)) (node (node (lf 2080595991) (lf 3195139) (lf 2080595991) (lf 2080595991)) (node (lf 1499191) (lf 125358956118106) (lf 1499191) (lf 1499191)) (lf 114912455614661) (lf 15369789635)) (node (node (lf 55528894341157) (lf 3424565) (lf 55528894341157) (lf 55528894341157)) (lf 136902151184553) (lf 16040714443) (lf 136904835916005))) (node (node (node (lf 5570207763) (lf 1007715) (lf 5570207763) (lf 5570207763)) (node (lf 129204361732267) (lf 3441021) (lf 129204361732267) (lf 129204361732267)) (lf 69823216705583) (lf 52232909905947)) (node (node (lf 828750302635278484) (lf 69826438225983) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 106114751766697) (lf 128655075131446) (lf 106114751766697) (lf 106114751766697)) (lf 13624713411) (lf 69825364451407)) (node (node (lf 14966841503) (lf 3195149) (lf 14966841503) (lf 14966841503)) (node (lf 105015642841239) (lf 1867876) (lf 105015642841239) (lf 105015642841239)) (lf 50033081294923) (lf 130307766132963)) (node (node (lf 1026919682631049378) (lf 3350935) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 105016045559987) (lf 6107603027) (lf 61030211084331))) (node (node (node (lf 29138736029715) (lf 17114783975) (lf 29138736029715) (lf 29138736029715)) (node (lf 7315234859) (lf 109961363914776) (lf 7315234859) (lf 7315234859)) (lf 105015911309471) (lf 999920078253867210)) (node (node (lf 102815008776339) (lf 1153061708850118846) (lf 102815008776339) (lf 102815008776339)) (node (lf 12550840499) (lf 139650460008506) (lf 12550840499) (lf 12550840499)) (lf 11953940561512800755778) (lf 1843297)) (node (node (lf 123705863938201) (lf 3162395) (lf 123705863938201) (lf 123705863938201)) (node (lf 35737953558553) (lf 138555109113976) (lf 35737953558553) (lf 35737953558553)) (lf 1053955576194228418) (lf 13208364209916567371846)) (node (node (lf 100617059377319) (lf 3490135) (lf 100617059377319) (lf 100617059377319)) (lf 35738222026805) (lf 51132995624981) (lf 129207851638955))) (node (node (node (lf 954848893111279762) (lf 140754200363192) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 15906349229) (lf 116559507521576) (lf 15906349229) (lf 15906349229)) (lf 96718788228421268288241712) (lf 68725718556701)) (node (node (lf 6241624093) (lf 141304359002337) (lf 6241624093) (lf 6241624093)) (node (lf 11363446580124630417428) (lf 126457259802696) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 1630279) (lf 1153045214564941984)) (node (node (lf 11476967587) (lf 3408169) (lf 11476967587) (lf 11476967587)) (lf 101717107974313) (lf 15906480325) (lf 9076870068535266394278)) (node (node (lf 57727649128485) (lf 3424615) (lf 57727649128485) (lf 57727649128485)) (lf 106115557187757) (lf 679959) (lf 130307900350669))))) (node (node (node (node (node (lf 548899) (lf 139104127590573) (lf 548899) (lf 548899)) (node (lf 89464347826474012186542088) (lf 3391851) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 139100906021045) (lf 6376022039)) (node (node (lf 30238247673875) (lf 8523833451) (lf 30238247673875) (lf 30238247673875)) (node (lf 4228259887) (lf 128654135607336) (lf 4228259887) (lf 4228259887)) (lf 106115691421857) (lf 123709890977949)) (node (node (lf 10805813397) (lf 141304224751841) (lf 10805813397) (lf 10805813397)) (node (lf 103915996995733) (lf 139651399532616) (lf 103915996995733) (lf 103915996995733)) (lf 12027736546106405347394) (lf 6913040483)) (node (node (lf 15235080355) (lf 3244331) (lf 15235080355) (lf 15235080355)) (lf 136902151184567) (lf 5302214727) (lf 1908841))) (node (node (node (lf 1679517) (lf 131407411994831) (lf 1679517) (lf 1679517)) (node (lf 8560118009301034123428) (lf 3375481) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1564735) (lf 8120868937)) (node (node (lf 88520954929301) (lf 141304224653533) (lf 88520954929301) (lf 88520954929301)) (node (lf 16040452263) (lf 136351522422836) (lf 16040452263) (lf 16040452263)) (lf 9445602264933595545776) (lf 9298167940976811278492)) (node (node (lf 6375858207) (lf 3326211) (lf 6375858207) (lf 6375858207)) (node (lf 11437260579666835947542) (lf 138553095848026) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 128106595147913) (lf 15772442819)) (node (node (lf 125905424130211) (lf 3424567) (lf 125905424130211) (lf 125905424130211)) (lf 9150449853405433594008) (lf 114912858317001) (lf 128108608430249))) (node (node (node (lf 10134659219) (lf 1666398938913718322) (lf 10134659219) (lf 10134659219)) (node (lf 129204361715875) (lf 3383707) (lf 129204361715875) (lf 129204361715875)) (lf 96114251527134608856825886) (lf 104576584825607806998102042)) (node (node (lf 50031738724379) (lf 14093884496544365527102) (lf 50031738724379) (lf 50031738724379)) (node (lf 1466419) (lf 105565599039546) (lf 1466419) (lf 1466419)) (lf 15235342531) (lf 140202833862875)) (node (node (lf 35736342732825) (lf 3162383) (lf 35736342732825) (lf 35736342732825)) (node (lf 9076653869361651925158) (lf 1884262) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 113813212455107) (lf 130307766132901)) (node (node (lf 30239724216359) (lf 3547567) (lf 30239724216359) (lf 30239724216359)) (lf 103916399583387) (lf 679955) (lf 109411845445267746617638954))) (node (node (node (lf 10182981046451145187346) (lf 8121032761) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 7315234853) (lf 126454038577176) (lf 7315234853) (lf 7315234853)) (lf 140200551833759) (lf 1810525)) (node (node (lf 981871590655615122) (lf 70927023841401) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12282388627) (lf 125357211287616) (lf 12282388627) (lf 12282388627)) (lf 125907840311491) (lf 141302345490653)) (node (node (lf 1008911880453079196) (lf 3178785) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 35737953542185) (lf 6241755205) (lf 131407277777123)) (node (node (lf 127005875298467) (lf 3277149) (lf 127005875298467) (lf 127005875298467)) (lf 68723570860077) (lf 121510330785941) (lf 1071985919098699946)))) (node (node (node (node (lf 1597603) (lf 1135037413930401964) (lf 1597603) (lf 1597603)) (node (lf 128104447402149) (lf 3342701) (lf 128104447402149) (lf 128104447402149)) (lf 106115557138589) (lf 696393)) (node (node (lf 3691175955) (lf 8255266875) (lf 3691175955) (lf 3691175955)) (node (lf 7449468971) (lf 139649252048936) (lf 7449468971) (lf 7449468971)) (lf 141300197744825) (lf 139103053766861)) (node (node (lf 14832345237) (lf 1157564759124410592) (lf 14832345237) (lf 14832345237)) (node (lf 101716973625493) (lf 126458065109076) (lf 101716973625493) (lf 101716973625493)) (lf 127007486173379) (lf 7181492323)) (node (node (lf 1351717) (lf 3211569) (lf 1351717) (lf 1351717)) (lf 106115288703145) (lf 7449862223) (lf 66527500755017))) (node (node (node (lf 148439304618014) (lf 140203773452495) (lf 148439304618014) (lf 148439304618014)) (node (lf 8560118009301034107016) (lf 3473785) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 35738356211743) (lf 6510157849)) (node (node (lf 101715631349911) (lf 140754468831452) (lf 101715631349911) (lf 101715631349911)) (node (lf 35737416622121) (lf 105565330604086) (lf 35737416622121) (lf 35737416622121)) (lf 9445602263833815416992) (lf 6510338139)) (node (node (lf 12819112095) (lf 3482023) (lf 12819112095) (lf 12819112095)) (node (lf 105015777091763) (lf 128657893703776) (lf 105015777091763) (lf 105015777091763)) (lf 128107132035209) (lf 59930430972003)) (node (node (lf 99517413531813) (lf 3391803) (lf 99517413531813) (lf 99517413531813)) (lf 1531963) (lf 1008921229322191048) (lf 136904835670185))) (node (node (node (lf 10403111059) (lf 1859795) (lf 10403111059) (lf 10403111059)) (node (lf 1053937981860438178) (lf 3506559) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 140200686117051) (lf 121510733439179)) (node (node (lf 10404368998033204142098) (lf 141304358887615) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3557187603) (lf 123157785346106) (lf 3557187603) (lf 3557187603)) (lf 1613893) (lf 140202699612367)) (node (node (lf 10625756950164884652056) (lf 3293455) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 9076653868811560468630) (lf 1917034) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 129206375243971) (lf 1062977070778040484)) (node (node (lf 56628540203047) (lf 3227975) (lf 56628540203047) (lf 56628540203047)) (lf 102816351084699) (lf 14295916739) (lf 131407546245323))) (node (node (node (lf 117108525670547) (lf 136905775456441) (lf 117108525670547) (lf 117108525670547)) (node (lf 12684992683) (lf 138548666662936) (lf 12684992683) (lf 12684992683)) (lf 9371810785588751483038) (lf 68725718605909)) (node (node (lf 1946378261) (lf 70927023808577) (lf 1946378261) (lf 1946378261)) (node (lf 1482805) (lf 136352327729216) (lf 1482805) (lf 1482805)) (lf 125908377215173) (lf 141302345490593)) (node (node (lf 2617548835) (lf 3227941) (lf 2617548835) (lf 2617548835)) (lf 66524279119913) (lf 13758980293) (lf 131407277777063)) (node (node (lf 1035927981128999074) (lf 3375461) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 68723839311925) (lf 990909030104334484) (lf 59930565189677)))) (node (node (node (node (lf 110512261243017) (lf 61030076833839) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104447402121) (lf 3482023) (lf 128104447402121) (lf 128104447402121)) (lf 139100905971885) (lf 991329)) (node (node (lf 100615582834835) (lf 70926889492541) (lf 100615582834835) (lf 100615582834835)) (node (lf 11879702699) (lf 109963242962996) (lf 11879702699) (lf 11879702699)) (lf 106115557171361) (lf 123709890928797)) (node (node (lf 2214846491) (lf 1157563659344150720) (lf 2214846491) (lf 2214846491)) (node (lf 828761849185206420) (lf 138552693194836) (lf 828761849185206420) (lf 828761849185206420)) (lf 126457663250626) (lf 7181459491)) (node (node (lf 29140078370853) (lf 3277107) (lf 29140078370853) (lf 29140078370853)) (lf 136901614280873) (lf 16040730831) (lf 66527500738601))) (node (node (node (lf 13825851550) (lf 1076488969238724782) (lf 13825851550) (lf 13825851550)) (node (lf 10994520702001000833058) (lf 3375485) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 34638576148527) (lf 52233044189211)) (node (node (lf 101715631349897) (lf 1153060608667254972) (lf 101715631349897) (lf 101715631349897)) (node (lf 97318524526761) (lf 123157516910646) (lf 97318524526761) (lf 97318524526761)) (lf 5033746499) (lf 69825498701855)) (node (node (lf 14966579355) (lf 3211529) (lf 14966579355) (lf 14966579355)) (node (lf 135802505339063) (lf 139653010145376) (lf 135802505339063) (lf 135802505339063)) (lf 1044949476249747592) (lf 13134550210374361710628)) (node (node (lf 810742502202319010) (lf 3309885) (lf 810742502202319010) (lf 810742502202319010)) (lf 94905178124558541550600218) (lf 123159329734856) (lf 1117020816129196200))) (node (node (node (lf 14161240211) (lf 17114800375) (lf 14161240211) (lf 14161240211)) (node (lf 1417261) (lf 100065759117336) (lf 1417261) (lf 1417261)) (lf 140200686117039) (lf 122610245066907)) (node (node (lf 102814874558611) (lf 140204310257855) (lf 102814874558611) (lf 102814874558611)) (node (lf 3959840787) (lf 1523770) (lf 3959840787) (lf 3959840787)) (lf 55531042054213) (lf 1144037465621479582)) (node (node (lf 123705863954585) (lf 3227925) (lf 123705863954585) (lf 123705863954585)) (node (lf 31339772813337) (lf 2031736) (lf 31339772813337) (lf 31339772813337)) (lf 129207314800843) (lf 1892455)) (node (node (lf 96218610196643) (lf 3359063) (lf 96218610196643) (lf 96218610196643)) (lf 846779546229620890) (lf 981901281160872082) (lf 131407411962059))) (node (node (node (lf 117110136316053) (lf 140754200477880) (lf 117110136316053) (lf 117110136316053)) (node (lf 15906250925) (lf 102265856147496) (lf 15906250925) (lf 15906250925)) (lf 35738356260913) (lf 68725987057741)) (node (node (lf 6241394717) (lf 70926889394241) (lf 6241394717) (lf 6241394717)) (node (lf 33538661834773) (lf 119860189937736) (lf 33538661834773) (lf 33538661834773)) (lf 1026937276696404162) (lf 141302345375905)) (node (node (lf 3422871587) (lf 3227943) (lf 3422871587) (lf 3422871587)) (lf 66524816023577) (lf 14832771277) (lf 135805726941351)) (node (node (lf 26940786663461) (lf 3539301) (lf 26940786663461) (lf 26940786663461)) (lf 68723570810909) (lf 120960574849172) (lf 68726792429613)))) (node (node (node (node (lf 368669) (lf 69826438291503) (lf 368669) (lf 368669)) (node (lf 128104447385737) (lf 3473779) (lf 128104447385737) (lf 128104447385737)) (lf 9298023808194401697948) (lf 991257)) (node (node (lf 100066162573463) (lf 14020102025499227422780) (lf 100066162573463) (lf 100066162573463)) (node (lf 11745452199) (lf 125356405981236) (lf 11745452199) (lf 11745452199)) (lf 141300197728417) (lf 139103053717661)) (node (node (lf 4228112411) (lf 3219847) (lf 4228112411) (lf 4228112411)) (node (lf 34638307680279) (lf 126458467762266) (lf 34638307680279) (lf 34638307680279)) (lf 128106595147973) (lf 15369789603)) (node (node (lf 10773132750418941878306) (lf 3473717) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 136902151184537) (lf 14966972615) (lf 128108608659657))) (node (node (node (lf 1812127763) (lf 1007667) (lf 1812127763) (lf 1812127763)) (node (lf 102815948431523) (lf 3473789) (lf 102815948431523) (lf 102815948431523)) (lf 69823216705567) (lf 104576584825608357357961290)) (node (node (lf 828746454143238280) (lf 14093889002893577404510) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 97318457409704) (lf 1490998) (lf 97318457409704) (lf 97318457409704)) (lf 14161584323) (lf 69825364451359)) (node (node (lf 8191210140627843104918) (lf 3244301) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105015642742935) (lf 136354743648356) (lf 105015642742935) (lf 105015642742935)) (lf 58829979623499) (lf 128108474425541)) (node (node (lf 1026919682631073957) (lf 3375425) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 105016045559979) (lf 5704933443) (lf 59930565173291))) (node (node (node (lf 46732801122323) (lf 17114783927) (lf 46732801122323) (lf 46732801122323)) (node (lf 3288703013) (lf 116558433779736) (lf 3288703013) (lf 3288703013)) (lf 140200551866551) (lf 999920078253867162)) (node (node (lf 120407194820755) (lf 1153061708849987774) (lf 120407194820755) (lf 120407194820755)) (node (lf 12148170915) (lf 109964048269376) (lf 12148170915) (lf 12148170915)) (lf 112713432342723) (lf 6510338141)) (node (node (lf 123708011454621) (lf 3195163) (lf 123708011454621) (lf 123708011454621)) (node (lf 66524816023607) (lf 139654620758136) (lf 66524816023607) (lf 66524816023607)) (lf 1053962173398212802) (lf 13208364209916567371814)) (node (node (lf 127005338443943) (lf 3359067) (lf 127005338443943) (lf 127005338443943)) (lf 68723839311931) (lf 46734814781461) (lf 1071986469458690250))) (node (node (node (lf 954862087250813074) (lf 8523849851) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 8707709976289488486564) (lf 119858042454056) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 96718788228421268288241696) (lf 105180088500219139439820828)) (node (node (lf 10805813403) (lf 141304359002305) (lf 10805813403) (lf 10805813403)) (node (lf 11363464594523139899412) (lf 128656283091016) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 6912811079) (lf 9445746397716005126304)) (node (node (lf 12013838499) (lf 3457321) (lf 12013838499) (lf 12013838499)) (lf 101717107974297) (lf 15906611405) (lf 8781695141208057757862)) (node (node (lf 57728185999397) (lf 3457383) (lf 57728185999397) (lf 57728185999397)) (lf 106115557187741) (lf 778311) (lf 130307900350637))))) (node (node (node (node (node (lf 141841429446674) (lf 1135037413930598604) (lf 141841429446674) (lf 141841429446674)) (node (lf 89464347826477860678582280) (lf 3457387) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 139100906021037) (lf 5570617367)) (node (node (lf 1677910035) (lf 8523833435) (lf 1677910035) (lf 1677910035)) (node (lf 7449485359) (lf 1376296) (lf 7449485359) (lf 7449485359)) (lf 141300197744829) (lf 121510733455565)) (node (node (lf 12684894365) (lf 141304224751809) (lf 12684894365) (lf 12684894365)) (node (lf 99517816152213) (lf 119860995244116) (lf 99517816152213) (lf 99517816152213)) (lf 113812943986883) (lf 7181475939)) (node (node (lf 12013887651) (lf 3260715) (lf 12013887651) (lf 12013887651)) (lf 101717107875993) (lf 7449731147) (lf 66527500755045))) (node (node (node (lf 1679533) (lf 131407411994799) (lf 1679533) (lf 1679533)) (node (lf 8560081976655523119240) (lf 3408249) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 35738356244535) (lf 5704851481)) (node (node (lf 84122774184073) (lf 141304224653501) (lf 84122774184073) (lf 84122774184073)) (node (lf 16040583343) (lf 138550545711156) (lf 16040583343) (lf 16040583343)) (lf 9445602264933595545760) (lf 9298154428528259072156)) (node (node (lf 86441664369572614550798358) (lf 3350935) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 11437233557518980268054) (lf 139652607492186) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 128107132035269) (lf 15772442787)) (node (node (lf 99517413499043) (lf 3473719) (lf 99517413499043) (lf 99517413499043)) (lf 9150418326558640242840) (lf 123709085573325) (lf 136904835899593))) (node (node (node (lf 10403094675) (lf 2023651) (lf 10403094675) (lf 10403094675)) (node (lf 129205167055019) (lf 3408255) (lf 129205167055019) (lf 129205167055019)) (lf 106115691405495) (lf 122610379350227)) (node (node (lf 50029859659795) (lf 141304358953199) (lf 50029859659795) (lf 50029859659795)) (node (lf 3691421747) (lf 109963645616186) (lf 3691421747) (lf 3691421747)) (lf 14161633475) (lf 123710025195679)) (node (node (lf 53330676293661) (lf 3211535) (lf 53330676293661) (lf 53330676293661)) (node (lf 9076653869361651925142) (lf 136354877866086) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 120410416455883) (lf 128108474179749)) (node (node (lf 56628003282983) (lf 3195205) (lf 56628003282983) (lf 56628003282983)) (lf 105015911276715) (lf 6107586627) (lf 109412288176133265261412394))) (node (node (node (lf 99516071190675) (lf 1693423836756508728) (lf 99516071190675) (lf 99516071190675)) (node (lf 7315365933) (lf 128653061865496) (lf 7315365933) (lf 7315365933)) (lf 7084410014100092207262) (lf 53332555817045)) (node (node (lf 981886983818403986) (lf 70927023841377) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12550824099) (lf 126456722931776) (lf 12550824099) (lf 12550824099)) (lf 125908377182403) (lf 123710025212065)) (node (node (lf 1008911880453079192) (lf 3211553) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 35737953542169) (lf 7315497029) (lf 128108608643239)) (node (node (lf 127005875364007) (lf 3318163) (lf 127005875364007) (lf 127005875364007)) (lf 68723570860061) (lf 117112149942421) (lf 1941613)))) (node (node (node (node (lf 13020446866) (lf 1135037413527748780) (lf 13020446866) (lf 13020446866)) (node (lf 128104984289447) (lf 3285391) (lf 128104984289447) (lf 128104984289447)) (lf 139101174472885) (lf 991317)) (node (node (lf 3691241495) (lf 8255135803) (lf 3691241495) (lf 3691241495)) (node (lf 4228243495) (lf 100067638165556) (lf 4228243495) (lf 4228243495)) (lf 106115691323553) (lf 139103053766813)) (node (node (lf 14832607389) (lf 1157564759124410560) (lf 14832607389) (lf 14832607389)) (node (lf 103915996881045) (lf 128657088397396) (lf 103915996881045) (lf 103915996881045)) (lf 113263121064130) (lf 6913024067)) (node (node (lf 29139809902627) (lf 3244337) (lf 29139809902627) (lf 29139809902627)) (lf 106115288703129) (lf 14027448523) (lf 66527500754985))) (node (node (node (lf 1433759) (lf 140203773452463) (lf 1433759) (lf 1433759)) (node (lf 1400875) (lf 3539321) (lf 1400875) (lf 1400875)) (lf 69823350956087) (lf 8120967193)) (node (node (lf 88520954912905) (lf 140754468831420) (lf 88520954912905) (lf 88520954912905)) (node (lf 35737416605737) (lf 109963377180726) (lf 35737416605737) (lf 35737416605737)) (lf 1597507) (lf 69825498701915)) (node (node (lf 14966595743) (lf 3547567) (lf 14966595743) (lf 14966595743)) (node (lf 101717107957927) (lf 1835104) (lf 101717107957927) (lf 101717107957927)) (lf 1044949476249747652) (lf 59930162520101)) (node (node (lf 125905692598437) (lf 3440955) (lf 125905692598437) (lf 125905692598437)) (lf 34638576115755) (lf 114912791199944) (lf 1117020816129425608))) (node (node (node (lf 12013723795) (lf 1859763) (lf 12013723795) (lf 12013723795)) (node (lf 1053944579064430763) (lf 3539327) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 106115691372719) (lf 121510733439131)) (node (node (lf 87421711769747) (lf 141304358756543) (lf 87421711769747) (lf 87421711769747)) (node (lf 3959873587) (lf 125356808634426) (lf 3959873587) (lf 3959873587)) (lf 55530236715075) (lf 140202699612319)) (node (node (lf 106113677910173) (lf 3326223) (lf 106113677910173) (lf 106113677910173)) (node (lf 1515577) (lf 136355146301546) (lf 1515577) (lf 1515577)) (lf 129207314784459) (lf 1044961022799544484)) (node (node (lf 10846928735012546469922) (lf 3162443) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 855787295844221098) (lf 14295916691) (lf 131407546245291))) (node (node (node (lf 117110136283283) (lf 141303956185273) (lf 117110136283283) (lf 117110136283283)) (node (lf 15906218155) (lf 139648178307096) (lf 15906218155) (lf 15906218155)) (lf 9371810785588483047582) (lf 68725718605901)) (node (node (lf 6241361947) (lf 70927023611969) (lf 6241361947) (lf 6241361947)) (node (lf 33538930286643) (lf 138551351017536) (lf 33538930286643) (lf 33538930286643)) (lf 125908377247941) (lf 141302345474257)) (node (node (lf 2885984291) (lf 3309861) (lf 2885984291) (lf 2885984291)) (lf 66524279119897) (lf 14832738507) (lf 135805324288167)) (node (node (lf 1035927981531660455) (lf 3391845) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 68723839311917) (lf 120960574963860) (lf 68726792478797)))) (node (node (node (node (lf 11275534473) (lf 69826438324303) (lf 11275534473) (lf 11275534473)) (node (lf 128104984289445) (lf 3359091) (lf 128104984289445) (lf 128104984289445)) (lf 139100905971869) (lf 794649)) (node (node (lf 100615985504407) (lf 68726792364093) (lf 100615985504407) (lf 100615985504407)) (node (lf 11879702695) (lf 116560312827956) (lf 11879702695) (lf 11879702695)) (lf 141300197728441) (lf 139103322218701)) (node (node (lf 4228128799) (lf 3162371) (lf 4228128799) (lf 4228128799)) (node (lf 846776247694688404) (lf 139652204838996) (lf 846776247694688404) (lf 846776247694688404)) (lf 1646665) (lf 15504023779)) (node (node (lf 55528357437477) (lf 3375413) (lf 55528357437477) (lf 55528357437477)) (lf 136901614280857) (lf 13893198023) (lf 57731139051561))) (node (node (node (lf 1543675923) (lf 1144045712696787118) (lf 1543675923) (lf 1543675923)) (node (lf 10994736874783114616866) (lf 3391869) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 34638576148511) (lf 51133398278171)) (node (node (lf 6789122479188201341064) (lf 2089087) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106114751783085) (lf 125356540198966) (lf 106114751783085) (lf 106114751783085)) (lf 6644392003) (lf 6376087631)) (node (node (lf 12819095703) (lf 3227913) (lf 12819095703) (lf 12819095703)) (node (lf 135802102669479) (lf 126459138850916) (lf 135802102669479) (lf 135802102669479)) (lf 1044949476249731208) (lf 13134568224772871192612)) (node (node (lf 1026915284316102818) (lf 3244351) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 94905178115550791936065562) (lf 1728595) (lf 1117020815994978472))) (node (node (node (lf 7748434236364146507923) (lf 16712130791) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288703019) (lf 102264782405656) (lf 3288703019) (lf 3288703019)) (lf 140200686117023) (lf 122610245001371)) (node (node (lf 120407060603027) (lf 140203773386943) (lf 120407060603027) (lf 120407060603027)) (node (lf 92484965266054652776169490) (lf 136351925076026) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 55531042086981) (lf 1144037465621381278)) (node (node (lf 123708011454623) (lf 3277077) (lf 123708011454623) (lf 123708011454623)) (node (lf 66524279136309) (lf 2064508) (lf 66524279136309) (lf 66524279136309)) (lf 129207314768067) (lf 61029808365607)) (node (node (lf 100616656707747) (lf 3408215) (lf 100616656707747) (lf 100616656707747)) (lf 855786745484361882) (lf 1744981) (lf 131407411962027))) (node (node (node (lf 117110136348821) (lf 136905708339384) (lf 117110136348821) (lf 117110136348821)) (node (lf 12684992677) (lf 105564391079976) (lf 12684992677) (lf 12684992677)) (lf 70922862583857) (lf 68725987057693)) (node (node (lf 4093878293) (lf 70926620958785) (lf 4093878293) (lf 4093878293)) (node (lf 11363464596172608782372) (lf 123158724870216) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1026937276964839618) (lf 1153045214564942032)) (node (node (lf 6644129827) (lf 3309863) (lf 6644129827) (lf 6644129827)) (lf 66524279021593) (lf 15906513101) (lf 135805189808295)) (node (node (lf 31338833174565) (lf 3359079) (lf 31338833174565) (lf 31338833174565)) (lf 95509714830349899919622172) (lf 778323) (lf 13429720636300764741676)))) (node (node (node (node (lf 630813) (lf 13503516619794991923246) (lf 630813) (lf 630813)) (node (lf 128105521225897) (lf 3506547) (lf 128105521225897) (lf 128105521225897)) (lf 9298023808194401632412) (lf 6510256201)) (node (node (lf 100066162565266) (lf 114852675792889672121417788) (lf 100066162565266) (lf 100066162565266)) (node (lf 12819226795) (lf 126455917625396) (lf 12819226795) (lf 12819226795)) (lf 141300197695665) (lf 9298167940976811344076)) (node (node (lf 6375596059) (lf 3227907) (lf 6375596059) (lf 6375596059)) (node (lf 30239992635415) (lf 128657491050586) (lf 30239992635415) (lf 30239992635415)) (lf 110514274869385) (lf 15772475619)) (node (node (lf 10773348923201055662114) (lf 3522869) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 136901614182553) (lf 16040714439) (lf 128108608659625))) (node (node (node (lf 3422773267) (lf 811091) (lf 3422773267) (lf 3422773267)) (node (lf 129204227498147) (lf 3506557) (lf 129204227498147) (lf 129204227498147)) (lf 69823216672815) (lf 104576584825608357357961242)) (node (node (lf 828750302635278472) (lf 14093889002893577404478) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 105564995961004) (lf 136351656640566) (lf 105564995961004) (lf 105564995961004)) (lf 15235326147) (lf 8523604047)) (node (node (lf 1318945) (lf 3260685) (lf 1318945) (lf 1318945)) (node (lf 135802505322647) (lf 138553766936676) (lf 135802505322647) (lf 135802505322647)) (lf 58829174300739) (lf 128108474425509)) (node (node (lf 1368103) (lf 3408193) (lf 1368103) (lf 1368103)) (lf 105016045559963) (lf 5704933395) (lf 61030076801099))) (node (node (node (lf 29139004497941) (lf 16577781943) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094042157) (lf 119856968712216) (lf 4094042157) (lf 4094042157)) (lf 140200551866543) (lf 999920078253801626)) (node (node (lf 120409073901723) (lf 1153061708313116862) (lf 120409073901723) (lf 120409073901723)) (node (lf 12148170899) (lf 116561118134336) (lf 12148170899) (lf 12148170899)) (lf 117111478853827) (lf 6510338081)) (node (node (lf 123708011454617) (lf 3244315) (lf 123708011454617) (lf 123708011454617)) (node (lf 31339772715033) (lf 139654889193596) (lf 31339772715033) (lf 31339772715033)) (lf 1679437) (lf 13208337187768711561254)) (node (node (lf 127005875314855) (lf 3391835) (lf 127005875314855) (lf 127005875314855)) (lf 33539064504365) (lf 5704818709) (lf 1071986469458690218))) (node (node (node (lf 954862087519248530) (lf 8389615723) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1433647) (lf 123156577386536) (lf 1433647) (lf 1433647)) (lf 96718788228421268019740704) (lf 123709890978005)) (node (node (lf 10537361557) (lf 141304358969569) (lf 10537361557) (lf 10537361557)) (node (lf 11363464596172608667668) (lf 1638472) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 56630151012419) (lf 1153045214564843680)) (node (node (lf 15235063971) (lf 3522857) (lf 15235063971) (lf 15235063971)) (lf 136901614297269) (lf 8707854109071898132676) (lf 9076843046387410583718)) (node (node (lf 89462576903014139050622984) (lf 3506535) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 139101174472891) (lf 778263) (lf 139104127639757))))) (node (node (node (node (node (lf 1335443) (lf 1135037413930598572) (lf 1335443) (lf 1335443)) (node (lf 89464347826477860678565896) (lf 3195245) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 139100906021021) (lf 1540282755110715414)) (node (node (lf 30238650343447) (lf 8523833403) (lf 30238650343447) (lf 30238650343447)) (node (lf 3154468903) (lf 136350717116456) (lf 3154468903) (lf 3154468903)) (lf 106115691389105) (lf 139103053766869)) (node (node (lf 14832378013) (lf 141304224555201) (lf 14832378013) (lf 14832378013)) (node (lf 103916265447589) (lf 123159530176596) (lf 103916265447589) (lf 103916265447589)) (lf 127007083520195) (lf 6778806339)) (node (node (lf 15235113123) (lf 3309867) (lf 15235113123) (lf 15235113123)) (lf 136901614297257) (lf 6375989319) (lf 57731273498697))) (node (node (node (lf 13691617436) (lf 140203773485263) (lf 13691617436) (lf 13691617436)) (node (lf 8560118005452542083208) (lf 3424633) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 69823350956091) (lf 8120868889)) (node (node (lf 101715094462613) (lf 141304224522429) (lf 101715094462613) (lf 101715094462613)) (node (lf 8781505959783715651750) (lf 139650057355316) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 9445602264933595480224) (lf 9298167940976408625308)) (node (node (lf 10805829787) (lf 3416479) (lf 10805829787) (lf 10805829787)) (node (lf 11437260579666835849238) (lf 125359358771296) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 114912455598217) (lf 8634112179769926238370)) (node (node (lf 125905692565667) (lf 3522871) (lf 125905692565667) (lf 125905692565667)) (lf 9150449853405433495704) (lf 123709085573321) (lf 136904835899561))) (node (node (node (lf 12013707411) (lf 2023635) (lf 12013707411) (lf 12013707411)) (node (lf 129205167022243) (lf 3441023) (lf 129205167022243) (lf 129205167022243)) (lf 106115691405487) (lf 122610379350219)) (node (node (lf 50031738707987) (lf 141304358953151) (lf 50031738707987) (lf 50031738707987)) (node (lf 3959857203) (lf 116560715481146) (lf 3959857203) (lf 3959857203)) (lf 15235375299) (lf 140202833862863)) (node (node (lf 53330676293657) (lf 3244303) (lf 53330676293657) (lf 53330676293657)) (node (lf 9076626847213796245654) (lf 138553901154406) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 129206509478091) (lf 130307497435301)) (node (node (lf 56628540153895) (lf 3227973) (lf 56628540153895) (lf 56628540153895)) (lf 105015911276699) (lf 6107586579) (lf 109412288167125515646877738))) (node (node (node (lf 117108257235091) (lf 141303956300009) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879686315) (lf 1245208) (lf 11879686315) (lf 11879686315)) (lf 9371810785588751548590) (lf 68725987057755)) (node (node (lf 1286173) (lf 70927023841345) (lf 1286173) (lf 1286173)) (node (lf 12550824083) (lf 128655746220096) (lf 12550824083) (lf 12550824083)) (lf 117111747322053) (lf 141302345490641)) (node (node (lf 1008911880453062808) (lf 3277089) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 66524816023605) (lf 7315628109) (lf 135805726957799)) (node (node (lf 819750800968704162) (lf 3490145) (lf 819750800968704162) (lf 819750800968704162)) (lf 35738221977645) (lf 121510330671253) (lf 68726792478821)))) (node (node (node (node (lf 40134926082057) (lf 1957999) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716168335497) (lf 3309935) (lf 101716168335497) (lf 101716168335497)) (lf 139101174472877) (lf 696345)) (node (node (lf 10256632915856673923090) (lf 2072701) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 7449468967) (lf 102266661453876) (lf 7449468967) (lf 7449468967)) (lf 141300197744817) (lf 123709890928845)) (node (node (lf 8117414157133615939732) (lf 1157564759124213952) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 846777897163571364) (lf 1736788) (lf 846777897163571364) (lf 846777897163571364)) (lf 126457260597442) (lf 6913024035)) (node (node (lf 55528088969251) (lf 3260721) (lf 55528088969251) (lf 55528088969251)) (lf 136902151184565) (lf 14027448519) (lf 57731273269289))) (node (node (node (lf 1695903) (lf 1144045712696983758) (lf 1695903) (lf 1695903)) (node (lf 58827831877675) (lf 3187075) (lf 58827831877675) (lf 58827831877675)) (lf 69823350956079) (lf 8120770585)) (node (node (lf 101715631349909) (lf 140754468700348) (lf 101715631349909) (lf 101715631349909)) (node (lf 1369121227842879528) (lf 116560447045686) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 5033730115) (lf 8523620447)) (node (node (lf 10671579287) (lf 3383707) (lf 10671579287) (lf 10671579287)) (node (lf 105015777091751) (lf 136354475212896) (lf 105015777091751) (lf 105015777091751)) (lf 936859236700815496) (lf 13134568226422340206660)) (node (node (lf 125906229469349) (lf 3522875) (lf 125906229469349) (lf 125906229469349)) (lf 94905178124558541550665770) (lf 123159329751244) (lf 1117020816129425576))) (node (node (node (lf 14161207443) (lf 1728691) (lf 14161207443) (lf 14161207443)) (node (lf 1053944578930204834) (lf 92369177608216) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 106115691372703) (lf 121510733373595)) (node (node (lf 102815008792731) (lf 140204310388959) (lf 102815008792731) (lf 102815008792731)) (node (lf 3691405347) (lf 126456320278586) (lf 3691405347) (lf 3691405347)) (lf 55530505150531) (lf 1144037465621479630)) (node (node (lf 123705863954589) (lf 3490067) (lf 123705863954589) (lf 123705863954589)) (node (lf 35737953558581) (lf 138554169589866) (lf 35737953558581) (lf 35737953558581)) (lf 120410416439491) (lf 1062975421309026468)) (node (node (lf 10847144907794660253730) (lf 3391829) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 855787295844221082) (lf 14698569923) (lf 130307900334283))) (node (node (node (lf 99516339658901) (lf 140754200477928) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879686309) (lf 98967321215016) (lf 11879686309) (lf 11879686309)) (lf 9371806279240076607646) (lf 68725718605853)) (node (node (lf 2214830101) (lf 70926889590881) (lf 2214830101) (lf 2214830101)) (node (lf 31339638579237) (lf 139650862661696) (lf 31339638579237) (lf 31339638579237)) (lf 954875284611965122) (lf 123709890896033)) (node (node (lf 6644080675) (lf 3162407) (lf 6644080675) (lf 6644080675)) (lf 35737953443865) (lf 15906480331) (lf 128108608413863)) (node (node (lf 1035927981531652258) (lf 3424613) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 68723839311901) (lf 117112082825364) (lf 68726792478765)))) (node (node (node (node (lf 13423018121) (lf 69826438324271) (lf 13423018121) (lf 13423018121)) (node (lf 101716168319113) (lf 3391859) (lf 101716168319113) (lf 101716168319113)) (lf 7084401006900703232156) (lf 991305)) (node (node (lf 86871620378770) (lf 14020102025499227553884) (lf 86871620378770) (lf 86871620378770)) (node (lf 12819243183) (lf 119858847760436) (lf 12819243183) (lf 12819243183)) (lf 106115557105825) (lf 139103322218653)) (node (node (lf 6375612447) (lf 3187075) (lf 6375612447) (lf 6375612447)) (node (lf 846777897163456660) (lf 123159932829786) (lf 846777897163456660) (lf 846777897163456660)) (lf 40136939708425) (lf 15772459235)) (node (node (lf 55528894308389) (lf 3391797) (lf 55528894308389) (lf 55528894308389)) (lf 106115288604825) (lf 14966972619) (lf 66527500509225))) (node (node (node (lf 1812111379) (lf 1144045712428351662) (lf 1812111379) (lf 1812111379)) (node (lf 102816082665643) (lf 3416479) (lf 102816082665643) (lf 102816082665643)) (lf 69823216705591) (lf 51133398212635)) (node (node (lf 720660063086346376) (lf 70927023726655) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 106114751783081) (lf 126456051843126) (lf 106114751783081) (lf 106114751783081)) (lf 13356277955) (lf 8523604059)) (node (node (lf 14966579351) (lf 3178765) (lf 14966579351) (lf 14966579351)) (node (lf 105015642841255) (lf 128658162139236) (lf 105015642841255) (lf 105015642841255)) (lf 1663051) (lf 13134568226422339960868)) (node (node (lf 1026919682362613922) (lf 3277119) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 94905178124557991190806554) (lf 696403) (lf 1925227))) (node (node (node (lf 1220629) (lf 16712130743) (lf 1220629) (lf 1220629)) (node (lf 3020251173) (lf 105563317338136) (lf 3020251173) (lf 3020251173)) (lf 105015911309487) (lf 120410684874907)) (node (node (lf 120409073885339) (lf 1153061708850118878) (lf 120409073885339) (lf 120409073885339)) (node (lf 12282405043) (lf 138550948364346) (lf 12282405043) (lf 12282405043)) (lf 11953868503918762827842) (lf 1144036915530023070)) (node (node (lf 106113677893785) (lf 3277079) (lf 106113677893785) (lf 106113677893785)) (node (lf 35737953558569) (lf 2080894) (lf 35737953558569) (lf 35737953558569)) (lf 981897982156300482) (lf 56631493189671)) (node (node (lf 127004935774371) (lf 3424599) (lf 127004935774371) (lf 127004935774371)) (lf 1548349) (lf 5704933397) (lf 131407411765419))) (node (node (node (lf 810733705035423890) (lf 1153058410315186360) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 15906218149) (lf 109962437656616) (lf 15906218149) (lf 15906218149)) (lf 35738221944865) (lf 68725718556749)) (node (node (lf 6241361941) (lf 141304359002361) (lf 6241361941) (lf 6241361941)) (node (lf 11363464596172608782356) (lf 125357748158536) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1026937276964864197) (lf 1013431976714698912)) (node (node (lf 11208532131) (lf 3375401) (lf 11208532131) (lf 11208532131)) (lf 106115288719541) (lf 14832738501) (lf 9076870068535266394310)) (node (node (lf 57727649128487) (lf 3408231) (lf 57727649128487) (lf 57727649128487)) (lf 106115557187765) (lf 680007) (lf 139104127639781)))) (node (node (node (node (lf 147339658756124) (lf 13503584176538449985582) (lf 147339658756124) (lf 147339658756124)) (node (lf 128104984289417) (lf 3539315) (lf 128104984289417) (lf 128104984289417)) (lf 9298010295745849426076) (lf 8120967253)) (node (node (lf 1253401) (lf 14020088513050138345532) (lf 1253401) (lf 1253401)) (node (lf 16040452267) (lf 128654940913716) (lf 16040452267) (lf 16040452267)) (lf 141300197695649) (lf 8265136760400524181660)) (node (node (lf 4228112407) (lf 3260675) (lf 4228112407) (lf 4228112407)) (node (lf 34638307581975) (lf 1785946) (lf 34638307581975) (lf 34638307581975)) (lf 128107132035271) (lf 15504007363)) (node (node (lf 95119098552483) (lf 3359031) (lf 95119098552483) (lf 95119098552483)) (lf 7084382990303170461848) (lf 16040845519) (lf 136904835915977))) (node (node (node (lf 5570256915) (lf 811059) (lf 5570256915) (lf 5570256915)) (node (lf 129205167038635) (lf 3539325) (lf 129205167038635) (lf 129205167038635)) (lf 69823216672799) (lf 104576584825608357357895706)) (node (node (lf 828750302635262088) (lf 14093889002893577273406) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 105564995961000) (lf 138550679928886) (lf 105564995961000) (lf 105564995961000)) (lf 13624729795) (lf 8523603999)) (node (node (lf 35736342749209) (lf 3293453) (lf 35736342749209) (lf 35736342749209)) (node (lf 135801968320663) (lf 139653278580836) (lf 135801968320663) (lf 135801968320663)) (lf 58829979607107) (lf 130307497681093)) (node (node (lf 30239321546787) (lf 3440961) (lf 30239321546787) (lf 30239321546787)) (lf 103916399648939) (lf 745555) (lf 109412288176133265261609034))) (node (node (node (lf 46732801155093) (lf 1144050661371723958) (lf 46732801155093) (lf 46732801155093)) (node (lf 7315267629) (lf 123155503644696) (lf 7315267629) (lf 7315267629)) (lf 140200551866527) (lf 990912328639266970)) (node (node (lf 120409073868947) (lf 1148553160883421374) (lf 120409073868947) (lf 120409073868947)) (node (lf 12550856883) (lf 119859653066816) (lf 12550856883) (lf 12550856883)) (lf 125907571876035) (lf 106390194929471084095471648)) (node (node (lf 864779649745649816) (lf 3277083) (lf 864779649745649816) (lf 864779649745649816)) (lf 66524279136297) (lf 5167996997) (lf 13208364209916567142438)) (node (node (lf 100617059360931) (lf 3440987) (lf 100617059360931) (lf 100617059360931)) (lf 33539064504349) (lf 12544200348022960848916) (lf 1071986469458493610))) (node (node (node (lf 954862087519273109) (lf 8389615707) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 3288719403) (lf 125355600674856) (lf 3288719403) (lf 3288719403)) (lf 96718788228420168508112928) (lf 123709890977997)) (node (node (lf 12684861595) (lf 141304358969537) (lf 12684861595) (lf 12684861595)) (node (lf 101716973740197) (lf 136352864600136) (lf 101716973740197) (lf 101716973740197)) (lf 6912794691) (lf 1153045214430625952)) (node (node (lf 11476983971) (lf 3162411) (lf 11476983971) (lf 11476983971)) (lf 106115288719529) (lf 1695823) (lf 9076870068535266164902)) (node (node (lf 89464347826477860678582308) (lf 3539303) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 103916399665325) (lf 581655) (lf 139104127639725))))))
set_option maxRecDepth 524288 in
private def p2458785 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x198262bc42718ad27063938850925b24b44e04d3d90221d6269dc6af11752e1e5c389ee9a730df416b830e9a6f20443ad4d358cc617c2699c32103e611e2698c5c1122934be0448d2d884a0c8a695c87d0fce2262694c1c70eb92f3e429885092e300144b889199462246248dc91b09a22f3a5d6cbad0055349e04483249a4b0b141914d239106204466d4d2187b211ea68fc367058e0f6417a4d1d8316346e3f28c20926f1e8c3bb4917926e007a48ac9171229346622884a89a2f0fac478889a903b017c17b4231805620744a589e5141d08be11782310c7a18ec06180c70a7714fc29d8ba29a2b310c39849cd945e273220dc4b90ad613d220cc41b00421062689c5c90cb534460ee8228989b10446264d0f8aea15c43a44d0d86fe0d0a684cd090d2a20044554d0998d23422685c15b0d2e1be2684c8ab115a1a5c6264d0797f6155a682c8d711b6115460a4d038aee13ba680c57709e933de67b8b3899fb33e4400880319f933fe38a874c99fb2f1c0138cfb882222ba67cc8ab115a103c5e34cf795fa1e545424cf599ea2be43ca8a8099eb1e1c3c48a76978f1a345e34cf388a2236a678c39702ba02f2677c40d062133b6284877699d7212c2f74ce99456219265dc073017126764ce8cbb10c9339e4428cca99cb09dc0134ce383a6089a670c69119bf13ac2f94cdd84ea009a66dc42d1179336638081bd0ef1335e1ca887299ab06f41a34cd3912e334661f8a3294831d2445185e8925f24bc5208c90999f1abc6654ccd948627aa665c42d117d275e51489d693a7290c4e94cc984ea0c4a4dbc9f513d511060158441129228344db4cc78b4a15f2662c4131159330e27d875899831c5c4284cbf87b60ec265ec5e7062932ee4968a2c929b0b641fb830e924b00ac492894c9973215c4394cb787c20ec265ac84d0fb932ce06f86609963206445d4caf858a0be2656c37d10e932ae20188b09953037c1ea4ca787fa22ba652c40d115d25f6496897c994730fc4f54ca19936226a64fc40d061d3276275874898ab216c2288c5499372e1c4cc4c998e061d6264bc7030eb931d62228c74992b07743bc4c9385be116c1e74c918d5e22fa647c82b11ad3236150803299170df44394c89932e26f24d8c9b107e9321e1c78872932f28dc4cb49ed946e27b2642c4b70bd11d86408876099071a3c513c4e70bd126ee4cf8a43137524a64948a2692b328bc4ac4c818f5631122c5c8bf0b1622f263fc02b019625144adca3112b531f616f83fd079d31ee2aa865e98f3310445f4c7788060f3a63ac2df068931ce276802698e3215c16b837d068925ee1ed889a925724ac4bd4c6f908626545218a1498db154c3304c6b89c217a2634c803004d319e3d0839910e1319644d8c63944a318651b8a3498bf24244374c5d987e265262dcb9b132931662258b9498af1ab445f4c5585ae0ddc1a24c518b923142629c5550cc1314633e865a989f24b44ce4c4d881e009a625ca25146e265c17c4c4985ae0de41a34c47920a21ca4e7ca37139d31161c98874988727c44cd4c41944630fe5218a40987b27d45114c3b8cce226a4b9ca2112e530e61c18870986f0ebc4d4c92f135130d647d88aa98670e0c4394c318fee22b24e5ca21139530be385884297df2fbc4cb4c2d85ae215c1be8346985723ec20688ac9853257c4c2ca0d1309309e16383e105e93096471886493eb290c4fa4c238aee009a610c7030e61307e42988fd10e5307603685ec983710240134bfb8ada2fea60cc2c51482291c4978929132a26ec4d182f708f602841914c178e9a1d2c2bc84ee982b16746024c13905a16740194c11848e1f8a607c1d70f421df2606c85510a1302e47188bc98131c143f387be980f28cc500ca4314013016152803298070fac4738898980315bc136802697ff09041ea4bfd8ade197a4bbc1ff13ea290c4bb4bfb8ade22aa5fcc84f0782196a5fbc45f17eb11740194bf38e3621425f8c9ed17df28dc5124bed811a022c5f34beb934a2fa650989fa97cf07240e58b8b971600125f2c18b0e9d2f8e026885097c30f3c09c865a97bf037c32d4bdd88920f3a4f8c92b13e12f6e044832297b3071c1904bd78af61f6a5eac6cd17a71b2c0194927924e265c17b4bd190b21c744284bcf923200125d0c00503322e825e6c65f179717445e4c5cf00192f1e3458026978b101c5cc4bc3880e2f062028026977f0b945dec2e700192eee3ee87e304f22ee62b78026976f0a840c44bb590a623dc46d4bb38a9a009a5d8c829175f209c0194bad928a2eae00f891b1271245648a800497531c8c2aa87e0974f1c8c5d2c72500192e8e0028ba1803e24545178936973f0c845ceca231737290c4cf4b998ffe1ff40134b978aa61b2c32c4b9585b20fdc1e74b7f909a21245bf4b93886e22f25c8c3eb11312e3e2828b8d8a9e13225c5c02b123228c44a24b89928a00aa5c3c92914712e1625e84b90fb52e0e1c280bc9703075c3be4b7f83ba1df25bec1a106252dee03985ee96db2db45b54b7586ce2aaa5b6cb6d16ea06bc5bccaab16ef0dc45384b7596da0d7c1ad81af14e92dce5b085e909d62dc6309861715e92dbe30b8aac96db0d341878b6b96d22aac1b38a8c96d30d541ad8a9096cf2d4c59c878516852d963098b2696c32d845b1c60d0c262c1a5b0cb110c122cba5afc0fd004d) (ReplayFast.packedGroup 6 0x248249eca0d1279248e5068922923f283448f498f941a263a48eca21123925ae510896a92a728844a94935944224d24eeca31140d2606518898092ff28bc4bf496f945e25ba4a5ca291295276e51b8e1293b328dc4ee49ab946e26aa4a4ca431291270e52189da824b270c09249af938626ba020c9e90081264e4f489e092c327a44ec4843943e210a4a7ca1d1085252e50c88429293285442149419436210a16ac99305a904964b081248083253c020402b929600aa49ec9490055007e4a0801e927724ec00f4923927a007a002c923000924864908004923f247c002491d923a0012753c7830f1a2a140d7878b15fa13ac3a6884b0e321c6c006806d0be2213418a810d0ea209e4752c57b004d30463928c10845f222c1174c1986a630624dbc703136d35ce0288d729b3f17446cf4b7390c22dca710c7031c41348e4758d228ec31c2c3b04ea3873a398a233c79b08cd38be1708e2e9cb70e7472d4e9990ba3a6271bc85d1c6d38761c08e1c98ef0b6463b4d5b90ba356a666c7891999342e4838d0a9727221c5c94c0f8e42303a601c87b1805302e43d8c0a981321f46044e5f84d2397a732c9051cc93a861c7894c9c8f0e2c7234da190b636826ffc56b1bfd3a7e3d388749d3b06840d5824a9d37099c15e4e9985be38da74bc14706ca11ea74ac02508413a4e2a986589d23154c3f04c2f82ba1bfa50bca37142e30ba747c5530e3a208c3ed4e8d8aa61682509c35317b528165098a049d17004c05f4c6790aa319a744c7d10cbd3a1e17a899994522662501ca3714053a1607d84a49cef214c46c49458c5e2bc249cc87b1cf620540158945146224e473b87ef0fda007a51aca3514493a0e09983ce9d0308fc1e64943928600aa73fc26d0495360627d8d809cfb18a45834e7b8cea39e61f9889a9cef226444b83f307e219cc00f4e7585220a3c190405d80ba0fcc17b4e7381ee0bda49fc01f13ca24fa738c84f079d39be3f2874e9cdb199c5824e6b873221e2734c87b1131246648c8004996b32d41e649c79442271a733c2450799271651889c49ccb0ff44564e638f5621e2730c04501fa01f272fc179037139760c0817f0799396e00980bc9cb321fc33388969caf0f5c51aca37146a226272ac2690799394e37584a083930724387875a9ca316a437b4e4f902222ea726c2470799392e16c83cc9c93132c3994e47835e2532722c3d70945390e09380fb02c139060098cf09c7f1e9c43848778f5621da71ec5bf160938ee2748748900f0f541e680ff177520164028025100d35ce0298d729c731cc439b870709ad38de0ee83429c6b0b3421b83b09c672e4c45e8e31884e2aaa717c1e3069538b60118021101137462e48687115e344c234c65904f203fc5fd802688cf1c54284877c869311a4016846686830d244248340992b217464a4d958d7e22fa4fdc83b107e374445e49f98ebe27e44fd8a291426291c4d28d951179355616f8851079a0f4c22c8d549c572fbc17a4e298d361a640134e278d2a1a5c0134e25892a12141a14e238046009420b4e218f0a219461e875c9c3f0c4c187810900f1387622780950689386e56883db15cd38664798daa9c2f0d5c70ac2cd084a0c82709ca17108538460d1874a9c1f0d5c706c1c71be61d62705c48110e5382613884169c0f0b1c1628aa89c03065c7008ccc9c0b196c32e84c50ab1380e38187051681250e51789429c03310c17a4dff897215624dbc759136e1cba6fec1090bd937ee1ad83229bf3237c46b844b122537de34089578d0e2d82047c02b011e252450689569beb0b1c17a4df397d60c826f8c8f710a6235a6f7c87d0fce225a6f6c87b1a7537ae43d88969bd30c2c3a64de785ae0c424e8ca2913a137961e588509bc7208446b4de185be21426efcb870e6127be51489ee9ba337445244ddd91fe21ca6edc42d1bad37663ec86609baf0b146d5834f1ba535c638187891ae1375638588111ad1374e51c89a30645269e4e189a69ba32fa43ac4dcf910622f26e6c7d907a9372e0d782209b9301440704dc785ae21426e2c80f0fb9370e1cb84a09b8320ec45e4dbf832e0be26decc41117536ee6d488be9b730ba44284db79ac622ea6dac1d70ef136ce63188649b63108c1a14daf85b233026d6c7990ef136ae1f5889a9b5331044324da785ba21426d2c4271179174e003800b0ba5368e3828730928f251c0154da191f633ca4f3c9e913cd367e00480df1a7d301e60387c09b3b213c2aa8ba9079619826cdc3d71135366644083e1113525ee440897a9b2f116c46c4d9590760c826c9c1c70649364644d8197147e363e62782f49b1b20dc3ed4d8b85b20f3a6c4c073017d361e668889a9b0b225c6c1ccd11175360638587589aff0b1417a4d7d85be0f326bac0571ae935ee211880f11b135e603683149aef0e8403983a69aeb132c2f74d739aba2142666c1971841267e666899e9ae3065c3994d6f8faa0f526b6c7e50e5d35ae02f82f89ad3071c3ad4d678642359652389a39452268a6b1ca471ac328a44fc4d5f8e3a1f6a6aec00700121c9a6adc2d70e2a21426acc19705f9355e27c852e9917215c6454d5580a6038a6a9c6c30df535462e880e0999f23b46674d4f8d0e19626a6c80f11ad352e1c383469a930e4c4384d4797e21cc26a2c1e30f01350e34088ae9a8320244584d3f8ab2)) (q (ReplayFast.packedGroup 6 0x1dda7becb5b0c262cca7bdc4eb16053de603885f29eef172c27284c89eeb184c5904f7196a63dbe3098b2c9e871c543a44f1d9e3a2ce279cc61514c13c7636783ab1e723d0c78e8f679662184c5ac4f1d9d663ca47a882c71ece3dbc7b88b2514f62c840cb8c5d06d61e4c78e8adf144a288c79e89ed132e30fc58e873105ea22fc45d88150fd21fac1ef8f73887610e45d64f719ee2184c5434f71858e16fc4a48a2316a63c761b58f1c9edf3d9c7948f511ede184c5ad4f6f8e0a3dbc5438a831e7a3cd453a8f1d084e24bc5114f6f98ba3dbc3098aea9edf1c143098f3d16993d9e1638f291ea22ccc53e8b17165e31742df836b15c23c7479e8a2516561c144ed4f439e523d0c58f4f6195be3d1e42b8c329e873d442df8f4716622a945448b5d0c2218541638c5d16023db47a28abf1e862d1a7a3c5bf1e8e2a643088615152629447a28a9d0e063dac5538f51151a3bf41668f3e9e8f16fc7a882c7165a184430a8f4715163d9c4ed8a45117e3bf42138f6c9e8f2d5c1638f5118ba3db477e8a4712961c0c7a38ae515b63d1642a8f449dfb3d441d588bf1dce22ec7988f611dfa20447ad8855156d3db642b887307060e2452b4f6b90ae0e244394f478e0a3d1c7ad8f649ed3031c5d14f67858e175438187070e121c145408a8310aa3cf453a842707b232445238a45149a26644d5892d07623a5c06180c7122a25444398063069a0bda7a3c8551e8d3d9679e8a649ec7254c49d4f61886e3be479e8ab89e8f3cf47014f458f3e21ba79ecf4f0d361a645cc8c4d11593ce67a384231e8a3d5479c888d1e7a2c1279ccb6108463ce47a5cf4b16113ce64298f3914f22c1c5828a95162618542df82c71be2296c4398f610736252456e8995181d3ce642985b70c1618243078af5166229f454c8a5f1be20b1c439886f1e720d341c4879f13b62acc59489a117b13d863818705161620845864f398e061c1479c4f459eaa3d145b04f5f858e276a7a2cf291ea23d1458a8b0914f22c1c5828a95117e31742df82c7148e2b744a587031616215430a88730736296a7a2cf291e893d7642a8f5b873621ca7a2cf511e9616dc3048a7d1e8a2a627a3cb611e8e3d6642988da9eaf2c4c3048b309e8f3d1c7aacacb0c122b1a79bcf3701913d1e7a88f471ea72a543048a989ea3221c4468b249e8f0b1c7948f47162a2c2453c8b07160a31742df8add0c2a296c1cd887310aa215c5858f43155d3d3e45588af1e9b10445cc4f479e8e3d2e3048b268a071c3c281408f8872023a7a3cf3d1e8e182453e4f4985c207a27a3c5b91e523d16163860f0c12297c5998c5d15c20e6c439885510ae2ca45598f438e063d067738f3f93b6291279ec609162d3cee38189da9e732ca44108b2a98bb109c6078c5d117d3cde4ad8b889e6b3cd41b8836714dd3cd653a836b15213cce799835f06d62a32799ca6f06aa29c2798cf2f1c61303e1ec8c0e9e5f221c4428ac89e5b221c7184f299e523cae35786b7162d3ca659986ab16493c9e16683209e4b08e43ef4f23965e199c5904f218b22166c2994f1f848e201a78ec86516ca1e4c78dc61314f93c665688ae7084a0ec278bc07508160c4277ecefd14d93c5678a8a7106ea294a78ac36106be293a789c8470bce12e432f4f1195721f9c55a400f86ea003c1034f0f825a0582786c4ed0e9d3c2e14f82a303113c260f087809e0f00c42cb8f058fc628a41244f03910221f45684f018b36165c2644eff826e026a77eca551dce294a77dc59b0a253bb643f887d163934de3858d369c6338c47764ef9884e10dc5554e31917e3b9c7184ef39de62d443f38b3e9def3b9c55d4ef582660382779cb511dd62cfa778ce031ddf1f9c3974eed9586332c5544eeb8e0a1cba774cb4b0fce2ce2764c7171c263b22773c437117d3b962cf88371dc700b436a46d38e4a0b6c42846cf8da600bc3674ee1910221ec56c4edf8b963b7639188509db704dc04b4ed99db23b6c314862f14bd3b6e57a862d14b13b665978a690c562bfa76bc4e70a5d3b5626e852e9d6b3af475a4ed3826e0272768c71f0eed3b3e16d885102fa0c3a766c311062e0b6c0da4ecb9d9629c41ac8a4e9d970dbc1ab8a529d93172438b84e50aaa17c43ed8a290cbe1fe45af4ec7956a3a6c5464ec594ba02245584ebd8c26186c52f4a1b9d76286c75e88969d873b0435185e89d8317bc08585e89d7f0b742e688509c271a147094ebd91320f8454c8667152d3aee43f888115913ae615d827304ce1f7275bc4b909c23ab2700c00705ba380275acb2f0c2a29a2759ca990c262a8a758c02301c13abe38181c70c0b276c3ae860506493ab63ed8a2910193aae55e800d02fe0d0a510c17914413aa6528838915193a6e0cb8c269c5f1f6c514880d0af215ec2f94e138c8e1a2451480269c0301b46f6c313062209d40da4d098b9215542a6864709e217a250dca1b159221fc44b4c7d8f3e21d2607c2c706c6065c17a4a43884a0d5c23c4a378e2e17242728a318aaa1322517c7a510e928a63ed826d0fc5288613481b2943f0b342128357038e0c844dd8478943b2e1438b84ed0aae1f6a50dcacb0cce2b2250cc195184128563c48e00941b241c6844a0791ca37b24f4c85d1c5d27962228c7c93c3215460749b985263a6a00fc9b9003d00164dc800480572794015492193ca) (ReplayFast.packedGroup 6 0xa411a46b39fa20b1c1f086b30d6240a451c8a33133226a461f82f707620ebc45e803718fd40ae16383e107563b84587902b069a0d441b5836306d21abc45f8a47148a26644d583b1075e318411680c10b920b1c1f083ab1dc2366473d88990cc619cc12c902d10e63db42f685e9108a212442a8f1314a640be02b80671a26197c17d800d0b2e062c36a8189005a07b2816c5c91276254c3088aff20322cec0cb82fb006e018a815cb0f0b9224bc7e4c2c707c2366433190291f9222fa7e8c2c707c23f42814c6db1b313f4673d8a39146626644d48fd0a04f39ec64d805ca04b1ac435982c707c2406c51c8a33133226a461f82f707620ebc45e805918fd406e35886b3058e0f846cc88990ce630dc5d5893f1712282480d88bd148e29144cc89ab20260ec280dc2c707c2205c14583af0fea26b44cc8e9a986f0b1c61b4f639ec6018a0fec437084e07f45388a750c263f367a38a8683fb109c21b8ff307563aa477081fd06d2406c7e65023970e22627e6cea907563b847f98fcd03f9408638b874ea03b064c17d41fda03a07f280fc857145d407630a8437084e406e7b68aba92731eec11a41fd87c20b1c0fe8a3913320bdc02b8e9b0c2624e24c5c4eb0ea124e65888b3b0b9217bc275861115fd07f616383e11b32198c0fe899905ee015c3098b11126717242f641fd83fa081e04f8eb483fb291c503880f0d5e3664339866307c2226473d8427087210dc21d893916c2184c30885c9157a2d3457f90191676065c74d87f313362eac495893313162e2400882b11962081c0fe8b450f0606f442e871d0ef1406627585e8a02f37d47a9818d1745405627285e8a0270b1c7a982f7124600dc4af80ca9fe73fcc3048b329fe73aa41d58ee11fe6404c5964c379ea6096461b8994a02719c46cc892f925e28ca807c2c71fae0bdc02d80ca9fe710dc2138ff30c12403c559501197d22502807cf4715c140367b68a529f831a1c45588af0b923f04234500b90aa1e02804c8af115a200c5e350078e121c1c48c4ea99d522cb22dec7150e2e2ca44088b2a8b7716ec2de8918a00b1c5c3a5500382fe0922047c43b011d3aa63048ea8a0033f9c5cc8cf89fc30f647f04fff95de10945604ffd929227ac3984ffb85c23fe6171800c9fef030432d4ff5850a0a3c0ff4ff38baa2d827f8cfe504691b7636e847a9fdf134c39b4fed8d5e3fb2614c0cb185208d27f6c8bf084e2ba27f5c39b0706294a7f4c7a510dd3f9e3468cfa930b25744af8985046a24747f2c5bb1fc71c444a54fe180be3a5c64482f69fbf2e647eec725047a1f727edc3d9028211ea4c7c0370196257c4c782ae9fb332e45384fd7858e0f7c7eac06105ed3f4e09684a69fa30bdc07583b09f9f1c5c3fd874e9f9b0dac5a9499d832e1e4c4ce8df49f97065c39b4fc99f92291a7e0c411189a2fec2bc865f1f8217c27e4c9991f8b0bdc02b85ec9d533aa47e28b549f1b29344968a451356291c4cc82c7084e0f647c64fc59f8a2c3a63fc28b18fd11a645788ab08d2196a7e3cb9911593f161d58dd09f87165c6ff4dd18d0e22bc45582790b9237447df8109004e2fec32f8fc1808a3bd27dfc5c90d0e17b27dec36b1ea70b1c7a945db85f220f42ed873289b30b8c42844b1896213627ddcc5b181d3bf643788731eda3eec1cd8a6114a61e6477e8a629f773ee477e8aaa9f732b8c3cc8ae49f6f1e0c4374fb580be293a7d9cfab13b6171e2e3891c9b77109c1b88dba9ec33d845584fb1832e3eb27d7c79715ed3eb64f689970e6635d417c4fab8e223ea62e289da9f4f0f6417b4dbd9b7a21927d2c80311593e8e68f81f908f13e863a6874904ee06ca7a9c3dd03260bd2683c7f71a0e3c7671488aa9a0f200c38b88ad04ea09ac3a787dd0fc213942cc8d06939b273448b4ea99e3a3aa47ab8b611ea63e7e599860916293d4e7ce8f531f3e3ca47a882c71f363d147d085b70c122cac7c48b289f432c145858b0d0b7e3e22699c34d058e0eac1c4839b15622b7c7988ef907b2291c5268999134624b46998df49f3f1c5c3fb88ab115a1d242bb810d0d3d3e763d28f9b9f362c1c3058af49f3718243088af09f3313ec57e4f918f322d0a754cf1d1e523d447b88ea916622a945448b5d0c222c043d28f451f222d1c77e8abe9f2f324474b8f65925a293277ecee7086e0d440e38f969d533aa459986111eca2c0a754cf291ea20eac77e8a6f1532184430a8a9314a21e947a28879153a0d341cd83891d52071c7188ef91f2f35947934efd9dfa2cb27cac7991f0321544374efd9e52184430a8efd15e63d9627587a510de2114423874d0e923b044008ce49dfb0b1c2ea8f510b7e3d9477e842707b232445238a45149a26644d1894b135624b41d783b102ea030c0638f811f2a21e41a6847905ee09fc12a806312aa261438582349f2b1e9457e4f8187b20b1c7c0887910de0d3442a885708f237d45408ab703e60c8277ec2c71eda3bf452389a314ea2b6c77c8aab1e8a0d4419081c715c93d967b28f891f0221e4437839b10aa298a7c0c7990f4a2be27b2cf811eca1e947c9c39b10f13e4642b886e9f1f0d445ec4c3990ae30e27c6c2f707623a5c23d80e9006e044c065806312a625727c5c43706453e26385881113b63e1e52288ba9f0b25440314f838b3a14327c0cf3d15f53dfe38a879910aa))) (q (q (ReplayFast.packedGroup 6 0x71c4328b9d1e4d14f65cc88b0876f0b1c1db4503858e0bdc1d883af00b6047463f43df8fee22c21dbc3df1ce5021e2b38baa81070b1c7f0403b845a1f7201cc3ab1d523b8401c8aa714de2a6401d8a970cce3acc0418a47148a268c65c408395322a5c3568a1a807700e475483ab1dc22a9c54c8a6f0c62140c52e8a47148a29344d18d6118c226ac5018cb90ce619d43198a8d059a10dc7368bab122e25644bf8cbf06ba0c8c7938087010600ec0df81c307620edc48a8b89112a08d438888150a7a1efa65fc2cd086e32fc736c3e3113209641d74cbf94a210dc16686750ce62eac48b895912fe32fc439887910aa1e0c54e81c7065234dc046803b076e17fc736881b0ebd32fe166834d07360c8c548803b197d39b65c4823510320722319c92d10ae3dac528863310e534ce21d8439171118ce1a683830c662a4265ccc6112f618545488a511ed63d6c1cd8a8d10aa21e41668437153a071c19486110bf22a4c4ed87a50e062a6a52ec0391d520eac7708aa70a062a643578a1b9dce22fc546842710ae30cc5484a198fe628624e5c2cd1f1518ce213808e8a0700e47594119875e0ecc16980ca811f0f6c0a3847a80732d5c08c83ab1d523b8401c834d011e29f453d8d71086e29c478d8cb9150d023e01c81191d520d441b58369011e18cc1d58ee11ae2140c590492f99a23662047c03906d20dac1a8808f0c672acc5978f6b14bd023e01c836906c60d441a68119058e0eac7548ee1011e140c3338d9914723db443988790b7e184442a894b155a2adc3d287031569140e5588f6b14b9023e01c835106d60da475481190d5e10e421d82c707563b845908f231b3228e451989d7138630fc45d85bf0c22252c31d863d0b0a12d40638b89128e023c48c89cb0a06181a103c6711cd900e608c8ea907563b8401c8a7d14f635c421b842714e229d478d8fcc807304641638ea907c20eac7708207162e00e44978995189e26a461f8a3f076222fc3198d98925f00e449783e107563b846fa8f531d36062c0c68b271d562c5c16383e107563b8450d8d990fca159c337893b1e5222fc2df8a47148a252c4d5870107621d2c0638799123a1c34594492f962e0b1c1f083ab1dc22cbc4ce8b2716c23aac6cc8d33132a26a44974eab946630fc79488be9a670f8416382f700ae37d40c583ab143636643f286631a6630943c185ed10961d2a699ca25144626ac497cc3f076218cc45f403987563b8421b842715662b847a383e107562cbc4ce8b2716c200e46278a3f145a286c61287e50f061e343cb8b2915ea1ef638a8c9c80730f84597899d164e2d846fa818b007228e44948c250f061e343cb8b2915ea16f62758cfe80730f846fa818d03160b1c17b8f53165e26745938b17087210ec1d58a1b1b321f942b3866f175624fc5c4898714121ae42de8039202e3eac3fa45bd944a291461288bb0f0616f43a54039935600e2103c11907563aa477082071fa235c43098b210f7a26546278c3f147e406c45f47bd9ae23f440fe82c707c20eac6fa8f53031a1ef452e9025117e291c5228c611356286c6cc8fc907620ebc2b385b5127e404c4a58987005224e23dec92f1ae23f447e4901b108e34cc4394207886e109c10387bd189e28fc6cc86671ec11ef60fe8207084e10dc16383e105ee1ef433386ad0c2a36645198c3f00ae3a6c44783ab201a3db477e8f311d8e211c7f58fd88f7b109c21b8f60840f109c21b842303fa0b1c1f0888f1eea199c6cc8a39146626644e18c3f05ee3a6c02b86131676081c5758abd0d5a22ec4078a6907023f6442585b5108e213c2e685cb0c76252c75585370f7a1f8c5a64fd98bda17bc2bb84eb0d460064789c107017d35c633386ad1b32278e66888be83fb1824587411983fa2a2c08c835106d60da45608b5b1ed629b208ccff303fa2c542e48a8b166618c41638ea907c20eac77089e31fa23c4c5ad8fd91336265462789f1173626a451f83b1075e366444c82590ce6248c4af803b06462b047b58d708077046401d80ca9fb32c547898b5b07563b847e882c707c20bdc74d8b3f205228e451989a313520ec47ec803714da018c7b58951158225641918119019540a61f082c71b270bdc02b8d990cc617b24f1cff303fa2c542e48a8b16660b1c75483e11e262d6c4f18a391332268c17b8e9b00ae2cfc6c98a6d1fb3015c58a85ef09d640a26c9ca8b0bde3dac2758ac1003210945778f5b0736215405d8b490102364a4f1cb15151617247898b5b07c236644f1899b13e2198c7ec8b149ae329b43318d71205318ac5814fd99ae218445814d718bd2132c80c8f45167e35c45a44f7b8e061e2439949e38cc6278a789cb15058e0f844ce8b3f1e2628e44cc82f700ae18a47bd85ee9e270f844ce8b3f162a3664331862920322c0a4f1c2c71f8900e601b8039076a276c144893883fb07f459646b3858e0f846cc88990ace30dc33d80ed01ee0ec417b8999135919ee33d892313c507f67f98631058e3aa41f083ab1dc207f48158a790d660d3435788bf148e29144cc8c61135636641d883af0cc603041168613150e3c4c52783531fb13c4e2e488730bda17a4422884910aa215c789902e8d670b1c1f08fd10d6622fc5238a45133231844d58df505ee36641d883af04ae05b401b8673127624fc491896b130e257c0ce80cb1a56) (ReplayFast.packedGroup 6 0x21545a188111fd63cfc45e4c5d9212221c16383ab10e60e6c5338c5d132a3fac4a44c5d858e0be46fa805f07ae40cc5874c338f7a00746198c5d16a940ae34b88ae9def1be437f85910b5931764818887058e0eac574842707b20d8c62e88bf1672291c5268999134635844968df505ee11e40fc81f31e4e2aec42b8f6b10de299c3cc805f16862c3c69b8dd11a0e2d2a619c7bd1866007267dca0d0d2e33ea619cb55121240d45a58887058e0eac7f5902b16721c147c489db1686291442a8c331ded40ae1d589091fd6221c8158b4b1f123e545a147bd8f7a2a1281acf4f0d2e40d23dec7bd127940b64f88940a027065c1014f6195f6188c5864c69900231a2685c6a91a16283249ecafd0c2e2d4a3dec01d0f7a404c5a9901b110e2ba42138dbb117e291c52689991ec11ef649e902d0f7940d67a78fc7081e389a819c691115d40c64a1902f92620042816cb5316aa0eac35b8b1f1f8240a23dec93d0f7a0072815cc3108222832812c4eb20321c543cd8cff1f42211c0bb87788f7b221c5a98b5506d6409445f8a47125221943c1878d0f262d0c59c861b14ce1ef4814c60d161d1ef634884eb0f7a409e2f98801100601c40135025884610dc55d861b14ce05741c084a5081e313471385a90dfd407e3138b0e9fdb05542534feb8b6e16fc5878fc1163d24f600e8fed1fd6407c80d8887058e2d4c5748afd084e0f643cb8865144a288c4cb89ab187e3d4c68f82f707620ebc2c588bd031a047401b80eb051600ac49e8b891232261c4af82351f56032a80fc88716a62ba457e87971b7540762a685ac9fdb00747f68feb2025406e1b5836315d5404e5a9836b15d20f644ce8b39201f1adc3068b1f200e2c3a7b0c92d1ec1401e33e85c920313fb64438fed117e291c5268999125224b45aa890716a60dac432836b1ec32d4c7b08ae89fdb109c5748feb920e2d5252ec2e114b9007600e8aa09fb3071c7934d938e1e07043ad4d71897233ae2b584f0947b286c2f849e78f361ef24e2cbab02820aac5c449678f4a13ac675874c803b00745ab49398e2a1eca36fc2830409175e2e48687203108be4b3814a803b0074596417582ea24e20fac99905ed00e663089a0803b2a141178f71007207d400e86af110e22fc5228c611b2516ee3a5874f0f4a13ba2c0cc9b1b310076447801d121d12c61b4881c803b1abc00e414999360bda00ec4371fb23fac6c98a3d13ce221c5198c3f11760b1c1f08a39133210dc6b88b0f0292007403082fb031a065c30e84b11fda34ca258c9d1138a16ec4a584b10bbd052644388bb058e0f844cc8427086e10ec30e900f032e0bec02d85d71296401c4b28d330292160436f500f95762ce480f8afc9fdb206459c8afd1fda28ba7ecc3e1058e0da46c98a3913320bdc02f8b0e9b2736646b8c671161d07d6117888f007207d44874c578b923ca221cc4eb0bdd07d635781f483f7275c30341f59ee208bc0fa81fb14ce2c7c1cd86671b3228cc61f843883f7221c1638369204e2c7c3338d711b3210dc5198abb187e315a0facf71045e0f8444385c91b26403c5238a45133235846308d991cf622643318673058e299c1cd85ed00ae3f6417b82fb127e0d440fd81f5032e282455d8b390fea215c69b8f9110e9403e4438ee71fd610e27f6c85510ae2ada21cc43918fb184457e4439910e3b9c55d885710ea1e0c45f843908761754163851518fa28bc5a18b391962065c3818d33128627147f68a3913de252c66687330b823fce3f884d69fdb0f846cc8e7b113219cc3f989169b27172411783e1058e0da47f68a47148a26646308d929fdb3dc411788871dce22fc1638369204e2aec62bc8570706315c7edc62b15f9315e63e8a2f07c2221c1638b43167232c450a8d33130b1fc43f98baa81070d940414951817602f40818162845f2a147b8803912a208bc3048b12845f24144c28887058e2c3c58f8ae918ae1ab42dc8665084e0f645228c5d13b626ac4ec8b390e020ebc117863b045a2d2c29b87f70fc126163188fed148e291452689ab125a266444382c7161e2ba421383d906c63f6c23c82f71bea0ec41d78f53055600dc0c68985201d3fb64438fec9e630b8400649519e6225445aa4fcd90aa31f24a8c5d51ee200e44828ff31f9a291c5228a4d133224b44d58887058e2c7c574842707b20d8c23d847905ee37d41d883af1ea605141558037031a018c4a8897f122a3eac11a4fcd80723f347b84c57910e2c7c62b8ae8a01b109c45f4ff380723dc44828fcd149a24b47ba8ae89fbf163c2d74fcd9f9a221c45f86ad163d3cc67988b549f1b0c8c55f4f319f1a18c47b885d5110e00e44828fdf1e6222f27efc0391ee2241431885d5110e0eac4078f310b921a1c45f86a90cb2344c2f685e90ad612e450d807100ce2d7c070802f001a3f7c6ff4f319e622ba27f0cef50cbd3f6616383dd20393e3601c8f8d1ee13f461eb82f69f9b109c7e4c90515d13e362138f8c9f4716542ac4f8d95d224145aa4c7f98fe19627c5c74f14421f8226cc5d109b13aa63348ea89eeb109c7b6c3d91d2d3d861ec8fa29e63221c1b18f8c9e370b8477ec72510a13aae50d85ec97e70b845f94ea9818618f265fc61316a532e64ec864298ff04cc32f4967927a259a5cec1e50f0129760ef8342943703f402280768e2303f42f846338f1a)) (q (ReplayFast.packedGroup 6 0x3fd43ad5035920e40d28acc37f088a3a628abc19105920be28aac45122a70dfc1a045818b02309a865c71d104a432a8a8c82111b1453e0978096a29b240c43743e787ce066417e514b8cc636aa8a4c3d9058e28528a3c6bb117d451635e8cb0a237446c0f45143920e350a88dc2a32235450648584a4a27f20446e744cd899a1c1c3994cd58102335289ec8850d6e22fa82bc7a120ad44ee32c91398b3e1f6a08bc8270d96237a08ac115022e22fa89bc297057944d615081e8a2671c043ad83cd1cae27da898c2a303d144be4408898a25b21f444d512b82aa1bda140c28d050144a60b9816b05e90a061408478806b00d45d1512788060c52892c089064d448e43e8a16a24319ac43f889a84b70f9c17a825b08f1447e12283d4a23b161c3ac511b85361f7288cc2a508d9445e122845d07a9445633186f8a2270fac21682c5069e291c52691119332268c49682f5064207cc886510f91ce21ec33586b713c6431a886c3eb11ce11e2885c24b07a54426162834f085602341914fd587d23f52690c34f084a3482883c0bb017e4416094809ca2071e8443a510190e621bc3d3839ea10b071c84250ff908a21ba87ec149113143ee0f38780a1f316543c0443f8b0a190a090c43f0646048445f50f78fe23f2c2b18896a1eb00dc06450f38536092a878c5c90be143be3568885117e18f421180c1079d43b6189848189020c52875c4af0a8143a624486f8a1cf0e6c60f50e5908e235a871c6cd0cb143861cd80b4a1bf0fdc1e650dd85320aea078c47d01e211e286dc8f911ad436640788c0a1af2124225890121ab1b0c46d50d3920e22ba868c1d9089a0d02867c19907ce0bd2866c43d1cea22f2865c2450fb9432621683209b4b221c6d250c790f636aa6a3c793032e351c43250c5827204cc1e850c38e0e1c2448a50c1873a21ca85fc909190d42f605f80bb217704a40b150b98a623f7c29a50b78ef21e0485ac79f0a1942ce22590b191fe236a857c06109aa13445d150ad929228ca855c84f02c6049c853865aa153165c32f50a7825a058a852c84910e5428e47686af1e59368e0cc8da2a1431fec3fc8026a13f022c48e509d872a426e0398310a13313042c78512971713fc2808b8aa12f104c20a8026984722b44558413082a308a84ac8ad11561d2c0868cdca12310142039090a127269c42150919c52009c2bc88aaa11f374434388af115610142038579004d423606b865ea117186453650898c1e29b2843c4b70a2542164fb875aa10709b41e94927924e2682840c849079e0f541358420a0ff0f3c13583d4a0fb049c37b4287850e05c4119507b9b160f4c14e8e7ea0f306bc3a5507787d60d8c0cb9072a0eb1c044258fe30e5d374e21682c51ba6300a839c9ef133241c6398906f907e0bd2836c5c91a1619f450d865b1a12197a62ec691115622bc13c8c5d004e15d437a86ff092641ae096815e98bb04140848c5ca0d30df442b8c2d0686010c22c8096a0cf116c1e6502da05a1cba832c7090592252a5d0c1911741418e2318096a0c30fc43f98898a0bf1c2416489daa0bb0df41a1505b871a253282cc58702462e2282bc1dd070e089a82ac05905960bda829c5ed0bde043463950519e2e306a827c0130a6141363a187450af93c164268f04a0971e4c432504989d640642f98847109e02c40528344a02f21744284ff18c322bfa7f2cf7b1fc7132c2f44fb398863dea7a9ca2510c930de1458a8497df2fbc17b499d82da095c11a47bd82de0672145c7bd003a0a2c4ce4a0981da19ea3dcc9090de918e64848f5a85173ecc825863920920f8444382c70f7228e45198999135230fc61382f71ea60ebc1d888bd0b16063402d811d0516251c015891d130e3fc23dcc3e1110e0b1c6cc88990cee19e461b893f175628243dc87f51d3626544d48c3f075e0ec445e858b023a0a2c5c447b9910e0b1c3dc89991fca0bdc02d90168f73221c4d68a470f7118e682486388d6724247b54639961e0f8444382c70db21acc51c8a33133226a461f8c2705ee3d4c1d783b1117a162c0c68057006e04741458947005624746858987163e08d431c8fe28d67221c35b86b29f670f8444382c70db2412c45f8a47148a31844d58d99113239b41d783b11f6641261b1835120913ece0768567127e282449d899907c20b1c74d8c2705ee1fd40c680370f7624747d98fe50cf5412e21b842720932aec823cae9204b24247a3500f84e20aea4cec7bd003a267481247b9875e1ee445e499d96a60dac1f0899d1672411c6278a2d184a1e5c8078afca08f40a41b582c707c20bdc02b8d0b207541163178afca04b40943de50439466270c31d50419b3240fe4d78a3ea04b2d4c814836b07c2267459c903f06d6221c4ca8c4f187e28fc51688bb1b32309440786630f2e1e3457e9025168540fe1b583e1133a2ce41638c2705ee062c02b861715fa13ac2f985ef0cc6212c6cc874d14721e0c4948c248f7b1ef4542503d8e0a252a81cc15d0df120761b2881c98bb240c34885f30bda1bfc37c88470b2215c443785250b5930ce2db8a788f7b1ef400e8c3318ba2d5448186a9075640e481dc6b7163d40e634086f9115622bc082903784f2105a62ecc5d16a93fae28d84b709e1342e2e4867d0bd9317648490351696221c16383ab1e8e2aec21b83511a162ce40cb870518ba) (q (ReplayFast.packedGroup 6 0x1b0401952cfa3fa4b36668900ca59730fc4e188bf117618ec148858504614b261c183429ddf1c1477752c789f61e1c4db52c5951e0b3454652c38ada1562696c34f1a594b068568896a57f2b340cb8a729d8f3b1c53852bd826a119295dc6610cb2040407052b980421a9a95bc04b01c14ad65488a8d14a22a3c959c359084a023a958c78715f94abe3818759255b1e245424207840e2c1c3358b16a55709041e652a9a54e198432c81010ae61a9a953c58d0ad216ba952c41b0cc2196408085770d4d4a8e0ec8342a5430424210529f870e0f540bf81e8a53b118494c529b904e235a94cc82911b14a5e1528832924f249c5ed529598de303a949c513252314c4299857109e94a3e3f287db1dd14a3609a8c14a3f323f446b51c3802608aa851c2a300653abe3c48eae986f0bac61b428b83e20a2a778c4712145368e45a91c28a871c8c2a1483186b247e2417c7b71de11dfe3f58da28ef71dfc3bd46a1905e00c4418469d8d3a008c3504c3783e230da145c8b50515470e1758c369cdb22047364f8991063e222a1c5432385374e1a78dd2a0d30b7c8344d4786d6351a047c8f3011d3ade25e8eb69e5b0eac7964e33910e38ca806c887201945261b191489eeb23b47ba4ea9911a3aa27d5c8891f553c1e2cf8f06801f1e5c0074d3d8e1634f2932c88124c928663c48a18a18f239c8634f098e423c22773c8871dcd38d64438e34a36b1c948da515f9042457a868c37f21a1419e16f9066a3b3214c5ab417584b205d27bbc7191eed400e14d90028e7f1cfc8ec516982f245a2945c5310b1e14d2676cced0065453e025914ea513019c02a528785be216c428528590ae4a0e1c48a2ea503001c0d48e1ea4ff0fac6bfc34f1afd49f61728850a4f72414455527990b60b7c22d8342a4ef001c03b527585ae387c8f98007237149ce4728deaa4e322041f090fca4df017c1a982f6a4db23cc26a46b18d6232c2935c07324d30e441894b818a1a2e02933c6630bd149961f08898a4c70e2c187526190b2214292fc26104ba07fa92ec2df1981496e0c081e6a4b31e6442a8874a4af214c47f8f5a98870d440cb8fcb188637d292ac1790369494e12387dca4a301cc18a4ce993e233a2927c1d5068549361c880731d1541c64f6899720e1492e4298eb4855f11ec23f8283055d492622588d8a48f23ec652524589ba17a2921c2c5064905ae384816b0e6125c64b881cca483206c605828d245548fe4f6872ea47b17cc2f685cb09e1284e1628a12a4773d6c6438076a473002403b52379b0e22f291ac99705f948ce12f826508fd48c612e82aea45f215c656522d8f0632b2915c7030eb548a60dd8188a44f0e2404b522585ae4172911c7e70e0a34ac39883d703160c3a910c177036937061b8904a93ff0d5c21687030f12071c3ad89ff17d2269c5248dc12191339e47686ad19cd487e0f78220a43b03cc23d521b87d6486616282f6a42f03dc33d4eb789ca3ada90ac8370fb9484e1f792118cf2226a907c0bf017a010c03e520d871221d27a4c3451e920d02679c85b19e5482e236817f07a948262e78850a40f0d6402f83eb058a249c8fc520580be0bf2901c37f1c6d2f7e2e88bdea40306a418a51ff9036302a8fec88107b622628fdc079062947e62168bdaa3ef155432c51f5897621428f9c3130086387a8f8c4c30a2547be12f8478a3db23e445751eb869608441a251e981be0f4a8f3c7e70e6147961f582f6a3c72fa45248a06a3c312f427a51df81be197a8eecd631179476e25e84f0a3b312f48ba51d793b647564d08bdaa3a716fc79f913ca3a339740f34be3809e2f8a48fc5c910a10b5648f82d4a39f0e5c05e51cd8b9640528e5c0bf017a010c04e477f908a1dfa8e4c0730bd9471e0eb8224a38b14cc8438534a3871fe427191c18fb616742644d1585b20b5c55583db15511e563ca81971a2a303a8dfc38710e146f62018e4aa2a321648a84d29907234a2675cb8519d546ee5548ad91baa2b428dcc347226a0d128dbc00900f146d612387e0a3570c4c1878109235546ce16c91b1861e46be1ff8401004d46b616d871b06260c3c3a5874d021215e48d5c279004d2ede39287cb04ee2edc40351a9908a1f728d3c7a11889469642483cf07aa0434135802694970e4c1ca80149327264c52551a38e361d3a2e3c57b021a009a2e2c5c50b8d468616c909aa33f03ec0714f37880a22b208dc6430c76046c0768f36a33b2e6420a88aea33717c43a38314a33327bc4cc906f0e65465e0ed8778a32b115446d46dd8e321c6c00646db8dba1b6c44d46dd947e24b436e5193917a162c08a8285171146468c78aed11d62d728c7c8e311e22bba8c6c85d0ef21ddc28381e30019462e00f8a0b0fe94626396906ea30f01b403a80e2a15317248548d12a30b013c76d5183858a0d3c1905181909e211c1a18347026a025a84cc535213214c28bfc04900f545f60848076a2f7236c76d834aa2f30c8419181c70112298a8bbc10d02020f428bac57909e145ce44286b7117545c62b58556a2df09c415e516d81fe03828b5c70b129545a61348248a2cf09a418a51658206129a0b0c10702c1458e08080e29c570d541628e2b10c9372e1c58dcaa2c31c7442e8780a2bf1c7442c8780a2bb0c4418a839303692e8647c88aa89ab0fac45044d189aa13445d0515b838a) (ReplayFast.packedGroup 6 0x4994a16d03f076150ae61a88af082231a2a14c0170441509e4c882aea84b118c01954238bde3b0403b542183b20d025bfc7a30a0e2dfaa0cc3852831507e37185e8a83b1b1c86d536b90564daaa0dc59b11bd506623180950681505e313862314b150561f5847aa8270dfc5d95411888a0f3aa07c5ad0dfd480e8ad9202980b167c09c8c04a81b113c2268032a81720944118032a81325ac49d54078aaa4c92a02c2d706f238daa01c10502bd500616b837917654ffe48988daa757198c7fb408f87b6023c9d589bca7fb4bfc37e53fb8452089c13782bca7f3209c46f53f785ae0de495153f5804e13b42f453f38e3e00329f8cc611cb14fbe13782baa7db4cd42f653eb83520c4a9f4c1e508c20d0a9f3c82b105a00ca9f2c313062237b48268754a7c7244c46b53e1836246ac3a753df803202ea9eec45b11bd4c36362930ca7b7057405c53d9830205ec11253d785ba4f5616d800ca7a715ec48293d3094e128c083839b004e09b41e883cd1c86049c173868101c54f4e2bd8273004e4f468bb829305754f3e1cc84a3094a0ae40838026983701bc1884bb383ba21741a34969806200bc01380e30aa60afc402827a8eab102c60d425f84be196a140c5c91a26097e32c80d7176507ce16283eb069e26fc4cc82f700ae26f4630892d1b56198c42185b50bb217b458441cf87d60a0423c82f504b607cc0e78969033900d6473887b085a1d543868034810f0fac473887b137e28e4523910d08f6300c6d5825f232603cc04353cd87d626fc51c847b1b5604f488a53cb880a213c456826d22c6014c1e953c990961f8c5149002991311e464482f4a78f0e241c380149d03101474051ed8d2247b29e2c7ab27870e1c43a53c186f20b5c8d553bfa77e295c1ad8a52a77f0dcc1b08aaaa0d71bfc83586f4a77b222c4448ac8a77746040ea800ca77322b44558699212d00d61f5834f058a22f45238a45149a26644d18c61125a0c841918dab1722096c17b912901ee159c01a53b784d609329dac85d08c24c0a9d9c15308c6025409d53b1881a212418788ad194a09dc2bd8808a75f068c3a64db7902236dc69b53ad920a3cf29d5cc6118754ea60d0830e98df303c3818c6e9f071de47c1877ca74f06a43a753a58bca0c529d1c0150a5d4e864948864a73f090c019539d8d222e829cdc84f034a104c18a539982fe09340188f0b272f1e043bc879b0a194e5641688d8a727078c0ea87b29e1b4e4c20984151e194e4e4278315271e178c63488b0a7230f4c09880e2a71f213c03a8314a71b0f341e9845f01c54e2e1fd83f9004d4e263cd8cec8bc3212c3a784ed0bc24e1e5e188b0a70b22bc455840718d13c36425802718d23c329c1c84b18221f745e282790ade20329c0c30f1aee0c52603c7051a561f9c603537f908e212c41588df0b361e029bec445068547be45e858b0461099613291eea6f70d5c16781bf21914de60718027026210149bbc23b07994dd61a683131e6530ee3188ebb18754dce03385eca6e34dc453f878d16694dc63c2879315014dbe59e87931511458e1e983cd0262458a5cfc78d038e2e7c432536d84ca0bd29b5c5090ef54da638187850e5d4d9e3448685004d4d9642785cb0b9a0c4c0d0800ca6c701cc08281072136213c2f651e78e0a479a9b0c27503714d7e84b88ad26bb09dc18a535b8d9a00ca9acc8d921460d2a9abce2910154d5642585790af617c29a9c1af20f21d342bc91aaa6a32d5c2168ae8a69f2acc0e38b28a69b21144239314a6971be437e85730b594d2684d831320a24d1e13a9345821a10729a1c27904ee0c5a9a0c06f071a3b3299fc71f267b1c84006533b8f3e14b2946cb990fb9354e335867114f6354c53e515b90ba0d1c3be928d0ef13a0e08092b693632d4c4778b2c92fb23c4574447382723a0a12ec351038e1e2438181970e6627ac4f989f5173625f4627922b0eba0c84192915b03fe0bd417c8589023e097423980f5128626c299cc849109a1df476893378546079a99ac68f0d26009a999c2e3000e30b41be80431bd94cc64608d6324554cbe342865ea65b10b4460532ba6562d7443f8b24a65721ec4428b22a6532d5443d8b56a64f221458f53258fc21f6c14f8248a6431f6c99087dea647211446887daa6431c9498fc29d04914c76569888d163d4c6e345868d212e3f1a8ced19d11554c660858310a32346445ac5317920a400298ac4eb20321d243a68ec10af63392881c855220537764298ddca627071c3c7875ca623165425f8556a61f002c2a8824aa61b1534013868301a2196a985c8550f421de2984c1a31e154c1e01680310a1a4c160048096a60720b446f52b7825e4ada980c18b04f54bfe081815ea5f304e497c52fd8cd637aa97dc79b0ef14be6098865aa5ef035c1e952f590222a7a979caa31d66185c0ae8a9325e3004c8e552ef82724b424b7cc3f227925a64b78968a5db118c87ac4610065066e0cd892112d919060ae86fc823b190431d811d21e94bae009852e923704d402a42d385a6246a974c39d1d154b9e3eb8660a5cb10dc1668328a5c716b437a4d8590f63612970c87b1bd6334466552df82720d1296ecda519a247f296dc1d7044d4b664ed8a4511854b5e43e8d831bdd4b5613a83cca5a71afc45f811f0c0d26de40889b6976f15542a680d701be009c5db800ca5a3))))) (q (q (q (ReplayFast.packedGroup 6 0x1ccc4178a9f032e2a0aa67cf3310c953365a68b3b1dde2d62a65c87b11062d3aa33d4cb28ce2d62a65c8e311d22cc2a64c38d213546465ad8a8b16a22d7459f8aa70fce351a8c7d18f2321530e0398eb4a97f2d3459d8b4516b244fc651882e97e32fc477954b5966e204459a54718c262cc2a33c8e5165d1236018802f061e0c5403c905b06f611b20f9c2e50062519ca3890a90b920f24a4481f30e361d143d394b510a107ce172946728e21724a4490a9077a22c406b83c903e6001c21184cb0f06530c35485970d8246d4a6485290f56139c2f68027091a05f44288857297d53263c194c7936e2d529d4c393275153161c9830e936f3ba45ab8b4316962ce47cc89b6a9870b94a3394710b92522485483bd1162035c1e481f3006200bc005800708461e0c32c85450aa613c401385290f5617b4246817d034a214403b885710ce11b481c94ab297d530659e8b4715122afc552825d858a0972a5fcb5716862d2c5aa8a8516722cb455d8811038e239499854bd96ba1abc59854bb8d5e2ca2a55cb570d5e2cb2246c031005e09ec15f8487091a111475091cb00ed52263908c0ca8e3519c0f9800b000e52243d287450f4e13bca38801900461b04a558e65195622ac853807d10da52e605f947ca9571e943d38019000e52aca3e54b796ae2d0c6db8b4a9f333e645a154b590ae52ce0f68188a913519c0f9800b09ea106c27985710a361e7ca449496a963380c59b870b166952be5ab94ad91ca2cb2a55c031005e52ac2368ed31d420e6c03e80baa95711144878f6aa9532d5ca53c8e715d151ee43d887d16a1519e0f982e5005e51ec38d874528ce42a42e484eb09da0f241de80d710a20624013876d2726516413d82b90f65519ea489466a94b2c4ca51c60f14d5519ea3d81f328e2146c292879b292e519c5b05497a36a1a842d054718e8a1c6c0f982e5001613bca38856b236a197435083c90ed60622a3dc1f3001651ec85494970a8a19542c684f12946519e37a86f70922519aa51c1f328f642a41de94970aa622c421184cb29431e0ca4fcb551dd2524e4d88b57165a1abca49549d96aa3ba4a4c549b8d5e2cbaa4ccb4b150a2ce45a98aa10e0a351aa4bd47b21520ef445885c903e6132c8da86590d822d5421189b10d521e0c7749492a92b2d9459d54618e420694a30549396ae2d2c59c93290e0a22fc651872ea8f751eca48c6c116c1523e45888ab07fa2442a46c1d50311522e3388b2ca8f707cc00584f50ae251ec5b086f50dee124448654898d82521ea358b0ea90b217c42854838ce22c9aa40c30f062a0e4403c546b8c122cb2a30c1890eda21424b4c61f165907ce17280310016116c365947b03e6214c4b4871b0f4a1d143cc87a710a207b42e4818909de0f242b5865c92d31b2ca3d81f310a6112c172800728c242a42e483c9077a035c32c88510a8a05f48ed87ab12d1518600586cb28f607cc429845b05ca00c427a841b09e600942b886590cba51ac3cf87ab10960f24465946103da06240dd947f99ae51f6a3e8a5b0c2a2c1aa3ec6090c1e297aa3dd4730a8a4e1aa39c65d077a22c20f9c2e503e61c6c3a294732152172427584ed07920ef406b92610f660624013820d04f551ce0f987450e361b2c22d82e5006251cc647947b0f5207b40c483c90cba196c2cc90e4a8f7002c277856b0ae21964872946116c151e6a0a8ae8a8e71d1438d86cb0896116c172803108461e0c47088cb122651c4292879b0f5213a437b81ed027a06241dd823b004e040c0ac8315154251cc5768b59157e2d1c544947786ce51d61628b9ea8e72d4c79a8865145a24b4a0a8add0c4e295aa38c7450e360b9400584ef0ad615c432e85a10792143ca36c76f031107ce36581f3077a1974854841a83e71b2c0f98c8f0f5e1eb4292946d28df1bd45b0546d8d960b9485485c909ce0f2406b8659004e16640cf88d704f621141068188936326c45aa4c8f90b2323a0f9c6cb00161e0c46581f328d719642e484f509e615c428d85a083e7231c225891311c21b2c22d82e5005e108c2a285530b1a106c85485c91a160f2442886f725fe2d7c039817d027a09ec1548b5315422d5477481f328d321f45a541f38e0251a44f8907515c62ad40f9836708f951a65158a3b10ca2e441aa8aaaa8cf1514172800b000e519432d83c9077a035c458890d10ce1e943d5885102fa25a2a32c5c909ea1e949c3890ca8c71b1409586f6a8c30a9460286f70dea04ac46580330d42154c8da545f85b2286aa2ec0d702120f4a5f3cbe706414bde8d792f6a8b704d409783d4a8b30a842365457825e012c04e54558e0a40b2a29c023004a107a8fbc0bf1d3e0062101c19706c6080a61ec785245630f443244358b9e47da219c433086a2e22a28c1af07160c5a815c2db05ca2a9c1f08ad8941b241c8158a0c90270714409875aa89f15c42bb86fea89b0adc22684a8a24f0b64893544b8b9242a46ff865ea8931a1c2e4900911561fdc63480ff021242a432f8dff0be1463e8c78aeb11ce2d6aa23c0270eaa306a96dc1a125b5511641088dea887132c933544185ba0032a1fc84d062550f60d18c16a87706ac18b4f698e2a1e743bc40c381863da29c4c715271150e604983a8a86f118c36488dea86b1c543cd9314a86704cc16f83d508e609ac1255431965a199c58f542f87c2) (ReplayFast.packedGroup 6 0x5596589861f1661558e3068b12aac33bcc5ae4eb189e613dc0048eb0aa9f14942b884f6aa13183458654638046009420e4dc18a3612dc27941f383e63704aa4803328c6555ca84954eaaaf1c6c3a2952eaa9f518c0f98dc12a9200cc22e944b077a22c42e48dff0cb21aa406b82e5088e0a5c14e84230996553ca4495572abf54f4aaed4b128f61e0c5aa955b9dd22d5c45f8a47148a27bc630872f1132556657183eb1535555ea4493a90f62139c01381a504f5554e43688671d9d553ea318dc128960ef445885c903e637fc32c86a901ae5524019845708ba111c14b829d0846132c3c1918f2a9e54ec3d684e7004e067c13d554fa8c607cc6e0954900661174a2583bd1162111c8c7947b0b9237fc32c86a901ae0b9422b829d08461e0c390952f0316554c27387a3004e2d5ca308b55117e553caaaca471252533aaa9d46303e63704aa480330e4254bc22e944b077a22c42e48dff0cb21aa422382a50846132c0c5918f28f61e0c3da8b5703422d5445f8aa1251e291c52289ef18c21cdc6018ae2aaa3185c580554f96762d6c5a688bf1946479aa31c1f31b825524a318032aa9b2d4c5aa954b91c62d5aaa4c1390262344aaa3c44d066255164878872aa8705748e555418c2e2c0aa31d4632a131c94a8a5463805a37042e480072a12512a6e0c1f30016518c6e0871b0e8a2fdca97803301ba04e432e8dff0a9a091c27787dd0f3620daa97c2e5054251ce1208188a453117c0194dc1a8c60b940f9800b0846132c3c184f5083613cc01180250ae246d4294851b28e604e40198c8d0482111c22e84572a5e37043d5953f195654cc914553f8d5254eca9ed4a916a954eea3d94b116ae54ac45f8a4713de1cbca9acee916a9370609c803308ae11742238241191a1aa48da82e5000e108c3c18dc1195601f4a998189031606ec10c86d5013a02ec83588e1161e2d5ca9a95372a73183c5345537a77e2192a9ad4b1144a288c4f68c3f0e6652d44605533909654c645883bd0cbd37068da84230f06463c81494be97e32d7459f8bf11b8154be3cf94f2a8e746d417284230f0651cc32e865901ba0f24425884700663234152844708ba115c0c48f090316542c3d58b572a36238437a952da95e2d52a8dd4b12a3654ae53f8b35166e2ad489f95299ac63752a8dc73313d630fca87cb43227e2d2aa85cb6128ff243437a547ba8f6546a6e0ca8b1b822bbaa31c00b000e518c425873b09ea106c0118fe10cb1518e0f9950f0a4a1e0ca3f87450f361ea43d2950b1bfe5454019946316c1549e770888715ad5496a5588beaa47293c5cf8a52aa3b2b54563862714a95456152829d0fb9542e211950b2a2a1aa409c8c05006632343ed829d0312213c16182db05c2197c07f80fb11625464a8e95230dfe2384a8f88bf148e24a4a678a8715aa0a2c551551f95162d6c553836b2a3d548e4d89521803a2b54563861f1595547e5458b4916b62e7c56055198d862d82a8ac65d01a200cc646829d0312213c32c547f83e6543c28d800b099613d420d950d0046542c0c58025000e1e0c01980e1054a19743ed86a928fe197c4238f090daa54643d581bb217e0d2464589032a3a52c42118c8b11c22d5c45f8a4713de5452a8cd519116222ac48387af0342388aa8cd4b10316108c3c1951d2a26463c22687af03425462a8ecee12a37532c5ae5519aa322cf459f88e31675546639989eb1542381ca718948aa2752c4a5f95130d521ccc4f58c3f117e545e3068b14a97f52fc5ad55158e662ce2a89cb09167e1834a5f551193d627c461f8a2b117e21945ad547f800e038432e8033054a233446986c31e1251fc0dd87ab16c151fe0d0947f0f5d543e00584f309de1c6c3a280230ad6542ea85950d827204c432e550b800e00cc64680e1053a197c4278188aa1317b4a83c0fd01c154163d3950396aa5406a5794e5803a2b4aa33cb7115fe1844597424da8ce2d6ca728b5c83e709340f9802f000e42a407080fd126553fe1638cb6a9fb3ba49328a731f962b32621cb4b15a62ce45aa8a8515761f9c1f08c42a9f721643c0818110a13e7e428818910b607b2126c00b1f3e1c6c3a2824d0a8a53e62dd94f2a9ef2d8437a84910ded53cea798b0ea9eb0c3c18a837b25fd53ce3068b52a9e3020c58754ef817602f4081807ca9cf1c2c3ad408395a62ba45508b2d0106299aa71c5b7161d5386586870b16154d3e9a78a7ca7c7216c22893e2849b3e7c3a2871b03e600c4017800b000e538c237846b05c2539ca7085bb00460094070865d0d521b042cf87db049a06240de927b0f062d5477094af296d53860f9949129c153b662688b0a9d71d541bb830ea9d316dc56354e1805e002c003865d01c2008c07d94e0a9cf0b843a2871b0062002c747879b03c613bc0c48025049953964778b32a9c73e7c3a2871b03e600bc00580070d96536c070802301f616eca70c4ef0a4a536637b8b609f3f07cc018802f0016001c21184cb0f0613d420d84f30046009407094db08de11aca6c879f0cba1aa4360859f26423d1ca5888e1120a2d547708ee91f3e22fc5238a4513de3184a6fc72f112e520ea418b08a9b307cc017841b000e002c27a802301c25362a6ec8b1090a22aaa6dc6cb0cb95366a48865ca9af52c44f78d610e665352a68d4b129a1535659b8b3515ee534e27d8d3ca9a3)) (q (ReplayFast.packedGroup 6 0x568cadd95c12b9656f2ab3c60d15b9557e68a86a90b56120421187832abe1e643d28b55295253f458795cf2ace22fc523860b0bfe358457c8d3d15f5573ea7e9567117e291c4eb85b72b9b3e64303555f9a2a1aa4ae185ab08d60a84152803129fa120439d84230f06463caaf95930f0256ecade88bf148e24a443295cb95425726306836715b9557e2d581f32abe1202ad8c6a92a2e18345638add1b7629e2aafc73b1796371c1a4517980d2015268ad5c30b5611ac0188dff03e634526a9cb5b169a2bfc5a2913f09f626be6b18d3c8b57120439d81f30b5613942e4944b135e234c4288051001926bead8885b2a6116aeae184810e8a1cec0f984232abe233436588d50d86234c4558dff191a16acac995770f0257243d387a51796214432f82c300a203048c88ef501fe03ec97682e9062e0d341ca8b55161e26bc562861914a926beac08ae907b60ec44d689af134628fc55d897b22f2354aae4d5192abd571e30d8a54ab8b0f6c57455c3805e37fca8655c1a31e55dcadd95bd10ca28945118929135630fc45e95b325ea56fc0438ad6ab7f0b1c1ec83b0ab7b2c4456a8b4d168a2a8c16385b70e163cfc89f55bb962a18345ad55b9816e0cc405f55b79542368c56955b5803a2b62ad9cae7227e2b92aafc1f32abe2f2cad8c65b0cb204c46ff957580621192aafc4810e7607cc42d8bcb2a63214432d865900a256a2240c1f309021724aa495312896037c1de88b12b521964aaf8447088a112caba92d109961e0c36a800d0b3e166c26e84bd2b5b560ca635575a5a256b2aafc4810b9254c40f9944b01be56a432c86a9077a22c41e380d70792552421184cb2aea56c4236911928b20a5c00684b709ba138425e802704f656cc80587b10356557aad9c6a90f06463c3da81ab15422dd4a6655b18b921964ad7c45d17a955d622b92d10b9256b442b957510a156b600695ab89ba519aad4c4b90019569e8c88fbeab4b1e84a6355a385ae0c4a95fd2bf151d5686a58952d297e3df4a928a4713de2d54774872f16c9567ea96837729c94bd697a8a9cab3b2bfc30c8a68ab372d3c55f8aa5168e29ac4088a131aca230aacccac106aa2a9aacbc3771bd95656036800cab27146cac4559195a649c4550558d8b9256342f6558fa322342aac6d1912895562e3c094c6ab1312dc28655878096025aac2d1910bd9560657488f3165955a67748b4b15a62ce4574956923cd55e61c883108b5714942b885aaaa631204a25813129af4644499448183e6106c24094d72af2173ca98557f987e22fc59688832af7184457d557988365576ab8865f29bf037c00654d7a9ae120420d950d1b8207cc21184cb0f0655e4a3d957f2aba1aa4abd9581006612f4360859f2a5a560ca6f87ab2a75560e3d0885521f5560635484cb0f0613cc3cf87ab2a764b44a96557baafe0b7c42b95810b9e55eaac0c4f30f3e1c9cab88de190ae3782aaec41b2ab955fe20d950d2aba55f6a488032aabb2f7c5e48658a9af120420d81f308460a94150844708ba115c5e5865f0cb2037c1de83c7001a22c4a6b4b7596ea2af41a78aea96eb2da45ba54d7897a3704265878329ae53cc3cf87ab2a7d535e35494f3201654f43c18b570f6251ecaae88bf298a291c0c594d6a99b51eca889561117e291c4948865299955ce43388508903106ca8681f3090255ccabc846b24f653ca474c8e9165955e620d950d2add55ce20d950d2a9e55cc237846b2af23ac48c8803317961964360949107061eaca9694e505ae4f92abcc41b179955ce20d956f8066552e3658d1597961962240c4811a2a552c67c555b89061bfaaa5c4851161345620d81f31796197c32c84811a2a00b4758834929e61e7c42b8d732a2745b445854fda9fa221c4418ad0a9fb2b644458b509a2b23344554481805a106c0f98bcb0cbe464475886590d52553c21184cb0f0655e468a844d09021e7c3d5953b11c254b437f848302b60384004805109ea00948ae8c4398862a82240d577005a3ac429486a9052e0a84018954f0846132c3c18b550daa541caa584810f5e544c0c58220890300b475887a309962d54774844d2aee464415082a51b82108c3c184810f0221246f68b57117e291c52289ef12523184a6794fd1545541e245956ea3230114a834481889a553c20d842309961e0c380884d0e3e47840068025008a06d48c8848127c946468c888bf148e27bc494872f299e2cea68ac41b1796197c32c9579005a3ac429486a905420a94018842309961e0c1a4957d0f3e1eaca588b572a7a0c64abb88bf148a31845aa956d2ab60f5c68a837d185a4ccc1888097014655caabec3492aee106c32f8eb10a521964354954f1b82108c2658783121a2d548c786d50dfe03ec0af80e1256e011405d838506660dec3d787810e02556aabdc4bd10a155e6abb802d1d6214a45e584230f06118446686c311a62d843cf8b55005a132c77494e31ae655d4a5894571ae621cc42880e12a0e0d3416180fb016e210c81689a7156a2f6c53055779e062b5c4458b4eaaeb12f40064f4b90a20b0c5748f4b0e5e40b44f894e9147647f2ab9c04b012e541c05f55718ba20032ab7c4890dfd559e3058b02a9bf52c4ab388bf148e29144f78c6116aa3ba4a6f556d9dd22262ab5c90f19165392ab4cb8723f9559e58a8b030c3a2ccaaa5d54b16a5) (ReplayFast.packedGroup 6 0x3d2e0f98577083634048f080090b9e12047a586810cc204e4b0a94f30daa00c4235846f2c3f24147a3561d80621b52b0dcae911d62d4ab0ac5cf0016002446688d30d964bb44569611a12e36e27a5c1f30aee13dc8f08d011b82106c331842309961e0cabb8f4b2c2204e4b0a803329221b043cf952d2c332d54a9a960aac2b55dc33187832c2a1e7c5aa94b12a6a55dc211960b295211345698b3929c6585e55d82cd205958565aa86a90cc6108ca9a954d112e584e4f18b56ac2307ccb07c41b1a02002424085cf0cc1583637e848910e5582ea588897147228cc4f78c3f2ac21cbca5a88bcabef2c4c3068b589e9755dc00484810b9e1e0c330813911aa234c36586c3191a00cc3c08453296254d45aa95811e9557be6308ceb912e2d52240c101026203820f9c1f3090233acaf7873b2a2a57dc27295492c02537400656058ece20daafbc4812bde1ceca8a8ceb03e6581409c94dd2bee57f626f800cabef581409c8ceb090257bc39d95152bae57f2afad1af062957beaf7954919d65814afa94dd090207ccabe8d71180a57daafad6050d5257bcaa485c919d60eac24081f30846132c01882a5088e117414e84572a2a432cafa95f7109a037c2a68d7107a614949b991af0bda01ac01386d5080a41ac470890d0f5653045ab887b117e582655d8a8515d2444c55056078c3629b2b02cceb090207ccb01c4352c032f7c00655ff86b62192af7cceb090207cc20d950d225257bcafa95fdabee57ee2cf8032abf31e7c41b55f78fb61f7c42583c90cbd57d61528b85001957be32c865d10960f243f04ceb890233ac39d951503e657bcaf9c1392be33c1c01955ef890233ac39d951503e610d4ab7800d1d2717447498032aadf04c400685d10cb54c86aeb956f09dd33ae67581f309024c84aa485c900665614854557d89ba0032a83c5c92b0a196a675c1f309024c84aa485c9099600c4152829d052e54542d58b8519d61c04422884d0e3a153400685290a4a4dcc2f6919100da01ac68980270d5255f436a95070f5606dc13d955b20d6240cae0555b9212556aa83c5c90bda010c03680570542108c3c19507116222aca7683d711c20d241a3834d2b7a57a656a8b5b15d62a8c80682c72b8707d452355bd96ae21945128a23132e30fc45f883b110e544617b8a8eaa0f01b414b82a108461e0cade83492a0e1ebcaa6822103162d4cae18a472a22549c45f551195b22d744409510ab8727bc494873310ca2ad41b08a60aa232cfcacc95110e6556f6021806d052e0a74150844d068e570410c83a8aafb01b42e49373052e0a7422988cd0d8622acae081b70f563ad2990c41b2a1a16ac0198bcb0cb23c1c2cf91e1004a4c82ab7c025264916ae1528f25264112060f984810b5655bc27294df289555be0f984810e8a16acade95c30e7655f43d387a50032575c894956f2bd211b4750800d0b9e00ccaf2865f0d823b4c1e38e6110a221acaf6c0bb28f957ae6b1913eabd30b7c42b8bc910a155f60f984810e8a16acade95c32afa579e5ef8bc92bcb2f7cad48658ab7b00c414e8297179637fc894865f001a0ef406b84e32b79537601985972251477e16f85cf09c6214419991b2a25317448ef4d15a252073a2d5c5ab29ba570cac68d14abc72d6cacc8864a5df5534a7250518eaa35e616e8d789b970b5c1bb9051061d345668a85ab2b8612043a281f308461e0c977846f00622f2c6ff8dcb0f321e9c3d295e31092197c8c890ed1c19578e2118e0d2b8611bc0188dff17960e3caea8485190d57865a78abf168e37545444e0d96ae2d2c5698abb16862a145508f99058e1c2c40883511c19577eadb8b56a85f0b1ca174dcb9a2a570c977846f006237fc0f98bcb0b5612043a284231b96212432c865f0d52464487695dea9ef533ca374dcb9a2a4bbc24081f3084653dc3548dcb2bbf5534abb87832bbb2a845ab88bf148e24a45a9886506aa2aeaae9cb110c162bfa6e5c1f3090216ac68a92ef29ee570c23780311bfe2f2c15082a50e8a574c6e5852509d21d5436a95072ba9372e5e5829705421d143d9838b1b96575400b875509c6003416e806521d9575618b91910cbd574e39d879b2b121e02a7bcbcb2ba546ee56791bb14e54bbe2d595c3089a4bbc42388572afa53dc32c52ef8b56113468a95c309021d1497787990f4e1e94aeb95d52bba4b44a8255dd87060b5c1879275090a3daaaeac3830e8a19748c895a3204a5412977c5ab089a57549778b60abab07cc5e595d4a9ef37fc2c694f6abb72d4caecc6170c1a2bc2874c48b21d1575e2b584b909dd575624081f32ba71ceca9855d1a9d60ddc2b595a323221972ae5cad716ba2a241458aa4a8df2b545ad8da3154534562d595c3090207ccac684530e762f2c68a885311a6231c32c8dff0b1a51baaafc75506293456ae18bd32a6116aeae184810e8a1cec0f984230f0616aca7e834908d600c45e58dff1a2a1aa4aaf88ab1162197c47083d701fe03048c880e100120b8c42895730666568c7df8e232b7613bc45f87a9148e291449489ab2b96573e79a8864ab972b5455182c70761557eae185ab08d607cc5e58297053a12043a2955f09ca13b400685ed2b8301b403584192b7b09ec013555fab8616ac23580311bfe07cc5e5834929fa12043a284230f06557c42b885d0666197c8c780c12322))) (q (q (ReplayFast.packedGroup 6 0xdf4ad150a783e6597cb35432b83e659ac2f38689066e13ac33e85ab0272191439d88cd11a61b2ca3387a710e60064195845300650cae428832b0272429cb15566b8b5607cc19b87450e7615dc2658d030b761e6c3d495192c0a53f4aa6958b2b73592c306946eab17191433193d710a2217c19994eb061e568c1eb805729c6562a2d5c1f30b5600242e795b8a9f32c34a7c8b14acd336645505667aa9a572ab32c315061e0dec03c565ba1da1d5403c838d061d590e3058b00a9f344fc5854dcb8216043418a45ab866e1d140f9857729f219f42f386872cb659746e583490b5654126e5c7452a0a372cb215633805e58cab31c3792b4559862759466acb707cca7c8689066e172439d96232cb6598442988511b9219846ff85990062235c47f8464acc307ccb2fc3372cbb13acb1c565b90b624baa7cc3370e8a1ceca7c81f2acb3122424586fc8b5743b42d593d4a9d70b5ca755657921a1bf409592ff08d60a8414e829704f6106418180652c9f0624006564b958e2c546d18a94ac832894b1dcc612c1f2a846cc8ad2ac0b1a045b055f191f633f2a7cc57729f119064808640ab174d24afb889b147227442ef8b0eaa8f2c3c3138a6692fb25f45a95539aa722c42a50cf4b14714d265a9897d16a9379e1bd95a2925f3fec42845ab85ba43b219bc1f3066e24bc09c86470b56379cafd8b849bcf0cdc0f9892f0c8e16ac09c8de726ce3a4434385e70cfa1924322857709e214a49a486d508de11ac006952d0b3e3fec3ef805522d2099c198833b20a20884a72534982722f4a6f3c5771a02478400595f0925f0cdc0f985771fd6379c29485252c1e172433e86890bce1a1c9b384dd294254b4aa3892f0f564d24017802d026a04c4afc8fdd001a015416e94e4a6930d249b385c908de0a94a8a8fdd108a593c1cd8f5b0922472a497c67d2c820d2433e868726ce1724331842308de0a94a8a8fdd109a1c74b2787af072e4d245a9947115a654b47708f7d1d6624bca925547ac0a562c3d5879f10ae551c15295f908d63a442a98ffb070644d433092b7068d551e7468fdd2a8e5034235554790ae54542d5800d2a8e592ab02c02f005a58ec17087251fba5814428558bab160a9423580331d1e154c3d7866106fe4adc05d8eb49d2308f401987251d21562eac5844d2c29594605f8eb4ac9f593c237559785ae565ab1dc135026200341718054a94307cc19b8de72c1e13742f385250a5215dc7f594a108aa114cb1a54a18b9258eca5088530f56594415288cb08ca4af4439812b026202dc1cf86610da61f4cb2acebf0019594642993670d0e1a2433e85c90cc6108c7ee88d711c221b4b2881350262003402a8e01109a0b0c3ee822d16aa2a8456983e11b322204b29d03f075d59460b18465017e593ea8a85ab001a026cb25c84d0c9e0152a50d3670d0e19f42e489132c960a94a50564d87c20f6c548564b9fba235c42288492646545432792bd2c7f0154006563b88c61184b1acbaf2b173a3401954a188ca4af4b1f4ecb9e6a3b2c575524b973e29ca319cad7157e2d1c5ac863315113f66566897b15c53d2e4d1892910ca2b545438b451fb22af26f3c5772c6a13da19bc1f30aee3fac331842309961e0c7a585c90cfa179c343924b1bce04e4b1d86d50062167c235846f0706215c7a3952d090a0cdc26e87ab0f3e3fec18894a0866f132c8ed8851066e562ab24c7550621591e3aa8316ac77379c354924b03e63d2c34395770cfa198c21184cb0f060934a9a8b55112e28e451989ef187e22fcab04de7a49607cc7a593670d0e179c33e85770cc6108c26587831bce58ec26e87ab0f3e54b4a509643071e1d547009645862e069400656438692243c645563b83e615dc7a596358b9235c4b1a84f0ab3f567c59888ed15d9567e47388e515c15286abb801d15a22b3456b87e72c15379ea5081f30aee3d2c2e4924b0d0e55dc2f3867d0846132c3c1824d2c76568456987a3003a59143aa96432b3e379ab22d62308d5590eb11846eac8304d4b1fc12b2c7b02dc75a563b83e63d2cb1cc67d28cd58de0ee8780a94307cc7a585c9006237fca50963580125892ab5d60b16a952860f98f4b0cfa00c46ff802d0aee1724344924b26ce1a1c26584f129421eacab583492c6a58dc435866101c23804a815637990e540ab1ac349052e0a74242848b04f6540c0d28e01001955aea96844d2ad5528621194a0ac6700c4237524b83e63d2c343867d0cc6492c09c88d511a61b2cac98c8d0066588422984cb0f062d54b18d5352aee560444b962f947258b64f7872f167158ae428962b1d7e0134b13562b801a027416d9627816e0e7ab10c7010f0252c2925cf4b0b9207cc92580092b7312e4b12524b9e961724b1181f326ce1a1c2f386890cfa15dc26584f10a52146c92596272c42214c3d5879f2b7223fc46b85990cc235cc07055b988ca058c15f95b91ff621443938d5d0306061c0be809704f630b420c5621aaee198c3c1962108a258a438094b110561e8c87d5629936254d45a98b650e5e27c451d889728e157bea9a95eea1f72164a7d90faac4358842325627ac4600cab12c4810cc1588e01781311bfe1982b10c46308a258560b195b91d69492e0f98f4b0a521a1c2f386890cfa1724018802d054a114c6ff81630cc2038402580b72496235c6b9879f1225) (ReplayFast.packedGroup 6 0x1a0c2e7800908461e0c22e845b089656ac019866107920ef41e3827b10a20afc10f88c711a252042d0809d154201f437780b716ea4f344be8b13282e2d629e6cb532a6e24a45aa93cd10fa2c343138a64a79b4f3457455dd8b9e002c21186a71362008406b810b021a1984765910b0d5256aca3d95dcad0b137ca33510b88ae0b7c88556838cc20404353549386560bcc2e795fb2c4612dc25c81f30aee108c265878329e619f434384dd2a6a16cc3d69683292557ee25e84b90b9e1f84a8a8b850792198409c95faad07117401986cb10561682b40c76710a15986a9a9615161258663068b3aac2b1cbc4f88a3b16aa37bc5a555ab88ba2f4aad0c661078e2142a4fc67d2b5551e616f90169f1b08fc3f042f383e60bcc33e966103e60bcc33e94790d0e15dca4f890b26ce179c195842309961e0c27885290f463e34224844507f20ae4ad0823f241e09ec426821907a612aca2b80bb02c13e36343867d049a4d9c34485c90cc6108cb0a9619241e1c944268f8d08da04d406e963e9f1b108c331824d2c3200b41528f25001a058c32780550102026c745834d1f1a21945a94f8d944630fc5cd8b572a4a20ec43d8f8cac3351ecb0c56158cfa1a24b0a55a1a8f65682a4fc1f305e619f4b30949eacff1abc595567d88da588e09c9622aaaf00c401695570daa367c006549f83e60cac179936728f219f434385c90846132c3c187af293e08fc38e87dd0ece59ee5df8850acf30b940065675a8f658a2a3acb41150651d455c551f95822a9c162951eace70b940db5651909a1c94b1f561588b25852a3cc1f305e619f4b309478aa472a9455f8a1314d551e60f982f30cfa0cac225868908be058c22d845d26ce1a1c2f385c90aee198c2658feb09e214a429294792ce6548c10c9650aa471ebca9181b705ca4982b39c26904ea0b640d5831107a60e9ca2b80b6a8f3116c22f844b08ba1e0c76594792a461e8c91f9657806657d636588271d19562e06f8ba6aa4721143d7876317aa37e2a3cc45f0896116c22e878328f21e8c91f823f175e1f7291fc9b115422dd4a589629166e2d3443e8b58966f54d45aa886510fa289491f8b36a8f3112c22e87af057e3fe49304ecb85b257d2179c1f3065615dc21184cb0f063404681873b0e8a14a428d85250f361ea47658b610d061a04013954d241e1a84179884f0ba2193432586450b4251e45a9800d2b1654bca7cc449006551e601391af21da0f4a907d515047e273e3ee87e1066f154c41b42f38d0255343418663084651ec19b965716a62d5479994cf28f2289451189cf18c230fc550889b29f22d5c45f86a92cb20bcc0ae920e85e70bcc2ef86271082548a179c2f300be548ea918a62acaf5534211844516a6562e79a8865144630fc30694f8866f1a04a3d82d9235e46ccac58851062a5964199890d066e0e9aaf9c135006551e65a994cf144a288c6308c3f1542345cad98b569d9707cc6808d030f52149428d85290e8a1cec195878308b6117422582bf08be15dc5b086c30d061a040138ff91d961744325809d28f20e84a77815f0dfa232c2d08bf6a8f346bc13d90ed84760032765c45b0896108c7658851118e1bf409e90ed12fa57da876cb5516a63ccca678a2d125a51e45504ff9878a0ee413d4ecb8896116c16c91af2366214418a83a7118e0cde05786fc865707cc2bb83370e761d1419595151d9657cc7fc87a70f4a16ec2e4867d0bce1a1ca969657069243b400e965f9596184456256578b92594e42b892eabe7002caf985aaa64704e40194ff986560cdc39d81f30aee3fe42e4864b0fc22f2c11e80270d062d827fcc1f32cbe07cc765832b066e1ceca8a87450aee340c292879b0f524af45b086830d02009caa68ff910be3834adc4ff9aa9a56e4a7596571ff14af632387db0b3e20da876ce0d109243b27fccdc70666568a7a5c8e1049a33f4b374ecb86560cdc39d95150e8a07cc2bb86631e9616ac76587a70f4a16ec42980190b921a242f3868726ce21441618ffb1ff24af422a9624a57b214c2118465257a106415f812b04f602dc116910111c22a845698b5511025934b298d989ff3214c7064f4b8c8e23543ed4ecb86560cdc3a2873b03e615dc33187830b5659cc341867d0d02009c68185290a4a1e6c3d48ecb0ba2192c3f0823d00193b2e0139515084659d47fc9323026a04ac22a86fd0742238405e8ecb0c663d2c51c96790c1a2b1c6cc8a94acf32b546cc8aa2a6475454b1288512646154c0194ff9aa2a118c42d8e911ff22142b3ac8d32cea119432087552cb259de187831705ba01e2b3ac12b1c1a231c37e5673866e58aeb308b60ac4b3724a20cc6d006516ae2e785aa973f0d7c5cf4e0d90a21b4ca2048d390b6371a2d5c0090aaa5892195c3370e8a1cec0f9857708461e0c2d5864502720cac26f88d32c561e643d396730d821a0c37186810066009c14e829704f659d420c844d1c1959d66458755069159ce09c86d5006258cc23588571b8e5414b38c90519f959be5ab8b2d2cdb23b4574561bac362d5ab35c8eb15d158ae19b832b2bb7139426f95daa14f1a0c01348d3866e0cac272800b001216ac0f986450e8a1cec2bb86c3119a234c365885125da0ba461186a70216043418b8b61072a51f2195c5ab027207cc19b87452cd619f42f386870656429c36a95052c66)) (q (ReplayFast.packedGroup 6 0x43ecb5a83b91ff158b687088bb2c5a291ab63c1ab061d5b1615b84a2ad872dd455056299df22b4ab10cb0f16aa52c4abb948b2c513fe6b1084f30f4652c427a80232a9a54d4abb84cb0f062d847fc86a92c332c3c5ab90e11176291c4f7872f2c313fe63d186a11b82106caa7954d09961e0caee86f70b421974486815500664adc0ae90d116ae551c7fc56c18b6e40b2b5dc1bd296d5886abb84cb0f065884b5ac6630aee123427887a3296258a2b10d6b72d6956ee3979482a1f707cc26590fb2b760ee433185e726ce123497787830f5e5184abb954d16a65584b14800d0e02380475f834d10ba5882a30c2db28c20694b5d43b98772512cb3985ecad7f16646ff56bda95636f2b5dc26b062956eeaa687af09961e0c68084f50836008c01286590cbe5a6463f86a91dea4adc6e480072cae06d4add8ca326ea3bbab5cc60d2c9558f636292d0ac4352ac77750fb8f6a146c29487af2aee07cc265878310b25ad4b5b86630d12179c9b3848d2c521c0442890fb105a20ac5ea8dff0cc24adc6e481272c7943ee42c95772c521c044288ffb29f62364b1090fb001a244c14d829505ba01340db827b093658f2b5bc3b9289617b43669190ad6b3404b59c41b2a321962b58d6991f7d5abe0338eb4ad5b093400e56ab87c20ed2b54c725273e1f72b53c725047a1f82b52d6990bd95a8e06880db2d2b5a5401356a1825e036c1a5817f001950e61a5834328720032b4fc1c7187934ee5778ae12a4e34eab4ec0272d3701ac00656998cb259cc32f56978cb62d7c02296959fba0032b49d19106295a463619466a58b381c962568f909e211c1a5834306f64612b46c343001a077c01954d98cba038409394d8ad1710dc55756898c6656843198b612d0f512c7df967382664642b2bc85d10a21d941a555fb8c3629aaa66c61714b1328e56a8b3b169a2d6455e87e71dce328c7754eefa99a2194afd8a2513da3bbab09c1e50695582e78a886496d32da45ba8a8cabf72b5c21b8abe9ddf3c4421b8eeea20b02fc70091050175558659f8b5116ba55845c38deeabbb149437a55ab95ae2d1c5a78abf10222e4a777ceef15993c467888ab49ddf3bbc5684f1195723c4477555a18cb20ee420d54bf9ae213c42bb8658a56b2b442138ae69ff32b5455e8437297d3e460cb8aa48c671a1c680448d8cfa3402243cad716b22a2455f8aed06be109431943b98cb2541c0178dfe8657109457143299fb2226c6f78e1a85e74ad454c41f38f0607cc2bb832b05e60ca42e784b9096e12f4afd9623091a1d1426f84e50f321e9c6f083b90d4200647c880211ff200cc2368e6507f21a9c36086610b420f24377827b090e472cab5cafd2aaf1864533553b96862bf46c08b4aa1c32d0c4088b4a9ff3198c211844723be0f5c1de84050cc251eca9e86a916aa584c44d4f918032173c0048423178e009ca3d80d70216041c34186611d962d5ca9686a9117e291c6b095e12c120274870947c891b0cac19495fb0b9e588c25e84b70972002c17981f30cc6108c2658783091a19f43439535077254b4a3d8f91006655ac6f088552b0621442cf8ff89f2351eca96953508461e0c15282a1201655aa659c38f0621123619583292bf6173cb1184bd096e12e417981f30aee132c27b954f0f561e7c3c1800b0b9e0ee424680210d42198c2118de119661a9c7c8953d088e00cc885c6c10b413e465ab947b2a6a582caf789f72bc132ce6f08e65080a11b445691df067a55ca246c423178e009c06b8683021a1984885952d0d5254ea1dcc5cf2b56214cad0432985e60cac0f9857706520ee439d87450f321e9c2dd85c926ce123490743b9865207cc2bb82f306560eac331842309963fac27a84f10b9219f434393670a4a1eac3cf823f0772483c42687251966154c32783d307ae46bc7c893cd88b2115c0194f91aa5a53045ab887b1b0e5492659c7df054a57e42cf8cb300190ee622e845f2cad0ca60f9857705e60cac21183b90e761d143d385bb0b9219f42f3868726ce588c765848d28f654b46f093cd08da0fe45df83290c9e2a841e98b57047654940068a4700aa268c0408abb058a0c8c1a88a848653172421187990f4e1a1c6f08bbf26ce11b41fc867d2a5a51ec3d285b30a1e2a84aab864907a608ec006805501022d5ca928a4713462aec16283291f22071c54255578d42524e2d08032a79b0cac17981f30aee0ee439d87450f4e16ec2e49367091a19f4aab4ff9878e1982246c45d0896214c15f8ff910a10ee60f9857705e60cac1d5866309961e0c27a84f10b9219f42f3868726ce1eac3cf9535091a0ee422d844b2982560463c8897154221f426a8ae698f352c4b17448d85b246bc7658311034a21ac4e043b9aa5a51eca9a84232bde2914a92960b16b90cf616c967285e70bcca4981f3067a1a04b42433d85e6524c27284df0e8a0cac2e795fb2c4612f425b84b903e615dc3c195dd0d06009c9e6947b2a9a0cf45a9848d10be21441e383b90cc2477c968448d8012027434180270b9e1e0c3ce801918f2477c019846d0d8219841e483c704f6123424394ef2a8d477e14e829704f531e621183bd235e1984a6786a918f2545a19ed54d0aee12e425b84bd0b9e588c26f84e52bba1a0c004842308ae0b7ca3c91df006621443508d5300fa1b04199833d0b421bbc05c9546a79b) (q (ReplayFast.packedGroup 6 0x313484b8feb022207cc3c186cd28c2196cb4b87af024e04bc06d8a1b101e1f4c462800d154202f44288169069a0e141618bef15aa2cec5a28abd15d61c0c17b899b132a2fa45cd875b0eb234b40e5808b17152fbe5f7886496eb01ac31981f30f065084b0c916729b222c44559507206a0f5c47086a90d82342c02b9699021215346b88027212e14a4138827504d6571c3d795112d524a34b448845109a47ac96295bd15aa2d6c5518f2d16ea570aadecba726e64efcade95e9ac522d5aa88c80f214608841a695e916ae21946de8a251076221c4cb9510ab8f01ac31994d928425864a838d0b2d32153436096f4a9b35084b0c916700d618cc0f9878309ea13cc20d94d90046009429486590cbe5a643d78dc901c24adc35486c1000e4c9442288ab206a5b3447086eb016e54e4ae38a232a6d571e61f95c71e5a581ab0cd42100d618ccb0c87ad16c222c42738fbf1156541ca7690970212244420b88c904d64a34b578ba6ad13010c0065657884a2b72b0cd42100d618cc0f98e8f29b258643da95070a36518436a542180d618cc0f995a12d121b0c3608dff0cbe5a64b4384f50066595c01180250f5e038495b88ab116235cc483885f082e0de4a10565789ea13cc01180250a521e8c6e480e1256e001c45588b12cae241c3758417016e0e9c6f65689ad1201aa7fcc911081a5392035cff900d6212c2e485d11a0213d4aa7841b004600943ed87e1264a0834b1d96dd8d8a5b3ab1dc5c916c10836070939f0b3e1972035c20d091a01ac36294bf0cb6149483e406b9ff208348b3954d091a07cc3c196dd0d521b04b7b87ad0f5e2d4c01985290a4a5ba4422884d0e4a0034b7e84e70bda4dccb4c806d00d61f4c3ec802705660a9c0ec96ef10ca58ec30d8a50adfb1aa427a841b0046197cb4c92b72d965bbc432834d0176551ab74c033091a5be420d80332df215345a9954d0bda5bec40782a305325ba4432834d04425bf4013819f001a010c023834129095bf608181090dfe128448656fbadf21534b5487dd04725a72b7cc7db053e1f82b7bcff9041a5b74360848d29b258643da84e72deb00cc38e88252d521f7411c969d0bd95b76106848d0cb2541c20d563b86aa0db45295167891a1b0ca5f86590cb6149420d86f7024e541a106cff922ce58643d6820d2dba5b8cb1d802f005a04dc09988372dea0034b7b884d25123ad2b7bd2bd2d5f5abc2f656f589ce1c947ee92bd004e17b40388eb4ade72ba4b78d00d15a558ee7fc91672c320834b6e96e31dca1b5401885530fb61f7c426872522d20924006826b2c76179cb4c563b93622d5435485ed062a198c32480551efa3ad4049963b15a62aec5228ee6addf288c61f8b572ddb2aec7738ad2add72da443256e9944630fc5ab96e7aa4e22eab72d5271b795b8611c96e100195b8e68084f50836008c012865f18fe3bd40038ee50daa1f7c0188248adbb3fe48b396190f5a146c10686cd0a4a57d45b096e3109a5b74b729366adbb3fe48b396190f5a083428d85252bea2d84b71884d09ce1b342f696dd004e5b96b688032adc73fe48b396190f5a083428d85252bea2d8436696e326ce191c0198f2590523c92b71cff922ce58643d6851b0a4a57d410686cd16c2139c2f696dd004e3ad49b9800d0e4a4e7c0cf80332dc3074c0c456df95762a841aa82f6adbb01ac01988292dab5aa4006420d9ff2459cb0c820d0f5a4a94273852903e61e0cb1a86630d12179c9b396dd27ae5b52b6ec9b116a62d544858eb51d6658ec5128865069a0d541b380bb1d162ba495b812905721984251855304ea00cc11081d92db7184c55956d9833e0622b6bc02d106e5a8ab1ac6590aa617b4a8396972c4b00b441b420d9ff2459cb0c87ad254a149428d852903e61e0c10686630d12179c9b38b532c4a2114424885b2da258d4b6a947113622d4c75a8eb32c762894432834d16ea054474556d583560c4c1c88eb4ada7226c4408ad2ada320a4b4ac2390fb95896afa88df1052589439287d30cc200cc06d800cac4b236c48988df10522144b4a9625001a0134028813b02a23ad2b4ac2b9030a067c0c0827b092a08828e7d22b168508367fc865b0cb2459cb0c87ad254a139c29489b103e617b4a83969716be0114093812f101e1f5c3e9800d033e473c424885b118a06240de8211041a02f42548b53277e2ce461e8b42a39f04bc0938e0d11b6286c8e78912ac331e8c747871d29b235c427894bf0fb64cbc41281330065459e7fc81f30f6a1ebc28d94d92c32179c9b3916728c35b44a2251678f5e1c749779461001a0b7475f87670fba09ac8b3544590b25112b0ccff90f6a1ebc28d94d909ce07ccb0c96d125de1c742f68e0d00da01d43b39694ada31c7474791510d9a23248af87dd053600cab0ccff90cb61ed43d794d909ce26c42f69697008a00343b388210da65392a6cc71d1d1e340427a841b004a1f8463f939f26493fe60f984cb0f0655dca9a8ff90b92174468084f509e6553c20d8dc100460094a6c87a329622d84b6786a90d865534b0c56cf8cba1bdc09380e0a9b317442e4884f108e212c3c187af29b21aa45b086c30d8a1b04aa68033161e2f2c78481e116ae3c2c0dd968f0c1a328ab66c0332d9707641a1834b070a561ab64c82d03b61e02b5ac8df2d7e196287dceeb16953fe6abb84cb0f06) (ReplayFast.packedGroup 6 0x535c689885f10a25c442e4885f10a21aa489d965705d25aa4019880f05325b9c013815b29ea128402b8071069a567416196e52e2a40ac5ae4e918b9244ec01697132dae20dc485885f1a261f74428812d030a092415c84a687473a441d186d525dd56e603885eca5df3a44a8343a38b925c2c42f885127ae5c442e482e9006606140c096a9053209ec1d1802700e24fb2748c5c92e26519a0a6d215273201ac3a2873b03e61ea427492ef2b72242c0a68e912d2e44ee2a9913aad2f07cc035873b0e8a4e6490a90d10f524bbcadc890b09d2053474886d52d2d5b9e11c96a1856a09eab4bc06b0f5214a49cc873b03e6196ca2b919110be21440288dc91d0a581c1d296578da60032748c84f0ba255c4a2980310aa644e474887db0fc2083432e82bb2d2d0536017802d2dae20dc75c84a7029a04b4013865b1fba55c2adcc06b09d61ea49cc90d12a9a1cecb2b885f10a25a8416e95b8ad4355349ea95b8acaf4bbc292912b00d613ac3a2873b109e1744ab894530aa61b04b2b865ca5df01ac27592ef16c1514e9cf9706a5df4e64aa6806b21a21ea4243890d0e761e0caee86a90d8a1b0442f92ef10a24f5ca7b8a23187e5482977c6512b85434690a939900d61d1439d81f325de5a843d9970f28a60dfc2e484ed21a2242c8a084a3056e0ae40138e85029a42a401950d18f665c2cb8990d1001a0b849c9939f03115a86977806b0e7607cc42e970910ba3a3caeb93212b8e1f8417089e92d4204dc32e5453a8a64bbca3351398aa644e2b5cc42715a55666b6b9190a8a74e6448692ef00d61cec0f9945310ba5c2474784ef2642571c2b889e90d8a04a437d5453a7322434977806b0e7607ccb8785c909da5c2cb8985ad28a553d6b7c8655021e009c11c82b304f5514e2f686ff25fe02bc03380a306824e4c00652f385ae0de418752efa42a4e64aa6806b0e8a149427587a909d24bbca75946f0f5213a43a294eb09d65ae2977cb61121a553437f86f50d8a56e416b94f4a42b4e64035873b0f064854a2992f30f361e74acc8b6109da1d5497755999d1e5534b7385c909da1d542d694f728de288c61f970d1a261aa4acc85ecae3309c420f570d9d1e03fc20f826b0fba20948958032adcf13bcae3857122554bcea299215273201ac39d87832e1a1eccb8784ed25e6519aaccd2c507ae015c084841f04d61f7440797152dce5662b8ad6e517de2a9a979c7550b925c4c42f885125e65c4602385eca5e717245a992c507ae55342f68057021201dc1cb8b6f25e60d545f7570fabae13bc99087db0fc25be40118007041a00bc41b570da8a64e64b86548581fe3722a29c06b0e76518c20c94530f3613bc9eb948528cd54867708e3116ad52162e488510ece1f74135802700ea4fb2a29c41928c648549cc806b0e76514c27793d70b925212a29d399121a485403584eb16c201ac292841927321cecaee86ff020a217c20e826b0fc21944706521580d61cec0f992152a421e6c42e94530eaa0b5c1bb856b06861dac3ed5453a8a613bcb84c5c9125d548690a939900d61d1439d81f32e1e54843d9837f2e22514c27785c92e2a3fecb8485530fb65c5e7728658ae134344b845715805e00b4b6b88371a261f7409b826b20060d02a90d54d09d61ea427487552a415c3e90a939900d61d1439d81f32e1e1eccb88945309de1724b85971321a23fecb8450d186fe00cc0ec90d1056e024ca145713ae161b14b6b865aae231d5420482d72cc615acb4c87e1264a211c0bf8d0cae1f4e6490a970daa9a01ac27587a909d21d54adc570b8aa61b0432c5709ae0e4e7c00657078fba428cb27512b8d8a44aa90ac06b28c6106490a879b1ab61724277521588320b5ca31939900d61d1439d97072e0613bc3d985c92cc65a64084806d0aa6107413596e124295c1e20c94632732243403587452e0e13bc3d985c92cc65a6408480730aa616b4835570788321d1439d81f30a4a577437f86c50d82041420e906b04d6379c1bd87dd0146428c1a057058cb6197c3658dfeae0713ac5b057019652330c57a43a3802e0e8c11056f7806658a400656e991be5afc32e5399add21b349cc85c90ba22d84b7b85250dee054ca9cd5472a715bfe1da83b1051208d2b7bc4ef2bae008c2b896dcad572204b55539983e65ba4366806b27325114016802f0e8a1cec871865b0ad6049c06d96a3001a1f5cb7b8849118a3e7c3d485ad0df6519ab7bd6e90d9a196c06d80d121c615ac0f9806b273204bc093802f0e763834b7b84eb0b5a1bdca3356fda2ce0ec2b7bd5d700fa14a429280b70dee3ad29ccc6cd005a00bc3a2873b1bfe1964423884f0b92174446f800d10661e6c3b584ef031200949cc56e9a9e65ba4361958f1a255b4601980d52da2009ab77c3eb15855ba6b15806a9d0b03fc74256af9192129ab4bc0fb094d595e070802301f613bc29286f6ac53213c42381df069558664278f0b179545960849164ac0f055c05b55c7abae570eb7c8032ab7b128c25383971c8554466ff96bf0d962372a6cc9a3135950861668abaa2cf2ba42128aba96eb595c55741cb86f25a32035c06b0b9253ca088c0331e120032035c06b0c662dd40178c7f1bfe15346b888b1189a1494455811112221b1483e865a822301ac3198b7518fe106c6b88fbf00ae22ac470802f1bfe153445883d70a52)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2045508b57101e3ee456957139aca460a7dcce33148e268c55d92e51a5a3ee40e38d2d14e95c3e8708e332ca7291cb23cb431ac22d2c9eacf991a791b6e03587990e8a1cec7d9975709da4f542f386db0cfa541236dd5990db60e3cb2346db8cfa198cb2986da93f310b44fc46dbaa5a2d545ab90e10db65beeb878a44aca71724bac5599909221ac18953d5aeae13b42e4806b0f4a1e9c3cc87450e763ecc9ea976307721724b29913b0b5a17b4acc88e12a5a1bfc0ae956aab335cbc2e4913b2b32344c35480570b5a2424b8986ff02b6057401380332df65b9c40783d72b964b14770908b1176291c4cc97651b460bdc539835115515d96549861914a1422e8458b02aec74f5403587a72ec33eccbafd53d2bbd5d766d18aa0aeb71724b4c944b1bfe56360179190a7ab5d5c276806b0e8a56341c790510eaa4f52ac6d7570b9201ac3cc873b1f665d6c6c685c918fe56326c6d6f922763632badc06b1f661cec3a287990f4a5d5c276975b1bfe00bcac6575b8b92154c2d697591092219c43585ed23920c3c03a9599083a41ac689826b1dca1f72baccebf2cad5d5eba6806aaeab2c3cba9c60f14cd5d46436838920d55d3e21b8abaae9b1e94ba5cb0f2e93182c57e5747871e335c24d91cb1c1a02f2ba2c8472d1a5bdc1c49184ae535c84b9183150ba25a627d9c06b2e523ecc3cc879f1ae213c427985772e631724b52572980d623dc6e888ab115a15dc6808bc704ea1cec2dd4fb383e601acb8f97292e625cfc7d992572e872cb4ba0c61514cd5cfe2e48d7109e215dcb524fb380d607ccb9497311f655cde59a8a8115ca303c54e4fb38f565cdc2658ad316862ce45428ae91542065c7d98c0eae7b2e1c39757378b925cdc6b884f10f62008c2bb946307265c84b4c8310ae6f5c7cb928b550f5617244298ad32e6e198c2f3973b16862a145748abb1c2e00e44bd573b85ae0df4ad188512e7305f46f657378b92214c1dc97358bda5cce3699594ae6301ac0f987a52e3e5cbe57e972d8c222cb2b95c82900655ca60f9806b2e4f5c7ca435725ab022d52a45cb0f29162d52b91c315061e0e5403c5721909e197c63f8dc8ae3f214c47e90d4ae3b53f435494f72a2d5c5653c8e17155d5c46512970f98c24c82966d2cd12f55c36770889aac8325ec6688da4ac575904a6755c79dc2226cb268ad9151e431c56153d5a7aa0c3aad8c60d158d05364328371039501ae035814d2c55385e0e38e16ab4f226cb268acb151e3864561551dac9a5bbc54753a1a6422d520a6c14d27422d4a9ddc09500654e8633e9028a73328e479a93a0a6432b4c4bd8ae89ff30d3405e441190ca072c1b88ae88397183453c414d80d64e640a688ab116223840e5879d1ff201ac0e5879d273210440a688ab11625c4447089072e1a1e743c195d709de008c2b88b5329fa4c84ad88658a64353f42e895b12d9d072e5a9939900d6053445588b103965c44a3341cba7321044035814d115622c4b8888e103e6241c3d981cb0b92512cb4386591bfe00bcad341cb8d4253f43a287832bae13bc2b88e230a1e442c5ab81cb21c22aec7968a23187e38cc86888bc9e5b57fcab341cb85ae598c1bc9699108e17440e591eb012a4eea208cf2d1d1e01ac3ce9399029a22ac458971111c21cec990891129da10342078411092a15ac27693252b8e00740038e0d00fa4f7ca8e5321916222ac47093212e1b13b4b8653219d1e575c27793212b8e008c2b880072db93cc65118c3f1c662b4a796c06b2732053445588b12e221d1439d87832e2a5c3c2768b5316ae2b4c2e488ab116231344889713212e23847988b6910be21944288a23290a30fc32d86a91e593cc62e4913b2dae3efc03880670066009c79896e0ae3740345745715915622c43d9971191c21ea4274970da12e577ab84cda31b4a2a42ad5d5e11ac656aab7ac08913955b961a180a706955b5e30d94cc9623182c5884d3b917e34ec95a569786f654e269dc8112255053669d814d2d2d57561af8abaaa6357541a68865144630fc71886a90cba54c4b495697ab1a53cab33c3551541498e3aa9262ab0b5534adb553190920b6ca98552197262aeaa7bd0e11b7953d6ae48dbca9af1744b7b549b809600327ffcfff15b14bbe4238c7ea42b2b5c5658671158d44ae567842715c934ee0a6802f1bfe4e6469d85c918fd383609b8e0ca1a310b45614e91a9362d6a706c12f0cb934ee0178dff1a7613bc2b88e0d1d2140ae2db8b149a77149469d8e0da2562d8269dc525005e37fc74846db9a76369456b8a07159505369cc806b0e7607cc90a814d0f361e74747902b09da1b6c7064fd3904a00ca706ce8f0b925bd236dc78300d61cec3a29399242a43440a6879d1d1e07cc3cd902b09da16b436d85c92a9a4bbc4858fd30ece3834a724fd3805a5a8c75c8fd31a254bbe74785ad22551b6eaa692ef29ee599ca378a23187e1b6ca3f86a92a411b6e7708f35003a2b2c5478ad915522b0ca9083eb085a1b6a977d3d7270140aeaeb84ef2642571c3ed96a70ae24374748912b1216129c09681270cb93a464868b6107471b1432e81270df505369cc90d1242a01ac3a2873b03e61e0c0a687b32e1e1724276913b07463a44815890b22821724ac28d130bda040c0138f0f05720e5c2515141a2820874253502b8b9244ec1d18e912a9a) (ReplayFast.packedGroup 6 0x213cb5f865704bb091c1ea420d80d607cc16c820d04ba15dc2f39367235e3954765425d80d608342e4825d05b217b40369767041a17242f6806d001a0974265806b041a32ac2e4976521da07cc2f69763297e1aa46b89075236a55eaa95cab515c610b4a95557ba8f652c43c18b572a6a54b4b1650758b9217b403682d910a621440068cab05b21e0c8da818702fa0f347508b552a6a0f5cb928b3920ea27c451d8d2b2af62cb2876c06b041a172412e82d91a1601b48769767a9120032876c20d04ba342c036807503e65c7c2e4806b2eca132c8768d71001a32ac3c191b5298d5d9616c873b0e8a13b4428886b2365340e16c83f729910976035820d0b9207cc8e485ed00ea01b4681825d09ce3b6212ec2d904b95d669bb80269a0707cc035820d2eb217242f68d0300da5d946b887b5297e31fc360800d05b21c840d081d728e55d962e485ed2ec701b403a90ed85b243b2bacc5c90bda340c036807505b21eb4876c4e704b9340e036807505b213b412ed1af004e43b41e6420d80d607cc10685771a02340c8d78d8b01be0972319c03303a651ca106c06b03e608348948cab09961e0c31984f509e6553c6e08023004a53cc3d5879f2eb200348da976507ae0fdca5895352e4a2ce439789f114765d8c5aa576585b20f340bc9722aec734ac4509761965a19c458656e981ba1b34b745759a25232ac16c971f13f200348da94b128f61a84885803304820f341eb83f716ae0b04a9e90e116860a9c0de875b16aa27dc630956caeaf20bc5c38d2aae8f00cc0ef947297e3463c5f88b5aae8b4d4455d49f981ba1b1432e463380d607cc106912905b21cec3a286330f321e9c3d285bb004615c4b9189f91f355cfe1e182412dd2536c9ad5739a25242aa4fccea1225232ac16c971f215627e46f0865f07865ce24fcc50f2e3e1a848858ea122520b64b9f86c52e8a27e40de947317955cfe750971f108e143c350910b22520b6432e86f501ba0f0c436968d2e7327e40de964e93f31e0c5ab90e12a7a27e455d973926a2373ab9cca471ac234dc5a149f995ce2bec5a08a83157213ec1ab89f8adf71d1439d95932c315b8e3a2890d0e7601ac89486f507461b04ac996192d6321443b6800d28e751cc0195619908e0444b0c8032ac6b03740195421957a2bac2168d52a3f70b641fb905b23f542ae8da800c9c631f6cb7c88368c6701ac0f9820d225224f412ec74505b213a48d78ecb079a362c8768b5e841b0b642b5841b235e1d141e68d8b1d96037c5af823b2b5101ae265806b1f661b6c718888f0c6622ac45888e110ce21b44818905041a388c27a84f10b923efc1dc87ab0f3e5a6408496350b2e009c8558aa1003a2b345398acf04ba2aa2855cee50daa3f747fd81372371083671886db0c6622c484b856b041a1724b58420d9c621b6c319806b1162105484b856b2e42104c455890310da219c4708fb303e61e0c27987ab0f3e42ac10695732d325ce4a1f420d8f3e1eac5ab8783109616d410694fd296252acb768a471ac2252ca1091baa1575c84638905d256e06f432e865f0d523b949e494fd296d38c636d806b215638c43cf973eac8b383404b4ee380623b8a718d0ab0db638c4b9f521584921f7a718d2151f6601ac3d595031c6242ac273806b0f561b6c1c787551c025b8c2f3964526cd38c603587ab1f664854a818fb3242a01acb718663121e322c5aa94ab1c615666424886b2b3209d41884e31aa5a2d5ca9396fb1c615b8e85585c90bda5d6c85584e70b9217b403a802700da48547d99635001a3b947ee521580d642ac2e486db091a342c90a879f2dc55ca60f28342a42b42ac68586db091a172490a96e39ae25a62b0bc39910e5485603590ab0db612342e48fb30f0614943d592152c2e242481286ff02ba2d5c9628aa115a62ce45a18a851576299c381819706a210dcb67cbdb1f5a2682b0bcfb300d61eac90a975eaa375a248dc5215a156139c0358d0b03e601d40139215071e1d5448490bf09462124137830ea42b01ac8558d0b00da01d42e486db091a4724292906b10ce595cbad50ab8db63ecc03584f30f5642ac90a9502841b1e7cb7c8d8d0fb64c943f085d12bf200bc106521580d61b6caa78d01242a242437f93e582ba5d5290ad0ab00d61b6c27987ab2ec142ae03586db09e61e7c3d5852909ea008c20d8d011f6607cc3c190ab242a211442586590cbe5b8c6b98ef4a42b132c0128023083648549f2838f16ae549ca9697212a360c441879699036a05e42da87e115a652c4a9a952d2c2e2ad421b952aaa37549c1eb951b2a6a56ac87088992ba328e451989ef1ac230fc7888b932375546e1c78d8d2df21f8442385d122d25d1c70f53e5aa5a106c638885705ae417470681bd244257443548ee50fb655dca5b5215804a008ca31890f191654b4b94818b036a05e43f094b116ae56aca8d96311df24852855c06b0db613cc3cf87ab09ea0094011841b2a9e34047d981f324f6518c855972902fa06d293dc7ab071e242485f95dd108e2124b4c865f27ca001c77a50ab9a02106c27a80250046518c1609729036a05e40bb80070fc25b74b6786a10d823ee615380328db73ecc03587290e761e9c3d280190db65d5c2e48687289222c4276957324f623844368903212e0b0c2f6975b0212011c01390ab001a01dc05e82e11fba)) (q (ReplayFast.packedGroup 6 0x55b219ac06b057a1cecb7d82e510a21d143dc820d03e63e7c19a948f11621014a7386c10d8a5d1c42f43358e760b944288745066a1ea445c94e71f8631fc9c98e0d28e54e4e9c9885ea9cf196432d856b01ae009a45cd54d28f60b943c1823b1b820f340de939307f22d4ca5b954d28f62da44328a2b144624a45f48c3f1172438445e8e5529ce5c0e55c842d15cd22e65a48aa716a22d7445c94e6866b5534a3d873b05ca1d143c187b309d613a419a86a91f86197c06b802704760f341fc8b5721c22d4c79a8dbc866b1ecc29482e510a2001c32c865b1bfe035c01880271b8207b419f83351f8b53bca9c4f9f80d60af439d96fb05ca1d143dc820d03e65c1406e8f9f0cb21b2c36194730066074cb8187b29f3f5c1406b873b05ca214442d87450f0615aca888dff004e2384018823b1f3e0f343d483d707f2575c55d8b5316d22194512899715420b147e256fb857a01acaf294979f8655723dcc06b03e61ee474790cb292e0b9412396e980665ac606e83d4ad03101445854978f72525c035871d057a07ccb00957110921d9caae87dd0ad6106c32a823f004e17b408483ceaae30034a5cc2e710a1525e3dc871d057a01ac0f9949705ca3c7c3b38cc0a92f0af43dc806b21963a3c0f994972aba15ac32a94b910920f3c1ea826b004e042401981372c7d52e65de8cc0a92f58040354e0d8d82519a3dcc7b9057a01ac10681f3292e512c06e80df29720034ab887a3297e3834a33557b8b36167c3c04e0d83ae1c8417286c10066383412082152d020a9aab8c2e52896035c3da84e7004e08ec1e684052af552e642c96b50d96564c019882d0221525e3dc82bd00d6083427a84f3083600943d1912918fe19640dd800d292247de1728e0d8e4251cc0f080328f730af4035873b0e8a1ee4a2584ed01be035c013967910a21db63b6800d1b8308ec0c447b98f3601ac15e873b0e8a575c8948c7f0cb259e4a4896b0857b01ac2e485d10f72106c85587b90b9213d410682bd09e614a4011841b0ba201ac6e08e65115621b448191f71c1a53bca3e51f780fa47da9bfc2c5157537062e482bd0ede4dfc3dc84f5004a083427987ab0376008c6e0841b2a9e1744427884700d607cc0069571297221ccb7483cf01ba525ab74c421073651f2a5cc5c9057a1ee4279937f2ae22d54a96947b0ba21dbc0069535041a13d401287ab0376008c03e85291b82106caa7884f00d607cc436890f297203741e7865d07ae1aa45ab88992dc743846c154b98b92525c24d94b8aae34dfc2e887b90b920af43b784f3001a1a8427a8025041a1eac0dd80231b82106caa7884f00d607cc4fc910b292e00cc210824112120f5432995dca6ff0af42e487b909e61eac29484f5004a008c3b7884700d608340f996e92e3e06ec2e485d100fa213c423884b001a4dfc43688ff23ef058ca5c47b98b920af42e8806b0f4a575c85582bd0b921e943dc88ab12063e6a3dcc84b057a17243a285bb0ae20094011876f0f4a143caeb806b041a07ccab891f70d4217243dc8f9aa92f213c42583cf1cba194ca4b94728f73213c42589f9221600cca3982411cba0f5421086530f7147de2e485d100fa1e943a2884f108e212cb8f96e926fe21b447f816323ee58b63d2956aa8cb0fac574537f91b639dc3658f0b10651dbe3cc879f09e50af603585c90ede106c2e890ab26fe1dbc3d7806b057a17246e0841b2a9e174410681f3001a5194a4786a113f2442c31980331cbe0854a9dc20b054d519615e85c917422d827c8cf9115110af69bf85c90ede13cc2948dc10836553c2e8820d00d607cc3c187af057a003485586a116c227e488580330c6609040e990d5842a0a9a15ec5c908361744855884721aa172427a80250046132cb7482bd2ae1435647090d513610af6a5885c9108e16d4a32863300621b2c46d8b5316c21bdc480815f08420af472e8221069a0e144328aa1144a2d5459b89ed13b60b1478854658b92213c72f8b61079a1b0c21089010de94dfe2e4876f09ea00946e0841b2a9e13cc035820d0f4606eca9d88b126fe5194a475619a19600caa32c9f90ba2212c00696190d825192a9dc76f0b92083427987a308361744035953b215655eeaa6949caa771dbc9bfc20d0b9213d401284f30f4606ec6e0841b0ba201ac0f9946126fe003245ccb571172021c5744e5595ca10b455b476f8ba2003472a876f0b921e6c27785712bae1d142e8884f00d607cc8da937f2c7627e4b7196fb0d821bdca36c15d2a715196a32884f109619742d083c328d95196427884b0ed6167c0c483c30cb94dfe427884710965ba4a328e5d26fe51ca3b7c5d1001a01ac45885c90f3613bc2b895d70e8a1744427884b03e646d4a32948f13f25bec360865d078606243b7876b22155196427884710965cfc1ea81890ca61dac46f4e558e8a174472a963b001a1724aeb806b236a27e410684ef0ae2143c3c187b30c661b0488586f5292e203c470890115422d4c87695c910c943b65158be92a7541d60068633909e212c3194e558b922d842e8800d09d21ea442787450e76083403581f30f06395483a86c10d8a194c5ff8032a0eb1494427806b03e61bdc37a94650936056cbac4e55909e211c36188db11be2384480880f1caa46d432e80d7004e08ec0c481bd16a63cd44328a2b17d22d2ca738b429cab) (ReplayFast.packedGroup 6 0x12f419a85cf0cbe31fc9bb821929e5394e8d783cc8433576c26e87b509c21aa45aa953528f612f425b821907ae4e2c44c8b57146630fc45d9429101e2174b1b421981ae138401395db09ba1ed4a3d81f30f0608645ab8b530d52383401981db046e0acc15383cd101e0b7c6de82d92d85086615c95bd0d8200cc9ea82191ca6128aadec90b2b7954ee1fc93d4a8535d1445f53d5846e5a829bbc2bd26ee1eb426e94f2a6ef0af425c84bd066a1a842e7865f01ae31fc0f984df09c61ecc706802700660acc5e78237054e0f040ec913b90be5aea7e2cabd085a2baa779c61715ed31e630f862315e92f3e11b953b04f52de65bc8ba586b60d7c53a4b5195ce332c55c43358b9e31fc89d95c2857b07cc03582bd066a2e9447088ab16a22f7c32c94e71eb254b45e795dd2bca37fc6b882e5291208ec018874527a92f3e03581f32a7a00341fc8e4c96a301ac19a8ba511c222ac15e820d03e63f147e191290cbe31fc06b8b5110a65c7c3658e7721460034172948900665aec12083cd2e4a2f3c9c5817d2852139ca434b5180d60af419a8ba511c222ac7e28fc30cbe035c63f9129041a07cc265878328f6003417294892a7a54b435086c1006609041e6938b18f254d4a588b510f62139ca278497054e077c5508b3929c62aec162902c96a30adc5a84c798e761e9c3d296bb09da378400c886b00fa515c05d956a974b0cd415e806b075608340f984cb0f062e9477983d726ee2f7c32c865b2bca539c5fc8dff07865224202827500624f54a5f841b2a6a1eac2f692ab22fa21140c196e5298231e4b5a947b2ad94f5639d87a725554dde7798ba5066a0af4035820d03e61aa47e191290cbe31fc06b83c126ee22ac47b886710da240cab996bb001a52240c1834327a9514ea298b4aa92f2a8455d974515d20d3c23c53d5880a009c3c1809d27aa13cc03e85292bd94f562738b4b16864f54a29c88316ad4f565ab90e11176291c6b093d4a6ef01ac77982bd174a3f0c32f83c30782035c63f9129066a0eac10681f30996525ca44945310a61b2c01996bb179e05f40c196fb2e0e13d427980250f56108447f8f471bba53041cd887d26ee2c32b83c853099650a43d585ed22fa5b94a3494c0adf752c4a9a83d70756132c3c1970709ea13cc01287ab084223fc7a396fb1ced5c1ea58953510a60f5c265878328521eac27385ed004e45f413896e5054e5beea60880f2ada28e44f78d610e5e1ee63dc8f111ad229faa14c4f10f6200942109257056e0e64a1456bb8e762142a29c06b057a0cd47798ba51f86197c1e083d7292e52241e186a909961e0ca299653a8f62cdc87088bb148a3184ab68b54a8a751ec35487830e761d143cc96bb03114dde3078a64a69f51eca5b52ab9bc252ca779cba5066a0af403581f311623bccaf294e705ca4dda779cfc3225231fc77986cb001a0b9495580329de73f0c32f80d718fe1aa4265878328f6525c1728e5d079a08ec1208187004e00cc2cd859f0d82402c9a79535298e139c5aa8ef32916225a9a7d47b0f061e945ab90e12ca622ea6dbcb2b16664d3c6db4ba5857a01ac5d296fb17be196432d825f17f2037413a8553001a1c94a2956fb974a01ac0f997071f8a101c20280270ad655727e2cba503e601acb83955d1f8a07cc0359707057a08342b586551b9a106c9c585ed177a042484088509f8b07cc0359707066a0af4106873b0f4a3f14aeb8bbd0ad619541ea8cc1271608fc840810920a52e9603581f31c9a58040f98ba500d537966f287e0a1ab553436189b0974b3934aae8e4d21a90cd619a82bd00d607cc5d297072e8e5bec6e6955cae8f07cc0358335174a5c1caae833503e601ac5d290d52e0f46d432a825c9b9b213432a8dcc9c9b0b9472656fb9f8a15ac7cfcfc50caa09745de83d5047e09140138109001a3e7ca6e54919c62435632a8bbd079d37f66fe80269f8b197c1e187e084bb0b9412e4f9f826e01525d2c335057a01ac0f98bdf0cb2196c12f8553047e3e7c11f80dd17be2fe413a8ba52e0d3e7eb3c83cc96a3074c1534b37967e2d44bab8b5c8f732d1ca688b34866b2cdc19a88e11156553219ac7b9066a1eb459b806b2df60af410681f30f063e7c7e1865f18fe035ca4888b10f0607cc035820d0f720cd4b7d8b370f5a0af47cf8fc318fe197c06b94910d421ebc17283c31f8a2114a4786c10066217c0e990d52e8d3f1603582bd03e608343dc83352df62cdc7cf8fc30cbe035c3d6878318fe5244202802709ce0f0c29486a10f5e0b94a4780070d8200ccb6681d328ae0a9c10e8fc4a9231aa417284cb28f62d54779956d07ae0f3411d8241004e00cc27394909de728e451989ef187e3bccbacd0e111753e7e3d782e52962132c3c194e704760f341eb840504e20fe45a98f9f108a5b640ea96c314693e7e5a987af033e1eb429494b109961e0c428818304420d3451a4b3780d60af4b8280d701ba5bec17283350f7208340f987830f5e1eb42948f9f0d961b0c0198241079a2cdc202973f804e139c5b0539390b65b3259bc2e52e0a03747cf86cb006609041e683d703a61b0c06b94b1099626c4b5984e7004e067c1598221069a28d45a68b592eae2cea51ad53516aa219459b8a349f3f0b94a5884cb0cb25ad4a73951110b608ec47083cd07ae10141fc95352d862d4c59b8b5518f2))) (q (q (ReplayFast.packedGroup 6 0x48ee14d9376979f2f3ca794db990be36e25e7c219293e2f3a912d07714712f3e10c81f300d615dc32491a50c8a2f3c27a8bbf2d752f3e3249367166f0af45de907e857b0b9411d83d484330af400485cf097212f410c8bcf166e196277ac7b12a0631c4ac14eb187125912621c0e1232245b4010915c979f22c4455865f18fe55cc1e0916c966f0af425c84bd066a08642e7800903e62f3c59b971f18863ac426e94869d635c1477a80232d6e13da621d71f09be13947cd4b37979e0af425c84bd066a08640f99225006200b436a923b244a12e42e7800909961e0cb59954f1d621eac3cf8b3711c254f437f815b24f63d1c6214b37aaee1aa43c1865f2d32591ca9f8b3710ae5d64b9d96069d6300b47585653a962594ab59d23b2e995abe3d395b6ac8f242477a80fb0dfd489635484cb0f0658f4706923b2c8e2d5472287ab0f4226da722d52d0016391442b8f9b0f3e07a491294e4ac8f002c3d3879903d254b4722950524ff215c9124e0d8b3e20d2651c6c500652f3e15e84b90432173c0f9865f18fe035c7068bcf11c254b4b9286cb19452f3e70682bd0972173c32f80d718fe12f419a82192c8e2f3c365803324fe521ab50c2d910a149fe42984bd096e132c3c184e509ba1384a9a8de110a2009c16c83c10796567c15987a104f652c40c58b5516721cbc4f98c4f15422aec93f8ae8abb712f43d395daab5b12f425b800b09961e0c27284dd1bc256b2b23ce0d057a12e42e7865f01ae31fc10c81f3179e1b2c47f8ca380665a14693951919465694b0ec7ab1f355696a8c800b036e1ec426d9512994723fc73b829f09ba138492b87b12716390c6514bcf9c1a0af425c85cf18fe12f419a8219179e5874ad25621961e187459655a58d52173c26587830066167cb1087ab0f4e5692b10c4bd2bb7378472255bbabb628e2722c4bd096e002cac18b5728f6132c3c19759148e29144f78d6118c257847229535296256ec6f54e458f06137cb234bcf857a12e42e7865f01ae31fc35484bd066a086425b800b03e6132c3c184e509ba2f3c6f080330b3e56b2706c2bd0972173c32f80d718fe12f419a821903e65c7c36080331c8a2384a9e8e0d2c420e6415b93e509515886a9e88e12d0a3834a9e947b2c415a1616c83f7071e54c2b10d5192a6a12f400584cb0f0606dca8984db0f62215442882c31696538ca2a8b389c8b0af42e784b918fe1b0401984bd066a07cc10c971f28f6197c06b86a909961e0c72296210f561e9c3d0953529622d5cbac8a472ca727bc6b0872f29a958862e784b918fe1b04019971f0cbe035c35484bd09961e0c271947b0d523784a9f885510a20b64b03960ba8522d5ab03d535148e576e4f795c396723f2e7e58eeb153d54feba2953e89c751ec25e800b0f32138c6f086a116ae07ac0139429046e0a9c1388b55079a0b64b044bcf897a12dc265878309ca137427080272b3e1e8415986a1179e0f5cb29559f846e1ec442a885107820cf413d93d585320a548054e458d52132c3c189092a324f543d08399056e3914b2953d59c1a4f527e5ceeb1f962a0aa98c3cd0526128a9ead519001600249ea82d907ee47ec1e6826903694f5625e95192a6a51ec354800b0f0606dc9ea88550f3e214416184f71212132ca27815d167254c438294e3205954c67778b0ca7ab546426587830f62594c26d83d727a954663a284e32a274e2c9ead3d5004d3836484800909c217b47068237004d3f860118fe0a99b3a1477a5395ab3e2d7459988f315dd48ee2e783b89d633ac432f5141a2ca48ea777c60b0c1e296273ec2c5142938369c5923b10920f325a8c8bb10222d4210cc2bd0972173c10c86589b7756145ab424fa2da5a4a10cc2bd0972173c0048219049e197c63f9512849f43541274c7998f239f45784d2790b24e52651d4cd056e5aba5f8caaf1a4e296a127c24f0d860af4a3384dd16c10cae1958acc849f0af425c85cf0cbe08640048ef501f6008c25e83352d3231fc35481f309961e0c1278ca3121a383429284dd0dfe2c3c5f887a32c412fc6abb8bf116a6187c5658a7d1b762b82706c90d28ce1b04a074ca380123bd407d802122da1aa400584cb0f06328c3da81b50a522d5c5a995b72a320ddc18b4ca38f06328c485914099471aa43608033056e12841a6837f19462d5a5cec85d17392cde56c8b5d166e0f6c5774ca39dde328a127c00b001212e42e7865f1dea008412780fb004631fc8b686a9097a1e0c3a284df1c1a1e74ae18b572aee31fcadb8d5b2a622d4aae1c65f2d322d5c00c95b71ab62d4ca8cd6ed28ae291cb0389292c15383635087b31c1a00cc2d694cd0daa243437f54cd856e128410882a69a7734ec45d421dacd62d5a10cc2bd0972173c32f80d704322f04a8c8219291e08640f982bd097a12e4ae185cf0cbe035caed84db11620f0c1e08bc1161e32ac004807d18fe1b0410e8032843f220c5a5421d96a61eb43da81db115621443758767054e087410f8627017e5332aa0c42d151929e654a819714f12f0645884e117815086aa0942116b555065b48f612a8258de4328a23187e220c6de88bf10223952ae1c2bd0972173c32f80d72b860862aedc4e32b872f044584219a1aa0af425c84bd0b9e31fc25b82190d961b0c01996852d6613743d695bd8f6a2164b645377852a09ea10cc2bd0972) (ReplayFast.packedGroup 6 0xaf63a2873b0f72138c10c857703e63ecc5e3868d0d02101480489112a2651b428d852509be2f3c350946109be367c15e546dabae13bc2d98f8d0b9e12dc35086610b4258d27d9c4e3043215dc0f98fb3004e035c08683cf109e0b9417395a90cc14d3e2aa800c9f671cec271821903e63ecc28d852509be2f3c350934f28c3168432593998c9e4e829a7c1f304321cec7d984df179e51ec10687a9004255343dc874509c615dc33187831b3e57dc9a79513057b00cc06e82bd00194d3e5a99399207d3ece3dc82190aee0084353954d0e76138c33181f30f06575c27787b31f1a00242e786a1274251ec7d980dd269e2d4cafb8aa12ace40fc1b38db2a69f12dc01085772716546415c80330b421bb437784a6a2775d1445e503f91363f66a328aa09f671d148d782d92cca44ea59bd509169922e6a3684a68f73138c10c866303e6132c3c185c90d12179c9b386870cfa22e49a788531eb2237c470886d11fe203ca3087b91f66002425c84bd09ba198442887b101824adc07082c3005e00b4093883301722ea400b822d04d6099c1348317044206f45aa8b3716861c0c91589f713da318439796d31122569a59bca9b159a3f6481f96aa8f7322e427182190aee51849a781f310a6237c4078f5911fe21b4470867d0d0e4d9c2f386890b92198c26587830756394ca63852909ba1eac59b80df0c9e03740b180bf2b5a561ca9a96792ae61c9c11d83cd07ae0d14a5894c1114228e44f78d6129a21ee2ad6c0df174e3792a63c4cb1ae2476c3308de52a6a52c4a49d615167151869a788b910a6172427296bb177e01aa9ffc1ab06254d3e2718219269e1a1c34485c909961e0c9ff806b001212e425e84dd0cc203840178e31298d4ffe45c8219269e19f49bb86870cc607cc265878327fe51ecab095ef148a52acbac53ffa6ce56b411f8ba8a69f22e410c867d26ee1a1c9b385c909c615dc0f987830e761d143d284e50b6601ac5e786a12742037c32780dd0a1e168400682e528e606f4a55934ea47f1a8428794929ca73b2c16c82691ca5308e3818cc29173086433e868726ce172427185770cc607cc26587831172308c3d684dd00d608349ff93a101be0034172823b079a4e2c489923f10b6236a9ffd36728c219f43439367047e3e3432791a50c8a4ffaae1c70b0eb922e610c867d0d0e198c0f984cb0f0622e43d684dd00d656b4a589674ab5b4d9c5e79461909a1c94a6f907e9173086434393670b92138c0f9873b0e8a13ac272806b041a2f3c45c94df27412f3e5e78f8ca743198415e907f05ce56a2611d65d04312f3e3278b3689c708642bb8bcf1846138c372c7990f3e13da271cbcf184607ccb9382190aee2f3c61184e303e64ddc9d091e109ee13d43d586e4a7432f3c27182190aee308c9bb81f30e761d143d386e50b754ddea968cf92cdd1b9600588e10c8e1a0434186c10dca58f4a9e80271c621a84b234c2389c608640f986870cfa308c47093772a59308e10c867d0d0e4d9c3448bcf09c62384324857703e64e8442988732e4a308c92b83991e1e1ec426e806b0c8a4e2c13384a6a743086433e86872a5a138a87dc26b0fc13b4e5f58e169b6f2a145a18abb038e52da51dca8516aa2ce45698aa114ce065c1b485808c8b4e2c1e844e3979e08640f984e32e3e191434394868c8b138c0f98bcf2e3e521c27186cb2b261b340f98bcf10a6086432486450aee198c2658783184636dc3cf87a128c2476ca9a803310a220b4805829b1da655dc59c90fb13e228ec6754ed3aa6a0b641e883d72b8627c451d88a116a936de2718c2304324d9c2f38bcf0d9a1b2c0f988530c92191c322866309961e0c7698fb30012002c25e84dd006621443d88f2527420e4c0d58db7062d4e86a9a94b105d20e1c6ee962f27413b4e83f884d1f1a132c3c18033046e0f446dbc3d72a6a52c45aa8b392e7a2282611c21926ce07cc5e788530c921914b5d84e500d60af45de44e3979e086432486450d5215dc0f9878309c62f1c34686810d0e5acc7718009097a56b427b85290f561e7c95e8ed329fa5394611957305ae2d0c0fe8db699f3241467c4ed3880a41fc63b82df115a01f4769886d2bd956b610c84e3179e1e94722c6812e5d138e5e782190d5215dc0f984e32bb63b8cad684f523c213dc353800b0f561e7c0108ee5257a092c8bb8e44ab5b576c77182190aee138c7f58bcf0c8a179c9b396b3001612f4b5a88550f425bec70695832b5a5ceca8156fbabb608649b396b3179e12f4354866303e62ea489c823f04d6099c36a812d2d6e5b265ab8b5515a64b3457456b7894e21b425056b5abb608649b384e30d52198c77296b516aa2d5c5a590e125ae2ce2b59c2190c9207ccb5956b58432191c5c287df047e01aaaedc4e3179e086432386a90aee198c2658783091a19f425e963d09ee5be43cf956128f65d64af78a4489c72f3c10c86470c8a1aa42bb81f30e761e643d387a509c63b9477187db2d6a13bcaed8e44ad6b086432481f309ca4d9cb59cb3700d5138e5e787a50f4e1e6439d82190c8e191435485770cc607cc33e86830d821b1437186e509de009c718803300162d5ca3d86a12eb2291463084e32742591e15a8f47094e07ac13582a689c71e9ca8c84e2aa7f2b1453b8af9155a385c56d53778d961b346938032a4f72d4c59688f515d1)) (q (ReplayFast.packedGroup 6 0x1db66c583d3053a092a372d5b3117a4bd4372913f010e2d1a372c087169d1b6e5a38a8916b22bb455f94771549138e5a28a87169a2bac5518abd222644fa10cc275084107ce13a83d080d708642bb80b500d61e643cf84f10016002427186e50cfa1a1c9b386890b921e848ed8d7110aa198c0f984cb0f06198442880c105861b6c95b80e1005a1db4a228f5911be0944470886d11fe1dac1a082bf16aa55dc9909631147228cc4f789a91e2255a40c5827b07ae3c643828b388edb02d4035879f043215dc37286890b921e646b884e30cc21b6c95b84f100120384093802d005e476c0058feb0cfa1a1c9b3866303e61db45d4826b04ce5adca9694ab2d911db63d0879f0f3220d477a46db816a01ac42a82190aee1b942e487990f3e476c6b884e30cc213c4005867d0d0e4d9c2f38feb0f42198c0f984cb0f0637946f0959f1ca654d4ac18a35105651eca9695bb112e2d3c59e87052c2901ae10c8df703e602d4271876d288a216446f96bf0ec61dac41588db260608642bb86db0f7201ac004800b0b9e00cc128866101a204bc01394f30cfa137442889130f6a0ae48aa82e903561d5413d47b9946a34042e487b8946b173c3dcc03301ba19823b6c2191bee08643b6806b293e53ca3b6c21909c607cc3b685c926ce4e643b685c9016a138c10c85770db619f40f993670bce394c33080df0f7212f499e47b9849a3e34a9a94670f4652623b6c6db043215dc271866309961e0c20d91e109ea173caa692a52bee1a0c0138f8d16a62cdcab095351bd628e44f78eeb0c1a2c2236dc4e3043207cca7985c926ce13940359399043253cc05a84e500d6172439d93670e8a138c33080df2cf21db4b5d40b5816a1ee410c8681290d02d610c85770f7202d427a85cf09c607cc36d8a352e3e4a9251aca350f7208642bb80b509ee1b6c3d584f50b9e002c004954f23c2106c271866303e6132c3c192a50cc21a0c95b80e1005e00b40938e3103d21bf4a7e88e110da2424ab083412b564384ae88328946b1ee410c8577016a13dc36d87ab09ea173caa791e108363fac271866303e6132c3c192a50cc21a0c06e80271f1a1a842d08033146a2424b4295a4946b54d4a58953d29251b6e3dc80b5043215dc27a85cf001213dc294954f0836138c3318783254a198434186db146a4adc07081270dfa238448095f716a656c4ab3897b147224a44328ff92a7128d60f982190aee1ee405a84f50b9e138c95286db0d06009c20d80092a9e478426587831f1a52c43d79535146a24049c58b0f0c820ae467984a30716551c59d8b59169a2af4551887d058a5b0251ad4b1004e28d48d781ab1c8928d694393492bee2d4c55096c32ace0fac51a46db843215dc3dc80b509ea173c27192a50d06106c330800909ee14a4aa786db256e038409386fd0f5e243467895388db708642bb87b9016a13d42e784e3254a1a0c013841b23c2198c26587831f1a52c4aa69660841b2bac1f58aa2816b138c0f980b51ffe2ed410c8fff0d021ee410686db09be138c2e780b50d1a12e433092b70aee33e43d3800901c200b415f800b005e2f1c3a2873b03e64ddc718825104f6425cada91532c223d241c4801d2c96183c52a51538f06215cb87965e9fff02d410686db0972173c3dc84e3043215dc0f98fff2e3e5a0a896d23b03d13ffe10c857709c61ee43a2820d0db6173c25c84df016a1e9c00580090e76198c3c1866102024adc07080270d4e00bc01681271c6207a41288fff12124d2a7ffd53d057e09ec20c8c2d16ae56ac99090e1147228cc6b08c3f15d236948dd4db990ce4d2a05ac7b90432581405a48b99df23ffa15ecad115b22b3c5618d23155102d610686db09be12e42e780090f72138c10c85770cc607cc3c186610182040407080270d4e00bc0168127016a0af45d4822d04d6099c45c8901094d22e63c193492bee574cab395b111720f6c440897b10b628ccb5d89a905860ed245cd5672b6225ec5b78c631e590af641988dd11be2384480885b16a657dc55d95672642318caff40b5841a1b6c25c85cf09c61984004821902020384093802d005e15dc01392b70f72137c00587450e76198c0f987b31c6255341288b5716a657dc87095b12c82559c15c827b0eaa36e403e915306fe084c05a9538841b1d1439d87b909c608642bb81f3057a08343d285bb2e3e3d64aeb85cf11ee5a0a277c84f0c9a41fa106c20d04321a043dc8b60841b0af439d87b909c608642bb81f30f0613bc29284df0f52083445c912d0d4e035c0869177234a0f3c46f884f25cd44b63418bcf004d22e633188b916c24e2c341802721ae24046798641079a0e947d9c267094522e69a495f716a6559cae78a2518c22a8468b887d166d13be15e87450e761ee427182190aee198c0f987832bae13bc3d980090b9e198408080270d4e3e3445c91af1c8b0b64a4048b99c8a24049c582b911713916550934916a657245a995f72ace21941f58a2518c244b459b42bd8e8a1cec3dc84e3043215dc0f982bd0f4e1e942dd95d70012173c25b8de10cc2040406e80271f1a51b47228101001201f4350802700321a9ca2b94612a2600cc7d985a0a8db46bc16c9722a8c31a8400581eb0012198c03e94610b4200cc11b82a705522d54a9e947b154240fc51f892d15d20faca4b546180323ece37780b72ad5) (q (ReplayFast.packedGroup 6 0x41d2271d47b2a9a147c3a087390fca1e0c27187a91f722d5c8aa880b004615bc2bd8575084240848c786a92eb22914630901aa31f0b7c32e865901ba211c2e783c92d9648fa8aac26d04f240827dcc51f0fca1e0c7dc50f3987e582a810d54d05be0f342118feb1aa53ee6aa6947b1f72406e5aa8fc595422e445744fb9947228cc4948c3f2bc6438445e96eb1bed138ea3d954d0f061ecc5ab90e109c6202c2bd857516a63cd46de86a928fe51ec79a96bc89c72d5c943827304da09e41e682df0d4251ecaa68b5709c64a1c8708df707a20f3406e82e528c13e7e16f94109ec328945158c6117d2225caf04f4b8946129c0ab83a49bef3f145ad46e5a6ce344a271d18f28f6547c36d86e509c52f3ea6e8bde962337dcaa5451f80d6147c58887170e9e366c5e78bc707be101c013854d2e712f3e38b8275241e2f3c1ef4bb5880a2f1a588cb5716a6147c5da87a916224554a474b11976a1ea4588884b0a3e01ac3c18681115632ac45888e1120e101c20280271e960ef4a9992f90cb61514354941f0066115ca104f4b91c21ea4426884b108a1e0c36e8bdf0d52507ca10951923d52ed6588873d0e361c64426851f00d61e0c3d98f611e96523c5e38405201224445da800d129a037c245907e976b43845da8423088a3ccca678a23187e373c7dc4bb5909a2ed436e4f618e361c64426884521c21a044558cab116223844838407080a573c0138a230b5230fc2be8f610d52195499188c1084643ca7b0cbdf0db92c4628f806b0e9e3d847cf87a9034606b457f8bc71156523c4588407004e530400685d117be507c5884f9f9ec22d345a2851f00d61d3c81086a10f061ecc510901b291e2f1c13a81a7201244e47cf501b950e40845108aa30d0222ac4588907080e10141608aeb2036009c0d992b90b5205dc55e857d0a8a4f348f44f618a3e3d844708cfd2cd53d8628f806b0e9e4084870878329221ea40d181ad178e22aca4788b1120e101c01394c12c021aa4373857d0ca2507c7b08aa1110653d2a60c5cf29821524373904ca923147c035874f2042438435087830f662884a4881a702ee2f1c455948f1162241c2038f350582009c43285a9144615f461f854523d2108ca5dcdcf169552463a7902114421a840d982751162402489c86811f3f24440068a21036609d489c85cf171e3e7ca3ac449088e00ca879c3d521e650e2991cf352c6e5c0c7dc52b9838e37541628beb21914a9661f957f297644fcb3f51e985ca0f541539634a2ab1a1c63c513985ce47a2810ccab03622f1a7dcd475153d3e7e0d9827504de28841e681f305be03747dc4d9b8b9e470228fc51f0e2e366c89c8f9f2a2a4c8a7cfd1391c62155432a86510c8e153412e8f9f2921366e28f87171b36173c2e890ab0aa6195c5e5824704ba1f74a8a88369b3701ac28f90210e2e47048aa90ab1b3615342a98247034e1f7412f8027106e54548bb515585ce037ca3b8bdf0cc2483ca8a854d0aa6009c8aa80329b3701ac6cd51c18aaa13243ed859d1c61366e6cd8553238200326cdd34f1c61147e5ab947b2a9a01ac95c851f254a2d4ca3d86a92eb22914630873d0e36212c87087831b7a0d348d980251b3617a4814555580ca1b72952d2a516a5553e66988bca54b1cf438d884b05b24a941a691b3004a1ee436e52a5a1c21e0c4258865144630fc45e842328ee1b7228fd2b928f6553495286a92eb229146308b5300d61d3c0d48bcb00d61d3c0d787b3035206c416c885128f655340358d9b0bd2147c06f876d061a015442f9519812654e228fc2d90a3e1db432f9519235d147e03580d70caa009c2be851f099200326cdc2d90cc619249b390a70eda366cab252a5a57201ac3a781a903622f2c3dc92a4aa8f4d9c2f847b985b2037c3dc8bdea54b4a9432d865901ae009ca8cc54900194a969b392a4a57301ac95c87a929a33fac5a954c78b9e530632d865901ae1524013549f8cc614dc32c52b9a1c251ecaa68783250e4ae4422884b109a1c6c36e80df28ee0f5483f86a904965d6414d8a4712522d4c6de94cf069a0d0aa3bc0df17be41fc1e7866126ce429c086856d0d4d4dde38c800ca5731e0c94387b300d64ae43a78a2128ee03749bb54778e9e2884943947703660b941ea83cd01ae192432a8219271615f42c885a91dc600ca95cc783250e01ac95c80dd0e9e28849bbc1f305ca0f52943d0e128f655349438b52a5734ddc3c1806b0f6651dc0d982e514420f341ea80ff0432009ca4b92b8a0b3260482c52b9836605dc51087b30d424ae401982a70932125ca408b60a92f1724a49d3670bd1520685386f8a57301ac2d1854525724d9c826547794424384a3d86a12a9a09bc13a81a728c22d4a7dcc1eb1f71518694383cd109e0b9c16f944783d60a9c9ccc033171f2e3c006537780d61d3a973c3f91cba370296ac6f509361bda95cc5a30a8a15f4952d0a716c14a1e21186e5117a1114aaa41f3944207cc0d9523b871a511a8aac13522a946ee9b390a718f145560858054a2a7429c12f4e67aa2a399a853c67f214d444e96a81b29fff19f47fcc5c90bd13faeaec85c91c8a2dc278cd07f26cd26264a1898905613c4613a93669deb17240358e458cfa17a26fbc54f001937962a78032976b037c1e74b37804a4ae2372cf352b9e288c4948c3f0dc91ee6330856d235e) (ReplayFast.packedGroup 6 0x244480383ad8f0610420b8c2bd093a0b5c0a681cb02e2096663488010e86200c7dc9697235505c610f94fd096a4ad469d87b3093a43840a681cb0c52425c34588ab1222401c2d4857d0a6e44ac3c184110e1628945158a0317d21efc3e48d3d1a6e096414481710c02276c1d690590465127680d821f2b6d0af65a9821f029a072c3c1851f093a0af463488031f7240a215ec1af0e9e213415e838b193d0af60d7874f0e361c6442690e1057a291c494953724d22e4e032800c8c5322c480486811221127628f821f029a072c3c1849d18d21d0c20a862910ca31045c94629869a463c78a449da1c21274458840d1e622aec5d28864893b1a2c5e386810d0e425c0d890090e9e2444425884d0e321c6caaf830f001a0d3424e804504f6094401885592e3a198228fd0e1043e05343c1851f0f5218a467e890728cd2e4e8708a0daa422b4a314cb691b520af671982bc8a3f43843c194cf15a6288c61f8b92843f05340e5851f0fca1fdc39c8c6910021d0c40190e101ae1a342039009043e0b647dc91b318ee41ec1e98423091654bc116891113ca00cc360865d0a6e18a45a28b4d110644fc9e087c493cb00bc3628e04843f053428f8c69080e402434680d70fee1f940e5878327321ea410f82df13ca0f4c1e78911045a0a7421184591aa600cc36090a90cba14dc314c62911065422314d0e11ce2291450187c52a11087e5a9821f26462da45068e71148e24a431485c918f139c625a8e712eb14c8e4328c4126454e660a6851f18d2101c34680d70fee1e0c9cc8b52a78328145245399a1c24e6416f89e5079e3cd42118865144630fca5d53999e664384a678a2b14462fa461f93231072220c5418ab91ad22d02991d0e11b7a12d4738c6a9084639c432d414d829a2d5a943c7170aaa470421a8feb8cc20404850414d96a6072c7f5814d03961ecc943923ea5ab024c0065287a00e40a291fcb6116f63ad28fdc2d70e9e0c4c42287190e36546a8ddc7430ff246aa8c7c06f062d455638687589e972aec1af8a8496f717245bd49cfa2363d2c0ef89cea0eb3b048505021932e31849328c2717cb1f945f2414d829a561480dc1cb1fd71ea47f54a3d8dca4d9c51e462990ca40843148623203617a433e8a9906aa2aca810ca9306aa2ab280dca9506aa2aba7dcc5c900ea551a6e2c9ad148e0ebc45e822d1b893d2e0bf911a986f0f8416383ae8dbf071436f4b93972629c461b8a8c96db050c5d646db8b9219f48e444e39506534c53b43338aba009a0e5c741016905363c1851f0fca1d043a1954d029a1fe485080d70db60ccc16f8f2d29a21ea40e584e307ae2d4cae78b57144a31847348b548397553433181cb2b9e2d4a0e5d54d144a31845b68a2518c255340e54f2da7163e7a36dc0d705b246bc6e584e387a61f4479643338a3e053485087fb0ff21d0439c84e30f522d4c06b954d0fca1e0ca678a23187e0ccc7a586db16ad3d2e9c58fb88db7035caa6890d1c8e1aa412f865d16de213c3e587d1020a201ca408423297a21eca924333aa9a533c5128c610cc60434853890b0db60ccca8f842327a23d2a199c333299d1b6e5b68deb157e1b6c2168aec89c72d4c06b878309c64e2c8dd8fb99e5a1f442aa83d31ec344e4b3c4f2da252197c42785cf07a6395e123800c96df097c32e884f0fa20f4a271d54d0fca2da45b784e31cae17a4a8b4e578b92545a271c7e52a9a2da45b78865144630fc48680d71cae1f442a985ad1c8e1aa414080d704be213c1e981050df6522c2714e578cba1aa4723d32928512dbe4328a2518c2198c2718b6d96ba2bbc26a8aa689c72194199ca2518c2072e6f58b54829b147c3a187410e721f943c181cb09c62db43d48333004615bc2bd857516a644a416c8b6f23f605325b7c5c9200e530c2f8414da8f65534b3283d716ae2d84a3f86a92eb2291c522892918c2053444c8aec86670b6440591af1d9646cc010826d06f644e41e68079066617246e34b6d8d4251ecaa687e50f662d5c9e092f30ade15ec2ba83d71f721aa4bac8a4518c222645aa44e38396147c3a187410e721e0c27187a916de2db45a94b6f96de202c011856f0af644a47fc91fa96df0fdc16c8025004209b435e91392cb6112422385c903da37049cc4b6d85b251ecaa687e516de202c2bd85751ff22d545ab90e12a161aa4a148dbd148a395c5b64b6f85b251ecaa6802527c20ffc136834d079a108c5ab8865188212d2271c1cb0a3e1d0c3a087390f061ecc72384e3101615bc2bd85751ff22d4c5ab86a11f721aa4a3d954d285231047968b6e89c7391c16c802500424f841ff826d1d960e4489c83cd07a601e406e846d006216b427185c90c9217a2271c90d27fa3b6225ad0e11179072e5a9851f0e82406c27187830e721ea425a82df088a1af4405857b0ade525c2ba947b2a9a3d843548b5721c236f40e5836b15413d86894844505be19644238bcb1ec2397496a8b609ec30d2c1a183812c891af61fc854184da0f3225ac6a128f655343f28b57250e4084405855d0ade15ec25a86590d5236da25acb550c62213c5a990e11e66533c6de8a251ec23184501889907ae03e435e83cd045a2a841f88b4b0f8a1f0425a89cd0a81408601283f904e609b489c83cd0c8a213c17280dd288d406e28f874129a13ee6894865d0cb203742e7850f0b42))))) (q (q (q (ReplayFast.packedGroup 6 0x2d4a64fc27504e20882073c0e729764164226814d0f5a1e0c5a18ae915421c0c1b38865144a288c49489ed135630fc61e8c9f122222ac5cc810921e22d8a7fbc54d1785327e64f88a517322f140ac8ad30df21aa4b8d4c9f95d20f5c64f8bc315a6221c6e28427058e5c6c1d8884b0d523fda073d4bb089a039c48888ae81cf52ec82c80e7089918360388d0a8a07183454a40e78f0618c45748aa106ce21945128a23132e26ac61f853d01ce54245698887084e0f641638da52e36162c1d885030d5203046288b0eaa13056406b810f00e240a2a5dc44d0d0e1a045b1514395ca0d9c54e42b38ffe26e4159928d0fc2166441b4dc5910e109c1ec82c71b8941665a9844d029a1eb43d79509081a450c82c8ebd081a450c1c58013297622c4716956520b60c3c18b82dd2e420b6c0399567001955960d59565004d559e953841b097e14baa5dc38b081a1a2c5e381ab057252eca75830f05b607bc150829b0946228c13d5059889a54242069143029a1ebc3d695672ad222c45cc87ff20b22d82744c0d71d124ad2ab4c38b081a1a1c5e3868d035659daab3c38b081a004cab388b1173201bc0ab80beaacf4c6c206868b178e228c0d582b929765b9ca7593d103dd542622695091222255c45588af212e55962bc923eaa1311340a687ad0f5e1e0c81486db2aca342c7ff8075016a139ca8488a5101252c40d58c3d25e627c45159536aa3f15142a48512aa131a045cc806b11621a048ce9097114a327e2d48c9e8c03220c3008dbca6374c6c8ce54618356009a226c44d16ad511e51482809e2b4d0c9b3444d889a3dc24fdc613165120be2e491c900e62deca8f93668bf750449b345f58c3e2c3a226c14d16722d0c5aa87031e2a55340a68b530f5a1ebc3c1887b29e617d4a308865089a511c45d444d869a19f42e4880f21c220bcb8586c50c36299c36d815d0026472c019844d03b20adc1538e5f044117d643d87030f061aa4a308865105e54242fd85f50c361d6453389f70db631844ed8aa105860b1c17689fb15a655b42119420905f0d3433e85c9101e4384b85843518a219642a6861b14ce057400980bf017a03f45af812f00665a2495b94570572074c41754618e065182ab0c24703113c565a98f151edd505e39281889e2b2434aa6814d16a61eb43d794f32ac21aa4ab28b431672175436c81f10f0618c45aa887b15d22a841b388651b7a289451689291032206c6308cfd125a021c78a9416aacb19f42e486db1a1617a403a852520d5558633e95dd1ffd552e1f58aa0aa8f040c0828310aa67295452b897b14d5548633f85a90de9547e9a180b4aa3706d40be817925ad37061728dc0aa330b941e95517858a220c381819706a237542ed89f6aa170a741e7550989ce3ffaa7ac2c7129153b6035857c9aa319646a8865ca9bb512c87854d3943643c2a68c15d2745530e2db8aaea46b48d451254c1a716111c25345db93da265c2ed89daa9770e2c0d58220a93f5a1c7fc54919ae248724bfc97f050d393e4418e4ea91f101411f8f8d109a0f4aa3fc3d906ce11e2a3bc6af15e926be07982ae8b072bec40888bb0b0626ba927c2e1249d511e52389ef288d518651289ed288f30f47ff542785be1114a10d38b1815505e43d83eb1a2e10c433d802b01e6509a339c6730fe237aa76cd22b051a22f2722c5c91c8a3b62a08c3ff03560b6418743e38fe60f8c7345407a6ce1b9432c854d16be43c29fec00b0e46501a9f0cacb1b322a6276ccb7b1db14f460cf823d04f54e661cb815d09554c8e3918555145149a60329268a5f32b3c4bd8ae4a5ef15348da491b85ce51dc48d8032a5af4ad42a687e0a56b0b6497b8026a4ab425c457521d8b921a1c2f45211a0fe1b9278fc72505ca3c7a8f4c2e728ed43ae40c85010eb12e1e50c8b871e290a069b38280a0b34d9c7fac5c900ea17b2798d097116135b68d782d918170f3c1e680d71ad90a0e7fa8c0b05060a340ff4f158fe60fb47344a318e4628c2738c1c5103648aa719c5670e5d36a6013815b290135b611f80269aa719fc2be4d23945a24b45128c6107de487444d4cfd98c227b43f893690ac637aa64fc54d0af931261f99210987b1e0c2658d6d016927361349254905f08ec22b91e88b07220c45d8a451406318452389ef25ae479c4178d2b1812158c13080f90b06273487546019022220c4328c3d144a28ac5118be9187e34f489f8d230b0e10bc091802b12ea0734300817313b51f26620884f0f9131064f68c6124452e9609380fb02bd272603585e8928b272426b47c9940631846f7949f181118a6a0b894514b5147e5a18d371695127601293e0857b2d5456992dd15d109661b88373149d05360a68b56843f01b4878417184b212720a6c14d02e2238467e961a82e32d4c0e5814d02e21fdc38b874f0316087c3c182bd035e068c0d69325178e1534a768aa115d20d9c4328a25132e347c56942bd839605340b887f70e2e1d3c10f82bd2b6e103424ec1b1178e0f7a15ec7f70c5256dc12cc2750fee1c5c0d490970a9a4c920b8cb53057a087c0a681cb093a0b5c12c817106f206bc18992f3082a425c634868b0e9e211442587190e365a64b44854523d6312497c8c8c84b30b5c1bb840d061e1d0c0d88bc7116105c615e849d05ae05340e58171148e24a412c87b3029a18a484b868b1156) (ReplayFast.packedGroup 6 0x10d4689865901b603442a687d7001a009cb6c81bd239d22460738501108a216caaf8849108e09243d788dd2bea2ce44998a25112227b4a5892f9187a198cb0a49338f062194a9b834d105e2da2448ca231736289463089ed08462ce46fd81311a26198cb699267126620e441d8881112230f45618aa924da0d6c5ed8a8f16f629526fdca231736289463084230066541c14e95150cc64d9c2d587e30fca09dc44b8dfb0c9e5b8441d888101022b0c554928906b62f6ca99555f805e541c331868525f2209c5f652f98f0655dc4029535112e01ac51c892921c52fb62a98eac8a032d84073824911b6235c152880f08461e0c2e4955f252e00cc22a813108c6344c33086630f9601ac8718b39144a28ac6fd8c6117d24be4933922b0e0622043ac8aa90a0213fc5f6555f8b92209c2cc86610cb235cc24050f5a86e43d2977cbbb04d61072124c24920514bae0958135017937ee5128a2318c22e6c6fd9267913657145694dfb907622045618dfb1551498e1c581a1062d2f5e1c5964893f71c0c59c4613a9c657b455d448b8a9a2f5a124c613100a01ac7ff8b550c2609243d687af24c6203c419802d2a0e201403595352aee52c43c186630d0a225c2d78a391ac227ec75e848b0eb1498e4898613100a01aca9a95770b92039c3c1926308aa237c42d90e3144a31849338896842b085418750e3a1c62192931c9130c26201403595350492039c3c195072aee198c44b80331472114c49488df10ca216c871d23f1d660d54b6d46138f5a184c828cc510cfa2d9409386f70a4a3ffa5b2c67d2a0d184e5aa80e70f5e1eb412489132cb6184c5a149c985721282309c5c90c2620a40198b6521c61f2c4e44b658c2620a401993670d0a0ae42d78ebd072e004c0a880bf0942179c13c826b0a5e2ea4289461391be2114424861316ca10d468992ef024e036c068854d001a009cb51823d2db20ae413c821109412d9633193670d0a28a42d785550a26414451c89ef16ca3af43818013187a14ba828d05104ee498cb075051ada60f5c15c802d27a21f74006916920a2583a309c8df10922114a83866326ce1a1451485550a264bac26580b50bce1f9413b955f0c2628e44f7936916c9184e30993e0a5d71a142d792eb1d79596e48995f588a6355e22a8032849309248144ceb8b4e00bca6d8d510a4703ec37b449195a647f4574448b8026355a124c249100a01ac01787ad0f5e039c3c185c92bde244c291848b0922237c2cc86590cc21a246e488508923201401795ef1226148c42d95ad1686244ca9a88052aee198c9b38491147233aa248c2b90b9200bc4f7892910ca2d9475e834d0bde308400995f500ce062c110849b171e05fc13d448b805e57bc48988cb27c6122c24895ef2beb4bc475e45238b9200c401788451aba148c46f85990cb2198434480e08a4735742e4848f090a585424093670cc23794393818702fa09ea124c02f01ce209c2a9965b0492597c756880d10962e5c2918901166d148e0738553104e00bc124965f1d5a596c3d689130b4e57d4291965ca85f2204a17565f804615ec6a8565d805e244c2a9884b172e198434186f1256e4644b2e4249acb6154c0738827006200bc3d687db0fbe212c3928249172e19840108b370dda4adc8c8910b0de2148cb2ec0b72a71596e2a980e7104e00c401787ad0f5e17245cb86610cfa1a249b3919101c2244c51480070572211446f93e3091607bcb2d8277044214a42f7565b8b9201ac2f756479c2e2fac989564188be00348f4c5d123d158de0938032ac6b06c4a4946058e161812b18c56d0cc158be425873d2d26196a61bc881186d585668990f102624642b08c7172a2a58163ee91690e9d57de2bc85e8a88f154ca2355ef8cfa56b201dc3db110231844d591fd075e1f9401d54f5911653d2af6c2cd13b518165118b9b14562fa4512835f038e0b3430255e3811a2e2aaf0c6630fca272278cc6491e31576ebb08b4ea7bb216c9ee55d388c22362ae8cae323fa2b32ae4ca7f15c6385c55a55b5872e12a2a20c101288156ce22e8f1f00194a7642d929ca25f593489755ad8b92196c8c885f0866b1c8c2aa83349bb3212c06f8dd9227156ae1358bba9f7300847dc55a590920c42acfc4550d9a2372518c5cf146124ce570897b1595039e0738b568c0301c4499444d975200320a6c05b09a1039e073844d029a1eb43d78b5311c2087447486010d02299c80f9587994e3f02ac2c6870b9222bc4558403212e15e42b7957fad3243c2073c14d1672039c5a9556797321a345e288ae81cf039c5a155098bda3fe482cca1b2895039ea84905901ce2a84381878314ce0db44328a2513da30f47ff901eaacb4a9c2d785930fb554260738ebc9e9b08fc89c40e781ce2d4a4b4cbc711460ae425145f5910e3d7c7c340e7968605343d787ad089a039c2fa8b4b0e0618044b48b0f0b921a1c9b985ed0bd201c427384dd2eb630f400689eb05ca30fc89f80b5004e108c35e45f5872e17d41fe8c4d1e9a1a2c2a6806b0afa168c718884b11565a6424d8e8a9ebf221c7af45f58c022cb41cb80132a1222c45cc8157017e01c42fa55098d0e17d2300c39700261a04483815d0df21b0436291cb289a00ca073cb5301ce0534a5890590f5e07c43c18600a97707541104601a1c22d0c5748aa116960d9c30040e781ce)) (q (ReplayFast.packedGroup 6 0x3ab2302c2cd11020f6c8fe84252859093e40181a70e9d02d607386050b9202d41278f4b8c822d826b5cadd152235ac52b4e938b321562737cb9b16e72b4c5a18b4195d22aec70b8a8495732d045738ab91c2e2a0a3ebcc6911621d3c13a84168c0b02d43eb80e7049e19045b9860492af06bcb3147d781ce02d412789570c8323e434087d7126639bc42385d11a86236c8b68641252d39be34088f908d11816b1d86048c83166432e4605849e1814ad086409c6700bcaba4dfb805e00242a780e10cc134a61ef865b19d709d407f8026849f02d4073824f11f230a634086f90fae209c41496370cba1f2c5d047d78d0223e48728468849f58ec12786050cb21f2c03586419ff22d82314c47908f609fc0898c288c0b255c05a448991f64002243c5631c6510461b38ae8849f02d41278b60875b2ba41ec8aa0849f1724343865b2a0e10d432c80d10a9a2e64b5140b596aa02d47b786290f66401c24380e7091224cc3eb824f118e0eb43c188652a720d34320815d0a56472a1d6c0e70c521ecc2448f6f016a121c3eb824f118e2b4cabb87830c09093e8038ad32aee1e0c67584110ba2173c427884712660eb45128c612642198c12792972d1a535c1bd8096849f17444278599179619740d4824e99d7401c56995770f061044499957705ae234c1d68719144a3184990924b0cc61664b1794630ab11f5e24480b51ede18a424395770396039c3c18ad319d63cd4ae787d7144a212c6944ceb8f062b4c4638605299d1f5e49995cf144a31844d5960f225e198c3f286590cb616640609297214633ac42d87d699d7593496296fc8faf1f5c428874f05c2372401081b28faf213438c871b2871122605a8f6f0c521ecc243957701ce122442585cf0ba24394480900719d62b4c0e583ad144a3184574800d23fa06a4737448981ce02d47b784872aee18a467581cb0f0637ec48088c711ba235cacf8423108a21242448663214e12743eb834d2941122632d86f92322120c24495a49bf702d47b784870c521ecc803957715a61e0c6fd84118c0a10426fdc0e7016a3dbc24386290f6655dc8038ceb0396234c39c873d2d2e47ea675c1cb0f062b4c675884b21ca240479a8dfb2b9d33ae3c18ad3039633ac422885b299e3ccc6fdca251a5340845504ceb91ae237c48095cf084628945508cb7858e31844d5960f275632da499c02f005a20ca463c90119e518a680d80b48a0719f4b0a450192024652243cb5501ce121c4148f6f016a1c5c28187b30c52072c3c188c7108e216c0198ceb0a461d3c13481a703622ea4280800c918f039c24388291ede02d438b85030f6618a487181cb0f0600cc46385cf0ba20034675874f035224ca675d0a10f961a0c6fd49338b9e1744006884f10521c5c3c1874f031645a40d381770fc2429c2a68657004e053ca40890111963cd4ae78419144a043c4cb805722fe5b9496282f91541231e38b88510a461fec7e7826902f606c45d4800d1ff6140606d865b0cc658aa243c0e71ede02d438b85030f6618a40e588c70a0233ac423885b1266121c3fc87fb120236a2675c8d711be43d44808486918f1c5c0e5802d16d21d0c85087fb0d06034429184350cba211c42785d10fa250dca59800c8a03039c7b780b50e2e140c3d9862903961e0c28088471092216c49987e50e8642843fd86831fd6196432d87d1232203ec07f80d526ea520418a88651202231c5128a2b14460b04019800d18c22fa45cd827d054e05a489781bd159e29cc5478ac31552490c5c8910901162e2c69449338e2e1d3c3ed87dd0a9a15541348933214e196a280c0e71ede02d438b85030f6618a40e5878311ae237c48096110a0232343f287430d0610d46758e93109e1744127865d0fa2593a749c43510a2196c028965699d74be4ae74629904e154c44890a719d5148e853930d0cb1140e0738f6f016a1c5c0e58f4b214e10d487185030a4617443148829006600340d1874f21421f2c6fdc0d10cb918a6291884701ce3dbc05a81cb1e961ea485390e30a06237cb0885010ff216b431481590ded148e0738f6f016a072c7a587a9214e438c28186590cb615342d68523004d140e0e5802f0062209cb8585531bf62da4749884f0cba237c3f287430182108c12795632b6250bc28152f9944a31848978ad2a1c7072c80390e30f654a26630948b2c1d492e425884d0e7a198432c91910cc6226c1eb83152c1d473e2e48feb0ff63f3c1348ba89fd7155421a8feb27f9438e2e494071e9706b47e74dfb908e00bc0188b9716d251048504b698e2e5812499d6a92da20032302cb4316962aec3028a8491a31a249b390a11f9e09a43ee47d7912e1f947a58abb0fae1d3a448c55314511f5e0d89669258a492c5674501a1425842124c85b27c6237a05ac7ad049202d481482158cfa3144aee86f9024e57ba05ac0b516a9084642d88db054a509205acb6101ce140442d88452abe224405a883325f200b43319506816b039c280889111a2211442d955f04921e0c41480330422219487189331d7a0d3405a857902a2129413c880c8423039c280884510b6557c448882900662344424884704921ebc5128c6116d2085433184351a26196406d80d1024e15343eb800d004e0ae4b6c821109510856b6983d72c1e0e2c10a84a296d328ac5f4880f0f5e1e0c59c97110cc6) (ReplayFast.packedGroup 6 0x1f84b19826b1f650b4e11e818903da0a5415182a11776128a15ec7b1007e02d43c188570336429c33f887311c2242437682d30ba2173c32582bd001a09dcb5342d385a62134391872523720034049814d002a1cf2169c85105c20b8c00685ab0aaa0534756834105463d2215ec6631096213c2e885cf09160034407823d031206f4ae58ad32b8e28e45198d61187e48acb848b3e8337540c01fc2bd0b9200fc0e585e9033600fc0e582d3057a02d49b381b11f9e0cdc436838f1af10cde15e9367007e072c05a81b11f9e1e940cd87a705a63774181cad316962a1457e8f9915762ba43859646833700fc15e81cb1f7202d40cd878305a61e9c7ff952d2aee12720cdc1cb21422da46d3403f857a172405a83030f560e4c3e485e9057a0b4c1818337016a1eac1c987c90b0654d4abb8e0f1f72307c42981f10b920bac3c1866326ce094c6ee972516f6005c767800d095a42c41618b3916aa52c444b92c1147228cc4f789a915a62ba455d8c2107b6109430283af007e05b40cd50b18b923b3c42896c7098e327c33081ef005a0382767c2db1d9e21440c18c9e9af3214c8fd47c98b9242c22c1c0b510a6172436983930f563ee47078d7900190cde05a830307261eac15e8783066e55dc402806b1ffe54b4a58863116722d2c5aa8b5721c21f242c14337816a0e4c3d585c9066e42c66b894bf00d61964270880d0bce4d0a19bc0b50f560e4c2e48fb91af2383c006872505b606849d485e90d0a4d9c3aa91ab2dc25a9c19b92ee9c1f087c16e806d27fe4d9a6bcca311bf61442181c2d3057a172405a87b10606214c6bc880500d63ee47ff8b7b0bd217bc00a86630d0a01b4a178e0f07ae42c4006955323f73d6446b8e33252d42c66fd85af0a5e47c425f88510cc212046e4893311bd383eb9295352aee2d5444e8a3913462d045694d7990a617243c186d31c1e01ac27384dd101a09e413b8d790019383e42985c90da617a42f7806d001a3b7c2d58a310586237c27c880f21622b4c5428b3915762ba48b387031c1d0c0e15e82d30f060c0c402806b1ffe54b45ab8e43a1c2520224ed4ab1b6d0c0e3d885c9016a0c0c03584e709ba203413c82771af2003416d86d310d646aa181c0b50f6217247ff8b7b0bd217bc00a868526ce01b41818845109221ac24e830f235609acab28d9b0fc21cf629785530a25127613b81a51b360032181c5c90bde01b42f493671ffe1b4c00687231dbe16ac2aa8d9b06020c0c330827310e6390c250890e85a70af42e480b506fa0b5c16981cb0f4e1ce424e94928e731cf439c91fa85a70b5c05a837d10ae0af42e482d310a252cc4028d5d00d63ee4a678727030605f4616905d2b46118c0398096a99f0b5c42b88511bf6131c976814d18e152d6aca85ee85a752cc402806b1ffe1e0c5aa952d05a62ce2a59c2d706fa215c2e486d327c63b7c3d594bf001a087c03693670356568a769c0b50f062b4c5428f99157652840e3875f1da62ba2a50c85311fe3d6446b845508a62ebaa40cb4b150a2aeca948a0c857b02d4ba682bca64b438494052878ad216b2940cad316961c2c8424dc785b64a025b4c0b51b8e1c5c3d387a50032072c423884910d64a1c24e91bb0e9e06a499285530a9a2da4013802d001a551c03480d5239651de04d80549b4f1c5c3a78d9b03522f2c6d3800c96d320dc5b44dc78e2e072c42b837d05ae371c8dd85d10b9e1d3c69fc1a9001926deb448dec857b2d54a4382bd100a01ac69f89b7167134fe05a88532e3e23f446b8933252e30542c98d3f232b0e4c4394d3f8f62335c9d149b7857a02d43c18d3f0f562c3c57e84d3136d34fe56982bd296255dca4380b50f624654a1c8909071e42fca908847109236a43aa80212b320c3c13784a3095658cc0ae815500f246440048d3ea32b02d43c18c8b11c20b4e8ca8b56857b2ce405a9441290e02d43c182bd10a623f464588d7101e2b4c381888121090af605a94870f621e0c1698ad31dc21c0c15e943885a724241c790bf2a4221144248da90eaa0c3c134827704de1f743f084a309560a942a9815500650af642b8c8b27c642fc470884b0b6a17442e7800d02d251dc3f28ee10e062d5c5878ae9057a4b3c8fe881b10321afc51c8b8913de252c169872ea8ef0b5c42b89cf185a417409a951508d551063d5974aa10b2a1455d8613210950e65428abb0c262ba44d08e16a85f0e3c6ee542d91fe33ca8cac37d232a2d2a882c073072a4412a03cd65064d4ff67d689f6a7c7215c97a53ab8d0601f29bac60b0c32296a97cc17700194bd61be86d305ae5cec42891b90e465a22925cb010c222cc23e4ccc30f9227da2c1caf528ee23942c1519590ae204416b87c913ee291469b913f037a108c82e50f5947239a2584cb1315ba2b1c5868b09162a08543f388e725b9438eb458ac698534bd4553450395f620445814489a96a2cfa10acb0d10222c5205ac0e7016a238428182151852122247ac7f7115512265a988f509122ba210ac503016a23844d894f321c608543d64f4b84de09d42534503816a23842818f4b21cb172434384689e97140c7a580e691eb23d4596501b90021a2c455450396a602d44d8850320513a0e1a88aa28a0702d447080e7042a1eb40e585032bde24cc46e414d8cb23a0c33040b5816a2d4a030c0610299122e425864b0916))) (q (q (ReplayFast.packedGroup 6 0xfc43c8c8b070e1cf2675c703290e2204587803f19d64c9447e886925023114a1c53258e062204587803f264a0e4ca1c5325a5024c66429886e99d7521c587803f10f223f49408875007e211c4248ceb0cb619843769295883614b425f85950a254a065ab8ae914ce2aec9038aa0a4eb00fc437521f8a6612dc24651fba6ea2bc28fcc42720a1473e1a7835314ad28267368a0907614606381888128711a9e3308b370ada4d1498c86a6a163183c52b508990a621d282ec94b010d34b604389a31a5941461b2805f204307d404350018f0e5d5a7f3c2cd13b626844184f5f9ebe2912675cfcf06220c4ca318cea9c3f0b5c2e885cf23024be470f4fcf808a03f403c4fbb873a21d2707c78923cd37c642b920c925f1abc96647c9964e2c1c5998a9914fa2cac55987892a2d19061c788788917102c08595a4816b1e3c53f403f807e02d42e486870bda344c2f480fd00d62e64bad40b5807e02d43e4848b0c8223dc80d90091eb237c423488ab0b9e1fdc6348e93252e03fca6d4641816a122c3e4803f11ee40243d395f103963d646f88853178e22a413a8fcf23461d3c94b8d79179621342cc814d23720e24baa448b816a00fc3e488f71c1e122c3408d43174209e41d184170c8203fc7dd448b816a5874707892f091634127ddc8f71be222ac3e5865c9a0b2a145698b4316722a845748fbb1681122e3e4803f016a23dc245492f8f621f2401f80b511ee3d646f888531a0a3f9c80092970b32164c4978873073600542978d010b9e37ea808c0090ba23a4c3304e0f8f9200fc05a88f71eb237c498d92970b3224bc3458f9d212e404470792f31af1404601f80b50f9223dc98d8df11eb24a5c2cc892f1f3a214c66b8da91af20df493a492f91ee3d644558e2d125d3e763458bc7212e09dc45647c9816a00fc3e48f9d12061a046a1901b11561fdc6348e0581fe0414702865d0b1a1bea7cec0b51f3a1f22769d0092036425a3e4c0b5007e1f2476989030d02350c45582790746105c7f6c1050df10e8e6a186811fce31345fd857507463542041d66f161e5d140414fb3895658cc0958c8c9e9359bcaef4ed3816a58745a187c9007e02d45698b5716722a8454294e3110e1c0c163894913d626546668c0f0fca33e457447c9816a2d0ca2087c89d9f240c3408d431156425c2b785750746597a707c393120a3294ab493b119ad35363058b0e925f54346a847c98f061f244978d4c9b5333e4482838f1fce103465293b1178e335c0cdc2772686066c1874d4da96253f45698b5721c24212497c0b5007e24bc6d3966f1a99369e4818c8a9a9b02d401f892f05ae215c3e4878315a62d5c5878ae921c236945238d610a3e06f4616933320ba04d404b860919ae240c596492f85ae0df467c8905194a15ec8d58277178d1f2605a803f2636240ca43403f807e2d0a0cdc04700f100fe5aa892f016a066c3d287c90f4e00fc05a830324ae55aa01fc0b503361f24497803f039635347ff87a715421c5c5698a85157652845a083512e4a40844d0492f96aa02d40cd81cb1a9a3ffc3e4942d2e4a214c3d3803f125e55dc5698aa107c20b1c7ff85c9150a2ba41b185e90bde198c02b81492b4d24be2e48717239e24ba6a6c0b503361f243d38d4d1b4e214c47e88d7101e1e0c6d49577250136a605a87a510a623f446b880f0f4e3b4a6d3c8fd0915353605a8f9d03351f2605a819b039600fc3e48fff2a091f2601f80b503361e9c3d280192a061f24baa975f161324240ae839b269600bc8e547c9807e02d40cd87a72a061f245844b698e160842584c7a72ebd1f2605a890909173dacbaa4211a022330a0cdcb55167200fc05a82110f56066c82895030e0617243c18ad3150a2a840cb82c7091623fca1692571bba3d6455d8a67069a108cb67448b832e1724b928ae906c64524af08580866f43846c0421183365cbc2e4867d1ffe541c6b88c7e833700fc108819b066e2d5459c80b50f561e0c381885315a61cf4440908511fe353219bcb551672066c05a803f0f06214c587833728d6203c8fc4211833602d4429803f0f0650b4a4388fd11ae122c3d587c915ae2cf45448aa515da08448a488272a691f2659c873d8e062b4ca718a8515422ba444082c72529122e5aa8b39101e0cde3818ad329c62bf4550888118460b1c808419b816a51040cd42bd961e134c57e419b8916066c05a803f2ebe24243d895211b52008415e8d01083601ac00485cf0cc209cc19b448b807e02d4baf950312124f9437c42bd816a0af424594410f0655dc9928b568917198c2459535296255dc01f80b5204a54f45848b5515a62a8416385b72581122e05a8f9b0f56066a15ec48b05791bbe15081ee8473397c11c89b9243d160e05c86f110e512760179624866f09e419b448ba88202d2240c57b10190af601f80b5057a5d7c237c39b2ea90cde2408fed01c10b4e8448b14857b1ec401f80b5057a540c853975f12120b4c0db8e5f04ee09bc0be82750fba5a9c2518599054a57e2169c683214e02d44848873108a211c42482d3066e16ac6cd827304f2128a19bc0b5121219fc85387b1001a0cdc2a98513091611bc1398279095511be484846f056a5454254448b82ba1bbc9d1446f92121ec4afc8eb900661f740aa826b09550cde3308ead01b60cdc139827909460a9423743379c62) (ReplayFast.packedGroup 6 0x4e4ab75373909659429abc5cf29ad4ce6172947290271c2c4094c0790fa301a997c00b267149c616392709de30eac77846018d12180298dc8292b6514063648500a6332174b94530f858e5aaa2d5c5ab08694c2644094fea6070b6c9d452fb90b650da979c6c927654b762e693729a8b1c846a252a990b64fa28e1c71525f546fe1bf944ca33f15ec9ab51718e364c2287fc5c9265d401642c930291730eac45c4fb388e246fa127c71b049d3b3e16d93ea9a53215c9e24a0d80624c3a4b4c3c1290919c645a95268b8f049c8cf4469897245c2226c2790b8d106e1cb91c285671fdc8024239806e5bfa0b8d0ad2b4d020e338803f0106240c340846881073e6c0418671007e08e498d817128fa0e5487f8875178e229c45188492b4a0c3c0328269034a113211cd3ff0ce2020c98b966f007e0acc11c95de85673ecc9ff867101064c5cb37896882e31c5c3fb81710e9508e61ce8875108a211c11c87f70e921d2c27481ad178e34a211cc39d10ea215c42280131d464c5c87f868b0d1a2f1c45388a305664f44ab282390a6a106c3f040839d9e00fc6f88b4327fe020c4708b5721c253f450652959096173c60b50ff90ea211c32c92a7252928365698b4b141a1c2c3e44fb3a7fe2d5a7cec56f10113e4e2ca85329d9f020c3388e05920651f24b4cad315d2109ca7847c98c262912041d3ff0ce200fc1d1808310ae30e48c088712cde4aa21d1c6811d9e350c45582790746388c70284168107020c338803f08d311a4423886e810719c401f868b0d1a020c63490ff2129020e9ff803f010632dc7c9966f29ca3a8c7cd40838ce21a2c9ff803f01063e7484b87c91b5225a2721cb571c862d0a4b4cb4315a652c4a7e94388f930e4ca62884910e1020e9ff8671007e020c3e48bc719f209cc13b868b189a0e644b48fb304451f260fe87c881074ffc04147c98f922ca27b6c61514a126ee7b689bb14254aa61c395dea5072fac6ea52079aca272a3c7cafd0f1e2a12697cfeb035e08ac11382b703dd19c601f86711a5e0e3ca4391ad921221e28b5c1af25e534c62e18d309fd706a48d64d2f8ce200fc6978c391212521a697c671007e521c9a294a51fd62b4c550803f268a2c3c96283e11a5e4d141694d2f957634bc5334feb807e242498c4d2f886e249a5bac60f14a124be3078a52924f017c1a989268e7b33ac70b8a6b15120e547f58c448ce32d5401f8b75245e2b4c574803f0e7a19c45ba93a32a7a3b84697892f16ae2d0c77c8717240e45ac6d28a4713462d02903c83f287145ae407803b2a5124be38b8393125e4d4c4248c809fd721147f54d2fa9c62ae6a9e8b431dc22d5c8708da525ba291c3f28abb059a252c55c870120f134b652b861915b532de1ca887896eb2b4c941803f16ea2a84a9e885716ae4f0c6d14b75a50654f477086710e7a4b145ba8d2d159e53a45618ad9151e2aa42168cb69a5b2ba401f916b2c9a1c5c9628b0b153a2d2455b8d2f2256368c1a78a631a5a021c1ce8081133235fc17b818b00ae1d2c05c8159214145ae5508b0f0b6e4b147708b57084e32dc55d4f5794a632de1a780871346252c01a918296eb4b149418ee116ea2b3ca748ac315b22a3c5548ad1085a0d3c7ab4b7595d24a0cbaf8aa1168600fc5ba839d10ea54f44238ee116ae2aec9a88b4b227e32dc5224b75a2d6481c5ba5283a74619c2903ca9d169234bc53151f9873a21e28b5d16b237e2abc5548ac1151a294c697c4271a5d46fe8e7835914a145ae9628ee122d62b1c56c8a8f1552481c52a516bac9a2dd48b58ac1151a47e4529516b884a16dc8b58ceb1342265c891881d153d45ae5288a6d14ca3d5e8b5808696eb2c5454a8aaf16ea296c0448d2c8ce319c47ab492f8e2e24ba338c671161618245944feb90924d4a7b2c065062119c63388f9a9eab35fc55d4ab99346252c3858ab8925f06bc9a99079182e213c3fd8fea8d4f5be48b487e08ce31cf401f92830ce224bc7ba803f0e7a4a0c338892f28fa0e5443a8845108e212442b93530d4e03043048ae116662acc53e83db1c6a536470b46a78d4e196a497d3951dc22b1c5838add162a109c6488a47134651f41ca8875108a212442b93532e2919c694193951dc200fc7aa801d121e3a8c7b2867110ae46fa338d3950ce24b14310892e9eeb1824565492fac9a2b8454c91f9166519c652f8a5714da19c44974f65960e2b7458a8a9514b6109c7ba8f6519214a261ca8a2ea5072b4c429873d25124a0ca3e528990a61cf401f8b0f145e4aa4a6d8a4b28820e74b9292892a5326845a052a9a552212c68785af0b2652caa6dc5330a6a421c2ce94b39c66237aa49c7190e915106a20860f2903295c2128a52a8835c94a78542d937633aa39ec73d16a94ffea4393a3807e4dd642988fd10dd34b6166834f1a591cf659c8ad30e7a2d0a9a2c9091f251cf6a43873d121200fc61c87031102521c39e8909007e21e41a6838f07324b14a718aa11086313c940ce9b15091cf659c8ad30e7a5d2a8c0c85706fa21c239ecb430e7a00fc6f8873d290e00fc94091810026487c1ce932510e9487e376921f0a694c9642386590cb6106ca2b80131cb61bcc29a52818e7a00fc43c839d072a341239ec73d168534be1ed82c720a133ae16683591a5d1cf6a43803f19d6215c39e88fd10ea0e1c1be975e8e7b)) (q (ReplayFast.packedGroup 6 0xf4288bd1171f3553669ee8abaa99b41fc12554a390ae0b7c1a1532d96ba52f4996515589fe455298dc857070e3a7a967c0d707a900d6162834f006a1cf294fc6cd08be236a909c8f72012482680d8bc2a22f4a14a3e50859aba13625dac8ab176a22b282ec45f20b936a66d482e701be445a82ec0dd04ba3eee01686cd1cae590276ec7ab1f75395e2aa8a349b5320a4122931b0e4635ce2aa87e2966f4dfc4a54ab9966e12024dbc2e708e641fc950805492f7215c16f8345253e0d2a498c8bf1176108c3e4c80f1e3d1cf643d82c5085a0d3c82e46798e46482233bc2c5258108062aa8e5682eb1e9443c408d81061b1436090250d8600cc5a1827d1b520e3c5ab8abb161e27ec5aa9749121211c428a8e6310f21e0c2db82cd16722a1438181c713b625248428979134227dc4f5881925ca183c3ae8a19011a022c4a18989171624c40c78011040100ee5698aa10cf205d401d8b4282eb240c769403b936e1f2404194a3161e1aa4361953d2e36291c4d1870b107a27ec360860b157205d401d8aed0e7a2afa01dc8b90d525c6c522803b15d105d63d287a72a7d00ee4d58c61107e39b4380897b23fa0f6c909803b0cee0ebc41b827d02e92ae657d8ae7169e1e9455c47c98f9226de42b837d145e5d2a3e4c0830d52528c3618b0f0b6e54f47a08aba8cf32d0c55080830d861aa433c868112064674a5894fd16ae43843e489030d0222bc84b8bfb233a020c362885706fa3dac70f8d728f9322e43e488c28cf3020c36189fb161e1aa44db883f0e061c2c5718b3d167e4b34967842711ce403433b8679148a31844d58e6d231527ee440888716b926de58780830d861b0436286a913f6528c5aa953d2e3629146308ae905ae0df442b803307b64b34967956d0cc61f9476e833505420a9461696a9001a26dc0498c811ddd528e04186c316ad27eea9e89fa9e83221c1668f40a91f06bc7f592f18456089c14a81ee9dbb4fdc16b834514ba26dc5e58edca59306c491d4da9ace24c5c6d4512b93ee4c4a7abc2c325924b124fdcb57110e1f24a144877872621da2eed48f290e17744fd8ad291eb1a0448188f493f727ec5a18703161e5d2459c87a52a51398e1cc8e6294131e94a9249fb94121a0448188ab16861c2c4fd87f71695282641f88390d861b0436286d90d5218c45048f5700662d245728b4704fa44ac96692cf11ce22fc33b8679148a31844d58e6d186e05d649f898702e93d5e31886a90db21b0c50487010d821c0c3858f572a7a2d5c6d192f10f4e590cb8d8a4518c20bac89787e50e92575c7188b4aa5e3182c57b4f578c621aa436c86c314120bac20c883f107a1c0441c86c52a7a2d5cb8d8da3148e29143d5899918c23d5c37586e313f6528c57683d9103a29ac942839d25e1528e17583e1225e1f943a4874b09d2137c0c581ad03460bec013800d00ae03540874f578f5621e475183871172528c3078f5714ad00d601a90c88bbb2d0c569948f290e1b0c36085dd0d02240c45588af04f25364b389317189a3e742bc8575161e5d2436086ff2ab6124c43c88730f56211c9ff865f0a260024a6654d992061a0445588af04f20f5c1758e23082e0414084940f12061f94a9894e329b154c63f2888729fa2bbc3fb8b3f22922a2c3d59525a3b221baa6ccb0f058e252442189eb132a269ca9894d91ed62d02a6cc2c705d654cc3d29525199a536453a553390de21e442b839eaa634ba4baa54fbaca6291a2eed48f290e2d5436186a929f62c3c3058afd11020b1c2db8949132a27ac1f095290f061e943d58a851672065c39985dd05f554a69a29754aa4f00548e254fb8db218c4504953d0b6e53eaa92cae3103a2982504c2c715ba2c5458983d911ce221c9668427259e40342b38a4518c226ac50454ff96724a666668a84a2db114c94c4d738cbe35cc8b654fb9ebe2d5aa78c0130f563c8436a8137025a396a7afcf5f2e35539647b8f6aa9b70d9452954d987b20b1c40e8c0f149d535e2ba85aea9a300cc17092ed2c522142a65c2b9035a106a502ca051281527e0a986f892d71a0c850419d922e24ec48a896b00b60bdc17d83630339523e0418b52a0a30fac82852ab85ca4aaaa42d4cb2b350ee62e483b89fcf221c7f35473916a5492047c3ab011d474e42b973a81cb001c0724c5d910a474a493c90318b91cee16289268e731cec39c4cfd91c633f2a26c687293d4f4609c93d0915322a4732534188164d02a20c7ff291d308e3c38c22a6e71c8c9b94d4590ba3512683d4491a0d33ee4838cfaa873208442988fd11ae1b0c38e86c711b204e4646900b00660a743f195150ade4c425f3c323011a022c5f352cb910a4b2a899c84d226550de67b95baa557522495543b9877217a2744ce89004d50ce2e49634a6f322d4a14491b81be246a479c9f92db9023e479808ea2f7216c8bd4f0387065d42194cf03065103969bc80e4a6b3216c9ac53ff8dd2534239cc7150e714ae61b192b8970f239c5c353eb888e54c23b6c2d90ed94b9e17292e6a7d300b4b6552cd91ce4b329e9c72129f54e0e1239382a7a300b4a1948a991524f4a5dbc7d1176d4b3e47392cea6bf00949af534180424d02970c8e725c149063c29240a0f70b6483d428b85d60a2a468c71711a14ece2239684971f2f2c5c74e718f1239c2729c0251ca54ea62f3975aa747) (q (ReplayFast.packedGroup 6 0xc4708800d03a6068c99c4e118db218c426f87492d821f9485394c710161aa42ae82d328f654f47239485148a3184734889701f22dd456e83ed0cf52dd68588c0316e925ae1228e11179625ac8b8cca9001925ae38b855509be47044b595f49c230b948b88f1e971f5d2ca438d2911ea48243d2916f29de00cc36091e90dba2e3c70881a32ad25dac3a68e5d09d237040134e119c222e3abb5d5692c092e3eafe8b8ea9df48243d286c501ba47a404c813b029e420443786f10de627944fc84e927f7547c296516f99ea00cc36093fa99eb1b14b5a48f5a90e4824ba587a519ea45bc47a803129de5d9400482e701be3bf483f83d50842008cbb4d0a70ab25d8abb2c6dd2ed20b9412083cd07aa4b3c06b96050e9553be0188717048a53bc15197652ed232a61738ca8aecb5d947265769abfa3e82a77c2450e2e201c17394eeaecb0b949679338a9df091438b8f1f0fc656a47d048f58f4a4a14904916f03da53bc0198fe90d822114423884923d223d49d052098d02482247ac8f5257a00cc60586c10aa65c2cb69844d23d242aaa77d28503da1e94481916f00661b048f493a127f7154caeb86832e0e429a9d0c6dd27f653bcbb084df09d21d1c9d0800caec31d347d08a212ec153be3a4874b09be28845df83cca7f74fec3a687492ad208629fdc4df09d22efc00692cf0e964e866e0880aa59f28849678218a2df1b1406e96b502a647a4b5586dd214e13bc9d096c099eb4a143d29487002647e41ce890319ea00b48e586eb23d20274a774cf5a7f607bc0d18e5d22de08aa05accf5016a2bdabb1c24107862f32bb0c2e507995d6e8d783bd089a15bc32e575185b2362c1e680d701be2734b9140b5816a2cd2ba6c87b117e33466688e68ae8f2124422973d848a201ab9dc34b2a2f453c1ea4ae795ca29d45488ae72a2e2aaab9cc0d72c0951b613b946cae5303745ef89f913ca196c100884b0fb95c765898b010c4a29aa91bc87b246d5c6e85394c6ae2b022452b51a5908e469432d5711805a00c414f90a307aa0f3411280d704312abe7778aaeadcf2c5456096e7154d5c3e5898aa50e7629aab84c00b1f4152165768abf085a5212046c08d15a547ee77791fa856b0ad4a6056c587325b12aa1c39b2a855c1e38b823f21421f82b7ed0c12df71ec443756f78aea41aab75c9032acd5b9e39d8a6cadc726546bf52099206482445756e187321e9c15c81ad268a005c1154bb9ad822ee43a453db87364f6ab6ec87b2a9d49be162926eabaf10d45ef90ab2bae1972327c849108a302c8d2844d0c9e1f82b6dc1b128d95b4e2aa8435214e11347c6522785be0f54120817f12f6489ca514fc590f622f45228c611f895b4616f867914b6003406f91e90cc2154c9e656cfac1222f2b65c84f2d1a5bdc1c4914ea6ef49f49bb8de0ad93041437b56c18e9a09dc3a44cdb95d2438466d56ab81ba5aac4fc56bdad6603745ef950d0cb64e8c100884f27060f4a80ec12b005e543480e86f6ad770b141a795f0925f24bc55756b5ad6603748f4825d00195ace016802f1cad5aae37b856913c959161ce8e9ea4ff037401682df08b225ec1ea907f23d20f3c04a90a7298e5914006820102fe279493f802308415a4e48186811a862ed45e185750de95a2e4368534ad0f0e3c1cc95dead0b0e3c43a568395a60f84550567f804600844065273adc649ca10ac215161559f62bd880aacef004c20d82291cbe05dcb3ad361079922a648288a9194d576e0ec8228aaeb23b400e550b81ae3bf2a41c4df1f4149f638d927c9dfb542c1e945038a062bda72ad5750fbd140e57c850314ee27fc5564b518c3a297c3128af495e3226c73495db0fce520a52dc2e51df918ae5a88e55117d187630e8af10c42296230ec61d0c56296a828c2c520a159ae29985310ae216bab34c9a316e5434619189cb21a159965658b0715c2297c54c83d9103959863d38393291d597e6168c8d18e15976263865eacb70e1c71f52c38cc24b0c32d56579ac24abc5a156538eb22d0ab28c531097a4a42951c2df08ae4a8aaf5d5eb1a79593e5748b3921c22aec5a1964993fe2a12b23c34f06ae29bab21cabb154234961a78d24ac8311b41e6563b858a2942b1ac10900fd23064608e551182393cb8156338f1e2d0ab17cb4315422a1495c8b4aac5709d40dd5629848e273c8da87dd2946154c1528836ac4b5824723561d8f5621bab08c88f10f6361c723560584f21082afcc27917f9559eab38bb4abeb1c5c6c695d70cbd54a6a948f8c9acf359c45e55f18292226aaf7c9cd07993a7674e89ccabdb112c47f83fd194e1a2caf0d3cf115157162a98bcca57b571495e55d781ae428295ecbcb2579571e1cd8a2eab8b1fe497b55bb98822912ad9c2d11239230687088c09bb3037c4258dd92aea1982996d395117621ec9ca8aed265a2afaad0cda920ba00caacfc3930f564feaacdc9cd036a09d489c4e8988063a247a6800c9d132f1c65587fd1d1155d62a691ae97fb20342408bfcaad3008cab4556f8e961d342bc946d2ad3008440555658e2e0b640d495608f730b643dc80df1dfe1db41848054aac746bc01380d70ed9557e1ca9552a57b1c5c3fc854d2df238c46c692bd0a86198406f90aaaab71e9c1c99352aaa70b648d791b3062206c40378026aa7f59f43a855318e9e01ac3a555298c9e) (ReplayFast.packedGroup 6 0x30b247ad4870d820df442b82d927c619e42a985d11c3e2f2c85582472eb60c3c1e9831102ee193461680a30ded1bce42b94872e960df45178da705b20d0c1a29751235e0ffc33f85a9244247cc189809301461bdc36080332d1a49fc26d8549100a354a0e9d4872e9634a458781d315ce5d4a327d515241e11b485386c504bd074e05494872e9634a40e9864f16ae1eac1c98879120651ec16c8c81108a556c402953511c25d1425a8a4518c255b46f583d70cc653146c593030356037c006956309b616a42a4857c8c9f521c64088450f560e4c43c890303a623844238d6d19ea009433f854d04be5c2c718865f0d521bcc3f28fcf2b4a0f5c5ab8633ae8a5d320e9c7ab072621e44818b5481535d2ca4380a9084623d40e9863315ce193c4b5953d13c925ae4818681115e22ac4b5840517860ef42b781bb0cbe212ca978bca8c9f521cba580a911ea18cc57381d32dd654f455d8b0f16aa2d5c43d85b7139e193c5b78aa115d22e4416283eb147226644d1894b1afe25ec381819715012dbe3f295150e022ba4497c73d1541193e3548b5710f611b401788372d7a198c5508ae90bfa376a319c8f52e96521c89994a51fb2193a0e9c8f50152108ca4392092a7a074c5aa8b5710f63a3438b84230c660a9414e95150fc61f943fd90a10aaa429c06b8f3f07ae5d3473486a91472097c4cc8bcb2a5e2a84574818b1ea918ce95e871708da07b401786c501ba5acc41b8d9d0fca1fec85385232bae2dbc9d1884f0fa20f5c0c48e69031628e44cc8aa11eaa2ba20e9d487241254f4ba587a511ea02a42118ae7294a24bca3d873b1ec2198c7e2846d01360a7431981d305ce037c89c963500a93f16362812b2d551cee58a8aef15822a9c53683eb0e753d8625a8a4518c240fa497d4870152108c47a92092e962b9ca52953d0e2e24bc152829d2a2a1f8c3f287fb2142155485380d70c66196c3548f3f07ae5d341694f3f9ec23bf2319c02d00622f2c0d18632925f4af438b94870152108c47a92092e962b9ca52953d08da00bc36280dd2d6620dc6ce87e50ff6429c29189f927462dbc42787d103460f5c0c481bd2dce39a451c89a315422ba48c1892e9b3b1b1490790a72e512b9e009839d25d611b401886f291eb5d54ba594871a5202a422b845908464a147b5838911c2240c01986c111ea27965ab953521c23f145aa48f590ae5b442a9884b17963044b14880f0fca2d547e28b56815302a4baa4677858a3cfa327cabb161e299cba2873b154102a633b802d006202a4ba5948711ea54f43798b5516ae5d1443d89cf0d52193c74649cfaa7a58945aa497b95c62cd401a8a9a8c9f091443d953d23d2193c72683cd001a21342aa84351b3a1f8c33187e5101e553a327d1e9048a25ec33f90a7089a193c2778ba9244d25ee8f4843517f2003496787251e163c7a379c7ab002647e41ce91c50de6472a47ac677006202a447a94872e96240c34088af1156559c75183d7080a2f0c3f286a11f3a0b042d485792ec60a9c0f5800b0a2614b43c1897b16922bbc59f8ac1154e2a2cb238e7c92f72aecb178add15ce2b8a33bc0a911ea5d2ca43897b226654f433b87ab139d19dea43974b12f644cc05488f5243e1a844f280330d82169c8f49081001a0b9433b83cf079a2e9411d90a70ded19dea3d953529622aeca9e83d728061bdc33192ab20562d7433b8aa6a5572aeca9e90e122165d1491b510b95da10b4b8750818b4e14146f2910a93cb44cc01786c501ba47a404c813b029e420443786f10de619744f28dff27f5487ea43974b12f644cc67a80330d82154c8f4921f001a393412e97392369487e2a994870d825d2c89980a90e4610d4b6986630cfe429c6058f8d058621243f28875069a2d541698abb2a7a299cba28deb00722f6a4bdc0a911ea5d2ca43896b2a7a25ec4e7c1ed16aa2d5cba2887b139e3a36b0484b4939f0afca9e8cf500661b048f489cf05ca39341238725259e06224e7c5a70d8221ec00681b70a0a1c8c21a8e8d2da6198c853880f047e09ec45e87e519a525eea4387ab002647e41ce921f10ea58f499240a991ea521cba588571a5202a401689cf002a44cca9e927f28f62d5c870897b210a025a4bdd27f2a6a00b401882df10ae4d5c1a58de1037a0a6c8f896510f0625ea93fc02d00620b7c42b82450cf20f5406f96cb244f296c006513392061a04457840717862e3e2d4906a939f0b7c42b8f6b1be20e2447089030f060d0c1a28a5d037a0a6c049800d179619e46f0953528f62d5c870897b96aa44cc5a140a99a520b7c42b80a912d645bc01986c10b4e47a404b897b0696035c5d281e91cba05dc0bf84210dee060c27792aa92d758f4b4940a99a520b7c42b8f6b1be20e24470890306860d148b781e9006639740bb817f0126489c0c186c10b4e0f5c95580d70c9a581437b89cf00d602a4a9a8b3928f62d5c29790e109f22d5444c9657147123d6a43974b0f4a482447a896b002a54cc5c78031238a1bb43738bdf2ec92e3e4b588f5290e4824ba587a5171e49fc0f694ef00661b048f493a0a4ff48248b7927f25a247a293fd20922de215c9bb809712f64d5c5d2864d0ca647062d386f6a2df1b1493f4b8fa90e48248b7496b91ea521c904974b0f4a34a45c7802d013625ac0e985d105ce037c02a8e11ac6a3bf20e9c6dd005a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xb94005800701ba11241e99383101e1dac80e81892eb60ffca8d464b8106521cb49808d19ea091c172885513ca3ac422c844901ba0f4c1eb864b101e1cecbad92f7235d1ceea9e808310aa3ac409581350846002c003901d10ea0d3439d8b551cb73f4c5ab473baa7a075c72d8189294a062c39d887b117a291c4cc8aa126fe0bd280ec12b026a108c041864f0032454c80e93ab016d454ea9e971d0e763f4e43d96ce8c97091c17288552d2633d475880dd07a604ac0058c110eee1de49c1864b0a1a05dc67f8f4d8a321bda67ad6b512d52796046824705ca521cb49808310aa454c01089e508463ac422480dd2a7a196c90f83d293cb5ad44f2827723ed02365e58083244e1e7c3cc94872d2602348a985ad19ea3f4c5ef8f4d006611348654fd39fa649fe00685551d5933d6b4996b319ea003409582e72ae61bf2913d4872d26020c42a8bcb011a454c93f8cf50892489a93fceb123d2279400687fb0aaa00cc4128eaca44f521cb498bcb22a60084a9e823f2d6633d400693a308463d3490fc66307ae2eec4078b55241f48dc5ab4d9f81be367c5ef4e9580463a52904c8550ef60cbc43a51f3832e2a128d2c39b1f99427e2a9909ea2df0b94a448082a26754d4a3d952d16ae2d5444b90ab946630fca39509f90463042840c79f1f3540fe2cc85951a893fbe172868b178e2f0c7ecc23b07a53d862ca95829b3f58c46cf4f55921e21ba758c6e9191a30543bc491b9dfa246a746c2a51069373e44187bf2782373a72ac5d1297138c632c865b01ba1ba425f800c9c3f55cc2514ddf8a124cea6edd47b2a5a2bc45ab4dd98a162e326cec97b0a0e3e6a6b6c2d9181934fe454890518cd2bc65aa8b392a6a0f5c1fb8af1057a50da66dc905194d2dbe172948895cf3fbc57d4a81962a2c0c3128a6c93f321540f18d4513d20d0c2cc8eb093cb5ad4b0c497b8efa1ddc151883492d73f4c78f48f5906a560a3dcc77903c205fcb7446f390aa402c088817f2d611a363458bc3178e1a345cc823f2a511ba63be90a30eed193e28689e1001918ce3cc87151a7e55ba2a0c7150a1a150460b45dd8b3216543bb459d8ef216743be4541a5f21df2041c03b290e1b0c041971f08be214c47e88d7182a42ccb49974b10de21cc3d28bf70b4e209c37a86fd100a1a0c035815f016614ba237d535296222846ef8b38863b3ecca6d42c1872a307a15ac66101be0f1c36e885083a70e1c95140a98b2a14b2046c0250cfe097a01dd48710c25d2c05485dd00762a84484838f02ea0232054d48701522424ba58e6303a60b6475083f7071e4ecc9f7817509560c444e6815d1f9e0f4a0e9d48701522424ba581d30892111c01986c10b4e4f9437e42018b4e00ca0e9d48701522424ba58e631152074c1608805063a1b0436280330402212415a846f00d621ac9f5938b0cfe15f437f951f27fd11be4848e63268a549a15ac5a90dd24e2c15a950b004d0c76054948712125d2c73188a903a60b0440286a123d254849c58201108a21248d283cd01ba035c72f802725ce54ec006908100650b06054948712125d2c73188a9161e409467a82c10d8200cc1228ca90402027442483d51cc24f6cba942018152521c48482008583521cba580a912125484a108849040311bc43941d3a90e02a4484974b1cc61e949a2886f002a21240e986c10d8a47142d486e92716129c1e682930065074e48487a510de21244228e632a424e2c8d29761079a035c26f8a21004e1af42dd40a9a90e02a40e986f30582080418e85412a7a593c5ab454192061a0420188ae863b02a437982c104025d2ca4392090a8255a418e91af10165b6c1369138863b521cba580a903a61bcc16082010a821f949048b5716aa51eca9e87a50846157433f85a909d215bc7e2852d225211b427c896b0062211c2898659095a1aa418e45418f4a0b64540884510961c6c36e9289145e037c3dc83ff03623bf4a9f431d896a291c52289a313ae358455d8c612e9a37ac07c89e5063a071c3b08b4a863b30cc54186070ec20c748914201a90e5bac2a082010c6646bc40680211e9a51b2319c67f0a9a27e4894911908da304414e800d0e461f8a100c2d904021c94391800d01be376436086c50066446414e8e551df9150638b92bd04021fec85392b5048a1f444fc846c84035454907864f25ae11b485385d1040227e2160c6f303a602a4a4382c12ea20f5c20191af07fe54f455d8b550a8251ecab68a33187e336c5ab45418cfe2d542a691290a821f945ab953d10f65d1431988990d5228cca638c3f001a1f2445e45418a9a44a497b833500190b0637981d30152521cba587a5241254f447a86a128f625ec4228a810a8216a42748535002a0b045ab454185b246bc2a0880a95031d2c3a481a9036213a4ab142c1a1c225ec42388450f4a521caaf83950046009433f84e91fd60b045dc874903d619643f286a92c7a22ec1538a45045a280c5a189cf169527965858ae5150216dc1f6937b0c0e427c49d49cf8e161f024bdc7a505b24a24517896b000e174406f907f0f7125aea43920905b21b744288bcb035255ba47ad2bd1ad91bce0e980a9290e5d2c6d3885706fa54f48b78a2f0de6108c22b93cd0d82169c47a86a12a6a51ec8408b5516ae0df416c84b5148a3184ab68deb07ae198c1878311179e1bdc97c90690146) (ReplayFast.packedGroup 6 0x4c2c14c829f1952003425b8507097e023416182170cbe035c1e082bd10e247e41a68017294a088c11242bda8f654f4354808310aa1b9c43a8d53069a0e7401394a504f6088e0c5821985a64de45238a45133231846b58b7518062a5210bc6e310dd023614f9675044501fe03e808310aa00c4abd859b0b3e1ddc3d0807f10a2378492d407f806200bc4278bcb0ca6078c905407da90e020c03e871d0e2a1c8438f884d109602344848c67042e5a4c041802f001a037c8f48bdf2b3611143418d011d420af400c8b0900fe51da046c08300fa1c74390871f1096023410bcd9f00190236a439693010601f438e87150e421c7c425802f0062003406f91e917be198423686630b32165490487830f421e7c3b2933304322a8203ec083290e01f4046802f2d26085c005858309e6242463384f70f321e7c3b78805003213bc222873baa8647ea326ca9b156a284c5304633954e2b045098a6c89df13bc39d938b0c9913be27790a689ef24247c0808289e7160c10b82e50016020ca43807d011a00c4017969309e61e843cc876f100a18cc27b873b235e5d44236903f06fa19741878311034a2d7a39dc545198d13de041948700fa00bc01882170b0618cc279879f0f321e0c172808d2d2613dc0f1903f0cba035c47983c90312062c5aa953d154254d4a3d8ae90e762e4247ad535148a581c63084d318062b6a479c1e305ca001ca5189f90b1e3c0a27bc083290e01f40178031042e160c3199693011a13cc3cc880500161dbc3d082e508da13dc326962b03120f0c32e85950b32402a326c2e5079a0f3c11d80d70cae331c01344f7837a13dc72e463385ca429c326823b09de0f4c236827503c63702279c583042e0b9400580070106521c03e808d006200bcb4988550b3a17740de81d703c605dc0bf846d07aa397432684f30c665dac3a544f3900a23cc27984f7198e46ba27bc3d72a7a54d4a3d8b5509ee2262479c8550a12169c43a92910dee19fe05980148b0745bc10b44f79472268cba288f4857b169c6ef42178106521c03e808d00625a4c5e58217057a1e64402806b1bb2003406f91e90cc211142cc8f60857b2f2c018808310aa16742ee86590cc219fc85380df2716003428584c90eee164c15e84f7056a5b846f091d0857b4d1448485331cc6005210bc08300fa2f2ca43808d2d26215410b8799100a01ac6ec967a84332ce458795352a7a51ec5aa8897147227bc7e582bd09a6065c53b4217a90e5a4c041807d179635b40468031005e21542ce85dd0cb2198433f90a701be3984006850b09921ddc2c982171bc2079a10bc8550cc606f4a9e947b03ba027442885830586529410b801709ee06b43a587e504e6225c1158a39069a268c7778bf0842f14cc1078874811b427c2a9882311222f2c853865880fb521c041808d00fa002c10b890918ce3e043cc879f0a1a23cc01991f7276658ac10c48f385ca002c003802d089220d4379421780fa0b94005808d0106085c3cf850d11e608648fb802d01ba20d41e9817f20150866172817702f2086480548f380fa002c04182170f3e143404694872d261e64a9a953d05ca001ca3d83d711e647dc01688350de6402c6a28423037a2d5444c8a39134623d48d7867f1f8923d647a8aa091e70f5c04182170f3e521cb49808d0f3254d43c1953d28f6062c5aa873b1131085e03e82e5011a020c42a821711e647dc01680dd106a0f4c0bf877891e70b940bb81790ef2086674683cc842f020c42a948700fa002c046897b0a1a21d400396930432085c8d78401060e292c33f85a923ee23cc6ff8534842f54d41eb800b10aa25ec286953d05ca001ca3d82172c5647dc01688350f721de48c68423037a2d5444c8aa11472268c47acabb23062ba210bc2e503ae4c2c41a82991e163a3410b97108433521c00580072d26020c319976b0e961d240d382190a32429cb64473b947227bc15ecb0f1672479c573407d9796521cb49808d010601f43cc88050f4235b46cf81b7001a0af4b8d80252a760fe401980dd1e5a1cea15ed4872d2654f4041808d1b3e003403e87a10f3235b40db88052a6a51ec15e864b05be2d5439d80dd079600cc47a8663214e225c13d8a3f055224b45ab974515422ba45428abb06ae443247ad4c70cb209ec25f93d48e77367c00687a10f3235b40db9693100a198432d84bf214e23d411b91df07a10af6a4396932a7a020c6b6808d0f3254d43cf87a10f0651ec1eb864b057a2fe2325cc0d01050af633182bc80fb0234a439693010621545e5897b1ada367c0068e31096e12fc28386630cfe1a0c8538a350cc201f40168eb10e765b04402864b121254ec9c593cf036d192ea439693100a54d404188550ef20a6440790a7046e1a0c3318bcb1ada51eca9e864b079a09ec16182df031606dca2b8583002e08a41a689e5294a225c51c89992a9635aa4f2c2d313ca226c91b8a3913320bd4aa08d6a93cb442c55f4583873a160a325c08310aa1de4407802d1ada25a410c82230c960d2c1a18389260d088e14c971104460e7400b473b846e35b4a3d829503b63e84a9a8805036e33dc13d953b07ae54f415ecb55113628e44f78b39057a3f2a325d53d16aa5d1472d408d8106215404680070016192c3cf850d0e7600cc41281108e77020ca43808d0c962dbc3cf87990f425a4c67a93cd048e)) (q (ReplayFast.packedGroup 6 0x62c5508c27132e2aec5748a67165a26f49594acd90a635747f4884d14620c0c9ac8043156b172443781cb0bdd0c0e1818b42946323fc5188ab5158f1b2c6474ab591fe28c454a89f993f200ca54ac4531a4d28c647f885314621b2c859927494632a5451889f924ae23fc429803322da35747f4956a952b27e447f88530b922a5436590b315992a565738a3115e22ad44fc925711fe214c0198453152a236400a829923e255acb359141158d2bc647f95ed1f812b9e5d38a30956b19f4361971f21d2307a518c9f911fe214c2e488511462001c1728ab500661b2c566c8d70b324aea55ac85311fe27e45188ab50b9221441728dd105b6001c92b845311b20a64566916500ed2ad68b680330d964a6a518c5c910a623fc4fc8a3110a2014455a82e71ba2011c566c86f158f17242f781cb157320140354ab5a2da00cc3658c6c952b0e6447f885308a65b1415b88db095204147874a318b92495c006956b24ae1374a17942293f323fc36684551eb1279616e8c0c936f20948cb496b8a1a1ba24b4c1dd070e456c71b43a392060e8a47ac5dd097e1ba2479c8550f424f0a269cac729d22b145668ad109a651523dcd0b115b91dbe41287e28ed3198432c81011bf5085e03f821708be5c9a39dc00b006614344168f088de70e547e6468d8e420b940198bf7105a1ee2341c45d1a4d085e10b94868c9720b400685071da115ceaa3816289ef117480243fd8ae616ba169c82b0a161dda10bc07f010623f4361971f191e2fd203fc08300fa01fc38f87210e3a085c06e813909e5085e04182d3042e01fc38a871d0e421c7c426807d1dc6003406f8bcf0432198c211913319f20ff473f913885a7085c041807f0e2a1c84426884b00fa1b04484902518ce0b4c3cf80192a86026c99f80df2b3600cc02a8ea11c210b4e27b8217810601fc10b82d3267e192c03e8ee3179e01fc42680830e3a1e7c38a933f01be1c8403e8ee30432108c331876510aa44cc5e38405227239fc5da886d068e024c8fd464b810601fc169933f01be1c74390884d00fa3b8c325465393463492325c46d04310b4e041807f042e1d943d087150e3a1c7c426807d0d82192c99f80df00663bf406f803326660b4c22b8e95195241fcbb4464b80fa1b04041807f109a4cfc06f80331dfa01f4041807f0e2a1c7435483d705a651eca9a8b552a7a1a0a169c9030d022f0c5fd9128842f01f410b82d30b361b52169c08300fe1c74390871f109a01f416980310b3e003406f8219241211b210bc08300fe1c74390871f00fa1b0410b850d05a70b4c6468e8d0ef50b4e16980330ef6003414d8ca885a7383414f9170842f020c42a807d00fe0b4c10b86c10e3a1c8438f884d10de21d4481800d0066037c8948efd1f86156429a8a4b1d2913ce016800d05ce08620e9c87b1b0e22ea03fc07d00fe1b14a43407f80fa020c325807f0b9e17440e9800d213e1b520e9c6530b9e213c04186c109e62f2a03fc07f0c964c5c03e808303a61a343cc876f0de6427c01946f3810601f403f864b262e074c34687990ede00cc98b87990ede1e8442a957b0b2e167c747889103ce1f8c75c8bfd088a0b7c1c183c31c3d1a3642a808d0da9074e041931710aa1b040e987990ede00ca0e9c6c11d6225ac36081d31945192e03f807d010621543258d3f19b611142238649006638347f7859b2b060232325c07f00fa020c42a868d0f421e643cf864b109e173c2e88653001a13ccabd86c102fe376c1e9464b81062dbc041868d0f322014035879f0f4201fc03e88550c961bcc00680df16ae54b4a3d86d51dc62bc4abd8f9f03cd1bce6ec86d48c9701fc041868d0f3e1e8400c864b05be1cea346c08310aa01f4046807f18be1b5215ecaed085a2afa046c59b0b3e1dda03fc07d0106215403f8e55011a002c17294890ca613cc016813904ba20d43dc90b50de5023604188551caa2f240418855011a395403f807d057a1b1406e8139001a1a3484087688d1b1a3463d4769811a01f403f82bd0d8a020c42a8e551b3a003215ec08300fa215472a8851001a1b5448186811a862f0c4b485490cbd023603f807d01062154046884f0b9e194c15e84f3005a04e41ea825d02fe20d485b44f390aa00cc12083d51d620a943cf850d1e110af65e5808d81062dbc0418d6d00fe01f4046879911e60af43b7803301ba13cc006855518fe2ae43ed806b0ed228c2479c083011a1e6403f807d057a328c3b7d0cb104a09143f186550aaa57e479f42bd80fa020c046879f0f321e843c18d6d0d5237845508b5528f654f415e956d2ab254d45c88add15de23d49bc4683857a22622c1c29b053e402a046c08d010621547aa44f3826e04e44db4219a99a0f52046c0831ada54f403f807d10aa1b143748eb11946074c111947b011a32a49bb800d10a212dc1618fa10e9a1d240c587e504325914a5242198d523a7cb22834d0431074e41282450fc632a49a7408d8106215403f807d0d8a3ac43748d6d0066088c654800d096e12fc277808d036e3784402953528f601f4a9e86a90106215415e8b55112e55b433183d70cbe09ec06b802705a615f2046c08300fa1b1442a807f0066074c04644ef85320a543bc42d38dce21ba15ed0f31465088e14d829f0ef1023603e88052a6a020c362885500fe00cca3d8eb10dd235b4a9e86a903b6) (ReplayFast.packedGroup 6 0xb141a78148855b12dca5f40a9855a028447e85c913762bc43d284eb262a28dc36586dd01be198495380a895e3028447e972e937728c457489bb055a028447b88fd10a617245788bb496eb17245ba4bb5aa6a5d0c5478edd16862aecb238b3915422a141f58e7c937728c44dd8ae896eb1b2c4138553288e198439194de9377028447b88532ad623844dd85c9014223dc156885315e3296c5788da900661b2c4138553288e562c330416382c6040c08385ec95e300bc7dd4a1f8e060b14989819727f926ee54785c92a6a2a841f58b4315762ce45a5834f058a4ac443e97571aea43f2314cfbb00650c0e30c8afc855b28c45748ad313762bc401f885310ea0e7405088fd146223dc5478aa116aa23845968d0516ea0d34962863107d62d0c55d830322ce2a145b987b7143e26844d182ad132e26ac4df82f50c520bda5bdc717262918a61f59415186e4c240a2816d006e18a25bacaf1007e028447e8a3110a6172480c84eb146e4c5434285ef005e38cc38b86dd2322404446f4b098b921b949b38eaa95e3028447e8a3110a61b2c4dd8a8f165a31f476e8d050f4a28da561c0670bdd2a3e2e491c900e60e5478a839516f601ac43a4a378b92406427593150d0a47c42d7852c937728c405088fd11ee05921dccad7157e10944dd416596aa2ba45338abb165a2b4ca1692b28143214c05083b9146e059494e838710e22f5401f4a3790a6028494f8da915e2214c51b80a082cb214c0b292748cab0bcc1f5847882cb214c05086cb0d9a0594b9588d882cb1b0c51888530772430436681651ba22a3c20c961d002e02842e488d508ca2b0c14e82970e2e214470987dd0fc62dd48508655008e043a561c8530772587456149bb95ae2bb45988abf14d626ec5524ac38142235451886cd08ca214c14e8a8f0d863744b928dd10b9221cc684834d0fbe1f9415a85e90bde198c02b924b063b0c74561927115210c76584831d27c12c269628a39147e266449691e505e52a3e1dc885323290ee642980a107724a7454788db022e4d6a547c853253a118c5478baf11ad2a3e2318bd28773028442983b9253e36a45478af1822e00ca547c0a10772214c51bd5af11ae209c5fb43b990a60ee43619274877302844298a3710a628c41dc886f007e028446a8a8f156b3fa46824a8f8b9221bc3d881cb11a217a21dcc0a110a628dc1dc8a4b10e528de46d88d9022e1b34b9543b98b92028442986d31ba228c471983b910de00fc36688d508ca0a7451b85e90bda3adcaca4a37a6ce1a143238e130b5e1f7c42691f10a5e1cfe226827719790ee65188e330b92028442986d30a220ee438b8a372ca90ee642996fa863b44bc9368a8e856b35c439f87e2814328c442985c9014200bc01886cb1eb2235c8728423182a164c2cc86590cc2198c9b3867d0772116c15a83c7077a0f24a9a880510a22ad457390c12e4a2ba45aa8aa107d60c7426a8a39147e26644968abb08f235fc154930095cf0e4ca084ab5a1ca201415f827b02fa06dc3938cd7002a3b54ab543b981421b2c8728a3110a6172446b85990cb219f4b9286610182198c7ac84231af200fc8c08ad316aa2a8482093088143214c050883326b6235a050c3b901412286b9b8ace8b631cfc03543b98b9219f47ff86c31bfe1962050c02d1462214c2e485b111b211742308c8d1ba255dcb9280a110e6335c55a834d258a2a8402b93a916aa17a433195f12c9a5bba050c29708c211742118a3110a617241dc8851014221bc4398ab50f560c041cf40a1914228c405083028773108c22e8461052e22846e88a3110a61b744028ae710de21cc55a87ab07720e7c184830b23be4d9a573ca3115ce0c0a450cdd11462214c2e488a110a23afc57848a19aba3fa45aa8ad30606005cb9287a71c7e5984112834d154259340c58c27132e26f45748b2d1d2e299a2d8ca3110a6203c152829f11b616c44508acda11e4872450cab500ce21cc0588057069a3dac66b886f21821724b928acd10a20b0c5848fe92a6a20145aa806b0bd2198c34286490b5e14bc27c8efb00160ba41e883d71672228451c89991ac20bdc9578a9c96135c942e485110f62072c2f486471eee0034172817b15421d3c5698b550fca49c2566d1f10dba20143d8806b292e14bc01285ae956b21bc2e48fbf0bde2ad455c45b1853e0a6401690a3054a214c2e48acd161216c4428956b1fd221bc439880500d6508c18085ee860b1394a1140a19612005c4298b752a6a201405083931a92088403581ab060a4d9c8784b758f4e59849ec82e88b6300b415290a305320a7c5668b0910a62dd4b0e802d054a428c14c829f159a2c2436e88051462214c46d884d22f62dd400b85b115ce3c641e683d50caa2ed46a494ed235d2ed614c82a52e2245f403590f095cf1b7400b9535109a00b42e480a1072608840be81ab001a310c9b3965c81432b4c5aa8a312e4a2a84050866315d22aec1a7860524e2030402b8ae696eb47c42e480150dba2014ab5966b00d614bc1fe85e8961317243439585115e423c8be85f0959b214c51885c91952374456688511d7e1364578c04700a22b9c33180a1ae4a55dc5698b552c9a2a84ad38a3f125a2ba455d8d212d7610946eb80a114cd2b9e2e4970521e12b365188dd110a635747f48017159a596c3d38e3f044a59845698b55069a))) (q (q (ReplayFast.packedGroup 6 0x1ba43bc8ebf009a14740ed9626836f0d342e485e90bde198c34280570b5e14d452593c701620c741dc8aec82d7214c03b80a10f3e21bc47e8fcd0b922dbc0b581b709ee0ad4017882b0a124dac67693dd1da2079c4269601001a3b7410780df013614c42f38054856b17246cf82adaafa17242f48685001a16bc283852c836f05ac2e480a116de214c03b879f10de1b2c36688cd0066192c17380df1e320536a2585e8822f05342ac92c300464ada03bc0a11462172408b80770e3a20840b582ad0d961b340db80332b12160c7bf82b50fb90ab6410871d10a6511412885ab0a1a457c3bb93d30542560a0dbc07702d602842e48bd110421c7442986cb0d9a384c39d85f12d32011c9a7416b814217245e8885314b636a41738b75001a2f5472b4077822e028451888530b9206dc0b587150f32214403b82ad09ca0afc12892c32b1225ac028877d005a193c92d42bf8d961b344b542ad8b925b043a6936705fe05ec2f8804705d101de42985c901421c54428879916de484c6b682e7001a1394b6087491f424d9cb2285f12ad201da0b5c30502d606dc08b80a110a6172436e82bf055a52fc004800b0e3e2144997839305d10afe0b583051ae2028442986cb0d9a562415f9730860b05ac6b881b70142214c2e486dd060a13dca5f871f05a628d2182c1b702d61b742e480a116de35c442986cb0d9a562415f912906091b76436806b211e2012182c85327e61ba215fc6850d0e476c402806b0dd105ae0b581b7022e028451888530b9248742f485ef100a4d9c1828a8f073a019c20c86dd291206140bd827b057e00c4016873a8dbb0ba499f8850860b48740b58fff060905ae2e48fff022e28c4429921d0bd217bcb92866300ae1b74547816a8dbb17247ff85e90bde015c3318a31243a5c940db8117014225c41c986dd249525c65b7839f1ada1da603693f28ec70b6476583ff04d20f4a0dbc0a124b206dc429887310ea23dc55c45fb897e3b421a0c50d0eed094641594b2836f28c40db8251183e045c90e8164860b045c518816485c71c7c42842518142496460f80a10b92440c1288d6d1c024cfa128c5c90bde015c2f48663243a28c4b92811702d506de60f81171462214c2e48a8f243a17a42f797250cc6015c0b5c6dd16a9045e05088530b92191c08b871d10422f4426c8de1001a15547828a29253a4d9c47b8eb72afd045e2e480a10c8e214c08b838906fa05ac38a84d9060a00320b5c117014217240b58d71036e0944365958905c61a14b9842e3a3b62f544168b9c84a335c442982ad297e1c7c3b492ed10a2236c196886d0ef906de6b885c90142191c6f0871f23b61a14aae416b86fa0e1c1c4816b0b92028432381b710a648742f485ef28461a1450d82e30086094436586cd00661184b094251801228c42e492c30062094415f88052b8105ae1be838908b60b7c2e4921d0bd2508c78c91e8822f1724050864710a6045c00b816b0e2a1e646ad84d9001a21c42728fa1068226ea0b5c5c90142045c0b588530bf64ea443a8fbf157117ee2e480a1022e05ac2fd462988c2349a2fdc0a110a6172443a85ef0c5217ec36586cd1db6597ca1141178142496408b464785c25222314c0a110a6172443a8ec10bde17eca1182d7299e5d9a2fdc2e309b2010c0b8c765068d05ae429845b1bc20b7c39083452552453c10c4117814228c442985c91ed62a3c881887511c223dca9a880500d617a4331811702d62bb45808a89169e2cf456b8aa50e0a1e520b5d60f147226645748ad316722a846078a84822f028442985c908b6378416f8f190ec6237a054d2ad1685028605480a111ee23f447088530b922bc4694817102d6045c97a85fb071221b49e386470fa618a45cb47d3a10e59aa323c0a90bf64f1c050886d0712214c47e8af102e234a42e4816b25ea3c6c0db94230fa614c40048efa8bf7028447b885311fa02a457881710b9234a40b592f51e36045c4708a3110ea2ed436688cd1192058c2fd864709ba01ac00684d90f9e2c22323c5ef28460b8c02183448bf717ec26e8529001a019c05f45fb8b9217a42f78e1300ce1c8c0064171945e1e9427593c7251628da0b5c0a915e234a405088f711c217240b5838906fa05c426e85fb275218a42f645fb90a6116c6f082df0e4e0ca60c381832e7509f68a7834a82d7028447b880501522bc469488fd11c228c442985c910ea01ac2f48bb50d961b34466864700662f1c0b8816b16a905c642980a9210a17242fd942282d754d443a87831a521724402806b0bd2198cabb832915a628e46b0899913de297413e93670bde52c418c8a8f00ce2ce40db84192e6e003489684ad0686213416184c902e213e42e1875d154205ac6668970978f0b7c78c4bb5807e4f746f09279030644c2584c6292e611f4e5848a310b92214c05088f70152045c20c85ef2846286c26c86610fa61f3c3ec88df04f6118415f46298cc628ea08bc45b1b52296c08b8628947b0d8c52749bb937606b411582730ea126ee2e48a3c86831b2c36688cd006607641a0834305c63b6a2fdc0a910a6172416b837d10a235744dd8183001a131c5da81d9097a3ee45ea94cf0bf619625dac1e9054644d48dc8edb11bd26ee1be82d710a630b483183428153028447b80a916a91b765748abb16962a8443e84d587d65aea0a4c3eb09aa) (ReplayFast.packedGroup 6 0x401c1748659100a25c46ff806b005e169c2ca86f50dee14cc48080fb02be1b6c009949c92e33ffc32a47c58b4e165437b80ad0a5d1f0e9d48fbe8e77104455046dd8f361c54b6046cd8b2a12fc96146cb926604c446f468dad062d52088c1110f8919560268f7080ef1a1c45588af00ee09e4404464f969e1c1459e45238a0e1322182c70124c252c2128c2252931036e2e48a2680ef139c90e40518c9e0c1403b82510cfa10d462880510b92195401f868d0a46036c3fd81a700191a3603b865516ca0942327c5c9060a094433e8b9700ee19642a685ad18a241f403b82510b9219f432a864f06091956128830500ee19f42e48b9705d25682327c435297e56b2325c7172d8119262e494d30cb518166118b268bd734c44ed45ab8d0e1ffcb40458395ca2d1c5678605156d13de1bd8344860b01345a9807704a219f418288e109ee40e4b6b44f780ee0c1447090e5009a4d22182c25100ee0c1427b847e8a8b1e2c57e44f79202172433e8659089654442f44305809a2d4c128830508ff172433e8d0b275217a2182c251060a1b6cb6b430596962bf42e4804d00ee094433e8c510cb203742a2847f05d2035c06f86d900a21754318830504a613da2a2c85b05be4f7422d85992d7e428c1a1939306960ea405385ea89ef21f45b58abb16861e2c4328a2518c2265c5748aa1172236ac1f582c50fda485cb6f4305ae3610840138545060a003223fc07704a20ba4aa843b986e6299a0d3c71b034e1d2a196cc69004e22c413a874a86570f0c60088b0863b51a4ab6430585ca00cc1208bf707990bce1c8935285a738b481b42bfa12222ba107cb3d154a351c544411781b64b0a088c8390f8501462e48051022219f43618c51172e10d4a2281310a1a32348af411180a20afc08882d300a2083c08894450b56208438e88590b922e5cb0a850d05ce1dda088c0510b922f44410871d10b21b2c3668e13022e3b24286811105ce011c87842bf80a2083c2e482bf288a16aca5f94452c2a0b4e410885911ae511438e804d26ce1a1c44882d31aae244a15fc8590d961b3439d80510e3a20847098bd5041e01342e482f30a1a0afc00485551fc249fa179c8592b7a1ba215fc50d096e4872028c8590b9201dc15f830500a219f4174832b0cb1014618e8859060a1c542e48851057e01dc107804d05a60cac32c86610d124d9c0288dc92d8200bc27295891ff60bcc92d877c86571c542ee8dff0e9255a45dc431d860a1c5415f807710b2172434386591ff217746ff430580ee083c42c85c904a219f462886591ae2585480288df105658dc94386f685ff2d6456a8aeb0c0a2af2179d33f1702003215fc04d2c720afc7fc82e78e8201aa15fc04d2c720afa169c859105a401446b845312250afe02687b50f0601dc10785c90cb2196c29b8d7104a20ba415f82d311c22404173880f0ed6541c1798a2516a6013443296d71c8a50645b542f3aa6a55dc6308a0316aa55b470d8c092ba10b9e42c82e685d323e487242e7ac2a237a169c859158e236c0988032857f00b4a83411790b21b2c366873b0e2a045c27282be85532acc70a8ae0841f083c38e88211b522f54a2392292889083e1548859009a172403b84f7041e1c5493e879d10a20b9c16993670d0a1a1c33e8df9105600342e4885105b249f402684e500664a7c22f80dd122607cc322826d0e9d0b4e2e495e50bd1083e03b82a90b92083c0358d711a9e2012107c2a9009a1ed403b84f70b92083c33e8c510cb22f7c06e8de5267a379442c800d0e76075c41590f8841f0aa402687b500ee21642e4820f05a61a1c6fc882b1b3e4b0c06e82e885a701dc2e48bdf05a50ba639d800c85a759e499e9260841f01dc27b8859009a1724004800b0e3e376451a80330a924a7c22f80dd0cb60864372868705b2244c9c582b9041d0ad638a84e524fa55c2156c8590e3e0b4a154c07704a213dc42c85c90cfa314432c8bdf01ba379415485dd0e422c42154c8590d1a0032128c04d28cd083ea1181b782a2370a0bdcb4d16761f9c5ac416b8f221e4c53b416387d62fba08bc6cd0d96216438a96c10e9a1ba4a1981b317aa304c050c1db1ed101de026969080ab065c551404d90a601dc050879f10de23dc47e85c91f9a28c40b580550e3a20845e887770ef2141c284832d03020034023804d0bde17b428e8e13288a3234095820e80ab05ac05080771f9a1e7c518885300aa045c415825126d60cbc46f411780aa01dc05085c9286a214c3cf886f11ee54d40b588fd11c23f3451881b709ba4ea4961811702f6036c0198163105a4ed48028c8d0ef61474107c0b702c905ee2e4879f1f9a50d443788e12a6a06dc9d485ed26ce198c26e92c3022e37fc402834d055a4aec3909489030a191c0bd8181024e0b6c3be84190a3a09ec05b82a9041e2b8430a8a56841f2cb41dc960f147e24b4179865507d611fc0a3948114a9015603b80a10b9250d4429879f10de23dca9a816b11fa23847e68a310d961b3446481b709ba01540068721291206043bc40558b921e7c7e6943510de2384a9a81b7275217b4324866302c601546948cad071228ea02ac5ed0cc6132ca1a95350f3e21bc4708fcd069a083c380884d00aa020477f86f31dba2d54b078a3913de26644d18ae9056a3b1c55442b5a58a0c8c212832b257e1cd2107c03310a2)) (q (ReplayFast.packedGroup 6 0x250c48e8141018a04922b9d2eb0ae52f5e42b922c96db17742ac42ab88f211ec1558b6c96ef04dc15b47758452089c15c81b88dab009c6348e3a8da3213442784c8867f0e5c0098b77045102460488013072e02ec6788073290d0ade368804d0da9028e0ab8e8a8123024415b82d701460e5c03993650bde2f5c2bb91c8856f0e5c15b924d00e64d940a885ef239202742bb8d8681cf013407342b78122028e3d594f2812302441cb8013014600bc04a81511a5e493415b800b25250ade1cb80a302a23a2c037924d01220254009802f238a4bc40d580270b52521a051c091072e004c0518e8b067e35b40ae815719020adc01985050b1e357429a800701264bc40d5973e856f35b4048839700260adc20d8229034207646ab40a381220e5c009806500de028c3ba9689192a14c42828033013a0adcaed4c95ad12136c3aa8027057235e2048c39700261e8c96d81db012200cc2848d6d0a6614c403980652d12164c26f9651192a0272048c7a3072e004c96d8091026a05440068e8b0a0e01bc29985310ae21d544e4802683b7076c15b82289b0f0b745eb4d799aea08a4250833b03dd35d6018802d056e08a464684a09adb0e5c0098e8b0a6614c40ab85711ad71d54a1d80269aaf07bc018802d1aad35760068775813a125e0d081d5044d0cfe1cb80132b4a0cfc11484971d150cfe1cb8e8b072e212418981a117ae004c0ae81510176004c19f81db0eea00cc2d18532867f0cfc0f780312cd6355e289877f80120272178c9ed23ce06443bf8c610e0a37bc695848705e20fcc4ed893b0b8a19ea6a9c8ab0aea1bfa6a7c5930b3e1bf2672c07519ca13ac4b38ec11a9306a46a1c5cb0b9a0032672cce519ea422a69fc07506fa32b4ad183110e8a04342f94ce5908a2124aad8d0919c934861c78f169a131e949a64ce599ca422a67ad64519cb006466cc075072a4d8c05f497786ae071c4bb8d68998f103448288ac997b240c45688ab17a31a5484b4ad5a206020a563c2d9062246cc03a8ce493f3215438a87990b3a2aa24ddc3eb085a431c0439111147d23a61b2842d106223064d1808691170604424884f109a16743bc88250f9631fc019454595aa49c455144659192232c09d435ba3da2e840848c6886572d542e4821d21ca1a1c6898659065611947b7432b809a2444a488687009a3ffc7df8dff0ad613749d480fd008a00bc0188bc32cf20cacb20421d96a601341ad954d043a15143c8c8e916ad1dee0de877a86b72d4c5aa8f6f06b615168148465920e1a04ac3435b96a60d6c23286a9009a2d5c5a18b5515d22aec4608a47125257fc2a285d720510d6e5a9846516ce1aa40268b5716962ba455d90e111060d6c6de446588ca1c545a98b55205201342e494490d0e2444a0f944d09da512c17380d70659119623294f28d87220c6de446588ca51345aa44658b921aa402684650cfa1b043628b5716a62d2c5aa8ae915762ce44418ccb148e24a4aff87910c362bf468585e914ce512c96e84dd09ce2f0c5af88b104ee47dc00644658b9201344888b550d0e0afc2f4404d809a26ec3618bd1010623f4b8f8bd3158e50940268bd1010626ec47e8f95009a26ec3618bd1010627e465e94e32e3e085c47e8bd308ca50e41d18ad310a6235c40795772a6a2d2c5748abb16720f6c16687051116252c29b8a392a1a198c44f49f997a226ec36188fd009a020c5638bd313f132f64dd8bd10d860134041821728720e8c5aa4ca986b229a2651c27304f2129a63dc1b10e9531b642c8de2970351142308b80845f1e7483c40e9822603a41174c438fda1fbc49d4bf990b6116c46d46238c462bf25faca7506ea295a5f8cae906b62aea5eac9db19b20c825e9c859105a235a5e8cb53009a40a25e7c70515c52f260a895b4839f073c8c14bc78f423522502cdcb2e45222e5698b3929c62d2c4458705140a1efa5dac3532be12e7606e92c2972f05fc0f34b81a84a51125bbc41b02ee07ba5bad66715752dae3908dec96cb06a45e54b1184d2092a584c1af07220c3a27bc2d7012a13da580c72103ae16723c9cb530f262ce2578cb5316721e4457e4ab986b62dda554c715272d28c642d95d293770134a4342a985522b2a462c70529e90b4e45782d311551b362a28b428cab4e7c3f14583a6e2219217fc1dd26d50ba6366866083bf092c83340e185360f3203bc85b08c2077c170834a80a30d94938404d809a172403b86550cfa1b0c62882e90cb2153402888e126921be40aa958f0896435ca1040518caa1b0c6288051008a342a028c0770b921954361867d0cb215340268051200e0ba462880c1086a2e5c4dd86db1ffe132c070905d001a552409386d31462511437c88c516ce2404b5187e50b060bfca9b8a2513da4da459c40e181c200ca4ddc0770caa1b0c6288051200e0ba42e4867d172e10d40708033001a5524a2286550d860ba42e480770cfa2e5c82e805118a2049c37c8901009a401c5a98b670bda28c402b92c516d6219451289970d1a5b7a070c02d10520384006872513751e4e3c98a8494ef065c5504a37889a4d7251acb3d19322d1a518c85b1e3503860168da901c126ee01180211d5a20342aa96d492e31ea49d7407780a201342e4897111c201dc86a89b10cfa196437a85a71bfe3ffa03bd44900ed25c6028804d0b92195433e86c318a2) (q (ReplayFast.packedGroup 6 0x100c4348ac70a0633c4013880900ea091c8ae4cf18eda3da42bc8575243a3c3c00a968b1ec1140e3b68fc9195623dc4708f6919e220242bc921d0bd23c3c42588470b963d84436922f1f062d5caab850299e32e643fe807524792b1e16c8403053605fc73f915d00ea2e62434c76d140a130c65588f7120a240c16c8403237a0f4c098886906222b1c8c38579243921a616c83d302620df4525886d10d2372423694590062535c573884b0b9617243bc91c5230e45d42f94ae78bd217b42bc8b5e940b130c655876d11ee24144818f6905b2100c012802104da200c5738ac7237a0f4c78a801506fa21b443480dd0b924874236885123b600c499f87d289871db447b8905120623847b482d90806228c7d39163140a38a434d8ae70d3208fc134823b002a0c3c18a8e57001a0df443688690bc63e043a88851005e3f24261871f0b5e14bc5a18b57016a33c427d8502940b28140bc8269001a3e2c0858f9f06221c64436886923ea1d227c5c00d00f2009c188915d0aee21b4a49476d880622bc3b68f8b1f7301347d3c68700fd1db620188ad115e15ec3b682d9000e3e7c7e3802720f601149af4f9f8042042c8ae4f8b880622b4457857b0eda0b648b1826d1c52009c502810b02f245727b4c2d908060e548d0830f0622085c03780651e2a09a40138f69115a15ec4574f6985b2100c1ca831100de468410b80651e2a0c3c0bc8269120a23dc7b48f81005a092c5cc800d0e46009c017854b0fb620dc881925913993e0616c80e31dfa11b46c54f1585b2100c78a4f69872a100c8d08903222e240c5968403072a468410b8b1f007a2ce27b0c2d908060c3c1888e01139a01d478ad39123793c3e16c840307264c0cb638311158e01b403a87fd20f6038c0168131049646f23b6c2d9080622b44578c3118d2200c0808dcb03521db23dcc38f0f7113067c184c10ef93c263a1918e9e0b1fbc1f88e688b0f32c440c85870ebd2f4647c8ba117a222b250bc889142d1b7e3fb87171f150d7e5118b9b038e0d7c5158be90f1a1d6c41f83250642047c386875f1b2624ac30b808901162e2c48a902f0dbd3c0e42c8eff8f3a1c543be4eef832217144ed496992d219a276dc267044925a65e2896898df0b1c63748e9858a23a276bc42d069e0b142b94ed5a89e503a4bbc19712ed3b266848a2e9d8f01c40ac80b69d7347b4348827917413aae2d48ed69d531a442f64641a68a24243208a1a9d3b1a4480c4ddb9bb62cc274bc90f2181307609b8097230a307272fce5f13720882728c68f1ca13a3e16b93529cfb215438a8f7f266e1df272dc849108e01d48cd4e578aee0c546e585e70d3d36e642b934502ba550c0178db89cab47140178f211c8b1bd437e8e3f820e057a71ec9091cc5319663288649c63113408687231c6138ee226810d0e461d3c718c577097243ec0134e2f8b9613942f8844d0e9d387e0268b1e9c2b1abc3558ac1009a2ac2709c579189938461738ffe9bf704dc05e4df9a3c6330a6f7c5770bd9379683990f49bc7008435143418bf64cf42ee83409bbf165c5bb4ddb8c2a29aa6ecc61514a9375e815804d0b6d2f3eb81842d179d37261e983cd026244626e1c6b7118536a6558842d15bd16de2db8e3c9b3f3b040134add95da19ac56e48b991723c9a44ec3db1139033616e80cd22f1367676e928900e60e542f988750a5244126c3d2712dde43f26bcd07f25420f3a6b6c6c10b4e1bd26aec691057d194e665842d0ca6291a5ebcad31542299cb768a4713324b145eb8ae89aaf3bf42364d2595322b846928ab29a9b5d14b218ae89a4b10b46924cf1a9624384678913b1106221458e4d2f85ca3f62678ca471ac2594a64ad6c7004d2f5e1b28fa6958717345614b13817e02ec2f98107217525a645787ff1c4d1fae0d880268ccb05dc7c14207840e2c8c598866516251fa64818669915a22ac2028e268ae70fac81042d5a13647240fec44d2771071642a87a110e100f642b86d9007a3b7457e8d4d032b0b5c1c48857213a3dac039926b10ea082c10d83431c4a15cc05f403d832a2d54333887f0e5200f45a582d70712215c2df86ab0db20714003800b0e4a07f484e8f6b00e60f5c470831311364be451983431c4a270c487863b119614dc71741c58e520b5c1c48ded00e607f20cac2d710ae335c63e81fd031f427403988a7212e050627385f2818b1e844b4403d90ae00f43f58a84807b215c01e8cd711c20e244f688750f061c140e2873110ae00f466b88e118c20b5c1c489ed10ea1e0c9118b5511ee241439489d911121edc0a087050316065418780c50aba425a01ec66916ae53945aa86670e521edca9a88890e0a0bac18c85bf0d5632545428bd718fa1bcc7b58b4311c239649608a39146627bc4e187310e5e286431d863d031e157c25780c3007a0b52334ca4511121edc35586d9116a19a4a9687e8992b215c3f5cedd18f919a616b8669081a53240fe46698f6e59b43f541418cd216fc35581408fd722143558a450fd331f43799758838b0df416b87290f6e54d43f487eb0b7e1aac44488570e0a276466b890511ee031433481419d5218f456980c108063bf41e98e9d061d0316574837d05ae222442b87b7122e24ec06281258de631f2062cb570d565d6487094b71686291c52681bd038207146b08343068e43ac8aa84230102) (ReplayFast.packedGroup 6 0x7161ce81c497a73d646478bd324513bb6776919b169d42ce47b8ca71cca112c2bd90b29e6f3b74b7e4803a70a38a44018f3680970b7c22d8bf911b2167c499883326b20a7c83383d5080e012c0714d7b95d22a8458f8a851696591c1628a17038e4ae438589a113ee2d5c5ec875b11ee35ea8fbc2a103d947d6596912f157526ee1628363137547a64848b2ca3cb0e648814f819f0218f271fcd4f0b2638fa8e7d1cf23c704ac9a540c5909e212c0624a3da3c6295c51e8a50a3c7478c1b4836514e9478e548836f14dd477e5288a6d23a3368c52a51cfa69646340af51bd963e22245a5519b91122c8a8cbc1d72615316e38d943c85532acc54c82c51f66599462d82a89f673ecc8e78a90a32b1c748a8882118da04e415b8ac71e0e166c6a24927924e21ca8c8ca7314ea2a2caba8a7ca1c710947934b07960e2c12558c5bf156126968718b148a2f52c456889da840726945f4892b134227b438181c72626065c10185171ef532462e2893a91db29f453a88ed19211dee27c877a963b236409c88d6830b04048bb83cf030a092a568d3bd15a2223458e4b198d6e2c628c7c85311fe49228c6d34b0046041c971518190fe31844ec889b0c7a0f5c06083d0a2fb13943a750158af6113480a517b85be128481e8267079940f616f82bb05260f32541d03d150545be71386fe8e1f216c679850122dd05ce38789db02e61d728bccb5715a62c7c8b8c6b72019405e38e9016a16b241c4594f4f901e2eea663c415216921de482840d1e9e331c7e387ff10ed45be3638032a2cb467434b844d19791b7e48191f88b771b7c2dd516390a623dc7f44f099e124282789c06f1e2531ee4c9863a8dab1e949448845109231ec36a84151c75455e4818cbd2272105463451538e3606ca8a0ce27174144ee02688f90d3d44e645688af1006389a63dc80318f53cfe3638f3ea26b0e5492c51339eb223644998ecd8b3e0ada73ec4b71cf938ee1ca8c1a986312942558297057521de085838f091621dc76645bb8e2e1fdc61888ab021a009c13a8e3b0b751b7e3fe88ab17f615dc36f46d58f4a1b5279fc6c900652ef679f8efd030a2ef27c1c00b0e423e0a898c4690b321f7215ac2b51f411df62ce877d1f065624b84512f92063daa896c9031155410e8218896a25319ac58f476d805e1db2893c6b70cd64b82762cec515be374c558499f86a2267a267c919099e2eaa4cfc2c5199a267c5ec511f85b20f4a5f5cbeb1ad1424e34e810e9e4f0b348498f26a22f212c3ee85990fc144463ee87e30ade155a33bc677199544361f59204a2170dfc63a50fb8aee17ba87cc457223d43d6038810d0bd943ce1ca8073017543a61cd8c46a1cb00bc018846aa1af36342b5832d1ae143561e983cd026211b21fec3fd238942ee1ce9102a16f21543d0886ea16b38b445650b3a7162414af048e591ca1ab46c250b18d12020a80ac3cf0d7a04040134e61a0fa17b480a969a8b8f3e6464b420b8416084ea3d9758841737c416f88572162020c99588bf117624c4211880f06860d1404080930b6e00343919573100e131414d87db03d21f949e28e9f0426082c75680230b8e5c8c1eb8b551cd228e44eb95cc8b8f398405f8e950b8e0f3a858c2df10ae3b7c858932b117e24c4211800d01260d12858c8571dbe37c47ff8e110b92342c035857909e23c6cb448edd237139867308d78a13f0b5c6f383111bda069420e4c538b9e314a843c2472a313ea63868fa8a10b17342e5800d109613ac4b84edb833e3b6cb6c50818c36299a153c03303c24e7c41282a6a0e71c840f08f0b0ef13fc627894b495ff5b5cace45bdaa7241cc5348ff10b9a172c006861903522bfc3cd85bc9fe341cc5349539286a3fc2839d0730f365b5a83ed33527e941ee09486f6a0e754e483994352dad31ce3a58749036231ca83cc0750d2617b2839c5cd0b960034b6b81a90b79418e71386f5233a22ac2ba8808a0bb3404370852ea08300cc0f3957aa06f502c3ed90cb0a8e00ca0dac27703692c1e3568b06a05f3aec44c502b91c230bc4d8502190920c3a80ec1d70311404622483cca0174c7c14e94f89ff31de42ce883486c32aec1b08a66992b0e2c78b875519293fbe42785e89fd715e42f84fe18af217ca7ecc0d10cbd11ce1eb84729fa701d42f84acfa71611242534ab7959e2b9455b8ceb14c53a1625284a91d0a5c6254ac90115293f2613382ba9f8b2d0c55d969f1509272eb4c945f0cbd180e61f8b9b1dce180c4e54fc1859e0b4448e853f02353eee336889e9c7f38fc37a4fa780e63aa27c5d36723913d8e0c8800122ae0bd407a8f6295df2bbc0268ade85ff118423182ff00653e064e18a3285e70e4400987a9035e0bcc7f5948f19fe0b74afe4f61a6ce55fa78ac8bb052222fa787c9811232031cb7f4e898b7e084272bc8530a0223f48b68e05806637a6363929a99e30e3c8d64cb7908e32dc8e480732b324cd2376c7a51d9213ac6848fe9149614d437690190be6212c6f44cab95fa299c7518a848d2f22bc34b8fc697bf22ac0389036958f38cc46c859f11b528161c78c468edb00c42364503a64e22fa261c76d12063da4ba1421f89860024003876d11ee01fc2e48fa717be44a410f8e891f85130e7b484c31c0a1db2261c4c31956140c6348075224e21a63a385f28a0728142618cab05b2))))) (q (q (q (ReplayFast.packedGroup 6 0x21543a98125058e36ac51c8a3f1332268c4968a8d16724964b22834d07122a142c08abb22ce06340e74a8d809a2c7c47b8b5510fe23fc57488fd165a199c4708ad3024a36ac51c8999181e2a0685d8a84824b04945504a7799420bd24f0c08707d63a1a4d6ca391b5523d609c8eb0808701345ab80830b9221d417385ef00f201344398e11121e28bc74f88f511c226b4a8285c918ea010c9bb49ad965a1e0c02691bd0d5e36da47ac0830b9221d417385e926ce01e4026887311ea243c74f88e10f0610240d88d39129a390a47ac0831c221a0602887b08c9b17249b385e90bda512c2738b5e8a3b01cc85e406d87261724547807323922124abc8f11062501460dc805100f2201403687830f5601ac0268fff165a134c277d4b116ae438457e8df9168501b6028806d073a0e4c0b8807900da0e1c55d839315420e7453383992a6a376c044851d15d101b602881b90d0201e403684d3009a2cb4402864d2a6a46f447a8879121e26b433184ef112d26b62e485e90bda139ca2584dd16be011450d800d0572004c4b8c19f045523d60268079165a54d42e491bd16aa2d5c87086af15fa49cc33185e909962ce49638b428a3b374c2a0406d90f21474026807900a21a044878c452606172442495a5192a01b43428c6b00191a0628e80511a163ffc33e887910ea212442b93a92896011434096c72606558c270800c8d0301447ff867d289601e402689091a16201432695350b922a8450d8b550d0219643548b570f735d14a32974c8d0335c46ff858d00263e4a326c04d11c254b4a9e8fff073201ac43c451d80f22014028804d0a3a3ffc035864d11c239aca9e464d80f22d5403c880500a214747ff806b1a1619f42e493a928960374022864d0db60e4c1869411235e539c27384e10d82005c0068ce300651936028851d00f220147ff806b1a1619f48de953507ae015c2fd944b0c82215c55d8aa1058a43f41a78ae88bf7311443a8aa1069a0e1c9bf90fc8a8301345ab451d89a601e4026952d03722cb41eb9535237a2264277ca33187e2d5c357821289a701e45aa43a3a0461cda0b0c7a1070e0582196cfb314a62a341b28aaa85c72a442168aa68553385455941178b92045c33095a9284506e602887a110aa21bc881839900f2060485d804d121e05c66858fff0cfa4162028c051073a2b520b0d0571a2209bc0dc4051855205c403c953502c2013403f8b5515422c3c533805f15d2014456942a987322b5208bc5d1001200bc08b41718106013403c88e118ce54f20b0c181010501e603c868102e1036e25584a30256058203cc0db01062154026807f00f20aa44818f9510e6335c1cd82d28553036c03c8f9b01b6020c42a804d00fe46943798edd1e91060642a91a680f301e4481817181b6521a03cc17100f2002406d808310aa22ac0c087990e2a3b4c80d8c6910e213645b682e3073d060606d808310aa013403c800902e201fc16993d7178e174445588af04f23e74b4c89e516d6474c38087b916ae2b4c5338abb29c63f9a0b8c0790ba2036c0418855009a01fcb388cf9120a1f9471688af194a0f5c6268bfb0cbe5c8406092b710a23d146338a8119ee05c496291bd0302134a0b8c855070605c461c41818e02319c8de82a9187233dc0c042a98e0221548de87830f3e1d940c08383068d06060c094c3186610dc71a89ad13de268c3268a770e6106064a589ad1c6a2aba03cc0db010601e43cf91fa80f3036c041885500f22414437407981b6020c99f85fb10aa013403f80790f3206046349721065a22c43a5885116ca388a0c0c0db010601e43cc933f0bf62154026807f05c613bc005851d011a16741d1865d037a06040f192f92cde03f407f8315003a3764154451d8bf6036c041807909de002ca3e80830f3221544818f450a8113be3cc933f10aa13ba171c0db01061e6442a804d05c613be5e5865f18fe196407f808d2012240c15b42e38f3221540058c5b03462c040eb89e112e24c2c28e883509de089203cc0db01064cfc2fd804d00fe01e4169890305c638b445880ff0cba197c2e78ee3001a38348cb8f4885c7013406d807f00f20b4c4818083267e17ec7a480db01061e84026807f2e42215442888f517962c040eb8835261501e603c80231c5a3cc203cc5fb01b6020c42a804d00fe5c8403c800d0b9e0b8a03cc0db00f2020c2fd804d00fe5c84a44939b004e2df465e89032ded2df606d947c91eb01340168ee31aa11f0e1c98b7c8bf717ec06d912d28f917ee06d808310aa01342b785fb0f421e644048e2d04f222bc481886d0336241406d804d00fe3d222fdc7c30bf64cf45b647c38b3220d4749802d267e23d206dc0db2439087e0848275061a105a06dc7c30d0e336c5748b4b043e48148fc8b390e0a01345ab821f1542466c48188e10d0e17248de94ab17ce2dbcbac8b4321c2291c52289ef1ac2280c6118afd01b62f0c45887e5199a1efc542853729e219625f3c04d16ae466c48194ab0d0e17242f4944b01ba3efc03880670996087c55091f91672238466d91bd001a579425684bd09c22f0477182b71bc22f0c3f28e7f0afe4de455d974521aa291c1a782c5109227bc4d18eeb17ce1e0c0468b42a3f31a1c2e492090bd23efc03891f8a413087c902c6870b9254228ded1bd009a514a8fcc4ed18d24e1a8cdcacd042d) (ReplayFast.packedGroup 6 0x7049428b39009a2c7c01d888115d2070c5a185bf18dd07060748b5710a6070c0e088e119ae2ad20e0c1c301d22d5c0e08b2d05824dd43d28d048383070c5b989a118c203a45ab804d163e00ec5748ad307b630ea074c03b15d22b4c1ed88810386027ca5381c116e603a46b28ef0838300ec56994a71b462a841ca81c310ae32b40e08b1f03ef20bc04141c18076223c942885715a6529c6d18aa1195a0e5457486b7259a198c3358b0f00e6427c2f9852919b103a65698ae9084e2a145a18abb16e60b341ab81c71ace26844d18819103626ac4df83b101d211ea01fc03f163d063e5ab8b4315765d14a148d6517b100ee5aa8ae903862d0c0e08aa11ed22b4c01d88e111ee240c5ab8b2d295618248068b0f148e063c4d1884905ae3b745a0403b83862d0c36a8b390e063da456983951d46335c64590a516e6211c42989a105aa00ec7a8861283832ba428a81c31686027c17581c1161e538c0418609163e2cb48fa8903225e0b147518cab038e07dc50b8b4b0b7625a468241f7869e0b144d089f721920c9450495250bfe2ce43c18c9683830bac0e185d503ee2ce4266885707123dac9e2912f10ea238447b8a850f062d5ca5581972b6e0b7c049865300f20704378c5bf163d194e16f88f716ae1e0c470885716863b7c5d3800d0aca55cc12387e5114a172461083cd13d6140e2118c3f0a05024e00380932371159616f8857174e0034ab98247222e1f7441b93cd14b907060cb8b570a2a2d0c8de8b4b21c252dcbac8f890382291c16589ef1ac230847bd91550aca00160028944899b07dc59c82eb15d214540e18b43013e2aec2668ea319562b346828789163e16fc3058b4b1af64ae48ec460b8c0610145e28f1c8c0722bc34d8fc68baf221433b44cd95d22aec1a782c503862d0c0fb8b390e06238447b890316ae5d14a558c5d163e3efc90e883900ae139c1eb8bc305ee2b4c4ca86031ebd07de57481c3168634243d28fe92c8a4a142eb9163229a23845428abb2e8a2d5ca5581c72e26140a0e1c1c3135201fc5aa8903165a18443048afd161e3f343298389157607dc59c89e709d6228c813407f824a2d5c43d84cd13522c3c3058afd0ca60bac03f89a30f3e070c47088551dba37c4ba296091a9a17f445f46538de62a82266c1c3024a223c4d4890f16ae21ec47090bb0ca600642668aa1072a44d40398e01220a43cc66c8d89167233dc6f3933f05ae025484f86f1031642746f685f3247a0f5c00584cb22ea40dca9a83a2899b42ec0e18125111e26a44878b5710f62ba447082eb0eca56dc59c84cd0f322c7c6f886b71171194e85d81c3024a223c4d4890f15d223845ab879f0de637c455095b72e8a194a4d4c1c30736242459686111f9a2bf203fcb0f15d228e40e188e1024a2d5c5508b9107d61f948908b1f00fe26a45698ee90e3a37124d4c1c311c204945ab885500fe5914adb4707a21e2d54481946a8ca7582426683e9a27a2c7a0fbc12503862c3c3b28b55120652ac5968ae921762a141b1819711c22d5c04f82c526a207dc1eb83e910722c7c4428ce718ba194c52387070e12022c4cc89151f0a0be241cc0790d0e3efc038853c83ef0b141b181971afe32244cd899513e230fc5cd8ce71996460c58f883903ee392490e476595d242ec5428363032e070c470812516ae0bacadb888f10f60fac48784cd163e1adc3b288b99576582466547658e5221541c48df105be1e0c6f287e51dd21c7476f8de10b9a00340f182470686445c9e644cd824a2d5c2e48d0b00ae019c76b933f1bc22aea0e1cf6b024a2d5c55d8f5d15d24d447ca8b390eca0d341ce8395150a2a84162819713c22d547a28afd003233dcb968a8115a6221c1d68c0f1336265430589f1187e2e6c4d48b0f099a35349bd88b922120ebc040808b0bfa17e448e81c3045a3b1c4618b6d128e203c40a8701251a2d2a540d19b0fd225a458f87e5237a2d2c0e7c5bf0e0a2d920e2c19713c1049642a8a8116aa43a409281c5009a073c98e91bd22a2116c56a41cf824a2a045aa81c51f2a2ce45748a85009a2c7c2df885516d61f9445683d7039e2aec56a8b4b0e0a2db466b8aa096db0b140cb89492dc52dae0928f6b024a07147a280191f2a33dc59c8afd150a013458f85bf15762b545a5870516ca2a8416091052c412d9616281971ff92b5642a871d10424544a1c8c6d232a2c7422e9041056e2abe2cb8c10950304940268b1f0b7e215443f8aaf039e2aec92b8ae92b023e54a1c8b3919ae2d2c550870507d60b144a489951afe065c5404aaf809a2c7c43f888f024a16fc42a8aaf2872335c7ca8b4b2a6a2a8459c870521ce2ba45c88a391ed62cda557caaf24ae2ba2557c1251f2a2cb40e78abb009a2c7c333887f16722abc1a6839d072a2a145468aa0955f04943b2c85510e5073e7b58125809a2c7c42a88e111fe23dc47e8ae916aa2cb443f8667024a2abc1c4927905be116c0e792590eca1dac0ee83450f062ce446f8a85007a2ddc55085971b564a3c9124aaf95762c7c5aa8b2d0cce21fca4390bb150a2abc51c89990c222bf43798aa107d65aec6bf80570316065c4b38b38955f36ac44d8aa107ae0e548d04a8d87d60b146c841cfa4f20b7c22d81e5068a024c04a93e700664cfca0d8776824b23dc5aa88ff15d22b4c0268b1f11fa2cb4333887f11c2)) (q (ReplayFast.packedGroup 6 0x25e44d089f7148a07fc0908e710b0e26221b1c1c316861c0c394803b120a2d544848b2d0cce0e6c01e8abb023a07046ee8b570d5a221416282eb0f563b7442485bf18ba276c4a58f41084629144ef8ad32cee12648774201838e0d443c4901283ef2d9442188931b1d07060e18b4300760e6c470817516721c0c08e88790f0600f455d809f0a2a32ac1a881c7058a37745ab88850b7e276c4d089f7027b0c8445b922a823b00ec1cd8aa1027a04744708175038221dc9d841c183862d0c01d839b023a23840ba8b390e0621e43c18ddd16ae04f401e8abb1542024454281c7110a54b40ae8cb7033a2b4c30989a113ee4b942ff8c96833b0fdc4a693b327de12aa08ec03b073604743d28ec9268a521a08ec03b073637745ab86b7007a2aec0e18b431542024459c8703023904f601d839b1bba2d5c5508091007a2aec0e18b43145e21cc85f8b3911c22cb438186ad023b067456982d907ee4d04318811d139a3d9409e419d859a10dc62e413d87ee447c80880e2823b416c1898ad300e63d04032c5b9161d00f601d92851672495c0328aa1204a00f2032d2851672070c5a18d29150a1e24175803b0736215c6238b5510fe2d5c2df86b700ca2cb4a80952d0cce111416f8343012606f4a5b94871dbe00340bf893123022912032c6b30077019401d8d29157500ee03287ab00263a8c1ce8ae903860c640ce8b1f00765914a478ec910a62a845878b572e8a1c1a01dc19d163e0c640328ea311c2004c01d8ae903862d0c59c8703023a04f45508edd108a21244298b572e8a317435b82cd25c2584456987e51dd20f5c733930303de567a09ec11d03862d0c59c87030076067458f887f00ca3a8c47081f115d20fac162834f1b565aec53b8a39147e015c0cc8191129624b497485c5027a2634157419d80ca3a8c01d888f15d2070c026808316ae0674487411d80ca3a8c01d888f15d2070c0748b57121e047458f8083033b1b6c6858aa1031b015c76b411d8076019475180e916ae198c0e18b4316721c0c574866b161e3b7442385bf239224ba074c04d11fa50c2052c6671659019601d8ae903862d0c54280a5157607040268853163e21fc032811d16721c0c0c680e90cc619ac5878d9d15420fac2df8b6c831b070c5a187890e06108c42988e108ea335c46c8aa1101e25da074ca8503862d0c08e8b390f1200ec57480a515760194214842b084607040268b1f10fe03a442981c707560514550839505b207dc58785b9031a44841eb95ef061d06363818423009a2c7c45a8a39146635844a589c32456325c407858911be24944a386a914223f0440f414586ae2a3208ecae9014a2aec0328429085600ec0e0804d163e21fc4298a8506ae03a41d581c316861ca43d28fe925124dd44708aa1165a0fac16286672d7636ac53b8057147228cc0c58193031a259c4cc89c3161e16e47ea805b12961c340ce891d12ba251c29c811c80cb00ec0e0804d163e21fc4298a8503862d0c0528abb038e2ba41ab888f00ca2a841f582c52306268463089971afe0bdc0c5819700ae2ce43d28fe912ce4dd4470948b1b55019601d81c1009a2c7c43f8853014a2aec0748a8515d2070c5a1839525120b64160887516722cb4ac087830cce05148d791b3062238ec032414585b20134011855d028a0f5c188830f00cb01944e6938c828b1c0c0e38357113628e451f89ef1ac224b450c8d69192e11ec23c8589028a27120fbc39510ea1e0c16c9289111e426c0398d9d07ae46bc6f683130af615b40c591b508dd070654281c31686029455d81c715d20d5c074803b16ae5d140e087a5038a2a841ca92892abe3b2442284e9161e020c3a48b1f0fca449a0e2c8c1230507060529745007652a45ab8a8503862d0c55d81c715d20d5c59c878913fe206c0e08aa1072a08040fb81c5163d0806574803b150a029455d8b572e8a2ce444781c11542070c5a194a913fe206c3c481c706ae21e448781c5163e1b6c04141c58e0644f462e8a47059e0b444d18d61064e578c64b41c186ae0b140e240a581d22a1401d81c310ae0e2494282df0126029455081c11be20e242578b39032e2ba41b181c316861e2410083b1163d12be93c845b11fa3d6473b86c90d8e428a1d8c87f1672065c574836307d6070c5a1878916ae52a45c38de50fca3ba416a8b0f0b7244843358a3914ee26648329199059642bc17e42d585be0e2442b81c31ed63b7c2b2420195d20fac02680831ffe2d5ca54806b0fca37920e0c0a5154200ec447928516720e2442b8a8515d2070c5a18b2d2b02070458f804d2a8907060cb836307d61e2443f86671b5629dc51c8a3310820b2416589ef133241dc8cc89c314320bf43f886ab0c7a18ec07584af174502969428b390712215c0e18cad03ee2c7c01e81c30076223c074838910ae32b40fb8b1f0b7e335c0e08095010223845428b43250a2ce43c482df01260b045ab86b70416291c52289d71882181c5a584f927c60b546f6800d00de029425d80e30a5e43e410042d591c20b7c5228c411696291c6b08b4305aa06f419d87c924550b5600588e105be2d0c5238a4513de31045a58ba7048e159468e818883830b7c1c48857068e46e40bb81831bce01cc04185d32ae503a60748b57009a2c7c0e08389250a2ce416a8aa1183e00f601e8b2c85ab2a1456980e916ae) (ReplayFast.packedGroup 6 0x2c4c574805709a9051601d8afd028a4dd4b96414591c2082c036888f05ba2a1401d81c316861e3c0ca8aa101262aec5ab81450cc626ec574839b121221d4a558845108e36dc83a8748828b06545508093157617a42f9884700ae21d476b839b15d101b644782dd032a2a840498abb03862d0c54281c700761e3c57e8b390f620b54470806d15d2080c0a2918301d24d4216ac35110de211c27d8a1e8417024c55d819515420b1401d8afd03862d0c0e085e91d8217bc331805706662ce43c3870304164304422885316ae0cdc5aa82dd05aa52a4a968fff266a2c7c15c8e892732203cad590e0866f1a44b96420b832a2a840e085e91d820ccc59c81c316861c0c2f780570cc6024c55d82c511c20b545aa921d04162c7a16ac88f05ba0b52199c7a72c8a2114b608ea50e910b765aa887f1c3e4ca216ac1951542024c55d806d0437135457441c1873a024c55d819515420b140e18b430b6a211c2e488731d3e2c7c4708b390e06082c5aa887f038201b40748ae90e7a2d5a105c8e1120a23dc5ab974518b907060ca8aa11672070c5a18703012621fc0368b37135a2ba20cac093007601cc0948195038217bc42785cb0f8600320e0c03b012604a40ca8073072a2bf40e18b4309960704427884905b642948e48c45001a23842bb820b062e0f5c4538e3116aa2d2c8008e9f1671082e0d5821b19b2009a0e0c073072a49ac84d87c30356003425d84e121ea009a0cac00700120b742e68ac324d247240d785771fe104a60398395003233646c490f30252065404e910505ba13b484d8cdd0625065687983951b1204a4561809c812700ec0e18857071221d40498ac3032a2a8403982d7041217bc2e5800d03521f0c3d8419585d6024c5618857071221d43c18f6b11c2070c0e08b57032a242462394ab265201b43d395b705be11141a181bd296e0b5485090151ef106560e08b5700762bf40e18b4309f60bac0498ac310ae0e2443a87831ed62384574972f225e3ffc5aa8b1f0d6e082c5238a451ac2318469e8c0316961f940ca82d52d5d082e8978ae916ae23841c481c3041645e218fc5cb001907061c4803b03f62bf2049c38900762bf40fd8857071221d40e0874504122a8401d87a71ed6238457e8b571b462b4c04989092e5908260398de681273dac104890f0386215c1c488750382072c58f803b16ae1adc3a087a716861e0c4708afd05be082c0498a4705aa358419b8b4a841300ec18c820915f9070601d831915fa0704104c61123e9070601d838915fa07040fdcc1f2e59070659c81c30076132c57e8b4316ae0704a9a90e1258d070601d81c310ae0e2443a87b11ed62384994806d03822ba45ab8b551ae22ce41048de103f600fe35486b7007d08265d391db00ce37ba0fdcafd168613ec3c38ad3084e4b340fd86632d4a2c7a0fdc5bf0e0644f462e8a470586275c6b0860719aa171a0e0cb571ed623841c4885703862d0c59c870300762bf43c385b5109e17342e485cb0bca2c7c278800d0f8613ec35b80231d2a493c0ea8aa10846352c7af95eb012a2b4c5a580e3210d065601d81c31be21ec41c496fd11fa2d5c5aa8afd16863ffc5618b1f174e13ec35b85bf032a213c2e5800d249e07542118d4b227a02040fd8a46832b17a433192cd1bc22b4a036c03b15fa06540368023004201c491e93352e59065601d8afd02eb4d14b96411d9ae205d2036c03b03861ec492b8b5707362d0c59c8703023a01b40398d03163e35ac56981c1165a06543568abb1e8216d487d91c88383242465b96fc823b495c5ab81c316862ce4381803b15fa1e1c550811d058a0704423886709f600f4596815d04122c7c35b85bf18ba276c4ea89f70c0e0c7c2e342098d0219f47ff970b1da908060358eb722e907be33388e4838300ec31c972e82eb3adc8ba87da823b2aec8128b2d007b31f401dc1c300760e6c01e8b1f009a020c2e4860102ea070408e8abb10ae40947b58d29188e21d4a8188e10f06111416f94ab0686378404981bd174e52da08ec03b007a2c7c02681c3010618040e0839b1d922ce40ba8aa116861c0c2e485d516ae145404f8319058a0474630899713b604f45428cab1c7a1eac76e88e1120a2cb44248b551cf617042e1906103de0804339893a8403004c550809f12a62474031816905f61dd497886ef0d1a0824b3b41ef8316064420d891d05720ccc49d413d858a1c0c1a887891f61047601d803d163e070c041817515420b14026860103820e6c7648b3916ae14545a1809f134227dc08e88e11956071c1a88789027907065ab8887265246f45698b991cc905d62e4839b1f162a3c03984092b490476522831900760e6c0e1803d163e020c7648b39009a2d5c28a8b43013e0bac08e8a85195638f400987ab1dba01444828b2d295651cc5aa8a072dda108c40789312e8e07bc3ba411d948a27dc4d08979038e0d443c482011ce2161c0909030807b00ec1cd84710a2a070c5a1809f007a2aec08e82c5038237745ab888506c632ac0ba887906a22ce43c18703032e16fc42189db16ca313c9b683b086c700ec1cd890906c62ce4764948686c700ec4828b5512122cb4333811d0736027c0e18b43007a2aec0e08ddd16ae221416284710e060d8c54283510f12065c53b83f107e60ec44f68c61132e276c2ed90f71ec632421d8c789038e))) (q (q (ReplayFast.packedGroup 6 0x17242aa84e51ec101ee3fd90a700fa42843fb871700f6001c00485d101aa196cb858e610d8a020c42a879913ca25ac4288f45008e24243758419021d01ee3fd90a70e2e01ec00685cf086a1554b1e8e61010621543cc82230edd01ee03e804d21421fe4068807b05b606a48d58395071e0df41a4814f010601d4685414f83520b6c38b8855181a1e6483985c906c64a5404c820b029e04ea068c7fb214e01f485087f90e2e2d7c0688d0b010621543cc888b10a2195c19b88232792167203dc7fb214e428438b807b108e1724041879906c619742a987cb068236b47bf81e102ee00cc67f814f1e990d8e36286c10ca20cde019939f0edd01ee3fd90a72142197c32d970b261a1f2c354803305aa0784041860d00f6342a0f0c00b03c227e203dd0a10206015c3fd90a72e1601f402687f90fee1f9403d90190b5a1bfc470890916ae037c55042d590ae2fca06fc6712dda381caf4832d148e361c4d1952280fb01f406f821680fb01345ab807d066e428406b87fb214e0d8c02687f72a9a1aa416a8b5486c70ccc5e6433796a6037c5b1433384ba301460842d58fca15543e88bbf07aa0f4c21183d72e99037e85080d70ff617249b3865f0aaa1f445df83d328ba414a03ed0a101ae01343fd86e500fa2d8485080d701be421c086804d0fee1fec372807d0ff24e2c4868fec81bf428406b8c53177e1fec3fb960301be0034226810b0ba2246a06fd6031796154c330810101be009c2a1800c852b057437b420b8066208c6764201983a54e20fdc85b06860a5438741078af61294251810704e6009a0e5c6d90d56387ca5541c3a48e15ec4564195910e2b4a0c7c845109a0d1c0c191b881d30a5c9f7409380e6491c1c693b9268638a2036c80109da1a642be403d997e00ee01e8b0f00765d2201ec03b03862d0c0498abb032a2a8403680e915d20d3c01e8b1f009a17240a28b572e8a063c03581cb16721a043818c3d173227bc0438b54831f024c55d81c31686065455080e915d200f458f8175009a5d145ab834f031e2d5448781c510f2071c1ce8a84831f00f458f85c9028a0134036803b03863efc03c86871732019c5d390d682eb01345ab8d0b00ae3b5c5aa8903159900f60ca8aa101262aec0748ae9069e01b416281c3168605d401e8b2d26ea2d5c44285bf0d6e07eca14818f148e2a144d186df006a2d520fdc8e12a7a21bc3488d5d108e17b45ef903282eb00ec57e817516ae08041ce81fa840305d45ab806d00762bf40e187b10e825cb447e806d09ca13b442990c1150a18c40498abb032a2a84162803b15fa070c5a1820b266a0b545a584fb0b7e080216acde908d23c9479f803302a64d2a105c85321822a14439863100da024c55d819515420b1401d8afd03862d0c0e080af02b217b401385b50b9a13ec0068201169608f488b84692d4d08063858a172255070637c86ff0d8e16b20bac0e915d201b40ca8aa101262aec01d81c3116a05d4470966f2a7a1a446ae820103821e9c754807111562e6416942018f062d0c54287b12572341c5a54175910a2ba455d842d116a2a841a782c5168616fc35b913d031e291454287a71e762ce2074c03b15fa03a431c972c81d300ec57e80e902e9051603886890bd903a6074806d099600ec57e81c31686051458f806b03961f9459c88050402203c9634145832a2a84074925716ae01b40498abb058a070c5a1803b15fa16fc0a2870316721e9c00c972d04070e6c10141458f062bf45a184fb108a0b7410889db101e43844fb811d26261e9c54240e9a4ae2d5c1cd806d01262aec0ca8aa1058a00ec57e81c31686241479e908f10f246f45a590e1163e1e0c2df8b6880db00ec57e806d16aa03a41cd8c47108e0cdc2f440e980da2d5490e8b1f032a2a840498abb04162a141a8803b00322b0c16281c301d2441c038814510f221cc3d8884518d2200c3a7821f11590516470890311ee2cb45ab88850d5a063a074c06d16aa082c0ca8aa1012600ec0e181451342265c074414595d22aec54283511686071c1628b73230643249a891d911ee200cb7d40e980da2d540ca8aa101262aec1058a8506a20b140748ec10bde015c17b82f9075a062c0cb8ad31672200c634886d0ea103a60368b55243a065455080931576082c54283510076070c5a1878f15860b142da88470b9635ec00680e90be6015c03882f707ae14f2074c5cb0d3238a43ff96a7047a445c2ab406d8076082c00c81c316861e3c56181951542024c55d8afd111e0b7403680e900ae17bc2f99107109616d42e58663073613ec0068ae907d605145198995113e2f946bf414595d22aec5a18a85038e0b144fa8b9b12921d7c5b991830e16203c2118f1f169503a607481951542024c55d820b150a0d440e18b43038e00ec3c782c5028a214c92b8ae907d60bdc4cd899517d22e6c8c1842311b2203c7cc875e828b03a4447803b041600640ca8aa101262aec5ab8ed715d20e6c7ad81452a5a080e0ae95431bf636e20a2c0e901262aec0ca8aa116ae3b5c5748f5b108e17a4331839b214a082c44782dd150a0d4401d8019058a2bf4adb972d2be2550c2398db881d3082c0ca8aa100760064561809315762bf40a2886d10ce03a45ab910700ae5cb476b863915d103a60a2886d11c2223c16e8195154200ec105801901262aec60f925701d2) (ReplayFast.packedGroup 6 0x2d5438b87f9214203440a7803906d2133426c84750fee215c24f80d500d21f9428a86b7152e368c5644515aa3a5bcc5228c61205d1366349885705be378476f85cd001a03ec26c86f70b5a16342c98c1089b3091c16f84d901fe033c1e686d7180a2aba26cc25d0666165c9e640fb820a03ec84344cd88ea1fdc0a78039121e3dacba144758fee1fe4850814f0072215c1b4849f01aa01a43fd84752b6d127e470952d2a7a3fa426443698072053c3fb836911c23d1ca9e43698fee0da45aa447587061114796938b01f640f4250436980d22a8406a803910ae03443f28717099a4a143d28b0f1b462a145338b1f08ea017c1b4866b25fa28e44e88999145e177c1c184cb15d21d340c5910c88eb16d42dc8de115910cde01d8a6681ab053c5ab40398fee03440a7932b00d21f9423a80d5093e14545aa84d900721f9406887f7029e4cac23a80d5093e14545aa83370f4a24244378d0905a914563d288e12a5a4d144378d092ea914163078b0e893f11d485087f9093e1324266c03b23f500e65a48aa7164a2a2c5608b150cd60b141a8889700722f6224fc7f716aa053c3fb952d01aa034499580690fca2d5c24f88bf148e29144d18c61099a2a645948ab314fa0b147c744cd9cb22c7a24fc0d11e51035601d956b099a108c23a814f00d21fdc3d2849f0a0a269406a93452a5a00747ba45058ff21c5c9c58e4d0a2a141442840d5893e1e94266842308ea053c03480d50a2a5d4c4d24515909242843fc8717271639341e78fa101a657f206ac7a50fee1f9438b8a2f10de238424a8909003a03547268cc10a0b520c5df449f899a11d403480d121421fdc38b849e81ab0354565449f908e571c8bf87a50ba63e8426f800d00a61e94517886f093e12544849092899b11d426684d98f4a34242758b7b2b8e005484c44cd8ff2428423a972f09932424349815b1ded11d63fb814f00d25d145aa8ae916ae2d0c01d8aa1150a2aec51e81c703890af615e8b5c88e72d545ab803b1542299c55d935115d24144587446f80760e7a215c59708d110a6067825c88334a143d284eb002a42645bd414f829e0fa601d974281332f8c04c43ad80e202da0a7c85311fa082c0b2814e82b305640e04165a53a118c702414f840e082c72b88fd10a6034485087f90e2e2b1c0a781591fd200648c681c11e7e1b2446a810b053a1f8c05b877f0aad053e0348e5711fa214c88040698ff6428403480cd109e0b6c0a782c102ca0c7e3498e6082cb4dd43d291fa829f00ec3fb80cd05b20b5c0a78068811f2d545968ad314ce2ba48b3808f163d053ea178164819b01a442987f90e2e556c066803b029e46bc103831f075a1c5c0d495651e3e54bc0f6431f9052209c3e6803308be0f32103c85311fa082c22f845d1c09053e01d80cd00d242843fc82070f4a1d0c8dd886d1b960e3c0a781c1020a040c18a4207807603343fb8207071e0c7c0b243ad81d251f21b1c1a903110c7e9ba8068841723f44298f5911b220a479f4207a11201a2074cebf1dbe0032034c20705b201a4066c37d237648ba034c2070ff2557c85080692eaa01d434988691d9501a638b82070ff246bc03480e92abe0334423947d1d7e0c7a066c7f9040e557c8d782d9214233040668d8b0202396ca3e40cd840e0b6466080690ff2557c3fb8717235e03a46ed953d2ab60054068932b21421f94211876d29ae082c12287d108da04d4066800d06c63b2c8d9807510d60cdc8e2908a86c71c5c3a38743099214445bd947c841701a43b684230ff2081caaf87f70e2e46bc6ed953d05b2556c00a80d126561fec85087e507a637240808b5f0fc6396c7659311066e1d0cb35908a81d30b6438b824703523934a9790d480d31c5c10382d92ab61fe4aaf91af0ff64284690838f1d4246ecaa38dc706221d1c074806916be242400683d3079e1f448058875108e13242828f9a840f42843fc820700ea082c690838f0eaa213c18b87471d81082e103820b01a242843fb836305ae34fa1b1c363121e3fa467a816486c757a4a9e8ce500ea1f9434985f320f22d543a3938f07ae40bc5198c3f07d1081e10587f701a24cac3f2841905ae081ca9e83ad0f4e0d8a1d6c41b075a21d220dc3931d3d081e3fb8b550ff21d541c7841905ae082c3fb80d10ff642843f296850f4a1e9c3a18f09062e040c6188909040e18745994207a65654b41038897146630fcb768b51160d106610587f701a21f9438b955b075a46ec43a43ada6560e3c1be953d06c72d541b19129161d0d8e44b8341acd228e2105d0a1108e21241058dcb0e8e3b0416a420b9092211c85087f9041646ac3a38fd305a903a625580e909490cdea39820719a50b5601d97548417215c42390a1072a0e3c0a790792ea9053e3fb816481a342840a780d104160b54a4390b11fe90b5610580d105aa0e3c92c42d5841621543cc804d0fee053c7aa420b81a2053c5b0946709d648fa0f0c85d09b23c6c00640d5aa5a572c06a8ad9162a29b45458aa706d2017c93840d5aa5a592c31080d4828b26dc10540d1829e42840688b630b922cb4316814514cd034602687f7029e54b403e87fb0fca1c5c5aa8b5716a62b4c550948724ca17240688a33187e52acb76885705aa1364006414fa14201ec0a790070c1a2bfa0a7c07b29e5043e4fd8ee115ad03568e88a5081a3)) (q (ReplayFast.packedGroup 6 0x2ce09288fd10a602cca5088731e8a236cb2c85a7252d02ce09289c5054a23f47a289cb13f61ffc059820704163412103c8fd10a64a5c4998e331ed6150a059c9c5024a0a944fd87ff26ea1e0c4e588fd1e8a214c4398b39009a22d4103845b08be1fa44f391bd252e52c41cf8c150fca375c2d38d4f0dea02cc71386950a5e4f2c8f084cb10a20b0c81649fb91fa27144fd8bf708be169c01d8e4493f723f44298873069a4dd43c189cb1e8a04944e2880f1672013456989fb0416277c28bcaed157e2d1c54487030a2d27ee56991bd252e27e46458e32938b23f47ac451797d6385a212c2a52be5049621288fd024a322c1608a530a2e2712212c517024a214c16090bf084a34b2378c04d0b6e1d942df8b22884b23f4429845d024a145c1608b3926ea21cc1c9804d069a27ec3ca943915a61bc48de8337084a0b348eb87050c322bea3cac79515f127ee3a987b08a2f049447e885310e60e4c1a69375191642fc22e8b390f3e277c28b865d16a9145e47e812519162aec47e885308ba049485f8c8b26ea21cc1c9879f05822ce41a689df15a6013416689fb16362adc5a385bf1342459428b49fb90a623f422e8ad3059a108c439834d009a1c0c98e8b1f13f60cda370c6e10a4a17cc2f48301109606246a149fb8b7e475a4efc04d15a6459c75d89df14ea2b7c5728aab038e16fc3818f2693bf3aec58f8abb150a2d0c2df870313bd1e5630c8a62824b1e5447e8853024a27ec79b956a93f71e549ba81250f611e5647e885313f6049422e89cb0f2a1974a0e8b1d0066114c6824795939623f4429887313f61e5472b846e8f2b272c9ba88fd10a621cc1a687830f2a049459c94b12a6a2a14550845d032e1cc44f98c4f0d1a0bd24ffd1bd13964dd43c18b39009a2a8458f9535296216fc4a489eb23e61cc24fdc12510a623f422e8ad31672013410591bd10e63d1c1c389f995421bc44f0cae9150a31bc5a1479590a623f422e87952589117646c88d708ba3cfa3cac8fd10a61a0e46b8a311e7d0496a1c88fd10a604943ca868316951e56a0e8b1d146200ca341c8fd024a3d1c7a28b3913c250e4a9a8ae90e0a1a0c5698aa10f2a2bf2092cabb024a27869ba87a1150904960f8831911fa214c46b88731e7e2a54092839e895f23f4429845b095e2fe446c83890d923cfc363829f13c1279e34888fd20661d9442988731aba27965e185f3015e354a3ffc4c311fa214c85f8c8b158e32f41608f3f11ae473c831889d0ffe20ca4f0c2df2a2e4d624e8c8fd13a1277e0e390e293a3349c79f8f588d0723f45e986831e7d272e3d5937492bb1c7416f8de12196350c8da8247207e4f34019945b13d11226a588b3509122bdc4ae8b3e938b1864556451d87221472147c75d051e1d624ddc37b213526b616281970762276c2da813c9353019c05d49a58cde39e24c6d33520711e263c482c5032e0bd44cd899517d22e6c6b488b717b125e606e8b9492ef166c2ca865892bb37e4593494d9e7e23724a2c945025e001a4a2d49b025e0022497c8470bd124964808d18923732c440c911c91cb456c1a148c18f3a039a090c355058a048245cc2c506aa0fcc7398c648d771aec21888be913b240c7a24893a2a211448ca488b870646b20f0c71d03c11bce481892682531bcc0944877a66a17ca436c74b18e606c40d4831e90d30df416b885503c621a23b4c2d710aa191c3b4885090d30d0c6168867826a025a41cc4b90bd120be0bb81b28ff724247a247c997b220fc6b4420b90ae059410547c389d6535c2d78c9d0ea200948a9478f9a123fa23c3c7192b291dd61b28c03282a48cc2178bac8ecb23f4429892683fb180c0fe919c8eaf240c34888470bd222bc70988aa8e87214c47e96fc856718041ce807910721a1c90e8fbf2e622e6410f841700d609c4159822b002635c239ec83f0eae0c92387d22517211c360ae838109511b2e3658ad08d67216c359470782122e62377d3d706291bae6a48f0c8dab206c36a46df99fa49045d646db8862365236ac42f11791b2e02694fc8d6723e40b2929d1e7e236a349c71f0e425a22340c901185d19ce754869100e24734634907d034e019a338c5ed239a019a32ec8f71ced195e6a1885085570dbc15541c5869e0712329c8b52c21012e026804a8ca322d49964213916a084a30ec04d1b35184e0268d8c8c23350c730460d82661b2a0b1c8f102c5127e24f89b0863f350c18f46098d02039a2efc84f1395176e440889c8ba30c645e744f381b213ca1b1c2db06c5173e2e48f8a86b71a441ad45cd8b9e2e322e3c2df21f116ee4108d5e81c72dfc7fd40d3a62e01e2006c0d30019036606c800c80cf019c0064047808e0032029c05300190126024800c808b0114006404f809e0032004c00901c5001e00380e2812f001c04b409d800e02722b2ca171695150e47c8e3f21b5145643284d98f1a2a12266d085203113264808474893f2384aa68475a53a1c3a239c0710d26337a20cc013170501a63fb8069007203541f48419007647ec71e931b08e5106601c83e90f4e4dd21b4c365066d053e5df8cc081ab00ec01c80d50f4e01a406890a10ff21fdc3f2974309924c6c9ba932b2a7a2d545ab814f0d6e3b1454b414fa8522914630814f0c322a4c5c88ada829f29445c88a5681ab1e9c8428b7a807300e41b484190fee) (q (ReplayFast.packedGroup 6 0x1d94437890f10ea050c5508d0b060211fc257c769095d11fe45a888f08e2438442a876510de11fc4874143866e438442a876510ea050c1c388e91575050e238876521c2215443a88b5111e21bc487833707d60bac01d880f073e050c38a8dad03c6350ca1a83028ed31c7c39095948ecb1ac4870879f01091d0e30c83368de3240c43986911aba40cc4f289268dc33f6c19b46b196ae192602083e88c4b16fc1a982c523ad036e714844d04e6036a2efc625161d023e047837d154110d63b491d283c3172442b8f1b03c20b7c34d86790d0e4d9c34294df16aa08fca1383d3028e0ffc55041e1866e078433e862083c3172442b8f1b0076078476f8723086a15547838c7f0bbe342c15b41e18b92215c7fd885103c21f3cb9841e18d6217240f0804d16ae215c32486e11a524bd4adb46499ff6172442b8f1b009a2d5c01d85f12d325654b4485532b6e192415b838725bd1b862e481e110ae3c6c0268d7109e252fc0128ee51dc6485234dc85705be19e434d46b19ffe342c2e488571e3601345ab97310aaa35c4aca8d292b6d1a6e2e488571bc23c6cb0194df0b8e197c8548033274637322fdc90312d115fe1f0926e8a871e647a144cf899e3bf432d865f0b2e00ca267c0dd17c10766a0680331392076464f42bb8f463442138c4510702057438684a504e20aec86e8a3082eb0e3465d4143a04a0bac0208b5702ea2d54a9e8143163e051c02895b682eb215c01d86f2828718c45a58b390e0a46f419b902515d20d940208b5704723ba46958a39146627bc4cc8c3f20aa1aec26784cb02ea17bc02b927102862b4a0bac9c3187e1c142da94f502e9133e42b87350e5e065c3c193c3150905d65ab85b520ca1adc89e91731e2a20545c4811b0a7e24620a1c2df15d20cdc1b283eb05d601045ab8b1f111e0b7401d823900ae286c6bc842308b2115c0438573006627bc4cc82cb059215fc17e85fb0cc64cd42f18dab246e094c6f08a33147e05d461f892d1696438435d847b102e1c545c481431672133c2a145fb95d20cdc1b2805707d601045ab888f05d600ec50d82df1af2108c043899905fa062c58f82390bf617a46a192770d6e0424ba690870fca468c77445fb95d20cdc1b2805707d601045ab888f05d600ec50d82df1af2108c043899905fa35844f78239099617946f081751696150c38a901926362d0c8708afd2c6636022a1cb4b10ae223c16e8b391dd2065c7758a850f0617ea0bac3370e2e2ce40cb8a851a520c0a0a3cae907d60bac01d8217028e26641f48fff0cfa342c2a1817514362a1455d944b1a524c6c83646218c2a2cb2277ccf709dd150e10b85c9066e0d94175803b1ffe19f4685817500ae286c55d82fd289637840cb87171671051e10b804d16ae1724574833706ca0bac01d8239111e26fc51c8a47010e108c21897451bc20b7c0a38d0b0a5f286c6bc414785be2ba41f5888f05ba226c5c8856716ae2cb40a386750eea1ac45a18715202e3ba2047c33715a60b1c574852f00822cb43108b0f07d60bac44782dd00760d3411c8b1f011e199c1c385812be228ec0c5805712ce3f6a297cad315d20cdc1a6823916ae109c6d18087070e268cb7a8aba8a2f0b040d890530bde0c4427293d685830c4c160831689b71aac3578aee8473223ca9e80412b01000603180010471134627587a50a6a14c42c787c2895f085c42a891e867b1adc9bc42c1909a38bc9eb42079c52104c10342998e361e1a103c69b1c5231a40d88207062a21348be93d6840f38a40d8869b18d2179c3a7824f0f0d04960d68224818f09b41e8404180760102059c66f12750216181833680830104b1693748083010409288fd010a20b441589d11e7e00cc01791e2810b01043a1956b0083021455080c715a623f44298873069a4dd43c189cb008204940598f3f105220b4a5891bd0d8e1b244078b390582322c52589df0de2145c3b28cbd198e057c10388af1c4e0a648db8a370586276c4d08b72840f425c2268d52818f23f44298873008204940598f3f053e20b446a86c70d92013406382070582292c16c83cd07aa46bc2009403001216a437f82998a264172103c0851541031e0428041024a02cc79f829f0546235455088fd10a621cc9ba82c105b20f341ff830708024cd4370906a810b23f44298873069a4dd43c1812501663cfc414882d2962203c59c804d010a065c06385b5108216dc7d689f7053212bc1034299809a0bac4e58041024a02cc79f8829237a20b459c89f915a5056e34882d2818f272c020812501663cfc414882d237a2ce406389e115a5031e17588fd10a621cc4e58041095e11ba042c9cb150901861eb83e1079a2b4a020c8fd1cc6214c85f812501663cfc414882d296246f415188d5167201349ba887321ce1e0c1a6815b111e42cc3b286f115a63d5c4a48b0f132a2a847eb80410fca22b42079140808325044f8894f205a1cc4030819709a229ec52780c7010a01020adc12501663cfc41688fd10a621cc9ba878321ce398c85f8829237a0a7c14c82a311aa1b24407804d116a54d4402815b1eae27fa0adc0152962150c42782c3177e0cf426d802302b6530226dc0092472544c1e885a909b60f5c24986ff0a5e17bc33184f91bae25044a48be91466227c51a4543879a0f541fd8009000e082e02989c0840f2ac42df8d691635) (ReplayFast.packedGroup 6 0x2872088c35512022d2c23a8aba80b319d4480888f05d60eac02c834d06d60d541b68a851576299c228815d0e1a3a1425291bf05724bcc20f8f3f00662534050c10d0b261bea02cc04d07c2318458f86751202280c4d5899711020b1c61382f70e7e227c336866f00b224ec7de819904ae2a1459c83af076a108c31a8637224604445a1880f10b202844a64059809a2c7c3358b0f0cc61fbc02b818b058e3eac33a890100c626ac630888107c2223c3fd89db0e261c1448e8b3900b219fc533815d205607042b885f28e7f0f840268b1f058e22043f6873f0b7e276a3f7cc6111020f84932889b0cde310c2b389ab11020f84163873f0ff6276a39fc8810e261fbc39f481d91b2235c2298f3e8d07216c34147bd8846114c61b8f3f045a46a446b47bb80ae1ef239fc9ab1f561eec39f47fb8c6a17140b6930e8f7b16d42f64675809a19d239fc0c307691b864cb888107c20b1c1b38d1f23123bba33ac06318c222041f0888f075626c444d8f23165a23bc58f45eba186276a2bfd061167112c613194090f790da62cb87de86a7023447a4239845a05fc6d883ae80c71ac4014c2390052018c48483530f1e02121a9c3530052018c484899706d221cc1cc928116710da60148239132e0f84163835305ee015c6858063204a26ac6308881108a211c2f685ef1576198c21b889f186e1f94774822d0e7d0d4e0148063204a2aec1a9833681970d4c9038ee6805308e445a89ab132e318444083e1111e0eaca9692651136159c1b4872920c234acab68b2d066e30ec33a8b1f127e248c0f0898712be2aec71a843706a630dc6139055133a00a40654369965a2ce411c88b5111e1dec3704239847222d4630888f291654b46cc4239961e018c11c8083132e0da448482c707c212c442a887089631e8419b84b115090da61f082c7069a0e641cd8383184e0bdc1b4818b00be29843cc871519fe1fec2bf406380c62ba22bfcc17001639f21b4c3e1058e0bdc61382eb1d363ed453c4239963e2c3c45a899718c20f848908239066e52bc2bf90251575018e163899707c2018c587881d066d018e6308c03218e159c4d58427261203b416388e71cda0f844408997186e0da449d8953127e25b448b803708e222d444782eb075617540318365184e05b42f581f12ebd17ae3de85ea86d30da417b49f980ae0bec0c595310ea21c5c9d448ef91de30ea3dec72d0f7919fe27585ef0be6212c331867f0e9d259e4b38d1693cf19bc63249e5920e3cf21fecdb3112d0cfe3d58013067e00c41fe49e189ba48e42f749df87b631924e8cbcb2bce3f0c32f49cb81ba2f7230ec7230aaa148c30e49c5888e5be42a69420938331fc15b865892d31d24b60880a92cf198c2f9494f80ea31a24a0cbcb021a04247ec85552c7d249e42e931927760d1248fc67d01ba1b14689491980161c9424648fd84ea042401348d59796537c32f8ff7099d22f6216913c902f22ec3e788bc8fff39c440d842f23b9183e30783368fef299c5748ceb15751f3e35b8da889d316a427485348e7f44c43f046a58e2e1e943bd87f719391a861ca80830b9e01cc664909a8d2f172c2f685e900e22e645e0451780e6145a33fc7e5113d19a603385ec819b215c6f082df1dbe350c123848d222e03320cecc8710920e3c75093b307ee06744e68cb3223e40440ae8fcf230e00cc33e8d6c8bb704c400344f585b203a41238bbb210d12363ee87e10b32155a185c6912259033674a81b480cb03343d2879f15a601047a88b1f16722a8403289e0819b19fc2d480cd1e8a21bc4228857061619a465e90951a090c2e43788571092211c4228f45019a19fc2d385a910f2010424680831ffe342c26e830b007654ca185d07906120c2caca802709be3f749d48dc123ee397226fcf0b106d12360208b57008254f443788571e8a21e41a683372e8a2aec5428b43163e022489e81c7280d033601d80cc85430f346e490d505421de2240cacd0105033633f85a9008203347a2886f2a662114424885724aa0d043c7975486831f94402880d004209dc1368279062a0d041e68dc921aa0f4ca978a29005a01145db8008868354f45698b5515d20d048fe41b5a79a0f32066c44d002a19fc2d385a91e8a21bca9988451092215c06685310a2612fc0da96c1007244e4b3e41b58016113433187e500823e7c0da8027062a09b48db86912a7a20145148dc915a62d5457483410bb503364248f45089a16a402084df091a1a84066869709ea1cfc24044df889a002c26f84dd1f3e06d48db8314891b3d14246877522ae3402246c5a70b5212343c78039010655a4352448d908a2014240848d0aae28a233fc8790f9e1bf433f8f45007639523e7c7cf007600523e7cf211e8a47123c3c031005a1b5a3bdcd090f1e1344ae3890e857f1a444818757125e0afc16947758d22240c4979033197a15e484b44d18f1e3b24487838f07320054268476590aa1d948e142ff85fe50123b2d43509d6350c0bb8cfe8c432acc58b8a990c4a297a282c39b10e90c0618086b088ff185419b430182862d5419b90e110aa1d948a6862082870cdc282833721c221543b2814315d2317c3104143916a11c40a18aa10eca48bcba28abb21c2215443a834d11ce0cdc407808906022c7c2df86b7227a291c4d189d7064e1dec3034301916a223c23890e110aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20c4298847108a101c012854d21fe097c30989c11dca166c2bc8c1121e21734022440790a621544248847108a5084223844900662fb42a9971681db101c42488471f7203b22d5c5ab004d1e4642988571092211486a952f1c951cfe42b8aba8b6f167c36b452d8cfa020a0b5c16b1f5e29fa23aca8716762d147078b4c860b46d42b6891882fb16dc23a873f11c205f40d281a90342062c16d800b2692586c713919d009a2e842e987e5101215d42bc88af11a62144182840310b22d9c3d78b530f22418c77d852c8f233bcc3988e6f13d516de23a873f034a4cd42db961b23da4e742019097043e3f823bfc34710ce0d0a2dbd34908eb1cfc0d281a900821dfca9e804116ae11d424090e12962021426184750d962b4c0208b5711c2369c77c8abb059a1e443ba90630b6e1aa496c47919c4e11d466b8873060e22cc7168b8f10111dfe39f804111c206940d4885519ae54f423a8e2710e60c1c4598e2d2dee202239fd27b2cde214c47081a50efe1cfcb92477f85b649ecb37885302fa01342e988508ecb4bb41a1473f9c5222bc18388728dfb1f8c2cb9110828b1e8c38e814489b33f1459c44ab9836009a14ac40d186212ac662429385263f2204ec6fd013a2aec14a9028862713645a14295809a0e3443080731a0610cc189817519de1d5427385ef0be6212c347844d0ada1a9c77689b100e60e342198cef02ea1d5427385ef1a863b3c2f9844d10960c4c681856d0d4e1a3c33185b507ae1cfc2e78a2518c20a5416687648b9f21848259494852b31844ed889b0c9d027614a809d0b9e10240ba409d813a2d8a3b2c3d707ee226c56b4295852a10243b24295813a3ca481487910dfa02441c680731a0610cc0ba8cef24760f5c5ab84e70bde17cc6a186631d9e5bb45238a4512523184432970d26dd02763bf85a90f7a0a54814843301391ef63bf868f20511dfe3aa8765a05205d621994c8813b057403994c902ea102409b877f27da027402746fdabaa1d92295c52b0df912ae2558273186110ce9eb884f00e610ca3b2c09115091cfe048838d00e6340ca648cef062629cc1eb82750eaa2a2444082cd0b9e139c53d85ef0be616fc4258d430cc615ec2b681a911361a9c53f8a8314711cb647c8eb90d2247b47d385e921ea424420b4271920209c2240c903090102ee039924d0b86004c1c8815327ae0b5c3bf80ba859f0b3cad9469385ae0774a0283792802456c34983108e271e0c3a48b66819f091c11f80d9019e152c0134499805a00bc0da90d484571264114822b03ae4d82377c0412e491b8601290028d6b2a846408afc8983212c26046a5840e17c427684e5212e1bba33ac2990be118de009839702ba39048e58137026a263415c8bc88c6b0034013462d908e4fb4038907c8c4f09b4573460182ba0dfc3d48e4100263a2ca65809509d2009c084810b1aea00cc2d38f210529170e2ec85c28bd7220c45f45d9a4d606846a145c380e649ac0d593ec8b833fec26e8fee8aff0b7c9be453982ba3622258c76510421a9223ac90322c910ce26e85ee876f1c74a058780876b1b1432d431f80020dac7a94263ab2a17b212bc0d117fa08fc1e942398e46155419a8f8d214d068e0d1866f0cda24fa0d1c89b112e0fbc3f8893e8333211c641416d804e4cd451340ed81ae133a059d335004e139c497405d8e921d2c27681a3035a0c7c013405b834606b430840598f560e74300801300ce25c4013403d8c16374200fc555177d000600f8b5700c62d4c63088e324ca22041f0889b0ace0004163828b00b200f402d85d5189212c4a7189da80b72cb458f888f00c60eac00f82eb1b763184932888107c2226c2b3800104c61f944d58997058e2c3c33d80ed261e05b402d8b39118227e4685405b84c626ac63088811a561cb4b7f89db130e170c2e08920807b00f400f8063111e55345a98a67051601643138c6124ca22041f0889b0ace00041318997058e0db402e862d0cf501660008c6124ca098c44083e11136159c02c80b28003265c16383e105f637d400f806313563184440888f2a9a2d4c932889b06da159c07b81991dd22ce42bf87b7124624fc48b8955130e00042ec805b0bd506661f089971bea018c5a9836d14ce0d5455d8d1f15d20b1c17d8c611102007c447954d1136198c1d582eb1b76015c1a689ab0332522c0ae8e8b00c624f20ccc5ed1096211c4278d43034608e4a46416f8e2e54c202ccc6111020f8444d866f24ca159c4d582c70ff6066200fc06318c20f84447804d00b24d2400f8b1f22422c3a00fc99718c219d402c888f00c64d240b7841111020f8444d83b724ca159c6138263003e282c49d86d90baa19ec57487ef0dc21fd20ccc4b113b505be0318b5280b3018c02c8b5282ab24048b686348223240442c88211039016633a8901009a27644d5899718c222041f082c700b2044461381991e7e11d46798c6d0c6a211458f8abb16863ea42df89db02de1c0c59c8155104e237421187bd186e4c243f282571f76030a0aacb1f0b7e062c440803302aa445444f87e504c61d3c78784690fc208b41d783b50866030c35a85390c7518d6480881d0a022eba23ac0591695066602c8b4b08a600c44cb83e1058e220433a805902220bdc480804d105245448b688472102015c5a18b1f0b7e276c3818b39205205749f685ef1946) (ReplayFast.packedGroup 6 0x7c43c188550f622ce43ab801d163e21542df873f1686071c0f8870301060cdc1ae807a81071cfc42a88531686071c0f8890916ae211c45b843724562b4c4fb819d027a2a8203dc853003a4cac484873f23ae3c9c16280ed15a5018e02c81f1121221e43ab801d0e7e214c42b8855108a018c3d881990106037c7568b1f10aa214c5ab801d0eae40ec0f887b126562424238873f0b7e2d5459c83370e0601ec1ae8f410fe62b4c4d680ed833a2a8206fc1c716ae40ec0f887b10f064cac484880f093a22ec2db8a47134635843ad875f01be299c0ae852b2a85037e044835d0e79020e42a8b4280f7211c29b90430cc617a421595dc80c701640f888571a12018600c82031a1255aa02cca85007b24247318084803b214c42a8083003a238402c803d2a7a018c5428e63073221e400e88e110aa020c02c803d10a60184a9e852d108e5c2c7ff8849108a384477a886b023a35c42bc880d106e5cc413c93ea80c70164030801d11c22154041803d10a607c403d852d2a7a018cab5407b90aa020c00e88e100c214b402c803d10a654f40f8806316861cfc0e388472032299c044835d00f633c4550924301a7268409e8b3880f71cfc42988550106007447080610a5a016401e953d03e2211c80c819916863ffc77a886b0fca2034010827904e6032c2518aa10846267c59c40639ffe4d140ae8e110f62149437f4061803a238442a808300b200f4429952c80b3007442a885300f20164296952c80b301e400e88532a7a007447088550106211c2f485ed289601640358879071e0e6c50d405980b201e4402405980f20074429952d00f2007442a808310a6342c7ff8e1128961904a9e401d90aa020c42988571092211c422801d0a5a342c7ff805928964ea406e80610fca2b9c13c827704da0f340318e11239a190402294590311018e8de8fff09962d5c02891f71b82537caf384dd2c7a1aa405a844729f618aa030c855010600747ff852d00b2512c6858ef50c82018407e8847239a41f40d3804480c301641808855010600746858fff2752132c29684812a6a2d5459c814716862a84963848f15f9016642a8083003a342c02b8fff0a5a1cfc4298b57108e2114030807b01a62a8416280590c26018c6b88ad31c7a2ba41a78dc507b207d202cc061003a215429688472e16020c7ff848110a621242bc880d04f2016441b87cb054a302cb984059803a2154240806101063ffc2bc880d04e609e43f2885300f6034c5508d0b00ae14b45ab88571092211c422811d1d6e38f402c8a1b18a2133c35480de81a721540418fff1092211c83c839301a615e4a3091aa81a70e4c42a8083108e41e4296970b1a1612044298849108a3bd419a861319e256542a681a1260646cc26f92ee80f7018400e88550a5a211cb8580831ffe342c24088531092211403d907901960cd430995950a9a009c0d284df1fb9032e429885710aa21244228579004e09e413b9021071e0d0203dc061003a215429688472e16020c7ff8d0b0902214c5ab8849108a2a846d18ad3123e00cc122945d00c615e4013827904ae302c5db82a51d59018e42a852d108e5c2c041891f00660914685848110a6212442283350c26545473389c50fba15346bc88fd09be0112030c01d10aa14b4423970b01063ffc685885316ae2124422807b1c2213b402e816f10da288447e87dd106e399cadb401d90aa212400e86a12e850076031885501065cbc269806110a62d5c42b8847003a032c3438fbf01a6015c1598a1b0cb61aa45eb40cb803a018cb978853165a243c7519740803b018c42a808310a6032c343801d15a62d540a38aa08197018c42a80832e5e134c0308d090e7e214c5ab8857108e17b402b80cb01a62b4caf4888728e62a84569873f10a6215c42a8847148e29144cc89a31142572409e919081a7215404180ed0b55032e5508b551dae2ba2031c85501065cbc0308d0910a6034c0878063003a2b4c12f806110aa020cb9784d3021e034c684885300c60074569938b1092272c60584470066154c211873f16ae2114331936711223e34550880f0fca5b745a38b3d133e2a22031c10f10aa020cb9784d300c21cfc4298b5710ae21244228aa1165a1abc031936705720cfc533808901962b4c9c589cb1816108c2238a130066268c4488a4721b1018e4298b5701a62154041972f1a12018459686af021e2a843d5873f10ae211c2f485ed04be5a6456996ed0aa610dc5238a450fa6268c03180132a45043e42a80832e5e134c4248c95021d134e4238685144d043e42980d310aa020cb978d09165a21243508a6700c2136c5698b55021e1cfc4298b5709a6291c4d196f506ba2a1226dc8550106034c6848849108e0fdc750825f196627349b385e707a609dc0d2861d29bd134e4298b570d5e215c424884528e65bb450384231d42203c4e68806891f2154041864d004a211c2f485ed289613749d48045235e08ec0d2879084f7136c570406189a6214c5ab8855237a01e4041972f1a122cb43579759148a3184523899913de2014a9a80510602193401294b10e7e215c42488470b9a2a84a8187b91b0a2264162938b0cc617a42f684cf099601ac26e8057143601141cd823b10f20184247827b03160be439a835114fd173642a88490d425d022cdcd63184513be30a8a58880f13bc5aa425f90aa)) (q (ReplayFast.packedGroup 6 0x37401685c9009a069c00e81490d5204e4096813727a208641618203148a31840f9947b272a198c0a68ddb042213742f380b701720e7400c4203809a080c5ab414981ba08340d3804d003a045c48f807d018e002c01785c91a2619843318dff098e378432b82c3042201349ca947b029a28cc61f8ee916ae17242f7805704ae0aa413d8ccf02922a6212bc04d2c1508465ab9395169e52f45528ddb057a2bb455f8b3d0bd60d3c52385ef1332015c17c8e971f21069e0d3820d818e1724b5985550e4631fc9b3823f1f1a09e486241a7818e002c06e802d034e0b7c22c8218834f0134a3d8117123e4e5403e80c70016037401685c92d86069c1068219084604e4b118d1305d2198ca3881b79dd206dc0a683fd14721e0c49485cf1efa519c75a904f11d90836026891f00fa045cb6180c701ba00bc2e482c3041a1aa4a5e82a904f619846ff8f7d1d6617bc21680570ae508360d3947128f64e540db8f7d040751ec9ca9378836f2914630814d28ce198c92241a7a72a2d6c0878b5902f637dc106974c822f031c00580dd089225e40d381b70406054408b4203889225e406e81b71a261a1432286e504ce069c01785c90cc237fc1fc80c7001604ec2508117014e17ba0dbc1a7018e002c06e85c9036e07ce4e885e8836f031c00581a727a204b422480dd005a0864424884d12f201f448f868726ce1a2434283f90c8a099c56784a103e6496c1cc81b71d6907ce09684a1009a00b40f9890b2d6e3fe20f9c5c9009a07cc1cd839913c2101c59641f3809a242a0d3c449018e03742e4855518fe43fc9b3823f0c8905367748896818f03740638d130dca01345df907f0892053411f849904ea113422c81a703e621143ee820303121dcc42f4203829a037406386e5047e344c0268bbf20fe112424c844d03e621143ee880f0d0e0f5c48f81350846198c2e4963f00ce01349ca920f1bb507ce06e80c7123e2efc372907f029a04d42e48a5b2c7e019cba141a781ba031c68986870dca01345df907f0892053411f849907fe0f5c48f939508b204d421186630b9200745ab8a5b2c7e015c0338ddb10f6226c5198c3f117e0aa413d84d5199e2a62063c14d177e172409c81371e32031c63f414d8b922efc0178b9d02723c6406e814c80fb037401785c903e6069c03e8bbf040641fc1ea884526ce1b9463f8137018e1564279856f02f254c2063c0dd079e41fc2a6825d1282009a03ec0c700fa2ea419a823f26cd031e2728719001607cc0d380dd005a086416c80c704221b92063d6c11182031a108c00b005a17249b3824b18fe17c48628549178604249c5842083e7037401685c9003a49f40f993670dca31fc09c81f50be2080c2a48555004e092c08490c4840749f40a784f283eb1724272814f289507ce00e80dd0b9207cc2728bbf029e588c83f41f38b92007493e80dd03ea41fc42682d92d821e9c063c1f30e9e09e406341f5809a2d5c00e891f01ba00bc2e484230272112468982032cde198c34387990f4a12744688b9d16aa4a9438c8a332d422a848638ae8834f17240fa85ef01ba04e437281350b920b9cb1184e500fa2efc0d3963e83eb037422c84490272344c37281f50b92179c10180e70f360844460801907424baa108c5c901ba1b9468985e704061a2493b9239022e053c3b388d0840700bcb60864b0e322e720fac6850ec606c48d98d770bce0a64460874c833b172436086590b1a1bda0a3c247282d04f67fd8275034a06ac1bd8b9325aa56948dc410f965e3a44355804d164103b67998a871d062af206fc5c9099d034e0d4905a81971dec16a40b389862a8201ec03d07d1020e2df8a9680f71a647148c4d1f4900d61a78087134600d201ec03d05a901661ab87c8807b007439f885316ae215c42a8847007a020c02c953d20762ba4723842d148a318403d8aa101a60b141a786630bda015c2b980ca80f7037c01e885300b254f45ab8857003a40ec7238a4713461cfc574842d108e211483c807b0bda4724533808919d60d641938ad30c3206f457e80b309ba56540d28dc080f7037c03d803d10a60164a9e8b5710ae0074041903b1c8e29146308ae92656198c99a85e716aa007439f885316ae215c422926725c2394c774876d08d23e3206fc07b007a214c02c953d10aa2d5c42b801d010640ec7238a4518c2291c4d18ae90e7e21244238845125e17bc331933501a601cc5338ceb15a60ffc5aa92e11dd208fc73390d481a710b455082c5218e032e5a38b3d16461c0c62e407b807a214c02c8b57003a40ec39f87e500f6198c5ab8ae925c22d5203dc08300b259fc030827904ee214c5ab801d207600f439f88571092211c2f4807b298a032a03dd53d16ae391c52389a315d210b4550806394260cda030c847266a57dc01340598106211c75489030eea1a4445588af0e0e0afa01ec083007a0e64542803d071e2154550834d0e7e0e6c533808916861cfc1628847038e034c192403d90a600743ab932b12121cfc5ab885510f21e0c02c830100c252c481d803d163e2d0c03d85bf150a398c57e84fb198627f45f489611492181c461831b042100f642a885316ae00743ab903b00b2242443c87832656215c01e8e3d1b6d00f6030890910f2215401e87b080c3242443c8d090f4e215c0304059921221e402c806300f6020e684808480f7) (ReplayFast.packedGroup 6 0x14dc8da436f86de2a12185c03701d60322143c3011b0605320b0c53f059d017e5aa805f00760cdc57e83ff0bbd019601e879918bd017e01d8b55007a45343d58a8516aa1814b0f8da7007a45343d587a5120622742408b3916862ba4550805f15a601948a487e50615017e3028da71542587c574889d1686010419b85fb169600f48a687a516720c04a58890310e60d343c1848102c22c7c5ab83ab0fd21bc43f28b0f199a16e402f89eb13e627d45008949189e147c6c987bf0f820b2c1f382870a7e24744c145fb8c0a587c6d3803d229a1eac481889d090217ec1ff80648c0b00f48a687ab00822d5c3028619084622a4ba78ad28c332274020803d229a1eac4818873069a1814502903516861e0c5ab8b4b150a2aec5508dd5038e0b146f9460580822274481803d10e645343d5878316ae0e7c261916515a62d0c5a58b41150a4a0c55d45e581b20f3a2ebc6bb1e2a2e220a3c1d5028d03860c180e103d1032e3d280cb007a317a293c5570fbd1496026871d10421de43bb85090a0e444414d8b968a33116c78f4513a01e1292266c02d08be086216dc2db24010ad65b7803d0e2a1e6415a412d909a04b2207c98117110cae07f8944825b1c64a6f921081bf2bd43028b28803f1724343853d01ae423400f80de814701c405140e786fe038c0ee920280c32294348810904f2009c6a985750dea04b42bc85e90b96350c03080e72806491c93b40e78dea04b408480270d0201cc05684171d5611746098efa81cb039c072862a81cf3dbc34888b081cb0b9c2078f6f23da1a443f284cd120e03947ff8fef0bd2212c2da88471a86172c0738e2d16ae2ce484080731ede2184574949916962a8458f80130e0a1adc2eb8abb03aa0e1472f96d92dca3554013913721ca3aac15d851284a3078c21196e481cb0394073c61d1731039626e85790bca132c7b784cd120e1f94173840f23da2184716908110123e9c033827304ee09b412880e527522b4c073878315422d9c5ab8da3033b004c8e340e78d9621945128a2313da30fc5ab86410c3206247fd833d163d03960338691111e21846978bbf01ca0cac0da86c112ee067432c80ad207e039c299425189ba132c8f686910a4a169c29385190dce37fc32c82511a5e2efc072425190c22b4c1288aa116ce1c844bd8b57109240746d1425190c2219451289ed04a2190659c872f1f96075c70146198e021c843978b191a7513368198f6e881f3dbc34888e1115d0b9e7b7869105ce238445788e11ede1a440848c6911550b9e7b7835b0d22218426681090c323a742f4907d15fe103c20286730f060b9c4328a23187e185c5798adb160645c4562461998d2212c37585e50e921e0c309c613154113367b786910c3222c430d8c6900e25b5c2668a4e8c57185c57e46199ede1a4443086190c563a742f48aff0ce61d04458462b909617943a78c690c3b01c484046199ede0d6c34888610c32213c6a186eb1162186c0bc8c6900e203f45288a6d07a60a2c52a46198d223a742f48aff0e8a19ca309c2bd00ae212c2f1874f115622c40c588e107ae48d44324005907e0b2416580050e6517ae1b581971896412a2ecc84b0bd9028e1cb80a28b9f0e142e6d2d5068d16ae6a185ec8a3b004c1c8809105663c4c28e45a3927e26422c7c3eb05fa41bc17a80570e6620ec265896684df025420c422980260e142c780272516137411381d525aa26a2113c22704de08a22c7c4e70b4614d22b9c3851d15156601e863887631c0c0cb82c506a20bd450a8789132e1fcc1d84549807a42fa0b0cb57237a4cac2fd8f2e818b031432381608a635b043a485350a62343c40545318e9214d429887f91fbd14b616a852b8f4a123a28bca21222500e638b8039019913ce16c90de89bf00c401682b689b7042c20a831089ab251c4b981cc89a72164018882d1551133e38a86650e95131e62690b48397072c59644c186fa06c48d843f187e2209c97642e185c21dfa258d51718e1123e27585310a6a163c8f890992629111e01e82d9048e195a21ac03d226510ae97688cb119a1682203c395067d0ffe01e86f287e31274235426789d63b2480c87a5213217cc842826687435b942f9439d91c222ea0b7c0251bc50346068816e86e70684b31435d85ae26ea1acc391287509f622d827d19250cfe039833f0a2d0d060398d5b06f60cfe7678d42864f10d44348d4286371bbca9e42f9806200b44b542e9920a0e7a160c8a32b722e620b0c1611a52005a15fca5f1566022469242bd8be617bc714824f1a850ace039839126ca4722154c84f0bb109ee42e8d4303c61302134c073072206bc160425f908e097c6a1426781620052092c2730249097e0eb8f8284af1c5464e93350962467a10ec85d0ef108463f594ea841b1d3c49c87508407212c9d38d4283e7087c3a741b7986a22b434c8c4c834f213c1b9837114c2176453f41938e4a1f820a4d4df13a1045e1808b52821f064c1f88e2a818f186c53140b98c36298203ec0f90cf500762e4804d005a037448f807d018e002c08b820d003a0b6410c842302721164b118d130dca198417486630d0e1a141ff84c7272a51ec3b1911f10a201cc134803d20420d346ed8ee9036e2d6c55e8aeb021e4b8200ec20d018e002c06e801d111e1a1c03c8d1327a2087200ec20d022e031c005807d123e))) (q (q (ReplayFast.packedGroup 6 0xb7c1be803b168602a481d84b1169656ec10944b181520df43948b5705aa0b7c01e92f51096350c22382e1096206f42cc817708464cc4b3f8f4f061d13a6694808489a700f47db44cd9c520d6a253c367219d11de2f886a509da1d1c79842558e4a494a08cc427232611dc4ad8bab04aa046223cc84b040e13b433a446780e655e2232c60b114632d411f8e2888bb0b2c48e4441832e0a0a03dc8fb00f623eca15443d887a47fa214c127094d10965cc88a5271d0ffe726825d02660eb607f8006874b04cc266439f90b2173442c871f25da142c3c0416590b6059446d433f86f60cfa1adcd43248a177a0d6c7a903590d660cb858e86a7350c9228262869347b49ce80611d510cae16f81b505e70cac1ea41c587d607141628d1485d3009401193350dee15a483e91b51a850b9e16290cc82471e34409870b11c6246c6ea913f1c9e048c22040cf848a08fc06780330a8e283431a42bd90b2240454a8501103a20ac01942a7ab4609bc2f68177108e0b8213fc0730b86213c9f6840906b109be6a18c6b04c5096e0d0830d0b55095e381891b0dbd09360a8826e83f31ea40d785031d1e0bca089cf3f122503be19583cc809723e442d86b308ba012c46d882d1e7d03b61ec82c706ce291c5228a4d133224a44d5892d1a3e0bdc43283af2b7e11ec12d847903f203bc13f8113131d032e1729560816328e451989a3187e22fc319408f8f361c540479314814f1e6c2758cff0352023c36e8715193a467cab485f11772148caca408f89d61b743cd8cff0e2a327442390850c0a17244178a212386203c04782bd0be64cd412b919f0af61a8c410884f0fca198c99a844d0202315cb56824d07a62b646c28ad6811f211c84284eb0dba1e6c67f8605105e470c233884f0e2a3274053808f00e25b9485092ed1d19023e427879b0e2a3274842884709d61b7467f8605105e470c053861d0bc6119c51085c91a86005493b8a1b0a6a04241e987c3011e0ffc86983a8811f55a441080b11116023c5aa40b1aa9a51bc30d91de814f211c84284eb0f3633fc3028a21109e1c5464e80a7096a20041748015143642e4076834907aa33ec1ad961b05ce51ba053d0850f3613ac4238715014e14c400a80b1145e3dc2053c79b0c0a421438a8c9d054e01040658ec9084a0e7c05880af014e0eb485042a789d61b7484288470f3633fc302882f2386437402b84670b9617246a1884f0e2a32743f280ed06920d4caa6932b084a1fe485082a711fa01c40818429074a4b14ae584a11b0e2a82212c847210a13ac36e879b19fe181441791c308ce17246a18715193a20d4ab489690f0e49dc27480ad1ca10d4e3cd84eb19fe1b744178715193a1494269956912d249dc6878535015a3dc479f8e508693178c02b908509d61b743cd8cff0c0a20bc8e1846701da1c5464e87e506a63ac4152812b069214d437b8015096a01c485089b1106a117c7b38f6f0a890d260958131084a015c0768a210fca343c2d788fd0df20f4c4708465258a0d2486995912b9518763cd871510ba23943cd871503c6350c98a46198676456a302c4eb1a8606a467f45998fc21f7424e85992145011e486803d0e3a350c2f680470cad17ee09b907a8bbf350c2f485ed09ce5a72131cd4304c5007e3058687003e2efc46a45d78f1636022dccd271e7d16de9eb80e88b031c0c64b828f09a90da601e86630cce2c7c2e49734866b005429542e99f9a0ba47a2401f8d0e007c452833481d722146d58c9b07d629dc2c082fd10820b2431e863b03a603ac2c2836884b309645fa452d82ba0dec1fb844522f5140eaaa943e806b00d402f44b598d201c415e4369a18e28cc4e1887b117e10c478a83eb0bae251c4ad85c50c7a0c2caf882cb019106b60d6898a828700d457440cd807a28bc9e3852c8073091c7268e95123100d65a1804116ae0b5401c8abb090219f401a4039828601045ab84b511ce368c569803905aa0bac01e888f06d2212c2e48d43019a091cb3f96051aa90da616a814300822d5c25a88e71b462b4c01c850306d216e2281c04105aa00e45ab84b511ce368c5698143007a0b7c76f8a5b1bc216dc28185b995fa1ec46f895568b6f2d5ca6f903b0b71140e16f82eb111e31442e3903b0a0617b4033969b1af21164019815f23810da66f0803d14b60b7c76f804116ae0fac47382eb111e1aa42dc85c70a0617b42f4869b2d3635e4273842308b2009cba680330b6e08fc3f283688a07239c33193350cfa431c83f8503146516e643d80c129be011458f85d90b7e198c7c090c6896b01045ab803d010a34a476e8abb11d2299a01acb57085a2c7c2df8034828700e40208b5711ce223c7748c03146630fc0a1830380a201045ab903b0425050e5a1804116ae00e47748c03147227bca7f403985aa00e40a187a701aa1c5c02e4143808200e498d803d2c8a0fac5ab88e710f6299c55d9745183212d201cc2d50b7201045ab88e71b462b4c44782eb03ea00e40a1803b14ce099c181414380822d5c0a188e71b462b4c0fa8b1f07d6198c35b81d28b730b540208b5711ce368c56981f50b722d0a0fac03d0cfa3ffc2e481f5239a49f4a6f45b980822d5c16a88e707d62c7c2dc86630d6e194a2dccb57157612062168ed70f7600d2111ceb104460f4205ec153012a02f20f5c1eb03da47dc1518f1e87cf) (ReplayFast.packedGroup 6 0x15a4602803302561bdc1f44043803e026c84380b1048e1c9458f87e5178a2d54021844b07f612149c5848316ae2eec2ba880f180a1bec0f78b2c8087026c8438bc50fca0f5c21180430c922d540e58b57272a5d32021c09b210e2f14021960501f63a5400f80b1048e1c94005803500821db42ab9111066602d437b849d2cfe023c2d640b1848e1134182409b807a026c37883e8813700f40588edf078a1c8c04d8d430086007c58f8423006a2d5443f818f0fc61f8440780b50fca00bc095813908be0c6c5ab8817148a3184b6e86630bd2137427085ad0dee01fa0c7cb55007a02c476f809b1a86010c00f8423006a2aec25c855117ee2d5c7f785ef0cc6015c18d816f8a6e2c7c43f80bf01061adc63d913c817f21fc10d40b18136350c021801f084600f45df967b017e1f641e9816f0c9202c20b7c3d7007a350cb3d8701163e00d455d86f10c16055c5e188a72cde2d5c2b58213110a51cc2f8832d0c42291c02b8f6d1332486205fc649017d055e47b860a817f02fc01e8d432cf62efc04d80350eda02c4a208e2902ae00cc09a93732d362e6429e83bb0fbd055e14e8efd178a1f7a058c09b006a00f46a1967b0e3a1c04021801f08462d540a7939502ae2c7c5ab88850396188405886671eda38645744157977e350c01a8067042658fc0b781350982355a0a7c0e116a902fe01e8d432cf61c7404d8035016a117c24e409b807a02fc04d84851c1502fe2258b57275a2d54a3a801f163e00f476f87230aa20f143f187e1101e30142c987e503de2cb4484960c813700d455d844b003e4eb42248d43008600f45df814f2cf60f4c380823f031e58fc1948027013600f41cd863910ea055c76180bf0a5213c2194cd43013643ec109418fa6562c7c2118067154218945334043807a0b6476f804307ee32cc84380492e65010e00f8b1f09862d5443f803d084600d4021884b0b6a350c223908707ae46bc20084f5101e301405a812b08be2d5c6e18a4518c227640968305236a14dc2b486f70396029431d412d96aa1f9418d8e68808700f416c8edf006a296cb508daf2e6658fc09a8043016a04b411f83bb22b904b688f87df26aa46ba05acbb12231010e3ec911f235e15b42b585f0803f00d401e804d0b92007452d804308da007c14e911f235e153487f40438b9251d4ae285530d0a4d9c330938b047e30141e9884d1121007e01e85c914b6007c5aa801d009a108c01a876d08da44640218d130cbe1554b3d871d016a03860a18aa0816b007415b4043809a2d5c01e85c914b6007c5aa887b0cc619f49b3939526462ef41eb90ab113500d601e82df05aa00d402685c916ae010c76f869b1e361a1c33e868526ce537c5aa9427047e52bc4878ae9165a41fc43d83d31ed6108c1eb91af14ce3e5c5504043806a0b5416f807900860df41c18389016a14bc070907f26ce5372070c03500f20b7c16a803d0b922144021838307120df405a852f229e0d2c0c194df097a17ba05ac04306fa00d403c8b55016a0e241c191bd05aa17240268b57003a108c22b803301c2286c68593950396134c2f640e180f22d548de804d16ae42a4331867d272a072c24440b5816a010c1c1837d006a01e45aa91bd05be0b5401e85c910a201345ab801d03ea1c6c38a8719272a537c070842308ae4a940198aa1146642a48a58ae881c31c6438d94df0432137c09640b580864f1c01a82df05aa00f42e48851016a1c5429540b581c200d402182d5071202d416f803d0b920ca442840e1806a01e45aa804d00860e0c16a837d0712193401080b524ee342c9ca91bd05be00f42e488510bb2198c0a68a33187e2d5c2119472816b010c1be838905aa00d42e4864d004227849e382df007a214400e872729be1e7c83f8457066200ccb1f90a90bce4a2a021c387006a01e416f82d5007a1724428804d00863b247e688750c9a00944028ef52a8a11142bf938b01c1010e16a803505be00f42e48851031e02d438a8042831f00f47ff85b110e902d601a807916aa0134a57803500f22d540e591bd05be0b5401e85c910a201345ab801d016a1c8438f94df031e108c22b80332152134e331848993c605320c7c2df2632086205ac387006a0b7c16a803d0b92214400e818f016a108ca5181830e4e4c14304920c816b00d403c8b55009a0e1c05a84891dd246f416f82d5007a1724428870116ae4a944f58a330e5e510c0a64387806a00f4694838710ea1e9c3d0860883bf008407f81de898304342104039ac0a00e2258c933026e4f72193c17f05e6397201ac6490069084e6a18668818b42ec062411796562ca43859700806b00d4075c05f07d10356066962b0376008429e40cd8e4a032a054c9312eb101fe72c889915320fac570404785be405a01ac3e9006a011c59c82d50f3248bc479808f04f60ad2023d025111e050c0238aa105aa4c6c01e9025019a58cc18d8b1f16ae22141be8407195a1ce403f80a9266a18447679069037a1adca5b40a985be0094260407f85aa0b7c01e80d5088e195c2cc8362808f2ce401ac72905aa40944478b1f16ae221416f803d10c2411c47384e9006a01fc5428327147a1adc550819707d602a43878b912e9a134c5198423187e270c8b980eb101e045c3318f1f1dbe011a054c2d50fca25747744035a08e409401a8aa1111e411c2748b5711ce)) (q (ReplayFast.packedGroup 6 0x1f8425c806922ee1c42034c0bf007a3b7c1e58723003a1f8425c854b0a6e296c03480c100fe17a458f8043101e198c351860b02ae23845ab8f29110a18fc4c988ba80ff02fc01e8edf07961c8c00e87e109720b642f7805702de48e200ec0bf007a3b7c1e083cb0086203c00f80350fca00748bb857b1732009c5aa827300fe02d407d86a301060134a5740fb9a1624242148008816b2d54331831b010601046858b571b0a1f3cb6e407f803e02fc01e8edf079600748bb82d917322d542bd86630fca010c40780572472179c03f831b01063ffc0b3408396aa198c0e586a31b0a150203fc03d1eb6495c31c88e116ae072c6c2401d8bd21f9405f803d1dbe0f0416c8a5b0086007c27084dd09ca02d45cc802704e617b402b9239003a01fc28286392d6e049c081800880ff238416c8b55017e030401e8a5b0086203c01a8abb00fe01045ab81672c061aa4086407f91c22d5440781cb121e013458f882110fe01fc51c8a331ac2270c06f86670c7a086c041401d807a3b7c16c92390086203c00f8035214a21bc7ad90c1015e0c6c3d88823104a16b401986ff003a072c07d41039d9a580a07dcb55007a2c7c004887f026601fc46d8a3316ae30fc32840b5817e0f2c00f80b4817f00f4021801f01f602fc3e683d104f211342f484e11bf902fe01e801f008603ec76f8103031e17bc27080bf004d063e01e801f008603ec0818edf05b200ec91c406980d22ea20b7c03d1dbe010c407823902cf2c7c01e86f100824cac5ab86390d6e059c4ca8c3f063622ea0b3c2d9006a2aec0b3816f069e2a820b7c16700be0b6401a8abb24362a820b3c03d0c72017c16c82c3006a2aec548814321760ad453a8ae306a236fa098d0c92e2a0c9208ec59f0b261bda081c03d003e010c07d8ec109ba021207dcbbf1ade59ea05fc84d177e12e47c640b5804245dc57340998af657da021c043016a2efc426801f1e3e08fc6a180990fb62e142a58d9e8133010c05a83cb077e2efc426803d003e3c7c03482451a8600d405f8033023a12dc07d86f10cba11945cc86cf0be21a5c0818099027503ee05a8bbf023a12dc00f8f1f1a8617a405a8bbf023a12dc021884d007a007c78f8069047e350c99a80fa823b010c3e880b5177e21347bb86d109ba047405a8bbf00861f4411f86d109c2009c12280bf00660f2c1df884d007a007c78f80691a8600d4378865d08ca1b3c34b80990276040c2f640bf80861f4405a83bf177e00f400f8f1f00d2350c05f86f10cba11943fe86cf190a1b442d084dd0b6502fe02187e5017e02d45df82d9109a00f400f8f1f00d2350c01a8b551d6e0c6c78088df16ae40ec086c7b9154102fe02180b5177e213401e801f1e3e01a411f8d43017e4eb475b80fb8bd23b0c2bd856d0fb502fe9d693351d6e17a205ac03d003e3c7c0218069048a08fc6a18edf0cae330438e87d9016a0f3c05f82630bd217b41ad91db0ae25a2428781311d2a463c07d810d0d9e2424a274131807a007c78f86570e3a02fc76f8213008608fc1ad850f1a8617b4b44969b198217a48ed8571016a1f6403482450de219749d686cf02ce04362d0813b006502fe00f80b5079e3c7c6a18043047e043401385770bde010c12280bf006600f400f8f1f00d208fc71480b5079e4cd46a18edf2e665a246bc918f01f61b3c09d40fb807a124c24d8872817f00f400f8f1f008601a458f823f1c522d5443f80b5079e043401393350cc60f5c6a18edf006a2aec01780bf00ae5ccc0338d79231e52bc5508a67058a2ed205fcd43065258fa05ac043007a007c78f8d431dbe08fc0068045004e43ec01e801f1e3e195c76f809b808a1762034c245047e007414093670066165c854955d079619e2021c01f1e3e00f40218069109a35cc5df40699dbe537c1ea4043803e3c7c01e804300d23b7c02283d480d301a400f8f1f1a8621345df88390fc501a60218057163e007c01a8abb007a198c8bb8069004e026c13c8b99079a0f445aa86a3109a0b6450d80410fc618e45ab953d017e0b8c0b7409b9e3e32d43ee91af17864e2c4268723008a35e2021c09b008601a62bd856d0fbd010e00f809b22ee3c7c6a18043275a4e2c1e68069177d026e00f8f1f0b55010e00f8f1f1a8600f4021967b251a01a675b85ee8087007c0138e53109a1c7474085d9029e1a8a00fc035007a007c1e383c902623b7c02194df008a195c0068069016a176404d815717321a643b685268137007c1e48043007a0f1c76f80450cae00d40988069016a176400694df01361db402086a30a8e4d543ef409b80d200d400f83c9007a0f1c76f80431a86537c022800d026202d418d8b550cae1c741de8bf716ae026c3ef87e526aa009c13b8315029e2a8479587b88137155c234856d0be101a601e801f078e010c32b87011dbe537c58f8045077a108c01a8abb275a112c659932b1542018e16285bf1086269c0314043807a007c1e38edf0792296c39285c90bb6008c2468043275a51d404d882300d259fa04dc03d14b6010c22585c9275a4cac5ab8b55003e176c1e39475020203ec58f85b50e4a3b7c1e480c118221bf429b858d0dee3ca432189d9148a52b44984043803e0f2401e8a5b0b920f1c76f8725026200d405a91110c921db200fc03d003e026c52d8725048e421c0588043123246d412a9515222e) (q (ReplayFast.packedGroup 6 0x72c0068043237a1e0c6db405d82f22c42021c01d001a23fc021403b803a0034470803b016654b4021c44b086900ee059831a807300e41f4804100be239c5ab40398c1e2c3c01d80390e5211c400e800d007a0c0402183e900be1bc40a183030b361ad202cc40f0465010e0068301007600e401a8abb07d20104b248b56807700745a140398d6203ac01a8abb085a00348de803b148e2914526899918c224b416a8039154236ac1a781c50cc6120201cc03905aa0034774801d007a101c0218c810669010e01a8abb085a00ec523803905aa003477484071ac2007400b9661060258cc02c8064807300d455d842d007629146308a471ac2183c00e800d0072010c02e8217160a2c3458594e11bd639a462e81c91b9e19bc1f682d10a75017600691bd08e200d455d842d007629146308b910072291c6b0801d007a0174a958a9b1902535202ec035157610b401d8a45001a46f46308b91008600e4523805d154201666b089a3006a2aec216801d001a00f4203841b0dda1e5402c84e280bb00d455d842d0076291400691bd18c22e440218039148e358444788b5003a017420384d100cb2d2c08b84ef1b022d0a02ecd61134600d455d842d003a00f454e8a9900b23db4b228a6e80870034180403b803a0034a874039948a31843078035157610b445a801d001a37ac73480f907da00e410b8215160a2c34a708dcf0cda14fc62e82cf127500e65228c611cd20fb46f580f90cc600348de8b911406291c6b08035157610b401d8783007a00e443a403b8cc622d400e800d237a0eac6148a9d153e2a6c38589cf04ce373c549856109f6245c4bf8760807300741c98b3904ce58ca00fc00d06022d5477491bd00862d5a00ec01f007201743f2801d05aa1e6401e8035011e150c2728715099e1df417c81e6803b00ec02e87e5007200347748b5500be399400e88ac8077003402e80651dd22d543f282d517861a64455805f0072399400ec03b0039019602e87e50072007c16a803d0e2a023c3cc85430e96139413a84cf0365017602e83e880c701a458f405d806a00e400f805d00ca11bc92c405d80ba2c7c0068039003e46f401a8abb00c61e0c034ca8516962a840e78b3880c700d401c801f007a21d462f846e80bb0b5401e86f1008200342e4867d1ffe07d45b795e702922014360871f096e01ac4bd403985aa003426182d916aa00e4031805d163e12bc68540638fca3ba438a879910d90176042803d007242fc57484c316aa0b5401c8035157601045ab800d237a00f485f831b0dda0174143866f0cda4de45228c611132280c52389a306020fb45a58337167224ec41881611811017601c80410d6e2d5a021cb2d0d5a4fc47c34039965a00d400f82d502525d0200fc18123ca1e8401e886f003e0b5485d8035065a1e8400691bd1576238401c804116ae0c040218817148e268c0318715011e017400b825f2ad241f409281bd02620b1452882e32249018e4708035007201045ab800d05aa0c048de8043102e29145018c61163e007c5aa90bb15763ba40a68e690cc60f5c0348701109a176450d8d7907a6108c11680630f822a7a034c8e1006a00e40208b57001a0b5418091bd0086205c5228c61003e2d547748e6907ae1e8401e8069109e350c15081d704823fe2034c8e1006a00e40208b57001a0b5418091bd0086205c5228c61003e2d547748e6907ae05343318a4713ae268c58f90bb065a1e8455d803d0bda17a450d85bf0d6e01e497f8069096e3b4408e86e880f300bc016897b1ff213e40de860702620224b1d40698f4200f40348031044501a65df8041006a11b41e7404385aa00340fa81b8807342ecba1401f85aa42ec01a832d0f4200348de8abb007a01e43788301216e238447b8b57102e291c4d182bf1eda0b1409881bd003a1c540478eff0b3a097cac48a40803b00d455d88f716ae2384006830100f246f440b8a4713460afc7b682c5163e3ce42df861512961c14532400d8c1e2c3c01a801f0086203c00685b50b922c7c6a18e4d04ba03fc0608039003a182c9d68157173223845ab8c57236a221440b85371972291200ec039003e00346a1825d0b92393407f8007005e030405883d707fe2c7c2da8043101e00f45aa887f039601a400e94a116ae020c8da853700fe190c93b89d91eb629141ce40838fca54b4668893080ff11a42f9406980722d540e5800d0b922c7c43f801f1a86097472680c107ae0ffc12385b50086203c01a803d09e601a446d8b570ca2291463089d9025a0f9c3214069803e00346a18e4d235e091c279803916aa072c2e48b1f10fe097406080b101fe0f5c2e585b51096010c4078035007a238403487e5214215e448788210be60c3406581eb1902226451c8a331ac2270c06f83690c7901a600f800d1a8609742e491b51c9a03fc003802f08d2212c058802d008600d401e85f3061201cc186887501961dac0f68c812ad500e600f800d1a8609742e48e4d01fe001c09380b107fe00f437886f70df2242400e91af0aea15a48da401d84ba393407f8038801b010c407801f007a296c05f801d177e59ec006804529be036438e87d517620f34034807f0de24cd41fc8e53029d01fe33183d716ae3ca403f869916aa54b40e9407f97861a8a034c03d14b602fc00e809b2cf5007605f801f007a3b7c39183cb003a) (ReplayFast.packedGroup 6 0x216c02d818710a2014c116832700860b74470802916b22cec0bd8a8700ba22644078a3927ba27bc79f8b772af611d4b47805480530b7c026845b008a0144193927900be0f3c47083d710b6016c0c38851045a010c01d837b230a4f7440780288077003416f804d08b60114028832724f2017c1e7849510b6016c0c3885100a605e41d48095267201fc01d405f801a0b7c026845b008a0144193927910b6016c0c3885100a605e409789452672008c07e8ecb00fe4f7401a8f3f00be461203fc00d0086167c5fc953500cb2384a4c4053809a019464980531289019622d885b249e0e148c28bf911c24f7440782df009a016c116804307ae0174014c0290172186c6038a6480bb00345ac8b4d180e2cea029c00d08b6216c9278385230a2fe49ee82df009a0c9c686805b030e05e40978ba502024ce408e891280a3086403280ee808b010c22d82df10b601341a5804503ba075410c860d0416077c0044045801a216c16f845b0696010c0288851030608640f4871f0ee2011401a88e12a6a00ecacb949880a3216c16f845b0696013402981e902fe014430683d480a7003442d82df08b60d1402689e90432350c029805d04960f3407f8009074a2fe424a96970841017622d89e910b60b7c1a2834d0086013458f802100120e945fc88e12a6a0b745aa800d0f262c3c031866b07f9010e22d82df10b6010c1a5807f1cba419c649829b1cfe017404181e90e2a49843a784bb00a5020e006804305be116c42d834b00fe3974833829b1cfe01741a291eb070a1d44baa84eb15fd01fe16f845b10b6010c1a5807f02fe0a6c1e1821880ff216c16f845b00860d141a5808304f2202c2bc808513d20774044807f19fd0216006804d05be116c42d83d50c1a014407f8009008a014c0418279101615e4b3e85f129e5020e0218083010a022642d82df08b60d141a5876b03ca00d424a803a810b003402182df08b6216c04191eb07aa03fc1a2834b009a18343d98051001207a4029803105464d649ee849512261b8c80c80788107003416f845b07aa03fc42d8043068a020c1bc838522161084baa81ad15fd020e00682df08b60f5407f885b00860d141a5804d0106021430680510012428c9ac807f008a4f7415b86e30e961764a79408585be116c42d8043068a27a438a807f0e95020e22d82df10b60134017803100a207a44158715011a4f7203fc3070a2d010e22d82df009a010c17983cc8087003442d82df009a116c0218065053e00d414d807f079e389493c93dd046e244c371808327ee0e146bc918520a654e2041c00d01064b548e694f28107003401693050752098ca9c407f808601344a281012936473403cd02900c501ae38c84bb0e9d019610c824b00422512021c45b05be013402d82410085016ea2d80508087003416f804d08b60c9c93c804306f6016c2de84b080b70b7c026845b064e49e4021837b012d010e02d8f3f118e4f7411d82df009a116c193927900ca025405580430065019602d8f3f118e26e49ee817904760194499809680cb003416f804d08b60c9c93c83a90016216c9f3882b1e061e7413e850d044a130429085fa80c700345a9405b85be116c026832724f2016c5fc800d1d6a017e1c0891280b70b7c026845b064e49e442d81371d9a025c1c0803a80a30f341d683d4808704742608185000e324a020cbbf0bc900fe3ee80cf0fb500f600688e1129a26c201dc00d11b2044c46f4039801a45440899444806b216c6cb4029801a57ec5ac401f840e22ba006c7430019007628984a8801b0b5400e800d15a600f423f801f15ea010402f9025121218e485f8b57157621cc52c92c5152610dc1a6800123a9007e00e800d003e3d147e688e111fe5a1a00fc01d00520e641cd80150a56007c0208b2c803f00740148383001a0e3c55d839908e2007c5698b57165a017c5508b43150a0f841d88b388053007401e91e910e5007e0068ad3111a221c2a08b1e803b0fa402f888f06360b5401e801d003e3204042401f803a01045ab805f001a2b4c00f8035018a440c85d8abb2bd24b141a68029217600f42e48d0b0cfa014450d906d076a051200fc01d00822d5c02f800d15a600f498d9645157657a4962832d003e00a658f913d148e29144d1802917b6294200fc00d1a1619f47ff805b01a24ea200ec085003a2ba41b78336803b0034569805f110201045ab803d00723f3443a8ae9084e007401f88be803b017c0208b57003e00e47e68ae9001a2b4c5428b3916862e1c44087ff0e060cdc1ed8427007a21d43c1801d148e291452689a31ac231844d5892d168234acab691fd24ce11ec0f08b1f0ace198c09f81a306a60aac4c38169103208d43ac83b309fa030a01cc01d06fa0e54542800d15a6017c57483db00822d5c55d95e911021fdc4d089a318c226ac4df8a4723fa499c521847b0db644f42b380f3023100d6070805e803f017c376808f01c100760068ad300825d745ab400d87d2007c00e803d00be050c48496170072007c175800d05aa05c401e801d00be007c0a18c5f0f0600d455d82eb001a46f401d8ee900c500ee00e805f003e050c16a803912121e3cab54039803e017c00e85590285007e00f80390a922a8201cc03915d1007e01c8ae90166010c01d800d15423a8403281af003e014458f4065871e00f443a8035003a))))) (q (q (q (ReplayFast.packedGroup 6 0xc441878075004e06ac12c417d80760d3411090970d320364117817d054d08be06c8221212e1a6420a88e100e603ecb7b939c844303648f680fa82fb1a44104835d02fa09bc84b4135908e350c154809b83aa0b82028c1d5249e0d1c1108135052e11aa01dc03b01360aa47d380508137026c5bc80b0845720240138e290bda0424458422783d630041e841c9839207a210dc7211b6904de05187a30026057409b8e4083735be48da80330372074c0f44041a1961c7412a87db039207140e1947500664e2c02041838e3a208c10d4137a39604dc09a8e51004e18dc0c189c8844b2dd403141f982ba20144838223101215d40fc4223857209e49cc421b83921f6a10cc1c90417073c0f441f9920e45ba0fac1cb036a40620f2c36b15090766031908103631ea40478013091d0596334956a823b03740e983cf109e079a08cc4bf1f4503f635481e680b30a2402c40df800e0f52068c009000e2e4a067c8ad1156076462640858bda06d405380850bd1029e0f4967303d502167e18dff2b1a079a035c1b50bd9013e390871f00cd0126ab5833f2bb100e6542879715f900d642d803500724bb4415941d007d00e601a8039007f3dbc031403991f2059201ac03510b62a8401c803f02ca236c46c8ecd09ee5d0a01fc6290fca216c22892ed08c620ac64786832a6a046438a93892af6037c00c832f0676254201cc03500521f945508039007e54d41bd846311961184976845110b60b5c70f8d5b02320d049c481f5073e0cec9ef8049098a142c035842b0362087c04285a5095500fe06f803e808b0b840278346807f3ba4535861b01a100e601a80390e2a54d201ccaa1006a00e40f181e50fca0b5c70f95351ab6350c01f8f3f1192021402281f918aa013c5bb9185055a01ac2c8904d259100fe01c81e32a6a356c6a1885b11be20ac85184f72ea900e6a0280290fca216c16b807910a25a3c6a190052a6a029c08e81a901fa4edc9d240358fca216c55082d70e3a20843ee803508c24c64121837b01d25d5201ac7e50b76208438e8039019e00d422d803f18ee0112067c71d10421f742dd885b05ae387c105804510a2131406792ed170207bc370968e819f1c7441087dd0b76216c16b859727f2151c81f931f1e6203a4010913a808b02140678ddf18a900e63f2871d10421f742dd885b05ae0af402292fb1e7e00e401993dd0b2a40fc98f91690f0209ac197830e842f2164093803882cb21642dc88da808b208442c88f9283a01148a840b382ca4a7479f4031a37e00c204dcab901360d5c059421590ba1c840f188e4842728cc93241a390fe068a0c7c377031d083e1648f6280c301849ce4181888a0602106c5970f89036e34880da8417216444941678042059a01fc255007d0586375816082af0cc40ab40bb817614720dbc8fb036d012e22d804a825323ec094420780425c1a100c6310dad07ee318869e800f18c400340098c6200220fcc6310d3907d631885d283df18c42ab41ed8c62156a0f5c65f163d07a632c8b1e83cf196c58f41e1a9be2c7a0efc54f163d035e06b8b1e81bb037458f41d98d162c7a0e9c6c5163d073e3608b1e839719f458f41c98aa62c7a0e2c555163d070e2a68b1e83732f2c58f41b58b922c7a0d9c3eb111e0b7444d41ad911e0b7468b419b90fa0bc20c7c2d703f5061e1aa82e680c301848f6418589b2018a0c1c495045506061c0917a82f7216ca6840db9146036a0bcc2a507e105c642e83b682df0dfc0ec41698d2a354a0b3c27903350226107808882c7030499040439102010a0b0c20708ed055e19c8618829f023c247414d9ff6173a0a4c85b0ec9051e80884988287221435d413f91d61b5209cc36702c504ce172814682631e8c17f40e78f46039a097c2df036904b61bc8496825310340e14107889a041a049c8fb0125049e38e89b680a30144a434125872207e2063cbf100c5017e063805e823b1c6c1b140eb81d6032a08cc715045d045e8a1805e82274dbc044410d80261e8c0ee80e30576089c89b8e368207221c45f400d801a5b0a080c00d0f2503f6006820c81f70034b0d40ef801a1c4a075c00d093d03860068af081bf00342de40d9801a49ea068c00d02f5033e0068248819700349a440c5801a5532061c00d27010306006897c817f0034a3740b9801a0e9a05ac00d075102ce0068a868163003457540ab801a244204dc00d15790236006890a811300345ac4085801a244a041c00d154501fe0068a6880ef003442f4065801a1eca02fc00d1689017600687ac80b700343da4055801a1eba029c00d16cd01460068eb50a3a519a026d3712b9d0116026871d18da04e479f8c8d053a457c3b784bf2221010e47889de807700349df8abd19522baa018cf3f118d00a6021845b05be216c0268029005a00c41a58077053607941e683d5041603fc0044031801a00a4026803108b60cac14f93dd09be00ec371829b24f201141bd8200808b0034014804510b60134018845b06560a7c9ee84df00762404371829b24f20b7c02893e9070a35e42f6953880a3003401480432a6a019401d4045801a010c026803108b60cac14f93dd2a6a00ec14d927911c24614b478385293100ee016803108b60b7c026803526b20a7c1954029808a00a401a8bf9026e3cfc7664029801a0b7c22d805f079e0f5c022804d00a2) (ReplayFast.packedGroup 6 0x3ae45d088f90d66388c01388090212041467080459c460702010c0750d22007c05585c10042212c4238d43008a13ac2f9824f009a11cc25a87d7004e17842d4817700da5b9410693cc809b02ac348804509d617cc0ec808f0042350c42380750b82007c51e80b5002a286c93b82e1029e04240bf878307be0f4c03181b516ae1b2c35b94f6808b018c00f80211a8606d4423884b015601d4348807121022d5c2e081950d6e011402780532de6291c4f7892910ca01341a68ae9022e004c028924f017a0d9c0c590e502f25aa468d8a9a809f1adc2e081e3009e01fc79a95cf1b7a288c4078c3f22c2087489e851b0281011635b8195008901c601080ab21022d5c00f8d43036a211c42580750d22221435b80711262091c52389ef1252020c029804d10ca04cc009838515d2045c0c580bd25460d9c0198a9b1a36445a041c01f03c6035403fc385021901c635b8885008b011402990e1025d01162e08045148e24a402788652b9e0d34086404f8f0604041c28214808b078c2e0813b22e617cc4078d450a360872010c69100ea02ac2e0801f1d3a3aa42f484dd0042011456980bf01622d5c04182c7110e0f64213804f00e2019c009838502da075472f819f2db22114028404f8106015c03f8a1b06ca0bdc4ca8c3f227a03f445f4045803e01d405580210d2217a426e8ea90b824204038806702da011480b853d17321c9411e821f0b320622022c0ab0d2217a426e8ea900ea170474e801f00422d5c8408067010a082c523892915420114029841110c9011642e804f03c65b948728e8d1a8a564c10e40218d2217a426e84e71d523a742e08bc3116200840ab807100ce04c4022822b01de051c13b82730b4e073c0f486f7023202bc056853329760152010c5e909ba139c0108a1b0089050621183a082771adc442975904a244f2098c04f28f104be39d8dbc81df22c4313812e81bf116409d407580ea23e43488ba11d7247b470f80df099a0d2403085f30bb2002c42384eb09ce42445638027101207bc08286f90d922ec432a40df8d2201d45d088f923da037c5cc87fd01cb04140e040df80ea23e43488ba12ad602dc634880102b102de3968d43109e23e43488ba11d72387c00f880905a638b42ba81690dea054c3638f3f000e2fdc5ff407580c62d5c0558075003e089434880ef01be04c40a092c52bd205f442381b5227a291c4cc89a3125221940728abb00a604048688013028a02040a980b682fb1a4400f8ea9144e17a402b8071004e137429e827500ce0f5c7048bef0f06014c0ce81008283007c1128697177e055c4258847036a350c44286b7048e24c45238999125221943c18abb00a60a841628bc301ca05020abc60b144e0b049c34131803e2a82077c01f044a3a7404784eb08e631a442580ef0c25037e0558075003e08943488aa101be4b14af480850416291c4cc89a3125221943c18abb02020c841918013037a020476380e5028217b42ec8027109e3b6c6a140e580ae3f4407240df803e2a840558075044a04c442585b5108e213c0da8d43110a07cc5238a45134624a443287831576014c08082c503ae2c040098ff901be17444ed40df805a0c8c5ea80811d1a0a7c76380de8263007c05582250d223aa45138bc301c902ae315806280eb4204031404597862efc11590831161008650d80210212101493b84cc804314f48438021099900ee0da810901fe07ac2f8401f803e00ec06c869111c207f407d91ed24aa068403a401f803e00ec06c869111c207f4055804517a2495466396f6815703ec01d401f8076036434888e102fa007a022c15717a100ee01d90970d32018c02281a10c5501ae080813100a5011601d804501565d0a022d74300d60b5c01d90970d321054209956b09ce05b40cc807504de17cc4258edf0ffa0c2402281e302fe16620b0d6b916ad057e28f8b56817344f45ab406bae8601ac01d80aba12e1a6420a88f92dee2f42035c0ab0076100caf4806b16ae08d489e406ba12e1a6420181b50386029c03540ab81565d0a042c1b5010902ae01d956b00eb425c34c84150826139c0b685a904de06d4835800b114a15f40f68597005e057c728406b8d3201aa01dc06300761a447b7403b834e01d42198073062a062c233816100c600ec45885f30fca132c11f407580ea1a44ba14075846e08cc29e807511621f941ef81fd034e018c01d80ab1d5217cc1a984250172132c1b9818b047f040411dcb39047333a439b4237a3da5d0a119c233034e01cc11b803e8467069c11982372e8502e64278d4301724e3a0f5c1eb1f86079a11bc691046e0d4c2f685f32736139c6a04147847634bc0a38006846f1bac74e4235948e268c110423380c600ec07241a7834e1a44b97420b95d21adcb7841df83be082a0d3d72f1162069cab5815780e63e9c0ab85f284431fdc56941f3910a0cf20d3c94f02c10686039814082fb425c20186eb100213b423c81f30be1055e25d917481730c440d080b880b70b5c71b8bb30ed21e8c0ab403b80c63dbc110802502fa018c01d82d7069a1a441198403046a0824039833f0b863e9c0c59221020217642f98847036a0d0c265856b0af2139c353842317a2016c13d94b1046e069c57142378e662d5c4b789ea846b08bc031423380c600ec1ae822f87722ba2110c06300760b5c1a6909706ba)) (q (ReplayFast.packedGroup 6 0x2d545698161000203b46d2858b137a1b6c03882308083007402a8b55154200b457483eb006e55b451c8a332102268c61f807f26f217f46a64037967200740168aa100f204045aa8a8515d221940cb8a2513da31844cb858e805b2ce4020800f15423dbc02a801d015e01e40e586d9036a17540348a25144627b46308a03000230fc5cd906115a645640418abb1bd6226416290cd02420f5c03e855d0ac2158c043878301c2011c5338bdb0846047402c8b4b0e3a00dca05802d0d7a203202cc0550e0a302439a87c7102a064402c408780aa007463090610db2000456980831bd6226403e855d07ae27b43a9819b017a2d2c8f78701006e108cb3f880d023a3934113826d281607840e287e28083010459c40838fca00dc77440419ede007402a8079001e072c36c81b5154217540808b552bbe2a144328197144a27b463089970336418487b8b4b006e1f946f580bf0cf500de02090cb2816074c041400f96722d5c043803710ca02bc0078aa101c2015457483eb210216fc35b807f2e8a2aecba6872b0ced021e01b800f1ede01a6432878301c24204023c079072e028c7208013026e076c04a8229006500de057800f154228944948001006e2b4c574808708465d1474c8385210100de0578aa1001e3dbc512800115a6456403c861715fa42041cb8136801f2ce45ab8aa100f201a402381010ea61754542805507fa19bc4328a2513da19b463090611276271c49f899112ea245c5d58b9114462e6c61f8a2b125627644cb81971a8e003c141883d218604846578b89006e1ae421f8dbc808f00740348aa100f217540898a891f2202244328239107a20fc3278705144a132c2f589ed132e276483880f5019a011c57684a71276271c30b8e38808f007402b8a8908e2011c06440cd80aa158c2af80ce808f007402a811310ca288c5cd8c3f145624ac544875300f2094c1ee925f03762b5c0de80cd1a8621dc59886ad008e2afc0908d352595032607a893f13660a2c1fa4069954201e42ea8069015e040402a87f10fe61d4c4328a25144628b44948c61132e27640008c3f125a269449f8bab122e26444b2895901aa0fac04381b3028610bc3338b890d7236f42c280d7055e052c82a80c90b7e190a06bc055032e356417a830b1082190a06ac0550fe61fc44328a2518c2269449d89c7127e26444ba8a23173630fc515892b132e27b453a800f030e035a034caa10ea601e42ea84710202219406a8a2b144624ac61f8b9b015e01a454280d780aa1fcc4328a2518c226943f8893f13220ac449d89c712ea2eac3f38a23173630fc515892b132e27b40cb800f03fe38ac09081bf112a2e242e286b92595035602a831908e22a843a980790baa21945128a2b144627b46308997125630fc05789a50fe61fc449f893b12ea26444e38a85001f065c14182b103fe0744001820f0e12003c26b8732819f1adc31d40bf81ee03e417e40bd81f21cc424382610cf502860508832816f015412b40b1844a07941b6885d01ce0774390871f029a299a057c01d16a902b602a881b1db1024e69e8d37227e0a345c540858c36083c698407b80aa417c92088e318c2418467e800113b21adc4d2913d122e1b7c08d891509664b4a034c055030e11045384055803a0b7200fc0af28f90076031801f003a23ec02a924700d23dbc34880b72ea901a600f801d00aa04a4615924711f6387c1c5806900f607ec013822302cd01ee00f801d00aa491c47d8c2b0716041c22984550066112c206848b09b6042c426945124c638b47838bb111ad01a600f8c2b248e024c06d4055803a007c02a8cfb00f62d8a02ac01d003e02b4034808504e25d5400e801f11f602f40348085015a09c400a80551b42216c22888d90b3e06dc8198c4d0aea4714ab54085810a007c00e88fb017a01a442d845111b224cc7668da0810b007c00e806909923dba034c01d015a040470f80b1010a2aec5a5888900d21f949ce9028816300740568101003e387c05f8abb165a2d2c444861f161e02c40db40ad817e02b47b740bf810a3dba05ec01d003e02d615e8f6e815f027463c40aba81a249a00ec01d1edd020e0e481e701ba00ca016c849177e141c49b401d96ae007c67d801f206a40a4057801f120e1a4404180ab210205741c090390dfe1644a068201005a0072057c085015e02d205bc38d02ba0a5205ad0290d22020c4428101003e241c55d908102ba185c37f8afd0b52027426380b18fca01a2057c085015b40a4055c691003e241c45581f92101029e55d8aa116860b1479d4085a06a007a041c01f120e1a4465389e5036a033c67d903304f23e7462680a71fd501d62b28b4280e30a14a3f406d81ba074c0f34061824a5d52003c00704b9014623e923108f5013e42e8144808b1c7442e87a303ba038c472401f80c6007c814402181ae009a00fc01f00422384028860b0c06388c0278e1f01b21a4475c84170212041402286f9099a176436386c900164e7c0f78bb10fc5011601088e100a2180c305801f009e036475c8417020a1a44022405180420364028804f0042238400f869100c217cc2758d5d02b5014601080d9004223840288803003e013c34891ed1d72388c072841680a3018c7b7804f016e55aa027c0fb00410136164845c80972b4c4628b4a8043018c7b7801f0d2201d401091ed0096) (ReplayFast.packedGroup 6 0x2e6c5158be901260eac542878d144a3dbc238800516ae387c1388abb058a071c5cf80c524860d7c2ff808b0bf2047c73a80bf123a26d42214005813e2d0c550800303ca14545118b9b187e28ac5f4892b01260eac542878d005a3dbc23880dd1696001455d81c7021e10f406b80bd128e262449a82050c2e0042002c15d088a060481483fb2716185c850868f05d22bf48e690491df63aaa001caa11ede01ec112836d14ce037c59c80031c3e13242df8083003a011a001cf6f00f60894550836d14ce037c03c861715fa028c0ae8573049a39040098b4316721c0c4318b57000616fc0108ad3088a001c03382ef05da0012003c5bf0d6e02044ea8a450c0e02a427c96891d560024796400580f217544f68c6119fa0c7400284ad000e4b52010c5bf0d6e1c0c16385f518ba01a440c8d3314724994014898480072d5c7b78aa100f60db4533815d044a037c03c861715fa15cc02b80a3049a004c4318355069a000c222802f0d5239449c589c9004100be03d8225088a2a841b68a671ede037c03c861715fa072c2e081b5049a2d0c59c87030baa218c059802f148e29146b08094805f072c0da80870152016410c802f101e5cf401940958e062a8436c819b00ce2d2c2fb821919320254019880f2e8e5b32059c0791ede072c0da8e410102004c0ae8225108202cc4ea8a450c0e021c27c82191d5605bc01040b385de01e40e581b513da3f8c399400396ae2bf45a18b390e0601e42ea8aa11ede2b4c05982c7000227dc52290eb2482038c4a389c701ca000c0c882fb133627c43988ff30e6503960e581b503e22d0c2c084d509f2057c755821902de009a071c6bf0876040a03dc02d00f640a430b81b115f901ee53397550c5e01ea06fc6010c55033e42d925d0039032e103802681272d0c5698a850f1a0c7a03dc1d915f900860108f2c80e33d2c3a7402b87d628945158a23145a31844cb8be9187e24b403881b31e0a01ec06780cb0ace00ac33d899101ee03cc17b82af05920b2c3c68092812b171c01981d302a6025406f40e180362892017c723005d01562228d7c805301544d2401d803a00a201ec01d007902a602a80a881bb015409140db80aa0ff206cc0550cfd035e02a812081ab00749a340cf80aa04fa066c0550745032e02a86da8193007407540c580aa3ea205fc05502e502f602a8586816f007456e40b3803a1a32056c01d1d29029e02a8d22811b0074065408980aa4de2043c0552eb1021600e80c481070074a9a407f80aa36f203ec01d28c501ee02a914480e301545c8406d80aa3aba034c0551295019e02a89da80b3015445d4051803a0232027c01d083d013602a83ae8097007420e4041803a2032018c055113100b60168b38805f019c2ec401b80aa31840d68c030ace238c5118a2d187e24b48a286db027e2e244a189dd12c61fd400d92330c36052a016cf6f003a01540078079005a387c5508b430f0a00bc0658865144a27b46308997015e26948308ae903462e444ba87f11276012c3c28358805f00c4016890100f2420430b815d005e2bf2018c055015e003c0168aa116861c0c3c28e1f0062289428a8a852102065c2df827115760b140fb4031805a24040078aa11686387c4f68031016616fc02a80a680630074a9a9298805f00c431b402d803a003c03c802f03e202bc0628aa116862d5c0208ae9003a2d0c2ea80c500a621945128a2313a630fc5158be9005a06d40e58055003a03140298865144a000456986d903362d2c4cb8c61009a0fcc45c8c651cd22aec05f87e50316420430b813302ba2bf420c92d5038a1c8c0ef81b8809b01544328a2519fa1c0c63090611446274c61f8a2b17d2265c05b8917127602144ed92d309fe0132016c055003a014c0628703123600b2025c0550f0a21945158be9144a1c0c2df905f13b60b1402684ff1c420a3c0e6404180aa1e144328a23187e28ac5f480ad144a33f438189ed18c20104516892d009604542188d230b460142025c0550f0a1c0c48d80ad016e00ac1f78991135e3192020c0550fe622641308730806f01543c28c25144630fc5158be9144a238c01b83e513cd00de02a8c6111c60f8c3c28703123633f436f8f73228d00be00e80c516ae01e40079371015e2a842c18a2516862a1451189d3187e28ac5f480550e06246c4f6802d036a072c0cb8fe4805b015438185bf13b60b2c03d400f9ede003c057802d057a0302016c01d018a003e59c8f6f003a00b4057800f10b22a8470f8079006e1e0c07080410b7e012c088871d1042049c0a282170eee3cfc017812b0a0e39440f78eac8097007402a8b4b0e0a011c01482bd15762ba416290ad1721011e569804b0425010600e88591c3e1f9477485bb02221c744108127028a177410b87771e7e04ac2838e5103dd00de02a86d91542387c2ea8865144a31844cb800103362d2c569811110422ba41f58b9123121f942df90cb13b63cfc16294d8805b3dbc08080550db202bc0078aa100f217544328a2513da31844cb819b005a2e445a5811115d100b67748111150a0d64574400f96ae3dbc00e805516aa2a840168ae907d601e400781b5039600dc0708865144a318400088992ada2b4c3f2806d0306586201bc01d00f2003c0e5802d15d22d5401b81b515421d4c02087b7008e01b40278abb031a17b2023c01d00aa))) (q (q (ReplayFast.packedGroup 6 0x13cc4e68293062e1284037815101a1002e00080030016340c58780010006001c296809d0c45002e00080070006340c028801f00020e341fb844509460a4c02a40078002000c68180128007000c003800b001b2ba41b88a848017000c003822f000e000c063902900020b5c2e18f6e800f40a400380030016299c1ba8a848017000c1a68007001600647b785390001002e000801b02ea4d0420480271edd001e814800f000e5d540008013000f00040059405089e0b5ca09885d000e000c1a68135001a3c5c64a809b260a0094347816d02c9002e00080110016000c1b08013961e024431140118016003e003800306c2003613f80008017000400595d901225d52005c001001a45ac3aa840b00060d340ec800a801b001c0068a67203e000416b8c95000e1a3c001834d1e2e04d4012816d00ba003400b812d04dd003600082d70122170caec400b8002255c09a829909da026400e40079d7a00040488b708007000c0574005800201cc16d800e800718ac00280072052000400580031dd200a4060802f02022ce4432802101b628941eb8e1b0cc627b477591e70996062c7f780c28017000401480031dd20304006806b10ca289463080c10921000e81480010006003400288210e3a00a4060802d020221945128c611356058c331801300164f5c008803107ae030c4e681a50fba1f8c2b7804080231f9456988950fba459c55d822d059a0132001c00300020014014800d1042387c060803500d621945128c61006200541eb92fb00660044ad8403380020b5c410871d10b203a41ae8d45012e14240bd400da0520004014800d2bd203040199081017604044328a23187e02e2019c001001a00a406081b5005e04044328a25144631845cd81630cc64724110402f800202ec840400da05200a40608005001a00bc0808865144630fc1058b56805f00041bc87a300b6598c34980d504b500360008029018200140da802f020221945128c6102c6198c006402f80020b5c1bc805b2cc6011418881ab01aa00ec0254029800a02d4014402d80021e8c42c871d104224dc10d85070b6d00ae08080da805342040008085000a02748148001071a0b5c055850910ba3874048808f02ea082408083d7081248840b88020804f000499a81a1004d001605790290052030401586cd10ca288c5cd802d044200040168029018200ac366886514462e6c002826916e500b60008005067e5b5c015c001000a13ac0ec802901822d0c5698ae91d4e14540218a250cc6318480c91fd0fca080a002c0290182014c4328a25144631845cd81630cc60014110802b0001001600280290182014c4328a2518c2058c3319081000201cc1ae91c90be601f425d84f0800b00a4060805310ca28946308a2317360014110800102c6198c015c2b316e5001601480c100a621945128c6102c6198c00290810002004c00593d700a608241ae91c90566068409e837b139a05dc1eb80410292445c0104029800200147b780290c56027484040298002240416b837708a2315478b818f0e1a128c3aa840914ce411434785a902da461437a402190ca318c18e401b800213ac03984390be6350c101844d05b5005605281628023036c8fe80b6800b02bc5ab8b430002001407d80110e522ba456980150d9a3a9c3c6806115090056213801a800b02bc5ab80010022238c5698005002a008443286cd013a017c75397548043238c5118abb187e10dc05c4015800a3dbc008902900020ddc16b88e3067e3c5c108802509da0084870804902da076400a90990d6e1e0c03f4021800213b401287170ff20074101816c800b3dbc010801100ee40a40fa80050d9a43848768c24804300447b79029000207d4024401d800231cc3a781af00c9001600081cb036a1c5c36982190b6e1444002401b984a010c5128a23145a006c6308c3f125a47f489f82650ace462a00dc427014d004600880ae80270d4c000401196722d0c5ab8ad32052000401b81b51ede072c006d1c92101000e175800180c62a848148003082200b40088063205202bc0018001001a00b45a180130d9a1e340ec8a8480272a840008abb058a004c1f58003001a00b404695ff027238ac51280570316318406c862a8003018c81480af0036000c5508411005a00740468ad3012600040ec8a250041007616f8003003a116c42d8e1f1dbe033c6a185191c9a097441380ad01fe07bc065401b8036018a010c6cd10c9006e5ab9029015e2a842ea803f0db2006c0098003082200b4394808d16862a1428a80e10f1a204436186b70055006e0018411005a1ca401f86d9011a07643668865002628945158be91686006c57e88110bad004e0018ae8801f350c338400380c62a840078003016218aa007c003001e40a4008c08f0c55001e0479028800702bc8408003010a387c5a18aa111c23dbc2df800703ca2a14138802d15760b14008800100ea2b4c38b8155089621240098bb1119e40a4315815d293e405499a84eb00e1004e0429747007900460e38aa1058a1e340168085134227dc5ec9243084617fc81486170eba570c3af8afd0e022d2c407847302aa00f485096950c59001e0018f6f02ba0e5c003822500f5001e04288e1019211440038925237e129415c803d1e7e0284027400789920072002c1c51eed000e8408b431542000c0f285151446) (ReplayFast.packedGroup 4 0x72010c017006600440058007011a000c00a800900562de433185830be628942658c6100620f5c0168019831608ea008c02900a5002e814800b003618aa005c7e50006005404180330032002c008927908b6216c1a280211762095488d872325a9002e00c88b5001e00cc003808d16f2160c5128a2b144628b45f48b9b125a318404187b7011a2ce45748a8516862aec0c287f30fe2068c0368703038e283c3ae858909fe207c1678285052203c449d40099ede001c04680030012002a00cc00f0066020c3f28007011a000c00a8b5720521adc0068c25002e01fc511880f187e095404480110031003e7b7800f205100ce7b78003002a009481440298d9a00a4189402b800e02345bc802a8003080c000402f81d20002016d251000100a60928000804f0cfc00040258b860002011d6a10001008627b8000803f3b2c000401da35e000200ccded0001005e0398000802b0b64000401383520002008c37b0001003e00081cb036a4722005c00106f605ac00182d900e608241ae8ded0316273413a83d7235e4cd42f984cb1ae215e40c98ee9019a3bca004c00104120d7413a8401004d001e000800305b20fdc1c680072aa6034c584831100462e4c0058e1f18b2112c00484f302a20a4c25040078006001c0058001071a0fdc70f8c590896)) (q (ReplayFast.packedGroup 2 0x2481440018fca003c0058f6f000e0234001801515d240a400b8025001a21945118c3f00122aec45e8b5710b2004404187150046350c000801309da007a008c859002a1c744108255005d00267b78003002a00940138008801740a401980110016001c0468003002e00840138b7901b6198c00285f309da) (q (ReplayFast.packedGroup 1 0x3dbc0018015004a040400d8038800340a400480011ede001c0468003002a005c0128b7910ca036c512866318c217cc01884cb07ae00b400280188013) (ReplayFast.packedGroup 0 0xc6420405790290002))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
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
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1596 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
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
  intro h44 h56 h58 h59 h107 h120 h122 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3931 u56 56) u120 120)
  have u66 := (R (R Z3932 u56 56) u120 120)
  have u3 := (R (R Z3971 u56 56) u120 120)
  have u67 := (R (R Z3972 u56 56) u120 120)
  have u8 := (R (R Z4007 u56 56) u120 120)
  have u72 := (R (R Z4008 u56 56) u120 120)
  have u43 := (R (R (R Z4128 u56 56) u107 107) u120 120)
  have good : Claims4 f s2458785 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2796,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z974,Z3801,Z974,Z974⟩,Z1513,(R u43 Z2181 43)⟩,⟨⟨Z474,(R u57 Z3112 57),Z474,Z474⟩,⟨(R u7 Z1116 7),Z4042,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1614,Z2358⟩,⟨⟨(R u70 Z668 70),Z3300,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1298,Z4111,Z1298,Z1298⟩,(R u43 Z1763 43),Z2488⟩,⟨⟨(R u65 Z832 65),Z3519,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1407,(R u7 Z1968 7),Z2646⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2843,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z998,Z3854,Z998,Z998⟩,Z1533,(R u44 Z2236 44)⟩,⟨⟨Z528,(R Z3184 u58 58),Z528,Z528⟩,⟨(R u71 Z1153 71),(R (R Z4059 u56 56) u120 120),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1634,Z2378⟩,⟨⟨(R u7 Z704 7),Z3325,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R Z1344 u59 59),Z4137,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z1832,(R u121 Z2529 121)⟩,⟨⟨Z873,Z3574,Z873,Z873⟩,Z1423,Z2005,Z2682⟩⟩,⟨⟨⟨Z391,(R u57 Z2928 57),Z391,Z391⟩,⟨Z1041,Z3880,Z1041,Z1041⟩,Z1555,Z2301⟩,⟨⟨Z580,(R Z3236 u59 59),Z580,Z580⟩,⟨(R (R Z1215 u72 72) u120 120),Z4076,(R (R Z1215 u72 72) u120 120),(R (R Z1215 u72 72) u120 120)⟩,(R u65 Z1681 65),Z2410⟩,⟨⟨Z749,Z3380,Z749,Z749⟩,⟨Z1369,Z4153,Z1369,Z1369⟩,(R Z1874 u5 5),Z2579⟩,⟨⟨Z902,Z3619,Z902,Z902⟩,Z1460,(R u57 (R u43 Z2078 43) 57),Z2722⟩⟩,⟨⟨⟨Z440,Z3052,Z440,Z440⟩,⟨(R u6 Z1074 6),Z4025,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1578,(R Z2328 u125 125)⟩,⟨⟨(R Z627 u69 69),Z3264,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u121 Z1257 121),Z4094,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1724,Z2463⟩,⟨⟨(R Z787 u72 72),Z3467,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1385,(R u6 Z1914 6),(R Z2620 u59 59)⟩,⟨⟨Z937,Z3739,Z937,Z937⟩,Z1488,Z2148,(R Z2751 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z2802 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z978,Z3816,Z978,Z978⟩,Z1518,(R u44 (R u43 Z2224 43) 44)⟩,⟨⟨(R u43 Z484 43),(R u57 Z3122 57),(R u43 Z484 43),(R u43 Z484 43)⟩,⟨(R u7 Z1124 7),Z4046,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1619,Z2362⟩,⟨⟨(R u70 Z676 70),Z3309,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1307,Z4116,Z1307,Z1307⟩,Z1778,(R u57 Z2497 57)⟩,⟨⟨Z840,Z3545,Z840,Z840⟩,Z1411,(R u7 Z1977 7),Z2651⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2847,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1002,Z3861,Z1002,Z1002⟩,Z1539,(R u44 Z2240 44)⟩,⟨⟨Z558,Z3204,Z558,Z558⟩,⟨Z1163,Z4063,Z1163,Z1163⟩,Z1638,Z2382⟩,⟨⟨(R u71 Z717 71),Z3333,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R Z1348 u59 59),Z4141,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z1841,Z2541⟩,⟨⟨Z880,Z3589,Z880,Z880⟩,Z1427,Z2048,Z2689⟩⟩,⟨⟨⟨(R u65 Z403 65),(R u121 Z2938 121),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R Z1051 u69 69),Z3884,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1563,Z2306⟩,⟨⟨(R Z601 u5 5),Z3245,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u57 Z1225 57),Z4081,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1687,Z2418⟩,⟨⟨(R Z760 u8 8),Z3386,(R Z760 u8 8),(R Z760 u8 8)⟩,⟨Z1373,Z4157,Z1373,Z1373⟩,Z1883,(R Z2588 u122 122)⟩,⟨⟨Z913,Z3641,Z913,Z913⟩,Z1468,(R u121 Z2096 121),Z2726⟩⟩,⟨⟨⟨Z453,Z3085,Z453,Z453⟩,⟨(R u70 Z1089 70),Z4029,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1583,Z2333⟩,⟨⟨(R u6 Z635 6),Z3270,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1263,(R (R Z4098 u56 56) u120 120),Z1263,Z1263⟩,Z1731,Z2470⟩,⟨⟨Z792,Z3488,Z792,Z792⟩,Z1389,(R u70 Z1935 70),Z2626⟩,⟨⟨(R Z947 u67 67),Z3763,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1493,(R (R Z2164 u108 108) u122 122),Z2759⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z2817,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z986,Z3825,Z986,Z986⟩,Z1523,(R u44 (R u43 Z2228 43) 44)⟩,⟨⟨Z501,Z3167,Z501,Z501⟩,⟨(R u7 Z1130 7),Z4050,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1623,Z2367⟩,⟨⟨Z686,(R Z3315 u120 120),Z686,Z686⟩,⟨(R Z1318 u122 122),Z4120,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R (R Z1797 u67 67) u107 107),(R u57 Z2505 57)⟩,⟨⟨Z854,Z3550,Z854,Z854⟩,Z1415,(R u71 Z1993 71),Z2661⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z2854 u120 120),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1022,Z3868,Z1022,Z1022⟩,Z1544,Z2276⟩,⟨⟨Z567,(R (R Z3209 u122 122) u125 125),Z567,Z567⟩,⟨(R (R Z1187 u8 8) u56 56),Z4068,(R (R Z1187 u8 8) u56 56),(R (R Z1187 u8 8) u56 56)⟩,(R u1 Z1650 1),Z2390⟩,⟨⟨(R u71 Z726 71),Z3351,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1354,Z4145,Z1354,Z1354⟩,(R Z1849 u108 108),(R Z2563 u58 58)⟩,⟨⟨Z889,Z3598,Z889,Z889⟩,Z1451,(R (R Z2062 u72 72) u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨⟨(R u65 Z411 65),(R (R (R u121 Z2945 121) u122 122) u125 125),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R Z1056 u69 69),Z4016,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1567,Z2313⟩,⟨⟨Z610,Z3255,Z610,Z610⟩,⟨(R u57 Z1232 57),Z4085,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1701,(R Z2430 u107 107)⟩,⟨⟨Z771,Z3412,Z771,Z771⟩,⟨Z1377,Z4161,Z1377,Z1377⟩,Z1890,(R Z2593 u122 122)⟩,⟨⟨(R Z924 u3 3),Z3710,(R Z924 u3 3),(R Z924 u3 3)⟩,(R Z1478 u125 125),(R u121 Z2109 121),Z2736⟩⟩,⟨⟨⟨Z460,(R Z3100 u122 122),Z460,Z460⟩,⟨(R u70 Z1097 70),Z4033,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1587,Z2341⟩,⟨⟨(R u6 Z647 6),Z3277,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1274,Z4102,Z1274,Z1274⟩,(R Z1742 u66 66),Z2477⟩,⟨⟨(R u1 Z804 1),Z3500,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1393,(R u70 Z1944 70),Z2633⟩,⟨⟨Z951,Z3780,Z951,Z951⟩,Z1499,(R Z2168 u122 122),Z2770⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z2823,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z992,Z3837,Z992,Z992⟩,Z1529,(R u44 (R u43 Z2232 43) 44)⟩,⟨⟨(R (R Z524 u67 67) u107 107),(R Z3180 u58 58),(R (R Z524 u67 67) u107 107),(R (R Z524 u67 67) u107 107)⟩,⟨(R u71 Z1146 71),Z4055,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1628,Z2372⟩,⟨⟨(R u7 Z697 7),Z3319,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1322,Z4133,Z1322,Z1322⟩,Z1826,(R u121 Z2522 121)⟩,⟨⟨Z863,Z3566,Z863,Z863⟩,Z1419,(R u71 Z2000 71),Z2675⟩⟩,⟨⟨⟨(R u1 Z377 1),(R u57 Z2923 57),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1034,Z3876,Z1034,Z1034⟩,Z1549,Z2289⟩,⟨⟨(R Z576 u108 108),Z3231,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨Z1200,Z4072,Z1200,Z1200⟩,(R u65 Z1673 65),Z2396⟩,⟨⟨(R u71 Z732 71),Z3373,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1360,(R (R Z4149 u56 56) u120 120),Z1360,Z1360⟩,Z1854,Z2568⟩,⟨⟨(R Z896 u66 66),Z3613,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1455,(R u57 Z2070 57),Z2704⟩⟩,⟨⟨⟨Z424,(R u121 Z3036 121),Z424,Z424⟩,⟨(R u6 Z1067 6),Z4020,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1572,(R Z2323 u125 125)⟩,⟨⟨Z618,(R Z3259 u125 125),Z618,Z618⟩,⟨(R u121 Z1249 121),Z4089,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R Z1716 u2 2),Z2435⟩,⟨⟨Z778,Z3441,Z778,Z778⟩,⟨Z1381,Z4165,Z1381,Z1381⟩,(R Z1901 u69 69),(R Z2615 u59 59)⟩,⟨⟨Z929,Z3722,Z929,Z929⟩,Z1482,Z2124,Z2745⟩⟩,⟨⟨⟨(R Z469 u66 66),(R (R Z3104 u108 108) u122 122),(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u70 Z1103 70),Z4037,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1609,Z2348⟩,⟨⟨(R u6 Z653 6),Z3293,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1293 u58 58),Z4107,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1746,(R Z2484 u108 108)⟩,⟨⟨(R u65 Z824 65),Z3509,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1403,(R u70 Z1950 70),Z2642⟩,⟨⟨Z964,Z3787,Z964,Z964⟩,Z1509,(R u44 (R u43 Z2174 43) 44),Z2785⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2797,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z975,Z3803,Z975,Z975⟩,Z1514,(R u43 Z2183 43)⟩,⟨⟨Z477,(R u57 Z3116 57),Z477,Z477⟩,⟨(R u7 Z1118 7),Z4043,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1616,Z2359⟩,⟨⟨(R u70 Z670 70),Z3302,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1301,Z4112,Z1301,Z1301⟩,(R Z1769 u3 3),(R u57 Z2490 57)⟩,⟨⟨(R u65 Z834 65),Z3521,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1408,(R u7 Z1971 7),Z2647⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2844,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z999,Z3858,Z999,Z999⟩,Z1534,(R u44 Z2237 44)⟩,⟨⟨Z554,Z3198,Z554,Z554⟩,⟨(R u71 Z1155 71),Z4060,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1635,Z2379⟩,⟨⟨(R u7 Z706 7),Z3327,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R Z1345 u59 59),Z4138,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z1835,(R u121 Z2531 121)⟩,⟨⟨Z875,Z3575,Z875,Z875⟩,Z1424,Z2038,Z2683⟩⟩,⟨⟨⟨(R u65 Z396 65),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1043,Z3881,Z1043,Z1043⟩,Z1558,Z2302⟩,⟨⟨Z590,(R Z3237 u59 59),Z590,Z590⟩,⟨Z1216,Z4077,Z1216,Z1216⟩,(R u65 Z1682 65),Z2411⟩,⟨⟨Z751,Z3382,Z751,Z751⟩,⟨Z1370,(R (R Z4154 u56 56) u120 120),Z1370,Z1370⟩,Z1879,Z2580⟩,⟨⟨Z903,Z3620,Z903,Z903⟩,Z1462,(R u57 (R u43 Z2080 43) 57),Z2723⟩⟩,⟨⟨⟨(R Z443 u2 2),(R u44 Z3072 44),(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u6 Z1076 6),Z4026,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1579,Z2329⟩,⟨⟨(R Z628 u69 69),Z3265,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u121 Z1258 121),Z4095,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1725,Z2464⟩,⟨⟨(R Z789 u72 72),Z3469,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1386,(R u6 Z1923 6),Z2621⟩,⟨⟨Z939,Z3746,Z939,Z939⟩,Z1490,Z2150,(R Z2752 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z2803 u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z981,Z3817,Z981,Z981⟩,Z1519,(R u44 (R u43 Z2225 43) 44)⟩,⟨⟨(R u43 Z490 43),(R u57 Z3123 57),(R u43 Z490 43),(R u43 Z490 43)⟩,⟨(R u7 Z1126 7),Z4047,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1620,Z2363⟩,⟨⟨(R u70 Z677 70),(R Z3311 u120 120),(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1309,Z4117,Z1309,Z1309⟩,Z1784,(R u57 Z2499 57)⟩,⟨⟨Z845,Z3546,Z845,Z845⟩,Z1412,(R u7 Z1978 7),Z2655⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z2849,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1003,Z3862,Z1003,Z1003⟩,Z1540,(R u44 Z2241 44)⟩,⟨⟨Z559,(R (R Z3205 u122 122) u125 125),Z559,Z559⟩,⟨Z1168,Z4064,Z1168,Z1168⟩,Z1639,(R u43 Z2383 43)⟩,⟨⟨(R u71 Z720 71),Z3335,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1349,Z4142,Z1349,Z1349⟩,Z1844,Z2542⟩,⟨⟨Z882,Z3591,Z882,Z882⟩,Z1428,(R Z2059 u72 72),Z2693⟩⟩,⟨⟨⟨(R u65 Z405 65),(R u121 Z2942 121),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1053 u69 69),Z3885,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1564,Z2307⟩,⟨⟨(R Z602 u5 5),Z3246,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u57 Z1226 57),Z4082,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1693,Z2422⟩,⟨⟨(R Z761 u8 8),Z3388,(R Z761 u8 8),(R Z761 u8 8)⟩,⟨Z1374,(R (R Z4158 u56 56) u120 120),Z1374,Z1374⟩,Z1884,(R Z2589 u122 122)⟩,⟨⟨Z916,Z3645,Z916,Z916⟩,Z1471,(R u121 Z2098 121),Z2729⟩⟩,⟨⟨⟨Z454,Z3087,Z454,Z454⟩,⟨(R u70 Z1091 70),Z4030,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1584,Z2335⟩,⟨⟨(R u6 Z638 6),Z3271,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1269,Z4099,Z1269,Z1269⟩,Z1733,Z2471⟩,⟨⟨(R u1 Z795 1),Z3491,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1390,(R u70 Z1938 70),Z2627⟩,⟨⟨(R Z948 u67 67),Z3775,(R Z948 u67 67),(R Z948 u67 67)⟩,Z1494,(R Z2165 u108 108),Z2760⟩⟩⟩,⟨⟨⟨⟨Z187,Z2819,Z187,Z187⟩,⟨Z987,Z3830,Z987,Z987⟩,Z1525,(R u44 (R u43 Z2229 43) 44)⟩,⟨⟨Z503,Z3173,Z503,Z503⟩,⟨(R u71 Z1139 71),Z4051,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1625,Z2368⟩,⟨⟨(R u7 Z688 7),(R Z3316 u120 120),(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1319 u122 122),Z4121,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R (R Z1798 u67 67) u107 107),(R u57 Z2506 57)⟩,⟨⟨Z856,Z3559,Z856,Z856⟩,Z1416,(R u71 Z1994 71),Z2662⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R Z2855 u120 120),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R Z1025 u5 5),Z3873,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1545,Z2280⟩,⟨⟨Z570,(R Z3210 u122 122),Z570,Z570⟩,⟨Z1190,Z4069,Z1190,Z1190⟩,(R u1 Z1653 1),Z2392⟩,⟨⟨(R u71 Z727 71),Z3352,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1355,Z4146,Z1355,Z1355⟩,(R Z1850 u108 108),(R Z2565 u58 58)⟩,⟨⟨(R Z892 u66 66),Z3603,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1452,(R (R Z2063 u72 72) u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨⟨(R u65 Z412 65),(R u121 Z3026 121),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1057,Z4017,Z1057,Z1057⟩,Z1569,Z2315⟩,⟨⟨Z612,Z3256,Z612,Z612⟩,⟨(R u57 Z1235 57),(R (R Z4086 u56 56) u120 120),(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1707,(R Z2431 u107 107)⟩,⟨⟨Z772,Z3415,Z772,Z772⟩,⟨Z1378,(R (R Z4162 u56 56) u120 120),Z1378,Z1378⟩,Z1892,Z2594⟩,⟨⟨Z925,Z3716,Z925,Z925⟩,(R Z1479 u125 125),(R Z2112 u107 107),Z2738⟩⟩,⟨⟨⟨Z463,(R (R Z3101 u108 108) u122 122),Z463,Z463⟩,⟨(R u70 Z1099 70),Z4034,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1589,Z2343⟩,⟨⟨(R u6 Z648 6),Z3280,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1275,Z4104,Z1275,Z1275⟩,(R Z1743 u66 66),Z2481⟩,⟨⟨(R u1 Z806 1),Z3501,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1394,(R u70 Z1946 70),Z2638⟩,⟨⟨Z952,Z3783,Z952,Z952⟩,Z1500,(R (R Z2169 u108 108) u122 122),Z2771⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z2824,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z993,Z3839,Z993,Z993⟩,Z1530,(R u44 (R u43 Z2233 43) 44)⟩,⟨⟨(R (R Z525 u67 67) u107 107),(R Z3181 u58 58),(R (R Z525 u67 67) u107 107),(R (R Z525 u67 67) u107 107)⟩,⟨(R u71 Z1148 71),Z4056,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1629,Z2374⟩,⟨⟨(R u7 Z700 7),Z3320,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1334,Z4134,Z1334,Z1334⟩,Z1828,(R u121 Z2523 121)⟩,⟨⟨(R Z866 u2 2),Z3568,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1420,(R u71 Z2002 71),Z2676⟩⟩,⟨⟨⟨(R u1 Z379 1),(R u57 Z2925 57),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1035,Z3877,Z1035,Z1035⟩,Z1550,Z2297⟩,⟨⟨(R Z577 u108 108),(R Z3232 u59 59),(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R (R Z1212 u72 72) u120 120),(R (R Z4073 u56 56) u120 120),(R (R Z1212 u72 72) u120 120),(R (R Z1212 u72 72) u120 120)⟩,(R u65 Z1675 65),Z2398⟩,⟨⟨Z735,Z3375,Z735,Z735⟩,⟨Z1365,Z4150,Z1365,Z1365⟩,Z1860,Z2570⟩,⟨⟨(R Z897 u66 66),Z3614,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1456,(R u57 Z2072 57),Z2707⟩⟩,⟨⟨⟨Z431,(R u121 Z3038 121),Z431,Z431⟩,⟨(R u6 Z1069 6),Z4021,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1573,(R Z2325 u125 125)⟩,⟨⟨Z619,(R Z3260 u125 125),Z619,Z619⟩,⟨(R u121 Z1251 121),Z4090,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1720,(R u44 Z2436 44)⟩,⟨⟨Z781,Z3443,Z781,Z781⟩,⟨Z1382,Z4166,Z1382,Z1382⟩,(R Z1904 u69 69),(R Z2616 u59 59)⟩,⟨⟨Z931,Z3733,Z931,Z931⟩,Z1485,Z2126,(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R Z471 u66 66),(R u57 Z3106 57),(R Z471 u66 66),(R Z471 u66 66)⟩,⟨Z1105,Z4039,Z1105,Z1105⟩,Z1610,Z2351⟩,⟨⟨(R u70 Z661 70),Z3294,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1294 u58 58),Z4108,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u43 Z1754 43),Z2485⟩,⟨⟨(R u65 Z826 65),Z3512,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1404,(R u70 Z1951 70),Z2643⟩,⟨⟨Z966,Z3789,Z966,Z966⟩,Z1510,(R u44 (R u43 Z2175 43) 44),Z2786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R Z2800 u120 120),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z976,Z3806,Z976,Z976⟩,Z1516,(R u43 Z2185 43)⟩,⟨⟨(R u43 Z478 43),(R u57 Z3117 57),(R u43 Z478 43),(R u43 Z478 43)⟩,⟨(R u7 Z1120 7),(R (R Z4044 u56 56) u120 120),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1617,Z2360⟩,⟨⟨(R u70 Z673 70),Z3303,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1303,Z4114,Z1303,Z1303⟩,Z1773,(R u57 Z2493 57)⟩,⟨⟨(R u65 Z835 65),Z3522,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1409,(R u7 Z1974 7),Z2649⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2845,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1000,Z3859,Z1000,Z1000⟩,Z1535,(R u44 Z2238 44)⟩,⟨⟨Z555,Z3199,Z555,Z555⟩,⟨(R u71 Z1156 71),Z4061,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1636,Z2380⟩,⟨⟨Z709,Z3328,Z709,Z709⟩,⟨(R Z1346 u59 59),Z4139,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z1837,(R u121 Z2532 121)⟩,⟨⟨Z876,Z3577,Z876,Z876⟩,Z1425,Z2039,Z2687⟩⟩,⟨⟨⟨(R u65 Z399 65),(R u121 Z2936 121),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1045,Z3882,Z1045,Z1045⟩,Z1561,Z2303⟩,⟨⟨Z593,Z3242,Z593,Z593⟩,⟨(R u57 Z1220 57),Z4078,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u65 Z1684 65),Z2412⟩,⟨⟨Z755,Z3384,Z755,Z755⟩,⟨Z1371,Z4155,Z1371,Z1371⟩,Z1880,Z2583⟩,⟨⟨Z905,Z3633,Z905,Z905⟩,Z1465,(R u57 Z2081 57),Z2724⟩⟩,⟨⟨⟨Z450,(R (R Z3074 u58 58) u59 59),Z450,Z450⟩,⟨(R u6 Z1077 6),Z4027,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1581,Z2330⟩,⟨⟨(R Z631 u69 69),Z3267,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R u121 Z1260 121),Z4096,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1727,Z2465⟩,⟨⟨(R Z790 u72 72),Z3470,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1387,(R u6 Z1924 6),Z2624⟩,⟨⟨Z942,Z3756,Z942,Z942⟩,Z1491,Z2152,Z2753⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z2805 u120 120),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z984,Z3823,Z984,Z984⟩,Z1520,(R u44 (R u43 Z2226 43) 44)⟩,⟨⟨(R u43 Z493 43),(R u57 Z3124 57),(R u43 Z493 43),(R u43 Z493 43)⟩,⟨(R u7 Z1127 7),Z4048,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1621,Z2365⟩,⟨⟨(R u70 Z679 70),(R Z3312 u120 120),(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1312,Z4118,Z1312,Z1312⟩,(R (R Z1794 u67 67) u107 107),(R u57 Z2502 57)⟩,⟨⟨Z847,Z3547,Z847,Z847⟩,Z1413,(R u71 Z1988 71),Z2656⟩⟩,⟨⟨⟨(R u71 Z311 71),Z2850,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1004,Z3864,Z1004,Z1004⟩,Z1541,(R u44 Z2242 44)⟩,⟨⟨Z564,(R (R Z3206 u122 122) u125 125),Z564,Z564⟩,⟨Z1174,Z4065,Z1174,Z1174⟩,Z1640,Z2385⟩,⟨⟨(R u71 Z721 71),Z3339,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1350,(R (R Z4143 u56 56) u120 120),Z1350,Z1350⟩,(R Z1846 u108 108),Z2548⟩,⟨⟨Z884,Z3593,Z884,Z884⟩,Z1439,(R (R Z2060 u72 72) u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨⟨(R u65 Z408 65),(R u121 Z2943 121),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R Z1054 u69 69),Z3886,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1565,Z2309⟩,⟨⟨Z607,Z3247,Z607,Z607⟩,⟨(R u57 Z1229 57),Z4083,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1696,Z2424⟩,⟨⟨Z768,Z3390,Z768,Z768⟩,⟨Z1375,Z4159,Z1375,Z1375⟩,Z1886,(R Z2591 u122 122)⟩,⟨⟨(R Z919 u3 3),Z3661,(R Z919 u3 3),(R Z919 u3 3)⟩,(R Z1476 u125 125),(R u121 Z2100 121),Z2730⟩⟩,⟨⟨⟨Z457,Z3096,Z457,Z457⟩,⟨(R u70 Z1093 70),Z4031,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1585,Z2337⟩,⟨⟨(R u6 Z642 6),Z3274,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1270,Z4100,Z1270,Z1270⟩,Z1736,Z2475⟩,⟨⟨(R u1 Z798 1),Z3495,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1391,(R u70 Z1940 70),Z2629⟩,⟨⟨(R Z949 u67 67),Z3776,(R Z949 u67 67),(R Z949 u67 67)⟩,Z1496,(R (R Z2166 u108 108) u122 122),Z2761⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z2820,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z990,Z3833,Z990,Z990⟩,Z1526,(R u44 (R u43 Z2230 43) 44)⟩,⟨⟨Z506,Z3178,Z506,Z506⟩,⟨(R u71 Z1142 71),Z4052,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1626,Z2369⟩,⟨⟨(R u7 Z694 7),Z3317,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R Z1320 u122 122),Z4122,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1799,(R u121 Z2516 121)⟩,⟨⟨Z858,Z3563,Z858,Z858⟩,Z1417,(R u71 Z1997 71),Z2663⟩⟩,⟨⟨⟨(R u1 Z370 1),(R Z2856 u120 120),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1027 u5 5),Z3874,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1546,Z2283⟩,⟨⟨Z574,Z3211,Z574,Z574⟩,⟨Z1191,Z4070,Z1191,Z1191⟩,(R u1 Z1659 1),(R u43 Z2393 43)⟩,⟨⟨(R u71 Z729 71),Z3353,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1357,Z4147,Z1357,Z1357⟩,(R Z1851 u108 108),(R Z2566 u58 58)⟩,⟨⟨(R Z894 u66 66),Z3609,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1453,Z2064,(R Z2699 u120 120)⟩⟩,⟨⟨⟨Z417,(R u121 Z3027 121),Z417,Z417⟩,⟨(R u6 Z1060 6),Z4018,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1570,Z2317⟩,⟨⟨Z613,Z3257,Z613,Z613⟩,⟨Z1237,Z4087,Z1237,Z1237⟩,Z1710,(R Z2433 u107 107)⟩,⟨⟨Z775,Z3417,Z775,Z775⟩,⟨Z1379,(R (R Z4163 u56 56) u120 120),Z1379,Z1379⟩,Z1895,Z2607⟩,⟨⟨Z926,Z3718,Z926,Z926⟩,(R Z1480 u125 125),Z2117,Z2739⟩⟩,⟨⟨⟨Z466,(R (R Z3102 u108 108) u122 122),Z466,Z466⟩,⟨(R u70 Z1100 70),Z4035,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1596,Z2345⟩,⟨⟨(R u6 Z650 6),Z3283,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1291 u58 58),Z4105,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R Z1744 u66 66),(R Z2482 u108 108)⟩,⟨⟨(R u1 Z811 1),Z3505,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1395,(R u70 Z1947 70),Z2640⟩,⟨⟨Z953,Z3784,Z953,Z953⟩,Z1505,(R u44 (R u43 Z2171 43) 44),(R Z2776 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),(R Z2829 u56 56),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z995,Z3840,Z995,Z995⟩,Z1531,(R u44 Z2234 44)⟩,⟨⟨(R (R Z526 u67 67) u107 107),Z3182,(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,⟨(R u71 Z1150 71),Z4057,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1631,Z2376⟩,⟨⟨(R u7 Z701 7),Z3321,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1336,Z4135,Z1336,Z1336⟩,Z1829,(R u121 Z2525 121)⟩,⟨⟨(R Z868 u2 2),Z3570,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1421,(R u71 Z2003 71),Z2677⟩⟩,⟨⟨⟨(R u1 Z385 1),(R u57 Z2926 57),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1037,Z3878,Z1037,Z1037⟩,Z1552,Z2299⟩,⟨⟨(R Z578 u108 108),(R Z3233 u59 59),(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R (R Z1213 u72 72) u120 120),Z4074,(R (R Z1213 u72 72) u120 120),(R (R Z1213 u72 72) u120 120)⟩,(R u65 Z1676 65),(R u43 Z2399 43)⟩,⟨⟨Z739,Z3376,Z739,Z739⟩,⟨Z1367,Z4151,Z1367,Z1367⟩,Z1864,Z2571⟩,⟨⟨Z898,Z3615,Z898,Z898⟩,Z1457,(R u57 Z2074 57),Z2712⟩⟩,⟨⟨⟨Z433,(R u121 Z3040 121),Z433,Z433⟩,⟨(R u6 Z1071 6),Z4023,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1575,(R Z2326 u125 125)⟩,⟨⟨Z622,(R Z3261 u125 125),Z622,Z622⟩,⟨(R u121 Z1252 121),Z4091,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1721,(R u44 Z2442 44)⟩,⟨⟨Z784,Z3445,Z784,Z784⟩,⟨Z1383,Z4167,Z1383,Z1383⟩,Z1905,(R Z2618 u59 59)⟩,⟨⟨Z933,Z3735,Z933,Z933⟩,Z1486,(R u44 Z2132 44),(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R Z472 u66 66),(R u57 Z3110 57),(R Z472 u66 66),(R Z472 u66 66)⟩,⟨Z1110,Z4040,Z1110,Z1110⟩,Z1612,Z2356⟩,⟨⟨(R u70 Z664 70),Z3296,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1295 u58 58),(R (R Z4109 u56 56) u120 120),(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1758,(R Z2486 u108 108)⟩,⟨⟨(R u65 Z828 65),Z3515,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1405,Z1952,Z2644⟩,⟨⟨Z972,Z3791,Z972,Z972⟩,Z1511,(R u44 (R u43 Z2177 43) 44),Z2787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R Z2801 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z977,Z3811,Z977,Z977⟩,Z1517,(R (R u43 Z2196 43) u59 59)⟩,⟨⟨Z480,(R u57 Z3118 57),Z480,Z480⟩,⟨(R u7 Z1122 7),Z4045,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1618,Z2361⟩,⟨⟨(R u70 Z674 70),Z3306,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1306,Z4115,Z1306,Z1306⟩,Z1775,(R u57 Z2496 57)⟩,⟨⟨(R u65 Z837 65),Z3524,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1410,(R u7 Z1976 7),Z2650⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z2846,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1001,Z3860,Z1001,Z1001⟩,Z1538,(R u44 Z2239 44)⟩,⟨⟨Z556,Z3200,Z556,Z556⟩,⟨Z1158,Z4062,Z1158,Z1158⟩,Z1637,Z2381⟩,⟨⟨(R u71 Z714 71),Z3331,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R Z1347 u59 59),Z4140,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z1838,Z2537⟩,⟨⟨Z878,Z3579,Z878,Z878⟩,Z1426,Z2042,Z2688⟩⟩,⟨⟨⟨(R u65 Z402 65),(R u121 Z2937 121),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1048,Z3883,Z1048,Z1048⟩,Z1562,Z2304⟩,⟨⟨Z599,Z3244,Z599,Z599⟩,⟨(R u57 Z1223 57),Z4079,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u65 Z1685 65),Z2416⟩,⟨⟨Z758,Z3385,Z758,Z758⟩,⟨Z1372,Z4156,Z1372,Z1372⟩,Z1881,Z2586⟩,⟨⟨Z907,Z3635,Z907,Z907⟩,Z1466,(R u57 Z2083 57),Z2725⟩⟩,⟨⟨⟨Z451,Z3083,Z451,Z451⟩,⟨(R u70 Z1086 70),(R (R Z4028 u56 56) u120 120),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1582,Z2332⟩,⟨⟨Z633,Z3268,Z633,Z633⟩,⟨(R u121 Z1261 121),Z4097,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1730,Z2469⟩,⟨⟨(R Z791 u72 72),Z3472,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1388,(R u6 Z1925 6),Z2625⟩,⟨⟨(R Z945 u67 67),Z3762,(R Z945 u67 67),(R Z945 u67 67)⟩,Z1492,Z2161,Z2758⟩⟩⟩,⟨⟨⟨⟨Z161,Z2806,Z161,Z161⟩,⟨Z985,Z3824,Z985,Z985⟩,Z1522,(R u44 (R u43 Z2227 43) 44)⟩,⟨⟨(R Z495 u3 3),Z3158,(R Z495 u3 3),(R Z495 u3 3)⟩,⟨(R u7 Z1129 7),Z4049,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1622,Z2366⟩,⟨⟨Z682,(R Z3314 u120 120),Z682,Z682⟩,⟨(R Z1317 u122 122),(R (R Z4119 u56 56) u120 120),(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R (R Z1796 u67 67) u107 107),(R u57 Z2503 57)⟩,⟨⟨Z849,Z3548,Z849,Z849⟩,Z1414,(R u71 Z1991 71),Z2657⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z2853 u120 120),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1013,Z3866,Z1013,Z1013⟩,Z1543,(R u44 Z2243 44)⟩,⟨⟨Z565,(R (R Z3207 u122 122) u125 125),Z565,Z565⟩,⟨(R (R Z1186 u8 8) u56 56),Z4066,(R (R Z1186 u8 8) u56 56),(R (R Z1186 u8 8) u56 56)⟩,(R u1 Z1647 1),(R u43 Z2388 43)⟩,⟨⟨(R u71 Z723 71),Z3341,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1353,Z4144,Z1353,Z1353⟩,(R Z1847 u108 108),(R Z2562 u58 58)⟩,⟨⟨Z886,Z3596,Z886,Z886⟩,Z1450,(R (R Z2061 u72 72) u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨⟨(R u65 Z409 65),(R u121 Z2944 121),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R Z1055 u69 69),Z4015,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1566,Z2311⟩,⟨⟨Z609,Z3254,Z609,Z609⟩,⟨(R u57 Z1231 57),Z4084,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1699,(R Z2429 u107 107)⟩,⟨⟨Z769,Z3408,Z769,Z769⟩,⟨Z1376,Z4160,Z1376,Z1376⟩,Z1889,(R Z2592 u122 122)⟩,⟨⟨(R Z921 u3 3),Z3708,(R Z921 u3 3),(R Z921 u3 3)⟩,(R Z1477 u125 125),(R u121 Z2107 121),Z2732⟩⟩,⟨⟨⟨Z459,(R (R Z3099 u108 108) u122 122),Z459,Z459⟩,⟨(R u70 Z1095 70),Z4032,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1586,Z2339⟩,⟨⟨(R u6 Z644 6),Z3276,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1271,Z4101,Z1271,Z1271⟩,(R Z1741 u66 66),Z2476⟩,⟨⟨(R u1 Z802 1),Z3498,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1392,(R u70 Z1941 70),Z2630⟩,⟨⟨(R Z950 u67 67),Z3778,(R Z950 u67 67),(R Z950 u67 67)⟩,Z1497,(R (R Z2167 u108 108) u122 122),Z2762⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z2821,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z991,Z3835,Z991,Z991⟩,Z1528,(R u44 (R u43 Z2231 43) 44)⟩,⟨⟨(R (R Z522 u67 67) u107 107),(R Z3179 u58 58),(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,⟨(R u71 Z1144 71),Z4054,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1627,Z2371⟩,⟨⟨(R u7 Z695 7),Z3318,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R Z1321 u122 122),Z4132,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1803,(R u121 Z2519 121)⟩,⟨⟨Z860,Z3564,Z860,Z860⟩,Z1418,(R u71 Z1999 71),Z2667⟩⟩,⟨⟨⟨(R u1 Z373 1),(R Z2857 u120 120),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1032,Z3875,Z1032,Z1032⟩,Z1547,Z2285⟩,⟨⟨(R Z575 u108 108),Z3220,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨Z1194,Z4071,Z1194,Z1194⟩,(R u65 Z1670 65),(R u43 Z2394 43)⟩,⟨⟨(R u71 Z730 71),Z3372,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1359,Z4148,Z1359,Z1359⟩,Z1852,(R Z2567 u58 58)⟩,⟨⟨(R Z895 u66 66),Z3610,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1454,(R u57 (R u43 Z2067 43) 57),Z2700⟩⟩,⟨⟨⟨Z421,(R u121 Z3029 121),Z421,Z421⟩,⟨(R u6 Z1063 6),Z4019,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1571,Z2320⟩,⟨⟨Z616,(R Z3258 u125 125),Z616,Z616⟩,⟨(R u121 Z1246 121),Z4088,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R Z1715 u2 2),(R Z2434 u107 107)⟩,⟨⟨Z777,Z3427,Z777,Z777⟩,⟨Z1380,(R (R Z4164 u56 56) u120 120),Z1380,Z1380⟩,(R Z1900 u69 69),Z2610⟩,⟨⟨Z928,Z3719,Z928,Z928⟩,Z1481,(R u44 Z2121 44),Z2742⟩⟩,⟨⟨⟨(R Z468 u66 66),(R Z3103 u108 108),(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u70 Z1102 70),Z4036,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1601,Z2346⟩,⟨⟨(R u6 Z651 6),Z3291,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1292 u58 58),Z4106,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R Z1745 u66 66),(R Z2483 u108 108)⟩,⟨⟨(R u65 Z821 65),Z3508,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1402,(R u70 Z1949 70),Z2641⟩,⟨⟨Z958,Z3786,Z958,Z958⟩,Z1508,(R u44 (R u43 Z2172 43) 44),Z2784⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R Z2830 u56 56),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z996,Z3841,Z996,Z996⟩,Z1532,(R u44 Z2235 44)⟩,⟨⟨Z527,(R Z3183 u58 58),Z527,Z527⟩,⟨(R u71 Z1152 71),Z4058,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1632,Z2377⟩,⟨⟨(R u7 Z703 7),Z3323,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1339,(R (R Z4136 u56 56) u120 120),Z1339,Z1339⟩,Z1831,(R u121 Z2528 121)⟩,⟨⟨Z872,Z3572,Z872,Z872⟩,Z1422,(R u71 Z2004 71),Z2681⟩⟩,⟨⟨⟨(R u1 Z386 1),(R u57 Z2927 57),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1039,Z3879,Z1039,Z1039⟩,Z1553,Z2300⟩,⟨⟨(R Z579 u108 108),(R Z3234 u59 59),(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R (R Z1214 u72 72) u120 120),Z4075,(R (R Z1214 u72 72) u120 120),(R (R Z1214 u72 72) u120 120)⟩,(R u65 Z1679 65),(R u43 Z2401 43)⟩,⟨⟨Z745,Z3378,Z745,Z745⟩,⟨Z1368,Z4152,Z1368,Z1368⟩,Z1869,Z2573⟩,⟨⟨Z900,Z3616,Z900,Z900⟩,Z1459,(R u57 (R u43 Z2076 43) 57),Z2721⟩⟩,⟨⟨⟨Z437,(R Z3050 u107 107),Z437,Z437⟩,⟨(R u6 Z1073 6),Z4024,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1576,(R Z2327 u125 125)⟩,⟨⟨Z625,(R Z3263 u125 125),Z625,Z625⟩,⟨(R u121 Z1255 121),Z4093,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1722,Z2459⟩,⟨⟨(R Z786 u72 72),Z3446,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1384,(R u6 Z1912 6),(R Z2619 u59 59)⟩,⟨⟨Z935,Z3737,Z935,Z935⟩,Z1487,(R Z2142 u58 58),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R Z473 u66 66),(R u57 Z3111 57),(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u7 Z1113 7),Z4041,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1613,Z2357⟩,⟨⟨(R u70 Z667 70),Z3297,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1297,Z4110,Z1297,Z1297⟩,(R u43 Z1760 43),(R Z2487 u108 108)⟩,⟨⟨(R u65 Z830 65),Z3517,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1406,Z1958,Z2645⟩,⟨⟨Z973,Z3792,Z973,Z973⟩,Z1512,(R u44 (R u43 Z2179 43) 44),Z2788⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458785 ok2458785)
