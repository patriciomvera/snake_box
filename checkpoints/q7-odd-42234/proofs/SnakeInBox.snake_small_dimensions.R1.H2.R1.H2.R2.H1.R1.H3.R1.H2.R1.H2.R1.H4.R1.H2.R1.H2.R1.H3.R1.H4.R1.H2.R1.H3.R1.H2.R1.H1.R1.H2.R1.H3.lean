import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2477945 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 3408215) (lf 1204357) (lf 1204357)) (node (lf 8855301943827363070096) (lf 139653278580836) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 6375989319) (lf 136904835915977)) (node (node (lf 117108257235091) (lf 12080685108) (lf 117108257235091) (lf 117108257235091)) (lf 9150449853405433495704) (lf 53332287348809) (lf 1144046262788145326)) (node (node (lf 981871590655615122) (lf 16912621692) (lf 981871590655615122) (lf 981871590655615122)) (lf 11806208975238779568160) (lf 139103322218715) (lf 1153058409375531192)) (node (node (lf 810742502202318980) (lf 14362820694) (lf 810742502202318980) (lf 810742502202318980)) (lf 8486466157489704943750) (lf 123710025212065) (lf 3195149))) (node (node (node (lf 1188972293469110281) (lf 3490145) (lf 1188972293469110281) (lf 1188972293469110281)) (lf 170428463505430) (lf 62127843434569) (lf 9150634525732254580904)) (node (node (lf 1252030385236410391) (lf 10201653272) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 103916399665325) (lf 119311441764553) (lf 141303419347177)) (node (node (lf 14832345237) (lf 136349643374616) (lf 14832345237) (lf 14832345237)) (lf 7121298999747529801888) (lf 9298167940976811344028) (lf 210015244632126)) (node (node (lf 10920940896786848227336) (lf 131954281152576) (lf 10920940896786848227336) (lf 10920940896786848227336)) (lf 128107132035269) (lf 1876069) (lf 3473689))) (node (node (node (lf 918828892453732484) (lf 3285391) (lf 918828892453732484) (lf 918828892453732484)) (lf 35737953542185) (lf 8855378520966094717072) (lf 13429788193594314358860)) (node (node (lf 84628054144109948558278664) (lf 17046757502) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 9298010295745849426076) (lf 136904298930329) (lf 991285)) (node (node (lf 10671579287) (lf 138549740404776) (lf 10671579287) (lf 10671579287)) (lf 117111478853827) (lf 69825364451359) (lf 141304359002305)) (node (node (lf 11879686309) (lf 123159530176596) (lf 11879686309) (lf 11879686309)) (lf 120410416439491) (lf 196819964190790) (lf 3375413))) (node (node (node (lf 270353) (lf 3187075) (lf 270353) (lf 270353)) (lf 136902151184567) (lf 1540282755513507910) (lf 7584211023)) (node (node (lf 7969822186296669536392) (lf 14228267092) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 140200686117023) (lf 122060556427466) (lf 1761463)) (node (node (lf 123705863954589) (lf 12483739702) (lf 123705863954589) (lf 123705863954589)) (lf 56630151028807) (lf 140202699612319) (lf 9482770506747171700960)) (node (node (lf 1369129474381381648) (lf 125358956118106) (lf 1369129474381381648) (lf 1369129474381381648)) (lf 15906480331) (lf 62129454227529) (lf 3195205)))) (node (node (node (node (lf 1597587) (lf 3539287) (lf 1597587) (lf 1597587)) (node (lf 101716973625493) (lf 139653412798566) (lf 101716973625493) (lf 101716973625493)) (lf 14027448519) (lf 132506789388489)) (node (node (lf 99516339658901) (lf 13422862408) (lf 99516339658901) (lf 99516339658901)) (lf 104466222637210) (lf 48934106505241) (lf 62129856913489)) (node (node (lf 2214830101) (lf 98966247473176) (lf 2214830101) (lf 2214830101)) (lf 106115691421881) (lf 121510733455517) (lf 141304224653533)) (node (node (lf 100617059377319) (lf 15436562534) (lf 100617059377319) (lf 100617059377319)) (lf 57729796874311) (lf 123710025113761) (lf 3326221))) (node (node (node (lf 6198790635083801870468) (lf 3424613) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 855785096552431766) (lf 62128917192781) (lf 893003)) (node (node (lf 100615985504407) (lf 1523847) (lf 100615985504407) (lf 100615985504407)) (lf 139100906021021) (lf 136904298930391) (lf 141303419314353)) (node (node (lf 2214846491) (lf 100066832859176) (lf 2214846491) (lf 2214846491)) (lf 9445602264933327044768) (lf 1826911) (lf 1720444884026638398)) (node (node (lf 92919941079177) (lf 116561655005256) (lf 92919941079177) (lf 92919941079177)) (lf 7969930299079227113608) (lf 128108474179749) (lf 3244315))) (node (node (node (lf 1302673) (lf 3457393) (lf 1302673) (lf 1302673)) (lf 66524279119913) (lf 1744981) (lf 139104396091597)) (node (node (lf 84628054252200188107194376) (lf 11275477032) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 69823350956087) (lf 9150593986187843240088) (lf 827477)) (node (node (lf 14966579351) (lf 105565196386356) (lf 14966579351) (lf 14966579351)) (lf 125908377182403) (lf 123710025195727) (lf 141304358904001)) (node (node (lf 15906218149) (lf 136353669906516) (lf 15906218149) (lf 15906218149)) (lf 1679437) (lf 1908841) (lf 3506487))) (node (node (node (lf 1319057) (lf 3416479) (lf 1319057) (lf 1319057)) (lf 136902151184565) (lf 1540282755446259734) (lf 8523735143)) (node (node (lf 50029859676187) (lf 14630920282) (lf 50029859676187) (lf 50029859676187)) (lf 140200551866543) (lf 122060489179290) (lf 8121032761)) (node (node (lf 106113677893785) (lf 117659958689846) (lf 106113677893785) (lf 106113677893785)) (lf 1468229558850879559) (lf 9371950412022486253726) (lf 9482770504547611443392)) (node (node (lf 132503030849709) (lf 138553095848026) (lf 132503030849709) (lf 132503030849709)) (lf 14832738501) (lf 57731139051561) (lf 3424585)))) (node (node (node (node (lf 1351813) (lf 3490139) (lf 1351813) (lf 1351813)) (node (lf 101167217803412) (lf 138555109113976) (lf 101167217803412) (lf 101167217803412)) (lf 14966972619) (lf 128108474212521)) (node (node (lf 6641530511650192507012) (lf 15033475168) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1548349) (lf 53332287332377) (lf 13577312605488242360368)) (node (node (lf 10805813403) (lf 109961363914776) (lf 10805813403) (lf 10805813403)) (lf 141300197744825) (lf 139103322218709) (lf 140754468831452)) (node (node (lf 1035923583082487942) (lf 17047175294) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 99135754527523827993837576) (lf 141302345441489) (lf 3260687))) (node (node (node (lf 630801) (lf 3424615) (lf 630801) (lf 630801)) (lf 31339772813337) (lf 114912858317001) (lf 7584194661)) (node (node (lf 7895918115861830975622) (lf 14362402902) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 139101174472877) (lf 123709622493385) (lf 9445818464107210014896)) (node (node (lf 4228112411) (lf 116559507521576) (lf 4228112411) (lf 4228112411)) (lf 13624729795) (lf 53332690034719) (lf 141304358756543)) (node (node (lf 128104984289445) (lf 125357748158536) (lf 128104984289445) (lf 128104984289445)) (lf 8560262142083443753096) (lf 127558718357668) (lf 3211553))) (node (node (node (lf 1433735) (lf 3252619) (lf 1433735) (lf 1433735)) (lf 66524816023577) (lf 121510330671253) (lf 1135039063399366860)) (node (node (lf 119307280507029) (lf 12215001142) (lf 119307280507029) (lf 119307280507029)) (lf 106115691405495) (lf 52233044189259) (lf 2040039)) (node (node (lf 53328528793625) (lf 119858847760436) (lf 53328528793625) (lf 53328528793625)) (lf 125908377247941) (lf 140202833862871) (lf 141304224751809)) (node (node (lf 12819243183) (lf 123159664394326) (lf 12819243183) (lf 12819243183)) (lf 7315497035) (lf 57731273498665) (lf 3350935))) (node (node (node (lf 10403094675) (lf 3408255) (lf 10403094675) (lf 10403094675)) (lf 106115288604825) (lf 14967038151) (lf 140203907735783)) (node (node (lf 102814874558611) (lf 15302008932) (lf 102814874558611) (lf 102814874558611)) (lf 9371810785588751548574) (lf 68725987057755) (lf 17249018041)) (node (node (lf 7084274890716363292816) (lf 126456051843126) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 127007486189767) (lf 53332555735073) (lf 3449251)) (node (node (lf 106114751766697) (lf 131956428636256) (lf 106114751766697) (lf 106114751766697)) (lf 1695823) (lf 66527500509225) (lf 3162443)))) (node (node (node (node (lf 1368199) (lf 3375457) (lf 1368199) (lf 1368199)) (lf 170428463513655) (lf 16040845519) (lf 136904835670185)) (node (node (lf 30238650343447) (lf 16644087928) (lf 30238650343447) (lf 30238650343447)) (lf 106115557187765) (lf 53332287234073) (lf 132507192107185)) (node (node (lf 10805813397) (lf 123155503644696) (lf 10805813397) (lf 10805813397)) (lf 106115557171361) (lf 139103053717709) (lf 1153060608667254972)) (node (node (lf 1333096279248805896) (lf 119859653066816) (lf 1333096279248805896) (lf 1333096279248805896)) (lf 128106595147973) (lf 9445746397716005191840) (lf 3227925))) (node (node (node (lf 1679505) (lf 3391851) (lf 1679505) (lf 1679505)) (lf 66524816023607) (lf 132505178579145) (lf 7315693645)) (node (node (lf 18143619768329) (lf 15436144742) (lf 18143619768329) (lf 18143619768329)) (lf 7084401006900703232156) (lf 119311307448473) (lf 9445818463007429755056)) (node (node (lf 10805829787) (lf 125355600674856) (lf 10805829787) (lf 10805829787)) (lf 55531042054213) (lf 69825498701903) (lf 1153061708313116862)) (node (node (lf 8560081976655523119240) (lf 138551887888456) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1486237360290627659) (lf 1612349146718330950) (lf 3424553))) (node (node (node (lf 1695919) (lf 3449251) (lf 1695919) (lf 1695919)) (lf 101717107974297) (lf 120960574849172) (lf 1135037413527748780)) (node (node (lf 119309428007061) (lf 12886089792) (lf 119309428007061) (lf 119309428007061)) (lf 106115691372719) (lf 122610379350219) (lf 2089175)) (node (node (lf 53330676293657) (lf 131953475846196) (lf 53330676293657) (lf 53330676293657)) (lf 8412670172895966150788) (lf 122610245099727) (lf 141303956250849)) (node (node (lf 16040583343) (lf 136353804124246) (lf 16040583343) (lf 16040583343)) (lf 7315628109) (lf 66527500755017) (lf 3506497))) (node (node (node (lf 29139004497941) (lf 3539327) (lf 29139004497941) (lf 29139004497941)) (lf 7084382990303170461848) (lf 53332287348821) (lf 140203907735727)) (node (node (lf 120407194820755) (lf 16107315312) (lf 120407194820755) (lf 120407194820755)) (lf 1581121) (lf 53332555767837) (lf 141303956185305)) (node (node (lf 99517413531813) (lf 139650191573046) (lf 99517413531813) (lf 99517413531813)) (lf 7896134315035445444742) (lf 12986944728738332016672) (lf 3383707)) (node (node (lf 7084346957107568115856) (lf 126459138850916) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 7449747535) (lf 128108608659625) (lf 3178833))))) (node (node (node (node (node (lf 1597573) (lf 3424599) (lf 1597573) (lf 1597573)) (node (lf 1482805) (lf 131956831289446) (lf 1482805) (lf 1482805)) (lf 7449862223) (lf 136904835915945)) (node (node (lf 99516339626131) (lf 12214902838) (lf 99516339626131) (lf 99516339626131)) (lf 105016045559963) (lf 66526963769431) (lf 1144045712428351662)) (node (node (lf 981886983952629915) (lf 17046683665) (lf 981886983952629915) (lf 981886983952629915)) (lf 11806208975238779502624) (lf 123709890977949) (lf 2072701)) (node (node (lf 1026915284316102788) (lf 14631256154) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 1646665) (lf 123710025179345) (lf 3244301))) (node (node (node (lf 1188989885655154697) (lf 3514795) (lf 1188989885655154697) (lf 1188989885655154697)) (lf 12819308727) (lf 62128917192783) (lf 9150666052579047833768)) (node (node (lf 87421443301523) (lf 11275395112) (lf 87421443301523) (lf 87421443301523)) (lf 103916399665309) (lf 136903762043093) (lf 132507057856721)) (node (node (lf 14832607389) (lf 138548666662936) (lf 14832607389) (lf 14832607389)) (lf 9445602264933595545776) (lf 9298167940976811278492) (lf 210015244501054)) (node (node (lf 10920940896786848227336) (lf 136352327729216) (lf 10920940896786848227336) (lf 10920940896786848227336)) (lf 128107668906181) (lf 1603340847951945796) (lf 3490073))) (node (node (node (lf 253969) (lf 3375473) (lf 253969) (lf 253969)) (lf 35737953542169) (lf 8855446076609906966672) (lf 139104396091621)) (node (node (lf 84628054252200188107210772) (lf 10200743953) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 9298023808193998979228) (lf 136903761928345) (lf 1024101)) (node (node (lf 12819095707) (lf 139649252048936) (lf 12819095707) (lf 12819095707)) (lf 125907571876035) (lf 69825364418639) (lf 141304358969585)) (node (node (lf 12685025453) (lf 125358553464916) (lf 12685025453) (lf 12685025453)) (lf 113263389532354) (lf 15638257863) (lf 3359031))) (node (node (node (lf 401425) (lf 3219847) (lf 401425) (lf 401425)) (lf 136901614297257) (lf 1540282755513507862) (lf 69826572574823)) (node (node (lf 7969822190145161576584) (lf 14362001425) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105015911309487) (lf 999920078253801626) (lf 1144050660230742198)) (node (node (lf 106113677910169) (lf 105565330604086) (lf 106113677910169) (lf 106113677910169)) (lf 56630687899719) (lf 8265145767599913156766) (lf 9482770506747171700928)) (node (node (lf 1369155862660448272) (lf 126458467762266) (lf 1369155862660448272) (lf 1369155862660448272)) (lf 14027432133) (lf 62129454227497) (lf 3162439)))) (node (node (node (node (lf 106662426886276) (lf 3359067) (lf 106662426886276) (lf 106662426886276)) (node (lf 103915996881045) (lf 136355548954736) (lf 103915996881045) (lf 103915996881045)) (lf 14966989007) (lf 132506789388457)) (node (node (lf 117108525703317) (lf 14228168788) (lf 117108525703317) (lf 117108525703317)) (lf 104466222637210) (lf 66526426882073) (lf 62129856716849)) (node (node (lf 4093911069) (lf 100065759117336) (lf 4093911069) (lf 4093911069)) (lf 141300197744829) (lf 139103053766861) (lf 141304224653501)) (node (node (lf 127005338443943) (lf 16107651184) (lf 127005338443943) (lf 127005338443943)) (lf 99135754527527676485877828) (lf 123709890961617) (lf 3162383))) (node (node (node (lf 7379382255801213173892) (lf 3539301) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1515577) (lf 62128917192777) (lf 909387)) (node (node (lf 118208171548823) (lf 12886007872) (lf 118208171548823) (lf 118208171548823)) (lf 106115557138605) (lf 123709622509721) (lf 132506789224625)) (node (node (lf 2214846487) (lf 12483625000) (lf 2214846487) (lf 2214846487)) (lf 9445602263833815416992) (lf 53332690034775) (lf 17249067231)) (node (node (lf 128104447402149) (lf 117661166649416) (lf 128104447402149) (lf 128104447402149)) (lf 8560226109437932765320) (lf 130307497435301) (lf 3522845))) (node (node (node (lf 1433745) (lf 3482023) (lf 1433745) (lf 1433745)) (lf 66524279119897) (lf 121510599237829) (lf 139104396091565)) (node (node (lf 88520954929301) (lf 12080021521) (lf 88520954929301) (lf 88520954929301)) (lf 69823350956063) (lf 9150562459341049888920) (lf 827445)) (node (node (lf 14966841503) (lf 109963242962996) (lf 14966841503) (lf 14966841503)) (lf 117111747322053) (lf 140202833862875) (lf 141304358772929)) (node (node (lf 15906349229) (lf 138552693194836) (lf 15906349229) (lf 15906349229)) (lf 5436448843) (lf 62129454243941) (lf 3522871))) (node (node (node (lf 1450129) (lf 3441021) (lf 1450129) (lf 1450129)) (lf 101716973658265) (lf 14967054551) (lf 7449927759)) (node (node (lf 155033153011739) (lf 15033171985) (lf 155033153011739) (lf 155033153011739)) (lf 140200551866527) (lf 1810525) (lf 1693419987324829752)) (node (node (lf 123705863938201) (lf 119858981978166) (lf 123705863938201) (lf 123705863938201)) (lf 113812943986883) (lf 1843297) (lf 9482761497348356702400)) (node (node (lf 106114751783081) (lf 139652607492186) (lf 106114751783081) (lf 106114751783081)) (lf 15906480325) (lf 66528037642313) (lf 3457353)))) (node (node (node (node (lf 1613957) (lf 3539291) (lf 1613957) (lf 1613957)) (node (lf 103366241058964) (lf 139654620758136) (lf 103366241058964) (lf 103366241058964)) (lf 16040714443) (lf 136905372803273)) (node (node (lf 7822122132367603810436) (lf 15301910628) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 35738221977629) (lf 66526426865737) (lf 13577312604388730732592)) (node (node (lf 10537361557) (lf 116558433779736) (lf 10537361557) (lf 10537361557)) (lf 106115691323553) (lf 123709890928797) (lf 140754468831420)) (node (node (lf 1035927981128999046) (lf 109964048269376) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 99135754527527676485877768) (lf 123709622460577) (lf 3293455))) (node (node (node (lf 147339658625040) (lf 3457383) (lf 147339658625040) (lf 147339658625040)) (lf 66524279136309) (lf 132505178595529) (lf 8389533805)) (node (node (lf 7896026205551489900678) (lf 14630838362) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 139101174472861) (lf 136904298930389) (lf 8892402629997261095088)) (node (node (lf 4228112407) (lf 117659019165736) (lf 4228112407) (lf 4228112407)) (lf 111063963566275) (lf 53332690001999) (lf 17114718431)) (node (node (lf 101716168319113) (lf 126457259802696) (lf 101716168319113) (lf 101716168319113)) (lf 1663051) (lf 129757741613220) (lf 3277089))) (node (node (node (lf 1695879) (lf 3375481) (lf 1695879) (lf 1695879)) (lf 66524279021593) (lf 120960776315076) (lf 1135039063399366828)) (node (node (lf 101715631349909) (lf 1523729) (lf 101715631349909) (lf 101715631349909)) (lf 106115691405487) (lf 1558297154291458122) (lf 2040023)) (node (node (lf 53330676293663) (lf 123157382692916) (lf 53330676293663) (lf 53330676293663)) (lf 7822338331541218279556) (lf 123710025162911) (lf 141304224686305)) (node (node (lf 16040468655) (lf 125358687682646) (lf 16040468655) (lf 16040468655)) (lf 6241787981) (lf 66528037642343) (lf 3375425))) (node (node (node (lf 10403111059) (lf 3441023) (lf 10403111059) (lf 10403111059)) (lf 136902151184553) (lf 14967038103) (lf 132507192058063)) (node (node (lf 120407060603027) (lf 15435874321) (lf 120407060603027) (lf 120407060603027)) (lf 9371810785588751483038) (lf 53332555816989) (lf 16712016089)) (node (node (lf 8264866511433774596240) (lf 131953610063926) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 127008023060679) (lf 12986944728738600517712) (lf 3482023)) (node (node (lf 132503030833321) (lf 136354475212896) (lf 132503030833321) (lf 132503030833321)) (lf 5436465227) (lf 132506789404901) (lf 3293515)))) (node (node (node (node (lf 1630343) (lf 3408225) (lf 1630343) (lf 1630343)) (lf 1396149973103861782) (lf 8781650092566125297862) (lf 9150666052579048063176)) (node (node (lf 47830836387863) (lf 16912523388) (lf 47830836387863) (lf 47830836387863)) (lf 106115557187757) (lf 66526963769369) (lf 132507192074449)) (node (node (lf 12684894365) (lf 125354526933016) (lf 12684894365) (lf 12684894365)) (lf 106115557105825) (lf 139103053717661) (lf 2089087)) (node (node (lf 1333122668064800809) (lf 123158187999296) (lf 1333122668064800809) (lf 1333122668064800809)) (lf 128107132035271) (lf 9445746397716005126304) (lf 3277079))) (node (node (node (lf 1417373) (lf 3441003) (lf 1417373) (lf 1417373)) (lf 31339772715033) (lf 132506252353741) (lf 8389501005)) (node (node (lf 31338296188951) (lf 16107233392) (lf 31338296188951) (lf 31338296188951)) (lf 9298023808194401697964) (lf 136903762026649) (lf 1024121)) (node (node (lf 10805829783) (lf 126455112319016) (lf 10805829783) (lf 10805829783)) (lf 1459212463857270853) (lf 69825498701855) (lf 141304359002361)) (node (node (lf 8560118005452542083208) (lf 139651399532616) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 113813212455107) (lf 196819964199015) (lf 3457321))) (node (node (node (lf 927837191354318982) (lf 3473785) (lf 927837191354318982) (lf 927837191354318982)) (lf 136901614297269) (lf 990910679573102740) (lf 1957999)) (node (node (lf 101715631349897) (lf 13422362641) (lf 101715631349897) (lf 101715631349897)) (lf 106115691372703) (lf 122610379350171) (lf 2089143)) (node (node (lf 87045020344130017658339344) (lf 136351522422836) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 8412670172896167501956) (lf 140202699612375) (lf 141303956250817)) (node (node (lf 1071961176731410598) (lf 138552827412566) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 14027432139) (lf 66527500754985) (lf 3522881))) (node (node (node (lf 1243039680132513813) (lf 1187973) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 9150449853405433594024) (lf 48934106603593) (lf 1144046262788341966)) (node (node (lf 120409073901723) (lf 16643981329) (lf 120409073901723) (lf 120409073901723)) (lf 35738356228129) (lf 105181121517887267174711324) (lf 141303956185273)) (node (node (lf 125905692598437) (lf 12886425664) (lf 125905692598437) (lf 125905692598437)) (lf 8486430125394151096454) (lf 12986944727638820388896) (lf 3178761)) (node (node (lf 8855234388183685070992) (lf 131956697071716) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 5302214727) (lf 136905372803303) (lf 3211601))))) (node (node (node (node (node (lf 1204359) (lf 3473751) (lf 1204359) (lf 1204359)) (node (lf 1387141674337476628) (lf 136354877866086) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 100949364644900102929465414) (lf 128108608430249)) (node (node (lf 117108525670547) (lf 1523845) (lf 117108525670547) (lf 117108525670547)) (lf 104466222637210) (lf 53332287348761) (lf 1974385)) (node (node (lf 1286173) (lf 17046839422) (lf 1286173) (lf 1286173)) (lf 11806208975238511067168) (lf 121510733455565) (lf 8389501021)) (node (node (lf 1026919682362613892) (lf 15033909344) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 44535120453701) (lf 141302345490649) (lf 3260685))) (node (node (node (lf 1188989886728896521) (lf 3375461) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 12416639127) (lf 53331750395977) (lf 9150666052578913616040)) (node (node (lf 100615582834835) (lf 12080701492) (lf 100615582834835) (lf 100615582834835)) (lf 139100906021045) (lf 119311441764505) (lf 141303419347153)) (node (node (lf 8117414157133615939732) (lf 139648178307096) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 9445602264933595545760) (lf 9298154428528259072156) (lf 1720444884026638398)) (node (node (lf 97318121824421) (lf 138551351017536) (lf 97318121824421) (lf 97318121824421)) (lf 119310502109321) (lf 130307766132933) (lf 3522841))) (node (node (node (lf 647185) (lf 3408241) (lf 647185) (lf 647185)) (lf 66524816023605) (lf 8855446076609906933904) (lf 132507057823949)) (node (node (lf 84628054252196339615170568) (lf 10201735192) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 1564735) (lf 9150593986187843240136) (lf 1024085)) (node (node (lf 14966579355) (lf 100067638165556) (lf 14966579355) (lf 14966579355)) (lf 117111747289283) (lf 69825364418591) (lf 141304358969569)) (node (node (lf 15906250925) (lf 126458065109076) (lf 15906250925) (lf 15906250925)) (lf 119860593524939) (lf 131407143297191) (lf 3424567))) (node (node (node (lf 663569) (lf 3375485) (lf 663569) (lf 663569)) (lf 106115288703145) (lf 1540279456911376406) (lf 62129856897103)) (node (node (lf 7969822190145161560200) (lf 14362484822) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 105015911309471) (lf 122060556427418) (lf 2039929)) (node (node (lf 123705863954585) (lf 109963377180726) (lf 123705863954585) (lf 123705863954585)) (lf 56630687948871) (lf 9371954918371161129118) (lf 9482770506747171569856)) (node (node (lf 97318524526761) (lf 131956025983066) (lf 97318524526761) (lf 97318524526761)) (lf 14832771277) (lf 66527500738633) (lf 3227975)))) (node (node (node (node (lf 1122437) (lf 3391835) (lf 1122437) (lf 1122437)) (node (lf 103366442524836) (lf 138554572243056) (lf 103366442524836) (lf 103366442524836)) (lf 16040730831) (lf 136904835899593)) (node (node (lf 117110136316053) (lf 14362386518) (lf 117110136316053) (lf 117110136316053)) (lf 12617998490) (lf 53332287332425) (lf 13577312605488510992464)) (node (node (lf 6241394717) (lf 12483493912) (lf 6241394717) (lf 6241394717)) (lf 106115691389105) (lf 139103053766813) (lf 141304224522429)) (node (node (lf 127005875314855) (lf 16644522104) (lf 127005875314855) (lf 127005875314855)) (lf 99135164195684672269221896) (lf 141302345474265) (lf 3211535))) (node (node (node (lf 7379454313395251101828) (lf 3359079) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 35737953558581) (lf 101553310987325458780586000) (lf 199018987487306)) (node (node (lf 118209782161559) (lf 13422878792) (lf 118209782161559) (lf 118209782161559)) (lf 106115557138589) (lf 136903762043081) (lf 141303419117745)) (node (node (lf 4228128799) (lf 105564391079976) (lf 4228128799) (lf 4228128799)) (lf 13356277955) (lf 53332690034767) (lf 17249067199)) (node (node (lf 101716705222821) (lf 119860189937736) (lf 101716705222821) (lf 101716705222821)) (lf 8560262138234951729288) (lf 129757943210180) (lf 3490079))) (node (node (node (lf 1695889) (lf 3506545) (lf 1695889) (lf 1695889)) (lf 35737953443865) (lf 121510599237781) (lf 139104127590605)) (node (node (lf 84122774184073) (lf 12080783412) (lf 84122774184073) (lf 84122774184073)) (lf 69823216672799) (lf 9150593986187843141784) (lf 696373)) (node (node (lf 1318945) (lf 116560312827956) (lf 1318945) (lf 1318945)) (lf 125907840344261) (lf 123710025195679) (lf 141304224751857)) (node (node (lf 1062952877965025444) (lf 139652204838996) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 5167996997) (lf 66527500755045) (lf 3277117))) (node (node (node (lf 1712273) (lf 3359103) (lf 1712273) (lf 1712273)) (lf 136901614280873) (lf 14564384967) (lf 8523735119)) (node (node (lf 87421711769747) (lf 15033573472) (lf 87421711769747) (lf 87421711769747)) (lf 7084410014100092207262) (lf 53332555817045) (lf 17249018089)) (node (node (lf 123708011454621) (lf 123157516910646) (lf 123708011454621) (lf 123708011454621)) (lf 118210990497987) (lf 53332690018385) (lf 3219847)) (node (node (lf 132503030849705) (lf 125359358771296) (lf 132503030849705) (lf 132503030849705)) (lf 15906611405) (lf 66528037642281) (lf 3490121)))) (node (node (node (node (lf 1122439) (lf 3342685) (lf 1122439) (lf 1122439)) (node (lf 846777897163456660) (lf 139654889193596) (lf 846777897163456660) (lf 846777897163456660)) (lf 14966972615) (lf 136905372803241)) (node (node (lf 7822230220957683957892) (lf 15436128358) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 68723839311901) (lf 66526426865689) (lf 141303419363565)) (node (node (lf 12684861595) (lf 117657945423896) (lf 12684861595) (lf 12684861595)) (lf 141300197744817) (lf 139103322218701) (lf 140754468700348)) (node (node (lf 1035927981531652230) (lf 116561118134336) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 99135754527527676485861384) (lf 9445746397716005191888) (lf 3326223))) (node (node (node (lf 1286289) (lf 3506535) (lf 1286289) (lf 1286289)) (lf 35737953558569) (lf 132506252353743) (lf 7584194637)) (node (node (lf 7896026205551422750854) (lf 15033491552) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 139100905971885) (lf 123709622493337) (lf 9445818464107209818288)) (node (node (lf 6375858207) (lf 119858042454056) (lf 6375858207) (lf 6375858207)) (lf 1613893) (lf 69825498701911) (lf 17114718399)) (node (node (lf 101716705222793) (lf 131954818023496) (lf 101716705222793) (lf 101716705222793)) (lf 6107537483) (lf 1062977070777794724) (lf 3375401))) (node (node (node (lf 1433759) (lf 3408249) (lf 1433759) (lf 1433759)) (lf 106115288719541) (lf 120960776315028) (lf 1080994217999302828)) (node (node (lf 119307817394325) (lf 1523857) (lf 119307817394325) (lf 119307817394325)) (lf 106115691405471) (lf 1558297154291458074) (lf 2039991)) (node (node (lf 53328528777241) (lf 125356405981236) (lf 53328528777241) (lf 53328528777241)) (lf 8412634141899923931268) (lf 140202833862863) (lf 141304224686273)) (node (node (lf 12819226791) (lf 126458199326806) (lf 12819226791) (lf 12819226791)) (lf 7315529805) (lf 62129454243913) (lf 3440961))) (node (node (node (lf 84672462880915) (lf 3473791) (lf 84672462880915) (lf 84672462880915)) (lf 136902151184537) (lf 999917878962077846) (lf 132507192058031)) (node (node (lf 120409073885339) (lf 15436226662) (lf 120409073885339) (lf 120409073885339)) (lf 9371810785588483047582) (lf 68725718605909) (lf 16712016057)) (node (node (lf 8265006124671624773776) (lf 136351656640566) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 127007486173379) (lf 12986944728738600517664) (lf 3514795)) (node (node (lf 132504104607917) (lf 138553498501216) (lf 132504104607917) (lf 132504104607917)) (lf 5436465223) (lf 136904835916005) (lf 3342667)))) (node (node (node (node (lf 1122313) (lf 3440993) (lf 1122313) (lf 1122313)) (lf 170428060852246) (lf 1712209) (lf 9150666052579048063144)) (node (node (lf 47832447000599) (lf 17046741118) (lf 47832447000599) (lf 47832447000599)) (lf 106115557187741) (lf 66526426767385) (lf 132507192074417)) (node (node (lf 14832378013) (lf 126454038577176) (lf 14832378013) (lf 14832378013)) (lf 141300197728417) (lf 9298167940976811344076) (lf 69826438225983)) (node (node (lf 1333122667527872520) (lf 125357211287616) (lf 1333122667527872520) (lf 1333122667527872520)) (lf 128107668906183) (lf 9445746397715736690848) (lf 3375385))) (node (node (node (lf 1679517) (lf 3457387) (lf 1679517) (lf 1679517)) (lf 66524279136297) (lf 132506252353737) (lf 68727060930661)) (node (node (lf 31337759301641) (lf 16644104312) (lf 31337759301641) (lf 31337759301641)) (lf 9298023808194401697948) (lf 136904298930377) (lf 991333)) (node (node (lf 12819112095) (lf 131952670539816) (lf 12819112095) (lf 12819112095)) (lf 1459221260487196741) (lf 69825364451415) (lf 141304359002353)) (node (node (lf 8560118009301034123400) (lf 117661971955796) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 120410416455883) (lf 196819561537606) (lf 3522857))) (node (node (node (lf 1187857) (lf 3506553) (lf 1187857) (lf 1187857)) (lf 106115288719529) (lf 1761367) (lf 7584211047)) (node (node (lf 6789122479188201341064) (lf 13422960712) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 140200686117047) (lf 121510733373595) (lf 1892567)) (node (node (lf 87046200935750735069642768) (lf 138550545711156) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1630279) (lf 122610245099679) (lf 141303956119745)) (node (node (lf 1450033) (lf 139652339056726) (lf 1450033) (lf 1450033)) (lf 13758980293) (lf 57731273269289) (lf 3547567))) (node (node (node (lf 86321931657363) (lf 10201636888) (lf 86321931657363) (lf 86321931657363)) (lf 9150449853405433594008) (lf 66526426882133) (lf 1144046262788341934)) (node (node (lf 120409073868947) (lf 16644186232) (lf 120409073868947) (lf 120409073868947)) (lf 35738356162593) (lf 123709890978005) (lf 141303956054201)) (node (node (lf 125906229469349) (lf 13423296584) (lf 125906229469349) (lf 125906229469349)) (lf 8486466154191170060422) (lf 123710025212113) (lf 3227913)) (node (node (lf 8855301943827497320592) (lf 136354743648356) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 6375989323) (lf 132506789404873) (lf 3342673))))) (node (node (node (node (node (lf 1597575) (lf 3490135) (lf 1597575) (lf 1597575)) (node (lf 103916265447573) (lf 138553901154406) (lf 103916265447573) (lf 103916265447573)) (lf 14027448523) (lf 136905372803301)) (node (node (lf 117110136283283) (lf 12885991488) (lf 117110136283283) (lf 117110136283283)) (lf 12752224443) (lf 66526426882121) (lf 62129856946225)) (node (node (lf 2214830107) (lf 92369177608216) (lf 2214830107) (lf 2214830107)) (lf 11806208974138999439392) (lf 139103053766869) (lf 1711436585126035516)) (node (node (lf 1026919682631049348) (lf 15302344804) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 48933703852103) (lf 141302345490641) (lf 3293453))) (node (node (node (lf 110512261243017) (lf 3391845) (lf 110512261243017) (lf 110512261243017)) (lf 105015642742935) (lf 62127843418185) (lf 7449976907)) (node (node (lf 118207768879251) (lf 12214919222) (lf 118207768879251) (lf 118207768879251)) (lf 139100906021037) (lf 123709622509769) (lf 141303419314385)) (node (node (lf 1302559) (lf 98967321215016) (lf 1302559) (lf 1302559)) (lf 9445602264933595480224) (lf 9298167940976408625308) (lf 1720444884026638398)) (node (node (lf 101716168335525) (lf 139650862661696) (lf 101716168335525) (lf 101716168335525)) (lf 8560262142083443769540) (lf 130307766132901) (lf 3162395))) (node (node (node (lf 148439304486928) (lf 3441009) (lf 148439304486928) (lf 148439304486928)) (lf 31339638497305) (lf 8855446076609772716176) (lf 132507057823917)) (node (node (lf 84628054252200188107210760) (lf 11274616849) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 35738356211743) (lf 8265118743802991411352) (lf 1024053)) (node (node (lf 12819095703) (lf 12483723316) (lf 12819095703) (lf 12819095703)) (lf 125907840311491) (lf 123710025195735) (lf 141304358904033)) (node (node (lf 12684992677) (lf 131955623329876) (lf 12684992677) (lf 12684992677)) (lf 119860459299010) (lf 1071984270166769830) (lf 3473719))) (node (node (node (lf 1187977) (lf 3391869) (lf 1187977) (lf 1187977)) (lf 106115288703129) (lf 12617996333166656798742) (lf 69826572574799)) (node (node (lf 1269787) (lf 14630469649) (lf 1269787) (lf 1269787)) (lf 140200551866551) (lf 120960977551514) (lf 8121032793)) (node (node (lf 123708011454623) (lf 116560447045686) (lf 123708011454623) (lf 123708011454623)) (lf 1468220762757857351) (lf 9371954918370892693662) (lf 9482770506746634698944)) (node (node (lf 106114751783085) (lf 136354072559706) (lf 106114751783085) (lf 106114751783085)) (lf 15906513101) (lf 66527500738601) (lf 3375433)))) (node (node (node (node (lf 1220741) (lf 3440987) (lf 1220741) (lf 1220741)) (node (lf 103366442524820) (lf 139654083887216) (lf 103366442524820) (lf 103366442524820)) (lf 13893198023) (lf 136904835899561)) (node (node (lf 117110136348821) (lf 14630821978) (lf 117110136348821) (lf 117110136348821)) (lf 12752216218) (lf 66526963769429) (lf 13577312605488510992432)) (node (node (lf 85837127663781805736280084) (lf 105563317338136) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115691389089) (lf 123709890928845) (lf 139104127525053)) (node (node (lf 819750800968704134) (lf 16912957564) (lf 819750800968704134) (lf 819750800968704134)) (lf 99135754491495030974873608) (lf 123709890896033) (lf 3244303))) (node (node (node (lf 237585) (lf 3408231) (lf 237585) (lf 237585)) (lf 31339772813353) (lf 101553901283135817486237712) (lf 1941613)) (node (node (lf 6715326495144419672198) (lf 14228185172) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 139101174472885) (lf 119311441666201) (lf 9445818464107210014928)) (node (node (lf 6375612447) (lf 109962437656616) (lf 6375612447) (lf 6375612447)) (lf 13624713411) (lf 69825498701915) (lf 141304358887615)) (node (node (lf 97318121808009) (lf 123158724870216) (lf 97318121808009) (lf 97318121808009)) (lf 8560262142083443769480) (lf 129757943210148) (lf 3178785))) (node (node (node (lf 1302663) (lf 3539313) (lf 1302663) (lf 1302663)) (lf 66524816023593) (lf 119311307415701) (lf 139104127590573)) (node (node (lf 101715094462613) (lf 12214255633) (lf 101715094462613) (lf 101715094462613)) (lf 1432213954964668446) (lf 1794139) (lf 2089209)) (node (node (lf 35736342749209) (lf 117659824472116) (lf 35736342749209) (lf 35736342749209)) (lf 125908377215173) (lf 123710025162959) (lf 141304224751841)) (node (node (lf 11879702695) (lf 119861129461846) (lf 11879702695) (lf 11879702695)) (lf 6241755211) (lf 57731273498697) (lf 3309887))) (node (node (node (lf 10134659219) (lf 3383707) (lf 10134659219) (lf 10134659219)) (lf 136901614280857) (lf 14564384919) (lf 69826438291535)) (node (node (lf 120407194837147) (lf 15301640209) (lf 120407194837147) (lf 120407194837147)) (lf 9371810785588751548590) (lf 53332555817037) (lf 17249018073)) (node (node (lf 123708011454617) (lf 125356540198966) (lf 123708011454617) (lf 123708011454617)) (lf 127007083520195) (lf 53332555800657) (lf 3350935)) (node (node (lf 132504104607919) (lf 126458870415456) (lf 132504104607919) (lf 132504104607919)) (lf 8707854109071898132676) (lf 62129453998121) (lf 3539273)))) (node (node (node (node (lf 1237127) (lf 3318163) (lf 1237127) (lf 1237127)) (lf 1499191) (lf 16040714439) (lf 132506789159081)) (node (node (lf 1237015) (lf 16107217008) (lf 1237015) (lf 1237015)) (lf 1423205656064065564) (lf 66526963769417) (lf 132507192107217)) (node (node (lf 14832345243) (lf 119856968712216) (lf 14832345243) (lf 14832345243)) (lf 141300197744801) (lf 139103322218653) (lf 139104060407996)) (node (node (lf 1384489) (lf 117660629778496) (lf 1384489) (lf 1384489)) (lf 119310502125765) (lf 8302034753247350751392) (lf 3178773))) (node (node (node (lf 1417361) (lf 3539303) (lf 1417361) (lf 1417361)) (lf 35737953558553) (lf 123709085556937) (lf 8389501029)) (node (node (lf 1253401) (lf 15301927012) (lf 1253401) (lf 1253401)) (lf 139100905971869) (lf 136903762026697) (lf 9445818464106941382832)) (node (node (lf 86441664369572614550798358) (lf 123156577386536) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 55530505183301) (lf 53332690001951) (lf 17114587327)) (node (node (lf 6789194545579406164104) (lf 136352864600136) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 6107553867) (lf 1892455) (lf 3408169))) (node (node (node (lf 1695903) (lf 3424633) (lf 1695903) (lf 1695903)) (lf 101717107974313) (lf 118761551593620) (lf 1135039063399170220)) (node (node (lf 101715094446217) (lf 12885426193) (lf 101715094446217) (lf 101715094446217)) (lf 140200686117051) (lf 1558297154224209946) (lf 2089191)) (node (node (lf 53330676293661) (lf 126455917625396) (lf 53330676293661) (lf 53330676293661)) (lf 8412670170696942895236) (lf 140202833862815) (lf 141304224555201)) (node (node (lf 16040452263) (lf 131955757547606) (lf 16040452263) (lf 16040452263)) (lf 7315497029) (lf 62129454243881) (lf 3473729))) (node (node (node (lf 1220629) (lf 3506559) (lf 1220629) (lf 1220629)) (lf 136901614182553) (lf 1777753) (lf 140203907735759)) (node (node (lf 102815008776339) (lf 16107044881) (lf 102815008776339) (lf 102815008776339)) (lf 9371806279240076607646) (lf 68725987057749) (lf 16711884985)) (node (node (lf 8265006124671624741008) (lf 138550679928886) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 127008023044291) (lf 12986944728738600452128) (lf 3547567)) (node (node (lf 132504104607913) (lf 139653010145376) (lf 132504104607913) (lf 132504104607913)) (lf 6376005711) (lf 128108608659657) (lf 3490127)))) (node (node (node (node (lf 40134926082057) (lf 3473761) (lf 40134926082057) (lf 40134926082057)) (lf 1396149973103861782) (lf 53331750412361) (lf 8855486620552901755048)) (node (node (lf 47832447049751) (lf 1187975) (lf 47832447049751) (lf 47832447049751)) (lf 139101174472891) (lf 123709622509781) (lf 132507191877809)) (node (node (lf 12684861589) (lf 131951596797976) (lf 12684861589) (lf 12684861589)) (lf 141300197630113) (lf 8265136760400524181660) (lf 210015244632158)) (node (node (lf 1333122668064743432) (lf 126456722931776) (lf 1333122668064743432) (lf 1333122668064743432)) (lf 119311039013061) (lf 9445746396616225063072) (lf 3424537))) (node (node (node (lf 1679533) (lf 3342701) (lf 1679533) (lf 1679533)) (lf 66524279136281) (lf 8265082710607389065360) (lf 62129722662989)) (node (node (lf 48929945346057) (lf 16912539772) (lf 48929945346057) (lf 48929945346057)) (lf 9298023808194401632412) (lf 123709622395033) (lf 991317)) (node (node (lf 14966595743) (lf 136350717116456) (lf 14966595743) (lf 14966595743)) (lf 112713432342723) (lf 52232909938719) (lf 141304359002337)) (node (node (lf 8560118009301034107016) (lf 119860995244116) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 120410282221763) (lf 1612349146718330950) (lf 3309873))) (node (node (node (lf 139273) (lf 3539321) (lf 139273) (lf 139273)) (lf 106115288719513) (lf 48934106488855) (lf 8523751535)) (node (node (lf 7969714099905612644488) (lf 14227767313) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 140200686117039) (lf 122610245001371) (lf 1892535)) (node (node (lf 87046201075363972919820304) (lf 139650057355316) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 47834058006599) (lf 140202699612367) (lf 141303419248833)) (node (node (lf 62126769446953) (lf 123159932829786) (lf 62126769446953) (lf 62126769446953)) (lf 14832738507) (lf 66528037642341) (lf 3178821))) (node (node (node (lf 99516071190675) (lf 11275378728) (lf 99516071190675) (lf 99516071190675)) (lf 9150418326558640242840) (lf 48934106603545) (lf 1080995317645164718)) (node (node (lf 837756402579759250) (lf 16912449553) (lf 837756402579759250) (lf 837756402579759250)) (lf 11806208975238779568176) (lf 123709890977997) (lf 136904835801273)) (node (node (lf 125906229502117) (lf 14228602964) (lf 125906229502117) (lf 125906229502117)) (lf 8486466157489772093574) (lf 141302345490653) (lf 3178765)) (node (node (lf 8855301943827497287824) (lf 138553766936676) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 7449731147) (lf 132506789404841) (lf 3359063))))))
set_option maxRecDepth 524288 in
private def p2477945 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f860438212815b01a4033822b0472094446888c5015a12940714b6f91fa1b045b74bdf8d9623325eec27b011a0a025edc15911891dce41987730f8e08625ecc28911a92f5e036806b0d6e1c243594bd580da01ac3a685fb0d6d2f4e37088d097a31de44294bcf97922f3640c87798ef221b45c24bcb8b9216ea5e4c48d178f10ac2b94b8d971a2ec45e2c6d311f92f0e1648bc195de2efe10c8bbd90e62eee42c87c497731c945dbc5bb176b21cc5d9c85910612ec635f88e0974701ac034822b047229a446c4b8d91c201340248ba311c21b3c5c64baf813a2e445d6c21d1757201c41187c8975301a4033822b04a22e9e07188c4965f01ac034822b047e2cba5d2c70f064d1dc63b888569747159c2b4850117431b144804b9f8592087a5cec6c911e12e6e04e815908c62e663ff8779103215d25cbc6cd11c12e560ac8574816301a40338049113e02c405a825901c92e4e5738852972302742314b8f8d8223f25c6c6bf11f92e2e04e87790ffe118a5c4c1df0d1d2e1e2958572970b197c38f4b838d661adc3a686589703141c2704b3580d6019c115823f16692dfe2e485fb16d623d25bdc039006a2dea5bec5010e292dee226851e96f30f0c2744b778e7a1c4a5bac73d0e212dce35e88fc96e31b244704b6f96ae23323edc87906021dde3bb87da96db1a0c35b4b6b86c62da633485b896cf1b0c4804b658a6a1c7a5b1c42b0d192d862158692831b01ac033818d036d2d7e12986ea96bb02341084b5b818e2d663e1886f0f392d5e15288d496ab1cec3884b5382ae1e063c0804696a3027410e4b4f95aa0e2a5a6c68d108629164378a44969719a457b4b4982a60b1c1824b4784da06fa5a2c06b00d209141198b2f11b12d0e0ac8578968320cc04e87730f8e087259fc6690b7529ae036806b0e7a29aa3bfc77f00652cf629487289677241459cc65f11f12cde16b8326966b06f40c688d096670b141434b3186c61182597c8d105ba0ca215ec32f07ba0d6215dc2bd00760aea596c755165629ec3248a8896571c54389851b15852b1621d8ac494f70acc53d4b2987ce0f8c2d64b25964a2c9e28a864d0e212c9654587110e26145c53d4b2387d20d4a590c3e906b12c4e5898b21125e178c4d84b218bde178449c4b1f80d201b447288ed09521672589cb1313f52c6e58b864d0c9e2c6a58ecb170c96192458dc78d00822c661598714962f1c4438982b10f192c564ee84a313992c4e4da85e912792c4658889b30bd224ea588c5cf0ba224ba3c6c50d0f192c3e20984070d6d2c3633b84330d6d2c2e138816f01c52c2625f859c960f0abc1074ab1823a0fb45584b0583ee0c8a581c45107612c060eb81bc95ff1ae457ec1d30d5d2bee0e480408fd7212c3f54af9838e010257bc2c90e412bd63bc886d0e512bce3bc882d0b792bc629a8aef85921c8a576c535157a2bae536846095d321644014a5994b2067a573c86f0ffd2b960e3821095c7077c0d14ae182fa182c2d74adf8ba60fe61b185b887ef0fdc1fc4a8384ca2a0a56ec7a50dd61ddc42f4adb853208323cac26503ee0c823b7c0470ede1e5256cc727060a1a2c2bc4ad7885615e256ac82d10de1f9a569c66f0e3d2b4607e828e959f19140204acd855e1c523dec7770f791ee642c87b8959729d44124ac9869e16b2563c6490d712b1632286b8958719245584ac18cc616e255fc2e705112af629a872295771c7c55cca7510312ade0ea805a8ee31dc440e4ab586ba16e21fcc3f90e3d2ace43488269563192c0204aaf94921ed2556c85d0f47208c3d14aab869e16c2554c6690b812a9e1a58452954b1dc442b47a790c21e9a551c85710b21f52201c72308061c82550c29f05110eee1dd8332953f29dc3914a9d8cce1c7a54dc2a505112a6610585b2952f294c2de4a95886a1ad2549ca530b752a461a880408f771dcc3dd4a8f868a114a546c7150e26146428d8a8b8c9e0102544c5190e21219e43488668f8329d43e04a878a5e1c8a542c17d04192a0e0fb832a950313f42724a7f84e607dc0de4a7d8c861ae253dc2b1008129e633186eb0e4229de4298a7590de21b2539c85710b2211a538c85b0dd529be3a087108fdb0d3c1d847758eea1fb2536c80310b221ca3f2c8510fc929ae33886b694d30abc1954a678e820abc3894a6590de20b2531c3e9008129861a8844f04260ab452fc2ab0081295e1ef8a568fe31fc443087de94bb16c42d783eb0c8e010252dc19b14b320b443787b494af0f843884a55843216ec3e38a53909620ca528c4dd0519293e07e84e4949b027410d478d8a1601023c0c78d0edb00cc3b68780949719742dd4a4990de1f0a523c8530ef220b42dd4a45905a16e2521c299051129061b58a3f87820cca51ec78d008d28ee43788529473021c22b4a37811a115a51ac17d0b6128ce4ab85d312b128965128a22945709144b14a25944a28ac0be8a3192c628be1278928945b27142e989c69457289411e823902fa24b2514c4771436114c1a78a27944e274424b89aa944f120c24389ae944b08ac1068a239442258c1228944944308cc11c8948943f287c4fe8a050b96282a50fca1f13f2174c4fd4a1f8b9a177c5014a1d93a6120c4f64a1b943628744de848313812876247847d13a1286e4e489d908f227ca50cc6bd0d7e270a50bc00f00e2044c07f80490081) (q (ReplayFast.packedGroup 6 0x2164437883110322f9c46e834f156a0ea2621c8750d2231064258848987f30d447c80a111d22e34036806900ce00d401c86cf0da21b4c48288f511ca197c29e8c410b3a23b428f8b8510e621643f48831187e2f2c1d888dd0baa0fe261fc335069e30fc46e4c418d9e241447486d311ca14f436888f5186a23e401a80390e121bb43a78b850b5a23b428f8873066a0d3c42c88dd0fd230fe2ea848106c610ac1c54b1f963e012c02686810dae19fa61ec5f7159129ae535806900da30ec47688e50a560bec37586c10162233261dc73f0b3930e65f58460986f1d4c2ce4c358c8601b4035874d1867181c35c4b45869e237258fc6430cb60284474806d00d601a40338035007213ac58f85f30ce216b435c89050e9a1d543a988fd11b223b428f852f069e114438f88dd10e621b424b885910de215c40c857502b22314072822b0dd617c436088c904d6233258fc64301422e34036806b00d2012c02688f50d061cf42ce86b911da181c47e8c150c8601b4035873d0d72181c47e860911ba125c30588c90b922ddc32d82af11b2093c2c6ca470dd502865c680a10ad616345a28b1f070a23f2618c01f0345307e0be85f90b612d165a288fd007200d405084b30a4a130446288e10b1a11dc47486cd119a29a446c8c1f18431b3c4824c1f8a7a2f8e5bd8bcd8daa23425d1c66306c62dfe575871e96f7027411b8b91059230844034a6980d601a41348a68968b0e1405048278c121ae23cdc5f90b591e3e1158b4517462332344c78f008d11be1b18464871317cc2d643858d761afc480851111c1028623b88e900d2019c01a803911da147c2918b7b08de1a2406e84a5097212ec11588e511ba23f429580a1120a29ac37582fb90a621bc3ff846106c61b5c47a40a1897623f425288e50a5612e446e80b708ee13ac17d80a111f217ac3b88be6814313ac23b852b07122af4099871f0cb601745eb85c90dd62154429886910de20343ff84d308c20fec1b1804711ea1e441c288410eaa1e6c46c8aef01410e26439886d10b221bc40188571032118437583890ae50e1623b806d00d62dfc2e485f30dd623c442a885710a621a442c886f104e207443987ff0ae61c7c23083850cb62f8c35a4b7f80da01ac35c86b70c86196c478871f0bca28ee4368a3b0dd51a26476847709d61a2447e84b709462374472852b0d9e2f34368890508ee23d41b18461100a212c4198c1f16fe2f5a60fc04b009a1a0a5e6c9050a5623e42158bcd0ae5302e1b18c0588c22cbe402884b106616e253ec64316ed1a263448905118a112c476847700d601a42758a7d11f2302c60284a111ca14ac60f86c110b2233440e857502b223643a08b2f055e1bac19585ed04ca2322605c477181529f63448a7d1209302e60586d911c9302e429886f0ffe14ac5c88c0a94fb1cf4036806b180a1af4478860914f930163728ba58db21332344c8c5089623b423b84eb0a5e1a2425088dd174a216442b86c1119a30c4410882310ee3012618c06b00d22f9c2ba88f902b223643aa82af06562a0c11588c9185f17c43754c058a5e2e9442c88570e3e196c6028bd70b921bac35e825311e2182c4644ba580da01ac03484eb103a21cc5f385750e3e1c8c47c81590cb60b1446c875517491a26476852f0dca231423b88e5099a0e0c60f8859103a21cc3444c1f80da019c401885708c20d741d585c90dd61af412988f10c222322344c52f00ba15d42b9815107ee011c3c588610ff21a2442a8869101a134c1e58b85085d1a262ba815911b215cc55e82c50e3e01ac03486c1185e233446882af047e0c9c37587550d1223e2237c4770092227c2758097183e241429782fb118a11bc47280b30daa118c47e87ff100e21bc411881910ee30ba17dc52f08ee017427580b7094a12e425d88e511ba23f423188010ffe201c434886f1046203440c885310ee13545f385750ae62af438f88f9020e04a41fb865b17ae011c2e487910dd6210417d87b302b530be0358069157a15d436082c502b2233446c82af04aa0c82616c06b00d21d5447c85eb17ce207441088591046215c43b86eb0e4608ac162832098571af44784ba5974a1ad2614cab90ae9309e32186b4983f307c46a4c2582b215d43b8c7710dd52cd61298b35119129ae2e485d90bd623d453588f898470ca446c4c1f8092227c60f86cf0db61b6447e80b500e62a6c60a4c1f812e11dc024889f058a0b5c17388d911a2307c47280b30a5612ec23188fd100e08e4610c8230f92086a60fc2e70092227c25284a3015e23f40398c15183b0a941464c1b90462082608c72d1821306600480fd16f1305e1d488dc982330441434c158d822332609c74517e13046367870d17e22402607c2e7050d2fb65f68c0d80d2019c13784bb17e52ea626d828c816308e41288ba911a22314052808d0161302e36d88d0971b302c5c689010d9e2fc25f5cae710312e365f58b8d009a012428385110ac5302e5f58b8d009a01242b384fd0ad130263698bf0980f198c38f4c05970a23e2601c6630e3e30065da85be97d72fac5e24bff8e3e2ff63468bfb90da2fe6437884297ef18cc47c4beb8db22fac5fac6bb12012fce04680e497e31aec47e4bef8d8623c25f6c6c711992fae5c6804d0092141c288856497d319742dc4be78856125c2b94be58caa1c4a5f1c62f0b45) (ReplayFast.packedGroup 6 0x16ea5fcc68d105b2fe44164c99938e325e3318c09113d325643986631927172c6454c918d7a1b04647c9c3129a32360be8ada959f0d342d6486185320c823c5c0470f161dea329c647159d1946328803f0ca51f8e43087e29917216441885ba9913178c5c44c87807a00ec32a4c858a0e1c54178c4e509c2072c08a8a5700810bbe178805505dd320e2a2872299030274244846498ff30043904c7d86f2102420b86b298f7146c28c804098f3145428b804098ef00f401f82b898eb10ac32e85d50c661a32639c211041a047c0494c71802616c2637c3e7087d31b6364897e8ee71dcc2dc4ab780322ada635c00f0026115a634c6070b69319e36686cb13853196251845498c722f402d4c618d9e1b644ec48b9822a139a44ac8b9112a002a3c5c8610f15317e19783c298bb003c08f8ac298a3003c0098458989b20cc61588fc952f2a5c42d4c4991f2227e33185ba90db21843c5804690670284419850711c22e744368c4917b60284419850711c2140447684790da223d422e806d00ce227c02684eb18a223741b186cf120a313429a8c3898b7038c072806f016921b62758bdb0da220cc050850111da141c4708c4911f211e447a865d0d9e241429a871f10da21bc40c8c4d0aea237426188c502b223643668c598ea229a44664c49814220cc28388e1186a2e72419c0a1189213f44768bdb0da223d44198477096e23741b186cf18b22412419cc21106623e40508bdb0da2312427e88ed11ea117453588dd06c6120462cc5350cd22bac5b24a6b8c2629aa419c6d111ea19744194c5783be1a4a419cbdb0da2312462b8901014213f447688f509d620ca60bc8f50b92175453588dc963f01b4033835d06c6305a419c6c30d8e23c44668b1f181a2374462848108560d8c2ea88330b71315e36888f5189212dc46e85d517b60d8c05084fd11da10ac25d88c508ee13ac4198c558baa314e1b18be8906720b4419886f109620643f388050726119405c857a98a318341d883af06860e02627c4b7163d313647c89050a6a2f22414c85910511e7e42c879e8f971f2c3ee887918052f6e5ed882111f9312e36288e098932e844704c4790b21fa2622c8ed09fa238261fc6690e4130ee5dd821a8f8721bc3e1821a986f1f743e54c2d8b7623d2613c50717e9300e32f872097cb0a7c1434bdf82fa06da43dc87b113e002a5edc2fb17e92f5e138832085f702842838bb081430bec4788b7105f623c40508b729797114406f4b0394a62012535c06d00ce227c02683af07620d041c0478f8cd21c7a050cc2114d6144447688e90a5e1c6c3c782fb01422c0c47c8bdb0da223d438f887310b220c45e5804b009a1a0c5eb4bdb8cb62f5433488f4960723c458188d914d22f7a581c8e90a5e2c0c14886d511a20b24577887310da216443788310fa62f6c38086d111ea198c5e54bdb84560c0417f815903be231413b88c896071a1401b803917c91e3e3c788218da62392401c5cb15822ed4391478f980629ac28888ed11d21cec482852f0ea223643a688f90e1a0284036806900ce13ac4108c2710e621c4436885910d221bc401880d0fa61354073878f178e23745ed835d08d2118404b8485118a038c06f86fb16052f6e036806900ce0ea41d784510c3223240ef83050df603945ed4bc789022f1a613c8e9182314bc5c248218a5e2082601ca6b0a2223b4474873b120a14bc3a888d90e9a23e438682fb014213ac36988e51806304446e8481085615cc410c81b104221a4411880d10ee135455e80e70f1d3046115806d00d2019c1d483af08a2186407288c9049a2312601c8f106ba1b4447a85cb180530265da871e94d70bec5b388f085f70bec4808c0914d52f8e32d872097b312743754a6b971a01b40508069006a00e417d85230b3a29ac4828c1111a929ae05082fb007200d429288e912022e3403680690a461674472853d0d761b1c47e88cd0eba303446c88c514d6237458fc60d0fd929ae2448be28fff17242f587ed11b91e3e1628bd885f702844748b8d00da01a458f8c3f11fa0bec3c788f917ae30dc2f986090c161cf43aa85c911da23d446e88c9120a236424b852f049e1bac42b885310b221bc43987ff0e46308c59888e48f1f30fc47e838514d623746138905187e23f405088e9006a00e427588ed0a3e1fb42e485f70f1e23d2613c2fb187e23f405088e9171a01b40348067006a00e461d874111da147c46c834f0fda0ea42e4861106ba232412786d911ca14ac2418461156b2e4c3754a6b987e23f417d80a111d22e340368069006a00e455a8c3b0e8223b428f88d9092e1b645354ab5987e23f434282fb0e1a23a42758ab5070a23b2611c2c917a52ad648288fd0ad6125c2978c2d0ed10bee61f88fd163e02844748b8d00da01a401a803909d61674476851f184e23e455a87ed11ba17ac2158c2305f62324482852f0d8231142d7817d119931163178bff8cbe2ffa3f6c06d00ce1fb2613c06d00d6309a55ac5c9156a23d42fb85f911ba2324611c06d00d21674476849700d60bec482852f17ce207441088591046215c43b86eb0e4608ac12782c518452ad603680690b3a23b417d89050f1f198c55a42fb80da01a42ce88ed00ce1b6436d88e511a214ac241878f0dd6214c17d886f11ba1ffc1a783a906ba118255ac06d00ce14bc38f887310da))) (q (ReplayFast.packedGroup 6 0x1c4268fc15b0f0a1eca68ec9510a56253a68dcd1b049e09144934d1b925a09244a44d199a3208f412489449a33249c11989289a2f345c68c89df0a7a274268cc52f0a6a273a68bc9f713ba14ac4f54d15881610541d74d13925a178c4d04d118852108c3c04d0f811e0ab41074d0d813a119a685cd0b1252094c4854d0b847e08f44834d098c6e25ba683c145020130c61298c309a0b194c0208d0386a216ca680c5e7184933fe20a8411066533ee205844499ef10541c04ce98c6e2802673c65d0c5933760a280fe998b0134024856698e325ec5778960964b18cc31b89fa958300446384aa18856007c1c94a7980aa159a460c053009e159a459c8b3117f22fc24b849d123122fe4d7849b122122ce4f98921093226da457c8b3115d22f62f185ed13f900b6033802c917722ec4948237120d22ee1268235121522de4f6849b123522ce45989d10916246245ac4570242114a459c48309362452458c823090621fa457c9f313b2121449048ad92a6253c241895a9157021c454c211041e071c0c148a782b2093418348a5998a1a4a451c75519ed22863ab8b249137174c53c488f8b962b02005c897001521fe44688a290df222c4504869910e21ba428c88310d1210644d88509047224442048179132208a408c89d102d2036444881090172204406480790fa202a3fbc893100d1fce43f87f68fa322143f9405b911e1f4200ac2d1154100360068014805b00340164029801a00a2015c00d0055008e02f80228043017c010402580be0092003c00700b50016002805a801722ec00548a39162002a450c8af001521be455800a90d3229c0054851917e002a420c8b50015208e45e800a902f23040054811915a002a406c8a50015202e450800a900f22dc00547f79146002a3f9c8a900151f46459800a80a30144005404f809e002a00dc01b0015006600c800a802b0054005405380a6002a00bc017001500ce3e88032808f205c02347dd902e1fca3c4c8410f111e1642087848f3321443cc477d90a21df23d6c86910191eae437880a821f1f7408747a58fba1e92202c823080904de41181368f27208c40847919046201a202c7f7080904de3d68136821f1eac08740478f26011a3c4c791008d00ce3c480328f0b1e140194ccd8ba617242ed893d02fa176455589b4996f0fb40204a6180262982558c069156131f600d8c7c963b1d5458e4a298dca28a2058c0ad016129ae25b8a6a95bf197456f4cad84ee32b20f1c06303c5056e030815a82bf01840af415d80c205720f0c06303c110b6032842c885f01942174c9f8ea232ea648c26915b532361328c8c94d31d445344c6f80da31ba591c01316452c860098b20888b01b4222438180360e021bcc01b06f10df600d837c86ff006c1bf437b80360dea1abc01306ad00b600a802c888f01b4223443f80da10fa221c06d0885110603684408123003c0484093801e024a04ac00f012907ee03581fa83f301ac0fc41ff80d607fa100c06b040105c6034817082ef01a40bb4029802a00a2015c015005505ce0348172815f005c05740b3802e02ca0c7c019031d02d600b80b486a7004c1a941fd80d607f20bac06902e9064e00c8192832b00640ca4191803206421acc01306b10d56009835486b7004c1ad41878022061a0c1c011030506160088184830300440c04c8f80d2327a62fc00f196d316e1ee8c5e857b004c15e485989162e4242bc15904860c02425c03f0585212601380e2862f0c5c648483190ae21643f4c65f19d51f164398b84862f23844458273062e07dc3ad8cf719990c5e13988e111160c5c4e0875d191e272c14f8cbb19f61c544a68c790c9e319a31ec29f16f90c5e4e3831719ba0b444b382d7139a0b1436889c50cc61b4c4de85350e4e21cc42c88310f8a09cc44f89c30c1e3234380894d08ee339c4d485d506c618f218bccdd05a2259c16b89cd058a1b444e286630da626f429a872710ea212c424887310b220c43f487c504e622bc16982d5062a1bbc18b86ed113e270c646894d043208c44898c5b004e26a42ea842b090233a2676cced138533f60b7859e8997166c2ca816f099533ee14f8c8d0e261c5456d8c8707da05e40204cf997f61c8267bc29f15620caa64ec6b1081a1ae2648c9c9193a324267ac65f19e70864678cbbd0e4133be32f868c99db1af44e44ceb90e61c82674c68d0c5e16b419a8395032a00740de4ce78da6130c4de891319cb08c4526489f8b96227a671c0570d0120f6425883c99c3009c0724cdd99ba0a1a41cc8691071337e29a8cc299bb0a6414f8ca51299336e0a2828895631c4c558871499b318bc3474cd7883a15e266ac6bb1395334e19e8394993b099464e47878066205c3c34cd18a7a1182667c4f1137d33364e58c8f8d861b1c647463d88562d9466588730c5e18f442c89c30fd216b419a838a999710ac664cbfd16c9331e0ee81be998b2124425881e99870274118821d1756119a660c8590fd20e4a65fc65f138d32f60b6832690c719a44e647e190c61f8231ec62f0c7a272c65dc29f0e2532e62618700996f01c40898094996b009c06e4cb396a2244a658cb65195f2fec3474cad804e130c07147838f0600ca655c09d122532a629a8b84994f29b45c84ca58d8e272a651c6c31395328636989bc993f04e40888172993b1b044a64c9b905a) (q (ReplayFast.packedGroup 6 0xc4428e4c883f14cc20f48858002000c442887f1c1e128c63548858026221c44288911106000c00084850d9a21bc729805b0a562dec367889c910b000400188891c99004e00180010022221472188991922202c7208841002622263668e4e8027221400080031c8221047218899002232444058e49113a220c009800f1112115c70748899122000400180111922202c444887f0946383a444c477053e1d4438a84eb0002000c0088c911016397443e84bb0986222c44988889cbb14d4001800104620274366886f1ca6016c2318801101230dc10d87ad0f99396e0628b59043939663ad86130e0119b6336886c9caf0b3472ac0990435394e009800f1ca3141c22c4db18a5e1c8c3e6c4d5058a039c14447858f0a1f32582c7551609225e000800310de12d46d848938026004438988970b62224a44bc5350d92225a727c003000221bc2598db08613084418482129c9b1b1c4204e4b813e118a724ce471102003c008821305322212723c00300021b3c71e4e0d80aa3832721c00300021aec4208e431c55391616b8be49c87003c00882af0425390600780110d762264363888104d208421c3c3870b7138fe14c828682170c1408582fe9c7b1b0440b4e3b8e821c4a71cce31102d2dfe2a18b7e9c6f14ac5e34e358eae1c52719c18905b208a2718c6bb108138be16482189c5b1afc40b4e2b8d82202a714c85b1c4f294c59f4cdb8296336a712c1f7037d388e3dd819a9c43077c6ee85ba9c3f1eec0ef819a9c3b1b144454e1b9b72031270cc47f16f5385e29e8aee9c2b0394070813b02e9384e57488730f1d36061d68d810761224e36488929c230d8c6614e0f8d9a222a706c0570cfd37ee6fd8b309c171b1442048978b92000c0008893112e17d460588949c1310442734e07827e05d265bc20f041a1c4c38a8089039232da702c49f08a9380e1378e01811a083a6ffc03d007619626fec4651bf72c0c2de4ad595aa0e4a17ec09d06c6177400f8c81100a20243dd87a5186e068406382fd043d37e630983b095f70ad415b804094c71c4c38882b5056e298a57cc7130e2216bc0918af8951b37a457d86f1120a227436586cd140227344c88a8d1bef0a9c1548c7b00820fac3884df59172141c38a8711054e0aa41f580409be703d42734df1887a0eba6f7c32d070137b621e859e95f737a437a86f715f537ae08b828c95f7241444e86cb0d9a280457d89cc9bd31b1c50a4de782fa16ba6f2c1df0bda1a426f0c21b058e21b218cc5110e221c540e58de100820f9c2ca859f0632378e09f81709bc3047c6d7433b879a0cea6efc8ed000a208a200c76d08013776416868e9bb7099c56d40af828202ba200c401026a28f2548c45508ae048c5484a5f9a1e297a6ecc6111baf009c1d64dd58b4e16a41f74dd3869636426e8c007002d373e24e848913b137361a883889b9714f44e94dc98876167a6e3c1f5064d37160fa86b49b871d4c38a4dc18a2213f44f44dbf88fa118a5bfc66706be2dfa6dec5df127136ee0638db98f4a20226dbc4fd08a936d628b87149b672ecc1fc4ac18eba12f45c6860d1582228428b8b189b5b01940318690951719345454b8d971a36b26d8c00f0026222c288845a971b01a40368b8d0b3d36be28884549b5b01a4036859c9b5721c45c24da988020e4a6d3c2490482268a6d2c4a71b4714446ab4da18962367e27e8d569b3b09340ac83049b370cbc1ee83549b3335bc22c4d978efa1e0a6cacd87071510a621483d70d19364e1a78d918942114a6c7c50708a936362838d56980316bc2d9860d06a52b4e337836118022b4a6c5c34f08ad362637088e29a2301946884d8795ce1f9a6c2c6d10daa25c26c1c7ab1031360620484429aff12dc6ab4d739ae613826bec5f30c8616ba6bdc4811af310ac5e3810d0af135de21386350d1935d66b784e69ae70514273415b82b61e243d943d38af20f4c2ba4d71866a32126b7c11300e202426b6c4b91aad35ae2e485e70be22554564894a9ad3233400280071015333e27b8cce9acf04740724133826604b40634d619ac225d26b2c6691409358e3d88a3d02b6107e20f85789ac314d46afc6e113b1357625184bb1229356e1a785b49ab3236c6abc34f08a535561a484528f4f1e9c3bf4d538a862bac56948158a0e1c4438a881505e135464ac866312ad353e38a87130c9e1e326a6c53508c5225e44986430cbe225a6a5c65f13f5352609f832699bb001c0028018990b007c1ca4c518be616ba31fc63f08521a3240ac2b314f6295c1f584e719ba116227dc033102a13ea178c71505e21c4245cc5070e2a1c440e58c51190a22e43268041022a047c27384591a8f104462d48b98a0e1c5438881cb18a2321445c811f0082295c2738cdd80e2337245cc1cb0a0e314422a8459096e0fac1aa8041065e22e26a2c1c70301350e4f7866313e1350621584990ae52ffe318842b17fd33be2158cee9a7f23cc3c04d3d8be226c2277c4a508a5109627784250ae534ee2d885ad0392060269ccb29087d34de69b89c108f626ba69bc479090226a269aca6d0e3d34ce55e88571a631ddc43c4afb8b6216b445a864d15f534be2fa860d136534b613a87009a5721c438f4d2986920cca693c06500c215e2692c9ed13a614ac4f048e991d2001c002805a9a4704ac08380ea9a43295c19983eb07d2) (ReplayFast.packedGroup 6 0x3b6e3fd842e90f721ec22a4ed9890e302a766c5290a563b3276bc71f1da721cc768cbb3167d31265d985c0840b0a441024c2b96ae1c5a613c0fd09cd2e9e0ca81b8968b326c3484b3780d601a459b47798d9635a21c2c5d51d5d02c605888f5070a11f424388e111ba1de461547c58d8e35a23bcc5f70fd90e165a285c90f8a025c05888f5185617e44648ba70dd6214c1c28b45016223d461585f30ef223e25d3c06900ce2e9a5a2cc4911ba02c447a87c5012e2d14768885314ea309a43dc8c5010221ea613c6bb0d7e1af4360890111c223c44668c270b5a0d2443d808708aa363c0504c278d7a23c435f88e10d76240432188f9184e3b4a768c6bb0dd61af436089010bd617c447888cd11f223243218de6968b01a40338b448f8b1f145d84b3581ca038c03780b48f8b309c3e28ed108c6312446e806d00d62ba43c8887310ba2cd42f285eb11e223e438f865b0d66190c5fa4b35816223d403480670dd61b041158b35119a2fcc46247c5816223d461585f311f21afc4708c271da2118c57487c49dab2d744624c27984e0282624cc4918552e9e1158253174d3b4e5c28ed180da01a429485350b2e23b2624c0b111ea17dc3f68bb0968b08ac0718b35118902c622e806d00ce3b441c280b110b6214c5298ae7168a30ac6cf88dd08c20d741d786091891367e1b1866914892d1638d845d00da01a4024804d168902c638d845d00da01a4024804d01622d1623e8483090e238447688dd0d7a23c46cf85690142165a058c38508ba3b4403580690d7a1bac35f88f10d761b0411588e11202233405888d9055e0cac3aa88f90cc630141b18b45163d3b462db806d00ce01342e485d91d9223721c2c53511da01a4294806d070a165a767c03700721c5c2728a17054a35ba766c4e111d13b2e04684549d930ebc6f783b090c301ac03488609d8f0b44762811305093b1612a820e9d8707dc3584ec1854a0a1a75fc6310c593af659f89909d770484591800901253ad6108820d023e3ad275cc20d1d6f0a8415180409d6b072c0204eb384da09bc0144eb18d9a25123c9c79310ed338e0ec8ce305ed3abe2448c0a9d5b128c2294eab87da048c0204ea982220402753cea30a2e31e45618ea5854e1c4a751c7150e220aa45614ea18c6a0ed43164e9f88b216ac1094e9d887a12c42ca4e9b91a2001400388509d33174c2f68971183e24a274bc75503ee1ae274ac087011e0402704ce0909c9201e4628007000a201a749c22d043113e60ab84f90ae93a4608f80909d13252c4ac8e89129d298e1d18b22800300045314df5800237d26fbc0011bed297e0008a5e95f7000457d4dd180023742545c00115152be60008af895230004548431980020c62178c00105e1353e0008d4e962f000458b4cdd8002337240ac001102934160008d0480a3000402848c180022302027c001009d005e000801680a7000402940198002006200dc00100352ac60008ab0914700044514c7b800231ea329c0010ca531e60008c7898e700046394b2b80022caa561c00115852cb60008b2c9637000458d48a18002228253dc00114f52c760008b1c8f1b00043c64a5d80022972020c00100813a3e0918e8d822e0a2a745c3eb06a93a262ea8e878cba302a742cb4f17d13a0e29e871e9d0312e40484e7f8972037a73ec1c303f939b671588169cd7045407f4cb78ea61c42387c7d1000232dc3878751102e0abc43d820f1cda1c5c14681131cd539b6000804f024239b4080828c9cdb141c7384cb78e1e0abc18882870fa11c3e0008e6d055e01443878cb704ca07ec0e28712996f1c3c1578acd000221ec106820f0382048463d8cb7012539e673488168e1f0abc38a8001055e1c3c43d8e791cda1c4c54583ed0caa39ee0e4820c9c5b38b4437470f855e09a438788169cf30abc73c832b04d2205c566870f8e1e1c4a73cc2af023a1c52736c2af0eaa39b473bc64b0e2539d636487f69cdb1d541578e6d0e2939ce08c83269cdb00047368269102e21ec63d8e718d7e21ba0b9c11d02e539be08b81009cdb1d541578e6d03ee07d4389864303060832736c0010eaa0abc558832a97bf09945ef470f800221ec3878e6b951639a635e87f68e1f1c3c08b828d0fa1399e107821304da060a732c3111535398e12b81829cc314d42b94e5f8e7e1c4272ec1710b35394e21b83ee9c9f02740614e4d8c2a1c02724c53d1709391e29584608ec30c9419086a90ec1387629e846298d710d43574c3b8f72067a44ec6691809226629e8722912314ac231412f825a04bc391400f88260f0a000c00111321b54007488996061192441c82d0d21202e726880a8023300c00540039102216a000c00300021b04008488194a6292a009c65d0d1d003e0018001001e205c009801191021f444448e30801f220c0098881001e004437b8210911b21cc04e8c3a9113003c0088887854a084a441c0131102003c001800100221f4410982a5108231ac70e453388fe2e42009c533111a22244488e47113a004c44388831c870b241168e4184322eec4398af09c7b077c707c42b0d21365e1748286912703ec147487d894a115a299c53310fa000c00086cd112621ba44bcd970041224e2528c6a9117076417a42c7845a0b1c04f821a9113383c299887d0006000422488971c99221609d80b48a67000c0008e3d0002)))) (q (q (ReplayFast.packedGroup 6 0x239447a8a6b11e2182c4308bd30db624126cfc48116612f4e05088ed09021bac6cf885290c32324124824f119a218446c48d594d623c446a88f90c0e182c47e88c91e1208f45e94f0991aa23e453588f10c0e23f430588c90b923c244668f0d08ba2f6c787845917613c3e0468bb09e1b028447688fd092e2314785c01f033e1eec5384f0991aa29ac47888f90c0e2e3a781ca6b11e218bc3218f02978b197434648d5978a17240258049009a2354783caa51dce3c1605088ed092e369446c86eb045611745ed8a6b11e21afc4708453094a231412988c902fa16cc106862f055e3c0e58f89009b4b1bac056c0ad1761235605086e50d0a11745ed88d50c5e3c0c36c87690e223692781c8d50c5e21cc01a8da49e0314e454e403588ba2f6c5378905014223b40258049006a013401c8b850a5e14a447484e509c21c5c1e1829f1dfb002407f48d5908e0284476842b0b922c7c346869312023bf432f88d512093bf653588f111b2077c46485f91df92cde2fb8d3a91ab23543a0829f166d2c7e58f8c4a989b1d246264cef8bde33ba767c34908b12c7e35d88fd163e013402580490f8a2d1e53588f10c1e01ac0338b469ae30234660c26b04212d1e0be8b46990b05f45f6c26504192c7e5f88b1f11922fb47674c3b85923a4a5f6ca6b11e2176c2ee88fd189e237258fcbf111922c7c76784a311ca02844768a6b11e2313c46e8bed118a126400f8363187623e42158cc11ae130ee2db8a6b11e2181c036806b0096013436786ef16d92c7e05088ed14d623c462788dd11922fb4462849918761b4447a8b1f11f2181c36786d30e022414472875b0daa14d41b188d911a22bbc5368d0c963f02844768a6b11e2313c46e8bed118a126400f8833085635c46238c8507260cd458f8ead11c935c642380a118ea23b261dc8c917da231453588f1189e237405088ed045635c430385f511f223d461d884718e930ee00f8c3a9ae31b3c4648bed1e0223e4482865f014223b453588f1189e23742158bed118a1264419868d1996211c4728c471ae23ab2780c06d00d6012c02686cf1e0223643ad86d116d93c0648280a111da08ac4648a6b11e2313c46e88c5003e056436388cd04b62344632879d14ea2bc44104c65814223b453588f1189e237424c88330192031c03b809d18ca239277fc75b1a593bf632e88f49c3f387c42d4785854a1c5a14bc785052d1e2e3c58020989b313446a4c45814223b423b848f188a3b2c4704efb811a084a77cc26b097202346704ef7849e1baa535c6c30d7a1b2c48088fd14d62332626c299166d29ae53589050b42313477ac73b16ae1c52779c74115993bc62e585ba9d9b0d7405088ed0096012402688e5070211841988ecc9b6702640634b738e821c52535ca6b16e5353631b85a298b32344430c25510c22352535ca6b11b21b0c3658c59120133e632f8cca955f0874557819e991300240484c179bf237bc1d74c1387b20f542bd4a6b94d62dca5f7c52f0e3d29ae36a8a6a967311e46a64a6b91a229ac4648b3917aa23d43688b7297ab08d42e885bb16cf20dc61b8e2e967319a447a8b670cb62dcc5ea8b389707197c67c8c8895b31bcc2294a6b8b4201b4035803700722b6447c8a6b0cb61af447e861517052e362978aee96e30cc41bd4a6b96e62344164872115b223e4535887296772eec7494a6b8da61b4447a8b3b0b9e23745358b7096771b4464588f495b3234416480a111da197c35e88fd0da61b4447288f50a6a32543934a17847238ba0c6c2c910122ba43bb881d10e62b62050ca1711c2028446e8ef111fa06344808c4f17dd02865c6818d120202846098904814301a4050806d142e238477888fd0966165c2948b8d0eb223e459d8ef311ca1c7c43986d111ea305c6d94ef39de22f1259dcb8d1de223f43a2875916753bc60c68bf49ddf14f45984b8d942e23840c68901171a12cc5f840a1942e238427e80a090c30b444304eed8bda23220c8c19104513bae1b18af30fcd369631989008a8b026c2a28462974317bc00f824d15c5285e0c68ba08953024c109418d80da01a46d284a90e9e1d4c39f88fd031a14a42cb8a1711ca127c5d84a1789521d3c47e873f0ea60634482804b0092013429e8a1711d13ba61648a4c8953369425487149dcf1b046b44b6f976223f2254cb6f0d9e12a25cec6cd1ad112a65c684b311c212a426088c5097a01b40348da50b3614a45ce890511ba239461a88f90cbe0e14767c6d111e9285e0348da500da0634294859708ee1d5c46c890511f21afc47084b5118a3ba44298a7509c2139401b804d0072316c32f84590e423b3c50b82c50fff1c2c143418d831a0b143ff88d49b4b140405047ff8d823b04466418d920a1af4478875711b223e403580670ffe23145c2887317662a946d2822b0472093c12288d1119223340be81bf031a172459f88f49b4b369447280b108ee12fc37585eb11b9369677388dd1b4a2ec2773c4ab0bd61bac24986c111c223340468dae8fff1d5c46c82511dd62394773872310e62a9435f88e10ffe36945ec88dc9dd71d5c46c80b109162f44774c2510d7e1bac47085eb09622372773c4a711ba17ac5e88bd89dcb1cfc38a4ee38a0e02822c6c65d0b1915c66f281df0ae20c1a770c35d17d13b7e07e828c988b02845ed848308fa311276ec5db0b75) (q (ReplayFast.packedGroup 6 0xbec47e86d1015a1b5401a88dd1066004c4398aa500ba2ba4036806711ca3b340c683af1202130c05888c485f702b40098873154a017453588f1006a23743758661017b29ac47885ad0b623c0c0be8eed11f1017601a88dd14d623c42e4860d0dd623f2009c0ad14d623c401a88dd017a23f402e8bdb05f6240423685c90c2218242fb86eb119223e447a885b03be31040098c2a88db0174472803511ba01b40338821076211b41d54821817a23f43f6c03511ba29ac4788661869e2ec202ec0bd11fa2fd405e88fd1762198405088ed017a23f402e88d1015a29ac478803511ba0d3c3f68ee308b216b42d884b900ee3c0c0be88c511f223240ac809d0bda2b740614661817a23f40568a6b11e200d446e85c90c22182437588c91c3e23e217dc0bd17e1063658f862f006a237453588f10b5a1b141a788e0817b017446886d311ca028447686cf0da2241447a8535059219a439340b194d623c401a88dd189e238441988d1015a02844768c3511f202c477a8904816302740ac8535031a2ce2056c03511ba29ac47880a111da02b447e8c4f11c211e441040ad814223b424d8c451189017636a88fd015a29ac478803511ba0d3c05088ed0db61b8448288e50d76240402e8f03195223e202eca6b11e200d446e85ad0c120172056c6d516dd017617c86db16ae2a5a009c62f002500d605888fd179a02b4480804b009201343e280ad1202312c01a88d9016223f45a388c9046a0174439879f014223b460688c502b2007c632405d816223f402e8f0317ee1d0c482806b00da29ac47886070d66196c05088ed006a23645b2872118462392058cbf5015b01747818a6b11e230d447e80ad120a0bec5ba40ad94d623c402e8c351e060e0c0568c2b11fa02845ed8ee308ba02c2056c04b009201346b48a6b11e2017461a8b8e80bb198402e80ad006a02844668ee30e221da436888f900ba241447a86630baa02f40508035015a23343308ee30e221da4476842b066a21844108363071629143f3486194d623c405e8349014223b423b849910f5198605e803907060d4c19780a111da2384246805d120a23e4215804b0092013432f866111d229cc47a886110661b4c66284e090c323e4430890100ba02b405088ed085600d405e833511fa1da446a8bdb0e212a5e05087170e2620cc3b44a7381421b4436e88fd11ca02c626280b08cc314bc2768abb0ae5017605688f910c2240454b88fd00ba0bec38b405d91f202b44308901152e23f42f58a730c6a0284476849714d623c401a88d90856012c024804d05222b7c47a805d119217e46f38ee680bb0284476805d03be093c375885b10be31043bb8de5060e19845a7c15316a52b7e2f580a111da125c01a88d9085602f419a865d11aa23945238da491ab17ac46a4a9790662d52539c0a111da00d446c88f90856125c36b88f50cba1a344238bb3154a314c6d288e4815b23e454b88fd015a1b6405e85eb014223b424b842b066a239436b88f511ab2b7c1b18b4e815b23e454b88fd0bd618bc05088ed085600d446c890511aa197c47280ad14e52a5e367862f014230cc4764035814223b401a8a97184218bc7818c3391f210ac36988e511aa1b442ea88f4984300d453588f100da01ac61086070eb61ae2610c035106623e443089010ea21c4260acab91cc12fde53588f100da01ac6194a978d9e00d2466ca9711f100d660a8901163e2fdc5c788cd189a00d260ac035171e233447e82fb1de500d653588f1171e233447e80bd006e00e448280350b563c0c47c86570bd6197c1578a730456083201ac8fd120a02844768a6b11e22e3c46684970d761afc48088e1055e3b8c38c875511f217ac01a8873154a3c3437588c904562a125e9c52f09e215ca01ac0a111da00d465488e494e7028447684970c5e3c0c47c842b0d1a0f5e53986ea817b0f5c47280bd14d623c42d6862f1e0623e45e988fd0bd6308447a8c15183e3c14464885b18823c2260acbd3182a23f2610ca6b11e202f42d68f0311f22f4c47e85eb014223b4215862f07ae23940258049009a19743468f07108d2f4e41083d787ae23d43688bd291ab23e405088d511d92f4e05088ed14d623c405e85ad1e0623e4215862f07ae23d447e85eb0dae2356482865f19910f5e05e8a6b11e2028447685ad0c5e3c0c47c812d8856175432e8bf918a502f653588f10b92235447280bd11fa181c30785f511f2232447a8c2106c60284476842b0902017429a8663148a206442187e71af215e4348868d07260e2c0ef83d7003e1db42df8d6314a604b443a8726817b23542e48a6b11e202f42fc85f311f23b5446480370302028447688e509023c3c31989011e1a214c53a8ca917a53c3e58f89011e12211c5528f0d8dd61afc115824f04a6238446c88c5055e380276ac5c911aa02f453588f10bf223242f988f9014223b447284810b6618bc36088cd1e12211c55286eb0d7e08ac1298ed511c13c2605088ed19de2f4e36b8904952f2404430c633163d02f646a88e50b9223d443088f9152e02f45328c52817b0284476842b11ca0d8c24088530fce1bac35f83930456238436088cd16ba37f405e88c4952f2184026804b009229ac47886e50706188c0be8ee690c3235447288f506c6028447684810b9229ac478860b11922184468823d152e1baa430c5c911aa) (ReplayFast.packedGroup 6 0x1c541598a8a9e8b115c45a80909e8716142bf845286ef0ddc00d4f418d7a280279fc4410b3d3c2e0e886b49dc712747854dc38e223b8c6e14f3d800a001c4084f3b8d6e1abc0e281f89e1717c47854f398ce21d2439c4f37823605c279ac007000a21fa799c5ed127500963bd80249547126c2f68aa31b393cc61f6804096ab2d542ce859b093e04840494f2f837a06ec0e081fc9e5b01041a884529e57094c00f86eb155a031201ac24f03be00d43754f0b84a63c2a794cc5b08b107ee0e081fa86f310241bc4f27896a2fd422a4f2582fe36542d94aa395461baa791cabb0aed3c864fd89f913a6280478fc66318093c761398323064a07c408e80409e3719a417d4f198112083a354c6a90d42073278bc2ad0556010278ac3eb00813c4e297848516f53c462888ee49e1f095c6ca4f0d9e12243c11c890a9e13094411f89629bc7167c6f185949e0f2cac7718f058e261c4428c8afa9e070abc1068713159a07241f686549deb19a476b4d9d83be3672776c7150e223b8e3248afa9db3144472f4ed589e236c2766c1710b2d0a7614e829b00813ae638b8eb785523ad615380409d671c5438882a915153abe3088aaa9d570ed43c04d039516340a753ce6f16563a8e1538c7a9cdf1cf46a74e4d841a2f741094d638ea6358a719c3630a7a26b270fc53d1d5d37de11a8e2e9beb1b0c36389549ba3374449c85db13f137462e685e7127537364f984ed13cd004e0098eaa9b4b004c7594d9580263ad26bcc0131d71358e0098ea69a9f004c751400180260002682c0131be934060098df694bf004c52f4afb80262bea545c01315152be60098af89523004c548431980260c62178c01305e133760098d4e9173004c45c4b1780262c5a40ac0131029333e0098d04800b004c00240078026001a451c013114531ee0098c7a8ca7004c3294c79802631e262ec01318b92cae0098b2a9587004c5614b2d80262cb258dc0131635228600988a094f7004c53d4b1d80262c723c6c0130f1929860098a6094bb004c52e4029802600a2015c01300550106009804099930a3414381431cdd331600985090a0a010263fc52b1661319608d8e0098c7094424586ea88df121c2374c25811a309262cc01315f61c4c629c1c90425313e0098007102d3136009855f0ac2318a625c01318f6195a622c01302fa379c2d883eb1d6930d650782c9134130ce5328b709863198c2ea8c7e985b16642ce83e5088130ae0098eb6984b004c700821114be071c09182be9847072c0e482149843004c020878d077e138260bc013000e1fca606c01315f6190c5674bf785922694648898e88cb36542324bf58026143c289804097e314142734bdb85921c9a5e6c013000a001c3e84b8784e61b444ab86d3129e2e1c4a586190e021d444ae86c312aa2e5c5d8c6c512992e5e009834f1aae16b42d888b507da07240204b878d9e257c5b7895906c6198c2ea85b9002609cc367895f16de25643318a5310ea2e1c380860f12aa1b0c4ae8b8f12a61b244a6851108a61c4438a83eb14f52e3e41a8791090214d45984b878eba2d944a94b718bba16f25b7c2730eb63932233c36309123154581846691bb050446e4b578b321a942cb4b55823205c25a9c14b028613925a3c0f505192c7e30b883295bf255456ec6c312b9109e11f8944866f109c19b838a956f05bc2ce4a978296166a546c29f128d29ce60b8a6b802606d40144a6984ee3382522c0a3009d241607c804e92030f2c21748fd82a6344247cc9590cbe257a47ac66917a923c604e8dfc91db184c25e83a691cb11e45c348e18d96261a46ec07301fd236600980051ba123564ac865d12ad13d666789c109ea277a468c3df0785233620383db088523260a68cac82ef05d40bb8119004e038219cc4790b960d8c19c842b1b2a2cc2462c013000e0014420487b875a0ebc1f1835890c3009c0df4833804e06f2410c1d70fdb004c66e467d81ce0a3a17ec48905f911b6127846c8cf708dc77440bd893602f2330c01302260102290c67b00b219f228ec51d007a148217ec23505f911b624d8d00883f121c46a42fb8bb23b620c6c65d0709056e030815a817b094461240b18902107a057c6451b9902b62f88c3081430974719406d893e36ba035c6cf151901a62078b70809b01cc057404b8026001400388948093004c002800710d100e60098ab6806b388c42d4013809a012c02480131ad229ac478803511ba00e447e8c4f172d019e14f871480bb06540de4039809a012c02480131dcd00de1a784588027004c01b88fd00ba232401c824f11b100e601b88fd002600e402ec013045600d446e8a6b11e201ac033817d0c2206fa01cc8c9047a316201bca6b11e200d446e860d006e236453480b0806f2d1c46480130daa08d4468401394d623c401a88dd006e004c46c8a69120218340c64037806e29ac478803511ba182447c85f711ea197401b88fd0b9202b453588f1006a2374375885b14a617dc616403791fa00d446e8a6b11e200dc4828039069e2dba01cc0a111da01744728535015a29ac47885ad017a3c0c3758bd111f100de47e805d0026236453588f1006a2374050806d00d601a4033803700721fb41d885ad1e06195c77982af1dc61d042648267065502c60c6890080bb2ec422e8bdb006a23745358d9311e1004e17d88fd0da6))) (q (q (ReplayFast.packedGroup 6 0xaec82fc1cd008141264dd847b13b93a1e4dd8a0f13ba3a1c5044cd58d7e3352823d00d104a411c179501b942626dc4ec8a05187e0d8c5da8b689fb318cc50748258e6e20927e2c9bd12ce26a44e2891308ce271a7c4c6c510dd35364cb8993133e31544d04af5a04a263a412c6db09ca13840a18c5b00b20bb2185c2c5066a172480d900d06163d9c07e828301ea1c5c56584e10a523f1416982d71fb23e2481c85491e7a001c46287f70da2353402588250cd22bd281cc567118210642058341068a010436886ed1b8a3e9c30f8df51fb705e47dd4f898a523e227ecc5591fb13f1680d830b1ece03f456584e10a520a0c38b80f5201a0b1419a85c91f8a40e417a888b00b207440288341068a01040e6904920aa1b447ed861f20bb05e48094fdb8b9218540c28e0318661c8c4398bbb1fb626944ed89770cf6248a82acf871fa941262a386dd20761b4c3b286b50c3540e617490271fb13f161738fc49fb3001c7ec4fc58daa14a41628f89866a4152565cc5b065e014a185d01b201a2b2c38b8f670e223fd41858d8f0746366c27087310b0a0bcc82482ee9597403481c8f8915960bdc82385291fce0b1419a85c91f8a402a828cd9b09c12b2e16283350b921b7c36a8acaa09b4144271504b8cd2255a7c4d01b201a40e482682f703b2411c7c481d12095416e4bc823312bd416600380051fb33dcc4624f899f1240e480d900d209a0bdc02c81d903a241642278fd8a0b3403482950578d8222b282acfc30e4621cc4148f8713fa3534508504d8daa41027c4d0392036403417982ef209a1b547c486df0c3637d41d1834108aa021c028504980b24122829cf6720a33fd422a504f9bea263a826d01b201a40e417981d903a2411c17780592092412e8258f671fea36da825c5830b0a1ad2824c6e10acd403602b900ca08f016462d84e09fb340ec35a8fd90df20c2c107900ea08b1b044a350438cd2281a81cc737207141064c3903f8d7a263281ec26b041d40ee1d083e3087d40e680d8f6702863fd427083dd065e0d5481bc3a308a940d63348c0aa06712344e850319ee62102817c007000a39a4627501ba0360af42738283205b1c5c7c0502b942640a677a8a04945728ac4ba822d134528ae5108a2aa04f157c27050258d8a25fa80dcf8120362c5c811c30b0e2d40863aa86b4a0370af42708f8120360bbc36a8ceca03f39ac38b4ced99da407636486bf13f9406e39887109feb01c47fa50199fee263a7cbcf9714213e767fb8f9ca02f263c363894695972b2c7e186bd1da540560c18212857f00f401f82bea02737d47da5011940626d44b9891f1c22275a233c09d08cd403e7f58a110d822572806c14b0286316c271500783be26727f3cb25200e27fa7e2cfe71f8a2092805ca0120131b0c50a50078c622832769c9f91da630fa802c967132a270c4e389c51262400e32f8bd4a00334643754fff8e461c847d586631f5d3ff636689c89ff726347fcc6bf12fd2b2e5658a129fef1b0c4c34ff5822603fa7f9c5c912fa26444c08989130a3fc61b18b8f16d13fbe4ab894f12a6257c4ac894b171e3f927f6ca27136e276424089f29fd71b1c35d895a9fd3285477a8a069fcf168c4c3441f8856107a416cc55105a31d27f2c957129e31544a5409581c2038c08c80949fc73bd44e24fe194f61c5a7efcf171fbb09541064f819f023e727edc829176635345b54c339376250c50a8a0113ba28241b18d4d186620925b5c9d313f22dac4d84f878d763e1a7ecc311061a1ad27ebc2671c013f564fe8fd38d862842565c9fd140a284461f8acb1a993f4653a8c3f1f5e1c8a7e7c66913f13f363a385949f97346c3754fc993723c6c4ed4fc78d7e27327e2ca750e453f0e7a08a129f8307e43b286b49f7f016402b820d0426024c6ed825905e93e9e4dc8fa714193ef64e989f918aa26c27ddc26d04193ee63618a009f6f1b0c4fd4fb593fe3ece365895c9f6328544ed853513e93e367c689d29f5f27bc29a89d49f5b2804365895e9f57283c4eb853513e13e7e7cf89dc9f5328244cf89ef13aa24ec48e8ca91a6236727d3ca1513b627d45038fa5971e31527d1ca0f1dea280a7d0ca0306c626d27cfc9bb141e28240c689249f3b27fc36489ca9f333e645088f9b8d7e272a7ccc6bb1f2f1b144e44f9593b214d44f94f93943a27f27c8c9fb0d7a282a7c7c7170e220a7c3b44f8d8a6a27b27c5c20d042609ac0494f8994223e1e35e89fe9f0b27647c1c6bd13a53e0636186c513853dfe7bf8f81122612144e04f8188f211fc48c4f7f93a226f424889149efb1b144de4f7b8d7e25327bcc6bd12a93dde61f804a9eeb03d408f828c9ee71b0c3fb414198562d1a039c14100e602d255bc75f156d3dc63048ac89edf05f413282149b6b20e441748a18eae36d44504f6d8aa6153c79e4dc98ebe37227b5c3e307d2167a7b4c1f70bfe06f273bc2b51ced3d9e7048c5b09cd3d962838cdd0e222a2c08a811f1e53382479484e69ec70cfc1d583db06653d860208f171e313d7e1f48f16961310f45844f5d8c1631127adc52b090611827acc4b11e953d5e2528eca9eab12947a9808d08aa0fa463d8afb112f05e410a47cf82ae056444b42cf8f9e0b3a7a9c08d10f923f647e83049ea325bc31889729e9f125c1eb8b609e9b1cf47834f4b8bee2e5a7a4ca6f1e8f) (ReplayFast.packedGroup 6 0x424e369837ca0ff0aec1f48a6305de0d642288507202630ac37a820ea037181c309835494c70bbc15d83e914c60cbc1968fbf219616a41a190d10f1a14041538cdd2186001c80d844721264324397841aa037298c1778fbf219616a415d90d10f1a0a9c861800706920d0c196832f058a17242f98b1d16ee0a0c17a855920fe42a480d50d194c6432c867c3491f31430e0e881cc850713a414181cd0d56430a866c12120c641c2865c2bb213233b2864c2e90abe001a863c96f04662552862ca1906f5430e35481cd1e161a7420d800688e70bbc15d83e900b2014407e807508e63062860c05900aa159c60c8050a17b014417a50b983ea073285bc05920763c2a844c04d08e93efe0a5908894c70bbc15d8a631f7e11441f485a920c64286283900e9f7f0aec84c8a6385760bbc2e48b21164616a42fb860914c63efc2808f989f7f428416290a9142628147df8a0aa1430fa446e8d790a4e00041888768a1071e341538cdc94c70aec5908b230c1218441d085a914c60bbc1f490830a96140483882d705ce30ac6bc821305021cb4069859ca12b30ac146508385d20b5c0ff908320e21e3415381cca1070fa446e85270e5a0002618c95f12b2255c4a58c31129d38464c289611322251c4be89891302243429a84811c21298e2258a628e6f2d944c0437ba1362722177d0830b520aec1f4837b029642541a183490e6e428436990b70a92140c2808007008207440e690710daa3c5c17750b78bea3fca58dc751163542c64e690ab8d9a257a850d083212a0d247fd509d8a06010284ac2bb2106428427e834f0e6e42542fa86d31fe5425615d90b721411cde39b837aa12742ac3b4437b8576424c1bd506da0da1b144dc89db140e28346188a14a0db26a44e389bd139a2714618c3631861297e109820d04b2024a46ec1210246084a1bdd08305760fa485084fd069e14242258507217242f483685f514be42541bd88dd1fe5297e2fa834f0b520b1452f8ff311ba0d7484e89b9140e28346188a14a13b2644363895912ae30c44a54a5f94be4272836c50708a20d3c2d483e920da188c86090b105dd425602b9094a183403c85fc257042141b628384510b521b7c83682eea17b0aec85085072106181c85750bb8d76263285cd0a10d9e0aec85bc507215d42c6858900ea16b260404e890c9fcb3f944ac50b39372276c5038c55141942c678b8f6ea15f2634856c6bb131d428684185a921420aea855c315039942a63608f7aa14f0c3c188859ca14b125423e8914a1430fa46008ffaa1371b344ad50918e822c6a551c2511545422e12c8210a10b051c0a18075009d420e15d908509fa4244845814b2136428484150a39bea3e9a850c6d32135427e78b820e9e170764785508ba1220aec8428507058a172484d908b0682184c30c86012026427413488ab2045427636a82eea1170aec1f48d9b21160d5284dc2bb210a42662839054a117002484550978eb6371246ec8dd0dc211d462d8147212b016417b48dd88ea2374274509380120cbc8455091a10a0aec283908f8d9e4152846c9f50906276a845d08109d1422602b814318b613a2843c6cf2081421615d82bd164200248408f810a0213a40a5873719da1b4c841c56700b21b5417b502183ea4082840c117028603fa831cc2b042540de3638958a01b001471c4f7989c213946cd8ff5206d38b63608f78953f25bc11f891a86171af44c342bb85760c2c38b8283054e0aa402083dd09cd0c2e18582bb058a172454f83491ece414c07e87371c72181c2fa9022953f0c2c2d482bb210240342e48a9f0c0e17d4307860d20ce38b436a82f5192241c2811c811001622547dfca4b1f2f2ed461f4e2d984e0b5c8138049000e23140258c170016292c6eec1df0cba18cc6ee4a9f861616a415d9081201a0b142e4902320c60b4484190530a5241ec5658e2d000e0d1c2738549050603d450d8fbf008207340f88f9720de2a7c8005083a0a6156400380051c59418e811900d20c60bd2840c05903a2316c61384e700a20a0c07a834720bd418e831900ea0f700142088c26a0c716a481190530a5241fc831834d20f5418e3709067184e205c36f9062a0ff0d1c83dc2231af1418e408887f101a3c6c44a5053949e413656584e0a047403417490230abe313400380051ce1408e174900d149e2b2c8138007061339c462742bb85760c24811871086134034185906306120d3c83d86d505ee016462d904d0da6159c2599052a09b17d482686d309663fca83dc30b06120d441a49063057640342d4907b05ee0144807907d9e2e2f8283dc30b06120d4415d85a9201e297e12a8a5f04190c2683182bb201a0c2c2d4906b05ee016462d830909cd41e659f8a06a0ef285483ac6c513990c267fa830920e141ce1178772a0e341c44e586cd12b941c63638bb0a0df285435d8a12a0db0c248074ebd9d7a2622835c6d51f3141a6243847d1351412682489cca0cf0f741978352a0cb2624331898aa0c70aec806830b0b52418c1a88f671fea1b3c823900ea0c71b3c7cc506193e2292c4f750479e2e084a412c007000a3e2446242bba01a209417782f300b2316c82382bb0e22139c7fa86e10dda159c2c28d8f1ff50aee806882505e6016462d81d105de0c2c2d48af506920d4402890610446139c10880f30575418604380850577)) (q (ReplayFast.packedGroup 6 0xd1475a81850c0e40cc80951438d86263a867c29d050d430e3c78bf6a03f39ac8614eb590160cbc0048eb5219e139c6b9901ea28326a424b89c0996732cc4b3510ba2161c7a89fc9c913b243161b1847b18093ad6405832f09ce03d4867913f1d6a1e148624eb58e2e0d1475a513f868e3ad438b513d8e462e1461a513b92ea0b244d15139933a2bbc4b751378d863fa289ac493135d06ae0d581cca19f202c8679054946328c411c823d1259412620584190d693a1e4ac86cd138d39b68248e869017298c8298e6d2242202a621cc430e3d2dae4e989b114022dac5c789eca2672e3c1fc480b94c60d5c6a38c27101544c6839871e94a319e43a48a509cdb298c1ab90531a8e39b2897c4e109ca0f7407a80409cdb309c7364caf970a197c6574fa99412280c5fb8fa8835706ac0ed512d941a197c50a4c35986a25ca265c75f09952fde4cf82c912e11316875896886af298c0c284c506ae298c3c28bf7225a44bc1d18d9b184e40c2897ca6306ae2fdc896878508aa021c8184ed392de26741648ed2a25b16a41a886f51af1448e14c8fd6a0830b24639c63713392fde1ab8a630f0a061482a835120650d5e531818506ae13161f4903286af298c0c2904117ee0e8c37f83570de6131237fc46b09c10d5e5fb83a306ae16a453181852082309c89186ff098231ca895c21301b208325fbca63030a4104613878517ee40c2889c9d51266265c47a8968a0db2714498899511ea259a703c0fb0a9a138a5fbca63030a410461385a92246181c2fa860f0c1a3004648802d007a2fdc36a84e11ae61b4c37a8e07166a31ca5fbcc910f0a1b3c88986d520ee41b489482c917ee1b144ca512992ce1b144bb4fc19766292a6edcddb00a21a0a6edc0511f8112a614c8ddb09513f362a58fcca247298c3c28f98a0830f74819cc2b050d298e82082bf2246298c38887170df21d448198c7705760d62819d04122460afc53187110df21c5c57d83dd206643246c75033a2460afc53190410e221d443a6903306ae1b543008619132240143648986a24f1b244e64b218d96251a53cc05914f11cde590873718e219a47d7511d8dea44740e3820ea24b2c8438f5123a0320afe82082bf2246141c7b286f922321152891c2bf2082183459191218dda1c42208c5bb13a90afe82085a9057e1044228911d202d447e363898ea23b1bd41085011936a275c4ac891f0912404288cd0c91ece316c2cbc0571fe9104680b82bf06a216a4208907d0fa1104615f9041082235cc88c4411a08240cc2d486070bea0afc2e48c5b00ae104420386d30b2e113c37f82108b2f1154765808f02e2165c88dc99120e62c8439b51199ece3fd43798454857f41042d48c010c1a419c59185a9057e41c430690670b5209a48648210857f0afc83890c9042523864708946a0671b3c8204c6d98da261a69bcd37135640cc4de50dba1b6281a88bc213041a09bc0495041a08242bc4c685071ff1445683e8816a083263482090af0e2e3fe41a88afb2089444e2a384e0a2231aac194507fa0fe373c24589aaa21f12d4765510d8fda2364114510b8cd226225f6cf1717d92c865908872a2133e545095065a0ca1c7a883c6c5131d44165c2898a8e6f1cdc4c2510381163c9a880c1e7039943fe4c28535130143f612b820c8583070c16050fb9e4e0a0287cc4e509ce157c62d50f793de0fe44d750f593aa2e4448e50a5a14a27644e4847f1241429685289bd0916244a879c74721c143c61b1885b21df294c5b850ed84f60372875c965166225c2874ca4b1389439e4e289bd1382367c4d44e73823e39ca872c083208d349e69388eaa1c703cc56550e198b643442af8738a00f401c49c50df850222a286ec96f0d7a25d286dc4f713dd4366119824b121524164828472a1af05e4106406f80de005a86ac7630b3604e40b850d38d8625ba15dc2bb1ece424c22a50d18826316a866c9fd0d96256a865c97b05922582864c4e12126139a861cff5042543064ed8a07166226e285bcf671b1e424e0a28ff4a0ff24542438910a0bb27cc4908491139128865108a2b1289221607288ab110a03827bcc4e105760af2734c19303b52c865d98ebc94c7141c5904a5183de1ad2239c00501fd0bbe27e8b20857713847bc805718b50a0e0028e68830b172416282bb07d20bbc5318473065e0cb47df81850b520d0c1a486070bea183c36a86cf0a420a0c01d8a51000e0bd464f829b1922149c2a4841b083a07340ee86d320ba41cc3908bb520fd41ce32f9072a0ff1c8443a8c410d22280c4da83f913ad41ce3348a02a0bb41cc4af4a51a18630ac153907085071e348668040830b0bbc2398a6305760fa452884510a0e33141a081850da2187c82e9063202506161778a630576294436a8cc508a213f47df86150d9e41fc17a829b0506061481cc269041d0a0e15d8a51198a0bbc53184730daa3efc197832d0d9e13f483f82f505361b4c2838509001240e4141507f8dda42da528c2ef14c60aec5288f8117530a9c376871294a31e347c0447385760fa4531901b05de41fc2d48c01198a3efc36786d508e60bd414d8a510b920b142fa86d5198a0bd414d84fd0c1a111c8498ba9218141ce50489bb141e25e44ee894306c6197483950c18a42106c60c902288e70bbc53182bb07d241fc2d48c010d9e114427e84732181) (ReplayFast.packedGroup 6 0x5fc104835b0a4e205c7e4906d998a3e621adc17d0c4605fc83985c920da0b143908873154a149c1ad8cf919aa0234827ccc508b10d6e23b835b09ca138407a8041077e0f6c00d800d07510d6e23b835b09ba3314714904ea0db05fc5688cd50d76331422c884109ca13841df8660a09f286c697836d066540a650289b71416284462a8c7513b2151c4f94fc989ca138407a83bf00813a0622c8e8108a5290652080529ec3099c7b04c4f800a313a71cc007000a3cd4243880c9c5313fc84e4209a0de082429486090b9238e481485291c521aec7e45029940a26dc4ec8669181330241fc501b89fa114a71cc2090a52182430581850b92151c8078f991ea622cc8148f530a5233e44298a750e3e19a4714c6bb140d33e637586bb1282094c4914209a0de33e47cc8609030a08248078e291a8b114c22c808d099908267cc8185201e149c7148e3909ca138422c82091a893e760bf90629c7338a427284e108b216cc0bf8661077e2252714ccc50ec305fc2d9420999f218247cc8185201e3d4c45985c90dc2182c68586eb10a629d48078c3f058a0824293c0fd06b6293a104cf99030a3d4c67c860b0b6605fc66284e509c2116407a8c8f0a4e082410587609bb7071c6624cf99f32061427e8a81149e13842298459096a35bc6a28cf920dd35162d9817f0cc20efc40b4cf98c12182c2e486bb140e25044dc89231c52094c5ec4c338782014a5d4c3c1000d298e8a0848f2269187e46e8a5e8a4f05fc02083bd077e0f6c6ed435b89d20f7c84a43579a8a0a1a184c1c7058507fe53b8c3e830b03fc36881850dae03fa0d5c8c50d76313a0c2c1ab030a141c7fd81ab030a141c67681ab030a1e3415385070a02143407f83e90b5217cc2fb8cdd06a61da400484a91801061682a81ab030a3e641a48a6318663e641a48a630a4e13a407e8e3881ff0c2436781ff0612187c1ab81ab07d203fc1ad861917521b544c386c920da27325d4c1ab061207fc5d4878c86130d5c07f8cec857f19e439c41ff86ae3e0407fcf9d0d9e06ac80d850106ae0c2415f83430a4e3e74286832f09d21b4c1f48cf90c3e183c00480ff00aa07fc3c685a9039a2bec7f7903b8d9a25fa80dc35706122bd27dac6f30dda30b27cec35706123fea75ac991131225ec5a589609b8f00b4876437d9b8e0102184c3090d9e0df40d5878d030a0a9c1434c01a1520dea354c9c1085626a2184c5a906ae149c0d583e9061218346009067001213a408b8041074241c415386ed19b90e86615911686131aa42d483570a4e06ac1f4818506fa1e342868501054e33743b491011f3a0e641d085211d6a0d0c60c83089f3b419c1a98447065a1484274841b01f6001a75ac41b186713741474309809e0c2239bc58f064d1aa630385a906ae149c0d583e90c12419c274811700820df415386a919b90df67cc835786ae1b3c1ab81ab06fa1b4c27e87370a0e17246198a6306823e9c747c6c3228d30ce1ab81ab07d20df436984fd0e6e141c0c2903321460a3c1a08e8e86fb0d5c0d584fd0e6e112c29383e9030a17243068349088e298c14780fd09ba03ec69780510a420df420d8f3d0096377c79a90732266203239bc3570a4e06ac1f486070da6406c00486130c2a366c27e8507198a14240c283350b9213a461980ff00ae015481d8683212e264436a873698671b5475a903318663b4c3618fb49d6b1d6c0fa829d064e0c8c13a8c8e9d1f03f48184e89934a281c5a589769a5f006c00b847486af06ac28390550356141c1a48357201d33e6303861306b5149e89086d30a4d319e7db8a0c8a4f44843678526962f274c365894e8beb3a244ab4527a24206ac26d81850a4e17d414788e10dda0002405cc67129a1b244aa461f8ea22c5a2fac1ab0a4e141c82791210a5217242fa860d1cda41cc89281ab09b606141474527a24206ac1f48185101634bc30f83590a4e3a3c7ce461f9a5e06ac405904f224217242848eb50682187c67c514796d627e2697c80b035613f47c0480ba09e448429491471a5e06ac26d81850692202a8a3d1210c1a17d482781ab0a520fa40c285c909fa140c2a4854d06a6001c736913110e62ecc75e860f228d45463618ed2a09f06ac890860707d2184c1ad8507198a114426d8185051e4474827514f8d7e271a890c1ab229e06148908ffb0f1a136c153828aa29f44847cc514d81be0a028a5c497137144860d585071d6a0d2482a4eb58356136c0c2880b851e298a0d5c80b1d6a44840d5832f09c13fce25d8eca835706ac4058ff315e94516134820c9fe70d2480c4f9d9f3a17d41a18ff299f33f9c4c88981131625f467c8984a0c310643404fdb8a92153400341ab9d6a1b3c0d5880b065e35cc8a28eb51fb6016436985669fb70cbc27380f51ae614a400385591a5e187e1a48341068a010436890a30c3e30ac7ed4ed18d8626c2697c6d120ee44c4439887718363e042e48bb320c23b445018d2f138a436c5e441ab90160cbc6b98549000e061475a86cf09ce03d48a281ab2296183c7c0514b865e35cc2a480070d9e139c07a8f81228f17d41a386d50a42064c02081db03cb070c14341ab86920d041a28041228e180c0f28521035630ac80951478da2187a880c29d220201028a2ceb5228e3ad48a291498c0e40628a2ceb5228a451e3a68710a28b3ad43038f811016))))) (q (q (q (ReplayFast.packedGroup 6 0x129c370804ca34305e4020519f858a3b028cec9f50936248a8cdd187198946667a991911ebe3f5a8cbc4ff086e16528cac6c313b5317662e8710a3270b4c71f519189723b2a8c4c7150d421c5a102c20504123f0a8b9c4df051d35260a58d489e53141c59587111586317408a8f289bbf001c6ef5147853a0b4c19341b784ca05e40db42058b9245cc5029147230a46442839173040a185c10484e105e2366c350898d0a0e139422c807123121c5a8c8c20919d946261539188a31f309c437518d80ca01842bd518b80ca017c4718363072546267e4881697db00fc150817917da43f483651878542435a7cac0530785008601083948f8309c40b7832a8c431d7c0b38a82828305040204205a30a0814325878d0d4245cc6a7898c840b45cc4c69173140a19a48c28185127e082431091870a0e2cb43c2901b1b22256c7ca8da70e3e1f041025187a2e628142e48ef5230a2c74104917313922814334918513fa24fc4d18bd512ea426c6e186e1221146161049054a307224c627466f8cde0d942dc518185ca0b8c627517f80c2018c1824c17800a305a8bec43907dd45ee57d8716a03712c480d5173a2e608247c38ced0d7a141c78386a122f31e144c34dc38a021d4c6e15177858a3b044c35175853e1c628b9c2091c59081628384590e2e01dc10251718ea61c628b7c139022205c28b1c459097235ba74ec4fd1d39454e36189f89e4b127c2294ef786da006a75ac03f1e4931d61278251120d0d6e0438458841331d475a899118ea284c1ad8b5504122a2c327904f1f8d3ad68a98c759dee263475a835b16aa458c8b78c7502fa43f415b8a8b0b6545be12a82af041a169c8b2c17f0f1a1c5a63aceb522c60d6c5aa85c922de21cc5528c75151619342d3864f0dc2413c6ca822b04b242943754c7598ea188c77b9164a2df3ad48b18c7520e63bdc1ad8b550b92442c294916f0c5e2a2c32685a70c9e1b8428682b7209e3654109822b04b2044c85284e30dd60ecc8b6516f9dee31d4311916322cb0d6c8b28afb0a161c443b48da11ff145b689f8854a2d72ecc8b4c6c11fc9459e3609023124d3ad677b8eb51319459638b8cdd0a021da275ad1631dee0d6c5aa85c91d6a2a2c327904f1ff13ad68b28717055e3ad28b2c7610f19458e77b9044a2c308fc4844ef786b6082454582a9168d32de41e887498eb0d6c65b864304122c7430485c922c63ad48b085c90c16182458e892b12f631d477b516386b6190c104898ca2c31b847f64eb59d7a2ed475a4cb78c86140465b44a78a8e129c23a515f897228da8aec923093633e2052c0a5002d456e23b8a1b146e22ba8acc089042943568138cc51b3142ee4a5823312c941ee4a6823312cd413e047904ea0470924129890886b70d6c811898ea05313f4887502386b642ea63ac85b14a625f44c4866907f21b844c04b558b4a03fa254c7230e3e30d43318bf686b741ec10485a70b4a18bc2e4900f09521b845aa861118ea00f41f083ed07ce0d6c49f902304aa2b6a811ca131416268c0ef8caf0a52408c7ca435b9f32368422c808d09c222bc67c852910a629d4898835aa04743542714c75985635e4111828696ab1b84311906f1e1e0f841f68b55205213825aac4e10a5244c44398bb30dff1aec85944a9a01e41ec10485a70b4a17245aa861118ea408c32b803d07c20fb461386ff0951408e14c829b1dbe0b1416a82d3204629040034c7598ea0a847268f9896ab403c83d82090b4e16942e4862316aa31d632b83e107da3e6437fc4530dfe1b8a5aacc8d0ec600fc01d8f250542418c115826b1dbe0a1c1468093058a03ec17a80590dc611048ad8b5522b227cc5028a0b142628444db8c3f17f631d28adc4db08d6114a8acc76316aa22cc375885314ea41bc8abd0730e410a6e14d8286a05314a45058a13170a21cc43a8bb3188240a28aacbb318a944fe41c862ca27721cc5d990b30d8e3f9289ad0730c5943563b18595097e435283dc2090c8a194c07a9095201d41b689d8a12a04f331427241aba0da082481382e905d606ac83d8a4e835730cc0d55027830a16cc807906d050e30ac104828f01fa03ec61986db0c16064c0d5867900a2076c1df86ab1ba930ce6199026a203136c14750ed93720d8c4ed46b58cee1ad2836c1850b66403c0bf906ca107420c3884e2b854e1e32104d135220241cc10481850b9216cc7158a0521da18440bd89b70f1a1c447c78717055201048ab8817149e3d0c2948547227d43b67158209030a16cc84e91010c4643b47c7878d038e337476f876922aa205a876d09d0a021c5c15381809c5708240c285b3213a4404876817b0f1a1c447c78717055201048ab8e2b149e3d0c85451579f920efc2c38dd4a2ab06040e38edf14820d5c16a82d3000d454e8908a12a28f14a477a5141858a0a3a880d101226b082450981850b664274890c6c112bd440610481850b6642746b18b1d0c12182c2e49101140a24fc4db89a312b619a46d38b6712ea1b847ca8c0913b12d9e5b38b3ea203182c876c209030a16cc84e8181038e1c5c851c507215142763c2817f0f19425e615828884130824837435b9412000c5074209a01e082483985c906b614a4898887317662a9484b85bb1409425e10481850b6605f4311817f0b9233546d08cc508b236440468a2919f10d6e80781850b66) (q (ReplayFast.packedGroup 6 0x26144c0892b246714d4918c5d71de90bc657a82f115ea0ce4285850d18da2a2c57c5005a00a2732917caf523fa420a916c6b9193a10fa70cc5351c3148ae8ed864315f132ae65589bca45348a42ee85d5127948a64da85d7125d489e0be81bf037607ac0ca522582fa43f2911c5d70b7529a62618a68a443130490d521f82fa09b40df81bb03da065290ec4c104de1c0290dc2770e01486627284e91c52419c32385aca42f297432981c10d7134b65dd82189107315c3e7484f8f7a213a207c883138d0bbe3ac84bd0e020bbc53943318eba130469642bd857a0e9c198840f070148561ae841d074d2c26365895685df1d6421e8b090b2a036c6fc83af065a0bba539c759087a16742ca811d02e2015c02a8a7316d9484e2ea89b0a42327d436189ec9947328c4e1520f8d8e257a906c1c70081024e0388113012523d64f689f7126e266c47a896c96ab0e041d549058bba24e237ccfb121810ce64828b55067222e428386f908aa4464229520b8e221c54904cc772407072c32a4339920a1b3c19c45bf8a161e3457d81c90e250ce64828b55067216fc3a7850116fa1c44545811509c916fe5aa890506721b4c58d86070c1e18342e4898b131226443318981125625f44c2897b06c616fa900c9a90d9a252a80cd073203221cc87f913ca3ff33748ed8afa86730ce4841d03b128d0ce65aa89050b92420c90091ff0c32480c19c8988a3ff47fc4c450838e9e14045be871115f60f8484152038da6241219ccb6b224e26044bf897d130a14d419c51ff920a2d548fe9203131647fc903d1fd0ea248161348f02a4071b544825201920a2d548fe898aa3ff26444c3892b12c2400c4bd51fd8e9a39dc3c68eec848f08bc123890aa3f723640028094985b1d74260816f04ea30b402b8b34a3f30db469751e383aa06528a4ca0d0cc6285288dc9fb0cc628025aac9050d9e2d5280ccbb323c610425aac90515ea40645aa91f722921724369911a8733006c0298398a3ef13f48fac4b308a5220e8fa89a88b7f10ac0ef88830b7d47d64e0882d13792b5656a85b88ddb183437a86ed0de63ad471484e123e7165420383db088147c60e081c3042546fe00291be910b023413784bb110947be04684bb1d96447466251118eb2184c30a802d04ea05bc26080e30b3a2cd40a39110a3db11ec2448912a3d705bc26080e3166a051c1924aed86c62bb28f4c5351a19479e825895ea3cb19a44dd4fcf9f9e28028a4d1491209478e5d983f912f9478628382f0a3b719342858710a39b473439c4e0d9c1a08228ecc22f12b52416482898ca1470b7c1708c4e9cd31e343848760920b06ac856830b16aa241470691d91ff128863668948920b42b402681ab0616424485182f109ca138451091db1cd21cb48ee8115056a2bec1008c21077a064c0ed8904a3bb1c5c54585a723b92a6622c8f7915162a6438b4e6989c21394178909116aa1cb48ef803d007603bc07982011cd230cc1e14e699cd22ea28efca8b0e2e16cc0e382b8a3b71b6c0264a21809a428c85684e50356475c18591db14520bc48488b550b92184436d8a2102fa16cc545870b23bb044c1094a2194421bac8b4c85b14a645a285fc17d217d428e856830b16aa1e343278761214642b28edc6d9009947662838fc0a3af140439f82f0a2c7458c22951d59d62259a8e9c17921f947464c4898b0c66339a8e6c4fd2389472609e814701c5427e132909ea30b07c41904283800e0a0a841c3ed09c106ae02691852392420c0d59185009a472484191cca39347244c651cf8cf20b7c39c51c9a30a01348e49083239e06ae7cc804d0a96156c841860916aa06ac3238653198a22d422c808b0999420e3219082a39f46148e491cd9f3201348e591cd21071cf484151cd8356472e323865301ea409a8e4d185009a42b4321873d1e522dd45bb878d056a42a2538ca5314e111ce272859b022304e40888472a38f05fc6628d44a38b139422c81431fe9470e39e8e6f0f1a192c75251c1939611f44ed518b91e6462c46d51bf800e1fda8dbc99d13da274c4b791b7123546f64d289f512ee276c8db8922a30b461482a8f2919d946ee4c48981166225f25bcc473000e2de28dccba9078546de0ac8e4ea30b013439e9054a09f09c41944fc189ca3fd422c4f798076413a5f6c0892079082617085610e71029e003800510dd005e0538016809b08240268fc2840b019c40a404da30a0824102861b0b9233b402689fb13f227f47168f7917da3f044394bed8a0e1e3c61f852917da3e327bcc04d041233b4102861b13fa38b42588db72036021c1a08e78809b46141048ced040a18740cb861b0b92133c35e86cb140a282c4ad8663009a27cc31882bb0ed20be47bc887110ea20e46208ebf0c7e1a3c34683f303c21f763ee83b89ef3141c3c78c3f0a5244245f6c2c51b223b047bc42bb8a0e1c5438882a515f60fac1f080ffa1921162026c6bd041233b4102861b230a141c365895b23222484502861d0962406c07f83eb15f619547b382bb234605e45f6804d13463c3c61f89d912ea46d64398bbb0cf51f763ee87bea3671f6c61f51b188aa114c8d7cd6f1ecd125624d8495138146b64a9849b121146ae4a3824b121946a625c8452a34f267c1228956a34b0a944c651a38eae2df2253c3bd077e0e021ccc44307510136814901b0732) (ReplayFast.packedGroup 6 0x3f644945195877e3ada59cc17b0b5d103e0e582c2857b3eec59c89d3137a103c8ca82bd1c1d42761a385ac96733eec2078b1b16713eee7dd840f213a0af47c052319402446c5b2509d9f76202a649cc9310e53eee20786e5027e4274648829902fe3eec303875b0d9e464c146814101fa191459485ad0d5e0d1c02986829f771b3c207909d0dca04fc64692311f762712918c40f16361b9409f909d191a1b145038a151f6228349188940a13b103c58d90709f7727044e389312466273259ccf7d13b5103e20789bd16721b144ed4b39881e26f4372813f1672427436489d28b7f1b14462440f881e2ce42df91fd1f0116fe59c840f0dca04fc7dd8f81054a1cec3898715190e16fc93b4fbb881e3eec7c04cb999722822802c9ed13e22e0c49b4fbb8dca04fc59c82a51dbe2ce42078fbb0daa40143649294a52f29947aa529593f227ec50089390bae3b4a947d0730e4d3eee372813f054a3eec0bc878d02820a343c283eb07c203ec270928f11814a4e4d3815912494a4613686191e5d4a3e67f8566881f1b3c207528d8c8a2b3a945c03d0076195a705c12d1325103e372813f167242742078607231e382c0a0518f807605fc52e4e0b8c8a16b4705918ea51330ac943c20f250b024c1464e0b8c8a382a8c7c3dd068e0fa48c7526f86c62dc27d4c6690bba302a705c5ad07ba0d1c1f48c271c1513de21c83aa881f1b9409f8b39213a1b5420790db1f5232e427b89c1132a271c49889cb0a6a18cc2eb8fd983be32ba65cc9a7142a283c4a18fd9111b197493744f7881e436c27b899b12da0b2445d888c89ef14d489e887315d2103c29a8f7f225213dc5c88cb9121d103e3b3826f0df23e9c362840f138922364fb8919111a3ffa93fc26f17b5436e307826d188932e623c853517361b144914bdb985635e4107817f0112010237cc60d197113de23c876721b613dc4d291491f622f6c4398ae90a661be4491860d04de32e293ec6c512cd42768ff82a524ea1c24286909d24ef3b7c88b52758f0a19343278140a47b16cc0c285ae96732ce44de8e0f8d9a253a652c5d51c1d2ce659c8ca524571b344ab4b398dca04fc4058b3920e248ac93a865d20e6283a59ccca51672376636689529673202c372813f24ee49f459c8873119a257a645c6c714192f6e50a8fb117b52ce65748ca5101649fc34286cf24fa254c4af84790a6a2ce46cf8461012e252c1ae860d1916175c4938dd90daa48f26ecc277004e130c6568dd9075e05dc1a6805708854a0e36a8978a5032eec7174aa186c62a82012c025018d49fe405927d12b248ac838527d8d9a329293ccc3b12ed329640586e5027e49e44398ca5138232a493b89cca4f31b9409f880b129a265493b89cd177649e293dc931048238bc4b352798daa30ec4b35277a0e249d639d8cdd99ba476e8ed8eb6994b25344e3922b194949ce1b18aa882ab05542ba52718b963bd24e1c9c30d9a2552937c5d71c4138ae3888e2b0e2549b69298d68a4d712f43068700a4d346544e95267a1a625da883c4c1166931b64a3897f18da441c932c74f23fd498e3ac84bd087a1c046d28ec8a4c31b0c4ce413f827e26328b2c6111889303632185af181a4592911c17d15eb06fc0dd81cf032904fe81d8af5027d481e04e8bac95eb251c57a82bd9636481a09fc9892076251c36a898112fe261423c897b057a14a44b0926113161b3c4c8866305921c9c4398ae917662e448dd890d027e488c495526192fe47f4883525f90e62ba459c525d84e6186438041ad897a1d643098701087a1ae42d781c1035a060290dc615243509e638086d504f137b625e8deca4b712f421e8b6f24b300a4764525780d61c0257fc7590c2610f457f524983da492292acbab19c931be35b8c6f0d61494e36388c4a4a309d42618e58827f130c01386191a2a159c0a4813f1959493e002800710192d362e5865d0c622d32915c74d0c0e48aa926c3e70885492e6888578a49318543584ac788722b1a923c5d907f13ffe38d8ffe970718c45c143198e9e0c6254cce69153142de28390b68f9f01843e74f2b893a3caa606c609181949162e783f89eab175c5254ec784d63d5273bc2a31d8d2c9e3a98e7718f23bb2450c75711422c9c53d52438c32130c90d513d8e3644f2576c48115d90e660068398863312cc18c4d5386ca354a8b1c50722c54446888833096cf09045b350b7a16e48ea795c5f11e553d3e2f58f4e98b300fc62c4e699cd247fa920c03f2065439601e90e4a233114488c43378bc20cda472c4ed11c948fe23d8b30836f07c40db50218c964082625c3ed189531fe2408c7e91db10f447651cf8e92473a91dc50708a528ae1018a2aa4730954583507f8dca41fa7b6c5511ed948d61e683b89d77114475d4ea982723aa2009c1cb002521861388860a45f01840318306a10714dc80cc1530ae9233629a878e857b1b4c36a82bc85e326144c08fa512f90af64c4922f06722bd436782f10e9e48ec841899104de262c15e8c4524690af619c8af5245e1b3c17887510e9e48ec4c8898b2472406426184e1119a0af291ec9531212251404e8b38a4771b4c36a8af505e21d3c367922f13223dfc4c28981131624344b08535194f329c65450f5a1ea25c2909c3e10ca9406680c85cb242548e684182f115ea1c243c6833918da48de0bf85aea46b))) (q (ReplayFast.packedGroup 6 0x2520c9c6d3014f0af423382bd014e12f40c981fb1cb24944309843d24b6152485381ac83f70af40c9875d014e12f492e82ef19220a64134919303f60cac107816f25090bbe15e81930eba18f483841db8eba12f492e833124b107469568922835b12f43ae9197219d064e15e80a7097a064c3ac8613087a1c0436a81d1035a498c90e854914e507461d0854d027a16720d6c2bd014e12f40c986130eb21c046b1843d035a0bbc2a48ec903b6184c0da86b91bfe07420d6c759035a191c3298e2901ea37b408d82888743222c37682f483b709e406d91011bd9064e15e882115261b540c981db04032bdc361929483b71d3c28082a50e29064e41080a7057a20440ed928b032630ac32b8edf0741064e15e80a710422a4c36a819303b618bc4088cb90c1a0b1425e84ff086e0d341f083a706ba1384294820083b718340ed452185420a32100d15710e62eec5d9820115522c42100cafd12e5064e4108193050e0a947c041938daa2a4c41082bd014e12f43068521206610dc1a683b1032600a20edc5af0b5a05fc1a681408327183415e84bd24fe00f401f84ff086e0d3410092cd074e064c2708cf703b63f6a588c99f1bee24ea57ec9711252175c9194af7940e285450689a5128225dc57b8bb51ea92a4e41082bd014e12f486d861904da1c043a78f80920b0efc1f74869940e28545069279128245243e385d715252086410880a904b10dc6f14821857a41c4408c50116f9140e16481e78cc633ca053c2bd08ce0af40f38759014e140c14c8269041e20441689285066221a430a802c90230a64521832502de024a281c1e70a060af235bc4350a921adc0fa83131c52166a2c1cb110b0626c22c5c9d3136227e49378938814f079c15e8d63014e3e022c1c90513f10c268208d0885fb35a460b804900962d9c74d41e58d063cea0e8c40f050d01ae035895e814f0af40f387590c0e1b540f285490a9a162c05382fd0612160c44581d1158a1ac432381408b070a3c07a86532482010421d8afd15890c262a686070eb209e42c1830911161bb60e886b6814f162c15e81e50a9a152429486d503ce181c3ac921d014e0c2444581d10d6e1ac42be865301ea139c8338d3a8613358c14780f514ba0c2414340a79e6a493c053847b0dd9162e0f382bd0daa1d64303922100564ad4281cd6320e1079636a81e70c0e0af43ac88110b16016421a82f5104a317c41085031c52194c0f28c9c904b10d43038759244220842818e290ca607cc64e48218b3645bc272458b857a079c40886d51ac6208462f858b05fa209427f85031c5230641d048258eb2293c4128b4702fe3f24028482598560a8c21d8e5c85fb012479a924f00963a6c40382fd182d162e62f86071ac61d644128279243203d43298a5d0b5a0c24833828709c2162c7854c5f805a181c6b187590982487490c80f500e6317c3298a5d01be16b41849067050e138444582f503a2163c35b4821857a181c3ac9221005620940f68ac51042140c07a84e4904307b43038653008249240bd88210371204630382bd01f64862376cf3d1e6a493c0258fa9182d079e15e81e708cf40ec63641e7857a1bb42a4854d10221d74233858109fe1404714882503ce451a233c2bd10221d740338f81057a20443ae80670dda153436a8d2108ce464c83844678a9a15242948fdb000a3cd4927804b1d36201c233800a9a430cc413a816f09822cd4307802c985b09d40b7910690d31d7413a91ea90230af440885010dda13fc26d909520e120464348f810dda1b5415e854906fe1d3c38a87111d6e0f846138d21102121a63768529057a2df436a8869185a41cc254907110e621d486d8ae9176631049598fa31a9a10443198b89127624c491f892e985b28244dd8a0f0baa39b25bec74f23b61c52376c2bd16fa3e0415e86ed0eba2df436a91f309fe38a4967802d18594b3e139860f03e205ec198802b037d47ce27284e101ea419c96686f323e54b3696585ad25130f840204c2d985a41c413492889b6b36d431652ad8d86246a376c2bd16fa3e0436a92cd057a1bb400480fd15a2293c27482f509fe01641e146ed857a2df436a92cd255a02d43768810a55b0af427f85031c5241c41d0c17f07411bb627284e120a63f2407a83c12596183c7da86ed0dea1bcc016817118be0382434c9db140e285450689b9134a4ab44bb4811901a002c44a887f10d2204442892ad86c6175495652cd857a2df402b80fb09ca13a4714828f20ce04f47da8f81259716c40e485ac95ef41cc57b4e2b93b6281c4dc892312820bf44bb4e0782fe084a5bec74f0a022df4715806705523adc1f38a570b36165470384c102e14b26013835d25714b1e4778780a21b0bcc8865117831206f25a3cb47222d49e64ae927913494b161f292c38d721abc0e981f89f2f0b247cb440188022da2960c63712a94afe3c78bf70e454af632985aca5771b1c4a252b9875e0eb41f18442a56f25ec495898717aa258295ac60f04da488a797c7ed1e5d0af636982bca56748a4501893b0bde26ca958c2c919e5234627488d109c94abe9078a14a55b0b2495452ab9dea27e2954cf9716d14a9e1168235124d4a963658944a5471c5c1f78eb6a5431b244ce529f845a086a94ec2f5050d4a6e2bc8ab90f1d430e861928ea533175c5b352779dea267a919c96312e6) (q (ReplayFast.packedGroup 6 0x27f20f4c0730d9e1b5c05892e50356107c2728a4f01f6414c6a281e91866313a058c073083e1b5c367850723c21cf4272840f13461b644db8a051416175432e89f30856141c47d8fed13b223441b18c550c6a2b5441a8bb30eea306c423838b1c7a0cd43e78d451ca215e40588d6f0a6e02dc3c540738db21aec03942c183e605e40df40738582141c4c782c1198a01cc16b9241061901ce1608505198a142436782c3089611441868c2b24821484831820f05d60b9c039817902ea00b48a6430d85820bb636790a085871b3c1608507083e1b5c16181ab05da41548e591c70b690bb6367900e85871b3c1608cc50a0e141436b82c305ce403c6159055144a3fb496585c90dd6216c52986fe85871b3c819900e85831b6436b86cf05da06ac161841f09ca138441683bd0e921b6c03982c12232316c8708b0f08aa0c340fb8313099a00b406e42c1883e13943678d4501b2050c7e040d98e9249e427287390cee04447e0845908a603bc6b780d905810ef641686d70d9e0bb40d582c3083e139427088232232366c8688c5b07ba015c2038455099a0ef48c785f5008207e407986b30b56407a1dec6cf077a0bb2416c41f20a6208a3b5c739259a1daa411c6cf05da3514399480d8b9a17644d8476b8cee4162399c6cf077b49e480742ed8db20b0c20f84e509c21b5c36782ed081e1ccc411911907ba1154266900f1e2e3f5a176c2c3083e138436783bd0ed6203441190e11f7e1b6c1764823877a1b3c8b9480d8dae0ef4161841f09c21394399ca4f01f62ea440643bd8d9e107c27284e10dae0ef419c873310460f7487188159516010438b81c70b5d1cce6cd92e0877b107c8f082c309ca138407d872d1d820a1c75b83bd1dcd103e3a091e085871b6439986cf24f220520f4c67900b20ba407a8287081e0b0c42581e924b91cce36c86cf0e66205620f84e100b2316c8b9473380b2111420f84e118b601542728e511f82044c03882e91d8238b48ca8050883f157c399841f0d9e1b5c2b081ab105a313c40a898c905b107c36b86cf0356152c2af87330a0a10fc662850924f220b433c81e90d66194c82a482d8ac2157c93048158a96157c33c82e919ed1cce39986cf131a107c36b86cf03561ccc2ad854b102a208c7b3834906a215842af8bcd0a96157c21f887f105a194a43fc6790d6607a4020882d81e60142411c45908a64324266808b2599205620f92791f0d1cce20f92790d9e1ccc7ea85610d9e157c3998c4f083e1b5c0d5854b0ab620546a38349184e014240ac45908a6133404592bc8e67107c36b86cf035649e47c387330e56107c2a5855f1a721abc32980f51eea39b220fc6cf0ab6152c7f686d70a52107c275850725ca1aec50389db13720d8c61c45f584d6311220fc6d70ab6152c416841f0d9e42b497242c1864a0b04194441f905a2054367855b0a963fb436b90b72122133444a8335083e26dc4ec89f3141628141b185d508563a1220fc6cf0ab6152c40a882d212242dc26688951ece0d441a483350dae17d48bd841f01e62a2a2fac6cf0ab6152c7f685290dae1b042fa441f8016208c20f887e912b351422c808b23bd20b640a854b0ab61b5c84c92df1a8e0d24613880d8016208c43f880d112a20b442052e59416284431988d0a5bf1b3c84c855b0a9645ce6a2900ea13320542a58cfb0ab61b5c3678f650e62426419a8d470692309c005882310fe205c20fc80d083e225284cc45908a613340458a8b22e64a8a40ac6cf21324b7c3679055102a1cac904c7110e2a0aec90448158e82205296fc6cf21321b3c36b855b0a961cac96f92e0a5c738b497152e1a5c24b8e50589fd0c622342970cd451c594b7e82a92dd9a021c52468c9b713b227cc505812d140903e607c88d0a5b717ac4d852d98bc227f296bca0d0bbe27fa96ac1f10642069c0e652d3941a25045c489a4a5a316940c252cfa4f24152950d055253f1cfc8f052798e7a3ca261cca0d13ea276c4dc8c3917cd49be35e8c4e947f28fc003526381f649828caca8b0e2e46549514bd782c62f5a930c6bb1189497621f86b2a4b727f431b8a10a4b317942f3892e99ef331428284db03d210fc67b828aa01b441c80652498d7a2672919c6c112b148661369012a3e7055c18051eb82b2246a8f2d2611349476e0ab8d10a32f43e459a51479bde4ae2883c55f0ac2001a87cc1750232047422a50cf800a001c0054b4d88560d8c5a650a78102115a820d0c908a93ea65a0890c9e1709b48c34e0b9c16268276fcd0524753a46748828a9ce7141c15d87151a0a3a4422c4e6da1f21162705c99f1336382c4cb4e5d80ee0312714cb411245024673980909bff3de40204aa1890a175c5504b4186c62dc411d8b409bc726044bf89610a6624326a6c01b0032014434085c69a430f942214cf780261aca65bcbbb253d32ce52b8c2699232694164897698db25544e9896f19ca246a62fc6cb13f5306665989bc96fb33cc4a24b479a9628022e2c5c50d65212e01e884a9623266c4b68e9312a52bf632f8aa895ef07643404aa98c5a32dc3904a93937a27044ca8af112cd28fe1ba8a3e94e726ac4d78ca9136920ce3a880669043016402b8ba909c120463658a008ddb1b2c4ce463da5422652233c6d1086f1b3c0c943a18c3209dc41942efa3ca26ca0fdc7590c2a48820d6c02704ee) (ReplayFast.packedGroup 6 0x20b244ac239133921fe52e817b008114de29b8e4a90b301cc7cc484b847228ba424c30b027d19fe424884b0cfe426a425c6bf109301cc4bf8073139220b633f90a8901b1b5c21b47959496281a32cc6bd13d9179e4f785d9135d157e40689b30bca27e2293cd131339129e35f8a2c874b01cc50c430f80e63fe2176c0731ff90b0e03990a884131aa44e341d383a626cc2f58a02822327bc4e089af247e2742039c07305da04442a587471d3906ae19380d306450446176927900e61b3c0d5830f0a4e0e948e7874904120d3c1a0834b05863c5c32c84e109d2142466281f5161a20b40889081064d082617686cf00e606ac93c8209198a4b2c82a437d82e60c9a104c30f05da0e943a480730a4e457c36c8f79239e1b3c0d584e109ca323c2af8209238a19c42538f1706f9129e21c83e1094e1ae41d581f70051157e039915f05da1d248e782d7053203ec3ca8f390e720c9c5d480290cee1a7c5aa43a580e60e94367855f05d90e961d28cc50a12149c367807305da06ac2f3865310910e96293830f0d9e01cc17681ab09c213948c8884b10b2446422a83a50dae446462d805700e60d2c1a782ed0d9e1b6c43f8281041e22ac735487f98b60164871804102f207cc5d34859861e414c425c52700e63de418784e10d9e0bb40d59279259a415232cc74921a2316c2198b0d0d5e07d432c42c385da1d248e7927905860b5c39c90e10cee498c274420985da1d2403982091f821424662850503ea2c345bc482d81f22de22b0c4b91bad157e1a792ce861f0bb4039830f24f21b3c2af41ab8bfa06aa2afc34f20a90c3e18782ed00e6179c304852706b6021c662842710910c3e2b0855f05da49e4367900d00e60c3c416484982fe16d2416c5271ef20bb403985e70e67194c7b845e78d9e4b3c17645278e660bb2239c5e71279109e0098c52877b28ac511895a861b43642138908857f3d9415f42ed85da152c36780731b424a82176c6cf077a26343678073061a0d3c1de82ed0696415488c850708e50c3617683bd061a149c7bc86d706724b349658cc509c1149e293908e904728346738a068a4f0bb41de8a9906150bb61768073077a0d3c84342ed861a01cc17685268fe317dc965478b83ba07322adc2711091149e8d480d8877b0c3403986cf0ab61e2c1a785270dae3de441187f109c220b41d98a0b140a284431983bd25991fc6039834f198a14140bf82a1083e365c3f89063000e11341cc482d861a1e2c2ad8073069e3de4411852709c2139407d882d007e0a846cb87f1237120b67e48e309047141c54587848f170c34367878b20aa141c829478b8d9e4154186855b0a0e139415284e101f60a1c1748ba90a0e1e14270835b07c23e522adc30d00e61b3c3c5834f2142156a3f8c073069e29023c5c6cf0d6f38b4866455b89ca293c07a8e80883f0bac449430d8d9e107c186898c877b1844673893f10762ecc7aa430d8d9e156c20f89d913e6313403983bd069e14a4174830d22b6457c37f892108b201dc36d89750d6e1dac71f89a28ed7056411b8e4e8d6f2e2c3ce430d8d9e107c62682e922020c3220fc073077a0d3c2ad85290d9e107c66285070d6e456c8af86db259617243088cf910a62b9c3ba46ff89b6148466246b785da107e03983bd069e156c6ab8459145212e420f8f790d6e1bfc86483b30dae4b342e486110ed51dd635d89db124621644bb476b99f2215441c91d1131d1bfe20f86ff0e570b5c71f46ff877a107c36b855b14521adc0398d5709720d3c22c80770db61aec78689db140e248c4d291bd199a2ab463146b780e60d3c54c441f8d9e1adc807430d877a01cc1a784591aae12e46b784e7083e15842af8073220e001418683c2883f01cc1a782e9083d1ade1de872b1ec9107e568841e88e745ec207865482a3054468843bd88e60ef4367898d0d9e27f47e986cf189a19fe1748ec088e71b3c1de90cc86770cec3f89234883f114c22c84b91ade3a4215fc50705761c4438a82bf2405103e8bd8afb18a50ef67c38e2d0e560aea189c36f06650c3e1a08050861b00f41a58e80857f0d2c1f0916309cd07a64be8987248a260206ccd9909c902c64e8924513d902462ea8eea80e71b6403980b10e96107c27e84e1253e2a0436b86cf012206ac8e781e9057e19dc868811108e63f0421d869f01de0b8402083270556036215fc74b09fa13848e687390d6e316a0f4d1cf0e960b5c07d80f521e61daa048c073083e02c43a584fd09c24a7c54086d70d9e38340488ff5201e3f041ee90e118b63c5c203820f061e166a0e9c5d30bb226d2048c74b09fa138454082d701fa1ce487084130cfe114c22c81d3096a0a1c14c80908163107c03984fd09c20ecc94f86d70d9e02c44db8a05142227640f48a0b057e26320f4c65d0c6636d462a40b1883e01cc27e84e1253e1b5c3678313067202c4814830d03d210ec21a8c5b1ef201048c790548627107c039929f0dae0afc0589029061b1aec50389b9134a276c85989230bb2294c42d8c62857f2a0407d84fd09c21d1c0f4843b086a0f0c5d482e9057d07a63a38a8109fa3f342cd84b522dd02c6367841f00e64a7c80740738db202c436780730dae107c97281e9131a0b0e3678749239e0b5c39c8677230507a63678073131a01cc36786d701624b940d58a1103d2331480786c3231e)))) (q (q (ReplayFast.packedGroup 6 0x11dc224807314262e1443b8c1b10ea31044398ae90cbe23ec26784fb085626dc25084b9161e2762373c50700e648ec6c790b71ece3e3c0898a8a89f713ec2b9463f8c7e453c31f82bf0b0e28343ee92328c7f161c15f85290c7e151c37388a11f311b9e0398205142a2e144398ae9161918fe31f8587057e1afc85486e70b9217b4498885984ca3112373c63f00e6161c35f89cd0a522e1443b8c1b10ea31044398aa5197e237c4e090a9099e2a644d486e70dd6286c36e8fe28dcf259c115823d22ca24c231fc5870a5201cc31f8a1512ee27d45c2887310ea21dc5528c411836403c37385d30bda17ac503894113720d3c60f46e780e6285432f88ff0892133c54c89b9069e457c491849b16d518fe2c382bf0a5218fc36087dd128a21645c285eb0dce28cc439894b15d23d2c25084b9129e2e4448448598fba25142248529099e2164839913110e621d443b8aa51882306c568894b1b1a11dc25c91610dd52b466d68a9912a52166224852900e6133c3ee88cb128a254c47c8b8510e621d443b8aa51882306c54c885912961bac23b8f4a9533125c2158be709f71a342bc810d09f52166119823f2176242425c8f4a8fbb141c1578a990e2e0d441a485ab20fa1c3a31fc587057e01cc360895f0a0e0abc54c87171a8e3d9c54585ab042603d486444fb8c6a13ea2c3c2bf0b0e284431f820519d918fe0398a130a520be426789f30c7e2164676463f9416197c4fe8b8510e220e475f8875188221cc5d98631143e2814657863f0d1a3d540f084230fb921664fe80731426282c2948b850a0e21cc5748975099e2b4433f86dd13b21b2c4ad885923222c3e5c8892095a311244f9865f170a21c441c8ebf10ea310443988290c621a34211842b0676168a2c3d05515a2161c67688c10a0e287c2948073161e1af44b78b8510e62ba45528b551c5a3d5c45b891b16d708fc3754b5593f225bc5208b6a961f01cc7e14ad1857e14043ab8acd959a38b2102c7570a0208122c3cced1182141c29480730b0e19fc2ef8a0112de2e144398ae90dba290650e89d31c5a2e445204a4b92de08fc8638a41a322246a2c3d0dd0a520afc22f85870a0e290411f8e2d0d7a3d5c48d4a418b0e141c0398e2d0d7a3d5c5a388b70afd161e2c38a3f8d7a25ba2c3c587047e1af4716891b11fb448c4c3485988ee22bc76588ac8b0f01cc35e8b47143a15fe51d871e88bf01cc7a042bf8a5201cc2bf804d057e117c50989751422282c50290c310e62ba45d98f55127e21642ea89b7147e151c2a48da113b227242998921097e009c764858719ba47fc47e4a3f80e61da466e898c90b301cc2948858945f2ecc50bca051496282a22fc2bf14820afc039857f009a285c50a8977134a281c74482c90472174c43992a911362eec23b8f99173e117c4ed854713ea2e5c8a54a178a5228bc2a386bf15a2430c4398bbb147e265450b896695a301cc50489dd139a197417d8da1137528be03987691eca2b4242cca13141641b4502865d17710afe2bf905500e60afc2a386e2857f33b403987690a0e28bc15d82bf0e2a4b7475b923b1ca2295c5f892e3094a35ba2bfc8590afe282c520ca0d147e453a2bfc57f142225dc52089a4961b403c8148774948308e40398a15059233d22bfc8590afe2902568d1ff21512906520898c955b09ac8b24a818bf217d2520ca3f1ff115fe42c8a3f00e633743b4857f24ea300251fc0731eca141c3b485851e8642dc1a88f6725a203d440a485999da216482a8a2f80e642dc51785850ed128be283920890b321647c848c18d7a27ea42cc85920aa13f446082bb25ba1c5491d8e511d6e12d452b8d74918315342a384fd0a5201cc7a18d47184e3f0c86e88c10cfe44f44398bbb154a3e1451789fd133a26c411c84870dd528be35e86cb1346256c33d9029124123061a0834b1d6e42f41434859a0aa01cc3b4850705764b7438a923b1ca23adc52b8d7309ce309c6b784a514f228fc460407390b201ca2a5c23712410b0e2fc8de680e701cc7cc82c30a96475a514c92d04a6243a47ed03b12b51e5642d8a530f2a2832440c163209d2166039846685871b3c16148498c8e1aca3e1c99f136638f449d4495892a244c2478918894f05640ee830485871b64161437b832a2c7a176c97304662562161c85900e61b5c161909110921d0416b829b0f1a019a161c2ed00e60b0c36b813f05ce3b041bd43a5821623f2176c6bf05d90c3e57d922485db01cc4bf807305860b9c76090a885871b5c03982c3027e0bb48e18a0a85db1b5c03982c3027e25d44d1830f074a0bb41158a2b046e08d44ad8921127e0a9481e807f041a05e43c68c3285db1b5c16182ed12e9107e32e8d11147a28a434642ed80e604fc4ec8a1b05da256c152868500e628144d189f3083e175c50f893f02fa221c106807704d62484049809d0ed62a6c3ce82c50f85107e20f88810f8d107e4ad919f04310e9620f8c4e85870b0c35f8073138e470c4bf42c380e63fe434286d700e6129c16186d700e6286c1d282a5144a01cc375885b14a61afc8744a298c6a1db2511c0f51515234611c8960915717ac2f6892e88e720b4505847313f520b645e8dbd127d203633f8a0b13f617944da467f91564b644db430f80e620340398f99061e19fc4c6430f905a0c3a455c5df25b520b60398f9900e6) (q (ReplayFast.packedGroup 6 0x9c0708b0b044e023403f80a3009a02ac18e80a101a20284055806f0ab6058c013827101c202343028a810316001c43d40d181a23b241d692b907c60b0402040a180de009c13880e101460234068806f0ab6009c13880e100fe023405180ab02c6006c1b780070142489c7c0431da3f211d2055c0ab044e009c3028371075e10c402081d582f207c443040ab80b201bc2ad8271004e02ac30c86d524860c7c02e40ab814601bc013827101c202347cc404d80de009c13880e1011a01340558d14809b01bc2ad8163004e09c4070807f161606ac77b802704e201bc2ad8163161606ac113804d0146009c138806f01c201fc04688410dba1b840ea86111ee50756913887a809b06ac00380a10dba1b643698565009a2bd47b191a0814701bc2ad8163004e09c4070807f011a089c58582af0e1e028c0ea831d008205e47c541d586da0dac0d5c56300e6159a051c02704e201bc070807f011a089c38782af0ab6058c5858a5b06de0dac00381eb014206ac0518b1f03aa2c120d5c073057a3084026817915e9028e037802704e2038403f808d0e1e156c0b1836b000e07ac1b6836f06ba2c2c05182c505be00e468b8bdf0742287c50d8f210d7a284c50588031409028e037855b004e09c4070807f1d520234387816306d6001c0f5836d06de0d741578b0b153606ac3a087511a2e286c051817d143e40fc79040a3804e09c403780e100fe0234387855b02c60dac00381eb055e06ac3a880a310c1296e013827100de038403f808d044e1c3c1578b0b063a01040bc81f10156218218ec33f075a0ea430b8431249a0f9438b422784e202240b48ce081a318643088aac80df0344037808d08ae46441f4909e819701cc026406f80de02ae30c80a38c2233b2037c0d104e201bc0b18ce101123be405580a30152009c91380571d922bd40bc820b00820f941f3902c80df0c7405180d104e2009c03f8089019601bc11383ad06d60db446c80b503d6445a113c06f067e3c5c02081f1044d028e0688271004e18140c580a311b20dc452d807f0dbe1b7405a40a38c0a09c401380d10146051c0b1804f19c20dbc04483af075a0f8c54ccf17230a01020c5c18b03d606f210ac4310755034613880d10972130c54c8215055e3e62556cca30d7e3f5254cc17d098612e4676422794d206f41908227032929a602c805503d606f401c832094b709c40138ce1075e0eb40b483e314973c5c44b8040863b09c46228a4b04e2083c5838c45063a490c82a4a4b94d23be46764a418146058c65a48958bee16b2206c40d08321672411c34f11691a5686d86e70d291f761348d0e8dcf183425b8b968d2b1b542f2802d0c7f023c13784bb18ca03922f2c9bb124a25e44a186d10da628242e0cb4113b90e7e2d68c9d0d720e7c69c45878e9a0002299c23514b616ea28ac65d141113ee15787510e25117e3a787130e22101628a8afa818715ac0618a130ed23f1c66e87030409030e2b5845d016e3eec2838d7f14021b2c4af8979134e249411b809d080a26448fe8a0f124a056415284670a0e0aec38b845f091a09b437e89431b1e367403b87d50f3e030a246c20f1af2023c0e4804088bf119c15285070e2e47f422e83e107d613842298529096e1b447cf4405858a3b044c843f18ad611744f58d1709e22e6a1afcb2b0d2a1c5a19dc11f151508161029054857f0cec41142059182043415f8205147d0afe28384e123c20afc1d9807308ee48ec6c783dd223244bc7f0862f05360b1457e8fc2840b117c08691e10a0e138415f82050d7a0d7c50f867f0dba3e345c2887315d229021afc5070d7a0814272835f07e23e342508d911b1e0d040388d2e87e3197c102850709c20ecc6cd923b0d7a3e344d884a501b2246c157823f17b21c5c317916c86bf197c22484cf170a21cc43a8877154a310460d86bd0dd636b44f68a4b153226c215fc0730ed20d7c6cd923b096a127c78682bf136a247c50789a112e627ec4eb85e517b2214c524867a857f366c91d84b51e1a11dc1d980730cfe1bac42a8839057e25e47a8865f0c590afe6cd923b08ee0ecc15f435f80e612c480d8d8f18b60f7488c805700b23adc94e42bf857e214c53a88551072117c32f87211d7e0b244ce42bf8d7a2254375410d8a5201cc15f85870c7e284c4ba8a111416197c5c288a110e627cc5d9810d13920d7c2e483f1143612442468559124226dc36e8a051eaa13ec49f43f186be27240398a13141614a45c2887317662ba445083f1080913ee257802725720d742e044058b92272450589b70bde24fc366885912b50d7e4e480731426282c2948b8510e62ecc45089f306be11dc50d8491091a156449089b70dba01345028f5516d24b2449f435f80e6284c5058529170a21dc60d8875188221cc5d98ae91142197c1af89b707e31b344ad82af07e228147aa8c85127d0fc64ba852900e617dc36e8a7913b24184230853306ba24842e38aad031d0d7e4f98a0b08562f2434684eb044318bc7c7898c821b01cc5098a0b0a522e144398bbb142222844f982f90a0e1f744ad86e709f6043425084b913b224841188b50821b11dc0398a13141614a45c28877183621cc5dd89f30cbe26dc2ea842b140a15cc2bc810d0dba27641af82cd013e08821afc9b70a5201cc4ec84cd016e056c1f8835f0ace10141d98d7289f7) (ReplayFast.packedGroup 6 0xd366278005000e3cd471c88b108fa122c43788071dce11d48c84283989e001c0028e71189e11dc14186dd0bf90a0e1418c4f08ee001c00280cb069a22c469786d90ac90d3602581ad08ee001c002834d100e122c79a8d2f0a523bd47b6434d869a11d62889260869b11dc7658ee68507313c23b8007000a003446c8475249e38e42498497093a34bc36e886f1bbe201c2a886e10b9a0a0c1a885df08aa022c020834d14ba071c1468bcc8bbf16045e545cd88a6115c7a1858117ea15f40718b6d03e607d45ee4475989e11dc0038005003600341d683af087a377c247886f069e40ba0d6c477000e001400d800d0b92177c02581ad189e17342ec85d318a506b62ef804b0b9211dc00380050036003446c84750016172c2ea85d7237e493c3f983ad0daa0d3c95a886f035a201c23f88178da63cd223ac6d3102e493c23b8007000a006c00685c908ea21ec2ef804b0fee17443f986d516de0ebc21e8ddf1e6a0dec242880688eb205c9278477000e001400d85c9001a0ebc21e8ddf075a177c46c834f0d9e10dc437856508f211d479a48178bbe012c00380050bba1fcc3698f35090212246ef81fb100d177e00380050bbe1b4440b45df800a001c00d84770b921b7479a800d1c7217f423e83ad001621bc2ef834f237d314e86791bf249e0eb41d7834f087a21bc2478dde8bfb001c002801b001a38e4458843d0bfa0eba621c3310eba35bc13487009853190c5ba4399989a0e622c6c53d0cc6310a1ccc1eb069e30a41cc803d007e193405185b30c2206043c287d08733014c0278051069e002c00d800d08860e641d58477096e12e42e485f70c22313c403804b182e094c2c64c2980a6013c028834f18a63cd40058ddf09d6141c63d851911d24b2c32787f1073214ac308860d0b66012c23b84b9182e313c0bf8807204630a440e81518aea05540a8857298a736442508519073131362588da29873368402d4c3394ee2332614caa50d7e21bc574804f00a601442418c7f0dd61aec92785d3108207ac8674c21800a001c16488510daa30063608c4e91172af43708f348d5b313c024823900e63cf41648ddf1eca141c3b486430e2e0a441808159100e3d5c77344d988a6136419941b793ea06dc445437b8976009c9218277232e015c02a8ec90d5a0dea520ca4113b52fc6091852497df0f8c1f4859a97bf2b0c047806c97af1afc516864319a92f263e98a750e463f0a5dccf5f08ad2e9e36189e8973f1b144f44b8b811e3a7a5bcc2af0c861d543894b6b87d2084c46e84510a3d2da636986d5066205bc8888c2d00ae3ed20b8cec900ae34542ca859d023a05c2335c3b70cd618b25acc265230d2d56473807312052d463ab806718f205e456d4b0f8a6a14ac4bc807312d52c364258b0b892e1baa550c66317dd089e1138aa0960b0fac53d4afda5a247da0a4c14901c52b463038efe959f0fa42914aad896636da54cc56300e6156a540ca150a5e27a2520ca41124529a63618463123602744b74a41934a29044bb4a5b93a2276c27889ce948328547d88a40949746d45784a41a36a2bba445c923134a25dc4e58a1513d20564248852f18522e32440c4ed185121ae55e886190e62ba46f143919b0e0e42401c28d050e050c44547e7858a0a1c2e246a5831e171a2e2d0cb1321159e68489768ac733a450a455b93c218dc4f444f592d60b244cc4431922a27445ca8996877701640fc43a380ee396a1d0c873177637da1b5ca1522921c7a1a6c5471a0d04e608d813902e90a16435880f0e3e13c426a84d301ce0a1414886270e0d0a1610b8c710e460b14142433f95de0b2465b8872863f3adc144431da1961c8217bd0d700810b7e04e848511210b0625d90a6844f1f9c5738c7e842b05fc02041eb8c863dc20aac4f302a907566e689c8837b27c44f78c0713ed06de27a89e913ea13b44e541a58e261c441538c78830f33942428b590ed5058e7008ecb00263c1206ac34b08b503464c8898112c226144a38cdf121902ae1b783430755028e0208a8b159d00660138271031649440fb8f6910c21fb40b180190392071c96a832b23921d5410a4019804e01bc0fb82711ed2218405181630082061c055801906de0d0c1d580d111020cac0a3811f01b903463528894815709c403e8a40814700f401f8439030e0d3432985c5075501be02684b909863e6405580a3008201bc0138605058206f403f870f06de0cfc1d540a380de18140ea406f8156013425784b9097e130c1388027044e0abc037861107460e740518a4b008203540bc81b7153243f48f140a384e22c1c06585c9055e09c406a80a303d60c8416982df1a2e0692051c07f0e1e035406582af04e2028c068820d01960c7468b85c903620c8416a81a5861640aa068c07f01aa0abc1388101225606c419082af04e206c41958741051a0bda051ca5f03620c8416d83bb000d01be11382af0156013425784c300de09c401380a303e207ac02081bd00fe035438780d12256069418e86e305b608a218ec74105c20c920dec271160d028e1138271160e02ac4308179008209c401381bd044e0abc026807f01aa006453480a301a10b0615783e507ce1c5a113c04d0986085625c8f9881a30cfc003836b0429028e0d280a3032902ae0378271011205a465a40a385b62f5a050c271004e0172026c06f04e2))) (q (q (ReplayFast.packedGroup 6 0x1fb402585650cc62f543f9826d25223cbc92783af02c6177a198c2831bbe001c00281e710821d3c3678f3d04c2012446c82fd1ad21b5474d82c90da63cd4006926511d222644398bbb0cf6201c260826f01c21be4368808d075e493a0f3c6cf1e7a098402486d51d360b2400280070326002c3818331182e08d436881e700950cc617e8d6904c2064c0038005001a09b4797860f20610bf61418ddf05fa1d3c92942fd800a001c17e86d510a10bf610183310d9e3cf41308217182e0014003819300161b4402585d705f90cc610186cf1e7a0a0c6ef86d31e6a001400381930016034c00688d90daa3a6c368804b0aca198c1988807248609dc910924f012a183c1bd90591dbe016a198c6cf1e7a098402482c90da63cd46788ce484c31b3c2df82831bbe1d743698f35000a001c0c9800b01a63cf42fe83310e02201c115827304c209a460b8e9b1ad20274368804b1682493c10e87c70f92294c3c886cd113e38744378c39237d180670e853d1a6917f636982831bbe1d740028007001a1b543688c2d0bbe493c30685fd0fed177e0258f3d0506377c3698f35000a001c0c9800b01a60ebc1bd805b1ce62bf481843af80961b4c79a8005000e064c00580d3075d16fe37986cf0326001c0028f3d1a9a15963698f35000e00141418ddf096612f492781930016034c02583af886e23a41bdc53d17450a0e3678283249e0014003819300163cf41d7804b0cc61b4c2b58f3d000a001c0c98283249e0ebc0258f350a6a034c00d800d06f61c7c2e4887325722ba426186d5100e2e4474d43af8c0235321bdc6d31e6a3cf429a8ed685071b4c79a8005000e064c00586d1009617541418ff11e790a0e00280070326002c368804b0da63cd403988e918fe20145298c5483271b4c003800500360034141924f035a377c309819300921b5474d8f3503560dec25b86cf075a3cf41d7805b21f241340038005001a23642288e7f1496201a1d7c007000a0dec141924f0c26003400d84b7035a377c0c980490d9e3cf41d7841d1e6a1b5474d80d3171a21dc60d8bd31cc22104275874d1a9e2f321bdc6d51d363cd4003800500360034141924f035a064c0248ddf01a621bc1bd84c3100e386479e807311d213b418c437b800e0014437801b001a0a0c92781ad1bbe184c0c980490daa3a6c06983af0da2107421b86cf11d23cf42768c1517190d4e30986d106f50a0e0c986d5000e001400682830da6159440384bb06a61fcc0fd85be86a70a0c2b288070976001400386d31e6a0d4c8df86d100960d8c36a8e9b032601243678f3d05922dc43e88837186e3a4c6b48a3706a249fa2b2c6d100961b4c79a86d51d3615945a08c1686a71b4c79a86d51d360d4c4038565182e2d04368804a8acb1b3c79e82830326012436a8e9b01a6001c002809d0aca21043a68f2911d2387457487d110e6358c5c68dde8acb18543678f3d0506064c02486d51d36292c6ef875909661c0413687c486a7168414181930daa001c002800d09761b4c1a9874d0eb223142b285bf84ee465a2b2c005000e0a0c36986d5001a22143e24353800a001c14184bb0da6168436a800d243622143bc43198a562e6a141c007000a21bc73a8007000a21bc1c181930daa00343688607050635a490f85bf0c0e1d3432185ad06a60f8c01f92c283271b3c3f68007000a00342a88c170daa3a6c18c8d690da21594309924f102e012c2e48f3d01a6001c00283630b7a20d43c88eef00b6064c8f78b41100d15962ef8565249d1dce7778e271009177e0038005063235a4134875b0e021c3c46284b71f1115963f68007000a00342a883191ad21b4c79a82690eb61c04368804b1e7a305c36a8e9b01a617741b18b3f106a1e44777805b032612ec259880723d2377a2a8c61514fd0c661418b2d24a50a0e00380050d9a21ba0d6c4bd0ac9034e14186d50506034c0d686cf1e79034e18c880701a6433c002800705061b4c79a800d24a230b492784811bbd06b614185510632201c1378277035a1b4417e45518632201c06990cf050615440d68477000e001400688d90da2038c070808d023205d40fd82fc8633034c8678005000e11dc14186d31e6a006c0068489090a493c2b28dde81a7034c18c924f050615440d68477000e001400688d90daa1b4436786d31d36012c79e8f3506c6198c24084891bbe201c0708c2d011a01246b482c9045a1dca069c319249e1a14141855108ee177c3698f35090212246ef880704de49b42888daf08a6034c7b58f3e8bbf1bc414143198d0a0c642ef487b83be14ca18cc551050611dc00380050036003437386f50d9e1b4c37892b920b23b7c2888daf063215a406985988bbf0a0c2a88007000a1b9c3fb85df009217f682c870f0ef1177e00380050506154437387f70da2012c34282f90bfa305c36a86cf0bbe3a6a2fec007000a003430c8f2e8bbf400c79e4551850611dc00380050036003446c87ed10de154479a847908f611fc6ef924f100e159400585df01c647ec0a6816f0daa4a4436880491d3610dc3678c1703be23a479e82350a7a0b245778d310609177e0028007050621bc2a88f3508fe201c1378b9c8b9b14f45e145658c2637c22a8c6d3050511d6045816b01bd0d3678885110396397a141c005000e0a0c00581ad08ee0d3469786dd0a52012c36c8c971e79) (ReplayFast.packedGroup 6 0x994157820d1c02180c0d884cd16a2468c3ab8323058a26440298f848c43197c5054053931a1bf435e89e080a30bdc1f583ed06b6014417b83eb183e0f84132804f0626201c046820b005619442ff8e2480a30bdc1f58c1f04ca083c043804f00a61882027c04f00a11886132820f010e380417b83eb183e0fb41f083130666114c015837506ee062c00286510da2188426642f784ca343c78b82f680a717fc328405180a60144002480784ca083c84f80130fef0fac22c47f3807a2bec5f6405d8c2a12ec36a802b00b919d633a867300091fb6363894e8fa312c46ab47c58c862b823d4c08d096a36ba3bcc8990e1f29b470e46fd8a7a2bac44c46fb998a4642356c257230e31ec3c24681934e01cc4cc40ff998a03fa31ec5110e2917f624185748bbf184456445bf834a2a2c28b82a90e29149e29e889c880b09a43ae870084b74874887808d223a2fd2075c3e915f1034e32e89c680970fac229400d854a012c3a787510e761d340698009001a16dc293840501d6021c369820f1cce096c6d286fb0dfa00fc22b852106aa03dc8a3856580b20bd2006c6d3001a1b444ea400d801a149e07580d300960a940438be1041e05fc37e8c7b08a903ae1528049250e1bc4025400d80961d3c39d84a71a2e034c3a68049054a003420282c501d627dc4928a01224e1214043820f04b61bf44bc845509d62e6a253c0d308ce058c5278c271a8e0d6a202c0d3054a2a6c03892411ccd03ae68b80eb010e083c733826d04b61bf4290845501ce13ac80284a7123e10144b944a7995221c443c87ad0eee129c26a8934894f2e0c6ce891a880b12145cd40eb9efe03ac4ef891913de22644398ae917221b7c4b640eb81d6245c4df8e1912d6096c94340eb913221cc438887715d21eb460d846108c603ac65589c507eb1b7c4b340eb89f213b4472908309aa15d41fa80eb02b21ea448f87e51c6e0da21d7c9bf138e259c65586630c010e660e4818281a70e6415280d300924a121ccc2a500961bc410740d38096034c3c282a51d820a340a186f1041e123474a83eb05fb1bbc91d428388a611541f5866081a70a940b18cc880970a9438a80d30096058e283846681a70a94389871507da002c0698041051a01c462c40d380760484733404b854a332438a4049854a09bc700820f08ce022403f801b854a0122006c7510e9a18f400d89990096149c3a8873b134e1d3c4cd852f0019012e152826d041e021c0478049851a04040a18ec080370a943a8874f0e9a18f428387850c5e006c13686d3091a0fac3688453096e382a00dc7510e9e266c39d89a70e9a149c36989970a6a1d4439d89a7001b1b4493b400b854a1c4c38a8deb1515001e0ac84990af50016005804b000a1b5c79e4005875e058c6278005000e00341418048801b00143f680070016012c0b18c4f001a305c12780d310a629d400d82fd0cb6197c2e390cf0be639e2069c00d182e058c62780d3000e001435e8c2f237e493c35f839910dd0bf639082c90dbe2142005c2fd0092058c627800d182e093c2ed80d30dd6291c00586691e7907fe0ff86ea80b71cfc72f84050e25002e00380050016016c4374331807e0602008c85b14a63b72005c163189e49840068c1702c6313c2ed80d3000e001417e8049049e1bac42d8a530fa2002c7aa8ea7219d002e0038005001a305c0b18c4f0bb6034c17e8049049e1bac42d8a530e7a3d54005400d8022129c003800500b621bc19891bf001a3cf40b18c4f01a635a40be85651d361b5c36c8d7100963cd4403809d08de3abc927446f8bb22ad42374565801a1b6c79e44a7801a3cf417e804902c6313c003800504721b6c42841fd838a07f202dc1630d7e313a008c163180100361d782fd0092236400387ed000a0044428800d058a08a412b8c211ad10036002800700b6002c418800c80b7016c6ef8007000a358c3e84011801a214c53a82fd00920b247bb82fd00920b24006885314ea001c0028011001a214c53a8007000a006c3f685ff17c6171a006c163189e0bf4024871b000e001435d8841001a08e425386bd0d8246fc6b4817d0d0635f4340400d800e00140b18c4f05fa034c35d884100b6377c38d800d10a2159488686df0dc2012c6b18f350d7a002c79791bf01961844474837b249d129e003800502c6313c06986bb1082006c3f685de80b7058c62782fd0092034c003800500361fb402d865b094e1aec42085bf0472177e35f86eb0d7a21bc2e491bf0b8e0e6402585d9249d129e4298a7505fa01242538007000a2bbc42886e10dbe3cd4466804a894f0bf402d885314ea012429a871d1e6a222c36e8e9b1696012a02dc163189e498417e805b02c6313c02480d3000e001400687ed0e3e21cc43c8aa50eee16fc11c82c90d7e1bac35e86c110de17248df8d6902fa35c40dc84a7100d16fe0b18c4f05fa1c6c003800510a2159488686bd237e1b046b482a5244915960b18c4f04ae3b9a02dc049000e001429a852f1e6a016c37086dd1d36012c13088411696058c627856b000e001443c87770d7e1af443786ad237d0ebe13088c48663058c93742fd82c6313c003800504c22104141c70f1dcd09860b186bb189d079e29e8f1a8327198c1fc41638da2001c00283310fee0a0c6ef81e710821d3c17e8d690daa3a6c3678f3d04c201240c9800b001a)) (q (ReplayFast.packedGroup 6 0x265436989bd095a06d421b89bf138a259c1cf880b129a181c92b86cf24f60b245de89cd10c614f439444ad8da610dc4df8477137a06d449889c5095a26a42ee83630a4e29fa256c1b5086e26fc25e84c3095a270436a8913175624c21d7c00702b213442bc41b5836a0eba248cbfb17090ebe7c0880b073f00344bf41b58daa183c86d907109820ebc321874d036a07dc1398e5915820e7a0dac4c121b641c41d7874d24861b4c32189670c1e10dc4df8995092212f421e926b0d7206d40b84491922626f43a689c11e2627344bf849116e90ebe26090db129a41c44b38437137e0ebc4ca8c010a3a09dc3698a472485147686d9071180214743698f7e98031d3c5cdc5bf12fd147686d907109820ebc4ca894d12ce10dc4df851d04ee1be43698a47812a1cec5238097067e273228ed0db20e213041d789c112ce265421b89bf122632842958f1317362734275851d12fd0ebe4e2843704e61d4456086cf0da61be47bf89cd075e26f2260d0db20e226a426089131352259c21b89bf0d9e1b4c4e689bd0a7a47b47e28b7b0c8625fc64f89948983436c838860f086e26fc4e282770da626f436789cd10c61304380874d16a217544e344c18c1e1b4c4de8437137e271486d907106c61b3c4e6853d08ee1bbc26084610a4e2ba42ea8873138e2a4c32181f7073d2fb6433870697c746d43904be1842a08325d5c9670476259c48989bd18322eac16f4bcd84de3c625e5c60d01452e762ab8004970f00b44d48931086e26fc4e286cf0da61b544e689bd12ce0d8c29e8b4116e2244c41a883704de1e4461b8eef08d2439c23b809701c605bc6fb899496db31fc4e04b5187f22ed474143f1890a0fc203dc07b01912d2e87788048acb015c2b24a4f87d2115a2f1c08b024611521c0c1df0bc6066a179ceb70e9a14646a740e1897609bc04680e0830f015c02c82f282ef2ae44af40c38c322ae44af8b511696273436986d5096e495c3a68751030e1b440618027232e015c527914708a5030e5a589cd096e18643688ab912be495c3a889a70e9a283c36a89790da627745a889f7124a12140bb80c31321061e55c895f1696273436a89790c3212dc92b8751134e1d3450786d313ba2d444fb8277124a26440bb923b1b1e0d2c03b8d6f030e0c7e162831e82ef27dc0ac89dd090a27ac68b82df1736202457484f3186e2074163924a812b130c0138619012a32b4004817700ae0e0495c4b518e9e12f492b4b4b889242c455cc00d1321291e3a7873b138214bc4e648c993f626c44fc891b12de0d8c62a809d1111147639d8eb2862f3b444dc42f58da6119c28e84910e1a1cec18b800d09d6345c17a8f7f2162291c3668995138226fc4648912948f3dfc484895312a22524464c1590aea206c40c87ad14ea36c217ac4670a3a124439d8d170e9a0c5c00684eb05ea25344ac895312a225244a7895f08f223245c68e83128a1b7c6a848c990e621dc5748c1b08c62f1c2ba80971192252a2e6ca47178d0bd636a84670a3a124439d83170d9a17320a1c28d050e050c17a4a4f9a423b222e6c995137e259c4de85cd1399291e55c8e488f4f198c74145cd845a1732248c4670a3a00345278dd9149e119c28e800d062e1b4c36a84911d62119c28e800d1442383c233851d001a1b344848e190e4b1b3c4af4491949e119c275851d001a0c5c24886d30daa490c3688d370d9e28843928d8512f225a470990ea8e4b42ac39284f9971a21cc438887715d21eb460d84d509a6349c27c85730aea0f2c3d38a4712ad1e9e19f87a71a452bae4398b8c956b1b544b94a97990e1c4a174c2eb05d20012527c6d1149e1b544b34a4f88ce14740068491062e26544e28a4f059229fe36789cc949f27044a686cf0da61b544e689bd12ce0cfc5768cab248626a2248c4670dca12444e089bf0a5e14ac63089cc89231b3c233851d001a124485540078856001a248c4670a3a0034392852f1bb10c5e233851d001a0c5c24887258d9a2542248c4670a3a003418b8dd908ce147400683170ea2327c1f6829f1e3a0b5c248852f2155124618b8a4f08ce13ac28e800d0ea21b4464f83ed053e3c7416282d705a209cc28f811d065607dc2488873251e42aa248c49115d21b348ea8b9112be25646a88b87129e1c9425688771296306c6a04a4f862e119c28e800d149e1b344844a4f862e119c28e800d0ea21b4464f83ed053e3c7416282d704e6147c08e832b03ee48ac92186d31a2e293c4398a7f156a20145298a97251e31545074ab598fe2a5e39189ba94ff1c8c4ee4a4f801a2ba43668a47929648fc4a74a3985120a6c08b804091d312cc458845511cb3554042c085009d0dae1b58a06874f0dbc1a083a691b30d5451c804e918b41fc4ec8921091226da445c88b124211dc40b8f4b136e1b746e748b197ea3cb244ec087009d222e40b84771e961b7483f486f8b5e16b40bf835100812146047851308a9210663c85950e220f9c32a48178dba429224ac49520b9201e2fc8c448c0728044f6852f13c10dde16a828686eb0b5400241b19426276430089e6831704847b78c8680a71b4402880530bf233b2029c6d100a22164676405184ca0bdc1f583e107ce0fb460f835b00a23bcc1578e01009e0c4c199845300560dd41bb8053031600140d886d11a8906c63ab8167152e0c92029c47706ba) (ReplayFast.packedGroup 6 0x20c3728001019626fc29785c9138a0b9c64c434389d61352173c1b501a600043728ced0c12298c4d4860b1262270411189cd0106032c4df8cd521522de48c4899509d6093c617885510a61eb453a8db112fd088e00081b50dca33b466a90a904460d0c39e822301a6270404181b50dca000406589bf0b9227146768cd52152237c4e382e7132a0dcc0be90fd0c22083451289a914c609ac375891310b621740ac8c4118362b5c003852d0a6213cc20f4373836a42a466a86e519da020c000822305ce26544e289310db6259c4e381df0b921f121a1c7130e2a2a2c2d388dc85cf1d04389864d1516169c1a14223836a335452f90a881a706d43728ced19aa42a40698209895a0ad415b8a8b0aa9034e0da8cd52152297c0da90a90002034c1048213041a09640498223051225fa104c1b5215233543728ced0b4e05fc1b940d3836a335404189c510c627343728ced1142259c4ca82c9036a1b946768a2519e5000604189c5036a1b946768cd5215208244ca80010c8619340698afb05ce12b44e68ac1126205f47878967144a4ac2256c73f17390b9e0da86e519da33540008643010627140698bd704122654256897f0cd60b14173851d12ce212c52a466b836a335485486e519da25fc00587ff00010fd604483f48a3b12b403989bf138208240da86e519da33540008643138e2a2c08290a90c9a2bec0418bd70c5e271446f817d1e1e36544b38a2504d6244c24a86eb10aa216c4298839188229243358e55083d12b60da8cd521521b9467680010c86082428e40018412265404189c5036a1b946768cd521522e1c6f385ad1262176c00086a9139a205c4e0897f054a1e14275878d07d226fc020852f0242045c05e820f1536244c1628259150e2ef425648178ea631e4961871908762bea000c1b521521b9467685ad19aa2e1c1048817036a335485486e500020dcc3b44817836a42a43728ced1bce24c410486db132a271c0ef81b5010627142ed89670f8b034c29946a996ee2dd439e8afb07d20f942da817d2585155663c8e5e87eb0964107439f96d61c5a1b9cc79139108260da86e519da42a466a8083138a08245bc89c7055e1c4c3a089cd0cc628b438b88a113822e1c6f385ad0f1a24c41f489bf1ec214bc48984950e3e094c51d4209836a33543728ced114206d48548cd50dca33b4327864d1ec2244c04189c50c86034c4e38bd7151618bc24a834302fa16ac49882530dd6216c4298a6500522fa41ae8c410d1a10741d5820886870abc823820d11ba044c7fc8e6500cd020e0da86e519da335485486bb0aaa271c3e289c1164626541fa862f00a6193432789310bda1aa442d8c411ec200a440b839f0686013c4e389c10c5e014c49885ed0c9a2a2c32786a910b63104372839f0052214c57390e5010616ac91c889506e626fc73480f3021a13921a1c34306de22561d686dd09910e7e4e089a919de0e7a40bc05312622a2c31785f70b4e26a446e8cef1de62732354c9311ec2205a1fac3f5036a1b9467686a9112a26a466a90a9164626541578555138e1f144e0885d18361c4c38b874109d639a44e68be70a5e26fa1fac1b5215215544e387c50dca33b416189310bda1aa444a8a630dd608f41fa46a98aaa271c0da86e519da42a466a8b23132a1f1435448178dca205c5af89128d530b0c49882af0e261c5c3a083e9139a1aa42fb8b870082048408b8b0706222a6c4bf46a989d617b44e086a914c61b7c4b3823d0dd6217460d8e610dba26f2591c39f05f215540da87c50dca33b466a90a90e3614763b4851c8f8b06d466a90a90f8a297e152897e8f8b06d43728ced0f8a17e449885f70b92155466a90a9114226541278b9d0e7e273456087170a0231e428b89bf02fe16cc591800914be1b744b389bd059241a451d8898973b1c4c38a864f18f11f160da86e519da33548548b8718f21f1449882c30c9a2bec77281b5215233543728ced0586014c4ca864d02fa3c3c4b382390aaa273465f92b09737020c02747c5836a335485486e519da2e1c63c87c5132a1d5c033897e970f193c91b47c58aaa06d43728ced19aa42a43e2864d15f62b0477289cc958306d466a862f138e17b48548cbf1712210c53a8721233e25fa3e2c1b519aa27248544555836a1b946768cd5215217cc32187c5231e15543a98c790e320abc57d8a9396524b0a2aac1b50dca33b48548cd50f8a24c42aa8995049e1b5c36e86df139a2a4c4b38a47a50221ca4e4c78512fd0dce1ae83731eb626f22aac1b50dca33b48548cd50eaa1476005897e898315545ce439f8dae27320dac9c90da2272421b89c5036a0e7c4e3851d0982291a53fc52f1de9291e49885d70d9e1b4c4e68d171de913064e281b512620e7c4e385d701a610dc4df875d0d9e273452384c1138a10dc4df839f138e034c0da89310bae1b3c4e68a470eba09a453f926b1e0529fe0da8b86948f1d748388f8104d21b4c93589bd16a226a228ec9c9073e271c0da8931138a265428e8f55106e30dc2568a7e8a3b1b544e444c19736202a1cfc1b5086e26fc4e2839f0e861d6c3ac89cd132a2704297878f10e62eec36a84ad926237dc4b3439f938a12b436a8967073e41c47c086070e021b3c1158269139a218c9588994873f12b436a81b5073e13041348e59170d130636a839f1016190c64f897e873f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33b47cc80010d7e1b344ad82ff0e4a14740ea8a8b0d521e361cf85b28d53000435f80950d9a256c8d28f988cd701fc66041d5812a000435f897505fe020c3428ced1f321b344ad872503aa279c4d1851d13e60adc33586a91242125418c89d90db223743b487148d5309ac8ac466b8cd6025400086bf0d9a256c28e803d0d5119ae04a8f9900021afc366895b0a3a19aa392c0730ed247fa354c2811af22632335c089110e263228ec09500021afc28e898c8c3f02547fd451d812a33b400086bf0d9a256c0bf82ff1f32020c342800b054a1474326828d0cc2083c30f876906221ffa30fc09500021afc7cc8ced0d9a256c005817d127e020c3a089a303be1b5c36d8a0512ea19742eb85328a3b025400086bf0d9a256c676817d02fe3e64005808305fe14744d186850ed224fc0ef861f0f0a045c02083e90b5a172436b86db140a25d432e85328c3f02547cc80010d7e1b3460e895a8a3b000435f809519da3e64366895b001605fc152874114260a3404a80010d7e0bfc4f98f990d9a256c3c2878d13ce14bc275808301ce13543d68daa85ff025400086bf1f321b344ad8ced131a002c3ab89a3054a020c1048a130cbe23ec362866b0f0a140463c89e702fe2e1c2d98213041a08ac28e893f03be1aa4438887910721ddc750861f05fe042c14b461f854a084c162906d153601c430f46a980021afc366809512b63e644c68ced0cd61e1428089e700161d5c1048a130106300c7248d5f20d919ae04a8f9900021afc366895b19da2634152864d0c9e19ac2d582130cc20a32335c0951f32000435f86cd12b633b44c6800b15161d5c1048a13010619ac41e887518060b148368a9b01ea279c7248d5e8cd702547cc8ced1516041400086bf0d9a256c4c6800b0e12193c326875713460a9404182091426197c47d86c50ffe0b146018141051a21e44f391dd0cc21ddc75085b1041e05f4115893f03be0a5c17f4587855e15563ab87188a3b18441358eba827f0adc54b4095812a0004364880b027e3e0204ac6d30129107e47c871e836f253c68e853500e6257a04ac0010d9a06dc838841f012a13ee2df8946812b000436681b7129e025448486d5128a027404189530e4a497c654441f80021b340db894f012a242423f907101061a143a8874f0e7625244a9895f02b2386429a89450dbe10dc6a8895111021c7a04ac1b720e2020c34280010d9a107c493860f08f2254c27d873b12be1b4404a44fb8c1e11e492186d10d9e3fba23cc74f2441025600086cd129e10dc4a8853d01061a146a8895704ee41c42b584790c022e8c04b9201012a1d4492144ad8daa251220fc1b700021b344a781b700021b34367895f0da2020c00086cd12ae175c00086cd086e25444ab80830d0a354420f41b781061a1400086c5036e436c4a086d30da21b3c4ed8a07086e41dc8a485d713d2107e5db8e8288231ee45d043a18112359a1b9c79309a906de36981b685eb1e4c26941b78daa0dcc0db826f055e083c0448a8b09f506de17a871b001a17140db80830d0a1b4421b8fff1a2e21cc57483a10c1a34dc8dd43a1836e0bd438d80830d0a00342e28fff10ea31044398bb315d210dc68b8373083e0e84088907321b6020c34292b312fa1f0c6058410883f34dc1d0cb8717960adc5e6437385ea0dcc00681b70742261429a871b0b8a21aa1d0c1b705ea003458d871b1a2e020c342886122090dce006898085eb1b3c55c42b186c622220dbc74f08be2e7415b8a8a8107000436286bf0d9a020c5058959141a00344c54083810600043648f8110161afc4fe813f801a261a041c0010d8a1afc0418a1120e21b44303813f036e1d64369926b087a12f490e82691b4a05c20dbc13f00021b1483886bf14221b4421b89e913ea41ac89481b70da6494486d89db12462504111c09d05be08ec5d641b780021b1435f8a110d9e06da0fcc09d175a0b7a0dbc0010d8a41ac09f90710d7e284436884370c0e06dc946927f131d04fe00086c50d7e28443688a07137204fc3ac875b0e8627d436a907700021b144d286bf142244a416486d315da276a09fc0010d8a26e483886bf14221b4450384370c0e1b54894813f124600ac95a894116821b4c4ed413f8da648744ed86cf21b6345c91f836316962502041c08300021b3435f895b0c0e1d3432187110e2604fc53d82b107d20f946348e97030104fe321874d0e261c44303813f1ac60a9c75b82f5258904fe321874d0c0e31dc57c40838c86020c30385870b59020e32180010d7e04fc04183891409020e2db80010d7e04fc59386430b5a032c04180010d7e12b4509413f8446000435f813f140a000435f864316f205fc2d486a9142605f449f89a3164e107c36f897506e61e348bd83e30dba35cc270867514f207e21b9c0010d7e27cc4f383a1171904fe00086bf0c862de4111817f0b521aa4509817d127e2c9c2db8373095a1e343708785027d12b600086bf13e6279c0ea852f0f1e21c43d684d501ce30744c6441f87ba419c1978c0d078d07e60fc86b286e7284c4d1897520da08d43348cf28447190c11185ae85cf1e144c6422380021afc32182230b0e314459380cb234a0e7a111c64318a22c9c00086bf18d216d44f98a050b92032c4f3808301a729fc50940838e7a002c4c64001836a33548548a5f01a627040da8223139a) (q (ReplayFast.packedGroup 6 0x2414489c6e70001241636a8a0f127a1b445018973134227ec8398bd491c321c439148b9941e25cc61a8bbf09510126506804912b200043738c5e912b1d4464548898d962562024c0491315221e25d800090cf03344f24833948e2e32414c6c712a51bbe662845308aa3d9c1a586608bcb01cc21b86ef005a179431f84bb20521d9e0468e148ddf03340398a1521b63ee22dbc5b700e63f3c066866920111bb637689ee8cdf0bf430a846709661d64380846704ee09b433746ed8cd227da337caad23ee13f48d746518c2a09cc5b7875b03ee12dc02e805918dd0ce613684bb011a3b2c81e8ddb04210c5e82186c31f9d0bf63688467019a01cc7f3865105fa172430c818523ee4844633901304da402c839831716c6210c53a86ed170a49a42948ead23360ce2271cfe7057241cc18b91331996280a17ec0cd2432033417e901286b7114c22a8f67068201c6038804e85730ae450742fd819a1b4423382fd0cde138c38086d5097612dc1ad44e38cde01cc066846705fa1bbc3b3435b8056194457a8179198a20a41ad84591ef2013c02083bf120a33ec2228fc90b2e138a414c44f041d1bbe377820f05ee021c2828a8f009d0bf63378467155a47dc27e91191ece01c417e90d710520502337c4670cde47dc55684fd22323d9c03882fd185620a61a2804e8cdf0334809866f019a01cc368921105223f9c233826d0da649a436189fb14023f3c4fc92311f4a21c44d88867107212dc30c87070c5a1c0427583b30ece0a6482046ed8a6a44c2337c0cd0da201cc2338449099e1b4c15fca0d13fe281c2e58a1524223f9c7d39269070632a4439887110522ecc41c85a30cde0afa253c6750b8d0cfe4a482c912bd0bfe4b68b0f12d10bf6066901281f303e42748acb1e8903e6004805701f105ce1958323027a05ca066c0cd0001033e01e8c8722f5033606688b9019e0bf215cc9bb025a28220b1c11f038e082c15c40cf819a22e488c86ef1b1d03360b182fd0a0e20cc06684a712923d9c07a88870dd903360e180cd094e256462f8507019e12ec2298d8f0116221a067c4a7038625640b1874f00e6247c06785072361033e50784a313ae3eac36a8973013a0cfa066c1630dde22540b1874f0a0e20cc25381c300e6114c6c78f6701ea03f407d8d6f02ea221c36882ff019a1b5406786d3195a366c2708529226221cc5d986cb1f79033e3659294819b363c253850708a63d9c6b780cd019e058c3a780fb106603d40ba86d50da62cd217fc1c312aa0bfc49386d311123fba44ac4a70a0e01cc4af889508a63d9c07a8887102122563778162911332b436a80b4910f0d445458eb891032d4c147416382c6119c76f871509763adc6598e7290d715e45f58b9090c33acc63d864f1d491f163a785be8e9b16dc4a4895f1aa24ac22fdc52f0f1d14761db8eaa83871b540e1446989121dca179c3631bf5070e2fd86d305e626042fd82f30f8a260c40b85fb0386185428e8613005a1d34369888508d20bcc29e86cf132117ee2fd880b0f8a070c3098615135226fc4988ca106c62dc441a897f0f22358c5b64817965a00022fdc80b038617ec4e286130a3a27e43a68615005a1b4c4428b088e9b205c3a68f07102e003430f4817902e0bcc0004817902e070c2fd8b0912c2070c30a892b0386184c430897c90c72d044a748618da624345a08980902f070c30985fb0c2a147449c89b113f225bc48d86d31682274a405c4490001064600280a905b6064227cca590b7511d677a89d488d31b4c0e1861300020bcc4be800105e614744c3800105e6260400082f3038617ec4c481c30c2a17ec309802d0f8a13e400084bb05e611a41b18b71125511a65298875106a1e441b18d9f08d2261404b851108ea2b0c5ba85c513221b2c82587288f8b070c2fd874d1e5210da27cc1c30c2a17ec309851d0e9a202c36785e509f20bcc7088b2b0a2231746d744f98f8a2c5c40b8d631a9e34dc4e184eb254a13e44d4891312622d044e244f9944213e46ec480b8386184c2fd86150a3a202c2638d63102f25f44c392a5162e24344c48b411255202e28e88e105e71d341798b2a8f8b254436689be8f87015c02a868280eb01d40274793896e00020e1c74d03863bb46a7851d11c10af617083268387070c3258c7b0001070e3a687110386146400041c38e9a1c44389812300822bec53d8eb703860af4392c51100011aa64ea853d13c5147e6e589e0857b1d34358865b0daa1b3c2e286d30a3a48b415e851f1a2e12dc380822b00d61ca44398bbb04322514365896e857b1b443a68f290579147632186070e9a03ae2d680eb0e2112b62598000873f075c0e786b086230a94443828d00e2044c00d42ff8d7a1b2c4ad8b83059212b20eac6092519025631b893881270fb40098a38810714448b84001812a3e6428e8ced012619342d9809519da3e64049864d03aa000435f86cd12b6020c157851d05fe4b441cf4093812a3e6400086bf0d9a256c04182af0a3a33b4823820d04ce024c188861e83ab000435f809519da3e64366895b0a3a075404143119cca002a0eac2af0b5e1934545864f041a411c46e8f610e2a0c440498a9b1319020e04a80010d7e3e64366895b234a000435f86cd012a256c0ea82ff01061a146768f990a3a084c1068259012626340058abf0ed107560418685012a) (ReplayFast.packedGroup 6 0x184c21e81ad03b6105c35743538dca1c0c92d835304de1b1c96043538e06496c0008b250e0612ec36886d50d9e158c1a987590c3e1c042e48ed286a71b4c54e8b250da21b3c7e787030ac61b544fc84bb156a2d944398bbb1766162c5b7835324e62be22c5c7030ace2c9416d858b1cb238bc4ce42618ebe19d4635826085c30b8479c4af58ebe153c2a982618cea09840f786b0956b18dc4f642db85b6415254ec63713a50b6e16d8ab5153a3f9c92886d515e90b6e6fa82da95f318dc4d842dba026250455a8a9d1fce0b6c2b3823d24b6494457ac0b500010b6e36a905485b30b6416d8004956b2bd44a08ab513492bd604a8637133a2ad612782351582496a54ecab5012a2624129925b153a2b0636a8566956b2a742b389411246094c36a925a953b2a744a0823b12452a7604a823b131318dc48d43258ebe3c5c192832302da07d4020492b89821ce215ec16705791d1606890ae8e1f15cc2ba83d5169d150e068903e8a8317e406544798a820b2c39144438e1e3922198d2810fa9034636880d085e3150c54e40d180021b5406841e9869e493422183310b6903463a2898b01a224ac23c897b12c208d417889890bae07a4373897d016a243400f8ae3252e1ed223cc2f11312034449587451316175c0f484790dce24344be8ab509661b3c20286d313222bf44c086631c3e260a55ac1e90dce26144c4874513161b3c55a42f19312034449589610e8a262c4a386cf13224a644bd8479121a07a4373897d16820bc223cc0d103d212ec56086e708f226123a2caf5128e07a44c480d11256258436986e7130225f405a8fa88e8712ec77f40d181a20bc6369898081a31b54068826d128e09dc486827312f626244b08af513161b3c4c885c50cc62f8a068c6d503d22624373897d01a21b4c4c082f10e861d6c3ac89910b8a2bb44c242f183d21b4c4c080d10dce25f44c486d513160bc44c287450eba2644331831d22aa21ca178c1e90dce1b3c22e898b05e22622068c1e90dce25f436a860f13121c0436986cf21b611dc25984bb13020d8c0684af58386447a54dc4f10a562e6463f41e98d9e07a230fc4b316de494423cc02d027507a64c384791fee263c54d89891fee263c4c8898b0cc6261c2e581e908ee187c4c2852f2249187e30f85110e9e36bc22987150e22047c0e58f1483d326444c48ff7131e262c3318af5130a2be40f486d50da625844c090b50c0107a64c486d503d24ada57cc98715f22c82582c74f0a2212cc2298715160a1c4257cc74f24092bd64c3898b13122644297927095af324c38f4acb992a1e9a560cac10386181c4c78eff09764092560c61f1316262436786e7156b1b4c178c56b05e12a6e066898288f3070c8a141e99536260c4c481fb13161b3c4c88663156a263c36a874f08f20c7436992430c1e21cc5d981e8956b1c0c00081fb131e262c36789911fee198c37386d312fa26042ea8b5095372a5c0669016952f0ce421b432982de097c1944a638d9e263482286cf131a08241854a5f958a190c53d8c510e3205ec63c4a598596320a523c4a1172d28e644e8458944336bc2888a20945b12d4512c4551443355404049c9a246403a248c6330cbe14bc2488b62938f227483142858a6a0a1244ac1c31e0521ae22e88948ed71214435435383f60d4a1f8ca4b07e111be243846e8203125c56b40f1890a1daa053c073014d013e078804e81db03b402740f781ee013a03ec07d009d0206040804e80ff01fc02740fd81fa013a004c0090201270e4a089c19dc626e24dec92312823cac4dc49a989da40624d0cbfb16c526560458513069e116a04fc53f013e36fa4bfc9e913ea14ac4ed436b95020daa4b3c9e513d6278c4d68fa5139d24c65068a15140e27a44dc892313b62416244837a8093012448f48e99922285246cc33f128922ee4fa89a502b2248a45cce2b13490c662428318912b43d487584631662027448848898a2623a2442c8bb121e24b411d896290cf14f44b482c9132d0bc6178899081e703cc02741219736083a043c4511c0e331200dc1210a0e021c00d46f987da0c94191811d038a0102160c45d0ad614ac1608faa8cd70abc02987128c7f3bcc1f6871281c3023477982671e0a308c63d4049800203844ac8c8b10ce01240a4c6cf141d012602480e10daa1b444d089730e36256411686d313ae14f445c404981c225640248c8a82771b4c13a814880931b3c5078275027603844ac84bb009226d43688a030ea21b4c682870113ae27942e483630a4e120436589f1114227ea09dc4bb009226d43688a030c7e48a409d8a0d2476279436786d3141e275c22983630a4e144424089f0829305bc616814916d118fe07089590976114c45a8c5f0c1e4b2c79885ac858301cc4f2413ba06e038625d808d08ae012436a80b501c209bc25d8d711c0205e402783450bc60102070c4bb00120b043358ecb02fa0fa446c40b5811a09bc016863f016a1b4c44283511c02483410840b581c209bc25d8bf302760b047a980b4809b02348454049809201344f286d1086e1b9c4fd888904ea1bec04682ab041d01360248275009a225437c8c5e912b012444a804d9226012426186cf141e1b4c4eb853d0da2280c4ac804d127a27ec2e88fa280932ad44828619004e09dc36882170092488c3738e8680933edc02449058d9e))) (q (ReplayFast.packedGroup 6 0x2272196c08108a90c5e2e0897885c7257c6f481ad8386030a0bbc3170d2105c676f843682d70a1c17282e30009036e2b48cdb01a1035e3098759087a05dc06b803f07d64b0a06bc17701ae05c425e86130eb21c0421e84151bda165406d816502d634540d68005065a2bfc3298358882b035c25e86130eb205c421e81c30d9e1b4436984370a4a05ac20b41e5807e0fb4961417791da1d6421e84bd0c261c040b88df901b6167420a80d70d9e1b4436984370ad201540f240d782e212f430987590e0210f40bb845701ae37e20bbc7590c261b4c3688171097a1c0421e86cf02ee06b406b80db155a105e2ce841700b201542b444179e76103434141779bde016420b8f3a82e310f43ac8613097a00a436886d302e1030e0bb900b02ee202c4e680c315720ae6288874f160a47d496e920a844f14443a791f50c7a117c0f4c3eb15f505de0618b87142a483c40589cd0d2a030c25986d121b622c465c82ab02fe4512061c80b018628544fb89cd02ee1b9c7dc41778da2283c31982b903d1030e4fb89cd141e2dac06686d1141205dc113894301861b4c4dd89dd1a2e0e162ea8384844f282406689f7141e2dac2eb86d313ba345c11389bb070b0d8c2408c04844f2dac113875104ea1b9c44a8fac844f283c2eb89a703be14cc94141778da228244e6817703d31b4c4ee417796d6283c0668925070a00a44a189eb13ee089c4dd8177040607a21c2c0c30da626ec4ee8d17070907a60f48810970f1f144c843818f7a0e025bec4b71e952de636389da96db1b1c4a84b6b8da205225b4c28f01a12d9604b80e700e9151652c8a6d0a892d4e6dd8e1c969f01244f289f113ae25644b9925505bd05ce63d8013038a05ca5a5c9f90cba27ea59ac00d01a12c9604e851589121de20a4d07302921b3c28a4149a0e60522590ca070cba2832589d149140d2c3e4b98be912e12a4632f8ebe89c72c4c2714a6b851a0342340c21102fe2a44107460d8d761af436089a5133a29ac4a443ad8a5614d434041e9869e183425b83b1075a10240f44b0986822be644e845495830d8c2448d0c956b0d8c4c94a6b94d6218e63d82b510c529ae5358a9d95162a6604782b71d3d29ae3c2897a90c731ec0bf8863042526261a485b290c731ec0bf851b151611442d9478d90c2218c63d85070e1205fc3c648638f0a2e2c54547c7810200023b3c98912ba249c3e3895b10c6255c2ed80011c5a1d9c4af8a6b0b76294c42d894710c21cfc8d68fca94d7257446a873d10c2251a3b3c863128a2524953904b0ecd26263e38fea90c7218c3e3895b1212251436e894f0916027436b895f11b21de2434c5ed1ad6190c4ac48638f8e256c484894512924a9c493895100e6257c431848b1496254c4348c3710be1af435f8c2f12aa25346d0894a90d32514484807312be19ec4a448638dba253a3e3c6d10002249c4a28957005224244a492a710d225542e888630d9e1b4c4af88d9129e0274525821f12a61f1c52985bd0b760d740d68d5090c72514493895710c62422434c95712121b9c431c94b16821b4c4a747678e3623645be458b8e36162a3a6c2c9180518de36388688b1725244ab8945254e1d322b3c6c71291156e363855a8ac7377462a43e380822fd42ca83e308a5156e4a2894b1212218c493453f98aa27ea251cb89062f2fec74141db8eb212cc38040958e061aec92d8317012a1c0c35d86d324b5025638186bb24b62c9436780950eb22ad40ed8c730ac614fc54e40958e061aec92d8b25012a2be43678563016e076c6398b0f0c5e1b4c2518a9d156a14fe36a8a4b0acd128e309843d097a1ae43808a6b02e10d4e29f809b08c50c261358766812b1c0c04a905485b709647004095812a2c820c2c18523ed02561c181db18e6162c38183630daa159c16d855b00e6158c18484a310e62ecc5b880950cde2ad452585b7131249141a944a383b631cc38180730ac62c3c21b8af10e462ad429491f709fa414216dc7030daa159c2c582db012a2d0418bc63713110b6e16d8ab50e061b542b3858b06c62c940fd898919022ba4439831703b60c2444c42db8e061b542b3858b06c6076c639848105b6391c574887315de0c5e367856285b714d42958a9883b71c0c584925b1582162c16d8af90e062c2492d8001166a128c54e83630976262423b83172582076c6614b358e062c2492d8b210e062c2492d8b250daa159c5b7809505b62be418b92c10b162d044c486cb06a50b6e18b92c10e062c2492d800103b62c9458792510d9e12dc36986d51312158c5b78a9d0ace0b6c04e821d17761b2c4398fcf0e3d0c5e00087031612496c5928269062e2be458dc4b71cb10c5e59287031612496c00086d3153a0e0c591898909121c0c584925b03b62c3c58d8ae910e61b3c2b183170e3d2c8e36a87430c2a02d258dc7031612496c3698a9d03b62cc42c541db8e062c2492d8b1b03b62ad258dc7031612496c58d85630a6a2c863698a9c96371c0c58486cf24b510063c78401187d162e587858a8d6b10d435a46378c6e0d4a0edc63703b52c3e38186bb0da2496a170c55705c1150e2a18986807319d401c85c696131c0c7c346b58e921ad2233c4670cde194257ec6b1193a1a0a2c5c63713f1076e36880010e060d4c59284b316de00a404a86d50ace26244fc875b0c5e1b4c54e8b4115f2) (q (ReplayFast.packedGroup 6 0x232c0ce88eb04560354463806100ca14ac2bc881d15d231fc35e88db22ca23ba125c1ad11ae08e44678045008600c401786df1a7e0674475806100ca092c25e88e2849706b446b8239062d09262e9866317c506b65f788d301aa231c0228043006200bc6468550833b0354463819d1186092c12888cb11ae000435d86bd05ee143c47f88ef0c9a161a0d0c60b158906765f780d5118e00040ccc08d1ae205e479340d5833223ec1718249047a093c12988cb119e235c461847b11c6067423b847d090e120c0d688df11b623ac06a82da833b11ec47181a1008601140178031033a34fc0308065093623ac25ec5352535126e0cc88fb05c6094c461824911961afc46f86bb0f5223fa23dc19911f60b8c11e83178dc2233a171c19911f60c5c1718888862f06840218045005e00c40ce8d3f033223ec2ed806300be23dc331884e85c70c5c17188cb008601140178031033a34fc0cc88fb0bb62df43dd885b0d7a1bac00088ef08ee125c4318d588343066447d81a117dd0c5e4758d6311a5068648181a111ee0c5c47f873d071f3c1c000431783321aec47d41a1833223ec4448903008601140178031033223ec0d083170412154218bc2e311950686481819911f623ac0d088d717de1d040cc88fb008601140178031033a34fc2ed806300ca3bcc157849b09d61c4c8c6862f114906860cc88fb008601140178031033a34fc2ed806300be093c17188cb0342066447d824f008601140178031033a34fc2ed80650f761ee43eb884710221af462b800111de18bc431871685c706645534247819a239a0ccc19911fe070c5b5819911fe010c022802f0062067469f81c311ee175c64d8dac845f14bc89841998332000436186e711dd066636988e3033223dc0218045005e00c40ce8d3f0bae018446d824711d608bc7d28a9b16a9091e0218045005e00c469f836300c6017c03286cf1206198c6d68177108e239c623843723ee0cd41c7422f862e236a0ccc19911ae010c022802f0062067469f84bd11960b8c12388db0bba08bc369918a845f010c022802f0062067469f819911ae12f446582e3048e236c2ee87ef0f7a2fcc031805f045e0682123c05f00c2494436986d51186091c47188cf013a2d6a171c8cb00860114017803105c6494436988c311c611fc46f86e714110b8e36a88db05c6233c0218045005e00c40ce8d3f168211ec24088c311be187c47544bd8332235c0cb86d5119e12f446d802d0d3a11dc18b86d30276238c24488c28d3b066446b86d5119e12f446d8043008a00bc018819d1a7e017c03286cf0da6240c34e88e2897b01840328613097a494436986cf11d6230c47189030a6a1daa0ccc199046a2fce36a88ce833306648bf86d5119e0b245f8c6cf12050666031805f0faa1ee40cc4bef8d82232a427c84f03412fae3a08755120623dc32f8be398062fec6d6419d833a1b4447d803100860114017855097af14bc657419d833a2f5636888fa96fb018c02f819893771b1c47f419d833a1b5c481419d9376236c2f8806300be2c5447b865f03392c5600086bb0d8202bc47f88cb0c86218c8bd419d833a213e4278dac937700044dd8b7d11f526ee61e862f137623dc03180650bda2c543dc88470d252c56031805f033926ee58a88fb038623fc5be89ba962b2b3c0f58888959f1afc46f4aa78d8223ea504c6cb258d26ee36288de91131aec47f481185220abc91788d68aa31af496340d59e2e143c06a449b891e125c24d848311be236c2a888c28bcb027406345e38d864b1a2a8d19911c50c5e475848105c71b4c47141ad891611f446f808d1185030e0208bf5154d01ae0d68a1520ea01ac06142638b5a16bc1a8817b11120102035c26309660c5c3ac861500d61c02131c0c300020c5c13181c3142a0b8c907833984ee02347008ecb0672105622b85e3159d0b8e18b826316de1054368826d0daa0b8c2f286ef230e2642171c31704c62dbc36986d51021098e3688001096e12ec015831704c609cc06181f70aa219440eb805c84c70b8c0d680c3142a0c5c30a89bb04c63ee24ddc317000212dc25d826d13ee11dc2248b15137624944d3815914122a6c2f289ea95ab194c32391028d3b177456a43298ebe0ca234dc679098219dc00285af0d3616ca170c2e104c11a6e3a3816717de01cc34e869b057a166c2ce844b17e12f363058ec29797021422c4bbf8bfe3b0a56ac3630cd22b52292c03f007614925adcb5b043901ae18b826d00d5098e1318c44976f11442258680975b17cc0654bab82aa1e02102c703055e3f74102469589423d4c6c88457116a00a444e804106da1a525d3c01700e92e866b981ab09c12e6e2d692cb0cad2c0e581906e973317dc0654b8790c6023422c49a98a6226a2581c9910ed2284c35e8a0110c2000257fc4fd01f615342724ae58a0e1c5a200c63b08012ae67f786c71f4d27360e3811f008113d638f84f50e4125e611a850291db49a428f853d174d12f625e840490cf2c0c7aa44f590ce13d220bceb7050d0c5e18b8913082d22560468e0108ae0d2c61546fb84de10dc37d808d15ca3802408c92513ba25e44d389f707e226440068a148d2b0f941d443178d2a24944dd86d312861b4450486d5062d1a5636a8001016a0b8a2e0c0fd1ecd117e0468680882f030c0e1900a882b070c95743598692) (ReplayFast.packedGroup 6 0xa9478841a583ee17fc52f419d8e8219aa0b8c265150a182c0be82ad14b903566ad817b18f5030621b84b30e9e05c2032c0f300e9018e0db895280c317242d68a1e80bf015402b816b0285011630b8ec2808714ac2428cc280631e04017c02f0062010c022819d11f6069412388ff01aa239c21b824900be236c6d085e280bf0354473819d11f6069421b824923ee0cd4556807700c606b44718043008a00bc0188d3f00be0184032836309120e343f787a5018202745f94249834a03545aa8063035a238c0218045005e00c469f806100ca23ac18b84852535035603181ad11c6067447d806100ca035447583170ed62fca06ac19d11f612b40ce88fb0d9e240c19880d5118e09dc46f824911ee076c136839e8493067412488fa8663067447d80d5118e172430a855084ef067447d8bf300c606b4471847f033a23ec3678903013a1b343bc88cb0592101446b4063918600040ce88fb17e2126c0ce88fb09760354463824704ee018c47b875906720e7a031c24711fe010c022802f0062069469f819d11f61b0c198806284ef126c0ce88fb0976035446382770e02486c2e4855180c623da24dc1a5033a23ec06a88c711ce2a5c1cfc8cb1376091e0ce88fb048e00040ce88fb038623dc124c043008a00bc01881a51a7e092448180630b960cc62ea88ef0dce236a124c19d0d9e23ea031c1ad11c6010c022802f0062069469f806300ca16320d6c19d0da623ea0d2cbd5033b00c40218045005e15440ce88f7008601140178031034a34fc2e9806300ca19745a241a5834a035446382c317dd06965f788d3000206943268888834b0354463817d20c6023c5458888833b1a7424d88d704920354463860b034a06b4467819d00c601841988903073e0b1418287d517763a4c57088ca8663126c46b80d5118e182c1988de711950e7e3a3839f125619c40ca449b84921afc46f80d5118e182c3af81f7158a22241ebc64314f6020a198c1ad119e0f5c1648b3b0fa90926567824911ae0cc448186bb0d8223fc465864310c62dd2198c1ad119e067419883d6849309243aa88888493092444444938942208a124c0d5118e182c3218e971652035446381f7049248b223ec50f1b910f5e0d688cf033a018c03082c906090dc625a8a2084e3218c22c835115f6084a125c1f704e1092606a88c700021b0435e88cb11de07fe308817d1555069646980d5118e0694162824b08fa235c16982d505ae001448181ff11b6124c47b824911e61b74302837111c6171c1eb865b19d5124e0d2824b058a11f446b86bb102e23fa0ffc2c508fa235c16b890303fe238c1eb88731132239c60188f7163a22220ffc19d008a010c018802f0dba34fc2ec81fe88fb06748bf847d0faa1f5c46d447d833a45fc3ea83d711c6000425085e48497000423b824b11d6125c2f288da849711dc06a88c70bca236c24e824a84e309c458f41a5834a11f424d849308ee179606a88c7114a000224dc49301aa231c24d88e30d7a000447785878942161a24dc1ad033a1b94031806108ba0f5c37187d5103a1c6c1828b5511ae126c349447d834a124c36b86dd1206238c2fa88f708fa1fa41ebc79f154a17941eb88c288fb03544638045008600c4017847708fa213c46f45f58d7a2c544774493833a236c24988eb092e17d446b917f0faa1f5e55286eb0d7a17642f588ef11e62c5447b45f591b61aec47f84bd0eaa23dc2f58bea897b0a7c03380930e25124e46d8493097a06748bf87d5154a1aec37588ff0bd6358c47b449381aa231c249849d0fad092e2fa88c2834b06b446786e5034a204416488d70002282446d8497093a23ac461824b139128260d2847701aa231c452c045008600c4017884f8b0e1542408c0d5118e240c36c88e30906122c23e88eb0faf230c46f85f583322fba2c3c611172d06960d688cf034a1e743d18ae70b0e230c2fa890316aa1b6447182df0d7a23ac47786bb11fe1cfc2df45f5835a233c0228043006200bc16488d70aa203542fa88c6834b06b446780d5118e06942c388c30bca238c36c89030d7a0b2447788d70beb32345f7458790ba0f5e0228043006200bc2a8819d01aa231c37586c10b9217d446541a5808a010c018802f1836161c4818b550db21b5c4718d3f07ae1a4c444873f03491a4e475852b1a4d0f5e317819d00c6019435e88ef0d3a23dc2e983d70d251a7632188888bcb06b4467819d00be01842f24587983606b446786e500c2019416488d70b0e23ac2bc918d0a520c5c29784eb11c6239c36e80cb09ca03d4270869d05364a2234ec4e109ca03d406a88c70d7a23bc91e92cd02f644ba2c3c1ad119e0b2425ec8d70937092c444447b896a3c9c04588b084971d5c14f81a501261c520d6cbef035a035446380010d7a01340be88ee835b035446386bd11de0b8c0ce88c300c2017c0d680d5118e1af447790bf00ee03243d1885d008a010c018802f11b6092c36e8d3f0bb22f6218bc52b0a6a2d52171c25722c9092e46186df11b606b40ce80d5118e017c0228043006201840178d3f0bb2462c3f787a501921af403b90bf11dd06b60d688c3091636220d6c0d5118e1b84471848308fa23ac0cc88de833b067447581ad11ae08e4467824b09063622125c1ad11ae08e4467824b0dbe23ca125c1ad11ae08e44678d8904962d540d688d7048a)))) (q (q (ReplayFast.packedGroup 6 0x89c809813b0d9e089c368806b0daa1b4c02e814911da12a44398bbb001a479493480b51fe609ba05ac13b0d9e089c368806b0daa1b4c02e814911da12a44398bbb23ca49a400680b504df19ec0e840b58a1e12cc36a819904de02d444a8c2484e72fd40258040844f052411382b8829312cc0a48daf0e9e14445ce833b0e210526373813b00ba1b3c03586d30daa1b440a490db16d644ec27a414982761b3c006806b0da61b440a489d513ae265c4bc893282931b4409d86cf00d61b5413984f90291162e37386d125661b3c02e800d00d61b4c2e5859d0b1913e625988510d0222c41ac8eb484e71b9c36892b302761b3c02e800d00d61b4c37886f504e648745b585b70b3a3b5a139c6d10d9e01ac36a81498c6e162a09dc05d001a1b3c03586d30da22c1409d826904e609d427c86e70bc605242db45e38da21b4c367806b00ba1b9c2e5800d0bc6198c4eb8049168226d22f2c9db1c5226e22f1c6d10da61b3c035805d0dce003495989311dae16743f645cb926624d449d893d120e241449744f982762c1413486d115be08ac00686d324d209d40e8809d09f21b2c4fc44f9801a0174367806b043a2eec365887313c21e9c4fd413b8da21b4c367806b00ba2c1409d88ed16d612cc3ae87010b9244c44398bb31fd216ec8a9413b96d612cc3ae87010d9e0174006806b0da61b5436886e70c1e00b409d85b709f224bc49e8933126a241448345b7936627544f1891d013a122430044f989661d7438086e70c1e1b54016813b0dce1c042e4805d001a1b3c03586d30b1a16744eb89ab122a198c11d801f09f1167629e8e33135a279448b8c810cc62cba2c6c6e7001a1b3c03586d30daa1b4476b866313ae01244da90111f42027411d801f09122bcc340879d1cb9087e04e823b043d00be0178baa8b0700bc68f4401805e10022a8c02f0e1d1476017851c8a9f00bc441447f805e19b214bc02f052d119e0178de0886f00bc51e440d805e1a221d6c02f10d90d6e017876e857f00bc3c44047805e011a100c02f0f0d00ce0178032830b00bc3c140c1805e1db2053c02f0efd017636986d1014e1b3c36a805d086e2ab48fb84b31ece44640c2828303960a1c20691f7018201ac33780fd20a60d047ed85290b060b4c8a88fe8830b1b4c36880a700ba47dc21b8f6709662ab406086cf00d61b540c28c43081a19bc10080d71b36160c2708ed30a5244da100c6d100ba030436786d50cde080202ec6d30da2029c02e84b7057e153c233805d0da2153c37d86d3014e1b9c23f8095096e1bbc066800d0d9e01ac36a835b09d60eb41368f0b21ae0a44383886514ea4afc18e85b71f5d0eb644283ad10e62eec3619269133a3ba448d43ada57e3ebc7c683ad11ea2bc4889435b8da61b4405384b706b5153e06686d30da2029c02e85358dce404a1d6c99b075a265a23fc05d057e033436986d1014e12dc37386cf0daa27fc7d986fb1482119e1348e58857f033436986d1014e01743738449099e1b3c15f86d10da60334053805d0dce484480986cf00d61b4436980cd014e1b9c9348535226221cc57486d50df607442428a6885fb114c06cc3411139017636986d1014e1b3c02e80cd01b20bf432381cb03923e9c233820d04261bd41ac92ca88cf1b4c36786d10d8e3fba206cd5500e10bf606c80cd00ba1b4c36886cf247a05fc17e85ad0c0e2ae217ec0d900ba48f40e38a6b0da61b44053805d069203f406840d980ba1b4c36880a7198a03647b38351069203cc02040d980ba0bf436986d1014e3314367845908a612ec06c8d6f14f23824002814b16d10bf636986d1014e331417e840d09ce3d9c1f08dfe881b1b4c36880a7198a0a0c37986f7081a3de422c92cd00e22e8467f84e0881b0d442d58d9485fb1b4c36880a705fa4b447b3834901e621ba17ecad90b59017606682fd00ba484217ec0cd0da649a202ec0cd0d9e01ac368853500ba281c4ff89b90b9e3bd202ec6cf00d614d436882fd019a1b4c053800d0daa10342c1805d257e21cc5748467152e404a233c4e30902119c23f44e39326292c488447f923a173c48d44678a6a292c6868ab5133d017630a8b6f08ce09cc0fb874300ba00ac580440d8d9e1b4c3688e8e85fb033436786d30da249a490882fd09c5003606886d5081a25dc0068945038625cc36989691b0a1b3c03580010d9625bc37387c512ca25b417f84811745103636a90d30daa11fc4b686d312d2103437389651b0a0d8c367806b0cd22334624887288ff1b5495d86d508fe25cc20684b310a2434c292c607095b194c437449b9aaa227223fc40d0daa1b3c03586d312d2361438192670dce25947d2896d0966198c368849b12d610dc5568d5508fe1c7c294807109c911fe36a87031b0a1a14933840d0da625a437389650da217541b1847e8937103436a86cf00d61b4c4b48d850e061a1493386e712ca17541b186d10f4e11fe4398bb3161d103636a927c83cb17741fc41818eb2181c23f86d30d9e07942068569030107962c7811d03ca485c02041818eb2181c0e1859d0d2e16bc24d85250301126e3678bf5038e200c068447f8d9e1f0a21bc4fd014d0e7e23b8a1b1d9622ba1c6d2591a7a24e219ccbf51c090cc6601898a862f176c50142778d7625da124cb991735091e2a78553000903b604280ed024906de2f58b62835b) (q (ReplayFast.packedGroup 6 0x46ae80499c06023420a8ff28087000409d86d30086276c02480b704ea35740e887ec8093010c06886d3122a04ec367806b016a274402e8a5b0da2275468b89d724d2012448989aa81a31b4c021813b13b606f406884b71ef903460de86d3008603444a7813b016a131c3ee852524d106f63ad86d3008603444a782690d9e01ac05a805d0da2345c38085c908e90446373926881a31b4c021813b16f101263318abb1a81010e09d86d3016a0034368804901a2044450389f5037a221c49181c321da010a0dec0b502760444068804904061b3c02e86d3001a1b440de89b91226404a0e1c13b04061b3429a89ca837b27d4503838318fe1b2c57489ff10e606f40ed8b6f06d506f64fa8ad106d50446363804881a3012402e813b0d8e27a2024c6cf0da6017405a8d17001a01ac368804912a209a406881110fba14944f08b1b13c6277c4d68b2309020d8c2e789171a1a44cc402865b14a619445b889348223017402489bf02762e7a068c13b00ba27a436880b513be1b3c36989670d86244c4f04049827602d400686cf00d61b440e180d102222c4c00081bd1a860b7c02481fb0cc612ec48e41bd816a1b3c02e86d31a2e01ac368880115d21eb44399065037a0a6476a4111816a04ec367826900ba1b4c68b800d00d61b4438f887315d2044450389f51b3e0b7c4dc89230986074400041118d9e017409d806b016a03443698d170e3e21cc574800d022211dc00081fb05be122490886e7135d07ee09d82690da20744956891d21b6162a0e8cecb224602345278c2482231b3c02e806b016a1b4c68b871f10e62ba408880011c06023425d8bb91fe5044600686cf0da6017405a8d1717221b5436892ad122621aa068c26901a21e4c72c40d18d9e017436980b51a2e003403586d101a227bc4d781d10e3e21cc5748ac102222c8c48c41d18d9e02d436886ec81a30344368813b140e1b0c36289f9138a1f7429240d18d9e017436980b51a2e003403580d10e3e21cc5748d9f05be2444591800081a31b3c36882ef0d9e01ac57682c51c7e03420e1c6cf00ba04ec36980b51a2e003403586d112ba254c4ab81c303a2252c6cf8ae910e617ea0e8c68509e20e0c9288909013a0b7c242880115d21de46a987ad103a0b341ad84d317a61ff448041c3816a1b3c09d895d0da2255c4a9806b15be25647d2894b0dce2ec209dc001166a04ea0a4c20b040e06fa09dc6d5038604ec36786d300ba02d468b806b0da2430c4398ae9001a07ec0a482c917ee0cfc4cd8d9f03a1052609d86d503861b3c369805d016a345c03586d1218621cc5dd8b11027607ec36a81c30d9e1b4c02e80b51a2e01ac36890c310e62ba40a48999133e252463f81d18d9607420a4c6d50da6017405a81c3169e04ec0fd86cf1a2e01ac36890c310f21ddc43b8c1b10e62eec006821f13c6255c36582c7045a27e40a486e7136612045bf84250061087e367806b027607ec36a81c30da6017405a8d170da2430c4398bbb169e087c12d89511596255212dc00d0d9e30ec035421f8daa1b4c02e80b503861b3c0358d1702761b448618873001a2eec3738c3b186107ee36a81c30d9e1b4c02e80b51a2e01ac36890c310e62eec00689971876253a0e8c99d0dce264a0c0cd9f1295052614991f2827704ec3a881c30d9e1b4c02e80b51a2e01ac36a86d10002036c5b5872910e62eec5d9818102922d3a0c0c75101b6070c902414996d6000458b81490d963bc44ab414993f231b429f84bb04ea3d544d887010c3224e209dc751058a12f406840db81b6146463d8a7b0c9e1c4a06dcf470e2102d605a800081af08d410c40b580ba1b5436884b3016a1d6406b86070276052406d81fb15aa11ec2d685af0692070404086b10302115206dc149027602d406b86070eb212cc02e86cf0da609e413186530a26115408f81190b3e2d5c21a80da82931b4c00680d70dce052436a80b50c3e12cc5b781c303a2076e2f2894083a312cc05a8b6f0daa187c0a4813b01ae1b9c369855a829302d406b860703b608ac37386cf00ba12cc006806b0da61b5436889d513c61aa44d981490c3e2dbc48e893b013a122400f8e1d16a620240a680d1186e11f414e8b33149905265e1899e8277035c05a84b310a2149206bc0b50eb2017400686cf00d61b4c36a86d10276096c136814913aa278c48e809d03a2035c5fb85151365074636880b5027609b40a4893b001a1d6412d891d04761b4c4ea809d00ba278c25986cf00d610141398613207226cc03b8489003e386c70e4149816a04ec136875904b60174259800d0292101413485c90c2609bc139903903a2244411d821f03360774191832b027a3a54535421f8da626ac00687b514920344599821e83a302d409d826d029212cc20285c90eb2096c0e186d303a249a2139c4b310a202d43ac805d0d9e1b4c78b82ab08fa0f8c1398167063641242b441d1801a089c0e8426f816a04ec259826d0292101430985c90eb2096c367805d00d61b4c4998935120e11a4497426d8c2a09b40ed4149816a1d6409d825b00ba0034367806b0da6035c0a4892d126624d4497890705922c920a4c0b501ae1d6409d825b001a1b4c13789d30292246a137c6d1016a035c36a87590276096c0e186d30d8622e209dc13b0169089e1b1848911e105265a089b08277070c80940b58292) (ReplayFast.packedGroup 6 0x26741028e2d01fe133c35e871505fa1cf4593860285fb1af44b780ff09a238b400080fb05fa0cce6c884a116110bf635e89fb1c5a00047ab891b04a21b944d8880d17b2214c42e8a751836001c4f68f1114020b246a58720840b1af471682a5130d03ee71680ff099e1af4372800113a603ec294851f1a4a3f0c1a68b270e7e210423b84b509621b6c36b88c881f71af44e982751c5a03fc372800106160a9438a80fb0eae2cb47798fd713da28744fd8a01123608144b7823f013a0b7c3008791223621744fc82ef8dd60b76029882c840b0b4476040fb861638b415286bd13a609d407f86e50002267407d8fc31e2227b4102891b03f2303c4b741f9847207e2102c2a5050903ee16e86bd133a38b415282850d7a274c372891b01f62dec4b78d4b0e3e21cc552820518c50b7671682a50e2a1af44e980010c922b0c39e8b27091a023c500906305ba246c0de896f05cb095c1cc42dd850a38b215cc15300610a16000808d042640f41cc42758d7a09d213cc4b908b509ce3728aa50dd6081636f8a1e828327ec4f686e51eae246c45b815904a2374c4d8880d0ee2040207fc6c10d7a0ecc000814101fe0814283827304eb45e471642738002141c27384e11ae61c44136827306a20fbc728923b1e86102c6b784a5035509ce0008ae504df3adc4a3426d800245ec1a882498002218c2298459011e21bc2d9817f0416010444e871907de34a4353839b0b221024222420582821b044a880ff00021af44f088630f0a260a07fc1410d821af400080ff12a227840fdc863153903fe36086bb0dca0ecc00080730a0e138427380ff1516193c3218f6502260a0c08684590b0a0d3c2d586df03f61b847f740ff80020ecc28384e70d7a03fc1368ac281ff000471682bb00e60ecc28384e10d761b94102803f07d6043407f8f430ed20b443ff42058d7a000471682bb00e60ecc28384e70dca09243b4820503920104136c0f5130d081637282048493000415d870b0a0e138435d86e50a921614820816b0219050635d89e90d760004372900f04e640a449186bd13fe0ecc136826f04921f444dc849d005618bc039906f0c561c844398875154a31040a08a0d0bd633e45ec868f02fa15041158cc682831aec372900f0d7a05044ff4273876609b4137862b0dca01cc83786bb04921af44ff862f201e1c84439887515d2310413981418c8e19140a0898e84e71b9403986bb13ea000435e89ff201e28340db89b91aae0d3c8c88d91173211dc22c89db1f621dd423082e317360d740148f631139092635d86bd13fe18bc372807320de000427e83ed0a1227d43298a0d225a300c43a8c41036e26e41a7824884df09cc27086e500021aec137900e84e71b9435d86bd13fe403c0008cc502fe48f2136c6e50d76403c000826d04df01744c7426d858a00044c784e124823312134d063131d04d635e86bb170a0ff460181350e3600041ad84370fea0ee42678e4904c609a45458105018109a6301849f13a5098e4ed849f13e9096e1e6833c845b2274109421f96d618820fdc08f04e1076e36f9072827b19142da405d80ba1bfc2e080f881f7246c24589d281f3017437f8a3880bb01cc02e80f90a5241541a48f7919fe00148c981fb14f203ec6d08a13134626dc10f833303b604f41bf80410b5a307c057862f127e282c2f78fd8843f137c1df909483f711ac23884d881f701741a48cff01f600148c98f7900e629e46d081fb0dbe032c1bf92cd066507ee1a48f7900e61b8c60f82811d6a010405786bb021903ee8148f53035503e607c80fb043e331426e81fa843f3f2441082a102d503ee07d84e1198a07ee82a81db86924b2c694813d8b86032a07dc0f901ea01745d483c109ba0efc62d8fc91856116414382d320aa3ad4966854117b9017607d805d051e052c07cc521204d017607d805d0a0e220202ed01300ba224c07d814b204e3efc96580cb029603ec81380f91f7e4b2c2a0845705ca0b542728521028e04f457f86dd0fe2371c22587f1099903e607d82e505aa052c27290270a42113422892cb019617dc07c8541005a09ec8e440f981f6139422680f882773374152870b000204ec5d68cdd0e16074675b83510b5904ee0398001201e04ec2838cdd1f1e0aa475b82a711620d442c284b521a904ee0008ae5201d04463a482dd0e71034631d80a6816b27cc4ec91090a5601cc4f340499a3224fc8ec89748087248436e89d9013a33943e4879105be38744f98f5911890036000813b001a1b4450380b513ea0344367806b00861b544748aed1372012429a400d816a00340008049105100360008043001a01242b3400d81a21b3c09d800d00d61b44578887315d2000402481110d8e255c63f853512950446024805d16d9012608884bb027602d402e80488223000436a80b50d9e010c369813b1482044436a80b50d9e010c369813b14820344006806b0da2243c48e891905922bb427186e72559044606880b50d9e010c02e800d00d6027408881d103b612144488ae910e60a120edc09d133626bc164851483a30344367800d016a010c03586e70d8606f20e1c2fd08a906f64ce8a4b13d904464ef83f11331034605a86cf0276010c02e86d31a2e003403589d114b6265c57788771836034448a84311efe126408889aa81a31b4c09d89db00ba02d4363894f016e))) (q (q (ReplayFast.packedGroup 6 0xae636083b301fe026407d81b712960cec0e3894f05521cf44a4895904e617ac1da83b70dd609d455284f3057109ce37282728677071c36080fb076603fc04c81b7129e1b943178a8b0c8604144ac83b7076a17ac13682050e82252415c8aa50dd609ce37083bc84db14c401841c78d820ecc04c81b70002071c545851b1d66251a102c95912be23e41028b84838f1c4c1d98099036e1b040e3826e82c7058c2d941c7951200020a6c863029906de0c0800081f702641d9800101f60606431826d02a307ec000414d84e61c6207dc001013203fc29580fb15d2118c5528bb30d8205340e3895f02a225640db82f9067630f40c0894b079e13cc2f586eb11f21c7c43b8c1b020204ac05d858286771b044ab8a331aa216ea0c0c52b000230f42e6894a82a3000459686c1013203fc29580fb15d22a940a6800103021c5c63d815112ae367c4a5860901aa249c4348fca82a31b040008c5102a205ec6b5892683031b0407f852b01320ecc000833b067a0d441f780af087206044ab433d8d8209ba19dc0010a3209ba0e3c6c100020aa40db895916ee2dd463d81c718a2255c6cf894b05fb18246ad42a980021d0453787130a3229ea0dbc6c1000206dc61e815103f317ac4a541b78d822524342846106ba00044ab8a331b3e3f2c63182a91295053604c86c11516053436080990c8625640008a8b0a36193c326862f076603fc29580fb15d211841ae8d2908c62a945d9856b0dca07e44af88f91c9221d462081b712960d3c4a38eb3050e1da414682d10cc2251422d809d097224220fcc6c112b2000428d845d0e2a1d044a481f914663f947e58c6305530d3c3088561121107e628d81510bd6252c042803682a31b9437586df077903ee07f852b01321b04000887301f618340a881f91516190c28d82b312b22e145b9895e83f3026400080fb0c1a05443608a8d013203fc439800101f618340a8881d0d82205c4ac81f9129630f44ab87a71c76257a0fcc52b0d82256471b84eb14de107c4af41518002218c15782730e2d03ee04c83b3000207e407d8afb06a2193412440fb83f203fc07d84eb10e614ac04c86c1000205441548b75128e257c75b871f015e479a154c0fb079e03fc27981f902a214ac04c86c1076600044ac82a9129630f451988d50d82000461e8957069e0a4427582f9103a30141ae82fd006e18446ad856102c62424951815919ad0bf617c88470faa249c68d857085df0ffc1fd8c04855303fc29583b7057105463608151013107e607f80fb09e60f3c275881d0a56026436080010e2e2a2c321827312b20edc15c894b0552022c484815903f215e215cc81d057204020fcc8730d820004545864304e625642158e491296257c1548113011624240fc8945157e251a154c037000109ce5458a99000103ee40e80ff0a5615cc1e583f301f5086e1a8864d07dd03ee29580fa82a32a2c0a6c2a9128d03ee40e857502ae420c01840d986ba34a204cc0ff099e1af4000809909d614444f6821b13a6349450e8151133a03ec4fd80d9103a17f484191db0ae5036635e80fb13f6036400080990a2227b40a8899d0436287407f84cf1a4a274c716851915f613ac3728aa504e61eb440d8bc70bfa26c40a68ef905b620b442586ea84e71af410d80010132144407f84cf1a4a38b463d84eb09aa039c290898681b31af400080990a2227b40a8899d0436287407f84cf1a4a274c716851915f613ac48d80d904a20c6440e881b103225bc3d68a7504e63d345008db1130d054600080990a221af410d8a1d01fe133c69289ed1c5a146427586e5102e27ec177815112350bbe00086bd11fa38b210dc6bd0002026428889ed0a3213ac71680ff099e1b9407d89fb05de086c17e808d23323b1c91c89b1101a24e44b7823d04e90bf635e89ed13f638b43728001123622dc0a8c15105ee24e44168b5e82a3217460d81508437144410d42ef8d7a03ec00080990a2213ac07f84cf0282086e36c860282831af44ce89fb0dca050410d86d91f8509d65f384970ee1086e35e8b8513f5050635e89ed000238b443888770f5a306c26a8be701b2039c4d8808d10fa0d045d340fb8d7a000404c85111c5a146457d8c7b09d603fc2678f4d1402180c40b80fa81b303644f640fb8d7a26744f68e2d01fe00041db83b5061603ec89c8db108f20b6c3d692c7123622dc40d815481f738b443887ad09aa039c29040d9923622dc5ca409981fe133c000827501f6026459686bd1c5a3bcc15780011eae246c10d814108ee127422a845301b226c210dce350c05050671682af1c6a1af47168ef3140227ec157862f000227b40a0896f24723f7404781c900822d1c6e98b851362081643a8c41036d050635e8e2d1de628044fd80011eae246c372823f02821c8c44d887313f22a9417741418d7a45dc71640998d7a38b400080fb1eae246c13a80ff133a081417e896f0676050457d833d1e2227b445b917702b21af44fd82510dca0cfc05e86eb09e6214c42e8a491836086c2bc80991a210cfe36e8a1e867b1af44ce82fd12de0814716800101f63d5c48d82511786280219dc6bd05fa25bc1028e2d000203ec7ab891b133a094413a80ff0d821aec3728ac317be3d3408289ed14020ed40ac82c917920a5c18042fd8dc203ea0a0c6bd000238b41f58f250281081607d86e10d7a) (ReplayFast.packedGroup 6 0x1aec35e89ff0dca403c0be8268845b05f430585b08257004c22c40ad81021aec35e89ff0dca403c1d98001015a04ac09a822d0c8e096e5fa8458845b000435d86e5201e1af44ff84590ec22fd209ac001011e194c2d9817f17ea010421d83ee82571aec04086bd13fe1b9480780010692227404086bb0d7a27fc0008351013208b435d86bd13fe1b948078001025605fc79340ad8dca020480786bb0d7a27fc00080ad06920d441d9809913722504506813506d62274095c6bb0dca09a480740ad8766020435d809913722504506813506d61b948078001067a02b46178cf904562d72056c6e50d761af40408099076626e44a08a0d026a0dac000900f067a03fc42d885310ba1eec3f58a490f4604ac10880ad026712d422b40ad8102000435d86e5201e02644dc833d141a250449180ad01021aec04c89b9003e08ac1ff86e5201e1af400084490d16077c1ca860d04b609543ef8977075a04cc72a412b90ba1e8c42d87eb0f760ffc50689411372112403b808d137a248c00f825301920ed409584370fc2334c34581a286d71aec35e89ff0dca403c000817f17ea443c491849d003e094c5ec885b0f761fac056868b06d504d6314813486d70e541c9833506ba11641adcd29113909b6529885b17b104d604086bb01321af44ff86e5201e000409a817f17ea443c116c9c3124504d604086bb0d7a27fc372900f000204d41168477096a33e442d8c4125a629842d9422d826a020435d8099137209b435d86bd13fe1b94807800106a208b41ad8977009a248c24e8cf8845b000442d822d18820104969808f208d0d6e35d8941047a1b9480786bd13fe00041a88bd912460234134422d941a216c62092d30d1e3c5c3c541358d761af404089ff0dca403c000928b026a0d441a48041039608b209ac08101fe0ed435d8a0d0ad602644dc86e5201e000419e826d093e12d467c885b10a6294c53a90b3026a0cee36b906e84db000435d80810dca403c04c89b9067a2834136833b12ed0cf6243849d13b63d4c491433b8d7602044a0823d01fe02644dc86e5201e0004617885b14a63d545038a3706761b744ed433b928226e4491801f047a30bc42e87a310a62b9c1a9809d0a3a26f408480c684db1aec4a089b90dca403c000804d124612741298c2f10b63104969825515b6263a04cc6bb0d7a02044ff86e5201e0ecc000834f013212c415985c90c1217dc3088a37140e2c844a0892304da122c0088cf884db1aec35e89ff0dca403c00084b1069e276c22b820584da227204cc0990d761af404089ff00020d3c372900f13ea081415985c90b4e18242fb86110f2a457404682130026116a159cb970001081604086bb13ea026435e89ff00020d3c372900f01fe133c23b84a10972276c4bf820505660b8c4a0833b11760cf42f68a0d08b2023c329433d805218bc1a78cf910b6214c42e8c4115ce306c7ad857906ba10741d586090bee2c84969433b8d762504372900f0d7a27fc00082551a1e194c50685ed19f2214c53a8ca90db641ba159c6bb1246276c4bb8775047e481a137c17d1281081607f84cf01021aec00084a112fe276c25c847701321af44ff86e5201e0ecc27583ed089a004c2918117040a3dbc7628d0b04dd081635d89f50d7a27fc00088bb0bfa2074574820484df1aec040892313b61b948078ec512ee481c3ba4249811e1d8402040998d76020400086bd13fe30f450386e5201e02644a085db069e03fc1d98249007a00fc34a89db04de023444e8923159234a4245835d073a33e4458885313ea2b9c7ad426f8d761b94807803f00021af44ff8099069e133c34a89db187a281c4a085db08b2115c275850f08ee12e44fa897f19f2215442987ad15ce13547ad889101ce071a124c6bb0d7a02044ff8001069e03fc1d985b30d76000435e89ff187a281c372900f013225042ed834f02fe010434a808f116a276c22c8477096212e408b89f519f2214c57382059eb622440e3c35d012e06066948074813305f43088d5a81031b041d98001013202040c0834f038e31344a941c782a209220c0c1c7013200041d98180838f0204360800112a6144413787170d820264000808112a609bc788895f040a24244a581c71516190c08289590bd60acc450860c856703fc12886eb10a629d423c851c84df1b0410289090102254c4a581c7013203fc000826f1516190c08282b3023e25644a4806d076e0ed42f58251129e1bac4298ae705730d4c018426f8d82000404089530a2202641d9871104de00041a883ef0b220004139c03f007a22c2102c6c10102254c00083710131071e04080990d82000407d894b12a612741b8890881f711dc00088631aaa2be2040c0990d821b941d980010ad603ec241849701023fb445f894b10c63d5a040c00108ee1b041a78d5708ae218c8d6894f04da020207dc09901fe1b041d9800101f606dc4a781c7040a12847a5895704e625643048b9684e71b0400086850ba609cc306874114fe257a139c56b0dca0be436c876884db0db46944205838e1b0407d83b301fe02640db894f12960cec10283fd09a214bc4af82a90e7a25244ac85eb08560ed4139885d183615ec0ab826c84e709cc37542058d820ecc04c80fb036e252c0e3894f05720cf43aa862904090cf6360895f129609cc19e86dd12ad0cf62ec8a3b0f1d)) (q (ReplayFast.packedGroup 6 0x31ec047845486872cd44d1871b1416287c36f897520da0cfc49087cb0cf50cfe00082dd811a40f2137c051166a000c0b0826f055e2cd40008ae5163a282c16e8a1e84df09bc4168817141509be0008b3504de1c6c4ec806f12420cfc3aa8757143e087c45786df036202744ba433f966a00043358b2d143d09be596880c82c3000c0288b3513fa00040b08a0b1e9a3f0c13789b70bd2173c49f8a05071e01440008ec7000624847a683b30ea61d5413489a30dbe25d4836833e84df014459a8001000605845058f4d1f8627f4137893f0ba21b74502426f80a2000c5058b2704dd0cfe11b8bc084df000c50589f3037a0e3a134c9f30a5214bc5c089e6837b000c5058001094206f40478ac305ce000c0008ec71242282c3aa89a30a0e31ec38689e702f243f44ba8237106506f6000845518f61c340bc821282c32cd4342833e828f06f44b7405180a20196006905480a301442e4800d1fd601941b6800d00ca000c49f8147136e17740b041478006003449f806500a23fac2e48001028e023c56486531416175c0b0c6df1409051e001800d000201447f585c9056612e449084b1094202d44ec8477069e019422c814702fe33140b085ac838f207440d8ae90f5a118c5b284d482c313ac00189f31fd60ecc000801307da3b1429189a3022e05642ba881d15d211840e38462828f00041a784591ab60266009821280cb01440068feb0b92000403280ed0132047625c82b281db0234135817d04210266001800d136e01447f5800100ca02342e4893f0bde17745058a05015e463c79380991ec202cc36b876481674b0c91683bb087d026600080650b92000c00689b7127e17bc50580511fd61774502918f011a026479380af12ea16ac7a980b5131a448c5ed86d7045641bc8368219177a1c8a04cc9b7127e177450280010bde282c0578feb0103023409e4065800600344ba80511fd617240008921013224fc08e89b70bde17745058a05015e463c020808f00ca16c41088349222a0a02032cfeb000202bc8c78041011e222c0018081069216ac0a3845504d2127c36b906f00ca05840768c2b131901964ba892113b2027413080b320da01943bc89e6828f00040408349015e463c020808f022e01d436e80b3131a051c84b4081800202bc8c78041011e020422c851304d31b74266411d8476000c2e4800105661284258847713b202d45d7409980a200347f585c9000205f45558051001a3fac0be8001023a307c1a88349001a01440018feb0132263208ec003001a26dc0288feb02fa17240008a050baa282c07f811c847b000c0008a0b01fe3fac08ec11d027b418c4c6411d8002023c52e40ff86a204f2056c6df209502664e380008103000445a84ac80a3000c01ac00d1421000e00086e50d761af4040900f13fe02644dc80030be217ac2ec8941141a281c0be80af18a202b4329400381021aec04c89b90d7a27fc372900f01fe0004001811d047a023c1a18941006a0b0c32980510736283201ac6bb0102281c35d8081006a25dc08e8923047a02644dc800313ea125c11f86eb10b6294c35e89ff0dca403c1d980010b7a0d741ad423d81021aec00189f5023a248c04c823d04de270c35d86bd13fe1b94807800102fa09944d280bd09d611641a882688687020435d8099023a2704491426f81021aec07f800313ea0474491803512ee02644dc8497047e1bac4298ae705be276c26786d9150108f604086bb023a248c04c86bd13fe1b94807821102fa270a08ec6bb010200d44bb86bd13fe1b948078001011a0474115823d04de084208ec00301fe133c04086bb013204744bf89db0dca403c000808d137227d424b86bd13fe0ecc375885510a61eb457388911eb60dac04b835d0c1a34a41338d0f067a01d422c80e706850dae04086bb013226e400189f5092e1bac4298ae714ea03fc267811d006a25dc3728b8d20de0dac36b90c0823b1b948078001011a1aec35e89ff10fa12947ab835106921a04291826b023a00b400b80de86d71aec26786d912fd00d604086bb013226e400189f5092e1af44ff86e5201e03fc000836b134a0e54506839b011a42fc01a8940873726944fa8497124622ec12886eb10ba306c00384d102010e5636d83948733023412c84a50d010e5604086bb013226e400189f5092e03fc1b589a500021b9480786bd13fe0dfc4a0824f0dd6217460d87a310a62b9c53a84cf0d8211248378a8108f21c7c4c783ff075a1e5c1ca825900021b845ed80af21810e564fa89231176007c0aa807a86ff182c1b6c25718890dae372900f0d760dac7628299131d085610a8fde86d71aec4dc836b0db61aec00086e5201e023426786df0dc224c21b5c6bb0dca403c000808d12461af44ff82551a1e194c5708ee312810cf600083511e2e381c0204263800204d422c40ad811e09a2001c0810d761af44ff86e5201e0004056817d00060d441a4826901021b94807889d0001000e3728081201e1aec35e89ff015a05f42d980810d761b9480786bd13fe02b41168a0d183e281c000809913720cf40be856b01fe133c001826318aa20d4529879110b61bac1158b5d0d7626e4503836308ba248c4988c810db625da131c6bb0002098c22940038dca403c35d86bd13fe08b460f8001141a281c0be83ed1e1e25dc1b5808d124608fc0018bd886d7) (ReplayFast.packedGroup 6 0xc4c685071be604ec5458ae48087000c1d9800100860144006900f1fd643342f980db13ce141c27086df0219036e36b8001020e000c006804300a243342f98a0b0bf224fc80780250766284c10f81291142268c0ef86dd13b205dc251841d0c5e086c06d87168253000c0218051001a43342f98a130002041c50585f9127e17dc4db900f076627cc1348b8510ea31041108cee820f00340018051219a010c2fb85f3141613ac000900f0a2226dc4f9842b020e1b5c5094107800627cc1d98001043e09a4791871f10e21eb426a8129020e147207cc8611319036e75b898c80a3003436e83b300a2000c4ec80db124203e402190550bee17e44db893f0dbe25d4095823b013a007c23b83a28257415406d80f9008617dc266800313b2010c0e886df0bf2036c07c80010dae05d453085b30256084a0e8c00102fe16a412d4175800624840008281050a08440bf8bf481b703e400084bb094a12d40ba8003008641542fc893f0dbe25d40e889a301b60cea0e8c0030002448c4c6417581f2000425a80030976129405a84b900860ecc0db81d102ea07a4029c2af00a61c5a0f4c043000603e400084bb094a12e425a80b5076606dc0e881750bfe1b5c3b491a50e2905d6000893f0c4a3d3478391890d4205d415a8183009907461d981b700020234001851918f62bec0d8893f0c4a3d345968a131346036c16d897481b70b2406d41b184d6225a07cc0f9076601460db80508227000c4c640f98006003402190550bee26dc2fc893f01f2248400f888b0dbe1b744ba89d9047602741d180010d02115422b828107d20d242d4911481f3000c006804320aa00040468ecb08ae0fa42d4813c81af0b044eb4093951631ec5e540438006000400686dd0dbe27644ba8043201e415406b80f910b224fc08980b501263f5c1338013176e16b2049c0011242222c11d8b91131a202461b8a4d058a290c049811710dd044e0008bf50a264b2c228833c81f3000c00686df12ea1b744ec86d7142600044d1906d01f22484445809d14961de44f984fd13cd03e60068003000203b449f80db000202347938513084e21ba06dc2350006276472089f281af00340219055201e000c36f89750dba276436b8a130766000406d89a320da07a44398bbb0cf6248407680d7127d036e006804320aa403c00186dd0002036c0e880f903620d3c1a4889d08aa0cf4266816d022506c600085ad25962e2c02040f9801a000c36e89d90dbe25d4490809d0086403c82a888b0dae284c1d9800106a202bc22c821f0362432407c84e083a3000478b83510b620676105845881b700040468fd708b20d4478b40438006003436f89750dae284c36e83b300020144021819d165a036c450826903a20adc2d6871706a229ea15bc00300022a2c385808b02d2044e0928113131907464f98a0b13b2284c49088af194d06760218003001a1b7c36e89d90dae06741428920833b000c00689a3076601440db895b0dbe25d436e89d90dae284c00083711c8627ca021c003001a0ecc02881b712b61b7c4ba86dd13b21b5c509800109d6141c28d8c7b0a22279c54592cb13e609a461e85af0692112c22889b71fda05ec0e38bc7005a282c596906d04f6385402140518006003436f89750dba276436b8a130002433402885190a0e144457d89e713e606744d18a4b171a24844398e01177608ac717419d92ea27645098001165a3f5c49088af013a087c0d840518006003486686df12ea1b744ec86d714260ecc000819d03a224840288285141603ac4f98269073e329a142c00312ea284c1d989a320da19ec5dd887303d32bbc44c852909c2279a0e8c001011a0a140f48458833b000c17390cc82eb25d450987170f0a0abc63889a320da21cc11a8d2c81ef00042138c7a81d70abc71a4051964e2cb44f98a4b13450096001802500a203ac00080f70e160034545851b131a0a34089c00102263b3c02740f7804a03ac0288a8b0002146c001800d1d662632075c0510b9200940758003001a263400085c9004a01440e88c7b0006003428389e70e1a144428d819d12b62b242d785ad136e05ec1a4844b08a224fc016828d050e17742f780f7058a1cb45028a0b14261b7c596897504f605d4072804283a3009402885c900020adc0e88716856f000c137c00d13190676001800d004a0144000886302a20b9a012c003004a058600690cc804b01440018001166a27f40b089d904de284c0398f4d13ce282c4068a1f117a20b42f0819d06e61b7c4ba9191004a3c44258873f15f60adc412402580062764490809d134608dc4f980b5115e056416f876b10120fcc3d28c3708ce00921b9c9a3000213ac28c851115f627cc36f833f12ea0c64490426f82c2000c0288b35000209bc28880b513e631ec28389e709d627644c68ec10a420b140738373157909be02880010766000c59a826f105a282c4fe893f0bd226dc1a18afb166a20b4505800105ce192c561808f20290d0e28c8649069645f2137c00300a22cd48d2800300a22cd413789a302c227644fe800106860b7400189d900a224841ad89b7118a173c50286df12ea292c5bd89f30a7a370c4f3435b80060ecc000835b096227cc525897504ae435c1078c7b011e113c561917d00810d6e000835b010627cc525897506d7095c86b8c7b0e2d0d6e000864b1586))))) (q (q (q (ReplayFast.packedGroup 6 0x20604086db0dc2000c50989d9000601444f3853d008628140128ef48103000c02e905500a2279c0218a05000225d40408c7b010e282c7a68b27165a284c4f980971346221441940878002017482a808118f6000c0218a05127e25d40438a131de6268c32e81df000625d40218a05004a14ca043c0030086281402e89fd0cc6227c41b8a53186e21d40438df71345021e02e905500060ecc00080eb04d21c7a040c00312ea24fc02e89fd20aa01444f38043140a000404089f3010e02e44d18b2d14160264529887501962a8450940cb9de603dc15440b98006010c502805d20aa27f44ba808113e601444f38001046a20cc5098f4d141602641c088368133000c0218025142d021e0018043140a017482a89fd127e25d404089f300020234490823b010e284c000805d20aa3d34001808d124227cc02889e70086009450b88350db21e4416f89d8810f000c0218a0500a2279c01280010a5e2cfc4198a53134621d45968c07141502060008511164e03ac1a68a0b1346400c509405d8006010c502800100ba021c4ba8081013226dc8878921017224fc5a089d90176381205cc00300ba00040be80b908b20d4409e40b98086017400180870102000405c89d90177127c24d40b98002000c887892112ea02644db8a05004a089a04cc7d100010206001808712ea01740218a05000202044db834f1b22036c22c40818006021c4ba808102fa24fc0218a0500ba025c06c8920812f0094001800123223b2c4db8477094a276405a82f28103000c000809706a20204000809700060d3c4db833513e6021c4ba83b3036e010c5028025124222cc04c89d9013a0d8c5a08465127e10ac505860b00062844342823c8133000c02889f313ce010c50280250db2034a04bc05100060ecc0db8a1113e6021c4ba805d13ce010c502802500021164046808f124216cc2d886531416025c4db8d4509221b6483740978002364430889d9127e219c16f40878006010c0438a05004a1b8436d80b51dea284a043c05d000601444f38043140a00941d98001012e05f43e8910f010e114c05c849f01322762043c17d127e24844db801f010d02e600087d104c6188c2d64099800601740008097221e24843e889b7076601444f38043140a16ac13186db14162414509409780ba00043e88001009a0ecc0db809721fa0dfc14886e10006282c50886330006282c4db8921142201444f38043140a27640c68c5509a22fb44174097800626dc02e8043140a00941d98001127e025c2d985b10c4604d432986a30d42116c1098e050236166c36d847713b214a481a8a12812f000c4db8001009a248400f805113ce010c5028025010f0cd44db86db0dc2284c4ec88c51dde0d8c1c8405d876606dc028804300020174043809711ba026428780b90b6616c43298f0f0c4502e60018087012e2374000804300a20ecc0db805d0132143c10a89a313ce281401280cb096224fc15986090b661b6c505862f0dc2284c32e84a313b1026646e8106812f021c02e800300a2279c0218a05000205fc5fa89f3012e26dc04c8457017212944ec80b518fe2ba443986db0f1e284a05cc6e109990266000800300a2279c0218a05004a0ecc046889d11661b6c69486e114260d7429389d8812f00040bf8bf502fa021c02e80030086281401283b30d2a276405a8097011a023c44e88af00821b6c0ea8d291426282c1ae8f1e812f00040bf8bf5000605f402e8695016a27644f9893f09d6115c25c80290006000422b84b9124211dc02889e70086281401283b30132025c0868e4706ba34a40e380750aea039c05d80b909aa067c3de8812821b000401283b3100220143d68a5309aa16f4073835d03010266001805113ce010c5028025112237f44028ae906ba294c40e8573083a0eac3048a16810f0174001805113ce010c502800112ea021c4db80cb127e02640bf8bf50d2a27cc4ec80db08ae12e4111892081b7000c4ec802507660004046889d124222bc694809d06ba37f204cc003019624fc01283b300020264046808f124216cc11d8653142e20dc61b821d013a08144ec4099813216ca065c6111469021e001897500ba01444f38043140a00040438363019624fc07689211902201452980da820f148c1f685b281b7000c1168c551415032e1b1800116822dc44908835011a1e4463f813313e5021e001897513b2021c065804300ba000c0008f53124224fc50280d9803e08ec012819f0f6a299431585ba8197000c646898c810f000c02e800113b23d4c043850f13e6000c4ba8921134608dc1d981b700a2279c4198c6120dd021e02e80010706010c1d980870196127c5fa8457026a188c96540cb80060ecc0db80510a46045c091828d1319021e1d981b700a205f404388dd0a45021e02e8001093e115c00080030086281401283b30db2284c836889d01b24aa202ec00300020d44228813d00022edc115834900060d3c4db845106a201444f38043140a00940bf817d17ea010449f89f3022e01d404b822512ea087455787c9003e1e444908c7f002e2762028c0430002032c028900f20aa0174284850501b6194c00980871735036e437800080bb0144807800300020ecc4c6805d09c10146001807300020ecc381850709c2014486682bb02261e146f98ac3021a1ffc16891810a921da2028c3b30002) (q (ReplayFast.packedGroup 6 0x7460e881e9001a25d43608945164e09da0f4c00d12ea25cc13b896503a2127c4b484b5001a25d40f488a1147d07a600689750bd6242c4b18c6310b6294c62a86d712e107460068ba508ee129417f81d110a62b9c36b84c483c300344ba86bb03c107464b2800d12ea1af44b781d1125230bc35d8a3103c303ac4bb41d1801a25d435e896f01da073e3608944838f0d445c341bd931a3a8c73741b798ea28a20c6c93712da254c18789ec8303000c31641778a5617f20bac10902bd05960f080470f7d0576304834f096210f40ad83b102f600a20adc4b117ea355a0abc255087610d416c8324829f408463c40e383ee1f02054c1650152038a0a4c157006104f65c48411108d04ae095815c826f056c2bc4135865e16b206bc0d713e104ce89f88448263000c554412b875a1eba094c6bd136102c64d780b113dd048e28d8ac282371b9482b86e5115e286c046847708ae046c24186e5144e286c1a7865882371b944578a1b144e11dc36088ad011a115c1a78f828227009c13583a1061104360288366820f1df420640d38dae1d0438a871301a60b5c4c640d381a6391453140d38e821be45058a050cba01cc4f389f301a6256c133825504ca24844ba893f0bae16ec41a879105be3182069c7410d96034c4fe40f9927e25d44908c61168226da06fc165148a037a07bc34f166d036e53d855481ab2f7c0414087858a3a3202ec2b107f101463f2840c80070034001404397f216ea017c353005d009687b89d08007000c02e900f219a021c000802513e61cfc07c40258006010c502805d201e433404380db1852282c32e802501aa2ecc42380eb134601444db862916c503ae3a080d280a3000c000805d201e036c8668d9313b201444f383b5076e035441a879101d62a2c0828031006e355c045847706a62482075c0030002017406d90cd1b26276406a8837186e021c4ad805113ce03ac27980f7058e1b6c4ba40f78006014428e89e681d7000406d805d201e000c86680d50ad6364c05a834f106a306c02889e707662634951841d0aee055c0a9851c81b703545d98847106e1ddc41a8791105e1eb4043800300ba256c866900f00a2279c0218a05004a0004275851b0a222a2c4f982a91346036c505865d01ee26dc040893f1b4e077c34880eb0a3a14c41d2813109a903de0018c7f18c103ae28889f302ae0a4c6528307136e0904040893e81b7000c02e900f010e4334000873d01f10356001898d010e000c02e90cd201e010c012800110c21cf450b40d38002032e1548a8b0a362c62043c00314260174866900f00a2279c0218a05004a0ecc0008087136e19a45a889d90196035452988750e3e034c13440d58006010c50280250b75034e036849f023e22c4153898c8197000c509805d201e01444f38043140a009400080cb0a2229fc4f940cb8006021c4db8a1300ba4334807805113ce010c502802500021c5c3178a8b0c8641cc5058b5113b2025c4f9806d093e239204bc9a10bf5021e0018a1300ba43348078043140a00941d98001189a021a040c6110a360202048c6111b26124c040ca8b01a9017600183b30002017482a80810122282c7a68b271e0e2cb450989f31346025c1a18afb067e24841ad81bd13b1025e001805d20aa4694000808105ba0094001805113ce000402e90550122282c7a68a13164e27cc2978043140a26dc5698b2d1346020449088b3019625d404b8aea8197000412b91d3041e31ec047809b95861c5a04bcbbb0006268c0ac8a130a5e25d45c6823710ee395c60d843707a6055406040918102017482a800300a2279c0008097013627cc0488f050552268c065892101a613ac63d870d23a625d406cc31918c1034e001805d20aa024417340cb8002017482a80911e0a000c04d89f3010227f40218a051d8e27640659191169a26da065c08d18f61c340d840918136025c040805d20aa000404882651de61d0406540918c5e000c04d89f3010201744fe905500a2279c0218a05004a00044d180d3011a09ac7638c2313b202d463d9191136e3fb4215836318fe20145748091188220741c983370a9e15e2069c0030102017482a80510002034c63d817906222632069c0031346034c04d805113ce010c00080db068203642508af881b3000c49080d913e5036e001892113e600046c880d993b202d44578003140a0ed401282ef01b2055406d88050571036e0018685004a294c50b40d980061a140128a2f1039034e00189210c5e026c4f9805113ce010c5028025136e22cc21580b9103e31045e240b988560eba04dc0b9012f1a14040805d20aa000c02889e70086281401280011426198c0698511012e268c04d838316a2186c4ec806d093e3b1c2298851124200ac06c8717040e082c0a481bb039e39f206cc3eb15f601048e98975046e140a04dc00300ba4154069809713460004288856b0086281450989fd00a2279c01283b3136e12c48c8892101b218bc06d83410136276444e806c8137198c29e8e8310e621d443b8bb30136223a06dc45300010366288917b0696394a04dc3fb1882198c34683cb085a1fe43fd87e3075a03041b380e9029e0b2c04d813681a7000c0218a051426198c02e89fd00a2279c4f9852f15ad032e07081728173000c02e90550002469478840998cc6128a04bc0010a2203aa043c2691de9) (ReplayFast.packedGroup 6 0x121626d800a81eb03d400544838a0e002a1dfc3bf00151206285800a88fb157400544798a9a002a23ac549001511ce2a3800a88e31404005446b89fe002a234c4fd0015119e2ac800a88cb175431984098cba010e2158042812f197404b437386e646da012c409004902e624c80b888c7228434d41738e1205ca22dc5dd0ac511164e180348323097c0c8443f937a00d221cc1cb1cf5030e25880c286ef182c43f41af90c606ba13ac5eb04e9017e1bb805e8033181400c442d9f3600d215ec74b0579107e157863e882b12e44ca40e18e820382209d19d0069104628c8dd28817423401a44098bce0c42202d2d700690ffe8d5826e87fb470401a43fba35a0b1a1fad0bb05cd0fce86382b287e341ec0da43eda0b601aa1f1c8b705650bee51982c6815b1b0468d894904a224240568241129502b61f1894f00c6046c37480ad12be1b5c17991a6815b0ef405682fb0dbe255a1f1c6e1077909060008e2d051612e412043cf89d2002a1e6c94d07973dc44a5407d85521af49554017802e01f2006c00d1ac906f600681bc83d300340f443bd801a0ef2024c00d00910eee00686b68773003423940b5801a02d2134c00d04d1034e00680d2876b003486f40f9801a03e21d7c00d160501860068060874b003440643a3801a23121d0c00d11150e7e0068494873b003433f439b801a496a1cac00d23010e4600690a2871f00348364381801a35121bac00d09950dce0068f9286e30034515436f801a44521b6c00d1fa90da60068fc286cf003480e435b801a42921a9c00d1fd50d360068e4c868700347f6433f801a3e3a19ec00d1b4d0cee0068d60866f0034459432f801a22ba140c00d05010c9600687628633003449f4311801a27ca187c00d13450c260068768860f0034264427d801a09f213dc00d04f509fe006827e860300344ba42ff801a282a177c00d0ec90b9e00689b685af003426642cf801a2762163c00d12b50b0600689208577003437142b9801a281215bc00d0c350ace00689fc8563003430e42a9801a287a153c00d1e1a25d42a589a285170034807407d80fa01d2142c00d134618340004263801a28541318a0f1f86358c1388277854a1e32138d12100d5098e4928a1500d61a14890800d22461ea4581425b801a27646e78b90848b0abc0a642418102355a039c073001508f68f5899c846f1f54439810b060a100c23c812a845b089439442278a5e1c7c112c87104471eb40e64221805a385210dc52f03c234aa108c1e110e1012e1f6804a83c31eb427881cd8006134a09dc15305960c02066ceb3039a01ac297800b019a14a409d8717144613920e6c1190e76268a035c06b142506ce0f981cc835f116413883510b5645ea055c0c11db5028e12c8afb07ea2f82005c1b31306028c4a880ab13c2002c152878d000105260a98148833b1cf4753419385a22f92065c741019504663a08f4881f70a64109820f04ca060a028c05106d1002e00689e70d7e08444df800b01f627ac00689e70d761af44f4820913c103de6158351033a16ca005c00b133200344f3824501ed03ee05589e103c2046407d819310b503ee4d6800d13ce17ac35d86eb13d21b0407d4193801600344f3899903c226b40d781190bd6064c0ef87bb015627844b589bf0346007c48b82050423028c4a840fb81f625420c9c1e1135a00344f381190bd626fc05589e1035e25ac49a80a312a20db410290bf04ae17e448b808f13c62f6442d898314a6064c8c389cf040f127c4584205896a096422f41af801a279c0d7800d13ce1aec0f089ad001a279c08c85eb001626641648239137e27a43d4891710622f6208cc11913c907a6109820f02fa43ea0f0c00d13ce1aec00689e700021af46e087d113c103de07b8950823304640d9c00d13ce1aec4f4400b801a279c00581af8d8225420a5c6970d321d7c3248ac314f6145c0b683270b3607640a58419000906860fb81a0833310f430486ae81270b4c1ba400b812627a400580ab13c104666b1898280171d5c005898282272a3c57c40f7801a279c1278251126a066448b406f80de12e408991908157003435e89e68147003436089e68127003435d89e68027024c1a78c1f0bee2e5c25b87f1159203dc6258037002602140514013823217dc5cb84b9069e024c60f8ac90fe203dc62580371ade0c4c64480ab0026104c14586d715ed046608c834f0bee2b243f880f7189600dc5cb84b70dae1b7c67180ab010a06ba055c0930bee0d3c2d8836f015606a42e340a38146403a08cc5f7172e0d3c3f884b70dae04640d7c0a3215d046604985f715920d3c3f880f7189600dc5cb84b71eb216c49458013010a046438a80ab0ed206cc0d7832081ef17dc5648093172e12dc1a78c1f0c86403a009c11f002600da049c5f71592024c3298643172e12dc1a78d3b011e11640098117051a42ba049c5f7172e12e4014834f0fe22b24055809303c203da055cf59069e17dc56480ab0626101c92641e18bee0d3c3f88ac918964a2c22c92cd062622720e8c271089e16ca0a8c477001a25d40e884b9096212840a8885304ee242c00689750d8225147a68973001a25d436089450d7a25bc1a781e11d323c24375415185fe01cc4b5800d12ea2b9c3d580030d7a1b043ba84d312de2514275834f03c2054422c87170f0a058a023c047059d))) (q (q (ReplayFast.packedGroup 6 0x1ec01a80ab05661c6c317801304de218436f83091afa02bc2f98eb70b5a1c5c1a48c7b0dba07040a1805f050e31f402c8038806701ec01a80ab056600cc14a82c680670cec187831102b201ec01a80ab05660e7c13783ab0526215c162814910f20d9401980790cfa043a1b2c3c9082d0a4e03d803504de02ac159839f061e0c440ac836505250eae05582b300f600d41cf830f0622056405b87d30fb229d460d8149187e0eac15c829300260cdc60941498e3605241c743ab8486056469991b307530b3c36e82b8873f1c6c342838b86122184137433b80f600d438d862f09d60cec1c3c33f04dd0cee18780ab00f60cec16383d9006a0acc317868505260c3c163824309d60c440ac80b70e2e09bc75b8351015e116415c8d6f228246ca19dc03505660a5613b826e80f71c1402380ab056618bc03d82c1052a0d4a183cc3f0f1e0b2419d42959ee20b9c38d870305de0c3c18880ed060e0c6415c800d0bba44cc167839906020e3c11a8a5480f71c6c38182ef008e0c3c05582b308920c443178159070e0d4c101830705720e7c1c58295030a01ec5708318830b3dc4173407b8c7606143cc801f0bba01ec3d0879d14a629d4200439f816e0c3c153824d06fe0c621c5c71b0e060bbc18382b9061e0c440ac838b23650e4e37082ce860f004c161830687170c3c18881590e360e3c1c58575103229d43c7813a87171c6c1c786e101690e1e05b8f71066d0dc636382c686cf0b9c00982b8860f314405785f3060d0a4e149803286cb18bc1e483d507b20f4431d80351d6e1c5c241852f0aee360c26942238912088a1b0c4a1069e364445a88630d2a00fc24c40a3838e028a19ec8cd14da367a183c17f016500ce019883f0c8108062e485f304010c0e12a8d0f042a0d442298f7105fb1b8416b42cb88ee0e7c6ab8336852335bc22c834901f908b61d98494844712040204201967e0ae2055c5a106ce02aa0f1c75522e9067623e8467000905ee3898711090229ea0a9c755177d02ae2d080c9073606d459685a1073606d431780ab02a609ba0bbc4952126002a0aecd4718b6165c249415389061e140bd41498dc20c4416788cd02771b7c15c40e9854a0b6a055c19d0b420e6c137831102ba01ac31780ab01d213ac3c283ba81d30edc29782f50e3d02ae0ce826f06220574035852f061e16841cd86390c6218bc0bb82b90f1e21dc43c8c1b0eee04ec2a881490a5e1e3c43887ad10e62ecc7918153015610bc3fc83ad01d213520a9c5cf070d04ee18784eb09e61c5c3c2820101820a4416387bf086e0b2c0a9813b06060cf40f141778b420e6c137831102ba01ac31c862f02ee088c188806b0a5e08b214bc2a51df505de297830f09d613cc38b878501820a4421b82cb02a61c9c0bb87da833b0c440ae806b0a5e0034313819d0446135c188852f0f5a2382111c6df071d06762d0839b04de039c0da862f02f61e142908c7a82f71b2c1634177858e1b7c1b8415d8b4203241cd873d02ba06d40de8b2a82bb16841b3415b854a09ba017c0c91eb614ac4fc891b0c6a0d94017415589421152080c8ab127a17c44da40c985fe18c415940bd8d76011e31982fe803b1b5c00e40318446206a00ec3bb003a251a013c17b0365008601084150e6500860ae815b0c8e0bf200ec01d05160674000401d851600744a9873f09f5007616380eb1292256417d895700e615ac056801d1296125c375885b10ba31043f58c1b11aa10ac24b8de50d1a011c1b080270a6210343be8031029205642148020806315ec6098030808f10ac6f2849707260e2c21487cf020215ec298852d006313cc0184027885615e42128148803b02f417d82c701d625244ac8047004e249c00e80730ad602b457187b70f761ee43d6885b108e1bac1d880030ade15b4269402780e6123c07582c70ad602b44a480270c2224241fd81590dd6214c42e8ae718361b642b582c7129e018c7ad92150af1011e05e801d00e60bec16380eb129215ac0568477008e1bac013885d12121e8c60d8159019201dc36c894f060e05dc2758036817b01cc17d82c701d625244ac848f0ad602b44ab83a908ee1bac42d885d14a6306c0238611017a12bc2508909129a0564276857b083a3b841d540bd90ba306c4298ae708ee15ac163894f00c63d6c35f835d129a0eac25c841d16862422023c2fb058e03ac4a489590ad602b423b86eb10be1ddc42e8c1b00e6249c0ef804700c60f9425c890902b2229c05e815507a613c414b43e59ef60b1a023c0eb1292256449382fb058e15ac05684770dd6217460d885b188201cc38d84af09420ec43b38909129a108c10b8aa31352011a1d4c6d907510ec649382c701d625241f28958875301cc17d82c701d625244ac848f0762249c2b5894f02363f2c42d885318822b9c7ad835d075210741f2c8d51bc90ec62b586111b020ec41f28d570001123e163834f1ef50f364a982c7091e125c1e640eb851603ac1dd41118cee044211ac84b060208d418c4373854e0dca04cc5d7013110c6197843082e714440b9440f807e103a20fc741083d126e26785688933133c2914009899e00221e3c4cf078d0f1626783c48207133c081400b89ce002a24ac4e10015124e272800a81fb03f400540f381e6002a1e0c3c100151246282800a891b142400544898a1a002a077c0ef0015) (ReplayFast.packedGroup 6 0x1b1c1d18205058d02a636d8060812706d436482b280af16fc137400580c2009c40581b501c6144401a86e1000a1b6c049806a800b0014013880b036a038c5fa81f500c203bc194851107360084234862f059e0e8c36d806b0a7a03440548056800b009c40581b501c62fd40fa806101de0ca4288839b00420b9c23480050ebe18bc08880cb193a01ac15c85c90dc20b3c1d1877281df03bc03040f98ee60b3a02bc75f0d7232742c7805681df0b4413740df8d8a00d2065c027086a1d7c3178673029e1abc2f9839a815302a40da826f004e0a7428780ca8153018436d8449059e001403080270c5e01ac36682c7055e055c78b839b006a024c06f80a908ee2adc1ad40df8ebe166c1ba831b104d02a6035875f08d60fa429e838901a22b1435781ef0d05001601380610c5e00141cd81bd0ebe1c6463c85810afa053c0fa841900af0b641934005804e228403086db00c200d402b85c90c1217cc15c860b005a0014370806b01260b9c013805500b214a4167849b218a06d423480e2800b0b9c29480270ebe018431784c1048e01ac1678093218a06d40548005086a11d420c8dc50ee62fd423b8cfd074502a623c877308ee0e8c12f80a880af018431780270ebe037c36f8057000a07bc35c857d01c7032c13740df886a1064357405785721d7c02b80550aae11e42a987c300d60b3c5e6819906320b9c2ee877303220e8a068c5c90be6182415c8c0b05cd032e317806103c602ac14540c18d8a06d2055c2d11c7d01c60048070812b11c43c2406180c20002049c047004e1d7c04a862f0cb600342f982610d621abc09381f5087611fc020810501a1020e11882c080c3009c31780ab0106024c0608061015e17cc087918f113a07a4615826e80c3030431780270156020c049806104de0ae418782e715c20c6411a85dd019603e4887808d08f6143c7ce40cb85720c04035838f001a2952060c027012601ec1454093810602ac18080270c5e011c17f80351db21444035838f180621cc5dd80931aaa2be43178083008e00d40138ed900d60bfc1c78c0310e60c041878bbb18760b1a049c511093e12d416782c119ca09bc3c282c6810702ac0138083008e228401a40838156009c0418273010618bc0558093004e0f5c22b82490515020e31780ab01260e2403082e70602009c24f84b5059e0b04060808305722d0418c8171051503060c284b50582127c167875f015e0ae45a081a10631024e0558061004e18bc1a883d7006a18ec06f818506a20f5c1a482e701260dbc1454093896a0b0424f82cf0896113c23b835107ae00d418085a9012607dc0fa8319008208ec00f810502da049406087b101c601ac0658b410571038e08285a9060202741a883d7006a0be42b5812104c2049c077815f16a5024e3af8c9d0d72164c193809304dd037e0558351004e1d7c030862f03e6037c03581670d6a0af407180050b5219e435841678ebe07d40f78bf5008213040b6859881c71d7c35a82bd0722001423183270e72162452840df86a20f5c01a80df05721d7c173871b001a048407183190bba2cfc52988750b5e059c82f816d0a260c9c2cc82c51679059e3af81f50d562fd4667816d0b3d038e3af80e30c1607dc5e6802b15fa075c0dc41218e360d443af85a9024207dc5e6837715fa076465e41218b521c6c15c835106921d7c18c85dd167e20dc3de81210d622bf40ec8327064605b40b7886f04fd04860ee81f50336010411581210091037e1a883490ebe17cc1308167044e144c5fa845106ee21bc0fa802d0656037c13f422784c2059c02a875f0b32167c6a48af50d3e07dc1bc86a483e702ac1a88185853a09ba065c5f305c102ae055802680c3009c03080ab8736032403dcd6304dd01860138021008e313401a40278c5e02ac159802700d601ec15c8185008e0bfc01a865d0002032c18781f305ce1b6c180834f05fe0ae42ef806110f60c620f9c07b030a009c03582b905fe197436c8311059e02d41c241ed81a606f614f826e830b01ec15c802700d601cc05582b3062218bc0008135006a13c40de82cf016a0c440e6880f15d231fc0c241bd804e067636c806a822f134c6c18574802f3d4c1a484a51ea63b2c1f48499022e005a0c7c20f042605f41404135837a29f203dc0270dae01aa019c6cd0369009e0198000801f1c6c03d83090c16003c0ce81ed026a063c24484810e1a009c020418f8e2e002c75b83db0d6607641474135890a03f438b909d1d6d003e305800f01ea03f409a85ad06ee0fa424a400f8c16124c1e78489090204d41e1800f0082101c0f9884882870e54147407b9d661c4c2408eb6806709bc03d8035008e00cc05582b30c5e050c36e8149191a0dc20a4c013015e17cc08786df053a052416a82d30cea063c253837918fa0c5435741498be6314408783570512013c437414380f600d4023803301560acc15c80350c5e052418c8143030905260b883528287177459f8a5310ea30fc1628e3f0515043e1a485ac80f700cc05582b30c5e09bc14f88610e2e1d542758483043e089c18840798bf22ce2019c0ab00f600cc03c82b906220c3c183887317662ba45dd82c1006a0acc38d862f021e09bc43083091ee20b9c0a187171d6e0d442779273059d050e173848318fe0e4a087c26f0e360e3c1808035056609dc1de821880f3)) (q (ReplayFast.packedGroup 6 0x8ac16d820d036e05f4924825103af1af448d41a1814606441158afb05b6083c106808f008205e40db419b811e2b0a051c1910146044e074826e81470c3c0c8822b0582093418c81a101462bec020808f041d028e115819b007a064418782c1049a0c640d08c7b02b6044c05180c30e2e00f456186db01730c2438a40a383220c3c160824d0632068463d80a30dbe0ae4159822b05ce173c0eb8ac304de1c5405c806b0612037c04a40b980e63c4405c41d783220c3c126836b0631073e01582b7037d028e05182c1049a0c6485f817d244a023c6818afa837b0efc44e41b5851a06c602f800883430ad48e94095811e120c1529187012a1c5444e804107c20d147a184948337056c1074199856a06c20c8c2a7045606440cc822b054e0644137419991a225ea0c8c2a51c010636924830e830b06146b7800b09260f747a1418588aa11642c283dd092905be3cd807906a231ec7f040b986220c3c17f800505720b04173865d16c621144268839183602e4673414f8caa010463d8455023e1c5a04bc5d5012d0476722826e822b07b4035406380c61c8a06bc3410625018e03180838dba455a031cc0301ad01261ef83c680870d6460f403b80c609bc031803b077a01240fb822b0086228c01a404380c60dc201dc3bb00c60124041803b058e184408e86cd07e100ee031803b010601241de828b00860c440de81148087053c031856b051600ec1c3828b00c605bc0da82ff05ce053c1f680430076012463d848300f214bc1f9839d17fd05be0a783ed00c60bfc021828b05ce00ec024818502de122424080410d9201e415941858a5e13b45e7416f8516053c031856b00760e1a021c14f07da0a2c03182e705fe0ef415c816f0eae0c4403186630baa0014021416f80c60a2c1de81bd00761c4c14541538a52125208ac7570f821c640f88c7880c70454119801d12be018c8258063022a08cc00e88f902de0fcc08a823300920ef401d80630cb6054c56e416f80c6012408a8233003a257c0b7860b0bf235420b7c063022a08cc00e88f900760124031865b077a07dc35887550515018e374806282cf03cc0a1c4931a8e002a031c00105160ef45968062803300640224063822a08cc01d808300920ef4031801d12be000c1dd816712a6050c4ab816f09d6120c29782f50bf505be1dd8167067e251a0a1c4a500f231ec512406382860fd408a8233003a257c176803b010602dc1de82f9129e121c1dd816712a6018c215871f10e621d443b8ae91882306c29b85791af635dc2c141678a2212d4229835101b500ee01d83ba810704541868083058d0596210866717fa0bc20afc04b14f5033638f80cd04dd05461f38440807700ec0a7c0eb0779049e308811d000100ee01d8127029e0bfc1f683bd05f2087c0a841378ad60b3c1a18537026d0546317800100060a2c316864f107a31ec1378875019a2e120a7c127007618bc08a823305da050c1fa85eb085623e43468133800604ca0a1c30d0482012201dc115077a00ec119895311420a2a01dc03b15160a2a01dc311077a049c01e803b1142195a093c6430515048623a8494823322c40458338814314ec29c871d02ca1a4200cc24b0c2e07dc0eb80a10ce6006208ac1cf060103f607a800a81f3175c2e9831881031b0404040c988d21f42040c203006e0c6400982b901023134145408185fe175c0358061816a3bd201bc013069e18442c3806101923134040832f08a600dc03b85df146a16c4317864d1ade273407c82b905fe0b0416780b50cba03f408c806b022244c207ec311061e0e2c1378abf02a22e446dc80f081f303f4064834f0c2228d4009858700c2313419780f881fb004c2c3806101920204308834f146a177c326862f189a065c2d080fd061a02b410b81190d82479c4ab895f129e0634466811190e20416001913e81fb01840648081006e18441a78a351ade0b1c160824304620c3c180801507fd03e6360801d01c70bec4ab895f129e254c61986ea819307fc14540618c220472013c6c1039a14bc4a940058c5e009c03080050192011c01a880b036a144476c806b0e2e1b7c37082b9043e144417f82cf189a0b9c2ea83f914a621d48988e8304de14a475b81150929037e23b849f01f1032e3c2826e81531d5c02b400580c21b84317802700c202a40658105000a037c0da80e30db601aa071c2cf057200841738529001a1e3c4398ae917660fe42e4810f024209bc777847501fa050a06fc02700f6037a002c0cb0c5e009c03080a9020a01ec01a82b9000a1d1c035800d01c60c64000826f059e008417383630bba04440af40e386fe0a2a002c0cb0c5e009c030800501520414137814f00f600d415c86db00d600340718126822b0efc08a4127859e0b9c1b1815f024e03020afcb332551053e167807b05721b6c035800d029e0d8c173843d0332166c2ca87c3097e3cda0a7c26f059e00d40888001024f17241678021021e045429e8e8310ee04843c88460824311dc19683a2822b03f4249411184de16e452988751d061b1424a8493036a045407e83bf241a2622082c02700f60e6a077c2cf1d062ed40f240cb8dbe0182054c0270e4a018436f80a9006a0e6c0358061004e0ae400680ef000211a437080ca81df0e6c01380e380420002068c25917b5032e17382cf1d0614f44398ae91662) (ReplayFast.packedGroup 6 0x31ec8e980dd065e1464228844d00520294026889d01aa1bac2e480bb1ba1035642a885310ba1eb453a8c1b01ae035206ec9f7134e28044928943016211b206bc0550a7a1f3206ac9d1016210c2052cd810dbe0ac204dc08f00ea029403ec30b006100fe03a832f011e00c4026803f0dd617240678a8b10dd00fe03a832f10a6217453a8c1b013613ac241807d130a17140588055007d01f603a801b013501ee03e807b132d026e4298a75011e02942e2809b00c60eba067c6bd06d2246c0a389d281770e9c06b84330789029606e878480eb001c025c51101b101260bb815d08a500fe9498574800f012c36c803f10c6012c7a68007011a31ec28c8511088e0e9428d848309d600c402683430dd6214c42e8ae718361964024898b130238dc4be40498a42490462c82e905d61cbc39880090092106c1ae8f5b1f05001e01f886300963d341d2851109d600c402683370dd6217460d86bd123626744d889ed000e27ea025c03f10c6146428d8c7b090614442758031009a012c04682db03320e3403a8f5306aa02944c280bb031a2c3409440bb8b8a214c53a8a87132102960d8852080eb0e341a186eb10aa214c3d68a7500ea171402a899080eb148492080e7058a01544fb80b109a9012e01f851110c631ec03a91d30906012c37080748097013419b8031071a1bac4298ae710b6294c36f80a50d7a012a03ac03f10c631ec061804d006200fc288848310c602ec06786dd00e9033e00d803e817700fc431851918f600c405d8451019e0c2a061c0c30425033e83180c382f20ed205dc031007e144443182d708ae006c18540b18a5614bc4ee40a58dda02c2025c9b113a631fc4fc403f807e1b6c01f80a30a8600fc36c803f1e9a028c7888031009a03c41d283430dd621743d1804b00ee025635e837280a314bc885403f807e1b8438b8715007e0b6c028804b03360c22028c71703f60da401f80510062013416d83a30e2e07ec59383a50dd6214c53a8095130239244c540958e2e07ec59380cf036a0252028c031009a0b6c1d1871703f62c9c1d286eb10aa20e4067862f00a2025405284950016051477e40a587661b7c89a40518e2e07ec02880959d1628e2028c16b0782048201fc051007e0a14018804d0e2e2c9c0fd87a91e820e941d186eb10a629d4524807b0fce300c48f867b12e501f629e913c80f725a43a689d680ab2a1c44c89d080a300fc01e87170e2a0c24561808f0096192c061404b85ae115201fc03100a200fc7a080311eae00fc24f806d011e035401587170096053c0e481c50dba0d3415b81b9032a01f402c80550a5205447664075866e01ec4298a751322171454386ed063901460188f57007a0cdc02687150e2e0c240288ac31b361b7432c8f4100ea171403d885314ea442c543815280f7157c3754075851a03f4073852f257e21c43d6800309ad00f60a6803d0611014622c8453011e127c052403180ea1b6c187800500f61444188807518f60ad401882ff10c6474c1dc831903be120c5eb806a806301ec2888311061e01d463d82b505b60b040ac848309d63d34035852f00620e0c04a82cf065e15142ba8117103a20641db8ae914ea33442fd8050812b1b8403a403186220cdc018857480f701d4089830f00ea02ec160807b02b60252065cafb054a19341a8816308b10256065809481b312c40e1409584de0acc788806b05fe033c04a8319233e2e0a04acf1104ae083c44e828d00be002404a40cb9e2201ac10f82ff000a4894626831905ce17bc09e407b80f602ee0ad80bb00ea02e4607826e8177056c14a80750196192c561808f0426398c1074075817601ac03a81ad14c501d605d806b1e9a0bfc002807505660c04187804d062203a42758c7b01b202dc046819906320ee40ef8103070612e422b83350b4620ac55987bd0eee21140d18b4918ae008c211810682070bfc18c81df077201cc1738b61108e21345d98c1b1eaa38dc1d440d981d213ac18880bb00d601cc180830f01b20b02074c0bb00d63d3403a8005019e03a404681030376103c02041039eae0b3c1888f4d05fe0b9c09686d7057103c6046829705ba103c0c140e980ea02ec0358f4d019e0c4417f807306020c3c160815901d20b3c05a82df0ed6202421587a505ce03c403b840f00820d2c22c40e9833a02ee05d82ff06020c3c1648c0310e62eec0268218817701ec180830f062202ec2758483171a14bc11240bb861e0c0418880bb059e292c16080751dda032c3258ac30e16030e76587f3030644aa05dc30f06020b2400286dd001a04c203ac0a300ea01aa051c863041206bc13b808f151645ec38b835102c501d601e8301061e0a543d482c105920bfc6018873177601d433d82ce80eb218c01fc0bb00d900f6321886322f606bc38b803d007e082c667404d83221b6c03a80a3009a06dc0d08519018600f40c882a50d5a037638a80a595860c2203ac0a3009a2434128897a809b068428c80c3007a0644115804d011a03a416d8f57031211641ee8345014a01d409c80dd035208a436d9085030e040c0d5849483770d2c13c41898342071c046822b1151030e3d480a3036e030c0be81d704a24922061c1a1007a00fc1158191014606dc06181e3164e1b7c0c4864d03a222c20c4c02b056e073c0dd81891cf9075e05181b702fa075a0f1c0a30322)))) (q (q (ReplayFast.packedGroup 6 0x294c53a8063170a3c0429d80a1085626cc0868be8814701ec017c6c112a500264608009000e0eec157802f05b62862017c00900f600bc1dc86bd07c6246c49c82530dd6214c53a8b850dc23e32017c009000e0eec91c82af00f6474c35e89ed07c62d1c36f86e11f1a274c5c2887310e221dc000800315d220e460d82f7113a31ec316802f01460efc0bb40a38326001a04dc00705a20a7c12e86df230a0c848398c7b03ba336419f400980120c2a03fc0790906129400d4009800e00241dd91231431017e21580a080130c2c1dd80091a160ee403d80070d7a2d1c1f186eb10a629d402f872080d3300c02fc2c51c7d00260048a18803b125424980692111002603d809b000e0074004805f0906006c250807910e220e41dd82af00a61c5c839862f030101e603d90ff2209017e004801d077601e4026c00708220bda004c07b000e0a7c1dd826516b22c1c63d804d051a017c44e8d0f00a600241549073092a1af4294896f123608fc2bf401d87760e94460801d0d7a2a7c375401d80f62154429883914ea00748828987130a14bc241807e803b214c53a800704ca0abc5ac8c7b051a017c07d889d1a1e0cfc004801c812b2284003408b8a22001c3ab863d02be1c42042c007055e321203dc07b0001003e0038757001e019a041c0070326262a03fcb85152214a4116401d970a300c29482c5092a0a6c909400f8a2e001c3ab800f003901ee00388a100f501f6122800680f7001c3ab8511159901e64c5899112c2260485a844280ef001c3ab851100ce05ec450863d0396484c53d81770fed01d644682b880e3095c403406f9dda0a9400e8deb1585016e593873f027e298c02d873f00e60a9438a8c79084e3b04036c28d05d601c201fc38f0e4100e66088952803b0a94389400f854a31e42388427036a01fc9424007800e0002005c0f50519001e01f801d061e001c09a800b00260ae417f8005006e197418c80f91c41002e003801d000a0b9c005803f026a0bfc188800f05721754204400f8dae001e00e826f007e001c005886103d60c22003c01d04de0074035800b007e21841848039001a001415c831105ce190c00381110bf5001e005803f003a0ae40368007058e0c3c00783190bba2d9c370830080db0c4416780b506790076003801d0d82002c01f806d000e190c1e6806f12ae02b48f383cb12be1764375885b10a6294c53a92470e42253c37088d880df1b040374039807e17cc321810f1afa02bc00980070dbe3adc38b8c7b00f2070436e835700be31f42b2803880df00fc0368643071202bc0038947007e004c00580070dbe3adc38b8c7b0a36112c22880790ece09ec110406d800e002c01f830910c24112026d213067d012616b8d6f0286114a015c0f502861164229808b05ad002e01586db0016358c137800b1ac6001c82240318d82252c4a781e712ad002e00586e10055002e0188007009200ac13782cf05fe01ac173851107761b7c15c8a2d07460dec0054049807e144451680490056001c36f83a307fe45a40254049807e1444516802b007e1b7c003800b009245ac43940498d820132005c8610a22002c38b804900b303d4545404d929e257c7248958805700ac28880070e7e0eec7598a62803b1b0400e403d94ee012a015c02b096a1444512803e805700ac018c007189a0eea015c51100561d4c00383bb0c861c42015c02b071e01ac002821f026100ae01580070a2200fc018806d093e114c1a8803d023e3adc2e288150b920134360885312be29d4041403d8a2200f438b404d80761b044a58bd9121100f6288803f005600c424f8d5500da02145454031800e00ec1d1804b10a629d403d82708057001c01d80310746012c429802b001600f2025c6c10dd607e44ac403d8b8a00f2015c03f000e00c41d1802b04fa00ec28887150e2e0614545864f009235bc07a828308b217142c283490b4a16ac24a83c300b207f40df81010dd6214c01eca750079012624981431e8500fe00383ba8017144475b818514ae34046cc800a807b0cc44c840318a2201b42398d6f0925006e0248454800f001c1528afb0a32032c03e4007800e00c4026801b1e9a028c788803d00de1b641dc811b0dd61af442d89fb1272401c711403d80361b6c01e801b01463d34003803f018631ea01fc71708b20d2c0618654807b006c36d86d900363c4401880a31e9a013436b8077065e0aa4375885d0f46025200dc00700621c0c00d80b705b6012c16e803d007e13ac24180b900ea1b7405d8263132102ee6e886bd1da501d67a0807500a902e61628ec10b8901d643887ad01ad00fe00d9191000d006e003801b009600f401f8c7b00ea1b840614075807e31ec24184eb000e012c01e803100ea474c06e832f00061af44f68f8d047a045a03ac0cf006100fe00d800702aa00fa028ce830e3e14bc4e8403f800e006c025803f007a1c5c1af918900a2084c172820e80a3115422c83970426083c14081a70b8e0aea01fc04b0171006e0038075007a00fc05d84eb0906035409184110062013400d89910dba023c020805110e62a9405281790365035e35e81cd0a5e27b206ac03d00620ebc32c852f028102ee0038333007d02966e886eb01371af41f1405180a2261203ac007007e128428881c2807f00c403a803d061600c403a8007007a026c2758483007e) (q (ReplayFast.packedGroup 6 0x14c05182551a1e194c10a84910605029644e90468147014c13384a508bd028606c8052813712446e94097825e36ca04ac3f71b51007623487d10dc2127c234801c812700dc01740918d7e00f2045c0c10069017e01c802f0056016c923401d88e6007200bc03900be1e3a003c007002d02260038412810b001c3a24083800e43b2040c007225901fe0038b1280fb001c590407b800e111203cc007087d01de00388e880df001c2054069800e3fa2033c00725a50196003840480c7001c1fe4061800e33e202fc0071f61016e003904280b3001c2164057800e0db202ac0072165014e003828a80a3001c192404d800e0bba025c00712ed00d600380348093001c4d24045800e248a01ec007139500ee0038a0c8073001c5034033800e27d2018c007142900be00389b88057001c4ed4027800e2502012c00720f100660038fe6801f001c0324009931e001e0048095000e00243ab8019005e00640128009001e0eea012c3bb0056006601283ba8013006400080490032000401980070062009c00482ff056601ac01d826e8067001c5968038806300f4159831100d614bc01982ff00622e1201ec019004b0024012830a807700c40344033803200ae1378025800e1d540374019804a0064019826e803300ec012806b00020c4400c8319000e0be4002802b05fe087c01e8b85019a14bc241403d90e621d45d98c411eaa33bc1b3403b804a0582015c02b04dd00ce72280068057001c3aa86430055009601283bb000e1d543219045005732ec003401980320002013c0070eaa00ca00cc019165a001a00cc00700120454000802700320024167800705f200dc10f82e7007600f4180802b01520b3c29e82e705fe0c441a18ca9085618045bf887310ee02745748c1b1af604da015c02700320024167803705ce00ec15c800700ee120c0b78a8b005609ba01ec009027500ee00482ff18aa2e3c04a8310804f00240038027023a01aa01cc009000e0abc06940278012009c15c82a9003200040308009000e1d5c01740278012001c08a80090566009c1888019059e0bfc654803190e220e40018a90804f00c41dd4019800e009c3aa81f70db200f41dd86430c163a5c01c804500321b7401d4045800e1d543218c9d1a7100e600387550c16190c5e681a5007100f60038755055e2ac454140198dc2006201dc00703ee185c3aa8ac714f6011457e87190f8607641be4039800e07dc3aa814b15fa3a5c0ec843b14f61cdc06d403382f6192c56182231631009e0038009004e00cc646826e8067001c0138009055e034c019806b000a087c01c803b0552013400482b306220bfc173803d16c609a442283b310722a4201dc039001200cc1888007004e0abc069806b0076013401ec2b305fe0b9c1d28bfe80770c44003852f0906014a01cc009012500ce019849f011500ce0138009001f001c15780d3001e09ba018c0070eae19aa013c009000e009c3ab8057077500be288806704dd009e00380eb00120b1c0138009005e01ac10f800506220bfc00382f9006e0b9c36e82b90baa025c5b18483108629d4066402f80120582013c0330013001c0048025004e228402d4027800200bc0038009004a1d0403e80e1004e08ac36b86bd13f22d2c49c8011014900be0038009004a107c5338265005e10e4020402f800e00240128ef314ce0abc0c54027800e299c77980e102e5009600480eb000d00260048000802b099c0b4808901c9002600480490029006e22c834901e500260048f40802b4484004c009002a01240004015800200940048015090635b400d86e100f61b7c3608fee80370054241800900f60094013801b08ee00ec01e807e804f120c19f8a25151612940154015800248cc03d8007004e00bc29780030d8200e443887ad09ae039c00a8946804f009c03d86c1124e23e401c85ed10e62ecc55285bb2002255c36e811a804f002401380370dbe1b8401840278076002401b807b01461b0401c894b10e6125c552804a804b009c0418024804f00040048049004a002403d80270906016400d805522ce018c83980790a521c7c4398aa500be0d3c6c8805080f3120c2498d6f08b20d3c17e40638dbe009202ac009004a009c02a80598906001c148801480ab009c03d8009006e009424182fd0035009e004807b014601548b3805900260d3c0288d91045e13ac43887ad004d016602a9167014614bc03d833717a2012a02ac0a30a5e0094004807b006e076c38f887310ea2a94620805f07fe002401b802500f6001c00a86df191e074c04d402580020024024923300020024012804990c6001c15781fb0e2d00960128d0b001201ec02a811b00a2012c53b804880a3046c009808101c5012602a807b05ae0144241804908a9014632f805080ab0094685800900f61b7402a84830596364c080804b10b6214c5298a75170a14a402c8ebc80ab0094685800900f601544398871154a1eb402f8d9309d6009a02fc337009501563608038804b0024042800100f6018c08d803b032e002400382f9006e0b5c025885b10a631045298a7500f229cc2f5805520e63f44012805f17090156004803700f6001c0b7864f15161934625828300560c7c02a406380c6000202cc007053e124c02c871680c71b74051845d0076065c004807b000e0be4048833703a6012c42d88531882) (ReplayFast.packedGroup 6 0x7c063810900f1008e004810d01d6004c00385f3015e035402086dd011e052408185ab08ae116428982d6803b1b7c00bc6bb0062001c022800f0072008c0248251002e00ec00e804b00ee226c4bc849d004b024c013401d8046005c35d803b000e0114024803900620074370802b18c629dc3d3401d802e001c35d804500460124128800f004a032400e802f04da0152012c6bb000e0114011804904a2016401840178d76008c02480390062005c0258f970049005e00780230d7601240188007008a1b840158c6310b6214c5298a7500be008400b40238d76001c0078009021a03740138031008a008c0258025106e294c3de8c3710b6018410e80bf033d008e00786bb0062008c03f80070012043406e805b014603ac01c81110dc204f4015806301421dcc017405b8d76001c0078009021a03740188045004a294c42d806117b20224064802e80471aec003800f0012043406e80310046016c03480a30a7a033a011c6bb000e003c004810d01ba00c401180b900b300940448a7080a3001c00485f3006602bc06a8281022601040478100807b127c0948206806702a4305814701fe194c04781168047029415d401980e21162005c0510185001e00586bb0076001c03280ad0bda034401340078d760064073803d000e00ac024804b0106214c53a8e170062032c003808310a62b9c42d87bb18821aec015803d0066003c00c804b01ce036c005803b009202dc071802700ce43c40114007800e00f600786bb00b2009c076800080671aec0378033010600f406540838d7600ac00780e70032036c058403d8d7601bc015862f0106009c02c800f0032012c07380db001600ec02480b710b6214c87880110f762b9c011c02f0cca2b8c0698023007a1dec04f83ac80671aec037802b0c5e020c0138059001e039c00c80db006602c604886eb01a6121c017406f8d7618bc041802700b2001e0078009000203cc003405981ce1aec024800b0076077c00c80db016e01cc05d80390dba00ac05880590dd603a403740b180ee00c4429885f14ea1ddc20180b081771aec07380310096002c01d89790091020e041800e8163012c024803100ee2964578810b02560c12019c85314ea2a9435d804b01ce036c005803b009202dc0188077171a1c84343823680330064007800100161aec01d80e7009203b409f80d301b2009c019802f03be3d3a00cc62f0032000400586bb0076039c00480ed027e04e409680f101a6036401980f70db600bc05884eb04e902b600580ad0551020e0048083015204d408e85b3068e1f1a056c1d3024e02b405d40d18106050200cc00b003101c6248848d022e0344020400b8012002c038804d000101c635d800b00e2032e36b803880e3002c03986bb00e200ac019852b0236003c06580270bb60bcc07d802e80e31b64005405380e2014a0a3cae100a5051691280528087010c0294143831e014a003c00700a503de07b80528283201c029413f840a014a076c0ed00a504f610a805282773b1402941398732014a09bc2e300a504d65ed8052825f05c4029412d85b6014a094c85100a5048e1618052824342fc029411fa30e014a08eccc100a504668918052822f418c02941159e2e014a089cc2b00a5044673b8052821f35e4029410d991a014a083cc1f00a5023e04780528207084c0294101841e014a07ec2a100a503ae14c805281a305fc02940a982fa014a046c25700a5020e1358052809b014c3a3808d221e3c9c213924123e20ba439a8a948017039c004800f0d76002c02680f501210136029804d00161aec018800f01ce00e407e802f015200ac041848700021bf410280768153002c004800f01e60002026c00b01d20002005c0530d7600c4004800f0196039c06c80270066002c29780eb007217cc06a80fd005e01342f880a90c8a214c0688a7500ee1c8a07ec00f01f7034c00040eb80a600cc2ed800101a6001c017802b01522e4c63f400b8012003c06580e701d6002c07d85f301aa013207dc009001e032c07386bb01b2009c075802f0be202a442d8a53004a00c207ac0530dbe17cc8c7808d015e30ac0f440f380a612ac0468f5302320d447ce400b80a6194c151800a81e3014c06882db092203da065c05304d6032a075c0530c1207548c78c2b00160102074c05308d2443a055c0ab00a5039e029800922460002072c72b00a5038e000805301da003a056c5d31e65028628780a0813702b404d40e1809608fc02240dd804e094c02240db809208e402540d98092093c01340098d760022031c0530056018c24582db008902ce02985f301aa02bc06c404d809a2a4c05940d98082023c24684590692059a06bc0530be6216200ac05308ee00541d0401b80a602bc78b85f301aa0104047801b091a083c22a82670dba0b5a06ad18f00a5034e029808d0972362a067c0b90055032e7ae8052818745bc2cd40a3806614bc38f8873154a1bac03780a3011102a65858032814b032c05480c28037006c0668653019e014c1a883490b520292067c05308d216cc22c8249113a10ec1df8dd48037014c234816d055a023c00d8124819b12b402940cb80a6055c12a8d0f08d2194c10a835107de06f422c40c380a609546878653042a0d442488f71070102ee18b893c8173014c24f885111620aac0bf8653217102b61b080528153))) (q (q (ReplayFast.packedGroup 5 0x3c002830f006e032418c801101320e4a00bc00d000e0c4415c806b0cc6003c002830f026e0c6407c81df002232c41c94005800a005600380030012003415c801505ce17540358663008e005a00cc007015609ba00ac003000e003400482b900d6198c02b8047002a03e400bc023167d005600180370001004600180bd00110036001800705fd000e00080030dae001c00780030be6035400b803d059e0044006830f00260b9c035853d002a0c0470b887315d2096c16080f504dd005e00186d7000e00240068311061e01ac00a830100222e342978210802b1b7c0014011800602cc007400d800e000c00780af0be603540208011022a00345fa816d08b204941a4804f04dd00360038003001e004c2f98011015e045436b806b02760c0406a804101ae00b400a801b001a0b0400b82cf05ae027422a8779010e09ba00bc6dd00050036003811904dd000e0008007002e0c04006800f00420b9c00c82cf0572000c1608b41063200cc1374003800e000c006804d04dd00360038009001a0c3c001807305720c44278800f00320b3c05a81e11002206c63f82e701f6001c05a831105820cbc5ca40198db2000a00bc6db00050036001800581ca0212001c0010012001c0428005001e01ac15c80330632003410d831100420b9c00180ee800b00040038085002e0b3c00782b900660c6400e800500320b9c0f28023820a20ba00cc609069e004400c401d800e003403540178002000e003806b001e000c042800d057200cc18c86e1007e21cc5d98017167d000e0008007001e04bc18c806b0572000c002800d0c5a20ec5d985bb002f08042ee8a4705cd002601a8007800e1aec004803b00ca17b4013801d0001002600780010d76005c0038009002600cc01785f1004d007600480a9002e048c08383eb0086045a00bc00f000e002435d80390ba6176c01d802700660242008c08f0199001e00b86d700021aec00b80070db200aa003c6bb004601f400e80170db6012c00380450092094401c800f18c60274008846f0049008e35d8009003a003c0198023022603f40148031005500a60078009003a00cc011811306a21aec01c80170db6012c013800700520114245809d168237f4017835d0c1213da018c007008a003c01e809b00f5008e004800f002e1b6c00380730286023c0368286803b0024072801780021aec0188007001e005c1d0801d01c2008c02880770dd620c401d40238d76001c00e80e10096003c00b8013005e0e84018804500120434013801f004600ec375885b10a6217462087eb14ea1e8c04b8081170a35dc04a83ad014e015404e86dd005501560178045004e) (ReplayFast.packedGroup 3 0xb3441d82bf0f3e1ecc06381750189002600480070182001400380030022003400c830f001e014c18c806b043e004c17385ef02662e22002c0010006001c006800f00160c0415c865d000a0c6401b80ed05ce0b042ea8015059e0e8c04e805c802b1b6400a4017871e04c2002c0090006001c0068047000a01d4187400b8db6001c0458009001a001c15c801705ce0014187800b0632116c1c9400b801200340038003001e0ae400b82e700d609bc2328311027e198c2ea8005011a02a40908145023e043c047803d17ea22c416780f701be30241f383e10a52002c1e740178db6001c0458003001a001c00b82b900d6)) (q (ReplayFast.packedGroup 1 0x5a000c0010006001c0028011001a003c04286dd059e043418c82f900120c04035821f0026046417382c1074217bc0b28ccb003e027411d81310302) (ReplayFast.packedGroup 0 0x86d700090006001800700220004035821f0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477945 : (runProg 6 (evenMask 217) (s2477945,get4 s2477945 0) p2477945).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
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
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h17 h21 h53 h58 h64 h123
  have u17 := posOk (f:=f) (i:=17) ((cell (p:=z) (x:=16) (s:=0) (by decide) (by decide)).mpr h17)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u17 (R u1 Z6 1) 17)
  have u3 := (R u17 (R u1 Z10 1) 17)
  have u9 := (R u17 (R u1 Z15 1) 17)
  have u33 := (R u17 (R u1 Z17 1) 17)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u81 := (R u17 Z792 17)
  have u18 := (R u21 (R u17 (R u1 Z798 1) 17) 21)
  have u19 := (R u21 (R u17 (R u1 Z804 1) 17) 21)
  have u25 := (R u21 (R u17 (R u1 Z809 1) 17) 21)
  have u49 := (R u21 (R u17 (R u1 Z811 1) 17) 21)
  have u85 := (R u21 Z1004 21)
  have u22 := (R u53 (R u21 (R u17 Z1011 17) 21) 53)
  have u23 := (R u53 (R u21 (R u17 Z1017 17) 21) 53)
  have u29 := (R u53 (R u21 (R u17 Z1022 17) 21) 53)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2477945 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z3718,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1215,Z4152,Z1215,Z1215⟩,(R u7 Z1976 7),Z2681⟩,⟨⟨Z451,Z3908,Z451,Z451⟩,Z1426,Z2228,(R Z2856 u117 117)⟩,⟨⟨(R Z628 u69 69),Z4012,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1610 u64 64),Z2358,(R Z3104 u122 122)⟩,⟨⟨(R Z892 u81 81),(R Z4080 u29 29),(R Z892 u81 81),(R Z892 u81 81)⟩,Z1798,Z2465,Z3373⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3762,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,(R (R (R Z1348 u19 19) u25 25) u59 59),Z2017,Z2697⟩,⟨⟨(R (R Z495 u3 3) u9 9),Z3944,(R (R Z495 u3 3) u9 9),(R (R Z495 u3 3) u9 9)⟩,Z1512,Z2251,Z2896⟩,⟨⟨(R u70 Z677 70),Z4029,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1634,Z2378,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z976 u19 19),Z4098,(R Z976 u19 19),(R Z976 u19 19)⟩,Z1837,Z2541,Z3436⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3823,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1386,Z2060,(R Z2779 u22 22)⟩,⟨⟨Z549,Z3978,Z549,Z549⟩,Z1532,Z2268,(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨(R u71 Z723 71),Z4046,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1721,Z2398,Z3294⟩,⟨⟨(R u70 Z1095 70),Z4115,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1889,(R (R (R Z2620 u19 19) u49 49) u59 59),Z3563⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3866,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1408,(R (R Z2191 u41 41) u59 59),(R u53 Z2809 53)⟩,⟨⟨Z577,Z3994,Z577,Z577⟩,Z1570,(R (R Z2323 u105 105) u125 125),(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨Z769,(R Z4063 u29 29),Z769,Z769⟩,Z1752,Z2424,Z3311⟩,⟨⟨(R (R Z1184 u22 22) u23 23),Z4133,(R (R Z1184 u22 22) u23 23),(R (R Z1184 u22 22) u23 23)⟩,(R u70 Z1941 70),Z2659,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3724,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1309,Z4157,Z1309,Z1309⟩,(R u71 Z1991 71),Z2685⟩,⟨⟨Z459,Z3916,Z459,Z459⟩,(R (R Z1477 u89 89) u125 125),Z2232,Z2865⟩,⟨⟨(R u6 Z644 6),Z4016,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1614,Z2362,Z3198⟩,⟨⟨Z929,(R Z4084 u29 29),Z929,Z929⟩,Z1805,Z2470,Z3380⟩⟩,⟨⟨⟨Z188,Z3778,Z188,Z188⟩,(R Z1369 u89 89),Z2025,(R u53 (R u21 Z2710 21) 53)⟩,⟨⟨Z506,(R Z3952 u29 29),Z506,Z506⟩,Z1517,Z2255,Z2903⟩,⟨⟨(R u7 Z688 7),Z4033,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1638,Z2382,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z980,Z4102,Z980,Z980⟩,Z1847,Z2583,Z3445⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3829,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1390,Z2117,Z2793⟩,⟨⟨Z553,Z3982,Z553,Z553⟩,Z1541,Z2272,(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨(R u71 Z730 71),Z4050,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1727,Z2410,Z3299⟩,⟨⟨(R u70 Z1102 70),Z4120,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1905,Z2647,Z3578⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3875,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1414,(R (R Z2196 u41 41) u59 59),(R u53 Z2817 53)⟩,⟨⟨Z584,Z3998,Z584,Z584⟩,Z1575,(R (R Z2328 u105 105) u125 125),(R u58 Z3067 58)⟩,⟨⟨Z777,Z4067,Z777,Z777⟩,(R (R Z1769 u3 3) u33 33),Z2434,Z3315⟩,⟨⟨Z1193,Z4138,Z1193,Z1193⟩,(R u70 Z1949 70),Z2663,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3739,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4165,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u71 Z1999 71),Z2689⟩,⟨⟨Z468,Z3924,Z468,Z468⟩,Z1481,Z2236,(R Z2884 u64 64)⟩,⟨⟨(R u70 Z661 70),Z4020,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1620,Z2367,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R Z947 u81 81),(R Z4089 u29 29),(R Z947 u81 81),(R Z947 u81 81)⟩,Z1823,Z2478,Z3386⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3787,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1378,Z2038,(R u53 Z2754 53)⟩,⟨⟨Z522,Z3960,Z522,Z522⟩,Z1522,Z2260,Z2907⟩,⟨⟨(R u7 Z700 7),Z4037,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u65 Z1679 65),Z2386,Z3247⟩,⟨⟨Z990,Z4106,Z990,Z990⟩,Z1851,(R (R Z2591 u113 113) u122 122),Z3470⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3854,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1394,Z2161,(R Z2800 u117 117)⟩,⟨⟨Z557,Z3986,Z557,Z557⟩,Z1561,Z2278,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨Z746,Z4054,Z746,Z746⟩,Z1736,Z2414,Z3303⟩,⟨⟨(R u71 Z1144 71),Z4124,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1915 6),Z2651,Z3613⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3882,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1418,(R u123 Z2213 123),Z2837⟩,⟨⟨Z612,Z4002,Z612,Z612⟩,Z1583,Z2332,(R u123 Z3085 123)⟩,⟨⟨Z786,Z4071,Z786,Z786⟩,Z1778,Z2450,Z3333⟩,⟨⟨Z1200,Z4143,Z1200,Z1200⟩,Z1958,Z2667,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3758,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R (R Z1344 u19 19) u25 25) u59 59),(R u71 Z2004 71),Z2693⟩,⟨⟨Z480,Z3934,Z480,Z480⟩,Z1508,Z2241,Z2889⟩,⟨⟨(R u70 Z670 70),Z4024,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1625,Z2372,(R Z3210 u122 122)⟩,⟨⟨(R (R Z972 u18 18) u19 19),Z4093,(R (R Z972 u18 18) u19 19),(R (R Z972 u18 18) u19 19)⟩,Z1828,Z2484,Z3415⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3803,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1382,Z2049,(R u53 Z2759 53)⟩,⟨⟨Z532,Z3968,Z532,Z532⟩,Z1528,Z2264,Z2911⟩,⟨⟨(R u71 Z714 71),Z4041,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1707,Z2390,(R Z3261 u125 125)⟩,⟨⟨Z1000,Z4111,Z1000,Z1000⟩,(R (R Z1874 u5 5) u33 33),(R (R Z2615 u49 49) u59 59),Z3510⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3861,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1404,(R (R Z2168 u105 105) u122 122),(R Z2804 u117 117)⟩,⟨⟨Z569,Z3990,Z569,Z569⟩,Z1565,Z2304,(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨Z758,Z4059,Z758,Z758⟩,Z1744,Z2419,Z3307⟩,⟨⟨(R u71 Z1156 71),Z4129,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1925 6),Z2655,Z3618⟩⟩,⟨⟨⟨Z433,Z3886,Z433,Z433⟩,Z1422,Z2224,Z2841⟩,⟨⟨Z619,Z4008,Z619,Z619⟩,Z1587,Z2342,Z3095⟩,⟨⟨Z882,Z4076,Z882,Z882⟩,Z1794,(R Z2460 u64 64),Z3341⟩,⟨⟨Z1210,Z4147,Z1210,Z1210⟩,(R u7 Z1968 7),Z2677,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3719,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1269,Z4154,Z1269,Z1269⟩,(R u7 Z1978 7),Z2682⟩,⟨⟨Z453,Z3910,Z453,Z453⟩,Z1457,Z2229,(R Z2858 u117 117)⟩,⟨⟨(R Z630 u69 69),Z4013,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1611 u64 64),Z2359,Z3158⟩,⟨⟨(R Z894 u81 81),(R Z4081 u29 29),(R Z894 u81 81),(R Z894 u81 81)⟩,Z1799,Z2466,Z3375⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3763,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,(R u123 Z1355 123),Z2019,Z2698⟩,⟨⟨Z501,Z3946,Z501,Z501⟩,Z1513,Z2252,Z2897⟩,⟨⟨(R u70 Z679 70),Z4030,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1635,Z2379,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z977 u18 18),Z4099,(R Z977 u18 18),(R Z977 u18 18)⟩,Z1839,(R (R Z2564 u18 18) u49 49),Z3437⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3826,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1387,Z2061,Z2790⟩,⟨⟨Z550,Z3979,Z550,Z550⟩,Z1533,Z2269,(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨(R u71 Z726 71),Z4047,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1722,Z2399,Z3295⟩,⟨⟨(R u70 Z1097 70),Z4116,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R (R Z1901 u69 69) u117 117),(R u123 Z2628 123),Z3572⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3868,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1410,(R (R Z2193 u41 41) u59 59),Z2811⟩,⟨⟨Z578,Z3995,Z578,Z578⟩,Z1571,(R Z2324 u105 105),(R u123 Z3050 123)⟩,⟨⟨Z771,Z4064,Z771,Z771⟩,Z1754,Z2430,Z3312⟩,⟨⟨(R (R Z1186 u22 22) u23 23),Z4134,(R (R Z1186 u22 22) u23 23),(R (R Z1186 u22 22) u23 23)⟩,(R u70 Z1944 70),Z2660,Z3642⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3733,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z1312,Z4162,Z1312,Z1312⟩,(R u71 Z1993 71),Z2686⟩,⟨⟨Z460,Z3918,Z460,Z460⟩,(R (R Z1478 u85 85) u125 125),Z2233,Z2869⟩,⟨⟨(R u6 Z647 6),Z4017,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1617,Z2363,Z3199⟩,⟨⟨Z931,(R Z4086 u29 29),Z931,Z931⟩,Z1820,Z2472,Z3382⟩⟩,⟨⟨⟨Z189,Z3783,Z189,Z189⟩,Z1375,Z2028,(R u53 (R u21 Z2716 21) 53)⟩,⟨⟨Z507,Z3954,Z507,Z507⟩,Z1518,Z2256,Z2904⟩,⟨⟨(R u7 Z691 7),(R Z4034 u29 29),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1639,Z2383,(R u123 Z3243 123)⟩,⟨⟨Z981,Z4103,Z981,Z981⟩,Z1848,Z2586,Z3458⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3830,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1391,Z2154,Z2794⟩,⟨⟨Z554,Z3983,Z554,Z554⟩,Z1544,Z2273,(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨(R u71 Z732 71),Z4051,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1730,Z2411,Z3300⟩,⟨⟨(R u70 Z1103 70),Z4121,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u6 Z1909 6),Z2648,Z3579⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3876,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1415,(R u123 Z2202 123),(R u53 Z2818 53)⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u29 29),Z3999,(R (R (R Z601 u5 5) u9 9) u29 29),(R (R (R Z601 u5 5) u9 9) u29 29)⟩,Z1576,Z2329,(R (R Z3077 u59 59) u64 64)⟩,⟨⟨Z778,Z4068,Z778,Z778⟩,Z1773,Z2435,Z3316⟩,⟨⟨Z1194,Z4139,Z1194,Z1194⟩,(R u70 Z1950 70),Z2664,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3741,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4166,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u71 Z2000 71),Z2690⟩,⟨⟨Z469,Z3926,Z469,Z469⟩,Z1493,Z2237,(R Z2885 u64 64)⟩,⟨⟨(R u70 Z664 70),Z4021,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1621,Z2368,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R Z948 u81 81),Z4090,(R Z948 u81 81),(R Z948 u81 81)⟩,Z1824,Z2479,Z3388⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),Z3789,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22)⟩,Z1379,Z2043,(R u53 Z2755 53)⟩,⟨⟨Z525,Z3962,Z525,Z525⟩,Z1523,Z2261,Z2908⟩,⟨⟨(R u7 Z703 7),Z4038,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1687 u105 105) u113 113),Z2387,(R u123 Z3254 123)⟩,⟨⟨Z991,Z4107,Z991,Z991⟩,Z1852,(R (R Z2592 u113 113) u122 122),Z3472⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3858,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1395,(R (R Z2164 u105 105) u122 122),(R Z2801 u117 117)⟩,⟨⟨Z565,(R Z3987 u29 29),Z565,Z565⟩,Z1562,(R (R Z2297 u41 41) u61 61),(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨Z749,Z4055,Z749,Z749⟩,Z1741,Z2415,Z3304⟩,⟨⟨(R u71 Z1146 71),Z4125,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1920 6),Z2652,Z3614⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3883,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1419,(R u123 Z2215 123),Z2838⟩,⟨⟨Z613,Z4003,Z613,Z613⟩,Z1584,Z2333,(R u123 Z3086 123)⟩,⟨⟨Z787,Z4073,Z787,Z787⟩,Z1780,(R Z2456 u64 64),Z3335⟩,⟨⟨Z1202,Z4144,Z1202,Z1202⟩,(R u7 Z1962 7),Z2674,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3759,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1345 u25 25) u59 59),Z2005,Z2694⟩,⟨⟨Z481,Z3936,Z481,Z481⟩,Z1509,Z2242,Z2891⟩,⟨⟨(R u70 Z673 70),Z4025,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1627,Z2374,Z3211⟩,⟨⟨(R (R Z973 u18 18) u19 19),Z4094,(R (R Z973 u18 18) u19 19),(R (R Z973 u18 18) u19 19)⟩,Z1831,Z2485,Z3427⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3805,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1383,Z2051,(R u53 Z2761 53)⟩,⟨⟨Z533,Z3972,Z533,Z533⟩,Z1529,Z2265,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨(R u71 Z717 71),Z4042,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1715 u2 2) u33 33),Z2392,Z3291⟩,⟨⟨Z1001,Z4112,Z1001,Z1001⟩,Z1879,(R (R (R Z2616 u19 19) u49 49) u59 59),Z3512⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3862,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1405,(R Z2169 u122 122),Z2806⟩,⟨⟨Z570,Z3991,Z570,Z570⟩,Z1566,Z2306,(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨Z760,Z4060,Z760,Z760⟩,Z1745,Z2420,Z3308⟩,⟨⟨(R Z1158 u85 85),Z4130,(R Z1158 u85 85),(R Z1158 u85 85)⟩,(R u70 Z1935 70),Z2656,Z3619⟩⟩,⟨⟨⟨(R (R Z446 u2 2) u9 9),Z3902,(R (R Z446 u2 2) u9 9),(R (R Z446 u2 2) u9 9)⟩,Z1423,Z2225,(R Z2853 u117 117)⟩,⟨⟨Z622,Z4009,Z622,Z622⟩,Z1593,Z2354,Z3096⟩,⟨⟨Z884,(R Z4077 u29 29),Z884,Z884⟩,Z1795,(R Z2461 u64 64),Z3351⟩,⟨⟨Z1212,Z4149,Z1212,Z1212⟩,(R u7 Z1971 7),Z2678,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3721,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1290 u18 18) u25 25),Z4155,(R (R Z1290 u18 18) u25 25),(R (R Z1290 u18 18) u25 25)⟩,Z1979,Z2683⟩,⟨⟨Z454,(R Z3912 u29 29),Z454,Z454⟩,(R (R Z1475 u85 85) u89 89),Z2230,Z2859⟩,⟨⟨Z633,Z4014,Z633,Z633⟩,(R Z1612 u64 64),Z2360,(R u58 Z3175 58)⟩,⟨⟨(R Z895 u81 81),(R Z4082 u29 29),(R Z895 u81 81),(R Z895 u81 81)⟩,Z1800,Z2467,Z3376⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3775,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,(R u123 Z1358 123),Z2022,Z2699⟩,⟨⟨Z503,Z3948,Z503,Z503⟩,Z1514,Z2253,Z2899⟩,⟨⟨Z682,Z4031,Z682,Z682⟩,Z1636,Z2380,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z978,Z4100,Z978,Z978⟩,Z1840,Z2579,Z3439⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3827,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1388,Z2062,Z2791⟩,⟨⟨Z551,Z3980,Z551,Z551⟩,Z1534,Z2270,(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨(R u71 Z727 71),Z4048,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1724,Z2401,Z3296⟩,⟨⟨(R u70 Z1099 70),Z4117,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R (R Z1902 u69 69) u117 117),Z2639,Z3575⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3873,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1412,(R (R Z2194 u41 41) u59 59),Z2812⟩,⟨⟨Z579,Z3996,Z579,Z579⟩,Z1572,(R (R Z2325 u105 105) u125 125),Z3052⟩,⟨⟨Z772,Z4065,Z772,Z772⟩,Z1763,Z2432,Z3313⟩,⟨⟨Z1190,Z4136,Z1190,Z1190⟩,(R u70 Z1946 70),Z2661,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3735,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4163,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u71 Z1994 71),Z2687⟩,⟨⟨Z463,Z3920,Z463,Z463⟩,(R (R (R Z1479 u85 85) u89 89) u125 125),Z2234,(R Z2880 u64 64)⟩,⟨⟨(R u6 Z648 6),(R Z4018 u29 29),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1618,Z2365,Z3200⟩,⟨⟨Z933,(R Z4087 u29 29),Z933,Z933⟩,Z1821,Z2473,Z3384⟩⟩,⟨⟨⟨Z190,Z3784,Z190,Z190⟩,Z1376,Z2033,(R (R u53 (R Z2721 u49 49) 53) u61 61)⟩,⟨⟨Z510,Z3956,Z510,Z510⟩,Z1519,Z2257,Z2905⟩,⟨⟨(R u7 Z694 7),Z4035,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u65 Z1670 65),Z2384,(R u123 Z3244 123)⟩,⟨⟨Z988,Z4104,Z988,Z988⟩,Z1849,(R (R Z2588 u113 113) u122 122),Z3465⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3831,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1392,Z2156,Z2796⟩,⟨⟨Z555,Z3984,Z555,Z555⟩,Z1553,Z2274,(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z739,Z4052,Z739,Z739⟩,Z1731,Z2412,Z3301⟩,⟨⟨(R Z1105 u85 85),Z4122,(R Z1105 u85 85),(R Z1105 u85 85)⟩,(R u6 Z1912 6),Z2649,Z3602⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3880,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1416,(R u123 Z2204 123),(R u53 Z2820 53)⟩,⟨⟨Z607,Z4000,Z607,Z607⟩,Z1581,Z2330,(R u123 Z3083 123)⟩,⟨⟨Z781,Z4069,Z781,Z781⟩,Z1774,Z2440,Z3320⟩,⟨⟨Z1196,Z4140,Z1196,Z1196⟩,(R u70 Z1951 70),Z2665,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3749,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1321 u122 122),Z4167,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z2002 71),Z2691⟩,⟨⟨Z472,Z3928,Z472,Z472⟩,Z1497,Z2239,Z2887⟩,⟨⟨(R u70 Z667 70),Z4022,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1622,Z2369,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R Z950 u81 81),Z4091,(R Z950 u81 81),(R Z950 u81 81)⟩,Z1825,Z2482,Z3390⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3791,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1380,Z2045,(R u53 Z2756 53)⟩,⟨⟨Z526,Z3964,Z526,Z526⟩,Z1525,Z2262,Z2909⟩,⟨⟨(R u7 Z706 7),Z4039,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1693,Z2388,(R u123 Z3255 123)⟩,⟨⟨Z994,Z4109,Z994,Z994⟩,(R u53 Z1860 53),(R Z2593 u122 122),Z3508⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3859,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1402,(R (R Z2166 u105 105) u122 122),(R Z2802 u117 117)⟩,⟨⟨Z566,(R Z3988 u29 29),Z566,Z566⟩,Z1563,(R (R Z2299 u41 41) u61 61),(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨Z752,Z4056,Z752,Z752⟩,Z1742,Z2416,Z3305⟩,⟨⟨(R u71 Z1153 71),Z4126,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1921 6),Z2653,Z3616⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3884,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1420,(R Z2218 u105 105),Z2839⟩,⟨⟨Z616,Z4004,Z616,Z616⟩,Z1585,Z2335,(R u123 Z3087 123)⟩,⟨⟨Z789,Z4074,Z789,Z789⟩,Z1784,(R Z2458 u64 64),Z3337⟩,⟨⟨Z1204,Z4145,Z1204,Z1204⟩,(R u7 Z1965 7),Z2675,Z3670⟩⟩⟩,⟨⟨⟨⟨Z141,Z3760,Z141,Z141⟩,(R (R (R Z1346 u19 19) u25 25) u59 59),Z2011,Z2695⟩,⟨⟨Z484,Z3938,Z484,Z484⟩,Z1510,Z2243,Z2892⟩,⟨⟨(R u70 Z674 70),Z4026,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1629,Z2376,Z3231⟩,⟨⟨(R (R Z974 u18 18) u19 19),Z4095,(R (R Z974 u18 18) u19 19),(R (R Z974 u18 18) u19 19)⟩,Z1833,Z2486,Z3432⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3806,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1384,Z2054,Z2764⟩,⟨⟨Z535,Z3974,Z535,Z535⟩,Z1530,Z2266,(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨(R u71 Z720 71),Z4044,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1718 u2 2) u33 33),Z2394,Z3292⟩,⟨⟨Z1002,Z4113,Z1002,Z1002⟩,Z1880,(R (R (R Z2618 u19 19) u49 49) u59 59),Z3515⟩⟩,⟨⟨⟨Z315,Z3863,Z315,Z315⟩,Z1406,Z2170,(R u53 Z2807 53)⟩,⟨⟨Z574,Z3992,Z574,Z574⟩,Z1567,Z2311,(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨Z761,Z4061,Z761,Z761⟩,Z1746,Z2421,Z3309⟩,⟨⟨Z1163,Z4131,Z1163,Z1163⟩,(R u70 Z1938 70),Z2657,Z3620⟩⟩,⟨⟨⟨Z448,Z3904,Z448,Z448⟩,Z1424,Z2226,(R Z2854 u117 117)⟩,⟨⟨Z625,Z4010,Z625,Z625⟩,Z1595,Z2356,Z3097⟩,⟨⟨Z886,(R Z4078 u29 29),Z886,Z886⟩,Z1796,Z2463,Z3353⟩,⟨⟨Z1213,Z4150,Z1213,Z1213⟩,(R u7 Z1973 7),Z2679,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3722,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1307,Z4156,Z1307,Z1307⟩,(R u71 Z1988 71),Z2684⟩,⟨⟨Z457,Z3914,Z457,Z457⟩,(R (R (R Z1476 u85 85) u89 89) u125 125),Z2231,Z2863⟩,⟨⟨(R u6 Z635 6),Z4015,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1613 u64 64),Z2361,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R Z896 u81 81),(R Z4083 u29 29),(R Z896 u81 81),(R Z896 u81 81)⟩,Z1804,Z2469,Z3378⟩⟩,⟨⟨⟨Z187,Z3776,Z187,Z187⟩,Z1365,Z2023,(R u53 Z2703 53)⟩,⟨⟨Z504,Z3950,Z504,Z504⟩,Z1516,Z2254,Z2902⟩,⟨⟨Z686,Z4032,Z686,Z686⟩,Z1637,Z2381,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z979,Z4101,Z979,Z979⟩,Z1846,Z2580,Z3441⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),Z3828,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23)⟩,Z1389,Z2063,Z2792⟩,⟨⟨Z552,Z3981,Z552,Z552⟩,Z1540,Z2271,(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨(R u71 Z729 71),(R Z4049 u29 29),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1725,Z2409,Z3298⟩,⟨⟨(R u70 Z1100 70),Z4119,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R (R Z1903 u69 69) u117 117),(R Z2643 u113 113),Z3577⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3874,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1413,(R Z2195 u59 59),Z2814⟩,⟨⟨Z580,Z3997,Z580,Z580⟩,Z1573,(R (R Z2327 u105 105) u125 125),(R u58 Z3066 58)⟩,⟨⟨Z775,Z4066,Z775,Z775⟩,(R (R Z1768 u3 3) u33 33),Z2433,Z3314⟩,⟨⟨Z1191,Z4137,Z1191,Z1191⟩,(R u70 Z1947 70),Z2662,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3737,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4164,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u71 Z1997 71),Z2688⟩,⟨⟨Z466,Z3922,Z466,Z466⟩,(R (R (R Z1480 u85 85) u89 89) u125 125),Z2235,(R Z2881 u64 64)⟩,⟨⟨Z656,Z4019,Z656,Z656⟩,Z1619,Z2366,Z3204⟩,⟨⟨(R Z945 u81 81),(R Z4088 u29 29),(R Z945 u81 81),(R Z945 u81 81)⟩,Z1822,Z2476,Z3385⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3786,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1377,Z2034,Z2753⟩,⟨⟨Z521,Z3958,Z521,Z521⟩,Z1520,Z2258,Z2906⟩,⟨⟨(R u7 Z695 7),Z4036,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u65 Z1673 65),Z2385,Z3246⟩,⟨⟨Z989,Z4105,Z989,Z989⟩,Z1850,(R (R Z2589 u113 113) u122 122),Z3469⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3832,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1393,Z2158,Z2797⟩,⟨⟨Z556,Z3985,Z556,Z556⟩,(R (R Z1560 u23 23) u29 29),Z2276,(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨Z745,Z4053,Z745,Z745⟩,Z1733,Z2413,Z3302⟩,⟨⟨(R u71 Z1142 71),Z4123,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1914 6),Z2650,Z3611⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3881,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1417,(R u123 Z2206 123),Z2823⟩,⟨⟨Z610,Z4001,Z610,Z610⟩,Z1582,Z2331,(R u123 Z3084 123)⟩,⟨⟨Z784,Z4070,Z784,Z784⟩,Z1775,Z2446,Z3328⟩,⟨⟨Z1198,Z4141,Z1198,Z1198⟩,Z1952,Z2666,Z3660⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3756,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1322,(R u71 Z2003 71),Z2692⟩,⟨⟨Z474,Z3932,Z474,Z474⟩,(R (R Z1506 u22 22) u29 29),Z2240,Z2888⟩,⟨⟨(R u70 Z668 70),Z4023,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1623,Z2371,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z951,Z4092,Z951,Z951⟩,Z1827,Z2483,Z3412⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3792,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1381,Z2048,(R u53 Z2758 53)⟩,⟨⟨Z527,Z3966,Z527,Z527⟩,Z1526,Z2263,Z2910⟩,⟨⟨Z709,Z4040,Z709,Z709⟩,Z1705,Z2389,(R u123 Z3256 123)⟩,⟨⟨Z998,Z4110,Z998,Z998⟩,(R u53 Z1866 53),Z2594,Z3509⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3860,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1403,(R (R Z2167 u105 105) u122 122),(R Z2803 u117 117)⟩,⟨⟨Z567,Z3989,Z567,Z567⟩,Z1564,(R (R Z2302 u41 41) u61 61),(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨Z755,Z4057,Z755,Z755⟩,Z1743,Z2418,Z3306⟩,⟨⟨(R u71 Z1155 71),Z4128,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1924 6),Z2654,Z3617⟩⟩,⟨⟨⟨Z421,Z3885,Z421,Z421⟩,Z1421,Z2223,Z2840⟩,⟨⟨Z618,Z4007,Z618,Z618⟩,Z1586,Z2341,(R u123 Z3088 123)⟩,⟨⟨Z790,Z4075,Z790,Z790⟩,Z1786,(R Z2459 u64 64),Z3339⟩,⟨⟨Z1207,Z4146,Z1207,Z1207⟩,(R u7 Z1967 7),Z2676,Z3686⟩⟩⟩,⟨⟨⟨⟨Z161,Z3761,Z161,Z161⟩,(R (R Z1347 u19 19) u59 59),Z2016,Z2696⟩,⟨⟨Z493,Z3942,Z493,Z493⟩,Z1511,Z2250,Z2895⟩,⟨⟨(R u70 Z676 70),Z4028,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1633,Z2377,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R (R Z975 u18 18) u19 19),Z4096,(R (R Z975 u18 18) u19 19),(R (R Z975 u18 18) u19 19)⟩,Z1836,Z2487,Z3434⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3817,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1385,Z2059,Z2765⟩,⟨⟨Z536,Z3976,Z536,Z536⟩,Z1531,Z2267,(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨(R u71 Z721 71),Z4045,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1720,Z2395,Z3293⟩,⟨⟨Z1003,Z4114,Z1003,Z1003⟩,Z1883,(R (R Z2619 u19 19) u59 59),Z3550⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3864,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1407,Z2179,(R u53 Z2808 53)⟩,⟨⟨Z575,Z3993,Z575,Z575⟩,Z1569,Z2317,(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨Z763,Z4062,Z763,Z763⟩,Z1751,Z2422,Z3310⟩,⟨⟨Z1181,Z4132,Z1181,Z1181⟩,(R u70 Z1940 70),Z2658,Z3632⟩⟩,⟨⟨⟨Z450,Z3906,Z450,Z450⟩,Z1425,Z2227,(R Z2855 u117 117)⟩,⟨⟨(R Z627 u69 69),Z4011,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1609 u64 64),Z2357,Z3098⟩,⟨⟨Z889,(R Z4079 u29 29),Z889,Z889⟩,Z1797,Z2464,Z3372⟩,⟨⟨Z1214,Z4151,Z1214,Z1214⟩,(R u7 Z1974 7),Z2680,Z3716⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477945 ok2477945)
