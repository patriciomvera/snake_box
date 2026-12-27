import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s2461013 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 15301640209) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12819226795) (lf 7315628109) (lf 132507057873069)) (node (node (lf 401425) (lf 116560447045686) (lf 401425) (lf 401425)) (lf 66524279136281) (lf 122609976533143) (lf 2072805)) (node (node (lf 1269787) (lf 138552827412566) (lf 1269787) (lf 1269787)) (lf 106115557138605) (lf 139103053766861) (lf 8389599329)) (node (lf 56627600613411) (lf 125908377182403) (lf 62129454243941) (lf 16643981317))) (node (node (node (lf 1351813) (lf 102264782405656) (lf 1351813) (lf 1351813)) (lf 132504104607917) (lf 14027448523) (lf 61030076833839)) (node (node (lf 46732801187861) (lf 12483035194) (lf 46732801187861) (lf 46732801187861)) (lf 101717107875993) (lf 66526426882073) (lf 7986667575)) (node (node (lf 4093878293) (lf 17046683744) (lf 4093878293) (lf 4093878293)) (lf 106115691405471) (lf 122610245099727) (lf 3211529)) (node (lf 6715398561535624495238) (lf 113812943986883) (lf 66528037642313) (lf 12483354682))) (node (node (node (lf 110512261243017) (lf 102265856147496) (lf 110512261243017) (lf 110512261243017)) (lf 270246767524986900) (lf 132505178579145) (lf 140203773452495)) (node (node (lf 47830836371475) (lf 131954281152576) (lf 47830836371475) (lf 47830836371475)) (lf 4501284810151336230954) (lf 136903762043033) (lf 8523833403)) (node (node (lf 10671579287) (lf 136355548954736) (lf 10671579287) (lf 10671579287)) (lf 9371810785588483047582) (lf 6778806307) (lf 3277117)) (node (lf 58827831894059) (lf 3837319128084159954952) (lf 136904835899561) (lf 15436144742))) (node (node (node (lf 918828892453732484) (lf 105565196386356) (lf 918828892453732484) (lf 918828892453732484)) (lf 105015642742935) (lf 396363501956268052) (lf 1085498367919390896)) (node (node (lf 3246879176145877778452) (lf 119860995244116) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 68723570860085) (lf 999920078253801626) (lf 17114710206)) (node (lf 93469629776035) (lf 869298094524989600) (lf 1062977070777794724) (lf 12080685108)) (node (lf 12684992683) (lf 58829979623499) (lf 1071986469458493610) (lf 12080783412)))) (node (node (node (node (lf 1204359) (lf 15704662122) (lf 1204359) (lf 1204359)) (lf 16040583343) (lf 15906480331) (lf 132507057823949)) (node (node (lf 1712273) (lf 125356540198966) (lf 1712273) (lf 1712273)) (lf 31339638497305) (lf 999917878962077846) (lf 1876149)) (node (node (lf 87421711769747) (lf 126458467762266) (lf 87421711769747) (lf 87421711769747)) (lf 139101174472861) (lf 995415378645057692) (lf 8389402689)) (node (lf 56628540203047) (lf 125908377247941) (lf 66528037642343) (lf 17046683653))) (node (node (node (lf 188423) (lf 117657945423896) (lf 188423) (lf 188423)) (lf 8855301943827497320592) (lf 13893198023) (lf 132507192090831)) (node (node (lf 117108257235091) (lf 131953878499386) (lf 117108257235091) (lf 117108257235091)) (lf 106115288703129) (lf 66526426865737) (lf 8121147449)) (node (node (lf 14832345243) (lf 136354743648356) (lf 14832345243) (lf 14832345243)) (lf 140200686117047) (lf 140202699612319) (lf 3195149)) (node (lf 1384489) (lf 127007486189767) (lf 136904835916005) (lf 13422878792))) (node (node (node (lf 237585) (lf 117659019165736) (lf 237585) (lf 237585)) (lf 12685058197) (lf 5839167571) (lf 8855513644349823500462)) (node (node (lf 100615582834835) (lf 116561655005256) (lf 100615582834835) (lf 100615582834835)) (lf 105016045559963) (lf 1117012018962530504) (lf 2072701)) (node (node (lf 14966579351) (lf 139654620758136) (lf 14966579351) (lf 14966579351)) (lf 106115691421881) (lf 1876069) (lf 3162443)) (node (lf 102815948431523) (lf 128106595147913) (lf 132506789159081) (lf 16107233392))) (node (node (node (lf 9961593105864873607174) (lf 119858847760436) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 855785096552431766) (lf 121510330671253) (lf 974947)) (node (node (lf 84122774184073) (lf 128657088397396) (lf 84122774184073) (lf 84122774184073)) (lf 68723839311925) (lf 1810525) (lf 140203706269886)) (node (lf 55528894341157) (lf 13624729795) (lf 4353927054535982596134) (lf 13422862408)) (node (lf 15906250925) (lf 129206509478091) (lf 62129722712165) (lf 12483436602)))) (node (node (node (node (lf 1597587) (lf 16644186232) (lf 1597587) (lf 1597587)) (lf 97318524526761) (lf 14832738501) (lf 9298240007368016167116)) (node (node (lf 10134659219) (lf 136351656640566) (lf 10134659219) (lf 10134659219)) (lf 66524816023577) (lf 48934106603593) (lf 8121147495)) (node (node (lf 102815008776339) (lf 138553095848026) (lf 102815008776339) (lf 102815008776339)) (lf 1564735) (lf 53332690034775) (lf 7584096321)) (node (lf 127004935774371) (lf 8412670172895966150788) (lf 66527500754985) (lf 10201653272))) (node (node (node (lf 1237127) (lf 126454038577176) (lf 1237127) (lf 1237127)) (lf 3557187619) (lf 16040714439) (lf 132507192058031)) (node (node (lf 117110136316053) (lf 109964048269376) (lf 117110136316053) (lf 117110136316053)) (lf 106115288604825) (lf 53332287234073) (lf 16711884985)) (node (node (lf 12684861589) (lf 131956831289446) (lf 12684861589) (lf 12684861589)) (lf 105015911309471) (lf 1144036915530023070) (lf 3211535)) (node (lf 128104447402149) (lf 127008023044291) (lf 132506789404873) (lf 14362402902))) (node (node (node (lf 1417361) (lf 126455112319016) (lf 1417361) (lf 1417361)) (lf 31339772698647) (lf 6107619411) (lf 1974385)) (node (node (lf 118209782161559) (lf 125357748158536) (lf 118209782161559) (lf 118209782161559)) (lf 104466222637210) (lf 4501428942933745877066) (lf 16980484285)) (node (lf 106113677893785) (lf 106115691323553) (lf 59930162274341) (lf 3219847)) (node (lf 129204361715875) (lf 128107668971721) (lf 8855486620552901755048) (lf 16912539772))) (node (node (node (lf 1302663) (lf 128654940913716) (lf 1302663) (lf 1302663)) (lf 31339772813353) (lf 4353854988144777773126) (lf 811091)) (node (node (lf 88520954912905) (lf 139652204838996) (lf 88520954912905) (lf 88520954912905)) (lf 106115557187757) (lf 68725718605853) (lf 8523849793)) (node (lf 99517413531813) (lf 55531042021443) (lf 128108608413863) (lf 786437)) (node (lf 8707709976289488486564) (lf 120410416439491) (lf 59930565189677) (lf 14227767313)))) (node (node (node (node (lf 172037) (lf 17046839422) (lf 172037) (lf 172037)) (lf 132503030849705) (lf 1695823) (lf 1957999)) (node (node (lf 1220629) (lf 109963645616186) (lf 1220629) (lf 1220629)) (lf 136901614297269) (lf 66526963769431) (lf 8523800663)) (node (node (lf 837756402579759250) (lf 15704342624) (lf 837756402579759250) (lf 837756402579759250)) (lf 69823216705591) (lf 69825498701903) (lf 3195139)) (node (lf 100617059360931) (lf 56630687899719) (lf 62129454227497) (lf 12080701492))) (node (node (node (lf 40134926082057) (lf 138548666662936) (lf 40134926082057) (lf 40134926082057)) (lf 3959840787) (lf 62128917192777) (lf 131407411994831)) (node (node (lf 1237015) (lf 12885688384) (lf 1237015) (lf 1237015)) (lf 9150449853405433594024) (lf 136903762043093) (lf 8389615707)) (node (node (lf 10805829787) (lf 131957099724906) (lf 10805829787) (lf 10805829787)) (lf 140200551833775) (lf 6510321745) (lf 3277077)) (node (lf 8560118005452542083208) (lf 8486466157489704943750) (lf 128108608430249) (lf 1106016))) (node (node (node (lf 1679493) (lf 138549740404776) (lf 1679493) (lf 1679493)) (lf 4353710855362368028694) (lf 51132995624981) (lf 132507057856689)) (node (node (lf 6715326495144419672198) (lf 136352864600136) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1548349) (lf 122610379350171) (lf 8523735135)) (node (lf 3615787041520735256611) (lf 869299194305118384) (lf 486444291670442020) (lf 1089553)) (node (lf 1053937981860438178) (lf 8560262138234951729288) (lf 131407546245291) (lf 10201735192))) (node (node (node (lf 1695903) (lf 139650057355316) (lf 1695903) (lf 1695903)) (lf 35737953558553) (lf 4353854987594686316566) (lf 2072825)) (node (node (lf 7969822190145161576596) (lf 126458199326806) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103916399665309) (lf 68725718556749) (lf 8523751521)) (node (lf 8412526040113556504708) (lf 55531042086981) (lf 1071984270166769830) (lf 15435874309)) (node (lf 11879702695) (lf 981897982156300482) (lf 68726792429645) (lf 14630469649))))) (node (node (node (node (node (lf 1204357) (lf 15302008932) (lf 1204357) (lf 1204357)) (lf 16040452267) (lf 14027432139) (lf 139104127639757)) (node (node (lf 1187977) (lf 117659958689846) (lf 1187977) (lf 1187977)) (lf 35737953542185) (lf 122060287959238) (lf 2072789)) (node (node (lf 50029725442067) (lf 139652339056726) (lf 50029725442067) (lf 50029725442067)) (lf 106115557138589) (lf 139103053766813) (lf 8389599297)) (node (lf 56628003282983) (lf 117111747322053) (lf 66527500755045) (lf 16644087928))) (node (node (node (lf 1613957) (lf 105563317338136) (lf 1613957) (lf 1613957)) (lf 132504104607913) (lf 14027448519) (lf 69826438291503)) (node (node (lf 83417800140907063963435012) (lf 125356808634426) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 136901614297257) (lf 53332287332425) (lf 2039929)) (node (node (lf 10805813403) (lf 126459138850916) (lf 10805813403) (lf 10805813403)) (lf 140200686117051) (lf 140202699612375) (lf 3227913)) (node (lf 8486285992611741450374) (lf 118210990497987) (lf 66528037642281) (lf 12885426183))) (node (node (node (lf 6198790635083801870468) (lf 105564391079976) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 252230719546621972) (lf 941365585509941392) (lf 140203773452463)) (node (node (lf 47832446984211) (lf 136352327729216) (lf 47832446984211) (lf 47832446984211)) (lf 4501284810151336230938) (lf 119311307448473) (lf 8255266907)) (node (node (lf 12819095707) (lf 138554572243056) (lf 12819095707) (lf 12819095707)) (lf 9371806279240076607646) (lf 7181492323) (lf 3350935)) (node (lf 58827831861283) (lf 128106595147973) (lf 128108474212521) (lf 15704342535))) (node (node (node (lf 253969) (lf 109963242962996) (lf 253969) (lf 253969)) (lf 104465954168998) (lf 414377900465750036) (lf 1085498367650955440)) (node (node (lf 3246879172297385738248) (lf 14227865684) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 68723570860077) (lf 122060556427418) (lf 17114579134)) (node (lf 1351717) (lf 3615931174303144902723) (lf 1892455) (lf 12214902838)) (node (lf 15906218155) (lf 58829979607107) (lf 129758144315562) (lf 12214255633)))) (node (node (node (node (lf 1335431) (lf 16107044881) (lf 1335431) (lf 1335431)) (lf 8781505959783715651750) (lf 14027432133) (lf 132507057823917)) (node (node (lf 1204243) (lf 126456051843126) (lf 1204243) (lf 1204243)) (lf 66524279119913) (lf 122060220711062) (lf 1745077)) (node (node (lf 102815008792731) (lf 128657491050586) (lf 102815008792731) (lf 102815008792731)) (lf 7084401006900703232156) (lf 1135028616763637916) (lf 8121098337)) (node (lf 88859811120685952352403462) (lf 7822338331541218279556) (lf 62129454243913) (lf 17046741118))) (node (node (node (lf 319495) (lf 119856968712216) (lf 319495) (lf 319495)) (lf 8855301943827497287824) (lf 14966972619) (lf 132507192090799)) (node (node (lf 99516339626131) (lf 136351925076026) (lf 99516339626131) (lf 99516339626131)) (lf 136902151184565) (lf 48933972287513) (lf 545000433077911608)) (node (node (lf 10805813397) (lf 138553766936676) (lf 10805813397) (lf 10805813397)) (lf 140200686117039) (lf 140202699579599) (lf 3244301)) (node (lf 3837174995301750325284) (lf 127008023060679) (lf 128108608659657) (lf 14227767303))) (node (node (node (lf 368657) (lf 119858042454056) (lf 368657) (lf 368657)) (lf 12148056213) (lf 6107603027) (lf 9372026984762365821102)) (node (node (lf 118207768879251) (lf 117661166649416) (lf 118207768879251) (lf 118207768879251)) (lf 103916399583387) (lf 977398781112287384) (lf 8389501021)) (node (node (lf 14966841503) (lf 139654889193596) (lf 14966841503) (lf 14966841503)) (lf 106115691421873) (lf 59930430971973) (lf 3285391)) (node (lf 129204227498147) (lf 128107132035269) (lf 136904835670185) (lf 16643981319))) (node (node (node (lf 1302673) (lf 12080382004) (lf 1302673) (lf 1302673)) (lf 104465886920854) (lf 14832803989) (lf 974931)) (node (node (lf 88520954929289) (lf 131955623329876) (lf 88520954929289) (lf 88520954929289)) (lf 68723570810925) (lf 53332555817045) (lf 8523849849)) (node (lf 95119098552483) (lf 111063963566275) (lf 4353900032388126785574) (lf 14228168788)) (node (lf 12684992677) (lf 120410282221763) (lf 68727060930667) (lf 12885426193)))) (node (node (node (node (lf 1597603) (lf 16912449553) (lf 1597603) (lf 1597603)) (lf 106114751783085) (lf 15906480325) (lf 9298240007368016167084)) (node (node (lf 10403094675) (lf 138550679928886) (lf 10403094675) (lf 10403094675)) (lf 66524279021593) (lf 66526426882133) (lf 8121147479)) (node (node (lf 120407194820755) (lf 139652607492186) (lf 120407194820755) (lf 120407194820755)) (lf 35738356244535) (lf 69825498701915) (lf 14167666970339222224960)) (node (lf 100617059377319) (lf 8412670172896167501956) (lf 57731273269289) (lf 11274616839))) (node (node (node (lf 1368199) (lf 128653061865496) (lf 1368199) (lf 1368199)) (lf 3557187603) (lf 16040845519) (lf 140203907735759)) (node (node (lf 7822122132367603810436) (lf 116561118134336) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 136902151184553) (lf 66526963769369) (lf 136904768684216)) (node (node (lf 14832345237) (lf 136354877866086) (lf 14832345237) (lf 14832345237)) (lf 140200551866551) (lf 1144036915261587614) (lf 3244303)) (node (lf 6789194545579406164104) (lf 127008023109831) (lf 132506789404841) (lf 14630469639))) (node (node (node (lf 1679505) (lf 128654135607336) (lf 1679505) (lf 1679505)) (lf 4353710855362368127014) (lf 5839151171) (lf 132507192107241)) (node (node (lf 118208171532435) (lf 126457259802696) (lf 118208171532435) (lf 118208171532435)) (lf 855787295844155546) (lf 4501428942933745877018) (lf 16980353213)) (node (lf 725166411895472272) (lf 106115557171377) (lf 486445941139456068) (lf 3211649)) (node (lf 129205167055019) (lf 8560262142083443769540) (lf 9150634525732254580904) (lf 17046683655))) (node (node (node (lf 1433735) (lf 131953475846196) (lf 1433735) (lf 1433735)) (lf 31339772813337) (lf 4353854988144777773078) (lf 811059)) (node (node (lf 119307817394325) (lf 119861129461846) (lf 119307817394325) (lf 119307817394325)) (lf 106115557187741) (lf 53332555767885) (lf 8523817073)) (node (lf 125905692598437) (lf 46734412161093) (lf 131407143297191) (lf 1089632)) (node (lf 1433647) (lf 129206509461699) (lf 68727060930661) (lf 14228267092)))) (node (node (node (node (lf 303109) (lf 92369177608216) (lf 303109) (lf 303109)) (lf 132504104607919) (lf 5302214727) (lf 62129856929895)) (node (node (lf 29138736029715) (lf 116560715481146) (lf 29138736029715) (lf 29138736029715)) (lf 106115288719529) (lf 53332287348761) (lf 8523800631)) (node (node (lf 981871590655615122) (lf 16107044960) (lf 981871590655615122) (lf 981871590655615122)) (lf 69823216672799) (lf 69825498701855) (lf 3219847)) (node (lf 127005338427555) (lf 56630687883331) (lf 66527500738633) (lf 12214255623))) (node (node (node (lf 79790579942186610048679940) (lf 139648178307096) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1482805) (lf 114912858317001) (lf 131407411994799)) (node (node (lf 30238247673875) (lf 125357211287616) (lf 30238247673875) (lf 30238247673875)) (lf 9150449853405299277976) (lf 119311441764505) (lf 8389615675)) (node (node (lf 10805829783) (lf 136355146301546) (lf 10805829783) (lf 10805829783)) (lf 140200551833759) (lf 6913040483) (lf 3277083)) (node (lf 8560118009301034123400) (lf 1646665) (lf 136905372803301) (lf 15301640199))) (node (node (node (lf 1417373) (lf 139649252048936) (lf 1417373) (lf 1417373)) (lf 105015777091751) (lf 48933972254741) (lf 1085498367919587536)) (node (node (lf 7895918115861830975622) (lf 138551887888456) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 35738222026805) (lf 121510733373595) (lf 4686022498755334094910)) (node (lf 11208532131) (lf 869299194305118368) (lf 486445941139210276) (lf 1187973)) (node (lf 7315365933) (lf 8560262142083443769480) (lf 131407411765419) (lf 11274616849))) (node (node (node (lf 1695919) (lf 102266795671606) (lf 1695919) (lf 1695919)) (lf 66524816023607) (lf 122610110881991) (lf 2040037)) (node (node (lf 7969822186296669536392) (lf 128657222615126) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 139100906021045) (lf 121510733455565) (lf 8523751489)) (node (lf 8412526040113757855876) (lf 112713432342723) (lf 127558852591782) (lf 15436128358)) (node (lf 12819243183) (lf 1053955576194228418) (lf 132507057873125) (lf 14630920282))))) (node (node (node (node (node (lf 1335429) (lf 15435874321) (lf 1335429) (lf 1335429)) (lf 12819226791) (lf 13758980293) (lf 139104127639725)) (node (node (lf 1319057) (lf 119858981978166) (lf 1319057) (lf 1319057)) (lf 35737953542169) (lf 122060287959190) (lf 2072757)) (node (node (lf 50031738707987) (lf 14630518874) (lf 50031738707987) (lf 50031738707987)) (lf 139101174472885) (lf 139103053717709) (lf 8389533793)) (node (lf 56628540153895) (lf 125907840344261) (lf 57731273498697) (lf 16912449541))) (node (node (node (lf 1105927) (lf 109961363914776) (lf 1105927) (lf 1105927)) (lf 7084346957107568115856) (lf 14966989007) (lf 132507192090855)) (node (node (lf 83418980732527781374738436) (lf 126456320278586) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 136901614297241) (lf 66526963769429) (lf 8121147497)) (node (node (lf 10537361557) (lf 128658162139236) (lf 10537361557) (lf 10537361557)) (lf 106115691372719) (lf 122610245099679) (lf 3260681)) (node (lf 8486322024707362447494) (lf 127007083520195) (lf 66527500509225) (lf 12886007872))) (node (node (node (lf 7379382255801213173892) (lf 109962437656616) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 270245118056103956) (lf 1080978823360118928) (lf 9372026984762366017742)) (node (node (lf 47832447049751) (lf 138551351017536) (lf 47832447049751) (lf 47832447049751)) (lf 4501284809600976371738) (lf 136903762026649) (lf 8255266875)) (node (node (lf 14966579355) (lf 139654083887216) (lf 14966579355) (lf 14966579355)) (lf 1581121) (lf 6913024035) (lf 3211591)) (node (lf 102816082665643) (lf 119311039013063) (lf 136905372803273) (lf 15704580202))) (node (node (node (lf 385041) (lf 116560312827956) (lf 385041) (lf 385041)) (lf 104465954168982) (lf 414379549934518292) (lf 1085497268139327664)) (node (node (lf 3246879176145877778440) (lf 125358553464916) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 68723570860061) (lf 120960977551514) (lf 140203706269886)) (node (lf 55528894275619) (lf 13356277955) (lf 57731273252903) (lf 12483338298)) (node (lf 11879686309) (lf 12175328519692063703115) (lf 130857655943338) (lf 12215001142)))) (node (node (node (node (lf 1597575) (lf 16107315312) (lf 1597575) (lf 1597575)) (lf 1450033) (lf 14832771277) (lf 139104396091597)) (node (node (lf 1812127763) (lf 128655075131446) (lf 1812127763) (lf 1812127763)) (lf 66524279119897) (lf 1777753) (lf 1135043460841767092)) (node (node (lf 102814874558611) (lf 131956025983066) (lf 102814874558611) (lf 102814874558611)) (lf 9298010295745849426076) (lf 1135028616360984732) (lf 8121098305)) (node (lf 96218610196643) (lf 8412634141899923931268) (lf 62129454243881) (lf 1105937))) (node (node (node (lf 581639) (lf 10201333784) (lf 581639) (lf 581639)) (lf 3691421747) (lf 16040714443) (lf 140203907735783)) (node (node (lf 99516339658901) (lf 138550948364346) (lf 99516339658901) (lf 99516339658901)) (lf 101716973658265) (lf 66526426865689) (lf 16712016089)) (node (node (lf 12684894365) (lf 139653278580836) (lf 12684894365) (lf 12684894365)) (lf 140200686117023) (lf 140202699579551) (lf 3260685)) (node (lf 3837174991453258285064) (lf 118211393151171) (lf 128108608659625) (lf 14228185172))) (node (node (node (lf 630801) (lf 11275075624) (lf 630801) (lf 630801)) (lf 846777897163456660) (lf 5704933443) (lf 9372026984762097385646)) (node (node (lf 100615985504407) (lf 119860189937736) (lf 100615985504407) (lf 100615985504407)) (lf 105015911211163) (lf 1117012018828214424) (lf 563017030879117372)) (node (lf 1318945) (lf 106115691421857) (lf 59930430971941) (lf 3252619)) (node (lf 129205167038635) (lf 128107668906181) (lf 9150666052579048063176) (lf 16644104312))) (node (node (node (lf 1433745) (lf 125356405981236) (lf 1433745) (lf 1433745)) (lf 1515577) (lf 990910679573102740) (lf 974899)) (node (node (lf 101715631349911) (lf 136353669906516) (lf 101715631349911) (lf 101715631349911)) (lf 95509714830349899919622172) (lf 68725987057755) (lf 8523849841)) (node (lf 99517145063587) (lf 1613893) (lf 4353927053985891008550) (lf 14362386518)) (node (lf 15906218149) (lf 129206375243971) (lf 68726792478821) (lf 12886089792)))) (node (node (node (node (lf 873787397950718084) (lf 16912621692) (lf 873787397950718084) (lf 873787397950718084)) (lf 132503030849709) (lf 15906611405) (lf 9298226494919463764140)) (node (node (lf 10403111059) (lf 139650191573046) (lf 10403111059) (lf 10403111059)) (lf 106115288719541) (lf 48934106603545) (lf 8121147447)) (node (node (lf 120409073901723) (lf 15301640288) (lf 120409073901723) (lf 120409073901723)) (lf 69823350956091) (lf 69825498701911) (lf 3162371)) (node (lf 127005338443943) (lf 1630279) (lf 66528037642341) (lf 11275395112))) (node (node (node (lf 1630343) (lf 131951596797976) (lf 1630343) (lf 1630343)) (lf 3959873587) (lf 8781650092566125297862) (lf 140203907735727)) (node (node (lf 7822230220957683957892) (lf 117660629778496) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 136902151184537) (lf 66526426767385) (lf 8523849851)) (node (node (lf 14832607389) (lf 138553901154406) (lf 14832607389) (lf 14832607389)) (lf 140200551866543) (lf 6510338141) (lf 3326223)) (node (lf 8560118009301034123428) (lf 7896134315035445444742) (lf 136904835915977) (lf 14630838362))) (node (node (node (lf 1286277) (lf 131952670539816) (lf 1286277) (lf 1286277)) (lf 4353710855362368126998) (lf 5839151123) (lf 132507192107185)) (node (node (lf 118209782145171) (lf 128656283091016) (lf 118209782145171) (lf 118209782145171)) (lf 103366643761306) (lf 4501419935184131276826) (lf 139104060407996)) (node (lf 864779649745649808) (lf 106115557105825) (lf 486445941139456036) (lf 1089543)) (node (lf 129205167022243) (lf 7969930299079227113608) (lf 9150666052578913616040) (lf 17046757502))) (node (node (node (lf 1695879) (lf 136351522422836) (lf 1695879) (lf 1695879)) (lf 66524279136309) (lf 4353827965996922093590) (lf 679987)) (node (node (lf 6789122479188201341064) (lf 14362083414) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 139101174472891) (lf 68725987057749) (lf 8523817057)) (node (lf 8412490009117514285188) (lf 55530505183301) (lf 130857454854342) (lf 15301640197)) (node (lf 3288719399) (lf 129207314800843) (lf 62129722662989) (lf 14362001425)))) (node (node (node (node (lf 1122437) (lf 98966247473176) (lf 1122437) (lf 1122437)) (lf 106114751766697) (lf 6375989319) (lf 69826572574823)) (node (node (lf 46732801122323) (lf 117660227125306) (lf 46732801122323) (lf 46732801122323)) (lf 106115288719513) (lf 66526426882121) (lf 7986798679)) (node (node (lf 981886983952629915) (lf 16643981408) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115691405495) (lf 52232909938767) (lf 3227907)) (node (lf 127005875298467) (lf 56630687948871) (lf 66527500738601) (lf 12214919222))) (node (node (node (lf 79791760533807327459983364) (lf 98967321215016) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 31339638464533) (lf 132505178595533) (lf 140203773485263)) (node (node (lf 30238650343447) (lf 126456722931776) (lf 30238650343447) (lf 30238650343447)) (lf 1531963) (lf 136903762043081) (lf 8523833451)) (node (node (lf 12819112095) (lf 138554169589866) (lf 12819112095) (lf 12819112095)) (lf 7084410014100092207262) (lf 7181475939) (lf 3211559)) (node (lf 8560118009301034107016) (lf 3837319128084159971396) (lf 132506789388489) (lf 15301927012))) (node (node (node (lf 1679517) (lf 100067638165556) (lf 1679517) (lf 1679517)) (lf 105015777091735) (lf 414379549934633028) (lf 1085498367919587504)) (node (node (lf 7896026205551422750854) (lf 139651399532616) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 68723839311931) (lf 122610245001371) (lf 140203773386943)) (node (lf 11476967587) (lf 869299194305052832) (lf 15638241477) (lf 10201636888)) (node (lf 11879686315) (lf 8560262142083443753096) (lf 130857723322570) (lf 11275477032))) (node (node (node (lf 927837191354318982) (lf 105565330604086) (lf 927837191354318982) (lf 927837191354318982)) (lf 31339772715033) (lf 122610110881943) (lf 2040021)) (node (node (lf 7969822190145161576584) (lf 131955757547606) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 139100906021037) (lf 139103053766869) (lf 8523620417)) (node (lf 1368103) (lf 117111478853827) (lf 130857387475110) (lf 15704563818)) (node (lf 16040468655) (lf 5167996997) (lf 139104396091627) (lf 786449))))) (node (node (node (node (node (lf 1597573) (lf 15436226662) (lf 1597573) (lf 1597573)) (lf 16040452263) (lf 14832738507) (lf 139104396091621)) (node (node (lf 1450129) (lf 12214599734) (lf 1450129) (lf 1450129)) (lf 66524816023605) (lf 118761685827734) (lf 1876181)) (node (node (lf 10404368998033204142098) (lf 125358956118106) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 139101174472877) (lf 139103053717661) (lf 8389533761)) (node (lf 56628540137507) (lf 125908377215173) (lf 57731273498665) (lf 16912523388))) (node (node (node (lf 73735) (lf 116558433779736) (lf 73735) (lf 73735)) (lf 8855234388183685070992) (lf 16040730831) (lf 140203907735787)) (node (node (lf 99516071190675) (lf 128655343566906) (lf 99516071190675) (lf 99516071190675)) (lf 106115288703145) (lf 53332287332377) (lf 8121147481)) (node (node (lf 12684861595) (lf 131956697071716) (lf 12684861595) (lf 12684861595)) (lf 106115691372703) (lf 140202699612367) (lf 3178765)) (node (lf 8486322024707295297670) (lf 118211393167559) (lf 132506789404901) (lf 13422362631))) (node (node (node (lf 7379454313395251101828) (lf 116559507521576) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 103915996881045) (lf 1080978823225868432) (lf 9372026984762366017710)) (node (node (lf 87421443301523) (lf 139650862661696) (lf 87421443301523) (lf 87421443301523)) (lf 105016045559979) (lf 136903761928345) (lf 8255135803)) (node (node (lf 12819095703) (lf 138555109113976) (lf 12819095703) (lf 12819095703)) (lf 4362477601) (lf 7181459523) (lf 3342663)) (node (lf 129204361732267) (lf 128107668906183) (lf 136905372803241) (lf 16107044871))) (node (node (node (lf 647185) (lf 117659824472116) (lf 647185) (lf 647185)) (lf 101167352037526) (lf 14832804037) (lf 1007735)) (node (node (lf 88520954929301) (lf 126458065109076) (lf 88520954929301) (lf 88520954929301)) (lf 35738221977629) (lf 122060489179290) (lf 140203706269886)) (node (lf 55528894308389) (lf 13624713411) (lf 4353927054535982596166) (lf 12885991488)) (node (lf 12685025453) (lf 120410416455883) (lf 1941613) (lf 12482723857)))) (node (node (node (node (lf 1335443) (lf 16643981329) (lf 1335443) (lf 1335443)) (lf 91882494649641645491191824) (lf 15906513101) (lf 139104396091565)) (node (node (lf 3025491222364862709779) (lf 131953610063926) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 66524816023593) (lf 53332287348821) (lf 8523817079)) (node (node (lf 120409073885339) (lf 136354072559706) (lf 120409073885339) (lf 120409073885339)) (lf 9298023808193998979228) (lf 1826911) (lf 8120967233)) (node (lf 100616656707747) (lf 8412670170696942895236) (lf 66527500755017) (lf 10200743943))) (node (node (node (lf 1122439) (lf 125354526933016) (lf 1122439) (lf 1122439)) (lf 3959857203) (lf 14966972615) (lf 132507192058063)) (node (node (lf 117108525703317) (lf 139650460008506) (lf 117108525703317) (lf 117108525703317)) (lf 136901614280873) (lf 66526963769417) (lf 16712016057)) (node (node (lf 14832378013) (lf 128658296356966) (lf 14832378013) (lf 14832378013)) (lf 105015911309487) (lf 1004422578034032798) (lf 3326221)) (node (lf 3837174995301750308872) (lf 127007486173379) (lf 136905372803303) (lf 14362001415))) (node (node (node (lf 9887797121271134814212) (lf 125355600674856) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1499191) (lf 5704933395) (lf 9372022478413690945710)) (node (node (lf 118208171548823) (lf 13422559304) (lf 118208171548823) (lf 118208171548823)) (lf 104466222637226) (lf 1794139) (lf 16980484317)) (node (lf 106113677910169) (lf 106115691389105) (lf 57731139018789) (lf 3187075)) (node (lf 102816082649251) (lf 128106595131529) (lf 9150666052579048063144) (lf 16912449543))) (node (node (node (lf 1695889) (lf 126455917625396) (lf 1695889) (lf 1695889)) (lf 35737953558581) (lf 1761367) (lf 1007715)) (node (node (lf 119307817394327) (lf 138552693194836) (lf 119307817394327) (lf 119307817394327)) (lf 106115557187765) (lf 68725718605909) (lf 8523849825)) (node (lf 125905424130211) (lf 55530236715075) (lf 131407277777063) (lf 14630821978)) (node (lf 15906349229) (lf 129207314784459) (lf 59930565189709) (lf 13422362641)))) (node (node (node (node (lf 73733) (lf 17046683665) (lf 73733) (lf 73733)) (lf 106114751783081) (lf 8707854109071898132676) (lf 9298240007367613317292)) (node (node (lf 84672462880915) (lf 105565599039546) (lf 84672462880915) (lf 84672462880915)) (lf 101717107974297) (lf 53332287348809) (lf 8523800679)) (node (node (lf 120409073868947) (lf 15435874400) (lf 120409073868947) (lf 120409073868947)) (lf 69823350956087) (lf 53332690001951) (lf 3187075)) (node (lf 127005875314855) (lf 56630151028807) (lf 62129454227529) (lf 12080021511))) (node (node (node (lf 1122313) (lf 136349643374616) (lf 1122313) (lf 1122313)) (lf 3959840803) (lf 1712209) (lf 140203773485287)) (node (node (lf 7822230220957885309060) (lf 119859653066816) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 136901614182553) (lf 119311441764553) (lf 8389615723)) (node (node (lf 1302559) (lf 139653412798566) (lf 1302559) (lf 1302559)) (lf 140200551866527) (lf 6510338129) (lf 3227925)) (node (lf 8560081976655523119240) (lf 8486430125394151096454) (lf 136904835915945) (lf 786439))) (node (node (node (lf 1417349) (lf 136350717116456) (lf 1417349) (lf 1417349)) (lf 4353683833214512447510) (lf 1744981) (lf 132507192074417)) (node (node (lf 118209782210711) (lf 131954818023496) (lf 118209782210711) (lf 118209782210711)) (lf 104466155389082) (lf 122610379350219) (lf 2089087)) (node (lf 1335331) (lf 7121298999747529801888) (lf 468429893160960036) (lf 1106053)) (node (lf 837765199746654370) (lf 8560226109437932765320) (lf 1925227) (lf 10200743953))) (node (node (node (lf 1433759) (lf 138550545711156) (lf 1433759) (lf 1433759)) (lf 35737953558569) (lf 4353854988144777674774) (lf 549504032302579762)) (node (node (lf 7969714099905612644488) (lf 125358687682646) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103916399665325) (lf 53332555767837) (lf 8523817025)) (node (lf 8412526037914533249156) (lf 55531042054213) (lf 130857454854310) (lf 15301910628)) (node (lf 11879702699) (lf 129207314768067) (lf 62129722662957) (lf 14362484822)))) (node (node (node (node (lf 1220741) (lf 100065759117336) (lf 1220741) (lf 1220741)) (lf 132503030833321) (lf 7449862223) (lf 69826438324327)) (node (node (lf 46732801155093) (lf 119859250413626) (lf 46732801155093) (lf 46732801155093)) (lf 136902151184567) (lf 48934106505241) (lf 7986798647)) (node (node (lf 1286173) (lf 16912449632) (lf 1286173) (lf 1286173)) (lf 106115691405487) (lf 69825364451415) (lf 3350935)) (node (lf 127005875364007) (lf 98530627489893313900199942) (lf 57731139051561) (lf 12482723847))) (node (node (node (lf 79791760605864921497911300) (lf 100066832859176) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 270246767524986916) (lf 132505178595529) (lf 140203773485231)) (node (node (lf 47832447000599) (lf 128655746220096) (lf 47832447000599) (lf 47832447000599)) (lf 33539064487963) (lf 119311441666201) (lf 8523833435)) (node (node (lf 14966595743) (lf 139653681234026) (lf 14966595743) (lf 14966595743)) (lf 9371810785588751483038) (lf 6778806339) (lf 3260721)) (node (lf 58827026554915) (lf 3837319124235667931144) (lf 132506789388457) (lf 15435874311))) (node (node (node (lf 1679533) (lf 102266661453876) (lf 1679533) (lf 1679533)) (lf 101717107859607) (lf 414379549934632980) (lf 8892402629997261095088)) (node (node (lf 1253401) (lf 117661971955796) (lf 1253401) (lf 1253401)) (lf 33539064504349) (lf 122060556427466) (lf 17114710238)) (node (lf 11476983971) (lf 869299194036617376) (lf 128108474179749) (lf 11275378728)) (node (lf 11611234469) (lf 1663051) (lf 130857723322538) (lf 12080021521))) (node (node (node (lf 139273) (lf 109963377180726) (lf 139273) (lf 139273)) (lf 66524279136297) (lf 119311441649815) (lf 2039989)) (node (node (lf 7969822190145161560200) (lf 136353804124246) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 139100906021021) (lf 121510733455517) (lf 8389599345)) (node (lf 30239321546787) (lf 125907840311491) (lf 1908841) (lf 16107217008)) (node (lf 11745452199) (lf 6241755205) (lf 132507057873101) (lf 1187936))))))
set_option maxRecDepth 524288 in
private def p2461013 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd724c7c503131d286e21684210cc51b9e19586350dcd2866319843f0cc5285e19486e2942b0ea42ba4a138976121a508c5b10aed283e1118358941b06340dc4a0b8c5e15d2504c17d04a5281e18b8252940b189c36f4a038732159a4e9c2a713b91cd615389d28e3f01a438f873485870b841614a0188a2144426949ff822e0b5a4fec60900c127ee306866493cb18344f249f9865227524fbc61d13eb14ec2b349f38a7615aa4f8c31d04c927be0cb857693db14ac4f5c6410dbd27a61d5857493cf081403e49e58c1e01824f1c61f0ad9278611a825293bf0bd416849dd84460d7a17dc2fb05a1276e29083f509cd276631686e093af065c1334975864625d24eac29504c9274e111836093a30fdc27349cf8566088c0dd49cd8c5a1b7a4e5c30700c12726291848a938f19b412149c5875626fa20fc39d08e2107c2b349c3875615ea28ec69d08a214741ce84709383112c23049bf896e121a4dec5ab0af526ee316866293730c141b049b78532099a4dac3ab0b6a15ea4d9c22f05c208fa4d8c22d04e2090a4d7c3770aad26b629d855493571b0c4d4c44b0ced0b1e21882c6933f190c218807c8cdf18942f242c7841201f2062c2c712321af449080c50dbe0b1c48c86c3120a1af449087b90ffe267c19a80c50dc1199e2c0866f0cce26760c28568818b0b1c48c86b7123e1af449080c50dba1ee43ff86c3120a267c10182cf05ea22e431a899c818b031416389190d7a248436189050ffe1ee44d4896b085a137a4d4c2c712321af4371892092d70cdc19a807c818b0b1c48c86b7123e1b0c48285010ffe1dcc281806105fa1ee406282cf05a2071408a896a818b0b1c48c86c3120a1ffc35e89210f720c8c19b8335117201f44cf80c4933718cc36f40c58d7a248436f863312361adc4cd891e818703140618988934f117c4d2c82d013e21aa4c4c187031225a64b4800092d725ac03e42c7858e26a44904987866e14b437442c7934a247c163898703a607540e687ff0f721dcc35f8989120a0fdc1fa83ef002a01f403081170a06269a4d4c987058e176c0e987ff0f7226a419b807d08561b7a4d4c987058e176c37049a5858e261c0e981d5039a1ffc3dc87730d6a1ae4490890507ee0fd41f7801500fa01844d28117066e04d416849a785a2052c27149a5858e261c0e981d50ffe1ee43b986b50d72248448283f7133e00544d1c11709c5268619082d09323059c426498d817e0952398c18504a5176605f8472858f261c0e981cd0ffe1ee43b98991058e248435a86bf123e241408a810f00fa181403085dd0a0210cc26f42c79322261c0e981cd0ffe1ee43b982c7123e1ae44828115021e267c398806109be10542ee42c7930e264416686e1131a261c16385d90da926364c38991059a1ffc3dc89a1131a1cc24d0c7ff0ee604a430285dc93230b1c3ff87b91322139c48286bf12420b4419b87310dbd2646163898703a607344c889050d7e1ae4490891f132617742fe891b13420c8c4cd88b893430b1c16849938dba0b424c8c7ff0f721dcc272899f12421ad448f89910a060182163c98703a61ffc3dc82cb13262484163891f0d722414273899f8a52149c03e42c7932624844c382c705ea22e44cc899d9236266e33c870d1239266631386e0932f124422e497d800205a44be4993930e0b2c0e687ff0ee61ad435f891f120a0bfc03089918a0213924c7c50100c1261e4c382d50f721ffc4c7892113261cc42f285df130e1dcc4c8891f0d7224141fa807d132b0cd416b4993931e24844c3833705ad264617f8604931f261c3ff87730d6a247c4c782d513131ad448f82ff1311263e2f1860505fe0b524c3c7ff0f721dcc4c78127130e04544c5873112421ad44c4891f0c0a178a4c5c5df0bca07bc2048060930f263c09387ff0ee624144c586b9130d263e3ff87731322045c0868905059e1ae44c7891f0c0a177a4c8c7ff0f721dcc4c98115021e0b3c4c785df0bca18141fa891f00fa1ad44c849939326247448286bf0d72248448f82cf131e0c8c2ef88b90bfa1c3448d49938ee61ee43ff82cf0286263c2ef85e50812264c00a8995021e0fd4030807d03da08140b04995920a1ae433c891e93271ffc3dc83f707e6241403e86bf13230cd4490498f82861ffc3dc8773041201f431e842d1242178c35a86bf123e241408786049317241435c891f0d7e24842f187ff0ee60b2409382fd00c20fa44c5898d828a1b8a4c5c9050d7e24843ff87b900fa18fc2ef49898ffe1dcc35a86bf123e241417e83ef00c11cc631f863d00f91ca6398871b809e1c6c39449878c0a247a4c2c61b0ad11c5638a800093070fdc2f14981813a02844bfc00112fb013c38a874f0e4d25ee0f182ce8c0b1814301806092f30fd44bbc52709bd25d617782d092e70eac241497186ee233a4b7c6ed0de6247c33c891c92db1a742b3496b8d7a1b0c49089050a4e1b7c21684e7059a1b8a4b4c0690e321d4439849678e6201a24b2c2350ced258e1b385dc92c30e542b5495f81a2121a4aec28710f9256e4ad88f5095e232a4adc499093a233a4acc95710fa0a1c42e495784ea09ec430495592aa24a44998581128125564aa89230b12249a4aac5830b2a24c24a9c8f7093224524a7c94f12a2237c24c88e292a3129424988f4929f23b447f848f1239253608c800300c1) (ReplayFast.packedGroup 6 0x27f259bcb37044623ac5ac88ed0e16238a5acc5cb1697131c3594b378ed60d6417a88ef11c62cdc2e58b4a96af024c09280b496ab05740bc4b53808203d25a8c15f059d2d3e02084c701f927f611689fd03792d3601b80e4969701040de81bb0cfe2d2a59dc76b167619fc4138041037a06ec5a5c15b02f207ac0ef82ce830f1a7c0c385450ad12d2659982d0968f07541674b418746121a59bc70111d927f60b1823e92d72cdc476896b13fa23c259fc36d0aad25ae59b88ed11be1eb43f986e10dc614ac471896b0e1618d44754b37967a237a599c1390246054a598c29b0fe6098c0cb88e7166623b45a48b310afe19ec35988e50b0a160446488eb098e088c5a04b3196920a6c4f88b3311da1fcc5a3867b166223ac2e382230d660d640778b3e96630a6c4f8826302fa065c47387f30f5a064c59b8b3111e12d2614d89f102762d1e14d89f10fe61eb41318193166e23c41af835b044623ac17a8b458dda23ba5a1c67b11c92d061af8359167f04b40a94b319662239259ec5cb097a1aca59dc48d093e232459cc5cb0d652cce14d8263032627c43d687f3166623c459bc6e10dc610cc0a4807c966b11444704b33853627f637986eb11d623bc11182f506b1262e05c82688c270b5c16781271315182e30589fc8c23184402f8612966314ec34b861d0ad12cbe0cb8262965b1a4c34a8882965724dc34c88f8965306741354b27817e127c23a4b25876a108c218865e9647080c0ec4b218a0e1414030430b80ba017c1854b1f891e2a1a58ec327019a099258dc69f0a8619da58cc40f08850146313863500a201f258bc53b14892c562a1856896270c4c12949e78066279a588c635161f0cd43704b0d84322c2e31a86629613128c583c44b15152c161388aa096070cec3714b01845e08b443d4aff900e15fc2e38aad0fb925ae03e896b15f52bf619d8afb8a5a1b8a57cc7cd00f92bde2c2855295eb051c2454af388a219da578c53b0a7a24ba52fc6a114bd2bbe0b3855495db0d9c1fd4aeb873214445734a4d845e08fa399c26d0e6629343f24ae9866609aa573c69d08e12b96116898c95c70db42a944398872128c1bb83bc9363059c4d84aab8a76161c5554ae1896e25ca3f6c70f0fd92b7e380881495bb18dc36f4adb8a762b662f98a4495af0ac41ab4ad5812a0b42569c1910aed2b461cc8acf88720ef24dcc53d0aa91fde12a80c304a51cce13687f713721f82034c73300d12b3618886da95270224043857f15252b2e2288472959311442888472958f1aec562c2e10d992b0e40486270cc12b060af81d8957f179c3664abd8d6e1b3255dc16703592ae632685dc949b021c0428a4c956f186c2a18566956b08b411f4ab3872a2a12558c6190dc12abe0688a12955b059c4d64aab82ce155a554c5af0cc52a9e04f8242954b12ac1bb8464954708b433b4aa182ce08fa54fc3770ab52a760b3855a953714ec33b4a99895a1aaa4dcc087010a09b413d89b90fd92a5e385880c94ab1a7452a4a958d3a112452a4a938cc619943168607100e160c4014a9182ce090a2ecc6a10bb129762478a5c951f125452e4a8d8112021c31385fd0cc12a2e1bb845c951317b42aa4a8788921172542c6190acd2a0e29e85e90aa92a0630c86de94ff0a8c1334a7d86da118253dc44908bd29e6224867694ef06742be4a75833a15ea539c4e908bd29c61fd84e694df0fec2724a6d8c3e159a535c44909ea117a534c37708c1299e30f8568852b0a541b0437586ea154a531c5ed0d9925fe226844f12fd297e36289648ea314f42f485950aa51cf6000873d0e331d4438c47298e5201a2529c0bf04ad1fde0438085050e09d452987ec8e2f1a44355405180a21c5c3fb87ec94a31a442c186aa9377022404389ba8fef19e4408870f0ffd1fa6275845c8e2f014434187f30d02200c34287e10cf2204424688090112021c037806d14be1b4417a87e914a21c5c40c868f0d560a2c3ee86f3101a199433085b30c9d1c9e393804e8e2f1b1429e87170fee1b8238bca6306521c5c13a87e494c7021c042835f04da1aac34888070c5a203438587fe94a30224043857f0b2a294252fc0510d02200c33c8811010e021452f8a6306c129960b389ae94c709b424687171032298637a87fe8e2f022404383290fca1a54355857f0b06165438b47f786460ca436f87e90fca08bc34a89ab0cee1fec22485230fed297e043808506b901463ff881500a2296633d870110211ab61948053832e28da028c7ff102a0224043805300a2185452c88110d5a1994382880c94bb112452dc09f08bd296640a87010ffd295e2cd8a448e2f20344dd88068e2b1c5c38a4a55873211c2529ca4d0fc92946332880c949f16544064a4d86520d7a525c28b0d55292604f8240948f17b4522c3770aa5290e3368a41813e059c14482428e9f17b42a947498e9e1d2251fc367080a0e4251ec53b0a7a24cc312893a9477065c0dd49cb8612272a51cc631033615da51bc29b04c528d636f86e3065a0b1a505c3b3141528ce1d88a330aea122c318862f01ae01f2519c013076215d42bd8631034128c64678a2f897a23d2516c411072128ae31886629453014402980890c2a1992513c8dd0b3e24b2512ca2311a6167c4284a238b0a161c4224a2189ce137c24580950a06046250fc485078a122a50ec13b028e)) (q (ReplayFast.packedGroup 6 0x109421783da976f07543094bb5976a20fc149881e976b0a0413f881a976722342f688889763051408d4baf925a167442d4bad827e02125d5c203040e05825d4c19b0af92e9e5a685dc974b01ec21585e503c6075a5d1c5b10ae92e8635d86b7114d2e7e217842b06d52e7601a8031090d2e6e21783b897331ae435b890a94cf150c34b8a6697272e4c5cbc93f0bda24b25cac14502312e4e49f8b8f12591d3e578874e97231dec3a68b8f8a7a154a5c2cb85127217b44934b8d80ee14ca5c5c07500e214ca5c4c6bb0d6a22ba5c3c14901b529ae1be83d493c729ac4f145a382920372041c5990b4624a2023c083008d2e162f585f312492e0e44487cd10b929ae53588f5094220b25c0c0d504c92dfe35c86bb113d2d660ee85de94d712642598828945b1e5424c87a493c7247447f849b106d277e4358867093221d23eac05d02311f4601a80330af91f360b389b28f932224152882e8f8b08bc3e0c28315411ef61fb836a83c717740f185e48f731a7c13bc235062609dc39847b5893617623d8c48f14d51eb62488a948f531a5c4f140158efe00523d2c76d0f611e863b587ac8f3b1d9c3d247998ec61e723c3c7870f791e563b987b88f231e0c3da478d8f161ea23bdc77d0f411da63b487988edf1d843ca475f8eba1e423acc77b0f191d363bb874c8e971d7c3a547438eca1d0a39fc76f0e7d1d5618e89de80fb1d6c03e47378eb21cda017c01d005d00963aa80248eaf00845164047803a011a021c01d0085011600e8044807b01fc01e403b80fe00ea01fc07f007d00f6013803c8077009c01d403f804e00fa03ec75700f90036006807c8017002c03e4009801201f200ac7c900291ec63d880148f5b1eb400a47a58f4a00523cec79d00291ef63e880148f731ee400a47b58f9a00523d4c7d500291e863e280148f331ea400a47958f3200523c8c79100291e363e080148e9b1ef400a474b8f2a00523a1c7a100291cfe3da80148e6f1e3400a407380e60052038c071002900d601a8014806700cc00a402f805e0052012c025002901d603a8014806300c400a404f8e86013a38ec74b0e391cbe3a5873e8e4b1d2c39240018e9a0002396c74d0e6d1c8e3a68722809f1cbc027472b8e56013a38ec72d009d000638e80008fef1a7c3fb4b558a7a26aa58bc585162d28ce0068a32883f1a7420f40c38052030a4c4c02b13112c9601a8b2495b7162c56d4a99851a2a6251ac03514692c9e3508b269453021c51449e38a86278a5a7c2b716b12c6615b8b4e955b0a7458e499f8b0e2ab2107c035133d0296040820e80330064052418b8056062a1cfc02d073d00f600b803c8077005c01d403f802e00fa051c019014528b60ef8b5492df022458c4023804628b21dcc03507710ed601a83b4876f00d41db438f80460e3a023c02f008d111e044844688870224221444581121112059c01f016502d600f80b4844f021c1134225810e0892115c0870455054e37c896e808700bc0214045805e0112042c08502a50b1e01a82c681b300c406c40db8062036a0d2c0330349068601981a081bb00c406e438b80460e2a05bc01f016d08a6043822882f700840bd4155810a05520d3c033034d068e01981a28723008c1c8438d80460e321c9c023072505e6010817882eb00840ba4177804205da599c08516652d5e00f8b5695db10145764a3f804628fa5bec4a10bb12dee09a850d16f3017c1874b77808203f25aec3b30af90146028832311e2238c37a86ef16b92dd60a8836096e710cc212866296d71974213866496d323c447586f30dda2d76476867911dd2cc61fa86390bb927f62ec882680a301444fe822311d62d7459888ec96bb165437f8b6b11c92cc65ae89fd93fa2cc447249fd93fa01445b488ed0b2a23ac4ec8b6f96be23c25b4c9fd00a21eb43f982b316d22dbc33c835f11de2dcc2e049fd91ce2cc44fe4b6b8d0223ba598c67b11da1fcc4718b310e020bd447749fd96d6232402888e50b0623b41598b3d13f92dae028858f0b0a2daa5b9c6430c8201f409f86e296e3010407f4b6f919215fc3f9867b11ca15d42cb88eb04461974331842316312da61598b3d16d127f65ac89fd11bd2db6091835a96d72d0c4764b6991be19ec5ac89fc96cf04e41684b65828a0b425b1c45111bd2d362ff860100c1014602888e2969309b4355405180a223b43f9870b0e0223ac477822305ea2cc61ac82b116912a16228847093ef13b447040518cf223bc02885c191e21bbc471440f8cba103c33140518b820acc3d686e10dc61acc2198b4d11d6088c028896b827e0d7a2e0cb3111022d8c46f86a112d623242e085b70b8e239447388eb07322a144fb88f0950b0e6429d86a1150a1b825b1c2b312d61eb43f9876b0cf62d3447585c704461acc1ac835f098219fc1788b33008a0b5c5aa81bc96c31c144774b5f8dea238a4b5cb31110225ac13682b311da0ac45af88268e331c640004b4996920d725afc69511c612cc3554b3783a60b3a4b5cb3111022cdc344886512d61a84237867b11da253c59dc2750d552cde598888112d61a8459b882716762d7447684a105021aaa5aec22316b723ac5a6c67911de1c144714b3b966222044b58b37104e1a841ac82ef10ca09cc4fe88ed09421aaa4fecb311102209c1ac82ef10ca09cc1af814d05b202fc2e58b3b169a) (ReplayFast.packedGroup 6 0x7600e878b000e001400180590f221d8e37a877280b3000c002800700b21cfe33c878680b3007402ac78b0dde1dca00ec763000e0014001801d00aa01643b5832306560cb403e852b0a4e1cfc3b684510d42000c00280070f0e1d9435d8235174a1df43da87830cf62f3c3bb47b58ee6000c002800719b91dae00e86e08ec311445be40598ec6007402a8cc50eda1a84003800500061a1434086830dc21dbc3bb876b06460cac196822d19ca1d9403e8527174a1cfc3be86c7179d015636f801d8ec6015402c801d0ec2001c00280030f6a1e443b9868519bb1c043c34afb865a2bea00ec007000a000c02a832d003a2bec3d2401f822a007c273401d8ec6015402c801c8ebb09d434a86aa8bb714a426f401f8bb60b5a00ec46f000e001400187b50f2209d434a832d003e0074677875d029e1b8c0a48a2d01ea0ac43a58cf30f0e1a0466e877699e71c043b94cef800e001400187b50f220cb4371850f16f91ed61968007000a000c371850f0a5a052409f87730eda33bc3da875e99e316645414cef803e007415a80f499db027c644405980aa016425dc32d0dc501660038005000614a429684ba80ab1d8c02a863504060cac321863f0efa33b4678805919dd33c6003800500061adc3628787129a1d0a677c763000e00140018b1b0eb133b60038003000a1b8c67287a10cfa1a0c676879099cb001c0028003089611246724ced800e001400180150dfe1e1a4a6c3230eb70bd41674059800e0014001823500b20c8c3a144bb8e7e11443b6405580fa10cc02a86e280b3001c0028003046a08b43a1876100af0bbc167405580fa18f402c80570c82001c002877d00061d64216843108661d8c3ad805506461d944a682350d8a2c6c3ad8007000a000c273873f08a2112c3d287a11916122c25d80d899d707f41134ce9897e1212673c2b1175933963d285230e7d338e321807c99c3064c192826899bf074c2ef4cdd8b3a1aaa66dc59d137133663128c2e99af090c2a8846499ab0ca44ec49b982ce26e2010c01d0042088c0de4cd38c6a18cc03e4cd188a2297a667c7110029333634f8252999714fc2a0871499930b641204cc7830a1a7c2b44cc58dc214b4295832b00f9330e376801499830e64653c543194d32fe2248cbd892a176265dc0ff01f604ec0aa4cb98bfa177262cc3d918b20f7265bc3230dc532d62c28cb38a7625b61cc896c99631c1400a4caf8be60052656c48f08921762655c42b09c932a613c898d8d422632653c61b12d9329602e805b0c29328e34e83991943164c2b54c9f889212542a24c9d86ca0ee264dc2d103c20b5a64cc599171d325e19982ce992b031436388a099271aec648c0c51141323e3ff800b00121e52646c4e309ce04d4203806092fb05944be4c8b946a120a644c2e10481321e29586410dd132160a080d8990701041ec49858a862612640c00b001a00c263fc6250aed31f60b38377188d31ee0b38bf498f308841ae4c778896134a63ac2210cc131ce2ca884e98e3027c0714c6f8cf61eea636c1e7044d2fce14e8bf298d70a145244c6987860d941c64a8382ce2a0a633c679128507d6013802b15761eea0d7c07f02ce2002052c1af035a07d40524c39845e0b7c61c4a9d86f217d454e4c6585160a0c4614545813e11820c0c545030215a2631c367080a0e32630c3990779317e391872a98bb112c22e4c5b851229224b9c4bd12e53166211844498a7314c26f4c5789ee028453d4c55927614f44944c53828a13920ccc19904c531462d589e8989f04fc2994bd1846a2f42626c40308851f863f08009001a002c3b74c4b8932240a4fbc4f513ed312633e88e2988f14ec2c38556988b1a1c48a4c4380161d2a620c00b0f2130fe2f989ac987b08843324c3b8c3e24ca5a1c67d1685023622a808d08e530e60508244986f13045f24c35889e027422f4c338f9a2452618c67b105d30be2d889e8985b150429f87189857187c48c4c298b7a1972613c44d089e1c62612c15f03ad308e15a84c10d662ab40688485090e099413385210ae20c9400581a2984311244814c1f952224b260ec0d1182d306e28a8c0e983302040ce848b0a42302260bc4bf0756121a040c19d0766302203fc07f010206ba60ac3770b3e117433889ae9827128c5454c11856a0a7c40f4547889a151c33b4c0f889211ca606c0a10481302e09f835c981300340048032980f25040b38083150530162158aec98071a0448a4c018c4a15d25ffc8b90f72221a5fec4f709e61c6a5fdc679121d2fe6275844b14b52fde226844f0e292fd62cf89ae97e7034407c4a5b894e296a5f8c68312212fbe33e894697db20143df872897d710bc556853097d316944684be789762f96068848497c7060c0c0896897c3181c32d4bdf853a2f76068826497b70a7c45c4bd9830a299a5ebc44908e12f565ea88e30922233a5eac48f092e23225e9c54314bd2f4618c825487030e041b54bcf8a7a19da5e6c91511ee144448347fb8ff60034004800b0e7d2f2e33c894a979319e44884bc789e60de422e4bc591c6238428888de9087210c14782871079210e421828b10c12f0e5e1827f051621725e1c83d04ea20fa3e2c2db0f892f0636086bf113d2efe5df8bc1120a147c47a4bc18a2614544794bbf9242240c2888912977b2474276890e977714ac296800c9773))) (q (q (ReplayFast.packedGroup 6 0x26ee21786de902b1a4c35089b90d3a11bc51489470d021a0c342892911da21d44dd88d914b20b6453088571032205414d88c305b622ac19982d104d6050456a80da94c31a04494868311da236434288750cd231ea4ddc6930d0a21d434089291376298414e88c3151a0ccc3e288aa951b1a4c340868510ea1a7449989290dc234343168c071275298634288750d0623b43408929148620da4ddc06b0d261a744998857103216e42bd8577041e0cec4dd4a5984da1a4c237866d06ee2a8464f8815106d293e0358009001a002c3e84a298d261a844dc867b0cfa19e414c82a3054a24ac477887713cf21644f0ca43107126ee03586e30dc2083c2b9814904d526e644986791121206642b81971265205615282a110921a4c42b481180d6279a406c00b15d52026477894b18362402401c31913c101be1378ab480d701ac401868100dd1ffe199826280df01bc40a44f980220462043c4bf07b901be3ff806b14b2200a036c09f04e60902035c4f9010e298440c806d00d601bc404880d0fc234fc5548aff1451203633f8086901319e404344f9810e2b0c27c480789322b223f9c0d113f11fb60ea85de810f20445308819010e15fc2ca8a4f1019021e40887ff010e2b7a3eec19701a2099a043c8110ffe021c54b4733831e098a156c00f0169022615684c301622dc2043ca6110320224043806d00d601bc54688090e66201c4dd862d0b6619843ee85e70d0a26e43f047338ffe1ccc25287f28e67298440c87ff0e2e1ccc3f6480d94522032561ca61103217cc561880c9a8b189c6a1c3230dc128a653088190a92022404386630c4e28a26a0c22d04ad34fe40687ff0e161c1427c88108fe71a0c3f94d3d865228da508c62d1421298669e8a61102134f627c86ef0ffd34ee06d8cf29a7314ec2b44d3782f60582681c2851a05306e2478c1a9a6b17dc3934d338d3614ec2c3899c9a6306f40dd8d2f82b605e2696c369076d13e633c881486e713e41b9845c95530224043862d155134ae0af82d69a530fdc26f4d2783ae1792692c11705a9348e2f38b169a4317cc2a94cd38b2e334a68fc11709c92b0e04480870bce17b45614d1d8d22346e2c786aa9a330e546004d1781fe03f404880dc9a2b0f6c64e83dc9a27088c32e4d1186121812679c26719e6099217cc1d50bc50bde17b82f900c133d6265804307ad30461558c11151e21725d8c1271761127e24f8a5499a717a45224cc5882a04d40304cc189521aaa655c5b30bf306542bb43758bf20dd2646c32d0dc21b8c2968883110e1a74445862d0e0a223a640c9ed18322bec3f24c198c86302619586e08fcb1f940058009001a1e625dbc2230cc92e9e5ce88c50dee252a5cec6eb0e06231a589c8c5115a2c4c4494b8b8aee15d41d2819d00692d3665584e28fb31f64005800d00121d7a549c22d0d422a6a527ca93149d000e0018c8c9643000c640408180060202575c003181127960018c189397000c5db4073800601ca4cac0031715263e0018ba680e3000c0384031800600c203ac00300e900ce001803292fb000c5ce4035800600d23e8c0030fa11ed60018b208c17000c30546138006184a3c5c00316991e0e00189e48eff000c4e547738006263a030c00300c1181600186048edb1144575458b8b1633023b3c40507f108c6093811883bf077c0eb407d825e021202cc37906e225f2010c003006600c4116822f0f322ba43a1401d82ca08c412140078652001614d8268800700843b68059003a001c002800300fa1dcc3b3879119ea1c3c3bf8cd50f3901f600e899508de001c00280030ee61d9c3c88cf50e1e01f43bf879d053a0a6c50b8329170e1b841358635034501f6003800500061c3c37a807c8ecf19e4010407d8f3a01f43c54021800e0014001878700421d9c384877280ab027c339402180060014003878700aa1dcc00e83290006001400387870e021c143c1877f053e008413187b504c9265600e8007000a000c3d287731a261dfc4ca87870e021c2437787830f3a1e2c14f83291a22334c37049958ee633144ca8766998b000c00380050f4a344c3bf8773003a19e43c886f50f16285c2968cd31989344e3b9801d000e0014001870b0e221be43c1879d0f160a7c03e4d11803a0c9c06b82649a1f171c3594cdf8c76337a686c6370dc1342e0a080da8ce7167c3394d09876e122a683c0d704d51ed637086e302921ed23bec77d034501f600e8329142e01f40a4826480fb00741948a1704c61b84103807c8efb081c3be4a9188a2341a339c167152219cc4d74d078a3e11ca682c4f5163d340e27a87650cea296a672c3330dc11ed600287b519c901f6219807c98371a6460d4d01889211d267fc4df0866177267ec63d0a4e1ba267dc573091533e62be8261091533de14e80d113e133d6385877299e708140d14cef895631c2672c2070345338e0d1826a99bb0ca43704c0d889613bc22f408f813a023a5bec5b30aed007600e8003000e00143b9876716fa1e0c33c87090f0d2df600e87670e1e1dca4d8c6c30ced2656387876c8f6b1904671477d83fe177a3bbc1d30bc91db633c87828ed7074c4ca42e785ce30323b2c2e914911d8e28a8cac8e83171435940218b8e008218dc09f136109560d08576817b1a6c18d80bd04a9153e23082430a9e1aaa176c2ed0e3a1d0202cc7630f15) (ReplayFast.packedGroup 6 0x127c6afc17d1a71357619c8c969a7f356c69f86e10c7e35226a8c32d066e231416d88ac8ccf19e433d892b0cfa23bc33f88770cce24046ad8d5d0c7e1b841958d509abb19e46a48d2d065a35426adc52b1a9f18f436f4d498cf21b8c4f3852d1a59325e31f86e08ccf160429d86670dc61b7c1888619041218f4696832d066e23144568ae510721ee442c8b4f1406236a333c48f089208b429d850f1916236c573839d073619dc64b85d9062220e43708b4f0c32199c42c4c97845a204c3e787850fee2b641388d4f10b1322e2478a94935719ec33c892b126a250c48f853b0cfe21dc33e88ef0cd21a8c49e85e919161b84371850f0866192410182071356240424f8449091e26e457383991763236c65f8839169e267c42c49ab8dc6148c48889ab045a08bc44988ad04d6325c16b80d51761322e33d86791256250c49e8935123e19fc43b867d11de19a43518d53137208b46a48901191635426acc2090c91355e2958d55874e120a645c06b065a0cac696852b0dbe28d4645842d0916130455a84e716aa24426a4c22d062214ec2248d49118a0c8c45686c50ced35266a48ae584de2b926a9c3291aa31c444624d4f969e20e26a4c83919e2301c42c8b4f11b534b6035800b001a00243c3449f80d6143c33e867911de240422489350cf6098c13582a30d621abc152804310722e1c24f801111b629661dc881587b20f6c20583908cd319e440a87c10cd2240449a869f11260ca469f88c5123e28c629586790dbe18cc38889428cd320543e0866d0cfa19ec33f8d2d14b214ac334869f0dbe18f43198431170a120c26084bd146235246a6c70511d535265c28d49162e352e38289269a9321fc431882506521d944584a318cfa19ec4718915162e28c25edc707116519a633488bd0cfa239c33f886f1a5a2964295866d0dbe10c43b28483098220c2334c06b0cf6248c33e88e71a5a2964295866919161b7c25e863311a601644984a599a5a20545ed8a59117a0cb419589ba94b320546968bdb14b1351e0a382c697b734fc336867d0cfe1a7c42e888117b61f94195887d0e12221a5edc32d028e14b443e848509822f6a69fc06b06760ce4408800b001a00244be8b210d62099a696c8150f8223e434f88830652342e45a870911e9205640a8c8d8dc610cc37049e78a561b8a40ac81513ce3232676c4eb14b5338602081bc99a701040dd4cab840e20325edc765103d279e34f867d0cf619fc37086e313ce23dc44188df10ce32ac103880d02922f6c132480d80d62032655c67f13ce219c33e88df0d3e220c33d88f704c62f6e15182a51092290c41449e78dc61b8434f867d0cf619e433f8c99040e2f6c49588ef10ee224c13182a3054a279a5edc6e1040e18d434f867d0cf619fc5ed892711d621cc447826305460a9442a8c9f948620d264cc06b0a5a2eec00580090fca00cc018826a97b71b8434f82070e0a221c131870717b5323640a867911f224d437086e3122e14b44dd863515531c1449848158dc21a8434e888b0cfa239c33f886f1552205433686e3191a24c431a89bb02920994152829f10621d9445e4c8d8d3a2054644c705122d32162f9899e987f17a464c474f8bae1d3a56cc27315c929b62c08c3e8c8f1a5c53646458c8a01ec32340598b2e2b6200dc01b00b130961178c8897c700ac5f14bed845e33b23bcc77917d9281e34d8a0695cb1a845724765850a1d9254ec59915392e962198ba494db150c5364c078a7a334a57fc63119552a4634c8a9095d718dc2be4adf8536338256ac1ff18492b0e2148d2c83bf05740ef4ab5812a3212554c7c1155210cc3714aa98dc21f0640a869d0d421f044458329152f22f452cc709122d27861ec842307b926ee035800b001200343ac47c1902a1a844dd87c10c82190c31687e5111e3234383887c8f8319fc35089bb10ba19ec444881513c21f04514c14b0dbd1f063368a4f10220cac2bb887d0b6e0ba43e0883e93c31a8440a8a8d111e1a8438288869377205419d832906720ccc5148a5913c2293c546867f13761c1c4394a5980d60ce419d864114b2002440886af1642099a4ddc67b149e2a3454b89bb0e0e249a54bc67d1686211c44d82830f992a3636f85af085e15d24ddca8d137619a42bf85af0b6a215456c8844951b0ba433687c093c3206432089e1137726ec2ba49e18c8219ec45d867d1166205433585b50dbe22c42938377092222e44fb845c903301ac0058009001a1e7240ac69d0d421a4c4dc8815103219ec33c867f125624d443b89e106522a3446249e180d619e433f88770cfa23bc33d892b04ca098c597819f033a2164370864115d603344f04a8d8cda0cec19988ad05b628a43e08858942b28545274a5980d6190410788110af528a603581970b6e2aa240cc06b102a1a4c35089b90d3a24cc4a386810d0a24a443a8a2911b229644618a8d06760ccc4558819152e215c2dc8aa993de083c2bd4a978f8a24a240cc693066622ac461869d0f8a2062546c6930d4226e440a869d128e098c546881894c302546854a5980d630641948a1704ca098c370814914b128a634989470d0a21d434188ed0d0224a43348c7b145129660ce864115d528a60358693128e1a0c476868112520ddc34288750d3a24cc40a86a11372215c40c8b2f04ce0cec19c8c9f106e032459086410afa)) (q (ReplayFast.packedGroup 6 0x138a5a4c3b319f119561e988750caa21dc380886a8cab368c43c83d310ea19545a486df041235e4439899b0fc20cb46d54d7987a636b443a4b498caa368c43c83d310ea2d2442e86951b5e0f4c43a8da310f219545a4885d0d0621946d2814b0d0221b46bc83230656217c3f082350a56149c4a888691b4e1b1c2fe8bcf10e135e61e98dab10e92d261948daa8cab3674340886d0d0621946d1887907a621d437186e108663694435870f094a1c2c43088730c6a189c31687e110e22bc44378529027e1a442c188690d8619545a48d228cab0f4c43a86911af619546bc86d505ea217a6bdc3d310ea1a441ae82f51af536761e988751b3a36be4398dad8e1621aa6cec3d310ea36746d5c8610e1e21aa6d4c2150cc1367636986cf0d0221b434188651b4621e41e9887510d612946d386e30dc210cc31a862d0fc221bc09f85831b3a0d6a6d3cda310f20f4c43a8329065a0cac42e87e10d2a18cc4cd84250cc2196c111857f1b21368e1e988751b3f1bd44354d9d84da1c5a6c8cbc30d55034e0698070951b051c04b43d38cfe0f4c4388a8d1b2221cc5028d9c989b10846264a8d8cfe19e443b886b151a1c144394d8b853e348a546c67f151a19e443b83d310e221ac31386ef10f1348e0a4814b04c92a3633f867910ee2a346ca4a458b0a291267ac193146d2a3633f83d310e219e443b886b1b161b8469188631b3e17fc5468da300d617140a5867f07a621c433e867b06460cac3f0842f084a2dcc5d2834f0446004c3598391098e33d2546c67f029621ac33c88770a562a326d2c4490896219c29188689b3f052c33f83d310e217742ef842b04021f82691c67f1b161b846c9886f0296143c1e988710cfa219433d886d0f5a219c29587e10402348c2ef4d938b5e363a6c5c67f1b2221ca6c4c449091e11c26bec4a308b90f4e33f8d9f1afa21ac6c9850f1b2221cc33c88770cf621b42f686b70cfa21946d3886707a610cc31a86dd0fc204fc366870905b221846c4835a87a719fc6d388671b3e35f4435867910ee1b840a583d3151b36943f043d380d619fc6cf8d7d10d619f4432850f1b2221cc2eb867910ee19ec2178425151a21bc3d68d8b10c6171432d81e9194a018420983d307ae131c02182231b45369e33f8d9f1afa21ac6c888730cf221dc295852d0fc218d43708da58656368e38488609afb19fc6c888731b3e19f443286df0dc618b431986350cd21f846be814702861124225886710d2121424584e71b4312f45614d9f8cfe367633c88771b2b365443c4d9b832206e26ccc59f0aa5365e0cf85769b2b1bbc4354d938cfe19e443b867d10ca13d44354d918cfe19e443b870510d5363e0a585770aea363621788109a67187c6994d8b8892198c2e28863092229526c4c449053e0ad442e8cbd1039361e1fa8d8587ee0ed26c1c4910d32112429d83990b0a295436c85669b030e644fa4d7f873216144fa4d7d841219fc33c88770cf621b4502862d0c662bc443887e10d6e0cdc19d8d7b90be35e64b2885c9aef217c11a885c9aeb101c1fd4d739152228c4208c85114935c6451816710812e0e5c1883e9adf139c26f8129023135b62418d6b9aca12126b4c05b0a19359e04a81189acb01ac3718d470dbd10e62cb84389ac701ac0048b209a07239c4378917117a340c41849f793ee238c27789049aa32c5c46b4d499822139c26f8129081a1432608c42108061112567c58107320ddc5674a49947e139c26f8129082214323fbc3710fed28c60c982628c2701ac0e986128ccf04c4187449f8cf2247c49a867b1256204c3e7867f10ee19f447786690cce28c437086e3086618d42878d491a5a24040a4813f0a520514224848f122213ac3d688db1492127c52d8a7b163e30d441c80990142006c263823f04da03e224fc6791a5a05140a4867f10ee08b41178893115a127c1328bb185460b5c0af81a29493112416c82d1115a0b6c462835b053e0ad460885d9107128c633c891f0cf624ac29d867f10ee19f447786a3146226e45248d5117622314191832b115a34b431986df0a56149c4808911089234fe3638a929763354411683110a760d1416d88ad066a34b431986df0a1e14ac293842b120224445728a7910721b0c3d6893d11b6078c2e28b4f044a2dca524c67f0cf221dc351867b125614ec48f8a31137208b433e88ef176224f469f86df041218cc696832d028e0cdc46288ad04de1b146b18901090a13045244d63845a354e29d8a789a7f14ec0a58d3f1a5a14ac2938901122211243618a929a7f08b458888ad0d8a29e44808523135224425d8c6a30cf619e4495853b123e28c44dc867f10ee19f44778a050c4e052c5d88d2d16220cac69f88c49763143c33f867910ee19f4477867b1256356c21589010bba179c3d68bb09a7f28140a58627045a0d14137833d00f608042ef85e7133e21642e38b0d12de2d3c524ca49107128c633c867f10ee19f4477833b06520ce41998d2d118a22b43198a31045e1b7c4808527089224444d5c6c70ced199e33c8935123e250c4d586690cce224c69f82a31aa61b84371826304ca18f46b0c1491955354e33c8d529a7f19e43348935123e250c4d58667112619fc43b867b1256216469f8329066623143e288ac9a7f19ec33c892b135619a449a891f1286199c4498d3f0b021b8437186190c7a) (q (ReplayFast.packedGroup 6 0x34406b80d51076010c04d817d04c2097c0cf819d101a02043c68039125a1a1c478809f01c20dac21686810aea252c2d3814d8dfe2512070c66b14f900e60b381ad035600e410688dd02ae23c404f80e1029a0d1c1af88c682af2b8425b842514d5026e347869312060474068883b01aa1a4449b80d70d521a9c35287d313aa21e43c48381128a38c42be8577185e0e541d983b10b4e23746b1878d125a00e40f9815702ce271c04d81ad077e062c1b7873c87031a3c3498903023a034441d80b913aa21e437f894b0d0623c41c08a4312590e0634789d510f21a4449b869312060e0446e83ab13790e0604f86a90d4e00e4071411d8d1e39143478691126e1a4c481811d033a2ca4193832500160ecc71f848a823b1a3c08e85711076275443c8691126e1a4c481866b0f1a0ec42458487070209ac0cf89210e16251432c89c50b6223c4505800d0a4a33b448946598d1e2484380894b0d461a0c26643818d261a3c4818691126e0ec441d86a90d4a275443c86a3064e0c94721800d0aea15f45cf842b02fa0f3426688dd070200e455d892c8ae31a3c34889371c8a0a7413282670fd238da12dc1fb0cc104760d4868f0d2224dc3498903012e096c722829d023a099a12dc00f0d1e1a4449b86931206391412d8da702860c9470d8e3d1c8615f212dc68f0d26240c34889370352391408e825b0cb2122c2428e29075615cc2b881090d462484266870b0e0225144a587830cba08841a987b50da919660cf86a3028a002404089211666109421984870e161c044a2894b0cb21e0c32d86830b62133232cc129024e1b5432c835c823b067c13289f1028620444f28e29010210cc08e805b0252049c091892106c21c04708894b0daa196632c85749c8f1c044a54e45918e1c3c4904e43829610cc1048e41801200343c64e3f8afa10cc0a58209001538f606a848a9c77358c1334e398016386a71bc19d0f19275634789d50d0a38d64a58701124103960a680e49c6718ec31c8d629c6318bc3188d6299f7198c32d81e904492eee29680d719f527565dd8afd17761a4c70e833b13aa052450b4e2f8c5a1b9270dc3b10766002401a4c87833a002c3208b5c9777321c3488bbb13f238625ddcc8713f21a4c5dd8e1c9c2f0034004800b0f492eee64389f91c2e0ce45dd86df058e19043168e1b191e002440c800b199d2eee6438e1713f20ce42958bbb191e38b638788189c57323c004800b1c4b1c2c00a4e17990e1a441358e171c4938a60cf80810915389e3198caa990f1a446438e25922e1c04712430386060212712c685126937e620a8060845306ec0dc81e50451321e7128e21190e15f41d984811bf1321e71280d504c2067c6438b209c4b3894349869111f23884713833904c2358c217857c9c4f1a4c34888f91c421b826fccdf91ac53896349869111f2388436f4e2388460ed2710c6410c86358a70fc047099203ea70ec8b50e1e23d270dcbbb0915386645e870f122d1fa63478691126e067c349890301a219ac1d88a13090e122c478848d0296248440889e5173e244c1b687e89c2f067c40686410dc138562c18b3a9c27112434c86769c2307e41134e0f8b4a1aaa706c29d13e1382e2d98bb69c130cb43704e0796221b843198d6289ab13bc26a430186060c040304e0589c6137c08783ef00c1380e0f18ad49c030a9415180429bff1a4434a888a9bfb37f4411827b103d37f6148828110f937ee36286c3113d37e619c8da483a307440054df78c861b826fac2f305e2018217fc2ff05fa01826f9c31d04c537c6314862b001137be6f7884f0b22248a6f7c5830b3a21426f6c92b0b3a2162688c91d09d6243a035c06b1a2133160358cc4800701ac0014b2180d62c82611c06b18450206035808093cb01ac4f249cb80d6272a4c7c06b131d002e035800a801301ac004400d80d600325ddc06b17751ed603587b48c1701ac305478b80d61e2a519c06b14651e0e0358782946b01ac51a477f80d61dfa3b9c06b0ee5083e035820e808701ac021404580d60112163c06b058d018603580608c0b01ac3024deb9bd224ac33c89289bd31a0433d89469bcf0f4c43a868912513796226844f1311378e03582cf05a2073408780609bc301ac19186e10daa0b3c16886e3040610cc5b284d90012046a6efc3a90af13776035880d0012003400580350af1376e3168a110aea0ea44084dd980d613fc27d806083171a4434a818a951314f45444dd783d605e26eac2a117b93106035800d18812be603585270a522be26e8c06b1ba214b429580089ba717b458b4dd180d614b4295800b17761e426e7c6e1195609aa6e6c887030a245a17bc06b05ed372e03586050bbd3726241848b097e0362621c06b001a310a6a3c06b04ce15ec6a385769b8f10b427389c909be37160948d669b87370c37f87011235370e48e87051281370637f870311812d960a58b649b7f081c0d04dbd8022003c1c8805f02f136ee27d84e49b7336e44a586b9122536e635a86bf122136de48786bf129136d62f185dd0406075a6d9c06b0016002400687429b632e9c4a34ca1830a3282687c2b31a1d36be214836907f136b600983f303b1270e2dc89c29b4f03541354da58c861ba26b3c1411acd33e60a58cf89b47169c2bb4d9d821e0b526bdc58310dd334e2e48cd29af30a0442e4cf98286) (ReplayFast.packedGroup 6 0x2c08a814b09c22bb41f781d50716177c2d585bd0c9939ee1028e77839e058269bc335066e002a61fce5d1992004c1b6857f072228fc1c7805f05f2137c0a5800b1022073c18f83351cee172c2e28c3f0d0a34da61fcddf1c7224ac49e8859187e250a71cc6ed1c7139e649e85e9128539de0a5800b066a0c7c35b89c69ceb32fc41b46b789ca0b2436a46b58d6e1ad272ec55d1cb939ce5c486c1115939c610482010bbd39760098391147e017472e46b58d6a252a737c6970d36222a55dcabb11e1397672e8e6d8296050c2704e5d801e39726d8c33b0672002a664cdb119921a0c735c67d1c8d39a64ad88d911fe125c48e4db18aba36c2733c0fb01fa04ac05a4e658072397c47f4e6391d2150c4734dcd9b9a2132721ce431205398644e84491135397e01c869d126536c66d88079147e003c009839100ba397608c84e49ca328fc2724db19ca219f46d84e338cfe39346ef8e5b15e238ca72dc92511ee248c46883990c8d38ce2ab874f10e2059c4294ddf9726252a595ce331656240a6d8ce510d06377c72b8e468d6b1ad435e893c938f271c6d84c3b987624ea72cc9250c3e248a72bc527133539466ef80131ca217142dd838e9ca315746ef8013072228fc1c7805f081616c42e48e509cab1c3c4624e5180f6139426f82cd0a4e10cc728816102f6394e3428e479c8e393e72789470dea247a723c9211c8e2522728c1a5063a3902727c6eb0dde2472720c2250cc1377e6ef867d1c813936495893510b22aac43b4e4b9296240428a891e9bff37fc47b4e4990b624b449b8c8510f139066ef867b1c81390e46e88f1152a24da720cddf1992004c2bf8391147e0e3c02f85b50b963902595c69716552bc657889250a86248a720c2f909ca0b34720867f02f5390603d8e409c7b38f44a286ef123539060b0817d034a0c7433c8e3f129624f453389349c7f38e471ec1530e0a248271cc9450de2230271ace3512051ade35a86b7127d377e2ae8dde9c6f224c65f88389c6b248468288f09c671a745954e1191fe145448e4ddf9bbe1a0c6434c4b9242312c4a44ddf947e377a6ffc5151229377e27282c91b3b1b546434d9b8e0e1c1445c4d1b9a361254413849b11c5125624784951059346e47a88df094e20a2683cd070d421a7c47c4d0791061a744454cc98a4e137c64cc42d0dbd321e6e18943128e1c2c48f4c8189ea22e2612c03911221a8447f4c1f8d0630262ae8390974f09b413a82670fc92e7603083ef131d2df62ef85ff0f160bdc6ce4b4d828e050416b4b2d80ba017c18641ad82ce0a0c0d64abb894a248253ec039051a346a535c00b1c81111e11185b303750ef602f8679129200e446e8681125a0ddc2cd868510f2248425184370886111c2128423077a29f43558a6b126d29f601c859b0e2e38541cc828d112a240c41d8a7381a2122a535c6d50cf2252453e885b14d6231c1438a7294fb19e44a4828b14e71a1443c4a6b881a088c2d989e596d6110a34ac773060e140c3aa831d022a0d641ae829d01091a3e5a68aed09c900e601c86950d1d275e314862b1ac52756330865b03ee07742df8224938f2e7446186f112912716543845d089623ca4e1c40306d51a4e0b68d9a8d1f2cb434788951bfe320434946a782e20932349c6930d4e223a4dec6ff11251a9e386887c8b5b16b42bb46938d2a00e434788951bfe18b436f869500722cb434788951bfe18b4349887d0a5a14ac60487e48d271a5401c819e8d2314b4295880c833f1c3c44340398d2600e4348819f0d4d1fa60a282d716ca07840ec46a78d4e18b447e873d8e1623d2353c6e1065238720cfc69100721a541a34081833e09ac040848117510d1e1a3852b0a5a1a9c3708339149d1a9e1a3852b0c861b7464c434793da285c37186df0ae20ce419d862d190e00241a346918d4e1a4401c8a17117a1cf438689308e7b1b8c19c86e313360cec4dd46a98e0224d2353c0390d221a4c47c852b0a5a26ec19c89170cb21c2c49846a581a20a7413446598c6a1b822b8c3390676003212fc2a104bd15161948dd4896f085c0d943bf8e02245a1c0c6411bbd0dbe0cb89c2868f2064386801484bf0cec0668268841b18b45be41ab813e225c61288c483170ec401a408182de09ac6d38e21010200c20b7c33b1a0d0476655857a81370ecc19383251c7102061d8857c80731a3c01c89450e16248201cc68f1c6a1a3c08e88f100720264353866b14e61a3c01c80990d52275443c866d0102216c0c58cc90da90206347811d11e21a4449b86931206065c040809b02de0a6c722411d8d1e04720c5c66d0c0e307a070c197053616cc070416f84ce03543c641578efe1b5201cc68f007204763418e3481c3351c02940398d1e1a4449b803910b6065c349890311e2020404d878d01aa025c6d389d702860a6c463870d128a16cc57f8a0b0011026e34788f10d2224dc3498903013624b42d6816f14ea27bc1d98bab0d02002c5d3832700a5026e3478691126e1a4c48181971386237435389d510f219ac1bb80e101a2026a070c68f0d2224dc35389d510f219ac4eb82a10137151441d40818d1e1a4449b81970d26240c00983b1138615f42bd88dd0b5a16cc49689450e1a231c040848b1c860012040c0d71c66301c49f40398d521a9c35289d50d1e21e434889370d26240c0d4811d0172))))) (q (q (q (ReplayFast.packedGroup 6 0x258c16684e7029639aa75ac2c308220e4c1e682bb1d860d9419f84e906da3a6c1918ec5129e3ad2767c3231b813a9619a852700190aee15d8467058534ee444827510d90aee7618367067e0b0c76987730576195e0e685e285773b4c19f82c30ee60bf42818411072617242d883cf079a3a04761836506ce004c1c582bb063e31d40068685086605dc27382cd0cad0aee768825b1d9e0d0400980110662055434280b51d4a0aec69d465783e2096c32b843500193b4e19f8ec306ce0d947408e471da30cd419b800d0a4e18cc21a4ec38586119c761438b82960e2a767cecf0682051c0a584889d9f0cc424185211d07002c7414ecd8a463b1416386de9cab3b2c48f8e55128d3b2e76488c30e122472764c7011d8f1c0c45c4ec58a46120a761c2c31d8315740114ebf828e358a19fc55d067d348600883f71a411bee75f8ec112361bec45c4ec18df21bf44604ebf9242251438888c69d7b216c43c8c5b107539fe4778449120138fe71f8e7e9d7723b447f88d9092239b275cc903150e23c25c8c07917213ad67598eb51d6f24744a0871111853ad65438e1c9d6723ac4718711116537067598dc112821c1c4614eb3918a251c38689429cd710cc006433f867e0b0c73584d71d5e052c233802300262e940064e6b8586119c7354eb185c20b74430433f8586119c19f425b8412096a74ace91123e1bf44624e918de21bbc45c4b9180f60d0a4bccd2d001a002c0048b908dbb247c24c8900871701e40a18aed09cd0cfe161836d147e271c740802300220e2c4bc84e70cf215fc36e814b0ee63a44006833f086631d474d4e91841207ec3308e9a8dbb052c27486dd0a46149c006857110220cac2be8d070d0a195433c894f12ba1aac736c8ed150e23fa4bcc2c308220e4c0118e81138e28fc1b689791d2939ae51f8023002234861c584e692f300441c5857f09ce052c36e8527102200342be81fb06562bc43308e791b36154c495438b8252050c08c42c38aba3a443418e6b1d2233e44bc8d211d623ab4161838b1cda0df43c687871c8e17146614e6d98c639b2735ce9119f225e46908eb105860c8c36e85271032258c3418c8f0e1234b2724ce49128934867488cf912f20b0c1c58d291346381426f874d039a318c3418d210bbe1e3403980751cd634b2690c38b058625e44d18d2900e601d467c86831a5a38140e6857f1a5201cc67c8075006600d457589bb0a760db42ef86271a420052748c979058628fc736c5e3059a1392735ce910b8a16d432649798aba0b0c1c58e6d0d060e2c1618e6d1cd63ac41c582c31cda33e44bc800d001234b433e8c410e02323a758ce71058539b651f8e6d1d5e3ac45d284de9d6328fc7464eaf84121772161c55d0585394634f8e508d6f268c35b84de9d5b00242158d1e9d57122c24184c11569318663088fe9cfb00e473e89489d53192c5274ea7893a124c464414d829a252c4a386f312853a9607b825d01fd3a8e4a5869712690cf603d833c9947061465146b795da0d9c03a42c385861a0c35b4d719ae2217a750c89504ea21e235bc6b71cd60b0a747c61f0db53a0e290800d1cbb00244be4e3987860d941da40db812a036a719c93d0c3e24d235bc2c307160db42bf868f02861adc29386dd19323a0c0fd8e5c9b37366c4608709123532661e5840b08851ade26f8c9915d90b0e51f82c30d6e38ca4cac97d132938ce71c838b1d1e38cc7434e9f8012005274ec4a311e938ce1c58e391d3a3a3c51f8e6d06da15fc2e285c70b5e0e3c00684df0a4238ca1a4c6ef0692238a74ece8f1c8d1d463a887909d231bac62047518ef61d343a880149d1f28fc736836d0afe25dc741c00d001234b45c8c77b0e9a17b45c84e51830a261271cc2c3147e082418f833503f6139416486d51c7125764ae889104de230a4aec95712b938e6740836d0afe198471c42c3947e39b474082c31d063a3c19f8e510faa137c2198e910cf23a6e74b815382a6250474cc6f512353a5e4a289210e162522748c66106961b52747ca3f1cda3a3a741ca3f1cda3a447288e831d2b391c749c5c51d0d3a4651f8e8f92ee3a3627287d5801a00243ea839086931bbc46789170f5a23d2161ce81138e28fc1c58077041208140fd84e51d060f3c1618e8d0cc219e42be85cf0d0a1b546eb834903653a3603b8a3f09ca13e4161493f927e1b0435e88a6927f22bc362893e9d1300e474689489d0b00e44998697129113e636a86850616049c27c8390858728fc2728e8905863a1a73dc92b127a250c42c8cf110ed05360a68e85129138e66ef8e391cf53a3634c88fe85872e8403b8e8306220ce41958c870b6a172c1618d7392862314388891e858704041e98d7316020b0a5d0cba1115a1b1449e4e8b88922c6a744c1fb04123a043304e879c7a252c4a186f9123d21be336869711ce2144491886f148220c2742c6ed12813a0e1c7839300221f52740c3cb08160e4a4e3c3c306ca0e3a1c5c38b0cfa271a73fc94b1cf7250c37d88c49cdf2e5c4cf4cc99cde225434f8936938f39ec1c58683199233e40058335063e271a73dccc919f2002c10088111cf6157c0b0414d8dd6053273ccb851cf224aa73ec0390d36224273dce7103f6082403b838b0026003c347811900ba1a0c1c683cb1cbb198461fc67d190d0e2e66480131cba30fc2af8d371cf6) (ReplayFast.packedGroup 6 0x3a1a165ce4d0dde24646e68a67122d03de1158023067e0b2c07b86e10f2a1e1c3138cb0859708ac011833f01b60f0c2b782cb1a3e3bb21c7c55d1dee3c1433e81eb071e172c0bd468f8afe16ec2e285af0e9a1da478087588adf008c0a6855d01b619f451f44dd81b60f0e2dd85c51de9036e01180db07863674643868109b90f0e115802301b60f0c2ae84dd829a101451f86831bea39521e1cb470daa0f0c4d187910f0e1bac5b6878c87872d1c1658d1f1df50cfe17c84dd1e050b2e26e82d0829b139416585e281ef14a408b876b1d59036e0118e930aba03dc0a6833f180a314c06d86d505fa0bd4341838f1d0217240bd8eb500f610cc72040db81b6391a19fc0db09be101460f8e46829b036c011814d0df61b5206dc0f700462bb408a80db067e149c588800a867f08ac4cc40db80462bb4087811501ee15742b78e93045615fc2e785cd079a0f0c7628e651332149c00581cf059e321c17e894d00c20e0c06d865512ba39d475b40f780461adc6028d1f0f2203dc3c68e470dee1b5417a879c81ef008c2ae822b0d6e301468f8e9309ca043c03a8073005e00c4629850f06da15fc29187a5067e1b543418dcf05ea0e3c3d080b50f3232fc0aa83cd01ed15be011822b0ade2cc466f855d0ea21a3c0ea800b18c7045416b47518b6216cc631468f8ade1a3c2ae80230ea238e47528d1e9c731e4400a86f30f191d462b7814d0d1f08ac686456f8aba15bc2d8838f0d0615bc11589d91c8d15be011822b0ade1a3c08a81170ea21a0c0a649c7885e10cc2be47519332148c2938e391e1a002c32182ba8adf15740118e9304560db41c8838f147e271c02f85b91a3e314c26f817b0ade1d447878433190e15f45a886fb85ea1bea787ce770336002a2b7c5271e1a39dc2b782ba9e1b1e44785c0150e161e52784c1c902c13c1e496885b155621e2782c6e30dc2149c5d58648836306c410545db8bb62162775ceeb11d503de07b875e9e07075416b4e938d163a4a780c69d0dc23bfe1cc861913e93bf65ec88929d8322ec2f688be9d273b0433f86851d26391a75ac00b1cee2eac0fc86609d2708ac0118e930d0a347c77d89771d6a002c0e782cf05de395277dc7910f0e1c043ca4ef98d0a321a73bce7700153bce3138b9c9d27157451f4023804619e47494bff97fe22825c6c07b17193bb6039807500e2330a749c0230cfa157477680231d260e3a55cced719fe2ae2776cef31dd93bde2d485b51deb19f41c74ef38cf2008a776c0230cfa3bb2778c8550f9a21ca777c8a31ae2229453688a88f73213c45d87b911113bb611580230aba0e441c7805d00be17142e58d730cfe1b8c3708b2d0a5233ac1ac835d056a021274ecc8510c935ce6cd8d7297ab2f544658e9d11bd13e627c890097ff2ffc4264eeb928613d448d40238aba008a630c8d91cd23182774c709112d2b4649a89011286247c56888da9b7b3ac46de885e9dcf24ec42b893317b22242772c80d1ac609a204ac09500613b8e45688a109ea226a770ce111291308661088f093ab27542ef4edf843a0d7267fc3f519fd3b7610981f0800b00c401980049db721e414388c695db138c272852715d93b6648b8a03119d3b5648d870d11713ad6294822b0dc536f6174889696db189c37249b9824e2db23eac7011a5913e647a84f511bd0f3e1ac835d05622cca1e5c23511210aee5278ba90fa1008e76a83cb004601e46298aed07de307a011c2bb1daa1a0c0114091812200c2011c3cb147e008c26f42bb9daa0f2c75a82bb045615fc3ea85cd0b9e0f3c3418391147e01742728e9b02321a0c28786c90a4e148c1648e650d0a036c6de84f90dc2085c10381b304da0ac44dc8e75929e1aaa4dcc9b911fe39d447647d58faa0aec74d47d59daa0f2c75a852715da139434187d5183213e276bc5dd0406178a6bbc275051a207a661c0091a5a002c6618a6a8047008c1c88a3f00ba017c6bb4b218c7e071c2ef4113822601c206dcb210326098c13582a101b53b5615d8c8693331ba44cc84de9da71bb44474999885a2bb215dc99907960aec3418391147e017426f84e518a617746f88b949333266472341d183a2177a761c1cb0bc535de2728b95001e36d2631cc630ba618942ee49998456266415d4ce3920224d452a88da92c72c046bb42bb92c60f2c75a8ec3079a1a0c1c88a3f09ca01742d882bb1d0a2bc42e483c3127e08ac2bf8ce31da6253c3428d9110ea23fc4768b0114f13b4e6b384869da309fc38b4ce387961a0c51f84e5072201745ca800f028a359c243853300f6338a761c9630d060e3a75ac4df1d4b1a0c51f4b2180122c84406826a9d1b247441b84a711d9255e4ab895d10b936ee18c889092f322b418c889292c70aec72345db82ce21da15dc22b05760f2c34186e30cb228fc29485271d190f2e27e802285770aec1e5822b06da15fc72a86e3067e0e3631a838b8436198219fc5270a5225e2164c00902310b0e66e86351956358c13542bb84562764631838d071e174c02e840b082236ec4bb85db0232002431a82190cc108ae2ae82c308ce0cfc761896307160d9c15d82c308220e4c2e285cb04560b2402d86790a190b263b98e868457004c19a83231d4a08ac2738129059a0b2403081f10cfe05da735c5bb0b8a0e3215dc55d05860aec75a84fd190d258e1b385e31ce2)) (q (ReplayFast.packedGroup 6 0x391c3b9821f0d0a1d640e28915122e21ac34a8e15110d05de37a81770afe172472387730eb2245c1108695036105de67381770ba6391c28087730bfa0bfc10f81cd1d4a072c692879482ef172472385010ee617f417f8685039a1d6475281771a4a38e43ca43179c221d4207bc50105fe1dcc10f831101ee0c5c1e78c0881ef375464d82cf099a136c07b848285fb0bf47074eaf86220c5418c88c31d5e2242559c7730a0217f476f42fd843e17f475282fd15653b7e63a822b08853b76450822f10d53ad60e38dca9d5f1dfc14d8a0e86eb064c406437386ea19c41b9474f86ee1d3a4bfc46508ba02844bf4ab3839a34940e5879086d708ac005862b03a107c61fb836b1566263a0e5c16b039607c2756c3ef05f12a364d18a8d00113a961fb822b09fa084274cc10f09cd3a4e08784e29d031a2c4cf88749cd7045c4d189db05ae14940e980089cb7378c0bb4e459d5e050c59b4de3863e0c8459b4c6987ee31a2648cdf51bc5310e0048c428c471b0464841838306188c69c44018802154a720c02d005615aa71cc22b09fa0b540a1800a9c1f1dcc7024ddf85ea1b526ecc84f133a22226e6c0d51b530e8c01a4d9d913212a444d4d69819200c26a5c48b078e121268fc86304ea21fa4bcc86504ea2202398c89312f21cc2684c84104fe21ea4bdc2f112f50c5e18b8948841718d410d820a99ff09fc3554ce78d02391a64cc2d7041604540054c799ce2052c59b464d85f207540b083f50bbe081c3264c6987460daa627c395156d268e08b89a319360b442738dd9026a101c2864c41822a302664d8c08983f0bc45a88f089813000c1684b378012310251fc4a91c1d1e96005800d0012385c24e87688abb39c459b44fd9ce20e4a233cac309150e4e3158612871f00346b18d0884570fd431485dc842b0fc400641c980be35a20e2c7a5094a0e3a0d8c84d12322f6444340f789ce045c0e481c5006a0eb410840db9266191c49d402381b6104407b802308ce0852011c02304561b8c0d84211801a045427341b181ee036c2088c0909fa15741c985b11d3503de07b8679181103de011822b0dc603dc2ae8a3f01b610441c880231812139c2818773002208ac0d881190272307c2e787590efe3b7a0d8c0f70aba28fc06d84110722008c60484e70ee63a04634822b05fa195c08a8c1f0b9e191421a800d042206c260fc0f70aba036c208802318120e4c1e68c6909d20db42e486850906253c32a8c4f183e3c1c49b4c4f9266215c5558928983f1bd44718a8711e9302607b855d00462922602cc7900c12eb642488f911f6220c0c28b14972b00e4499869f11212db642381851101260e01a803109112536110898303c20f3a0bbcdf5039a2d1c0bb82211bea07c210ac5a90b6a0e4a011c0db0822008c10a894d04562e545d683930b962db25d6c67b00452db633c850d1ae6016c097813516d92e5606d8411004608544a68aed8cf23a1a4a6c5bb0b8a0e4a165cdf505a5085633e8023842a036c16585030ee6008c208822b0d02253474d8ad18a4e14a46fb800c929b173c4a6891d12821c44461821d0d6d25363478e970a4e14a4006821106fe1ade3bf835d19ce0d62347c6f31d310dfe76a870f06cb1c2c460421581b60b2c281877301ee008c1b2841104560dfc347864b042a1d6434086b7079a0e4a35bc77f06ba0d645d680ed090d1a3e1bf80db05961dcc208822b0eb21dfc110835d067e313a1bfc0db05961dcc01185270a52326400686351b510b2e0118e470a521a3a07bc46701b5008e06d822b0046104460484d91936376206dc0db06ce1adc33c80f709bd08c64cc887681ef0b2c06d836701ee1adc008822b06fe25345768529172a08c402d81230aba2b442e58d7316db0d7467586e095a32bb45ca805d0cfa0e4a4a6c2cb1d0d1bee57886fa8c971484292800c8ba310cc325437f8596036c1b380f70d6e08ac1b6857f09ca314c0878e871ae6149c291800d06fe25346fb8e7915e219f42e885cb17aa2b442a98a539a9624524ccc8ef10b224ac52088388ba30dfc00981770ba20dec2b7494d85de0aac2af46fb8aa6396a2afc2cf03ee0d621bfc55f06fe15be6fa856f00c10b2e06d836705961adc2e285bb002225341c9805d172a1392165c6b70cf2036c1b38c530df60b2c1a4ce951296248438488c685971adc2dd80db06ce03dc62986fb06da15fc6ef86b70b8e16ec06d85c5129a19fc740836718a603dc2d7822b06da15fc1a48521001a086c35786611956098c16543498a1e0d24726494d8cfa1ada37dc5271622003235bc0db06ce137c06d836700221bec35b84e518a608c436a47a5919212bc471479d8bb220b23c6c88114a6209a37dc0db06ce08ac2728c53021e1adc2ae86d505ea1d6429386e1001a190c37d47598dee252446186fd12391bde72286f70dea22e23a8c7ad11fd1bee32c85cd06f6018417e86d48d6f036c1b38c531c8e1a3e6438527001a395464c838c8adf071476e431791220c5c46143c382ce2a221c7c4a9119d06c60e281b103e10cfe21284330cc103de6298cff1dae003206dc22b01b619e407b84df080a39ac3718e8681ef008c06d86791d2608ac07b8c051a3e314c19f85270a460f0c00581cf16220e3c16744dd923623f4475888f195a20d21e1c7870f2a1e94382868f00290cfe06d867909ba) (ReplayFast.packedGroup 6 0xe340eb41398272048c164478d91ce2db43c647f78bfa39c210ac0231566224418889cb0d0615fc502821509d21a1443a895d129e24cc29d88ff11da11244558235101e1f2c3c08e6d083e1fda5a2c78b045525964b2889095670cec19c8e57166d29ce195865894e323bc249890094af0ccc7038dce946f002c006874c9397148c51b89ca944328844684a4b80220fea51bc6471a96395c37186351d7d288649188e5152a23da329c8a5113a22647308a5486170b240068a70842b395c36f86e30ca618d436a86850616137c67c821507f5272e29186471cae1b8c31a86d3071d1c8e72b8722929b0ce43704751891a253c76285231ad51c8e36f86e30c6a0cec69646d38a46051c0a184e71a96119a368c2b106bd1b3e19a89cb00e51ade502852708851a5602e805f1de5082e195820a8c8f148c36f4623865a14a43724567866e34dc00680090f41054e06580308047008c0a98e9687a30f4407f4537813a006a0a9c02302a512de29d89ad0036154a1f5c4b3095a238a1dec1ff02be069a1cbc683129d0dd608b807486d709d4447433f923e12cc41c411f8dda246a07bc18d096d036e5a288ea80473a142bf8023126e252407b850f1c8e036c2e488dd023e1a0c3428abb10f2390c290852514d61aac53e826d1d4220ec1928bdc85fb0bd418f83cf05a1047e72386830046391c4a48e850afe2aec3428edb0d5503de6738023125a24dc4a48e850eb2391c341868511e221e449084a501b6172411188dd06ee03dc08f84df09c62b0c53e883b0562055c1848d670916240c6108eb9073214d457341578daa0d840a88782823f1a1443c88dd04461a0c4788921094a13a43b986d30d9e29f41de883b18ea0ac4507836104b6053c53582c7085a288475c40f78d0a21e417a80f70d2a385444a40db80462524723868311e22484252868510f23a142bf8a4b10b501a62ff8eac8047391c03480db0eb21dfc36986d10046047c2158425082d047e0ab8e851266339c72380db00d21d6436982f51156053449d861f0d82143c08f85d30db60c4418c8891053628dc6918374823f055c6738e4701b601a43ac877f0da60c140a686d100460c1c2bf85c9088205ec773841707d6047c5c685330c9e348c1a98660823f149459b821b04b619846558bab1b4e01ca06dc0691c8e339c0ab8929126615fc3ac8683060a0bd418383090caa1b4c47688ab0006137c6b3891d01b62364561837709163aec29c8c6081b708bc36088ed0a76352c1cb40699c8e339c0ab892912663a143ac86850caa01a4287811f0daa05342f3860d0f0624ec35e861f01b622ac17e88571d5e1b6a17ec99f1265036e08784e50856036a08fc57f0a021dcc28184d70d9e088419f811f062e2cdc17e8ee70b921adc221825a862f052c60542fd966e0c941ae8359053a01f208fced718f2302c59b40db9bc60b42034ce471d0a055c4998ce7125214ec34187590d0a1954476880f0f9615fc03488ab0d8208bc06d86d5029a179c3c1893b023e19dc5c78555089e006a06dc06902ae391c4998ce712521a0c3ac86850caa23b42bf877304420bf41b585d311b20c5c06d83950906122c26680ef05620d821b5c933115608bc36088ed0a7615fc2e48ee706d60e5e70988fe86d7352c50e80d100fa0d8412e835c85fb391c3b98e8502ae24cc67389290d061d6436785030d0a195403488ab045e1b04476822b05fa0dac2e988d9062e122c56183b709ce39144a6436b91da14ec6a582ff94f223fa17ec221143a275c75a8d6280d3391c03480f78daa3a4c3c1406982ae24cc6738e471d0a24a4341875905fa24ec30f86bd123a23b440787cb0afe1dcc110869511222f6442b85c911b20ddc251831701ee036c53386db072a0e5c0c4851b0a6e120c03483c1099a1c8c06f803a85fb1a142fe814d0456383c17e85011cb507c610082d082ef179c4cf415782ae1a0c72341578dea339c742817705fe143c7238759122a245c47186850a7619540a689190c3e055c16c82f50da23b7445081f1109a172411181c5119e0cfc53e882d05620dac188831906be221c09f8bdd0a650dae31186da83e3059c145823e82af053448c86d50bce07c442685c914ae233a0a6c5fd0456055c36a84e518a6053476b830905910bfe0bb8ce70dea3a142bf8e470eb2245448b88e30d0a14ec32a84e309be055c48c861f05fe233c5618a570bce1b5417a83091ace122c76c88f485ff137c0ab891909c615fc2e4884d051607c436a82f50612359c6a58e7483e3179c66d41578bfa0fbc0ab41b18c1e0c1c36a417799ce1bd4742857f02ee135c72385010ee6140c30786850eb2245448b886b0046088419f81b10b921adc221814b04b6072a0d8c53b11c6213414586ab091a253c2568525105a07c448c81b10c8e03441ca848683e33b5c0f88c8e83970034647417799ce1bd4742857f02ee0bfc2e98e470a021dcc10f86850eb2071448a8917119e21ac3bf853b14fa20b4158835906c204f40e589190c3e280c2b38e1511ea0e545398886839714043bf8773043e183c55981cb1a4237c43ca42ff8dea3a142bf85c91c8e14043b9860f0d0a1d64426891711c621ac01182210efe0a2c355848d129e12b417f8485105a03440d842ff91c612344a784ad090a31a441680cb143a0dac018417799ce1bd474281770ba6))) (q (q (ReplayFast.packedGroup 6 0x267c42346d38a762a044ce45719b0215fc2b8892b11b624045408cb28ae309dc71a8d071b0215fc2b8892711a223dc1cc8ab7124a2a546b945719b0209dc2bf85710da638645ed46d3950238422b8ce351a0e360436f86190ae222746bf88988ae315fc13b86fb1b0238d468389630d761b7c30c8e110a7615c43698a7914c938d66c08277142e35ca70ccadb0e0e22c2708c8fd1966235a6a5cd4b097a35966b284829bff138c26f8ac31d5535464758d51124d18764a1861d1295185e20a861695672acc41c4dd391e236c64818d91951e20ea6c0c2771d0d1ee63dc88a28da723a436988c8946b28d437186df0f7a0cb4195863d1ab3002c74f46d38b16237a2b5c6e30ad61b7c3698d5b04120e3a6a6c37711b92eb637186df0c7a31e24cec855133a223a5c9cd4d11c52a5637186df06560cb431e8a37801228da532c8fd11962b6c46f4a4795b6233a2b8c6e30dbe0cac196863d0012002c0068caf0ed22c5c3d042778ae224d413b8a05139724dc377891693331b0433b4571842a19f410a85bb04ee28142b8892d0a76171446e85c710b615fc478867f14ca21e22b8c2150cfa15c447782150b7624ac29d85c511b6171c2bf867f0bb626ba2b8c2150cfa15c2497c9630ced1c360ad80328ae3085413b8a050b8e171438686ef109a233c47188a11b0623d433f85711b2a3b7426082e10f2b2a84144882c8d2b227444d88990d2a22822b8c57109091c3610a85bb0e191bee33f821484ef09dc33e821484ef09dc37d874f922e24dc37789348df709dc1a48277042a16ec2e385c50afe1bec456893d11de236c48f84a30e9e392c54a89008e9f21644a58efd184619fc43b822f13311bee10a85bb04ee1bec391c92d0e1b1bbc48a46fb842a09dc2e286fb11ba1bbc46746fb8afe09dc2e083770df61d3c37789188df708542dd82770afe2e4a311cbd50c4624b447b8dff1529188e1bb8e350c4623ec48c86958a2a1eb2311c5ed0df5174e37788f08b9b1bc445d457189062b0c6e24277842a19f413b44198e1222c213bc2150dbe18d43718e571396171c2dd85c50afe188c13b87231c220cec6d8857100121c243ca42778c3210642e68d0715e22e8413b85d3114e226c45688991ba6228a311c32d18f217340058009001a1da43a6877b1ba61e822e9c2351112360443f45cd95e224bc52389348833341c30c8bac84ef341c33b84491cc222cc4408277108d0856011821506cb28141b28941123a1c4446186df0dc618f46b54365940a1c341b286df0dc618fc31e8401865a002c004800d1e150e363728e550dce188c63c800b001200343ca8701166d08561c68683083210041c680230b9a16f410a838d0d06008c4e5894f1cca10642bf86950ba52146450873d8e1e225a2e9c6851b2117361c6868308321a042e94419871a008c20c85c90b8615ac57887511cca1734455893b11da23fc4a0891d0d8a112438888c3142e25922e6c56b14061c341b285cd12621c2c48b470d8e1a1c3c48d436586ca22e22e6ca17191e173439e8850991f223c59dc70b110d280e45489538e1622822e6c9530d8a17324a9c9390e1624622e6caf110a21c2c2e64851924e385434288728b9b08d453c88e288330e3420c86810b9915ae36f8d590dc510661c680230b7e106410ac9290dc60854373832d13362cda20cc023071a272c73281c50d2a10642b58e188d2b1a54708899b0dc61c3c19d8571191d15ae011838d139639942b584198dce10644cd86e3065a1f922b5c38d0afe1a144ab8716883315fc3428b3b0ca90e36011857f071a321c4e5856b0832214471c85bd08a629c467f8a0312a6126448f884d123217b44cf868b13bd38e64288023071a321c2b584190d0e174a67fc9010e0223d2538c8930e02221a501ca710e02280a538ced110992146011838d190e15ac20c89cb007215fc538885111ce23e467f888a94e329c4380894f109a3b444434a71926a29c44498a039da22162354c0390ced15ae39187031c21106664385bf15e2008c4e5838d08a6106428bc8ad08ab1c0445044538d52245a20cc5c91caa00e45d0857f1c72240444988db046a114c20c867688a700e450144199202172446d8399007215fc3728c79083215ac480845508a6236c1cc88130f0a247c73480390186262428b84769c73172401c857f0e0223d44678a030dbd291e49188e7148e234a708ca170d2a1b8c72b8e078676206267fc49319fd1ade67c8622871b2e84499893b128e150c6438e0710ae1adc1c689290bda3a021c6c38d10ad280e30c8a029c1f09c443a46b78046272c47f8e651266150c45588ed0892383c31986b712c9383e2a189d512c90e3601189cb11fe399449985bd11b20e6472b86b70719381e01189cb11fe3994499857f0b9216fc46c89291dfe1b7a6accce71ab1371626f8dc509cd37c611782fe9b8f028429b4da78d0a21d26b5c32b065a2cda17fce6505fd349621683fa867b01e419e4d2180f200441f8811909cd100634085ce87ff0ffc2004cf980f201dc3244ce78862371a66dc13d028e03f2657c009001632bc3a64ca1854e05b41264c7986560cb46964c61843a0d5a605c41509bd2ace4778901151e21da4eacab30dc11ade34a86e306762cda34ac3390dc50e36650889085930cdc4d1807083a3189c2fd86950d6e177c0e889d518ea) (ReplayFast.packedGroup 6 0xd8c4a049fb888227ea4d6c0a109ee117a2fbcbc708721c6c5fe80a108bd10e62fb816913590d8e1b185371c26252205ac0b3123a230c38480b3126623fc455823b016a23641cc891d11da2e9c4a084391bd52e9e05988ab0eb223b45028d7e947f358c5d340d5801e0352040c33901011fa60a587e883071a5c0c1458d8b1a394226ac039147d08ce22584d4811f08cc0474c578c6e191c68689ed0dbe14b4408857d149e08042f28e71081236ba61bc6a114f1153e01c854e83a308ac0e847318d2e1cc2546c1171519300e01c8cc085fb085c17e4ba7901a2e9a2afc31f0abd2f460068cc28103190c04047e980ee1fa2590c69f1c292a660068cae8307161c0c14a7d896a29f226ac6b909a9293617a8de0946b16c46ed408f889e023a3b6c03915311b3e31f86ce892f125c3b6495d8d362f424abc0390d551e461a28c368ecf08ec4ae474980f636b21b3c3670ecd1c5e0f78cc48a6f395c1f2cd6b0dc50d8e36286c1127628144a442298562338205ac71712ae1b24059894f042a24cc476891d11fe21d44618759146a20dc60180b518ae0d8c29d8dea816b21d41368c6512ba215c0208229016a032413282670676353c40840b58f2234a41fb85030ee6139c6e28605016a3484590813916a508a6399818f067208a21b1c5d7099e1a044a082db045e23b447f8933101e1f2c3c0895512520d8c04e824086c70b6c1178449048229340b481650a6e0d8c2fa84b686c71c9c3a4871507360d8c20f83e4980702cc6b788ec962b2504499880f0f96255449485e9096d255e0598dc08e2f02cc38b8a050eb11c5e05987170c43214445541898c42062458a47179aa602cc4a78d5112ae247448b88b910d60a1c38b85831805255e059894f1b02230c45e87591336360c38b89570dbe1b8c31a8e069b07160c34088ba9b031c3c6bfc0b31adf21d4499893b0a861b146f84d51816635426a9c0b31ca908ae2fd822a9aa323b46a5c8e30e1e22ca059c679016535262428da10915349625e84851b9a120a567c8f1128a24b4481893712422b3c46e4849909224b25edcbdb122d27964f28664816719ec0594cf38dbe1b8c72b863508cd332665581ba9967346c4fe4ca994b6217a644c2b70d6530de1378279103928d616d8a3483bf3b5c0ef85e286270c4c4164b9391c61c244594ab38cfe21da531c69d1aa5292635d8676946b08bc635405585120152437c8bb18d620ba189c31310dd09be1378273104521be11a8ca8816702cc24f8a6310de28d413682ab05663bbc5298ef10e0a17cc48b886b133e2132523c8e510ca1f344234a3590de2eb44378a53172608540598a630d662acc2638a4907a61aec1708a35122e291c48d4ab390de2acc5d6c8a90e0a2282559c86f172602cc5318a170cfe258c52483d30d760b8451a888700da20b251ac70509ea28d473c86cc95031c1c45c4a6390de35ca233c4bd071e050c0a3846709cd21be05986df0c6a28145d08e570dc619fc1e9849f0232050c19684e309d221bc38482e9122a298c48c486f912e22ec45f8eb114c50466004800d1ade349402e84070232138a08fc91f023e2482059c0b31d0d1ee641d869589ea296a092c4c7008229246a483dc81670d2433f80b304da0acc14f82b5024a247c48a88a110d608c63e6884c824b258c5d640b3846219fc0928b2b0166247c48a88e3122e324c47a8edd1aa502ce118812501661d3a092c2150d6612f427184df1bfe2b0c24580d71ace017402d89b9064a358c1fa842d0842185432d40b3842a19fc35183d301663b8c11784f9024a37ac477894b0a7639cc709412589ea2a02059c6b301662a0455983d30dde36c2059c48d098e2a0434a86ef1911024e0498125016508c611883488d2b240472587ad11b508c61e9867f042a08c43368b2b199230dc14f8135044621bc47887b9125908c61e9867f042a08c413682b3053e0ad43a78695122a238c426882d0636221a34ac96315021a54377873110b11a56496885b10760c6c44a42318d6604d4111874f0d2a13041188795915e22b437788a084630f4c33f822f04620b8465989150f2a2132659c22f04622eb4377885b051220ea34ac3d309d232cc44e889b115e1a542638a8f104132ce1e9822f1966247c48a88e3124223d442682e11b06233c2638c5b105932ce33f83d3045e12345408cb3129624b4170856b098e3af2659c67f0dde240472587ad11b6131c5594c898ad624b25edc9151242213448c8d33110d04d65ed81350a192f6e20a8bda826b04d4097836097b710343324bad84622c6c5abc6ef115d2c6e3778a951b2a24b4550885a9627238c56cc27710d52a561708d949503174c4774a6596ae03d2520c8d10b27164c427499d9c96338a492cd51126109de47a8a8f1059085610a867904ed035606a8cf2909321e43dcc85b148220ea2b5c8dd18422a2a13bc56b126a09dc64489308ad7085433d856a8df709c4144881e8ad7085433e856a8da72b64416457186222b622b5c277042a36042b88d4b0ad515c637d8e3512c6360413b82151a0e15c42e586d3128624ac42c889310ee09c40c287b9175a2c4a3dcccf112791b4e10a85cb12c63bbc35d86d311ca222447b84491636249454a87b88da708542e58eef1a0e258c2bf86d30be626742f9853b0b96341c35d8a7910ce267c424499d90ca)) (q (ReplayFast.packedGroup 6 0x1786440853b194623222b5c56b14b6331441d42cd891e22244968515195a20bc6628a20827f123c4ce401f871a1a8c554831d053e098c1328c9100ba017c2ff8ead173a1df44eb85c71332007a000c67f0cf60e343518aa9027e000419186e30d6e1b8428785270c3232ac3ff86790bc21124166891710d6245448d891f110e32d464288cf109a2d3c68d879c8bc3239c028886511ca23ac4778c85108d0b3673c83230dc21864371850f15e20b3424f870514a6223c26e8925169e21542c38cc6859b24c43828934827f19ec1c686a3155219e400083230dc60b342f08439153a143c64b800d03962c646b1897700121eb4656802f0ed21f6415a84c71ccd000633c867b023e036c247800109ea0f4c30e8acf1c9204fc6c8461d8cf21bbc08f40018cf6036c08f8b2b071a1a8c554893510ee24ac3c2894b1c96204c3e789430c3a322c46d8b7d167232fc41c800110b204fe2e5813f02492df614f8b1593e202e4404499d8892392c449899d197a2c523ffc29f0ffd0bde5888e570872385a034c1d5195e2df4314800b022a0b5403482f6995f18ac0e98b7c992f17840058d3705910966188825895d307fc0da4a9d8bc233f416489ba92ef20346b18ae90fc917de64d81d88acf20d45888e570fb210e6294839d866e1b8a1c6c67b071903065888e570ace2c6429486e280031604247851508922b9c1cd839d08722a742fb89ad1836060c0c0872b12ce0304000476b8b0210e21c6c679071a35ca2f0c5e1022e1daa164c1151e0601dc294861705911b3e19a83371031185e1fb82108bc318fc0e986cf07ee1792166c52719fa0fd431e897709ce072430b82cd0bc1159e19a85668ccf2d9464d8667012d2ec61328bb104d530a61fa8e9916890e3633c838d0691188e2c28622973701dc08a84e309ce101c5bd81c90a1a0b540998a8d17360fec00981d897370fdc0ea8070871b0f4c33c86a315522c4424f8e571852143c294800913762c64006800b1c2e00bc010838d17361eb43b485c5098e2052614cb110dc60cdc40c870903952ce6769889281b7036c47846bb8d761b044a54aa9816a2aa443a8e5316722aa405a88751df214de29b8e5715f235ac32c4b39955202d459c4b69837a06e40fc81a6967321d43428e54962b331441c4aa9816a0f4a4eac5e70cb9074619c865882ef18ac32e40b582ee24cc05a89d50a76150c494893b155207444a486811c9d0746494852915f21a04643863f043617ec61481d0955305dc49989d50a7624a43408e5493ab05dc455822f11da23fc05a89d515522c544a44aa9845e399447f852715f235ac53c86c5192e24ea4eac17711da247447f88ab118602d43ac8709128e2754388894093ab2be4117863513aa224461b86c512761fde3fb8658952f0acc59c47238b8e32220bbc0b502ee19e43918917126a1e5454b86ef126d2a5e49a89170a4e14a44dd8a7315511e5654b89348e471e5429d86790cf61c8a4ccc2b304462dcc299814b12d51c8e391892a8f2b14ec29385290f2a266433c854316d20cac370863f18f324f449c870512312da6004800d0396002c5adccb11a592666294852714e6194a3cac6790a7619ec49587951229262e331896f92de19723cac53b0e1222ea329c009001a002c33d874c89f338dc480438d90321f643b28d2c82ef05dc47388f9114a1124117838d126e2cac4cc438d8cd223e447388a5071a19e449a4177816a05dc32984f90f2a240c47a86f911f91e5627c898b0cf21e524c5c98b09f22cac33c8cc0931713e43298b6889f319a432984f9115219e44508705115913e632985270a522d6c4c582b518f2385c19586e103fa18fc1ac82d90cf223ec36288fd120213e42f586cc98f30e3424f4b618656325a4c5c5290a4e143c33c8d1b131623d452fc9010e0a23f24c5c44916c234b463c86e1195618fc49e8a5f1126303c14f898a96c3112411782e1181e02e45b0882d0396176462d888715be21325b0c4f5151e1c1441a4a4991c62d8447546538ca62cac34e8e570a5229cc70b46538cf2143c524889d1cc2226c4508ee3091e296c4108cc50ca5292633c822f198629246578cc1845e0e346604cc5856a131c3a04a49998619e4293852914e6385c69684491491330e33c88ef0b82149c2948a731631330658a894a995f240c47a8ca78dde2402640c82d197e221a635c83b0bb222525e3c29f06523b9258cc009001a2f1a09fc4c70082172c5dc8533029204fc58c476980120034005876898cb1b1461b4bc780161e825d3c679115905de0bb8b838cf20d2258ac6c11c25106616d8c6a82ef02d424f8d9b0d92106444e889b1dc60d24450850f14ba208429385291b6618d437081fb02ee14d633d88a282ef1eb444c85c5169e19740bb8840883f1b241a44419847608bc2878b931a161eb429a841f083217142638b4f0d6609b4152867b0d7630dc5c144198832233a29ac23b1d6208bc6358c81151d107e416870910450e3635d822f14f10d8e38488e282e708740b9822884570e1403040b5816624cc05a853b125208ac3408c86845714ec49486810a7624a42a1893b0456391c313838c816b02cc4a7891d11fe23b422488ab126639944078781016a0d8c32886f9190e3a5c50b868106ca22444aa893b135a107c6538985162a0e6c0618c350a6a11ca1b1c22f11fe) (q (ReplayFast.packedGroup 6 0x10a42ba41f18aee10c42bd41e78cf238fa0cccca50599063651288d10b26248a0bbc22503ba079c16740c183da05e2059c8f11206225465f883a80db08b40364003800604544d18f0300e1000e03b80790c2d000600080030a4602cc65b86790cfe03040bb8cf31d9a1b8a060c5230cf235b40c686470dc60cd419982c70182119a0c6c079130e0cdc1648cf882ef01e45cd40c1885a159a001c0011706000c05985210a4a19e41e9867b033212f457685c50182343c3a7818d10b6252c4968a6b133e086c2f38177172d06363a7818d0dde2f6c4268915039618ac4cf821b13a9066633d867f07a619e40008003016614942908b8315da0304092874f16020664457892110b6252c44a827116350666580818d0dde2284443884d122a2a54582418d9602224c42c82710e6104961598d0f0446171c260898b008a3322060c29f018a001405bc80d1c75010e04f8244800b086c19280c080072e0c00086a3000a049433c8003031a12f417985210a4a19fc33d8199198a171402180b70d6e002c0e7831f04360b3c6fa82f1071e103a05bc5250a42004408b8009102a07c424080b683332f6c17b819885e700040c684bd0cf2000c0028b830c3a33147434199926a252c6f58859127a34cc449418d800619e4092800507a619fc33d8bdb0f1a1bbc49b885b1cde24b20bdc7750f76200439440d9806a00c424540038cf200145c18001000612f40bd8cc501b21484292864b031a06644be40d9890a35541c68ab505e63024007832101b105ee0008003097a19e40928b83061e1484292818d0cfe19ec5e8831f03a6184c6488cab00be0fbc0bd85e31cee104c6348994861f12f42418485074e0e8c17981d5169a19fc33d8bd1063e0c3c309897b071f05ec5d542f393060244735831f1519000e33c8125000a2e0c000867b15da000c29085250c96063433f80690333002c18f839280d326542608068831b14942908e6b063e0022034c7a10e961d343cc875f06361dba001c0011bfe07241c7818d002607540348c2902f60edc0b08eab034a000c0f8418d800206341f785ff0ace3a9401a418d800206646ff41258cfe00045c186790566001433d81250a421494179843d097a172c3a0864517a20c7c10b83f108fa073c0c68c9888fb1adc08b8c9b05ae05e457443f1808208a40dd875702b60fc221ec2b31d0e343c11185c7098201140dd81bd102220340ff818d07e3375c16742f380022e0c1598b3d000204942928521170619e41598e871a1e088c2e3864b098201140dd81bd102239ac386412580022e0c33c82b3000a04941f88dfe824b19ec0008b830cf20acc00284bd0b9635543a08485024a2ad46048321063e2f4205bc09705e602da21ac273154d0fc674382230b8e04d21f3c07900ee0454038821103b2101c165438f9cd6045c190831f13b60e3a0ccc50d021e139c6a483f70061001633f8b83063a000414f89f101ae098c5ee80050a423b940fc81ff05ae2ccc1af400597060c7400286790cf60a7c131817d000227c406b8bdd18122ccc1f88af103321e742e08e8706be0d6c10d8df5101a0f9c21e89cb086a19b434b8848886b11f423f84350c3215a45118a4088fb1acc241857f12c1066625e8d251aaa066400543f19922017c1f78e05082a0be43be400580022e0c14f89f101ae0c745c0826308fa13f4399880d000a0fc41d684e709be043c33c850d081a104420a84350f7a191411185c70cc9031606882a501891dde0c981ba818b03145ee41f183e20b52325c3f70c9618ac3bb479d91de20e443b892b10b2015446d478d91de24ac46d83771c991e162f688708d6f25f406c8b408acf3aac273447d854613f42b382a309fa11f230ec483090a0e341d3861c896312c446484a7104912c625184b1104d19361ed83d908161112311c9151236233c60389188c3b2ad42f0c4e71aea138a2b5c2a3167911f6290852508fa203453f45678a42149474144fd865e28c21c6c483090a0da455a84e6861f19342ae81eb02f50bde3778e48859b0b3c09fc1ef061d03164088266803f00c4019826680031a8c554800111ea007c17b867914bd03061af8359025a021200fc00111ea240c33c8ca6800319fc1c680010ca21a8c554801f064603045398e570dc610e44dd850f12ee072c3d68cad0ed233142b3401f8cf21d3c00f838d000219e433d86a31552031409f805111ca23a442388f116da161c533413f8d6a2bc45958449027e21ac5518886827f04fc27a82cd0dde21e45cb8b1711ba33146c840c5803e0e34000867b0d462aa418e829f04c605f427e80c500a2239447488f1144a299a062c6a315520e34000801f09fa19e433d80c5122a247c31188ce89fb0c7414f826504c633145308c0905ae326c5c68ac0818b1a8c554838d063a0a7c13280b90002007c33d83d3018a13f460d8b97162e2374662883b013e1ec227ec6ef125903161c686a315520c7414f8265017219e4404401f965619ec1c680010cf21a8c554801f0e9e0f4c27e85e10d462aa4000867b0cf22cac00f874f07a611242b580c5122a221c29d8aa28ad711241c680010cf619e400f83d3091e04fc27a82cd0dde15aa27ec6790446171c1598999026a30a470284e300be016c30082f1022a13f43328361101a110c66980848bc32394423888104e208b42f08cc50f19) (ReplayFast.packedGroup 6 0x2764712437f86fe1b84367c3350d9e2cdc38781ca86ff190c316837f166d2126523889a862723d44438313117105be5dd816e9013169c2ba43eb87d6209c252882c8fff033c67447d597fe245a1b4c14702860da44e442f380120bca3e8c6c91bd51ef60af81a08f6308a40ad81a68f1b220c13a88668efb13cc3934775805a00a468087ae8d6f23fc461889110ea2b9441b45678106250435b89268107020c63988568a1b14344a089270b36235a286c5670a1a23623afc8d906ee24a23a7c8e312e2245231fc0110c7d1b1644d84a51141159e2ca85668c7f0e8c6e4461d8d8a2f3a186c5a9059907be18580010c7e14a42938523040a080409f8aeb0bca16d46c2412d86b20d7c6fa830103de04b418645a386560bd416782030dc1132648b858f119d11c62d088d30b36248a0aac94f1cc211c444e412b8bb220da091c0470a460c2c26485290a4e345c0aa8123025601740978e1f09ca292c2d145ff8d42223a2cbc2350b2d16b650485788b2f1a8433b44fb984a25921fbc39517ad0d3e2dc834e86170fdc18586270b2e13ec36f45978c3a0c2a27fcb611ca913ee29485270d0619f4233430b8cfa0fdc3418e550b5a13fc27d85970dce17fc36f863306151d2e48a870112551d0621e85368b5b0fdc341867d1caa1d042cb85ac8e8317fc1fb86830cfa395429385290a6e2c4421e473180fa0d72185c4bb06150e060cb838086d30da427344c38986320a394c62d0b6215e20d7c7df035e1f6a35bc59d10a919b649589f51269199e3b3895910e917866bb8d7910390da621483690bc1192e1588b768c8f24f429e892a8c8b09c4448463b91ea32d448a461d96c219f430bc6831ca9184e13689568b5b1b9c2d645ff8d0619f42fcccb71ca9046636f8633097604622fbc21f02e206f22d6c59709c61b8c0a186df0c6604622d0c5830b1e23422cbc6830a52149c33e846707ee1a0c33e8a731ca9073e00581cf1a6e0b3a2c9c37f1d6d159e2d088d08a1b165c49444f992861654495447f8c861b7a23ecc191ca911ee2938529149d119e57c843d8faa072a1fbc683187d0fc60a78ad687cf24ec49485ed128d0ebe2cd859d10890e360ca85ac869f06542bc434b867237da1a0cc9d0c990c3e293852900190bde29389ea84ab0ca414f826482ef16bc0bb42118a5212ea0fec3930592139a0f3c63b0bf107760cb82a30337351c5974125800610e40018001024a16bc5888e5702ef18b46ee4125824a000c00083230cf232dc6fb8ad10a4e072c005800916b504960018001024a148c29381770b6a079c0cd81dd0011079e009800b076a190c5d4419b8006049400081770b6a16a429381dd001a203458c8a370ed2005401a8aeb180e1dea0bbc003024a149c000819b02ee002419a83ae8337002c69b8643033505de00181250a4e00040bb81dd8c862c3a0bbc00d07190496001800102ee04944f5800a824b0774000800302ee049400681cb199e20620eec001000605dc4f5800882ef0cd46d24125800227ac00140b3881a1112034c00d03f9000e001806900022bb42d781770a4a26640a5811500ee362c05986251e060952059c00102ee2bb403480770006149408a814b0b5e26646c58125072619e428781dd05ae057c2bd83b5198a02cc0f382f711dd079e2e086ef190223d20eec077068104962d78013034215dc312834080d300040018aed0b5e0e4c0348a39001501a60bb800115da16bc0018393059a14cc23d86b3053e19ec1d58125076204fc33f834b075e01a20ccc1dd03b105de001800103ce16bc33c839302ee004c51c800b022a052c5b28f030cfe2dec1878a6e82ef000400181e70b5e0e4c33c867f033218946008177173a043c1a7813f042237720ccc0010006079c0cc8077022a052c1a041998b5e19fc1c98679027e06641c68009075f07c44ff41998b5e0e4c09f800d0c6207c40fc867b033219721c9c42f086615d21c7c945125a165c46e434f82960d3c1c683f718a62dec168434f8292052c333434b8a66386c16643418bee0b5a108c63b03a617944ff83f7006907f6004838c83f307f40fc857683e307fc101857682ef073430085de8007000457685af000608440078013147205dc03c862f141607c450a8575032206740af8e23008e0d0406e867f0cc60d441a7834b0d660b5453284ca86eb15cc32f42d385a623ba187c05d16f10b4e48f848f120108460008aed0b5e05dc31782c90aea139c1d7837482ef2bb433c8003000216bc09f83210cfe2e6a09fc2cd10220b1c2bb400380022bb42d7813f1416000a09fcaed0cf2268c00085af042201e403d862f03e20b2450a8575075e108c03a819102be2d4416b810f027e37d4605865a827f16bc0bb8b250cfe04fa108c0010b5e000e10882d30cf2268c00085af00060e3418781c907ce0b3400683a5043618c44c54211800216bc10882d39472310400542118cf2268c00085af00060e3418782d306d208442738631021e15dc28681f9082a103432f438d806600d42bd430f89be138c08a82cd06d200d2001c9a3000618943c587d1021e2742169c679039200042d7857b0aea18c465581d9022a19fc5bd82d285ef392c27c42f3801a002c06c42f190da08b444440039346000c66f800d001600d408ec11d0575066e2bb819b02be318c6ee42cd8af632ac2ba42c9885a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x111c114816d101a053c07a80a700660e94386416d8882148c31784130cbd024604884c71df103ce05885b904c102c634280b081bb23b447f8d1114f502c604884c7006202c41e383c5190e088c72389f9161a031a058c09102da03cc07b80dd016201ec26384ff08f6031c1148247052905b607b80dd0162024426382b1008210e427f847b087610041eb40f780620ac4056815116a5037601880410562053c07a80770122131c27f847b0452031c123832707e1031e15880410f6206ea058c091098e0ac402080b1014e002421c821709fe06ec6558c870882197c20983d68163024426384ff00820ac407b8091098e321c019c2b1008217dc03082b10082088c2208cd307ae0dec019409180620ac402080fb01ba192c053814f0d0a05b412580f7060a02440638091049600c4325814f00820ac407d80b10b721a240ca800d1029031e0638d1507b2193420585f700c1024634280c70062192c02082b101f6029c125814f01ee00d41d2800d15be0242182c4890746260a130c171043a08a2125c23b07a61a140188041056203ec05384ff190e0ac40208223087e06ec11483db02b60e84019416d8d0a01040b680c7177105b6018864b029e010415880fb014e069c07b8da90062192c0a7824a81ef05b407b800a8497121c0d3c52f023214ca0c9c4fb1155037615880ad01b305445b840cb928224cc4c2893a818f172c27f40238232008a018c0310b96172477c4089889611244794031818e0c14020803100f2033c0a786890112032c0098a5881970c141588031029e2dc406380cd008202461258b688063031c18282b1008202445b884670cfe032c6b183a717720e842188031001e032434281a703760d443728e4681970c1423380c70562010410b8229037605b40c983b901960e8c24080d88123031c18282b1008202c405380ad01ce109c048826107b20e841d18d6301ba085c3bb4427802605b43448a0d001600c41d3881484c302441bd830100c2087413040c7860a0ac402085b9032a031c6b183a908ce0f6c053842713de27a406e40c78b720ac40208693060a031c0a3814f00e22dc41d280ad07b60f64205830118c201820cac195042e06ea291c3a908760f5a23dc223190d0c1626380ef060a1cd477c430588f60ac407784c7060a13fc64382231432334c4e9832d102113fe2e48c8688f7131c729426188f606ec1ab8261034d11ee03d8077042e06ec408835688cf0ac40208b7107b60f640a8840b08730c0435380608773069c03d8077077100c601880dd02da063c0dc44018826199464343b98772004406e437f872a27ca1b4c23b07a50d962258912861f1acc157887911e20a8c44a822d056e20ec15988c70cf21d944a5430b8cfa000217bc68f1d2d0bce4788d4d12590b0e3af88ec84f309e441b42158c022d6432e4211801a3562106c3330dc507be006800900161dea0e7c6350dbd05de195835882330c2c08c81770002343431b86df03de11ea0bbc1770232073c64384391409073e08c83650a4e14a457c8925061e17f40a6862709ae17720bbc11909fe04645b087f70b25046618581190a461b7c371820906d20bcc6738e57024a0c8c2c94119861604640e7800105ee08340bb8529042227346b941778012003400581cb02ee2d6a106cc191bee190c6b98d930dbd073e08c8c871caa08340e781d11cae1d02106c119062608341858751080210e4233821515522e8428b8a7108a608d41bf85f90b460b0a2fcc51714e208d42298ba111c6168e53186890e9511f62c8895686ff114c538851706263954643837f08f914de0a786d088fb238c48f886b05c209d44ab8591099226cc036884d02c620b4111822888cf17e421cc5270a52119a200c1191caa29cc643437f85861c042248bd312790d2e2bf8956862733fc47f42c391da1c04477420d9caa321c23e82f7139a14dc294843c82330c2c08c81cf041a000417b834b02ee0024006800b039600543888bc71031083608c81cf041a285c1948527058604641068a170a4e0ca437083130c92168c1858aa90d0225540e78cab0ea2184c131420d839e164c72b81d11249073e2948b02823319e408c41238bfe23f208cc1cf02460dfc10686e702310836091868106fe10040e7830b041a2aa2200c2f7139a306437184011ad50dfe18581230d021d440e785270a520c4c554837f0d0a19545398a3f146e29444dd437f839e0c2c091831315521a04106c7510d0a323c106870b124e21cc5908930841b21ac13a820c861f14a4293830f1c550c4e294852718320c3c59b80090016072c38580150c5a293a091c30b0ea2073c2c986850246273455489590d020ae6106870f117a294445d41238d0a0c2c3a881cf02462aa4340885112b238744b18af1041a1c3c45988bf18ca21f2106c91714a22452091c5930a4e14a4492863512c630941858df7040a368c09188b3116a22fc44b88bb02ab112430e41238b26149c29489250c6a37dc10283110a1e3094185857d146a08341ca82b902aa048c35b870f0625073e18581250d021d441bf8439196e0bd429385290b46073c1878a37166e25dc00489bb0d0a2c843b74439861604942c989610872395c36786e292c30c2c09285930a4e14a45888925966e38b40e5437f8616049417b843906fe306465b8323061e2cdc004800b0396) (ReplayFast.packedGroup 6 0x35043cd42bb8562277208ec51f15cd01a63eb87db101e2d3c3f740358676009200ac51f0f59003619e8c8c80170ddc4124009801a00240058035002a007c37f8b36804b0474535800b0012003401a8015004a10f400f8b3708f6255a01ac11d14d6002c0068009006a0c344dd880d087a01a4621801f166e11ec3948769042316944ab411d80d2310c00f8b3708f6002c00680090dae1bac3c386850fc20a2c108811d07f61d32108c01f166e1bcc108830d1376002c0068009006a189415d411d861a26ec005800d001200d408e85a71d510bb62ce83c283b7090c11f812103b60bb2186c0691886007c59b859108f600340058009061a1e1c34287e109130a2c4ab430d861a29ac00f86eb166d10f60348c43003e2cdc6b1800d00162034004828f087a2062186c0691886007c59b859108f6358c006800b101a0024186881912ae10f6136827f04d21e62186c0691886007c59b847b051e255a0f7c59b12ad01a600f8925000f072c00f8b37000e1bd4535402f87de180c280814d1571001e0e5801f166e002c0068009005e203408c87fb000e15fc0128211044606ec15382b10fc21f645fc87a10d0610f2003cd63101a001c3f2801f166e11ec4ab82750fc21a1421e4025803e2cdc005800d001200d4406857f0b1215ec4dd401f801a002c004801f002a00941868a6a804b19fc3f0867b001a002c00481190ff601a44dd801f002a11ec39b80250e9a14ec2c0867d093e1e8454c8a6d181a371c2a94069891229ac03485b703de310a244c00b001a002400f8015061b1bb439f41ef87a600340058009006a0c343a6801f002a203457581ee816f12240e584c10fb2002c0068009016e1e8400f80150df21c14535878702321a1424d87fa84d30ca4134449b97f21f8200fc00d0016002400f80b70935007e33e801f0fca385c005800d001212e43b481cb0f4212d426385270fb112d6005800d001200d401784b90ed2171425a449b89721da42e2800b001a002401a802f0935149e3b18a6b023210643fd44b98cfa12e2285c5110bb112e6005800d00121e8425c85af00021fec33d874d0e7e112c28544b98016003400487a10cf61d341bb847b0a4e1fec2258679097234b2293c00b001a002401a880d0af60002285c37708f612e6277845c893712f425a44198a2232b2130c5c7139d00862d78c00803f0034005800900420a7c00f40218cfa008205bc4b912f90086005800d00121e8401080b70546358c40689b70fc2126c3ec809f10320a1401a84191c2e0984000850b097a14c4241450b8016003400487a11886358c40689b70fc21da4339865284c3310c3f087d90016003400487a1013e00d44068261136a1d3433987688833002c006800909361f646b1880d136e1f8401a84190b5e047220cc00b001a00243d08419013e11ec53d441980021fec005800d00121e8427581ca8043358c40689b70fc2206424d87d9001a002c0048a57004210643a1449b801a002c00482a5003d11ee23d867d093507be67881ee8937002c004800d0f42126c70b848f0395116e22d8242896b19ec40a449b891a1226006800b1cb911ee59b800b001a002401a8d6308f61da43d284a9096a1e8450987d888f72cdc005800d001200d46b181cb145a12944df87a080d3002c034446780b607346e543a18742247a223c2d30dba2fba21cc2f318ba24420fcc29503f218c44b74431890205241664427897a0eac2da841389060e4c1668149090d102e2758b06880336fc2bd43ff982e30bc0678e3087f716744ab43f18232221445b890d1216189c66e43d98ff2046440b43c78a2a144444a811911090f1602d850a8773252c2898910874708d45aa43a1918a1bf44a5438f91c61d3c0ee845c870b0ddc682437591ea112447143739842046404442c986ee2712044c2c90112237a1a8cbb311250c3e5cb894a860b241c48885ed12150bce46d837712550b260448b34852b07e45154261901218bc186409d83e21ef2021c0bf0d42126c564403b925a0eec40b87d30f1223c417980431292166c254895704c2118401d823d014202742ab8a9f199617d469a426191e2205c3e987890ce226bc0b28169047a2fdc232892109ee0ffc393403b8952166c4ab828b051a09841a287d30f12118422e823d013a155c54f8c2d0d961c843a9803b0e2614e41e0404387760bcc478892d052a0b24490804302ce05940b4885b0b8e0c1447888170fa61e246108bf7061e130441d809f154a13dc3be4043925a23c41dd82f3052a24841a889af0afe289c42d83050cea30842258913024a0c3c45784c11076010c1708bca86a319c4182c45d09ea2f2a164c29507760bcc478892d102e1f4c3c48945071e19e44a583730be6154c2ad86710a8214fc0b4898108c10a5647884a31241098611d859b09523b6c4ab424b813e12ac23042478172095a115cd1111d9085e4fb8911123e13ac47741dd8962233c255882c82db09d40a3c59b180504c62db81dc81ef133c24684c7098a235c475837709d62712079c2c907f502c60a481a6812305cc115403380820ac40ca8223088e08a4406814f006607ac1b04033808200c411182b1088e08a40c88033029e018429b8361028e04c407a403380ba017c2208179070a182c1ba83d680630ac4020803101ee02c42dc81950d2603cc03080910446)) (q (ReplayFast.packedGroup 6 0x2dfa181c223065227e424489d302760c0a244c32905360d6222ac48908aa22ac450887b0ff61a44358880d942e0ca43708d8b044d1ac677488a08d231a441948ee88d2319f433f89e70d22099435884850a5a373a348c11901a21a423fdc48916ae228239ec67d054a031426080d117ba00042438be5085e052c298445588aa1226450887b115a1a0c34086790d0a226c45188ab10be129435d873d108216742444743823224fa39ec8a9115a228433c88ab0e8622bc39e800783a2337414d8329142e18cc1328149000d1f0666e8aad1c4e34f23a1c8ad114219e437a88aa8d7722b433c89531155042644b8679115a1c2445040978212025a09fc0c5027d00be08c802e81bb253c06e46398d7a1d0a1a3c6791d5d0bde08c8e468317093c1a341898c6e062a08dc69f0311043635182f680e304340384109821201c2088c11100e102a60548070814f029c0384117822e01c2045c08b00e10046008811a801f003c08d433b86762042258c911123e1444480439d819220d20eec4b103ba238a00fc43d073a007a2fbcb6108f6356c296801e88f72d8436f86e30c7a0cb400f424787ea17da0f3c1e7048d0f1e35d8b891159091e01286391429062e0f1847a819319e406440f7848e03ea064c0f70cfa000448688eb128613bc06483c7123504fe06882a501ab011c06a867f1ccd032607b818b01ee24c409f888f07a608b4064867b0cf219f4493894311d614ec2d4c6b9135104fe2d4813f0cdf0ad419482630dc61b845568433195516a66cd8c6683170c2c486406f82ce01ba07bc18b118203dc4a286fd1235062e0c588fd056a19f433d88eb124e19e41d988d706ee250c4758d05123503de6338d9b0232243436482b50cfa19ec475891b1dd603dc35985b50cdd03de0c5891b0232243433d80f714a510c6191835a8767131c2da86b2831719e44a1818b0b6e21542d489270afe04fc33f8c5710e60f0c49c418b8cf2250c2ad8d9a827f19e471e8942818b0a942608be512be031409acb8102690316260895f07662f940a580c4826b062c2408b288247052c09f40c9819210c44a240c98072250433480c9007225042da8131026a048a064c039128216d442a867b0cfa0f4c09a892711d623f409187c1193e16d41528265019203347108b8a886300e44a086970d3224c421388fc878f19ec33742b7922e30ac490426f8cfa000a0bcc0c102f2017c4f2413d84de207c42e828510f904e644383c71105000e3fd880d000216dc2ad8002826b10c44f440038cf2203409e80010b6e0adc08c8003044604d44cc84df09c62bfc50d8139004a050c15d480d800216dc33c8119027a1fec159822315fe20344cc813509c6137c5998a1b06be050c012480d80022bfc09882230566343c2db84bd141604d402280251316098429285731d56138a3fdc11917051fe608c8e86827b0464576407d86c20d6409e807c8fef0ec42ba47e58fca046433c86b48fcb19e4102447f8dc627ac23f8791866e0092102cb990f2224f20d2c20503491f8642680551229002e2588a5b08ba002c41741e18442078418b47d9906a21cc5f688a88f6314ac4cd47638ec620e23c8c6c3122106ae4598823035621823b1c91f14b623ba137c79104de2182348c763113d174634885d08f4b343431b8add0296069c0068ba5085e29da3d0c22f0c391e661328263170e003c0d14789963a00923c3c4eb16111df6483844b11c906c602f805b0a1206c23bdcaab122d1dde1aa814f0d6e19823b2c76511a11dbe11089e48ed301e403b864e8ecb218c44c88450f8a22c23b1c85f11362fe44104097812e01c23a9ca290dc1073e01281a7039d1d46457822f10f11d366fd88a70d8e242a1b2c36511e11d0e18c8e8e886312f42da83ab12e610cc21847418dc60cb4012400580ee0012388c2690e22213239fc21b06560d7a388c7010d0a2162134c26d107a2f0c421828d1036213438886f50e16034442d885504d2285c53986908e6f214c2f6884e8e43089c370471386ee26bc11e84608e23213437a870b10b6215450b832919ba18cc05882648017002c4134401880215d2386cafd00491bde0a581a68de710f437140ab815601c2368c0b91521089e21981a683f70d6c1b081fb044d1b3e28984d08337065c2d9819a8d6f18a431580248d4f144c36d442d8bbe10b42f146938c722d72204c5df0bca10241fc468f8dbe1b84588814b004919c614d89f080b319c4225890d1222233402c89068ce7296c41a466f91ae2c2449340b381663452329c6c31d1519264f686010c270cdc19a80248c0327b43718df70bff14b40124435845a10d216ac1d505a90c36196832b061910c6243843109050fae1f58e8c8bf30e4c166447b8c6e11ec57545f780f618e469345f5919e144c46e45a5864200922d1c83b050222520dac48b090a0eac266407582962bd2039c5b3044606d2038c07100ea01cc01245999c8e252474b86250b6617f468986f68b13124c4ab455b856a13043594541898203442438beb090914fe318862f0049147e28f89108a7318bc56e8d450856271c701866e8a670ea45d1452f8a7630da294c9150b322132293c9070b32212a25cc52b0a5a0eac1a78024852f0a5c5ee44b58c5a30ba24dc8c7023222da1c0c33906760e04012447b95aa179221ec52d0a560c3219ec0290056) (ReplayFast.packedGroup 6 0x268435d41798566088c2e382610cfe06f40ad8178832f10841b340739cfa3a1414d819700e515861ac8b2d02590e263e5878112d1072e11185bf1a262dac1c486350396238c29b89a4871316fc111856116d619941c4838708852086487870112090e4e48287051219048e1c98122903723f438288f484fb08ec13e883f04e6206a40cc7050ff91ee612681758d1205d23c8c13100011e1626a88dc8d2b1a8c723441d8076216c1458948883704544d043c7873e106c20e84d086cb18ac2ef81c71739034e6dc8125078d025e0698096807719f434a867f10f200ec49088f100020d945c1867912963a1c66287b88d2b2e0c01d842700761a546628aec8d2b19fc43c8921107619e433e894b11e20dcc34a403b8cfa19fc43c88dd0cf600ea198c143001d0cbe1678331065e0092369c8f5110e1b4c435477d8dc2363c36f473789722b8237dc84d12322454541886a8d9719f4470468f8a921a8c5d785830b3224da327c5b9147517fe14989568937144428a849a8b9b1b7c3708335002915e6256895688ff27ac012427d8df6207413e885c885320f44238bed10350d4621980b0861f1e44371401f96221ec400f4305801217320c6c4ef161103ee05480fa802b14ac2ff40098d92218433e86cb00122e14364885300020c14225818d198a005442883771afa17b20c6c18d104d02de53987b115f602da0c6c8530d920024000830508961b2c2f6867f061d00265c286c9031a1b241a88b850d920a0c1f385af0bce196c2f6800908fe10943474109885e10a426f40098cfe042400487848a6716cc0cb8578898b18bc29942838d92217a0c6c62d06a1047632e8b6b0c9d002633e8853170a06342d786c90012047439b82e1045e2a845f68015104d06363848ec10d92002408e823b098a1b2408e873706a22e142ad82830d92179c08c83050efa208443d862d1c110026364818d170a171c36485e702320c1427687091d82088c5b58a730cfa0024429832d0896296c29b8826898b209c5f684c48efb17b42768785170a17343be8851198a19f44138a8f10a51df63e68497124517362f687091d81131633e885286a306342f6430f94b61e120c6c6ef061d0616316881881ab16bc35940158d462e1426280150e46061200ac351002a063445d401586a21b2418782a50cfa0004182885312462e14662885101aa0054141418d8d921bc418741858d920f9c0c282b50319035633e84c5170a034439180d4898b123426084c5098e000442243518cde063645d87091229061636483e70cfa00043be892315e21cdc08e8351030a063418785cd091a13042638bcd0506295442845cd8d3e19fc35982f10afe33341888ab11bb1063649186c906a20f9c5788737170a39642e68cc5031a331a43dc53f0012086c32e47dd85421f722fcc4870906033c2fc4833881a110a32fc53f0cbd17b62f68914823b20cc08e886187ce217e3a587010bdb17b448c483586520da63708227142d0a0e47d85ed11ed04761b488330e6e0a0c41a8e790bce1e14138828b06a20f9c08e85af155a14fc32d8d970aea108c012411d906620d41418e790e6e1e1414583e704e20d4433e8853198a21442a08001060a0224277885f11ee248c2488399023a19bc187485f8bda0ddc4cb88fa90a723a42f688e490a323542f688d0908b2f345104541984619bc2a04833850620d473c86471256216441988770bb60a2c1f38cc511b619f42cf89af11dd20ce42c883306a209fc33f83e690830c941938024906720cc1b48e46906720d4141836907ce00e408c832913f20c1414b80b91202247c36e8ac885070a0c42c883311890a0e39b884111760a3c1418de690831cdc2f688bf10670a3c1418832906b210441388350e6d1e163c2886c9083216441c883585120a4c419c3d307cd209e41985ed105d2086316865b084a27323fdc27f07f505063168d42812b02540a0800e812b02540a0801088ab16e4011427b8ff609ec44c85890d02228c1c288ab0b361a1442f84a90eba11523fdc89b070a22ac34185168f4b189c37086df0bba10ac18646bb8c4a31fc10a8ad48c4316cc689427b870a22ac2c486850d021a0c42f88a304f62294413845484f71624364827b0b621aec4544589870a145c455427b870a22ac28b87a5113a1884452838511561a0434184551146226c13d85830b111e9631088a5070a22ac41087a5115d09ee1c288ab04f61fec44b48278d8a2c82410c3851156214450187b114e61bce18686f28ff7093c1c288ab04ea0a04684885f00622082310c621115e0e1445587a58dea2282310c621070a22ac5018c190c5a382450a4621870a1882029c19700a60a6c6a3474d98ae343419487a48e870a7c359453588561bda1c2cba7175a042608483850e8616bc33e889b0cfe343c42f86b30cf635c415a829f104210d443d43858cfa226c3a68385098e12f445088211cc219fc654438591321fec260889d0a6a228433c88ad0cfa0e1444d481993b2363c4e647fb9042226433e889b0cfe217c04f874d154a14d23a6c74d0cfa226a3a6c4570cf23b8a3a1c67b0e8504fe260813e8e8719f422a8001113e1d0c4578bc11146226c33f824f114a1a5c225853b125d1d0e44d8001113e112c45288a30a7619a433c869107a62a8c22a458f8b1e300a358c7430e991a4645683c70232))) (q (q (ReplayFast.packedGroup 6 0x75c3e18543044a091413e879305621e6c08887af005600a419e82570f2e08d40ea879e84fb00e42c88e40848b0a741948bdc844b04443d782250f2609fc145879b0fe61e5a112c1110f5e075c3e18543007215143cd82750f2e00c434485a11c8107be3d181ef0f9503963e580e50f4607be38787b681cb04443d781cf0fa607840eb87c30a8607bc3db84b308fa1e4c072879b044a0914130ca730029096638087ce848b073c3e98039005600b437286190ad9089601c802b005209620ebc62703ad03960e787d306521edc25981e103de009c014829b044603941af41ef81be0a04146829105261e6c3cb87a306061e4a0f0c7c70e161eda0ebcd5b061a1b820eac2ef196e157c00a41cf8dea1eda0d8c29304fe1e3c14b879a829b11bc0d8411182221ecc228869d005200b423c85110f6d044608887cb0d3a11bc0a687ab0363124c3ba414d82221f2c34e802b005a1a1c3dd858313e504462b1830a81eb16c414a40b5928621cc13e87d880ff2dfc363891080d33a9c46584a911bd00be0ea81cd0222042c1f68060804717f433c86830d0a23b443a87d100d224cc011807f0daa1e9427489491d0a02d4017840717f636dc2ee891d0896186431486b70a2603d46f182d1020231da07ac8ab0db605346dd40b58bfa19e434288750fa201a4011807f0daa1a0c07a85dd0bc61adc0d8877303de106c0f080b51b8a287a0d8c5fd0cf21a1443a87d100d2008c03f80f50bba1adc30c89330f4a3a144a486d50d0623b45fd8db70362112c2748061123a04a4289814d11221b6c188831905a222aa0a6caad14b620da07ac0690cf224cc2fe868510ea1f44011807f0f4a252436a84e90d0623b41ef80f517f636dc22586cf123903d62fe86790d0a21d43e88069004601fc36a86830ee6140c5a2836503de135c1108025143a106c50f80b480d317f403486250bba03d436a8407029a2cc43b9844318e905362fe86250bba03d436a84070cf201a431088570bbe23643e8868510ea1a0c4768daf0afa01540af81ff106e06845568b3707e610846b48c751c1a2b5207ac0690c4a17f42ee8621008e19e442b85df11b21f4434288750d0623b417a877f060e0c2456a83ed07d2100c330857d04360d4c1aa8055076a075c0128837055a033c07a40238cf223642fe814d0daa073c01185010ede1dca0e7c6790bfa23640a686d50d0623b45fd844b039d07be33c8023187a1dca0e7c4e911b223b41bb845d094624720a6c6790efe05345fd868311da112c1bb891d1a2235f203fc77f0bfa19e42208681125201a4499807f10ae17245db40698c4a01a203fc679039e01fc4a441cf8bfa1e9203fc16700fe19e434182f5115608bc16c81cf11fe08fc0f78644829b14040a641ef8efe110433c82f5115608bc16c868311da17f462d8245106e026425f877717e5073e33c88ab0d82158c11788ed08de0bfa0bdc5c91a2501fe33c8a3d0a7614f4499893b00d316c42fe8d1303ed019e4c584230cc5019628f890080b3085c02c800b071d018e5ea89010962224c47786a117ad01362db804b8c6e1df201fccb70dc61b7c6cd83370c66073a00bc049002e317c01f404982f6203c429806300ca012c0338049009a07bc3bc817b101e01fc3ed884510321fac40587fd0dde205c05b87f50cfa001c42f87f10fc61eb4656806883df07bc0bd880f0ffa1bbc42941ef902e05ec407807f0fb616dc33c877d102618b42e3417b80fe1f6c033806500c60134024804b07b219740bd81ef0afe160c2ca880510161ff443d870f102e1fac31689cd13b2088c3a98b73102107be130885100960134031806500ce012432e817b07b201fc3ed8223044a205c08c87fd0e0220f440987f103621a140f787df0fde1db42e487d71a5e08a2112c8010fce0f640be88270fc6089401c88029003200443d881690030f64413814106460ef437186e105ae10cc0a28caa87b30f643f7883f0fe207bc400865d8cba1ff241fc7fd107b1c0441f41ef895207ba1ecc7fd10f60f6403f87db0e1e1c2c38087eb1016204c342868310c220f43ef48618446218243dc6f50ff921861588cd280e301c4030483f8d06204a413c7fd104e1c3c3f54827907e1f7c03f87db0ffa1c2c38086f51016204c40b83d904461a0c413883d907a1f5a32ec7010cb9217e288851507b107be0f78225844a21463f5870f0ff90896112826184c2202a413c329142e1b8429b8433044e32ac35242258ffa01fc3ed8223107e1f7c14682750fae1f8c37a8817142e0ca453986e10a6e06be00a822680ff209c40981af101e089441388130d061fc43fe81af101e129403180650096019c024804d00fe11f43bc4827835e209a41ecbf90fe106be42985c700c6019402580670092013403f8779035221143f5867b07a619fc33e817b0fe2161c41e87ef198a1f5c14481ae907b018c032804b00ce0124026807f18fa1de232ec681102501fe428880f00fe1974409407f907a1f7c428880f0516012c033804d00ca0124031868102f6059c2ce807e90a32144429c6791025214640c880b0b5e1ff43778185102d211638487fc907b20f441fc65d0d0a204a41ec67f101d209e407865d8e021ff22e3c8191015098638587fc844b0a2c34287de83ef18942fe85df0bba197432d821503ee10842018225004a1dfc03086d50252) (ReplayFast.packedGroup 6 0xace33f8869060219441a2835710560d9447982b312160fc431385710dc10ace33f88690566212c33d89070cf2244419e83c286cb02dc1804357860202dc33d8907198a233433e88e106ee19e410b8905163e23ca1a9c5af0ef90cf633d82b30a4e2434180884b120e15fc2c3818512110c0648286a317f600ec377891085671a8c5fd867d042e1b2c159882b169e233418089110cf6241c1a984c10e4606b419e4353920a19ec48382b310562d3c466837709462712159c2b307a50cf64868adb12110ace15984a712090ace33c8911067a0acc04f867b120e2a3c55288f3167a233219ec09f116e0a14174845f0cea090219cc3330dc210cc0e88a57029205145d843098dc214d42ee43018d462fea157c07b00ee069a154c9eb07c90a5e4f68dd107c90a564d488ec804f24cc476832b1ba2253c61a802683132b7468683231ad610ac2178188852320ac288882c827704ec132428f919a1444467427d80be0f120bac72d02e900d619c803484b3282c29f8d970049092649d887104ea2232081c6971abe099a027c7470e8a1dac0b2804f02060782112c91d11fe3b842888119121d086e5e188571c1e2242109c53b0b2d073e0e7815c84172164377884c809301241c441db8092076a013c049004e12da100c049004e25fa0fdc0491bc9006e0138049003507d60138c2683df009c5fb41e780922ff20f0c0270e31073e0138714834b009c02489668317009c024871e82ef012438e404f8092013a0bac0490e550586024871a82bb0124393415380922f8a061c049018504f6024898881ff22e424d88b481fb0ebc5f4884e81f32a24078c92b01d723bc32382f30aad03a60a2822681cf221c43e87090cf2224a056c3cb1155029e2dc81e680ff01fc348402d805a0c0409e868502a612fc15486a3049203e40d880a701fe02b41a680250cb2391a053c4bf088202b401280a7043603ac243848507922c2c29840ad8d46355c72340a78d46009439f8e46805b054c342813d097e0aa435180ad049a00b41d380a701e203a424281b101ce14b472340e7804a1cfc29840a78d46321c053848501fa053c2988025043605da053c6a3019e120401286e71c8d00b615480ad049a00b402f813d0d161a1425f80310d46039c241848701d205740538689102a07ec2d8835b034a058410080151c8d05761bd89c307a902b6016805f006205d40ae815b015a1a1409e8695031600520d8c6a3190d062e351820b190d03e60a780cf01f102b6342813d0d461ffc72386a3190e00a63d88028805b04f4056802d0552062c00a832b03620544030821306b106c600a832b05520d6a0c5c4bf0d1600c415484830ffe18fc24283a7004a1a24373832b072211141ee80eb06ae084c67586e8815b04f425f80310d4602b40a7802d0362120c0c583a7005106c60a880610552005410981768317062c1d586890b9d039e073824c815b04f425f82a903620e9c1e480fd01fe033c056802500c2084c1b041b18d0a04f425f82a90d46391c64384830e7e00520a9c6850d460bda053c0a702a603e2073c0e7090d062e25f8482827b1a14015401182320aa41778975064604f44dc8359029e0884008800f014e1ee20a6c8e10a22238a09ec2ef086103960728858805700c4015868b0d1204f2041c6a312ae020c42a83fb124d04f6351894f0e96255c1fd8ded01cb1c04426402d8d46394a015c02b04fe1a14538402b80621c42013c0270f9e00ac3e587010f6d00a63738024804f1a0c01387d30056073c3e540278f5600ac3e580270f2604f43cd827f00521edc01687af01ca1efc01587cb096a1c2c3e3413d827a1e5c0138793005a1ebc3d5802b0f9603943df818b029a1e9c3db84a503620fec3dd41b1875631442d586410af62eec166414d805a1ebc0138793027a1e5c0c5814d0f55062e01587cb03620a3c19487a2829b00ac26a87ca827b009c3c9802d0f5e00ac3e5803901ca1efc145818b067900a626a87a6804f00b43d787ab00561f2c07287bf004e00a409e87970f6e12940a687a706de04443c78d7718e105360f087b7005a1ebc07287bf00561f2c0a687c70c5a166c3dd838d002a1b7a0f0c7b70f5600ac3e584a5027a1e5c01687af01ca1efc3b6878f0fba1d743cd414d80561c2c3e5413d8f6e00ac3e5868504b104462dc83ab097e17e2016c7ab00561f2c01c814c805704f43d180e50f7e04443d387b70056046433f87b30f2e19f43d58bf90f1e0ad41d9402b80561ebc3db87d30a2a1a64016867d1b121eaa09ec7b70cf21c243e741118cfa1edc3d5867b0f760ddc01587af0cf234143e7402b8cfe07843d181110f2603943df84270f4e19ec3dd859f005504460f081110f1e03943df84270f4e009c014867f02621e5c33e813d19de1eaa0f0c0e50f7e109c08880450cf607840bc86790f8e1f3c38287b683c31e4c07287bf084e1e9c33d87bb0b3e04443c7867f0f2e0a240fa411181ca1efc21387a70cf61eec06284c10cfe1e6c3cb81ad0f2609c408841ad8b6e3222088c59f03e900ae3cb802b004e06b2072c56301ca044434b86690fa5044607281110f5e07840f787bb0b0a161c3d387930ad62d3c25e8a97167a0abc1e9813d067907be33d80e483c30394720853b18dd075e37086df1ce20052072c7cb007204443d781cf0fa60784072878f03de)) (q (ReplayFast.packedGroup 6 0x2be057803f169e19ec33f877d0c6e18b473d40af807e16d424f40958b5e0612045cc6d06b500fe33e88db123e23bc2518119042e19ec21c403d824e0252015c6c90a1e00ac01e80ff1b360d243848a05007e0e1416e8919023219f433d89f7060a2af201ec02b01162efc13786c90056022c5df8e8700761bbc33f8d95041600f433e8cc5024a170441683851dba2a5462d403d8d9200ac0458bbf1d0e00f418580af02720a7c359867d09962ab429f8d970aea0094211810903fa196c0e481291bf102be015808b00761bbc364820b177e19fc6ca8271015e049433d8c33070902be33e802a807b00ac045803b0dde1b643648e870b5e17142dd803c8117143c045881b139a23e404ec6e30dbe18cc186408b8a1e1b8c015850f065204e4195832d004a0c4423d811903aa144448c808b122e027414780af198a19f40a689f71a3619fc4d28a7a815f246c2c6884d169e19fc369409d88f6246408c81d508a20e642c58b2713360e72045c50f06560cb423f402b8d92143c1128dc30626395472380190e020464482808b052227340154067844616cc03385748057143c50b8a710232241422886e7003200e4229809d015e09d4435802b0d12233c5e6839908ea09444f940af8a1e1b9c04e895681530cb429b409d88a6164404e80e5061a0094052c2230a6d0276229857f0992164450c822301c9022e22887010d92022c5388329196e38bc28b8453013a21ac76e828d05c211f4120823f01ca29440b18223053624542b081ca813b037c18180e50b2217fa045c0df0502022c11a822d0a2e21ac4ba814105de2ccc229873508fa0392045c0bf050200e44c68475062238bc12b89570aca114a01ec8cf0c76245a00cc1e50932006448d80f70dfe1b7200cc6a3129e1a0c05486a30566277c0f2849912b6253c00c868703521b740598e551c8e189c2ef8cdd013a1e9448b40198d46253c00c895b06fa00f43438683194a39547238b610c4e1b7c7048b9f004900f605486a30566277c0f284990c161e2c3c1891512320bb436e401981521a8c15989df03ca12644f1895b12a2253c057803d01161b7405280190c161e2c059c91505da246200ccc930116105438b85e709d2016c0948019158a228200cc687122a185416a8018814b1a8c4a780af007a022c15989df03ca12644f1822d1dba02cc443408b8a0e1e0a01ec6a30566277c0f28499129e00f41168edd110e1a0c35180b313c500f605486a30566277c0f28499129e00f448c86830dba0bb4622403d8d46253c34180af01521a8c15989df03ca12644f18951129e256c36e80d9188a0066045865101be0eec0b3859d0516090c11f812105d60ba400c87390e5e1c9401e80a481b30a2c343891502ce08fc3e682d911420b545a382f90252136c19840af8d460acc4ef80a90516079424c89e3129e02bc04c8687122a059c121822d1dba221c34180b39caa391c14e8329142e27c41a886e0815f1a8c05481a903ca12644a7895b091a11b41c38915015e14ec29e89170166246204ec5b1013a2842059c5b10c4a07dc72a8e470a7204640a08a1108121d345b087bc815f02a435182b313be079424c894f12b612342368387122a059c2ce8b3e81531a8c0f2849913c6253c4ad848d109a02a4059838300c202bc06c86168167079424c848d12b61a8c4a7884d0166278c02080a908da02bc03080fb01ee321a07dc5c908820f7206cc2b101b102a60f28499109a03dc36e805f091a256c351894f0d0e24544f1804101522464141853d01f6043408f891b18b21654571411f80820aac0198ec6821b1a1c141891900be245402086a3122e043410f8ec91c8e0ac41148a1903d60c341ac410d922e160c29e8ae318b103ee42686a309fd02a607b895b0d4613fc086805f0d46278c4ad8041129e12340548daf0986065c1ed40a981ee017c246895b0d46253c4f1804101520df462c812f03c502a6246895b0d46278c020894f03ca126407b811f02d602a407d416b80b6017c0b58ec303c61e2c0f48c590c9a0d042b981b681f712344ad86a3129e278c0f28499016603dc08f810d00b6017c23681e302e603ec643417393c601042468341025f189c723411f83c618a431e811e821b1a8c17b80f78d460e5a059c6a313c6253c05982b10d0603da07dc5b900820aac312898f06ce36bc26140f783ca126445c87030db902ce35189e312b601044a7848d025e02cc3da80610706103427f83dc81670d5c246895b0d46253c4f1812f0566277c0f28499043a05cc07b80b30b86115448a890504fa114464a810d01f6221a086c307043a122408640fb922e14ec01c8aa281670104059807b01f6031a07bc21d00be010401c85b90c9e06ec62c888702fa11a4116827501ed05ce1ab86a313c6256c020848d0b9205cc155803282e7079424c835712b61a8c4f185c902e62454020833d02c621840be894f0072245c29d8583167e245c48a837f09850d5e246895b0d46253c4f1812f008211ac65d433d8b92087c0de412f815e04bc5b842b38d461a2c4a742ab875210fc1ed41e58d46253c3418cfe831f1a1c4a740fb80820a84155806113c20df40dd818f1ad203ea0ddc1b903ca06ea155c38308760f7207ac5b10c5a03d467d41d597920acc1c940e9855625d465b81d501d2350a159c9050cf224441598709116d) (q (ReplayFast.packedGroup 6 0x2034062811903aa1ae422580d306660e1433f867b07a636f411784570cee340c29d886e81a7013402c80b68017002c02682a5098e034c06a82d901be22c4194835b01de095206fc67f05d2218a06ac0010e0a002c26380d3009a04640ea86b9000213d4064867b0d9a0c14384862719ba22c2069c00b098e123402c802b08ae034c33d8a2081a7013408c81d5031a0002062c6690099002e0268059101a002c6cd40b78dc6348c390400b80b201340058329053e001c33780050f321b8a005c04d00da0e1433f867b00b2093c22b86c907a6002c2e286b304da0a94151842917da06ac3e287c88017013433d802b02320754225800109ea115c5ea8a2100162c24391876480b302dc33d804d02320754225800109ea115c1e98059097a002a02cc04d018a359402c804d018a035c2958015006a098c655894c80b3013406283d30232115c36486af1c020974371852b002a12040e8864d00b10316242852b0a5a00d46e740b7809a0a9426080d117ca2f74133852b067502ce38481aa80db0ce4106406590c6027c412404d80021bbc01d400390ce32fc42e40018cf619fc00180010b6a245448b853b00ca172c426857f123617cc577886a8003019448d89150be6000c22b804d0002245c4fb853b0b0201b433f886b15de21345a78a97105a2a3c517406d80ca366a026c00308ae01b44fb804d145e131c416867f151e21aa026c0650d923a1c032891b009a1c1c3a188b8809b115c03689f7016e019448d8003009a02cc294867f0df502ce001867f169e2b62026c04d016502de213800280db0314032c00300ca12f433d83d3122a02dc41680d3110e01b417488b9086a2a5c4c840d38006019406985c5097a1b24359829f0691034e25e8d5703a21c3205bc5c5097a19ec48a80b707a5019600185c508ae019400089f70cf60f4c48a8277098e02de6628b4f0d6622e442682a505d201bc443406591ea000c2e28065092a331445c81850de200ea032c0030b8a01940c2892080cb3a4403281d50006331433f89a51819019622b8375005623d400186c9023200ec34c8349198a346c6078bd701720e54662882d0bb2221c14f8ba304ca0c9c29f400381a6035422b867b0e9e245403280030982156c68783d30b5e1dec426400381be00ec06a84570006233c5ea88f5005602dc34c85af1a322f5a06fc0d50006034c46785f70c4e0d4c05b40d588ae19ec3a7800301a6246c06289f70dda24842fb8bd51389031636487f8800719ec00140b7818a245a001c0b71232245429e85ed08ae1d3c5ea88cf01aa000c6cc884c81ab115c4fb82c8816f246403280d3098219ec48a80d51a1e156c42685410b5e221c05b89171a6600ea06ac67b0c4501961e980d300ca19ec06a40658476019471e40d99a860a7c1068df313e210cc6b040d5808a20b446781790fc1034e36488b90cfe21ac540891b01a620b44d28349050a0ba45f68241070a08b4073820d0666276419c40d388ae2a0448d841f01a6233c0628095122d034e04a84c1122e1c8c09f801f0fa9031647a802b0f59019622b81dd02322414225845713ee269a031c6fd007500fe33c8021804200fc1d04021807e039433e80630cfe21dc01088ef0cf624ac6628839084e027c480891f1c96019442c85db051232fc449829f048608bc58a88ac80cb008403180e5084e00fc725891f1202331441c867d11de04c4656889280c72acc33e88ef000200fc10b830108960084072894b0ec6331474a40478da2040a010c06301aa0a9406c804701ca008426080d117ba257c5f2826719b63632010c0c501a619f447788db007e252c48080650d3212443d68bd7126a0e5401040d980c604c449a80d501a6018c46d867d11de00fc48f83b90f5a1cf448040d591b619ec01f867f10ee19f447780d30602112c179824b1071031646d867d11de03144808491007e252c069806501aa2164180844b00c604c467140c581aa216401f806311b619ec495894b0cfe21dc06c80c50982257c75189351c660e542c2866c81b3018c33d867d11de0bcc46d8839026212ac06f40d58cf624ac0d480d50cfe176a06ac67b1256236c2cf893d0cfa03e2069c06311b619f433d892b0cfe1e4442c85db0b3e03ac33e8001007e19ec03187910cfe04943ce83491d0e16bc3128c7f042a365c556819d048e0092031c67f0cfa018c092800101a60364260867b1256236c06a88590b3e00fc2ed80f11d0e18942d786bb1802361c2f2406381a6036401f84c11c9619f4480867b1256236c06a88590b3e23bc03187ad072a24d4743867f0b5e176c60080f081ab19ec01f80d5008a0e840bc8e8681ab034c260867d091a19ec47782f30cfa39fc33e88ef04de085c22e40d381b2034c06a81ad10b1035606988930cf619f446d892b0b3e0f4c0b380d5118a03c46b985af18fe05f4138822d007e281c4a540d581a6036415a80d501cb00fc74340d38cfa23bc01f80010602112c33d892b126a14ec4a588930d36034c55183d281bf027c06f40d99566224c41c867d11de19ec495831b10b2000c33d88db0cfa23bc41c809f007e12ac17980d881bf00fc33e88ef000203664e08300817f10bc133814b102100fe01f849e8167046431b85770aea0ea41d28409015f07fc3de403f807e247c08c867d084e085c4778901015e20e433f8a5d10ed) (ReplayFast.packedGroup 6 0xe1435186c70d8203a207dc53d136103e636f894d002903a6052811901a5036e2a189b081b30c14366408997aa022446f8bc514a9018e08c80a4807719e40108001189100261e9803f0002002406c8095045a00ec68380f90fca19f409280891cc619da01dc67900420004031867b001219f4473884711ca161c06d86790042020401d800100c6002407c80d9012a19f407d40db8cfa036c03a8eb281b719e4031867b00120084000867d11d6036c473884711ca03a474e40638cfa01d402888b311c63acc040806281f723a44738bd9108d002633e8075007e2e4c07d8427001103ee09280d9012a022446f800901f633145e28cb281f7014433f8865108e03e447488eb19e22d0a004c67f1192014442380f911d2219433d88e50a7a167c5778009007d03e633e86790042000407b8051108e03e433d88e50cfe219464288eb1a8a170207cc67d0cf2008400080f711ce170431b8d4281ef19e401080010cfa2e4a06cc67d0cf2008400080f7116603642e040f78cf20084000836281d70e1445540d380762522064c3e307c2073a052c1d5121e029406488b6817b0e9c01240a5814a242448281d5121e1bd438580eb1226243400c80bd01ce27643168885065a069c21780f11012034c42540f1844616cc5b940ef98320052073cc1913d61d0206ec2f5064632dc3708227028a264a06acd5b16c21bca052c0a501ce2fc2052c0d5120e075448780dd10d2241447084a50dea1c2c0758b2114a2244c486888505160a34194884b105602941b440eb920a075448786f50e162434014891281ab0354073c1d5104103760ea80dc8053098425d802881bb208406e40d38ff6241a007c127001d02f60ea890f120a034c45b832913b21c2c486403d865e00f416b407192ba02f405d813c805f074c0e6802f004a0fa43a4807081cb0c7c2d240df84460a9c1ac40dd8d0a244206ac6811221034e0ea890f01931c3c48240c58dc6266c01a40b5926e046448440b3920e046449640a383e2076204ec09511221a0c53840958cfa220403ac001007d009e08c890f00b235ac48e80751276356c0c4863d11fe114404a8c871b861a0c34086851bd61954476822b129e255436f83090bce26b4013409580b201d449d8189126635ac31e80950a7624a42fd85dd08560272021cbbd121e23fc22882250d8e24743c082e505c20b8c43a804309a2134c082868b11da253c06e89c501460ff40ba407580b235ac05987b100ea175c2a18c5512660aa42d381228167175c08c890f00b20c8c19480ad1ad6321c341868111da315422580b313da30944d840b38896175c62a80ad172a26c204ac119121e016419188ab0d8e0ca4056832b1ad601d414b87b1172a321c341829480eb046448788ff08a201641948c25064602b445589ab121d016672a8683009b1d6408c85931caa08ac0268081129e01641888333066e0cd401280b30d0a0464487893b184a2244476844b10ea199c1168095139a1094217807508ba0b0c129817d0e5102ce04080b2812b24cc47f865311d9016602685930eb2020472a86e10dc6189c31982270162051417d80590fd234ac135405990ea1b84313893b0232243c3618891045a0252026c7590b26395402c80b5019224ec02680c50a8624ca064c5fd0c4e075a062c5930eb2016445580ad0232243c36388ed089601345ca8676809b013447640b591da02d408c890f11561b1c476844b032502d6059893b0a86013449940b38bfa189c18486de812b2764499889111da1b8c3708659087a189c47f8e8b127501663ac859303a201643d8870c80b33b2c02c8dea80eb18b42d38be080b31d6408c890f11da112c1158593123a01644e689d900da00d421280f518262362036c9cd0c5a2764299842f0069016645588ff1266399429d87590232243c36384511caa19dc1178da6809b27643168753139a0464688890f123a003440881a71b4624a400f8b0911b1007e1d5872880170ac45ba40038dea0ada000c67f0cf60f4c001804d02320754225800109ea1c14064867280070f4c00180590016013400084f500ea007c334806c81032c443d88015061d007e1168b01003e222a03ac11903aa1ae457885f70c4e17340eb8dbd157d01b602681190b520752001c0010e0a19ec001804d0232075400084f5019201b403a88f7116a331458488ca80eb01b400180c90cf6002c02c804d0232075435c800107a601d424b84f51612248a03ac07511a6331445e4075823207542258075198a22ec549887c80eb04640ea844b11a22a4c43f406d8e120002001c00b005601b4001806d009a04640ea8bf9000101b640e882900b220c4005881f009a04640ea86b908962a4c618405980ea01b40158059001601340008457010101d602c845700da00ac00580010b5e01d2040c18500eb1c1426e406d809a01b42db877d00ea0134316820f1b360cb43004075809a02043208643004a01d4300408180da16dc3be804c80db013402c80950c9219fc000800b0d921c1405a405980da013400089d900b101b6026800100da16bc02c406d8246273402cc7050191002e005804d00b20204059806d0dc90206040801481671904321816f004901b65a4803480b30134005880d0d9202546b9400b818a0a64136804d00b2002c22b880d00021b246cd806d0165031602680590016))))) (q (q (q (ReplayFast.packedGroup 6 0x59c039816a814302842318551187105fe06985f10bde179c0d7868502fe048409f831908ae1af429e814d009a1b6c30c862102d6059c61c815d03de19da0bfc121027e1af429e81c302ca0c6436d815900b218640bf862102d5054e0a2808901a604340a98549039e051429e808901a6030c14782050356000408686bd0d0a048412b8677029a17c435e85ef089204a40c081ef02ba0a8414c816a8543059c61c4181854205ac2c3818085431af414cc6db04cb0a6c1118311068e0d7c02e8dd504ca035c042425f8d7a26a212bc45700990816117817d8d0a04820bcc6bd179d054e12b813e826f32d42c281291a7205f410240c38a9202b40e740898a92073c04480ad8d06048a044c0630a92112c0a286c3051e14f414c862d011204a40e88081037602b433b408982be018c275848f0a920514361828f0a7a11bc0f8814d0c3218d43168633021a05e4012813701862a14044851d02d60e6c2c381530ad1030e2a4828f02be018c275848f028a073c061854b150d030e316810d00c6057c247846f03e205e4542839b08a211cc28e86350c66009430c84eb0a7a05343428569024205f4061813f04be0a7e52d811e8533009c370428f828a04f42f48108815f05142f5813c802702bc0d085df0bca004c301842b051d0a5e01c880683a303140e88014805f1fb4017429580520372148c4cf0a110a3e26783f8814b1394052428989be0292143c4e30149044e08980a4822f045c05242838a06029213ec4db014909e626c80a4821f043c0524115822a029213bc501014909c629280a484df0fd4052426b8a420292134c3ef0149098e00983b108010986328808c83f301ec0fc425d853a1e2212bc69f0c7102462e18090806716e40194255864a33d2029c5b900a5093e10385d0849716e41c04249867e04ba123c68f01a507a602181e8848713240af42418f1a04a211fc74b021108d636280ea845713e4097422994e204fa112c4530219087e67f8128843b347c095421b9a76042210bc979024508566ce80ea84273a840694119975e034a066c26902d500f642181ff1b560a1c01e88bd036e01b40e9403d9b560a1c01c81ff036e074c0e88119014a00f40628015117e22d4361854308a2033433b8227045e339444b420f89c20292106c4e7014903360ff8287051a208c066807904da06dc01a82648417122c2118a1f076d081606882a104cd00060008c3a804f0004013404d8002013202cc00100b1080e000824883ff000433341fd8002086a0fbc0010acd07c60008224831300040c44073800201ca056c001015906d600081b48093000402441eb800231520f4c0010b310796000850c83c700041f540cb8002032a0eec00109f5075e00082c283ab00043af41d38002164a0e7c00107cd072e00082fe839300046b541bb80022e520dbc0010eb106be0008e7c835b00043b341ab80023a120d1c0011d1106760008e46832f000474d4193800230920c7c0011cc906360008c4a82f3000472f41758002393a0b9c0011b8505be0008a3c82d7000442b415f800224720a6c0010f01052600088c2828b000449d413f8002224209ec001128104c6000868c825f00044a3412b80022362094c00111fd049e000894e824b00042664123800223b2090c00110e9047e0008836821b00044994109800224a204ec0010ba9023600089548113114404684d28087000404e803d068a395201ec001013a008431381190112230c4a38cdd005200f42f38d45000222445de88ab00861b3201ec001013a022446180290c4e00f41ef85dc813b17f431386df03ae0c22044c0011caa351404a8517020a00a43138cdd0112008408c80a50212027467f84530e96114410941098dae00a41b981050c4e3374044802119fe114c53882130e9504160148627139a14e470481a681ff1c0c45d40f7800237f44488279118503be0008891025623fa074c00111b223b458b892881b301a44ab409580023952044ca050112189c2fd83088113189c2fd81d6807b000408c80a511fe11441128021128e2ef4268400f801e3394106803d012901de000894700720464052850f002a00645658900801f003c000833313b2321a007c33304d6046403b815f001e0b5a03bc03d066609ac04481a2807b01dc03d8333023233946e78203007902560a481ae801f003c0a2820c811300043388e5480ff00040c7400f859e003c16b40218042081408c86b4804300040108db900fe189c643402f8bbe00bc2ee407f8042022403f86e11b71022e0008c8680ff0004010807f1d9e36e2044c02100fe36e40008d451ca9008600082f6801318d401240018cfe002433e86790042000452440098cfa002433c85af004200040c285c080eb022c1af403f80fa1b5201dc0ef01cd002618580750cfa219401f80f701d200241c2867b0cf2008410b82e1007617dc06c403b80ea19f401085d3007500fe473803f0776022201fc67d007e01d4464403f81ee03fc01f8095053e040e19480b7816e1b8c07c8263040e005201fc67d01fe19ec01f85b50b9619fc33c83d3093e040c0008271108d040e0048105004100fe07b80090cfe040c01f84bd084e1acc54b826d093e04160008848820703dc15a8b4a807f1b5c1b9803f1a360004015810281ff19f407f410393fa237a07fc679004200042e040e98012) (ReplayFast.packedGroup 6 0x54e111815282c3088c0b081530339058603180430d0607ac010802902f1045e02085c91a6207b40de40e9806e178408b812080d7065c0ae81650d0601aa047c1eb136101ae0ff808f0326018c096806b02ba00dc090822d0436179c10b8b55028a0624074810c811f018c096815d006e0484116821b03fe023c10b803b037604345aa80d50289032e382815e811f057c341816080d70574090812d0436179c01b81ff0776065c031815f00d6080c30881eb030211bc01d81bb011a02b4027c13d021a186c361814d089613ac2a98ab706f20dc41e380cb030e15543a28251009e023c0f04181832e018c03582030d86057409681eb02fb00dc090822d02f304a40c98af280d7057413681ff025a065c0318037024208b410d81770d0618140358217031205441ad810d0646035407581290d8e14ba0bbc15d02cb057c0b0c13d0e0a04ba0aec037029309d432a40cf819e12fc32540878082170c043412d825a1a04045412d806e07f40ff82230c0e18240968175042504b6136865504ea009c096403783fe07f409f85e1006e052444782230b7e057444a80a90012181c11440098446344c5b5800882bb04fc0b08681006d052601b868102b900de09f8149006e04fc2f081fd03fe09b41118165112a02a4005835906560094319822900c6055c3c186830cc210341484165827e04e637a8886818309a4144403783fa00dc0b2888f0b66221c44580c1043a04fc0ff81770dea22543418029042e090409c87ac806f04fc01b814882cb2cec09f40378436030410e813f0b3617840ff81fd04da088c1148155060e10dc6988887006e12bc341816482ef224c380813e82cb085c1bb83c082c31bac449415d937a04fa060c13f110e030437a821282b721842e48223040e031c317803280f71724111807b087e197c0634159829e14fa060c13f0bc207f402081ff04da056411185c910c202a450c81bd1956103c408815b1a2604b430380c082b304fc0a4c149110d05561118bb702a718343c1877f0015029608780a482931954385836a819b08ec14580cc826b2a8c09f411784e6047a024c1af0052064a00ec01d009204d207cca17065203e412786a4815f2bcc0944049822e034c00e8145009202bc02c806302121a1c091844b021a150c3618029031e19da057c11701a600740848deb015e169c0c240f3841a0a1c20380f2826f098c09b8a32826b02bc6f5411b82fe0a1a08bc6d7003a0424076c6810339026e0d781a3053a2abc5f3809b0269030e384814880e70a0c0394089845a03ac007813e80930074084804901d608bc344812080930074024801d02121a04007819c809304fc1168de6803b057c2f38549039e030c02480eb003a19d408d868505ea377c09084e9045a04fc03e829d053d01f618e82cf1be6157c1ac8b51033101ce13b8060809b12345f28126803b15240e7804901d6030c22b81450112034c147853d0bce00740d5825f00e61124094807d0622013434282f51bbe1d6c168828304ee1d5c08a827900c215bc60f8221004a045c1ac835d075a0214076848a80fb030c03984490252179c0a2853d0a92073c04480d3009203ac00e81ab04be0a3c03e813f02360bd46ef8cf70eaa0c7414182771666301208dc257018501f606180730112034c00e8001035604340a286bd02be01f4083c5190db501f635e815f00fa146c36d407d829a07ec224844d0a7a1ea453385850a9a0e7c3a2874703ea062c0df815880e70224069801d035605e40a2401d8a92073c061814501120a3c00e807300fa01cc0af84eb0896034c35e853d0f0e117c0958107035e19da083cc1d023e027c0be40738896034c35e853d034619da00ec0c3028a022406986bd0a7a09942a481cf0d0a152414780c3039e01240758089028a048403e85f10bde05342f38107023e027c00e814905ea377c141827700c20884039401d813e0a141738aa7003a05742a881ef08c1041e03e80d30d7a14f40af814d07fe04ac08384e909ee05746ef811b0fba31ec0b5413782fe18c46cb411b835e06b433b8459003a07ba083c54908ae075c095815f029a08040b28c1502d6028437e814881430bd43108e0b0daa18bc419407d88ae057c0f184a307fe04aa039c4e90a92119466b81d504da0ffc03e40498a92030c0a2808901a61af414781cf0be217bc29e815f029a179c102815303e2144c28d85190d0a0484024811b014206940e081070cee01cc0d74107889e04dc0bb873b020e0b1209bc2df058102860f38161014230e40b281f482370c640c0813e809304840f8815f01a6146428d850f028a14f406981ab0002095c08684570d7a19dc2a3844f009207cc0c1816b044604742bf85c9023627d4095813f072a04dc0928482809305340d2804902c2059461c4153828a15240e7828f0112030c102815302aa05f20bfc27104d600920aac0d30d7a14f40aa817f04cb04a40d18a7882ff186429e85e704ae18840b5816717ea30bc095415582fe034c35e815504ca0a6433586da8533034c35e853d0db601ce12b829900e61f7460e816b17ea04aa14cc54908ae047c0f1809f08c2290c0ea836f02d509960af818104b3112c275816303872fe408f4181862a0524188845704ca05ac5ef811f00aa04ac2d8825904e2035c0da41558252068c0aa416398263074095407382c6)) (q (ReplayFast.packedGroup 6 0x20b43b088f4807b013c01e855d008205fc5b2822700b6119c03d4041808203d2030c483090a2b0c55a820c80b7003417a805b021e02940ba826f02ed00f6027800d0c0a0bf401e80a504de0092027c00d050609dc3028061039a013a037c69301c901b63c2885a80b3112c5b1403d801a0bd419086d505a2042c302403583ee249c5c78938803f0fec42d400d8d0201640db8683001a007c09381d103a5007e342803d057206dc0068685007a074c0e8862d00da339401a80ec801b06dc006804303a500360db80630d0600342258d4a801b06dc34286550d06007c0b7822d00c60594361800d15e21aa200fc00d0d0a00f415c400d8d0a06dc32a8683001a078c093815b038a05bc088801f094a24544268ed500de020416d8234803f1a0c6a5400d836e0034342803d03a62764316808101d21ec43a98811003e03b2006c1b702fa00340e9417d836e1a1401e80390caa074c4ec862d139a0c44309842f02fa08b4099857f0b5905f60cf887c82f303ac363859682ef2d940d3417581820a1c141806082df2204252888682cb23a4252891882bb164442640c184ee03020adc8b3094a22e20acc45b0aad011e2c1861f14a209b4023414b9bde255a0a4cd7b10d9050e01b8956826b1db441d40f5804a0454143407b8c0a01ea01ac9d9001a092c01a843f01e904ce01c80190d5503b607e895681d32734316800d0b6627b400a84b90432262a006c9d9139a003437b40db832604d204ecaeb0c6e064404e8574819f24542cd88ce8163160c49640998d6e263c6e583f3038e0092043c5110a26240a035c59b11b9017e42d83fb125901061378288806f017c04c8063042600dc0678126806f07f40ff804100d603a4096815d00be07c404c80630426064c0fe81ff0082088c07480870c3200dc01186b7004202c201bc0870c32057402f81f10132018c109819303fa07fc020822301d2080c35e8037021a02c429f40d5829e088c33289e5057610340a58143041d033e341817481631b6c1888536806f057404386190256033c02f81f1032604a40588036810f057409580cf00be07c404c80630426064c094804100d600dc0fe81ff010e1884086800101630e640588476810f0264031815d03fe021c02040cf819e01040ae806b03fa07fc10d853b02de188408640cf8132018c07640b184a215b204cc15d00be07fc0208099025e008c10180b10d8605f2058c12f004637a40f5409982ba017c0ff81fd01d201ac01b8121045a01040c986b90122084c377815e8123088c02180a9001216fc0f580ae80bf07fc020802902ba07fc020805f010f008c0ce405f83fe07f4035804100be021c04880a1033902460ff81fd01d201ac02080870c42056401b821302ba03ac18c81ff03fa03a40358041010e057c2d982030d7a06bc02f82230c4219944f282bb0c3214fc626840d0296050c353820e810f084c02f808702ba04bc101810d0a86007409586830d0237ac0eb8af6811f0d345c883430daa20cc12d40878d9205d202fc1fd03fe0104035812d01d101760a780ce808305740b2806b03fe01043bf86d50d0601040ff81fd01d205240ae826d032e018c148815102662dc45a9848d097e02e4094819303e22b2a027c42d02b501060ae81ff03fa03a40a4804104da013c27485050822085c02e85b9022206542918129024e009453d814f01322d4c05880e7032d01760278505042e09dc225805d02ba07fc01b8121021a017c04380eb0d8e065c34080d504362a4c094408783fe01ac526819680bf057408681bb0a0a085c13b844b006e048411680db0405013e34181ff00d61b5417a805f00ba07f407481490082057409e826d009e0db404884050436021c0868261011e077c2f18db5077a0ab40dc81b3079a0d545b8408f8a76057400e8552810f086c10b815d03fa03a40358041024209b42dc81110252049c2248177003a07ac0c08460809f085c027815d03fa03a40a48041010e16e408883d70252064c0f8812707ed021e035804f082e085c0ae81ff0daa0bd407581fd01d20524020813d006e048411681bb021a023c10186b10a86072c25f808707aa0984627408f87be057c13486c7089613ac268851303e20354069404f80be07fc074806b0292304421d8683042e023c0bc814f004a3b5c0dd815d03fe05241dd8121009e00da0bcc149087607fc0fe80e900d630440ae805f0776048401b826d042e023c0dd8179009f080c0868543027a00740af86c90d0237ac13086f901a6018c0e4804f0dc61b842378cf9034d05e636a82f500be017402081df0bc636d41de82ad07a206e2047c1ff03fa03a4035814918221b5417a804104da16e4047817783be178c56a81b8811f085c0ae80e903fa052408881290892064c01b8121045a080c0bb80630d02023a0bbc15d02be04f437c821282c31be409e415b839a195c072827d059505260cb806302ba05dc341821702be13ac09584a308961b245458dea8197032c09e407b8292177203cc03300f201ea0a4c26900c104b60ad817a80d700dc0a481ff03fa03a4035812d006e0484116817902c2048a0bcc12d01d201ac0c1815f03fe07f40a9812f00c613b40bc826d0446045c09584a318b9060e0ff81fd01d201ac0a9819c830308f42ac4179825a09b40fe80e900d607fc111811703ae00dc090822d02c1) (ReplayFast.packedGroup 6 0x1314033403f801a0bd408580e516ce009201ec00b000a000c342804b001a1a0c000803300a2112437a8003110e002c342886b045a245401b800500020064006854f134a255c0a982b1007e033a019c01900ca00dc01e89570dea033c47184c500660442032c6f506e9012e00280010032000c01b8a51027100fe00682230b9227ec096877f007d005e38989568007002c0308005007a002c002804b00c21b5c001801680c30384006403d8dea245a00bc0050096002c01e804b000a000400b403d8ac6000436b804f007a158c2388af10dea25b4467404f801a095414d82230b9227ec08e877f02a6283c1b0884116662dcc50d820c8097002c006829b0446011c35b832702760d7a023c5fd001a088c330817b189a32e2022c00d05360bd418e8a0e802f006400b803d8dea23d200bc017008e04e200bc6f512310016006800b004607ac34180170009006e65f811e800b0004005800d004600140a2401780160034084829b002e066c0864017801a0a6c00081290016008c0a286bd0446187c65a812b03e217244fd877f159a283a005c68100ba002c00b80e901a50016342813f000a0482005c05d027e0424005810d0a760004094800d002e034c03180dd08a205e200bc6d7032d002e00580e9032d002e02e800b028a07ac341805d000204a40918449002e034c03186850caa1b0c06d401782c2057a005c04b032d001635e8129045a29e40914001800a00040068223009202ec0d585b306de0112002c19700020034074803b0375000634286810d06019404e80bb001a088c0008153002e001449080d3125a237447881c508e2002c0688adf0816013a005c14301a5001600d8b5f001a02740008153002e006c032800b044600f40688cf715be1ac4002804f82fe122c5568dd5058e00942118660807b11c40e28142803701940058001001a02740a980d7002f013c096400b8002019404e80bb00c2002c00b8921125a23743c388f0802f02740328001001601840068023002e2d7a005c061001a0ac40a980bb044600f407a817f01821dfc0ab800b06c2283c039814f011e026435b80d10416198200bc1c50d7e038c67b80058dea245422589171dba2a6a000c065013a02ec0f1800101a621e4496883b01aa24da000c09d01760194002806101061e0c307800d044617244fd877f0776078c00d8073014a005c13d8001027200dc37a8a51122d00060f181090246000408f4017853609541b0817f16660a1a000c121045e051435e8001021a057c0a681a9006e04fc00b844d00e10296006810f05fa046a038c31904a6041c0384083801a088c2e489fb0efe05ec08e86d50ed20824398401b813a001403083bb03c6006c5af80650896029404186f5022324544358edd105a2694146854e814b112c0d4803702860524050891517f220ba050c583122e222c00b883080c3003411185c913f61dfc2fe817b176e1adc50e8317143d0016032809d0176001405080d2800b04940f18065013a018405280d708e2050c006829b010600140bf848509062b0c144820d0506359a071c471028502960308065014a035e57881090256048c00e8a45021901860928065013a038c07a817f090a120c03080d715861adc65c40f58bfa00343158ed7189a0e2a071c065013a003401180a596be367c225847103c6029437a88cf134a29a206ac28d14a102ee014800c80fb003417a807c814321e446e883b14fa24da032c683013a16cc006822300ca04441d589fb0efe028429f8663069e10fc01240a1943a0c5c0da401b8242048c0e1815e802f027c52d84f309ee118421a81690036005c05d80e280cb003401d816516de0594006809d044616cc022803701ea00ec032815302aa02843108c4d0c3214fc06a8537062205bc35881390db6051c2fa4065838a003411185b3008a00ec092815b00ca05be43c892d11ba05b444a415b81ea056a032c06502731bd448a40659b3e00dc09c844b045a05b4032854e82cb003404e82230b66011407a803b0242034c091814503d604fc11686bd02ca054c0aa8621189a14fc33b844b01a90596006809d01ea088c2d9804502be048c092811f17f2056e2d98aff082605fc1d881b5156a03ca099c14711b9042e00682f501ca0d72022c29b0fba011451d40f5801a18942fe8620813b1a1402e800d032e00ec086807b028a018c3618543024203a409f822d0d0626a40914083801a0a6c17a831d0eaa13f4399875b166631840ec405d8d0a016e340809d001a065c07a805b06521b8467c8a1700ba195411380f90d0603340f18082814b23943b6882e80b7195402e80cd03ee016c05240fb894a255a04ec65500ba03340fb809c81eb065c32a805d019a003401d80190105004e00680e71832018c31b87530026271c012405d832e0174074c00d0536040a05ec6ad0019017602d803700ba0234052c03912361a0c47584a50d5502760cb800d00f604ca02ec1970caa016c447822d124e003403180390076012c47e893908a203ea02dc68300b61c2c02e407b9ab62d8400a874080bb065c32a80630072245444388e3122e3254116844b1535012e00680e70076306431b804b01ba1d4c2dc8025085e02745d2405b806e065c006803b0e16006401c89150b2a1aaa027c0d1009e017456f80bc809f12fc4af403d801a0bd401e4041910e))) (q (q (ReplayFast.packedGroup 6 0x8fa03ac0010f2901ce000822a80e30004169406f800208a2035c0010449019e000821e80cb000463c40618002025202fc00101150176001867680b7000449e40558002224a029c001025d013e0008838809b0004477404b800224d2024c001123d011e000894a808b000446d40418002240201fc001125500be00186cc801b000442c4005800200bc49580050dfe249a002c001005e24ac07f8003005e00fc021800515e20034031803900822bcc47b4041805200fe000802f12561bac496402f8002001411280010362000400f809514a2004e0148018800b000411f8001000a007c031808b012a18b4017802101c2004c39b8229043e006401d803d8e0200ac020403b8002114448f850b107100be000808b003e02540a085890caa00bc3808230805f000400f808b012a2164014802e806712bc1fd402f8002111c1fd4023814e0cdc686401380a6004c03c40218c5a019a00fc0010339005e000822f0111004e11182b1022d0036000865505e208bc00788a280171bac0f44005800204c2001c02100031a14340800300720484009811f0002002c0018039001a06ac0dd818f000a03e2000c0030072004c08f800b0002003400b803b1832064c14e8329106a053c03a40178016065a009c003007202b40018039024200040b58a430211002e3428003003e004c00680390016026c3408123002e042200fc003035602ec0c74017801a000c024800b053a00e40af866b0026068c0b180d109d62f7c55680448027000c0068cd50091002e36480030072047c6f58003007202b40018039024200040b5815f001a008c0248bf900aa018c09581ab007e068a001c6850d061a04005812302420004001813f001a042400b80630896007c009807b01ba04340948d3f01d5007e00581090242000c09f822d000205ac006814519e204f414a861d01d5005e005800d002e008c0cb40178016034c08481230242000c09f822d000205ac00e814503d61af4699810d003e005c0918aef02ce167c09583ff086a047a00fc14502d60424678813c802f29e4094400b8d021a0c02d8003006e0004006800b0032005c00f80e713b218b419681a7085e0d2c2ba401f9bde1aaa00bc017000600dc000801f0dea005e0058019000600dc00080168017002c02d80bb000600dc000802f003f046400f402f8dea002a00fc0fb11e1002e02d80bb001a000c01b8001122a2134443886b11c608b40058917003e24642fe80330c4a337c17a87ed005e068403782d0803f059c2ce853d02b2255a005c8e310d6000c443822d122a000442681670b3a016c05d89210ee200dc00683450d9234cc29d891915de00cc15e855706f2076a001c6850d02002c00f81d1000600040068683007900ce0668033125a216c55d83fa8067033437a8915109a3b7447181670066071466c891708b6311a01ec655019a00f402f8033819a00ca01ec48d03c601344af80d1053a02fc5ef401f80060064006800b0002007c194865513b203340a5401f8032000401e892d10f2107400f403d8dea21ac00080cd003200ce37a8017922a0fec4264003801a002c000816b00460484084801d03d6000c069832913b200f2001c00b02be005c001800d00460074000816b007a1a0c12c81228007005c005800d0046051435e815f025200cc07587550d0604040014033802e002c0068023028a1af411780ae802f002c0068023003a00040b58683024600cc0758017007a00fc0958055023e0344556829d17be0116133884104d638a201fc4c50b620eac166813714ea09c408980f2807b267c0864033801a0bd418e875500fa043c08a829d0f0602146ef835d044201ca00bc00d00161a0c09181290892008c3d0814480171a0402e800102d607dc08481970d0a04840b38005003a07ac2aa4005801a285c19486e10866018c36b815f1aba1a0c03d825d06e6048c676811e8007048c2758a00800300040018193034602f40c740038d02000c006800b0002001434280170252240c47a88f71106219c031868311be2fe40b68829007e232a00bc00b000a003400080370066006401e8017008a039c4ec80f10ded011623886aa802f002c0028017001a00f432a8683000200cc00c803708a2088c0d483bb0b9227ec50c877f008a012c0238c1901ce0c5c012404b922a23944448419105d011e4ab8a510142239a022c00d007f054c096403d800200cc00c8005006e002c001801708a200344968921010e31ac4ab8153025a01aa019c00b0006001400b803308a2000400680d303e20514090813f0d061b0c116812701de054c0484033801a00043418685008607a42fe88f110f2248449b84eb010e374c3d6812d11b9005e00280030002018c34280b3031a1a0c01b887911e20dcc44a822d01a6002c006854f013e29440a3883b126e23740a98078800b000c006800b0446000414d80331206000c000800b001a088c14d803300c2001400b8af10d0a002c02286b108a21d4433b4033801a0314194896b1069005e006822300461a0c3428043008e23c443c892d0d6e091c1938537026900160058061000600040318685016602d4069818d0d0621e429d858311e20dcc002804f002e2372002c00d0536088c02386b7064e348c1ac80c10efd000e00580030d0a012c002800d04460004341803305fa00f447c803f0c5e) (ReplayFast.packedGroup 5 0x602f801f0016009402080010052011424e8061008a0084009402980c2000c66a8055005a013c250803b00c5009602f80610016000400f84b5008a00840068017009200cc01f401384220032005c01700c20094005830500260004002803d03ca00a401c86ff11ae249c4758377006900e603180390d5a1bfc032892711d60e8c447403d800a00940098001004203f402c4029802608544ab401989e20062012c013000a1bac496813311e1002e0b9800b008606da005c17300260004012800500d2002c0764025800204140098005007a00a4001878b0c4a16cc57f8a0b15a61fdc01280ab012d00f60028001020a004c01e8028800f13bc003403d8c4a1882014c6eb00da23c2009c17300c2000c009801f00c600b4014803c8027000400f8cd500c1000602f80610026012c00f8001008a01242578d1c8003000c344804b00b60004528803e80b7000c01689f9048a285c05c82af00ed016601480d88027005c009403781fe160c03a401380260182015cd1b12ad004e03580130b061c0448a401392ae004c00f401985ca00ba00bc689000500560018a510b1e12b446e802d107500260588936800b1a2c001c05f00c2000c01b801f04da040a001c01f00c6010c32a8003007200740028193001e03ac02982e10011001600b80050006007c2d3803900a6057c0618a0b096a005200bc0030072007c32a8053008606ec00780eb05c20074031800982be13b4017400789da238a001c061003e19540028089000e04a403181f1000618b4404839500fe2a12001c0630086051400b810d0a86000a003c089000e007c32a804300c6001400c807d00b20024020804d00aa016c024822d0a22020c025862d07ee2022004c0890032007c0318005001218b4404839500ce00ac5424009811201f400380090032255c1df870102b90026002801f00c6010c038800900de01442778701162501be035806704f601bc2a18cd080e31c0448c40098b7e088c15880a90012182c0a8873f018e0714042401583f2072400a8e2e800f007c32a804300c6003c03e800700a60074075812305c213bc0174007803e335400f807d011219540028087009601c423e80070019021e194800f0032021c2de89570e0201ac13d859111c621345f68223105a14dc50c81a7142d0226014801e810f0064042c9570e02090a041c54300b901f63438005800a048400f808300be01840af805300c613b4084807d031e064c0a080e101d61f340b5408380be010c00b81eb02be014c03184ed000601f6021801d00a6020456380ea8007000c05740018002092203bc00100ed003e000800e80f7000c0ee40798002)) (q (ReplayFast.packedGroup 4 0xb44ab4029802a011c00a86f50091005602f801f002a000400cc14100c1005602f8005001a00540008019001e2ed4040802a804b0014014800d0dd60092014c6eb1575009642d892d004a0fea00cc005002a003437588f1107600942bc4015800a005400c800d0002003c07b81e312ad0066000800d0042004c0198323012600d40188029003200ec59186e08077010c02f4015836e00140068001004201443758197000624b449b831d0b46005201cc01700e5000e06f8002806b015c00140118022000a019c975000500c6650800280530934001402185de000a00cc1710005004e1538002801b018402f800300020034008801e801b000400f800b8006088c177897506460f3a003c4ef08960064017805d05c608e411b82bf019208ca000c0610002001c00680290e02002a006c003000e007c0318001002600344fc80b901a2012414b80408027001c00080130e020082009c01f0652000413680b6800f00040038033005a1c040094007800600c4002801f00c61a240e28007007e0134022840b0091001e0e2801f00c6001c380807911c62c1c46740338006007c019830300bd00ce00f87c100bd0036006827f00a900b602a8281009d00a60068293009d009642d829310750086426827f110d004e44382811059002e42682931059) (q (ReplayFast.packedGroup 3 0x18c00f400380c200040448129031e043400f8043028a150c0f880050246000c003800f0022006c09f400780020024005801d028a018c00380ea80070004004801f00c6057c2768043003a009c01782d90005002e000814c8013014c000c0150002002c01c4001802e00340048015000207dc00c8025001b005c014800b002a0794002802303a6002400080150afe0034010801300660c8c0498b33006a00c463080a28047002401180008053065c005c0090002006400f4009802e00540148037002a37bc0468001001600a43758009002900a600a803f0b06012a00ac017001a00540278005009a12b40008029001e) (ReplayFast.packedGroup 1 0x120004065801700c200040058089000a048c003844b0006007c021814103d601ec075400b80c2000c66a801e800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2461013 : (runProg 6 (evenMask 217) (s2461013,get4 s2461013 0) p2461013).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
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
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1314 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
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
  intro h64 h112 h122 h181
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u181 := posOk (f:=f) (i:=181) ((endpointIff z 52 (by decide)).mpr h181)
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
  have u58 := (R u122 Z2946 122)
  have u128 := (R u64 Z3264 64)
  have u205 := (R u181 Z3801 181)
  have u207 := (R u181 Z3803 181)
  have u210 := (R u181 Z3805 181)
  have u211 := (R u181 Z3806 181)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3877 u212 212)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u137 := (R Z3405 u209 209)
  have u140 := (R Z3432 u206 206)
  have u145 := (R Z3481 u209 209)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3594 u212 212)
  have u161 := (R Z3625 u209 209)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have u173 := (R Z3738 u212 212)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3786 u208 208)
  have good : Claims4 f s2461013 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4001,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1150 71),(R u6 Z1925 6),Z2783⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4066,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1385,Z2214,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z580,Z4130,Z580,Z580⟩,Z1518,Z2363,(R u64 Z3276 64)⟩,⟨Z902,Z1727,Z2648,Z3933⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4018,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1204,(R u71 Z1988 71),Z2819⟩,⟨⟨Z440,(R Z4082 u112 112),Z440,Z440⟩,Z1409,Z2233,(R u57 Z3015 57)⟩,⟨⟨(R u6 Z650 6),(R Z4146 u112 112),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1563,Z2419,Z3352⟩,⟨Z945,Z1773,Z2664,Z3952⟩⟩,⟨⟨⟨Z187,Z4034,Z187,Z187⟩,(R (R Z1292 u58 58) u154 154),Z2049,Z2849⟩,⟨⟨Z487,Z4098,Z487,Z487⟩,(R Z1450 u157 157),Z2259,(R u57 Z3118 57)⟩,⟨⟨(R u71 Z723 71),Z4162,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1585,(R u57 Z2497 57),Z3602⟩,⟨Z1019,(R Z1825 u164 164),Z2688,Z3968⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4050,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1365,(R (R Z2141 u58 58) u170 170),(R Z2909 u128 128)⟩,⟨⟨(R Z550 u140 140),Z4114,(R Z550 u140 140),(R Z550 u140 140)⟩,Z1488,(R Z2324 u105 105),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨(R (R Z840 u89 89) u113 113),(R Z1639 u128 128),(R Z2590 u113 113),Z3908⟩,⟨(R u70 Z1091 70),Z1860,(R Z2750 u125 125),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4006,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1156 71),(R u70 Z1941 70),Z2791⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4070,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1389,(R Z2221 u123 123),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z607,Z4134,Z607,Z607⟩,Z1523,(R Z2377 u112 112),(R u64 Z3280 64)⟩,⟨Z916,Z1736,Z2652,Z3937⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4022,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1213,(R u71 Z1997 71),Z2835⟩,⟨⟨Z451,Z4086,Z451,Z451⟩,Z1413,Z2237,(R u64 Z3059 64)⟩,⟨⟨(R u70 Z668 70),Z4150,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1567,Z2424,Z3373⟩,⟨Z951,Z1778,Z2675,Z3956⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4038,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u122 Z1314 122),(R u57 Z2067 57),Z2855⟩,⟨⟨Z503,Z4102,Z503,Z503⟩,Z1457,(R Z2270 u112 112),Z3158⟩,⟨⟨(R u71 Z730 71),Z4166,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1614,Z2541,Z3661⟩,⟨Z1035,Z1835,Z2692,Z3972⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4054,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R Z1373 u123 123),Z2161,(R u57 Z2920 57)⟩,⟨⟨Z555,Z4118,Z555,Z555⟩,Z1494,Z2329,(R (R Z3263 u123 123) u125 125)⟩,⟨Z863,(R u65 Z1679 65),(R Z2616 u179 179),Z3916⟩,⟨(R u70 Z1099 70),Z1881,Z2754,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4010,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1190,(R u70 Z1949 70),Z2800⟩,⟨⟨(R u65 Z396 65),Z4074,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1394,Z2225,(R u57 Z3001 57)⟩,⟨⟨Z618,Z4138,Z618,Z618⟩,Z1534,Z2383,(R u64 Z3284 64)⟩,⟨Z928,Z1744,Z2656,Z3944⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4026,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u57 Z1225 57),(R u71 Z2003 71),Z2839⟩,⟨⟨Z463,Z4090,Z463,Z463⟩,Z1418,Z2241,(R u122 Z3094 122)⟩,⟨⟨(R u70 Z676 70),Z4154,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1572,(R Z2432 u112 112),Z3384⟩,⟨Z981,Z1786,Z2679,Z3960⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4042,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1330,(R u57 Z2076 57),Z2859⟩,⟨⟨Z510,Z4106,Z510,Z510⟩,(R (R Z1477 u89 89) u125 125),(R Z2297 u173 173),(R u122 Z3202 122)⟩,⟨Z777,Z1621,Z2560,Z3868⟩,⟨Z1043,Z1842,Z2696,Z3976⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4058,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1377,(R Z2191 u171 171),(R u57 Z2926 57)⟩,⟨⟨Z564,Z4122,Z564,Z564⟩,Z1509,Z2339,(R u64 Z3268 64)⟩,⟨Z882,Z1701,Z2630,(R Z3923 u112 112)⟩,⟨Z1105,Z1889,Z2760,Z3993⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4014,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1196,Z1958,Z2806⟩,⟨⟨Z421,Z4078,Z421,Z421⟩,Z1405,Z2229,(R u57 Z3011 57)⟩,⟨⟨(R Z627 u69 69),(R Z4142 u112 112),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1547,Z2390,Z3319⟩,⟨Z935,Z1754,Z2660,Z3948⟩⟩,⟨⟨⟨Z161,Z4030,Z161,Z161⟩,(R u57 Z1235 57),Z2028,Z2844⟩,⟨⟨Z474,(R Z4094 u112 112),Z474,Z474⟩,Z1423,Z2252,(R u57 Z3111 57)⟩,⟨⟨(R u71 Z714 71),Z4158,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1578,(R u64 Z2449 64),Z3417⟩,⟨Z1001,Z1798,Z2683,(R Z3964 u112 112)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4046,(R u70 Z276 70),(R u70 Z276 70)⟩,(R Z1347 u155 155),Z2124,Z2898⟩,⟨⟨Z521,Z4110,Z521,Z521⟩,Z1481,Z2306,(R u64 Z3219 64)⟩,⟨(R Z814 u145 145),(R Z1635 u128 128),(R (R Z2566 u58 58) u178 178),Z3901⟩,⟨(R Z1053 u69 69),Z1849,Z2730,Z3980⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4062,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1381,(R Z2196 u171 171),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z576,Z4126,Z576,Z576⟩,Z1513,Z2346,(R u64 Z3272 64)⟩,⟨Z896,Z1710,(R Z2643 u113 113),Z3927⟩,⟨(R u71 Z1142 71),(R Z1900 u69 69),Z2770,Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4002,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1152 71),(R u70 Z1935 70),Z2787⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4067,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1386,(R (R Z2217 u105 105) u123 123),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z587,Z4131,Z587,Z587⟩,Z1519,Z2365,(R u64 Z3277 64)⟩,⟨Z905,Z1730,Z2649,Z3934⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4019,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1207,(R u71 Z1991 71),Z2824⟩,⟨⟨Z442,Z4083,Z442,Z442⟩,Z1410,Z2234,Z3052⟩,⟨⟨(R u70 Z661 70),Z4147,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1564,Z2420,Z3353⟩,⟨Z947,Z1774,Z2665,Z3953⟩⟩,⟨⟨⟨Z188,Z4035,Z188,Z188⟩,(R (R Z1293 u58 58) u154 154),(R Z2059 u112 112),Z2850⟩,⟨⟨Z490,Z4099,Z490,Z490⟩,(R Z1451 u157 157),Z2264,(R u57 Z3122 57)⟩,⟨⟨(R u71 Z726 71),Z4163,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1586,(R u57 Z2499 57),Z3613⟩,⟨Z1022,Z1828,Z2689,Z3969⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4051,(R u7 Z285 7),(R u7 Z285 7)⟩,(R (R Z1370 u89 89) u123 123),(R (R Z2142 u58 58) u170 170),(R Z2910 u128 128)⟩,⟨⟨(R Z551 u140 140),(R Z4115 u112 112),(R Z551 u140 140),(R Z551 u140 140)⟩,Z1490,(R (R Z2325 u105 105) u125 125),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨Z845,(R Z1661 u161 161),Z2594,Z3910⟩,⟨(R u70 Z1093 70),Z1869,(R (R Z2751 u113 113) u125 125),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4007,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1158,(R u70 Z1944 70),Z2792⟩,⟨⟨Z368,Z4071,Z368,Z368⟩,Z1390,(R (R Z2222 u105 105) u123 123),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z609,Z4135,Z609,Z609⟩,Z1528,(R Z2379 u112 112),(R u64 Z3281 64)⟩,⟨Z924,Z1741,Z2653,Z3938⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4023,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1214,(R u71 Z1999 71),Z2836⟩,⟨⟨Z453,Z4087,Z453,Z453⟩,Z1414,Z2238,(R (R Z3076 u58 58) u188 188)⟩,⟨⟨(R u70 Z670 70),Z4151,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1569,Z2425,Z3375⟩,⟨(R Z973 u148 148),Z1780,Z2676,Z3957⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4039,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u122 Z1315 122),(R u57 Z2070 57),Z2856⟩,⟨⟨Z504,Z4103,Z504,Z504⟩,Z1462,(R Z2271 u112 112),(R u64 Z3172 64)⟩,⟨⟨(R u71 Z732 71),Z4167,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1615,Z2553,Z3823⟩,⟨Z1037,Z1837,Z2693,Z3973⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z4055 u112 112),(R u71 Z301 71),(R u71 Z301 71)⟩,(R (R Z1374 u89 89) u123 123),(R u122 Z2162 122),(R u57 Z2921 57)⟩,⟨⟨Z558,Z4119,Z558,Z558⟩,Z1499,Z2330,(R u64 Z3265 64)⟩,⟨Z872,(R (R Z1687 u105 105) u113 113),(R Z2618 u179 179),Z3918⟩,⟨(R u70 Z1100 70),Z1883,Z2755,Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4011,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1191,(R u70 Z1950 70),Z2801⟩,⟨⟨(R u65 Z399 65),Z4075,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1395,Z2226,(R u57 Z3002 57)⟩,⟨⟨Z619,Z4139,Z619,Z619⟩,Z1535,Z2385,(R u64 Z3288 64)⟩,⟨Z929,Z1745,Z2657,Z3945⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4027,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u57 Z1226 57),(R u71 Z2004 71),Z2840⟩,⟨⟨Z469,Z4091,Z469,Z469⟩,Z1419,Z2242,(R (R Z3103 u123 123) u128 128)⟩,⟨⟨(R u70 Z677 70),Z4155,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1573,(R Z2433 u112 112),Z3385⟩,⟨Z998,Z1789,Z2680,Z3961⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4043,(R u70 Z273 70),(R u70 Z273 70)⟩,(R Z1344 u155 155),(R u57 Z2078 57),Z2886⟩,⟨⟨Z513,Z4107,Z513,Z513⟩,(R Z1478 u125 125),(R Z2299 u173 173),(R u122 Z3203 122)⟩,⟨(R Z787 u112 112),Z1624,(R (R Z2562 u58 58) u178 178),Z3888⟩,⟨Z1045,Z1846,Z2697,Z3977⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4059,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1378,(R Z2193 u171 171),(R u57 Z2927 57)⟩,⟨⟨Z566,Z4123,Z566,Z566⟩,Z1510,Z2340,(R u64 Z3269 64)⟩,⟨Z884,Z1704,Z2639,(R Z3924 u112 112)⟩,⟨Z1110,Z1890,Z2764,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4015,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1198,(R u7 Z1971 7),Z2807⟩,⟨⟨Z424,Z4079,Z424,Z424⟩,Z1406,Z2230,(R u57 Z3012 57)⟩,⟨⟨(R Z628 u69 69),(R Z4143 u112 112),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1553,Z2392,Z3320⟩,⟨Z937,Z1760,Z2661,Z3949⟩⟩,⟨⟨⟨Z162,Z4031,Z162,Z162⟩,Z1269,Z2038,Z2845⟩,⟨⟨Z477,Z4095,Z477,Z477⟩,Z1427,Z2253,(R u57 Z3112 57)⟩,⟨⟨(R u71 Z717 71),Z4159,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1579,(R u57 Z2490 57),Z3446⟩,⟨Z1002,Z1799,Z2684,Z3965⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4047,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1353,Z2132,(R Z2906 u128 128)⟩,⟨⟨Z522,Z4111,Z522,Z522⟩,Z1482,Z2311,(R Z3237 u191 191)⟩,⟨(R u65 Z821 65),(R Z1636 u128 128),(R (R Z2567 u58 58) u178 178),Z3902⟩,⟨(R u6 Z1077 6),Z1850,Z2742,Z3981⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4063,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1382,Z2201,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z577,Z4127,Z577,Z577⟩,Z1514,Z2360,(R u64 Z3273 64)⟩,⟨Z897,Z1720,(R (R Z2644 u113 113) u123 123),Z3928⟩,⟨(R u71 Z1144 71),(R Z1901 u69 69),Z2780,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4003,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1153 71),(R u70 Z1938 70),Z2788⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4068,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1387,(R (R Z2219 u105 105) u123 123),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z599,(R Z4132 u112 112),Z599,Z599⟩,Z1520,Z2372,(R u64 Z3278 64)⟩,⟨Z907,Z1731,Z2650,Z3935⟩⟩,⟨⟨⟨Z88,Z4020,Z88,Z88⟩,Z1210,(R u71 Z1993 71),Z2833⟩,⟨⟨Z443,Z4084,Z443,Z443⟩,Z1411,Z2235,(R u64 Z3057 64)⟩,⟨⟨(R u70 Z664 70),Z4148,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1565,Z2421,Z3355⟩,⟨Z949,Z1775,Z2667,Z3954⟩⟩,⟨⟨⟨Z189,Z4036,Z189,Z189⟩,(R (R Z1294 u58 58) u154 154),(R Z2061 u112 112),Z2853⟩,⟨⟨Z493,Z4100,Z493,Z493⟩,(R Z1454 u157 157),Z2265,(R u57 Z3123 57)⟩,⟨⟨(R u71 Z727 71),Z4164,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1587,(R u57 Z2503 57),Z3644⟩,⟨Z1032,Z1830,Z2690,Z3970⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4052,(R u7 Z286 7),(R u7 Z286 7)⟩,(R (R Z1371 u89 89) u123 123),(R (R Z2143 u58 58) u170 170),(R Z2911 u128 128)⟩,⟨⟨(R Z552 u140 140),Z4116,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1491,(R (R Z2327 u105 105) u125 125),(R (R Z3261 u125 125) u128 128)⟩,⟨Z854,(R u65 Z1670 65),Z2604,Z3912⟩,⟨(R u70 Z1095 70),(R Z1876 u5 5),(R (R Z2752 u113 113) u125 125),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4008,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1163,(R u70 Z1946 70),Z2793⟩,⟨⟨(R u1 Z379 1),Z4072,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1391,Z2223,(R u122 Z2998 122)⟩,⟨⟨Z612,Z4136,Z612,Z612⟩,Z1532,(R Z2381 u112 112),(R u64 Z3282 64)⟩,⟨Z925,Z1742,Z2654,Z3941⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4024 u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u57 Z1220 57),(R u71 Z2000 71),Z2837⟩,⟨⟨Z459,Z4088,Z459,Z459⟩,Z1415,Z2239,(R u122 Z3092 122)⟩,⟨⟨(R u70 Z673 70),Z4152,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1570,Z2427,Z3376⟩,⟨(R Z975 u148 148),Z1783,Z2677,Z3958⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z4040 u112 112),(R u6 Z257 6),(R u6 Z257 6)⟩,(R Z1316 u89 89),(R u57 Z2072 57),Z2857⟩,⟨⟨Z506,Z4104,Z506,Z506⟩,Z1468,(R Z2275 u112 112),(R (R Z3183 u58 58) u190 190)⟩,⟨Z739,Z1616,Z2554,Z3854⟩,⟨Z1039,Z1839,Z2694,Z3974⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4056,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1375,(R Z2165 u105 105),(R u57 Z2922 57)⟩,⟨⟨Z559,Z4120,Z559,Z559⟩,Z1505,Z2332,(R u64 Z3266 64)⟩,⟨Z873,Z1693,(R Z2620 u179 179),Z3920⟩,⟨(R u70 Z1102 70),Z1884,Z2758,Z3990⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4012,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1193,(R u70 Z1951 70),Z2804⟩,⟨⟨(R u65 Z405 65),Z4076,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1402,Z2227,(R u57 Z3003 57)⟩,⟨⟨Z622,(R Z4140 u112 112),Z622,Z622⟩,Z1538,Z2388,Z3317⟩,⟨Z931,Z1746,Z2658,Z3946⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4028,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u57 Z1229 57),Z2005,Z2841⟩,⟨⟨Z472,Z4092,Z472,Z472⟩,Z1420,Z2243,(R u57 Z3106 57)⟩,⟨⟨(R u70 Z679 70),Z4156,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1575,(R u64 Z2438 64),Z3390⟩,⟨Z999,Z1794,Z2681,Z3962⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4044,(R u70 Z274 70),(R u70 Z274 70)⟩,(R Z1345 u155 155),(R u57 Z2080 57),Z2889⟩,⟨⟨Z516,Z4108,Z516,Z516⟩,(R (R Z1479 u89 89) u125 125),(R Z2301 u173 173),(R (R Z3208 u125 125) u128 128)⟩,⟨(R Z789 u112 112),Z1627,(R (R Z2563 u58 58) u178 178),Z3897⟩,⟨Z1048,Z1847,Z2699,Z3978⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4060,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1379,(R Z2194 u171 171),(R u57 Z2928 57)⟩,⟨⟨Z574,(R Z4124 u112 112),Z574,Z574⟩,Z1511,Z2341,(R u64 Z3270 64)⟩,⟨Z894,Z1705,(R (R Z2641 u113 113) u123 123),Z3925⟩,⟨(R u7 Z1116 7),Z1892,Z2765,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4016,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1200,(R u7 Z1976 7),Z2811⟩,⟨⟨Z431,Z4080,Z431,Z431⟩,Z1407,Z2231,(R u57 Z3013 57)⟩,⟨⟨(R Z630 u69 69),(R Z4144 u112 112),(R Z630 u69 69),(R Z630 u69 69)⟩,Z1561,Z2393,Z3321⟩,⟨Z939,Z1763,Z2662,Z3950⟩⟩,⟨⟨⟨Z163,Z4032,Z163,Z163⟩,Z1283,Z2040,Z2846⟩,⟨⟨Z480,Z4096,Z480,Z480⟩,Z1428,Z2257,(R u57 Z3116 57)⟩,⟨⟨(R u71 Z720 71),Z4160,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1581,(R u57 Z2493 57),Z3500⟩,⟨Z1003,(R Z1820 u164 164),Z2685,Z3966⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4048,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1354,(R (R Z2138 u58 58) u170 170),(R Z2907 u128 128)⟩,⟨⟨Z526,Z4112,Z526,Z526⟩,Z1485,Z2317,Z3257⟩,⟨(R u65 Z824 65),(R Z1637 u128 128),(R u122 Z2581 122),Z3904⟩,⟨(R u70 Z1086 70),Z1851,(R (R Z2747 u113 113) u125 125),Z3982⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4064,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1383,Z2203,(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z578,Z4128,Z578,Z578⟩,Z1516,Z2361,(R u64 Z3274 64)⟩,⟨Z898,Z1721,(R (R Z2646 u113 113) u123 123),Z3930⟩,⟨(R u71 Z1146 71),(R u6 Z1912 6),Z2781,(R Z3999 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4004,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1155 71),(R u70 Z1940 70),Z2790⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z4069 u112 112),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1388,(R (R Z2220 u105 105) u123 123),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨(R Z602 u5 5),Z4133,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1522,Z2374,(R u64 Z3279 64)⟩,⟨Z913,Z1733,Z2651,Z3936⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4021,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1212,(R u71 Z1994 71),Z2834⟩,⟨⟨Z450,Z4085,Z450,Z450⟩,Z1412,Z2236,(R u64 Z3058 64)⟩,⟨⟨(R u70 Z667 70),Z4149,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1566,Z2422,Z3372⟩,⟨Z950,Z1777,Z2674,Z3955⟩⟩,⟨⟨⟨Z190,Z4037,Z190,Z190⟩,Z1312,(R Z2063 u112 112),Z2854⟩,⟨⟨Z501,Z4101,Z501,Z501⟩,Z1456,Z2269,(R u57 Z3124 57)⟩,⟨⟨(R u71 Z729 71),Z4165,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u64 Z1607 64),(R u57 Z2505 57),Z3651⟩,⟨Z1034,Z1833,Z2691,Z3971⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4053,(R u7 Z287 7),(R u7 Z287 7)⟩,(R (R Z1372 u89 89) u123 123),(R u122 Z2160 122),(R u57 Z2919 57)⟩,⟨⟨Z554,Z4117,Z554,Z554⟩,Z1493,(R (R Z2328 u105 105) u125 125),(R (R Z3262 u123 123) u128 128)⟩,⟨Z860,(R u65 Z1673 65),(R Z2615 u179 179),Z3914⟩,⟨(R u70 Z1097 70),Z1880,Z2753,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4009,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1187,(R u70 Z1947 70),Z2794⟩,⟨⟨(R Z391 u137 137),Z4073,(R Z391 u137 137),(R Z391 u137 137)⟩,Z1393,Z2224,(R u57 Z3000 57)⟩,⟨⟨Z616,Z4137,Z616,Z616⟩,Z1533,Z2382,(R u64 Z3283 64)⟩,⟨Z926,Z1743,Z2655,Z3943⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4025,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u57 Z1223 57),(R u71 Z2002 71),Z2838⟩,⟨⟨Z460,Z4089,Z460,Z460⟩,Z1416,Z2240,(R u122 Z3093 122)⟩,⟨⟨(R u70 Z674 70),Z4153,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1571,(R Z2430 u112 112),Z3380⟩,⟨(R Z977 u148 148),Z1784,Z2678,Z3959⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4041,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1322,(R u57 Z2074 57),Z2858⟩,⟨⟨Z507,(R Z4105 u112 112),Z507,Z507⟩,(R (R Z1476 u89 89) u125 125),Z2276,(R u122 Z3201 122)⟩,⟨Z771,Z1618,Z2557,Z3866⟩,⟨Z1041,Z1841,Z2695,Z3975⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4057,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1376,Z2170,(R u57 Z2923 57)⟩,⟨⟨Z560,Z4121,Z560,Z560⟩,Z1508,Z2335,(R u64 Z3267 64)⟩,⟨Z875,Z1696,Z2627,Z3922⟩,⟨(R u70 Z1103 70),Z1886,Z2759,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4013,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1194,Z1952,Z2805⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4077,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1404,Z2228,(R u57 Z3010 57)⟩,⟨⟨Z625,(R Z4141 u112 112),Z625,Z625⟩,Z1541,Z2389,Z3318⟩,⟨Z933,Z1752,Z2659,Z3947⟩⟩,⟨⟨⟨Z141,Z4029,Z141,Z141⟩,(R u57 Z1234 57),Z2011,Z2843⟩,⟨⟨Z473,Z4093,Z473,Z473⟩,Z1421,Z2251,(R u57 Z3110 57)⟩,⟨⟨Z686,Z4157,Z686,Z686⟩,Z1576,(R u64 Z2443 64),Z3415⟩,⟨Z1000,Z1795,Z2682,(R Z3963 u112 112)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4045,(R u70 Z275 70),(R u70 Z275 70)⟩,(R Z1346 u155 155),Z2117,Z2892⟩,⟨⟨Z519,Z4109,Z519,Z519⟩,(R (R Z1480 u89 89) u125 125),Z2304,Z3211⟩,⟨Z792,Z1634,(R (R Z2565 u58 58) u178 178),Z3898⟩,⟨(R Z1051 u69 69),Z1848,Z2700,Z3979⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4061,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1380,(R Z2195 u171 171),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨Z575,Z4125,Z575,Z575⟩,Z1512,Z2342,(R u64 Z3271 64)⟩,⟨Z895,Z1707,(R (R Z2642 u113 113) u123 123),Z3926⟩,⟨(R u71 Z1139 71),Z1895,Z2766,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4017,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1202,(R u7 Z1978 7),Z2817⟩,⟨⟨Z437,Z4081,Z437,Z437⟩,Z1408,Z2232,(R u57 Z3014 57)⟩,⟨⟨Z633,(R Z4145 u112 112),Z633,Z633⟩,Z1562,Z2394,Z3328⟩,⟨Z942,Z1768,Z2663,Z3951⟩⟩,⟨⟨⟨Z164,Z4033,Z164,Z164⟩,(R (R Z1291 u58 58) u154 154),Z2043,Z2847⟩,⟨⟨Z484,Z4097,Z484,Z484⟩,Z1434,Z2258,(R u57 Z3117 57)⟩,⟨⟨(R u71 Z721 71),Z4161,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1584,(R u57 Z2496 57),Z3548⟩,⟨Z1017,(R Z1823 u164 164),Z2686,Z3967⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4049,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1356,(R (R Z2140 u58 58) u170 170),Z2908⟩,⟨⟨Z527,Z4113,Z527,Z527⟩,Z1487,(R (R Z2323 u105 105) u125 125),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨(R u65 Z830 65),(R Z1638 u128 128),Z2583,Z3906⟩,⟨(R u70 Z1089 70),Z1852,(R (R Z2748 u113 113) u125 125),Z3983⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4065,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1384,Z2205,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z579,Z4129,Z579,Z579⟩,Z1517,Z2362,(R u64 Z3275 64)⟩,⟨Z900,Z1725,Z2647,Z3932⟩,⟨(R u71 Z1148 71),(R u6 Z1923 6),Z2782,(R Z4000 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2461013 ok2461013)
