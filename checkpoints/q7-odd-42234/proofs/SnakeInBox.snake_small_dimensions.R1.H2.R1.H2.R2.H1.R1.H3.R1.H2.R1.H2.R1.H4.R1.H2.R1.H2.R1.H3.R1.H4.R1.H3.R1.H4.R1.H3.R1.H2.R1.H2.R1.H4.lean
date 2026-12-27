import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def s2465292 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 111225898279994892218925104) (lf 155653) (lf 155653)) (node (lf 8412490009117514285188) (lf 3359055) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 140200551833759) (lf 123158724870216) (lf 140200551833759) (lf 140200551833759)) (lf 136904298930377)) (node (node (lf 1433735) (lf 141304224522429) (lf 1433735) (lf 1433735)) (node (lf 1417261) (lf 3506553) (lf 1417261) (lf 1417261)) (lf 15369576645) (lf 123710025162959)) (node (node (lf 31337759301641) (lf 3162371) (lf 31337759301641) (lf 31337759301641)) (node (lf 8855301943827497320592) (lf 11275395112) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 129207314768067) (lf 1612345848116068390)) (node (node (lf 4228128799) (lf 3162407) (lf 4228128799) (lf 4228128799)) (node (lf 34638576050203) (lf 105563317338136) (lf 34638576050203) (lf 34638576050203)) (lf 132506252353743) (lf 110016824881924623227781164))) (node (node (node (lf 172037) (lf 1024121) (lf 172037) (lf 172037)) (node (lf 100617059360931) (lf 3342685) (lf 100617059360931) (lf 100617059360931)) (node (lf 96718788228421268288241696) (lf 139652339056726) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 14832853147)) (node (node (lf 1543675923) (lf 140203773386943) (lf 1543675923) (lf 1543675923)) (node (lf 12685025453) (lf 3506559) (lf 12685025453) (lf 12685025453)) (lf 113812943986883) (lf 1843297)) (node (node (lf 6789122479188201341064) (lf 3178765) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1396146674501730326) (lf 15301927012) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 14027432139) (lf 62129454227497)) (node (node (lf 14966579351) (lf 3440943) (lf 14966579351) (lf 14966579351)) (node (lf 11658900734477227884572) (lf 117659019165736) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 14497120404) (lf 139104127590573))) (node (node (node (lf 1122313) (lf 140754200363192) (lf 1122313) (lf 1122313)) (node (lf 97318121824421) (lf 3457383) (lf 97318121824421) (lf 97318121824421)) (node (lf 106115557105825) (lf 15301656676) (lf 106115557105825) (lf 106115557105825)) (lf 14832853197)) (node (node (lf 10537345173) (lf 70926889525345) (lf 10537345173) (lf 10537345173)) (node (lf 91277957943850287122169894) (lf 12483338298) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 99135754527527676485861384) (lf 141302345490649)) (node (node (lf 120407194837147) (lf 3178773) (lf 120407194837147) (lf 120407194837147)) (node (lf 31339772715033) (lf 11275477032) (lf 31339772715033) (lf 31339772715033)) (lf 5302214727) (lf 132506789159081)) (node (node (lf 106113677893785) (lf 3506491) (lf 106113677893785) (lf 106113677893785)) (node (lf 9298023808194401632412) (lf 125356540198966) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 122060287959238) (lf 69826438324327))) (node (node (node (lf 1286289) (lf 8658067565) (lf 1286289) (lf 1286289)) (node (lf 32438613270563) (lf 3408241) (lf 32438613270563) (lf 32438613270563)) (node (lf 13356277955) (lf 138554572243056) (lf 13356277955) (lf 13356277955)) (lf 53332690001999)) (node (node (lf 100615582834835) (lf 141304358772929) (lf 100615582834835) (lf 100615582834835)) (node (lf 62125695672361) (lf 15704563818) (lf 62125695672361) (lf 62125695672361)) (lf 8560262142083443769480) (lf 7315693605)) (node (node (lf 6241361941) (lf 3244315) (lf 6241361941) (lf 6241361941)) (node (lf 136901614297241) (lf 15302008932) (lf 136901614297241) (lf 136901614297241)) (lf 16040845519) (lf 1941613)) (node (node (lf 93469629776035) (lf 3195205) (lf 93469629776035) (lf 93469629776035)) (node (lf 69823216672815) (lf 136351925076026) (lf 69823216672815) (lf 69823216672815)) (lf 15101272279) (lf 1080995317913600174)))) (node (node (node (node (lf 1204357) (lf 132507191877809) (lf 1204357) (lf 1204357)) (node (lf 56627600613411) (lf 3342673) (lf 56627600613411) (lf 56627600613411)) (node (lf 9371810785588751483038) (lf 131954818023496) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 9150593986187843141784)) (node (node (lf 1695919) (lf 70927023726687) (lf 1695919) (lf 1695919)) (node (lf 3288703013) (lf 3375485) (lf 3288703013) (lf 3288703013)) (lf 43435608825923) (lf 140202833862815)) (node (node (lf 84628054144109948558278664) (lf 3227907) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 12684927125) (lf 12483354682) (lf 12684927125) (lf 12684927125)) (lf 1053962173263995074) (lf 62129454243941)) (node (node (lf 4228112407) (lf 3309863) (lf 4228112407) (lf 4228112407)) (node (lf 1414163272302936090) (lf 123155503644696) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 132506252353737) (lf 132507057873069))) (node (node (node (lf 1220741) (lf 2039929) (lf 1220741) (lf 1220741)) (node (lf 1384489) (lf 3408225) (lf 1384489) (lf 1384489)) (node (lf 106115691421881) (lf 128657491050586) (lf 106115691421881) (lf 106115691421881)) (lf 1810525)) (node (node (lf 10134659219) (lf 70927023841393) (lf 10134659219) (lf 10134659219)) (node (lf 15906349229) (lf 1089543) (lf 15906349229) (lf 15906349229)) (lf 927851487757353094) (lf 53332555800657)) (node (node (lf 7969822190145161576584) (lf 3293453) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 105015777091735) (lf 15704580202) (lf 105015777091735) (lf 105015777091735)) (lf 14027432133) (lf 66528037642313)) (node (node (lf 35736342749209) (lf 3260721) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115557187741) (lf 11275124776) (lf 106115557187741) (lf 106115557187741)) (lf 52232775721031) (lf 9298240007368015970476))) (node (node (node (lf 6198790635083801870468) (lf 2089213) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128105521160359) (lf 3391851) (lf 128105521160359) (lf 128105521160359)) (node (lf 141300197695649) (lf 138553766936676) (lf 141300197695649) (lf 141300197695649)) (lf 16980386013)) (node (node (lf 1237015) (lf 70926621089857) (lf 1237015) (lf 1237015)) (node (lf 16040468655) (lf 13422862408) (lf 16040468655) (lf 16040468655)) (lf 128107132035271) (lf 141302345474257)) (node (node (lf 981871590655615122) (lf 3162391) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 66524816023593) (lf 12483436602) (lf 66524816023593) (lf 66524816023593)) (lf 7449731143) (lf 1117020815994978472)) (node (node (lf 7084274890716363292816) (lf 3277119) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 35738356244511) (lf 136351656640566) (lf 35738356244511) (lf 35738356244511)) (lf 122060220711062) (lf 69826438324271))) (node (node (node (lf 1679517) (lf 8389500989) (lf 1679517) (lf 1679517)) (node (lf 10994520702001000833058) (lf 3506545) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 1613893) (lf 139654889193596) (lf 1613893) (lf 1613893)) (lf 69825498701855)) (node (node (lf 118209782161559) (lf 141304224686305) (lf 118209782161559) (lf 118209782161559)) (node (lf 91882494582086001678942224) (lf 16644087928) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 58829979623499) (lf 130307766132901)) (node (node (lf 10537361557) (lf 3440927) (lf 10537361557) (lf 10537361557)) (node (lf 12416524441) (lf 15704662122) (lf 12416524441) (lf 12416524441)) (lf 62127843434569) (lf 62129722712109)) (node (node (lf 10773096719422698307588) (lf 3227975) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 106115691405495) (lf 117660629778496) (lf 106115691405495) (lf 106115691405495)) (lf 123709622509769) (lf 70926084202605)))) (node (node (node (node (lf 1335431) (lf 141303419314353) (lf 1335431) (lf 1335431)) (node (lf 56628003266595) (lf 3473751) (lf 56628003266595) (lf 56628003266595)) (node (lf 35738356228129) (lf 119861129461846) (lf 35738356228129) (lf 35738356228129)) (lf 52232909840411)) (node (node (lf 270353) (lf 1720445434923434046) (lf 270353) (lf 270353)) (node (lf 7315365933) (lf 3473789) (lf 7315365933) (lf 7315365933)) (lf 56630151028807) (lf 140202699579599)) (node (node (lf 84628054252200188107194376) (lf 3350935) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12617810068) (lf 13422878792) (lf 12617810068) (lf 12617810068)) (lf 6241755211) (lf 66528037642343)) (node (node (lf 10805829787) (lf 3457321) (lf 10805829787) (lf 10805829787)) (node (lf 1548349) (lf 131951596797976) (lf 1548349) (lf 1548349)) (lf 8855446076609906933904) (lf 139104127639757))) (node (node (node (lf 73735) (lf 8121032793) (lf 73735) (lf 73735)) (node (lf 57727649128487) (lf 3514795) (lf 57727649128487) (lf 57727649128487)) (node (lf 106115691389105) (lf 139652607492186) (lf 106115691389105) (lf 106115691389105)) (lf 68725718605853)) (node (node (lf 1220629) (lf 70927023808609) (lf 1220629) (lf 1220629)) (node (lf 3288719399) (lf 1187973) (lf 3288719399) (lf 3288719399)) (lf 1646665) (lf 106390194929471084095471648)) (node (node (lf 50029859676187) (lf 3244303) (lf 50029859676187) (lf 50029859676187)) (node (lf 104465954168982) (lf 16644104312) (lf 104465954168982) (lf 104465954168982)) (lf 15906480325) (lf 136905372803301)) (node (node (lf 53328528777241) (lf 3424567) (lf 53328528777241) (lf 53328528777241)) (node (lf 16980091067) (lf 138549740404776) (lf 16980091067) (lf 16980091067)) (lf 1540282755513507862) (lf 62129856929895))) (node (node (node (lf 368657) (lf 2089195) (lf 368657) (lf 368657)) (node (lf 128105521225897) (lf 3539307) (lf 128105521225897) (lf 128105521225897)) (node (lf 9445602264933595480224) (lf 16643981414) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 16980353229)) (node (node (lf 30238650343447) (lf 141304359002353) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819226791) (lf 14630821978) (lf 12819226791) (lf 12819226791)) (lf 114912455598217) (lf 9445746397716005191888)) (node (node (lf 1286173) (lf 3375385) (lf 1286173) (lf 1286173)) (node (lf 12416639145) (lf 13422960712) (lf 12416639145) (lf 12416639145)) (lf 14027448519) (lf 61030211084331)) (node (node (lf 1335331) (lf 3408193) (lf 1335331) (lf 1335331)) (node (lf 69823350956087) (lf 109963645616186) (lf 69823350956087) (lf 69823350956087)) (lf 53332287348761) (lf 110621361578709332299202606))) (node (node (node (lf 385041) (lf 17249050861) (lf 385041) (lf 385041)) (node (lf 102815948431523) (lf 3309941) (lf 102815948431523) (lf 102815948431523)) (lf 11953940561512599404548) (lf 69825364451407)) (node (node (lf 6715326495144419672198) (lf 141303956250817) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 132503030849705) (lf 17046741118) (lf 132503030849705) (lf 132503030849705)) (lf 12175328513094859710530) (lf 129757943210148)) (node (node (lf 12684894365) (lf 3211553) (lf 12684894365) (lf 12684894365)) (node (lf 136902151184553) (lf 16644186232) (lf 136902151184553) (lf 136902151184553)) (lf 62128917192781) (lf 68726792478797)) (node (node (lf 125905424130211) (lf 3408201) (lf 125905424130211) (lf 125905424130211)) (node (lf 106115691372703) (lf 12885737536) (lf 106115691372703) (lf 106115691372703)) (lf 119311441666201) (lf 62129856913457)))) (node (node (node (node (lf 1597603) (lf 8892402629997261095088) (lf 1597603) (lf 1597603)) (node (lf 88859811120685952352403462) (lf 3391835) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 70922862567473) (lf 128657222615126) (lf 70922862567473) (lf 70922862567473)) (lf 1558296054712582170)) (node (node (lf 1319057) (lf 1720444884026638398) (lf 1319057) (lf 1319057)) (node (lf 11611234469) (lf 3383707) (lf 11611234469) (lf 11611234469)) (lf 56630687948871) (lf 9371954918371161194654)) (node (node (lf 119307817394327) (lf 3514795) (lf 119307817394327) (lf 119307817394327)) (node (lf 31339772698647) (lf 14630838362) (lf 31339772698647) (lf 31339772698647)) (lf 7315529805) (lf 66527500754985)) (node (node (lf 10671579287) (lf 3195179) (lf 10671579287) (lf 10671579287)) (node (lf 68723570860077) (lf 100066832859176) (lf 68723570860077) (lf 68723570860077)) (lf 14564237461) (lf 132507057823917))) (node (node (node (lf 1122439) (lf 141303956185273) (lf 1122439) (lf 1122439)) (node (lf 89464347790445215167578120) (lf 3424613) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 141300197744801) (lf 131956428636256) (lf 141300197744801) (lf 141300197744801)) (lf 15101305051)) (node (node (lf 10268876947) (lf 70927023611969) (lf 10268876947) (lf 10268876947)) (node (lf 4228243499) (lf 11275378728) (lf 4228243499) (lf 4228243499)) (lf 99135164195684672269221896) (lf 123710025212113)) (node (node (lf 50031738707987) (lf 3358995) (lf 50031738707987) (lf 50031738707987)) (node (lf 1515577) (lf 17046757502) (lf 1515577) (lf 1515577)) (lf 5436465227) (lf 136904835899561)) (node (node (lf 87046200935750735069642768) (lf 3359035) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 139101174472877) (lf 109963377180726) (lf 139101174472877) (lf 139101174472877)) (lf 122610110881991) (lf 62129856897103))) (node (node (node (lf 630789) (lf 1925307) (lf 630789) (lf 630789)) (node (lf 8560118005452542083208) (lf 3285391) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 4765294659) (lf 136355146301546) (lf 4765294659) (lf 4765294659)) (lf 53332690034775)) (node (node (lf 47832446984211) (lf 141304358969569) (lf 47832446984211) (lf 47832446984211)) (node (lf 35737416622121) (lf 15301910628) (lf 35737416622121) (lf 35737416622121)) (lf 128107668971721) (lf 9445746397715736690848)) (node (node (lf 6241361947) (lf 3490073) (lf 6241361947) (lf 6241361947)) (node (lf 106115288719513) (lf 14630920282) (lf 106115288719513) (lf 106115288719513)) (lf 14966972619) (lf 1630363545496281130)) (node (node (lf 1306066984232058915) (lf 3522881) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 34638576148511) (lf 125356808634426) (lf 34638576148511) (lf 34638576148511)) (lf 66526963769417) (lf 140203907735759))) (node (node (node (lf 1302673) (lf 16980484285) (lf 1302673) (lf 1302673)) (node (lf 837765199746654370) (lf 3408249) (lf 837765199746654370) (lf 837765199746654370)) (lf 125907840311491) (lf 105784551419033653416149022)) (node (node (lf 1253401) (lf 9482770506747171700928) (lf 1253401) (lf 1253401)) (node (lf 132504104607917) (lf 1187975) (lf 132504104607917) (lf 132504104607917)) (lf 129206509478091) (lf 61029942616103)) (node (node (lf 14832607389) (lf 3178789) (lf 14832607389) (lf 14832607389)) (node (lf 1531963) (lf 17046839422) (lf 1531963) (lf 1531963)) (lf 101553901350691461298487312) (lf 62129722662957)) (node (node (lf 11611218085) (lf 3539273) (lf 11611218085) (lf 11611218085)) (node (lf 105015911309487) (lf 138551351017536) (lf 105015911309487) (lf 105015911309487)) (lf 15101272217) (lf 62129454063665))))) (node (node (node (node (node (lf 286725) (lf 141303419363561) (lf 286725) (lf 286725)) (node (lf 1368103) (lf 3490127) (lf 1368103) (lf 1368103)) (node (lf 7084410014100092207262) (lf 125357748158536) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 123709622395033)) (node (node (lf 1695879) (lf 139104127525053) (lf 1695879) (lf 1695879)) (node (lf 3288703019) (lf 3539321) (lf 3288703019) (lf 3288703019)) (lf 15369609413) (lf 140202833862871)) (node (node (lf 48929945346057) (lf 3187075) (lf 48929945346057) (lf 48929945346057)) (node (lf 12685090981) (lf 12214255623) (lf 12685090981) (lf 12685090981)) (lf 981897982156300482) (lf 13208364209916567142438)) (node (node (lf 6375612447) (lf 3211559) (lf 6375612447) (lf 6375612447)) (node (lf 1414164371881812010) (lf 109961363914776) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 123709085556937) (lf 132507057873125))) (node (node (node (lf 303109) (lf 991333) (lf 303109) (lf 303109)) (node (lf 783718705347707014) (lf 3318163) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 96718788228421268288176160) (lf 123159932829786) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 14967070923)) (node (node (lf 1812111379) (lf 1153061708313116862) (lf 1812111379) (lf 1812111379)) (node (lf 15906250925) (lf 3539327) (lf 15906250925) (lf 15906250925)) (lf 118210990497987) (lf 53332690051105)) (node (node (lf 7969714099905612644488) (lf 3195149) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11437260579666835849238) (lf 835591) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 13758980293) (lf 66527500738633)) (node (node (lf 14966841503) (lf 3522863) (lf 14966841503) (lf 14966841503)) (node (lf 11658900736126696652828) (lf 119858042454056) (lf 11658900736126696652828) (lf 11658900736126696652828)) (lf 14765555860) (lf 9298240007368016167116))) (node (node (node (lf 40134926082057) (lf 140754200232120) (lf 40134926082057) (lf 40134926082057)) (node (lf 92919941079177) (lf 3506535) (lf 92919941079177) (lf 92919941079177)) (node (lf 141300197728433) (lf 128658162139236) (lf 141300197728433) (lf 141300197728433)) (lf 16980353243)) (node (node (lf 10537345173) (lf 70926889525313) (lf 10537345173) (lf 10537345173)) (node (lf 11879702699) (lf 12885426181) (lf 11879702699) (lf 11879702699)) (lf 114912455614661) (lf 123710025179297)) (node (node (lf 120407060603027) (lf 3195157) (lf 120407060603027) (lf 120407060603027)) (node (lf 66524279136297) (lf 12214255633) (lf 66524279136297) (lf 66524279136297)) (lf 6375989323) (lf 136904835670185)) (node (node (lf 123705863938201) (lf 3522875) (lf 123705863938201) (lf 123705863938201)) (node (lf 1564735) (lf 12214648886) (lf 1564735) (lf 1564735)) (lf 122060287959190) (lf 61030076833871))) (node (node (node (lf 1417361) (lf 8658067549) (lf 1417361) (lf 1417361)) (node (lf 58827831877675) (lf 3441009) (lf 58827831877675) (lf 58827831877675)) (node (lf 13624713411) (lf 139654083887216) (lf 13624713411) (lf 13624713411)) (lf 69825498701911)) (node (node (lf 118207768879251) (lf 141304224751857) (lf 118207768879251) (lf 118207768879251)) (node (lf 62126769446957) (lf 16107044869) (lf 62126769446957) (lf 62126769446957)) (lf 8560262142083443753096) (lf 59930162274341)) (node (node (lf 6241624093) (lf 3277083) (lf 6241624093) (lf 6241624093)) (node (lf 12953526441) (lf 835601) (lf 12953526441) (lf 12953526441)) (lf 8781650092566125297862) (lf 62129722712165)) (node (node (lf 1351717) (lf 3342661) (lf 1351717) (lf 1351717)) (node (lf 69823216672799) (lf 138550948364346) (lf 69823216672799) (lf 69823216672799)) (lf 14564384969) (lf 1144046262788145326)))) (node (node (node (node (lf 1335429) (lf 141303419347177) (lf 1335429) (lf 1335429)) (node (lf 30239724216359) (lf 3359063) (lf 30239724216359) (lf 30239724216359)) (node (lf 9371810785588483047582) (lf 136352864600136) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 1794139)) (node (node (lf 927837191354318982) (lf 70927023726655) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4094042157) (lf 3391869) (lf 4094042157) (lf 4094042157)) (lf 47833655337027) (lf 122610245099727)) (node (node (lf 84628054252200188107210772) (lf 3252619) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12617973924) (lf 12885426183) (lf 12617973924) (lf 12617973924)) (lf 1679437) (lf 66527500755045)) (node (node (lf 6375596055) (lf 3375401) (lf 6375596055) (lf 6375596055)) (node (lf 1414164371814563866) (lf 125354526933016) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 8265082710607389065360) (lf 139104127639781))) (node (node (node (lf 1351813) (lf 8658034793) (lf 1351813) (lf 1351813)) (node (lf 22542605918217) (lf 3440993) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115691421873) (lf 131956025983066) (lf 106115691421873) (lf 106115691421873)) (lf 53332555817037)) (node (node (lf 10403094675) (lf 70927023841377) (lf 10403094675) (lf 10403094675)) (node (lf 8707709976289488486564) (lf 139269) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 963880284776317062) (lf 70925010214945)) (node (node (lf 7969822190145161560200) (lf 3326221) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 101717107859607) (lf 16107044871) (lf 101717107859607) (lf 101717107859607)) (lf 14832771277) (lf 66528037642281)) (node (node (lf 53328528793625) (lf 3309873) (lf 53328528793625) (lf 53328528793625)) (node (lf 139101174472891) (lf 128654135607336) (lf 139101174472891) (lf 139101174472891)) (lf 52232775720983) (lf 9298226494919463764140))) (node (node (node (lf 7379382255801213173892) (lf 2072811) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104984289445) (lf 3441003) (lf 128104984289445) (lf 128104984289445)) (node (lf 7121298999747529801888) (lf 139653278580836) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 15101304989)) (node (node (lf 17044108140563) (lf 70926620958785) (lf 17044108140563) (lf 17044108140563)) (node (lf 11745452199) (lf 14362001413) (lf 11745452199) (lf 11745452199)) (lf 128107668906183) (lf 141302345474209)) (node (node (lf 981886983952629915) (lf 3211543) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 66524816023577) (lf 12885426193) (lf 66524816023577) (lf 66524816023577)) (lf 7449862223) (lf 1117024664621220008)) (node (node (lf 8264866511433774596240) (lf 3309887) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 69823350956091) (lf 138550679928886) (lf 69823350956091) (lf 69823350956091)) (lf 1777753) (lf 69826438291535))) (node (node (node (lf 1679533) (lf 8389369917) (lf 1679533) (lf 1679533)) (node (lf 10994736874783114616866) (lf 3539313) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 55530236715075) (lf 52232909938767)) (node (node (lf 118208171532435) (lf 141304224686273) (lf 118208171532435) (lf 118208171532435)) (node (lf 91882494649641645491191824) (lf 16912449541) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 58829979639883) (lf 128108474179749)) (node (node (lf 12684861595) (lf 3490079) (lf 12684861595) (lf 12684861595)) (node (lf 16711622825) (lf 16107044881) (lf 16711622825) (lf 16711622825)) (lf 62128917192783) (lf 68726792478821)) (node (node (lf 10773348923200854310916) (lf 3260743) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 106115691405487) (lf 119859653066816) (lf 106115691405487) (lf 106115691405487)) (lf 136904298930391) (lf 62129856946257)))) (node (node (node (node (lf 1597575) (lf 132506789224625) (lf 1597575) (lf 1597575)) (node (lf 56628540137507) (lf 3490135) (lf 56628540137507) (lf 56628540137507)) (node (lf 35738356162593) (lf 123159664394326) (lf 35738356162593) (lf 35738356162593)) (lf 1558297154291458122)) (node (node (lf 401425) (lf 1720445434923302974) (lf 401425) (lf 401425)) (node (lf 90673421238059478307651620) (lf 3506557) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 56630687899719) (lf 140202699579551)) (node (node (lf 88520954929301) (lf 3416479) (lf 88520954929301) (lf 88520954929301)) (node (lf 103366442385556) (lf 14362001415) (lf 103366442385556) (lf 103366442385556)) (lf 7315497035) (lf 62129454243913)) (node (node (lf 10805829783) (lf 3506473) (lf 10805829783) (lf 10805829783)) (node (lf 35738222026797) (lf 136349643374616) (lf 35738222026797) (lf 35738222026797)) (lf 8855446076609772716176) (lf 139104127639725))) (node (node (node (lf 188423) (lf 8120901689) (lf 188423) (lf 188423)) (node (lf 57727112241161) (lf 3539297) (lf 57727112241161) (lf 57727112241161)) (node (lf 106115691389089) (lf 125359358771296) (lf 106115691389089) (lf 106115691389089)) (lf 68725987057741)) (node (node (lf 15944596496403) (lf 70927023808577) (lf 15944596496403) (lf 15944596496403)) (node (lf 4228259887) (lf 10200743941) (lf 4228259887) (lf 4228259887)) (lf 48933703852103) (lf 106390194929471083827036192)) (node (node (lf 50031738724379) (lf 3260687) (lf 50031738724379) (lf 50031738724379)) (node (lf 101167352037526) (lf 16912449543) (lf 101167352037526) (lf 101167352037526)) (lf 15906611405) (lf 132506789388489)) (node (node (lf 53330676293661) (lf 3473719) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953559213) (lf 139649252048936) (lf 12953559213) (lf 12953559213)) (lf 1540279456911376406) (lf 69826572574827))) (node (node (node (lf 630801) (lf 2089179) (lf 630801) (lf 630801)) (node (lf 6789194545579406164104) (lf 3178861) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 9445602264933327044768) (lf 16912449638) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 16980353181)) (node (node (lf 47830836387863) (lf 141304359002337) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040452263) (lf 15033171973) (lf 16040452263) (lf 16040452263)) (lf 128107668906181) (lf 8302034753247350751392)) (node (node (lf 2214830107) (lf 3408153) (lf 2214830107) (lf 2214830107)) (node (lf 12416639129) (lf 14362001425) (lf 12416639129) (lf 12416639129)) (lf 14966989007) (lf 59930564976683)) (node (node (lf 2617548835) (lf 3440961) (lf 2617548835) (lf 2617548835)) (node (lf 69823350956079) (lf 117660227125306) (lf 69823350956079) (lf 69823350956079)) (lf 66526426882121) (lf 140203907735787))) (node (node (node (lf 647185) (lf 17249050845) (lf 647185) (lf 647185)) (node (lf 129204227498147) (lf 3342709) (lf 129204227498147) (lf 129204227498147)) (lf 112713432342723) (lf 69825364451359)) (node (node (lf 7895918115861830975622) (lf 141303956119745) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132504104607919) (lf 139271) (lf 132504104607919) (lf 132504104607919)) (lf 12175328519692063703115) (lf 127558718357668)) (node (node (lf 14832378013) (lf 3277089) (lf 14832378013) (lf 14832378013)) (node (lf 136902151184537) (lf 16912449553) (lf 136902151184537) (lf 136902151184537)) (lf 62128917192777) (lf 68726792478765)) (node (node (lf 11611185315) (lf 3424585) (lf 11611185315) (lf 11611185315)) (node (lf 140200686117047) (lf 128655746220096) (lf 140200686117047) (lf 140200686117047)) (lf 136903762043033) (lf 70926084202577)))) (node (node (node (node (lf 873787397950718084) (lf 9445818464107209818288) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 96218610196643) (lf 3440987) (lf 96218610196643) (lf 96218610196643)) (node (lf 35737953509409) (lf 131955757547606) (lf 35737953509409) (lf 35737953509409)) (lf 1558297154224209946)) (node (node (lf 1450129) (lf 17249067231) (lf 1450129) (lf 1450129)) (node (lf 12684992683) (lf 3408255) (lf 12684992683) (lf 12684992683)) (lf 98530627489893313900199942) (lf 9371954918371161129118)) (node (node (lf 119309428007063) (lf 3547567) (lf 119309428007063) (lf 119309428007063)) (node (lf 34638307581975) (lf 15033171975) (lf 34638307581975) (lf 34638307581975)) (lf 6241755205) (lf 57731273269289)) (node (node (lf 12819095707) (lf 3260715) (lf 12819095707) (lf 12819095707)) (node (lf 68723570860061) (lf 102265856147496) (lf 68723570860061) (lf 68723570860061)) (lf 14832672917) (lf 139104396091597))) (node (node (node (lf 1237127) (lf 141303956054201) (lf 1237127) (lf 1237127)) (node (lf 89464347826474012186542088) (lf 3359079) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 106115557171377) (lf 136354475212896) (lf 106115557171377) (lf 106115557171377)) (lf 123709890977997)) (node (node (lf 10268876947) (lf 70926889590897) (lf 10268876947) (lf 10268876947)) (node (lf 4228243495) (lf 12214255621) (lf 4228243495) (lf 4228243495)) (lf 99135754491495030974873608) (lf 141302345490653)) (node (node (lf 10404224882845128286226) (lf 3391763) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 35737953558569) (lf 10200743953) (lf 35737953558569) (lf 35737953558569)) (lf 5436465223) (lf 128108474212521)) (node (node (lf 87046201075363972919820304) (lf 3391803) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 139101174472861) (lf 117659958689846) (lf 139101174472861) (lf 139101174472861)) (lf 122610110881943) (lf 62129856897071))) (node (node (node (lf 368669) (lf 1794235) (lf 368669) (lf 368669)) (node (lf 8560118009301034123400) (lf 3309935) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 5033730115) (lf 138554169589866) (lf 5033730115) (lf 5033730115)) (lf 53332690034767)) (node (node (lf 47832447049751) (lf 141304358969537) (lf 47832447049751) (lf 47832447049751)) (node (lf 62125695688745) (lf 835589) (lf 62125695688745) (lf 62125695688745)) (lf 7969930299079227113608) (lf 9445746396616225063072)) (node (node (lf 4093911069) (lf 3522841) (lf 4093911069) (lf 4093911069)) (node (lf 136902151184567) (lf 15033171985) (lf 136902151184567) (lf 136902151184567)) (lf 16040714443) (lf 1630362445917274154)) (node (node (lf 11208532131) (lf 3547567) (lf 11208532131) (lf 11208532131)) (node (lf 69823216705591) (lf 12483084346) (lf 69823216705591) (lf 69823216705591)) (lf 53332287234073) (lf 140203907735727))) (node (node (node (lf 1433745) (lf 16980353213) (lf 1433745) (lf 1433745)) (node (lf 1053937981860438178) (lf 3424633) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 15369543875) (lf 123710025195735)) (node (node (lf 18143619768329) (lf 9482770506747171569856) (lf 18143619768329) (lf 18143619768329)) (node (lf 132504104607913) (lf 10200743943) (lf 132504104607913) (lf 132504104607913)) (lf 120410282221763) (lf 61029808136231)) (node (node (lf 8117414157133615939732) (lf 3195173) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 34638710399019) (lf 92369177608216) (lf 34638710399019) (lf 34638710399019)) (lf 123709085573325) (lf 68727060930637)) (node (node (lf 125905692598437) (lf 3162443) (lf 125905692598437) (lf 125905692598437)) (node (lf 105015911309471) (lf 139650862661696) (lf 105015911309471) (lf 105015911309471)) (lf 16711885001) (lf 111225898279995991999184976))))) (node (node (node (node (node (lf 548869) (lf 132507192074449) (lf 548869) (lf 548869)) (node (lf 25841275035683) (lf 3178833) (lf 25841275035683) (lf 25841275035683)) (node (lf 9371810785588751548590) (lf 13422608456) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 136904298930329)) (node (node (lf 1433759) (lf 1153060608667254972) (lf 1433759) (lf 1433759)) (node (lf 3020251173) (lf 3187075) (lf 3020251173) (lf 3020251173)) (lf 8412634141899923931268) (lf 123710025162911)) (node (node (lf 48932092846103) (lf 3195139) (lf 48932092846103) (lf 48932092846103)) (node (lf 12685090965) (lf 12214919222) (lf 12685090965) (lf 12685090965)) (lf 1053955576194228418) (lf 1612349146650951718)) (node (node (lf 2080595991) (lf 3227943) (lf 2080595991) (lf 2080595991)) (node (lf 1414164371881811994) (lf 117657945423896) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 132505178579145) (lf 139104396091627))) (node (node (node (lf 565253) (lf 1024101) (lf 565253) (lf 565253)) (node (lf 819750800968704134) (lf 3342687) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 96718788228421268019740704) (lf 125358956118106) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 14967070875)) (node (node (lf 1812127763) (lf 2105473) (lf 1812127763) (lf 1812127763)) (node (lf 12684992677) (lf 57349) (lf 12684992677) (lf 12684992677)) (lf 118211393167559) (lf 53332689952801)) (node (node (lf 7969822190145161576596) (lf 3244301) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1396149973036613654) (lf 1106022) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 14832738507) (lf 66527500738601)) (node (node (lf 8191210140627843104918) (lf 3178801) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953559227) (lf 123156577386536) (lf 12953559227) (lf 12953559227)) (lf 120960776175764) (lf 9298240007368016167084))) (node (node (node (lf 79790579942186610048679940) (lf 136904768684216) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128104447402149) (lf 3539303) (lf 128104447402149) (lf 128104447402149)) (node (lf 141300197728417) (lf 131956697071716) (lf 141300197728417) (lf 141300197728417)) (lf 14832853149)) (node (node (lf 1253525) (lf 70926889394241) (lf 1253525) (lf 1253525)) (node (lf 11879702695) (lf 12885991488) (lf 11879702695) (lf 11879702695)) (lf 128106595147973) (lf 141302345490641)) (node (node (lf 120407194820755) (lf 3227925) (lf 120407194820755) (lf 120407194820755)) (node (lf 66524279136281) (lf 12215001142) (lf 66524279136281) (lf 66524279136281)) (lf 7449731147) (lf 1117024664621449416)) (node (node (lf 123708011454621) (lf 3178813) (lf 123708011454621) (lf 123708011454621)) (node (lf 35738356244535) (lf 128655075131446) (lf 35738356244535) (lf 35738356244535)) (lf 118761685827734) (lf 61030076833839))) (node (node (node (lf 1679505) (lf 8658067517) (lf 1679505) (lf 1679505)) (node (lf 58827831894059) (lf 3457393) (lf 58827831894059) (lf 58827831894059)) (node (lf 13624729795) (lf 138555109113976) (lf 13624729795) (lf 13624729795)) (lf 53332690001951)) (node (node (lf 100615985504407) (lf 141304224751841) (lf 100615985504407) (lf 100615985504407)) (node (lf 62126769446953) (lf 16107217008) (lf 62126769446953) (lf 62126769446953)) (lf 1663051) (lf 13134568226422339960868)) (node (node (lf 85837127663781805736280084) (lf 3522845) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12953526425) (lf 1187942) (lf 12953526425) (lf 12953526425)) (lf 1712209) (lf 68727060930667)) (node (node (lf 24741763391523) (lf 3162439) (lf 24741763391523) (lf 24741763391523)) (node (lf 96111964126363120197550110) (lf 139650460008506) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 16711885015) (lf 1144045712696787118)))) (node (node (node (node (lf 1597573) (lf 132507057856721) (lf 1597573) (lf 1597573)) (node (lf 56628003282983) (lf 3408215) (lf 56628003282983) (lf 56628003282983)) (node (lf 9371806279240076607646) (lf 138551887888456) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 52233044189259)) (node (node (lf 1187857) (lf 70927023595583) (lf 1187857) (lf 1187857)) (node (lf 7315267629) (lf 3416479) (lf 7315267629) (lf 7315267629)) (lf 56629748359235) (lf 140202699612375)) (node (node (lf 84628054252196339615170568) (lf 3285391) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12617973908) (lf 12886007872) (lf 12617973908) (lf 12617973908)) (lf 5436448843) (lf 57731273498697)) (node (node (lf 6375858207) (lf 3408169) (lf 6375858207) (lf 6375858207)) (node (lf 12819341499) (lf 10201382936) (lf 12819341499) (lf 12819341499)) (lf 8855378520966094717072) (lf 130307900350669))) (node (node (node (lf 1613957) (lf 8658034777) (lf 1613957) (lf 1613957)) (node (lf 31339370061863) (lf 3473761) (lf 31339370061863) (lf 31339370061863)) (node (lf 106115691421857) (lf 136354072559706) (lf 106115691421857) (lf 106115691421857)) (lf 68725987057755)) (node (node (lf 10403111059) (lf 70927023841345) (lf 10403111059) (lf 10403111059)) (node (lf 1433647) (lf 1187845) (lf 1433647) (lf 1433647)) (lf 963883583378350214) (lf 106390194929471084095537232)) (node (node (lf 1269787) (lf 3162383) (lf 1269787) (lf 1269787)) (node (lf 855785096552431766) (lf 16107233392) (lf 855785096552431766) (lf 855785096552431766)) (lf 15906513101) (lf 62129453998121)) (node (node (lf 53330676293663) (lf 3359031) (lf 53330676293663) (lf 53330676293663)) (node (lf 12685107373) (lf 131952670539816) (lf 12685107373) (lf 12685107373)) (lf 52232641372183) (lf 9298240007367613317292))) (node (node (node (lf 7379454313395251101828) (lf 2072795) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128105521160357) (lf 3457387) (lf 128105521160357) (lf 128105521160357)) (node (lf 9445602264933595545776) (lf 15704342630) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 139103322218701)) (node (node (lf 30238247673875) (lf 70926084087873) (lf 30238247673875) (lf 30238247673875)) (node (lf 12819226795) (lf 14362386518) (lf 12819226795) (lf 12819226795)) (lf 119311039013061) (lf 141302345441489)) (node (node (lf 981886983818403986) (lf 3227927) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 66524279021593) (lf 12886089792) (lf 66524279021593) (lf 66524279021593)) (lf 100949364644900102929465414) (lf 1925227)) (node (node (lf 8265006124671624773776) (lf 3350935) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 35738356211759) (lf 139650191573046) (lf 35738356211759) (lf 35738356211759)) (lf 53332287348809) (lf 69826438291503))) (node (node (node (lf 918828892453732484) (lf 68726792364093) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 96218878664867) (lf 3195253) (lf 96218878664867) (lf 96218878664867)) (lf 55530505150531) (lf 69825364451415)) (node (node (lf 118209782145171) (lf 141304224555201) (lf 118209782145171) (lf 118209782145171)) (node (lf 132503030849709) (lf 16912523388) (lf 132503030849709) (lf 132503030849709)) (lf 58829979607107) (lf 130307497435301)) (node (node (lf 14832345243) (lf 3522847) (lf 14832345243) (lf 14832345243)) (node (lf 16711622809) (lf 16107315312) (lf 16711622809) (lf 16711622809)) (lf 53331750395977) (lf 59930565189709)) (node (node (lf 95119098552483) (lf 3342663) (lf 95119098552483) (lf 95119098552483)) (node (lf 106115691405471) (lf 123158187999296) (lf 106115691405471) (lf 106115691405471)) (lf 123709622509721) (lf 62129856946225)))) (node (node (node (node (lf 1335443) (lf 9445818464107210014928) (lf 1335443) (lf 1335443)) (node (lf 56628540203047) (lf 3539287) (lf 56628540203047) (lf 56628540203047)) (node (lf 70922862583841) (lf 125358687682646) (lf 70922862583841) (lf 70922862583841)) (lf 1558297154291458074)) (node (node (lf 663569) (lf 14093889002892771967038) (lf 663569) (lf 663569)) (node (lf 97318390292645) (lf 3539325) (lf 97318390292645) (lf 97318390292645)) (lf 56630151012419) (lf 9371954918371161194702)) (node (node (lf 101715094462613) (lf 3449251) (lf 101715094462613) (lf 101715094462613)) (node (lf 1499191) (lf 14362402902) (lf 1499191) (lf 1499191)) (lf 5436448837) (lf 62129454243881)) (node (node (lf 12819112095) (lf 3522857) (lf 12819112095) (lf 12819112095)) (node (lf 35738222026781) (lf 138548666662936) (lf 35738222026781) (lf 35738222026781)) (lf 14832836805) (lf 139104396091621))) (node (node (node (lf 319495) (lf 13872528070709319761976) (lf 319495) (lf 319495)) (node (lf 89462576903014139050622984) (lf 3375461) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 141300197744825) (lf 15033221216) (lf 141300197744825) (lf 141300197744825)) (lf 68725987057693)) (node (node (lf 1243008891726479364) (lf 70927023743073) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 7449485359) (lf 10201636888) (lf 7449485359) (lf 7449485359)) (lf 44535120453641) (lf 106390194929469984315408416)) (node (node (lf 50029859659795) (lf 3293455) (lf 50029859659795) (lf 50029859659795)) (node (lf 855785096552431766) (lf 16912539772) (lf 855785096552431766) (lf 855785096552431766)) (lf 8707854109071898132676) (lf 132506789388457)) (node (node (lf 53330676293657) (lf 3506487) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953559197) (lf 102266795671606) (lf 12953559197) (lf 12953559197)) (lf 12617996333166656798742) (lf 62129856929839))) (node (node (node (lf 237573) (lf 2089147) (lf 237573) (lf 237573)) (node (lf 8560118009301034123428) (lf 3309933) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 9445602263833815416992) (lf 17046683750) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 9298167940976811278492)) (node (node (lf 47832447000599) (lf 141304359002305) (lf 47832447000599) (lf 47832447000599)) (node (lf 16040583343) (lf 15033475168) (lf 16040583343) (lf 16040583343)) (lf 119310502109321) (lf 9445746397716005191840)) (node (node (lf 1946378261) (lf 3424537) (lf 1946378261) (lf 1946378261)) (node (lf 16711622839) (lf 14362484822) (lf 16711622839) (lf 16711622839)) (lf 16040730831) (lf 61030076604459)) (node (node (lf 2885984291) (lf 3473729) (lf 2885984291) (lf 2885984291)) (node (lf 69823350956063) (lf 119859250413626) (lf 69823350956063) (lf 69823350956063)) (lf 48934106505241) (lf 132507192090831))) (node (node (node (lf 385055) (lf 17249050813) (lf 385055) (lf 385055)) (node (lf 102816082649251) (lf 3252619) (lf 102816082649251) (lf 102816082649251)) (lf 13490495683) (lf 69825364418639)) (node (node (lf 7896026205551489900678) (lf 141303419248833) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 106114751766697) (lf 1187847) (lf 106114751766697) (lf 106114751766697)) (lf 113813212455107) (lf 129757741613220)) (node (node (lf 12684861589) (lf 3391779) (lf 12684861589) (lf 12684861589)) (node (lf 136901614182553) (lf 16912621692) (lf 136901614182553) (lf 136901614182553)) (lf 101553310987325458780586000) (lf 68727060930661)) (node (node (lf 125905692565667) (lf 3457353) (lf 125905692565667) (lf 125905692565667)) (node (lf 140200686117039) (lf 131954281152576) (lf 140200686117039) (lf 140200686117039)) (lf 15101272265) (lf 62129856716849)))) (node (node (node (node (lf 1089541) (lf 9445818464106941382832) (lf 1089541) (lf 1089541)) (node (lf 100616656707747) (lf 3490139) (lf 100616656707747) (lf 100616656707747)) (node (lf 70922862469153) (lf 136353804124246) (lf 70922862469153) (lf 70922862469153)) (lf 14967087323)) (node (node (lf 1712273) (lf 17249067199) (lf 1712273) (lf 1712273)) (node (lf 15906218155) (lf 3441023) (lf 15906218155) (lf 15906218155)) (lf 98531217785703672605851654) (lf 9371954918370892693662)) (node (node (lf 101715631349909) (lf 3383707) (lf 101715631349909) (lf 101715631349909)) (node (lf 1396149973103861798) (lf 15033491552) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 7315497029) (lf 66528037642341)) (node (node (lf 14966579355) (lf 3440941) (lf 14966579355) (lf 14966579355)) (node (lf 68723839311917) (lf 105564391079976) (lf 68723839311917) (lf 68723839311917)) (lf 14765719748) (lf 139104396091565))) (node (node (node (lf 1368199) (lf 136904835801273) (lf 1368199) (lf 1368199)) (node (lf 89464347826477860678582280) (lf 3408231) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 106115557171361) (lf 138553498501216) (lf 106115557171361) (lf 106115557171361)) (lf 139103322218715)) (node (node (lf 10537312403) (lf 70926889590881) (lf 10537312403) (lf 10537312403)) (node (lf 7449468967) (lf 12214902838) (lf 7449468967) (lf 7449468967)) (lf 99135754527523827993837576) (lf 123710025212065)) (node (node (lf 10404368998033204142098) (lf 3424531) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 35737953558553) (lf 10201735192) (lf 35737953558553) (lf 35737953558553)) (lf 6376005711) (lf 136905372803273)) (node (node (lf 123705863954585) (lf 3440955) (lf 123705863954585) (lf 123705863954585)) (node (lf 16980091053) (lf 119858981978166) (lf 16980091053) (lf 16980091053)) (lf 119311441649815) (lf 69826572574799))) (node (node (node (lf 630813) (lf 1144052859522465978) (lf 630813) (lf 630813)) (node (lf 8560118009301034107016) (lf 3342703) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 5033746499) (lf 139653681234026) (lf 5033746499) (lf 5033746499)) (lf 69825498701915)) (node (node (lf 84022336846697872777953286) (lf 141304358904033) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 62126769446959) (lf 1089638) (lf 62126769446959) (lf 62126769446959)) (lf 8560226109437932765320) (lf 1876069)) (node (node (lf 6241394717) (lf 3162395) (lf 6241394717) (lf 6241394717)) (node (lf 101717107875993) (lf 15033573472) (lf 101717107875993) (lf 101717107875993)) (lf 14966972615) (lf 1630363545428901930)) (node (node (lf 11476967587) (lf 3424579) (lf 11476967587) (lf 11476967587)) (node (lf 69823216705583) (lf 128655343566906) (lf 69823216705583) (lf 69823216705583)) (lf 66526963769369) (lf 1144046262788374734))) (node (node (node (lf 1695889) (lf 141304224653533) (lf 1695889) (lf 1695889)) (node (lf 1053944579064430763) (lf 3449251) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 13758963909) (lf 123710025195727)) (node (node (lf 31338296188951) (lf 9482770506746634698944) (lf 31338296188951) (lf 31338296188951)) (node (lf 7084346957107568115856) (lf 10201653272) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 129206375243971) (lf 1612349146718330950)) (node (node (lf 2214846491) (lf 3227941) (lf 2214846491) (lf 2214846491)) (node (lf 34638710399003) (lf 100065759117336) (lf 34638710399003) (lf 34638710399003)) (lf 132505178595533) (lf 68727060930605)) (node (node (lf 15369314469) (lf 3195211) (lf 15369314469) (lf 15369314469)) (node (lf 140200551866551) (lf 117661166649416) (lf 140200551866551) (lf 140200551866551)) (lf 14564270233) (lf 111225898279995991999184944))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 132507192074417) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 30239321546787) (lf 3211601) (lf 30239321546787) (lf 30239321546787)) (node (lf 9371810785588751548574) (lf 128656283091016) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 136903761928345)) (node (node (lf 1695903) (lf 2089087) (lf 1695903) (lf 1695903)) (node (lf 7315234859) (lf 3219847) (lf 7315234859) (lf 7315234859)) (lf 1630279) (lf 140202833862863)) (node (node (lf 84626873552489231146975240) (lf 3219847) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12416491669) (lf 12482723847) (lf 12416491669) (lf 12416491669)) (lf 1053962173398221003) (lf 1908841)) (node (node (lf 4228112411) (lf 3260711) (lf 4228112411) (lf 4228112411)) (node (lf 11584834534455803985946) (lf 119856968712216) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 132506252353741) (lf 132507057873101))) (node (node (node (lf 1122437) (lf 204517485248612) (lf 1122437) (lf 1122437)) (node (lf 819750800901554310) (lf 3375457) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 96718788228420168508112928) (lf 14630568026) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 999920078253801626)) (node (node (lf 1234000593027235859) (lf 70927023841401) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 15906218149) (lf 1105925) (lf 15906218149) (lf 15906218149)) (lf 118211393151171) (lf 70925010329633)) (node (node (lf 7969822186296669536392) (lf 3260685) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105015777091751) (lf 15704342535) (lf 105015777091751) (lf 105015777091751)) (lf 15906480331) (lf 57731139051561)) (node (node (lf 1318945) (lf 3211569) (lf 1318945) (lf 1318945)) (node (lf 106115557187757) (lf 125355600674856) (lf 106115557187757) (lf 106115557187757)) (lf 1761367) (lf 8855504637150434525356))) (node (node (node (lf 110512261243017) (lf 1153058409375531192) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104984289447) (lf 3359083) (lf 128104984289447) (lf 128104984289447)) (node (lf 106115288670369) (lf 136354743648356) (lf 106115288670369) (lf 106115288670369)) (lf 15101305037)) (node (node (lf 1286293) (lf 70926621089889) (lf 1286293) (lf 1286293)) (node (lf 12819243183) (lf 13422362629) (lf 12819243183) (lf 12819243183)) (lf 110514274869385) (lf 123710025113761)) (node (node (lf 837756402579759250) (lf 3277077) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 35737953443865) (lf 12482723857) (lf 35737953443865) (lf 35737953443865)) (lf 6375989319) (lf 1080992018976014504)) (node (node (lf 123708011454617) (lf 3277117) (lf 123708011454617) (lf 123708011454617)) (node (lf 35738356244527) (lf 131953610063926) (lf 35738356244527) (lf 35738356244527)) (lf 999917878962077846) (lf 69826438324303))) (node (node (node (lf 1417373) (lf 8389501021) (lf 1417373) (lf 1417373)) (node (lf 58827831861283) (lf 3482023) (lf 58827831861283) (lf 58827831861283)) (node (lf 111063963566275) (lf 139654620758136) (lf 111063963566275) (lf 111063963566275)) (lf 69825498701903)) (node (node (lf 118208171548823) (lf 141304224751809) (lf 118208171548823) (lf 118208171548823)) (node (lf 91880723694654925561987088) (lf 16643981317) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 50032947060803) (lf 130307766132933)) (node (node (lf 10805813403) (lf 3408159) (lf 10805813403) (lf 10805813403)) (node (lf 16711688377) (lf 15704342545) (lf 16711688377) (lf 16711688377)) (lf 53331750412361) (lf 62129722712141)) (node (node (lf 55528357437477) (lf 3211591) (lf 55528357437477) (lf 55528357437477)) (node (lf 96114251527134608588390430) (lf 109964048269376) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 14564384921) (lf 1974385)))) (node (node (node (node (lf 1204359) (lf 141303419314385) (lf 1204359) (lf 1204359)) (node (lf 56628540153895) (lf 3424599) (lf 56628540153895) (lf 56628540153895)) (node (lf 1581121) (lf 139651399532616) (lf 1581121) (lf 1581121)) (lf 51133398212635)) (node (node (lf 139273) (lf 1720445434923434078) (lf 139273) (lf 139273)) (node (lf 4094009381) (lf 3441021) (lf 4094009381) (lf 4094009381)) (lf 47834058006599) (lf 122610245099679)) (node (node (lf 84628054252200188107210760) (lf 3326211) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12349374612) (lf 13422362631) (lf 12349374612) (lf 12349374612)) (lf 5167996997) (lf 57731273498665)) (node (node (lf 86441664369572614550798358) (lf 3424553) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 855787295844155546) (lf 128653061865496) (lf 855787295844155546) (lf 855787295844155546)) (lf 8855446076609906966672) (lf 130307900350637))) (node (node (node (lf 1105927) (lf 8658034745) (lf 1105927) (lf 1105927)) (node (lf 26940786663433) (lf 3490145) (lf 26940786663433) (lf 26940786663433)) (node (lf 141300197744829) (lf 138553095848026) (lf 141300197744829) (lf 141300197744829)) (lf 53332555816989)) (node (node (lf 84672462880915) (lf 70927023808625) (lf 84672462880915) (lf 84672462880915)) (node (lf 3288719403) (lf 1089553) (lf 3288719403) (lf 3288719403)) (lf 963883583311200390) (lf 106390194929471084095537184)) (node (node (lf 32437673631771) (lf 3211535) (lf 32437673631771) (lf 32437673631771)) (node (lf 104465954168998) (lf 16643981319) (lf 104465954168998) (lf 104465954168998)) (lf 14832738501) (lf 66527500509225)) (node (node (lf 35736342732825) (lf 3408183) (lf 35736342732825) (lf 35736342732825)) (node (lf 12685107357) (lf 136350717116456) (lf 12685107357) (lf 12685107357)) (lf 1540282755513507910) (lf 1957999))) (node (node (node (lf 237585) (lf 2072763) (lf 237585) (lf 237585)) (node (lf 128104447385737) (lf 3506539) (lf 128104447385737) (lf 128104447385737)) (node (lf 9445602264933595545760) (lf 16107044966) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 139103322218653)) (node (node (lf 47830433718291) (lf 141304359002361) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040452267) (lf 14630469637) (lf 16040452267) (lf 16040452267)) (lf 128107132035269) (lf 123709622460577)) (node (node (lf 981886983952621714) (lf 3277079) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12953526455) (lf 13422362641) (lf 12953526455) (lf 12953526455)) (lf 14027448523) (lf 61030211084363)) (node (node (lf 8265006124671624741008) (lf 3375425) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 35738356211743) (lf 105565599039546) (lf 35738356211743) (lf 35738356211743)) (lf 66526963769431) (lf 110621361578709332567638062))) (node (node (node (lf 253969) (lf 14020102025498287898684) (lf 253969) (lf 253969)) (node (lf 102816082665643) (lf 3277173) (lf 102816082665643) (lf 102816082665643)) (lf 11953832472922519257092) (lf 52232909938719)) (node (node (lf 118209782210711) (lf 141303956250849) (lf 118209782210711) (lf 118209782210711)) (node (lf 106114751783081) (lf 17046683653) (lf 106114751783081) (lf 106114751783081)) (lf 12175256455500821782594) (lf 129757943210180)) (node (node (lf 10805813397) (lf 3178785) (lf 10805813397) (lf 10805813397)) (node (lf 106115288604825) (lf 16643981329) (lf 106115288604825) (lf 106115288604825)) (lf 62127843418185) (lf 59930565189677)) (node (node (lf 11342749859) (lf 3375433) (lf 11342749859) (lf 11342749859)) (node (lf 106115691372719) (lf 125357211287616) (lf 106115691372719) (lf 106115691372719)) (lf 136903762043081) (lf 62129856913489)))) (node (node (node (node (lf 1597587) (lf 9445818464107210014896) (lf 1597587) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 3359067) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 35738221944865) (lf 14362132566) (lf 35738221944865) (lf 35738221944865)) (lf 12765570287955624935450)) (node (node (lf 1187977) (lf 14093889002892771967038) (lf 1187977) (lf 1187977)) (node (lf 11879686315) (lf 3359103) (lf 11879686315) (lf 11879686315)) (lf 56630687883331) (lf 8265145767599913156766)) (node (node (lf 101715631349911) (lf 3482023) (lf 101715631349911) (lf 101715631349911)) (node (lf 34638441930775) (lf 14630469639) (lf 34638441930775) (lf 34638441930775)) (lf 6241787981) (lf 66527500755017)) (node (node (lf 14966595743) (lf 3162411) (lf 14966595743) (lf 14966595743)) (node (lf 68723839311931) (lf 139648178307096) (lf 68723839311931) (lf 68723839311931)) (lf 14832836757) (lf 132507057823949))) (node (node (node (lf 581639) (lf 141303956185305) (lf 581639) (lf 581639)) (node (lf 89464347826477860678582308) (lf 3391845) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 106115691323553) (lf 128657893703776) (lf 106115691323553) (lf 106115691323553)) (lf 12839492374438441746460)) (node (node (lf 86321931657363) (lf 70927023743041) (lf 86321931657363) (lf 86321931657363)) (node (lf 3154468903) (lf 11274616837) (lf 3154468903) (lf 3154468903)) (lf 99135754527527676485877828) (lf 123710025212121)) (node (node (lf 50031738740763) (lf 3326223) (lf 50031738740763) (lf 50031738740763)) (node (lf 104465886920854) (lf 17046683655) (lf 104465886920854) (lf 104465886920854)) (lf 1695823) (lf 136904835899593)) (node (node (lf 87045020344130017658339344) (lf 3522871) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 16980123837) (lf 105565330604086) (lf 16980123837) (lf 16980123837)) (lf 1540282755446259734) (lf 69826572574823))) (node (node (node (lf 368645) (lf 1925339) (lf 368645) (lf 368645)) (node (lf 8560081976655523119240) (lf 3342701) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1597507) (lf 131957099724906) (lf 1597507) (lf 1597507)) (lf 1826911)) (node (node (lf 47830836371475) (lf 141304358969585) (lf 47830836371475) (lf 47830836371475)) (node (lf 1450033) (lf 15301640197) (lf 1450033) (lf 1450033)) (lf 128106595131529) (lf 9445746397716005126304)) (node (node (lf 4093878299) (lf 3473689) (lf 4093878299) (lf 4093878299)) (node (lf 106115288719529) (lf 14630469649) (lf 106115288719529) (lf 106115288719529)) (lf 13893198023) (lf 1630363545496281162)) (node (node (lf 2886000675) (lf 3506497) (lf 2886000675) (lf 2886000675)) (node (lf 34638576148527) (lf 123157785346106) (lf 34638576148527) (lf 34638576148527)) (lf 66526426882073) (lf 132507192090799))) (node (node (node (lf 9961593105864873607174) (lf 16980484317) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129204361715875) (lf 3375481) (lf 129204361715875) (lf 129204361715875)) (lf 13758931139) (lf 69825364418591)) (node (node (lf 7896026205551422750854) (lf 9482770506747171700960) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 132503030833321) (lf 1105937) (lf 132503030833321) (lf 132503030833321)) (lf 120410416455883) (lf 1062977070777794724)) (node (node (lf 14832345237) (lf 3522851) (lf 14832345237) (lf 14832345237)) (node (lf 9150449853405433495704) (lf 17046683665) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 101553901283135817486237712) (lf 62129722662989)) (node (node (lf 15369281699) (lf 3490121) (lf 15369281699) (lf 15369281699)) (node (lf 140200686117023) (lf 136352327729216) (lf 140200686117023) (lf 140200686117023)) (lf 16711950553) (lf 62129722499121)))) (node (node (node (node (lf 73733) (lf 9445818463007429755056) (lf 73733) (lf 73733)) (node (lf 100617059377319) (lf 3178845) (lf 100617059377319) (lf 100617059377319)) (node (lf 96718788228421268288241712) (lf 138552827412566) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 14832853195)) (node (node (lf 1204243) (lf 141304358756543) (lf 1204243) (lf 1204243)) (node (lf 11879686309) (lf 3473791) (lf 11879686309) (lf 11879686309)) (lf 98531217821735768159698950) (lf 9371950412022486253726)) (node (node (lf 119307817394325) (lf 3227913) (lf 119307817394325) (lf 119307817394325)) (node (lf 1396149973103861782) (lf 15301640199) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 7315628109) (lf 62129454227529)) (node (node (lf 12819095703) (lf 3457325) (lf 12819095703) (lf 12819095703)) (node (lf 68723839311901) (lf 109962437656616) (lf 68723839311901) (lf 68723839311901)) (lf 14765719700) (lf 139104127590605))) (node (node (node (lf 1630343) (lf 140754200363224) (lf 1630343) (lf 1630343)) (node (lf 89464347826477860678565896) (lf 3424615) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 141300197728441) (lf 139653010145376) (lf 141300197728441) (lf 141300197728441)) (lf 123709890977949)) (node (node (lf 1220755) (lf 70926889590849) (lf 1220755) (lf 1220755)) (node (lf 7449600047) (lf 12482723845) (lf 7449600047) (lf 7449600047)) (lf 99135754527527676485877768) (lf 123710025179345)) (node (node (lf 87421711769747) (lf 3490067) (lf 87421711769747) (lf 87421711769747)) (node (lf 66524816023607) (lf 11274616849) (lf 66524816023607) (lf 66524816023607)) (lf 7449747535) (lf 136905372803241)) (node (node (lf 123708011454623) (lf 3473723) (lf 123708011454623) (lf 123708011454623)) (node (lf 16980091037) (lf 123157516910646) (lf 16980091037) (lf 16980091037)) (lf 122609976533143) (lf 69826572574767))) (node (node (node (lf 9887797121271134814212) (lf 2072701) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1400875) (lf 3375473) (lf 1400875) (lf 1400875)) (node (lf 1450199766641705027) (lf 136355548954736) (lf 1450199766641705027) (lf 1450199766641705027)) (lf 53332690034719)) (node (node (lf 84023517546408279781031942) (lf 141304358904001) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35737416605737) (lf 15704342533) (lf 35737416605737) (lf 35737416605737)) (lf 8560262138234951729288) (lf 7315726437)) (node (node (lf 4093878293) (lf 3195163) (lf 4093878293) (lf 4093878293)) (node (lf 136901614297257) (lf 15301640209) (lf 136901614297257) (lf 136901614297257)) (lf 16040714439) (lf 1071986469458493610)) (node (node (lf 11476983971) (lf 3178821) (lf 11476983971) (lf 11476983971)) (node (lf 69823216705567) (lf 131953878499386) (lf 69823216705567) (lf 69823216705567)) (lf 66526426767385) (lf 1144046262788374702))) (node (node (node (lf 1302663) (lf 141304224653501) (lf 1302663) (lf 1302663)) (node (lf 1053944579064422562) (lf 3473785) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 125907840344261) (lf 123710025195679)) (node (node (lf 48930482233367) (lf 9482770504547611443392) (lf 48930482233367) (lf 48930482233367)) (node (lf 8855234388183685070992) (lf 11274616839) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 129206509461699) (lf 1612349146718330918)) (node (node (lf 2214846487) (lf 3309861) (lf 2214846487) (lf 2214846487)) (node (lf 33539064422427) (lf 102264782405656) (lf 33539064422427) (lf 33539064422427)) (lf 123709085573321) (lf 110016824868412175078228012)) (node (node (lf 15369347237) (lf 3342667) (lf 15369347237) (lf 15369347237)) (node (lf 140200551833775) (lf 119860189937736) (lf 140200551833775) (lf 140200551833775)) (lf 16711884953) (lf 111225898279995991730552880))))))
set_option maxRecDepth 524288 in
private def p2465292 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b6a001cac3156e080c001826b133126a60fe830a93332ab4553801d1046261456b8c7d009526164118ad703fa0d8c12c426b956e015c02a8aab154a085c56d821500ee24b4481896f134a271452981bb05ce09aa4c0c73515ad09ae02c805700aa208c4108ad707461cec39a8d0707062b1c571877f1386231c2b98801123629aa10bcadb19fa208c5638ad70922331439a89ef15c624743dc879280072b0c5658ab704062ab4553805700aa2aac00e800500062a9415b8363130226a403b892d125e24c44818907121625bc4cc898513d206ec135821710462b5c0fe8d0704aa096417d804b15c612c446387b1093620d4684c6fd198229da683c73b0e6a2b1c57188c70ae61ec441a87ff1a0729ec53e8a6293532adc4d4891d13de340a682c1fd0e7633fa681ccc5158e33f4680c82318fa2b5a67fc4810de533f639d8cf990462b5a4d4cadb135233e456f4cfb94fe20d2665c4910df926a6410884b15d5265e5338a7e93032b0c55b8363056e069c02b80551556000c55282d705ce26944d48903121a24b44c0899712e601dc10b826b037633e448e8a77106a229445e8cca99f31f0c51d86fd090e12446698ac699ef2aac0018aa500ee08644988cf594ea2612118c231040603245008ae7198e333c55d4cf391ce33c61ad884099b70d9c4204a018e322b6a118c2030192280406a8abb0462336a664c91d1371260e5568aa706b60cd41f883ef011508c650080d51576080c07f80fd0192008c00f8cf11402035407f80fd030a0154555800300022a941588231157e04ec4ae895f1206241c664892f130620d403b821914ee24745058cdf083b216c56743fb955a2a9c1fd83f9011508c650080d5046203fc07e8cf30826105c20e883514ee24744dc838299e72aec10180c915860d3c1994a018462080c07f80fd030a032402a8001154a331c55d80df1292252c4a68903120e242c4af8931027604f466d8acb1576080c5558023003e2a9456d820d00ee2804678c23f1322245c53f883510422bac1998ceb069e2b0a500c9a512de332441a8a7714f629fc48e8915122e26e45008a2b13ea33145638cf3082633c2679c05700aa2aac0dd82eb0cb61ee42b586ad0c1e15342438cd299e3105c1c14cef8902138a676c4bd143f24644fb42318406032415b823115b6083c55d8a1f0e32336a668c5fb107d287e55d818501fe03f406480551556008c00f8aa5047e262c4c8891d122e282c50b8a3b14fe333c573883510422bac50f8cd100ee24b4481896f19d62b0c0dd834f11620cb41f98aee99d722cc674c84915dd334624c85af0a961bf250fcabb030a032402c805700aa2aac0018001154a2b2c06f8949129625341998903120e242c1a78a1f12be26644988ac3027a09ac03b81b509d6334431b861299c72b0c0da8ad299bb283c53e8a9c93370d9c47888408d4f224444c88a50d4e20fc2f58ad2930f29d44f44231830a0adc1348381040603fc07e80c900aa0004118899b027a331c55d898715962b6c66e891d1416337c6718cda99cf2b1c24984bc99c72aac5528077125a240c5028cc9106a29fc48b89f51046208456b8aeb19c60cca672c7c11121338e02c8aab004a007c1a78ac3036a0b945698ae30af219243ca88e909822214563830319c3120437a4cdf8cd612642d74cdd85ae069c53b8ccf15ce20d4452841d10422b0c5758cd5869e330a4c3cabb056e080c06480571556000c0008aa50b4e037c4a4894b129a253c4818907121624344cc8931130e09ac03b82190a6e1f0c66a8cdb999e2b9a66cc4870df9335e314861299ab2ab45538cc9106a29dc19b891d152e2244577840107fe022a669c5e30b89334632b865b0b8617845694cc5804a007c6624cc3876e11524cdc231056e080c07f80fd0192015c5558003154a25744af89631206241c486892f1296260c4cd807704d6331c55d8cc31476247453b8ccf15ce332441a4ccf86aa0cca666c8ef107d332e22a83b715d533264d2896f00ae0154555841d0376231c1754cc7841e2b6a662c4bd0a761302661c00300022a9406f821909321f0c37e426980ae01540018001027609a44b18a591335330654c8a3a997f03141b68881061932f646c8605108532ee05f859e9973120c2cc8311076a32de1d9806c996b17942e14cb393f62a144ef4cb18de61bc4298879900d932be3b18758948f2a645234cad846e32ae51d8ca99532262a653c0db01b23232652c31d0dfe328e4d98ca194ce290264fc0d5063d3276107831c993724bc64cc05f1247241c4914c978f6230d264ac7b10dfd240648080069927001c02f8901150a2482648ca9913591e4e51d86fc8f231e4c3c8806c991f0f6c4484c8d84260854645c00700ee2414543892e991324bc03b4c8781d21712642c0bf0b41320e0f7830e98ff03142d04c6d98da2fd45db8c7f06860d1419c8b9d1702208c6418bee98db32145e38c4f067e20d43838c6d0e2e1bbc2408c08990b31fc19c833f06920d2c5cc8b7d10462f04641c1fd190303141874c7f906a1c1c63687110e521bbc2408c0498fb120463dc1fd0de531e65db8c7786922e6263ac0c7018a01b459e8b45067a2d32639cc73182617645fe4c738b9e174c6004c7186720c2a637cc6d188e31443848c5e98db31b46208711188931b6385871d189d31ae60a85cf1865) (ReplayFast.packedGroup 6 0x2aac0008aa5112622442a58077125e241c4af813d0cba2b4c47288e915ce2b8c3f88834865b229446788d115ce2b8c41a82e503771c1c3948ab71a022b1a001c0c901fa03fc00181bb01aa10545618abb034e2ab45538023003e35cc569832d07860fcc1f783f115de022c3318d7f15ce0d6c6c08aeb1156224c54b891d1316360c412884115ae1c1c39c8d609ab335645634d8386b62a9c1f7842f104a2b5c667830b03ee07f41114d8186b6239c4208aad003a0edc667830b08aa076c122829f05fe1cc41004d7f8cc62ab4553801d1162224c54e8915141e208c41085af15ae2bac24383b7069e0c3418580bf018e07fc0fb801b00da35ee23d8d1989ea119a196cabb1a322b0c55d8d79155a0edc1a78d7108960c2c19688eb058a0a7c12082fe9ae72b0c55d81a71ae635ec5738d6586b623cc6b24d7b9af635e26bec26b112535ee0d388ed154e0fbc1db834f08aa0c2c19981db0482088a6b9cabb1a3235cc6bcc82115d535de2d78549111d35d648e8a97112535ce5618abb11da35c61db8d6f869e113a6a5c2fb08a533ae55f83fd15dd10560da8ad30376035455d800301fe03f40648ceb0786105468c83c31a9533ae0da8ad30376035455d800301fe03f46758ae71a9a35aa6b6c355108535ae1aa8d658bee210a6a6c8d915de17dc1aa88451aba2adc6a68ada99d706d45698aad003a208c4108ad715d633ac3248d6515c623a43ca8885077a0efc0368d698906168c6b3c3090de935964cb8d639a662ada6b0c23b156d357e48b89d49abb1c1c46c8aef0e862b6c5638d4509262a7c6adcca10e01356625e849315b5355e65086fe9a972084575864910462b5c556801d1a660cc455b899715c623a43ca8885060a0ef41df85a31a83120c03649978046007c172872b046a265c41a4d1995ce338e1aa8330921b245c4c842959042212457541bb9596069c09680c903760f0c6718ae7121a2b0c68f8aef052a346268fc8db1a3d34fe23b859c9a3f0d9c6a74ce383760f0c064882115d6338c561884915de213c68ccabf07b634d455d4d0f8f4201b2671cacb019206d43f58ad31a5e2bba545c371108127ae45288f1111e1ef4571429586ce0e94225838f0616216414a82c312df077413d490d959603240da8ad30fd633f457747eb830a01540008aa507960f4409d80df12be2a1c4a546ab951a2a2a0ddc1bb15b51a9e479883e83771aac5738acb000603fc07e8185019201540008aa50d4e2aec06f8d4b1292252c4a6894f15de240c483890b121a25bc4af893113d604ec09e81bb156e1fac56981b51aa22b0a3f5c5eb1a9906ee1bc8acb1a962bbc5568aa700aa2aac1af87eb158606ec32e8ce30a6e260c10f808b07e234d2671caab000a2a9403b87cd11322a7448a8a3f0dfe1c14383849b10821c4c69f47eb881e06d46a08ad28d4f008c00f831d135a24744c586a7156e338c11d46a7863a26cc48b8a41135a247451a89ef004a008c00f8d1f0dfe343c56183710d4e1d0c39c873f158e2b5c57184c10fd61b92687c1b51a1e2b4c39c8d1915ad35562f288449aa70ad411a4d5186b62a9c6678d3505a2088c0ed830b085e353e2f288429a9b008c00f8355108a210c3838d45047632a66548a969a9733f456981b51a932b0c6a3c35b07e60cc26a2c8a511de22446a1c7b715c535062f5835f199e0cc410f84090d0a170a69fc8f115c5338e38387150e362b8c56385ef107e23bc4788ce29a1b1c1c38a871b15c62b1c46b85ef107d33f62f58d0c8d57000c07f80fd030a03240008aa519fa2aec06f894f121a27ac3558ada9a7b22c469dc65d112534e60da88b315a6224c2f08d378cae170a69ac34f066134be2f08d0d8d06170a355cacb004a008c00f8005154a34cc55b8d2f0e32247411d8823147626444c98ad70dfe1c0448b8919090e152453f89f719a6126c41a8d0d09821aac5694d33955a0074411882115ae2bac1a881fd06160ef41df806d09061e7c37a4cfd99fa2adc6978d31923a26b418e4997932e2642697c023003e262c696ca01047534ae34785c89a5322cc5774cfd863a26b448e8a7719fa2b6a693c2fb08a933f667e87070e221c2c38b8ae315ae2b1c4108aeb1a4b12040fe87950ded33f641a882310422b5c57581fd19d62b0c1db823186c60c2a001c0c90462000c06a8cfc9a4703246894cfd95762adc1018d128007000c5658231156e33f45738d1f15b534861b882fb04b5347e3838d0f15860dc4420884511e217bc5718713158d33f655b8adb0e0e080c07c870b0e2e2b5c5638cfd13322b0a68ec3b900d9000e1188ab7040603240018abb1a270d441994003959608c455b80ff01fa0614064831b00062b9c689873915ae347468c8ad29a3b06d45618371104a2bac2f28d1b91ce210a68cc5eb104a2bac1b58d1791ca210a68ac4870b89344e6878ac306e22b6c353c025003e211442085eb0bde236c4788ad3158e2bbc57185730f6e13043538d11842e27ba687c1b515a617ac683c36b1089000e56580f9000606d4569882315ae341c686caa710422bac2f086490b86171434084a91a1711ec2ce4d079596208c56b8cfd836a2b4c662c5e910422bac63ec4810c921672529c8af0f6e20d4448826b94ee085e54c8a9680072b0c55b820300aa0004001813b12be241c497899915562a9410b8077042a)) (q (ReplayFast.packedGroup 6 0x36a447988e711b623c45698aeb15de2b8c32e862d0d5e289c48e8a97112a1ef43df80769b5322945618347156e338c6e58aef113e32d26c9c021003e04444aa891513a628ac6678ce305a2364c6d3c5e51ad9364e4528d9307e623cc4738aef15a62bac32e8d998c5a1aba6c9c8a506f22b0c210839715d6233c2048d61834632d220ecae700aa06140008aa504d20c5406f894b120e257c09e860b02762b2c06485cb083a0d6c421835b11e6236c67e8ac719a632d42ae869b07e20cc220ec5cb15ce2b2c6b68981083a2bba4c0cd9919c5107644385cb06f2333c67182d108120c5e0d185c284d32b2c0018185157609a45618981062e0c6c20e8d6115ce364c6cdc29515dd364e1ed8abf1042213c575453f8a7e223a6b0cac3004a008c010801f1ac204444ab8917132227d466d870713d608ec5638ab709820dc439f884315c617ac2b98ad29ac32b0c2e5899893d7008c00f87070e8635824ccc3671085107620e8ae710422bac46a884f15de0f6c55f441d914a01545558001154a23cc47388db11e22b4c5758aef15c60f841ed8abf0276257c483892f00ee199c2b589eb152e247451386b10c5a10724c0c003030a03e40648021003e36dc6c983191b4e04444a8895712b2247448b8919152e27d4540898115de366c14a8ae6930b2ab4553801d106a261438389990091366e012801f1b5a2b1c66d87071b3612f456984870d0617ac2e34d9b804a007c3838da9098215cc571498184062ab4553801d1b362b9c56d820f156e375c0258985115e208c57189811331375e6eb8ddc930b20d43838a01130a2ada6ebc8b11bad377e33d85c29bbb33145694d9b8bca366a6edc487097936b62f78dac9b4f369c6e6cd9d15cd33164118cc515ad369e2e58d9b90860dc46cd4d939b6e000c6c98d3106720d146a78ae6946f2a3451b4d939b6e03242e581051b9a2b9c6d38d9315dd369e2e58dcd15ce20b46d34dd98f3a01b26e6c023003e210c41f83710e0e2adc11d831d1b8f32444c54db780060614010801f114a371c18c8db70222254448e8a971b9a2b4c6ec8dd780aa2aac0008aa511262244333865d057a361a6e6c8ed11e6375a6dbccfd158e172c6db8da195b6083c55b8da106e221126e3c0030192371c6e68dd995de235446d8dd795d637564108ae69ba704446e8ca811b9f28c44ac4dcd914a34c41a08345156e2b9c6e5c025003e179465a8d070b8a195c3838743090e37264498ac719da2a82698c021003e044469889509b8f03240828dc715de236c6c98ae69b8f172c4528da69b6f2b9c2ee8ad311da35e26d3cdb70b8533f62ed85df15a623cc573426995762b2c00180c919fa09a46d387eb078a363e6c78aee9b13364c57388a51b12235c46c8aeb15c62b4c2ed856b158e334c65a84870cae1a3456d8acf0f7218b435887051b6333045134da795762b2c6d8833d1b4e2bbc6e2cd9315ce172c011801f1a5e20fc56987070bb62b1c39e874315c62adc4668d5f84760b944c88d5f0849369e2078dc51b4e2b9a6e2c5cb067a37026e1c73d107d350e6da8891107e2b6c39e8d429b832a9c65a883f0cae17142ae8db5112636fe45688b711722bac5718ad30e7a19246dec4a908c216726d8cabb159636c4577833d114a36746dc8ae69b771f043824db1867a36745738dbb15d622946c88db09b7722946c48aef1b7332d46dbc657112636d654e891513620c726d9c47d0b3936c618e84211b5f26b454c89ce84d32b2c67e8abb00060614064831b04d136362e58d8c9b5b368441f4d8d907e368456385db1b19369e6d38d789b4b245453d4da385ca365a6ccc5cb113e170a134c5cb067a36646d28aef1b4609a45754dab94f629f44e94269915a09a42e189cf0cae35d26d1c5cb081e369c6d14da98e7e366e6cd8ada9b4f172c07c8aad0bba177c5698ac70c9216742cf8cd30b86130c34286db02de07226d2c5cb1b26368e6638ae69b432b6c3a18d9b841e2ada6ccc5cb067a22946cd8aef1b3a2b9c6cc8aeb04d2273c48e8a971126195c65a426980aa2aac0008aa5084210941cb82b1157e04ec134895f120e216c42c892f0b862b3c56f80770cae1f1c27588931536367e4898a490eb936662e588e51b3136762e585dd0bbe2b4c5638d9d1af11be637c8ada9b3b19242ce848119f1366e2e58d9315ce23646cccad30bb62b1c56d820f1b2f2adc6cac7431a0d364e2ee8d8d9a5e2b4a6c4c8d3119e2b4c2ee8ae699fb2aec19e80030042007c67e81109ae7224c2a5889099fb254448e89ad019235cc6c68aeb1b12255448a89d31b22364c45f88c519fa2b9a6c9c421078a363a6c8c3971b1f215455f4d8d90923626577899787a20c7220ac2b5082906ee45288cf11a22b9c5718835132e06ea6b9c18501920c6c6b98aeb1b1222fc45688c515ce2bbc67eccfd15a5362e2f585c29b13255448a89d312a2247454b8055155600045528421084a0e5c1588abf0276257c483885510b224bc5778adf00ee1f1c4484d7392b224645408955122a274c4a8891d152e01545558001154a35cc4248aef0fe22b9c66385eb15a622e4212889311220ac42a5865d1b0f01dc09e892f1b0b2a1c4af4cc79086331c1b58ab68fe322cc2128891106a0b5c3d787070fe2208c5718ad70f2a205a6b9c8a5084a0ac420a8d01865a2bba20ac8a500aa) (ReplayFast.packedGroup 6 0x254220ac657114a008400f8893152e24744a88111036a2b4c47286bb15d616742408d58800703fc20a8002931f1e5c036498393022a0a001c0031b99260611d810592362652001cacb020a172c0648003158626044cc47058f6e1c124c0c5cb114a236c4788cfd15de2b8c563890b99a6129465a8adb090e195c3db888f152e2a7448e8915131628fc02b8abb1b421c0c4f58715108a0dc455b405786b6260c422820313d500166d0831c8007001455d800300ad08e653e898e80af172c6b64003800a2aec56581050192375c001898115dd000e66783550b9621143838203114a008c00f8003156e08ec4c5891d152e34dc44940059596001402b83c507a2363a02bc10501fe032402b8aef1b1a371202bc1050b96032466385cb1b8100160688acb020a03fc2e580c915560014552805706360f441e68aef1b12236446b807715b62b4c57189310bb6242c56389e90936365c011801f1a1a0b9411c826999561c0202bc8a50b96015c57788d911ae2b6c5698ae30bb62b1c6cb8023003e34341078d5e80af2b6c0018ab7114a083c6dc40038b96341c6ca8739158e2b5c2ed8ad311ca2094575400180060614064826901aa2aec20a800115ce015c4e285ab869a0d2c55b8ac3067216aa4e2c01f004204444ab891713220f0c6998ab7138a080c19b49c58046007c696495f89021bba02bc0571586257c4e24cf98f36207a676c797103d271602b8ac30042007c0888957122e26444e28ab7069e008c00f8333040634b24e2c3570b5526163cd8dd892bf0ce41a685ab156d1fc61f98d348b5716ac1db8d788b570c2c0fe8cf880af008400f834b022225444aa8959123a245448c8a9713a62a0402b87f11b35015e4528835104226145758aef11a22b8c699872b156d000613480d5157603246eb826901aa2aec0018415030a03242d5805715de00046a489078672009400f8347156e333c4208adb0e0e1d0c563841d9bba124c02acced148500062d58339155a2a9c45288db119e235c46c8ac315d62b8c5698347156e333c6718203043e10041fe8adb01162afc29b83970002247451d8ddd1a0e01542fd8da280ab1c243898ad7158e07f44d4830f02ea0f0415082a904ba135437b400180aa2aac0008aa5139e289c21182dd00ee24bc483895f027a19646cc405781920614001826901aa2aec20a85ab0672015c4e28ac31b22247451d8a970839379642087070e861cfc56d8ac715c6378e2498ce78f6e1bf220ec1850192333c6718d6d07de21043838ddd15b62adc1018aa70046007c673822313ee076c48c830b13260edc11c8aeb083a22ac6f0c5f715a5377638382030e862b6c6d1cac71b3b124c3804d91867235764f78d6d10821c1c6a2cadb19cf009400f85fb19cd271619c8025003e0d1c55b884115b61c1c3a1873f158e2b8c24988b70f6e12f44aecd111121015e2d58339114a015c56188f311ce23c45698aeb15c6198c4498a97123a289c3598573158e17ec42287371ab1015e45285ab068e2adc6678ce315b6015c4498d450cc62b4a02bcadb0406103c4528339152e2a7448e8915139e289c51f805712ba108c4e28aeb11ca238c5698ae30cc61edc35987f90dfd271656d8203138a35746c3c5f71a0d271642f8a9d122a283c4438ad311fa198c39f8d070bf6358c563495d87220e5c1858aeb03fa238c56b8ae307f71edc38486fe80af2a7448a8a0f152e247451389cf114a016402a8aab00022a9455f813b07f625744af85371206241c4e28a05125e01dc02b842305ba2b8c4778ad30cc61acc2bb8d63892616ba02bc33900ae01541c883a1061607f46acc82515ad16ae010801f022225444aa8957123a245448b8a9713a626444fa85ab1a01354e1f483309a03009400f8ccf06aa080c420870713d635624c2c41d084916ae45285ab158623cc46d8ad315de1fae33188928b5722942108425083a2bbc4678d9115d5107602a8aab00022a9444988910cea19b415a8d86882b035455d80c90b96175c2e885d50b5604145738ad3158e35b46eb88a511e623bc46c8ac315c62bbc4498a97123a273c6d1842484d3000c0c280c900aa00045528acb04d20c5406f8949129625344818907121628144af8931027604f420e8d9d082a26141e180c91a6a2b0c14a87eb15dd261668080f90042007c088895112aa255c4ac891d122a245c48c8a9713a626444fa8a811ac62b0c69a83f315de261445888af1aa5358e3f88aef10922bac45f83970841354e5698aad154e01645558025003e34d41f783f1011614dc34085790b92121c25284b9158d26165558023003e2a944488893130a34cc3388203156e354c03b47f18fe235e220acd9d083a01540c28001154a09a418a80df1296241c4af813d0276000c06488a5082a0f0c6b183390661358e1e180030192008400f811112b224645408331106a0d445008ab6882b1054680c34d1ac51056010801f022225444aa8959123a245448c8a9713a62a0420a8ac31b36229444988210cba2bac4768ad2882b22942108425072e2bac68088a5082a22426cecd9d083b09a40648ae7083a375e1e18ce29b53223c6c9c217144d10765738055030a00045528269062a037c4a5890712be04f409d894d121624c45658003019210746c983391b52353a6e5c2d1011536de48a8a2a9b53364c5558aa5114a))) (q (q (ReplayFast.packedGroup 6 0xf142104cfd85f6113267bc21d066527d653389f499d70f6c3f54ce995be1dac56b4cc787a22242662c36d1081015602a86fc997f17fc4214cab84060cca555c91d141616ba552c5ff1089244e4898ae6944b247451d87009403198c4acc3d11125244e0008ab312b2244c4c849f78cc61fac4e4ccdd0b5d26e653e8a0e93230db4421495d995608ea4acc001156617fc0008ab313220004559836d01922ab4553801d018a049c4ae804d0e722b5c4ac859e93230db4422495d86da2114062873709ae2b5c2d28959904a32fc5754913800217fc55945ab9532282a2bdcdb70d590f96152830e800b0b9411f4001800a2b9c2d58000837701dc1f2893314b22722001c1fd0e6a1bc2000c1bb01aa2aec0028ae7000603240008ac30af61fc4577457b95862ab4553801d1046208456b8aeb1a6a0d3c1db83c307de0fc4199830d0616022c06380bf03b607fc6bf801b00da2b4c23c879f0ca213d42bd8534800306ec06a8abb01a600145738003000220846998aeb156e366c45980230042007c426884b109e2b3c56f8abf0cda0f2c4498a97153624744898951131629dc4dd8a19022220d41c583850c361c64132841709d633dc11a46f9877e0ef437c429589261bf20ddc00515ce032455381bb15760a545618d35069e0fbc1998823104234cc56b8aeb076e0c2c0fb82228a7f07f439a87830de10a560dd8abb159600145738003000203240118021003e0d2c6998ab714020a5453b8a7f1502247448b891913722a5c4c88959047e08ec0888413082e080c69c838519d60cda14ac835052a34a220ec53d0a7d06ee0028ae700060324556801d03761074561882310422b5c57583b712ba1e843cf806d0ca6031c2cf85a30dda32e24aecaad003a2214328865300da07fc37a859b062124461b18d4a920f0d8c69346f98f3601b220ecacb10422bac6748025003e0f4420e81a7036a34e45698a97198a1784324891d158e171436d89ef0df1107645983450042007c088841d12b620d448d8a828df3121c2b284b8837700145738345000622940dd8ac30df22bac46a88eb15de2b8c56d87b70e2220d45298a770636247451d86fe8df300146ea432d874a0c2a0ddc00515ce0d1456580031baa2bac0dd81b515a60a544748cc515de2b8c56383d10e52294c56d41bb914a001457383450006008400f811112aa256448a891913a62a0441a841d15de06ec196831b0849107600f80210222254448e8a9707a234c437c889087fb289407ec077122224da002c0c9000a035455d83fd0672000c07e841d120e2b0c6c8891d108603e454b8de119c60fcc57783f107de0f0c55686a10fd622ac57583b71b020c340b781ca921715cc359441d883a22946718ccf0786242c56188f311b623c45698aef15c6198c3f58a97123a289c359857313ed242e1688837067203e42078347156e2b6c4ae8ad311ca242c575495d881e0f0c41b88a512162bac47188cf15c62bbc4ae89f78bf62b1a485caad154e00744128ad70bf607f4025830f061609742cc80c705421bdc03687970601107619c8845154e338c66782d1083a2adc1a38ac3085e0c2c0ed8222883b1c1c012801f1b2a2b1c20e8ada882b28ec54c89ee87fb001406a8abb0192000c1fe890b082a2b0c1ad88410e0e007c0118d35199e35741f98203123a2bbc51d8de5156e08ec4c9891913ee351220ac415036a378220ac021003e04444ab8917132227d468043fd95760ff45698ce3199e0f0c1018d4c87fb2aec1fe81b51586239c5758d831a690ff64528021003e04444a8891d152e0ff456188db15de375c3f543fd803e00840888955122a274c4a8891d152e338c45283c308421fac57788cf07fa2bac1cb8abe800b2b2c00180c9000a03f420a85e513d30ce442144158bca10524aec025003e15cc38987b712ba130220ac8a5082a2b0c47988f115a62b8c20a8ac30672009400f8cb50b8a195c42284870e0e27a45638573097a1acc4f5cdb713e527a63a18ab70682354455d4415955a2a9c19e834715762adc6718ccf043e17142e1855d0346022a002cacb0bca001420a8999158510560028acb0006032420a490b9ada2aea20ac021003e32d42e28657108615744f4891712ae04440da8ad31a5e2bbc20a83d1121527a641f87070b8a121c012801f132227d425e8ac71ada27ac6d68aba882b121c41f8aa71b7e20fc3838025003e10546e4490b86aa2aea20ac83f0e8635b456d8ab71576083c6a140059596179456580030192001456188f115c6236c57788f315a622945538025003e32d42e28657090e15744858ac70ae612e44f9891514561ab43148dbc800b229456580030192008400f800515de23644678ad315d606d40888955122a28ac65a86570d1a1abc3168ace800b00141e180c907a2338c55d40578f96223a002c8a51596000c0648415158623cc46d88f115a62bbc57185e5000a2b1c2b98025003e32d42e28657090e12e46ba89ee800b32d466986570aba224c54b8a9d123a24544c589b100ae001455d4415959617944528003004a008400f841515de236446b8ad315c606d4088895512ae245448b89d313ea10941728ab71a0e36543838ac70ae613024cac355108910564528acb000603245538021003e32d42e286570aba10544ca8111036a2b4c35d8dbc938b118425449959aea) (ReplayFast.packedGroup 6 0x232c357891d9b6e20d248aca31145d228603c8af9018a02fc078489f89b62d42346c8d91cf515ee31486570d1a2d5448a8e6911422db47138b710af62d3448e8b451d262cf471686bb113e2d7467185d11cf2032470f8a269c5b24745a28e2716e22454346807d00f235b42fb88530d2d24762bd8e2716e222845b68e690d1a2d5432b86291c5a1aec5ae891d0ba23a567498b3c923b2d3473c8a27123a282c7498e2116793a4e04c809706da17fc73e4e798132025c35686af0ae606d45a88b3d0bf60db473e4e2d8d1a2d542bd8b4d1c4e2dc47348e7916ea195c314882516c238b42e5883f13221cdc59e85d516a138b6749883f1086264439b873906722cf45a88b411c42010c50a81051c593a4e2ff85f7167a2d74748c1b51c423a3e74686ae8af724547138b7111422db4734868d16aa195c31488db1cee2d144cc85cb0bfe17ec2fb8b3d16a22d7471085730af6283a73bc8db013602641f98e3586b6114a713ce791cfd36c619f834b1c6a2d1459e80e1018a389a450ce7916ea245445088d71cf522867348e7916ea24543468b550cae18a44508b4d1cee2d1473f8b711ce6027404d883f108220742e585ff0bf617dc1af87af167a2d445ae8b4116ca06d4249871b0d5e36c437e4e778c521a345aa89151cf239a44508b4d16ea195c73d8b7516ca39dc5a0873f107e172c2ff85fb0bee2cf45a88b5d01aa06d424986af0b6a3a362d58a269cef083c739883f0b9617fc2fd85f7167a2d445ae81b509261c6c3578db10e0122865ba809d0136026473b8b451d1a114c22a88a10722207440d87070ec221bc544891d147620845b8873f0e7a2d945a08b51041e3672746c3671cf53a2e10783209cef2dd404d809907e6114c1ad8e7a9cd339e45ba8e7b114a39e45ba8e77108621042fb8b5d118239a273bce7916ea39dc2fb8b5d118a3a061b38b4c9cf31a3403e80790c86192434b4e77914a20fc4528999169a230c734ce7316d92456346807d00f21a7431c869e8d1b1a345bc8e6916ea245445288ab114e22b45ae8b71169a17dc4cc49159cee24547408d4f16e1245673b8e790d1a39a45ba8b790cae39ec5a285e5107e1c1c48a85c5090e20945b087310e722db45b28b410f6e083c744c88f1363391438149158bca20fc19c8b45019239c4398873916da2d945a087b7041e223c54e891513620c8273bc68d00fa01e473b4e878ff63a1654b8e839532297a740c68d1cd239fe4108b749cfb03140954e798d1a39a45ba8e791cf720845b84e798d1a01f403c85e506aa210c73bc6bb1ceb187434d4e738e6239c64128b609cdf20fc422835b11f939b604c809701d239ae1b081289cd301f403c86430c921a6a733c7b10df9399646385730bb21ab2731c0c91a2938662438e18923324645174e61817e0c4272fc099012e0ce419f834b168a2cf407485e702511a3603080650d061a3442486549a5303a46944e5d818a0dda48bca41122e26cc18e4e5b8be6264272cc09d0136207443e88189caf28fc48a8a9d111d39562f788449ca706d43574e519682393e10786fe9c9b15cc3564e4b916e0f446da89589c932a74723ca7d1361391654e8e4394fa28fa720c099012e03a41ac81289c7f2db471ec7b716c938ee04d809900f601e466a840d08a138e6074812899ab026c04c8cd4923337dc48c8a689c6f284c51889b49c6b026404b8339069604a459e4e3383fa38c64118b609c5f220c2284db79b6e29ea716c7070e622d945b6820f1c570b9411e4e2986b62d32713c099012e01e457c80f301ee0d4c0954e258b5629da711c3551689388606a85b09c3f247450585b09c3b0b943fe4e1b8786338c5a24e198f5e1bf270bc7b3111d280645c8a009c2b0d6c5a24e1386d62102708c1ab0d65383e3838e0516c938360da890a9c17238c6f44e09909e21345a48b591c0f0f2c69d4dc1813a026c03e807b1b81276655184211237246c4ec4e058926380e3e086fc9c03198c4474dff904a2dd26fec573118220026fdc355061537e62b987fa9bef23342b988009beb17bc5a8870d16c937ce1e183db08a20eac5a44df18f821bfa6f7c34f08a937b61a688349bd71ebc37f4de990462dc26f3c0d51bcb0f1418f4de18c5211a42d14ddd841e1c026ecc10f135b26b454c8950920b2a1c4824dd78366326e64d80769bab124c2b987fb14be1e4e54c87929b9b1f046634dc986d609726e2c2030dfd37063f2881a9243248402f4dbf8cae2262481c70b16c9240648189009b7b29dc48e8a0b1b73358c5b24dad8e2e2d926d1c3f308a5368613182670c2a184c099813909da13a46494d9b916e0f2c44a49fb950a27ea6cbc1db06560c3a676c58719d934761dd8d1c9b2314b429486ee9b1f0d5c1974d8d8fce31ba6c4c71518a11eae299806d0c9e1eaa6c1c1410c4d35266a48d83173e1c846014d838e5a1c7c5d34d81813202745aa8b5d0bd61b626bfcc150e12305a6bccd79175a2e7c3898ba89af335e4396871b189d35e660487151809357e38d8b649abb303c3938c4a9a9335246224d5996da22d45bc4d51808604426a6c5e5184135266048727175935166a28c050e4e2ea26a2c70d0e1e2e7a6a1c849109a319c32e8c2c9a73064c0cf84509a67230445a8c651a6321246334d2d876e0c32694c5e70b89349e34086d09a1b03142fc81249a03)) (q (ReplayFast.packedGroup 6 0x1842bd85e5196a170473b8ebd1d7f214c5bc4ebd8bca2dd4443882516c235b41aa88fd1d4b1cc44224e778bca0d6c42188f116da39dc5bc8e6d104a3a945b04ebb94fa27ca75cc63916b926de4ed89b69d6f121c75ac0c90b913ace0fe86f49d6307f41294eaf9cfe3ab632180609d5732845084ea9813a025c57c807d09c2138c23a84ae9d4f027404d87af0f82206c3c28b6880c33a9c03087ee9b833a844ea40619d523a9c3248b5d00c22d845ac8629110e1974427884b10ee2d245b48dc116da35643d9876315ea02345568e1715362a3450c8a491c2b36843ac4df3813602641e18df31c2a114a6f9c09b013237ca754c8731d4d39362e68e4c9d4f0184714cdff16c11f4e0918b3c81eb369441a406181ea15ec04e809900c201943e98b750caa1b6434680f50fa60184032865516ea38a42bd8e7b013a026436c88a511de32d45b685c11d263a966778b51090e01ec03c8af900fa2d9425487b70e26005c00c86fd01e228fc1aa8a7d108a2a7439c889104460f0c1974e518bbe20d2714c57b013a03d404c806100ca1f4c32a86d916ea38a4346c68d16f138a65ac8b550af6027407a809900c201943e986550db22dd433688a510422dc44778e9316da2cf47148b5119df1cdc6774e298baa38ec5b24e278e0e1ca46778b508fa721cc3e9487d9c4a20d23e9c87d16e21f4c07a8b590af618a47138b6d1ca233bc5a887291c513a763d98e871c2d33be04e809719dd389e04e809b1c4d39463838e2996ca027404c86d916ba21245bc87b7118e027404b865d111e2a7454b8a7d153228fc5138e6516a2120466c84da90fb03d45ac857b013a026474b8b6d10962da443e87070e6e1ce45a88b6516821ec474e8b5d0ae63a94421884916da1cdc5a885730e722d045b2870716f2356432e888f153a2a7c53e8a67147e299472887ff168a0b947144ea5914a233c4738b79169a197444782e5153e3a8e3ff8ea194ce299274ec8e50db121f64258b691d2e2db407a8b590af620fc45288cf10fa23945bc8b5d0cba1bbc2408af900fa2d944e285c11c2e3a745aa4e9f8e260a52728c7070e72394274eca9d08d2120453e8b5113e61c4c2e684931cd315cc25b47d380fa1f4c03d88490fc524de7328e8d0b5d1f4e3d780f516b215ec04e80990c521e54734874d0fa62de45b28e9716e23a645ae89370bb22d4474dc73312bd3a6647486d89d2f1e5404e809b11c629ee398881e926f197457a809b012e0234458888f153a2a6c54b8a7d151a2a6451f8a7b1432289c35686af1d2e20d419c86ff0dfa184c30a82030a761174286817d09e227fc4e6893700ee08345a0873504b53a5e38387170dde39e62408b509cd301ec03e88490fc9396624385c09b7b0f2c44840f581ea36f42fb8b709c771edc2498e339392223a717c0d5067a38841e88e0f9c6e0c7a661c09b01320d9c6614dbd882203d26dcc31f194e0c72498c93100ed36b624985b2882320843248b7481eb172c5ac8099012e01840328b5d0caa165c07a84110242179c2fe85ff06722d545a88b710cb236b46de883511960d945a6441196ba172c314841116e217ec2f28b5116aa19644248db911c62de42e5809d01362d9424985af1422284c5338a3114822a847178e5910361e147078b689c5f238c5bc809d0136026403d807d0f5e1f9444788990f0a22e41e1881f169a20f42294db98cb22db46ac85730d5a28ac53e8a0f1b7138b62498cd58b5e2844505ca6714821bf2441c71316c9104620887ef90922de2208cb3d0b2a2d742e586290cba22c420885e316a21fbc53e8a7b141628bc5188aa11105282e04d80991cca1abc5b681b5169a23ac1db8455120e0ce45a0892f8e5e20d2441c8b10cba1fbc53e8a7b111e1ebc4418b6d1c2e212c5b448839cb21c1c41a8823069a2d8439a8b408fdf22c404e809b013218a45158a9d1cca1abc447889316da06d43d783c3169a23ac716441196ba22c432e8829167a172c5aa860909621fbc53e8a2b153a10423f7c09d012e283c53d85af090e1374383883510460d345b0873b1681104645887eb0cba223c15f8af5011a1abc35681ab083a01dc497892d150e2a144fe8a05082229e453b8a8d1532286450586130b5e143422e85771c2e13c2208c8b10d5e06d45a686ad0fd60f0c447809b013238bc5a283b7068a114441a88eb0fde2db207ac0c910922de407a865d0b962bd4046862901f2179c2fe85ff16aa2d445b888b10b6228345058a13151a2a645188a19144e29dc55086151cca1abc35687eb111e2db40a9817d083a1ebc15f8e5900ee1c1c499883514b210444b981b681eb21245bc865d0192172c04e809b013201e457c8629167a33545aa80f50b62282c5098a991462289c5508e2f16e238cc45288b91ab22d341ad845308aa0f0c44188990f5e206a719c09b01321fac35783c3036a2d344738e349c5f026c04c88b10fd61abc1e181b5169a0edc1a7844a99ab2cf45bc85950b9618a42f185e516a22dc466a888110fa38cc7178b4c9c6722c404d809911d62db43948e65145628bc53e8a3114f62a8441a889306720f0c2254e2f9cbe36dc41187070e5e2d8437b81fd168133565bc8b71167a18a466a884f10f638ec18683111c660dda716ce2f103533564588cd5169a06d47048d930d5d389e3ca881a9c3f392418f4db7836a) (q (ReplayFast.packedGroup 6 0x29f449a41d9951a0762053ca8d014d268e5468a1893432a344dd492b953224aa4cfca99142d0b064ed82c0927f276c49f418f93b6063a0b2c9db02c926764ed89c292b7276c4ad454d9462153249eca31127924ce518893292ef28c450e49759462284a149ca670525209e537882692db29b4413496b94e6209a4b4ca71104d1536501854c88bf277422f42c193460b024b3c9a105810a4e4cf829292cb267414941d992ea076249fc97703b1063e4b6818e927b25ac0c7493b92ce063a49cc969031d05964b28164814f24ec0534935927a029a499c93f014d24ae49c80a680ef24d403b4927926601da02fc92b00bd2496492805e921f249c02f4007921e001a484c909000d3c8e4558f22997300b465c4ca78066329a646c035191931d60148c749dc323047704db19cbe36c237cc7950df13b1e2fd8ec69e9f22cc6e64f2586ea3c927a6c73915153b7e1ac8ede85d7024c17542e981260ba20dbc091036d06e604881b8816b008405a41eb804607aa0f4c02303d1037e01980de81bb00cc06e4219806a086224dc0370935127e01b849e893b00dc24e446f804a11ba238c02508e115d604a8574808b007c0224579812a15e22bbc0950aed395639b8e549e8f0d9c1964f1181363d1a77fc3631dfd3b5e04e8ed69cdb17cc73649c5807e2712699c8c71a65164604e8590895f00fc25744ab807e12aa256c03f095912a601f84a8809b00e40264593813a164a2c5c09d0b15163e04e858e8b1b02742c642ff81360bfa17ec09b05f9072604c81c8839f02640e7404980720122025c0390095072e04c81ca81e300ec07840f3807603ca112c03d044903de01d80f68603026c18041cd81320732113c03d044d088e01e8222890b00b424242018056080276ec0991e21386e2918e1a9db73b7476d4f4b8e7221127a4c5d71c413d1e14b83009e8b071c36d4f439d0a22427a0c8170aaa207a79fc3c311213cf66c986b2949b299c5264f3b808e04aa79cc36308993cde53b82171c2d29265468a489e6b11fc37b47898b0e1b5a3c3c7870f1201b2496c92d00ed3cce25f84c108b211c2798c2bf057a0c72797c669112524a602f8a2312513cb633685ae9e5722a42b98e871c013ca616b825c94cb29945338a2c93e729f44f984be924707142284905920a001a173c2e700be248c4d34f2785660ac418e49e1950e2782792c7430c0e211a791ce011e433a143fe4f1f8c521aba78eccdd1c413c6e30388448427084c37f4f198a4e1ea278bc7c1111d3c5625185c09e2725440874f0f890e3c3a788c19102ce072a787c56509b53c3639f88409e171ce44204a0f94fa283c2d84e838ff628ee7418a3a9e131d0c72a4f07953a1edc3848a3e9e0b1d0c4224f0389fe119a780c8f50b12207277fc1fd06593bf63558a60931f11fc37747a58f32263a3d1c7a300d61e924f2ca8513c928fe53e8a3f0dfd3bee3908e1c9df30f6c1c24ef7991e224477ac3cb176d383e03480670f4d358606a8e0f1ddd101e0cf8d60880b101c04284049de719dc4494ef19d0e323a777c0d50baa16ca776ca0b11213bae3818ee9947e29f454e88909dcf043408581b5174a010c6004ee58ca61944036464f8c9a193c03646618cc21acc29d85ae887f10fc217832e9dc7068c2044ee18ae61ec438987650ff53b7e1f880e506613b76429885b17c93b6e618885517a93b665ee839717e53b5e296858a9dab0cec769c3c506393b460f886f09d9f1cfc7094ecd841e329248bc20f122e1bf26e5c03d1b953b2e014802d0b413b262f78dc29ce71cc437b4e298bca167a496ca851259386e2318504948330b42fd8bfe8df32b6437c494f80ee03744998a59129d28be75585ae8fa73ab40308b750c722d745208b6d0fa622944628b4d104a2d843988cda8fa729045b680610c722d745ba8d8116ca18a43e985cb0bfe17ec59e8b511ce6124c5ba885316f2198c71488f1169a06d43578a2b145e29f45188a0f154216d43f589590192386a714c09d0136207c7648e708fa729045b68e290e621f4c5bc8a9791ae20fa3e9ca4116da18a40308d810c722d74714873116ca169c7638b510926173404e809b0132025c3318ec9103e206447887af169a380454e8a970dde29f454c859b141e289c2da86af019206d43e94ec98cc61e0c5b487c113923802763c73d1d513afe1728800948301845b28ebf1b023b1c5ba80610c722d745b28629148133be5b287070e263aa45a8489f813a025c2438493113d2906460882516c233bc7498b51167a17342b984930e26290437e4ec796ca17ec5a887131b02124c030863916ba15cc2ff8b3d0b962dd4460862914821c4c2498ebf0df9290651d8a411532299c51389ef142212fc2d980fb0d693afe3d8885716d13abe2fd8cee947329f451c4d819d5a360273bca9d12ab29f44aa4a0b94162a7a661c8e7198536067578b7100c215ec5ba8ec71cee22946c088ab1d7d3b1e7578b711d8b17945aa4ebd91b6210a73bc0610c722d747578b710af62d542e18e771d26228459e85a11d7e2d1475e83db1d83216c5a44ebd8b8603245ba8ebd1d823b0e47889989d832d145a681b5067a216c5a48397084236bc18f4ebd96ea2db471f8891152e2a644e78ebd06720d9c1b58b4d168206d417284249d7b211418788250dd62d8273bc0610c722dd45aa8eaf16e2) (ReplayFast.packedGroup 6 0x3fc42604f9d806e00c47ce8b0ea0db2f9c4758c08a0d7083c627506988ca155c254506792aa28aa832cca10e053ea63df8fa8a0c70f7c1ee8c88a0c30f2c82e505f8bfa40e282ec39720b706d421050598b9e308282bc719184d41560b9812a95e713c44ff805f15e6001a829c043021d41460c48181021d413e00889dca09b004451150439792410c5c94fd593420e12319c6331fa9412e05085b0a0931cc467850479f4631624b8c971191206dc822c5670d65410e32b86631fba3072820c35b108540fe2f285ff17090086010801f0002043281ec4810ded40ee5a7903989021672052c0a50b6135de33a8d76939319d44e48056a06f1c5c5d450238cce408a81acc3520671f0461b503198721ecc61b502f83be09e269bc9af15360c7c44980c91a6d40b6303901aa0572fec1e28bcca05317cc7cf5027811e024c11f502588d21bd2811c41d0d5939b65a28b3d1cda2d52810cbf50f6e2fc280fcc450f66310a80ecbf30f662fd280dc737107d3ffe1b98ffea0331ff43fd82db1ef9405e06a8b7aa02b065c22850138026003c01e5011841e314a807c043047940363ac85130eb9402e3c786f4a013010c26050078f82314a802c7770ae21fea801c7b3191d40064ce8aa29fff17cc4214ffd8e623fee61a87b718713fe63db8c8e9fef27d44ab4ff58ae6176c3564ff38cae032465a4ff188b2127a74ec7630ae63a727f7c26b1c113fb62b987b30ff53fae3878c509fd3179441f4fe796c62c8c64d4fe58e3231027f1c72f18053f862ed8fdf808606d40874fdd8bce3f6e07485c29fb308341048c8a9faf18ac7eac56d0d5936466c8858a9fa70b9420f4fd181d20cc27e7c23f047a074c10c4fcd93ca277a7e5c2e5150d3f261078df09f8f315c2b98c069f8b1cc47da8573189d3f0e4de8a1b1b420e0a7e0ce8d1c993efe66e888e9f7b246c5514fbb8e621bc27dcc3db19393ede1078bf09f6b1cdc6024fb386e6211a7d8c3db063d3ebe54d888e9f5b212c6034fab88f6119a7d4c2db0ffd3e9e62187c118813e961ef83dd19353e8e3e08c508527079c1c982df04c60a4a7d0c5ff1f3f0d844214c938272324a70ac5ff1c293e762b984be9f37025404886b29f3330cc60a865918492d665ac8013001e00444e64f9785ca2a127cac9b7063938561b988429b0b267c5238e148277361409d42938ede0a4a7c9c36110813e460db890f12e53e3e01b8541093a001c4f64d859b0a32227c4cf891f16308c7c6c66d18253e2e32e866318213e2661f8c210cb230c26a1cd4318753e1e61d862d18593e16348869300253e0e2a9855d09c13e061e28397083d3dfe5ce872117e93df62b8856b19353dee06383b506193de606a85b49eef3ddc5cc834d16f93dde1a2834316f53dd65e2876b17813dce1a68043047d3dc661f862d18613dbe0cb81ca9edb1e940368f6b89061bd27b4c2cf05a607827b3c55d0ab2119a7b2c03f007617127b1cb91171a3b845c14f618aa616427afc5d51c413d760da86b09eb715742574f59986e18b46144f119dea3c427abc3cb07b62eda77ac8931c123bd27aacc5d0ed6312a7a9ce09178e385c5e24f518f621d5a788cbcf12b22ed2588cb1118ae1dac6224e0987b6224a6eec573008612fa680cbb318aa37745e64ce78ac21a6c64bc0850fc52ce6042869c8d3300ac014830e8d2b1a640438694966b020c03f869c966306840794b2d9c6e0c82592cb2516532ca42ec85df17112ca660085dd17052c9661d8b930bb6302a590c47d09b52be623a84da95c32be45704b1d992e30da58cc7210e56311a026c09700992c5658a8b99067a2dea58ac34706762df2588c7650eea310a586cc330bba2e2a584cc330c5a3092582cb8701aa2ef257ccaf91826175c5c44b018b4205dc2ce4afd81da0cc257cc5cf0bba2e1257bca310b9e29ba576c9cd0c5a28c2557c015155d2b8661d8c1d0ba22e4a568c33906da0d545c88bc7036a3402560c70917512abe05f8aa9861e0c341528200954f0f1419d841e8a0314042334a998bf62a3639b8844950f06d41a38426950b0f1419d820f063a36bc20f4a7d8d6229944004a7591723822529c71114a529ce4558e0094e31c24673401b95ca006a537cacd14e529b65628a7094cf2af45374a5995da29b2518cad514cd288e5748a58943b2bc45184a1995c2288a50bcac91439284e55a8a1894072b7450b49fd95b2284a4eecab91405276e56089fc939b2b444ee49c39562276a01ccaaf1399009e0138038805f2aa4017401d803a270a045c2c31e210136013804c8093009c024404b804e012a022c08f00620112009c01301150046008808a801f003c045401b965a006a539cb15003529c6586801a94df2c1400d4a6d966a006a533cb1d00352966598801a94632ce400d4a239652006a50ecb110035286657e801a942f2c9400d4a139642006a501cb01003527f6584801a93bb2c6400d49db95f2006a4e6caf700350206040801a80ff01fc00d403f807e006a01ec03d003500e601c801a805f00bc00d49c3954e006a041c083003500ee01d801a80bf273402f4007939a001a03bca2300ed249e52c8926921f2964487490994ea24224beca7512f9253653a894c928b29d44a2491f94ea247a4b6ca8712d926ee54389fc92f72a1c4bd4943950e250a4a4ca851291117e53e845e926b))))) (q (q (q (ReplayFast.packedGroup 6 0x1e548b44abd837e1b4a55cc7b10ff92ad637c802900562ac61a8830e8df32ac4014800d001600240158ac914462ad45728ad515b20c4455e8ab9230e1be48b44abd801a00240058a03235e2af45648a231d96172c8ba918d229620d453b8c911939452e006800b00122b245118ad515b22ad45729173158a00b401588bf14b22bc63ca86f495ab00340058009159245aa566c53b0af12ad676585cb22ea003400580091592288c8b98ac5119245ec41a8ab515aa2af48d78a7719220c7c014802b061e0c441c88a831236107c1728ab906d2284c06a85e114dd2ad6006800b00122b245119173158a23248d78ecb0b9645d4014802b22f60c3c188883507222a0c48d841f08420b940da8ab515712b260068009001600a4015830f06da284c76585cb22ea45cc5628abd23662bc41e88ac914b2460c566914b0cda21344e64ac9801a002400591b5236e45cc5628abd001a0024005802900560c3c1b68a1306d6277476585cb22ea198c56a860122a22b228dbd173158a22b455e83d1001a0024005802900560c3c1b68a1306220e4476585cb22ea256454e8aa31372246c21081b515aa17ac7108acca36745cc5628abd001a002c00491b3078a21544ed51b3801a002400591b3236b460c53751b3801a00240058a03005200ac187836d14260dac4ee8ecb0b9645d48b98ac5157a46cc56a8601226a2b228d9c00d0012002c5018abd005200ac187836b13ba083c8ba836d142603541918e4713a60c441c89173158a06d421088c52363212452c51af801200340058abd22e62b141e289db07a2215457851ad90922bc28d5c2e5235315cc3ff519d819246728d3c289083d46962f385a0a15f42bc02251a38a8e1bf28d0cdab0841467e33a848f0b5d46760d38122a3371ecc4485199832603da8cbc8931ae60ff28cacdcf13ad464e08689ad06414646478873d108d463e3e3892ca31b1c6456e43e387c6462e068831ea3130b4c1135187805a00ac39a86f6a30b243c4e34cfd91d633f28c1c5e51d9510a618784290621460622d84eea2ff26dc190517d81b616c28bdc71115b945de2498eeea2e70034004800b22e645da8bcc00d00160024410917794b200a401583b7062145d619c8698a2e700a4015882115d20d9c187517187be3cba793cf270ffd45be32c8e4ca2db10940ad841e956b0da455a4e338cea38ca8b5c823144545a64108a58a2cf0f847988890a2cb06c435a51638bd645864798998a2bf287c4eb40e781ce07328aec5f322b70dd4421515985ca08da8abc0870951455636b88370da5454e1728aa6a2a344d456e514f8926399a8a6c12b024e064c0e6514b81aa0c7c4da89751c4145260cb81cca28f0ef444282a7061545164668e4ca28717842cf51418f1e1e34036513f86da44f6062830ca27716cc89cceab0e0144de20a84bea26b083c06a84930e36010c7778a11142a24344ad89b7047a043c2098322a267125c24c8c8aa2630ef41df806ca25f162427044af88c212ba896c3971f2d44ae0fe86f0a2530b9439587fe873f0e7c0d78426879f0c7c88a83cf1259449e45b8d9b1d0a3bea892c197039111be287846ea24707f43c7878d06160c3c0ba806ca2432d74008800f1461447e1aa832ea22f00dc88b511d8bca170288bcc99222d446e51d87fca233066407851178a8e06360c68c88a22b0c7c15d8320a227122c2d9504991e241226a0c59f0b4205e46a04cb79ef632da888c6e90dd614d2887c47d2141443600880130075442e3388056a2131c6c6284d278b02349a883c5c50aba2712882c5df0baa3072881c095011e13045a751018ce2223a87fc469214543f63368c14a1f7161c36d50f98ac21f9287bc2f9103543d63ca8c24a1e7192431c8c2e9c671ef42478e32a1e31c745d350ef91e63852876c10f12b62852875c8f3208143a63a586f0a1cf021c07950e5838e1b52871c4c508c2121233cc6390b3d0ff61fe8678a1c31b5436d85530b19437e7218294a1bb223c70b87b71899436e4798601203543665028574a1af1a143409012a1ab3a843fd50d3812a024c3ff50d187ba1efc4484d0f8f3e343a867c16f0db5432e3c5802b005a1bd22bdd0cb013202742bd86daa19b19242cf50cb8132027436c50c98aca1b6a863cfbd112543162f48c7ca1871c6462750c18bea42fe31c9038a17b0d1c8304ff18bb63fc2845c5730bb63fd431986b30c6a422a400c2e110010af615a82bd047942ee11e823b05120baa85cc347036a109285bc2090dfd42d62318523090942ce4a180b4a0b70f2c82d50b18e6e33fa857c91f124942b648d8a32a15715c428e87faa153078c81250a7891616ba852c4812141428e05885a2a143178c2ce509f8e961bba159c2b30479249e32190388373249c0dc509d8c0e2a3284dc77b0ff5426635589aea12f1cc45f74a0b8f9612445058056a12b12042d0509385c21df43fe4f7d812a3df27f3cadb1fcd42462f988449cd703a42f98e6aa11f267c513508d8796224a845c1ab193542262fd9038a10f155c28250858f061bba841c90520c541ee317907aa10317340aec5731c9a0574359507f8ade1d9c3fd507d841e30d283dc1330c2925ce02184bc836f06dc493c92712e5145e35985170d5d41e62349008a0ef08841975075870a41ce4d089d0a0e3083c628506f8f6e309a7f8c043097e) (ReplayFast.packedGroup 6 0x389c19c8349168207f443a830a9c4f389c5aa84110b96180c41a872916a1389e2f680c5219935f64768b4d069635f45aa85e111262a746d28e27218a39445a84d7d91da2d3420885d71afa0d2c41a87290bea2d42912c1ab0d5d488e146841ea4430cdc12483309d7301846c085cf1d71240e4818b70a43f174c716521d99422a7c539521b91ca37fa90cc7131bf1483e05881109d531c4c8f64e318132025c03c8e309cf30f843df88969c6304ac09480a901ed10462088b649b630f0c44944118b4e48642088db114ee39e471890bf1d522d4285fc5ab1ac53aa62d38ea90e6612045b6889f0f6e1e4a73cc8870b4e027404c807900fa39e26d8c8870b4e027404c807900fa36c473cc5cf0ba62d745a8882316c242fc34f80610da536c620885a72432483c04d8099104620d45b0882106722dd46d88b4d076e11544758b6d0f6e33542498e79113d486604e809700fa1c1c38b921116a110463318b5d0132195c04e84110da5485e2bb86b2a42b21345ac5213818a167a908c4e1095e138a907c8a5116215ec5ae496f87d20d3c033920d02d205bc1c7844b10b20b0c4b7830aa41b0d3c186520b872e2ed2904c2fb102d481e39f920586be2102901c7630ead4806457888ea3ff2ed45f28fc917b947f6551891b083d461e8c38332a3f7230c7c04aa7878a2a9c839d073070547ce187830b02ea47ca8fcc30b23ef0eb41d7806ca3eb0c3c18586f10de605d429891f3855201b28f8c36b06da01228f7c977154147b62ea8e2ca3d717942ce51e98a6605e403641678c4e216c0c88167028d04ee30d8613030e056409d51e78ece13a43ab51e5910a478e2d186ed062147862c485f50da1477e47882f9089947765a28011001e004c53351db8c72450a8ecc8911ae600ac15a8c88a3af47545fc88b318d1475645388bf17f5474e5fc8be31da62f2a012c58911ea1b6a011c02500461b928e8cab3167624a28e7c0bf018e0522509cb3d0022004c0078a12a39b067c07951cba38e0c7418f820f01aa2e328e4c2e5119a2a128e3cc9d182d32de1718c9a8013002465b5131801244c286bc00921ad4436004910c9a1f0024687514180124502891c009224535060048d40a02700248094f6d80123db2040c00901012cd60048b3480ff002403f403b801200ea041c009010500f6004803c9ecb00247b2403f801200fa772c0091dc91e9600487a48c9f0024327478780121e1a3d5c0090f55261600489849a3b002468e4cb1801232c2036c00900d91e460048790a38714c424251c18cda223a8dec5fd02453fbe150830094630b5c12b49c382d6051a0a7c009007a00ec7f783331386235450e88e7144623b4452814f14ce213c4ed83db146145d614c82789463002450e8a31003601fc01d803f0106213442589cd0d36286432e85c91c2e29bc57b8a030e22294c54e89b91c862ad418c8df09fdf270c4768a3111aa28744738a23029e006c19c8365069e284c53385dd1fde451e42789da9fdf0f6c8ba49c38012053c00d83b701023fbc4e1833906ce0d8c1b2834f14460bfc5098a6705462214424884f143a276c1ed8649140628c42ee8a5293873fbc1db91470012270c185829f1dc9451e0048fef029e0edc040914705fe0c2c1258a8b03fa46dc5114fef801200f401d91bd066600247f7807f010246fa8dec0091fde01fc040834f237d46ce1db843323853fbe0a7801b076e1134228833906ce0d8c1b2834f144627745098a670e5646f442681c523662734518884f109217744ed8a1d106a19747f751bd80120edc03f89c3039646f43248884829f00241db807f010223ac8e0814f06ca0d3c8e380670f3a22148df84510c92072a8e3c00923820d3c1b1814f11d60edc03f80811386471c44289850f2a21244278201081a0c440b78450a38f00244e18ee4a37f2124427840c888f05cc0e5414fa3820d9c511884d11d60edc17c8447109e002403f89c3029e471c4c291bf018e05ea8e3c009138647228e0c009138623ac1db807f007a00ec04091c105f60be48e391c99dca22128e3c795238b080418551c191d60edc42791c10899470e0b7830ca3832124199840c9d630d8c758418d8a7a06328dfc0091386194c8decd0f236d46ee186831106d608028dcc5731de146de41189fca36b198c35651b3915e22ec8d88a1ca35f035408551ad8e7a4636300883ea30f2ba419851838c0246428b5c73f108d45460cc80f295b319b470b46f98cb216ba34cc0c9066d00a6069802883cf04dc1e4818e805319bc2d8400d85be079c11b400b80864542004c009001a002c34c802915b21be41aa916aa2f703bc19b51798cea015a8baca53140545ce0c984529957032465551698cda16c28a8c48d09792bc62fb88d910852b963368892956b19642d8402d91b62102015c1810306224a014c00d001600240148a2322d2003400580090052288c55a802d005645445788ae4a2a322bc8d6514b83921b62865c223010a03ca765ceab0b652ba6168822295bb44dc7334ad5892644ea55acab500522ba2564c2d3044500a637c802900560d541874ab5956a2b72562c6ab13a12ad6016802b156a1d8437a4ab5801a002c0048ab513ba46348ba8ad514fe3a848bc8ac51592006c17287fd0f622864865916895ab00b401488350b961682564c00d00160024016802b0dea)) (q (ReplayFast.packedGroup 6 0x199c3de9200a22f01845ae88c721ff212c4248b7900c22d7403d807900fa2da47f6ce170cba4852760c73113353a963968fec9d030e5c8a9451b90422dc428d8dc98c7a2d8439c809b012e372273dc0c51c7b0da41874dc983fa3722711c1fd0461146e5a0851b16ca18f45b087190e362dc43e9ceaf16a1146e73d8b410a361f4c5b249f38162373c08847d38bca2d540308b5d0c7a2d847578b511d262cf42ed804309261f4c5b6857313e638f23e9c63d16c23abc5a885e516aa124c7498b3d013a026c39887d3169a23c48248841103a2d1419c87af041e0354381889fa2fe29123e9c63d16c21cc47578b5109263a4c59e80430fa601845ae809d013606d41a3889f16f2235c420881d0f5e1bf45218dcf2472388a44fc06116ba0d1c0da84930bb6010c3318aab12a227bc08890ff0979146e31e8b611682146c5b2889f1d4a2db244fc06116ba18f45b08eaf16a23a4c59e85db00861f4c2b98e3d1d76402425f8469113e47ac5aa4e3d80c22d742b988c114c61fec0308b5d1dc21edc5b4885116f1146e5a08e93167a18f45b08eaf16a20ce471e873116da3a040308b5d0ae623042ed8043011a2ab428d4e3d867201845ae863d16c23abc5a88b411d262cf42ed8043011a2ab47608b6d118215cc71e8b4d0a3706d41728ebf14c629a453582391d76245448d823d047e402425f86b50d66109c212839f05760a3c28d91169c7b38f483cc8db107d38f65a08e931d822db45bc8e3d00c22d7431e8b611d5e2d442b988c11d262cf42ed87d30ff63cac5318b551d7641e48f54ec18c7a2d8404e809b00f601f454b8ec1169a23c440f881d0f061f92760cb7900c22d744558339168218f45b08eaf16a22cf4021807b00f201f40da8355168a48e44a88955042e274c63a90611d822d6291cc06116ba18f45b08eaf16a2176c3e98111021e02c406a8e2916a93ece4788fb2a45f236c70a51858c0e1d1a863c5cf15690e868c283a09e7703142d14eb98b963ae49094dff843a0cba3f7c3690bfa031479d463d9bfe18f43f74947921e251c05a4de990922dd2661c3f31b1d18f66f4863d169a20946618b74a08b0c846e3823a9c63018403c807d0b82215c34d463d9bd218f45b28e311bfd1b8e3938043068e06d417285730d6628ac51682391d763a8411f90090dc637da7a1c0f3230d3b1e1468291084d37d628f85190d69240e33390448c7b3d0c481863d1e8637d45b287090e1a2db47638b509beb240c38383551bea21127a1cf43079648bc5a44f4390462dc45b2863d1e862a7472186ff0406431c917c84f1bfd431e207888700f601e4204911e9e8701845ae88b91121382e0ed82008c7b2d1431e8b411c1639c45b24ea78ef22482738c33b0e1e083c37f8a451cdb26dc4cb4a0f941e2a72718c7b716da238c7534e0b96ca37fc3db8b6d1c163a9a713c7b31e863bea51fc20f147d31d645c865d12b118f66f4863d16da1cfc04d809700f60dac450c25d04b607bc113463d9bd21b745a2806116ba15ec5a885730c7a2d542e688a1167a17fc1ba8e309143198c1e888b90d1b06d46ba8a270d6518f63e9806523d61794714848508c222842e2457b8bf6365204cc6630ba2327c71b8f7880c318f45ba806116a248fc5b88eaf1ce1018631e8b751cf618f45ba923b0d1a2d241cb857b2472018404e80990bee236447786d316f22db432b83cb24822d548f58e2908d2389c5a28e09153a2a8c7238ebb123631d47c08e95063e108406480ff01f6171424384bd0ff212e263ac40f00c6019463a4e27a4821a345a4923b0af623645bc83cb0132018404e85f70da6195c4778b6d0c7a2dd41cb9239062a389c7368b41245e0b94863841ea4831a345a4923b0af623645bc83cb0132018404e85f70da6195c4778b6d0c7a2dd41cb923911262a8c48d92411c4e2d04172841f245e3a52713c57b0bee0d7c7a58e26a4831a345a4923b0af623645bc83cb0132018404e85f70da6195c91c8893153a391c03e80790b4e1a7c33c8b45081e018c0328e9318ea489c59e4cefa1be2a72346c57b0c7a2dd4677868c9c7f17e473e4cef8132018404e923f16e217dc36986570af623bc5b68e3f247249045aa888f153a2d9467790dea4830264030809d247e2dc42fb86d30cae38fc91d84b12472223c54f8ea12482018471491eb0bee01f445089c50b8949062bd88ef16da17dc91c863d16ea21645b4876506aa211438387fd05ca2d0439c8e269c7f38fc2bd88ef16e248fe31e8e7ea47b19b46b14e3f8af618f45ba8e3f0d1948ee2bd863d16ea2d344798e7a8af718f42bd8b74a47318f45ba88a50af715ec2fb8e7a80c318e403052378e562d0265bc2dd196d48d634186d2a4672aac4f752318192338a917c09b012e0ce41a38b41104a2d840fe873904b948b606986770b6135de2d582171aed48a60fb8310a4370f540c74e27a4362d826bec72d000b010c1a3800491a7078c11d439d873a107a29ec53d0a961fea31ec09d013218f471388a511ca23a44698b711afa195c36992290bc22d52915c7b31b7948a671388e516e2229446988e91afa2de403d807900fa19b490a522787a2327a713c8490c7a027404c86d70af601e403e884d0bc21a7a6bec8ed169a2de46be83cb109e2d2231ec63d00c135f65bc882316c223b45a68b6d1afa2cf44498a9d1b4a) (ReplayFast.packedGroup 6 0x18c5b88707011a01845ae863d16c201e45a8873316da231c41a8a77042e4904032415d869e04061f9832e80cb2dc431e8b6100f22d445b2806116ba1ccc5b688c716f21edc53a8b55217e29cc5b4884b16e9018e5b8807916a218f45b0806316f212040308b5d14ea2d5433188b1011a18f45b086ef02ba485488b883516da3cdc5b440638c7a2d84031806502021bbc90a911710921ea253ac5a71b0201e45a8863d214a2d823e9c3db0639146e07691868837121c380415d8c7a2d8437786f3242a07f491b8b6c820301e45a8863d09022d82046c07916a218f45b0808d1d5e2dc204ec355151902360308b5d0bba3ae459e407d8c7a2d843e980798c7a2d840308b5d013a026c0808b4d011a48540ae8b7508362dc43988a7b0de2206446b81e30f5e2de428d8079168a37241aa8b41108a172c03e81b5068e010c4b88a9d14e63b124b8c9550472043c655823a80fb106c74a8b7080f304045a6841b16e237245a0833b00f22a744aa806116ba3a4c59e81b5008648e203cc15d16ea106c5b8808d242a29ec46b8b790136027431e8b610e6220643d7806116ba04045a688c500f601e403e8dbd111e2d2432e885b16b1146e20d8b711b92357c5a0441b9cfe05760308b5d02022d3431e8b61011a3a5c5b888cb242a01ec03c807d109221344278b7916b22d2432e908d153a36940ae87070e5e44ac5a0415d80c22d740808b4d1196176404692150c7a2d8441a834900062d02046c101169a0234258806116ba01e403e8b6d02ba2de420d8b7116ca271438987b70a362dd44268a750d362a747218295223a2d5228dc15d16f2106c5b88b6516da1edc0308b5d02022d34466807b00f201f428d8b6910ae21645ac8b490cba18b46cd8aa1122a3a4c7fa8b3c883705745bc806116ba2db42b98101169a17643948e7f00c22d74466807b00f201f4425884d14ea2da45ac8a9d153e2a843d9865d1b4a3a8448a88350ffe106c359488390ea23f23c9c493096e1e4c4f7415d82ba220c5b64895835a375a441c51b1bd10406046863d16c201845ae806300ca25c457a88950ec2485488b86e716da1ea45b4857311ce3fa45aa8883020122564b8863d16c2027404d88950e6223c440f4895811a2bd45bc897108d218f45b0806116ba01ec03c807d16da35642b98c7116d21ecc28d8b7511ce37cc4268f4d1c2a2d645a08b3d0cba1cb42ed88951a22402228dc7650a3531c60468af5096201f403d8b7916ca2db43db8713138a01845ae85731ab201e442b884b16b22dd432e888f153a2a847218915052a2ab45aa85cb1c6129ee31e8b61013a026c53d4af58c7a2d844b8809d0136236c424885116ea2da428d87610eca29ec5b6497196e239fc424863d16c22dc4046806300ca2de457a86ed242a445c5b68b690f521ca43d983b718e225c257acb7116f201845ae88b10c7a2d842ec882116ea0edc756888511d62db439490ff153a36946ad883516820ce44d44aad8cba18b4356497180c22d742ec8761242a2db42b988c70ff61ef66818834811b01845ae863d16c20234377921516da15cc0318065222e1ea45b4876116ca1c4c4248b6d0f6201845ae807b00f201f45bc8d590ff6297c10b8fec8a3b010c1a3823e82032db40308b5d16f235643d98e87217d023631e8b6100c22d7438387bd16aa17340808b710e621ce45b68b4116ca124c0468b7912e216bc5088ca10a3925c60308b5d00f601e403e865910a62d6228ec08d16f2453c0aec85116d10236249806116ba15cc2e68af5011a2ab445a86630f6e1e4c5138a5f13de057435987ff0ff612fc25b82db05ca0b8428e8043045e326438189711942060454f8896a17f198c70b4d5b906a0ce41a4834d169a2cf41db913c82031ef45aa88290e0e12c431e8b6116ca356c5b6874b217e0404660914f16d21bd488bc63d16c21d843c59116820301845ae88c70ae62d5424985cd0136025c53b89ef106a12fc19c82530406320489d8101167942fe6ad882909621d2c31e81fd16c1356e3de8b5516ca124c0308b5d0b9a1c1c31e8b610e6a2d0491d8b45068642fc5bc8d5b106a22f46f44d5b841e356c53f523b8e0e1ef45aa8b6500c22d742e684930c7a2d8439a9215247642fc5bc9241909239fa91fc5cd1ac542fe0308b5d0b9a22c43318835217e29da91dcb4116aa18f45b0807b06720d245a686f503ee088c0308b5d065e0ccc1e183f301922de445890a38cc637ae2da8cdd0fd51ef631e8b610f7a2db4398873516e22d0490a8deb06720d341a18b3d168a03a472f86f503b6461a6f5c7bd16da485431e8b610e622d9439a8b410e0e01ec37a81f7044637ac2d38d811e75397e0748353066537ae31e8b61242a1bd40f1806116ba2dc42ec8b3d008637ac1078e5f168937ae90a809d013608ec4c5890d198229fc41a88a51bd6206a72fcb3d00862dc40308b5d0bb2169c6c0923b169a232c0da8e5f1502373c8518110a477010c0308b5d0bb20d3c199832f01920f0c1f98b79116220d453f8a77150224344fa82171b9e08ec4488893021e1bec35284bea42b18f45b087610f2a445a3dec5a71b021ef48f58b708f7b1c1c3de8da500c22d7446385d91cbe2d3441a83390b4e360431e8b610b3a179c59e834d168207f437a830b0ec20edc88bc51b16e9397e72f88348f7b2a7488b8e7e8ccf))) (q (q (ReplayFast.packedGroup 6 0x3b9489890af83f20c4a4e5c1b3036a42ba1f3c07713960f9a6fbc0c5234937266e484248f7b23242ec87bd1bed324e0998c92a58b23241a48fd2a5831a4c96052c382264432960c69100c94afe5d88b9518c2377461e52bd81d217b42e14e938bc63a4a95cc6c125714aee314859ca5731aec2ce4f858026129c7c2517b880245ea95bc1b5187d4ad636d86810b194ace68e8884a56322ec6314947858e206a0b0cc0f172e394454089151b9e172c5bb8aef187e06d453d81110a2e05844a3428f801e004c50e423f851e0b7c11f52af81da1722956c3f100f20d3c1f78d0306654aae5fd88c918c54aa64be8924a54f05c40e44a6f8026003c0088a6e9bd31d946f452a58142037a951c7d916d14a861ca8f7ca53f13d42b1852908cd4a761da81ca9b5717743958dab24dd2b3625e8acd09813c5668180ed04423c5401d529b84b6096414f8300a5330d445bc529780da120c2ce52959046300a949c34d008620d46e8810c93070d34021898310694a4614f82fea51f17e485e859ea51b07dc187528b83fe47cc37a4f859f0a17226d5cdab10694a2616282fea31f1f248c74b4d8f822d32943c0c10619202e408880b05554a161da83b300d94a0e71491eb02ea14c40365281818601b28c2ccc5230a264293fc65d0ba238ba93ec7430bf60d7c422527b86a247ca93cd27917020cfc5be527986960d145db51258db6449436852778bf61cf454b5275853609f2939c36715e135fe60b8367182a35fc3db8825183e239c4258c19108617ec5fe92730bee304a939c763110e1a8445a85730ff6297c10b888f109a3e22937c8cd24dd417682e888e9caf1f0472b8df0a4e31bfc60b526f85ca42e2936c1ef061549ae2fb9160a38f2eec8e38ba0a4d307dc37a427784ee0042933c21d0e950ea640786d4874f0ea41d3806ca4cb13a464d52639a1e3daa64bc087192d49863db8c16a4bf0c2c72e8310a4bb306c3d88c16a4b70fa41975223892619b45ff51a78522488a147c28f234d496619d8207132d47a619c830e9fcb47a47f28ba6a3d31c2c3928ba880c301848f451f180c247c28f9c06123e547e603091f8a3eb01848fa400980c20022898c0612261435e03090d69a1f0184687514180c24502891c061224535060308d409edb01847b6401180c20042007c061001d004e03080129f0b01847c24ee580c23b923d2c0610f49193e030864e8f0f01843c347ab80c21eaa4c2c061130934760308d1c9973018465c4cb180c232c2024c0610091012e030804a80db0184036479180c21e4292bcc2f15ca31a271cc35d1c71495603086450c8201b2929c6591ac549460b8913ca49f0d2c2eb88349b5b174c6d6524d86a645d60629174a49721244268c30a4930a9c188504d80c2004c826524780c2491c3498691001d491e03086930d2200447c28a22a48b018477287a8a48701840fe912b0de614c48f9524198c60f445fa523b99823dca83ed07d177d48e6172823d0472274c53a523787a20c7a776c7b70e263bb2913c6d50db214ac2c6521f9cce328c18f521591de3b228fbc06123ed45d6030913d061e00248b5c2a522a305e41e0514f85520a9c189504f80c2004c827513583fa0c3a899cefd0ff544a689488bb117a30e2894cc3b1182317a88cc8bb117e2fd288bc5c3221b02a407850ff8922159c25f50bf8b3e168c2fa8484a17b0184323864b00d9418644b905d9c8a1bfa82dc8b707a2225a817c0610022003c00989da9b730f1419f8db884f30b3413c5013a3ae31927f6cbcf11662f827ecc061090240e437786f3160214cc153806c9f1f290c4ba85cd0cc6358a7b9c20f0e361c02762c37111e245aa75cc4930baa11bc757ceab0b693ab62ab84650a053a5e00b80f29ab706646ad4e9582de0722749c4a50b812db63a08b6c9d0f364c3f54e818e82207a73fc2ed103539060308817102a0be42c3864f1a3a2212075c0eb00fd38c62c686d09be706fc36a4de99d421ff26ebc2d5065d372e0d081a30661363e10f8d8e9b9306b47be4db78bd617026c0c55d00f1357e3e08e709ab702b40a34d59867a0f1457a4d118e1a1c246044d0380c2003c8864c718dfa1c3c3848bac84ab080c16b825496f3087c19741cf839a073c0b78047024d2dd603080110026003c52c4b71808e09725b6c04704b52da6169806496cb03bc2e1406580c201925aec5d516b92d8619e922694f7177453d47df916a42fa3eec7dd01121f7a5aec33b22692d5601b913296a300d47ec4b4d8e2e487a5a4c7b11d512d1645c90bc968322e482d4b3d918a418257ac8c520b906de04881b694f70d2c6db4a7591863a02536c8c9225118f622e8f8e8be31cbc7b9446f8e26453a0c6c095031910462f090cc83bb116c2374101859640ba04dc1dd22e9025e0569118811b0184008800f0026280a03ec0610022003c0098a6c80f702b48a8407980c2372a032c0112025018e1b0909c80c3018403e8b7100ca2d0403183491699018e03e8b7100c201945a0834d167a0ce431e8b6100c607dc640406380fa2dc4030806516820d0c5a2833900f6088c031810116f1018e03e8b7100f22d440328b4100c62d54030834d167a17f4208406580c20ce403c8b510c7a2d8404d809703fa1cec12e406380fa2dc4030807916a20d0c1a68b45167a17c472040618c7a2d8403c8b511d5e) (ReplayFast.packedGroup 6 0x23c485a8ae92082189c2cc93b2a777170c2e08d0301da129c01f53b590a64d141268409080a0b449c993b5277619ec9df85f72783167c6679213017e03ca9dfc74509a611d42cf80bf01014eee04488fd0d3a4eec3a287470bca4ef61af8842a777131423a8cd301da02029dad34510a610249c982c705aa022420283c31cee1b049a088ef1ad91b0635f86c1103539de32b93a70d3a4ec440d88a511f638a439e873f016227142e280c901d24ed462d8bf918d2314c5d88c3d172a303467283470bb639dc77353b5904a2f645f78c4b174e30cc5c5938ba71642329a2c08726894e4e42983c30112021470d862726d2167c2699393276a17dc3a253b59c36189c9b4859f09a61c1c9ca93b51c524ee698c932926ea4ede9a58a9ca76b134c3a253b39c5217fc41e8333015a03ca9c9c08526d2167c26982c705aa02249c993b30bee4dcc47a85290d9e121400b814702d6241c3a453b3a74e206c99f842f06194e4e04293690b3e0b1c16882d50112214c126840527264ec2803d00718b54e4e04293690b3e17e42f085f709a64e4c00b80f31a261d229c9c08526d2020485f814300d64e3c9c953b1a74e206c41b88faa5ef4bdc5fa88c518714ebe99393ad904a300c5e08c43188230549bb8b8aa7572f644118be0a7530da418653a7899e14a42c551b78cfa46da9d2c00f00354e8e9738a58a36f004c00791b720994e861078c94a73f22c461c539d98c630fc4638c66a73723ac40d53999046319a958d2b118ce22a462f4433886a10ca9b4c0ab26d14e5e6308bf9119a30f2219c4330db54e569848c6918c222d461e5393828e356c0558d1304020c429c8c1670da54e3e034806b0781093642d824ca71331a463088b717f1148e0f982aa849b148c9a28011059a01e412686eb03c14df66068c5b18a6307c6308b9526ee2f2a958c8a725614dde06a8eb8a68b068c0cd93770c4d093642b8853059a0b440428523002a11a43838e1b049a134c9a281e103c64db43a1873d0b3e21349be88a5060e210a9bed3470cae0f0c4498a9d153e28e4750937d18923e9c6228ba726f62c443fe83ef27070b945f7537d8dca20949be536f91fa210a9b6c84d26814d169b78626849b148c70d8853058e0b540428019002a121425480690a52051c313936d27064d14452881b0e8e093442185e50bee1a729a2d3830cae213416382d5010a0f0c38393872712224c54e8e4326964d129c4c0150cf6179471485c503de078c42687070e8e206c062830711e203c49c4882517b231045f78c4318662e9c5c5938d99ca4e2e7de8b44a713303462d8c5317622fe461e8b9519ca176c1a381b5008625c454e5387909a4d1a9c2c82518d14e0e0f78748a7032c449be8c4884eb09d40f0537f91524c129becc5b0ec631829aed35d18a54dee5d38c4118862f0467293799c8a3f229bbc8571c354dd64498891263e1edc990537391ea206a9b6d36d26e3068c0cd8626a6db004403c82cd03c1148e42d88530a46134c23e8087011210349b68408a6df4da42cf536d8b3e4dae9aa80c703e601b29b4c169028d148e043885b0112214c20684090a464d9e375848326a94d962ad881aa6c731cc6058c1d0b9a30ea9a7d33518ce4d3c634535d842e3392291c08710b60224429840d0812006400a83c3090a01a403585230a52051c3138857109a195c345867d0ac209f49ae93630e8e08740f781e0a6c74cfc478881b108610ac9b0c599061936766108c551b3a303a9afcc6918b6395c629535d8e0e4cec99a889325de2a74721882326854d6e51d8ee0a6b320846305357a0fa2e929aad28526a70d3c185535189a613142e0534f917a30fa9a6c4930682358281ad0352697390c9a4c82526854d1e9948c68a06b2a744498899115640d29a2cc0d183e316c7028c52a687310c60a8c411c0a300a9a0d2ef25e32084978533f886a10c440d5335a67a4cd4632533d914e22c461e501386ca44f2290c52120254cee633882118d14ce663393379046312a99ac8ab18754cce4128c46a6630bf447d881aa65f083c72b532d86d649b298ccc0d26323182995c36b06154ca64128c4aa64f2094622532598d2307c3318c3ca647209497ed2fd18294c8661a8663182d4c7e6318c1b0cc630e298ecc5517e230d460b8ba9189a2e343ef931b9f7a49ba98ccc69183e316c61e8c531f1e11ba98bcc1b18c6313c62b930d262b1f0466a531398c6313c72b8c56a6232e24987cf63171d4c36627849318114c2e6218e5718814c269838c63115630e2983c8a9118230fa982cc63115a2fd2981cc1d0cc630ea980c2f50555416661f905918cd4bfe4128c32a5fb198c61952fb983a4be64118c14a5ef230c4608beca5eb2ee45e38bc517863b845df52f3a252318463288c718794bc64118c48a5df311c4128c64a5db3a5436952eb991a0c72974c82116e94b9e41289fca5cb191471452e382563d2c02652e187ae0f6464452df83fa0d8c18952dd949228f296dc1ab0d5e062c08752d9841a1f1437f52d78d0a1a04147c011051d43ee47a90faa5ab14a429786daa5a70fbc22952d1889a11441ac81caa3ab1f543eb8d028a4347545fb88ad18cd11ce23984dd0a42119a943c06d250a4a1a3f0c085010e1f82967c52f25094b3639a9242a59719642e785aea593179c90952c78bce37dc062859f0a5e)) (q (ReplayFast.packedGroup 6 0x4a14036852300fd512e2e280a91ec9512673891dc9c032fec5f48e0117d9511e1e28bf6a88b307c6298d631819510e1e28bcaa883306461b941d0fd550fe198832f00760884681543d9f7a2d02a1dc823284950e67228898a86f2e142e98b82a86b1a2c34785c515fa340c83b8f64a8670f6c5e4543197c60f6c5e5519982562abc8cc8126a85f2f8c6068c5318ca2f2c60f8b9507b60a541a28ca3193d50b626984cf0da150ae5f18c5318b62f2c3e08c8ea853189c3698191278d509e2f08ddea84b2f641e58beea847189c6ad9220a8432f8c1e58bf8a83f1f046de541d97ba0f2c5f9541b86ee0c32a0cc2f31035505e1e28bee849b216c1265415a82622447229414a827504c3db87b3189950564488a9f1d421ffc6278c09052a306aa09cc4f0f82315aa08c3670619503e33e8562a80f4474a0385c4a81b1cc439e8484a81731844648bf8a8131f642b154078d16340aa02c4810e954fb645f8c3d18ca232c5fc48bf917e2fdc4628c3a917f22f445f8beca773067c681503598ce31645d78c5118be40d45e453b5978a1d945e3424d90ae09329c4ca7317a50c9e46d8998849b093430e8326a60b4c149c48c39116e2fb29c4c8b511722fd2982cc3f18c623345fd4f43916622bc5fa463f8c7e01b2193cf4308f60c9a202d30527110ca60bb817906210c9e7a186eb049a14bc31c859b0b2a190c4298327080a0ca43759355277110162cd84810dd614bc3a58ab127fe1012310c08727d90c9e429824d0b363d0c37587070e620c9c194c42908090c9e29793550c72190c9a784810b2a166c1e193b50b824f3492a8643061e0c441938329053607843108821015e29629dac4a9010e15449da540397a603545bf540198b6303460f8c5308de31829ffd28525bd36ae1a58daaa7f74fec9fed11918be230c5fb53fb97f231944648c60a7f30d4c1874f4390ae3d0a9fbc82517b14fd60cf819b015e01fa7a1c24d0c3a3d0a9f9d28506254ed620488fb128f0b544a34f4390a6093432185950b3618e429793b51e861cf49dc836727e34a1418653b9a7de10127a1d3b51e86093429790e30b2a214c2e086430c720f0c383848500324fc49ca93b8a7e31cfc5748ec3081210140cf8ccea77b4ef461e88b917f14ef645688ab17d94ed6126864326813d0e126852f21c619142ca88530b82190c92a859b0c72022404282d5058e4e9c9f88017003211d49a08f43276a1d1c0fc8428a76b23c487b4f43880a07347a1874711fa4ef27a1c73f1036013441c93b51e854fc612686390a5e165442992550c8612149a0873d0e864fc42028999080a0b1c166842f086a0aac0f98aaf01014fc61f793ef91fa35b29f6c08908194fae00993e9801e2dd49f3c01125cd4f961b58746a3932f8c61e8bcb17f2314c63091c917614f8e61e85cf183d4f864739040a7bf239c7ff539b85f24e6a126c85704994efe8fb8310a2372f041a28b8a849b216c1264a0394ce296450e8a190036277450188a9206b4e84730ce4519c9189617288c30f621d9488d424da06a120c23d88530c4a4efc375824d27be103404092851cc14f7e81a84830c4a1bac9aa53dd80120c2a02acc59181631445d78c1d17261f04249804300a94d766038bab189a30649ae8b8ea7b71d441c153d998b62f2c6298fc9176147fe5ed91ff17354ac69588c6918ca22bc63053d797b61edc5ef53d59ab6189a9bfd3690c4d457e61c8c35186e2efc9d08ba48d834a141884625a2be4efc42984090112093416382d105aa101481a86eb08f6120404080bf0b3e189405783290b76038434e804b0d82094c2fb874aa60b4c149bf88c317f54f4660d930d0b6d4ece2498eeca6bb124c4b9515fa77e214c20480891c36093416382d105aa101481a83c30e0e189c42693690b3e11ec24085cb2766020429080ad06660ce4689835322be4f3441a882114ee316c9ae8c68a79b319c62c8c0b183a31446728493257f3914701402180422aca8afc5210b9611a438391db0b924ec4243915f106a29fc4fa8821257e30328afcbf7181630ec5d78c5f1726010c937915f09794f2662e876518c54f0e5f48be717e211bc5fa53bf810e386c9b853b582460ca4095539397e633945f853458112100a81ac85b20694cfe3e08898a36f386c2318082a06b21349a2824d10a64ed499f9035081a4e4c8db93410bee23cc42183710866133c3a351b7a68a40d420680890d3a4d0471493bf081a022434e85e51c521d1c4e283710b8a210c886842f227d40d69a283ef27a240d46b291b6a06b4f4432b934507861c1c9e193c909a64c6481a9328a7934f449a293c326820d6c2cf9041085e4f2423a8743279a2cd29e4c7472782091418553c387de4f249e153d38bc24eea9e8d34526820d6c9e884d30b321d1c85a86272766091418753d1a78e167c70d8463216a020c3a193cd8152461a9e3d3cd0c4d4cfe9da8853268a4cfc9e3840d05aa0b1c9c986c122c24d029e7ce4911314f369b4859ea78f4ed499f8d6526814cfe9da8853268a4cfc206808905aa0b1c9d3881b11e24d029dfc4c508ea334c0548080a67f4ed44299345049a4efc9e3859927921a742b08553267e4d04478881b08560c329e5c7c119de22629e4c3ef0d1617940078b75104241329e3d341278b23c482053c38d16004c0078f64a77f4d149a0873d0e7e) (q (ReplayFast.packedGroup 6 0x439ca098e01153a2a7c5518e471c863a8448d947322be47fc97a94931eae327c7b150e797ca31546318bb317f644b45e6455799c60d541878599018a02fc42b8d6d11fa439ca47855701e5439e42b862320d2386c2e090e6a7ab4f542e1549b904a31029bbcbd117b62f7c5e98b7f176a4ddc5ee545397e20f145e15397a5ee4e5a02ac84d00a93a1e61d9363183a3a1c8da405580aa214ca298639269d514e42980550b2a14bc9b686eb0e0e514c39987350b36495431c949b17c231446338baf0d822fdc1e5949d06220c3c14d949f1792083c76a89b31942215c6f88c58a93f18742e180ed06560784511549d9876302c6339363183a52543f58cdd1ac5526e31c933b10421b046298bb1187a30345fc94210bb20d2441a8a77042e339442b8c5aa8eb121c701545390a60154297936d0dd6514c5f08c6518a2319c62f87b709021d2c2cd863918764ffc5588bf71dee0c3c71e839715460ce45c9891b1681514e42980550a5e4db437584810e96166c31c93ff267620845588c5318c22fe461e8c0d28422f2c2ec833f14a550be3db8dbca8573b54a3a89b29dab083c76a540b93ea33ea88cd11928152af67de8dbc84fb120c8984055909a01520a2d08d2042223a02ac85326da11a43838857028a2af4399873504fa01542ab934f26764abc23480550aae4d3c99d93b1904243269ec8e452855015699d8055266a4324a484055a6764ec45f08c5918162ebc6288bc9183a524424987c107b62294290891700aa0d042e5921317254ec699d88212766314c62d87c1285d4abe5f08c59175e31445e487c11a133f247228c8e84fb214c9b68857028a34243758abd0e6a155c9a784830e0e4d5499d827d17c231645d78c6518a230ec5fb87c11b7a2a745518e43123637c45a282031cbe2e4a13ec70710a6215c9b68abd0e661cd468486eb028a155c241935526764d3c9648b2504fa20d44108bf906922ec213ec4830dd64d5439a8a7f14ee2a0c65082171236524ca0f827d17b6314c5d48bf1168a2e3213ec4830dd64d5438387c11c0637c444784870406195c2e085c9255e166401d945303c209f4167808905864ec2a0fcc3517ae507c5f6549397ba316c61b8bf317562d145c74d0990a64db455e873310ae1bac38384831a124d549a79493279a319aa49d33b2193208461e8c53183e303462d86631699015662c8c51183a302c2498e031486287c02a84b70bf2071c8644d098e0e1bac399848326aa148499d93cd276620845fc8c53183e303462d8b95249e1f046845437a86e44142eb8bfca9172f441e58be6a76717e49094d839126360ca0e535d80ca340c19a4d838f82511a55ec14510ae214c9b68abd0902360c9ae51db8aba12a26c1cd8309061bac118874a8aaf19ec2f093c71c36155c2e04d83a5621c1c47c933b2826360c8ed93b317c231646058c6518be2f2461d85730eca3bc29d9d2c924f22c9441a51dba8264eca6c1d1db018a360aa19c7650ff94ece53f8a771d42085ca158ef71122525c97a4231a50a08c27a9cf5329162f729d3c0b106214d7624092b10e0e4ceca489331904231846298c1f181a50c49d940f581ea2a7281acbe1286640d26c1d1db0cf61784695ce950da92af61269455293502b6056803a844b0884032414590ae214c9b686eb049a1c1c04380851c36523c55e87330e6a12a4695848326ba08940a28d83269e4d8c99d94932921360e33f88f5250a360a0a2c08526da2af439a885310ae021c70d948f0e6612a469586eb26ba1f940a286270cfe4e9c99888fb10360a8492f4145810a08940a2807f03c249d492f502ba0562f929aec4830dd64d540428735010e386ca47824d066e088c00a83310672080c39984690e0e14849ae9363267652749e6cbe1290e4f32a4ec83514fe29dc6508217293a51029aec5210e6a1ccc383867f02ce527c407935d0da9527e33f85210e0e4e449aec5cb0bf24cec02a883514fe27d4650935d293b37c49c4548787962fdaa23cbdb07962fc255ec857010e386ca47885326da1bac12687072562120c240858d293612a49108d2b2676511ca488cb9157a208498c544791f2521c9589319288e4ceca098e00a88f4d8c54e8a9f1b4a3a8463692f517c2511c9e6548f8342523aa4dd40526d9524e4109493187a307ca188a770cc635d2a4cc9f52011525e1e88bcea92b4c0c6335493904220d45d88343179552465f094332799523e0cc8626a90f19fca438626a91b51744474d838c4e360c0a2819100da01fc228829703c1522e70b8bdea71320846294e019c0236f45f1938917ad52260bd806ca90f064436b548587962f5c3318bd2a90701f4817908d051d52061a8830aa8ff120c9424abd8cfe2af2a3ecc35052a3002a3dcc171c422e32a3ccc191c422e3a146c7ff051a1fea684c4931a1151de2498a7f28eb32847b9547397a62eec5f483c5238d51c65dc8d63178551be61b8c95186951b67cd8b5aa8d72f845d78c5118be2fdc8968bc883d34aa40f4546997ea0f145e35383a7062e9aa33d43b266d5196054803aa8c70ddc554546186c60c3aa2fcbd9191e2f02a2ed45b0f6e2f1c7048bdea8b72f6c7048bc283db07b40f0545983f20c2aa2bc825178151569108351065e091410e803d01522ac2a29c1f303c20a6c188545188fa44c2a27cbcf07a22ed2a26c0c7017e) (ReplayFast.packedGroup 6 0x2ecc62e8bfb179a2f949d08ca31da94d2e5d68c4f178e083c9894edda64e3182757c29509263aba73fc47b2695270e22888390895204641294ad1881200e97f8c3c88c72f445cf8c0517723b545f3424d8c3a0472118c8af273d05063ed8e7e823b09349a594b110ae213408e880308c6214c00c885b0c4e005c0b3847b08ea11dc408874706d6270c0a0806d03f208c418788fd26a120462fb93910da5200e39f873108c6214c00c885b002e059c2308707223a11dc4018811268e3b74042948f04460cdc6bf51df8bfe484a76ec7310c4e270e0a393691386019c8dd48038bee0ea208ec85310b6200c9a588572962093408e42ef86ce0c2a08ed1df010a0224230801708f611d423b811d0d3a179471485c50e8e3b7447e928505dd3b76421915b06be03c2177c08506e2363c1778edd01e104768ef808908ea11dc2c6847b010a195c383867b023a23cc9a3874727964ecc94c93ae823b17dc08e86daa76f088c88f51dfa3be4e5432b84610e0e11ec23a93c3268e4c649db9454a7871a3c2f29406a3bf19f433f8012a38b4f0c5f94e77904a300a401c84d298652c49a5824d1006214ca63801908ee204639f8731250a0d9c8ef91c4900709349a58017003252c442b94c310b6532439f87310e0e200c2ff85e51662214c9a38ce31afd200ea58824d2696006423188572986216ca64873f0e62195c3838853268e529c6b6911f19c6200c4088223291e022473b9425104a5082a53d347294e3c42a64c73f0e6223c44cc883d0b322aa2a63d3bd18d230fc4628bfaa987213442b94b10cf6195c42d94c310a61cc4477873d0e0e17dc4cc9347279622b4a62c82517dd4f2e62d8c0d18a6307ca1093ca823b167c421816f133204740e454c38cf6195c42988ef0e6217dc4cc93470e7e1cf439887071b062a747219343104a35b486454af911e1f04a5754c186a20c321d4c3a90da552c642694b0a82f505c5ec4d839b06223a955cf4318ce317c45b8bf69e873d0c95554bfa97a319c5fb88b9187552f6a5e88b311622fb2a5ecc3f11962feaa5dca770b565112a5cc893295e385c92054b797920f445fb4c7998f252d619f8343173952ce2a98561103552c69a5847b268152be5f98959178952b660a8c0318964d0c7c78c32a9573e3c14a4b359eca2cd2512ca2513dd527e17e881aa8ab504c44754198fb6237ca0c544d978a0f445f954419c2e1ecc790543584e207829eacc4f115231529d6cc610f6631a2920d241178d4dee5f883d117854d2e42d8054a16b2f045f783d126f53dbe1d290129abf2fbc3b58bf28c47004411082748aaf305c5d08be91832357c5dd427584ea004202ac84d00a9134ea12937a8133523c07940558c4601542ab8853049a02642694b3981122ce204cc73d281a01ac39f87071ede23c41b388430b3217fc2f2830f1c16447c42b9347216a314c6068bb1179650c460f8b95187a124c04c50b5a16a22ac97f50b5a6962a744128fa728bd3dbe297806b00d242d49c78f6f0b3220f41864f6fa27e167c05f8f6f27aa1a3c34584a90b8a03c41aa94349edf215c3838f6f1ada4d1c6bfd3bd1afd3dbe42b8707114a20e49a3830b1c16447c6bfd4a71c02510478887c12641134e31180550aae214c12684d31afd3b76089844a9aff42d424280690a5e1d1c1b5944d1afe166441b85ff28c2092c2298f6f1dba189a6bfc7470b3e484c42b9455293e4d1c98c93271afe4eb433192fea89b4e3c47e830d26a3166442144d3a6a211f402a87430aae0d9c9428aaf09a6166c92a831303e64e8a269d35108fa4a1402a836709a6188c126859f2426031c036830b05320a7c225944d039552a66298c4918c22ec45fc8bcb281f1edc738535190a6188c9ca80550e86134c47e8d6d27d2155c38388572826529c7008f110cae4d429f4d0e718d1188e02a85f70cf218e4311940d11de01a429486db108604741b391248c4701542fb86790aae18e431190b5090a1d1c29494290cfa19fc9f485f7017e4584040938f2659188e02a85f722c201542fb8679017e031c2ab863924261d0c26784c510a609343838405224a20e49a388570fba504c311940f2852195c33f888f287e529e54e90c91c8647fc41294a397820f6c9bd4557909a155a9f9d30d183547265f28c5518c62ecc5fd8f971799155e02a87370e721cc437588530906155c2ca859b0e0e47241b393f2a39318e49ca88fd1ada2644421833910ae3d8c188861d072244742e191c9090e0324873941329422e6c5ed8bcf176a083c1e88eeaa943504c77b8a9d153e391c7508fb125e93d8e9ca8f6326314f768648c68a6fb021c9b446239c36188c043854f25d9155e24180550dd6155c1b393dc81330d0404c455780aa1cdc39886eb10a609342ab94a110ae528c39b859f2426031c9be949fa7aa1a3c345910d095217129bec7310e6e120c9c89213080a1ce4383937d293d4e462c680870aa64f1a9bec4830b3e031c03680bf24261cc420287370e721bac3839391224a195c41c937d26ee0c2c8738f571dea0e4414d941314062a7c0f08ea104064c4ca528e570eca2ea470e8bf0a94b2fcc5e28c4d1f2e2eaaa50c24d00aa214c37587310e6e155c39c870720d2215c70d80870ab2153c88e94a12947166441e830ea94310142cf9213018e0724369949f91fa4c6442183391ec7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x328467d54bb869252ec41a480b875a202aa98ced5179154be5b194fd169d54b6008801313f954ae2d18aa9061e07cc92a552990a60c92201c08701121f6420188a2aa4f2e9c5f78ed51781549602182e8aa47071436b53c380ce4f0a071c0e3007554866508ea10f761bfc15887fcaa3f2a747238b6093b32764672551d920a0632a8dc2cb03be089aa8cc2a50542094aa8bc58f09b554567ed8e5f1fa21a2c3478078aa27453c92a5507aa120314a73950724a9544661e85dd1729543ea659254a59f37dca8492cf202550be6308bf9285e2f8aa86c16f02e20c32a85c825183d54262fe9212aa0f453c02a480b84e207cc4055015834640521dcc79d07722212890c013224154161b181f904a553fe1e183cb07b62fdca7f8bc8aa072ff43318c00aa03025404886b4a9ff34741ab8cfca9fb02540478b53092612faa7dc369172553e617d836311ea4a1422654cb875a5162022c045098153261b781c708a90c964268324a87f281ca1f4e1180be32645048e10a9231f2c24c86fc9c2332242bb8e10a87f32242bb81ad0d61148e1398522a847328466c54078122024c212504f801e413a9e6c53b0df94ec62c28534a6bb03240855331869e129425192ad15fa50fa981c20d0f9a1bfa910c037006a1c021cec2df073940d647488849b5716242f486d0864b0c949a04d7f8c724782686cba71c9e2f02192c84d064a4cea511c5e10b3918ee064810e864b213442d885729b21c1c511934f2562148439a8d0d064a53e41a78dc50c763deca7887a500da3db429a81f7280d343639a94d90e0e229c686834f29f2371431d8f7b29e21e940368f6d0a6a07dc27d8a589447213442d885729b21c1c6bf8c5118ca31645f087c11446317c3b28dab0e762ebc81a8de917ee0d3c6e290c129ce49545c990a10b464c0ca6580b128aa510472b8a9d045a08bc1018955021a03241994de99b7a0b946f48a9e9b5721346bf8c6510ae31645118c5f0eca216ca6c87070c161d2ca6481fd0dea36ac1a8948115624d6493d8dc5076a018429386271ab64da41f892209b57302c6288c590f822f845978ae729222f246478ef1153a2a6c2b4856f1c8629249ae86ff04261d643ab8487091a080c12f84e509de17240f0846713fe00ec04f80069447216c6bf884d10ae536438387350e662ebc6d59331069e37147bd925529e2168c0368f6d018a07dc8c38a231ab613ec7d586270b7e0262998cc5110ae31643e0885b17c221346328bf7279a36f454e8aa31c86246c9ae86ff090e080c72f8b93168a30ec957c67b237317842e04daba55e31926bfc84d10b6215ca6c87071afe36aca0993b10e760d8c0fe8dc50dea0c3c18587a900c21d840ba8527237216749988a9d153e390c750882118c23034a0087fb0bc215cc61e533190b6215ca6b94550786195ca1151b9a826167499885e110422f8c6308c0d179646e461e53b19b5635fc426885b10ae5364383874b27620d3c6e288212182539c92a8c3d214253949928a77042e51526d5cd7f109a216c42b94d90e0e1cd441093b1200e0d3c6d58dc524aa16742d185cb018a52c2a7cc8f5069e161c4098581250a4ab422654f5a55a0cc26e2c06b251536ae42b885b109a4ec41a78a7f14ee328410b889107864e246e2832e9aff213442d885729b21c1ca7a94131b561cec0fe86f50ec24d646bf8a9d153e390c6d28ea11042314c62d8bf918c230345e58e670ff60cfc2598834a6b349ec9c794809b57213442d94d90e964d6441090c129ce50845fc8bb1187a36ac5ca54f786920d2c5bd54f5a9b21c1c39a94f50dea1e649e187a4a9eb213442d885703fe208492a8c5318b650845fc8bb10b3a33941a485cb01e953ce5ed87c117b953c605f85a2a9df315c61b8fc70ff553b67228e4ea9d72f7c6478bc69aff3bdc6bf54e9949a2a7a5aac0cf16a9539e2fe8c7ea9cb2e542ee94b0a9c707f489186f481c3038401d54cb8b9631fc57045478dd21e348f9453d8a7a151c5318e431c054f0e06394ca9f2b03f45048f948307062c0c142b3841a0aca0c1c183021d3e5625e84bf0a2a15e2686cbb118a64f0c5e59431148a0d0c1078f94864b2f845d78c5918a22f247e4820f07b629144db831d064a0ce41a080c91726071c68654e18ba6034c94954df835e326aa6ec6392765536e1358e50a55f208495754d98dce015286ac57321a94906449888f24821edc9bd54d7a8262242a64c6572562317c6338c591c2e2a7454f8e431d425322a6acca1192952dea5b8c66a9a730342498c1ea9a31f6440d54cf8fb2228aa66c57d103533be677888ea99749542d154c998a2302c62f8c6518b211bc7708c1d0cf630eaa61cc5b1cce3182222c6d1088a1b4a943c365250d4136007904c8c7f0044009800f14de174c50b463b8c7618faa58c83510422ec41a68b94a94f16742d180c50c11510e0ff93be85d724b44d282eaa80f13ec51153cb974a30dc7e48bbea787229c9ec535d98a2380c62c4f4f8ae62ff2269c4d3189539fe7ab902a9aff2f745f28bdb179e3d3c5da424d9dbe4d7208ecba1182e393c5dd405590a652c408e92550b36093473f885b00aa11d43a3836b03f20c3a126d4b1023a18e4321859b0b2a093429787070e621cfca0690e30032447442b885b1d864d1c55483551afd4ebea218be2a73f1dac5f7535198aa) (ReplayFast.packedGroup 6 0x4bae3f3958ea5070184941496f875e25ba7cdc31f01b603649754e119f363842845c8c12115406686990189dfb230c77e4de9918637a2a5cc887297138064438e00a3b3024c8ec4443869e110a4fbc5cd13ed187e013861ea71722ac9c55239867648e2371c8cd0dc5272624c89c8aa2b1c24a9042eb81260baaa70c72f29c1272e00f89caa5271cbc94949838bbe260a3dec7290f794b8e84e92e29d4b22d4752400b8e36002a981c70f26052ab64558aac9c8323d4720550586a6545217ac2f52a094e6e3ce939aa5070aa494155bd8d064af2922c5332489494e2e692529cff0de473f43b991d60ee2a9ac8df2a69363e1f78d8eab770d3c6965437905250da96bc68325ad4606287918080c30aa403055b59932248464495b512012dc61b78b70ab7302440498426ab6f1e2c37855b58f76084610886feab671ee464455b1842a1bfaad7c6631e2d56b61748422ab570db4848535198aa4d4438a8bb290ff21fc79a9130a8f751ec5e155a98a4e1e9aac2cc63189e504cac255a7903e3d042c555a597d222e460955a399463f22ad0cbfb187e2e5c8158bcd176655c457a4f198dde3c64233444383fa5204221825cab3f2f2c76a8bb0ab3b2efc76a8ba4ab3723cc66d559983fa52028fac1f723e93d8e60b8c1b17421c547b155938c0a564a9a6cbf117d22edc5c08be7269a2e72acbc1fd06d647d2acac60506da211aac9c375108d56460a180aeab130d54921557d86da4272ab7cdaf1bcd555e1aa88409bcf0cf46f353e9880a4fa2a8bc6d90da205cca56c19303915286107913aa8532a5448d8d58a7bb0a94036539186ea2112945cbb31f622e62918c71b174d453e61a88cd17e1002642680089f3f181c7cf4e2791ca55f2406c7631c4d0026429914f2a520024a6c958d186a3f147da880d18a64f5462a8bdb189e1c1c42b8c4d28261d947958ef1182e2f0c8f583550c824a2c92a51c7a72250a28a7c0092abd439e1e192309ec7047465191c6940701542ce483d98c21edc6344167988a1edc6254147842e517a004c8532a520024a6c958d27861ce439b956f101a1c1c42b8f6329e2167441e88371b8a01b4501862702ce051c1e08087061616448884a038a4e1bd40fb84fb13b6299c50183db1439059e0b38627028e02140cd82ff08a53d8e383956f2a52002439c880d29b256349ca885727ba1cdc92a81ff1b8a1bd419c836706da1d848738f63282632d488e95850192121caa194a11cce28ecaab44d383fe453c37a400990a654a4269836b0e86203438388570f460154ac694ad0bca47ac421864124aa002447e54ada95a209498c44d390a6134a30fc03f0106545a269d529101a1d1c2fd956f0e0e215c3d180552b1a16742d09395017e134c1b3939527ba1904269928524aa187c18581f32746119c24384a32b12563c37e8ca1153e2094a2fd45f1895134e9a384d3104a52a2ac7d4130f623172ac4d31f269555bea9483552b12536439c93c31b8a495403691eb29e2167441b85ff2ade0f0418581f7230e00ec27d8098aadf0d546e292550b3a17fca7891eb278601b4ac781f70dea149cab7558f86aa461cac580f2ab1354a4406885306aa215c3d180552b1a56242fd927d29ce16742d08d6d155e190447e936b230e562c07993312239562e04283f1276d562642b87a300aa563438387472b12562c98c558d8c7217dc2ce5589ab12562e2f291eb1ada190492a88fd03f24d52ac4c8252959561e5d28bbf225a2fb29d2c0112749550eaa18bdcab0b315c5d68bc726f253aa89bd1370df9560e6678ce304060f0c7308c9483870db430280c103864b8aac0d465155155fe14f82a1062155f63008d6caa5b003ca96557b83c602c418755799c8e472aabbca45068245fe06a917e901b215c40655719b5e3b528ccc0c506da17fc8cc556d9c920c8a95fc6051f3d27de24989f6901b54a4398955f2a5220344788837114a214c39e8707257e2f8c6348c5b181a401c5fc8dbd153a390c7018295090e170460f52bf901a54a447888a510a61cc439e8707257e4ca2ab5c1b502214afeab5882518064afc2498c14aad744742438825257f310c95f956a901b54a4398955f101a214ca94873d0e0e55b45f18c6918b6303461e90072ae24c9460f9575892655ce2e68cd4aae331a42f28cb5223a210c06484870672380c52289b71f6235b45e5556d8e0e54a439e87310e7e214c40688252ad955be7d093550c82189c04c81470336338aab6cc4b18862f6461988ab294635b42f292fd2686391478b556b98865094672480daa5218e42fb86d10b3a203402a556999823402ab3c4a9033e559600b80f0aac730843e08c18aac3301c3e08c0e9f4f3e9c625555f98822094629553397c630345d88bf92a662f2a004c00928b13bf61cb8e1d1dfa21baaaec0d506820c82aadc1ff2015291e5238a5e87eb0fd41fb904caab307fc37a555797b62f7c5ee87b12aab2f7c5cd8e1d179d554e627955197ea2f1c76a8bacaa9f31345f98bc51daa2eaaaa6cc19193e2e3aaa5cc37036a2e3aaa4c1fd15614d160439344aa8f1ec4901554583f25202aa1ced9294955062af855b08ce020aa9fc34f065d54f61b194e2aa7706540cf8128a7e30d8c9f8553987ea0fdc5ba55378e02290c4ba8d62aa6354c462855358fb60fd44515533892650aa67dcf730686)) (q (ReplayFast.packedGroup 6 0x18ec5fb56eb808e46f29b6d0c126d91c963928bacadd331146198b8b174e4e0c5438beea493018492456e78dfa314ab72cc5b18c23d4462956e385ae0aaab70ce432a415b7e2d88c1eadbb208460f8b951e922f2a9d0cb8d16fa4e845bd56db83563df266cccd918a146060ee8cb3230155ae5df8b7d2ad62edab6cc1ff0de15b5e5e88bd92b1e2f4ab6acc132b1e30ca872c5f921c95b4e388871718114b763d8876525ba11baa7dc717052918ee5e495311bce53ec5d744b5890e12d431d41f583ea1bc2b68c70b0e2e300a189c0c5062524de6298c1f181a124c49b56cf86d2490ab66c72918055b2e38f8c46ad9331845d88e1d17f15b1e6308c5b24063122b62cdc122a55b0e5df8ed317d924de6308c3d183e24dc60656c198b2311c3b58c64ad7f1c8c3928b9ead7b06d45c556af98c25abc5fa4f159e2a447a257c4af2c815aee7708baaad7317fcb2f56b7839a05bc0b9859e948f291c3ac56b581761682a89c5ff242603141b695130bfe0db463f805510895ace2498d60ad6353145fc56af97222f1c61c8c1b17be55beab78d58ad474e04b518c52ad5b554c6d78d58ad573a3435956a9aaee2dfab53c5ff22b55a961b594caad473184b0a8c48ac172fd4b058bf2947728ec8d556a1aaee413ab4fcbf117022fa45f38b9d2aee2edab4ecc35118a2fc2a99d53318a55a6e2ff8990ad3317ec3a1883eac172fc45f6960b17d15a5e39b8cd09bbb174438a8ddcad2b236c66d557789263dcc1079576ad27239441f5691aa1a0732b47c8f119e15a364549440ad172fe41e88bca8d8b1afc362883eacf331a4b3c8bcaa03f407c625567997f20f44b3c568997f63f4c5d954e98eae53a4448568797fa300460487df180d581e5dd8bbf0cc6581a818d031187d5a161b68cbcad07154436c5561aac23012b40c8ef0e7e564a8ead1d50f0e1d7ab3fc367232159f6b328b94a79310149e4567b8e2a3872663c40518a631a46308bf917622f2c62d8cc71c8a5482b3cc40518d231246308bf91762203462d567789f614d2b3acbb7116e2f1ab39c583224948c610787b71b6935166a28c0324623102b38cbef115a42d29cfcf75289a0f449cf42a18542207ab37c82517c559b6302915b0e8e20fab35cc1b116e2fa2b34cc09116e2f9ab33d6630dde149c03652dda5ba1d5ab32c8251715598e37982a70ddd331ea098cc696bb307c6298c0d172a2ec45ae8bcaacc307fc188565f86ea3d2aa51d4a317b1587617983ef2c3959766298bb11796083c9af4adf95be2c9c5b38c9aacb72b5c58f8b5f1935596629987a8807700fc01d85c89e1b0dc44788f0cacaf083c5ce565598d2567cb29ce491e215686ad08be4ab3b2f5cace8becab3f2f8cacf8bf8aca31cfc848564f8e7a2652b26c81f102a0b2417e564b986a2e9438d93ca9cc3314c5fc8bb1181a401c62d8bcb0e36393c1e88e60ac9303bc6815647a95e4dec44956458f4a1bbab21c6b30ff21092b20c4e109be14a42c75587aaaa1fec2b995871879554eaa98bde9ce32f3c5cd8bd91ce22ed2b1fc7472b55525e18f8fb1292d5176a2e8ef5289e225a848c375212158f639c836b2bb158aeb158bf2ac770f547be5635ac6a333ab1cc747108958de5e891ab173558d603c8ce2ac67019494d563187a236d2b17c36b1e1558b61af8f0a8c7718ec2e4562b986e552c7e386b2ac53504ca5c8a9d153e390c7508c7117e2588c626562797e2395c5f94b7987f22de2b12ce611c05588e6278ba90ec63beab10cbc1178a1d8c5e3561f8d66364c78b532f97e22e749978bf2ac0f2f145db8bc72c0e2e6267bc0e919ed00f601d803d06655876229844d02e2072a6dacdb51121586e625816714e558661b9909ca65707f4995561198d2401cb08561791ae3b3ab0acbf918b62f2c5d887b12b914f269e48c54ac2731046228c4b174e1c5485a561198a62fe46248c69176239c45e5560f8f2e263ab02c7b12c09583603480670f51582eaf38be6ac13019c0ff8cb0ac0f0b94a2053c997f631a46318c5d179a2ecc9e492eb2c0b1c54a90960394763872b00c36d2bfd565e39c9596abff47dc8fc830d03fe4a02afec6f500aa1bc28d4c713235157ee1e682dd084957e62b98cb70ffd57de6078063179957d624b86fc9bbb124c6ee55f3980e1c6c5d555f18e624212af7c7fd1b82109aaf6c0d7121157ae0d886ae88272a745318a2b08261acaaf4c1ad0d65104e44b84130ffd579e3d8857308de1c4c74155e5806e00cc01a913a9e371cf478d53e7801e004c9f3550baa163052af1d4571795484639e9210abc31ce489555df8e72341a908c8ef0c02162442391f1242157763008a8cabb71cec92155d983fa47d4aebc25d04b20b1411351af836a0cf46f389ad235d5756721811caba72e74a908bb6aba32e2c5e095cf9c4238dc6f355cd9a0601946675533aa66307aae5c203223d57263848efb1476393a6cac6071b293b5e1b88743108d207640e8ed7102d571e1b986072321285e00780130022285aae2c3751e1548163a19204ab4b569461055c3971222e45cb55c18e7a181c54b452d8a5a163aadfcb89118a2e0267cc58519f137a63d98de8a6eb221c9ba4e01a77a380278ac0ef1e291b8e2ed86e28a37005428d49cb8122272a949c5df2525260e3978982ab1f1c3414a55218e2a4e82963c369258d) (ReplayFast.packedGroup 6 0x214c5bb579d8cc619645e6885317795e6e71485a109061952bcccc772f2f176441a5737ae6e3772bcac2e50e2615cc02181b50d6a28ac51682391d763a8471584bf0df646a2bc9c7b70e264872bc8c66d1c755e3ea6c958ca43b487414a578d8bfe1334a898df724265e2e2978654af1317dc33c57879eaa214cbb8578580ce1952bc1c1b5179d5e061328382ade30e54b78577f98d21974617554baa962fca8dbd1b717295df641285b1171603545e0577b80861abc515895512e255eeabd8110aef32fb45df8b891bce2f5a8dbcbf9236e2f2abbbcb4517b14dc604c937119c53b9e5f68ba51dce2e22bbacb8717d62e8c773c3471dcd547e6098c1f0c5a30428ddd51f140146de634932521db547c4ac4f13972a2ec461e8bf9179630bc6068c1f036a5ce402180d521d92cd68db8b3500fe216c9e34b0598622ef45c38beb2eda0cf45824d7591c622143ce89850f36031c2d191bb00321212582c5cb148230c46088b8717d62e8c5828043117235d40da8f12a89f2fb45df95cf17ad482e5db920b179540ae8158e7f289d5dce5e788ad17c53dd67ba8bca9eab3d546345771984a30bc3b58c28aedf161cb26576d977a0f445f5576b970a304c7298be8aed3307c4568be8aecf39fc18e576581120bf2bb1c7830ebd5d861cb886eaebf23bc2f5883e9b171a146c5575d8e7e341abadc6830da15d6688389c5010e4432babcc69107a223abaac7b110a2316a0c8c21f198505c60b8819103995d4e8fb847d1bed5d465df865d17795d3e4e7821713a6391c7888ff3292d5cee2e285c103425cea01ec5e5007a341aba6d73f22195d2e5ef8bd914e22f6aba3c1a122193bde77b944f112100f6963803cae8318a48f5403dae8a00f443991ea807b5d1441c87430e72441cba0803d1dca2204a2c403d8bca5d1446788e70e8620e488380ed01de5d1c2e088e51c52031c01e91312e935164036403d8a6211dc02a884f007a1a6c6ff80891dc55d1e23089c5007e02246ff884f0811441e2f29106ae8b1794ba1c36b1085441e8838cb4ae831794b9d973f810e0684b9ec9c522395cee88680f10b3e005c3288484a3b732d48ed85c4ae7303542e88ab4ad6b17fcb5a4ea78eee3a9a8bbc9b922ed10e673584391fa15cde4f785ab24a55cd62fb9692ae6707fc0365731ab9e2f32b97c6ef106e2212b96c7951d355c262468491191557ae31795ea801b199406c890912620f3410582d9001a45b44925059987e1774b849058aa770d8489f8fa1018a17fc73d8845048a093c197843f2a7604aab95d13f018a2204898972988fa1692a9dd53b2d215c9e70e8e851ded517e80f945ea9bf107c21082d929bd5c960d08696931f01b4687898e96e30dbc0238b7104b55c8e06281268d3b209461246978d2e214c34e42318462317c6998c3aae43317c6288c9518b10bd617a806cae3f17f406285a12a1214bc9f8532b85b20f1c85c523b8aaa158436c4a1d943a17ec873c481160128760638067181e56445cb971d17f6439c9288bcd067a5c7c188932b03ee2ecc021859f0c5242f492a816d187e5c8c2ed81b5160211ec50e80af0192043c4a8895514561abc32b8f890b82121c91d8c54ae3f439c06380671a8149460638355132a0c3c18686eb02f21692873d71d17f656445cb8c0f018e01a42e585f70bca30fc0da97232e3e2f34aa4835517660c349288347008644c48fb8c311f1231a45f2862d0d5e28ac51989551236043c8738af4ae3f5c742fb97232e425c7ab91c0c700ce01a445294c722623b948f25721ab222e5c6a680d52e3a2fec19e85f7187e06d42e58c0f0c1649441b58bb30086043c4a88c911bce3b6a928d3c329b217dc61f8d4d2e3a2fec063830f0dda4942b8fc5f7187e35342f285cb2e3a2fecac88b97018e01a47c497171d2231a4314913123ca20ec186571d86ce3dea928c95f18aa019c9285591ad7201342665251981e124c2e686ef22561bc4234848308f62ecc02681f700da287438d80c7099a2e5c0da8347008612f44f789f90b56256c929810f18620324ac844cd818e0db42ff925102550b266c886ef01120b2426688149b231bbc7a0881f099b13346c84cad8676083c6568e4eae3730846a691eb29b22112b8cc2a700d95c5e35085a718623e243168e90ae2b214c5ea57138cda19745e985e117ad5c4647491e0adcb214c19294d923d546068c096e4ae1f208c5e0539d9046310a118c23127395c36605871318a15c2e9758c54ae134b245cb570797c62f7c4618bcea74b0cf45c941b9904631120bec0132749054e0be815303712866009800f00222862b82cb9d069a2e02562c39714ea2b144374a3b9476393ab81cbf1180a46ac5d44a31840628c42125701ab3a30d2b7fc9c50ddd5bf663096fb8e221bfa5b8cb7103b6089a6e4d16d1b910a6614c827aadf30b8c3b487fcadef1da417087fca82f505c5e056f58e525b363958b9ea1e306d45c147259632317c3928c4496332c648788baead975b2c62f8c450e463022b65d6cd2d96302ab79cbd7177e0f145f656cd8e3a5b328beccb103f601b2332c66522f931de19f8c76abf341fcafc4db9867e20d453f8a7719423244afa8db8ade30e4c64c494f8066253ab77cc350e2e3002b68d6d1180a1c8c62056ed96f6573c5cc4f7f9efe2fbab69d6d3180a1ca4627463b97c2))) (q (q (ReplayFast.packedGroup 6 0x3c009863f0036053c03e88c32361053e00e8011001e004c31f801b029e2dd446092732241007600e91210022004c00789dd14b20734147861f00fa340cb1a91dd07a227f45378027109a2d645728a9d1c8e2d845098605145f0db4b9149dd839a0a3c30f807d1a0658d48ee83d10022003c009863f0036217c517904f06762772517c61f0c7e004c008800f004e0dacb19873927452776918808c9393083c6da41cd803a44842fb801d224223640098011001e0734ba189dc839b004400780131a0601944e481cc84d309a471549c993fa29bc00e912111b2272406a899114252866517870293930234107861f00fa0cec008800f002618fc00d8715064226cc6508c951431187e4e483271392007489088f3166a187a7b2d1690cda3efa59ac011001e004c59a8a170e6e503a59ac08d051e007489089fd14de004400780130c7e006c0939791139a2134bc793a2939300742fb9120803b2cd450b86a10c7e0044009800f007e009c00e9641166a17ec50b401d802600440078b35142e1cdc00e93e723610076008800f002618fc00d828f011a1edc4fe86a1051e003c00880130c7e2cd450b808d14de198c093803f004e00744478707153a59044dc86072b9a284c71091dc803b27f4537828f0cc6223c54e8e4313fa29bcafa86630022003c0098127007200746818065111e272454e89b90b621bfc65381cc966b27f45378011001e004c31f801b011a1c4c59a828f0f6e52aa59ac011001e004c31f801b011a27f4537885316b2494c5088ca108de28664288a1891a724344694aed8cba36a455649fd8022004c00789fc93b7053c52c468d829e01f231fc0130022003c4fe80110026003c01f802713b6285c31f91210e7a4b9c03e95cd23ba29bc2fd927709be0a3c34689cd2d6e2bb442b8b3495db004c008800f004e340c2cd91bd2376284a346c0130022003c4ed8a170e7a009c01f85fb09be120431f912125ce01f493b828f14de1a34ae691dd18ea2a744dc97392332284a346c0110026003c01f802713b6285c31f91210e7a4b9c03e95cd23ba049c2fd927713fa13841478a6f0aca0f4445c86631b2a1a3450949db802600440078f652a5a2bb450989db2d7227724edcaed142617fc0078011002627f45378f652a5a023424995cd23ba4b9c03e942b13b631fc241960095db0044009800f011a27f453795cd23ba2bb4b504f65801e004400989fd14de57348ee8f6514262bb49f5904e95db1cfc576828f25ce01f4ae691dd237644849c8c8ef0bee0dac4234f658dba17fc7b2873f27213d960078011002617fc7b295cd004e4662576c0130022003c8d8885316b2003c008801313fa29bc973807d2b9a477409388252a5a1cc454b85f70bfe44845768a13118a196474852e780260044007814f16ea266c39892e69a431cfc69053ebaaee023257bc5fb2cfd27f62f28f648c7f1804a4141278c7e049c509836d15ee049e093817d001e004400985cb0c7e3d94537803f004e17542e88a1729064482093c00f0022004c2e58f6514de049c50b89fd0baa2bde50985cb0026004400780271a065c8a4fec127142e18fc2e580130022003c7b28a6f0baa2bda093c7e70c7e172c0088013001e00fc013812713fa20e426f96412d2612049f549fd8c7e004c008800f2d2e4e8c42485cb0c7e21340469699209e004c008800f2d2e27f441f8d03007e334c537828f0d3e1edcbe091210ba2284c70a8f9f289201f2be0c649285a1672093c63f002600440078a99024e01f4a07c14f27d5049e0098011001e18fc6818065024e07366678a66824f004c008800f0c7e2a644fe808d0b9621143a1904f06760b94107812714260734a07828e839b18fc0088013001e00fc6818af119a644842e88a6e824f103c31f85cb0026004400780271a0604a409381a702de0734578828f132e22dc1e897bd9c8e274c21254838e7a44ba57bc36d1425263e2c18b208c7f004400780130b963d948268011001e004c537863f15ee175c50995090c924ba230fc367108d163e63e972d010601fc04084812f8229bc00d91210b1e01a4035898f0e761cdc0469529209e41345ac814f109e231c32c807d06925ef454e88492905163e041807f01021204be08a6f0036448401f8039004e00742c7861f09ba172c2fd85fd0e0e1cec8268a13011a54a482788c7069a2d6441a8a7f14ee32842d592cb156a337c24b80cf01a62d4464a97c390962862be0d0a10bc6194430f4c7d8bea31f2bdecda5137201fc04180810b9e494c41a8821142e1c4452c972d02f900ee0098011001e224c3f58657007629bab2ac4871ee5106e20d836b26df5d749b756118e6257c47ec91069cc3124c7c78a708837314c61e97bd298e106cb0885e518d2331c3988fd91cc15846a638c3d10b2595442b977e8837314ca638c492c22216420d57bf8b4214bc714441b97621c3c5e5820f2caa567c32b89b3223a328420d57bd8d4246de60f94c7236d32ee0d08cbb01e55eee294852f0dad5ee64c297b7818e1042bdac9cf042e224c99c48018ed22002bd9c3c32b95039e2f2836d099a0314bc681270256239c07357b186da39ac7e881952d215ebe10b8c8eaf5b012427157ab91722f4c18e8e47153a1faabd4c6d10db25e9e0b981c8af4b0d7c7a557a389d61f0c3ab57a191e6180476b579f96ae) (ReplayFast.packedGroup 6 0x35b41aa8b890a3a078c441830aae4712c4114804d0e5a08e43f3832717da5c8c5df97b11ada0d545c48043068e38ac101889d065d5c8e1148e431c8e0c54b80885922bd548e47a9522ad6f215c756875ead4310b49534c85890a321403f5437a86e30745c985d518154a5e85e9296ac831a142e181930da549162cf9249248958d637886ef03fe120c0365633818e192c2cf5607854e0802a75d4eb18c55806600865d181d57466258c330cba3092011c02315ad0fb61f6800e8f5b01a403383b501824b7c3d655cd98ce30747b28c2caa5b2e5c1a28bcca97b239c66d54b58f66317a040c823184901fe03f8080a9570d8c7bd92852e91020e53b82171ea64ce2040c0830102003aa41cc67172630b45e48be1183a19b478e8e08a8bb2fec5e6884b10b231a45f28f811b5e5d9a1d3c3a707da1142450c73f0bfe481c02588a0a89319b4617540f97b62fc45e18de717194e8e46d8cf0a62b2e2c3908b7aa5d330cc3908ba4a58730943908ba2852f0a5c17f51d79f4622628d8c3531fa1452e9f68849297d44bebad8d2f0d06192c077914aa09b16742cf847d1e03031c0364e7f9cfe3c0274cc5f5207139fe8d88bf5225e20845fc884917f639fc74c8a5317e13a664108bf9109a2fac4248bfb209a2f9c4118bef18fa2fb432e884b1d322edc2e588311fb21cec997504da3ae41345fd51d7a3622fd474c912f23ae4b0c780cbcf109e3c028ebc7291042394441a8bf9170217648eb52c39eae46c45fa8e9914ee085c8cd8bf310963c028d8d1b117f24b0c5f388232e5a2fba961cbb723622fe44278bcf10922fec4258bf317e21c5c71c92e91739475e8908beca363217c78051758bc2237469786830daa064c961514791ba1a0c45150cf84d624ba7a1d0cf22493a66452912f176e20a48d88b8122ea4c545ce8377209a2fec7a194bd23ae21344278beb20563a645f485d701aa327c71b91689d3316242f4914727461a1474c93eb8326170a9d1c00f0d024e8a8a3c84b17e6213c5e7808527ce1b6c327887705da207c3839146a7cf54340e453a39d324e86bd386d0a62b41347a192e923ad45d65f3904d1e86475c8ba92e9a1b64b9e3ca8002a2eb212c5f9884f179e2fec5db9175173946c682691b0a4e7100c4e251dd819234ba8d8d4bd2242475a8bac72f228f38e45f8512f976e52d493c8e7b03fa436a890c0c50bf2433286dc82317dd42a65728cdd22d1413e92a9508a09b21247804fbfa42637dc29791749f7303242e14f0190422fe271ccfc9194629626a5c7951d65073e5fd885317d5065e0238fdb01d238e40cb81ce966b1a4c3488b349a07392477b4b75806600d41908b02857f223c15f889294df0dbc6a54a678b9e1aba50bc739005927f639d895e93b723945e68bc313b621345e08bbd10963b3c5e28b990e1e27f439e85f70c9243344218305860a35d24fec83f2ebe172c3008bbb139a124c5dc49db91ca276c39887952c121bc4420864f060622124edc84d177a23945e68bc3178e276c3db90db06ce458c5dc884317761c4c2e5866d1c59276e47289db13f9284e472918c93fb17dc41f49db91ca213c5e68bc3178e1edc4ed8a9d1c861c1c39b8bb90dfa0a542438bbb0bd6396c86685c10b8a02fc34280f093b759d477b49cd8cda4c523f4cbcd23822eea364c73715321204b4b91f109c61b24844468d978e2f043848bc28b1f1fa43f68426864b17acb49428f8802003a0becc1517de57445ec408d909244fc427884d109615ec7c4808d024f0d9c68d408da60a01f4b09945d2826155c54e8e711c8e390caa8954f2ba61c243b193a11bce581a03ed35118c50196298859c807f0d54186403ba4de2e2a01cc5d11d2100be6318c5d18aa3084af38c0e804f2e346278c351c1a301200dc51d21524022009c1b50bb61ad2008cc030ec6301a007c08d002600440078d0300ca2cd4533868d0026003c008801b209a163c827814f00fa0d2438c812713b60a3c459883514ee085c01f802714a6224c01d817d22422dd45378ae5139a0c940178493007100be4ed801b001e0044009904d0b1e413c0a7807d06921c64093828f116620d453b821714a6224c01d8b7514de2b944e68325224205f401f8027005e00e64fe8a16805f276c147801b209a163c827814f00fa0d2438c8127116620d453b821711221f346b980130022003c01780391126294c01d8b7514de19dc57289cd224229fc4fa8b5929ba284a5bad1210cae004c0078011166a4f4c5334b5980863e5259ac01b209a163c827814f00fa0d2438c812713b60a3c459883514ee3244107899694b30d0c7dc49fd8bea44ba4eec7b12cf5276e00d904d10924ba243ec20f14fe328438c86fe8c7f1c5c43e8dac8b1f0044009800f0b1e0a3c31f91b086030a8c180458f803641342c792e8827719b409d85af08ba13c22c7c14f00fa004c008800f0b1e0f2c8a3458f8b1e29dc10b801b209a053c03e88b3011a3394be1458f803641340a7807d1166276c19f858e93b70044009800f1a0601946898a668b1f0044009800f00364134093882114b220d4411952d0b1e023438b8a168d1b0f0c19b463f80362084826461f918e242a0a7c01b209a004c008800f1042276a00ec2fb0e823c0200dc011001e004c31f801b003a053c14788a914b222dc34641cd92ea16c20a7c01d0022)) (q (ReplayFast.packedGroup 6 0x172c2fb8849109647347c482032196076c6fd830f072202c493f8d6118425694b98527f97522e345f88c3518aa010c1a38b41036a5fdc4e94d61892654da4edc305109a003439e873f0e0e0b244718c0517ce3e841aa8d6d155e17dc424884b239a30047c48c0f180e080c45c8e56860b003439e873f009a0b244ed83049a032e8c3368bb293b74664b768305909a003439e89db180a2f0c5c68d7510922fc462a8305182e60742ea8e2e860b276c00688e3109631344248c551aea2fc45e1884f17b62134613873f17522e341a0873d180a0b2462085e510860c1461a865d0bb631d445c81b5153a2a6c54f8aa12e9e391c4d18293122a4cac1f1907b2b85276e427884d001a1cf439f8707059221244258d75205634045db8bb913b62df45e68bc5177e5d443e088b923da589493f84870bca513a680cd75001a2124425884f0e7a1cfc3838d0108c62e7c60795a3180d3406424884f1aea40ac006873d0e7e1c1c680969f24fe2c542498d6116f650ac5bf4d7591c6003439e82c906ce0edc6968d751331340600682c911c6212c424884f109a1cf439f87070bca2c14421944f20560ce418284871a0228fcace8c9d27952cc6198832f30262cc2b9dc0f305a6604a326c64d1a395cc660b8e5718315bb64718e5aab873f5c4818fe6860b003439e82c90c920c1420853cb973a2eac45c96249a0326cc7238ca1153a3dcc68093cb174631d45ce544f8b821714b9d81a1221a168293fcbe917762e8460b8bd31daa26cc6508e4f1092212cab14d758b2e35d2582c5e51d85155e5cf8ba11ac62ea2006c8e31d9e213442488e3107e17942fb8f890bfe17ec2e588410672212c42782c910520d541b3817d160a00342ab8c20801b0034a278b88801b1c9c00696ec8e4f2f945cb973117f50036815800d176e2ee445c89f7178500360068bcf24fe2dfa006ce3715662bec59d8b8317021c9cae18c75153a2a8455182391c8e26e448a891b063e49648cf90a71fae0032582cf89160a308a64fc3db193d608e04380850fc960865f583cb17a938165d58b9f1c0a2e82057c0af00fd0fde1fb8450aed75694bb5581f87b64cfac0ecc170cda309ac0dd0fd1849606633695ce901b22dc4064e31a44e01a40b98e30ac3b0214b0e560f8e66583a65dc3311ae2064c280480987e60cbc65d97d711461f645b48223037e076c22993551012191c36b4cbb8fe254d496986830d861af465d5817aa521bbac0acbab0ed62e9ac09c01504454b4e17992d2a197432c8c351cda23e4734667581198c62f7c6158c1b301f19b4846580d975a2e6c5d587b32ff14aa66048c072916466a950cee308121b4c043858c9f7300848818c63172e303c5d98043201200142b7811103d606bc9544ee79b06195c7738fb91f1140d6324903494d70f1c1e4839325410dee17281b50f622774af78a6114d6292448d875906f649ba7dec3cb1c0e3ef485c4919923251ba05cc0b91c793a4632c8e90b0171ec4628580986822722b6dc6af2db61ab2c03c3b712c723b4442496183fa2eba130cf9902f904f61c28383014a04f44b08963121209844875805af22310271bc0d50682388471b8fb0ab272394ac958038bd65f7ac00c85918b55ffe428883ca0ab21645f140c181824152becc72d2fb15ff634084a899475c04651915eaeeb2f5c5e78b7f17362f4458a9794a94b52945ee4ee79dce1974bba50f1a1e22f9abfdc6ff2e053a464668e90addb2e6c5ce8ba30cb25bb2765c4931d95273624989ccaff322dc6de57f792aa0442596c0d52e720d041078b2cafeb328c64e57f3890e50aa6c8c20d05b20b02164d2e70f2a3b044718731107e5824bf68d9105920bf2bf8ca9d1c8e54c2bf7c76904c61d62bf5c0c12fd55fb6474864f2c9a22142c39130afd70d4c18647a18f425b62bebc6872fad46ae39691aaafd31f7c7428ea4a03717bc80d57e78e62555abf2d46f036a183435957e39d0a385abf0c73924855f7e46c883eafbb5ccc1854deb8cc603246f54fbb8f063eea26ac7392bb23d2c37984d500950bfe2278455058e0bfabedc6592b9d5f668d58e851b795f5e344800eafab026c3af57d3852a39148e057d191de23cc6318d7d17f55f3e42288430e7a23f2b8bc8c50ba25c5abe6c10f0222028405a47d78faa1f5c00753cd91ca4afa3dcc7090f724f343fd446d920a11b464c57cb9946393abe4c1a3001d5f1e06181790b3d28be2ff8a2eacbf17fcb2f9328ae3749548f54f718c525c6c7b857c586e6346abe1c7e70d422fec98291aaaf83021c0448408af4f0b943968ebf0ec2006a7e0cfc124a539de73b8c0c9e133c2402557578f6e4702ba4cc09119a2f9a349c693001d5c8e53286aca8df2334a37558b987e2fec9828c6328df15cc00953b78bee4a5c2cf8d0b017b02f403f4f6baeae314a51fcc5517f62f345d98ed517c914761aa9187010a067c9db451ba3ea0c3c8c3946508f61bca27fc5e509fd1406a8681ca89ff08a43968e432e4630fc7fe851d06ce266451f8bbf09fe080c199832f087e4ab4185830d03ee1baca3284a71ece170227fc3670a3630d461f8ffd28de1c0c2a384871ed607dc375958b00fe119c28085c109fe1a6a7b5cf6b26a928fe61a872d147d1476b918c3f1ffa30d43968e4304721f9c5f682e50a3a393c5df451d97da12c4114804d2f62) (q (ReplayFast.packedGroup 6 0x3d94c2280c90bfa049276fcedf001d620e3c798832281621642892b08f5b1eb45d8588381864a3ac40cc2f187a196460f5219a43230c27b5d77f1ed548666158c2718462ffc3db9218b0ff31a4c228c52b0fb1964a3889b9145661ecc2f8c0cb0f719642b9916f0d6618b4c355879985630c46138bff2f263042c3bcc6118d2314c6178c0d172a307cc3ac5d52f214f5e447814527ad61ce6298c2f107a3034be98c1eb0e302e45c85231974648c461341cd8cda0732870c1c521c161be8e0849313615a2eb458c68b0db2f0c5d48bf122a62f6ac35cc3d17f206d45ca586991b64102c33cdf91c3a2f9ac32cdf9161e4062c31cba52aee2e22c30cb5d17f1617e6008bff17062ee45f3862d1d231744748585d97962ec4a3dcc1f172a55dc6065471a8f651c42d88d6301aa2e0ac2dc64b276d6166c2b8e47137251cc6b1940eb0af2c545c08b9d06822eda896d12d177561565eb8bbf17da2e24ae78c12a25b307c60b8bd3174244b45f441c390a2070ac08c1f703c1561e3368bbb07a22fa20e1c85922825c7442b91410f161e0c0e1835524a2151c2fb88fd1081070e2028a1d0ec240ac0e188fd2c5e5a5cac88d7909aa60449ba96af153a2a7c3db8e471d42561c23158118bca3fa43738b0089ab313c5ed8c2717522e345f88c3505ca3ef20e1c405143a031c32585f70d9213540e185a522861b9c42283392d3e60445ed981d1786305c5c68c0530a71754ae75811a056614c54e88910f6e6042c29cd791c8e390caa994731bc6118a26ac36b03fa13543028f4ab0a31974613584f974a19745d1584d971219745c357d1afa22e5ac25cc6917c62f2c60f8bb11c6e2e52c1cc4553072113a93fcc532b3e392493f58498e222ea2c23c83d18a50b261648bd095fb2bf46ff807eb08b1edc61e8c1f181a3e3c74f584397ca2f445eb979317a53c8686882db1e41050e0a1807e817b47d405e830cb08345040639788af77166cb309254aa831974a2a40a9b0824a141d9832f0fe2110416292892fae37fc12088a32f7621443f08b692a8202a41875841865e1134162830b04824a42c1fc533089e11340b982a300d9320e2d386a10cb2320c98f52178a2e485a861d0c3175960e61639290b06311dc23356b5809a5ec29eec6591ac1320e4298c2a817317fc06285a1306260e407b80b919053216266806c990703141b685ff1cf644f464181f900fe11dcbe3806c817317fc00a80172d6a02e490981fd0a5e321207bc0c506da013426680f7307a4664241913d27ba0c3ac1ed82d1cb503de517836d0bfe39f40c996b51bee03dac1cc5ff18fe17fc1b0884530721bacc1dc0c527f160e6c1885ff06c221147d087471dba2394a9d583781d2441ac18d57d264e60c2ba9d753227960d654d8892b067392464e583198c260be303972b0c0e2642c16c36d0be6484c07386cb1cf95cc601e9730b0572a6442294d90b3a495442688531086609c39888fd076607fc185582981321d1ac13d78f2cee23bc3a35825818a45329c3c853181e544c025938710a6544c5cb8c55179a2134b1e8bb3279255dc3988d4d1089604e429884d230231a2bfbc5fb2f9d53c64298fa7109a53c49c2579da06630d2b3bc0992b4b1cfc9c85033a06630faa87c73f06e23b1447882fb0bf62284044881ca9e3214c426937ca6ff30dc6268c07243a30629bed007230320947d34d878bca5d7204cc84d10a64e043d18d8701321c1c3a180552b1a200c76e836b268e504c73b8df914be085c8c090dd2a16195c8f5950f00114dc678b971b1c054d869c08255282639dc90e8f2b189d02661b580989ec35e4c38f8c4084ab3174ad28c6281332134bce8255265a026442395570bfe17ec9b0409984aa4cb4429884d2f3a5cc43d188fd1a0e15eca8993611bf607e418694ab24aa166405f807f09f659dc04c93711ec2354c9bf536180961e8caeb81f924aa4d84a7885a3278601fc03684fb2cee3d842c8885b26fa189abcec5f71089361e42988a5272a10142fb958d06e201544234255909a1e8c12a958d00aa361ab98c5e51fd25bb6422837111f9095612a884d10a6200c3d196ed2a1620946228c4b18825e4c2bd8c02a303198ca2a4255909a214c9ca87a3270231a462d8c4918c2314c384918103c60dacb769319264a1d0c72b82552881460642688530f46182cb769180ae37195c243911ca30331846248c530e12316c634880327024c64a8584b10fbe2a7454d8a391c862924372949123015bb61b588530bca341c9b7805507665c6ab18cbbf2f3a2eea223c455089a06542234c8386d6320aae1c0c71a1d569660795e718a9104e62b8c5d183231346038fc72826198c38990df082556763598e8d1c4128ee4668a3aaa6f1cc454b53d58f6e58c29e5c3d113914e8604381bf0d0a489a95ad3d518a549fea178c52a477473491d8555274149968e68195244d47369138e310391432e2548551010e5ea2784cc6117f22e5461e946f181935d695a86d4803715cc17291ab14c608e475d801a955f1ce4848963d06d63c224edc65d1e2d238e2759264860b212c62b88b5186d00366ba830511c6369c00642c996fe176c5eb400d909e276c16488e3060a3e845bf800d17b62f4c42687071ada17dc424884b1f122f94a7991ec8593276c47183051f422134006873f0e0e0b241aa8d6d155e) (ReplayFast.packedGroup 6 0x2f7c3db8bd90e122afc5a38b07179e3fb480a8a9d15362a7c72189a31d425d2c8028487291e12bc5cd8e712aaa0b949818d290ef21d8c3ff8bd30ad61aa4afa86130c2a13c44ff805f026203f2a47cbe5179e3fb45eb93f717c62f7c3db8bd90e122dfc2e88bd3007a55543b1884b17b91eae5f293f717c61eac5eb9377a4d623942fb883f1086212c5e78fed17be2f6ca478375007a1d0c1af8bd30cda4dda3d5cbe517b64fdc5f18bdf0f6e2f64384865d116a223c54e8a9f1c863a843d588e710962f743b18df917a217ec8208ed723fd1eae5f2865d17b62f7c3db88b5111e2a747218e4727ee2f8c5ec8bcf2b262dfc3d5803d17a65b5c5b0927d1769564e5ec8bdf17b64fdc5f18be50cba1edc45a888f153a390c54f8ea115422454ac9862f179e5d2c2438709200a26e455f8b47160e12bc5cd8e712aaa0b9498190b71a521de43ff8bd31efa249455a95f52bd9564e5e78bdb17ca1edc38488b5200a2afc5a38b070d5e1ab40da81b3035a15ac5bf8cb7095e1ff45cd877926063df2a47cbcf17ba1ec45ec8763173657241aa8bb48c0f181cbe25471a91e2f8a792cf250e623ece2ff8fb29e4b2f7c1b98bdb245e3c9454c804d307a4a729e6c85730554a765f288b517a21a845e998430b9a2f8cbc8929b909a2f52792cbdb245e2f942ff83732a263b145ea8bdf0cba22d43db888f153a390c7a58be517be1edc9fb8be311ce4f7c79296d6a2bb0034b3744af979e2f947f68cbd17ae544c5ea8bdb001a405454e89b9095e00f45e992532afa2f42257cbdb179e2f947f6951317aa32f45eb800d202a2a747218bdf0f6e2f64ba583fb090e080c01e8cbd06ea2f6cb6b80470c0e1d0c26f84af01124a6a65ecbcf17b65a045ef8cbd17ca3fb43db929d17c64f3447295931dee45747928739153a390cb6b4cbd86ea32f294ed6b927ed34ae38997d28b1b163404385531a55435e5ea8bdb17be2e6c38a82e50f6e3fb42079015153e3a843ff94710aca1cdc03185fb09025eb280ac65d27ad152e2a582b51259244672f92bd043e435a3d5cbdf0f6e3fb45cd872105ca103c55f8b07111e2a7454f8aa11546390c750891512364c0caaa87ff2bd649bc3bc963a829f0bec46f83f30fe2053c48881932539053e1f983570899007617d85890e82007440f87850f2a1e744c287ab2a4607142b0901508a20b540a74ef387aa3bca3dfc7bf07a62242015c66900561aba912c66924495dce0648ab49fdb103cbb98fed116e523e0068bdea78f4504b1a4ddf8bc2377c33d8639291e4f1ac14c0c31a1e1bbc241847b305201b2c44c6f12c6a07fc063859f0ca6495442e58878bc63f62bc0c909120a24c49709780b10717f47ec570d83ee01fa4b0cc5f12c25c32c22d0cd0c92030c6858d0f252e60a60fa80ba92c31c1c62f8c6f09021bcc628871512c104fe09f80aeafff1d943d9865d2fc75f8c6fc57998b1a154434085c0af2b399c70b9775890e5d9e32b85c0ae9f380c62857278e723b72b8bcc3d0ae63182b88cfc518693b9e4438ee6ab6b4884ada54df868e537aafcc8cd2bf15bae1649774ac6f0c54ba74dc9919a3722acec8b72e4d3c4ec2b8f12a9ff6114634493798e624daa38c8cd2c6d51ae4439240800b35e400253d58b4e51c2954c5d12b3946f645b93d49f7b22e47de51afacd24aa23d6c8cd0f5937563898dd4a3574ff4a355159a3765c5a82cd05918cd18fe2e9863ea233232cbcc50e7862a5d9a86ac00d29fd39f6c1495289c731c6471c4e079172381a30fc5d90c3d053646691aa829317448d740bf8c925c4203fc0bf00fd04fe09f807e81db03b403f40b7816e01fa05dc0bb00fd02ae055807e813f027c03f4017802e052200ac015029935d600a814881e3005407840f3802a03ca002cba9171a3014627800517e1329e5d88983181920f61a391588f5b0d1cbca4125972a2ec49498c0c80831e2c0208bf90f06070c6329119024a3184629871110ae1eb42e585e70bc22e5461e834b21ce20d23d6c1250082070c42b91410f1a1e2c3c18761160212044288c0d18ca44646308c530e2220f447c816f187a3dac0e0ce851bf105be325914302de35d2020c125228201042f09632808304943c1878b038662146308c5322821e343b087ad187a319438890d5160211a42408c0d0ae637e42ec8a631d7636942608835194e010419c81c11cf9435661e8c650e22172c2f385e3194e303486a8a7e8f5b1e0c3c597fe824b1e2c3c181c3310a1e2c3c18c6118a6215c61781c3183e1e348a081250f5a29dc10b975710a231a23d6cc1f18ca2e542eb8711249e52c43d68bf8a1cf29dc10b88511ed5329e632871129621eb606393fe824b1e2c3c18c6103863194629871110ae30bc8a0988325e630f4c4093e3310e439c0e08125106a0d0c3d64125983e314c5b98aeb14ee16ac37c8cdf156a511424b80c9194e2a0448a8a7f121a1c4406185fd09025bac8de81250b4a2ec402083390c5221f411e87f50d59439ec43878b03863194c4193e310ae62043c192f318c2314c388914117f20cfc41a8a770b5651142fe90e6b10f1e2c5e5988303861e0c3c598870ec2450442b92f3187a21446308c6518a61c4441e8f6b153e3a8406195492d91621e3c581c318ca620c9f1878325e6307c42b8c2f18a631848a081c106b2030c4288c69107a))))) (q (q (q (ReplayFast.packedGroup 6 0x3104588885f1aca17dc7ba8ec5302a458c1b39377230655dca4755e99052217cb60836d10be5b04588885f197e2a9478d88a511ae23c4383873f1eaa494485a55c78a56162aac9d593186553362d386632b264bf2215d285085653322bec57d2681564e3b58c36a6ef30643b58c148afb4ddc2be93812b8e03dc4788fa0aaab0a643f8885ca91f301c3b58c02a8e34ab48d853778afa0ce49c0947117624ddc5fc54718afa0ce49c09815104a2fbc9bbc34906765b047ba93659e364946026914ca3ff487460a514d818a17fc7d084cd11de45322bec57d302a468c1a38d5f23fe3dd42be91a3302a0d34b60833927021d844788cf1278a1c1c39e85cb0852447c6718203019249443b585e5189a306456a8c06a4a315f4c0a91a3069a5b049c091ff1eea23c4678873d18060ce462087610852338c064911f04064f142e587070bca2b5460a442987de0fc400788f108524f122bed1ff1eea0ce49c0876117622e541a3834d17f25b044788d6d24a24ab41f88429a53a4ddc6fd842926aa10ac2be85970b324d9429a53778402382c66785e501e54a7647883b305f237bc6b28500a4a347fc7ba8bb1172a0d34b608ce30192447c1019381068e2fe447895570e7a30346b685cb0e0e314c2f28ad5183d47fe8ff8bb106822e528ffd8150682468e5c7876b1715435e47a9285089e11340e282f900d9354ebeb88a285330e944b7834f07d2354c1978199071e0b2c0ef82990659066686b81991ae9435e0568199002d368e4708da287ef06fc1fb50b185ee3a02817c7991d35225635686af0a32225202bc0570f96468a792c5ed190d3b5e33983d5112529be0e388f514dd3afe0f190b09bb33a1470e4cdf8de258d40ff81f730b527ae4f58ff4997b0d541978ccf033e3a5a578c19f01e52bb62fb916123d658cc89285292f3128be3968ebe8f571d94bf446058cd257a2296c605132112be96c8cde859312bc5ed8cbd173614b43d58d6506b641245eb8a9917be3c945e88b7f059215cc51785e530d2410468d8be5114a2f8c3db93cd15da2f52517d29d17a1286639b895e8f5712bc3d58a1911b22f94452852d0bee27cc5ef8cbd17b60d54364899524a22f44026978f17aa28bc5e9982d252e01ac0ff8dc52f3237ec187847b220e0a6c2cd807f01de07849f382210da61a048174a2f892619b4bab9875153a2dfc4dc8a2f019216da50cc52d1ad61eaa4f9c73119991eae5e7852d095e2f5c76b87ab06aa27cc39889952aae17fc46b947116fd27ce5eb87ab14322f8c2968355095e2f6c5ef89f310a6215cc2185e5305527ce5ef8bd70f5628645f18cbd009a2f4476b852d173612bc5ed8bd521ae18b45f289f317a65e345bf82c90f5928662968cbd095e003442690d710922f924f9c5cd0926214c5ea97370df22dfc4dc8fa11456233c8b7862d17c51eae29684af0bf60272296ccbd095e2f6c3d58bdf14322bc44f985fb1532120439b91f109bf138c26f85510a5a257a4f9cbcf17ae3b5c5cd8bb506761c541078bd101ee5bac1648b7f0c52010cabb81b51c562f4c4c989f31c512bc63d58bdf197a2e6c50c8bcf05ca2ed419d8bdb0e2a083c25785f70d922f4407b8b7f008638ac4c58217198254845ee884b2e0e2144a2e87b71ded28665ed8cbd17361eac5ef8715176a083c25783671bb22a645bf8bd123fe17dc57886a722c62f94bc78bd30f6e2f5424985d50cda28628ffc4af06ce2a645e88dd916fe1eac5ef8cbd17362f6c5eb91ff0bca4a765e9929d2e6e5c528ffc4af06ce2a645e887ab17be2f5c2b98dd905920c9c5f288b51a364f345f18bd50cba2ab46c9948c9bb312bc79290ef17ad1eae5da8cbd173612bc5ed87310f56235c93b8a971fd22f442ff96a917a51eae9bb88a5197a2e6c5da937711e22f3c19d88ef17ae40ac5f284af0e622f6c1078dd90bf62a6424091f12be2137cbd58bdd090e1eac6dd4dd9997a2e6c5da937711e22f3c19d88ef17ae40ac5f28bdb041e12bc5e880f705921c6c5bf97ab008606d42f287ab23fe58440648dd906454dde257873117b632f45cd8bb51fd25a5c5e98bd101ee5aa265ec36b26ee12bc39c8bdb15322f44a4788a51aaa2f4c65e88d711e223bc5f2902b13ee2f5a65ec4af0e7235545e9948f114a2a645e88bdb26ee2ed45ef955517ae23644798cbd17ca2dfc3db8ef722ee2a72aaac6a117be523c45284af15322f449bb85a70b9a55544298a17119e2f54b5c987caaab169c5ef929d17b5523e78584aea6ef12bcbd2835f24fa58b4b5c85f70bca2f444528b7f17a64ddca38c5f717ae17945e98be50cc62f6c5e884930b9612bc2da8bdd10962f8c42b984317aa2f7c9fb90492f0516d678b8a9d1372390c2da8cab1b754fde3168e8ea6ef2f5c257962d114a5e942e5835f17b6214c50b915d119e2f545ef987b25373a34929515d91ae481a257c4af17b22124b375015821e044406480b11fdb441c2d04e8f8cb23a3c9294cdf8baa124c4f88a0d0b66337c0698f949daf231446694709ce32ce47718b30957f0d7c9b744af97b2457425747ab948a32844db8a9f06463fcc78844afa7ee2f8c94d8bdb27ee2f8c5f28bdf0f6e2f6438487ab0b964ddc5eb865d095e22d444788e72082212c54e8a9f17ba390c750876323fe37e476b8bd0895f2f945ed93f717c61eac9bb8bd70cba) (ReplayFast.packedGroup 6 0x36dc2af8e31291f21443f053eb8d061f6c3ec8805001e4fac36c53458bee236442a91612d0a35b49a2948f0d06228c6db92650806559c2e154f1904a2f2aa47d34511b217dc421836b2fbe35b48b08dc390aa523c6e154d5981a614c5ca548f8e8e00344129532a68b23642fb884306d60ce4bef8d6d2d0a458442a82c91b8646b49a2882510a221245fc8c53176231845e583c5291d4e7e6e188d910aa17dc8b08d6d2fbe1c1c421836b235a20949cf548fa39626cc65095211092316a9cfc84918a62ec46308bcb10a2567c1078c5b29aa26ca9a2c8d90bee1a0c4518db70b8613240cf97a8a4cb228c9a29264a70706fc0074dc38bee23648b08d6d10862fbc5e0836b174e21246248dc3188a230c4288c41188610a4b024dc391b217dc421836b174e35b45e09685171645848d68c41180655dc6e18c14a6ef2e9c5f79383118629d46e087fca4a31d9477e4fd3868e3f4a8ffc76513b938c646c88432fbe1d1cb368e31244e0dc40e451739c3a453674291c09eeb5d7c68389952c2515f6a2b857d1aca5a3c9e28af71e1a1c1c2f288071021351e6208fa71806312c8ff8c32900f23c41ad961d07e6351c1978b310446228c079880722e53d566108c550e0e447c6718f2f8406032489d44af808612ba6e1c5f7152e49dc47788551a5e1a0c201911d095255942038193228e201436c4d5f8cae4472588c4692e8112be51e84ae908f23bc2fb88468afb515c2ff8361278a211478d873f24a110a642f88212d825bac2be948f1622217c41096c1085249dc7aa442990be2084b6084291abe2c447978f75273e0cf46e188ef2b2606d443484291abe22b4af889d92e293cbe2be948f1622217c41096c10e7a3cbc2e589949e5f15f4a478b1110be2084b60873d0bf6265442f88212d822c442be948f24ee3d546e188ef2b2610a46af81b51e5e453432e97710bf61cf44228339115a3dd442d82c92c6e35628a6c57d291e217c41096c10bf62c44ac984291abe49dc7aa88ad229a219c357514d8852357c456857d291e2c4442f88212d821cf45138217132a591a797c85f10425b04588857d291e49dc6e188ef2b2610a46af8f5526ee46ec7ba873d0bf626526e1c85f10425b04588857d291e17ec6e14ec586d26092674c3d51e5d2d963408e9294031a145b2457d90be15f49a0476b86a644f22beca0126ee1794588975d096228049bb885f1d8a5dc42be96810ed618a43168e2923d6564cbac91072e8e36da3b5d71509623514c0a885f0afa3dd4762977114024ddc2148d5f2be233a43b58b1f16be59c47aa88550592505c76a83972856391cbba8fc28afb45342be51a380d2161c2979124a29b28042f293768afb217c762977114024ddc25884291abe2c441aa8d6d2eba229446b88ef302a15f40268d451eaa564cbd8865d0c5a468c0da85db2ef53b1650093770852357c588876110be214c7aa85e5229a564c7628d870b4260542be80b129e254148d181b50bb6010c088895513a62cf4b83c85b059157a62f28994a9e328049bb84b11622361c6a2842910be214c7aa94cd904a59c2762c761162228049bb914d10be214c7aa84291abe22b476294cd273e4df444854cd8bca1d8402a8994a29b5d7c7efc0552b193b1654e8ec512aa28049bb85e510a612c42148d5f10be564c55f98150afa4534c1b91072346176c7ef514d90be10a4500937710a6179454e8ec5157e15f4c0a959312aa357c2d080b12a0a468c0da85db1aa13b1650093771622361c214885f10a63d549cf8f751c86391caf88a0126ee1794c0a857d041e3dcc7318322940310a46af95f110be124c7628f75229a5dc44298f55273e280454e8e431ee66054b3b9593237653c48d1958f2bd128062148d5f10be214c7aa88ad0ec228044499593299a56342fb8055107d453642f8ec51eea57c48a698152aee5bae8d19681904a57a28a6d6eb2b26217c7628f752be2124c588968123463bbc4dc8a9d229a10a46af939f115a2b92b75c85f1d8a3dd4af884930852357c58885cd118a5c1c37c8a111372328454e8f7312b260548a6d6171ea93b16af884b10852357c588885f1d8a0d54b759593118a5d2cbb893f7036a468c8a6953b00995d2e42f96eb2b265c1c2148d5f118a0d5476295f10926214c7aa85b52e2b209462157078cc61964bc356eb96225b5e4778d6aa99b2c4442f88d711de53347aa4ec5962217342ea9593234623bc7d0442990be2084b608b1106ce10a4a4785fb232110a6588885f10425b04582937709623ecc8d185d510be2084b6083671d8a2184b6b8a111372328454e8429005a3d549be888e88532c4442f88212d8212c47d995f1160a4ddc24983670ec21c1c39f8701302a080c1078f750852447a7d9c8f11f423ecc39f80f6adaf2c4442f88212d822c149bb8ec51ac657c2762c85f10425b04b6b8ec52b255b5e42f88212d825b5c7aa8b110cc62c149bb56d790be2084b6088532ee25b5cac986591a3e4ddab6bc85f10425b04762c8251d891a4e34886929d0323d417d85891d0153462c094d0a5470d8c17d83f31b1e368c6a9832f037e4a8ab54c8e30c2559be6d2892e9fbf03240748fdf2345534646f94d0ac7752ac6c783571a6a37fc07780ed001e129c23b8d18ac23205c7a087e4abe331043b58c4cabdb392467551838e0e555a762d5e92346)) (q (ReplayFast.packedGroup 6 0x18b417289191a3e2e326afc04d0f622eac5f98f5915b62e3c68fc5ff06da5644c124adb8bb61eb2549d5670e7252b4941951d291e504c3838d1f18aa313456d8b6316462ea4613811710aa1d943da8b1d2e220b24460862d245e2e3402185db152621bc193839b0732179492e86591c9a28ac51489b9134600a4b544a93951e2a4c75d8915097e45bc35684871abe305a68fc7390f6230a49758117163a1ec45d5951d245e2e3cb9b8d1f1831559e941948f2ace526ca47556da936559e3d89714aa3b30143d88c06a5073b74a09956718c6045c05c87af0e724a0cc34835b07e6236c4518331034216ec34b808916614a0ec3894ad18121ce45d68043291e504c631956710aa0b2408b8c390bb6214c615862d189e315c3e28b6b15c62cac383939717ea06d41a38e8f18360d546ed91870192043c4a989550d56268c4e98a2b2ec22bd400986af0ee21dcc3a7818d2a3a18626edc1f7251a17946fd80b11ada4a0c088889b0dea255c2e0846913ea376aab3d41318c6045c61c948f178e559cab6822910aa2fd45e398712d5a0b22ab6d7271759559ea56948f2ace2eb439c9326aacf504c6318c4f181261c4abb8d1f183554760998c98a95b1cdca568edcaa0b045cc34835b07e6236c2f788a316620cc40449724a95b1cdca4797150e6e523c3d8949aa91f314c63087b118b551aeb858c62a7cb0a6442e4fdf8bee3f7c42253b9842e4e7e5df8c3f2062323a97bd58b181d32ce65984f0a5c71ecc90152d58d02003a95cc3b730720c2a932d08327f5440676b892d231e44026a0c30f03fe350418652119042208c5fc90e780162fba0e7c6590cc6073a841c85f080a045c97b4f078cd619bc4984ec99e0e5d5a6bfc355132a4f343a34cab8bf632ac5db89950e6e2134b584cab97e2214c18a8cab153a391ca89857b30ae2e7410790e72e0d32ae426885317f632ac84188a5277a3b246bf867d2421478e24985d51ef1420e42b964699572feca359021080a2264427902a8017002c3d0cee5077a4992005c00b083b343c06383bf23c5002e00580b1018a2e0420e859d0dea1bbc0f181fd060e0c245ce972f110a21245fb88a51cfe122c5f38c7d0e6623fa245d2931956260a20ec00b018a2e0406380b1109e2f3c5858ac3169611a4241848108f61664898806d17ce01fc4268849110a07fc3d0830b03a22fac5fd88a50e0e0ce441c8bf71cfe177c728835114fe29dc5ce89f5042e010c8049293097a107406484870b8a2fa42458ae5019e420a005c84f16162b0c2cf85a30b9611a4241848108f644c45f38849061a212c442831117f60ce441d88a503c607f40fb8bf7173a027c73f892f0e5e1dac53f8a77170224344fa82172012260c2f882b117e2360c9c9800b04125472932cee503fe47ec188523b88f61bd28fdcee503fe194c687859b0de93dd65cc8bb9029a2eda756c573255136deab68c749a071b2c2f591eb22863a5436d92d52f31022e2f5808b1fd24f9442143018bd636dc2e28685044f4434ab284850b41022e2f596330d96012c0458db70b8a1a0434286bb2572003c8a1910d06aa26543a3821f25320b1c12981f903de01b423b80ec8117239445285eb22c2045c243808b132a21146838339044e216408b85eb132a239468388a522c23dd44129678844f578c164902b27d249fcb588e771dba0e5cb1b8eed30d9022e2f586cb009620e48fd92b90b42167485e808b14021d1ca2c9519043e08749e9408bab1a191c75685eb196a032485e88e5022e20e445291610096445c04380850e8e59f425496a503f20064164822704a6340c3f1830101161d7a681d5e3268e504cb58833d1a063ec28fdc6cb21c6118432385292ffa33da8aac117181e5f445d94cf78bd658cc8b08cb5295a4552365c5eb13220db4ad592131bee031436586bb0c8e4b8c871911c922333dc48851cd841e46f246cc40524822a747238321063e0f44b2b937a822f236429681169ec7306492e8f629b5f1a0c2e09683244d045e2fb916110a2045c2fb97df0e6e23644f98daf0d0621548e692650fc248ea8e6c683022e17dcbef873711b227cc5008db7239a1544bd44daf91b217dc08b884306725f7c39c873713e64e7c60b8c4f17e22ea417293b91092618442a8bc317e20b24a078daf23f54ee646c8d6aa73f045c2fb97df0e721cdc38388d913e64e7c5fa8be717d247145f98b81173a1ec42498a430086175466a8975226e195c7778565176e5ea404287e10802354a9cfc1170bee5f7c39c873711b2210c4f9939f175a2e845cf8bab16f611bc2498a4312ea3bbc1aa8b98a73f045c2fb97df0e721c1c46c89f3273e306460d925d05ca4ee446194331ada575453153b99092307a9cfc1170bee5f7c39b870711b227cc9cf93b91812523c4248c0ca91f1ec417288c3286635b453196e117714ee69dc93eb90aa0b229dcc493273e045c2fb97df0e721cdc38388d913e650ac9dc8d6d109261829dcc6251ada2f1a312c62508dd4e7e08b85f72fbe1cdc46c8843180e2e3cabb835517891eee3dd95b29b8701b485e86d10a52167208bc8d90bee210c1b597df1ada45849cf81171b854d165fc8bcb18a62ec4be58ed49c630b549dc41178d0617dc2e18e31300623642fb934527d6210c341948f1b6e132436c811722c65ea2718c8d90bee4d14c0193eb0d06) (ReplayFast.packedGroup 6 0x10c8a48c3f0bb6318c0178573038612fc37a89f903c6260297bc9eb29424e14241847b13d6121c5d98b97179a0d042f291490b364bdc006940d18d220fc4788a1d18aa5e6c42d95a0a5ef166c31484690bca303c5cb8043187e176c631872d097a27d451692f706ce35024f5d3850bca452461f8c0f172e176c5d9911d0b8a195c0d0910d1c521684314846927d2318c017872d0ae6212c804939513d54fa62f285c5223a068488685a1090638a4ab28bb3172e2f341a09149001a5034634883f18aa23c4ad08a1d23ee5eecbcd53858bca4fa49c2911d0b8a55a60d0910d2f7d4e169f48c4b2ad247ac3289384aad314bca50d7591c514fa69f482278bca44742e281a1044d4fa65d98d5d172e303c0219149187e176c243935118c615cc25f956913dd4d460069346a29333dc6318ea9801a17dc4f993469ad7161c8a44cf78bee52846b588f317f622943f3802f26a2312c4258ea9181e2ecc39693df03ee1bc437a8839251a0c2c058839102ea120c062859b10b24a5c5cb93e904e6010c1a39811040608847158993121a373c4ea96890786338c064810d0baa3084bcc92d719ed52866b5935118964f7c50e8cdf252e20e40ff8d4128bb1bd49f2c47b00fd4f7e3f3802f26a2070c62540bb8176167a6b5c5f71ada3aa46078c551ad62ecc39693c901ee2e5a9e4cc210baa4f226b5c5f70fce00bc4258d6b22c62ecc62a8bcd041e210c19c87e7005e2fec20282e528b94f266108bcd01aa124ca5053518fce46360178825109631a28aac74713290e9e0df83a69d533aa48aa88e5268d4556754918d0e7a4536017884b268d452632391249d7f01fc1884ea98e6e4634477802f03862862656cf690fc51c9e06a88d88c0f20945d34255a29a1ffa03ec8ef235900be03e9347005e17dc4728d6d22c2213c631884306d64d4203ec02f0bee0954472884f2d2e44846b6804b2c7a458403e4255805e17dcaef802f0bee1b246078c6318aa1c4c634916124ca2fec50e8c5d0eca163c5d993c92cf618944ca8d6d14c63084bc782390d96455494b81e310ba0eb46fd402f987e181c9ca8727172e32b4735802f181e318c5d9872d0b1e317463487651bf2298c7218c5504aa393c6a68bcd1afe4f94aa5402f98ba318c6348765272a30fc39c9731005d39aeb4b8a9906ce23f2393c7271cd6013462e8c630c0e31a43b29395187e0954c1e8c209cd7181c65696970e6e3d6447e4cad8c0e4d1a393c6072cbe31a2303cc3f18c6163c4268c550e4e181c5d9857b007a303c6108f890e2655d2303cc55109a30fc631858f0e2a39ac6108f890c0e55d4607460798ba163c30384b118c61c545fd930505ca3aa462595f71d7e32b2754c5ff0ec657245e6972b1ad939ae2ff8c6327be39acb958e5a9cd72fec62a8715045217fc61f8c0f009a28ec5e698371fba39ac58091488e4f31544268c3f18c6163c5cb8ea917661c9c6a69613181e049caa5561398aa163c631884d172e3aa43938d4d18aa318c5d98715187e3174427812705922fec982961326a11c9e2c78c63109a2e5c7548bb3186230fcb9b8659181e17ec427812705922e5c61f8c630e2a31745fd93050e4e584e1a389950e6e312c3b1837a9d5315ec01e8c0f18423e2475455f181a6033c645556d91ce0d9c1db844d08aa06548d981caaa972fec39697c32a8752b45344727972e17443934ead987a30345e59881172a61ac75654ad868e010c39681b50bb615cc6e78a1f122a0444804946f1bc302c46f0546986c22a927acc37315493b66b4a8c4a97b72fcc6038c3728de2e3a58ec76515891fb6467883e8b1f51a4a09970b0b1e2124a47458f8b1e51a4a09970b2a3a5a545ed458fa8d2504cb858117163a2304a8e87b12be2163c552922f06ea0d84aa1458fa8d21ec45c794132e16214c08b8f590b1e2c743f694ad28de301c460951d1db217ec2bd899529491fb6a0994692e165474b4a458fa8d2504cb85951d2d2a51a4a09970b022e2c7442987b114521aac4128d5f1466246c5c788c11eb25474a56954b2ada1fb4af88ed90b1e2a1c19c9243175557c6a34941310aa5c2aab6c8c110de215476c4bdba95a51a4a09970b022e2c7446088531eb2313461387652be22e34ab681b5182e174432c86af14521aac5ed55f1aa3a57561b68aa4aadb52b4a0994692e16214c3d88765022e2c744608f592ada2ea4aea83552be22f6ebb08bdaabe32f0ca3494132e162a5448d8a7517b721545ed556da8d2565cab655d5aa3a35527accb1d1eb218b43d88c26a8d3504c63188531856045c61c951d18ae2124630862d30e25a549328bf5036a51a44ca85cb2be2306c32c86af14521aac4d186130e9e5d84aea55f1aa3a57a4a34d51d2826318cb4a8c571092318493288531856045c61c862d30e251a4aeac85517bd00e632c8038ab670324ac9c12d015d51a65e38bf528d20e5c6ac89d10d5626849ed886e9de73bcc66e922c9b8f371c71555918e5a0b843be8dfcab17175471b556798561ecc614551da82651aaa56cbf517e61ec45f8546ba8d6212448c528381a6079a92ecc09189e358460d4d5f9882310c3d88c44997732ec95c83f10a01347e2ea9168952703243f844cd86da17fc2669824923352b43839413291e4a0ca8e95670e720134b858853022e2a4c58e8d5f189a2ea46138bf10eca))) (q (q (ReplayFast.packedGroup 6 0x2c40839190acbf11ec6b3564588ea1672453c8bb16d6229445988b1114e2d2c5ad8b730c921e5495948bb917622bcb09cb732bef21245bb51fb918a22b48fd55c9916e23348fd42ef876e0bbaadac391076e56e45a555a186720d2418583b71695561e2ef9190a70f4a143239728a65317642ee85cf169e4ca459d534788d2440a994d2cf16a54bde5ad85db0b9a2cecbc68b52a393175c8c8c0c516753aa66158f2d183536ce63490072dcd3536046933a914301b485e8db2811b228404685f71a0e228475488e51a9a0232754c8a10bee5d0c04641f19d522282017c8a1011a4644625873903e2610401791c9108d07c604688a10c7257f40f881fb276d4646450808d0dba463642b967691432284017808d231a312c0e195e0a31b22848c64d4d8e724d1a690c375018a44f490995130b425f1cbc548a1811a5d742fd85ff009602346a68371232223c417d8d212a1e0b4c45051919a9a00bc425808d06e25f849a34d4da5ee30fc2ff8b9717f606d44858c550bf6303c6a685cb18d24fdc618919118d2023439f93872b124ca29c3c08d0bf617fc1b58c3f0b963534607890b172e2fec0da8c5527ee30c45e693872ade21645f2558188865762abac4690b49552e342800eaa571e0cafe54a18ec21bc2a06c62922851b663ed97d70fb2003c37886d90de9322e5978ae719151b6646e81bf100a1b5c2ca86d8a7d31cd490453c9865e2f22126c35907e654d445187d904994e6661688bd18454d4661188c118554c0e60d88c118254bae61a88c1189d3d2e1b88f4aa5732fac8248bbca53b230445491fb96ee045c5ad51e59cbe2ba47e851c986d602328a6c8532a524534046519190ae00ba8a6c7392a5145262cd85951a814086af580cf2b693d5623a80ec8fab178c6fb90a10b422c04024807f00da128c3ea4f3b81c602ba759d529159b1bbcb3187a883074cec61f8c670306303c63188ff1046312c4258acd18aa4bac3d08d670b462e5c063954b1a1e3acc5d94d678f423cea566c7a113db120c8988989910a570c8f2418391fe4e64625815f89021e8402ec5a3018e343c6b3888480b71cbc41a8a83123629dc10b8a7f121a010c6e7815f143e017402d8f551122224c0c194df057a29dc6488a7f121a010c397805d00b60bac644892d01fa01dc7ca85f1047a25ec50289ed1312074c37d8acd03d63f3c2358c9f093d3d56397883514fe243402183df07960f7483182eb12f617c411e81d3104607aa0afc15b02be0442654d7f9195235f250ec88f143a2242774d3030f9a0f4c7744e73aa16606c3368d9d904a30ba6aec8032ba22094bbf4ce7876e4ae418585011723021494846a78c021a9a5aacc2b0cba30e250ed5872ed927265ce8bb717e240844e447e38fc65f52509c715153a2a7c7218ea125b25bdc64d45bf975a2e445e38e37183510ae39b8a12827f03ac09f408da29210ac04685bf005e1e2e39b8e6b0f16257a2dfc42b011a1cdc2fd8481153228748f887a509c639cc2c29732811b16fc5fd8c550856452461f8bb316aa2f3419d808d19ce2e5c6ae8a3f2b4240ac7238c6913a600349378c629abb213c9a34ce78bde0db472d972b2f9d02369a3842b0bf62d542df8c55229200344279305011a0e448e44b558b7e10ac8a4835525ee5fda37cc5d1145628cc4dc891b0df200a455a932b16a91f5629584da8f0f14ac59045bf86ce10ac2fd9191229910ae8a48bb3181e16fc6738b9726a20d9c9f48d5d18aa4f2421589ef198236741018ccf223e32f41f884f981e65602215cbb3181e45242df8ce726a24fa46ae8b9718aa4f2461f83672e3a0c546108493008617346ee84bf097a318c2b28469001a23c48fd968f18d23d542be92ad07e21e1c3ea842b253a00fc036859709f214d29f4cb97181e30fc6108c550e364f248248c63005e5cdc42b8c30a6a3339c5cb9149187e303c2df8c210b9a2fec0da92f718d2531c9a88c5527ee30c450e8857005e4e1639893678f4a58d29a8d1490b7e4bdca638bb31aba312c6348ce7172e2fec1a38c3f036a303c0218c210b9a315424993f7279230c41aa93511982563c42b9812a6a325444f78111097a02c4234952aa5ef0034425802ea3f74f149e48c5499cf339c07b490b9216531a673c04d229213347d088f128d21d1c2ff8361130303146a0490b801a4c122dfc04d307a16fa08ac115220d16fe5d98c0f172e010c8a48c3f0bb617944c085bf0b8a4474064865719ce2fec0da89eb12aa28ac485800d268e3dc63988994921730fc63193051215339e88e85e50b8a03bc820835b278a239c4528d5518d2452461f8c0f18c615cc383802f0cae176c2d38bb30e8e070c7b888590d5a28ac75d90091afe11a434d8ce70dea02242ac97d48b7f26042f28bb3181e2e5c0219149187e176c24385bf08d23154883871b019212f44fc895b13d62fec1ad93c51aaa4d9c3a349eb836a0d1c08745bf93022e5caf485bf26a21d1a2dfc5e506aa210c4528c0f1766315438d95e923d618a458085a1090e010c8a48c3f0bb62ddc5778b370e6247ec6e28c63005e35fc634806d0ae6070c618850b097e1bd44fa8ebb03ee28b4531851d230e3fd435a95910b7e197c32d81b119324eec1568c88930317945cb8c0f17662f341a0938513d6121c62a820f25ee2c044c087312c8926065d98c550e36) (ReplayFast.packedGroup 6 0x1c7600b8b3f067229f45ad8f3f16960d2c19f8b3b16861c742e585cf0bb22d4c0cbc197169d1c7638e8b6b0672005c59f8823259a2d7a38ecf3f16960cfc5a1834b167629f45ad88cb00e601c40378053009e014481d871d16a646c41e18fe70e221edc5768a9f11211c7681d8f3f169629f45ad88cb0672005c59f8091012a198c3598a2d15da1ca438e8b4f2bb62d7a81dcf3f16960cfc5a1834b167629f45ad88cb0672005c59f807300e201bc0298091009e02540288b772f3e40ec5a986590d6628ac75d89b9156a03241988fe708021c44a9796910fdd40ee79f8b4b067e2d0c1a58b3b2362397c1ff92c11fb93cfe4108f3f16e5409e0fe8dcc9e7f0ce41db830b002e2cfc039807100de014c027805103fa10aa576cea115da434a5b1c8490f1529f600b8b3f14fa2cec1a58b4b1042208ca55864716e62d7c3cf9806832323841f981911aa52bb63db8b6294fb005c59f85a9818a39ec0fc928e802f005c5b785a906860d241a68b4316962cec5768b5314fa172c2e985cf23922d3c5ad93870ed529f65768b53002e2dbc53e806f00e20144039804f00a63f9c04880951e7e2d6c45886632c3e2d9c410884b16e53cfe00b8b6f0b520d346e9cb3b104244845b94aed802e2dbc2d4834d16760d0c5a183390452397c8f281db2b421e2a2d4c01716de16a4576878a8b5329f4037807100a201cc02780531fce005c5b7871916d622bc3db90d314c6297c7218da5042e20d42e592010dfa195c2d484870b822d4a576ca7d002e2dbc037807100a201cc02780531fce213c4258b4715be1f046e98b4b116636f41358aec9ba729f4028807300a601c4027806f1ba62d6c4258adf002e2dbc7f3884f168e38e45a187c1109a2d5c38c808f012256ec1a78dcd0162078c813898b1326085c6608dcf1be2080c19783330786032444c81070cae19b459d92bd16a52bb66e98b5b00de01c40288073009e014c7f3801716de1c64411883516be2bb48908b3a9ba729f4037807100a201cc02780531fce005c5b787191162374c4868a7f104620d45af85cb0bb21e8481d4dd394fa005c5b788b100de01c40288073009e014c7f387190126023c11e9027041e078c5a18dcd1696374cada83b1139e2d1c10b83cb1046381c6728b5f16ae54ac5b34dd380de01c40288073009e014c7f38093011e005c5b78719047a083c5a1902703c629f4458809106160c441a980b1167617746e988349b9b0edc9a94aed8bbe175c5a790c516a520264248b72849b0d3c404824d2fae071c9694a7d802e2dbcafb878b90422dca215c8232cb5005e3c58b5b24d6005c5b9878b16b623944268b5700de01c40288073009e014c7f3800d16d6045c5bb87b70c9210ac38a8093012a2d2cae4825516a61b2c576478b802e2dcc3c58927909a2d5a3c5c6a108562d3c037807100a201cc02780531fce005c5b9800d16d61c541148093012a12ec59d973716a617940938b4b2b9252b453487ff1096163a25dc04d0bfe13349f080f68857005c5b995f708562d6c037807100a201cc02780531fce005c5b9800d16d61c5444387b7116a434c52f821709762d7c2fd89270f1655045ab44bb80de01c40288073009e014c7f3801716e600345b587b70e2a434c52f821714c6390c1fd8e4f04062d0c79f911e8857005c5b9800d16d601cc038806f00a6013c0288117085618045bb965b109e049c4258e2716962b7c815880c802f01bc038805100e6013c0298fe7002e2dac38a8dcd16a612ec53e8601104a1b245af4a7d96d6217c5ad8a7d16ae214c4128e6b16bd29f694e809301220254316865914fa1d843ba8a1916bd12ee6e68b53002e2dac94e806f00e20144039804f00a63f9c38a885f045202445a784bb16b64644bc993f72f3d12ee037807100a201cc02780531fce124c049808f012a045c5bb87b721a609545318b571d76563423484ba9b9b005c5b5929d00de01c40288073009e014c7f387150126023c6e6823926ca045c8b18b7716961edc8698a5f042e1b2c4488b3b07860f441a38b432b9608f29b2cdcd04724d9475d801716d64a74037807100a201cc02780531fce1c5442f8229011e0254a808b770f6e20948698b5f14be395410b8b4f2322223cb8d84beaa032d6c00b8b6b253a01bc038805100e6013c0298fe70e2a217c1148093012a221cbcf862d2b724644a808a2d1d424bdc3ff55b99b9a08e49b2806f00e20144039804f00a6395411a536580de01c40288073009e014c7f3801716d61c54049808f06720d5411e820f16854bde428858ea3232d3c02692f69b9b005c5b5929d00de01c40288073009e014c7f387150126025453187ff0b1e1edc4288b7685971edc12a4017802e2d2c760805100a601bc0388073009e08d6412965a802f08a4207801706720d1c19d8b3b26ca2d0a00bd1fb045208d4adc940707220e5c1e18b47002e2d0c1e8885516ed005e6fd803f223e338c0ed82230a3a5194165838f10b605a400b4235a3f601bc038805100e6013c0298fe70126023c4e989cf0472085c8c887070e361c3c5a78b5f0bf62a5c5bb8dcd132a078c5a1820f04693736037807100a201cc02780531fce08a47dd8adf0a3637345a1451b86aa146a8c8c23912aa01bc038805100e6013c0298fe70126023c0489027047a078c101820f16860d54667830f0192)) (q (ReplayFast.packedGroup 6 0x2e547488c1e809f2fb47868c38805b15ec73b401f802e007c0188c9a802f0144027805300de01c403982cb16e6024c5ab802d002e2d3c8608234802f024c5ab810716de00b4ac684692f1202c42fb871d05962dcc2158b5300de01c40288073009e014c7f38017167e023c04880950926175425c89f912b6042406a878a805b041c5b7809305962dccbcf871d08562d4c016806f00e20144039804f00a63f9c00b8b3f012202545ad89110ba251b4b0f8197144e2d9c10b8a730f5e1edc5b5950f16960f2c42c8b4681271c741658b7308562d4c016806f00e20144039804f00a63f9c0838b6f002e2cfc048809501262d6c48892a90c5a17445a18e8f24fa2d3a049c10716de045c5bb8809002e2cfc049939116d5024e0838b6f022e2ddc00b8b3f06d6024a404c10716de005c59f87070e7e20223c5cb432f4a08d238ecb3b05962dcc2158b53005a01bc038805100e6013c0298fe7020e2dbc00b8b3f01221c743c58b77022e36545ad8b4f0b9a4fda3c5c71d020e2dbc00b8b3f06ea024c5b5873f1549024e1658b7300de01c40288073009e014c7f3810716de20940498b5f0e261e2a404c09316d51e2e54c8b4e8e3b041c5b7951316ad0b2e493842b16a600b4037807100a201cc02780531fce041c5b78017167e0b2c59d871d16ee045c4678b5b2d3217445a7929b15d91c761658b3b020e2dbc0068b6b08562d4c016806f00e20144039804f00a63f9c00b8b3f30ea024c5a787090bf6577c5af42cb820e2dbc0068b6b002e2cfc1ba85ff05962ddc049870710890b2e0838b6f0bfe005c59f88cf22b5024e2158b53005a01bc038805100e6013c0298fe701260254165442b802e2cfc0838b6f06d6041c5b78017167e01cc038806f00a6013c0288d55007a1ce411a8b72805b041c5b78017167e00b45b9800d16d657245a5837108562ddc45a8b5b0e3a2d4c2f58d1a8e3b01bc038805100e6013c0298fe7020e2dbc0168b73001a2dacae48b4b08562ddc45a8b5b10962b7c00b8b3f2f422d3c4268b57114a19b45a496a7167510ae404802d820e2dbc00b8b3f23f64a745a58b6b06e21cfc2158b5b115600b45bb442b820e2dbc00b8b3f23f62d2c94e8b6b0e7e0dc44234197812202544888f3d0fd5041e028805300de01c4039804f0856005c59f810713fa005c59f8b4f03fa22f45b5806f00e20144039804f00a63f9c38881071176065c38e912b0dea0924234878b2816440a3c5c017167e07f4ac3830e820f005c59f810716960d8c0fe8821061e570c5b94107917a2dac45d81970406041c5a1871d012602443c58b47078a5ef4769478b96c61e7c3c54b63802e2cfc0fe93bf018e343c3c548bd917a005c0018b3e914f1e5468e903484b70b4c5b841979ba6096c4528017167e3cfc45d8b6b032e2d6c5b18b771166229c5a582fb19d93cfe039807100de014c027805108553a068ba859e9ba70144029806f00e201cc0278017167e431412d88bb16d5096e79f8b5b1d022d3c12d85df1ba53ad62c0800e9a97191c87d4b7991c236ba12dc06f00e20144039804f00a63f9c0838b431a962dac8698b7916ee21545a38eb507860f1412d8b4a9d6b041c5a18f3f16b62de45bb903b16a61a0c7408b4f0e2e0254047871d106a29fc4fa84bf090e29dc6488eb5063d2de66a58b6b1d022d3c38b8095011e1c7441a8a7f13ea12fc541891b14ee324410b8107168646445a5825b07862de44485191820e2d0c38e809301220f44212425b9d023cfc5ad8017167e29bc17d804b06c6096a869c06f00e20144039804f00a63f9c6a58b6b002e2cfc862c7350855352e7408b4f0e2e1c7441a8a7f1d42434c6a587b116ee21445b3503b9d022d3c38e807300e201bc029804f00a2169c2e98fe70e2e502ca7e4ff78bf2611279fc1071686005c59f8091012a3cfc488882110464aa45b98b5f167607f40628ea29e7f3a045a785d90e3a005c59f808f01222d4c410882316e62d7c0fe87a125922cec75180b1018e04449738d0f12ae2dac37a89f50e524d1a751c7a10b46120c898831096db0bec5b64e81802e2cfc4118d0516bd0076740801d0f3634725b6c36f16d9352e38e8093012a1c5c41a8a7f0f6e3a8a5bcc6fb06392bb65ad865928d922f63ca878a832f22f44589612820f041c00b8b3f104660ec0fe8b5e820f005c59f882316be29f438e8b3b0122023c0838017167e208c5af9549016204446e78a8112ae27d40cb8b5b00e601c40378053009e02540288b4f1fce1c5c72884c11042231c2348b731a962daa488c6590cc65e7a0cbcb3b002e2cfc039807100de014c0278051032e24442158a7d86a2576a488cb3b169e041c38e8017167e023c039807100de014c048804f00a23f9c38b952f13f2256c0888823016255245af4197820e1c74047807300e201bc0298091009e025402885e11402065c3408b650b82170c5a7848701923f9c38b84bf1fee043a0cbc1070e3a005c59f808f0122003c94c821f07fe0f0c9568d1316ee2d2c06488b3280e46540874107802e2cfc1a8871d011e02442e58197167617742ef85d716b62d3c5a98a0116ca003c5bc9299043e0ffc1e192ad1a262ddc5a580c91166501c4e98955020e02c42cf90cd061e45ac1864197802e2cfc0cb8b530b9e16a45ad41978b96005c59f835112222d6c99485d9032d) (q (ReplayFast.packedGroup 6 0x249c2ce49b1a17a17d48264911864a222e0fb9340864b0a4c45281f303b607dc0f78019022e0234192840500fa351402689b1144a5da4488919930c222b45f58bf117024d345f3866d111647b2512c8a50bd6210c18389f9a17a450a4d8d4dd2b1a17dc493d1a309092446667911f257e2bc2192c117011a2294006884f109a0b24192966b12221d1cb3495952aae3d5cb3a934d116e22f2488c8a50c02193c425800d0a5a210c1818910864b193c425800d1cb623442f5832506061d1c488c8851c1e59cc3d348bdb0e22eb461585d50cda38da149c293117a5a7462948bd852611b68a5800d229e313a20cd74918010a4e01880172296242c42981f703de078c0e8885510a221241648911132622f45fc8c2f17622bac624959f18b6249c1e2870f041e0cec4d789b3268a268448682930f8a1f0c11b8419070a0e0c09c8133026e1d44644846d0dc922f60fb88bc9223452c48588a503b62442200cccf223e10040794993977e2edc46688c5178e00345e54927a29628d464888a503b607bc48588492b3e24466678355065e3e842008d4f01e5234642088430bde1d1a45ed4c5118a4bfa45dc21719223c4451f489f98de317c6288baf18ce2f243db820f07b64182404cf530cba559a161d01117610a5e16182968f171e2c1d990128f1717f4062928708fa168225cc8251761041e340954a812b07fc8a486f480bb1ca46fc403794c6387201ac2f90c9d00c60188b22806752b44c940318062041c04a8b13006a00cc7f48d4f0e0e0ce49108a45136e0c841aa8b028063041c04a8b13006200dc597882110462ccc58f87a102be4b245878afb0e2e177c9108a43143e12f4234805c85970d641f98fd0846b1a44a674107820e2cbc11a82cb11da1e2a165cb1b09720b2c58f8107165e025458985e320721e843c544b9913e12e40838b2f161e17647ce880913dd227e0838b2f046a2cac475878a908f0d8c4d4873503fa0ed465844b9846a041c59787070e221c5c38c870b16562c3c57f8b1f03fa0d8c4d492850f2e3cd211ac107165e08d45998823163e12e438387110e2e1c645958b0f1a4a2bfa25ccb0b020e2cbc25c8b03067e00d401980370e0b227c38044b9846a2ccc5858107165e02545898035006212e43828aff0e3222ec4688847165522ee11a8b331176213c58348bb820e2cdc597870515fe1c6411a8b331616229401b83cb2c4a212c593470585962c7c11a8b3303fa21d4a4044b996162cbc1a5834915f64b1c57f42cb820e208c59742358e0a041e0838b1f097208d459b8107163e00d441287b707f62ccc65088e7109e2a7c58597f9160d08d60838b1f119e08d2083d59715fe00d401b81071666003446788e7109e2cac59b8b0b160e1edc38a89b12ff1041eacb8aff006a00c40838b3711ae236c5958b0b0e2a0b2c57d8347108f38ac4c5880999824882165d597022e0254589957d009a039a083d59715fe229404a8b13006a00c401b8107163623bc4798b2b16161edc38a8703148a32840828a9f1c5622441a3833b07862bec8d88b02820f02545898107162e544c2f28afb05965b9441c94d924aa556cc1542cb812a2c4c2f28035006600dc6aa899506720d9c5818b0b07a20c8c4d98e471942274c6dd8b3d164e065e42c82c8820f229404a8b13006a00cc32e85e5020e35544ca833906ce2c0c58583d11b6d041e01a80370e0e1cc459587b71d1102560198037032e2c5c04a82cb166e211c40481170b6e2c6c4dc8a2b020e229446788d716662cac3168e4d0e2a2c3c2bd8afe820f211c04a8107163e1c243878b2b1d9e2bfa083c197162e00cc01b8847101216dc50a89b712b60b2c59b8117163602540838031107e172c45d8aff0e2a1c6c5958b0f2b822bec4f59695161522ee42083392c5a2dd2423cb2f0f160b2c4248b36859702540cb8b17006a00cc01b866d0b6e28446508dbb164e0b2c59787110e2e1c2c5958b0f163e1e0c74d42cb806e065c58b80330cda16dc5088ca105962cac0068b33104a065c58b8033006e19b42db8a11194200d46dd8b27012a2c7c0e18a19161e578438d8afe812b065c58b8035006600dc04a8b2f101244e42db48098cda1964046811716351e2e4108b32832f065c4268b328e3b25d42d74197832e1c164108b2e832f214c59b8107006a00c401b81970bee563431c84690e0a2cac3db93b315f61c743818a43143e21345998825163e40e458785d509791c763848713163e40e458747058bee33320cbc853166e00d401b8197142232846dd8857164d0b2e01a80370e09065e4298b371636198c01980370b6d041e0838b2f05962c7c0cb84b99656003411ac8251665065e01b80350e0e0b2c58f8701148625d40838b2f0066065c58d8117166e2094599884d0469065e01b80350e0e1c045218975143e041c5978033032e57942db85d10cb22bec58b836d2a0d10ae45a888e8597041c5978707006a00dc398873716560b2c58d8a25032d0b2e0838b2f0e622cac39c8707006a00cc01b811719ee1edc3818a4312ea5e3c11acb170cda16da0cbcb0f0b9a3e72083c707012b00d40198037227602544118b1e812b175c57d85d3161e172c049c48118fd024630a837d1125023e0a180ae80e72fb461c8ba526ae38aa038c741241101be615800d1859014ea248c1e80a330f46178bf91796) (ReplayFast.packedGroup 6 0xc44185807f0b32604410184490cae19fc33e9455001e2a74110821b1c8640ac6bc882106ce5c82224c6391f3a14142a780870da21b4c2248e949f3b18e48e34d238b1e348a7cdc0c71d453e563cb86f69f232e2c2eb8c148a2b07dc28a4dc98e1a31426cdc0d52525348ea5a8c5896e354a4b314515aa521bca215cca1153e317c3db851518761ac421545158dba328454f8a43143e317c3db8c1d110e2dc46169529109a4ac44489179191e2d0c5e489e1069e47d4a6e86392182490c5c994371af2302c5d78493008625cc25f84690a2a168c238845700fd2dc662f87b7110e19b4bab8899114a4ac41e183db076e2f241a78dcd065e11340fe81ff25112d1e199833104063722523c8df07e6228a4b0c7730ee22482358cc3b183a525432c8853185913be3b287e712c22b9c490892d04ca13bc691857314c2302ca198b4716d62ebc5fb83632bb64cca0adc84918ce213c5f086a11a8630b43f3896115ce26845248a470eb240343ae8c0b0ed213ac4478a9f15423a8448a815b0c5e183c59f838a82b715cc7fa86b102b604dc099805b96e2016a0adc3890716056c59f4d2394921d943ac4a478d4221246a18c6713ff04bc62841b196ae06c2277c765148e1fea0d8cb3f112e2a6c4d0838a825f1f9c61d8d3312c23c5c54e8e431cce121c54f8ea1153629244d187b3110e30b4258812f188e4bbc3b192e3195e40143dc944109da0a0c7c881b10bc617020d8c8870fce04bc977884f17c230ec69989611cae3c5c54d8a490f66311c65781d7185a4b8c2768763153a390c54f8ea10f7254544d18ae703622c9c3149508825f1f9c61d8d3312c23c5c54e8e431cce26e472b82030f66221c616812f183a13bc5d7856b17262b84b9c95cd1a462f222b5c73b310513be61d8d331e2e2a7472187b30fce258460e95f52922221c85b92d90362086624094e6836330745738b9315c23334ae6412f890e221c24098870bc6334c39d85c103422ebc34d820f0aa62f2426d8d290091001e69987b30fce2584101885b025e3a843fe8a4d000e1d62097cbe1153e366c704889717ee2f241e1953e800f0ac442d8be10ad61ecc3f38d3312c2075c131812f153a2a6c7218a490eae001c22e974e800f1ecc52487570d56216c5f0860b0ae215ac6328d3315ce001c31484ef10de27fc1cd805e825f382444b8f1707be086467a8930800f216c5f0860b0ae6302c2b8856b0f662b9c524875709de54244ff89bb1726017c07e80071686032c05981b1025e24d449c4f918cae30ec573884d109e30b434a8be10b4e126c4f3907b165d0c5e03f85991f22067c18b4f91801e01e416698109efb2fbc8dd8c329eaf308c8ac8bea9e7f1cc4a854da98f6e36a47fa4f35921224c2783d40f182d3c065838bfc9b930f0c6e44d018cda34045ff9577170d0a2614482ea9dd724044904eaf988a00346244ea7925a2482748c33b19393a26107833b2379384645b87b7041e0cec77592233066416a707d577180536865d08da117462ea45d68b7b30ea2e7a25cc4b9174d374e6028c17184e2e3406a85d51ec93726a1c86fe9b731a746174db7841e41726d0cbad11522ec26c2cbb111562e92692d5771869322e06a83410645005e00b8c8a99ef005c810405b802e3e42018c031002e016a509c031002e284a676c031002e3c1a37cc0170df1333601880172be132de0188017232d22560188017112912be0188017095d32ae018801722011eee01880170f75326e01880172f01238e00b803111c5152e00b80310a9506ee01880170375326600b96f094d700c45354c93802e3a9a646c0312db504f601880170279322601880172e1104ee00b803102752dde018801729bd2d66018801716b1054e018801702a507a600b81e896eb00c46e44b738062005c6dc4b718062005cafc4b6f802e3e6a4a7c017129d0b9e00b82e696d700c400b8cb685d700c41754b678062005ca1f4b63806238421fec01700620ff25afc01700623e521f3c01700620f9a5adc01700624b825abc031002e324a5a9c031002e463a1d0c01707412d4601880171b092d3e01891d8831b00c40c643cf802e00c41e74b4b8062005c8454b47806240625a1c031002e418a59fc01700623e920dbc031036d2cee0188f7c800f00c400349058062241259bc01700623f0a484c031121124060188900966700c400b8c88926300c400b8930925b005c018892c81fb00c400b80fc80ef00c400b8076921f005c4874929802e24a202fc01700bd249600b8924965f005c64c4921802e2482595c01716a12c9e01880171b412c8e00b8c8c963f0a9c8f94b1b98a6307c6069007172a2c5e06a8eae9627073c6554b0f8682181a0e7cbed039e2fa2585c47b028658d2583cbe723762e0a581c71b0529245e38d820f122e36d4249976895ff172c9098ae095f75afc7f18ba691171d7c29296b6864b02243ec8581293d0a4e192829311152bc63ed91469223206c4a382fc85270c945788911064a0a4c0f981f703de2bec3a497b92fd92bee14981f3136128d61078bb092230c944888a3515e321249554a35914a2444426829303e642f419281db03ee0064424884f224226c4a1b8a250f3622141818a3515db0ccc578832e946b28d456f8c2d183a2f245f08b933032319a56fc8b3266d28d673f8bf6944b42f478090be924f))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c2e5d38b191c3928860d68b6a93cf212c6214927910e208c5ec8c1507461d8456b808f109621e462184ed09d61fe45c58f91124e031c4c28c45203e22bc70b8f65153629243ac89c784ca099c666492790460e8c43c87f91716212c6218bd90b460c4429882a7124e26c461985772b764fc45e08e37174d249e6018b4d18811fe606295090b460c449d48637a3861276153801904010e8e047860b1046213c4248c4b0c6e606c24e8c33074622c4062950918061fe41b4835306ca2bec7888e7f04d644623fcc8231092312c4258c43061a34b41c8854281af248459f838b04ca099c49680d712011276047860b104621246258637303630544258c4309d213ac276884f17b22b5cc03912117de150c5c58f91116642341c88c99153a40d44f389b91b4a3114796924f0e521c4424e463790462124625884b1886213c9648b8b0746601c2f08bef284a167445986370cae170424384610ff223a405f89268ff320a46379625188118de4118bef0696212462588b30d42023c4258c4309d213ac5ec8ad7104220a48468a9d15362a7c6d289a31d42150c1c88393072a326481a805f140e311480f8a2118de18dc72886150aea04dc5b587fe8a87208c5ec8bef1166423454d89a31342509456b808f0ff2150a1d1c8231716023c4258c4309d213ac4248c4b109e2f6456b860b104230ccae88b0d116215dc20783b7110a23ac622901f1c2e2a6c4d089a3149241ecbf7890f167e271c1d1880f870a1fe61c1860f164d15de458808f09d213ac4118bd915ae2fbca12834b036a381c54e8a9b15422a8c6d289a1122a246c41a86af0d661084212860f072632643fc838b134e281c13282e90e5e15da3d4c5fd0b4916464148da518de20d22a8cc45186620a49648b8b161a06d41a5910f18065b2c48e861e8a2b06d41a591a11ca1023e047884d0a29150e5ec8bef284a0e14800908c8a2b1454047882309ca30943d084c90906150c89888a5110913263d0859d0b46031cb1a86f503fe07dc184806d00fe221429a8fab101e132436685510b21150e0478515104630943d0884f17aa12042418bff2262212c442924b1852150c036963503fe1c1c751830b018a166419c8b871ca2177c53b8a81042e373c3d48c2b2006466c5de834f30411ea675180c50162213c47588e925ce3b9a2a1c823184a023c3d084832262212c6148515249622142408bff109e2f540a880c71f36167c18681fd0b960ce45d1892f0e5e29fc53b8ea1042e150c47598210d873394613454398522b3c61595671c2e5bdc8cd907f0a862cfa28ac08f1046213461284738f421072181c6ed0b4505ae42690f4811f208c410882909ca31246178853011e11cc0b592b10a421e949e196330dda32e20b5c821105211cca6e8b951046312427287a9011e0c0c74c8c0d0bbe012c42b8c5b0ec2214c99d816b11222a7454d8a9f154626e46d28a491d42246c3ac851518c21ca4a588e510ffa07f4a9483391e511456410882929ba2e544118c4906063a6460685df0d42215c62d885326761f9c3d28797018e4f0cb19885b0dda14f45f1830f233e48b4132826306221b0419c892d07222fe449789a505d2107a0b5c85718b6214c272816a88e713943d4808f060620844118c4910ae316c414885326764cf4239816ba75a1d543d28797018e4f0c37693bf06222f8c1c8816b0706189c4d08657306911ce414885326764cf44108c3d0606208c62488570ec2224454e8a9f154626e46d28ea1123611cc3d28797018e4f0c42d859f09021bb45f185cb181a0c3c18886c106720e445fc892f16822ec471e8b9488e720a4429933b267a208461e88231892318402e8c0d20721204a8490a12a52172c2d18c1f264a5b742d78a7d0a2a2b34243804908e601fa181c8211046312442b8c5b0ec220a4429933b0c7214cc3228c3d267a1e9463093ad23362a7c750805d181a1204759408f9f3a023c41488211046312431395fd03ee605ca6c8b0a811f1ea44108823189220a432b8f9d1f4a57f40fe8bb1011e0c0c0638d5a860720a4429933b1042208c624859f0b46172c2408483181a01b47bd852117f2224c1a490ce811f07dc18383030b3e168c240848308f601b40a1808f02f616ec08d86c30c113e964148821104631240338d5a9f3b20844118c4924aa07fcafe47a99052214c99d8821104631243d4885b284250c41a78f7b1ab754a4b1a47a99f3a216c4148853267620844118c4910ae316c7d287a5275a31849008a9d13720f0ca1094311f861ea4320859d1ab6172c69a80c90b765b7a3d4c7a9054e4d527e1c5310dda4d527cec82910a64cec410882318923e747d2c069018e4f0c42d86ed0d8250827cec6571052214c99d8821104631243d28d5b8786214c42d942128620d3c69a8d5b0c4e18e403088f7307d2dc64278bd48a9f57442f08c148a7b307c2f08c3c88e3143c23844498f6e14f44478a9d1536390c52486fd0a823d4210dc2a7053a0aa403590c110a6215ca6e8b7108f60c44185859900fe11240f086570cfe19f4101800f043635e42a7931327be4cea2a7d0c1053a0a9c5b8847b05520c4403f885703c201aca6e830b0b32112433f867d001e086c6bc82210406195c19c94130a9e515454e8e471c860c7437f8bc296e356345b8454fa9ba0a9c14e82a900d6430442b885308f6) (ReplayFast.packedGroup 6 0x58d40fb90350e960c2cbcc948104a25904155911704da4b52052c05d10521a84052815f26c62ca43d092c882bf172c3d09038814b017404784e5014a057a1d0c4a31f55057e0af83a102c31e844c4415f8f421a8430588a508e6213c26484690902120c23d884b109215dc964816111d61544a55834f02be107453f8a7713ea085c31b87290ae613043c28b9700862eca3c2c60b0cba2024447463798c62024a75441d8aa20ce420e863682bf3024b008c0f02be301a0b0c7a1259221d4424884b109e22943508829001623fc97394f70f0a29fc53b8a81150636944fa82171b9e246c3c881612c02303c8468bd082c31a8439787a718ba2f945cb81b5008625cc80489eb0222121c25a80c9016202842e28657062205840f1826305be0e4c76389648f4f19746c147919766381c5cd4785906a1e1449790368f0b301438c8b9e8aef11cc42484c90902213c452882918423e245e98bfd0aee002c47f908d25ce2a745d08da5069224ba2bbc473109230844258c19099211ec45288eb1836057e79b841c814b1a8402e808f105213942d38659014a391c4dc8da50b5e121c7d5815f08e622942648481090615dc20788eb0aa21074a55906d067218de4978bac8aef20a40af88751092212c239884f114a002c47f92e70aee0ce489e94f68aef20a441a8707311218243b58463125e155a20ec7a10aa2107419c8363099220d424096f482bf1e840af89ed294d15461db8d2d2e1a0c2a2a1c4e92fde2c9c1d1c60f01ad029604786590d4201742728a9d014a48442d388290f420edc424884b083a221442784c9114a23ac240848308f652ac80986090b3e02c403f936b1ea6303c5d98b971b362f32052c05d09ca02941d0d13109061e7c26440a5811e029431488cb153a1964350805d083a212c2078829110a213c42488ff25ce360c74d8c0f17660d244978a770b56358c62a40a591962a74515808f0cb2017435781b5014a213c5bf908d10922e5a052c8cb1456196435781a71436185409680a48517120c29a40a58f42359c06284831d4644c40ff948880bb023c30588231052017432485771f320e840528a9d0aa1029642488230aee3054047860b00ba19247cc8c6b137216bc22e8e47074231141d18c3305162fbc4658ee505021944898862915ae312c2a1884b15362a8462189a3122a13a430a914514ce029460181a703661fbc490876b174e240492c8bc08747208c02e864918660a2c5f788cb0aee31ac047860b1f3218a45c583a3069628ac1d085908517017432488230aee31ac047860b1f3230cc77282810ca218a456b8829051631144638637171621243c28c4a8c6f01743289131202515de411805d0c9230cc77282810ca218a4047860b10520e8462286370aee21246258791018a4b3c96395bb18065b2c5d38bc10686153a3c8c823186631144638ad710522e2c58687858f0a52ac5d38b191bd91e1653b8a81042e245415f95eb191915de32485768c6f208c1d0805d0c923b9432891310c52023c30584c30aef2124ae844c390462fbc6228829098615462a18b4c8a9f231c73285d91239150e4118c33188a231c70b89e68987208c61988c715362a844d189150c2a39941d1812d180603148d28475062207cc79d43a398662e2c5868e528743208c1458bef00ba19246198849189622c4047860b2ba21f9c77282810c522b5c410884b109e310c5ec84e90a8642341ca8a9b1242017c4d18a4914ae18545938781026e2d4c3ac428b904601743248c331092312c458808f0c1657443f38ee5050219448988ad705f223ac425884f188652ac8098bd909d613a45d38b8b161a111c1a6834f1782382454e8a9b1542391c6d289a3122a1f4c497907b04162d8a02ec08f0c160e8c493828b00ba1e6c4c280c70b3e1b049f885a30bc618da02ec8231092312c9648b8b188a22bc1d0805d0b9620c458685df0b3a212c6018531109e26c4a5582a71b9a528a1d0c5a70cae57442a788ed0b3a1b4429897990986170202ec8231092312c62288af25922e2c414805d0bc2212c2ce8c6f188614c470b94ab153a2e9c6d28dec80bb208c4248c4b188a22bc1db876118660e845e095bb26a6031c153879100da310c80f910f1c2e300c54f8ea100b90e864118849189631149648b8b068a0e845298c408743208c4248c4b07b6213c5ec428b9092208c5f7828b188a23242a88bc11ab6249c9648b8b06960e8c3b08ad7011e312c1e889591c962a7454d8aa11546391c6d28a49122a246c18f83e3019a0e842f096330f22310c80f84ed09d61d6415b81d71e690e864648b8b069630cc58681b52c8620d2145c8230aa22f046ad892725922e2c5f7834b07462b5c0478821105226143c297b9109205446218c33161a52fc62584e9036a15dc1e883792f6a1084212828b074115466ad8823124e4b245c583a31092312c2a887852f72310c6198b0d109e15da2a8c82317de212462588b3105215448988c4518961d8442587a7203e223c1538a9f29023a845854551904631144648531144615426adc823124e4b241d1808f0c16356c42486570b4e57442a791430b3a28042e08e9508c21b4c26191c29ab7023c32b8823124e4b242d383a30c16212443895d10a9e450c2e186d50326445a493c08f0c16208c414892730362d32493c84f1052249c5a6c8492671)) (q (ReplayFast.packedGroup 6 0x208c6248aeb09ca078c0ff81f7217a4ecc5ca85df194e52c453f8ea113ea5b243fe87fb05c215942868539055e11a4241847b12e64a14036807f013e11740a8920d15e6081c5e542af8b46031c8a0853500d90a8e02e882118c22ec43508187181a208c6248aeb011e13b427584e90546078c0ff81f7217a4ecc5ca85df194e52c453c8a7f14923a843ac87fd2dee0abc0eb84cb0b3a168c29e80b1199a0492265c48308f601b404f81511dd50a8e3a6805d1042061c15185cb0aed0a8e151805d1042061c60686e91602132a374c8211046312424186e90f0a2f2cc1d8b950bbe52c2374ca7f0dd23a8403696c9018e1b023c2c82117620d0c4118c49090631847288b95018a0c4436093bf07222fe4b6496c517c51ba66308a7914fe292475087592d921ff412f92852dc50a8e04784ed0e9a061c410882300ba3124575960d0dd2120c23d806d05020aa414e8311016203142cc807f024a2e5415181d130222f2c10180cd194e24044bc81ea8dd31d3402e960d1042061c60684dd099615de2f085f9296229fc65094008997208402e8187181a137463082a309962f2a26ec5d30bbe307c6fb8b948997208402e8bb10686061c606892f14fe3284a908c52854720845d88c0d10463124c1d8b950bbe0d344978a7f1d425b249aa823380d64a5a0c3c82110460174624808f09ca120426587610546061c2fa8fd90e0e1ba4399873b18fe31846298041291e2ec45ca804918b613ac27482330bae52c453f887d1d4232845e596c91cce4d54243898e846720844118c490bea3f6439d8bb10dd2120463f8b95069a1ccc020960d18b6523c6298c610e0e1a843b084b1183e168494b83a100d60a7403f91f33022080cb7e8a3d148a390c52489b714c61d64b6487fd0ff60abc1a785751796281464e8321031224b20c3c2a309961d84410882300ba3124240808f0c1630f40c38fd90e0e1ba4399873b0082523c62d823329ca031418880610b4908ce5d88c5318c229fc53b8ea11942085cb649521192a3dac5e5820302b9061e02e8821187a0a8c265882318921204047860b0b96178c2fe8c1f3102061c1198a7d176215dcc3584dd0e5631842d180c70f4913760248761090252c453f8a7715023a842d5891525961acc243856509ba1cccb648041291d15de4108bb11052208c624834f1ef645043d28c5b18c21caca588a77042e16ac3ef8ab515264cea119c821172a307c4118c4917965b741a280d5142a25d44ad89b715020c8441a87070b4602c408686f3046615460fe8bb0830f023c305805d1042178cc408c1f0bfa172c61e82a30996208c62484e50c5214cc2cb80610caa05440b6855125be48347bb81868aa3208461e8823189261ac5338a2b13720c449658ab503ee13220c3c82100ba2e5460f88231892023c96f8bb1241a2f2cb6e80d5141a28544dc89751346256c4db8a2b1502185418f911506421ab441a8187046614e40868b33014642ca151c4cb1042208c02e8c49090220a4047860b105620bc15185a30b4218a403085e30bea17f4979934f27da62043c192df18b62ec442a84ed09d62f8c9068821172a307c5758bcb2dba03545068a151342268c4db8615063e0df6190813702720df41038c9a8547229406387a525624fec97985f5018e1e948a080c5172a3f6474c929718a6523c374873b0c8e0184151935517620fdc5e5910d041e393c6978a4522fe307a265c8211046017462484811052132c2a885770c6f031caac806c8aef12042d085f51d364bca2a8c06b09023a6c97985f5217a1672265c82100ba208c6248c5313fa2ec438c8481011e13942a8806900d615dc0fb87d5183e18dc062807f172a257c7d585d7090e132ca58929714ee30f42d592ca8c6f20840358823189227f4240860b0aee07dc3ea8c1f18a62ec438c85a30b4218a432385cb0bfa30f4c4094b114f229dc4d185ab0c2a4b2c55a812d099115de410882319c231222a8c821104601746248481011e139437a88211046312462989fd17621c6424081ff03ee01b43ea80c71602307c2d185cb0bea17f40b68c3d296229dc2d592cb156a132624380c91f5602ba052c3c9026e41d4962405d89ca01740528481083b11cc26440a580ba139423984c9090644c40b088a500ba139423984c9090644c40b087a11092212c23d884f0aee029431b980711d652ac2a88bd7180210741a793b914ed18de02e84e508e6132424191311092212c23d84690aee0294005863718ba303c61f9121206a2e5c631834b0e5220d453f8a81121a27d46508dcf0f0a07f48958f9b06160c4462a970b00da094403f8599052a399c1558c21090e09b496b85c08f0b303c6318729172e0d2c89888231766010c6be8e2b03c6074c7cd831100da02c41408fb88c6f017400584e508e6132424191311096213c2bb80a5011e18dc81a92e7186e2f5c6008ba507960d244978a7914ee268410b8dbd211a1d54308838a8c6f002c23984c9090644c40b08849105223fc8908637153a36943f794f70f0a20d4b668c088fdf07f4a408c6c8f0b53dc41a892f0e522eb231bc473109220a426484832262058447f91211096504c44786572382002c6de87a1109e13245e98ef717ae5c4c24191432f322804976457780ba057e2e588290f42484c685859d0b3e2ca4a1b8483018e01fc8988d0f00da) (ReplayFast.packedGroup 6 0x1744118c49030e00c441681d317620ffc047852110a2316c27684eb217a1bdc415c17f0b451bde85e93b3172a2ec43508469090601b4063963313f214f46298c0d15d6534c4b989ef198216ac38085b30052033c59543ff914a3034035806703fe1e64c1d9355172a148462980430dea11a4b0486f707fe206cabf859b0b3244921ffcc0d0aca160426089ef0b560a3c8a388a30cae5112147c3ff051d1bde5ca87af100a0a8c20ac5e1225d0a8e6068c1f29a62c0c20a897283a7061c410882300ba312441481fd03a60d44c1d8ab124861cd495893fb310a1fc4661819107e6499c3f0807f2c763a5a0e9c82900ba20844118c4903fa20b43508187181a023c5e58041217a16a45ca86f703a6120c03694ab018e2fe41889143277e0e4460f8be30546573c1e286fb935e18447ea46f79042208c624882918c24feca5583630906538c2f88c5b18a603542378eab1b590106033806b03fa2294a5585a927f6012c39a87a505ee07d412b9189102d00c6350805d1042061c6068823189220a4047803103fa0104241847b29562fe42d48b950096177c1a5883514f229fc53b89a11942085c64885ab0dee14f460f9633252e1becaa48311277e55fc5e5839117c6474c1e28de504060e1406482570c2234bc39a948d26751bee140805d104252ac5fc8823189207f4575808f00fe07443748bcb0df620acc08943504be09cc5f18c5b078a13b42748b57071520ae101824918a658249e3948f0dfd1bee8fc945923a6080ca8c46f780ba2084a558bf9172a0d2c0c3804b104631240fe82a30162031c03f806d03a2029c374d48106a2137610e9518814f169c02e8821030e30345ca85df15d6023c5e596dd01aa184488a9113014e242467642a383fa55249df8bcb1bce2f8a020c05d1042208c624803103fa1bd402e882109ca208c624803103a631846298187181a13740fe86a1011e182c0208c5b09d60a8c2f8846f148632844ba8a7f106a0ce46408821181a314c6d680c90926169c5ca98771dde493c5e587f1242117c6410853d0b390a8e41088231892074c020948f18b6318462984dd03fa1a8429990bd00c249ec14e8bcb054603145ca83451ca229fc6508c952986080c24398110f090a8e41088231892314c0fe8aeb25be1fd49df8bf916e62f8a0e9c1fd0e6a1bca052c0610b4500c602e88211046312427280a5006205fc0e987990fed074e41088231892168caac90bc82a71e5c323815282ff031c3d286f503fe42f403681538b0e14d2018c82100ba2ec40c38c0d08d2054c01880b1018a16640928b952962032453f89f518a625cc68a94d2806302940a9882900ba20844118c49090611a43f38187009a2ec43508c0d15d6023c0bf8b952962010c1a68a7f14ee2a04541890d13ea16ac6e7891b201225cc28685390af228145038a091286074c9df86c117c62fe41518281165e00c40d78c532676043c8ee94d285472bac4fc806d183e0544014805f125a0f1c11f41d39042208c624847b09062ec460681e303fe07dc65385f113f201b404f82b1183e054405a94e1125905fe4108823189217e40bf81ff251d05fe4108bb130764efc18886c1179647a45f1839117f224bc1e28a771506324448d8de5233a10820a9c05d1042208c624848317621a840c38c0d0b9620cc2ef8b9524262604062835306ca42f45e58bf903fe4efc1888c5317c60e44acf942b078a2a144d78e470a820b644d089d3070a054c21040a5904201745d88187181a208c62484e518c20a8c3d786e903a6120c05285cb0bbe2e549098981018a60ec1b290bd277e0c445e58bf905522f8c1c8829b05ca1d7c553875518b50296414805d1042208c62481d3090611a42728187181a2ec463082a30dd2151404780a5018a031ca58817f0ded0296410830f277e1b04188833917c62fe41c8892f014a0b9453f8a83121a27d448d9153258a2f2c1e3983b12622e5467a804312e63f3c37d8e2a83a7139402e8821030e30345d88c6105461ba426e81d3125e52c419c8c8083a720a4410882300ba31240c384e5181a2ec463082a30dd20abc26e808f14fe29dc540890d13ea32442d58dcf02fe0c3c0e988098bf216820e9c05d0d421fd419c8821030e303426e854518c22ec4411808f172a010c15e87ef0be208f40e98029166625ec0f582810fef42f42d147f5904214f42d047ef80ba20840c38c0d00860ce42a288230fea0b9426084bf24221164238834f13be2f2c4969051231505fe5408dcf14fe27d4486854518c22ec46068c4915d602c406280c7024a2e548a080c900860d3462d82bd022213a49d687b102fe34bc5998931183e278467a80d51e661fd47e746e99042208c62481e303fe07dc85e93b3172a177c021834d1ca229fc48689f50be21fd43f742a380ba20846308bb1030e30344118c4909ca0a8c37481e303fe07dc85e93b3172a177c021834d1ca229fc48689f50be21fdc3f7c4c1097e11a424385a30f0b3eac03f46f78e9658d2374c05d1042208c6248829030e1d84874457792fa2492157c74b0ded0a8e410805d030e208c62482a318b60abc2bb86f52016450485e80c70b4515de41088231892303441485770f1e1d2cb6c45779042208c6248483176201b4063830f13f21b0419c8c1f2d92174cb378a62855f017441082a318b631845d88187181a))) (q (q (ReplayFast.packedGroup 6 0x2ec40db8c5283a7150429c84be837720844118c4903fa0d8c5fc8a7b0c52168c24193bf17c60c441e283910a2906de02e8821030e30340188c3d0bb2029c0508bcb01be2e541a288351502373c53b8c9114fe32844fa890d105208a4021820f193a393c1bb90ff194e0c8411e818905661fbc207828882e7049402e8821011e00c461e80df172a02845e58187181a17640538345106a29dc2d59739183e2a0c48d8a81122a373c6488a7f1942208c62486570c1a314c0b98bb1041e3dcc75b832082e7012c5ca8c3d181a07f41b18bf930d63c240098735096a1c04101825705ae109c1c88310824b017441080df172a02845e58187014e208c624830f03c607f41618ca68247251449240df904201740508bcb1046312406280df06720d0c2a8830e81bf01744108187181a00c461e85d9014e20d453b85ab011e182c09180df2889048e0628821104631248d285e72592120c23d8d410caa0da41948173009a07dc071812281bf031441088231892182c32b9881234a179c964848308f6170c32a80e303ee0ca2050c0a700ba20840c38c0d006230f42ec88231892023c305812517f2028463080df018a0ffcaa4988129762ec206fcbf9187a17645ca986b069620d4540891528de183430f40a180ba208404781870062029c0928bf9062a303461e85d910463124575818117620d2441a8a7f14ee2a04541890d13ea16ac6e78915123606ec0e985a707fe2e54c35804313d6044405880a101be25cc2608541096a143432b8693036e57ac1568941128a24944969051047d037e234845b08e2168c4ef862912924b6c06f43ff818a0d4c2f38d4083a7303461e85d90c166204a2241bb80ba20840c38c0d006230f42ec80a7011e04945fc8829104631240c08bb1069220d454089151b9e29dc2d582170c164cecbbf8ed7057e34f444783c30a8a24b44a081b706a63f44a2241b7987a2e54c3580432bd65f320c0c73502ff0d449214125905220846068c3d0bb2208c624860b081e0d3c7bd81a509060494aa4920d061e0e940f18be30b4618a40dd817f26765dfc0c08b9529ca329c53b8203042e0cbc1e18d3c830330346298a0b01f237dc60f94452fa63a3c4fb8a0d0f9a06044d1907b036d06ee4148821104631241a78f7b034a049424185a30c5248341d28be3061e078caa48bb1062a303461e85d90c163184b8b81bb26765dfc2a78e65069a28ac5148a2d144e2e544dc89a31d42085c6fb86151f52199c8b88c1f0272253c55a41bb82ba080c6538b951bee620449b41a5ae664d52092c8211046312441480c5016230f4606850b09060694b8b81bb0fe20fcc064812503fa520437a80612c76529a0ddc82118c2208c6248829081e0c54305933b03763bfca9e885c837720840628b95016230342ec8aeb10462ec409294e5008629fc53b8ea113ea085c7d48f330cce34f44f08189168606ea0d2c06b104203145ca8823189202c41a78f7b0f4a3db400181e309162ec2053c0311042208c02e8c4910522294979934f27da029c1a7815d1ef605fc062961d029e088c0fb81a526d505fe1a78f7b0f4a0574aa4920d251a074c94285a30a56506411140a7806220a402e93ed25e620bc4108187181a30f42ec88231892023c30584e5014e05fc0fb86c100d206960358f6c82ff2f2c9f6934f25e62294606817f183e62046298847146a35820bfcbcb181a05fc03493ff17620ffc2d185a1234a05b40b98b95008610c47d584a70b7a16e4a9c9535034a3e12218d3ff17622f2c05786c10192078c808904487ff01a423d86c11ef61bb437595a705e610c409f8235001d05fe0bf81d389064a14b30806c82ff1e942d191a50caa2e542958c53108e50645d88b35008605fc7d585c901d65024007417f841e05fa053c82100ba2f2c018882927da4d3c979882f030e303461e85d910463124575808f09ca02c406280c7172a1e940018bb118a6010cabb820f183e464c42880c901a2033462d84ed09d6029c03f8fab08f605fe24386f51ee6078c4ae40a783a207dc48486f5197224c42e182ad166900c602e8821030e30344118c49105200c4452882d105e074c5d883ff179605fc241847b0be21bdc05880c5018e166403f8b9500da074402180a7183e1fd429092850a45029e410805d172a2f2c06a80a702191fd674097992eb5148e4148821104631240fb933b25620be43d285230556316c1388c531c722f8a37bc5f109062f2c5d88c0d2286307c37b928520262e54abb8c528def17c48a193b330c117c62418bcb176230342cd8595217a07fc9df86c117c614845fc8c532a6650ac3418e5882ff074c417882d114a1a840c3882110460174624882909ca17c437b853d183e1fd46fb817f25624fec9d0910d1a5d1bde02e882117962ec40c38c0d106202c406286f71729029e4a980a712a120c641488211046312485e81ff0c8e168426985f90d820dda2f8c82100ba074c5d8882f105a017435085f110422f2c0c38c0d2766168c5ca80b10def010c06a810d2326254c4a88207014f32442d580a687ff00c441688a50d4201744108187181a208c624882907fe4ac49fd834f0fe205741f980c9040602a422683b3250a42f424185f115aa314a1ffc82900ba208401881d3176220b40c38823189213941ff86f7069e3dec036848302a51bde27288291042) (ReplayFast.packedGroup 6 0xf2c34696370b7e3abc619803b174d16fe2df8721158116fe5d6870f189d029e00680a70b7e17ec6888c050e3e313a2dfc0a7109e0b2438394bd2e6a00343f688451a0e2654046836d1efe1fbc2df931530e11fbe5d08721183516fe3f78c39190617442df47ef8e424ba48dd8b98814f1c1ca5e973510be3abc60a80a70fda2114683899518960db498a84f39efa2f02053c707297a2fbcb9a8c3310be3abc466884f059200342e585fb0bfe300c6a48b8b0ae6384c0da88cf1896198c79e908c80831c1c053882500824d043f78bc110620dac2bd8e131a0e35545528c030b9617dca858b8b09e63c34b0b8f7d189513ce4128c33114a4d04622857300723b643318e331c424aa44dc81ab14562a743198aad0fbe39e427989bb166500e6452803911fa214c5844831904a2e9c4188c4510671c546204831904a4d04418836d17160d9c5f78339174e1fbc5e08c411a8a083c03e92771866312c48583d1132e36d4723937d13a62164bbb403998662fbc7be8039011a214c61248318e0e21142fd8d448fdf4d043838355132a35542fd950b1a8a209438389950bf6300ca348b8b0bee172caab88a5021631143898c40821720946198f0d2c2e31045f78c4b036a27dc9fb942510b63092020c707008205fc0858031175e1fbc018810b175e1c1c41880c712be1e946c48c5e906300c408580a70e0e3f642fe8b930bea178c3588c1d0b96120402085a3106207fc0fb92550dde13263148031187613940308533241a19545fb88bf02da06d43578a2b137216bc26485b0906312042d1903d0feb018418840418e0e010441798830fe920be062836922691fd6018810b18161bb68848bae81b75934ad397650b15036618e831f040e082c06c80db002d0106018810b17922e4c0208baf0dda1fbe8848c0a8ddb0d0401887071fb2178c2fa85cb183a1ac406a8e21142a26dc838832080831c1c0fe8cff021600c45c9804b0062042c60580a703fa2f243838c512bb21c4c19c836318be2fdc37b87cf277e2f841e296b3183a1bb445f804113f11bb60188bc918163144aec833906c62fdc0fe8c5f0dee1f3c9df8be1078a5acc60e86ed1876503401895d906c62fdc0fe8c5f0dee1f3c9df8be117920f1419c87f51f020b5c12b8203063a1fbc4d747f597c20d8c5fb89d10d565d843b080028ddb00c45fb8c5f0dee1f3c9df8be117921a840da86ed1ab227443f7c6ab29425d823e7c0c719611bde2418f948ddb2fdc7c3886b10a654ac99d94b713b23162085d5970215110e0da8f5d0d5e143429c85db165e2d9a0f8c5f713e505ceb5c83711532012c7a684432c79042e383810b0bf605cc4cd8d7882e7042c2fb85fb014e05cc29588c503e105ce08585fb014e00c40b9808d1af217c642985fb11ae14ac2ff85e50bee17ec38395570dda2e945bd8ba1174617c45cc46ed8b7206dc333871b170629042f88bb88ccf2e346138bc30be318b401c452b97ce199c5ce4173821617fc2f285f70bf6172c05381730a5617c45f386678e362fc22f8c5cb0bf617dc2f285ff0a561c1c2dc81b70cc615449ea89b9153a3c4442c96468aa30d548fa851d230e3a5c03f8551061906de0db8c008b732ff438d8c168aa30d548c380c90cc616c44dc8a9d211a0b241d7c3af270914ae5ce8ba5173e2dec5d081b50cc646ec5d48b9909264fdc1aa8ba30b6a215caf941738bf635e2085c7071fb2042c4f98d788217042c0b98d788a4730045d2872d187105ce085817303e330045d281b78e3630d20b9c10b02e611ec383883f114a23c454b8995108a0db40f88339270a031c2cf83290c8a05b40fb80af019210c454e81b726f634ec61341b78e0e211419c899506da10c454e883f114a06dc4da8dcf084e148cc2789591739148e38d820f17fe061c5f341b78e0e26544228339107e22940db831b10b25d44b23443192aa391c0dd831b084f2df45dc8bb71fc22e6218dc321246e595a0ddd37b063e2f0a0dbc2c908c6525c945871b1785061e63a8e49132d05ce3838d79024b2c049b3410b8e0e3f62053c7070062319462980a7021604945d8871b1fb23032092cc532bbe029a050c83f11de0282085c03118ca314c05385fb0bfe3034025871b0e262ec463080df830258f2053cc490e121c343878edd181a2ec42fd975c81432a5c20d408f8b4e3ab202ec5fb1fb100c6410805d030e3034018871718a500c6410805d036e2ec409280b1011e00c461e80df172a02845e58187181a17640538345106a29dc5408dcf1922085c53f8ea10096208c624860b18a6042c06881728217314c5ca8c3d0642042c101986b108e3ac46308f6b05ae5d548d44173904201740508bcb01be2e541a28187181a00c461e85d9014e20d453f8ca114ee324416181251046312457584e5019a06ec0b985450df90b0e79895b08377208402e80a11796037c5ca80cd024a061c6068031187a17640538345106a29dc10b8a7f194227d44118c4915d6023c272807714b605cc38086fd06362c8c69e84ed08b639a43e74173890e05ca0dbc125016201744108187181a00c461e85d9014e02845e580df172a0d1441a8a77192229fc650890d1046312457584e500864a4c06880cd18a63dcc64e8487056605ce7d58c8903a201fa092c05d104200c461e80df172a02845e58187181a029c09281730376)) (q (ReplayFast.packedGroup 6 0x2602635c36d154a11f426b8c8497a3195c88e931e9737003401e857b27e5241627c8cce8a83176c45f42b78ba24f520ebcb8d186a00345508aa3122a246c9378ba9007a15ec60b93210ba2009a02cc03b153a2a6c72189a10dfe1bf41c183850a82117415b81d7027204dc59989bb120a01642784a55992e10223bfc92914aa1dfa5b9d7f52a412d9e5ff8659180129962fd85cb1826304481f8be917fa23346fc8a6505c52d8e5328df8969b268c83d4b35989e2f1c5d697cb2aa12ca66138c2917460dec5c34b19a60a0b24046858f1632328454f888f11225fe4c10865d17d92c66046930509aa0b242f2858f0dfa1bfc24382030b82171432b81a10192051434d8a9d2f82391c88f954f2056615c85a95d3101a4a2a585cfbd186d13e688f8cbd033e13e257fc57b0bf60034b959184926700ec7c49455153a390c9a18aa7153e3a848028a9b1492268c4d089b914722a8490c94ef00461ff46fc87fb09da13ac83d96f90eb224845b58b2717fa099c48081370d52150c825893295e761c460485db262d2b060148cf6954f51f46094a7b8d365cf2533cf75178d296e09b8133166e0f1c471421189d213b401d813716ae04cc47187c50421281e15882e6927b07044ed4881818a3b94440897c89370e54099907508410b8e2b997e4826311742a08ea10f6e1ff4a8a87fb05c614342ba8a05140e27944968b2f093604c40d483d501a624f251bc7b722e51a463488e92830f083c0c3498b818e07f401893b317262f2474c8c0b18a200ec24980d50baa3bbc89d8a11142a080c65089b71316120c036847b00fe52acc088271053618ec185498b818e00c4272882b0dea45044c58c5e946b3a64415909e94471bd437987a524f61d2a3fac3290caa14cc37a42b9806231444f98baf041e30b401d84e50fea03140638b930dea0d043b091410f4a3164b908c5f09da13ac3d88a3d148a29244db87590642327415c80d101aa033400b8c1d03a2282e1d0807e8feb1fd437a49f38e7631ea4f6c06b2f09262e2378c589013124cabb8f731726290c062897524a6202461d42c38086083c1a0803b208a08ec06880cd131a262c6608c911ee6393c161875503b2322211fc7c12fa5048e11f81232f99279e1e28be08c7b16c42d780cf0c7926260f78ab08fef07fc37587f692fb0da4857497b80fe167a4b2c34f17ed25764a98951134216ac1c486110b6124ae018834101aa04348c98951041616ac71080290c2224ac00b494f811a542c164894f104a2e5460693250baa612a4a7cb8b174e2f0460192fd2b1520ce5c48b81119a61c21e7c5d501aa0f3c5f68beb1bf220cc55a43cf9bce26cc7508df91c3a2e92115c405022e4e5a028d50b18922e545e58bf91762014408b808d00a643b2028cb95179603545fc8c2f15d600ec61e8051310261ac2e897390c5e4aa45068a150aca14e451b895b136e138c4f58321079e11a41158c930dc925160469395111d24de7be8b8a924f320c60d491d8ae65c8c6fc48bf970a2fa47068bfc90fb22d4778483bb0ae30e460096c317122fb45d280431b8d20ce7508a108ddb2d5c30a468d818a4a3c32592492c69110e94284830de6056618485a282af0314809947f0b4501060658b92807700c40ab803b00821c1c2728473083a1204605912b0dd9055e01d80410e0e1394239841d109e120c23d884b109244c4b1a988902c220ec05e40a790662e9a01dc041006200ec6988041007600c462380a7088504f6328879b08fa4ec2053c031008200ec34680a7188e21f41c883b122620ef45f0850b117e04f401889b102ad04f60188b9317ee0f2c4438c1d15ce30eca5f86b115c206d43f58ef3153a2a6c55089b9134224542d783850d5e11743078159027922fe0628bf7079619444438c1d22422bfc2d18c3b297e1ac423b87eb153a2a6c73d89b9134207bc2d895b3070921f6018804100761a345fb80a7188e21f43f78031183a01045c981570062139445f85f5187646ec5e4835128b20c3477280c70b3226149d8806c917f22fc81a8c3b23762f241a894591dca413245fc79d130a3b94063859e90fb00ec63747ef818a4ea2346c041006200ec623868d08851c865c9884f17c223ac1db8c1d15c238dc5e495bb069e031c36fc985110a3b9417c84468d1b00ec34686df11d631ba36fc3632e3e0edc01d8c6f120e33f400e81950a011a360ab8c46814f00c4020803b188e029c0abcdc91815029e020803b0062029c4249339188e1b7c0ab84439fd62eba0abc0410062317c62881570bc619242c497b911d242c4826415780624b1c5c985e318be30ec6a18157109631643e08443221e4134898879d1109110e4278be1109631644268c2d1876212457386290ca23b9443b8b51295642c45138bf7297e15947ae41578062317c2f1868d018e26149638b9311d62fdc0da88a515ce055c850910f109e11d4898806d17c2212c426807f05020bdc0fc82ab21aa516462c8c2d03a2097c19c89d90f8213b427584e9072a06c20abc031258e2e4c62f88eb17ee06d4452884915ce18a43218ee5110230b414081f929022f24a5b833d1a6e25640c389a315422a8c10a8615122a246c221815708411a362cf8ee5110207e418840a79b1a00ee42f8707001a213cb9a94bd0592029c7f4803d0bca3554ad588a5119e3dfc4ca8339011a) (q (ReplayFast.packedGroup 6 0x10c6218855d222d10e62f28e2919c21682218c4a9138a55942ce85c3113639d218dc5e50d960c6c01e8d20863700dc07b4109806e0424b2880f68213361c0068b05006e615c0848125090e0c5e25c95e30076557c1078701148a26dc18e831710aa216404694cd2d150c5eacf8825282d04962f285c5044e55a42e04109806e2c14c2b85e503e21cc4a9b890b011a4e1409280c725ca11a423d910719ee38a453d80c901e218a41948537013e078c0848b99174a2e74c278431153a2562084d857037604245dc8c0117fe2f9c0c38c0483772e045c48b7d171a061c5c34109b0ae00ec0218109177e4d5c82241098086615c01d84310bb628ac912810912ae254448689f5192208ec4b981bb08ba2cac18d8aba8213615c21389eb1f6e411201bc5e519fe5e94026831702123dc401b4109af623ffc1b08438806f0c5c67f8109006d0dee2ed900913de27d410b8a2d155a3daa084c35b1aaa17942728d811a82031c07781cb034a120c2ce85330dea07dc18480ed1f56129c956800f223e0b144e14037862e25a467f85e5045600dc3148ded021230f46008bed187226546b684ff11fa30d45158a6310a247fc5ed410999fe25a418b80370c5237b42f2803b1c1a163c1bd987117ea30241aa8d6d1b0235040da80430bb623f406480b10212313c44d895728464472706c31712d2179442893ee86f7163c67f8969062e00dc3148ded04561794bd28355132a35b48a488fd1afe371444d88552cb24474164848706f537b62f297a517622dec5cf8ba5175a2e746b6946f11fa28b45d48d0390a23a84b5d4037862e25a42f28cff2f4a00ec6b688fd10a2226c88e8487006e2ec45cf8ba5175a2eac5d4935b1ccd00de18b89690bca35b447e88510b1e26541158cff0076340c61e8c01186e2fb461c876509fe00da681c5e51ada0c5c4b488fd1136447424388510b1e0d5467f91eb0906265437591f905921b9ca6c8e291a1601fc115803b06f661c45fa8c09036a0d1c02185db1bb50dee01d837b17022e545c38b8f0eca18b477e437b8076340c6068be71f6a301c3b2834706f5340e01d85730086176c00d913717e1006e2ed801a862f179467f81f10d9643ac5008d031c5247ac6858e9509065e643698681001e0d5403f831720ed340e67f8969022e42f431c86471a0621746e4c3551b8f07fc8fc4d038f1e0d5404a49698bca00349f089690c9223945008d0292d32124046884f05920034425858f0bca4f84426885f19fe5e9402686dd2f624c146e4896916f62e7c6e38ba492d300ec4b48ac317022f9c5f98beb17da010c2ed865d09d215cc70b8a9d15363aec4d18a491e6641ecbf7805f13c525a601d80312ff20b9454f8ea11c3a1ffc4b589691bda3f1c61b4ded8a265fe454d8a4913420f2c17297ef0ea60e0c1ca805f23a22b4c7de8ace9b9300344249305011a213c164884d1096217c0188ae330e201bc5d68bf518ae30e47de84e9036a0d1c1e582df0936017c4b54cff8bca33fc006803d22a9371ec278bab17462e742ed8e171b260b8a67fc5e506aa26546b68d8101de371c76e808b19fe3034aaf87471b92226c44e8dff25324eea6e4c5e51ada2294272808d11fa52acb1d83c3085e3bb4a60932d090e60c403f4cff9b8e022c2f28d8101d235b44ca8ca7904a2e2c4128c031dba30cc2b988a50076557c49b8851113a4e0488f820319fd24de4128c33180600ec0468ca710ae24da6e3c5e51b0203246b688a500765b5c5828d8711ae557c25c804d011a5ec46e388251716300c6198bef0086176c1a389eb12ae25444aa8ca1042e274c9b88b3d032e310a6c0c5c3199e338c2e281a31b01371e2f28b95181a30f45fc986b0086176c1a390150076255c4a88ca1042e4dc462d885910ae0b247038c2e940f390c75083fb051a281c8d44d9b9156363633189f72f6635826c4c9f727ee40ac42d8bbc9ab7298c52f8e43042e4dc26a4c853022e2ef45df97370c5a2eec56d85e5064e2eda69dcb9518a6303460f988123d934de6298c0d183e62046b04d318b962ff4ab08f65148134b6076918699ff547474186fe99fb01fc28e8e9699ef5cfc8834cf5945a28cc750891b1dc235640cb8baa99c314bc8718226998738a48f580b126ba441a653c825186657445848da8926f300c6218e7d2ffe3092489c9130e6207c402e804b01be2dec5d88ba9173a2e845d28b9f118a46ec0da85d1011a4fdc4298ba292270c54a8584b92b4a585c04691b7104a24da29ccaf7160a3b04aaf8b8b1c1e542a286cb9517f2314c57b8c0d2aee2c1460f418980123e2207dc03b0b1e393c7218a63212629144db820f00620d0464e83211226062464d8bf30eca50cc3fd82db0a1a14e44968979140a03ec4904c9b841e00ec2c78e4f148a26dc1a0832101aa032452189151936219c3b28c1924d632d46428c370cae3fd46034c9b8076163c7278a45136e0d0464e820f0642062401889131c86298c84987fb0ffa143429c82db125a25e4502892101f649ac64294ee81f714e4286820f0076393c52289b706820c8406a80311226032436e81051486245451e8a490eb20754161823b020603ec2ba8c9b190a195c65a8bfc993718d435741d583aa07aa642c73700b9320676e955f2702580c7274c7f862a083c83e8b8d2376305a63dc0b90b1e28ea636c5ff06da) (ReplayFast.packedGroup 6 0x7c45c08b7b30e20e8c42b885b171e37a416443a387a200ec7088b8c85df0034425884d109e163c16483db05de2acc5c48b8f170e17dc47284eb09da19b4421889906722a747238b6f17190bbe42782c9001a212c2c7884d006217541778e2f074619b403742ef801a212c2c7884d007610e493588e72ada0d9c17794bd0496339a21ccbeb0cda47b45f843a396c23924bfc419780b600dc01d8b7d17722efc0cb800d109621342c78bbd0cda47b45e141978bee2df45e595e32b2e07c4b19916117322f1c94b822b30ae0a045e18bb7104a2aec01d87b70aee189450e88571789016e443819700b62df45dc85d107462f2caf188ab08722f1c7608bb7178606d46c44439af262f0a1d1cabb0cc60034425884d109e2f1c5e2858f177a0b2445a8e3309d213b43ef8f6515362a844d089a31492245483d97ef0746393202dc1970cc61a8401b805b1706174471089b9153a10e4006884b2d0d10e602d81970d420c6c606405b832e198c35080370076173402d80fb06362e5471089b9153a33ac16488591635016e2e6866300760034425884d109e163c16483db11322a7454d8a9f154226e45248ea1122a38848cf866528f22accc388b8709d215cc45a97ef2102016c3594197806e2ff45dd8acb0d42221c01d8031032e307c006884b109a213c60d8c190b1e3e2460882c90ae622d42748e1710fa2a6c3b18769134625ac83d805e832f00dc5fe8bbb0d42217c0cb950b17d2565c58a8ba1182e2fa41e88887122e061cab1885718210c6e01b819701f6209418d866308ba565c21c9857056e5a7c4898c7f1cda285222ecf7d2cf910e6acb9857087225645bd44398cc6221c393431b98662e246008c1317da565c2ea8b1507a238bcb599320832f209401b80fb063610e4acb8197171230046098d251749065eacb8825006e065c5c28bfd18362e842ed857308ba28ac54e8aad1822215c42d858f191e0b2222ec043068200ec7238ebb1c860f8c80484bf03a6116c287847113be27944fd892d093e4b6427841978cc6065c54e89b9056f0adc9ea85cd1705065e5398ceb032e163a21cc8251dba59f4a85880325fa300c2b985d52efa26e45158a9d155a29cc612843190ae163a18dcf0d1d8214e425c40fb910e03ec41288ab115a0c6c9ca890b1d8230ca18dc8a50bee458441f9097045503ee45280fb0bee458441f8bf904561cfc5ae40fb914a221c9ca8c3d1d9e22e42868bb0806f0c6c01b84e508ba03ec3d0841d021310c471440fb8212179407d88a5133208aa07dc4390636042401b85e5007603ec0468853022e214442a83270b1e0b246518b350a6e1f8c4b48a67041e2ec4b5d8b9e92d3615c5318a611c8e390c355954f2b3e1d94ae997610c5a2ca23f1c03b171a2ea46028bf12a865c0a29bd857007614dc4d9846323a6553c3b28df914c629a472186ff171a2ea4a568bf08a6f3a8465097fa81f7117436e84390636042401b85e501f62df45e58bb91732010c29b963322c24a5cc2b828117862edc5e38abb00761edc2bb8ef711222164a2693b51ab627722bbc2e5153a2a7c55182391c863a8448d8d7d216e38741cf81eb0a2615da29bcbc716fa179401d8bbf0ae6176c5e187b7226e121c2e285c10cae06846d4910d0c5238a207dc45d08720c6c084803701f614dc5d28bad173e2dec44385e517521f8c1b38d5512d216746e2862924aa613c6d447e397522e7c5d68ba50ae62dec5d885e511fa2e747f48cf512d24aec0094537821210e407d8bad173e221c22e831b006e1794b199161252e615c29b8b9d00d60f44bcc87e3175220e477689371a2903ee21c831b021200dc2f280fb30e225648b09857170247345c64959971a61c4443803b0f6e393c6508a9f191e2514164885b309903ee443845d0636042401b85e501f614dc4ac88fd1fd225a4580859d0b420c1c37a85330caa216c4c3c61d001125a62f294d90dd6441c67b910d1c520ca4bcd49598212179422e9633252e01acbcc81ff006e0c6c44380fb0a6e0d0421c803b0fc620e449b85c3220e195caad86f526964cbc920858f0ec2376249bc8870192236432b95168fc71794b19929719be4f1cb318431248914de2f28d4f1a8223f406392971b8a10c6ba6910681f70d04443845d0872042401b85e50b4e00ec207926b06ce26646aa8d41016214dc021843101f630f4c238c532e2e176c10791371cc6464a218c04308ba17946a080b11aaa0d0421c831b021200dc01d84e51872313c2ed820f232603242e191070b8a195c2ae84312696021442c85470fc61bd207dc03b126e0b2442d885901f6313461a97ff184d24de1a0837907b624dc2c787b71ff6215cb8885db246219745568d9328b524de1ed8043068200ec6da8c8f26ae083c1058a9d1f8a176c7238ebb07c6074c7f88987126114de1a08109181a30247da80fb041e1edc42c8db507b60b2222ec037063604942438109011610e401d87471aaa3fa419c8367114a0c5c425884d109e212458c958488730c6c08480370bca00ec01e959706d6341c092808b2abe353c24388a508725d642ce862908ba214442a83272702163c16486fd147a290c35589151e122094bb08bee88bb179418d80372b2e049468384392eb21674314836b1a9e229401e955f0212022c76e808d005a4dbcb3e8803126e52ac6d486412efd))))) (q (q (q (ReplayFast.packedGroup 6 0x6c2ff85cb00b6023442a82c91092045c42980371e26615c13080ff170a2eec6098ba11ab20f1418dd57913a503fe130803700b6023408b88550592006c2ff884910a6172c789808f01fe2ef45df899316fa06d49fb8bc284c300dc00d85ff2d3d03fe01b805b011a045c42a82c90bfe212442985cb1e26023c4288397078a03fc61197790df6615207fc2c9078a0e5c2ff85cb2ade2acc5c38b8f0c5a1964c2c8b36811f2ee45c18bfd180255bc5f3401b80b6023442a82c910a2212408b8853006e0c9c00d80ff06360984a9b822b2d5e107404783cf30bd10765dd8be9183e2e8460c951f16390f3e02d808d109200dc42a8117003603fc193885310a20c6c13095372d5e08ac2c782c90076023c20e8b89177e30dc3b283ce883b016c0468327022e212400d80ff10a600dc42a885106360984a9b822b2d5e023c2c782c900765a7c3f1839712d23b84a5242619006542c73b85cd1e262094130431b81fe5d74acb858f04565abcaaf88032a1639dc9c08dd48037016c04688511092045c429803700760d544ca8d6d11ae163c00d953b2fc2329c69d401b86aa016c0468d6d113a0cc4064911f0406214446b858f114a265419388550592212408b8853006e00ec02684cd0e8e350469d80c719fa07440fb8dfb07820aa400d8ac717062ff46008b67180a2e7c5f38bff0df217440da8d98803700ec18d8b8518262fa45d0801b18350c6e01d831b0b9a107456a87e2883b320c92e431b971230d42ea8ad483af3a5c03f41d39d2a06540c9833080b7016c1aa8887006e00ec27281d328d22654aab85cb0bee22940eb800d1096213442794bd10ea163c7c482c9028a0c3498b8a9d154216647218915083a4d0c8e2962b0ec624ca0ebc05b03a6555c45289950bee172ca348355110e00dc01d81d723ea0c6cacb851d230e23f474b94651ef6069418696350a66110a18dc05b06aa074c01d8037132a172c2fb9557114a075c8fa9469110e1394b478181270a01a40639187061a47dc064807b02f20b241c683a306362ff4600855117cd0e8e6298c35171a2ea49c58bf0871b195c3138f88863726542fb946906362e146098be9183e4e2c5d0431baaae22944ca85cb0b6235844dc8203153a0bbe6d8911e83af542c401955f1b1a39da0e9c05b06aa00dc01d81d303ae0bbc398873f2a16200caaf86631cee48fc2e689b91ac22a74101911f199e0f0c44988a5197e13e2177c1d703a6016c1aa8887006e00ec9ca82ef2a26215c42d80090b1e39f498c937f0cae2ce430e89452b2e5364c158b310b462a7454f85cb03463b8c9568e431d424c5c7b38aa70eca01fc6fc80f32b063012177c1d7110e074c9ca805b006e00ec17786dd18da565cc3b8da1063615142c78ffd0e9a61e41c683a318121edc60243a398da221c9ca83a30bb60decb8885731b36306a1d1cb8530e25e4c5c6438d88b6143c65984708637221c01b81d703a64e5401d82ef18da61dc7c48945153a2a847218915154e61e4316831b182e30147e285cd23690c6e54d86ab153a390c4dc805b06aa00dc01d86ff0406447c6678cbd15da0f0c064946527a200fc1c8838d10de0b243b2805885df221c9ca950b10063b74aaf8e7730e61edc90e41d783a6016c1aa80370bee43acb6b88430456082c0eb8edd2abe1edc17741d798da565c0eb42ef910e00eca8587472abe39dcc398e730b5247b4b32420b90ae609a0ebc5f72c66016cb6b90eb03a60d54443803709ca1d1c6bf8d41252e01ac6e481ff1b8a21746fd91f308f6452414d807f0ebe3da464b8cad0aaa295459892ec83a7016c1aa81d30bee345a0e9c05b03a654ec25d41d3806e221c4268f89109e0b24006884b0b1e016c1aa803b006203ec4858145153a2a844dc8e43122a2a9c8e28af30796075c37f8203199e32f457680c928ca00fc43a8d6d0b9634c46b188be81f700341aa8dcd11ce55b41258cba80b7016c07d85ff01ee484c4408990832f239c70a40fb81f6016c07fc5ff1a4203da07dc05b0b5203da02dc0370076016c0cb8c130bee03ec426885710b65634a85843905925364acb81f122c2337c5d08c1b17d21d84ace40fb80b600dc0cb8c130bee2eec5c2803b182203fc07d800d1096213c47282ef1836163c164884313665fe46508be906e2047207dc037032e304407f805b182617dc5dd950b03e203ec8b08c1b24c2287207fc05b006e065c60985f717fa2eec5c2803b153a2a8c11c8e471d76246c1778c1f2a162094acb81f101f658cc8b08ba130ae306c94b8be900860b941f1828107a235f4212923724b2265c0f580ff041625e40e9892c85df17dc565884b109e239460c82c9108613ac27683db06720c7418f83e3019a2c8c60b419780b6065c1d1849f06360034425884f05de163c1648c0117fe0f6c2fb88e50cda210c44c8339153a391c64f431b893e0e8c0cb8887006e03ec18d85f722c2143454e8a1d0872216481584f1104a495a286c0d51c8e26e45b08be71a3e2faa278c5f722c20354278981b02fa175460144f18bee4584443959703e2615c46c8d0130390c6e0cb805b0635127e1d1819700b600dc426885710b603ec24f831b863630f224fc2c90bee458421c8ef7153a391c64f833930ae211439c96768873221c2c781f126f90e8e0cb805b00762e0c5c482ef0bee2e54b3e91612b2e) (ReplayFast.packedGroup 6 0xe0c3aa889080a3527462840398036103c8a5803118762b9c27584ed09d219747038a9b154626844d1891b20f600e45c9805100b6032c13183930705032e490892d16a6099416082050361016e00d840f229600c461d81ad084a108c19c83912279014632e8e071536268c83d89a1154613a427684eb0062006c57382d905be238c0d6813703ce185406b86292592307201cc01b006230ec32e8e071536268c83d8aa31236268427484ed081e452c5738fbd036a4cac16f88e3124204dc0f3838b0196099c480401b8062006c2fd8039001a212c426884f10920b2404680510af607a4485805b00de30e4c388ae3175a315c5fa8b55036a381c1a38fbd0796126c54e8aa305b20b7c4718e472506079c1f18c1b019236045e3405b803600e44258051031e016c5f9418f80722124046884f05920f2c18b405b80b600e4424801b190a212c42782c9011a01440f4890b0bf6003442682610b1e00ec5c08beb15862fbc5f684ed09d21d8c32e818f1e42223ca2083df15360b845a688e283d317ec4248051001a0984324973503d2133c2ce418f8ec62b0c046890b17da2244790865d15362a7c55194411346292475082e120f632bc3fd89251676099c48481ab026e032c0c7431780b6006c2fd8c850072212c42782c910920234028800d109a09842c7803b116e5fe41728a9f1d421ffc2b281e9062e20345c58c251f7a30ca18bcc2916162e3a0f4c8e50c920776b19912480b7006c6428039109621344278849011a15ec1648051001a163c258803b174e2e8c5d58b9d156e1d8c27684e92ff20f2c54e8a9b1472268452497ef195e099c5ab8385072a07a402f86e513c60772028c5fb024d00e600d8c850bf600ec2bd84b900a21cf4aaf8edd00720c9c935808d0f6e016c6ae8317128a53b4af1405b90ae216c02d431780363214028873d1dba557c2fd8039064e02343db83671ef649ac4cc857b007635744a28a9d1c861bfc37e8203090e10fc809935300920c5c3c38654862f333c88f819f0bf641342ce93c103e63d5202dc85d0f46002430e8a028073006c028873d190a15ec01d822b00b6214c08b885110aa163c16480ff06aa00e4a84913f13da454207fd381062e3b7201cc05b10aa214407f801b00a21cf41158c850af617ec421889d07f241348a8830b1c16447cc2b80392d450fe600d8c8500a21cf402d88512702163c08b88530456557c2bd85fb007627b42ce859f08ea01fc0f9830b07220a6c0f082030dfe2914721891b14c65ba441296c880b703fc00d80510e7a08ac6428edd2abe15ec25c85fb00760234b5882612cfa0d1c8e695e306aa5f3c4d8806b00b60f96101890484c344fc4c880c506da220c1f2928e81ff006c64285fb04c203fcb3e836d2ea63efa130c01b00a21cf41158c851dba15ec2fd803b10a22154348858f27020b241308317abc65a8c412937684c335b46c0828f11363c5207fc01b00a21cf41158c851dba557c2bd84b90bf600ec272808d2d620d1c8e695e306aa3604be780ef13622d94007806b00b6080c88f8e3107f20b346ef885d163e1d7a02dc7b70dfe29146508105153e20f46de81e323f20b22028c01b190a15ec2fd883f132a211419c836d23e20d9c0288317090e17142e084e11f06226c0d086c50d36443430e8e2880a3006c64285fb108a0d9c8f8836d067220fc45289950af600e40508edd00a2214c42b96788073542caf18825007201f493b845d011900e64128bef2a1659f4af188a5097200e408b955f011a059c9e5403786e2285a00dc05b011a2144424811710a600dc01d801b0b9617fc07f95972c2e200c73b8edd2702163c2218d3a81ff006c02d808d10a2212408b8853006e00ec07f826117fa304c60f950b183213e42c79303183615cc3b287fb14ca298c0ae8e43040649c227cc8d72fcd098607f8355003617fc2e5805b011a212408b8853006e00ec13088d72aae201c39888031cee59f4aaf84391a6e13c61018ccf080233f45544439904a2c245f78c25118a06d47474261803617fc02d808d10aa0b244288849022e214c01b803b0b1e10e4c40849f04c208ac0e7839709e2196449381b5174630a417283470eca57ba278cc3718462e9461c87650c1a3bf2130c05b011a212401b8853022e10e4c40885110aa0b2400d85ff0b1e098407f85cb00761fc4064841d079d127e5c386591711116e3b288c1123910e601d805b011a21442c78853022e212442a82c9003617fc13085cb1c5a314c01d805b011a21442c78853022e212442a82c9003617fc13085cb1c5a0f3a130c5cb007600c45638b8318022d9c6068b9f180e2904604862d11821d945a88a2714be1abcaf590930356619207fc01b0bfe172c02d808d10a2212408b8853007603fcb4a826108722ee45c18b67173e39dc7da8e211d82083c508858f1aad10e6130805b011a03fc00d85cb10a2212408b8037007610e4b1895e31d82163c7168bc28873098407f801b0bfe016c0468849087212e4b3e95772abd110e41288c11f322c2448e443980b6023400d85ff0b962144424811710a600dc01d8ec10b1e34ec1e78295083a390c06a8a6326210f3e1e78c4e883b3b2c14a43cf986a309c62692eb0c5a19643b2891c84c3016c04680ff003617fc4288849022e00dc5c28bbb183e542c5d08ec12606306c64d8c1681ff)) (q (ReplayFast.packedGroup 6 0x34e00d8031183a00e45fb8c5f0e9a213c42a885b2682319c6168f6f05323bfc5c98bc901aa028c0c7933515c23e8c7b240a38062006c5d78bc91726302cabb8c50807300c400d8c5f0076103c01c8be1109e215442d852118ce30b40518c1d01a6302c11f8c5081a7006c427934110b61ccc240895f2c1e063c7ec86f30f4a47dc0f485fd03fa031ca0d40a38036213c9a081e7003600c442a8c6710b630b420780d3187619744278c651f0e13a42768521268209841ff80a301ae364c15f4261803600c442a8c6710b630b461d865d109e31947c3840f0a424d045738bc9296e31d454e8aa11546391c48a891b01ae20bc06285e71bee26049098baf0a5e0ce44f69259073a4efc0fb84ca81af30ec5c98b251ca5028e018801b181630ec32e818107fe2ebc5c98b25068e06d402186af145628a451389551346085c08886151956028c0aa89410169034e00d884f26821784b1987a5252e58d4001806b03fe0eb49df86f524be1dac2cd847b140201fc0e486231016160436d40398062006c62f803907860f241e283c707962f2463388492682034c46e818f01ae3074102d1470bc208d43ed8a01001d035e2d3801b006200e41e58c6710924d041e28bc91816035c2e59437035b0d4c4c040d78062006c01c83cb18ce214c61684eb07920f1c4968a0509d2317c1e280d30d4215e446e84ed109231944128b3313c211c41e1803b01ae195c45187af0f26314206bc031003600e41e58c6710a630b427583c9078e24b450284e918be0f1406986a10af213b44248c65104a2ccc4f0847101fa29745e4934103022ebc1bc840f007606b47238ebb1372390c8048d6317261f4406b41ad8062006c62f80390796319c42483c517924d040c08baf07920f1c4298c2d09d62ccc632839709d22b9c4de8a1b149606b410286310c1e2cbc1318388840b00c400d8c6710a630b427580fd14ba13b4573803b164e18543ac81390fa22cac6b041ad937a0e5c018801b15ce1dcc3a9886714b60e22069c0310036214c61684eb12622534424934118ca2f242078ae71876452c7c380d30b4e19640f48c0b26c606b450689b90d5628ac0a88773112907a6018801b185a30ec32c934118ca1ccc240895f1fb21bcc3d285cb0bfa07dc0638b930992168a069c03100362f240c08baf183a0ffc06981e78e66621a069c01b006230ec5c981b51f0e103c8a58397185a302c59280430082254c4aa86ab134228ac0a886af0ea618441c44041836a0d1c4f592a5022100e61bc840f0062006c62f803918ce214c4248c2d18ca4d041cb80cb137a267472389b91c862a5402081e701ae30ec0a887611d36302c0d680d3183906b600d803110a630b432c923f18a1035e00d8849268200c406b85f9276606b460e41e78062006c6168c65072e032c4ce8a95137a391c9a08379081e1d3c0698c1d02a217e49d981ad9302191c926863a82a3103c8a58f872ec1034e018801b268220bc5d783ff2a610106018801b0072319c4298c2d109231941cb80cb134227449a0840f18be2e4c0d68c3b11ba010460e85e10d0658cc2e087a5252e3a6c0ff923b21950106018801b18be00e46338041109231949a08853185a0e5c06589a113a206b44de8e431c8e379c5e48181175e07a40a8866f035204dc069893a82a3006c0188c3b18ce214c61684eb007603f40a88a5d05021f444d881e683d3006c01d803125b231420a8c0310036319c4298c2d09d621249a08c5f15ce00ec47180fd02a229743d287d11d36079e2578c0a8083006c018884918ca4d044298c2d072e032c4d089d1035a30ec4e08977137e29344de8e431372391c27484ed09d62b9c06b8041183a2184431875904ca098c1338b2716ae3334676866f1212238c0d8c0b3126906b657a8d59068e2f240c08bae8083006c4249341006231944298c2d01ae0104605818f8bea044e3998fd881af006c01d80310bc21a0c66c85c080830e5c018801b15ce30748828de700522f240c08baf068e0e745bb403986f2103c018801b18be2b9c2728887007201044268ddf0c7231949a08521183a0e5c9d9882b2a524304b0484831726302ca1b806d1de6054406b8dbd153a2a6c4dc86ab1342467c1c182650ea6098c59997610a222cba06bc03100363e8a020c039110e0de420780310036317c3a68c2d10ba23a402080cb13422a6c8eb86490cae19b460e85e10822170c36a811303263a52065c03100362b9c1c2838300a304cc09b826504c6238a020c649003600c41c890350f2a1e743cd89852f721fe44d88a25018e30745c9943700320c443368e2f040253045e440398062006c62f8ae7187600e4616818f09da13a432e8e07153a2a6c5518e431342268c48d907b01ae0e4c492805104ca099c4718909035a079c02d804080a300c400d8ae70716084462840398062006c01c8baf081e452c61d884d00a231941cb80ca831f00c400d8c5f0072103c8a58c3b110e0de43a68ae7185a217427584ed09d21974703885f15362a8c4d089a3149241ec06b83931932017c4d3896b05d20ad4158826503621d64370893e81af00c400d8ae7101d014600d8031109a54a463293412d9e490c5c9833915e900e600d840f229600c461d8887007230b44268c6526820e5ca94960924aa032c5a28b93209e484c2f38050819727444e789a1042e) (ReplayFast.packedGroup 6 0x2f82108c261090611a401c8031003631943b280d3181607ec61d85731a661b742d3803b250a52ac8098baf17262c948048ebb14c63b846fc8ea50a8a319c4298855185a3e1c5f084e9042107ee13080d901a600e43f3874d003617840fd9633252e58d403581ff2cc60a7492282a92f320c2c2cd80c52c8209c47e18433221a509c697885d239e0e3a138d125039248d447c41fb8bc2098406c80310036034c6058039109e21247fb864917c2319c5c9859d0f66120cbdb806d1a1e1bc410081e303f62fdc6548bae84c300c400d80d3181600e401d9341188e213c424876317c2319c3d982250bc21924890859d04c25fe45fb9807238614c400c84612956581c6e6944e84c300c401d801b0072034c6059341188e1d8c11285e10c921674234912110921f9c54e8a390dca078c13092ab300e37348e18461289d098601c80310036311c9a0884918ce1ecc54d8a49195e097c3b1803b01a6302c11285e10c9216742348a9d14721b940f18a9f1d4210443fd87fd0aca0b5c13085e10c921674b199121226201b424282ab08c221c4a278dcd2249098601c801b0062212463387b315362924657825f0ec600ec2348a9d14721b940f18e430fce1d3423b807f03c2080cb9042259092319c3d987e7187608c46a197e281b300e400d80d901a61f9c3a240d98062006c06c8c50842300c400d8c0b187615cc573803b17262c9410889f113ea3aec3558a2d14c621bc7fa95910ff637f41cd865f0a962482108c0431fe23f3479942019a3a258a06cc6dd0062006c0698c0b00721f9c01d874b2a5230b406c884904221784324859d09061b9c37597b7252e080445292b325550806140801b00622124633884f17c2217c2748ae704c2080412f822517ee0f2c41380cb072a243a112cd1d2601080627582010449098601c803b137a26847218a9b2f29080601c874d0c22183c10090dc844b00c41c5896d168508464248c67185a1ec43f38c3b0462276c49e812f95361d4c0ad40d98062006c61684e909d600e43d880d318161f9c01d8c650eca20bc06c8c3b22523e1c5928ee12ffe24745308c670cbe1aac42a886f17c20e6c1cc84ee81b300c400d882f172607f401c8c650eca034c60587e700761784b19929700d652ac5fb93fd01b22f2419e812f0192084488680870d0a064c2e09227090e23e490f885513cd084600d8031277e50345f0976121323792097c5e1003600c469785c518ce52dc2438eec81b301ac417804b03fa006caa48a230dd24f92069c0390fce1d3400d803109ca178c09780d309020e8481c95290b42314406c807f03ee0ae437a8bc92cb20a743fa81e116ca280411240d9909231f406c8c6681a7006c01880d2825f006c018988701a7314400d803126822124633884d0072034c32480d99a8604ba069c0d30072006c01893411092319c3d9884f17c221346168c470ec6178c25887e715ce00ec8879509214241342cf9131172611d4442807f114a07cc06c8bf711fe0f2cbfc86a12c4a2a7c55084872ece04c206cd131110a22944278be1109252ac6e698071a86227a069c039003600c49a0884918ce1ecc4278be10bc61f9c3a6803b10ee21e492290a1209a11d4153829d00fe0c2c0f0833904065c845228ca1136e2a7c3e997f912ca2f2201cc01b0062317c06980d903ce00c400d8c5f01a6036462885e300722fdc01d84e52682213c42488eb027a0edc967821117c2319ca55823f110a2ebc6a18ee502a60be45e4834f088d08463ce8877209903660698031003600e45fb8c5f01b20edc108823faf7240d2108c031003603646a1803917ee08441db884918ce213c5f08c5f11d600ec628823f110a1e6c4c294ab018e2ebcadd8153179108fe47586511dca21dca5582f90e92569a108c0d90062006c62f803917ee23ac0f442018062006c5738a9d1536390c4d182110c29054e9bc981e81b300c400d8c0b01a600e45fb8c5f0e9a2b9c272934118a2211c5d780d900d201ac3cb84831eda58d46fb815303c607dca948b9305862f241a79555053234b4077885d1f56129c0e588df25a6003a06cc01b268200c401c8bf704c200c400d803917ee4a148098b9318be4d044238baf18a2302c069874d15ce2f2416181e30d82031c3e787a500da54a437a82f9197211ec155807f04e209b442e924701af17048ab911681a700c400d803917ee317c3a680d317c2035c06c820118a2006c0188c1d108e08fc9429013014609861a78f7b034908fe018801b108e2ebc6058c1d007613940348797090658d40a9952926c61ac4616885d1ac22024101815d17910806018801b00722fdc0698be101ae03646058c1d18be00ec426884900de319c62889cd0b9650dc9b181c7114e192487d41e9876e058206cc01b0062307462f9341109a2124475806f076e319c809866d286e0364a5586510f36221206cc03100364d041db9013172621246338c1d175e1c8471b8649206a2f241dc879b241a4dac1008dcc81af006c0188c1d00722fdc62f84e501ae4d04426884900de04f41db8c672956404c3368baf0e4226c43ce903481af00c400d80d317c2307401c8bf718be2b9cb9687330902257c817960f18ca3f643d29287136252ac2e58f7b27862e4c7c386b103d22ebc19c8c2d179213ac27680d51c42283450a89a1134626dc30a837d01b1))) (q (q (ReplayFast.packedGroup 6 0x1c62c8857185a2144633884b268200ec4178baf00721e0c74d8c0b18a2016c809815706ca0ecc85e8981229230ec9a785cb0bce197460e949d1ac220241e182032791016e018801b0072001c62c884b2682016c6288783105e2ebc062885917c2214463384e517ee14841e580b50bf24ecc94787f70c8e2604926831106722f2414d820f0ebe1ebc6da40b58062006c0038c5910b22f844288c6717ee0f2c425852100724d0462887831d3620bc5d78857185a30eca4e8e0707fe5fc202dc01b0062001c62c884b268200e43c18e9b105e031442893c72c1201a4947928711f6036a01cc0310036001c62c884b268220bc5d780c510ae30b442c8be110a2319c6328c5f256200e49e3806900ce4a3c9438c3b1f0e2fdc70383cb15362a8c355891b02a229d43b08bc912be0ffc60585731d0d00e6018801b000e31644259341105e00e45fb8365130217f43a540398062006c0038c5910a2212c9588c5f268220bc5d780f910ae30b442c8be118ce319457383cb072e0b9401c8c3b0cba381c54e8a9b154626e435589a11346246c0a8838520f629d420f805b0a261df409c8b2f17920ce44a583ff1302037460e85cb156900e6018801b000e316442c8be1109631941cb885118ce0f2c062934109ca17e49d9928f0fee2604924831130760ce414d8bc9083e1d7c4e787af2f5d001e00d803100721f9c00380b50bf2448490980c50b5231949a086290d1a191c3fb8baf0eca4efc92686c1025e2f8205ac185003600c40698c1d007602d44268849185a319c06582111815032e018801b01962ebc00380b50c922124427884d030a034c01c87e70bea16742cf847508fa01fc4d89131295607cca4092ab2905032e01c801b006202d44248c670f66034c60e884d185a19b44278be1000e19245c981851c6e2f240658c0b0bea31f42ce859f188e11d423e807f0ec6449c9b58bf6819702d4018801b0076034c60e884d185a21246338185042102d6018801b1726034c60e80390fce31949a088250eca07ec605822517c20aa44298c2d05724fec43188651186032c5d780b50cde2d2462840cb830a001c00d803101a6307401c803b295607f4323946118a2262c3d88a93083902d6018801b10a630b42758887030a034c60e803b008606c406580b517920f9c3f882bb18a2032456a40b5819613ac0c2801b0062034c60e80d506822d6c1eb894305820e244ae8139026602d408642c189da13ac0c2801b0062034c60e8ae704c6099c4718017016624aa0d8c04309d213ac0c280390062006c573803b137a26fc4e08ebb149a25dc1608b3313c23ccc3f997ef0eb2238c593813303610b063da82650eb106c64df8a4d137a3aec02184e909da13ac0c2801b0062034c60e803915ce00ec59989e108e23ccc4b987f30b5a5fbc3ac88e304ce06c400b42b98062006c15c8c50857f268c50642b98062006c4298c2d00721d940c280d3183a00ec3d88e2d08de10743068a3d019203543558bc92ec21fc45fb42a98062006c1128be103f6302c9a080d3183a00e43f38c672562314423784930856521c77642618682327c7249002844b00c400d81fb181606140698c1d0076215442d8c67185a08464e68c5083f700e4018801b18ca1d949a0800701a630743f3803b0bea07ec4d884811fb23a64b198c51185a01ac0ff873b0c521ec415c8baf179206945fb93fd22e63bf4633885517c10616003801b0062034c60e80390fce00ec27285cb18a21ec40c28be1109e215442d9341256208446338c2d2c664704a1b866d252e2a742408e5703fe390c2d082031cce50d42438784830b001c0c291210423172c00380390fce006c9a09213018a20bc34694050b41061601c8031003631443d885cb000e034c01d943703f630b40c2884918ca4d043b2963313623a64240806b03fe18a44f982b9175e2f2477e81a517ed07ee00d936c830b006c0188c6701a650dc5c98379007231443d885cb000e30743a6860b0cda217432490cd18fa1674623847508fa1d8c4d8807f226207cc185833902b62f24aa28dcd175e449c5fb415b87b64f3c64f412f97ee4ff45628bc8800f00e400d80313016001a06cc18511c501d683d908f2bd5001e01c8031003603646328765187634cc06986b115ce001c4298855185a3e1c5f084eb09d22d445448a272ec221bc5fb839107360e6480984ef17262b8403a8c8c800f00e4018801b01b231943b29341187634cc06986b1183a2b9c01d8c670fbe3cac54e8a9b153e302c4dc8e4314923a8424087590ff604bc42d94e7000e2f845c98ae1192a099c31e412f807200c400d80d918ca1d9461d803b01a630746338f2b18161ac44ff40d98072006c0188c3b1a66034c3588c1d15ce00ec426884f109230b45f08c6709d613b427487b315b22a6c54f89a1134629240ad8ea120f65fbc3a98b27167e150c3fd86a92151034e01c801b007600c40698c0b03f630ec69980d9109a21246a1822518ce385c3a7812e81b300c400d80d3181600e40fd8c3b0ae6098406c87e70e9a00ec27282a917ee084437986ef2cc637dc0fb81fd2cb22e4c5928baf0b46010c03f8fab18a2121c56e42a9807200c400d8c650eca07ec61d8d3301a6302c01d82a918ce214c42a8f8717c25d845488ea11dc23142154c7651a661eccbff8df9185a297c42d82172ff2) (ReplayFast.packedGroup 6 0x31c6368b87011a309c39c8bff185622941648059177a06946c0885d00d61e3424180ef0dea47ac0fb86290a4a36a402d8657223e0fbc9dd405997460d0402c410f812200cc5f588e711e2236c4798e6b184630bc08785e530f1043e0198beb06ce2112019c1512b2e0244087808d11ae30ac6138713022e308c6368b870bb606d44678c2f1746010c1a387ad0c5204bc41b88391a1600cc5de818d182218944288c28831b376c6964033868e010c1728713041e00cc11e412f98da2e1c5d180430122043c04688d71856309c38981171846233c617812f177a083c91c93ea825f146c0f180331af9018e03185f32f4a5ad2087cc6d2b2e2e8c0978c2f012222945678b87068e043c4778c2b05ca309c38a87b703d61efc448888f044a243411c89d514c60e7cb3d87ff21261dec597818c844b2e1cacb8ba30122103c0878c8517fe010c4778c2b184e1edc45281eb11220f0c1a381fb0e2a572c71541eb81222294207812f2b2e2e8c5c38347021e23bc61581fb184e1edc38a82e5185e2b3c54e8a9f154608e47218ea1123642dcb3d9093073e1dec494897f012223bc61586dd03d60d546be95dd17fd07ee5de976d2461043e5c38c27081e0244097888711fa1cc461181b52b2e2e8c1a38c2f021e2ef4bb68f5718221794acb8ba3041e0d1c0fd8e471c863b5419182c9019221642e28c29090e36ea0fdd59717460d1c0978c2f012222944e98a9d167a339411282c8821f309c5d1888710520d544ca8d5523ea461c2e58a4118223e2406480430926043c5558950836307f439c836b04b209741628fef1bf6575a097c40f012222944728c23109e60840d88c110fd62a74721812f0e720dac0fe81fb10fe26a20fdc73903fa56dc6148c11105201bc5ff846f184d04be04888a5081e213cc1088e5184606c460887eb1546246c164882900de2e8c9378b872afa2ffc09797d88363213c164809111ca20a403788a5007a2e8c0ab8bff025e5f6461141578f424222097c82920de01ba05ace431d3d024604880b5011a04bc0ab962f0361055e61381fb170e04bc05a8091185e055c615873110820dac5d1827918223d5cabb807d17fd09e60ab8c2b0e623fa2112c8591851055e05a808d01222fac61788ad184e04bc0fd8b87067a0f443db8891153a391c64e815683f740b4ae2812f062a03da0d8cbeb17460cec414806f116e016442782c8825f309c05a808d03f630445de962d174620a40978c2f00de5a5c5ff872d01222fac45b849303626084b128211909630a20fdcda7177906c60978185909e30ba097cbbd1b4e2ef4bf380b52d2e35b4c3c85f7184502d605a8731025e3fa4608412f81222fac05a800d185e061408b8c23025e2e1cab784f9177906164438eda825f02d439885ff152d02d60978849185e221c76d809117d6045c6118b87030a2ef4ab78c11016a309a0c2c117184602445f581b5110e3b6c4248c2f072e30ac4288c290eca23342c7962d17460b941a391832bdd055eb178ba282a332145ff412f90a230a4613858f1856045c611809117d657148168ba31af22ffc0a68c7b14c62ef4721902908de304205ac8510b1e30ac08b8c2301222fac80d8bff0e2628ec5d187391fd10246613969717fe024408b8c23081e214461480b5177a4ae44249041185630bc46087652bce179460840b598525a5c5ff8f4d1746309c38d8091022e308c10796951d82212448c8c2b185e4d6c37f40a39852308c61593510b1e1cb43b28df8812302447608c2a8123309c7a68ba32d2e2ffc70a8b8706ce26649358d4f0b96308c6088f89092648cc6ee405987b648c201dc5732d5648fa01cc089010a1a5a018c7b71a55001e018801b000e316442c8be110a2319c01d8bf70796212c2908857185a4d042728c5100722f2402c8e071b7a42345728c3b0f6e195c60e85e118be28040519633252e17043c18e9b23aa07fcaad829b04e627142538ebe80b300c400d800718b221645f0884b18ca00ec5fb839710a2319c1e58857185a4d042728a9b00b226843d787b70706317c12f976280730244018801b000e316442c8be11096319401d8bf7072e214463383cb0a4200e45c98857185a2b9c19e8de71da6525c1f18c1d042a032406680a3211a2a6c55180591342246c2a283850706107c5918b3302660a0c2738b2e8147195c32e85c30bc230ea048c0310036001c62c885917c2212c632803b17ee0e5c4288c670796148442b8c2d135e391c4d08a9d070a1844846403b8062006c01c8b93000e316442b8c2d10b22f844288c6710964d04632803b09ca034c5d780b518a204bc5e483db041e032c4d789b31c8e26844d18ca1153a393c38087af0f6e121c62f87831d36028c3af8c1d04be17842e083830cae21ac4328090825f02d4018801b000e3164425934101a613941a78f7b2282069424186471469037636686cf3071036e96a9116816b00c400d800718b2212c9a080d3175e00e45c98857185a21645f0885118ce30ec9a7865d016a2f241ed8e09153a391c0658c5081a754f424194aa81970d0464e40b5803600c40038c5910a2319c42b8c2d18761974425934f007221645f0934109ca0d3c7bd9141034a01ac24194e30dea07dc02d832f06660f0c1f882791126072c8ea875f11ee1ebcc1c8c510722016202dc10115921d7a01cc0310036)) (q (ReplayFast.packedGroup 6 0x4a140bb830c813f027c0c48ec126460234429838a8313062404f885f0cae11747c4808d264639ac030c85b06ce11c442291f52e3a58d4030807f0b2e1664b3196671e32189c9b48087095901861b39411061e0184181447190b6002222ec09f064e5a542fd8707074306241d084330eca163c00d80070eae292c5248e4314c22a9c3fd83991e9d062642888571f11027e04f8f8910a206221fcc4d70b4906260c4809f1f12235c21983f9071510ce4938c3887f3027c05184330c5a183400d81cf0312027c7c488d7074e0fe42c783a10eca1d5c6428a490a46298470e443387421d940e78189013e3e2446b858f0036001c3ab8a4d15220de443743a7813e2094acb8f9886f30e5c9f5409f86f2062442f885311fa1cfc0f58229013e244cb18437990b60b2404f963110a6073c04683cb10be006c1fc833b2642544c1078ed51b6a391c4e988570f82524a04fc09f10ae0e8204fc37907f2073c429808d10b60b241e5801b0cae002499094690f82339454e8e43104a4bf41aa8a9923ea540c8c3851d0e362c0c74b9625216e4b645658c13013e19a464443798312217c42988fd0e7e214c04688252b124bf20c4c433074221447c4970708660e841d38851011a06240e7885f06f2555cb18845d0f5e38049908a9d1c8e20fc76a85ff122511761d3845d1d9e0fe222ec3a708660e844289631039e0e5c046818900364c8454282d7102e070c9914433874e06240e7801b0cae10cc1fc845d2c6211c47c488550592100c41f849f08560b241cb8a8505ae49dc40e449fac62073c7c483f91052006c21587af041e3b544d98ca10be21bfa238c45d2c6210cc1fc8189039e006c429808d07a220fc9908ce5153a390c7e485fb0e36540a22ec1892aad110e496896088673b3c1d3c189074e384c1fc43a78856073c1d382c9072e062400d885f198a555cb188f972d5d10ae61a8399182d0fe65d2839917410f9e00394e8874f216c42a8f88874330dc60c83998cc6196404688530145062632b818907423e2404686630732249c1d387651832216400443a7924e0234331885f182e542c3db8927011a198c38381cf0036217c735873917fa0df45d08a69295a31b45c24399874202340c4866307310e860c4885f10a6028c32c8f3f07410546021932b02a201021d0c1cf031221541648853014618b432c87070036249c1d08bfd0ae64bdc1e787751f321ce41d343cfa2665d821d3c2c9110e1c1c5d0885128d6494460c43a190be1cdca854189839e06241d0873125fd0e86609870710be30e461a8855100639ac39c8c01174a189442c8c368313195c0c48c351826217c1d08c39000e200c6428c0125ba214461b43a190a61cc41c5c8251f31006e42f838b0036073c93288c518260e84398880287435a74462885f298e214c4528e13198a555c5d295bf132655dc5b3839f990a200a00dc38b10be006c9ca808d11560e7c60988a5186a3d6457b8f0d19e22e246008d852aee58c21cfc38b003602344558c130cee19d4444888d260e217c9ca8f89114a1c1c39e873f0e6230d46008d852daa38542498a43148a2e2450f89b70baa2d641068c8b10ae15f200dc38b2d2a006c1c593030733217c79f401b87160e6442980a30cb2217c61a801b16ce5a5439b8802873b3e7c1ad93a3240a201c19783310fc25cea00dc85110a6028c32c8c37081e124c00d963130d20d6c9d185cb065e0cc43838f2e8037028c32c885f0036013c5d29577093e0e6e63688028037006c96e43998716214c051865910a2229442f83f32c62200c91780372d2e3b044cc849f174a30042c785230b9655dc1e7438b90421ac21bed8671bf22e7a189c36506250c8e7fd832316a90d766338c0f18aa2e5c5d98bcd041e260a191c7b730a10c5e2538f0285c3208c7c842c397ce22cc60742c1816255d215dc65313090aa61ae80e10665024e4148ae1018a172c2d080930b9e31cc24080c1904630ca023c04706d203047624151929a24c2049c82915c231cc2e5809325f1043e05188231859028e051803280df55c46ac4033905200cc037810e806707ec611926b055202340a88ba3006630945f59821101a30a44258d9c85734dcc2c08587074e003a154c033184a213c6ce427984060d6c92d41fb8066309441481fb00de36720fdc033184a36740468151174600cc612882903f6239c4258c290ec626642f28a412fd230420fdc6a117d607ec5de82a9109e09e2154c15117460d1c5c385ff1f425cac25d4279811a6084164815117462fac17288b500664b0c6128acf184e1edc7748dbd153e2a8c750891b2cf61ffc3bc8b7483f72fac04688b502a22e8c18a833b03f508962f293ee821304248f541eb86ea2a920c6c5e523d62c0432a4151806630940a8803d1b3905460198c2502a200346ce415182a200cc612818d11ca36720c6cc111856309c2bd8bff184605440198c251cc202344678d9c82a315ec5ff836b006630946a788431d9e304461385f71856308c730808d0147028c097c849185d043e0198db8814700cc34e409186ce395439c90910096560202ccfa91d0a4342019c03310b20162019c09100662fac4798c2311e2239c46d8e6b185e043cc3c8c270e722e8c3838bff011a22946148d5b01450166048803317d623cc61188f111ce236c7358c2f021e61e441c88371a82) (q (ReplayFast.packedGroup 6 0x31a404e8e770bf6014c5ca822717622fe41a38c6105ca07ec0198c4918a61c24c238aeb090e170432b888f153e2a8c750891b1df61ffc3bc93810eee14ec42c82c928423ef48b682798aea017c50442278af6089c0fd8053013a0174c3b85e501162afc20d4227845201740fd8033013a31246308c530e12611c0298b9518d22bac207837104163034c3b808b187a5c5c6ae8f6b1b522a7454f862f0c56281a105c5fb1e0907ee04e805d03f639dc2fd820b044e5a643a196ec844f215c1058c3d00ba31a404e81fb1cee17ec6248c6118a61c240298227083609e486442278f4617ec4ca805510b6261c2ce420b80ba31a404e81fb1cee56342bd88570f4601547ef959b06aa52a20fdc09d18923184629870900ba611c0298b950962082c401808b2b1a307c23485d5054607ea105c4b118a6027402e86a10716179410581eb0e8e39ba105c05d0962314c350838b00a62e542ed8c610ae602746248709308e04243208227090e44dc02181fb976207ae42b809880a717fc0298d2100ba014cb5388a503d61cfc3838d9518d21b2c10598728347157419981a300f1014e629805d06e607ec7d088a506c217fc04e8c692a260314c1d8aa903e6076c72f8ccf223e307c02980c90786495c54e89b90b6e534cbfb8c6b217a16921b9c1fb1aca30f42ff93c528d21c1c7d08361013a01746348c53308e544c062913d2efe2aa421f8d97168d07ee5d8809d189201746348bcb18a6083c0fd90ef1c2a30f445288f118c20fec6508a9f2a263daa0fdd5d5013a017463480f70e7a52a204ec05d06e61384b45809d03f6314ca69837b181a139c63444e1813a07ec62994d306f60dcc02e8c69181a1384a1084e783e231841158eec89c307ec60f809d181a13842ea8c6d172913860fd805d10b631a4029837309c22294bf3840489c3314c02e8c6909c22a7478b980089c3314c0fd8c1f013a3034264c9b91ac50dee1b981fb183e0274606805d18d230f499294c70b9a13248db8c5329a60dec42c8c5b200e16d4ad7835f153a2ec438d90de86f702740fd8c5329a601741b984c9236e307c6068c3d0b9a531c1bd8c692842428c064817f06aa47d48c344c986f61324a348bca899301741b994c703f630f45fc8c69183e027460683d113ee314a1b9c1fb013a0174629926b06f60e2c8248f0d11e22f2c5d8884106e651ea1c5d4ff18c10dee0fd809d00ba1cc4c3f8c6083f707ec39895ab03f61cc44cd81fb0e620dec0fd87312bd10dee2f280a083f70e2c8b18c61013a30342f2838b1e962ec4396804d00ba31a461e93952e2e314c264978d172a07ec8f586291b525dfc32b847083f711a4373805506f607ea267c1fb0e5a0dec5888da884f3017442c885b2efe597413c935e89930e2c1b38d5487171794630809d181a01746348bf904560e2c61e88fd107e1c1c39c8c53308e2ec4bec814d17c6356cc00438b84560174634838b0e72132493f8859198d13261c587390992132e2f2963306aa4a5c696847b1b8913265fc86cb172a0e2c39c8bb1068e31841728c530456179402e8c692c6607dc94b8dfb00d637241c8942123fa50ba1c5cd5506aa08ac04e86cb1aaa0ce402e8bcb2d16132465a80c9071513267f486bb02110e2e02e8c69308e387c448409d8e6e018c2fd809d2afa01741c585fb073b1cdc353967f1cd50e2e02e91b7024b180436440638bde3f6202ec0630716049402e438b90a2018c2fd8125108a0dac092883f11b62a5c9c08c611892314c1c589952c290e2e452812519a2018a092c0630e6e1cf4428938118a61d0c5d88c6107162f2c62d9521024a28f21c5c0630e7a1d0c39b838b11b60d6c7cf88d12a0a21441f988db022e0e7224fc1db04450e2e42880630e7a08ac5fc8c530e6e31843a18bb118b64e044ee837594c2049652480071ea1018e08b8c3d10a6303403188d7024a620460f85cd06ea2ec41c5870718a651146b08a150406083c4ad8bcb1ada05746678bf901920b8c2ff8b9487170dd45d88117187a30340928c1f0b9a214c051988100c6235c420833907163e4c9d18b9530d6010c629944529a61c6c5068a11142a268c4fa895b000e25cc0888de10c250e2e03188d7107e17fc0928c1f06ea045c61e8c0d0b9a214c1c58f1286eb21541648853024a307c08b988100c6235c39f8a8b22ba21045fc8bcb06ea53521c5c12500c6235c62988412d1e0dccc2e42e3808627aa092c06311ae3fa4031873f17620b8c629885505922fe446b8c0d1b4e2f2cbf980630e62235c72d812485c72c14031c06307160b8c46d849f1a9e3fa41b88746893f018c1c58c4918a63184606871f022e2e544299881183e4bdc8f642e390a6045c031838b04562fe46308c0d18921c7c61e8b950bb65c5c05192f708ba1fec5308a691492245417188512d8d1176428938080c7018c9178bf880c730346308c530e26045c61e885310a2163c0319881183e534cab9406398a621442c78c0d18c21c4c20781172e2e30f422e959700c62ec451d8bca88bb163c08b8c3d18c223349c087fb14c2292400396c68717565c5d88117172a0e2c5fc986b068e045c61e8c0d0bb63184396971710a6028c62987ad2e6e18a460f8cc323d6255c234949887172e5463095971762303408b8c3d10a6028c46d836718a65cdc6a78c1e86070dac6aa418980da) (ReplayFast.packedGroup 6 0xdc478684eb04162f1cb188bbb177213bc0508bca89df18b4bc9850d014500ee2bd84e916fa13bc5dd85d10d4258c45db81b509ce2f0c5dc850f001a00ec5e3450f89de2eec5e18bb909d2012c15b8bcb0c5a028c4298bcd2f262f1c39f836b2bb2578a277c2b70c5213a42bd8108856f13bc15b8bcb155e515a15bc4e916fa0adc5db81b509ce1a84b188bbb0ba21abc51589b90af64f5215bc4ef17961a842748b7d06e23c34275820b178e58c45dd8bb9056e23047468ff48a1b214c5e644eb86e217942758d5489df13a45be803d177617443509631001a2f1c5e180a1176e139c0da857b00762ee2050c03d177600345e384e906e2212c10580a089d71ce41b88d1b2bc513a663684e901ee2bfcaf144e998da2f04b4d85ff24262204a7844e7976e264c0118117115a2f32270d8290b3d0bae2418d6684c7083c38d80cb0682010c4d789b3134224346508385070608f496c813704c60baa267c4a7253d0f36890914a85eb53dcb824215842a0f3418e40798b02161c47a94f9250a241c0ca81c500f20bd221fc34d201d106e5c38bd5068a327c1ed83e3196d0fee2b686a519321082031cbf118da2e344248117186a214c6138c530c5a045c61a8c5300c6172c2ed8c051f6a3f62031c117186a06d462783fb0d5e1ad4a37809f2e22018c60243fb989e28ac5148a2d04723aec5248ea107f631342c78765080b001c3ab43fb822e30d40e18a192bc230145d485732f4d0936951824c80572a0448a8a77042e00aa1f2c34f0b0e160495690d686f74e6c327437985f653221b9c1c70c9217e46a583b92502167a1b0ccdd1e590bbe477873f107d0b06abb8c40837b01acbb74129801e1a04bd440e5837a039409442a3809247c489a425586f25312113c0190951056e1aa8d2d0a3a216418b92ad0d36447c2e0906900b50176a46808c80672fb4a63908c8047014c00688e500460174019840f0c9217dc2ce859f026b3d0c294858c8067014c427803282630c7c4d6810c8067014c011926b006502865e28b7d17722d245e14033909a0b2487381170066239442586dd001a163c02e8b81022e023404585f717d2210c6b6866d0672056c5db405d91ca14b2011c05311ca14b40298e270c02049c08b88e50c02210c19c96930e861cdc383884d006612c404686a1001a213c42582c92056163c02e8f630046195c04e80a118822ea4627880d18990286815809d0142315caa88bad2b462f1a050d02b2ff222dc54e94a31c8e390c538954f090e20342e380c9251502765f98bf5176e2fc45b98b9c8047226454e8a9b153e2a8451c8e471c862924aa9954f0046574c5f840239d4222dca5196232c524b8c3b1880d004604c45bd405d8cda226454e8a9b1c8e390c524940f2aa6553c686800725c5014e02e8227026a014c2fd8af70e7a028202ec227026a014c60682550bca2c14050873f181a095409a8b051762089c5e58c53041e014c5ca8341181a095408485e5013a01746348bf90836265c32389b306023284b2a4255844e2f2c6298053172a307c12a957717610956113813500a60174786873f014217dc8db4227826a089cb6b8c3c844f04d40298b95044e172c2ed964f1819089e3508c5300ba04d4029809d044e2294a639207278a5a3c57b835b0bca1c1ca69932504aa284465083e50e0109562d78c1e844f1a84629813500a62e5404e8c4900ba095460f85e5278a2fe4c358abf17621c3c1a38227181a0b0402182030546290c5228dcf020a044411d80b106aa078c18742a380a62e542f286a100ba04d49e28abf1762089c5fc834718a60274624870f30d631a438086ff090e401c2e086570546423482a42278bca089a160c255183e1794350805d026a4f1455f8bb117f2014c5ca8c0d00860b0432b977f223a32d406489eb12ae32842438c53013a31245d8870f00ba215c6d942c180a62e5409a8255183e17949e28bf90d42017455f8bb1068e61ac63482ef05472a745508955122a3c7c661425598a609542fd805d18d2169ca6982c104060a8a160cccf223e0f0c6f542a398a6027462482550bf63034386805d18d2198c6b0425580ba31a433185a718a604d412a8a271556593ca69425580a62e5409a93c517f21a8402e8abf17620d1c629809d18921c3cc358c690cc6169c3578629044e3034a698043155625444f78111058225ca113d64f026903f607e8a08826b017409a840524d64e520fdd5ed1f6104d66308053172a0274624805d18d22bac62998470e1207ec0198227176204d412a8c1f2eae3b2454e820d041e08247218bcb292257d46b28ccd187a17447b24255826a49ac02e8c69013a095473b85fb026a014c1138049176207ec6248c6118a61c24c238c3d1ed62a747218c711c9e0fec2438bcb0406334c2e0904101de1a6c2a9843f15f22c8401f936b01d909561138bb100ba07ec6298c6100a62e5404e8c69096261dc0458c3d2e2e35742674135844e07ec029809d00ba04d425898770e8e179404588fd107d04d61138bb100ba02746248c6918a607ec5fc8ee918c20b940198709308e014c5ca8aeb06c231c485b82a3183e39ccbab8255146e5244afa8aa30a3233347b285d10aea28144968901026a06a490d436198d2314c7748c6105ca1c24c238ca11c862a7c5318f6b22163b5c77d87ff125a1ddc86c42a380ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15941088543014630b4040810f014604bc9cc82b7185d04be1fe80a3185a1594097810f184613a45de8c11014630b41db84e702be29da273c4ef09cd13a60518c2d021e04bc0498c111846086c617818517aa0adc2748f8b19d62a744dc8da51c4220d45c383430b1913a64248c30856f043c61180a3185a22c4925418584360612097c0a3185a15942ae8543021e308c0518c2d1856231c09782b7076e13a429b82b7186223542a245378a6e29dc10b900316e115764758545814630b441181e9184914de0518c2d106a208c1a28c250f424b245c344df87b61d841f3432d83ee6044185832d24e904be0878c23014630b45de84df040615142438577184e14dc3808cc114ee04bc2778b871fba1574a3845778a8a121c5de810f1846028c6168c2b118e15dc61387111cce328453f84ef170e4b246fb852f295515de0518c2d09be2ef42b2810f014630b46e683b703b602040ff928915d2112e1a791b11a6a112c07785008a8b043c61180a3185a309c2a2812f91624e640978c308a8b2ef426f82030a861514615834f021e34a45c384ef14fe32846f886ff18621ebc46f8a470ad358743494545821e308c0518c2d118e32546508a7f09de34a45c34543814630b461385370e2230aa26fcbbd09be150c6158537814630b4613870b0e3214dc6124543977a057461880a3185a043c61188b12a7e0f0c72f8b8709de29dc10b854510960ada26fc15d1862028c616810f184622c4a9f83c31cbe2e1c3f384df09de29dc10b88910646224a277c10f1846028c61685dd043620d46178823069a16b46e6415f9162085cad78c26821f057c08783fd9862028c6168821025d05ae6b491f682bf150c2778bea821f173c0878c250a862fac0518c2d116615dc61387b702be29fc53b8217111e32840b5889082bf2ffc0518c2d0e5222cc410883502be30ba0b5c5cf184e1edc0b580a3185a15dc5ff854317d60f541e986a11d4229b42b48b0307f905ae2bb8bff014630b42e78729021e30940b58bbd0a862fac4598ba3035a55241a88b87018e309c2ef8e5114a629fcc108ca11bc6532c60885f18bc24a5a2e7cc2b021e30940b58bbd0b9e06045d145cf821e30940b58bbd0a862fac0518c2d116615dc5ff872f035a2e1c7288a77042e15942a18beb014630b4459884f109660842a241ad8bf206b220dc5df1aa105ae0518c2d104215dc5ff80a3185a05ac394854317d60cfc45986a1185e44845c38e5114ee213c20d416b814630b42a18beb067e22cc2bb8bff0d4230ac10d8c2f109e44845c3841b0bbe29dc41a88230e0e173c612816b0de1173e0518c2d0e4613ac2d6cc2503fa2e8a2c6c82f174515de0518c2d104215da2bed64512f515e694c80c527f20d4c3b582a5065e26047054577814630b441190f31d3230922bac0071b3d15b60fe80808acb208461744df89be30aa2aac8f50f1208021f6c5890e6620521f5c3eb07d9154617d8f388a8b1b0c6144543814630b441080a3185a30bc040853991da07a229bc8471745106e6488217014630b48b3841a8533216414c44a1894235ea291c34f255a112c2808193010a127c19a451d9a7e25ea289c1c70bf2352c942901289df028c616834906962e8c2d48b8689d7028c82b8c2c808f5c7c2fe80472a1113a60518c2d0bba139e8098b8689bf028c6168711184d0ade617821b81462084616416f98aa214c61340a5814a0c320abc0690bc205ba050cea30b321bd201dc03b2bc602844248bcc814300ec0508bcb004600345e381570bca17ec15b415781422f2c0068bc700462efc44381572ea222d410d884f09d5086e05081271795055e050884d17950286a2b803b89be2f340ab8bcb0076139c455926b177d00ee274803b190a2ee45be80a1177617545e1849317321c6c021821b178e1cc40f8899b177e58c45db9857036a2aac513895113de1abcab58de112e5086e274815709be32145dc8b7d01422eec2ea8bcd17962f0c3f397912f26028c5df85f72f1e216cb198cdf04364a5a050c4df179a055c5e58bc300762e6427485130e622f1c05087b70a3a21642778bb730ae3bdc905902b05ca47f2277c51d0386144c0ab8bcb0e622f1c05084e909be3214084862917722f345e18b7d06ce49ac04a8bbf24aa13ba28ec4df179a2f0c2898731178e1edc0ab8bcb014200ec5cc8c8517721c6c5e293b51ab659ec97a9163176d144e2748c850a1a441c06481090b36355419c85e5107e22941b3851324925b62289cbb70c5213a401d84df190a2ee45e68b7d217a49545df9751036a176c21390670d5d14366aa85e50b420c1c37944df89d200ec02481170a1a2ee439b85fb090249dc26f450d82ae2f2c08b8bbf10a62ef43168bc30a1a1cc446b8fe9177658c49298a0d0a23268c287c0070c25143601d8b9917862f2c2748b7d1a922f1a0abcbc309d200ec5cc8b7d10be00340118bc7177e055c5dc850d10a62ef4b9b8bbb0f420422286c85f00462efc2748b7d1772176c0068bc7179a22d45e1850d02122eecb188e3a8a1b217c0118bbf001a2f1c5e688b5178613a45be86290c8613beba88da889d72edc5e6803b173213a45be8bb520564c6c77a42b78fce2efc5dd803b17322ee44258bc52c425fa2050c8a911822f3408b8bbe807700ec5df80230bee217caef95e280772f0c35082b70076) (ReplayFast.packedGroup 6 0x14c3b2960b0af62c4cae9819300550156427885502f221647a3805503fa02ac04c802a80ab0d9c15b884505320064029809f10b22154383934b0b1e0234a2a8a9d1c8604748af82b706ce2a7c75089b900763dbc02482a3153210a405587a32cfa1fec01580550ba23c3c7bc42a390b2163c00c829900761d1cc1582a2856f21542fd885b10b20064029809f011a163c14c803b01ee0a8e6d08dd31af236da08fc11f0a0105e64278855272900b6207802d02f200b4207827b12160a6400c803b001a014c462969d182649dcb0b80f730c6300213dc117004622b4046419387fa28f2016c02d109e064a0d0c3fd141a494a016c829005a2154097402d856e068442c8429190a103c14c803b07a209ec54e81a110b210a46368e430032012cb1e82a30b1e35e41778aa7023a027c1c785cd00590a8e14c8859034210a4207803b18da012cb1e801903e20e3c42d840f053200ec1e8827b153a390c0d08859085207c4b258c6d003200ac151833d8cce305a151ce4303e20a6442c964b18da26e4443801900760cf4929956305450e3e7808c00867b390c4dc871b09de592a177c85b0bee390c723829900760f4400c885918da577c3648dd31d2238120d0c40f053200ec1e881a104f50a8e2078299003200ec6368169054658f4642811d154e46ec5838295171909ee443829900322164a6b88912c8e3e9c0f8809e83430a6401d83d1110e006442c8a9d1c8e068407c833d16c2553460b956307cd068614c803b07a2221c42c81a107ce3e9c3e08c6d171906866218c6d171d05a6063938481e316e45d0402d93724f5200cc8590532006401680f1001a2154029808d04f605a40d08831216909ee078800d00a6215404688ad003205a45f781a181e206660068193904a014a0b4cb0501e303c40b48179909e08aa0b4c2b701e221642c7802d00320a6401d885f104a2fbc6228ba718821c5464040f1909e49ac42a93950032215405580eb90b600aa016c01910b2179401e802d1b0e026401580eb06e23af49ca80aa81d7006401e802d1b0e216404c802b00a6420c42a80ab90b2163c029808d0a6e200a016c03d0bca0bbc04584b10059006663685e50156342c314847b0b422c0442c8299109e21549c2885b011a00ac00c91170cae3d9c34d926b0456591c04bc51115350066055847b0bca2c042d0850d10b6213c685801910b202142038097196a362c0ce80f0812f0214043885b190a2c049c2884f0b42216414c80970326068407580f18caa27b4032827b0dea0c241c740eba17a489c41c8dc481570a640558c85155e03dc05680f1010e0684254911c815b17948ed40ab8156179442c8299015a519407582110b42167c0b480670c8a194c0bc864b0056014c42a8a7b011209ec1c783c308163d2c0cc8fe9086a35520ccc299011a216438387310b1e4c244488a9d1c8614dc8af4169815a519421c944300d902b6055807f015d02ae2f28169015602b41088fec82d305a442d81991aea067465a4543924a033448445378cba0ff47d744ef96f65ce45d044eb813e3d7c60944e98d5a1abc2b990f089cf306460d8c1517d22ff446688bf0ec61c7c5b140658a660192239c5330a4a1d7a21cc5e52f7d0a6642d82988217014cb3e950b021639da14cc8550531105e2e588032cfa542caaf84391ced05365d08bfd029a306a14cc299056f213c02940a780a600342df80a71d5d0a6614c82b682d305a40b68e2886c3064c0e542b786c20adc046802b10b24bfc32e802b011a217c9de83fd1536460444743fd93460fee316850e875f17342ed8b8486c3216442f82b7011a4ef401583611cd623f4b168d79075e08946278c4d2ffe3012112c08d005635e41d7865d0c5a217c47e8fa1277a51545508915044a2f6c62b422590be23f47d0822510be02349de802b1af20ebc32e9455153a390c7018a9f1d42368434a91c523fe086a1d7c85f277a30e45f68c37186a2e943b291ff146e356c609436183021cc4af4836085c7176c17143618e6251a41aa91f5230e33f41d7830c856f0adc2fb835506c242f49db928d018e4a5a1b0c06b1b910ade6b288250bee217c046802b17de3104b6b8995115a059c6228707056e2e9c1b08a371c3a542c6ad885918850d8642c8428856f5b5c6228c41011a49f401685a901162e2cc3a950a856b0d84572421b890e4c3488e8c1a830b0b245f0412f811a319a087c7911739028e17b82aa81032dac3fe402b805606145ea402b814630b40978beb00560d241a58ba3170e39ec051856d185900ae10d8c2f014630b40878c23005617642ee8bff170e54243d0808085070f2c5a78417165e0a0c1c1409386a644c4bf597dc8057024c10d8c2f025e2fac0518c2d021e308c46583fd0796221c567882308e6309441a87a114ee2a04541802b042e245448d8dbd211a35cc7c490a525922ffc5c381b5002610941fd82b51665024e10d8c2f025e2fac0518c2d021e308c46583fd0796221c3148823184a024c239883514ee2a0454182171b9e246c6748dbd211a3e2435192c9084210945c38393072a0ad42a58941134a0adcbe64473814630b44118c2508e61c1c275912b17450ade0518c2d021e308c0978beb1196212c8528c2917fe466ca9242118bc64252049c10f1846028c61685d9012642945ff415f8ae2426a097c0a3185a)) (q (ReplayFast.packedGroup 6 0x234bc78da0835f31b408b808d00320b240118397079617dc17281af132a5e3c0158ae51546246c20f8347170600c45c641af98da169c00c82c900460e5c08b808d079600ecc2b831b22a502560b381250bee0254015978f054626545d082731835025630580190592008c1308397022e02341e58167024a31b40d780951742306c5c282e5068e305c20f87b7157906be0b38c6d00320b2408b808d04c20f2c092803b30ae06bc5d68c1b0376163c8358db4835f059c2fb80190592045c046803b2c664a5c1408c6d30ae008c1308397079604941398ba1156e2decb1b81bb0842107c2c78bab035206bc16e876511c653a2139c0190592045c046803b02ce31b4c2b802304c20e5c8a98f972c6e305a130c167024a006408b808d17ce2fd4130802b18da0bbc1398be885df00c45f84261973a2fd40b381250bee045c046801905925e3c1518be918da58cc4ca8b81278e00ec1308bf28547006495790691bbd09ce04a902b30ae272204ac6cb0bee008c42f8117003258cc94b806b2f32025442e41678046531413982a300320b24011811702ce0232151c1250bee0ce4b1c41258bee008c42f8019024a0a8cb58860706760d1c01d967d30761dac062916b054a31ac2d242b7b0e20d1c5d642a38046217c08b808d024a5ac400c82c91dba059e1cb83cb0c0e20941728c41083e059c55e4273a64e008a0ddc1bb0046217c08b808d0bd6022c3659633252e01acbcc8095278e556c01d9107021224dc41c9148812b17acb19929703fe28041aa89950a8e4f9c265809504e607843698221020d06ee2f588ef022a35b401d411591de353cad281f1242a008c42f8315022a191c07b8301090e557c42f80190592209425c8e7728562fba037c31500de03dcc2b406f9216023418a80f7001a0064b1b8315021218a40378b7b037659f4322938480df1f9c00c82c907b601bc5f68be7173a176c38d820f0196010c6da89b3136a1f343e5890d122a08ec11e9225051101be0068053062a00641648d59174a06dc600907d2e02200c02189b311a63eea028c85100de006416488530056045c15182ef0b1e0adc5cf8c07158e3004604803d00a6230431687652e8a236c5f383c5072e5d845488a89149a33247a8875900a20e1215bc5e5064e0bbc2f28315056e233c01e87ed1a9e1d1c3d081158bca167c8f5811502110ade177858f022e214c015831500320b24029822b071e0adc61b8ad3174a30e4205862902125ae497f440b8eca1c4c1cb83c5079e5d842b78a8f15222a247218ea11992084c73396f9070a101e2468b56856f014c31682b6871f2e74acb94c4856f014c2c7801905920adc2059761080e2a54389891b071d102e18a8aaf2701101e00c82c92ec22a4454a8ea1123637e41c7cd5930e10ade5d58d79175a15cc15b42ef8bca0034a9b8a970e7e12e2151c06f17fa2e84b0b81171826306442980190592163c60d87130ae60a8c5f488cd1092014ca8f82b78eca0f3a151cba1006e2124a85406f822e01bc32b88510546236c15b809f02390ade10785e5196a44747f489e90192121c3838321056e26cc2c79064854721440378657041e08a408b831500320b2415185e5109232d488e80530192121c15b858f1af21c0c5228e43136e298caa8970108c63b84aa742b7841e08a446b953713d2351438242a384520c5400c82c917d2027c1e2833b00a600347b1406f90a201ba14cc3fd145101be037811d9092014a056c315186e5bcc5b9406f8452045c18a806f182602b407b8b88815b179408b81b710be083c114801905920c5407c80ad081e20eca9b8802815b045c6008043068203e40db8bed015a2c142c7406f80320b2408e82b700de0a6438d82a2856f17941148315056e0bbc1c78b0501ee2e021c7c74720f25312177c2b710a600aca9b987107fa28f45309521261e48bc5f942b780320b24429802b1daa0ff44d7429980320b2407c834100de0a8c0218298854717941938be685331794056858f2a6e2c14a6240ad822e217c42983150212179410786ff148a04144db823b0642078c06480ad220e063419385332476531208ec853005618b4114801905920c5460c8bfd0b7203dc5c2806f0bb605e408e40d1835603441ec81370642391c49c41798f62116a08ecbe910be306c760950a80ab010c85d402d97d2073c5f98bf117ea2e045a48be6803300b402a802310be05e408e801918da5ac208ec055004600b40bc85f710be577cb584019805a05e45c080550bee2fc400c8be9023a045c046829910b200ec5ce820f10b600ac33695772c4e2f9c38786c917dd05e69358054823b01549358055022e023401188a9114a00b414c801917ea46b4ad2852d2d3d01560168299003200ec02a811d114a05e45f48bf112163b3c93b80f7173a2f9cabb8b8082f3047400c8055001a014c04f8859053200ec42a8ec3133602342e587070e7a22ac7b78c13186a5e745c48b171801047602a811d001a014c00c885910aa3b044cd87070e7a204208ec01900aa0034029809f005a216414c803b17d22fc408e8853162600bca898be7295e2e0454e89b923c504760168bed17e200645f48055001a014c04f802b023a06845f3411d801a014c0168bed17e221645f99277011a02ae3e0853680ab00b400c8859053205e402a8bf5039e2fcc5f88bed109e) (ReplayFast.packedGroup 6 0x1c5454e8a9f1546390c750891b2cf61ffc20f842522da469c28c839703521dfca488a12835f008c61a801b011a01cc609890b17da0064164800d0e62014c422809f0b964234bfb8a9d09923002039c023023a2e940b381bb1caa3004021801b011a2fb41a38019059206bc0db8c391ff65fe46548a9d03c608e427f851b00e506ee00c82c900462fb400d808d0796242c0b3811d174a0d1c5698c33186a1c3c77481af18723fec17297f9153a2a7c5518e431d42246c538967b0ffe10948b68c930a7606a449641af8046003401885ef2f9d006e01181af1a9e233c40181af1a9e233c029802311ae30e46aa801b023a2e945f68e55186a300427f885114c647fc61b41af8046304c08e8ba502ce03e45f68c35035e2a6460081b700861754abb8493007613e461c81bb0406333c20080c919fa16cc1878a1103c624346be41bb868e09a20d7c0231092200a0b1caa919fa461a00dc8a5023a059c07c80230032353c420884318261c1c2e585fb1802058c006873100a630d400d985509e2358208ec023023a06bc0dd4261804600f42f2936e837700f440141af823a1ce4181411d82ce03e408e836b041606bc02580de835f008c08e800d1005047601181af037604741af88252fc230ca0ddc1af06be008c0dd880311fa3c2a0ddc1bb03e3213401541bb811a008c48581af187230d4609816730ea49f460041af8046304c0b380f900325bccbbc8e47153a06bc046890b26e906be0b380f90032008c6099779136a25d401d811d09d615ec6004167804606ec6098167171206bc6ca8c01001a61c45f68019059230d442487130926023448583cb2c4a212c61b41bb835e00f40b341af82ce008c5c4982f0975059e0b3805282df51a42ff802300321334062983b009a00fc8b583f882cf008c5c48c6d25fd018e3f388cd0dc6018c62040958062008c04a890b02c72124115409586aa00c46bc802300320b2404a8bad17ea0adcc388c09036a176c0218163011a0f2c5a083911bf6078c4b88a9d1b7a4f5ca6b88570645058e018809517ea61c40da8c09056e2eb41aa80051af2058c21083c31a9e447c671820301920b8c428889b12ae163c10d9064812b0d5402680232f6200140188d79012a2e745f38b810ae6176c02181671a9e214444d858f223a121c89b41678062008c6aa8d4f0e8e002c47e409586aa013401197b1000a00641648095173e2dec2b985db036a059c04687b71b7a2a8448a86b30cae613c0048d5482cf013401197b116f62e7c002885300562124029862d28de340c5164095809a008cbd88005006235e400c82c9105201bc5c18ab3012a04bc424805325ee20a400c82c9012a04bc429802b05ca46a45318a611c86268c85b8019059215cc31683cf000e1dec3be86fd080e18620b1c019059204c61cb811c812b1edcbec406f85ca0064164882924de2a1c1e58397023a04ba002c031009a008c00c82c917e230d45d48c4f229e30142b982e500de0254bd88005171a28ac531834724de06d42ed8013150e4cac51783c907963b1c6fa802702c605bc32d8fe6812b274c002c23912aa01bc6028ba9004630d45f88031009a5ec41aa8b8d000a0d1c0da85db008655ea037c0230062313c8a7882900de04bc0318c4100fb209408e406f97522fc401d833b00320b24a298031189e0b94011914f186a01bc85c8b8d18da58fa037c0192c6d00c6026802300320b24006805300621cc40378bf12d3a30d42f28d552a6e0ce404695e9007658dc6ac978d171901be01887310bca2654011807d012a2e9400c82c900621794a9b808d07961cc47f488a51aaa0ce401d907d00de40cc6da407d80621794a9b808d0e623fa44528d55067200640118b9d06aa00ec815806f041e01f45f9409580621cc46aa836d00320b24018800d00a61794a9b808d07960e5c3988fe9114a355419c80230a1a441c064809516f606d459e89d913a62eac4aa806f132a109a04ac00d00621cc400c82c90bca54dc04683cb1fd222946aa833900460d5401d806f041e58dca49807d8f8236d2018c00d2abe0034018807d1a9e235c046801900a602544129424812b023402680232f1a00641648053012a215c08ac8250229045e09b8386822b2fbc6198ba7171657449c5409580320b2401192ff104a2fbc5d38b8b271a310a03ecd45001a014c2d3802306aa00ec028808d00de5332018c00d00a6169c01188a512165a746a7805106aa00ea011c019022e008c42f8031114a09ec11581f12b4a01f42fb8bf1173a2f9c421833906da0d5401d902b193a5a7c4d981091942191c7b98487060100c600c82c90046045c04685f7006207c447795a5107e210c19c96d706da00ec81581150116391c54e8ef50cae0024412981a81170064164803b23963ec480b94728063025401885f70046217c2bd95df0116542a018c0950bee577c8c680190592008c42f8117011a17dc04a95df2d6215ec73b802b024a1754c38882500623102092c3cb15ca2a744dc885f1cee48f4a4d4095812a00641648117011a09841e58167024a17dc0dd81af30e2302415b80430baa04c401d89952f1e4c3415a802a826361c42ea8117011a17dc00c82c9117a035433c80b1026106ee6368117011a169c00c82c90bee2dec0dd8845132a0ce401d8c9f1c8e2a74c069633278d06ee011885f022e))) (q (q (ReplayFast.packedGroup 6 0x8c27c84171ad900fe0378053004601cc0028031013e00cc00d80190592023448580ad1b0605bc1d18a9d1546390c48d949300c626542e5803f0a5603c42da849317062d145cf403f806601cc0378053000a00c40468023121602b400c809f1b062a747218aa31236524c03182c907461f0408a86ff104a080c6a38ccf223e32f40b4851b00f65f0401f972522d64e3c282862680c71c1c3989348800b01bc02980330036008c00c82c90b1e08ac031808d11fa001404585e51a9e35b419c803b205636d404e9637041e35645bd408b800a008c037806311fa0064029803300e602b41aa82252aae39c4004400580c602340398033004600640028c4f288e4c72031c0730046022c002842b00c5022e03780530036214c015862d00e608ac0458355014e2fd4c388c09175a0adc0da80430bb63a3c60d80950bca35544e9874712aa483c6a040a780de014c00d862d045601cc6bc80330b1e008c05380b5012a27544eb8ea1122a0df43b28bda816b00b45fe8ba115b62e12053c06f00a6006c316822b00e6169c1cc810f1f82023e2e88b828117014c00d8853005618b4115802300320b2401d80510b4e0e640478fc12d5d01be424801900de00ecc2b8033109a00ac039800d1af2163c00d8023011a242c81595850cba36d404e84d5011622ec1078109144e2dec5cf862928dd01be426800d0046006405388a5119e023426a801b0066213401580a7119e023432e88a500e600346bc858f00320b2407f800b028a2a7454f8aa31372390c750891b012a38140a6925300de2bca053c35500662134039800d1af2163c00d802300320b246b68d4f0b9600b4424808d12163e2434a84131b7a0f2c26a9625153a2a8c10d8e43123602d4702806f80de2e0a039cc8500e62e342bd8c412abe2ea40198c4d17e2006c011800d08da163c62780a72c4501ce0dd8073005506ee01980230032214c426808d121615ec02997f708520ce41aa803b205606ecb1b94930f820f9a039c0330036008c039857b0bf635b44ca88a50e0e1cf407f88cf00a64e04316825510de2a5448d88252dd103fe019858f06aa182c00d80230032023432e93d7153a390c37f86fd0406121c667911f2f82067c34d911d01e6058a053cdc100dd01ce2bd860b0066006c0538b9d174e2eac0398bad0b7e233407f876300362334019858f0076006416483c510520f9c139c849025d03fe019858f003203fc16440a78c16029c039c00d24ee01ca053c007007600cc2c78273014e393c38a8edc84e700cc00c82c9147a291452489b72a9e554caa39526814f217c006858f014e393a134d6bd17dd06ee00d80230032014c04f80ad10a600ac93b862d04565abc8968125824a286c28741258076006c00c82c91c8e26e478384ef2e723b545c040ad8046027c485808a806700cc64280ad006615ec428884b10ae01ce03980528067212c01940b58f6e4f5c54e8aa1016a24542a08b848067008c0198851121500ce428803280c7006c5f88ba9180a313c0318b8c821f006c3168023013e043c6048b8317ce2e7c27490ad00dd043e00d862d1f824fdc5fa81b530e100ce0298023006606ec00c82c9011a043c1b5962f26de5ac4a8585cb024a06be42b802a821f02340298023013e006416480ad0036022c08783a310ae35b49eb802b0b9606ba019c1bb003202b401185e51a9e35b419c836b10a200c4046890b2056272442b8033005506ee02980ad0046229442888fd02de06ec13080308377014c4528851004623f4056804b021e037c0b7936f0b96042a087c0530046027c0468019059202b400d83a30116215c01581151c0e043c5f48b8117ce1c6c2e88d9a822b014c00d802b011a00641648023013e0e8c0b781af0b9621143988114835f2a8c48d8aa1122a2a744dc862d2ed6494c2ab8b83168a2f9a045c08d003240acc2b808a82df023400c802306720dac1aa80312056027c045d653011502b642880ac82cf03142ff836d154a008c266801909ae44f4187916b0b4904760d98a20815b31b4056884b023904c6b53888123bd04761b680230bfe4dba056c0ad109605ba056c36d109602b478d80f6815b008c47e918480e7023400c82c900460452019d85700a6006c316803b045600641648397000e00cc6ac8b7b14ea2b42019c0190592274c4e88e47134637947f98612803700cc039822b0032006c1aa803b004600cc61c816717da04745d28347186a212c056407380320b2400d83550076008c08e8ba517da00cc61c882900e604bc61a81311f2d01ce00d83550076008c08e8ba517da00cc61c8167068e30d49ab91bc8067008c08e800d00660e7c018403380460034029801b02ce03e400c8c13013e01cc54e803324ee30041aa85d530a900ce0118019059200cc04640738046059c00c801b01f2304c72383552ef1006e08e816701f2008c5f680190592006c046890b00e6304c0d78c39001a014c04f83a3211a5fdc54e8c01137217546b141af8046006c046807300320b245f683cb12161f9c9ba811d035e008c9748bed174a0064164801b011a0b940398c130796242c0b3834701f22a7455182391c8e246cbbc841f072200fc6fd81e3046e080c6678cbd15da51920d7c01b011a008c0398c1300320b245f683cb1216059c08e8ba5068e2b4c36e8c35035e30e47fd937505ca) (ReplayFast.packedGroup 6 0x1bc6a7870705ae00ec60d8c1307b615cc45a9414806f00149358367006e21344738d4f1f1100de32b808d000a49ac1b3801900a6027c2f28d5500123574aef984e805b03e4002926b06ce006c00c82c90b4e17542498037011a00b41e183db0076447c1988203019216cc4dc8a9d00de014c04f800d000a49ac9ca808d003638ec61c804f00e71c346b0406f800a49ac07d94bc809f0234006800524d6006c02993952f26586ca2a80d3175900de00d85d5000a49ac2d3884900a6027c6b18a0d10a600ac4d183fb000a49ac4248ba5006e200a016c01b0baa169c006800524d600b461c804f00e661d471d802b013e01ba039c887001a0014935801b272a0c1442689cd005500b6443800d000a49ac00d8399247e27dc4dc9395060a2a7499f400d800a0034760955f000a2c140068ec12a1600b40028ec30b96266c383926b001a014c582809f06ce006c2588fb311e23b3c76080730076058c57682031ac101ce00d8005160a49ac00684b11f6623c47678ec100320c544a7402d800a006c2588fb311e23b3c4cd8ec1160a49ac403803b005a06645c582c1174d00b6002801b09623ecc582926b133623c47678807005a00ea031d5eb167d0186223888480bb22d46d4404f986a006c2588005081e06dc389804f174900ce002835b06620d8471a401b800a006c0198af70bf6018404680630af649ac1b38127259e4e546aa80490e0e017403d8081223e338c03e820301de4cc488e8bd12626215c03940818af6001496780490bf62664956842f1d2612942a9941119a62c8457c936b28c901f600287b706ce3554383911f19c6080c0779331223a195c82e407b800a17ec0938af724d639acaaf40738d3602242a9849f16424d5202ec00515ee17ec093926b1cd6014ca4d808d00320b2401d83db000a2bdc2fd812724d639ac967967d00a64e542bd805d0c0e1edcc04405d811a0064164803b07b6001457b83671aaa1c1c2fd812724d639ac967967d272a15ec5d6820f019626cc7238ca1153a1c0402e848717a1018e03085fb000a049c002839d2a1501862fd8327000900ce00d800517fa1794019986900760144602403380362ff42f28005011a00cc6008b0506ce049c6048d5500a64e546028e770f6e00f44478a9b134600fc1fd802a807f17940028367279900f632b865d08e200aa019c01b17fa458c002401b800a006c019926b180100ce2fd800506ce001454688431a3623cc401401b8b4e0014350803306b6006c57b85fb151a4f848209869114a023401f802b00c200f405c40618b4e1a8401f802b000a17ec9f0835b151a082cc349041114a02340298af72cca058c2e88aed03b6077c9aa8dfb00d610bc19880c901e63d9464b858f08e6413201fc0050bf60d6c54680190416410442295130012058c01c8b3115da076c2178dfa807b014c29b87b72abd006e002803307321a842d3801905922b1c01e800d109a212c0cb8fad19e6163c604802b00362e0c3838c05109233540468499092e22d4b438f651536271c2ba403d807a31b473b403d9cee006c029800500660d6c1cc803d10a600ac1f983fd06622834bb9403d80a6001401990491812230401e8d79173e169c6028ac706b61a8404687b714e62a7454d8a9f1c86268c7508f7b2bea42dc0af9093034a01ac241803f0056495442b85a300c2301c37f80392b06080c1968cfc807f0e6400c82c90c5a1bb201ec00500660d6cbf08e768067169c0028033032e00f407b882f1ced00f60028f590bfe1d0cb0c9199018a135c2d0403380760014019803d0bf6049c2fd800515ee00ec642832700a61a8400c82c9011a4e54b3e80d5161e07ea01ec03b00662e7c00d8b8301aa0d0401e802b156a28544db8321041e301201ec0190592214c426802f00a622ac0fd403380320b241cc86a1000a3c341b8820b00362e0c06a80330056214c426802f272a0f6c50788928067001478683710416302400c82c9156a26e454e8033011a22d46754033800a0dc4105803700fa300a016c051182d009e28889d080472d5c30d401b8b9a023a008c8cd1f950016002836d0022427457f81668023001401184cd0bfe01340988d20800b00cc00d802300320b24039800504520dac00880270b1e022c04c802b04c200f46aa805304561174383838f0c5a5d845488ea1149a1014a7740278022361c0024011800a01cc0258023007e0044006975d0b96037c0854011807e00cc0168019011a001403d8d831542245454f8ea1153a390c4dc80730036008c2c791c5010200ac0458027180a2e0c6048c0317fa39dc0088d110f7217440314027875e139c91e8026811700141b5807300961ce48fa81b081030dacbf0809880f7006c01183a71f1601be4268052805b00fc00280730066006c01188530056585c016884900a6027c31683fd1452298498781b50d5e17442ed8bfc80c70064164839919aa2e6c2498b83158e301c60181b500ea001c9018a4f14a2292448a928314c2145c040403f800a01cc019801b004622947678e130b1e08ac20c88330e0e00b423688cd183610cc8f6403190a600aa002c073003601bc0298005006200fc429806300f6022c19e8bf08117008c00d807300de014c002803100c600ec01f8853005618b404f812500a101ee462969e80c701cc002803100de014c01f885311ae)) (q (ReplayFast.packedGroup 6 0x145d740b5800a30ea056c00515cd029e0028bf6813f001447f409d800a316204dc005179102660028c5e812b001447b4091800a3192047c0051815023600286088117001460e4081800a2e4a03ec0050e9501ee0028c5080df00143a24059800a311a029c0050e9101460028c6e809f0014570804726c500fe002927917924e945fb403d800a214c01586b118ca3e1c309403b800a4bba01bc005268100ce05b80ae805f237436b402d987a61ac90b401b83024bc200ccdf70a5e1fbc73d92c723ee45aa006c00524222fda004c00511f204d2002c005005e00aa002c01b000a49ac0168c35001a313c2b9801905920024620871f0066014c4258197109201bc2c78c4d011a00ec3b1887c806700b4a4d8009805a00cc60b800524d630d400d800d189e0024040805325d618b414c916e805f00b40198c17001a313c002926b186a006c429884d005e014c01b807b17521eac42b8c4c806f00b40068853000a213495a8053003612c40178033182e313c9358c351ec2215c9b04033801a00141b3801b09623554019803f10ae39f2019c02d001a313c002926b186a17940938053064e02341b38d550e0e353c4528009003612c400c802b0c5a5ffc6268037006637dc0c68b8d00ca3fd45138217104a516c620807b0dea07dc0ad4037800a179409383671aaa0034935801b096201ac03383b313da484c08481a52a8a1d1a019c00506ce00cc2978188806700142f2812700a600b471480c700da120ca4d4009800a0d9c00c8657006600dc2f28d55064e023432e8009005500de016800524d610aa019c02d000a49ac61a402d801a00149358367003612c400c82c9005a08a402887470102014c02c8887272a00cc32b809f007a447400485e518723fec27f90691a822a740638ff9112200ec1e181a5223e217403584830f1a49a402d403380660034002926b0036013c61c85db001a006c258802d045201443a3801900b20204002926b110e4e541b380370bca3504063807d0f5e163c0458a27042e224ca4683c3034a447c0358483020211cc8f5408b801a006c258802d045201443a3807d0b1e070c02c87cb0f9a1ebc0408053006e00fc015800524d6013c61c862d15c60064443939506ce17946a080c7006618ccaf586af244a069c4968921050201b424191eb0dea11cc184829701360b344e1407d801a006c258802d045201443a3808100a600dc01f802b000a49ac0278c3900b2221c9ca8536809f003400d84b1005a08a40288747006e00fc0158081000a49ac02c8887272a014c01987b7111e2a7427f862d1b5100de006801b096200b411480510e8e0204002926b00b2221c9ca803700a600cc021871b00320b2460d8acb18261edc2b985db009d016601b800d003612c4016822900a21d1c04080530e3600149358367105204bc8a688db064e353c2e5809f1836304ca8f885102f2306201bc00d003612c4016822900a21d1c040805300661c6c002926b1052169c2ea809f006e04bcabb8d63007628440ae8ca104064bdc37f4037800a49ac2d3800d003612c4016822900a21d1c0408053013e124c01985d5008600dc38d83670032221c9ca8aab13de12f4234808b00b22a749ba9455291a0f0c0e183310dea07dc67e405980360034258802d045201443a3808100a601f4bc985a7092600cc2ea871b00b1022e00d80330baa00b402184930e36001493585a7001a12c411480510e8e0204029809f00fa5e4c55589ef097a11a41b380190592134c2d19255117a366c01d4081800a239c0f4407d800a49ac0068ffb1872221c2d3801b005a1c6c983809f19dd014600d802d0e360034002926b06ce5a5466d94bd1aaa02344528053013e014403e8ffb19dd01f600d8051000a49aca5e805306ce355404f9695108a172c66d88a5011a00b438d800d00325e4c03e8a9d1b36523203ec01b00a2124c00283671aaa21142e59695011a00b438d800d00b326e486f84311d510146002926b297a014c1b38d55013e5a5442285cb19b62294046802d003600cc021871b001a00641648c1b1596304c3db8573009f223c02c8a9d153e2a8475d8ea1122a43fc8498b4a806701f4019808d006e001442688e7009e0144015407d801a006c019808d30e200149358037171222d43db80532f262e140408537005500de0168229001a006c25880051eb231b43a3402d800a49ac1b3801b096200b401b903f1332049c422807d011603140738439009a093c9428312811700145bd807b2cf90206a89803f2cf900de0168033011a0034c38800524d6006c01b802b109a544c0299793171100de0168033006e02340069871000a49ac00d8051114a239c71d85cd07362e22028c033011a0034c38800524d6006c70a89991712172c45a97908067006c00698710e26001493583670962214c01588db245e0c9c4248d4f171240fc02983a1118218b47e0402d81f200149358367003612c4016808111b65a540288d4f00762e840ae83f3048e5c740194081805a03e4006800524d60d9c00d84b1011a00dc0278053272a01f46aa80810e8e2eb45d2803f1b5218b40154081800a0d9c01680f9011a013c03e8d4f001a49ac9ca8053006e006c048880303d600ac3168da91db901f60028ba12a1601ee39c8172809f0034002926b06ce006c25880190592212c47394bd2ada) (q (ReplayFast.packedGroup 6 0x197400387c113462924287861b20f61d7428f813704ca0a1c133838100be2cbc59d802311322ccc55084950a9903e604b87a100b103de04b8059013a02d405382250846024407c808100f603dc54e8a9b1372268c07381f1086a18a42874435886a417c0474435a4a64b2404542918a3e017a07cc4230122089404b8059110e02d404e876101f2213c3d08439030a0e0c04f807b00b210cc05383cb036a2764672839515420a4448a8df485231f9c05684350522017a21cc1611ad244c221ac0a70796016405687e70866017c5a0828720e5108e4338419012e01643b08423086a020207bcce51e2e0f4407b44359d36023c44380a7016a20bc05b807b000a1c6c90e808b07fe026c0b481a31d99108e04e8419012e01643b083a7086621a4211443381f2029c01f83470863060405b442380f6029c05a81b5044a276405380b5036a089421186af144e085c78b807a8847029c1e58185016a197407543a781f23a6c079439b92aa01020aac5e3090242849348b010f421f54035840681b31c6c0218347036a1abc5158a291466255472189a31236044417192d90c2a184c763815501b1024e175809280bf017c52b878083971c1c0e543838b9640e40794159890605647b6436fac1e11e41d78d0b02c6119c2de918683973f2403d401784ce005a08bc3a70736003a04bc6dd02f2106c08b84310ec20edc097807b109e061407388eb013a2214772865105f2025c0438085304634e4b0890f70e0e162c3a080b702a60b0c04d409791d6221477282f90ca601ec04b80891e821c1c1b79013039637ba1b7c84f030a039c04d91bf02a6114422680b706de072a04bc8eb110a3b9417c86530c5201ec427818503e2039c1c1809b012e607a1c1d2ad25a1045e36e8179022e07c2174c84f0309045e08b81850dba213c0bc413d800a04ba08bc0b5086204bc0538433086204bc05a80ad013a1db43b78117134619743e387c90e9e04f43178b2f166604dc30d4117822e1b740bc88731492268c4d08431025e029c1e580b50cba089404e876f0eda1d8c0568897153a2a8c48d80070eba184c132862f0c3624a41bf89ab0706023ca848081168206d41a395ac822f027421886dd083605e43b0884f01ce07c408b88850c52144421a413d8f8e1f243a78617026e04cc7534117825e029c427818503e2039c11280b5072221ec898843307961dbc3b680ad13422d344908117027a225a08bc751022e2d4a09ecaa312362a743b780ad0eda0f2c5a68929135629243b18439011e542409e808109ca2d040da875d068e108c13282e8887326841c1c76d0ede2cbc1c183850ea60994133813716ae2ccc235848908bd10d609780a7030a02d4219ca9b1c0d10c636e884902f110be20d92cb218e19640288d5f188631045c595f50ed21d9c24c8ac08857178c2cf44298596291c1a788df049a15a2213d6f5175a1cbc604441b813a02643b18058883302743b28098882f15640a542dd879204dc1c2411d8f86332a022c5730bb2232453687fb0ffe0b7420c8491082e197c498891f083604740da90ab0089106e35a8df50c5e2daa20cc57311921ffc16e828d14da176425f84b72156272c30f86b50cbe196c317801e882f15cc3598fd702390cee3ec8a46834731dc04d833b016d03a60748c8703463f6a20ac7fd0a321ffa168ce5f05a246c2054c34f01510dde38a8376882756f420a436d915614da0d4c1a906d9011e2d480468817182c34f44078c161952200c60b10b90fee305869a802b182c00a43f98c1614221fbc60b0a0d052e30585028287182c0a5402b828600aa1fac64100550f3e322802a879b190c01543af89f600aa1d3c68f00550e8e33f802a874319f4015439f8cf600aa1cec63900550e6e345802a873313dc015438f8e261d9446087b10ae60dd43fd43878e3612ba1bec4b3096904d62cd813486ef22dc51b42af916a5f620bec2af02f90dc60b396c8800300044e3436d8cde4a0a0c3c33b030d0dae465851486cf5394048432591ba0c921b0c145273d0d7e0348d6a86bb1c6c312435b80d243821aad7990b250cf6b7e8090865b1d94b46432782ce50ba191c5f511410c6e39a917c86271cbc21f4305869a106a181c7290a9d0c060008ccc85df22e4302414f849a053a166c10727a5093646e824c859323841fb42c3869e53d200ec8ed00390b062fa898e856f544404842af9f220162142c651221d075614281d485470b0c04742998f1e5b6214bd3e3012109eeb7780b484e32c3402c42619cfe029a12ac1952d41093e313802a84630144411930a8457026403d80b70e2a065a019c0e3006500160029046845300141e64225800a452a10dc0050e49082e00286b083f7001415741eb800a518a0edc00504e1070e002835c830700140c14017800a005a0ddc0052555020e0028082836f0014b6541b1800a50da0ccc00520b1065e0029720831b0014bda4179800a5b020b9c0052a6105be00283f482d30014a5b4167800a4fea0b1c005294d057e00294be82b70014958414d800a4d3a0a2c005046104c60029338824f00149d54125800a46aa08ac00524bd043e00293348217001497d4109800a4bca080c00526c503fe002852081f7001488240f7800a410a079c005164903c60028ae081cf00146a140df800a3972065c00506ed02e600288f8816f) (ReplayFast.packedGroup 6 0x3940df88f5012e05b400782f3069e11320b6c035004e05e407281bf004a23d4872809701120d3c9a98551241a127c0fb81d7066903960128027012e1d842aa8179006a23d436b8581255a161c22882f3035502f6a16855b0a6900d601383b7250a0ed41d981790c8e0562012c027012e1d8401a817911ea02f408383ef05e6363c0e68201110a161c40f819b00a60cbc2f4843d004902f642481f111ea02f4956840b037e35c205ec5810ac20decc034035804e025c3b080e5006a05b41b980bc82db212447a810707de0bcc0e68201110a161c0b6819b0b760cbc21e90fa839b1af443d8450806b23d42c487332c1e207c01a8200817b23d40f8808b017a212432b81b1039a390410a81edb046102a072c027012e093404881ed0e0e01ec0978657013a039410188611cad039604b81ed0e0e1ccc03d8735009a03941f7953e81cb0274047802711ea025c3b097d7020e04bc04580e5001e16041d0856121ee273485e85cb1e8a06c2072c3a3139a172c0d8835901c907b604b8761004e23d410a81ed001e0bcc1f2881e842b16042b0881483db027403d88f5010e021434483a30d0a608c097808b27d20fb405b808f0e36273476f81b0839b1c1c399807b1c5a023a0d5c1ab039a4ab20d5c1ab001e07362c09523034906ae47a81bf1add05b62c388f506620cdc21d843d033605b436b419b85e60b4c40d416d8b0e206ca5987e4827b010c1a0823c81f3119484340bd909204f204bc09d0ec2009c04d80f9017a066c0b68091014e025c04781ab030a0e5c001809b078a01ec05b81a302e61c6c10789af194a26849ed41ab80f6029c047809b000602dc0d1871b041e215403d809b025e05a40028ca482db029c4248649206a213c09781f1030a05b413e859c833702f405380f90136009c04e87610832026404888490c9204bc0b481bb23362a74723819b1a1616742419131109e484cb19897b030a6224040803f00da07dc185831f1bce045412480c9011607b42e1826d020d066e2f085f9011602046f382e8817b03e404b808f004e02743b080bd083202444248649040207c409784830dde16740b7c7070b96178404589cd00f502f607c802702de02f40348232817b05bc3b080f9017a18dc2d0416f81f2025c047809b004e17842fc808b010201ecabb8434817b03e404b80270ec2120c05e92850b32120c04786c10bf202042f0808b0b2a026c375816f05f602dcabb807a82df03542e588f51e82205c40f8e1b0d7e1b3c228845502de0fac16a8339025e06140078c9f033626d40e6824e817b03e4241802711ea025c3b081ab017a04bc11394d10592085400786eb0fb6205a113c8f505f20bcc85e806d2fae071436a421591ea5344164816f001e1b6422888a30d8e506205ec48300f623d4047809b013a221c00280bd042a02dc38d820f1f92291465089b7153e1bc4113823900da0aac11b859b0d8108de47a8237037e071c04083410fa6061413782b9001e2014a5986d084730714325823788a21b541e18dbe844f23d417c8813217a3db40e286da842b23d41bc873505f64fa4025961105a6095a05ec887090623d437580bd05f64fa418d961105aa248a05ec6eb03c6221c03d848308f623d404d809d016e1c6c1078fc9148a041405e88172c220b5422881c52c6902f616b82f9046e01b419c80bc835751fc07cc0270ec205e420d9035076e213c0c281f1109204bc81a809b014e03e40b6c5cb0bc217e40459819010103e632488e90b3e0314055c35f2261025e01387610bea025c0bc841b0c9240d4a28859c812f009c0c7841918fa0242013c0ab025e009c20c88490121009e013809d012e02ac097807b0062016405a80ad0ec2212404887730ee218b4003886110d2211c05b8e9b011e1c6c01e88550066061404080f3008606ac50d82391d76390c87f92d902da01d407c804082db023c05b804300f61c6c20787e70062195c32f816d00ee026c4d5820f068242ea0d5c855030a023c05b8007081e1f9c03d8031015a143c30c86570cb604cc0b68b2f01362d6c131403d806202d4045803d057e494a0b6d5350676003c8bd80ef0446089c2e440f992c206ac49640f7826e110a013c07b015604bc018809700b202d43b08849012218b4013808b041602d42878a1b1372494c74d808e804f02ac0978031012e01644248091013a01ec019802701b321540c240418c26423c35740339bee11ec0194027800e169c05a862d044a029c056876101020e9c0138433062a060405b8155011e0364021865f0cb603dc1e38931125a25344b080410266254c4d1861881ef06d4434849b084225844e989490735009e0538081036a18b4056809b078a00fc6ac89d3004e126c723865f0cb6258410a892c8067179c6fb92130a5e101c194816d03ee00ca065c30d062207f406540ab910e025c02c80b5013a1d8407b80f90122043c20c80ab030a01ec0028e9b087e023c3838735087202dc0458d0901360d3c2008f7b06df069424183f524d20dbc696443f80f63a6c0478847016e1c6cb1a8f7b067210fc1a7809a887f0f6c766443980f6487438d8435908e02da055c0f9013a02ac0754423841e5572055c07b021e024405580b4850f11ec37740f9909e01ec04e80f9030a217c04b8059016a02b43b0828703e2008e0118a9b13b50a1e45284388047))))) (q (q (q (ReplayFast.packedGroup 6 0x8e2128c20b039e0cfcb184245872244c477c8651025a168c23b830f03de02ba120c3b1227908e619f970e846f436c05341a3834631e4053422f807e002c41781a2842b34f40f842138a4a0fe2088d3a70221075e936807e837b06f4537417991d610b4310840d110a571c4a34139916a3a7209bc713026e04cc09c8b2f124a1eec1098909091a1bf2038c17900e1030e94b80c313f106f647a8d1d07760eac4c2864d0b0e18844a397c90aa905e65b6874105f6096a0bac14509023154627872b02ea20d453b82171c2e4c8485087a1271105d619c834d171a17f44c0416d8e2a1c4405b410d873a3a6207bc22f12aa390c08695f50601025e54d802794921012012c761004e025c012841b083203dc048414180fe58ccc08826d252d03de63e808f109e06140f88849025e348c04e8649013201ec38980bb0b3a43342418201014e06ec1e5962502ea121c792813510ea02fec44959900f902ee2e585e102d9009604b80270ec200940a080bf017603dc08c402f91ba021c04485810fb200bc40d881503921cd403382fc82334af40c785e12286280468585c11d2a12a42c086d281ef0464072c39f0d02041c3428683031e17848a1859d1a162714a258221080207dc13a40bb8ec2009c04b8025028202fc08c8091013a01ec056808b0176195c0c7808f09260394097803111ba215434397d7030a0a3c15687db02f202dc38d81bd0e9e1f0c0eb870104060cdc06485b7141a268c309861b0c6203da0ebc08b148625d42d793b3036106f6047871b0116124c66a85cb0af206c20bcc73505e2205a072c08b00f6063c04786570232024404e80a7000a22b478b8a9d1c862c0c21840bb804e025c01280bf00f6029c05d88a511ba04bc0028181016e03940c2808b031e023c10a8b0281cb022c03d8dbd153a390c58181d681771d8405f8003004e025c3b08025028202fc08c8091037a02ec0c28239025e02dc018808b00f6029c3f386a1013a05e4047876b010206c411e80e5010e160419282370dad08f61a380430e36124c58191ed14862914721866f0cd6287c0828b5904ca0acc16c820d12cd08e6045807b014e00144568dbd153a390cacc80b7160605e4047423780ce072205dc08b023201ec42a812f01fe00140c7808f092603ac8e08a9d1c8602ec14a41bd8116046403d81bd030a215409780ff000a08dc249808f0b120fb436b86d13046180c9534237830a022c11b80bb8e0e022c0c78287011e1c6c05b8ed101d619b48e08aa10e3a172c05d81b0846f061437e821599422a7c8e080ea837b022c08c809d00f6029c3f386a1031e06049d9808f016e02040d884930e3610cc02181bd0062085445187af160633545218a450cde19ac50f810516be09941598d90842b0a3c12a8581005d06f6053812f01fe0f2cb1241798006162439996092c99046642488e9110a04bc00281f10232212409780a711d2213c0c283cb00f6063c0ba85e104724af468590ca82eb023c045866d11322a744dc8e43247a0a540d887071fed0466424812f014e213c0c283cb03e201ec32b8899153a26e4721818f011e04640458295247a1c1c2e584e1036104663408174817f1d840138097004a05040bc80bf017b160404488e9110a21244279131077a5f0408c81bd05fa014ca5980bd103504662c0808906a20cbc19882152c2252cc1228118842b0d442c082470482085408ccab10dae1b4408c81d2817f1d840a08179004e23a444280971092009405f800f0fca44c41de85871036205417e8251048e344c0cf832e817f021404b802702f2212402c807b028200943b081f102ea102c11b80bf0e1a023a0bac8e9110a1784208859d02ea08e44e283230b12131415042398bc223a479280aa846f009c0bc8849025e07c4002814100f6022c205866d017e023c9d991ed0101089e04591c11c8a2c0a0ebc18f011d05be18781d30dae372c2054141804e19240b7812f004e0504012809702f203fc03d8005044e0e84340823703ad089e0b7802501fe05e409781410112021c04b80270ec201ec0028227046e0e7485e81d7059a07d44058400846f05e40c7802684670d4caff422781fe04bc2c08087073a063c0eb8fdd0bc25ea20ebc08f011647043368a9d1372358c0d681b082df009c0a085810112009404b87610062237442497d70fb205e46a9881b102a0fb439a891100d60a7c209923b09560fe42b14141804a025c013876102de1aec35b86b9073a192432390bd02f20fdc0c7808f03ae089c0a097d6844f022c32b840b01fe04bc04e807b000a608c78b8815153a1c1c86f41d78cae02743418107025e03fc176881b103e01ec00282cf05a61c1c78b8a9d1c861bf42438fab0b8a604407641cd893e1bd20b7c097004e1d84324864b0c8e42f40bc818f02de46e40d5c4a903fe48ea0cdc28f15e105be0c780e5035a022c047808103620c6c03d80b70926010c581871b1486287c0ff9025097903963d78005025e0a3c01ac8dd1145009601380250c9205e404b864b0c8e0692012c025004e025c3b080e5006a0fbc956842d086e160481a937302f2156c14581aa806b009c07281c511ea00948f0808f013a1d8401a884904020ee4442812f03e2161c2208dc302de207a0b6c9cd011500d601388f5004a47840bc80350bc217043688d0b0b0212a201ac035004e) (ReplayFast.packedGroup 6 0x1e84772954515f620d45408dcf00420a041e68629109e4cdc0968a81122a29dc10b80f31a7a1974811811129162e045e78fd700c504b661f811117d902fe18881f3017d03d6023822f001619241e687a1109e094a05fc31103f207aa041c6590cba3082005c84b001500566018c1524a63102005c849045e011c041876b109e07c400a80bf01e6002c0c18c3f172e303c5fd81b5266e56643ca8bb30e5e24bc53f8a8113ea373c1718305019202c475192290b46078c375846908f6260cb1a900912e604fc101837d066e5f041fd400b81061dac05f80f3002a07c4427822f008e03d40fd8795001620d438380070dde622437882870b3207dc07680af04f604b432e861b23de360a005c1f1045e011c041884f017e07ec088800a83f71dac07996d1106a0034088ca77042e360c53b82170cba2f5cbce8dbc81eb1dac079822f008e027c1218161106a29dc10b91af001a03d410a865d1c0e5094a0e813917bd03d65eb90311b7902fe00a884f01061dac1178047024210442f08243018e28042ce81c9026a21c404986d30cae02fc99b80a1824e028454e8da504910286846901d111d024e2948354802b07c442780830ed608bc02381b1014202342cf80b1018e03d44c28015187e2e5c6078bfb036a208c6259599176624bc6e88304802b1dac0d8808d0b3e031c0b181111a16120cc44807f07f21c1c00a8835071a024c53b41118362044454e8da504950446a1d818c81eb060c12180f504710286041876b036207c4427822f008e0484121883514fe29dc540890d042e373c11c8b97181e2fec63181312b3205845d98871008635f471581e304063a8c91d81fb014204440a080b10906069c94992a10d31090e38381b702fe109a11cc23917e62fa456c8bf4847308e460c8c1b24562f4a11cc66d15ca4234a0e8ad917bd052629383f881b70f0ca6b4083845e011c04180db276605245e68b97181e308406a863f18a9052604180db276606c40f8800d045e011c11c8161019623a443880c72c6a1c1c0a442398106036c9d981b1109e40ac0f8822f008e092c53b821719223bdc57295631e0d052641a8a77042e052433694b8829330645dd8c1b07a2466a06dc083001a08bc023810101b6213c0f8902b02921fbc57d8835038729dc10b9337031b34f45728c12829302340c6859f179a30fc5cb8c2117ca02c40a4411b904642d206dc083020208bc0e19213018a20bcb2f830d245207c408d80af025a036c5e68c0f18aa30845d98717092633ea06dc2431f1a08e2041c22f008e4b2412c84110bc208fc2ce80db036e213ca278461090a14a4b2091170cae020c124c83510462e2c2ef8c0281b717842ce8411018e08fc68592971a1e58d424181ff022a0c2c1aa82492c82050406d4259845e4b2402381c3109e094c0f8418d81e603048158d3d0cba2a7454d8aa1031a255472389a3122a0084411850f1716300c5e0826917b218ac4818ed307c610842128c9905622cca129c0f3049629dc10b813104a340ac69e979d1ded092eb6888348487197411cd6471536268c003861a838703cc1178047109e0584815809f0f2a07c497380cb022a031c0f196350e0e20d40e18a77042e324469e9700843f0f2ca1e87ea80df031403741d3a2621e7c6b4417183de5202090c8e9206a05843ce89850f36031c51283112982127205ec65d03e1024e10b8d8280a7390ca90807a809f1c3c03d40479092024c09082f5017a19440238339109e014c142804b009e14740b7879f03fa0282027c1ef009d0566198929901de003c6ff81438a3a01fc2cc85bd1a3101a603489890b4611dc0768afd015e4fd40a140538672011c049812105ea014c05e815914fa05ba0acc651011a087428e4121817a19440298047067260ec062876b02b207bc2d1847701c202bc0b8812104860aa20acc0bd01260bac006834910462e9a037c47d0f51014e890809305ea014c0fe81590696436a029c0bd00d201ac19c804701260bd419181d300a601bc3cf80a1252d01be025806f04a2096410f8fee82b3024c17a81fd02b1074e049804706721dac18582f503fa05be86d834b02b3208c5c540bd8126011c19c91310ed60c3418580c700da07e417a40538c920ce4474805322620c3444280c71309014e32493b31092212c0f888e9008e0ce4034806b0b0e1e6c1af8323110a17840ac8053017a05ba029c8e9109202f402987e505a6375a029c8151036092c029415f9092057a049c0470672029c117822504b602041a380b70472094c42480470672029c049822f044a096c0408347016e08e4034832304ba0c3c32488a5037607c42c3879b06be074c2f085990dae05bc2ac853484bb089432482930a3a1784045808f04b602044258059109204bc0f880050cda01ec38691ec84b71924c1d876b0bf20a4c28e913084a744c403680c706190946025806f04b9024e0498081068e02dcaa481fd2b32031c9319130845f2124117421d843a2bb2120c3af00fd08be427822e84730ef4aa2422f814e04bc0c283cb1096068e04e8025000a0f9a027c21d1bfe0ccc129819f058e1022023c339007e068c96391210482013c1148239014e026c0458185008e0f14424812f215207c2023c22f007e068c96380472242013c128823900b2026c045808f063201cc03d4255877a25f211cc00d045e)) (q (ReplayFast.packedGroup 6 0xce47bb9459061a52ac0eb89b12b5214c423384ad0c42113416b952d115e208c6218131104643f4a204085837202149ce80a1015f22bc09840ab83d2002a051c835266e208c53b87b3028d028609888350f6629dc10b809fa0061fa2042cbe517ba2ed45e99403115e1ecc7b24075804a2ae404e4073ac0a01ea037d1b106a603a2034c3a10fc9018e1d7853480bf0e7c2e04047882a09e43ff402183fa01f200ac62f22c9003604e802507cd002e424800b02be011c00a825b0042229442581bb054607c4090913106be003404e812f00b201ec38680ba801b002c0dd815f008e0054006825b036207c4151802110962b7c5f78bfb17d22fcc39189cd17e1011e0058047109206ea023c00b02be17d432488a5045216240ee40159092008400581bb0452213c0f8800d04c206c456f80148043002c0af8649114a074c0b04015813604bc04081853032022a006c00b0452057c45285e1015608fa005c849001a212c023822f001644c432881d3004201bc964805f0202018c1258a770b56085c1a983b103e2070c1e1806901060054610908d17a500560418ab501920cd410187a7002a31540398c0e80d330fc1e58bd680c7002c1d8902b22621944010806f045e4b2402f8101018a074c02381f10262063454e8a9b137236944d0883515f6208c1b48c33182a2f045ec8ab50192091202fd1210043212401040418192431a010c05f001644c401082850ca2074c1d88391045e011c006882302622e2c6198c15043e2f62010c05f001644c432881d3076208bc02380f303e2092c53b82171096008407a8bfa8043002c010806303e2212c023805f01e608bc898865103a6092c5408dcf1506246c48a8a77042e29e44d085a7062a0ec41c88041078603d45cb8be5181e30fc0da82dd00ea05443c8835102b201a203ac5670cb61aca020ca771506085c48d842100824adc5cb406380be03cc00591310ca2074c28583b1072208bc023808d0a3a07440f8824b14ee085c2d580a30e9a018c5f38bfb17022fb45e78be9039e06341ee90c71aee429c180406394ee16ac10b8a79134603cc03180a100ea027c1e580850a923cb45e940a394ee085c051813f17f5028e53b85ab042e07440798063014204fc03acbe5181e308461f83c70cb24b2c86390a7091e0c02031ca771506085c48d80a1031a4adc210405f80160efc1de8323001644c432881d307620e44117804700be212c47481f10f36161c1af85cb0bc2092c53b8a83042e246ca338063083e108416b81a710361b5c2b081ec80bf002c898865103a60ec4117807528ce017a050cb8516fe603c5cb408587aa0f4c1e58b3317a626ec8b480cf027501d600591310ca2074c0db8021077e0ec411780470bc2212c2ce8a010a52072499b86d30cae028202fc00b226219440e981b7045e011c0d8883514ee085c02f406397f62b945f4405f9096535c098402190920082020cd3d01810086425800b226219440e9822f0082008414281108043011c117800b076244c432881d30082142c1c896d101e6092c5408dcf00422a0c48d8a77042e29e44d0902b0182017c6078bfb06d62e5a02fc891272653cc20f842103660a0a020c00b076244c432881d3045e017c02088e903e20d7c2f0806280bf0efc1de83228083002c1d8902b226219440e98391045e011c0db80410bc2167429481310142535c32b8aa30da6246c0d38421001901060db81b1021620d2005c84b1092002c1178041018a1dac04287ef00be04c47f2811a8083002c03a808500be028c1e68ee50082178c2d08475062202fc0f980ed19a6170c05784a5033a0fea051c075001610ac020409fa382223c32e8c12810b19242fa859e80eb002c1178047018e0104142806d00ea017c04f83cd010a55140b88a77042e213c07a8130810b027c1e68629001601d402f80c700820a14036822f008e05f415d884f10e602140b88a77042e32441288a3e810b07e43a082f70146584440b8f690bc601fc13f84a30112021488683fb0b8d05f6005805f018e0a14036822f0306030432e84c2813f002c03a805f018e0104142806d045e011c42781f1013e55140b88a77042e03d499b41719fca20d4096c82304e103d63d3941f186d027e063807500160104850828500da178c2be81f303e2017c1178115013e26143a082f70146077c136825709a2131c40c90f90b81027e04f81830182221432e829d0462080c0f04075818e002c020828500da178c324857d03e6213c03a8a0116ca003c110826d03c101d611f8047045e002c63e8649266e178c2be902b00a2504ca6b8a9b1492001c4118c4317823104652875d0406097c0f0404181ea002c020805f82c25cb404f404181ea213c078822f008e217c09687e703e2001c411800d02622b5c5c58c3318864bf460a8bd9284a3bcc10f81b500ea1fac1c98041153618ac524892100be2d4c3ab413f9b060634a4281ce825b060c0f882390b222a72088c82302622e2c2798c1481eb002c11780470c9217d42be884f03e231f417080f5024205c410d883514ee085c11c8130821729dc10b882328bd03d6117884f03e2018e99b810b0cda208c0be400b9096212400587a11dca0f34324822f00c603143b5825515f6213c06080f5046e446494a40f5a05629dc10b8c911a7a28fa031c0f5008e002c32480f3045e) (ReplayFast.packedGroup 6 0x3ad409441dd8ce6224a072cb53125a0f84448400b8016039201ec00b007900ce005803283b7002c20041d78016101a0e9c00b275d074600582b6805b002c016401b8016006a004c00b0011073e005838a8387002c29e41bd8016076a0ddc00b06cd06e600594d2836f002c56641b38016611a0cec00b291d06660059716832b002cc35418d801646da0c1c00b2d1505f6005975482f3002ca61417580160cf20b8c00b052d059e005935e82c3002c1b8415f801654ca0adc00b2b3d054e0059538829b002c19341478016059a0a2c00b26b104fe00594b08277002c99241398016401a098c00b02b500ee005803a825b002c0a6412780165112090c00b27b1047e00594008237002ca18411180164bc2087c00b2841042e0058d4c8213002c08740ff8016042207ac00b01fd03a600591d281cf002c57540b9801602e205fc00b18b502560058094817b002c5e5409180160242057c00b17f102ae0058b948147002c63040a18016314a04bc00b187902160058c6880f3002c60640718016307a030c00b078101660058bb080a7002c5f1404f851e160420940418bc2017a01bc2f3001d007601b800b803a002c29c804e803b002c027801d076e212c02080b7013a014c04c8849025e404c4278081030a016404d83db06822dcc03d405980160edc3249807202600740578dcd069e0a9c02c405380a6013a020c04f00a6010202cd6071c162bb2029c00b076e00743249035077226143cd80c7144a1274188404f90962124030801d0016013c05588a511d6213c0208099030a026c05b809d00a604ba027c84903e201c404e8059025e018404d801d016e213c0c280b50cba013c0a9807a80e3018400e8849109e04c4b878823174e310c5ec8e391881014e8018053153901860058061069e002c1db88eb20263dec36f406f8e362732030c041013202d44248145025e212c6918025013a07c432e80971c2d007603792e7003a2124098401d80de002c443808500c20074038804b001623ac1db89070aa246cc03c81bf130a251c8df4071801623ac0504061810a221c037800b11d60edc1b189070aa246cc4278195130a05e400582fb11d61d0467c80711a3a0182042c06f010a002c1db8120810b002c0378357010902860e381bd06f1021600582fb11d60edc80994ab0f360182037c04104e6021403780410116212c682809d011e01ec020809908de1c4c7c780b503e202ec0514085808209cc042804100f60164037808b0132002c3db884b013a001c97183b71b9a5514a558a4b149a07bc7728e43153e1474ac787df011e17d405a4085808209cc020807b1096027402c806f0116010404c809b03e219b44278185303e001c05e8a9a80df0214424800b11d60edc1b18551120e213c8d98195130a0c34442830b03f2193c280811f2e3e01bc0bc409f837e0fc42294085814201044248085025e212c04e80e9008202d4073809e817b2924971409f80b2026404781b7027102162f080be8083212407a800b010a027c61f8c63028a02ac3d080bd109606640f88871172e31740508bb30e560d3441a8a770b56042c5e695bb1b9a0d3c05880c703c607dc24581a500fe303c14284a118420104161410b8332318c3958145069a20d4540891514fe32844fa8ea1187e2bbca908175181e15cc02180152012200425f846908b21bd42d181e3016218dc4c192930a16081c2a1402b88f600aa07ac131013f02f404f40cf8e56612204fc0cf013e021400583b7204e56ec6e6834f01563dec0fb81f110e258d40d2807f230e01f40aa84a11d2e2e4429140cf81ea3ddc04f8085028a02ac3d083831096213c0f88871019e2a746d288350e0e257c21340cf828a033a07ac0a1013f06e400583b7013e1dac425809f00160d3c6e683b7010a051407a821b104609c45c58c43174e0d3441a8a77042e385c8cd92fd0786112c19782c5252103d6425809f010a05144118ad7186609c480f8c430fba03d497e8c151c2e2a7454d8aa1000e26e47218a49122a1d5c21781f081eb002c1db95bb069e52ac0eb963b08ee4ab47b384ce81db0b4424f8e5e813f027c05ec00b076e404a04fc1b92e1e212c04f8f77043602140a28823188609c45d3883514fe3284a908c40813f021409681f1109e02f404280e9109606e404f8823153a4bf45e08b8b182a26e47a440e980160a14a5540cf9ea6197406740bd909606dc0428145017a208c88d8834817b02140a28a77042e213c7a980bd019f0d845eb4085810a172c0518131010a172c06780a3801623b43248c7d0b3a0d6c24180a2819f0214067864900160edc0578dcd069e1dacc038f7b054e0c8c0d840cf810a002c411882d1096192480f8c431782213cc0384df17b103061ed83e6817f1924005980700ca52aa050c00b076e388a04fc8af1ea619b460c8bd3115e1ecc04f4085801614e404280a1015f178420886490016601c6e680c700ca5c62050c08503e2002c4258649300e373415389b12da2028499b88af10463054c028c028143318c62b8c1b1812273462740858c92002c47680850bc216740508c7d0906055c051cd0f0401028632480850bc2002c427884b2592601c03294ab04363ddc0dc80af024e20d499b80a314ee504cbd78bc4810b002c47680ab0016212c02881f111da192442783b7300e404c3b081b9010a))) (q (q (ReplayFast.packedGroup 6 0x328464885ab1b9e245448d92d91daa007401680790086047492982e302a2062c1e48fd72bd6048a016c1d1032a02ac04b82250fce12c4399988700e21964014866101fa00b2087c82101d2016404b8069044a02840118031003a05c403c85d9125e29dc2d59253021e01c20b8c01d0e66620a074c821012e01a411280af0142008c0a680ab032a074400e81fd0e6a05c403c804b0e2e394453b8a831922246c0c081d3146203a20b8c735015602bc029803102fe02f4c4397db00e10536417801c80d32084050802300d2093405e85130156033402c801d031e01e4abb8129820e01c2066c847003901a620788210142008c42880bf00a61f9c018809700d201e438b85d9003a1b744238059025202ac021814d017a083c068817713660c7406683d7131a27c40b841778086176438b890d13ea328411d831302c343fc96c828881a3197c06840cd8bb255dc038820f00861c5c18e832107ae0f6406480cd02c21c045218a45143e04140b8d0ff04760a2418941619492268c00380e7090e32242e482670cae07643ad850f20f60794148414d812e176405087170062057402b8203029904a603c85d90e2e00c409480bd041e07c40a6d3dd00e104a60ae87f10596080c0648071037244ea034c097014200c43c580ab003a211c02c804900d202f40bb8b2d00e1013e46e804f0409046e2f085c12c661e94b7f410f806600c206bc05f0bf223743418df724e6170202fc0c530761dac152928e808f237434185e11a5e170402390cb033e129cab2819b0251015e46f83f302ba1fc421480ef046a2da2023c6830bc2451c70c85c08047007406b80f5104202840298085021e008c0d980a3029a1c445298a9d153e2a8c7218da51d42246cb7d86fd03e6028c38880af01ce01640b08a6d258a0b9410691a70a7612cc1ca8b75008d008e410808501ae043c0578053014203d400e805f004601e402b80bd023601640ad815f030e50ac72385a70386121c54e97671e21046e00e80d71042028402f80f500a60214087802300f2015c38b853f105e04e405594db1ded015e3f3818100ae0162011c0a101ce1b74399818f0902025c8428139017e008c1f340578e32021407a80571ca207140d680aa80af1c6408780af00a629fc53b890d13ea328410b805703c607748468e0715ca0ffc32b81c30b8202ac24385df03c1017e41080a101ae007402f811b0e0e1c5c38c807900b2063cc43856b0319046e410805f017a021406b810f00a6028407a801d035e04e405f8ef71c720f9c54e80590ec2369441789fd02e1017e410808501ae043c0578053014203d400e818100b21c640d78139017e36f4b128a9d1b4a20d42e5811300f206e402f81c481b706b40fe8a7d2a921bd42cc800881af208405080db01461c440d98131010a014c00e80d7017a046c7fc8db5153a083c6d2805903e73414417817180f2394405540d7803a208404280d701b604c40d980a101461c4407d817b03b503ee04b865d111e2a746d281fb1069036e410801d108e016405080db020e063c289803700e201e405595770179036e410801d108e016406b808500a6028409680970cba036c05e8a591c92382206dc821010a035c04b865d025a028400e884700b21c6402d817100d220d4712812681af208405081f301461c440988085003a036c086839d00f24ecc05580d71ca203ec53f8a531942046c0bd81de81b720840f980a3010a028400e80db0236294c0fdc17103e2074206dc0950142028c38881b3026202140a081a509060fd42ce85cb106a29dc10b888f0276036c0f781f980fa07ea0f9c82100a60074050884700b202140df80bd1c7206bc05f41c5825a5e5c04b417b869e3dec0bd81a4837f086c0fc821482f7120c035878d06460086b1a80210de9018e24183f50b4616744af926909b2018c03f403791ea0d3c1f28f7b0f4a0694241864724d2168c29a807f09ea1bd49568309089e11340df803680d30d3c7bd87a51d3500ae47a839d035e00ac3d2817b24d207dc2418f6d19724a1417c82ab04da01a42c0800f074637ca034c8f521ee01a4368417b80564d9c3d2817b090611ec37581f282f70e7437a85a30c6e01fc2c383af222100ae1ce81c5076a031c0bd85a3245200aa10dc3e5069e3dec1ce87a5034a120c93485350482168a10ac34f1ef61e940d2848307ea3a6c0b14141869e019c1da950d2b320bfa083c5e12c664a5c03581a5076607fc47a87a505f248ec155951b0d82050431b81071962166c6939383075108061a78f7b034a0804103807d278e076a103d0a50a660552100c0d303b5016e423834f1ef606943d2806b090649a469681db09fa0c5c02d92ad2a7d035e2f0839f00be0e7468580d70b3d07ee1a78f7b23ea0694696918707ea342c1d785bd1f55036e1b181fd061e4d5406983f501b605620fcc847069e3dec3d2836e83e701fc36041f186ca179c4c040f98bea15f202fc5e1073a167c2ce839f1402017c9b4824f035e386c1cc80f883df0fd488740ed81da60ea0eec3df03b907b67988f2683d721440ce41e99a0a01e20bbc7330bc6084424090a502ee138c2c281d683c7043c572807083c32d64021820d057a1c0a0a5c5e10b3a120c685914302321a0400589c502961e0c3eb875f04ee512a0efc0a100f201c409c94fa80db0f3c1fa806c8253) (ReplayFast.packedGroup 6 0x5442a8029005a2084042801d003603d405080d700f2022403881b90ba60ad40d68182811300b400a8067003900a6014802d90420074016801b01c6016404380a1012e1c6410c803300f201c40e28e2524a5021e075801480cf17b40628df70186120ca21406184661dac1fa816a805b0da49664029873a4eca00dcf6f002b2084014801b002a02bc1a580aa8053012c00a80e70037018400a801b010d00860ae8f7b034a1e9424181cc8037018400d80150672007441080ef018a4a340f88219018a1fc40ae8021005a038424180290a4a119c1118089095901860308015003a20bc07640618036012c0a7801506720fcc6ff815d0fe23deca5581112a9229f40bf80df00fe165c1238159011a3a5c470809e809720bc088401b802a006c07380150036053401f833900ce07f4aa48a7d2b32051491d80c7009601fc26e806080cf005400d814d02dd00860d28067250d006e01080150036021e41080cc809b191c2fa90a50b060b0407c8d0b1eb607dc22293528037008400d801506721e2c02680fd022207c4410808681fb071c71f4087839e0282010c021010e00542d480ec80430074acc9285076a021c00d8d0502f6120c06f80210bc21d8408594131042077c05f8027804e28f2043c015029a021c076c82101d9021e0a6801b012a03f400e959902824a14043808d01bf120c0328020810f0074acc92852a92363c06f808726d2037c00d820107ea0e6408b824e81fb29f400e40ef80b20d0c05e40ed817a0d1405540cd80b20d34055401b802a033400d882101d302bc19f80bc8037033400a801b01cf2084071c0af06920162066c01510420334055834d068a016400d80bc819b208400a80e3017a0d0c066805881c7144c410878b003601e404b85d901da1dac09d9285003a001c0938215090628340b189a319ad01061cf88f50bc20e740208dab1a4e27142ce406d818a0c3c0ff806d00520c341da936681bf592416140dd80e2175c3b580aa804749a437786f52ab642f42d1859d00fe18dc183830909fa008a017c3650bf22602014c5a30b3e1bac65c402381ba4442004c5e12592450c004859c802b037c41080a1002a01e401780ab004600a4051871101c6051c7288a7f1942214408f40e3814206e403c80710bae028c38880e3017a55dc77780591422328400e80d3023d038e0ae8f2f0fe10056410802f01be01c40118029002a02ac07180af0146028438885d7028e20d453f8ca11d4217d400e8d05090201640248851033a05e47878a6c81c7238405585d70146028438885f501c602f406a801d1a0a120402c80490846083c4d989b5227632844ba84872df616c426d87af0cae15fc0a988a281c7014c00e40df904200bc05580290146028438880150046037c03c80e3028e394453f8ca10d0602842f085c1090e21440bc40e380f2177c05180a10e22214447080790d06178469785c102ae03245bc84871b86069c0bc806b148652ac6e7905300b1037e4108029002a008c07186830bd234bc2e0963309460c8c035801d1a0a0844240807f1b8a18dc06f832b053a6042071c0a301421c4442888e10d0617a40508d2f0d2217040648153090e26c4451817900d61f8452294ab266226dc02c8e8b017900be0148821014602843888015005e051c071807101ae01e42e9883514ee324400e882f035a056a071c0290046005406b85ed0d0603146978df7259217044fc84610c8e038c24285a9249201f40fa40d784320072017c78b005d02960e3836511c20fcc0548da280d307f4aa48069028a5172049c5e11a5e03bc2ce9633012606f2034c3510439014e4708141008f06940358322808b00bc47086830bc234bc0ab93a11b8644340ff83b3062100be2fc80c506ca071c09585a900990056410802f004600a402980ab03a2005405780a101461c4407f88351506246c540891514ee324453f89f51d42025c07380310222011c0ad8d050089011e05080a30e22039c018804700b229f4022c04500f1011e073801124de29ac0be8a6c802b103c05080a30e2203fc41a8a81122a29dc2d58c9114fe32847508a791492025c0738031003a011c03c8199002a01a405e81ed10a2067405f828d235254848f382e680d302840ae8851040606740ba4047812e00c42408047017a5ce40388d05214a178c1038b0103ad011e04b8031069e1fc453e8f7b01920694863820700e100be01480ff004600c441080e70142028c04b8711005e02bc00e821900f2176441a8a7f15023a844fa8915008b07ac022402f80520074417821900fa00b61b280c5061e07fc7bd92872c6a120c052402980462084050805300d200b407480590e32035c00e818f0052056c0af89b31942011a014c0ab00f2010c2ef80a10e321a840578851017e1f9c018804f00e206e411e87af0f8a1f0c01789ef16be06a450a8028805f00c403880a1037202ac03c85df0e32214466085ab0e02049c6d682030412195c0648301066e115c14784ab0b02158c1098149005d035e41080e9004600b4034801d01fa06b406b815e81fb180c08940e9805a208403480af0142008c0a680ab003a1cd40c080bd03a6063c03c80e92d6601c2074c8dd0d06100c08d402d904201a4057802310a202fc02980a101ce00c4112809701d2016438c810f015606540e881bb14fe29dc5408a83121a)) (q (ReplayFast.packedGroup 6 0xcc5ac89ef198216ac3808d630b66080c32b80c90002604401a8457078601fcac983848067006c1cb82dc805f0074002801711ba2154341800b031e01442f0804f0f32170420181aa802f005400d800b014e0014018807b016a0894316801d002e022c10583fd141a28a4929808f043200ae00a820b016a02040788e52802f005400d8005003a00c405a862d001608940538851004a00cc04080170136008606c801b28525d8200bc0150036002c05380b5036a00742198005006218b4112807b10a2027401288550302061405b9761072e2a445448a95149a33244cf891b2f462bd49958a8705ba0b7c0148015004213b4471813302ca0e240598016804318641c0875a8017005403d801d108e02dc0058005049a026c010808b002a00bc0c780812aee023a010c00b020e0072005c015000a002c015801d108e02dc03d80210136006c00a820b011600c405a862d000e143c01e8a1b011e391c10c8423010100861a78020805700e4a9a400b8036005403d801d108e02dc00280570136083c42a8185006202d4316840f10a2027401287e703e2079c040808f01e60d04068800b13462924bd180070c321d6c1bf838104c5002e021871b0682083c4c689f1147a04f40b0823a800b006c00a803700560074097807b000602dc02480f5008200141b680b5031e023c113801b002a0074097802b008200141b680b5009200dc001805100d60eb43cc81ff277e045431b859b00160462024c01b002a00dc00e8003016e00ac097807b1ede010404e800506da02d40c78107011e016c045404190b200de00a8185003a04bc03d804d006e029c07a8dbd153a391c721800d00aa0104045400d802a04bc1e5800c80830054053802b003a04bc29f80b702e601242f0805914021f5a01bc01b002a0134015801d025e01ec4238041006e02dc045809d06da02d40c7802f011e016e0d8806e809b00540c2802b003a04bc03d80050f0614fc74d80b7011e00dc05380f507960134045849315ca0ad454e81010362391c0d68172809b00540978005006e029c00e853f016e1e0c3d78185005601242f0805100d607fc91d8059022a0a6c3af96b70099016600e878300a207fc91d900b00d6178474d802b1402052c2cd83110536222c3af804d882e1702024c01b002a02d4019865d2716020201bc015003a1e0c74d802b025e01ec020808b009200543c18e9b011e14fc05b802f006e0204abb809a8093005400d808b0cda023c0d080b4808300540c2802b003a016c08381f1013602d40968049010100ae0758015025e061401580a7079603d4020808b003a01ec0268dbd153a390c0068055802a1e0c29f8e9b016e2c0c047404d802a04bc0d780048057005409781af000a007442380b7030a01ec0df809b07b6083c0268db500560422026c01506720d040368080808303ac00a804101ea029c0978185079606bc0d14041802a007442380b7025e01ec0df804103e2026c05a812d0102083c0038049030a216404e8025000a1d5c5258e430dfe072c38d9887011d012600a801d108e02dc1a0807b041e103c09787e707b60c746da89b31c8e00143e587cd121a2a743c191711d3601dc04789ab0e36015200cc019259100a600a80ac8037024400ac01d0036005441080a10e221c64051800300b1006e00a88551042021400d80ab003a028402480af069601840518029017a060c5298e890bbe07a402c40298092018405c88210146006c05580af069603d40508085003a005401480bf010e0134033808300e2493c13597568107006c00a80510bc201ac1d681ff062201e403e8135036d01e602883ad03fe0c442f08a0100d62d941fb86231415019e53e8351299601e4028987500e10186043801b104202ac02480af069603d40508085003a00a405f8139009a063c03c8e510bbe273453f8a7700e2328410b86fd111e121c32b91b8809b2084042801b03a2025c41a826b13b5012641080a1010a006c055801d002a3bfc02c8049021204c401b818f020e02f403c957700e10126410801b003a005477f80cd00b2028404280ab0dba019c0d98087009202f41078029017e04840b38a3d148a32843398671149204144db8a7f153e0394003813f12f20c843ae81d5020608ea024c01d1042021403381b30036005477f80cd010e03ec02483a501420fa44b7817b00c2069405f807101ba01344e6807880cf208400d801d002a3bfc0668059014202140438067017a083c014813902ce03ec336812880cf021c410801b003a005477f80cd010a00dc07d88590271018600d8015074a3bfc1a7896f241a34d4a9f830b009606942f8928903ee148c0a18095088d01462f096330be1012e0358dc6800707f439a80030dee1e9406393be805b1784b198d4128ba07fc2f8402990b2005200dc02d1042018400d804b0141006e4108071003a006c02880e90052051c033404b90420184038804b00b2007402880bd28ee086403c4067906a08642e9807880c32084025805900c2007400a806700650186410805100620284410801b010a02f401480a31d1202ba028c051003a00a441080a3003602bc41781ad0432038c02c809700f20b943de40518ec2007401488210146006c00a882f035a0ffc3b580610432038c04b816b10aa01e40418629060500b601480512da615ac06790c28053) (q (ReplayFast.packedGroup 6 0x1c0028147025e05a41f3400b8036000400a8003013a1064003809b000a029c0a380728013000400d8015000e001400688510006000400d80150016007441780811a0a003c04781fd000e026c00280a7028e01ec09780b902d21edc4488a9d153645dc355808b001201442f086290c8e556c09a9761277e0612007c01b000200540478007013600140538147016a003c018862d0041003e0008015000601ec3898007000a051c09781690f6e0704448400b802a006c0008007000a002c006c8590249002e3b0801d03fa20bc4fe86f50016214400d8001002a00a4001801d0906023c040877b0efa001c04d8005028e01ec09781690f6e224454e8a9b1c8645dc4d0808b00120e742cd80cb277e0e440c281371df1002e00a801d0ec207f437a846922561c1c4fe808f000a001c417803f010202d4079885100020054001801b000a029c0da85730ef61df4003809b028e01ec09781690f6e224454e8aa115463aec48a891b0982004c17789032bf618d400f400780162154000801b000600540c28007011e007400280a700f6003420c809d0f620e3c05a81ad001e022c034835d016d003e00d80030002005400e81ad001601ec003808f0e26001405385e10126014450096330c52191c0ff81c91dfa36bc05b889d06a249ec6ff802c801b2144005c0010036000c00a807b025e1edc003808f0e26001405381470016061442c8419013a0e3c05a800d016e0b94b3d835d065a298c04586571c861784a3a85c0801b006c0018015003a01ec003808f025e002c0c28859013a0e3c05a871306a25524a6580c7252e02ec075400b8002006c001801500f604bc3db801d000a029c0a3839707965fe40068aa31236002c0d68081002202dc1a89123001d004600080150006029c0a38fd2801f00041a880db2292538a005c0010006005400d812f00f61edc00280a72ff22a8448a8147001a001c04780b50ae65e4c157808b016e06bc00c80f31559001e0008003002a001c00e8005014e051c03d8a7d016e05b4172800b10a202741ba807480170054000801b10a21062003c0010006006c00a800700f604bc3db801d000a029c0a38d05021a120405b800b06ee59ec0458a612142014435586292ab65d8403c818480170054000801b090217d420c955b2c660c8a003c0010006006c00a80b500f604bc3db801d000a029c0a38a7d043202dc0b6808105ca06d41a3800706da57bc1cb80eb0309001e00080150006006c10c8081016e120405a80a7028e1d8420c92692ab61f540458a7315422a8c48a891b005621b40084005802a01ec002800b013a00740078017002a000c00d808f0046001c04540238006000400a801b011e0e3c02280b4802f000400a80030036026c04e87b10832341405b816d004e393a007c01b0002000c00a801d00160274002807b069e1fc41f9815d0192005c047838f016a23840528081001e01f48fa822305a6228c32b86831d72022a007c00111c20d3c1f980a9013e1fc46c781912a9237fc007855b28ca157c7d540178002001400e805300060054000801b00f600740028a7d02da0574101800b006202d400b820b0326065a00bc34f14fa00c40aa84810bc640e40328dc50311002e428800580020054001801b00f604bc098803b0f6e001404787130046026c0058419013a009477f8017016d009600a800301361edc06081848017000400180150046026c005807b000a023c389812f0f6e00ec09880d3016e083c012986f0115009600080150076001403d808f0016034c03e8299025e005400d800303e2014404080b50cba18b402e402380020054001800b000a023c03d812f0f6e04c40118d2b0115008e00d8003002a00ec1a7807b0016008c09787b706da02d40ed804b00a1008e0008015000a00ec069807d069e3dec9e3400b802a000400d800300f600140478713025e1edc0d78419013a002c05b8023002e026a011c015035e0014047807b004a008c04540258002005401d800503f2002e00080150006006c03d8005011e06bc04e838f016a04bc20c81310f6e00ec77f81850046022c00580c10135008e00a801b00060274003c00725b9002eacc83b300a1001600080150006006c03d812f0f6e00ec005809b000a106404e8d05016e05b400bc0271f91001600a80050076000468284810bea008caad9141217a031c2d2400b802a001401d834f1ef6011a002c0030036005403d812f0f6e02d41b6800300360054002809b016a01ec09787b700760864040800b0116082c0788f1d14e5002e0018001002a00ec240807b025e1edc68281ef0bc6084405b86371602083c3b091410456009c04e40058002005404a803b0282069400d80150002000c01d847f016a01ec09787b70262086453e806303de0fd404080f1016e05b43b0878d0116082c2d18f23013a515405882db0892395c54e8209045a03da001c001002a0262000c015003a00bc04580170016029c03d818f011e000404d8005010200fcabb96b3016e0f140014005802a000404d807b005e022c00b801d031e023c249800b014e001442a882f030a50ac05b400380060612000c015003601ec017808b002e00740c7808f0926001401886a10016029c428809d004a1f9c02f8855030202040d88185016e08f41cb871b070e1ebc3e187c513422924003875b04be) (ReplayFast.packedGroup 2 0x54001801d000e026c03d8009013a1ec400580b71a0a20bc04780810e26000404581b101aa1072000c0150006000400d800500f6002404e801d001602dc682808f071e02d438987b10832178434185c1090e009c73340058006006c00a800100f6002404e87b10832))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2465292 : (runProg 6 (evenMask 217) (s2465292,get4 s2465292 0) p2465292).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1.H4 := by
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1084 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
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
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1602 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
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
  intro h58 h90 h106 h115 h125
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2465292 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2885,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z894,Z3680,Z894,Z894⟩,⟨Z1579,Z4105,Z1579,Z1579⟩,Z2266⟩,⟨⟨(R u71 Z309 71),Z3200,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1057,Z3863,Z1057,Z1057⟩,(R u106 Z1733 106),Z2413⟩,⟨⟨Z535,Z3317,Z535,Z535⟩,⟨Z1213,Z3946,Z1213,Z1213⟩,Z1895,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨(R u7 Z694 7),Z3498,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1442,Z4019,Z1442,Z1442⟩,Z2045,Z2779⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u58 (R u57 Z2947 57) 58),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z935,Z3749,Z935,Z935⟩,⟨Z1610,Z4131,Z1610,Z1610⟩,(R u125 Z2312 125)⟩,⟨⟨(R u1 Z370 1),Z3257,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1097 70),Z3885,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1773,Z2435⟩,⟨⟨Z574,Z3372,Z574,Z574⟩,⟨(R (R Z1346 u25 25) u59 59),Z3966,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u70 Z1935 70),Z2660⟩,⟨⟨(R u71 Z730 71),Z3539,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R Z1506 u26 26),Z4038,(R Z1506 u26 26),(R Z1506 u26 26)⟩,(R (R u106 (R Z2167 u105 105) 106) u122 122),Z2797⟩⟩,⟨⟨⟨Z141,(R (R Z3100 u122 122) u123 123),Z141,Z141⟩,⟨Z978,Z3789,Z978,Z978⟩,⟨Z1627,(R Z4147 u115 115),Z1627,Z1627⟩,(R u106 Z2360 106)⟩,⟨⟨(R u90 Z459 90),Z3278,(R u90 Z459 90),(R u90 Z459 90)⟩,⟨Z1132,Z3912,Z1132,Z1132⟩,Z1825,Z2467⟩,⟨⟨Z610,Z3412,Z610,Z610⟩,⟨Z1383,Z3982,Z1383,Z1383⟩,(R u7 Z1971 7),Z2692⟩,⟨⟨Z777,Z3595,Z777,Z777⟩,⟨Z1531,Z4070,Z1531,Z1531⟩,(R (R Z2217 u105 105) u123 123),Z2817⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u58 Z3169 58),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1009,Z3827,Z1009,Z1009⟩,⟨(R u65 Z1670 65),Z4163,(R u65 Z1670 65),(R u65 Z1670 65)⟩,Z2387⟩,⟨⟨Z503,Z3300,Z503,Z503⟩,⟨Z1176,Z3930,Z1176,Z1176⟩,Z1850,(R u58 Z2559 58)⟩,⟨⟨(R u6 Z651 6),Z3445,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1411,Z4002,Z1411,Z1411⟩,(R u71 Z2004 71),Z2753⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3633,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1552,Z4087,Z1552,Z1552⟩,(R u106 Z2250 106),(R Z2855 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2895,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z902,Z3696,Z902,Z902⟩,⟨Z1584,Z4109,Z1584,Z1584⟩,Z2274⟩,⟨⟨(R u71 Z313 71),Z3219,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1069 6),Z3873,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1747,Z2418⟩,⟨⟨Z549,Z3321,Z549,Z549⟩,⟨(R u90 Z1312 90),Z3952,(R u90 Z1312 90),(R u90 Z1312 90)⟩,(R Z1903 u69 69),Z2648⟩,⟨⟨(R u7 Z703 7),Z3505,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R (R Z1453 u25 25) u61 61),Z4024,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,Z2054,Z2783⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3052,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z951,Z3759,Z951,Z951⟩,⟨Z1614,Z4135,Z1614,Z1614⟩,Z2329⟩,⟨⟨(R u65 Z396 65),Z3266,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1103 70),Z3897,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1795 u115 115),Z2446⟩,⟨⟨Z578,Z3378,Z578,Z578⟩,⟨Z1354,Z3970,Z1354,Z1354⟩,(R u70 Z1944 70),Z2664⟩,⟨⟨Z745,Z3548,Z745,Z745⟩,⟨Z1510,(R Z4042 u115 115),Z1510,Z1510⟩,Z2175,Z2803⟩⟩,⟨⟨⟨Z188,(R u125 (R u121 Z3132 121) 125),Z188,Z188⟩,⟨Z986,Z3803,Z986,Z986⟩,⟨Z1632,Z4151,Z1632,Z1632⟩,(R u106 Z2367 106)⟩,⟨⟨Z474,Z3282,Z474,Z474⟩,⟨(R u71 Z1146 71),Z3916,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1831,Z2475⟩,⟨⟨(R Z628 u69 69),Z3422,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1393,Z3988,Z1393,Z1393⟩,(R u7 Z1977 7),(R Z2697 u115 115)⟩,⟨⟨Z786,Z3610,Z786,Z786⟩,⟨Z1537,Z4074,Z1537,Z1537⟩,(R (R Z2222 u105 105) u123 123),Z2821⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u58 Z3176 58),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1025 u5 5),Z3831,(R Z1025 u5 5),(R Z1025 u5 5)⟩,⟨Z1693,Z4167,Z1693,Z1693⟩,Z2392⟩,⟨⟨Z510,Z3304,Z510,Z510⟩,⟨Z1186,Z3934,Z1186,Z1186⟩,Z1860,Z2580⟩,⟨⟨(R u70 Z664 70),Z3463,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u90 Z1415 90),Z4006,(R u90 Z1415 90),(R u90 Z1415 90)⟩,Z2017,Z2757⟩,⟨⟨(R Z866 u26 26),Z3645,(R Z866 u26 26),(R Z866 u26 26)⟩,⟨Z1561,Z4092,Z1561,Z1561⟩,Z2254,Z2861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2903,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z911,Z3721,Z911,Z911⟩,⟨Z1593,Z4123,Z1593,Z1593⟩,Z2291⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R Z3233 u59 59) u61 61),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1077 6),Z3877,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1752,Z2425⟩,⟨⟨Z553,Z3328,Z553,Z553⟩,⟨(R (R u90 (R Z1320 u89 89) 90) u122 122),Z3956,(R (R u90 (R Z1320 u89 89) 90) u122 122),(R (R u90 (R Z1320 u89 89) 90) u122 122)⟩,(R u6 Z1914 6),Z2652⟩,⟨⟨(R u71 Z714 71),Z3512,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1481,Z4028,Z1481,Z1481⟩,Z2062,Z2787⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u58 Z3066 58),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z958,Z3763,Z958,Z958⟩,⟨Z1618,Z4139,Z1618,Z1618⟩,Z2339⟩,⟨⟨Z421,Z3270,Z421,Z421⟩,⟨(R u7 Z1116 7),Z3902,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1799,Z2459⟩,⟨⟨Z584,Z3385,Z584,Z584⟩,⟨(R (R Z1371 u89 89) u123 123),Z3974,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u70 Z1950 70),Z2684⟩,⟨⟨Z752,Z3575,Z752,Z752⟩,⟨(R u90 Z1514 90),Z4046,(R u90 Z1514 90),(R u90 Z1514 90)⟩,(R (R Z2193 u41 41) u59 59),Z2807⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u125 (R u121 Z3142 121) 125),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z995,Z3809,Z995,Z995⟩,⟨Z1637,(R Z4155 u115 115),Z1637,Z1637⟩,(R u106 Z2372 106)⟩,⟨⟨Z480,Z3292,Z480,Z480⟩,⟨(R u71 Z1153 71),Z3922,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1838,Z2482⟩,⟨⟨Z633,Z3432,Z633,Z633⟩,⟨(R u90 Z1403 90),Z3992,(R u90 Z1403 90),(R u90 Z1403 90)⟩,(R u71 Z1991 71),Z2704⟩,⟨⟨Z792,Z3615,Z792,Z792⟩,⟨Z1541,Z4078,Z1541,Z1541⟩,Z2230,Z2831⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u125 Z3186 125),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1035,Z3848,Z1035,Z1035⟩,(R Z1718 u42 42),Z2396⟩,⟨⟨Z521,Z3308,Z521,Z521⟩,⟨Z1196,Z3938,Z1196,Z1196⟩,(R Z1875 u5 5),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u70 Z673 70),Z3470,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1419,Z4010,Z1419,Z1419⟩,Z2025,Z2761⟩,⟨⟨Z875,Z3653,Z875,Z875⟩,⟨Z1566,(R Z4096 u115 115),Z1566,Z1566⟩,Z2258,Z2866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2908,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z924,Z3735,Z924,Z924⟩,⟨Z1602,Z4127,Z1602,Z1602⟩,(R (R Z2301 u41 41) u61 61)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R Z3237 u59 59) u61 61),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1089 70),Z3881,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1763,Z2431⟩,⟨⟨Z560,Z3337,Z560,Z560⟩,⟨Z1330,Z3962,Z1330,Z1330⟩,(R u6 Z1921 6),Z2656⟩,⟨⟨(R u71 Z723 71),Z3519,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1490,Z4033,Z1490,Z1490⟩,(R u106 Z2158 106),Z2792⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3096,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z974,Z3778,Z974,Z974⟩,⟨Z1623,Z4143,Z1623,Z1623⟩,(R u106 Z2356 106)⟩,⟨⟨(R u90 Z450 90),Z3274,(R u90 Z450 90),(R u90 Z450 90)⟩,⟨(R u7 Z1124 7),Z3906,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1821,Z2463⟩,⟨⟨Z599,Z3401,Z599,Z599⟩,⟨Z1375,Z3978,Z1375,Z1375⟩,(R u7 Z1962 7),Z2688⟩,⟨⟨Z761,Z3589,Z761,Z761⟩,⟨Z1522,Z4065,Z1522,Z1522⟩,Z2201,Z2812⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u125 (R u121 Z3149 121) 125),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1001,Z3823,Z1001,Z1001⟩,⟨(R u1 Z1644 1),Z4159,(R u1 Z1644 1),(R u1 Z1644 1)⟩,Z2383⟩,⟨⟨Z490,Z3296,Z490,Z490⟩,⟨Z1168,Z3926,Z1168,Z1168⟩,Z1842,Z2486⟩,⟨⟨(R u6 Z642 6),Z3437,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1407,Z3998,Z1407,Z1407⟩,(R u71 Z1999 71),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3619,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨Z1546,Z4083,Z1546,Z1546⟩,Z2240,Z2840⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u125 Z3193 125),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1051 u69 69),Z3859,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1725,Z2404⟩,⟨⟨Z527,Z3312,Z527,Z527⟩,⟨Z1204,Z3942,Z1204,Z1204⟩,Z1881,Z2601⟩,⟨⟨(R u70 Z679 70),Z3488,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1428,Z4014,Z1428,Z1428⟩,Z2035,Z2766⟩,⟨⟨(R u90 Z882 90),Z3660,(R u90 Z882 90),(R u90 Z882 90)⟩,⟨Z1571,Z4100,Z1571,Z1571⟩,(R u106 Z2262 106),Z2878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2890,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z898,Z3686,Z898,Z898⟩,⟨Z1581,Z4106,Z1581,Z1581⟩,Z2267⟩,⟨⟨(R u71 Z310 71),Z3204,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1060 6),Z3864,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u106 Z1736 106),Z2414⟩,⟨⟨Z536,Z3318,Z536,Z536⟩,⟨(R u90 Z1306 90),Z3949,(R u90 Z1306 90),(R u90 Z1306 90)⟩,(R Z1900 u69 69),(R Z2619 u59 59)⟩,⟨⟨(R u7 Z695 7),Z3500,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R (R Z1450 u25 25) u61 61),Z4020,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2048,Z2780⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u58 (R u57 Z2948 57) 58),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z947 u115 115),Z3756,(R Z947 u115 115),(R Z947 u115 115)⟩,⟨Z1611,Z4132,Z1611,Z1611⟩,(R u125 Z2316 125)⟩,⟨⟨(R u1 Z373 1),(R Z3262 u123 123),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1099 70),Z3886,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1774,Z2439⟩,⟨⟨Z575,Z3373,Z575,Z575⟩,⟨(R Z1347 u59 59),(R Z3967 u115 115),(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u70 Z1938 70),Z2661⟩,⟨⟨(R u71 Z732 71),Z3543,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R Z1507 u26 26),Z4039,(R Z1507 u26 26),(R Z1507 u26 26)⟩,(R (R u106 (R Z2168 u105 105) 106) u122 122),Z2800⟩⟩,⟨⟨⟨Z161,(R (R Z3101 u122 122) u123 123),Z161,Z161⟩,⟨Z980,Z3791,Z980,Z980⟩,⟨Z1628,Z4148,Z1628,Z1628⟩,(R u106 Z2361 106)⟩,⟨⟨(R u106 Z460 106),Z3279,(R u106 Z460 106),(R u106 Z460 106)⟩,⟨(R u71 Z1139 71),Z3913,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1826,Z2468⟩,⟨⟨Z613,Z3413,Z613,Z613⟩,⟨Z1384,Z3985,Z1384,Z1384⟩,(R u7 Z1973 7),Z2693⟩,⟨⟨Z778,Z3596,Z778,Z778⟩,⟨Z1534,(R Z4071 u115 115),Z1534,Z1534⟩,(R (R Z2219 u105 105) u123 123),Z2818⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u58 Z3170 58),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1013,Z3828,Z1013,Z1013⟩,⟨(R u65 Z1673 65),Z4164,(R u65 Z1673 65),(R u65 Z1673 65)⟩,Z2388⟩,⟨⟨Z504,Z3301,Z504,Z504⟩,⟨Z1178,Z3931,Z1178,Z1178⟩,Z1851,Z2560⟩,⟨⟨(R u6 Z653 6),Z3446,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u90 Z1412 90),(R Z4003 u115 115),(R u90 Z1412 90),(R u90 Z1412 90)⟩,Z2005,Z2754⟩,⟨⟨Z845,Z3641,Z845,Z845⟩,⟨Z1553,Z4088,Z1553,Z1553⟩,(R u106 Z2251 106),(R Z2857 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2896,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z903,Z3716,Z903,Z903⟩,⟨Z1585,Z4110,Z1585,Z1585⟩,Z2276⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3220,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1071 6),Z3874,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1748,Z2419⟩,⟨⟨Z550,Z3322,Z550,Z550⟩,⟨(R (R u90 (R Z1317 u89 89) 90) u122 122),Z3953,(R (R u90 (R Z1317 u89 89) 90) u122 122),(R (R u90 (R Z1317 u89 89) 90) u122 122)⟩,Z1905,Z2649⟩,⟨⟨(R u7 Z704 7),Z3508,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R (R Z1454 u25 25) u61 61),Z4025,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,Z2059,Z2784⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u58 Z3063 58),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z954,Z3760,Z954,Z954⟩,⟨Z1615,Z4136,Z1615,Z1615⟩,Z2331⟩,⟨⟨(R u65 Z399 65),Z3267,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1105,Z3899,Z1105,Z1105⟩,(R Z1796 u115 115),Z2455⟩,⟨⟨Z579,Z3380,Z579,Z579⟩,⟨Z1356,Z3971,Z1356,Z1356⟩,(R u70 Z1946 70),Z2665⟩,⟨⟨Z746,Z3550,Z746,Z746⟩,⟨Z1511,Z4043,Z1511,Z1511⟩,Z2177,Z2804⟩⟩,⟨⟨⟨Z189,(R u125 (R u121 Z3136 121) 125),Z189,Z189⟩,⟨Z990,Z3805,Z990,Z990⟩,⟨Z1634,Z4152,Z1634,Z1634⟩,(R u106 Z2368 106)⟩,⟨⟨Z475,Z3283,Z475,Z475⟩,⟨(R u71 Z1148 71),Z3919,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1833,Z2477⟩,⟨⟨(R Z630 u69 69),Z3424,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1394,Z3989,Z1394,Z1394⟩,(R u7 Z1978 7),(R Z2698 u115 115)⟩,⟨⟨Z787,Z3611,Z787,Z787⟩,⟨Z1538,Z4075,Z1538,Z1538⟩,Z2223,Z2823⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u58 Z3177 58),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1027 u5 5),Z3832,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1696,Z2393⟩,⟨⟨Z513,Z3305,Z513,Z513⟩,⟨Z1187,Z3935,Z1187,Z1187⟩,Z1866,Z2583⟩,⟨⟨(R u70 Z667 70),Z3465,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u90 Z1416 90),Z4007,(R u90 Z1416 90),(R u90 Z1416 90)⟩,Z2019,Z2758⟩,⟨⟨(R Z870 u26 26),Z3647,(R Z870 u26 26),(R Z870 u26 26)⟩,⟨Z1562,Z4093,Z1562,Z1562⟩,Z2255,Z2862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2904,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z913,Z3722,Z913,Z913⟩,⟨Z1595,Z4124,Z1595,Z1595⟩,(R (R Z2297 u41 41) u61 61)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z3234 u59 59) u61 61),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1079,Z3878,Z1079,Z1079⟩,Z1754,Z2427⟩,⟨⟨Z554,Z3331,Z554,Z554⟩,⟨(R (R u90 Z1321 90) u122 122),Z3959,(R (R u90 Z1321 90) u122 122),(R (R u90 Z1321 90) u122 122)⟩,(R u6 Z1915 6),Z2653⟩,⟨⟨(R u71 Z717 71),Z3514,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1483,Z4029,Z1483,Z1483⟩,Z2063,Z2788⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u58 Z3068 58),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z961,Z3764,Z961,Z961⟩,⟨Z1619,Z4140,Z1619,Z1619⟩,Z2343⟩,⟨⟨Z422,Z3271,Z422,Z422⟩,⟨(R u7 Z1118 7),Z3903,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1804,Z2460⟩,⟨⟨Z590,Z3386,Z590,Z590⟩,⟨(R (R Z1372 u89 89) u123 123),Z3975,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u70 Z1951 70),Z2685⟩,⟨⟨Z755,Z3577,Z755,Z755⟩,⟨(R u90 Z1518 90),Z4047,(R u90 Z1518 90),(R u90 Z1518 90)⟩,(R (R Z2194 u41 41) u59 59),Z2808⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u125 (R u121 Z3143 121) 125),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z998,Z3810,Z998,Z998⟩,⟨Z1638,(R Z4156 u115 115),Z1638,Z1638⟩,(R u106 Z2374 106)⟩,⟨⟨Z481,Z3293,Z481,Z481⟩,⟨(R u71 Z1155 71),Z3923,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1839,Z2483⟩,⟨⟨(R u6 Z635 6),Z3433,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u90 Z1404 90),Z3995,(R u90 Z1404 90),(R u90 Z1404 90)⟩,(R u71 Z1993 71),Z2710⟩,⟨⟨(R u1 Z795 1),Z3616,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1543,Z4080,Z1543,Z1543⟩,Z2231,Z2834⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u125 Z3187 125),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1037,Z3849,Z1037,Z1037⟩,Z1720,Z2398⟩,⟨⟨Z522,Z3309,Z522,Z522⟩,⟨Z1198,Z3939,Z1198,Z1198⟩,(R Z1876 u5 5),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u70 Z674 70),Z3472,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1420,Z4011,Z1420,Z1420⟩,Z2028,Z2762⟩,⟨⟨(R u90 Z876 90),Z3654,(R u90 Z876 90),(R u90 Z876 90)⟩,⟨Z1567,Z4097,Z1567,Z1567⟩,Z2259,Z2867⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2909,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z925,Z3737,Z925,Z925⟩,⟨Z1604,Z4128,Z1604,Z1604⟩,(R (R Z2302 u41 41) u61 61)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u125 Z3240 125),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1091 70),Z3882,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1768,Z2432⟩,⟨⟨Z563,Z3339,Z563,Z563⟩,⟨Z1339,Z3963,Z1339,Z1339⟩,(R u6 Z1923 6),Z2657⟩,⟨⟨(R u71 Z726 71),Z3522,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1491,Z4034,Z1491,Z1491⟩,(R u106 Z2161 106),Z2793⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3097,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z975,Z3784,Z975,Z975⟩,⟨Z1624,Z4144,Z1624,Z1624⟩,Z2357⟩,⟨⟨(R u106 Z451 106),Z3275,(R u106 Z451 106),(R u106 Z451 106)⟩,⟨(R u7 Z1127 7),Z3909,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1822,Z2464⟩,⟨⟨(R Z601 u5 5),Z3403,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1380,Z3979,Z1380,Z1380⟩,(R u7 Z1965 7),Z2689⟩,⟨⟨Z763,Z3591,Z763,Z763⟩,⟨Z1523,Z4067,Z1523,Z1523⟩,Z2203,Z2813⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u125 (R u121 Z3150 121) 125),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1002,Z3824,Z1002,Z1002⟩,⟨(R u1 Z1647 1),Z4160,(R u1 Z1647 1),(R u1 Z1647 1)⟩,Z2384⟩,⟨⟨Z493,Z3297,Z493,Z493⟩,⟨Z1170,(R Z3927 u115 115),Z1170,Z1170⟩,Z1847,Z2487⟩,⟨⟨(R u6 Z647 6),Z3439,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1408,Z3999,Z1408,Z1408⟩,(R u71 Z2000 71),(R (R Z2725 u49 49) u61 61)⟩,⟨⟨(R u65 Z821 65),Z3620,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1547,(R Z4084 u115 115),Z1547,Z1547⟩,Z2241,Z2841⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u125 Z3194 125),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1053 u69 69),Z3860,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u106 Z1727 106),Z2409⟩,⟨⟨Z532,Z3313,Z532,Z532⟩,⟨Z1207,Z3943,Z1207,Z1207⟩,Z1883,Z2613⟩,⟨⟨Z682,Z3489,Z682,Z682⟩,⟨Z1430,Z4015,Z1430,Z1430⟩,Z2039,Z2767⟩,⟨⟨Z884,Z3661,Z884,Z884⟩,⟨Z1572,Z4101,Z1572,Z1572⟩,(R u106 Z2263 106),Z2880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2891,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z899,Z3689,Z899,Z899⟩,⟨Z1582,(R Z4107 u115 115),Z1582,Z1582⟩,Z2268⟩,⟨⟨(R u71 Z311 71),(R Z3210 u122 122),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1063 6),Z3866,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1742,Z2415⟩,⟨⟨Z537,Z3319,Z537,Z537⟩,⟨(R u90 Z1307 90),Z3950,(R u90 Z1307 90),(R u90 Z1307 90)⟩,(R Z1901 u69 69),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R u7 Z697 7),Z3501,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R (R Z1451 u25 25) u61 61),Z4022,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2049,Z2781⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u58 (R u57 Z2951 57) 58),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z949 u115 115),Z3757,(R Z949 u115 115),(R Z949 u115 115)⟩,⟨Z1612,Z4133,Z1612,Z1612⟩,(R u125 Z2318 125)⟩,⟨⟨(R u1 Z379 1),Z3264,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1100 70),Z3895,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1777,Z2444⟩,⟨⟨Z576,Z3375,Z576,Z576⟩,⟨(R (R Z1348 u25 25) u59 59),(R Z3968 u115 115),(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,(R u70 Z1940 70),Z2662⟩,⟨⟨Z735,Z3545,Z735,Z735⟩,⟨(R u90 Z1508 90),Z4040,(R u90 Z1508 90),(R u90 Z1508 90)⟩,(R (R u106 Z2169 106) u122 122),Z2801⟩⟩,⟨⟨⟨Z162,(R (R Z3102 u122 122) u123 123),Z162,Z162⟩,⟨Z981,Z3792,Z981,Z981⟩,⟨Z1629,Z4149,Z1629,Z1629⟩,(R u106 Z2362 106)⟩,⟨⟨(R u106 (R u90 Z463 90) 106),Z3280,(R u106 (R u90 Z463 90) 106),(R u106 (R u90 Z463 90) 106)⟩,⟨(R u71 Z1142 71),Z3914,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1828,Z2469⟩,⟨⟨Z619,Z3415,Z619,Z619⟩,⟨Z1385,Z3986,Z1385,Z1385⟩,(R u7 Z1974 7),(R Z2694 u115 115)⟩,⟨⟨Z781,Z3598,Z781,Z781⟩,⟨Z1535,Z4072,Z1535,Z1535⟩,(R (R Z2220 u105 105) u123 123),Z2819⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u58 Z3171 58),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1019,Z3829,Z1019,Z1019⟩,⟨(R u65 Z1679 65),Z4165,(R u65 Z1679 65),(R u65 Z1679 65)⟩,Z2389⟩,⟨⟨Z506,Z3302,Z506,Z506⟩,⟨Z1181,Z3932,Z1181,Z1181⟩,Z1852,(R Z2564 u49 49)⟩,⟨⟨Z656,Z3458,Z656,Z656⟩,⟨(R u90 Z1413 90),(R Z4004 u115 115),(R u90 Z1413 90),(R u90 Z1413 90)⟩,Z2011,Z2755⟩,⟨⟨Z846,Z3642,Z846,Z846⟩,⟨Z1555,Z4089,Z1555,Z1555⟩,(R u106 Z2252 106),(R Z2858 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2897,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z905,Z3718,Z905,Z905⟩,⟨Z1586,Z4111,Z1586,Z1586⟩,Z2278⟩,⟨⟨Z315,Z3221,Z315,Z315⟩,⟨(R u6 Z1073 6),Z3875,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1749,Z2420⟩,⟨⟨Z551,Z3324,Z551,Z551⟩,⟨(R (R u90 (R Z1318 u89 89) 90) u122 122),Z3954,(R (R u90 (R Z1318 u89 89) 90) u122 122),(R (R u90 (R Z1318 u89 89) 90) u122 122)⟩,(R u6 Z1909 6),Z2650⟩,⟨⟨(R u7 Z706 7),Z3509,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R u125 Z1458 125),(R Z4026 u115 115),(R u125 Z1458 125),(R u125 Z1458 125)⟩,Z2060,Z2785⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u58 Z3064 58),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z956,Z3761,Z956,Z956⟩,⟨Z1616,Z4137,Z1616,Z1616⟩,Z2332⟩,⟨⟨(R u65 Z405 65),Z3268,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1110,Z3900,Z1110,Z1110⟩,(R Z1797 u115 115),Z2456⟩,⟨⟨Z580,Z3382,Z580,Z580⟩,⟨(R Z1369 u89 89),Z3972,(R Z1369 u89 89),(R Z1369 u89 89)⟩,(R u70 Z1947 70),Z2666⟩,⟨⟨Z749,Z3572,Z749,Z749⟩,⟨(R u90 Z1512 90),Z4044,(R u90 Z1512 90),(R u90 Z1512 90)⟩,Z2188,Z2805⟩⟩,⟨⟨⟨Z190,(R u125 (R u121 Z3137 121) 125),Z190,Z190⟩,⟨Z992,Z3806,Z992,Z992⟩,⟨Z1635,(R Z4153 u115 115),Z1635,Z1635⟩,Z2369⟩,⟨⟨Z477,Z3284,Z477,Z477⟩,⟨(R u71 Z1150 71),Z3920,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1836,Z2478⟩,⟨⟨(R Z631 u69 69),Z3425,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1395,Z3990,Z1395,Z1395⟩,Z1979,Z2700⟩,⟨⟨Z789,Z3613,Z789,Z789⟩,⟨Z1539,Z4076,Z1539,Z1539⟩,Z2228,Z2824⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3178,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1031,Z3843,Z1031,Z1031⟩,Z1699,Z2394⟩,⟨⟨Z516,Z3306,Z516,Z516⟩,⟨Z1193,Z3936,Z1193,Z1193⟩,Z1869,Z2586⟩,⟨⟨(R u70 Z668 70),Z3467,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u90 Z1417 90),Z4008,(R u90 Z1417 90),(R u90 Z1417 90)⟩,Z2022,Z2759⟩,⟨⟨Z872,Z3651,Z872,Z872⟩,⟨Z1563,Z4094,Z1563,Z1563⟩,Z2256,Z2863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2906,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z916,Z3724,Z916,Z916⟩,⟨Z1597,Z4125,Z1597,Z1597⟩,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3235 u61 61),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1084,Z3879,Z1084,Z1084⟩,Z1758,Z2429⟩,⟨⟨Z556,Z3333,Z556,Z556⟩,⟨Z1322,Z3960,Z1322,Z1322⟩,(R u6 Z1918 6),Z2654⟩,⟨⟨(R u71 Z720 71),Z3515,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1484,Z4030,Z1484,Z1484⟩,(R u106 Z2154 106),Z2790⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3077 u59 59),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z972,Z3775,Z972,Z972⟩,⟨Z1620,(R Z4141 u115 115),Z1620,Z1620⟩,Z2345⟩,⟨⟨(R (R Z446 u26 26) u42 42),Z3272,(R (R Z446 u26 26) u42 42),(R (R Z446 u26 26) u42 42)⟩,⟨(R u7 Z1120 7),Z3904,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1806,Z2461⟩,⟨⟨Z593,Z3388,Z593,Z593⟩,⟨(R Z1373 u123 123),Z3976,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z1952,Z2686⟩,⟨⟨Z758,Z3578,Z758,Z758⟩,⟨(R u90 Z1519 90),Z4063,(R u90 Z1519 90),(R u90 Z1519 90)⟩,(R Z2195 u59 59),Z2810⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u125 (R u121 Z3144 121) 125),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z999,Z3816,Z999,Z999⟩,⟨Z1639,(R Z4157 u115 115),Z1639,Z1639⟩,Z2379⟩,⟨⟨Z484,Z3294,Z484,Z484⟩,⟨(R u71 Z1156 71),Z3924,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1840,Z2484⟩,⟨⟨(R u6 Z638 6),Z3434,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u90 Z1405 90),Z3996,(R u90 Z1405 90),(R u90 Z1405 90)⟩,(R u71 Z1994 71),Z2716⟩,⟨⟨(R u1 Z798 1),Z3617,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1544,Z4081,Z1544,Z1544⟩,Z2232,Z2835⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u125 Z3188 125),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1041,Z3854,Z1041,Z1041⟩,(R u106 Z1721 106),Z2399⟩,⟨⟨Z525,Z3310,Z525,Z525⟩,⟨Z1200,Z3940,Z1200,Z1200⟩,Z1879,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u70 Z676 70),Z3479,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1421,Z4012,Z1421,Z1421⟩,Z2033,Z2764⟩,⟨⟨Z878,Z3656,Z878,Z878⟩,⟨Z1569,Z4098,Z1569,Z1569⟩,(R u106 Z2260 106),Z2869⟩⟩⟩,⟨⟨⟨⟨Z35,Z2910,Z35,Z35⟩,⟨Z926,Z3739,Z926,Z926⟩,⟨Z1607,Z4129,Z1607,Z1607⟩,(R u125 Z2305 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u125 Z3241 125),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1093 70),Z3883,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1769,Z2433⟩,⟨⟨Z565,Z3341,Z565,Z565⟩,⟨(R (R Z1344 u25 25) u59 59),Z3964,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R u6 Z1924 6),Z2658⟩,⟨⟨(R u71 Z727 71),Z3530,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1496,Z4035,Z1496,Z1496⟩,(R (R u106 (R Z2164 u105 105) 106) u122 122),Z2794⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3098,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z976,Z3786,Z976,Z976⟩,⟨Z1625,Z4145,Z1625,Z1625⟩,Z2358⟩,⟨⟨(R u106 Z454 106),Z3276,(R u106 Z454 106),(R u106 Z454 106)⟩,⟨(R u7 Z1129 7),Z3910,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1823,Z2465⟩,⟨⟨(R Z602 u5 5),Z3405,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1381,Z3980,Z1381,Z1381⟩,(R u7 Z1967 7),Z2690⟩,⟨⟨Z772,Z3593,Z772,Z772⟩,⟨(R u90 Z1525 90),Z4068,(R u90 Z1525 90),(R u90 Z1525 90)⟩,Z2205,Z2814⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u125 Z3155 125),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1003,Z3825,Z1003,Z1003⟩,⟨(R u1 Z1653 1),Z4161,(R u1 Z1653 1),(R u1 Z1653 1)⟩,Z2385⟩,⟨⟨Z495,Z3298,Z495,Z495⟩,⟨Z1172,(R Z3928 u115 115),Z1172,Z1172⟩,Z1848,Z2541⟩,⟨⟨(R u6 Z648 6),Z3441,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1409,Z4000,Z1409,Z1409⟩,(R u71 Z2002 71),(R (R Z2726 u49 49) u61 61)⟩,⟨⟨(R u65 Z824 65),Z3625,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1549,Z4085,Z1549,Z1549⟩,Z2242,(R Z2853 u115 115)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3198,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1054 u69 69),Z3861,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u106 Z1730 106),Z2410⟩,⟨⟨Z533,Z3314,Z533,Z533⟩,⟨Z1210,Z3944,Z1210,Z1210⟩,Z1884,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨(R u7 Z688 7),Z3491,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1431,Z4017,Z1431,Z1431⟩,Z2040,Z2768⟩,⟨⟨(R u90 Z886 90),Z3663,(R u90 Z886 90),(R u90 Z886 90)⟩,⟨Z1573,Z4103,Z1573,Z1573⟩,(R u106 Z2264 106),Z2881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2892,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z900,Z3690,Z900,Z900⟩,⟨Z1583,Z4108,Z1583,Z1583⟩,Z2269⟩,⟨⟨(R u71 Z312 71),Z3211,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1067 6),Z3868,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1746,Z2416⟩,⟨⟨Z548,Z3320,Z548,Z548⟩,⟨(R u90 Z1309 90),Z3951,(R u90 Z1309 90),(R u90 Z1309 90)⟩,(R Z1902 u69 69),Z2647⟩,⟨⟨(R u7 Z700 7),Z3503,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R Z1452 u61 61),Z4023,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2051,Z2782⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u58 (R (R Z2972 u26 26) u42 42) 58),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z950 u115 115),Z3758,(R Z950 u115 115),(R Z950 u115 115)⟩,⟨Z1613,(R Z4134 u115 115),Z1613,Z1613⟩,(R Z2324 u105 105)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3265,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u70 Z1102 70),Z3896,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1783,Z2445⟩,⟨⟨Z577,Z3376,Z577,Z577⟩,⟨Z1353,Z3969,Z1353,Z1353⟩,(R u70 Z1941 70),Z2663⟩,⟨⟨Z739,Z3546,Z739,Z739⟩,⟨Z1509,Z4041,Z1509,Z1509⟩,Z2170,Z2802⟩⟩,⟨⟨⟨Z187,(R Z3104 u122 122),Z187,Z187⟩,⟨Z984,Z3801,Z984,Z984⟩,⟨Z1630,Z4150,Z1630,Z1630⟩,(R u106 Z2366 106)⟩,⟨⟨(R u106 (R u90 Z466 90) 106),Z3281,(R u106 (R u90 Z466 90) 106),(R u106 (R u90 Z466 90) 106)⟩,⟨(R u71 Z1144 71),Z3915,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1829,Z2470⟩,⟨⟨(R Z627 u69 69),Z3417,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1392,Z3987,Z1392,Z1392⟩,(R u7 Z1976 7),(R Z2696 u115 115)⟩,⟨⟨Z784,Z3602,Z784,Z784⟩,⟨Z1536,Z4073,Z1536,Z1536⟩,(R Z2221 u123 123),Z2820⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u58 Z3175 58),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1022,Z3830,Z1022,Z1022⟩,⟨(R (R Z1687 u105 105) u113 113),Z4166,(R (R Z1687 u105 105) u113 113),(R (R Z1687 u105 105) u113 113)⟩,Z2390⟩,⟨⟨Z507,Z3303,Z507,Z507⟩,⟨Z1184,Z3933,Z1184,Z1184⟩,Z1857,Z2579⟩,⟨⟨(R u70 Z661 70),Z3462,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u90 Z1414 90),Z4005,(R u90 Z1414 90),(R u90 Z1414 90)⟩,Z2016,Z2756⟩,⟨⟨Z858,Z3644,Z858,Z858⟩,⟨Z1559,Z4090,Z1559,Z1559⟩,(R u106 Z2253 106),Z2859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2902,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z907,Z3719,Z907,Z907⟩,⟨Z1587,Z4112,Z1587,Z1587⟩,Z2285⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R Z3232 u59 59) u61 61),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1074 6),Z3876,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1751,Z2421⟩,⟨⟨Z552,Z3327,Z552,Z552⟩,⟨(R (R u90 (R Z1319 u89 89) 90) u122 122),Z3955,(R (R u90 (R Z1319 u89 89) 90) u122 122),(R (R u90 (R Z1319 u89 89) 90) u122 122)⟩,(R u6 Z1912 6),Z2651⟩,⟨⟨Z709,Z3510,Z709,Z709⟩,⟨(R Z1475 u89 89),Z4027,(R Z1475 u89 89),(R Z1475 u89 89)⟩,Z2061,Z2786⟩⟩,⟨⟨⟨Z88,(R u58 Z3065 58),Z88,Z88⟩,⟨Z957,Z3762,Z957,Z957⟩,⟨Z1617,Z4138,Z1617,Z1617⟩,Z2333⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3269,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z1113 7),Z3901,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1798 u115 115),Z2458⟩,⟨⟨Z583,Z3384,Z583,Z583⟩,⟨(R (R Z1370 u89 89) u123 123),Z3973,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u70 Z1949 70),Z2667⟩,⟨⟨Z751,Z3574,Z751,Z751⟩,⟨(R u90 Z1513 90),Z4045,(R u90 Z1513 90),(R u90 Z1513 90)⟩,(R (R Z2191 u41 41) u59 59),Z2806⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u125 (R u121 Z3138 121) 125),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z993,Z3808,Z993,Z993⟩,⟨Z1636,(R Z4154 u115 115),Z1636,Z1636⟩,Z2371⟩,⟨⟨Z478,Z3291,Z478,Z478⟩,⟨(R u71 Z1152 71),Z3921,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1837,Z2479⟩,⟨⟨(R Z632 u69 69),Z3427,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R u90 Z1402 90),Z3991,(R u90 Z1402 90),(R u90 Z1402 90)⟩,(R u71 Z1988 71),Z2703⟩,⟨⟨Z790,Z3614,Z790,Z790⟩,⟨Z1540,Z4077,Z1540,Z1540⟩,Z2229,Z2830⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3182 u61 61),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1032,Z3847,Z1032,Z1032⟩,(R Z1715 u42 42),Z2395⟩,⟨⟨Z519,Z3307,Z519,Z519⟩,⟨Z1194,Z3937,Z1194,Z1194⟩,(R Z1874 u5 5),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u70 Z670 70),Z3469,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1418,Z4009,Z1418,Z1418⟩,Z2023,Z2760⟩,⟨⟨(R u90 Z873 90),Z3652,(R u90 Z873 90),(R u90 Z873 90)⟩,⟨Z1565,Z4095,Z1565,Z1565⟩,Z2257,Z2865⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2907,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z921,Z3733,Z921,Z921⟩,⟨Z1601,(R Z4126 u115 115),Z1601,Z1601⟩,(R Z2300 u61 61)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3236 u59 59),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1086 70),Z3880,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1760,Z2430⟩,⟨⟨Z559,Z3335,Z559,Z559⟩,⟨Z1328,Z3961,Z1328,Z1328⟩,(R u6 Z1920 6),Z2655⟩,⟨⟨(R u71 Z721 71),Z3517,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1485,Z4031,Z1485,Z1485⟩,(R u106 Z2156 106),Z2791⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3095,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z973,Z3776,Z973,Z973⟩,⟨Z1621,Z4142,Z1621,Z1621⟩,(R Z2355 u42 42)⟩,⟨⟨Z448,Z3273,Z448,Z448⟩,⟨(R u7 Z1122 7),Z3905,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1820,Z2462⟩,⟨⟨Z596,Z3390,Z596,Z596⟩,⟨(R (R Z1374 u89 89) u123 123),Z3977,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z1958,Z2687⟩,⟨⟨Z760,Z3579,Z760,Z760⟩,⟨(R u90 Z1520 90),Z4064,(R u90 Z1520 90),(R u90 Z1520 90)⟩,(R (R Z2196 u41 41) u59 59),Z2811⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u125 (R u121 Z3148 121) 125),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1000,Z3817,Z1000,Z1000⟩,⟨Z1640,Z4158,Z1640,Z1640⟩,Z2382⟩,⟨⟨Z487,Z3295,Z487,Z487⟩,⟨Z1163,Z3925,Z1163,Z1163⟩,Z1841,Z2485⟩,⟨⟨(R u6 Z641 6),Z3436,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1406,Z3997,Z1406,Z1406⟩,(R u71 Z1997 71),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨(R u1 Z804 1),Z3618,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1545,Z4082,Z1545,Z1545⟩,Z2233,Z2836⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u125 Z3192 125),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1043,Z3858,Z1043,Z1043⟩,(R u106 Z1724 106),Z2401⟩,⟨⟨Z526,Z3311,Z526,Z526⟩,⟨Z1202,Z3941,Z1202,Z1202⟩,Z1880,(R Z2593 u122 122)⟩,⟨⟨(R u70 Z677 70),Z3486,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1426,Z4013,Z1426,Z1426⟩,Z2034,Z2765⟩,⟨⟨(R u90 Z880 90),Z3658,(R u90 Z880 90),(R u90 Z880 90)⟩,⟨Z1570,Z4099,Z1570,Z1570⟩,(R u106 Z2261 106),Z2875⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2911,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z929,Z3742,Z929,Z929⟩,⟨Z1609,Z4130,Z1609,Z1609⟩,(R u125 Z2310 125)⟩,⟨⟨Z368,Z3247,Z368,Z368⟩,⟨(R u70 Z1095 70),Z3884,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1772,Z2434⟩,⟨⟨Z566,Z3353,Z566,Z566⟩,⟨(R (R Z1345 u25 25) u59 59),Z3965,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u6 Z1925 6),Z2659⟩,⟨⟨(R u71 Z729 71),Z3531,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1497,Z4036,Z1497,Z1497⟩,(R (R u106 (R Z2166 u105 105) 106) u122 122),Z2796⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3099 u122 122) u123 123),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z977,Z3787,Z977,Z977⟩,⟨Z1626,Z4146,Z1626,Z1626⟩,Z2359⟩,⟨⟨(R u106 (R u90 Z457 90) 106),Z3277,(R u106 (R u90 Z457 90) 106),(R u106 (R u90 Z457 90) 106)⟩,⟨(R u7 Z1130 7),Z3911,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1824,Z2466⟩,⟨⟨Z607,Z3408,Z607,Z607⟩,⟨Z1382,Z3981,Z1382,Z1382⟩,(R u7 Z1968 7),Z2691⟩,⟨⟨Z775,Z3594,Z775,Z775⟩,⟨(R u90 Z1526 90),Z4069,(R u90 Z1526 90),(R u90 Z1526 90)⟩,Z2214,Z2815⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3158,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1004,Z3826,Z1004,Z1004⟩,⟨(R (R Z1661 u41 41) u49 49),Z4162,(R (R Z1661 u41 41) u49 49),(R (R Z1661 u41 41) u49 49)⟩,Z2386⟩,⟨⟨Z500,Z3299,Z500,Z500⟩,⟨Z1174,Z3929,Z1174,Z1174⟩,Z1849,(R u58 Z2552 58)⟩,⟨⟨(R u6 Z650 6),Z3443,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1410,Z4001,Z1410,Z1410⟩,(R u71 Z2003 71),(R Z2749 u113 113)⟩,⟨⟨(R u65 Z830 65),Z3632,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1550,Z4086,Z1550,Z1550⟩,Z2243,(R Z2854 u115 115)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3199,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1056 u69 69),Z3862,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1731,Z2412⟩,⟨⟨Z534,Z3315,Z534,Z534⟩,⟨Z1212,Z3945,Z1212,Z1212⟩,Z1890,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨(R u7 Z691 7),Z3495,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1436,Z4018,Z1436,Z1436⟩,Z2042,Z2778⟩,⟨⟨(R u90 Z889 90),Z3670,(R u90 Z889 90),(R u90 Z889 90)⟩,⟨Z1578,Z4104,Z1578,Z1578⟩,(R u106 Z2265 106),Z2884⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2465292 ok2465292)
