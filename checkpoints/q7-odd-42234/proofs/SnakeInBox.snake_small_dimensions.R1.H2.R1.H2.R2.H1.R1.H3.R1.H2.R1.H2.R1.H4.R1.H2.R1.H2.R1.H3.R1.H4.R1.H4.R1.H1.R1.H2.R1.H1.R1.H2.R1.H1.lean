import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2458753 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 61030076833871) (lf 155653) (lf 155653)) (node (lf 8412490009117514285188) (lf 3440987) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115557187741) (lf 16643981398) (lf 106115557187741) (lf 106115557187741)) (lf 66526963769431)) (node (node (lf 1695903) (lf 141303956185273) (lf 1695903) (lf 1695903)) (node (lf 129204227498147) (lf 14227767301) (lf 129204227498147) (lf 129204227498147)) (lf 141300197744829) (lf 68725718556701)) (node (node (lf 31338296188951) (lf 70926889394241) (lf 31338296188951) (lf 31338296188951)) (node (lf 12550840499) (lf 12483436602) (lf 12550840499) (lf 12550840499)) (lf 1646665) (lf 141302345490641)) (node (node (lf 10805829787) (lf 3522847) (lf 10805829787) (lf 10805829787)) (node (lf 106115288719541) (lf 128654940913716) (lf 106115288719541) (lf 106115288719541)) (lf 15906611405) (lf 57731273269289))) (node (node (node (lf 172037) (lf 140203773485263) (lf 172037) (lf 172037)) (node (lf 100617059360931) (lf 3457387) (lf 100617059360931) (lf 100617059360931)) (node (lf 9298023808194401697948) (lf 126459138850916) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 136904298930389)) (node (node (lf 10403094675) (lf 16846250203) (lf 10403094675) (lf 10403094675)) (node (lf 90673421238059478307651620) (lf 16912449541) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 5033730115) (lf 139103053717709)) (node (node (lf 7969714099905612644488) (lf 17249050817) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 103916265447603) (lf 15704342545) (lf 103916265447603) (lf 103916265447603)) (lf 119311039013061) (lf 15772459235)) (node (node (lf 53330676293657) (lf 3260715) (lf 53330676293657) (lf 53330676293657)) (node (lf 136902151184553) (lf 139650191573046) (lf 136902151184553) (lf 136902151184553)) (lf 16040845519) (lf 16712016101))) (node (node (node (lf 110512261243017) (lf 17248919761) (lf 110512261243017) (lf 110512261243017)) (node (lf 89464347826474012186542088) (lf 3416479) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 106115691405495) (lf 51133398212635)) (node (node (lf 46732801187861) (lf 1153060609606910172) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449485359) (lf 12886007872) (lf 7449485359) (lf 7449485359)) (lf 55530505150531) (lf 69825498701903)) (node (node (lf 120409073885339) (lf 3514795) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015777091751) (lf 123155503644696) (lf 105015777091751) (lf 105015777091751)) (lf 113813212455107) (lf 128108474425541)) (node (node (lf 1335331) (lf 3277119) (lf 1335331) (lf 1335331)) (node (lf 105016045559979) (lf 119859653066816) (lf 105016045559979) (lf 105016045559979)) (lf 14698586323) (lf 131407546245291))) (node (node (node (lf 1417373) (lf 1728691) (lf 1417373) (lf 1417373)) (node (lf 8560118009301034123428) (lf 1089553) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9371810785588751548574) (lf 9224371956382669815962)) (node (node (lf 1237015) (lf 140204578693311) (lf 1237015) (lf 1237015)) (node (lf 8781505959783715651750) (lf 15704580202) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7822338331541218279556) (lf 1144036915530023070)) (node (node (lf 10537361557) (lf 3358995) (lf 10537361557) (lf 10537361557)) (node (lf 35737953558569) (lf 125355600674856) (lf 35737953558569) (lf 35737953558569)) (lf 5436448837) (lf 131407277777063)) (node (node (lf 55528894275619) (lf 3457357) (lf 55528894275619) (lf 55528894275619)) (node (lf 35738222026797) (lf 138551887888456) (lf 35738222026797) (lf 35738222026797)) (lf 121510330671253) (lf 15906726117)))) (node (node (node (node (lf 1204357) (lf 16040943847) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 3408225) (lf 1368103) (lf 1368103)) (node (lf 139100906021045) (lf 125358956118106) (lf 139100906021045) (lf 139100906021045)) (lf 66526426882073)) (node (node (lf 270353) (lf 140754200363192) (lf 270353) (lf 270353)) (node (lf 129205167055019) (lf 14630469637) (lf 129205167055019) (lf 129205167055019)) (lf 106115691323553) (lf 139103322218715)) (node (node (lf 84628054252200188107210760) (lf 141304359002337) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12282388643) (lf 13422960712) (lf 12282388643) (lf 12282388643)) (lf 99135754527523827993837576) (lf 141302345474209)) (node (node (lf 10671579287) (lf 3506467) (lf 10671579287) (lf 10671579287)) (node (lf 106115288719529) (lf 102266795671606) (lf 106115288719529) (lf 106115288719529)) (lf 5436465223) (lf 66527500509225))) (node (node (node (lf 1220741) (lf 9372022478413690945710) (lf 1220741) (lf 1220741)) (node (lf 6715398561535624495238) (lf 3482023) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1564735) (lf 139653278580836) (lf 1564735) (lf 1564735)) (lf 136903762026649)) (node (node (lf 12013723795) (lf 2072701) (lf 12013723795) (lf 12013723795)) (node (lf 15906218155) (lf 1187975) (lf 15906218155) (lf 15906218155)) (lf 14161584323) (lf 9298167940976811344028)) (node (node (lf 7969822190145161560200) (lf 17248821441) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 103916265447573) (lf 16912621692) (lf 103916265447573) (lf 103916265447573)) (lf 128106595131529) (lf 15504007363)) (node (node (lf 106113677910169) (lf 3211569) (lf 106113677910169) (lf 106113677910169)) (node (lf 9150449853405433594024) (lf 12482953274) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 53331750395977) (lf 136904835899561))) (node (node (node (lf 237585) (lf 15638077617) (lf 237585) (lf 237585)) (node (lf 101716168335525) (lf 3539325) (lf 101716168335525) (lf 101716168335525)) (lf 140200686117047) (lf 1558297154224209946)) (node (node (lf 117108257235091) (lf 1153060608667254972) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449468967) (lf 14228185172) (lf 7449468967) (lf 7449468967)) (lf 55531042054213) (lf 52232909938719)) (node (node (lf 120409073868947) (lf 3227913) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015642841239) (lf 136349643374616) (lf 105015642841239) (lf 105015642841239)) (lf 129206375243971) (lf 128108474179749)) (node (node (lf 11476967587) (lf 3440961) (lf 11476967587) (lf 11476967587)) (node (lf 105015911276715) (lf 128655746220096) (lf 105015911276715) (lf 105015911276715)) (lf 14698569875) (lf 9224444023324234301610))) (node (node (node (lf 253969) (lf 991319) (lf 253969) (lf 253969)) (node (lf 8560118009301034107016) (lf 11274616837) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1581121) (lf 68725987057755)) (node (node (lf 47830836387863) (lf 1153061709118423230) (lf 47830836387863) (lf 47830836387863)) (node (lf 11215841098488869093392) (lf 16912539772) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 8412670172896167501956) (lf 106390194929471084095537232)) (node (node (lf 12684894365) (lf 3277079) (lf 12684894365) (lf 12684894365)) (node (lf 66524279136297) (lf 138549740404776) (lf 66524279136297) (lf 66524279136297)) (lf 7315497029) (lf 131407143297191)) (node (node (lf 55528894341157) (lf 3375445) (lf 55528894341157) (lf 55528894341157)) (node (lf 68723570860085) (lf 123159530176596) (lf 68723570860085) (lf 68723570860085)) (lf 972894631594852500) (lf 139104127639781)))) (node (node (node (node (lf 1335431) (lf 17114718439) (lf 1335431) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 3391845) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 106115557138589) (lf 138553095848026) (lf 106115557138589) (lf 106115557138589)) (lf 66526426865737)) (node (node (lf 1319057) (lf 1153058409375531192) (lf 1319057) (lf 1319057)) (node (lf 1053944579064430763) (lf 15301640197) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 106115288670369) (lf 121510733455517)) (node (node (lf 119307280507029) (lf 141304358969537) (lf 119307280507029) (lf 119307280507029)) (node (lf 6863008549520194945170) (lf 1187926) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 119310502125765) (lf 141302345375905)) (node (node (lf 14966579351) (lf 3260711) (lf 14966579351) (lf 14966579351)) (node (lf 136901614297257) (lf 12214517814) (lf 136901614297257) (lf 136901614297257)) (lf 14027448519) (lf 128108608659657))) (node (node (node (lf 188423) (lf 16040960177) (lf 188423) (lf 188423)) (node (lf 57727649128487) (lf 3449251) (lf 57727649128487) (lf 57727649128487)) (node (lf 69823350956091) (lf 139653412798566) (lf 69823350956091) (lf 69823350956091)) (lf 136903761928345)) (node (node (lf 7748434236364146507923) (lf 1711438235534458940) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12684992677) (lf 11275395112) (lf 12684992677) (lf 12684992677)) (lf 15235342531) (lf 1826911)) (node (node (lf 50031738707987) (lf 3195139) (lf 50031738707987) (lf 50031738707987)) (node (lf 846777897163571348) (lf 98966247473176) (lf 846777897163571348) (lf 846777897163571348)) (lf 8560262138234951729288) (lf 8634112179769926238370)) (node (node (lf 123705863938201) (lf 3424565) (lf 123705863938201) (lf 123705863938201)) (node (lf 1531963) (lf 126456320278586) (lf 1531963) (lf 1531963)) (lf 123709085573321) (lf 15638012073))) (node (node (node (lf 368645) (lf 1153052362329948336) (lf 368645) (lf 368645)) (node (lf 97318121824393) (lf 3506559) (lf 97318121824393) (lf 97318121824393)) (lf 105015911309471) (lf 122610379350171)) (node (node (lf 99516339658901) (lf 8523604031) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819243183) (lf 14630838362) (lf 12819243183) (lf 12819243183)) (lf 125907571876035) (lf 140202833862863)) (node (node (lf 1286173) (lf 3260685) (lf 1286173) (lf 1286173)) (node (lf 828762948696850582) (lf 100066832859176) (lf 828762948696850582) (lf 828762948696850582)) (lf 129207314800843) (lf 1044961022799544484)) (node (node (lf 15235080355) (lf 3391811) (lf 15235080355) (lf 15235080355)) (node (lf 7010609527555859234970) (lf 116561655005256) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 1531274456747122708) (lf 68726792478821))) (node (node (node (lf 9961593105864873607174) (lf 1040439) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827831894059) (lf 12214255621) (lf 58827831894059) (lf 58827831894059)) (lf 96716463925156082222497824) (lf 68725718605901)) (node (node (lf 100615582834835) (lf 70927023841401) (lf 100615582834835) (lf 100615582834835)) (node (lf 11879702697) (lf 10201735192) (lf 11879702697) (lf 11879702697)) (lf 56630687899719) (lf 106390194929469984315408416)) (node (node (lf 14832607389) (lf 3473689) (lf 14832607389) (lf 14832607389)) (node (lf 66524816023605) (lf 105565196386356) (lf 66524816023605) (lf 66524816023605)) (lf 13758980293) (lf 1071984270166769830)) (node (node (lf 99517413499043) (lf 3490133) (lf 99517413499043) (lf 99517413499043)) (node (lf 35738221977629) (lf 136353669906516) (lf 35738221977629) (lf 35738221977629)) (lf 6376054807) (lf 15906676941)))) (node (node (node (node (lf 1597603) (lf 17114718383) (lf 1597603) (lf 1597603)) (node (lf 127004935774371) (lf 3539301) (lf 127004935774371) (lf 127004935774371)) (node (lf 139100905971885) (lf 128657893703776) (lf 139100905971885) (lf 139100905971885)) (lf 53332287234073)) (node (node (lf 1543675923) (lf 16980598971) (lf 1543675923) (lf 1543675923)) (node (lf 7315234859) (lf 15704342533) (lf 7315234859) (lf 7315234859)) (lf 9445602264933595480224) (lf 139103322218709)) (node (node (lf 119307817394325) (lf 17249050873) (lf 119307817394325) (lf 119307817394325)) (node (lf 1387141674337476628) (lf 15301640209) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 128107132035271) (lf 9445746397716005126304)) (node (node (lf 35736342749209) (lf 3506473) (lf 35736342749209) (lf 35736342749209)) (node (lf 101716973658265) (lf 126456051843126) (lf 101716973658265) (lf 101716973658265)) (lf 14966972619) (lf 15638257833))) (node (node (node (lf 1368199) (lf 17248936145) (lf 1368199) (lf 1368199)) (node (lf 57727649128457) (lf 3187075) (lf 57727649128457) (lf 57727649128457)) (node (lf 69823216705591) (lf 138555109113976) (lf 69823216705591) (lf 69823216705591)) (lf 1117012018828214424)) (node (node (lf 46732801122323) (lf 14020102025498287898684) (lf 46732801122323) (lf 46732801122323)) (node (lf 1433647) (lf 12214919222) (lf 1433647) (lf 1433647)) (lf 1613893) (lf 53332690034719)) (node (node (lf 102815008792731) (lf 3285391) (lf 102815008792731) (lf 102815008792731)) (node (lf 1499191) (lf 109961363914776) (lf 1499191) (lf 1499191)) (lf 58829979623499) (lf 1603338648727093284)) (node (node (lf 8264866511433774596240) (lf 3359035) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1414164371881812010) (lf 139650460008506) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 14027432137) (lf 1630363545496281162))) (node (node (node (lf 1679505) (lf 2056403) (lf 1679505) (lf 1679505)) (node (lf 101716705222821) (lf 1089543) (lf 101716705222821) (lf 101716705222821)) (lf 140200551833775) (lf 8191345281055680184474)) (node (node (lf 6641530511650192507012) (lf 141304358887615) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040452267) (lf 15301927012) (lf 16040452267) (lf 16040452267)) (lf 117111747322053) (lf 1144037465621479630)) (node (node (lf 6241394717) (lf 3211535) (lf 6241394717) (lf 6241394717)) (node (lf 35737953558581) (lf 116559507521576) (lf 35737953558581) (lf 35737953558581)) (lf 1053962173398221003) (lf 7047274535)) (node (node (lf 1351717) (lf 3457353) (lf 1351717) (lf 1351717)) (node (lf 9224218816401005428890) (lf 125357748158536) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 119311307530437) (lf 68726792478765))) (node (node (node (lf 1302663) (lf 2039929) (lf 1302663) (lf 1302663)) (node (lf 96218878664867) (lf 12885426181) (lf 96218878664867) (lf 96218878664867)) (lf 96718788228420168508112928) (lf 53332555767837)) (node (node (lf 819738705199775878) (lf 70927023808577) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12953460909) (lf 12080783412) (lf 12953460909) (lf 12953460909)) (lf 127007486173379) (lf 123710025212065)) (node (node (lf 2080595991) (lf 3195163) (lf 2080595991) (lf 2080595991)) (node (lf 35737953443865) (lf 119858847760436) (lf 35737953443865) (lf 35737953443865)) (lf 14832771277) (lf 57731273498697)) (node (node (lf 125905692598437) (lf 3424599) (lf 125905692598437) (lf 125905692598437)) (node (lf 68723570810925) (lf 15033172054) (lf 68723570810925) (lf 68723570810925)) (lf 48934106603593) (lf 139104127590605))))) (node (node (node (node (node (lf 286725) (lf 61030076833839) (lf 286725) (lf 286725)) (node (lf 8412526037914533249156) (lf 3490139) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 139101174472891) (lf 16912449622) (lf 139101174472891) (lf 139101174472891)) (lf 53332287348761)) (node (node (lf 1695919) (lf 141303956054201) (lf 1695919) (lf 1695919)) (node (lf 129205167038635) (lf 14228168788) (lf 129205167038635) (lf 129205167038635)) (lf 106115691389105) (lf 105180088500219139439820828)) (node (node (lf 48930482233367) (lf 70926620958785) (lf 48930482233367) (lf 48930482233367)) (node (lf 12148170915) (lf 12885426193) (lf 12148170915) (lf 12148170915)) (lf 57730333745223) (lf 123710025113761)) (node (node (lf 10805829783) (lf 3178785) (lf 10805829783) (lf 10805829783)) (node (lf 101717107974313) (lf 136351522422836) (lf 101717107974313) (lf 101717107974313)) (lf 8707854109071898132676) (lf 66527500738633))) (node (node (node (lf 303109) (lf 140203773485231) (lf 303109) (lf 303109)) (node (lf 127005338427555) (lf 3309933) (lf 127005338427555) (lf 127005338427555)) (node (lf 9298023808194401632412) (lf 128658162139236) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 123709622493337)) (node (node (lf 12013707411) (lf 16846250171) (lf 12013707411) (lf 12013707411)) (node (lf 11879686315) (lf 16912523388) (lf 11879686315) (lf 11879686315)) (lf 1450199766641705027) (lf 139103053717661)) (node (node (lf 7969822190145161576596) (lf 17249018081) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103915996995749) (lf 16643981329) (lf 103915996995749) (lf 103915996995749)) (lf 128107132035269) (lf 15369789635)) (node (node (lf 87045020344130017658339344) (lf 3309867) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 136902151184537) (lf 105565599039546) (lf 136902151184537) (lf 136902151184537)) (lf 8781650092566125297862) (lf 15638241481))) (node (node (node (lf 6198790635083801870468) (lf 17248919729) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 89464347826477860678582280) (lf 3441021) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 140200686117051) (lf 1558297154291458122)) (node (node (lf 83418980732527781374738436) (lf 1153060609606910140) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3154468903) (lf 13422362631) (lf 3154468903) (lf 3154468903)) (lf 55531042021443) (lf 69825498701855)) (node (node (lf 102815008776339) (lf 3547567) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015777091735) (lf 125354526933016) (lf 105015777091735) (lf 105015777091735)) (lf 120410416455883) (lf 130307497681093)) (node (node (lf 2617548835) (lf 3309887) (lf 2617548835) (lf 2617548835)) (node (lf 105016045559963) (lf 123158187999296) (lf 105016045559963) (lf 105016045559963)) (lf 14295916739) (lf 9224444023324234498250))) (node (node (node (lf 1679517) (lf 137454121795762) (lf 1679517) (lf 1679517)) (node (lf 8560081976655523119240) (lf 1187973) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 9371810785588751483038) (lf 1810525)) (node (node (lf 30238247673875) (lf 140203773386943) (lf 30238247673875) (lf 30238247673875)) (node (lf 1450033) (lf 16643981319) (lf 1450033) (lf 1450033)) (lf 8412634141899923931268) (lf 1843297)) (node (node (lf 12684861595) (lf 3277077) (lf 12684861595) (lf 12684861595)) (node (lf 35737953558553) (lf 126455112319016) (lf 35737953558553) (lf 35737953558553)) (lf 6241787981) (lf 128108608413863)) (node (node (lf 29140078370853) (lf 3211601) (lf 29140078370853) (lf 29140078370853)) (node (lf 68723839311931) (lf 139651399532616) (lf 68723839311931) (lf 68723839311931)) (lf 990910679573217476) (lf 16980484331)))) (node (node (node (node (lf 1335429) (lf 17114718443) (lf 1335429) (lf 1335429)) (node (lf 56627600613411) (lf 3440993) (lf 56627600613411) (lf 56627600613411)) (node (lf 139100906021037) (lf 126458467762266) (lf 139100906021037) (lf 139100906021037)) (lf 53332287332425)) (node (node (lf 401425) (lf 140754200232120) (lf 401425) (lf 401425)) (node (lf 129205167022243) (lf 14630821978) (lf 129205167022243) (lf 129205167022243)) (lf 106115557171377) (lf 123709890977949)) (node (node (lf 84628054252200188107194376) (lf 141304359002305) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12282388627) (lf 14227767313) (lf 12282388627) (lf 12282388627)) (lf 99135754527527676485877768) (lf 141302345441489)) (node (node (lf 12819095707) (lf 3227941) (lf 12819095707) (lf 12819095707)) (node (lf 106115288719513) (lf 105565330604086) (lf 106115288719513) (lf 106115288719513)) (lf 6376005711) (lf 13282196222757367775272))) (node (node (node (lf 1351813) (lf 16040960233) (lf 1351813) (lf 1351813)) (node (lf 8486285992611741450374) (lf 3252619) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 35738356244535) (lf 128658296356966) (lf 35738356244535) (lf 35738356244535)) (lf 136904298930377)) (node (node (lf 14161207443) (lf 70926889492573) (lf 14161207443) (lf 14161207443)) (node (lf 11879686309) (lf 10200743943) (lf 11879686309) (lf 11879686309)) (lf 15235326147) (lf 9298167940976811278492)) (node (node (lf 1269787) (lf 9482770506747171569856) (lf 1269787) (lf 1269787)) (node (lf 101716973625493) (lf 17046683665) (lf 101716973625493) (lf 101716973625493)) (lf 8560262142083443769540) (lf 15504007331)) (node (node (lf 123705863954585) (lf 3309873) (lf 123705863954585) (lf 123705863954585)) (node (lf 9150449853405433594008) (lf 119859250413626) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 12396576851988690042896) (lf 128108474212521))) (node (node (node (lf 368657) (lf 1153052362330144976) (lf 368657) (lf 368657)) (node (lf 92919941079177) (lf 3383707) (lf 92919941079177) (lf 92919941079177)) (lf 140200686117039) (lf 122610379350227)) (node (node (lf 99516339626131) (lf 2089087) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449600047) (lf 704519) (lf 7449600047) (lf 7449600047)) (lf 55531042086981) (lf 123710025195727)) (node (node (lf 837756402579759250) (lf 3178765) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 105015642742935) (lf 138548666662936) (lf 105015642742935) (lf 105015642742935)) (lf 129207314784459) (lf 130307497435301)) (node (node (lf 15235063971) (lf 3473729) (lf 15235063971) (lf 15235063971)) (node (lf 105015911276699) (lf 136352327729216) (lf 105015911276699) (lf 105015911276699)) (lf 981901281160872082) (lf 9224435015574619766954))) (node (node (node (lf 385041) (lf 991287) (lf 385041) (lf 385041)) (node (lf 1400875) (lf 11275378728) (lf 1400875) (lf 1400875)) (lf 35738356162593) (lf 53332555816989)) (node (node (lf 47832447000599) (lf 1153061708313116862) (lf 47832447000599) (lf 47832447000599)) (node (lf 11215908654132681342992) (lf 17046683655) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1630279) (lf 106389051217826615441096736)) (node (node (lf 14832378013) (lf 3375385) (lf 14832378013) (lf 14832378013)) (node (lf 66524279136281) (lf 139649252048936) (lf 66524279136281) (lf 66524279136281)) (lf 7315628109) (lf 1071984270166999238)) (node (node (lf 88255274378863047984037892) (lf 3391829) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 68723570860077) (lf 125358553464916) (lf 68723570860077) (lf 68723570860077)) (lf 990909030104334484) (lf 139104127639757)))) (node (node (node (node (lf 1597575) (lf 16040911055) (lf 1597575) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 3424613) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 139101174472885) (lf 139652607492186) (lf 139101174472885) (lf 139101174472885)) (lf 48933972287513)) (node (node (lf 1450129) (lf 17114833147) (lf 1450129) (lf 1450129)) (node (lf 1053944578930204834) (lf 15301910628) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 7121298999747529801888) (lf 139103053766861)) (node (node (lf 119307817394327) (lf 17249067233) (lf 119307817394327) (lf 119307817394327)) (node (lf 1482805) (lf 14630469649) (lf 1482805) (lf 1482805)) (lf 128106595147973) (lf 9445746397716005191888)) (node (node (lf 14966841503) (lf 3408169) (lf 14966841503) (lf 14966841503)) (node (lf 136901614297241) (lf 119858981978166) (lf 136901614297241) (lf 136901614297241)) (lf 14966989007) (lf 128108608659625))) (node (node (node (lf 581639) (lf 17248936169) (lf 581639) (lf 581639)) (node (lf 57728185999399) (lf 3473785) (lf 57728185999399) (lf 57728185999399)) (node (lf 69823350956087) (lf 136355146301546) (lf 69823350956087) (lf 69823350956087)) (lf 1117015867454554312)) (node (node (lf 1220629) (lf 1711438235534327868) (lf 1220629) (lf 1220629)) (node (lf 15906218149) (lf 12080021511) (lf 15906218149) (lf 15906218149)) (lf 14161633475) (lf 53332690034775)) (node (node (lf 10404224882845128286226) (lf 3219847) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 828761849185206420) (lf 100065759117336) (lf 828761849185206420) (lf 828761849185206420)) (lf 8560262142083443769480) (lf 1876069)) (node (node (lf 123708011454621) (lf 3473717) (lf 123708011454621) (lf 123708011454621)) (node (lf 34638710399003) (lf 128655343566906) (lf 34638710399003) (lf 34638710399003)) (lf 14027448521) (lf 136904835670185))) (node (node (node (lf 9887797121271134814212) (lf 1153052362061512880) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104984289447) (lf 3539327) (lf 128104984289447) (lf 128104984289447)) (lf 140200551866551) (lf 121510733373595)) (node (node (lf 117108525703317) (lf 14093889002892771967038) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040468655) (lf 15033171975) (lf 16040468655) (lf 16040468655)) (lf 117111747289283) (lf 140202833862815)) (node (node (lf 1946378261) (lf 3293453) (lf 1946378261) (lf 1946378261)) (node (lf 855785096552431766) (lf 102265856147496) (lf 855785096552431766) (lf 855785096552431766)) (lf 129207314768067) (lf 1062975421309026468)) (node (node (lf 12013887651) (lf 3457347) (lf 12013887651) (lf 12013887651)) (node (lf 9224227824150620029098) (lf 13422477384) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1531272257522401300) (lf 59930565189709))) (node (node (node (lf 1302673) (lf 843863) (lf 1302673) (lf 1302673)) (node (lf 58827831861283) (lf 12214902838) (lf 58827831861283) (lf 58827831861283)) (lf 96718788228421268288241712) (lf 68725718605853)) (node (node (lf 100615985504407) (lf 70927023841377) (lf 100615985504407) (lf 100615985504407)) (node (lf 12953460911) (lf 11274616849) (lf 12953460911) (lf 12953460911)) (lf 113812943986883) (lf 123710025212121)) (node (node (lf 8117414157133615939732) (lf 3490073) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 31339638497305) (lf 109963242962996) (lf 31339638497305) (lf 31339638497305)) (lf 14832738507) (lf 1071983720075411622)) (node (node (lf 125905692565667) (lf 3539285) (lf 125905692565667) (lf 125905692565667)) (node (lf 68723839311925) (lf 138552693194836) (lf 68723839311925) (lf 68723839311925)) (lf 12617996333166656798742) (lf 15906676909)))) (node (node (node (node (lf 873787397950718084) (lf 140203773485287) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 100617059377319) (lf 3178857) (lf 100617059377319) (lf 100617059377319)) (node (lf 139100905971869) (lf 136354475212896) (lf 139100905971869) (lf 139100905971869)) (lf 66526963769369)) (node (node (lf 1812111379) (lf 17114816747) (lf 1812111379) (lf 1812111379)) (node (lf 7315267629) (lf 15704563818) (lf 7315267629) (lf 7315267629)) (lf 9445602264933327044768) (lf 123709890928797)) (node (node (lf 119309428007061) (lf 141304224751841) (lf 119309428007061) (lf 119309428007061)) (node (lf 1387139475112755220) (lf 15302008932) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 114912455614601) (lf 9445746397715736690848)) (node (node (lf 53330676293663) (lf 3522857) (lf 53330676293663) (lf 53330676293663)) (node (lf 136901614280873) (lf 128655075131446) (lf 136901614280873) (lf 136901614280873)) (lf 16040714443) (lf 136904835915977))) (node (node (node (lf 1630343) (lf 17248936113) (lf 1630343) (lf 1630343)) (node (lf 89462576903014139050622984) (lf 3219847) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 69823216705567) (lf 139654620758136) (lf 69823216705567) (lf 69823216705567)) (lf 1117015867454455960)) (node (node (lf 29139004497941) (lf 139105067180221) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288719403) (lf 12482723847) (lf 3288719403) (lf 3288719403)) (lf 46734143692867) (lf 53332690001999)) (node (node (lf 120407194837147) (lf 3416479) (lf 120407194837147) (lf 120407194837147)) (node (lf 3691307031) (lf 116558433779736) (lf 3691307031) (lf 3691307031)) (lf 58829979639883) (lf 1603340847750348836)) (node (node (lf 8265006124671624773776) (lf 3391803) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1414164371881811994) (lf 109964048269376) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 15101206733) (lf 1630363545496281130))) (node (node (node (lf 1286277) (lf 2056371) (lf 1286277) (lf 1286277)) (node (lf 128105521160357) (lf 1106053) (lf 128105521160357) (lf 128105521160357)) (lf 140200551833759) (lf 9224371956933029675162)) (node (node (lf 7822122132367603810436) (lf 141304358756543) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819226791) (lf 15435874311) (lf 12819226791) (lf 12819226791)) (lf 125907840344261) (lf 1008928926708908190)) (node (node (lf 6241361941) (lf 3244303) (lf 6241361941) (lf 6241361941)) (node (lf 31339772813353) (lf 11274993704) (lf 31339772813353) (lf 31339772813353)) (lf 1053962173263995074) (lf 131407277777123)) (node (node (lf 24741763391523) (lf 3490121) (lf 24741763391523) (lf 24741763391523)) (node (lf 9224227823600260169882) (lf 126457259802696) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 121510330785989) (lf 68726792429645))) (node (node (node (lf 1433735) (lf 8121032793) (lf 1433735) (lf 1433735)) (node (lf 102816082665643) (lf 12885991488) (lf 102816082665643) (lf 102816082665643)) (lf 106115691421881) (lf 68725987057741)) (node (node (lf 819742003801809030) (lf 70927023611969) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 12953460905) (lf 12214255633) (lf 12953460905) (lf 12953460905)) (lf 927851487757353094) (lf 123710025179345)) (node (node (lf 4228112407) (lf 3244315) (lf 4228112407) (lf 4228112407)) (node (lf 66524816023593) (lf 123157382692916) (lf 66524816023593) (lf 66524816023593)) (lf 15906513101) (lf 57731273498665)) (node (node (lf 125906229469349) (lf 3539287) (lf 125906229469349) (lf 125906229469349)) (node (lf 68723570810909) (lf 15301640278) (lf 68723570810909) (lf 68723570810909)) (lf 66526426882133) (lf 139104127590573))))) (node (node (node (node (node (lf 286739) (lf 69826438324303) (lf 286739) (lf 286739)) (node (lf 8412526040113556504708) (lf 3277149) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 103916399665325) (lf 17046683734) (lf 103916399665325) (lf 103916399665325)) (lf 66526426882121)) (node (node (lf 927837191354318982) (lf 136904835801273) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102816082649251) (lf 704517) (lf 102816082649251) (lf 102816082649251)) (lf 106115691389089) (lf 123709890978005)) (node (node (lf 84628054252200188107210772) (lf 141304359002361) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12148170899) (lf 12886089792) (lf 12148170899) (lf 12148170899)) (lf 57730333810761) (lf 123709890961617)) (node (node (lf 12819112095) (lf 3211553) (lf 12819112095) (lf 12819112095)) (node (lf 101717107974297) (lf 138550545711156) (lf 101717107974297) (lf 101717107974297)) (lf 1695823) (lf 66527500738601))) (node (node (node (lf 565253) (lf 140203773452495) (lf 565253) (lf 565253)) (node (lf 127005875298467) (lf 3342701) (lf 127005875298467) (lf 127005875298467)) (node (lf 9298010295745849426076) (lf 136354743648356) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 136903762026697)) (node (node (lf 14161191059) (lf 16846119099) (lf 14161191059) (lf 14161191059)) (node (lf 11611234469) (lf 17046683653) (lf 11611234469) (lf 11611234469)) (lf 13356277955) (lf 9298167940976811344076)) (node (node (lf 7969822186296669536392) (lf 17249018049) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 99517816152213) (lf 16644186232) (lf 99517816152213) (lf 99517816152213)) (lf 114912455598217) (lf 15369789603)) (node (node (lf 88521357631641) (lf 3457325) (lf 88521357631641) (lf 88521357631641)) (node (lf 136901614182553) (lf 109963645616186) (lf 136901614182553) (lf 136901614182553)) (lf 1712209) (lf 15638241449))) (node (node (node (lf 7379382255801213173892) (lf 17248886993) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 89464347826477860678565896) (lf 3473789) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 106115691372719) (lf 1558297154291458074)) (node (node (lf 86321931657363) (lf 1153060609606779068) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228243499) (lf 13422878792) (lf 4228243499) (lf 4228243499)) (lf 46734412161093) (lf 52232909938767)) (node (node (lf 120407194820755) (lf 3383707) (lf 120407194820755) (lf 120407194820755)) (node (lf 101717107859607) (lf 126454038577176) (lf 101717107859607) (lf 101717107859607)) (lf 129206509478091) (lf 125909316706469)) (node (node (lf 1306066984232058915) (lf 3350935) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 103916399648939) (lf 125357211287616) (lf 103916399648939) (lf 103916399648939)) (lf 14295916691) (lf 9224444023324234498218))) (node (node (node (lf 1679533) (lf 1040505) (lf 1679533) (lf 1679533)) (node (lf 8560118005452542083208) (lf 10200743941) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 9371810785588483047582) (lf 53332555817045)) (node (node (lf 47830433718291) (lf 1153061709118554334) (lf 47830433718291) (lf 47830433718291)) (node (lf 35737416622121) (lf 16644104312) (lf 35737416622121) (lf 35737416622121)) (lf 8412670170696942895236) (lf 53332690051105)) (node (node (lf 14832345243) (lf 3211543) (lf 14832345243) (lf 14832345243)) (node (lf 66524816023607) (lf 128654135607336) (lf 66524816023607) (lf 66524816023607)) (lf 7315529805) (lf 131407143526599)) (node (node (lf 55528357437477) (lf 3244369) (lf 55528357437477) (lf 55528357437477)) (node (lf 33539064504365) (lf 14227783764) (lf 33539064504365) (lf 33539064504365)) (lf 8117540287063797563540) (lf 15906726093)))) (node (node (node (node (lf 1597573) (lf 16040943823) (lf 1597573) (lf 1597573)) (node (lf 56628540153895) (lf 3490145) (lf 56628540153895) (lf 56628540153895)) (node (lf 139100906021021) (lf 128657491050586) (lf 139100906021021) (lf 139100906021021)) (lf 66526963769429)) (node (node (lf 663569) (lf 136904768684216) (lf 663569) (lf 663569)) (node (lf 837765199746654370) (lf 15033171973) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115557171361) (lf 121510733455565)) (node (node (lf 88520954929301) (lf 17249067257) (lf 88520954929301) (lf 88520954929301)) (node (lf 12550824099) (lf 14228267092) (lf 12550824099) (lf 12550824099)) (lf 99135754527527676485861384) (lf 123709622460577)) (node (node (lf 14966579355) (lf 3211559) (lf 14966579355) (lf 14966579355)) (node (lf 136902151184567) (lf 109963377180726) (lf 136902151184567) (lf 136902151184567)) (lf 7449731147) (lf 15638257893))) (node (node (node (lf 1613957) (lf 17248936173) (lf 1613957) (lf 1613957)) (node (lf 8486322024707295297670) (lf 3408249) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 35738356244527) (lf 136354877866086) (lf 35738356244527) (lf 35738356244527)) (lf 123709622395033)) (node (node (lf 12013756563) (lf 68726792364093) (lf 12013756563) (lf 12013756563)) (node (lf 12685025453) (lf 10201653272) (lf 12685025453) (lf 12685025453)) (lf 13624729795) (lf 9298154428528259072156)) (node (node (lf 50031738724379) (lf 3162371) (lf 50031738724379) (lf 50031738724379)) (node (lf 103915996881045) (lf 17046839422) (lf 103915996881045) (lf 103915996881045)) (lf 7969930299079227113608) (lf 15772442819)) (node (node (lf 123708011454623) (lf 3375413) (lf 123708011454623) (lf 123708011454623)) (node (lf 9150449853405433495704) (lf 123157785346106) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 12396644407632502292496) (lf 16712016073))) (node (node (node (lf 630801) (lf 1153052362330144944) (lf 630801) (lf 630801)) (node (lf 128104447402149) (lf 3408255) (lf 128104447402149) (lf 128104447402149)) (lf 140200686117023) (lf 122610379350219)) (node (node (lf 117108525670547) (lf 8658083935) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702699) (lf 1106006) (lf 11879702699) (lf 11879702699)) (lf 112713432342723) (lf 140202833862875)) (node (node (lf 981871590655615122) (lf 3195149) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 855785096552530086) (lf 139648178307096) (lf 855785096552530086) (lf 855785096552530086)) (lf 120410416439491) (lf 1062977070778040516)) (node (node (lf 11476983971) (lf 3522881) (lf 11476983971) (lf 11476983971)) (node (lf 105015911211163) (lf 138551351017536) (lf 105015911211163) (lf 105015911211163)) (lf 1744981) (lf 9224444022773874507946))) (node (node (node (lf 647185) (lf 1040487) (lf 647185) (lf 647185)) (node (lf 58826892337187) (lf 12080021509) (lf 58826892337187) (lf 58826892337187)) (lf 35738221944865) (lf 51133398294605)) (node (node (lf 84023517546408279781031942) (lf 1148555359906676926) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11879702701) (lf 17046757502) (lf 11879702701) (lf 11879702701)) (lf 47833655337027) (lf 106390194929471084095537184)) (node (node (lf 12684861589) (lf 3408153) (lf 12684861589) (lf 12684861589)) (node (lf 35737953542185) (lf 100067638165556) (lf 35737953542185) (lf 35737953542185)) (lf 100344827939109294114947140) (lf 1071984270166999206)) (node (node (lf 99517145063587) (lf 3424597) (lf 99517145063587) (lf 99517145063587)) (node (lf 68723570860061) (lf 126458065109076) (lf 68723570860061) (lf 68723570860061)) (lf 990910679573102740) (lf 139104127639725)))) (node (node (node (node (lf 1335443) (lf 16040911023) (lf 1335443) (lf 1335443)) (node (lf 96218610196643) (lf 3457381) (lf 96218610196643) (lf 96218610196643)) (node (lf 139101174472877) (lf 125359358771296) (lf 139101174472877) (lf 139101174472877)) (lf 66526426865689)) (node (node (lf 1712273) (lf 16980599019) (lf 1712273) (lf 1712273)) (node (lf 1053944579064422562) (lf 15435874309) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 9445602264933595545776) (lf 139103053766813)) (node (node (lf 119309428007063) (lf 17249067201) (lf 119309428007063) (lf 119309428007063)) (node (lf 11363464596172608667668) (lf 15033171985) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 110514274869385) (lf 8302034753247350751392)) (node (node (lf 8191210140627843104918) (lf 3424553) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115288703145) (lf 123157516910646) (lf 106115288703145) (lf 106115288703145)) (lf 16040730831) (lf 16712016103))) (node (node (node (lf 1122439) (lf 16040927441) (lf 1122439) (lf 1122439)) (node (lf 57727112241161) (lf 3506553) (lf 57727112241161) (lf 57727112241161)) (node (lf 69823350956079) (lf 138554169589866) (lf 69823350956079) (lf 69823350956079)) (lf 1008925627771322520)) (node (node (lf 29138736029715) (lf 14020102025498287898684) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906349229) (lf 12080701492) (lf 15906349229) (lf 15906349229)) (lf 15235375299) (lf 53332690034767)) (node (node (lf 10404368998033204142098) (lf 3227907) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 846776247694688404) (lf 102264782405656) (lf 846776247694688404) (lf 846776247694688404)) (lf 8560262142083443753096) (lf 1603340847951945796)) (node (node (lf 123708011454617) (lf 3506485) (lf 123708011454617) (lf 123708011454617)) (node (lf 33539064422427) (lf 136351925076026) (lf 33539064422427) (lf 33539064422427)) (lf 15101206735) (lf 9150634525732254580904))) (node (node (node (lf 1286289) (lf 1153051262549885104) (lf 1286289) (lf 1286289)) (node (lf 101716168335497) (lf 57349) (lf 101716168335497) (lf 101716168335497)) (lf 140200551866543) (lf 122610245001371)) (node (node (lf 117110136316053) (lf 141304358985951) (lf 117110136316053) (lf 117110136316053)) (node (lf 11745452199) (lf 15033491552) (lf 11745452199) (lf 11745452199)) (lf 125907840311491) (lf 140202699612367)) (node (node (lf 6241361947) (lf 3326221) (lf 6241361947) (lf 6241361947)) (node (lf 855784546461073558) (lf 105564391079976) (lf 855784546461073558) (lf 855784546461073558)) (lf 981897982156300482) (lf 1062977070777794724)) (node (node (lf 15235113123) (lf 3408201) (lf 15235113123) (lf 15235113123)) (node (lf 9224227824150620029082) (lf 119860189937736) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1531274456545656852) (lf 59930565189677))) (node (node (node (lf 1433745) (lf 843831) (lf 1433745) (lf 1433745)) (node (lf 10994520702001000833058) (lf 12482723845) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 96718788228421268288241696) (lf 53332555767885)) (node (node (lf 100615985488019) (lf 70927023841345) (lf 100615985488019) (lf 100615985488019)) (node (lf 106114751766697) (lf 11275477032) (lf 106114751766697) (lf 106114751766697)) (lf 127007083520195) (lf 123710025212113)) (node (node (lf 1302559) (lf 3522841) (lf 1302559) (lf 1302559)) (node (lf 66524279119913) (lf 116560312827956) (lf 66524279119913) (lf 66524279119913)) (lf 15906480331) (lf 1908841)) (node (node (lf 125906229436579) (lf 3359063) (lf 125906229436579) (lf 125906229436579)) (node (lf 68723839311917) (lf 139652204838996) (lf 68723839311917) (lf 68723839311917)) (lf 1777753) (lf 16980484301)))) (node (node (node (node (lf 1089541) (lf 131407411994831) (lf 1089541) (lf 1089541)) (node (lf 127005338443943) (lf 3359083) (lf 127005338443943) (lf 127005338443943)) (node (lf 7084401006900703232156) (lf 138553498501216) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 66526426767385)) (node (node (lf 1234000593027235859) (lf 17114816731) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 7315234853) (lf 16643981317) (lf 7315234853) (lf 7315234853)) (lf 9445602263833815416992) (lf 139103322218701)) (node (node (lf 119307817394313) (lf 141304224751809) (lf 119307817394313) (lf 119307817394313)) (node (lf 1387141674136010772) (lf 15435874321) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 128107668906183) (lf 9445746396616225063072)) (node (node (lf 35736342732825) (lf 3162411) (lf 35736342732825) (lf 35736342732825)) (node (lf 136901614280857) (lf 136351656640566) (lf 136901614280857) (lf 136901614280857)) (lf 14966972615) (lf 136904835915945))) (node (node (node (lf 40134926082057) (lf 16040730801) (lf 40134926082057) (lf 40134926082057)) (node (lf 89464347826477860678582308) (lf 3375485) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 96114251527134608588390430) (lf 139654889193596) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 1794139)) (node (node (lf 46731190542357) (lf 141304224522429) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288719399) (lf 12483354682) (lf 3288719399) (lf 3288719399)) (lf 55530236715075) (lf 69825498701911)) (node (node (lf 102814874558611) (lf 3449251) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015777091763) (lf 10201251864) (lf 105015777091763) (lf 105015777091763)) (lf 58829979607107) (lf 13134568226422339960868)) (node (node (lf 8265006124671624741008) (lf 3440955) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1414163272302936090) (lf 116561118134336) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 15101206729) (lf 1630362445917274154))) (node (node (node (lf 1417349) (lf 1859795) (lf 1417349) (lf 1417349)) (node (lf 128104447385737) (lf 139269) (lf 128104447385737) (lf 128104447385737)) (lf 7084410014100092207262) (lf 9224371956933029609626)) (node (node (lf 7822230220957683957892) (lf 140204578824415) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040452263) (lf 15436144742) (lf 16040452263) (lf 16040452263)) (lf 125908377215173) (lf 1144037465621479582)) (node (node (lf 6241624093) (lf 3260687) (lf 6241624093) (lf 6241624093)) (node (lf 31339772813337) (lf 119858042454056) (lf 31339772813337) (lf 31339772813337)) (lf 5436448843) (lf 128108608643239)) (node (node (lf 29139809902627) (lf 3539273) (lf 29139809902627) (lf 29139809902627)) (node (lf 1548349) (lf 128656283091016) (lf 1548349) (lf 1548349)) (lf 121510599237829) (lf 68726792429613))) (node (node (node (lf 1695879) (lf 13872528070709319761976) (lf 1695879) (lf 1695879)) (node (lf 129204361732267) (lf 13422362629) (lf 129204361732267) (lf 129204361732267)) (lf 106115691421873) (lf 68725987057693)) (node (node (lf 819742003734659206) (lf 70926889590881) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 7084346957107568115856) (lf 12215001142) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1035937878814244998) (lf 141302345490649)) (node (node (lf 6375858207) (lf 3277083) (lf 6375858207) (lf 6375858207)) (node (lf 66524816023577) (lf 125356405981236) (lf 66524816023577) (lf 66524816023577)) (lf 14832738501) (lf 66527500755017)) (node (node (lf 125906229502117) (lf 3359067) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115557187765) (lf 15435874390) (lf 106115557187765) (lf 106115557187765)) (lf 48934106603545) (lf 9298226494919463764140))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 69826438324271) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8412526040113757855876) (lf 3318163) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 103916399665309) (lf 123159932829786) (lf 103916399665309) (lf 103916399665309)) (lf 48934106505241)) (node (node (lf 139273) (lf 140754200363224) (lf 139273) (lf 139273)) (node (lf 129204361715875) (lf 1089622) (lf 129204361715875) (lf 129204361715875)) (lf 141300197744825) (lf 123709890977997)) (node (node (lf 84628054252196339615170568) (lf 17249067261) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12550856883) (lf 13422362641) (lf 12550856883) (lf 12550856883)) (lf 99135164195684672269221896) (lf 141302345474265)) (node (node (lf 14966595743) (lf 3359011) (lf 14966595743) (lf 14966595743)) (node (lf 136901614297269) (lf 139650057355316) (lf 136901614297269) (lf 136901614297269)) (lf 5436465227) (lf 57731139051561))) (node (node (node (lf 1122437) (lf 140203773452463) (lf 1122437) (lf 1122437)) (node (lf 127005875364007) (lf 3285391) (lf 127005875364007) (lf 127005875364007)) (node (lf 9298023808193998979228) (lf 138553766936676) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 119311307448473)) (node (node (lf 10403111059) (lf 9372081034554964132026) (lf 10403111059) (lf 10403111059)) (node (lf 12684992683) (lf 17046741118) (lf 12684992683) (lf 12684992683)) (lf 13624713411) (lf 8265136760400524181660)) (node (node (lf 7969822190145161576584) (lf 141303956119745) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 103916265447589) (lf 16912449553) (lf 103916265447589) (lf 103916265447589)) (lf 128107668906181) (lf 15772475619)) (node (node (lf 106113677910173) (lf 3178801) (lf 106113677910173) (lf 106113677910173)) (node (lf 7084382990303170461848) (lf 116560715481146) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 53331750412361) (lf 136904835899593))) (node (node (node (lf 7379454313395251101828) (lf 17248886961) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 97318121824421) (lf 3506557) (lf 97318121824421) (lf 97318121824421)) (lf 106115691372703) (lf 1558296054712582170)) (node (node (lf 99516071190675) (lf 1139548160517701820) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228243495) (lf 14227767303) (lf 4228243495) (lf 4228243495)) (lf 55530505183301) (lf 69825364451415)) (node (node (lf 120409073901723) (lf 3178761) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015642841255) (lf 128653061865496) (lf 105015642841255) (lf 105015642841255)) (lf 120410282221763) (lf 130307766132901)) (node (node (lf 11208532131) (lf 3408193) (lf 11208532131) (lf 11208532131)) (node (lf 103916399583387) (lf 126456722931776) (lf 103916399583387) (lf 103916399583387)) (lf 14698569923) (lf 8781713157805590528170))) (node (node (node (lf 918828892453732484) (lf 991335) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034123400) (lf 10201636888) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 9371806279240076607646) (lf 53332555817037)) (node (node (lf 30238650343447) (lf 1153061709118554302) (lf 30238650343447) (lf 30238650343447)) (node (lf 35737416605737) (lf 16912449543) (lf 35737416605737) (lf 35737416605737)) (lf 8412670172895966150788) (lf 53332690018337)) (node (node (lf 10805813397) (lf 3227927) (lf 10805813397) (lf 10805813397)) (node (lf 31339772715033) (lf 136350717116456) (lf 31339772715033) (lf 31339772715033)) (lf 6241755205) (lf 131407143526567)) (node (node (lf 55528894308389) (lf 3342673) (lf 55528894308389) (lf 55528894308389)) (node (lf 33539064504349) (lf 119860995244116) (lf 33539064504349) (lf 33539064504349)) (lf 990910679573217428) (lf 15906726061)))) (node (node (node (node (lf 1204359) (lf 16040943791) (lf 1204359) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 3514795) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 106115557138605) (lf 136354072559706) (lf 106115557138605) (lf 106115557138605)) (lf 53332287332377)) (node (node (lf 1187977) (lf 1153058409375531192) (lf 1187977) (lf 1187977)) (node (lf 1053937981860438178) (lf 15033475168) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 141300197728441) (lf 139103053766869)) (node (node (lf 101715094462613) (lf 141304358969569) (lf 101715094462613) (lf 101715094462613)) (node (lf 12550824083) (lf 704529) (lf 12550824083) (lf 12550824083)) (lf 114912455614661) (lf 141302345441441)) (node (node (lf 12819095703) (lf 3227943) (lf 12819095703) (lf 12819095703)) (node (lf 101717107875993) (lf 116560447045686) (lf 101717107875993) (lf 101717107875993)) (lf 14027448523) (lf 136904835916005))) (node (node (node (lf 73735) (lf 16040960209) (lf 73735) (lf 73735)) (node (lf 1384489) (lf 3424633) (lf 1384489) (lf 1384489)) (node (lf 35738356244511) (lf 138553901154406) (lf 35738356244511) (lf 35738356244511)) (lf 136904298930329)) (node (node (lf 14161240211) (lf 1711438235534458972) (lf 14161240211) (lf 14161240211)) (node (lf 15906250925) (lf 11274616839) (lf 15906250925) (lf 15906250925)) (lf 14161600707) (lf 9298167940976408625308)) (node (node (lf 50031738740763) (lf 3187075) (lf 50031738740763) (lf 50031738740763)) (node (lf 846777897163571364) (lf 92369177608216) (lf 846777897163571364) (lf 846777897163571364)) (lf 8560226109437932765320) (lf 15772442787)) (node (node (lf 106113677893785) (lf 3391797) (lf 106113677893785) (lf 106113677893785)) (node (lf 9150449853405299277976) (lf 125356808634426) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 114912858317001) (lf 16712016041))) (node (node (node (lf 237573) (lf 1071986469257216176) (lf 237573) (lf 237573)) (node (lf 101716705222823) (lf 3441023) (lf 101716705222823) (lf 101716705222823)) (lf 105015911309487) (lf 138003676373211)) (node (node (lf 117110136283283) (lf 8523735135) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702695) (lf 14630469639) (lf 11879702695) (lf 11879702695)) (lf 117111478853827) (lf 123710025195679)) (node (node (lf 981886983952629915) (lf 3244301) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 855785096552530070) (lf 98967321215016) (lf 855785096552530070) (lf 855785096552530070)) (lf 129206509461699) (lf 1062977070778040484)) (node (node (lf 12013854883) (lf 3547567) (lf 12013854883) (lf 12013854883)) (node (lf 102816351084699) (lf 139650862661696) (lf 102816351084699) (lf 102816351084699)) (lf 1531274456747122756) (lf 1941613))) (node (node (node (lf 385055) (lf 1040471) (lf 385055) (lf 385055)) (node (lf 58827831877675) (lf 12080685108) (lf 58827831877675) (lf 58827831877675)) (lf 70922862469153) (lf 68725718605909)) (node (node (lf 87421443301523) (lf 2105473) (lf 87421443301523) (lf 87421443301523)) (node (lf 106114751783081) (lf 10200743953) (lf 106114751783081) (lf 106114751783081)) (lf 47834058006599) (lf 106390194929471083827036192)) (node (node (lf 14832345237) (lf 3424537) (lf 14832345237) (lf 14832345237)) (node (lf 35737953542169) (lf 102266661453876) (lf 35737953542169) (lf 35737953542169)) (lf 14027432139) (lf 1044962122311188646)) (node (node (lf 125905424130211) (lf 3473749) (lf 125905424130211) (lf 125905424130211)) (node (lf 35738221977645) (lf 128657088397396) (lf 35738221977645) (lf 35738221977645)) (lf 5973401623) (lf 16980484325)))) (node (node (node (node (lf 1597587) (lf 17114718415) (lf 1597587) (lf 1597587)) (node (lf 100616656707747) (lf 3506533) (lf 100616656707747) (lf 100616656707747)) (node (lf 139101174472861) (lf 126458870415456) (lf 139101174472861) (lf 139101174472861)) (lf 66526963769417)) (node (node (lf 1204243) (lf 16980599003) (lf 1204243) (lf 1204243)) (node (lf 1417261) (lf 15436128358) (lf 1417261) (lf 1417261)) (lf 9445602264933595545760) (lf 123709890928845)) (node (node (lf 88520954912905) (lf 141304358772929) (lf 88520954912905) (lf 88520954912905)) (node (lf 1387141674337476644) (lf 15033573472) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 119311039013063) (lf 9445746397716005191840)) (node (node (lf 1318945) (lf 3457321) (lf 1318945) (lf 1318945)) (node (lf 136902151184565) (lf 125356540198966) (lf 136902151184565) (lf 136902151184565)) (lf 13893198023) (lf 15638257865))) (node (node (node (lf 1237127) (lf 16040927409) (lf 1237127) (lf 1237127)) (node (lf 57727649128485) (lf 3539321) (lf 57727649128485) (lf 57727649128485)) (node (lf 69823350956063) (lf 139653681234026) (lf 69823350956063) (lf 69823350956063)) (lf 1117015867454554264)) (node (node (lf 46730922074131) (lf 1711436585126035516) (lf 46730922074131) (lf 46730922074131)) (node (lf 8707709976289488486564) (lf 12214255623) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8338874188302428700867) (lf 69825498701915)) (node (node (lf 87421711769747) (lf 3252619) (lf 87421711769747) (lf 87421711769747)) (node (lf 846777897163456660) (lf 105563317338136) (lf 846777897163456660) (lf 846777897163456660)) (lf 1663051) (lf 1603340847951945764)) (node (node (lf 7084274890716363292816) (lf 3522869) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 34638576050203) (lf 138550948364346) (lf 34638576050203) (lf 34638576050203)) (lf 123709085556937) (lf 1925227))) (node (node (node (lf 1417361) (lf 2056419) (lf 1417361) (lf 1417361)) (node (lf 128105521160359) (lf 1105925) (lf 128105521160359) (lf 128105521160359)) (lf 140200551866527) (lf 9224371956933029675210)) (node (node (lf 117110136348821) (lf 141304358985919) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819226795) (lf 15301640199) (lf 12819226795) (lf 12819226795)) (lf 125908377182403) (lf 140202699612319)) (node (node (lf 2214830101) (lf 3162383) (lf 2214830101) (lf 2214830101)) (node (lf 1515577) (lf 109962437656616) (lf 1515577) (lf 1515577)) (lf 1053955576194228418) (lf 1892455)) (node (node (lf 8338730055520019054755) (lf 3424585) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 9224227824150619963546) (lf 123158724870216) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 12544200349672429617172) (lf 68726792478797))) (node (node (node (lf 1695889) (lf 712759) (lf 1695889) (lf 1695889)) (node (lf 10994736874783114616866) (lf 12483338298) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 96718788228421268019740704) (lf 68725987057749)) (node (node (lf 711652314142883974) (lf 70927023808609) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11879686313) (lf 12080021521) (lf 11879686313) (lf 11879686313)) (lf 127007486189767) (lf 141302345490653)) (node (node (lf 4228128799) (lf 3162395) (lf 4228128799) (lf 4228128799)) (node (lf 66524279119897) (lf 12080300084) (lf 66524279119897) (lf 66524279119897)) (lf 14027432133) (lf 66527500755045)) (node (node (lf 99517413531813) (lf 3408215) (lf 99517413531813) (lf 99517413531813)) (node (lf 68723839311901) (lf 14630469718) (lf 68723839311901) (lf 68723839311901)) (lf 53332287348821) (lf 16980484269)))) (node (node (node (node (lf 73733) (lf 131407411994799) (lf 73733) (lf 73733)) (node (lf 127005875314855) (lf 3391851) (lf 127005875314855) (lf 127005875314855)) (node (lf 9298023808194401697964) (lf 139653010145376) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 123709622493385)) (node (node (lf 10134659219) (lf 17114816699) (lf 10134659219) (lf 10134659219)) (node (lf 7315365933) (lf 16644087928) (lf 7315365933) (lf 7315365933)) (lf 1597507) (lf 139103322218653)) (node (node (lf 6789122479188201341064) (lf 17249050849) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11363464596172608667668) (lf 15436226662) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 119310502125705) (lf 15504023779)) (node (node (lf 53330676293661) (lf 3195179) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115288604825) (lf 138550679928886) (lf 106115288604825) (lf 106115288604825)) (lf 16040714439) (lf 128108608430249))) (node (node (node (lf 79791760605864921497911300) (lf 17248919785) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 89464347790445215167578120) (lf 3391869) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 96114251522628260181950494) (lf 52233044189211)) (node (node (lf 46732801155093) (lf 139104127525053) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228259887) (lf 12885426183) (lf 4228259887) (lf 4228259887)) (lf 46734412128323) (lf 53332690001951)) (node (node (lf 120407060603027) (lf 3482023) (lf 120407060603027) (lf 120407060603027)) (node (lf 101717107957927) (lf 119856968712216) (lf 101717107957927) (lf 101717107957927)) (lf 12175328513094859710530) (lf 130307766132963)) (node (node (lf 8265006124671490523280) (lf 3522875) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 105016045559987) (lf 12885606464) (lf 105016045559987) (lf 105016045559987)) (lf 8265082710607389065360) (lf 131407546245323))) (node (node (node (lf 1679493) (lf 1859763) (lf 1679493) (lf 1679493)) (node (lf 6789194545579406164104) (lf 1187845) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9371810785588751548590) (lf 9224362949183415074970)) (node (node (lf 7822230220957885309060) (lf 140204578824383) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16040583343) (lf 15704342535) (lf 16040583343) (lf 16040583343)) (lf 125908377247941) (lf 1144037465621381278)) (node (node (lf 10805813403) (lf 3293455) (lf 10805813403) (lf 10805813403)) (node (lf 66524279136309) (lf 123156577386536) (lf 66524279136309) (lf 66524279136309)) (lf 5167996997) (lf 131407277777095)) (node (node (lf 55528088969251) (lf 3162443) (lf 55528088969251) (lf 55528088969251)) (node (lf 35738222026805) (lf 136352864600136) (lf 35738222026805) (lf 35738222026805)) (lf 121510599237781) (lf 13429720636300764741676))) (node (node (node (lf 1433759) (lf 141303956185305) (lf 1433759) (lf 1433759)) (node (lf 102815948431523) (lf 13422862408) (lf 102815948431523) (lf 102815948431523)) (lf 106115691421857) (lf 68725718556749)) (node (node (lf 1253401) (lf 70926889590849) (lf 1253401) (lf 1253401)) (node (lf 12282405043) (lf 12482723857) (lf 12282405043) (lf 12282405043)) (lf 1035941177349128326) (lf 123710025179297)) (node (node (lf 86441664369572614550798358) (lf 3408159) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 66524279021593) (lf 126455917625396) (lf 66524279021593) (lf 66524279021593)) (lf 15906480325) (lf 66527500754985)) (node (node (lf 6641602578041397330052) (lf 3391835) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115557187757) (lf 15704342614) (lf 106115557187757) (lf 106115557187757)) (lf 53332287348809) (lf 1957999))))))
set_option maxRecDepth 524288 in
private def p2458753 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x343e4918a8c94bf297c6654d0d91162224310862b0eea2a0453e85d313d624ec4c989d5048231fe2848a6909e2087c54a4a5f94be295c22c845b112602143688c7e9a171b44684c89318fd341e42c88c09a0b137c0334cbb950a03840808103000203ac53881a1151a32ec6654d0391320f52680c2ff070e0d3a67fc3e3116533f649f89969977008c00f8869153a243c67e885b1126227c1a78aa114ea0e1c1c88a6d14d232ac4d789b5127625044c989f1048226dc3ba8cbb150133f64878a5f14ae23a447386d10da60214413893299f71fec0334cf98f3a33de1d0888899eb07241474cf3843e0e241a94cf19022239a677c6a1118133b617d849299d70bec24d4ce9945a28fe5208a3e99a3249c4434a559246222a4dbc0250042174a4c8c795110d263e3c7888c92f324444b4c397111125960d08939924a29e2163c2ff07020d3a161c38908920d4a108c2fb0939013e449804e80a31704108400181c204040818051000203ac161877514e229a410482c7153a0e441a9835110be22244398a950eda236466542c790d20002161ca7114d208240cb80ff004600844348a9d072232dc1a88a6d10b60c1c53a82c3063e26bc49d89d5058e24ce4398a948677154c33042c7931e009400f879d18ae13ac27a850914f90b0e52f801d07ba0fa41ef8aa114f2247444588891186231424e87b30b020bd4033869f0d4618d2108c6850cb5083e4a189b682f30e84235404f90222392001c41500cd00060288a69041204040bc80e1009e000c0008a55067629c4076896512d224cc49c8979132204cc1078211058e0b0c6728a6d10ce2a7466189ad128a26e41dc83df14f21ebc6684ce7948226bc18d4ce585fe0e0c1a84ce38ba633864a089f099bf174c66eca15145227ba66dc31b19b327c466bca0f1369335652089ea99a70e6c4464ccd98e226ca664c2fb04c1297633488b288d70bec133405182060404070805108d61dd454280eb14e221a454e8209199a32dc5368cc9135a26d44a28941137227c46688a7903420f7c52e8a8c99a332dc536838d06a610a444483b9123a0fa45504a5d94ba0ee265dc621110d2976012802108622a9448788870c4232ea4c7ca57003a0c2c184801a842729740018a5500e2084c4ad8a2b131d333e1c6888888d70144104810102f20384011801f150a03ac5388cc5153a11ac1228993127626bc6644ccd94ea0c1c1aa8453199721bc5524cc9996e330c536498d8f422222235c20914e211ac15e8cb714da013c01180210006000452a88730636084c4d6898d128a24cc4dc8979026632fc1dc4cc7928a26e2662c8691509330e0118021063533061c6888a88d710a42358353071a29e265fc2e3032e0f7423683e914f22a841c6891d093932f618d8a6c8eb31e3c44343b79282276a18ac7e9112a230a028c209058601441db820d0eb20c52656c919110d26863128886876b2434552431594e205e44d083b5020203840118021003e09144c9893b135e0c545368cb710ce2a721dbc05102f20b0c4d083b5076e0824081810101c2009401180210006000452a833b14e2084c4c8893912d203b4656877510d22a7465b8a6d062a26bc4da893b1282271c4f8886f0ba62a945408cbd1112221c1c6862114f206845464cbd91de24442398a78995b008c010801f048a264c49d89af062a29b465b8a1d90d22a724cfc39704632494444405182f20b0c4d083b502060404070804f000208c4656813506762a144398050926f29f4278850880a329c4161820900a2297401180210006295454a8213131a263c4998937133e256c13b80710a7621a454e8cb714da0c544d689af136626d44a2893b127e250450e89d5142a27c465e8025004600843cd87390ba62a44540871f09ba1db43a687ff0f9e1ee265eccaf14f932ee2e98a80997320444294c7b98f626ba657c025003e32ba656c2c312f224cc4b2898d195932de17f838706a132d63ca8cb39246221a658c7970ee132b619d8cac995f14242c4850c995b000c0008a5501da21cc10949a180a2013c0018001026609d44be8a27134132ae1f48316995315f40334ca789921ce2652c90f0c5e222a651c0cf0bcd32862078066990b15cc6424c9f8ea21d3c2bf87f300cd32763a8874f0afe1382645c59f1915326e413859f0109326614587cc992f08643ce876e992b20243e64c938fa21ee2648c7d1190e1ee4647ca3d191b292c50e4c8b85be0212644c90d11c9321e1f988f5116132162ba88c09907241c4744c818e4a218a63fc90718fb205c4724c7b948228b263ccb41017e2dea63bc90711cd31d60b883d498e7052432d4c71927e2852637c72710c531b649d89eb0ba131ae3a9874d0f5207fa62ec00703d23172349c69300cd31a63e287cd056a15d40334c67920e230a632c80b0f89318e48388c092b325644a6c05312662532496c92d000d318639685530f95317e0038c5d80a624b451c894a8fdb1fdc03347eb8fda1fac0334c5b8aa21b5432b4c5986020ff41ea4c5790be312a62ac3f31161314e2648bd698a325640384c4f927a290a626c4ab094e1f0a625c21f0edd31260f68332988f03542f44c4583f61d42621c371171531066208bf90c2e2f4a620c6010c0a2f5a61fc35f06ca2dc2306cc3f0c1a2f943008be88c1b18342fd8bf8987f2fc460085f71835) (q (ReplayFast.packedGroup 6 0xf40854a8d951a2f6c3c38b62951b1de43bd8b568d271a543494a81889620644754a7d902e16cc4294a798892224c4744a6988260cc252bc4f70ed5285642e85e8942320443b549f98f2e1db24fac5bd0a65276e42a82d31095276617a8268937328a44ec49b78f9e1d324aec7990ed924fe408876c841b0ac40334101873a2222000ca9d041a04040008a6512ba24fc6ae49af84120d424aec357111104060808a9c841b2a74106800114ca2a144db8889111624fe4d785f50c5234b249cc80b1911083654e8a851a1e24e4477820d14da0004532895d0c522a0449f8d1c92bb26e41068a6d111a24644ae49c18f5a22324dcc00114ca26de1c9887714e124fe1f98677127d2576011802115420fcc4ae8ccd063d24fe01180211a9517be51889f8849b292c4fa420d950a0004532839d01c217bc0808889111618a454089b713d627bc49d893f041a093453849af93de24fc50a895c820304045424997873a222a2f7c5ef15092596492888a92bb1dd43d08a57152125164ae8a27138100060008cc5153924de1ca8cea8baf0e54108446d86020ff419743b5872a33b2126c99713b231fa000ca8501d629c46a280e100020d5c0808d4d14f20934536837314d2009401188891a8e1dd43d489d5152224ec5088738849b038454280eb14e200046a68a791a2a3402109c3e90775040643783b48003007c0108d4501c22a140758a71000203a4126821308da29e42eb810b020229b41c68a5f14ea22243ba80230042007c18d89ad135e26d44a2893b128226e44c989d513e2346449b820914d20d4c1228429197e0eea080ca8501d629c407080011a8a03a4126821308da29e41c688890eea007c07f8023058e32dc17f84450412349c5348241133225044ed81008baf008c010896d12e224ec49f89af132e276463f8cbc88db008c010846d03422a343108a811a1a29b466d89b688db0094010801f021625ac4b68971128a24ec49f89fd13d6265c4ec8c7f14da34e44b283dd07be2a8453a8899118a198c2eb8a810c421a3c5468a890d661912109ca71042632bc0d08a8d032e34c453680250046008400f888b110e348c1c8877514fa29a423682451326266449d8941135e27ac4ed831f0a1a0fcc2d28aa10e3a198c34c85d7150111b63ba8023004211b418f89b30f4224fc5488a1514ad084e5388213195f330453c4213803e00840858971127e27644cb8a71004a008c44588871a460e443ba8a7d14d232bc2848241048a0b942788212849b0934687496587e634e2126ca71049a220c4b28939003e0084085896f127a27246a88d01069e29b41838d3907be29d26a8c8ef085211d44378aa5120a114c55083e314e909364b28939003e00840858971127e265c4b7893d139223bc538824d14da354469c424d8046007c6808cb705fe0e1c2148209111a11d43ba83dd04820cbc1268a689abb0d5c4454d1793d62904504420d9326008c00f8775041a345a671cce31369356e1c3888c9a8b35145424d5982920f6a6abc7f100cd355620988c49aa728dc120899b9286266a4caca31132935461f98d1c9a9f0e443d7888c9a970c7c681cccb1165287666f8ca680032a140008a1c94af00940118738926713743a647ed8fea1fb21d9c449058d00060008a851a8a03ac53880e1126610a46808a6d14ae29e41c68a5f06a629d41d98d3906e6352c5344ccb989e26c252bc42902560dbc69c83dd07660fcc53a8aa1060e340a499ca8501d629c40008d4501c2332c1ab8a57154a24346a68a79089234045368373111229a43ce89329a9b0dbc1bc8a6d14d232dc6a5c21f1265352662789ec94af21bc54249379a8e2222080c10114ae009400f801d0eae08ac00a81c7065e0ccc20880db0c4a24da6a3c775004a007c67c87b3126e2a5268ec9191541332e00f8021021625c449f899713b225bc49e89c9199631fc536896d127626bc011831a94bf110452f4d11843e1db263fc0250046007c65b8387041222243ba8d11048231fc53e4103860e114c0814d0d996e08246864ccb9a3a29e44888cca9a3b23bc095847510de2a944828aa11a3a0f8c2298a749a8b17d430486030c0e2a745468a7d1a87248c6914d418b3e214a69fc82511c934f61f48a5c99cb087c6724d3b924a349a69cc0230042007c085831f1a6f34a44b64d3585b60212699c93d141534c61c3888a9a5f34a44e34d2d936e2a02688c023003e1dd43d98d109a570e5c4454d29948226ba693c7af111134965208a1092e7283c4b94d238f5a221a690c4dd0ea1347e49e8a2e92ef28e44bb420d8f2a1ebc54a820d14d134761ee83f307c629b453a82538602040e44f83d482031e5454a400181c204040008a8501d6040c1294d1b860e100c1ea425394f229c40cb8d1504a534660128023003e26dc444888b15021dd4312824114fa29a428484f119f22a5268bc2410f5e29a2689c541096d094e53c8a710046008400f8869153a0e34680835314da0c6c4d7893b1326249424d888905c6094c6894d158892332a689c23b14d132ee20483d494bf0c1c1a74103997606845468a8501d629c40008103020203840118021198a2a7452f8aa11a1e34345368d1307e60c7a689c023003e26bc4da893b1282264c4f889b715021884445888707221dd4688c24114d1343601280230042007c65b83871a19) (ReplayFast.packedGroup 6 0x1e4c3a849f193e2335c18c4b118972173a582c0150032172a57ac3871319256e4ad807094f31e343a64a0d8fde319a49dc1a112061bb449d887c927b242c53c475f941e2832370c017029236c21e7cc8f0f7501de430855318c20f3c330407389ae01663a6875f096d015e1f488b280ab1b845888055121a35da02ac07700e62ca43708b110cc60254049805700aa364c5828d9515fa21a45928b1f0eea1e843d78b1b15ea01644598a43127a284c65c889b1016239c42884530f9e108c51d873715f236a60ec8da680b301640398b2907ba0fcc57c83871a620bfc2ef8330963f0254049885310222c7a6c9cd9301260244224849b071a35da03bcb111aee23bc0398b291622016403b888b0c422c5c4808da9160901de0398b29162201646d78621162e2404582838d1b2501ce02c807700e61a3c34c86da9b5f23bc4438daf16211b8602c807700e61b7c34286e09b9f22cc0f38a49041e0c5a6e6c30107a9266e4cd82449b970fcc6e4c6ed1b8f22cc6e1ca3f141136f621488e69afb26545054b0d819e0cd2580c4b90bd12aa66b988629477079c39b4a2f8f2a214a4f5c60f128306843764761817e0c6a39fc1e7062e3334653411b8fc620243e140758e4e1f0a02ccb111b7a016402a80750d5e1b34356407580e601dc39f86db0c9a2c445178aa9023635dc58886630ec201d41848d9280eb24144448b110f422c6c65c807510362c7a03ac85f00ea015c47387cd07920a323b0cb1113d62c345888af10c6a374c1ab8d7d017e27c44a089b510ee0c6457e838d060e2c0208dc761155228ea08ac11b022a02c26b9c015002e1cc251dc863162235cc5928d3318de1c7c51d4d3396222c7e4398b1e96132824376473f96221bcc39f4aa980ee01cc02c80550c9e1ab444986e0945f2c4439fc73f1aed24ee6998a2e8e7f01dc039805900aa1cfc37b86df120a1aba39fc88b16222c34331873f0dee24ec57889eb8726364a49dcdcf15f217f405f85d113e225044da887715fa0e4457a888710e6354458f878f16351d6e0f387388e7f1d6c3b08b110cc601dc039805900aa2c5c36d86df0d5e22744828dd3110e2c342fb83570122023c02a8a63062624ec5788121074a02cc06e80a315ea174443189f1128226d418d831903ce0f7458d873f118524ee2fb80bf0ba227ac49d896d155203ac57e838d07222c1457a81a115421eb45844aa986ae041443b81a11b851d6e5888b0d0cc601dc0398aa900b20154070875b162e1b7c35785f71ae62c944828dc711162be46e4835715e203ec05f838d0ba22c144f581a1127625b4082475b962235dc37b8dc70ec22c440398aa900b201546e480fb01ee0c2c4378873165a2c7c36686ad1126221c431888b0eb60d0c4734dc98122023c02a8a631b9203c41c980dd025137266c98b109b8f024404780731552371c6b98b251a6203ec1ce81289b8f2c440398aa9013e03f46988d768ec32c44331807700e62aa402c80550c961ab437086a712121bcc3b080ab01fa37346e48091011e371c6e581288ec32c34048808f0ec217ec2fe8b2515e204844cb8dc68ec33744048808f0ec22bc40908dcf1b8d1d865868dd11baa2c344308dd110b21d846eb80bf1ba51d86473886910ee21cc5928afd163e1d844434dd793e225044da835710d221dc6e78b2515fa2be41c6845306322c0658283df160137566e78d7b15f1374e57c8dcf90d221dc592838715f933662fe80bf0ba233646e74dd1911635da6e7c357063137360398aa9015603da6e5c3931aed37264cb8d769b8f015453180a501b9371626485ce9b872c141c68afc9b830e441a84dbf873622226dec86f165936ee42b8db9844a1dca6dbc2250edd36d64378b109b67225c34488c49b63155c3304c679126319a631c89318c5273639888629287250c4e64daf90e61e5458f4dad913e239a6d5c8b7189f313c5094da98126024443b886f15fa2cb422489110935369e1c382ff065d36966b98b249b47131c39a4da1897a13b42844d9f8cf217423b0c76106a936763e888b09b3713242e94d998f2a365e48c88889b2b21dc5884d9390ee2bf265cc733147721bc4398b2d163e1e5465c4931947624c26c8c1a108f125664ac807099730254049805900ae204465c87fd109d363e05d83189b1b02fc2e94d8b87be11d26c4c37107be0c5a65cc0950126241c65c494b9296014a6c3c1e7194d361649084989b0722cc6c0ca43127a26c418c4d7f843e34526bec5f50c622bc46bdc0bf0ba135e63c184c90e6935de4348b249aeb10a41e9492f99be1cd2496c92f125935ce4348b109ae328d467085d09adf112424d4d6d87e623fc4594d6b817e0c626b4c7d11acf13246b2c7351ac733742e74d6184de09cc3228643025a04c429e853918bd357e0f38d511abb333439b4d51817e079c1b9831a93bf28e44ef4421894e15c4273441f8842018420f4d4d838e0d141994d4b8b82196a677c9211a8e000c3fa8cee9a8f231446186a30fd935161c48d39843e099a001c417000534b62bd85770e99347640a8d1984461db268ac3890699343e64285549a1b1604033869f0ff933b62be84e099d715f42734cc5902a214a65fcbe30f0e30a265ec775005600b453f87810f0e2a5c5498caf8e3e1d4263fcc7f0fee1fd43498067082e231263fc8c1118610543494aa186e6))) (q (ReplayFast.packedGroup 6 0x2b061b68abd83ce0c5a55cc553096d2ad63128ab18f4e2232556c7c305521f32551c1a106f211e2545c2a503fd298e3bd8e008dc322943704a5b912e31fa00dca87003528ae5418a2a945329ec5144a2794e6289a507caa3141d281e5478a0694072a7c50149ff954e27fa4feca9b13f9278653f89e093a729bc4e949d194ce27424e7ca97139d271654989c4937f29ac4df49bb94ee26ea4d2ca8b1349292e44c8cba9483110468d408594c6021201ac027006928e60158e68808f009c0234043804e010a022c027008900fe043802f007d021652d80848027004c042401180220212007c00f0109006e566801a94572b2400d4a299582006a513cab90035283e574801a940f2b5400d4a0395ca006a4ffcaed003527f6570801a93c32b1400d49d3956a006a4e8caad0035273e56e801a938b2b6400d49bf9562006a4ddcabd00352696568801a80f701ec00d407980f2006a01dc03b003500e601c801a806b00d400d407d80fa006a01bc0370035014e4e2805280e3281c0384935944e24d2003ca2b000d262e515898a92cf28ac4b34949945625224ceca391339257e520895e931329044ff4987948226ea4aaca4b12a90276525809c9303292c4fe417f939e05fa4bfc9cf137d25d64e7897492c3283c501456d945215b2251ca2909450a8651482a08adb27842b644a393a6128a4afc9d109450a864d282a0838b26240e24955930e07120bfc98102fd25464bf817e813b258404e407192be01c2029c95500a5253e4a78052926b25440294007926a001a64cc72f11463262728c8a31ca11cfe3c3873e80e71ca40394d678ef2359a02cc72900b138f601d8e3c955302b455446e18b921b8263fc92118fd01de45080769a9b0c246a64e6b874a39aa750c7a919ed118618484609c5f0e2c7174cbb860232ea74fc77b14752a0648a8a809a3b1cac68e4d1b9132346a64dc03b19350bae04582ea992b1c9c64a42e981160ba20d1c0890345030e01080c283d7008c0f540ed806203b262dc8a118b5325e3958c968b5b02342d645ab811a16aa01fc01f007d31be44d8c6e9cd30a947344e6d923a39b2714c39708d933b604a8e289273226c49c4ceb805a33b22dfc02d19d513fe01d84fe89f700ec27d44fd807613f2272c02d09c9011e01a804685fb02542df40d98052036206dc02901b506de04982fc812302440db41bd812206f2021c035008506fe04881be808b00d402241b9812206e2645c03b191503de01b80f681f700dc07d40f9806e03e2114c039045103f601b80fc89c300b427040df8052037a103c02b040d06ee04881ba845b00e4116422b807208aa273c02d09cd138e01684e289d300b4274420580560812100c02b0401080e015820283ff00ac0ff4e5d8122397206ec02901b937fe2b88dfe9c5738b47154421805a108274ec7a911193a6e1838e4c9d3306841b784749d2f05c43578e9580ca109a749c041024d3a462a886569d1f1f8c4614e8d8b42164c4294e8b909a165442a4e6d913239b2744c5510e4e20743e14e87902236b2742c3a1124a396a510ca291441092e125852e9d0701040944a31862e26c651889b0943f290450f4e8182be125a73fc18d07a939f63f287e700cd255e4ab80709cf70aa41474e798da223aa73bc67d07f622ca4a9c053140e254a73ac66917cd39ce43b8be48e1b1c3442a4945928a01c2498c931000d39c61ee83d29cdf02cc18c4e6d8806230a735c7b30c62223a06ec0a102c20372734c1c90409399e020811e9ccb073c0e683d29cc719a44574e6190ee2e3a72fc28b07a539760c0815f0371396e3d488889cb31ecc4474e57925216f44294e558b6614ba729c4db0e9939461ed83d302c631a26abc7f31aad2aa60578aa89c9f22843e24e4d843e0d32725ce4b10e221dc6024e4b972239264378ba09c8f2e24722c8771751390e4348e4190d62e4271fcc3110de2ff2230c22506a9117e230807f08bd36de3958db69c7b13ec2c8859f109d38ee35186a100cd123e34e869f00cd12062478481069938e60318065083938de0c984629c6b24344434e338bee173a718c333065e05b406d4e2f888e03cc1a74e2d913a22945dc4e2b9826227c5d54bb397660f8c5e44c9d993a00b43a84e298af616fa713c901165138963d78dbe9acb182c6b24e2383de1d3a710cb7f10ea2db269ac0391a69387e40c8e1d88aa239a70dc2f11032214a70cc1e70c16384270bc029005a17a270ac60b1b89384e0f38e11899237d2707c7a10ea9383622d88e89c1721d46104e09984221d45cb4e0183ce380451d4e0795ca0212702c87317d9380e32d865d0966155a4abca3912ad380666683169bff129c2ab4dfd981e18945ea4dfb805205b43f64df990e62fea6fbc029005a17aa6fac5cf19ba1ce26f9c45306a937c61e5814a9bdf24145924ded948622da6f5c7d1115d37a6404876a9bcf35242e749ed946227b26f2c30710c5284e5188a1292df28c44b74de388ba23b26f0c9111115377e49289909bbb24946954ddb8f4222326ecc77b0eb525961c6896493af28c44eb4dd7815a052a6eac71f1ba1374e40d88e49ba30bfc4314daf873e124a027c907009d365618888629b27347c43e4d7799fe33a443e4cd78e42228c4314cb98f1e1db2630c61d10f92ca61f988b2964b224c4724b1f92121c6a58dc71f03f6) (q (ReplayFast.packedGroup 6 0xf6416b8e7aa04707ec3a7502183ce3e3280fc187012140761c38cb7069a027c22880f6a0370e1c1c28c7ea033227c22983d2962f2c5c008800f140d31760f08c5c9bd31c9c6f443f987f21f744585017870e0d3280ac3e90cde3dfa0bec17d18a1404e10f839104c902d605a8318a0230fcc1b78a30a01f249479e4d058bce17a40b88d0499433bac650500d808214c2805c7470e92160a76bc85b10be3b5a804c011002600da803c1b502514016404876ca00707646555001805200b42f64fff8c3a181c6004ffd8c4233027fdc4df14f13fe62dd871c9fef06d41c581289f2f0be424c4a6585f2214200fc91f11890006010801f0002330c7cb8a649feb249c660497f92fe29227f9c1b50e2d3fc61b78d6a9fdf170434285e699f712b42cb84fa8ff31fe467d4f8d94261cda7adc029005a2a0c34c85ec93cf22547ad466d80a6279a324c6490c8604c4096866d18bd0f9e1f38f8c9fdb0dd41b68bca9f731e544464dc386f23eca164c3091f710b066e188ae84870b0416482429fd70de40d084769fd3129c7f3c57109c53f967db85ea9f5710c47d54fa98f223ea27f1cdc30de13f867d08056942b18943d384dd142a1d427efc4b9195d056e0cf815b0dd93f7605985ea956318c45584fdb8e9e1d4c3d384e09fb3332c02b4fd786e635aa7eac0571b861ba27b8c36f1ee12b163188ac49fa70c2c1848a289fa318947ca4fbd9f7a195a7e7c7e10e993f362e4830b10c53f0e3358fc29f9710c47e4c3df1d313f1e1848fc58e5e218a7e1c12d0c893f0601e85089f7f06340584fbd831a197a2b1c6ef0ac61bb27ddc2270ee53ee6110834c9f6f058405080d89f6b261c4e34d8f87ce363a1f5c26b1c9d0a661f588b105320ee2277c5a709de142a7d9c4311f593ec606681729f5f15bc17e4fad87c63eae0d0847495f32be400780130022274a73ac6771ce90f862fa83e09f531c7c499417b89ba32ba0bbc17b02ee0422283c5a709de141a7d3c77b0e713e9600889be9f4700445014fa1948e1d7c3764f498cf63d227cfc2f910a93e762d386ee9f3718a459e4f9989ba1d527cbc9b512e6041a7cac4dd0bc53d0618b8f411f27077462f4f9189ae178a7c7c59110953e36060831c9f1702e42e844bf92ae12fc62840bd817a042a7c4c897118a230c3fd86929f0f068459844bf929612fc4984f8589721d4233ac95718a2256c003894b0cea12fa7c1c1cd05193dc61ef8f709eeb18c47ba4f81979e10ac5d04f7f93e217427bec309061627fa7bdc0870116091225fc4bf0b9d3de63d08a929eef1e546674f758f4e221a7b9c6311e313dc605f8e991edf34bc18c4f6d8e5e0a047274f6b87be066c23a4f6987ce3d9e06083189ecb061c24c4f638026003c01c4f5d8e3e1f847ae4f61807a14327afc71f1ebb1e343a74f5b8fd6230a7acc5991bfd19e625c85d28ceb19e433a894c9eaf0dd47a04f55817e336c7a84f538f0e329a7a8c60f1af53d3e05f8b2e9e9b04244ad896701d93d2e58e8adb12b1199e3338f498b521ba27a3c7510e9a0acc0ff4f458fde212a7a1cd2d05f93d061f28f3f83c60c5a79ec7a1199d3cee0b886a69e7308a479bc019038e327279acf3517d217e45eb4f358bee17fc5e84f338cca1742798c5a712b13cbe3d0874e91230e8c448459f8b3e13ea796c71f0f1e1daa795c5c309ae12da794c78d0ed53c9e38f874c9e4b164417e43e191160e341c98b36854307941f082e704de0a82791c6291e430e4c4454f1f8262317a78ec6291e1d3c6e3ca88889e331e6c4434f17811a02243774f15912a3c4e3f188c09e2330545fd86b318113c3e1d1888a991b26046468d610f753c365fa886f17c93c2e6148f0990de2fea150c7d505413c1e1c988889e0b225446088c5082e1faa781c30904553c064498c029dff2de43598b769dfb2fa45f386b317c93bee5ff881b17f93be61ef8ac09def3bdc77c8c070d8e2fe277cc6b70d7a2fda77bcc1f180a1acc6094ef584fa1f22779cc1b0cd2303a778c28b1ca13bbe2908527109d3bb6501886b144d3bae06b841106613ba65cd87d1172d3b9e0c6814c9dcb307c3348c129dc7355c03384df0ea53b8616c82dd03ad3b7e11187729dbb0a2c73e87c49db739f43e14ed98106166476bc7cd155a0a3276ac7970ed53b4e3c2893a9da316742cc84b69d9f064407d4ecd8b3a13fa765c87110da2e62764c43108722e2a761cec31d8f30dc3e88c289d8b06340a54ec38e6a30a2760c7d10e693afe1f18d9c9d7b21c45c44ebb986221d45d04eb980fe1b7a75bc02b00520cca75ac72f0dbb0c0c43146d98dba020436c4eb380fa01e436f4eb1906620fc3e14eaf8b861cb44314ead832203da30bcead1d5e185c30e8b409d5f2f5c30d8b389d5b306c5a4861917bd3aae26c852c9d53133c2964c7f8c0231fa753c19101f9023e394876a808f023c0234ea5982a19a46044ea38cd22fe2300c60117f218245a04e698bd205bc2f14ad5860a1714431405580aa1a3456a4e0185461f12300c6010c362cf268dca070c02006a65dc9a50cd2281a568c015060a2b4263fcc1b1802180c5a44aed80c6052a574c02b00520cda572c03b00721dca545c1c915152b86598839316d92b760f38caa95b32e5c1c98b4295ab19343488aad00cd2b460678acd86660cc4158820095931894562c79b1119) (ReplayFast.packedGroup 6 0x2a7c016802b0f4232bc6f84f3da08642c454f805d005a00ac4868f3d0f4222243a88caf0722215c86f845908b606dc04290551d1a3222873c2dd045543968218321005200ac1c38332a16300b401588672161438e45890e1947e271a86fc85720860c8400588e711d2415440c819104560d52857c915215d43761ee8316a15f112447345ad8bea00340058009150e346c30490af14cd070e0e183168b1316242d650db913e0c8402d805f0d56194436b86d52196021286cc6d111c941ae368906a8e2f224c34486cd0e2e23a40c28090a1af41c453550d58cde22ca869c9191321434633785d08f83227c006800b001236b447487c1211241323e0c89f0642017402d800b00be01fc36b818d0d4e0f6c46087c1051d3cfe1f78f3ea19f204447650cd920219dc02b5089904a4222865c28908aa0f6a864c3f311ea11ca7c9c28f07b13d9e0f18f9287e30fc47b350c7922623926c5c3590856362a838c02d004e1ec483850c58f3a22326fbc3f3017e19dc3078f7e99772a3c006800b001237dc65d46bb8d763e72861c88b110e1ebc1d349f1817e17f44f88d7aa183226446250bf80b600b4014805f0bd240042e086aaa14f18bc85350bd874618c485dc9250f5a223a7a9c1e71ea536066c088b0a1731ebc83950b7851e42d640a82d50ed942ce1148772900b20144ab50b1952e1e3465750af873e401a856c02d00521a3c855c5c10bd542a601680270eea41c465e4f5b801200340058a2b0c463d6a853c3a3200d4296006800b001218bc3158a8713a229fc851c4c920594286006800b001228ac3108f5aa00f00a40139006a13f18bc8034df7801a002c00486771bee1704515509da0e629aa84dc2890109426642c88e4a12f245447250958da623a2849c35d212302fc80a4f6b885e3daa847c90916490f161e2828ca11b242c461508b8d9a23a2844c8270109421e10d844506a542161f78316a1071544042508185121f126fbc00d0016002433186771bee28aa83fca0310d2006a83ec865154d0c86004800d00160c8483dd061140541e643389cea0ef1124678507590261db2839c027005624ba838c5bd0a6941be0c9818d07ad41b640c881720d71b4c042506790d2280a830c869150d417e4328a02a0af065c08f505590324182695c9271a553de63b58e178ede20541144dd9801a002c00487950f5e273c6ec89be9be321b44e74a73874a222a497c2fb04d10c86006800b00122a1c6f88321141e24bc70b8a8314e6274c7bc89d10bfa02fc82b8a931246417444388890c5629fc264902d0ba60fcc4f98a29041e0e8482f831aa0931e548264f79801600240068a7313a637c470b8a83125e0c84507862f1ef20e8c53d83f32092221c825c7a120aa2a4a824c9231be13de67bc8df09c2f2184574c6211c2d29ce54382ff209524be004800b001a0c846f8805d00b60d5c4978a6f06020bfc5748a730846249c695862f13a20d9c7128a6a925f0d5c6f8892f14ce3de63178a54925f0024005800d1be20d741b78373144e28a453589270f5e333a190cdf1150e216c430800d0016002448d90671bee23044628a830f9e0f74190888911161dd42fa862f0c56274453f8877144e0bfc4e980bf1ef20dcc5358e5b152613244974f79a05a13247bc432190b637c448d9067118a4124190805d00b60c1c1c6841ca0930d5c0058009001a216c6f8891b20ce231419089d307ba2a1c82b8a9320d626fc46087cf14c62a5c82483a70c5e2642835c391209541a63158d22a0cf37c4543891b20ce41a444386f310b60034005800910ee21bc5138aa7067a23a2834d067110a2a1c6f8891b10e6264454b5067950e37c448d9062a0cb04a409281830375418e82e88889be32a1c6f890509a2f06846bd8d170dd9417e0f389be9c231eb44f04df1950e417c004800b001a37c4507890510b6384447388110012002c0069059a09a2a1a708ca870012002c0068df1141e41644718e11209a064c42f90630106167422e83470ee5418e42f800d010a0b6c3b687730f3613ea82ccdef10224162830c8170109384622490429be32a1c708805b00be22a435588610d5e385c312800d0012002c82e904d150e37c4828505f860e412a6f8c85b10c2217c02d800d001220443b584fb01021b542cb88ed1be2198282ec79520b30034004800b209b21cc4e74e11951e2a1c430800d001600246fb8a830bee4134507904320b228a4708900f152538460058009001a0bfc4e986770bee416c3ba87af137e079c3d68e1114fd416e1c68230a0b30c1c53b800b0012003417f89d3150619dc4808cff148627b44d885cf1ea2299c1c9905715263be42648a6b13c218c43d9888ca0af217c016802b0f421d4282ac00d001600243d787ad137e1cfc53f505390de2a1a826ca87209a41464378aa6a09f166432f504d90b6017402d89051182231482182ff060e10742248ccf1056239a825c87714e5412600580090826100c1885043a08629ca823c877003541160c381baa08721dc543504183d21cda81fc0d5066140f603180610ff940ee3d68534a07312bc2c884fea06f106420d80669953230c4608419083632a2106c8c311821d3c0b8820ca06b19947a850338bfa3632818c1410cbd40be3f0884aa05b17f405f89f10ba540ae25284fea05317f46bd502787aa0a9c1ed50259b9a)))) (q (q (ReplayFast.packedGroup 6 0x243e787d113fa20243938a9b19b71e646884a9b8e4e2024821805d001a0ebc3ca8de90eda089c0db884f1c7a145c2de90be915b0024006800b1be22a4c821808520c228a41c68389140626fc3c281e710fa28b4694831707ba4184006800b001202148218a29071a280c6f88a93071226fc3c2887d145a34944568a0f153641f43e787c121192a6e6f88a3b152522b6830800d001600240429043071a280c6f88a93071226fc3c2887d145a26246948d2503ce43dc54b8add1376110439b8009001a002c6f88a9315ba26ec1ee83210f9e22b43e88a9b13fa0f541e988090e4e04ac14487c30a6e191c4d2814721050c6e6f88a93010a4184821800d0016002418d8a29071a0e2450189bf0f0a21f45168d291aa10c6e05f8df11526418484481e719b602fc18d85d29977132466f8f528637418405f8df1152642240f38ce7138e25b42348085062603fc11783af001a002c00484c913c20c6c4d98c711af6198c86f862b11062a3c65d81a10cca283c08589a5112e231446083dd0f9e11e411c8736a1bf37c45499061211243dc54b8469010a0c4c07f822f075e0034004800b099227843cd802d004e14d42de8a8f1bee434c507508994d600340058009208602141c8907ea0e700b401486630bd535b6006800b0012198c34c8d6c928b251421f417f825e10bc0bf4fc18ef613c42648fc0a0bf016c0168027001a14d4296888109fe3b3404090dea0a716f481d4eb787be298a54dcdf115260034005800915ba1f444dd88a313f91f066f88a93001a002c004889b11262a6c3e88a0e87f70fec05d831e810b1f048308df11526410c190800d00160024042905f20a62a9c224834f069a41cc4df90fb1406441c5168d29122a422444f8eb714ee2b744e9508991ce23a40c89088a1f71eb487e50738f8202143d89072a0bf1f04006800b0012283c8788aa721f643e482f50fb810a43ec3d68a9ea1f71f0483e90f1a0860c84224893d21e206441a750f1a0860c84224893d1216224c1a688e705ba43ea042c00d00160024042907a9bb3188c8034085810a29fc3e0906120860c84006800b001243c46ec8a2b0e122a1c85c90dd220a44041a751058016002407b807f0f2a08aa86ed043064200241a68351088e03da6ecca8f1be22a4c0058009001a43cc4e984c9217226fc0f38dd9142e2864670820f0b9e198c3328677134a283c44b891d21ba2312878cdf11526002c004800d21e6274c53f9043214e249c4e88ffd1506132405f8cdf001a002400590f313a6410c4938ffd150637666f88a9309923762042c7c1010a08c454f509d8306126a042c7c1213a021483cd0f314dd021653f90611be22a4c3c1887d146633f45168d250f82079c39b8df11526079c53f878320860c84006800b00121f3c83c8a9b0fa2283c4908867152e43c41a7834d0412089c11e82e31d16126c0c18084a0f30024006800b1be22a4c53f878320f2003440487271bd21db4104823d21eb0b8c71e475b9be21d6c54944bd897a1ce2874d0e920851f06006800b0012006c006800b00121f0483349af81c226ba852c5b51095412e0d081049b971f4454d47c19be22a4c6e58a83001a002c00490f313a61f04547904b141e246c44588890c5e18ac4e88a7f017e13242e989ef18e23762825c7c1151e248c8308a7b1b962a0c3e08a8f0016002400690f313a60fcc6f88a93214a002c004800d21e6274c1f9904aa0c74294825d04b111d1f060058009001a43cc4e990431be22a4c6e58a8320c200a401386e320a62a9c8318a6720ba18c48828a8714fe047c26480f30f82283c33b8e3313da290c02b89bb121a415488747c19506002c004800d21e6274c53d890511121f0453b83df20951f06482904308a61f02831d053154e002c004800d21e6274c8218dcb150629ec830832101fe418c1a78df7141e24144498ead11d1418e821842908a63dc453b505d80b600a401390649b9729ec006800b001243cc4e991090e122a1c4e89063154e41744918a8f03421af448c8a0f1976372a82ec88920ba2a1a831c00d0012002c884870913a22a1c87989d314f6443487a8a0f120a418a87aca8f150e410c6f88a93001a002c00483f3197643d402b8d9d137627f4486880b221f114c6d650f58342291c524875f12863a643768429121a43d2886c621121e222a863d04308b6116444d808520d62084863510b922623a2884c00d0012002c83d4c839126320a883d0611be22a4c821832110fa219c3c28a971c9a29aa882d0430642016c08981bb030a0d3a6b6cd6d141d440e8218cc1123a42fa384d04300b600a40138f230c5204a4092900103061c2485f891d037544062249050a0c3418487fd053154d439e437801aa0c3002c004800d06ae418454f90f313a6439c53d836d14d643b482c50e786ae418454f8a8710e62a5c3ca90fca113002c84490e6a1fb244444450fb8b42021287cc91d111143de4398a86a1eb003400580090d621acc474889d134943ce1908eb6a1db410c013802b20271e74809509ba1da426a878d043089241f2877c6570b421f0a876c8210daa23b2875c8ed106623a2874c45908b6021286fc0910e3542c616d822a9e7b003400580090bea3cf401e89e10c5618945478a83034202fc0824f3d820e042405f81a121422a3a6f8cf3d154e0024005800d2162) (q (ReplayFast.packedGroup 6 0x29ec47f8a9f21e6274c4778901151e23d455383f3221a2a0c6f89063152519ae004800b001a283c014801d11de37c454990430cd62a9c47888f3153e2a3c7fe838d2172429c54190f3137e27444e980bf197627843adc62b217519ae3358a8f20861124004800b001a0fbc833801d11de410c190838d214e333c85c834d220a0d3a335d0430012002c0068a0f003a23bc47e8a9f199e1e5482c43ef801a002c004801a86370db439f411b803a23bc8218391010b1ebc4474029801a002c004801b001a002c0048085140600a4533801d0bf6346c5158f5b141e23fc18d8a28810b00a453385f5003a23bc821800d001600241c98709111e0fbc54140298bea0074477800d001600240148a9f150e221c3038e1080530024005800d02350076821800d0016002400e802914de02141c383851406274408dc6090035021683c8029803a17d4006800b001200a41ab8085153e1d6c53387091506046c33589e1151e401c53d836d21ad1d6e5438085153e410c006800b00120dbc2fe8603145228ac54785ad924e3ff2042c00d001600241b88375145216b45354029803a003400580090052021450185fb00350216014801d0cd60214547466b801a002c00485f700350216014801d0bea00340058009010a248c44783ef9c22046e006800b001217e400d408580520074821800d001600241c989d10bfa006a014cdf1152600742fa9043001a002c0048a2b2002198c0428a0f023600a44578a4307de2a7c52a8391137e42a481043ef8012002c006801d1456021450785f52002198c6f88a93005222bc5218a130cd60fbc535466b83ce1e1439b43ef823617d4006800b001241c41f78a7e80530074004800d001628ac08d85f51be22a4c01481e714d641c453f817714060fbe302801a82ef1ebc65940298012002c006801d14560214507802913fa17d4800817721fd0c6e08d9043001a002c00489291ffa280c3048a670716376208dc0850bea42fa042c5f52002003400580090d32346c543811b010a2a7a0bbc7c10cc622a40bb8a77047b3f6465541779016410c2298dad11da244c86d411b8bea003400580091a36440c54f40858bea410c547860314ce0e4c82e40298bea40046f88a932086003400580090fa2283c34c8a8f150e346c3018a9f14ce2464790401da08600340058009010a00745338393140600a483e402b91461c9c40f908080530024006800b1be22a4c8218085003a299c1c289d3071e26fc0f3838b14f60e4c50190610f0a21f45168d291b1226ec51f90f7152e0c8402e805b08a6227c4088e8711da241c507842707e640640818ee7031a00a46e588b08053227c82184532135007e40d88e6803b00340058009010a410c00e8a6f070e41ea00ec0ff21ee2a5c006800b00120c6c515801d00522724521802b14f62a6c1f78a0f003e0034005800921da42844df8a8f05ce2a8a015cdf1152607a4821808520c200340058009071a0e2450189bf0f0a21f45168a331a5233f47ab89bb00560fe4507402ba0861104190805b001242b42018a41029a06240c08355041208f41718d84805302148308df11526410c006800b0012347c0148a29071a0e2450189bf0f0a21f2014c9b11be22a4c00e81e920c2421200ec009001a002c18d8a2b01fe43dc54b9061115a2a6c5078029142625bc4ca89d720fe0024006800b1456428454781a11be22a4c006800b001243b44df81e7150e298452c801d21a6189479e8a7f197a03a401e8aa10eb613bc12082450176131c15e895880530024006800b063628ac07f88ad1536283c85689a5141600ac0bb87cf003e428448c8a87151e068435986ed0cc6341c839401f80560034005800900520f741ef801f137500ae4e48009001a002c18d8a2b01fe2a6c507904306422a1c015811b0cd60d542148e99151e4284833466b8012002c00680ff063628ac54d8a0f08d20c4c87b8a97010a410c02e821f044e0ebc0db87e310121e5448c884c82370024006800b063628ac87b8a9701fe2a6c50788950e4e42b402f80f70102155408d402b80120034005831b145603fc54d8a0f150e282c1ee802b20cd199e0c480f680570024006800b1456225454390ad134a0214850802a82ef282c004800d00160c6c51580ff115a2a6c50790ad134a02140bb83dd07be26ec44c801f21422a1c015ca8f0d66068437686632002220c462401f8012002c00680ff063628ac54d8a0f1132290c4e484690626021450183af003e2a3c0d0802a88ef06240a6402ba08643dc54b821f20c20c8402e8027001600ac3cc826305c60bc423b828f1ae9007e6b6801e82ef282c4e48009001a002c18d8a2b01fe22b454d8a0f215a26946f88a9321ee2a5c8308a6114b2007401490ed2142434c4df8a87151e18940f381a11d322a8c3598a7f197a0afc33386ed007a1aec39b866b142e252c4b9817712ad00a652189c900120034005831b145603fc54d8a0f08d20c4c82190f7152e02148308321005a00a4013802b14060ebc10f879904c60b8c23c8473032e06842148a8f06aa35b448f85eb10ba2164756876d1182337e4178718953711a418990f7152e021454d8cdf1486315266fc08521ee2a5c189846915360034005800920fe22a46f88a93001a002c00490ed137e408465e8625215242fa54dc8a91be22a4c821800d0016) (ReplayFast.packedGroup 6 0x812831c01502951a061fb86811165131633f84c50b9d3c0e1c9888c945f0d3c7818352812b11244744093812a024c4088a2ea0c31e3c444505f839a0f6a82ec0bf063d41662e48149114a196a527c1f50669293645187c2936f293c52689ed147e173c45784b9136d41566a490d0a0a70764120505187c622c21fac3f508e5413e2a9865698971e4c625504d8952218a821c333013e299a81cc4b109fd095e1aa8257069d40de0a483d8a0571f4439b466d8cda16aa808c66f115d037e318862501bd40268708474a00f12ac27350018292197a7fec6770c16359a7f3c4ab09c53f66255893c9f1304a4093809f01f93d8e06a85e699eb14cc815853498b311041c080611ec605840b38c5907a2124c45182cd19ea0cba7b1c38106613d6e17d884c9eaf1e1c0f38d5d1df13d4e1c888889e7b102418083d2803f226c00f4f05989a3f9a778c35121620d3a773c8a305161f2a759c333065e05b47594ee386020cbc76ec405080e019a76dc3030e4a0ccc197874f0ea205b42bf8eb3856a019a513c30d061e289a669c79d19a539f61cd839d008539461ed81631dcd38ee39287529c6317242e38a269c2316040b880669be30c0481f469f9bb2226434f848f0fda102c4614dd991322314460840d0fd9372e44a87eb083623126d1c5bd0c3e1c4a6c2c7991af708743b64d758fb6368a6b6cf1b1731355e22688e89a8f209c68dc44b11cd34364888cf895fb2bf4008800f0026289a683c92105f62152682ccef179a23e461e4cef91e223fc5e74ce7860a1c9c1818a7f05fe0c0476b84ad0ed61dcc3cc82288e7b16f4494871c804b0094011873c944b1db4512876a997b1e5c4048de90eda289627a82250075014e0298a250fbd32ee2e0904f1a952bc60558eac93a32bc40088013001e2742654c861069a0d440c780f6994314d481c8530993f23a4756835498d721dc43a8bfc801300246544c698012328262ec009206d2ba600490088ff300243fc49e78012279a106c00904192b960048d04954f00247c44a9f80123d8a54dc0091dc52a5e0048f049527002476e4a8f80123bc203dc00900f52a1e0048eb29507002476d40558012015203cc00900f100de004803680fb002403e4039801200e201dc009007529fe0048ae494f7002471d4a778012355a247c009091d29be0048e5094d7002473e4a67801238c2530c0091a8d296e0048d0c8fdb00243f64a59801233ba001c009000529560048a5a8d2700243494a418012327a4e9c00918d5019e0048066937f002463447eb80121faa4d2c17102ca0f5a49ec57f09c522e631380d88e2f189c09047098ae215521e2c2a70789172e0b1814a8b17439c4ff452d923e2302265c2a505190fbe42d83308643059c24c41e598ce230c44c846682fb05ac0dc411b82ca0532082c58b02f9017e393877280bb0cc419a839b040100b61f988b88053132c2618c5c804f16f43cb852e803b07940ef8c5e801b03ac082400b8c56221a004c3ef20a2046c00e88ef2086003400580091126009c0168a8f0052280c4819077145100a6013811b1126410c014801d11de0174876879b199e204447390e908b206dc53e402d804e00a400e88ef005a2a7c02dc62b1e31009e08d8893208600a400e88ef1be20c8402d800d00160024013802d153e428431585cd11163c84660871720be172c2d8886321d21cc447388e9104641aa016c11b1126410c00e88ef001a002c00489d3145224f422489be804f046c4499043003a23bc190800d0016002454780271406240c4d28a2907160e2449e84491d5a239c1aa88190455009e013811b1126410c014801d11de37c4190800d001600243d6880b20aa221c398845b0c4a218c64186d70b95009e08d90e51126410c014801d11de017402d802d004e003402f8b2511ce3b3487484530892164c36a841d0a5a231431286a680530fbc006800b0012413400e870914f6046c01489d3153e428454788fb154e017c0278a410b260bf2520c11b003a1c2453d802913a62a7c8508a8f11f62a9c449904311de01743ca90ed1022239c4298459036d1c26004800d00160fbc8218709071a419a384c009001a002c0148a2b023629047ad8709151e26945014a4180160024006907b003a23bc8218321001642e444490dd220a0d3c3ca90b0805329fc1f7800d00160024014906693a7007408d88ef11f2240c5538a8f1126342c8748c83137f41b447349a582360074006800b0012240c47b89a480530fbc00e88ef2086003400580090052299c8248f06934b28a48788aa68053002c004800d21ca274c6f88a93005202fc4d28cbb137d2696821801d0f8323bc335c3911a4d046e00e800d00160024507866b14f623fc4808a9f151e046c310862b1506269453f411b9be22a4c0058009001a0074507866b14f623fc54f904302360e1c4e98391137e079c1f9839313a2240454788f5154e23bc3e08a7f2022290c4d28a2b20022ba43318859116e1f444fe880b218e239a4d2c00d00160024821801d141e19ac53d88ff153e046c1c889bf070e274c1c989d1005237c454988ad817e32ea3e0c01d0012002c0068a0f0cd629ec4808a8f11fe2a7c016802720a5046e00e800900160034507866b14f6240454788ff153e43cc4e987c106de0db45338a6b0c5e046a3e0c00b0012003400e8a0f0cd6))) (q (ReplayFast.packedGroup 6 0xdc45ad8bbf042e470e220834c9be30d5c2e285c3003621846f88351069a32a422080d5177e470c1bd8b5a9be30d5c0e3821708da2d6c1bd8bbe86cb0d5c1b2836b177e2cf41fe8df0a3b3216447888f9180629645df51d7976221cc5d451d5879a46428e9c0c92111384660d8665181d024e0498e109cfb024c73e4eb381263aca771c0931dc51a7e049869e9bb3024c6ec4edb81263b6a004c093001131760498c5c95d3024c57447f981261fe24f3c09313cd0836049820c95cb024c5724aa781262a9a54dc09315352a5e0498a969527024c5494a8f81262a3a541c093150500460498010801f024c00740138126004a53dc09314f529de0498a76891f024c2474a6f812629ba535c09314d537ee0498dfa94c3024c5304a5b8126296a3f6c0930fd929660498a588007024c0014a5581262952349c0930d25326e0498c9a9483024c52040438126010a022c0930089322e0498c8a80cf024c03349bf812626fa08dc3d907a6062c08d51d18f2e204c8e7c4f70ee147364378c3ca397024c54f800f0026004401d8770a39320444fc876b09ee34d28e3c8950fc61f228e2c0930d221a3403351c390c2170c2e2833303da00da8e0c0d502d205ac81f88610bcd31a61c280d518d146fe4498897182546f61588204a3770dbc05a51b98126317446191b785660cd27d1c09300263e8a6ddc59d0b4236ea8dac8a10f85381e04986d50dae381a8d9c7d11acd46c647390cb06a946be42e91ad8afe16042f551ab812607ec81187510afe3aca76ec0931db931a6049903f066631a48d4c2b1234f05c421151a5856a0acc19b466d9f664384828415b8dd2056c33651a38cee37aa8d0c0930f3614bc295863100851fae04987eb0f89337e4168cde9f4b024c0098fa4a26f024c1a8876f226e1db28cfc16522a139fe0c98e7ea33b179c2f5861f09c5466e04986970d36019a8ccc68d0cbd465e3e587c305b20a328cac0f90329464e3e187c90e5e464616b828c9b97024c6e588c09a0b341461c518f812613747ca874d0ea239a42c082b300cd02161d0892501093efe42f885d03223efa8c6c597095a15522a7c0190a9e0a3a8c5c79d0ed9462603f808309f6461e00b80f6a30b209c4765151831245428c1c7910ed9460617b8266a2631ec4898517f88b6116457c517d8da231f28bdc093109a212c17c85bb091e000c464517990a621342d287cf05821ba27d7c58f1f5d45de4388b86a2d745ac5c35175854606da8b9c21b1a2945c64378b76a2df0864132516d844e1db28b5c86d16fd45a64a5899d04e9459e4398b7ea2cb21dc5b651638aa245862a984faa2bf17e46b3515d8ae6155a8adc5f70d661ba28accbaf03ce2d4a8abc18f08b94556330865702ca052a8a9c0610d5d4546053814aa29f0d8c2158faca29b024c0078ae89ceb39d45f4866f180d345e3078d16a297086c1a6504b817e0dbc825514982da109a8a3c39107b6073411551458322432a8a1c459227d450641088e4a27f208c473513d81260044009800f141d44ee27f91398a6214cc2bb84e6a26f063c645513583ce3d52899c04104d144c60208266a1970b7454fc093153d41063e8880b17fd3b4e1bd8ed29277186c49d47d58faa4102354c09302c2019a352c6a500c61aa200ec023003900a601180289da7186c7694fc18bfa3f0280ec3072039370e47d8dc29f5723ec7d54fb392023eca7d6c9011f593d2e54a8f4a92770df449d4eb786da3ada35dc5ff0d753cfe1b68f3e9ff71fc47fd4fcb91f63f2a277c5ff09dd141e2ff85069db3168476c40558c9e0152039c5c300e532f63938cbc9b0b20546c250879146432a082c08d0209406647a8b289dbf1cac76f4e1f913e387a79ec8991e793b9e3978ee69d132284744405f9036017a7ecc389210d3e0e18390189e571c8c795474385aa3e0a1e2c7431fb1074e0e983c489970724265512f8a62164429a512d812600440078013139d44ae0498011001e004c5144a5794ae449a894c4f71da9199e0538666a24f024c0078013002229fa892cb67043e30b2891c393071e2d6c4348b66a24303240584d35812634d254fc011153d447e61e911d90de300a88dc97513e544661c98ab0a183100c86051178cee3d5288ac38108920d32889c6771c6526be4b78995021226bc120511187e644361ac8316a21308a43b751078f4a408a882c30d10c5440e3eb8958a20300f41bc8244a1ff12cc2aa50f7860e114c1a650f3802a0362878c2ff14ce410c00a8ef0a1db1e844cf50e9960a218a873c7a11c6943967c285cea1bf0fa46c050dd817e0d7418c50db921a392a86bc7a92175431e06a8399066542fe1f488b0a17718a485cc3a5111942c644f8862a15b1e343b650a9839e08a2853c973021542864928890a137244478e4d27874a349a846c1c90401422631385e6a10b0a2c3e2508387e64084840ca43116141fe10b834ca0fb0e6431380d51d050ba623a8479057e0ba26dac47508f2253415f89a905d13696405889b122a34ce22188e68127024c6994d559126242c6aa4b2d913a2392049cdb5165a36944868092a0f7112468a50798f32099a4fcc81113f141de00b80d8a0e718a47dc429b85360a7c23c4f9d8d823e72838c96d021537de1b78df6a02f0bfc80b506d8fa2367439b83dd03b20cba835c1c70401419e1348267038e) (q (ReplayFast.packedGroup 6 0x49408f870f0c65053e1c282ff01e20d441a7845b1a6a209410f83b3018e0054058814f23f247ec27b8046829f116c47086d51baa053c030816304020cda8fdc0c701e20bfc05883b3070a0d441a7845b1a6a209410f801523f2011c8fd88570ed61e4456651fb85fe375456651f9824a047c0af81bb029e1c3c59650f790ca21a4602474790ce21944348c05070a0bfc229889f21ee0d3c07980f117fa089c7268225153e00dc27c88250e5247d46d6808f0daa16643a38405080e05341ed8eb1051d1d1e44f83851f06040c0a6806101a20a3c19b87c30e8e08028fbcc3116d62e1c58d8c28a3eb114c44f88eca3e70bc442751f1860a0c0c4ff4807912a1f243e181d5051920164038804a3df113447351ed9c3e239c40b914c917f22fc19880d10fd947ae10f8350a3d3211c41f82b6a3b310442078066a12b17046a586570282152c033504188e634bc18b501f87260e440214efb8f6618941c8888c9dc31c7480f87129b1329842ed8d889ce318943d68e349a7b240469e4d89918623043508c5c9abb1db41ab8d891aba43dc1a6889b08922efc7388795180139c61ab837106f62ddc5ad81ed03ae0cbc720c2a7052136261ab8d5d1b121db41a6844911ca39044868c009c832efc1bd879916b5362642f830b0612449c3b984f90035357622c8227230a216c1a64d218f3643e254dc1ef0ea11dfe4918d308efb28fc52e4777918a23042edc7f518b90dae3b6859f0edd0d7e1af877c86cb1e345fd435f8b8a170c00d85db18061dfc1b583651486347c42e87771a422a6c3bf89150b8a170c00d886110b20d5c1af8b91089202541a6834f11ce08840c88e4086d723f46908bf886bf0d5c2e285c3003621841af836b06d22ddc59e8b5b01aa31221b2c77f0bb6300c2e08bf706ca2ea42e285c30036216442e8d2117f219a452e8e6300ae0f745bb8d5d0892390a6aec7cf122a23a447385a1103241040088bfb030e07d424c88370e9d348648a88591aba206440b8011089a42523bfc77f12262efc69085db180623fc1b28ba907c617142e1801b0b822fdc42e8bf914ba1ddc5218d1f153721f44338e4318822ff411289f88eff176c60183650b8a170c00d85c110b221746c48a9b17ee2efc47f8ba907c62fe452e8a3d1302331c334877f11d2239416f88250022116c721477f977e2ea45fb877f0db6020c412859d11ce1dcc112845c8eff1ac43ab8b0f15962a140c8819311ce118477d8b911ac210ac1dc477790ba1dd43bb877f127e2ff2690c5c50b86006c1b8837b16ee2d6c0f68d209b1317142e18d890035390640b80109b13216472088e911ca0b7c40b8d890021390636886d30022206447384591c85362622d8e40850f0a1c0084d5d90b2426447381930da2112c0084d2190c239c22edc8591a421fd43f686a30bb62ddc62e88c5120e1df22edc5db17f634843f187f70f9e216452c8bbf06ca17142e1801b10ba35743bb877f0f062ff45e989f90ef935765d491d91dc207646ae8d889dc3218442e81d705223b8416b877d23cf216463b4d218b8a170c00d886110ba348453d8865180a319c15382b103ae47664338e43044a2ff2738c35706fa0ccc06a8b3c8bb717142e1801b0bb607cc53d87ef1a43318c3be45db9a421fbc42c885d118e176c3a94d219ce205c46904ea3904e239a690c7ef1a4139c642e87f90ea6176c690cf5f18c611de5fe886d18090d961b291d9180a23bc2e285c30036216423b8e71180511de4778e1f11fa23fc5fc8bbf088636b447488170da600421b2c77d1a422fec1b28a2d131217142e1801b0b822fdc430885908ee47a48f3806723d60f4c1ea82850256059409c8c9f0022300c40b88ed0d621b447518644a3d347a48f5c4531c8547a61ee8d2117f611dc1b28a2d147e17142e1801b0b822fdc430885910ba47a4206817102c605a460183db116222cc0e487cf0cd21d4c3a78bf90bb2244c6d688350e3947a600d8a7700ce07cc7af8a9b90ce2ff223bc5c50b86006c2e0886110b2217403180651536071c0e4886b1722114c1aa847707b5479e030827f07a60f6422b814ca3cb10041ff8066a3c71e4452b51e1881a102c03351df89ba2f4a8eec53912b134863be88591a42300c8edc9071ce3327c5308df1881629ea690cd2106ca28b451f85c50b86006c2e0886110b237c440b88192082004445884571ce137c65fb886110b221746f88bff0f8a1f9464c87cf0aaa1664731909921b3244c5fc4df19b3a1f441ee8e6307b20f4c5fc818b08aa244c86c80109a430d945168a1f147e17142e1801b0b822fdc42c826b050a0a2c5ff8865180a348460187d11cc61eec5fc87ff122636b447284570da20042690c865180a17142e1801b04fe29ec64fc9071bb11a7e48f869e86cb0d9472143cf9b3a1f441e7477f8eee2ff43ba85c50b86006c42e81c704322d6c3c2878917f634845e9436586ca1ddc5fe8c9f0efb219460247778eea17142e1801b10ba1df43bf877717a62d6c5fd81ef1a41327e3ba85c50b86006c42e8225127d0d961b288790b8a170c00d85c110c2216443e886510ce390c6028bfd08a611841128df11ca245340798c9e9ca3216442e882511da16743b94df188a60a148c28e511f05327e2298c7f1226327a1b2cdf117220d7c1b28b769be30d5c2e285c3003621846f88b7706ea) (ReplayFast.packedGroup 6 0x2fe43b88bf7127628d4331866518062b345f288c10f3e24f42f5451d829e21a459e8519177e06c407b80ab014e027c00b886717fa1c3c17f89df068a28cc6018a3517f21b4437e851d1226239a28ec8ff06fa21a44338bfd10ae227c3b9876d175213ec28e851319fe17a44c146fd8d9a2fdc36886630cde2f942f3861f0dfa13ec3a388e6946b1ac449d86630cd219dc5fb8be5113a1b5432f85eb18de37fa519c89318ed277e35880ab05fe1c44726914d0da21b545fc8bf7127619a43328c0317ca224c6ea8ad08a3306c40a780f7013e21a44338bfd0e1e2cf417f8879089235fc1c08a6916b61c44601837f229a1b4436a8c7f17f22fdc385866910fa28b451f88b307ba0cc20d8c14f01ee027c00a886910ce2ff4387851903622efc484c449038914663878775108a2f4c4ef851909ee4532422c77505fe1e0c3c48bfb16b61c7c1c191aa8363053c07b8017036221142cb8a3509f52116434886717fa1c3c29f814f167a0df407b809f002a0bfc28c8bd318c228cc67e88450ee608241a2821f16b600f48298332908b0bfc42b871f11da0d0c1a58acd0f321dc228cc70f05fe146442b871f11da0d0c1a58acd0f3e1dc228cc70f12120bfc42241b190d2219c5fe870f03622f4c28c8a350b4624248a64a3590d2219c5fe84f7229a089c22c918510ae27e24c1cbe5148618546c9451990d206c45e9886717fa1c3c4c184f70a3245344efc22708b2461442b876c930721a40d88bd310ce2ff4387814f01ee027c00a82ff1212260c422c77323c60d1410f8acc836321a44338bfd0e1e053c07b80170a0206c40ed89830ee61dac1a5884511d5260e42b88e511da0d2c42287709213089c22c91850e8f215c3b941db8b2213ea0d8c14f10d22cf44338bfd0e1e14fc1be8c61146a25cc43c8fff01ee027c07082ff03621d1c19941b190d2219c5fe814f01ee02ac17f8c6f17fe2cf4387853f06fa318451a8973145a28fc692850108d2027c00b81d912121c44198914d07ba0ac40ed85a317ca06c46538c0317f6224c6ea490990f23ffc1be80e10e8f0e0c1a18b5b11d600f408481a121b1076e434886717fa053c07b80ab05fe31bc5ff8b3d0e1e14fc1be8c61145a28fc692850108d2027c00b887907ba0ac41938711229a168c0d88c03164a22f4484863b0bcd06c683688b117f61f3c0fd878d034706dc71e414f85fe21a41c2874721ee053c8fc81b101e61c3c3888ae9034601f4112872b0eda0d343b98775089213dc2c8859d0b2e2efc5e98d5d03b609b45fd853f13062f941af903f18de0ccc43182b103da224c46b81b7084640f442849858c46466c2f349838c2221f45168d25194e0764199453f91de23fc259cb25180509b60fa833283b721a45d480b301a20354088810d02962f9430881db0e362c7c38a88ef1806198c6bb41db90d22f945fc8d7112062fdc43e889d0cba28b43318c6c834706c4079814f05fe0e1487b91f90e222ba438788690e8e2ea407f849f0e5213e4259808f0ee602cc06880d502221dd4104834b043e2d6c0d18bbf06f6076c36886d51ae22fda0edc86916b60dec27c808f0eea23b444e8bf723fa35c20d1c4690346071648a88ea834721a45f2858515962c3c54288790d621b4436a8bf90c1a2fdc38586650ba227a466a8ce1130228243228fc30c861ba4376812f026215740d18983130a277c496894d0a7e09b40ed81c48e23089c22c834c896747e439490f7036203cc3878773043e12ca387c825104e4532259d1f90e5200640d880f3029e43dc3a3838505fe023c3b9834b044e2ba4259870f11da21641998331159a47643a48d128e1f0bfc1c2874721ee47e40d880f3011e1ca43b9834b044e053c57484b3003216643878f2b15991c3e36a86d10b32164c17f8a6900321a941998331159a402c8ec470b91de23f478088e689671dd44348b5b0e5200645df870b06f62f942598729003221a447688eb112622744778331159a300c5fb83dd23c619bc4598bd3148618446c944b390d22f941bd8ba910f21b4436a8bf90c1a2fdc481866510fa28b466a8a3f0b9e33fc25c8c0323ce3b420d8d1f9029e43dc3a3838505fe21a443c83b306a20d3c8f58227044a116c01c8d350e5213e4412876b09661c2c0d886d10a82478c566470b86be40fc4318333159a0ac44498749084605c42f541b190f206c476a8541808e18cc09241b190f23b543878047164a047c0d8833306620ac421144b3a1ee0ecc43491f9070a0bfc1a8814f044a00e41a7845b1a6a13e45df91eb16b60dec39488250ed61dd405980d50a8212cc2e38bf71ae21b4484c85a30e2216c43858047024d35c64348be510f22fe430689030cca35c443e4541a1ee47e41c282ff06a2053c1128039069e1ca42a088e110c5150606a90f723f20e1417f8351029e089401c834f08b634d427c80d10e5220948fd81191daa21e431991ff0b1e15342a08d0912261ab438c51fba1ee47e417f838523d60d441a7845b029e089401c8d3509f20ecc06a91fb01a2209409381bb23fb47f48ffc5b50b4547f62c7854d0a82342448986ad0e2547ee394882509f23b5402351f990ce21a45fe414f90ce21a45fe838505fe03c41a8834f21ee116c69a8459018e00543a3886910f2087c412814f10ba0d7c56691e3008e1c3c092811f21321bfc319470f808e))))) (q (q (q (ReplayFast.packedGroup 6 0x12ce22c845b002503662f48e6901b1097e87b821f1aee097a1b8c5eb0222178a161c79f09ea315a12fc869058643dc4ae8be50966087c1178d1520f62efc1b8861110ae1c9c394871f17fe006c5fd8d130e1e11646ae825f16022f4c3c1887d0c3a2cf41c780f123d52c063cf8ce890f71b44847425f92ba43dc1618869043e41ec5df822f09662f9430888570e4e2ffc68a872900361c7c5fd870f08a62ea41ef842906e20d7c5168a371a52261c4a1831706320eec23981d9016604ac17180b1068603c4130825f0f3e0112387d0f71a2621a41aa80f1013e1c3c59e88ed11ce1ac46bc837110d22c3c54283f31b3a1f445218a471492360450989b11a3e1d7c4a180bb062e07a4580887b12262fe40d085631b692c06434835f10fa1cd42fa8b008c23184487b4d15a1ee1cac308495d829e21a45bb42c3829e21a41618b768c23087c63d42c3a1ee21a4308835706e20ddc8fc821f177e2cf422482c31a2a35c442f870f12b9184643388690c222ff26c9c2ef04bd184687b881121ee087c308879f19d221a411787710eda13d442b885f0e56006c6898d5d08b21c4468a88e722462efc59e90d91bee35e64838c029a27116c07a835499d320948e74611a1ee21a430884b391de33a422c844908b62efc30d8d5d11fe209436884b299d323bc10f881118f6215c4734611843e43dc6c9861108b60d5407a8ce88c2321a45e98d93043e08bc87b861106aa0d34387912301ee005c3cc8c7b0ee2215c27d859d11d918464348d13177e184410f90f708a62ea41ef8c7b0e4e1c7c5ff8bfb0f06132443e8a2d1a4a335451f8d790b9e36743e7866318c6300a6c9c21f21ee35de42f8c7a9ae3116c6aac0f306a5354e2a991b49a27087c87b8449058635fc0548ce993be31ee408895c8c9302fc5d19015179912ee25d864888eb0fcc23a4c61871e011c09045b198f621f21bec37d0b61312e865876e95d31c7c6254a0588820f5249dc21f07121e64422d1371afd1a0e1688850829f2194434814f180916c60c985a105be104e007801313fd0df62d0819305be004205ec19d01790aee2238d3505fe0e04222914d06a1094e409881522990566429884b055e06da0a7c15908b6219c4348bfd029e300c4498239902231da0a7c15908b621a44338bfd029e2efc1638191038b20440e2414f90d2056422d814f167a21e447f82bb04721ac40c686d30dae31fc5fc8bf7034219a43768a09147e33fc4598ba907ba094a15dc86910ce20445fe423991fe053c4348b3d06fa056422d886717fa06c45ad8acb161e05d443588eb11da47d442b889d17522fdc1f182bb085a104c3ba887b108a2f4c4898a2517f2025c0d08a5d0cd2290c5238a4912de1d7c4a186ed08f21ad411c8f4c882721a45d48b3d06fa23fc1f18879122631fc5fc887d19d2297215dcba90b1243620d8c2ff070639320acc14f05fe219c43481b10766104c214845308b224ec59e8a8517fa2c3c5658bbf17523574672837d0b0a2094368804316b614fc8478c0307c6056415d8473138e28fc4c38cff20a20a641dd856b02aa24d450285b109ee2f4c4228c608b6320942d887750f0a2ba43b545b18da22094371887d18c217d430a8bd317ca1a0c2d88ea91d560d7c31e85a318de156a15dc82506fa0b8c48985b510a61dd43cb8c6117a505661f18a2d146e28fc4c3894319fe414414c83b908e611d40ac856b057606644ac493b90ce21a45fe841308b2114c21481b10766053c43488790c362cf45df8c7f17f20df46728b5b1a2620446a986b111c235546018d8917ca357436a8bf70cca24ea6aec013001e004400d4d5586fa2ea47d6858913922fdc68f86d510fa1dd48e54d5397522c944728c03113a16245fb4d1386fa21a45d4842911b2236c46b804f18060f8c7d685891392271c5fb8d1f147e261c43e8cff07761dd433186770256472c65d8be498db240c895461b977e240c5fc44138362053c17f886710d20d5430d8c6d0826089c54f88250e162fe2636c8ef17fa2c7e1138a9f104a39e230dc2ff03620d5430d91f9044e2a7c41286d114d3244c475461b85fe06c41a7838306aa0ecc0a7886710d2186c5fe86b1044e2a7c41286d50b3a2cf45df8b5b17f22fdc53488e7120e2fe45df8c030cd224ee49d8ed3146a2ba638f8bfa94d3215c449876b18061dd4334893a8c370bfc0d8834f07060d5c1aa83b3029e21a443c861b044e2a7c41291f511da215c449889d17522fdc5ad8a35180631fc43e8d1f17f2290c52e83e3177d28d63ba878914ae2f4a30dc86710d621a45a28bc716c6305c6418c2f146a2274605889f0cd2186c0d08b1d15b62ec41f1858914ba10bc2168a43148e29244b78d1f0ebe250c43e86ed08f21ad411c895b0212042c4b380ed813203b251ac8ed1467205c8654413982e23f44818c2f178e0e04209477d882206e2209c4131aaa242c0be84968b130f8c7d6877d138d143628485890a19277e3958729006d260e53380db00c208023a3ca3f1cc51bf64ba8a488a330dfc01e8d5310f906c6433886917fa1c3c0d88775108a2f4c28c8bfb0e3e14763b6822714ad14664228bd305fe1e145ad8383043e4744388914c836306c4358814f01ee02ac053809f002e0054434886717fa1c3c59e82ff0a322efc28e845906860d2c46d88e1229a3754368859d0daa) (q (ReplayFast.packedGroup 6 0x482e0b0814a9d13231c9048ff9242a1d247444c4198822f7c60085ff18353a262e080810106119c3928e890f4247f28fcd1f91876482c61e4e898612020c04080151d12089443181d71b760a44030814b0cb2165c2cd8db8a42b020446380832412119c7fc85c10032005427180630ae2052c65d86591b7611da904cff90b82231c0418081002a227436a86571976150c2cd814b02c24824909c5270bcd48463cb920ea41322742e0801909c61c94431830911ca245422e4ff980323fe49048543240d483e0a791fb180148368ec8381065d48269048ff90f1a11da905c8fd183d48267fc88c70102006400a904f0296018c903c7a309c147ee0a791e790e630b284cd09917d53fe600c8ff8a09f227436a865c9ff31394210879708ee320644e8ff8918f2294186904f0b8232044528019118e1eb43ca84e30ae23fe423b50f790da308223bd0f708ed231e90091e3118e1e6471f48c7914a413c65d83c3240e480436585930b4247ec46380830032479c0329204a3f348248fc8c38a41323c447b8c1ca40f413c45292010b82006432b8543240b47fc2714d05945a3412900c4532081413e00c904f0f5a1e84272504fa402413c901c78d23f9413e3d186d5102e413a900c019114a10847fc84e523ff1e5c8fe4ff98daa205c7fc51fd9c7e478a8fdc4411c9547e64798c1aa3cf06dc4958850a3c7053c61d51df90ea2e7a8e7cc3d18061af460e50d9a1b22fea8b7cc170d7a2ff2895c72b10c538fe4368e3ea247301460f911317e943de4398e3ea1eb300435e8c1aa1b31af460a50998cee3052847d08f21322cec3018be8a13317dc2fe8b40a11f2fe45f2860f167941ee6359079972221cc5cc504f8e921c9418688a5003213842b885770cba168c1e684fd0ec6075a820c14f20172e7443b8c009ff3195c2e084e709ca15dc28985a29e9b148479fc57709c13cae033854b15053c7e0c7818907b53c060c480a701f92846617866f18151f2642b879514211f1e3e488570f8d3b4e031806508492a4e4518a929da3079c1b682409d531e8c4994e799142171c8274c738b9231ca6dac1fb072a0cda209c011082535e64948ff89aef15dc2be871c9ae3111424d4d1f85f641e22edc5db118933be20c87f711852a9e2e08cbb1bfe197a51bc68f0b822a9c46087e90ff2058c0b68cbb0cbe37fc2f54a3590a2212c16682a30f4a06da516ccef179623d461d49c3899a14bc2b784b690fb07b48b7453f903614fa3c2c86306060c1401d460190be0cca2d8c71f0ed61dcc3c982288b0f07dc19b443d80e2270c21e443f938610fa29fc89b11d911ce38f87930ed90d960968f1e829f053c721435f85b608a212fc893120e36220adc4c91bcd053e434814f21ee097c8fc8b77150a2c3c5ad837506ca14fc40884730d6242bc5df8a370b62239c483891318062fe41f9860117f61e343b6876b044e16746ae86d717ee19a45948a43147a291c4d88d1f13021d7c79f83190c860d7c43e86e90f1215742c3815a86bf21e42fa8c410c1a0d7c8c7460190d2053c5bb90f706ca47e440890af177e097c5ad853f08e628dc2d888e7120e300c1f9891306ea21e43c281e71582420c4d98d2913621f446388a2d14862ffc39c887d116612e42fa8c410c0218343318cbd06be03242f245b190220dd4229845908b62ea46ae859d0da228d43b58ed50f1a31042d88bfa946f21a40a78b7704be2d6c8fc871f17f6079c3c2872717fe11cc87b881106ca14fc1ba8a3721061cdc6018a19120e083c4738ef908a62ea251bc7cf0fa2300c4838c6711ce0f74214845908b641046ae82e30b262142239d0f723f2204443483650a7e097c5ad814f16ee2394027891518062efc23987270e3e2ffc5fd87850fa2420a239c86921ee47e4408836511da116422d8d5d11ca244c5fc8915177e47d45d4804f180614fc12f8b5b029e2ddc1ba8a3508e62fec0f390830fa208f43e78bff0cd23a245fb447390d2097c5ad91f921ee20441b288ed08b2116c6ae8a35029e2ddc8fa8ba9009e300c1f488e5122a2efc21489130a7e0dd43c691e30ed6310427c887d145a28dc51f894318aa11cc3e790f4963f1c7c8f148d581e20eba385c71f0f22463a30dc18d060e0f6c73f82a7051d14fe40888ef11ce239422c844908b6186c3688d5c86cb47e487b886910ae216c4498c030a7e238446a88dd06ca1c2c47f8bf9177e1b443698d5d163e1c443b9835513f20e2c8c4436590d2053c5bb90f7113e2ea44498c0307d2226c5ff825f16b60dd48fc836521ee14fc46e885723f21db43b58227044a167489386d31ae114fe87b91f9102214fc434814f16ee43dc44f8ba91126300c1f4889b17fe097c5ad837523f223ac477836511de215c8fc90f70eda08944898d7190d2053c5bb90f7113e2ea44498c0307d222745fb885704be2d6c1ba8bf90cd2297411e8a4303ce27b468f8bfb1e8e12e46b8887d0b9e1e248ef8be49ae3216442b88790bea31048c7860c8a7f21a40a78b7721ee227c5d488931806226c5ff885704be2d6c1ba91f908b2112422d88df11ae2efc6ae853f1ae21dac2c881589ae30fa41b2cd71148626c456e83649ae336741b245b18b623be268ac03906a9344e1f490bf18ef25fc1dd495d861201e23c1c12b02051c3e449881918ed097e433886904be2ff2308c21b06a9) (ReplayFast.packedGroup 6 0x482c909425b918e0cf45768ff90b82228404182df05ae0b4491083cb189a3c1442f854b00f6149c29191d30bce482c06780cd1a96019c90a86df04b61ecc10182b708be3b8448d8a0688bf249c23f425b8b82179c29682d105be096c90c845e84b7027c06782d105ae0b6c2228351140e096c1d74aed9142108432e83cb15da413c32b8ed90b42401c800c06523252bb621088a115da004c32f84e710ba38c6032919687970b7c77a9192867b0f2c3d08e3106793a264528c73249e195a718d2012459310e0078599161b22942e4900094530c14586433d87961e841e5878d0679119e2b884a709c10cf68fe833d0796231c225844924b61d045148466946f15c425392069453413c61f8e3088cf227492d84670daa310a507c3bb1769281e06780cd083e0adc033433d87961e8419e922c9377032c058433da4b60f2c3a088c70852227474484d70b822a9c095920b24ba236c36a86cd146e218c056814b00f628a45078035006e26ec503815f08ba0f8c4808dd1067a0eec8bf811f130e27444e38e98a4bb22742334e8987961e8474483cb0e82238c92d86d51a6a49043b9920ea4b702046ff865ca4b30f7c1dd525382420d0c094522f90da2f1a744c8c7113a3a2491785c70b9248a403c845ca45f196c32b818b1bfe3f6e041845c9d1322741e587490e82231c22d846710c2171c2e48039006a00dc92783510cb2482c0a5806302c6057c2708fdb066a149c3d58121075d119e431865b0cae02b492743cba45e0f2c22084431c950f2e23385c1245e22944638aa70292493c32b83cb1ff2494c744846500f612ac92bc5c110c53a2645284551d11494e452844f08a6494c365841324ab21bc6ae52538b82494643184ab150d493e6ff84a700f9493604186dea4970bfc1995159a2b22dba924cc03248f21cc617524587022b32920c513247d48be91792372481490e7ab8b6aa48348bc9164ff981023fe291fc4a509f548e63cc91fca45f119c2e0889d154e062c90592390daa238c46d86cd247a1a0c009800f0296018c917523d8a4615dc17e523988ce2274553818b2416170432b8571094e48be90984e2a43b080c15b49fd8c162fe2233c8c708ce27f4917921d246d48be90e922ca457003c912c14f1f45487645284210cba114c744d23b18872bf461fc8771ab927f623388a508423a2446382df05b6115422792290cbe052403d84ab0ee6485a242c485173a0d645e54485987e310a233c4210cba486c4639225247227f490e846708c61214576904f0cae1684490922f08fa232290ec4210cba48ec576865911b623024fec4210cba1dd44fe846708c61214915921c890b486c210865f0cb221842e385c909ca00dc54380390a4e12141a849fd884248ec25c8aed13f948ee36a8657209f171c2e4807c93fb413c32c8013001e44f43668a2b00362c5c4fe89c50bee19dc6b18ec095db004c0078aed09cd48e644e9231246f1e5423b511da23a23cc91acc17246721cc5fc5231913a48b223fc47f0e3948be4908850a45b053c9178c3aa44b108491288c72452197c9168656890b121c242520b8142482a917c86f180148b603f921d05a20b7c90d885111b648ae3cb87ad23f948a62e385c900f51216242871c9d8730f45e78ec71d86313c8285225a44a0b7c44e82d100fe020c90d84210f5a214490e89230dbe1962912c8571d120b6c16f8773113a47f2761cec31879487627284e9002e2bb290dc5230aee13a2904c06300ca108a744c513094a1392463ce89118e48247fc801108aa22942e0830d089e44ac90b4a6398522e1c5d08b6b18622f3c763835b07e6298a90bcecb1d753a2646392091ff2004416b82df1a6a170474487250e92137426f8e4f1d7e37fc32b87a11a6a004416b872503ae0b7c00c84fb1dbe0c2490b92252435485e16882df11b61b3417e88509ff3064c0c58d4b0cb222846ff4e899d121cbc45092209d133a243d69229242e47f275fc8571ff13a2691488c71bfe485c16882df00fe482400c80150972138c031857702962a9c42b8e89243a47f416882df0eea48ac0ec88970eea2144492922d1d7e43da916c86d185d3afe39c8c71148a21b45d88c2b1d7e2f1a915c1d9112e38b46148c37187a40ac3e88c71148a41445e784451d7548a616f92290a263b7a914c8c705be006427d8edea44f478c912c14f10e22e7290bc89d242e1cbc9105217918e227416882df00fe48242e08019002a37fc55386570296236c03184e30a462142904c8c70032482490b87250e9248940088147032619646ff854b240d489618682db24470a140eb521f88aa115c0085217a412231c00c842109ca144c90b87970f5a064c008845523f9485e32c814700220b7c22a921ea413231c90487a3242d488616f82d70f89486e61888671875485e46392090a46144c00c84e70842197403192172435487e76f8476a43b23bc428521b80220b7c3d680111dbe47f290cc92910a1485e00a814b0cb2004490ac2d105be236c42852098032139427087250e92018c2b88e899d1219760c9818b0cb3196442c865c9d13004469a8e8905ae3fe642d81d69d1300540088d3502960b5c32f886103ad36ee22d84590021231e4638ff924123a2429385130102020c23385c1002a36ec65d920b0bcd36ee2e08081002a179c905847710ae36e46dd859b0cb1))) (q (ReplayFast.packedGroup 6 0x37fc040920a9e6b096c1e192951e6a4a6294ecc2116c62f1c77c8b7ea537313c39a52998b8222743d683cd121a43ac7f480632332239c36b86d510322eca94bc2ff070e492c43181cb15994a561e18f3525271eb427252918bee37d279ac7a1078527f679a8bd313fa2f92947d27118054a3619a832f073a036a6ebc8610cbe3ef46eb508b913a243c845528b91663c145dc8b6f20322e8a93cc8b31e0a2eb45b78e2717453ffe782927916dd1826079914c821f0d3408783548c0b18147ff860917a54a263118f6286a72a7c8a68352a50f029c01b4f819f022ee2942cbb7175a19dc5d3528383224a0a87ad0f518754a0e0c48658a5031c0c24c50ef91421544877527f914215443658656a4fb227432d865f0daa37fa2fdc5fb18022fc42fe8b488bf717ec5f28609167549ee1de83bb058a09da93cc3f317453a060b18e8087870f0c93bc78d241d49d647e913ca4e72fb44398be4864305b41904f179e2e2c52938cbf90cee2f92937d1271dbe29fa936c09f006d49ae1ca8332a4d31f0c16c87caa4cf1c5c092839f03754996411827d1c9d2576185895ca4c723b492f8656a4c307dc197525f8b3637fa1e5c89d07962a9c2f386d7241549565d18433171148e60d6873c8787495491c83c2a3ff1cbc1438e4e878749541e191ff24bd497609d814524ba019a46ac355069a235401b523d8cae48f432f525f9fd21ed44048727236949767b68078a4b7482c19a525584b60f0c450920f0f2e1c9c00f8fe91d6149464308355069a0e14578523d831a482a302cb3d0c0a2ce2902c22706a9480e5da8c2518662f7c5b38c3917962e0c3e88f56a3d33fa4271857d0cad0f0e1e1922ca00f2edc2188bcc87870f0c2e0921109c938c60f38b84989b0bcc4284bb3801e052a424c01504010ffe44e90ea8797195c1e580811bfd0f0e12d920f113a1e5c4088fe909c6139447388ed00c601948cc88470dae1b540a58015001e0a4c17083bf844e41021bece91116637ac5d9425ba4061e841be88a5240638c42e384ab04b6401c6f291c50bc2313422f84a5094e00643d791e9240a11941ff83bf1092080c1cb8330877f096c80391c506fa22949018e310b8e12ac6f28c4d08be129c25291e90d0a481423282f90032005c1df9251078548163d782d110c621241df51e9914a11549029245191216540095007a406096c2be87ad09d138c6901825b0afa0f32424c30124790f363d08e308787171c4528661079a0f0c15b884923d13e4e22783071f25313625584a70b8e22943e59221189a0f343308193200d491622a86d50025480e1be9203114a171c90084ab1bca489a90cc2830f9547a68f482b70d0620dc2d18012a40b115422b80130daa205c2d1445f8326117a901d2192406096c90c857d240948f618682028a5b14b460e8c3912062f32912cc03243721dc5cf5219a4020df2296c52d1796240460d452d91fa23fc5e143c9860214b21dfc3c9077e0ada7fccf051ff2015a90acbb500ae2e0a3a0c5c71142005c2a98740a427307c5fa8b87179e345c5a6520d8d16019a8cbc16f02e20cd28c8c383249536d68ec8db486fb0df43c687a1241d45fe6eb86608c2b0bfc90645fb8c2a17ec59e5047870a492a803c5a10025400617f92449ff325fc1dc4869980621a461c4f0587d20f8c5b84e91975e33fc5e24a07a3b20cc2341c2df0d050df6503837d246d2bb65768c1d11f62f32576c8f511e62f0a503d22d06fb096c1be86850afa281c0c988db11c61b5491e8aed0d06004c718c7ad09c52bb647188db0d0628de0a78e06940f22741be85c104b6281c00b84a70e81281e12d857d09c61eb490848c786120c2c03e4741867a198222fc081031637fc330437d84b615f4210921b0b7e13a43d6922d002e0cf42e3889d0cc2064c46d88e30daa1a0c009433d82ca062c0a5425b918e0cf4450825b06fa1d043a4922108be135c7fc8a37188601f45034a37914242546a582830786393c41b82b688bf0df43d1845f0326096c19e88a106fa1d04910846715da1684503445f84b60cf41be8a3708bd14b676e833486fb3c142968ff904b638c47488c43067a231c1be84cf0b150df67fc85c111423fa4576865f0b420df41e687cb0e4e21b48964f058a5a3fe412d8e311d22310c19e88a1118e114c47186d515fa31348234e9184b60cf422a844f0056485a718c25b067a22844638e7918e6006c718886f13fd38c6463833d1142096c6398e79007600e4229805f20f514b612d833d1142231c210865d161a117c2968aed0b42004c272807d0f5a4892576c8a1236a1f1c42e83cd0cbd14b616f8c4d00f5117e45086570cb221741e687ca84b7096c22f84d7118e3fe419e88a10e8248842968ed9140f1e84915486585462142296c8a12442352c296814b00c24644727880b13fe21943d08a0288bf0cf4450825b0e8248844638a0703263b64009845e940f0cf4450825b0e82231c73c845f8f46117a296c8a10b923a44007445f88ce38c4270425b84b6231c19e8aed1ff2170445083cb0a5a005c0078cbb0b42482c909845e8a5b096c463833d15da3fe429685c1140e133c03e925513fd281e4508fe90cbe052c03180611fce465a296c25b118e0cf45768ff90b82316c69a8013001e00ec02f85239aba11fe439912c88bf3c1480084e28797170432b865b1fd2) (q (ReplayFast.packedGroup 6 0x4c845a553279bf23082992c0810106205c22e88ea9b632ecc0098db0a6471164473528586fa4a1484c8dd70fa241445de91a317854c860d0800ca63f027c07b531d873e126a547c455151e01ea782cf051161273e3968553139d4b3e03092ce9573171c55c531b98064a3c5df8cff17514c665e18cff1759475644e88db23aa198298bc0d3211100a605c8028a62b052403e53138c4e178a844c5c121114c462a1854709fd4c3e5569094a61b46948e24d93842a364a985c16702d20cc28b4c6271ec5200e4019168a61329ac8ff4f6583263d92983c2d707a94c1613d83d29e27225c3478a611e2623043f68dfb02c64c0e55390aa962f004c58b4ef594d6203c77a53018b82178a83fcbd30d7a2f5a818c08d01121bc26a9c30920fd313e54785c11142354c50187e714d6154c8e290308fab1f5462783f8a5ff01f42ab51ff8e5e46d4008880f23fd4bf639685531559175e49481ad0bad425645090949f570de47d552fb828e409c96d4d53951e280c3968d52951f1cbc1868a8e98e70c3c63952f988a2113c9655095a38a42522c1c7e50a9616e426c868d0b053e960078fa495731cb455c43f585ce0fd2846c2a521194b4645292d0a5ef06040af8090a5eb1a146d152f383ce40aa978c2bb069d4bbe06790aaa5db02043678e02a5d7189c62352e981e200da973c0d1066d311e2e08c46a5cb05943304fe5a5b647147f252cf8b82035c96752e387d20ee2970c37506fe2cc296fd1e5140b0c1c50252dda38a32ea96dd1c51a953e8e22b8455001e3e8a96cc55716194a9e0a084269f47115422b8fa2a4774a9c91d4fa3a25a219c7d152d78daa31f296ac40b0d254b4e228844f00214b4618683db05c2051c0085037861e40da967d1c50bd54b362e3865b0cae05042a3806698e70524639902707aa19848e2920d02e215cc35752cb801e3e8a513c307144d4836343920ca36b154440691b4a5930b9c7a552c78bc617ac06a863aa583409c8e252a78a9a01f2950c54d0025454e0329152a4ef37341ec82d7051d1396158842687ff1c8c392803684b713943ca825a84ff0e5c566425b84fe096c1ff922ca49b171c00981470cc1481e95c8bea9f2f2f2c1f98b829e6b1af45f24ec99d923e023dace2f06a5192e7cb806689d3053c61688751739139613f825b07fe11da1e5c2a70f950f0e8f283d684ff09fc1e5857d04b60f341e1890d1e690f0e91b827f879615f413f9277242213a213fc3cb078609fc25584a50032005c327864b245a28dc40c886309ca0bfc82044e586223eec90743c384b60f2c3278651238a409c183904084ff0f2c12d83c30afa09fc90384e684ff194432791c50d0a09fc813830f09c909fe186827f07b5139603d8a37150d0f2e27287b507964932941c14b2416172c030805ca49b129c2e3924d0cad49f63148f62a49b1e5444e8476a23b1e6c023508b972a19dc5c74dd7a54e306247ccbdd16ca2ffc5c08bef168e48c445643cb8f6a0f2c44b92a08797422c3da879509ca096c1e588ef1e6a447495843cb89ca129c25592c52582422c3da87ad0f2a1e842e38019002e096c25c87751bae0f2c27480631d8a49f447c43cb84b613943da8795079621fc23b8f35913a1b5436b88e71032004a1e5c7b504b6139400b80190b8e129c25592c521164b046eb87950f4212e43ba83cb11f338fc47c4dd78f2a1ebc3d687a1124a4b1c27480631bae3b1493e8f35110a485c1a7834d2506493411552c7a5922214963927d08ed4b261e58f34a58f3a0476252c59142273a961caed187a307c4808bcea583139425385c7114a12ac3da8de51f7a4b0492dc79524b63aea960c6d52576004a92dc7951d95422e12d87b5211648da918c5f90bfa2ce28b9cbd917d6184c5a147b589ca1ed425385c72462195a877c5cb24b53b0e1d7834e8f6b48c43da490390b645ca3dad22d0daa13942e384a71f7a004c25584a524ee484440c87b50f32483a3dad0ef0f6923e67618bb891ef23dc61d8bcb11f6306a47bc90311f223dc5e14903983e240c5e752bf977e4af64398bc6a5732dd40f38b58a1df0efc3b9504984360b82640c5930b4221424e7c5c71f7a43bc93480128cab21b460b44e5990213941e188a5139e0f0c45284e50caa3d647de8c8120924ae436a80112577243470f52b9a46e3202824cf59161a412400d4e5f83aa218a32acc8109ca0f0c4528655139f195c2b883cc8cab096c1e186551cbe320427283c3114a1e843d68fe90cbe0f1c3e3880b139d397e12d83c3114a397c64089cf121a202c6d649cf99021e841e187ad1fd22c343ca89cf10da27fa32ac8a51dce19549564e5f861a397a956c30d25594ade36b830f0292421c62152b5842a0b82640cc81241d313640c8915189949060a383da990313943c683c3114a1e5c8f4922d0f2e3fa45868c811022490451b8edf00f54ace2ce85a10ee54a4e186872b2446088c00844e58b82139494987a109c94ac661892af90e63012272c4e5241d38c67188b6889cb170493b879709c94ab614583daa5572f143e88bc8a5530c0443152a78cee2fba760cec1189e3672952c1470d9e1962951cf5f241d488e9118010a5432464460529fa50603da79accc1242d3ae60418eb89baf216c6eb43c387861e5479a5299844e0d3279acf3508ed41ae8359209065d4a562e0923d154e) (ReplayFast.packedGroup 6 0x1d3a6f9c9fd2232423a57ed1191689289e54f8013229a2bf45138df2a3ab1f3482791d4a7d7409c147537da6fa30f29f4c30706994f9e3d08fcea7cb21bc5a653358dae115c4744fe39fc600b26e0c3071b8135ce6b98fcca5ab229446092d51185421e22b9334951f2a3c1878149210d4cd60a392ad00fe1b5c9f09334a7c718c485cc7b321714f862a9924c951f22944118289151e1cb42a987cca7bf0c3c73f9027229202c28a3c307069e451c1aa53dd8c622702291c6d70a454f6e020903aa77b245444e93db25ae381c9a593bca7b7227448a88e925ae4d2a9ecc5a50dd54f5e44e890719de1a4c2edc5db18c53f3e3908fcea7ab21dc5cb53d383423e829e8c87316ed4d4e9a9920e9cb30e8472c470d87421c3404253cf979e3fc45a649db92461eb42de89daa79b2f147f88b42a787214c676cced10994d4e9a993c308ee227436a86d7225a4f2e9e0907aa27f112c89f53c9a0522d329e3c87717414f1622593be9457003c0098a2aa7874d4c23b907b10e6227436a86d71aba4f0622c93bf921a4ef640c88e693c3003c009801113c14eee1b78b32a7730e9472d4a2b802228aa7a9c7b31ea54e8e9d18c04a6b72f4c1ef935aa76f0f7c7f88ef9165d4ed615688509a4f246469353b38f5a4ec63188e34a4cf005c00c831093172ef44808be883d7252c4a7892d131602e418c831d06da07aa6cfc0c11b3d3fe602092668f130c4c7fc45198f12146230dc1930c354b3645292cca6c7229463952c58aa64b128a1c89b2285372e44a8dca98b3101c62c5331923e33bc2478776a443206c44d890f11ca1b3439386d111ce064c69a8773224e0b5c3e692210aea46328bcc8f322f11c36494870ca4ef170499852678c4e499a2c4c9010b1119b6479866c8c3b0c0493b45198c3a14628f6c89f23d9186e03f861aa37301948dc5025860240928d8c89f236146d636a91b4a5830b7c9b1464f8c9e4b02926c8a524994a562f09294a4470c3491148ad8c2622b2795c8a11e5531866308122a097183c825515b8cca456a8bdc92922f547263cb91c8a62f1a4498b4ef580c23bd2556c8a115592a3e4118a8ea67f1b4c99f52c58e5a4b1290cc8a324314b5e44e92d6a477227491d4c43988641623a0c7411cf149160c99244a3a717148e94db98e5636e28c1c71f230544862e29120a33317048cc47eb912a1faa62cc2ff18b12a4e3978a929d930ec4764539188d24e42980c68f2601240e2228902a06f229481b52ad91464ab2242c3130909181643c8604a75f167427d426d860609b22a7c0830a9d3fee38f8ffa9c7f232c71f4709894e1c22049c2b5012544ce1cf91328d7f0224045847883371afc0cd86eca75b116c6d853ab813649ea9d4c1111de14dbe9b78b86a74f23ec68b53a590aa3a2c17e53a3977e23ec5fc53a190e62efa9cfcbe911e62fd27d9ccff21c23eca9bfd37f17e94e7676d81fb04d20994177822ca6ff2f3c5c3937f18794e6e48688889db707d476d5399a01e41ea9cac62f27293e16134826505e208b26c6c0bf0bfa27b44d88d8d1f0a0c7a9cbc62f1e054e561d2888ea7271fcc3a65391a70a0d8c5985269921a4e2a265d26909961f2a558c39d15613e160ec8f84a71f3f6c476538d874a2ac26f3cde7116d39867308be49123249c3178890a7170e1c444538997fa48c45bf8b63168a22b45ed470d85f6099c13481c7237a081424e82b30e194e1e4918888a70b0d641ae8b36a7072f3c9be8b86a687036c198833324124d0a654c2ff0b92171c654935714cd036e050816101b54e063bd902aa6ff307c9becdf716994dee2c0857910a9037606e811ea6f313fc29753778f022d828afcb7f16ea2df45bb915f16e54dd600b85c9269219829b9c4311ee10c6e1ef831aa6e30d6c1b98b32a00f2edc5f98c3d183a2d2c5e68b85200e3dc299cd33916954dbe5fa8c0513e22d3236ec7250db94db603c807d00f636c26f0c3971bc14dae2e086850c42178a9b4d26d15994d9e2648be2a6cb0aac1568334a6c7116c865914d196d271600789c4a6c3244404a535f83b202cc925535d86e640b29adcb5b177e0c6c5bb53598c5e3c8250ec4c906620cbc05981d914394d5e0e38038a6ab21bc5ad529b870e3ad417f929710c63bc4396926ca0db349451f906ca3474a6c8d1535388ee483c486889d11ca206496b88e920f64d4622d8522a69f0aac1588498a33f195c8cf8660a69b10ac7b84029818200a29a5c44b089a4b2a63bc3e320a210ac63b53498b36155a9a3cc1903422d1a9a2c1fb23213f6e0408fda8a9b020400b854d029619829a1c2b102c6019a9a0cb95171e2db47a88b32a67f245c6ab4aad8aa22ab299ec9bf054e108a503c395140d44f6225844d22794cee17a8492a6732fcc601902917094cde22c90eaa66b227422b807918e7172463953338fe629dc0a092da830306040af8bb2a66307f48e292c6a65b15cc3304c6985fe31a2972cd4b2156062c90552b7a65a352a627ce071032115444e8c4f256e0c3c96051b5913a15448da92e518b54c3e2a8930ea36b29ac8da43eb87c628fc4c3905107721f3c1f5532f8c7617a2996d20b215546c618391b0a6570dd456e532997ca2fe48d18c02a363114c8f691b0938b004400989c4a58319449604dd7a1562b3419981f1238930d66eb8c34a6432f3460e8b9f1806)))) (q (q (ReplayFast.packedGroup 6 0x42341ec447b81ba4d4c3ca86f308f63474008819303221184725458b8f9e3d7a23dd35301ba1e543798695114a123495486f7101237a42448f2b028211ec367858b2896154c7de8e97206e39fa23dc3c308f6472a37bc8a526a6037437b87018c36392a37bc7950de60f0c37b944b001e42d46ac46f78f2a1bcc00986df102a1194491840d10a51bce2ce85a10ed5162e0c8819327bd12469f583da88f7229440f82890f9a35642a9803a88cb0b4c167876c881b1bec380888681f31bcc37b888681bb4d4c06e840d08f62174394872b0e4e1c7c3ca8923110e18ac31784651a76267c24880f900f601e44e24491914a01f44098fa518e51196491879511121c9c395872910ba119407c858a88cb248c3ca840d114a0204041807d102616d4639815908ca0d041a18dc088f703749a9847b0f2a248c40985b5287a214c42582af241a1c6438986590c5e124497b4c4ba7aa2fea370d3c718091a1e91885ce88fb2fd49e48c0488f7037445293530f2a248c23e86e1002a00641868d1d0022051c44488870c5618bc97693bb09f61dbc6db81cd07b20f6c23d8185074e1c643438edc8dc303749a9879508fa123407c944b27c2312c714924d095a1b82714c9230f2a0bb43578cc48dc31b849a98795114a50fc0a38e29206f0c1c7254e299c060f52370d3530f2a123406e847d01f2312ca2593e112460ab404988550d5f1c14443447d92461e5445288091bd212249f0847c89130a0c3f387c488fb221c31584fa81bb22949a9869501ba21743958727032a052482c80f90cc2454c04185430d5d03e645281490dc2416206ed3530f2a03e44529195002a00641868d1d206e0204409907514ae1dac10c8225038e07340ed804708ca03f4714892510a61224241847d111e0f6406e8634a65b1da44275241a4822fca74ac0631d29490660e85f7180546569a98795114a123481b8813287a1dac33084f9262940de07c93530f2a0f0c701c4511c951abe357828f02e240da40ec551103a3262533c59b0b2e36e2370d32d0dc1147e28f8262891b171c2e4944a878750fc69a8c8b0ed90cee186912a81f31a549b193530f2a065407c881320ea1dac27c807d037f089472541958e521cac2c540f98d2a4d8c9a98795114a03e44928195061a3474008814707aa333c44483a3091a46520cac9250d2a4d8c9a987950676512c2e38c4b22a60f0ca1f801309ea0bcc40a93c281f31a549b193530f2a2294a248019061a347492080111012051c81383d507b607240e6876f09f603e403181711c0503e6213901714ce0e7407c81bf0329299e9ee8a66a8931a549b193530f2a229419d944b0b8e312ca2484ad249a198440a81410eda1abc16785810af2213aa25c03900761dba625c8a50cae196c0a3943f0d1312b401d433ba6c622943448c4b101229ac8938a7f028248a419d54498d2a454c9a98795114a1dbc3b58039102a432c2e3828f028e4aa474b83d6a88f13dc8d05445a1ba2d02a21c0830102171c9508656a8832fd45f18b8716d62d344568c2898974d8c344802b0026004401d8c4b24dd4906452876d0446073492091ca9d370e4474d543f8ede432c3b553bb8f3a13ec64b93baa87b166c2cb876aa77713ec01c876ea5ab4e449dd4ca5873a329261fc45708aa30fc513514ba2964b52a1dc5f91be94b568a692d4a873248c3d79394a2970e448a552d18b2e14aa953c30d114a4b441e983db055a4a9a6acc8a51ab1350e3158d42a86f061438d5435a8120f4aa19c7230e4a01eaa18cbbf285f21dc5c553778e461c9403e4d59861e35627d2c5b50d96214c17c8489241a1c624f0ca8d13c22f6257cc873184123e647c8c228923248c17c920d0e3212444444a2b8d961b3c4e2470d92461ebc3869395008927869bb8c2093a32fcc6138be1170a2da44568b4a938b27447d289c513c228ac4568af8a85b06dc15182ad07a54fa61598204a7c3483496652ed8b761c149764ff580323d1a1a9c9271fea11041c686ff09364fa41678352a71321cc9c48c20a5ab0c1c1c88dc11a6a0d3a952c04504d143069c9874d0aea019a68ad105060e379439183ff1a2936ce1ac8d828d1315ec0a39363255a01e22bdc07f01024f82206c8a512361a246d992d5218210348f0857b190a1c6438992a50c5e0242a11c44311d15016a118c16964302fc18e4adf85e61114a024a9995322b7c5908958a8572a4456b8b1912b150a61ae87609a770e8469d43c3914a020403f814700f2493414785730785509e17894258436099aa11c875172944163929104a60f4c1c1ec54218af2507e42a884b05a606da34ac91925aa376434a87ec97031f445c0541d916622c461a87d121313f161868fc4a8372d0c6fb8b7ca83324643355417a82e2f443078b38a82f182c30c8b3aa82b2eb45f48bc316822dec1ef8ff0a82732dc69a8d00a8230e4472d515d8cc2457432d540f83a20d52a06c531095644e28a5c307089e452a69bcd372095502e34a86930ff207e43a75409856a109aa03c03700720d42a02c49b092a05a40dc540396d644d45a65401910e4ffe1d18634a7fb27b48145335914a4cd29fdc90d1c494fe622880f51a014fde06380ef01614fd69c5907a9ca71fc472953f380c207f452053f18b7214ba9f7c7a9073646aa771c3011dba3b8c19881fd01a2019a9f6c75304b6) (q (ReplayFast.packedGroup 6 0x67e0cf878d1935067e789881101b21b3436b86d50d62043c44e82b9239640dc49e8663238a0a5c0cf814f17be30943c38b66927b227436b86d510220ae48e5923b01b21b3481b810f0bca13ec1df87708bcb011c2e080170e524654047876d247a197c25282270bca052c78092c7075218ec0af811e85733c4c06c86cd0d62043c44e8775127a198c8e28297146e067e62082b9248a48ec0a78a9d15c62c8c5ef8c011836309461c8bcb06fa290c5238a130ebe35d437686e90336067c798523b922a351a49ed23b25f624f412d52fb81b21b347898799021e49362e0924ca477227406c86cd1e261e6436b810f0b82005c91d924da58e480e0a79202a48b23bc6a3852ca4074ef4901523b84b62a9c81e814a9e27241c7895037904e08743b68e43a06e1dc264dc6d50dae3a5c38f8c9b09ae148a087c89d021e1c9c40d8a8f08f64c3c29f8457224d11ee36a86d7224d09ee0a792fa821f043c06c923a821f043c06c85c10daa1b5c74b847b238a193413d87631c0e289c19c8e428ec711549cd807a84f72044394924528ba3a1c13d82ed107e0b8412d8763096d11ee36b86d51d2e1b3408780d908f628dc64f80d90b82227470f807b122a20fc1878149161a096c9838557258e3a5223dc0d9113a17043948de52081043e2e0889d021e38747f4847b0daa1b5c4e2923f102250fc8e5808f1fce01ec0a491989c3b1c7c26b91051c3a218a23dc89d08f647a47f480f92499043e06c810f247748ec82053d5913a195c82c8daea5f72f7c6198c2518722d9c93b8deb0f0e4f5452140f98e5203e291dc89d08f60ce48fa8453060e209497d8a269c3b0c3ca254dafa87a1cac91d4353835236ba087c0d90b82227436a86d70d9a204470e91cb11b60d4c85585e3208218ec1838227021d49de6198c250fa230e21a9d1c50d1a194413d82ed05fa0d4c1eb4c9b8d9a1b5c36a80d90e3e4e4c3a88523287e49dc0ff945d193651a610e8472a8cf053c60d53d594261cdc0a7933583ce2e0a06cce7101b14bde8cf855722ba018c8a845238daa1b5c97640d981b2148c97b9335121a1e544088ed6a75b08743b84ed7a776227447288e70dae117416d8ed707854cd6291889d121a4b5c3ca8811266a38729cdc30f0c9d387670e91ca880b0c041e48405054a0f629c7c89d11da062c8ae866126eb12b4047536389f61daa980c825271d40de39484fa9fcb243478d4ed78ee21ca49d744b39022322206cc5230b82227490e80d90e4e206c6378fcd1bca29fc2a993c11dad036644e85c10a4648749cd839307220e1c06c871f0f1e3f349ea944a81b34e6c29185c1113a03647f48fe509661b5436b923f206e018c346919928a22ecc4419464a06f138c7f3945d104e3eea259cfe9113a516c8f48729206e12cc43188e9067e22043b74fe59fd222742e08523243a0ce46f287291fce47a434686d50dae2c3403d8a2681b30e1c1c9889d0a464c0406c8883277651947f286d71dbd3f9644e852328ca4eec2e08fe511d2019403093ac81b3170429185e30bd203643468fb70616027c9b186d50dae003c902c45924094d8e44e937519114c061c383930672148c44e8453060e4c0444193bb266a519451353018b824c042f180d90c9e4d8aa32c4591d454e6ea32939aa43b0c248954295852a4872a31d46322a951963ca8522a8c74a8453392fe8a472434291546188b223b2a2fc36d165d3f962e08fe4a8bb1b5436b80129b670fcc6d9545b894a47a298ac5c1113a1b544108551261e19843969314a8b3003c0098034a8af21cc59e54558bba4e4aa29c01700320c4475754518b825142986c0c90bd1311e31485c11ec603541ce930d0c520e74623825b1119514691e85e6a89f2fe443b8b94a89b21dc60153cb9fd24d443e34ab995724bbc03d53519fd20f143e64523a5ae148a6cac62914e5148e9e5907b113a4d4429188e891c7227422e88e3031619848ae8017003212d46ca5449913a322447386d708b94f2e44e93caa7d7305c4808bc6a7c34a745d853df878a096a9eac4d71e8e221406c53c98c4a1ecc443514f938e453a9ddc89d0daa34fa4d0c7a713414bde97b8911113a4b5c9e2847f8022004c007847f003528be224838d145d11fe23f8edf8f2a3b7a97bc911113a1b5c6ab4d7b903e35ea976c4fb287d4b6664e8f4703fe01942705231843e0e4489b8e4ca32b50f4256943e9307260c5665153903e1f3281bc6610cae05942a64fa581ba3e9448693349f4b03749a98795121a4aec96b8edf9022472a74bc019002213ec4138ede950f0e745624a2b88aa3a8a365c82700f613d40474695a61606ea23dc455230903e641284f90ed50376452935301ba11ec394872b0e4e03e40a381931c5103e69a987951c96416c07c8e4b0d2a4d4c3ca847b0e4e1cac394885f01ba229436f8eb9150e16742c985a10292310c3b8849122a6087c0db8f9306a7024c42740f99c964d4c3ca847b0e3e1ca406e86cb12460d4c9cb914b271603e451584fb102a089c3b844219d2a3a5c96c40f9a6a6037423d840d01f21b2c38f87270e561ca442f88a50c56221c446891b08421d9401d91cb02922c349838f590aae14d473e8e94884314cc295803508422c3223dd35308f63cae3ca8925199e392a73fcde51c9538a603f8079061e12426e0d3ff1111271668e80108def) (ReplayFast.packedGroup 6 0x28c0568867a0824714176805109ba206444e84591ae6089c3b882e10a1e0aa44274763843a010413140ad8daa1b5c0cf800f1032227468d80ac8ca31f3c13cc14f04432e0c5da8c25179630b475b8b66815b1b5436b819f001e014405184d9113a2a9c09f806705da029c056812b044203647898f591032474ca288eef0f9e1844a18814f17062ed461c8b9d0856344a051c19f00a2028c3d18279060a4bbc06791c5236e22e213cc0d90b8201440cf80a31b5e31fc3d186d50dae003c40c8017002a1ac478982790cc61a448e2876314ee0bb4433884e84f301443d18819002e00542e0889d044242ac066923d14ee155c3aa80650b7247cc0ff40a38daa1b5c0cf800f103201442e0889d01460c1497780cf25d6471432885e9016246dc1768ecf1ae61e5c11382790a45028e36a86d7033e003c40c889d1a36028a433c5a5029e306c5c18bb51faa30e228fc22713f1028e36a86d7033e003c05191c505da005400b881900a203642e0889d1b5e41046b9830b08b218443cb8711044e148c93683af05c217a451c851e8c23116430842798a2e213a051c0d9033e1b5436b800f113a42ac04f80a3208248146b94221802e3c4c028889d02922c34187845507aa155c2dc8575189a3a520cfc0d9146e014413c84cf033e036440c807b0442227436a86d700a21364267807b262a4a541818f5909ba3c4c06c85c1154e45a475690451d8a172ca2890ef207a0cc429081ed189a0eb213cc6d70daa014413c945d153e004401d852310cd22e60fe875490cf1b5436b912d01b2219c7034523902232c213cc05101b2170413c864d1b22483a13cc19f215601449758ead01b2170444e8279247a41046e89045096a01ea13cc455060241041a7835506520b541e9419f81b228dc0288523099e036440c807b033e08868e282ed04f2410422c822105c1067e40c889d1a36148c44e8aa702560144267807b09ba036478988b91d5a067c822814f176a30e493b8c68a08b1164110830906a9067e44e8aa701b21b5c36a8f13033e05042729293241d22e6291889d154e0144267807b1eb2189c45c94509ff3048c38b8041075122e6028862710321b5c36a8f1301b2227422a819f02820a14a048427208a4a9c12d82ed0442085442783a90a4a3e22291c0d9146e170402888b90c9a36442914ec39ff20ea40914d91a58e364268dc9151a3518463088ec29b234c044fc822300f522e636a80510b82227445c92fb2156058432f8557096a12b46c84fa785e241226c8c0511032036476a920e94530ad41598a288a4f010467a40558daa1b5c007882300a217043938c6f00aa028c29385e694ff2eb459a8d911745149e28885270ed5144e6138fa716d111ee36b86d50e4e206c937847b14fe144c68c51b7812646da6d7c62726192a6e3d58a9a8c2311643084487913a195c931925f1bfe117c22e88e51b5e4764243830506614c4e3c8871f27254c162cb84ad22b93a4e1cf8e928a8f018c2a38079029549162e09313248938ee0fa8e3a992711549824c8f991e324a997c89d08ae051c813400d83420d8c00650b18e3e42c298acedd033d34669638d18a61f12b4766530189ea12da97dc06309b222e2963c7290e5601ea45cc5c10bc622e485542618f3e098293ac8672259493673c86570cb6152c09d8a6b24b93e8e7d188ec993320842a88c99262949162e0865b1f6e42aa90fc89d227d46d67f484e30f8e15dc8da520b8f8e0a8c42751b5859a213a7f9c385069d3ed63118ff2941f2e0c5078fb51d31454e43b8b9ca167114c85942f785ee07dc134510b8886326a859c89d06720c1c8fa90271032205c0a38a269e0321cc5ff4eed808e047a64dc915113a23a263bc9152845200e39281f30e9d05766ce87d119261ef40ae8802927b004477647419c0e179693a8b168a470364907405181b20144907428185ee09a4159884e833f0c340088285243e0f4a087c14522b901462e0889d033e043c34286cd00a2316c73c853f031613ec69a805e821f067c40d8727021e170444e85230a7e23943a091b509f6017c3b58d3505b61e6441f818b08b6393c96d82810451148e0cf881b0e4e043c06c889d0daa1b5c23d80552476361414a85e50a450a5640d8727113a0a542a984fb00be34d416a801f107e1f1214ac72722a63ac416b801e833f043c2e0889d033e0a5449e871f10c6227440888e511da3cc43b68915068e3c0249ec19f021e170444e893d0d0a195c7f492e5221531a65e58c77173924f614a819f0b82227449e945b23d22044047493d902224f4347868d01b20a540cf810f0b82227447288ed122a3cc464d920318d23c0422c946323953c0647693011e021ca41e14c69802e31a4780c8ed08ba4c0416d84fb0ee1326e2e0819f052a3cc4087889d19363c02798c081271d326e4768c9b08b2087c8e585970ee13c060cf889d11da0a5408780d90b82467c330833d0316482c0568c9b23d60e3c9974c9b88ba4c0481b493d833e043c2e0889d0cae3fa497290ce908f0bd42498249056d0ae6394872b00f10a563c6819f021e03642e0889d10223c4c875879911ca244c48a8847107e096c15c8691238a1a3449e8c9b1b621174a318c69002a107c14a4c6998d2033c9974c9b913a02040c5845b22ba198400c8729095a42ca49ed33720810ae606c8f132499))) (q (q (ReplayFast.packedGroup 6 0x47143268ef5146d052e06c8a370296036400691432081052e06c8a3711b63c4c056841f0dae014400685831016036444e814b02ba29ac03391ff04fa499415b872104063e9c820415d8dae003444e80510b06052c46d815c82fb04fc7d8415d801a02b436b86d501b20144908880b0b8222747e785eb247a03342a9807b23fe0a1c68c92b50ca1052e2e0884305da47fc4e7806700f603342f540ad81b200340a78c4e806b1b5c36a8f1301b21d02006c0d91e26003429688ef113a00d404a814b0159043e00b810e815b003478980d9165a14b2051c5e5277900d678980d9001a14b436a86d7277a00d440c85e4806b1b5c36a8f1301b214b4477889d277a239c22585e4801b3c4c02880d90b82227490880a3015a00345408915006a137426784d92216476432986570cc21a448e282f914fa043c0c0833d093100d6051800d122a227454080ad01b2014490885c1259e4bac01a91c50d1a0be453e8d57081e0c04221932f02fa126201ac0a3001a245444e8051015a4bac96780d92422170432b865b1cba00d459692e5102205748ec864a82bb16e42ba931110aa14bc17d8042806b014497589151502110c1fe8147076a071447584992542010c40b883d26f1003605680a301b2014490885c1113a057434891c50d1a003426e84cf0bc200d443382ff1ba246dc9b2819f1022497c40b8731233e36eca07419f80a2170444e946111da213c22f85b31b61052e40884e8806b014406c889d06023b7485983c9080a4cbc19881f703e205240dd83ad006a00dc38b400d82ba471434880ad01b20144908800d14ee22e2006c00d00a202b4975815d0d1a471434880a301b248442e0889d10ce37440a588111032205c6d8845b11d220e481c852b0a5e177c02181f72321052e17f868d0d2201442e0889d28c223b422d8db1029635cc0678ce911c60d046eb414b8d2217042a685b325d61a348e2915502964db49828cb103e214bc2ef91910085003602880ad25d6057434691c5014603649088f13113a0c0476e90b3265e324c2a1819f102e00322a1d333117100361808edd1926067c2d9800d079246dc243c2ab109d003663f86630166053c6198c1b184a30e46008bcb16922e746f586fd0019057605680a301b2014490885c1113a195c32d815d09ba37fc04080830a864a5424392631552117492785cb05fe37440e58334890f227494a85c10cb601448b486571bfe199c2cb808324be136426e84871b723394674926305fe0d04566454381b21704051889d0cae057492f8d1a82bb1704056805122d22274051865b0cae036490892ef259e199c0ae88111032205c2a192e510d6430439287230a8e4bfa435d04105fe37441aa84b503a21cc22a1c0d9028e067e513886b2595057644e80a302ba4b94476415d815a014496792ef0b822274051865b0cae03649088301028e0574860937721621c943919433207251649f892fe82bb028c8fa80ad076242ac05985c10bc617d402892cf25de22748b486570a6e03649088f13033e510c2a193d500fa019c0e08297029e2a745918c331836309461c8c0117962d245ce8c2d001a25b451f8a1f1bd619ec0ae419f8b82227432d814701b2364422a91cb24ea4b2a056c0a301b201449088f130b8222740cf84dd09b202b454089152216194c32b86610d22471417c8a7d1766117c4744653922a497c6ff85b314fa212c17c87fc815b01440cf84d9099e13740518f1301b2170444e893d0ca6204492f8819102e195c330919f0d222ecc056810f08be4db4433895d042e0d52329c93d01b23c4c051889d141e198c3298daf11d9194e0cf8a0f0bba1a4444e893d252a014426c84cf09ba028c06c92111e261704476845f037628a422c92531b6214542928041118e168c056865319d2518c1a59120945317047ed92f718d1283e0cf889d127a3c4c06c80a30b82196c0958a2924c610a4434814f141e306a514c051033e227449e92952111067e05185c1113a28a449e819f122a2cb440b8c9b0d221a346abcd571b61326e2e0889d0cb6326c0c592b6965b2454596410f821e36c20cfc0a301b222740cf88ed0a4f2044907419f927a067c331852701b23c4c6d7c429029e31de60d8b83176a30e45e58b49242a43847e448e3843e33a2433c0d92081149e0cf868d238a1a4449e80a301b2014490885c1113a149c53b8803272636bc391936c8a4f0144313819f0d1a1a4449e8a29014603649088f130b82227443388e31b62116c47688e9102220e429380ac91c716cc29a852b008213dc056486780a2189c49e8a29014603649088f130b8222744338811102e02b402085351072238c474486780a224f451480a301b2484478985c1113a31dc79880ad10ce378c761c18b1c0f4c143304de38146364644e88ec98ef22746f14a0f97963e5c5078b48927b028c44e8c7701b2028c49e91c52166410249eca290146036478985c1113a195c32d9059028e4a846c893490b36019474a8011127a0a3c7c14d9181b2028c68dd1f5208124f6009893c996316cc9684c698376189c7614a2981b22064051889d28c24102433c6272019067e0518051113a4912056c14f24ee0882051c0d900a248440cf86d50dae003c051889d10323d64056886709b22a9c5869451027e019c1768a291ddd02b606c80512422067c36a86d7001e) (ReplayFast.packedGroup 6 0x117e38f8793287d09e65fa93671851028e13c8bf0801b227400686cd08be028a29fc7e71c022132295c7932045028e05192d7029e14fc96580a30a5641022a6cb3521ba2dba2a3c68b241a150e0fc8a408a83114c47441eb87be3da40f5453f801a1b3444e80a3241e02a641388e48147244c00640358e3e1e12006c03511de227400693532776028c76f86d70965028e4778ea3104e02a2006c00d006a23bc44e852d208214ac29292d7014511ee0d4931c801b00d4477889d001a14ac23d93532776519476f447b801a295401a88ef0a56227496b852508f514ae44e86d71c19149640c9322801b295401a88ef20824d4c9dd800d113a1e5486984b310223b5c36b944911ce34d41688cc50a2e1dc2006c00d1f4a410223dd2cb18da2c5a06cc4431d0d00d644e803501b2117e25993528843004c976440f8f3613d4394923123410f968cb928c879312b427d43bf90ee2efa1dec0bf1b050eb64c3925885db051c8ae42e18fe6213a0ddc71f1e51036601a889d01b20b849a9881b11ca0eac06c803526a606ec1769040875715443938c95155a3ac43a1876c867b073411442ed8a7e206c393845b224d0b8601a81bb01b2483c44e853f10361c9c22b88e5224e154440e8aad23a903660a793bd01b10a568989133038e08b213dc92d000e252c4bd826f07ca04d41de419b9022425a06cd20f006a06ec006860d01b2053c60d8bcb18722fc433b889d219e066c1768bb519fe290c4f685d10b9e02cc25c904108b64b2c14a827904f60d048e842958e3e1e34170427b85fe116c13c827b05ae47220cdc89d006a03648678429001a18340a78c0118362f2c5f88c390cee06ec14a8a09033630cc5918ae3153a2e0c5948a43147a27b46638d9f1f160bb45da904108b64b8c965827104e609bc2c2867485db00d44088d1a852b30e40068bf10cee335451f85d1165222cc4578cff01662e0c1ee9277176a0c0419a829503ea4b2c82790b1241d0b8644e8dd10ea207d482742d78e562b3214ac89d028e115c1ea4293854a0a3a06cc0d9241d09f617f827c850f087c239427d81e63fca13dc21f160109e65ef84c91849098e5f48c53182906ee01a889d03764d4c4138c8884431c7c85641bb8376483a10aca4103f2019a0ddc035113a461422c904081b3013c01ac6d50dae00d406c8edf26a5067e3c7871f287d057e405902e81b328dc01ac89d006a03640af93be82fb1c9c3ce8d7a82bf4d4c39388230dae1b5444e82db05ae0f0c02f87cd0f36458206cd20f006a208c36b86d50e4e410428f8227052a1db201ac89d006a03649a989111a8d036606c920e82bb125424d91e523b20ad40b4842481b300d444e923a806b1b5444e8819006a4d4c9df890d01531e5416d82d113221dc49e18517198900d601a920e80ab19dc93c4035903200d43c6871f077e1db201ac00d0d6200d49eb80552422347436580d90c1a053c6008c39250a290c82085ef044e02a429180e109d617ca06cc819113a11540a48d591b9a0b3476e85b9109e024c2ba8b0c80ab00d49eb800d0daa03640ae80ad029e2f7c5b3878718362f7c61c92770992468c61940358daa01549088d1d0d96005c0af80352082089c22c830b11a9059e0a78bca806b347440c82f1043a01440b3876304c609841d5851b08b23e9c01a884e82cf206451c820505c20acc46d884c82bf005c006889d08aa0524187870f08424c1a02ac00d0dae1b5444e8e972452036402a904108b21c3c901415d829e30920a5d35b16ed015622a870f00aa0c1c1138de50e52235202ac0ad075201544e894670cee09ea02ac0470c663e240dd815f02ce05a42a0805507a903663cc9036815b053c5f840a985fe481202ac0a91d4d01463cf93ac806b0aa4149400d80a20034366891325e9003644e800d1016015447780ad006a239202ac00d1016014406c921102fa1a448e28a6b00aa24540a5405582fa4714006880b0d2229ac7b6889d25fa015402885830b8205740cf807924ba0c1406780b1031e23b20aec17d238a0034405869114d63db444e92fd0cc602b402a80d900a24844789815d033e01e40a788ed0852061422d915718ee189c0648ff8833f003406c8051242202b40be880b238a1a44535922b0b66154490541818e4e295a0aec80b1e26036444e8c99210e05720bec5c1001a316c06c80ad113a0154405924d245505768e58fa2815b003444e80551016518406c8051242213a403f80830a7e1c9c1e1405581b2003402a80ad146d052e17c884c815b245490f405581b228dc006889d02ba1704056805101b20034908889d1d6a052c267807b00aa483a0a5c5c1113a3ad454780510bd64bbc55c923d0d964c3a056c00d113a052c056815da38a193477a414b81b228da056c05101b248440068583101605740c09317001a202c028858301b248440ae818122863c4c056841f0296133c26e86d7037a0eac0be847b00f647fc3e782791c360bc410a852504cd0606535806705da21320aec8db1e2602b420f80510296133c26e86d70daa003440580d902ba06040de814f1802067c0be8a0308f647fc14392b50f9e08820cfc051099e060406c858310161704535806723fe3bbc932807b0bce217c04f861122a506068e99317261201ea0aec58310860bb48ff806700f64c5c0de817c82970364006889d0296)) (q (ReplayFast.packedGroup 6 0x1c7c18293ef0f2a4fcc4cf83311dba058c8d380b1141e2ac452b80fb05b64a62507c71f09f64ebc041943d0cb206dc45387e11c79101e20383d093770c1409b89ba939f446c085407390121c7c3ca874d24be2054409902327e6129426884d500261dbc02380670452356c1c382ff261601cc07989ce940706ec40889ff9386307a0d2c0f3034a273e068811e938721bc5fc407380e6134431a414585fe03d40a28d0101621974065857d00cd25ee4378c1e92bb21dc5fc493d9ab6236e71a8e4a91ab1db44278465045121ae1ef886a918f409c8a483d491732e5435b8b9290d73dbc6c54839a4c2019a413d1e30a0209e45fa8c2913da21ac4138c1f1172079c41c48b993da30a45fa850104f221ac4138c1f1426329c65f883996d6174c2e780bf0cee2d346938c3c904f140413c8c29062620e44138bcf18621c343ca8891288121ae5fa8613169a182c60f850104f230a441c8827179e30c4423c795112120e63de850117ea30a42348a13107250e45b581e7197e329a41cc9b1279d209e5fa89ed14261de465381e716d650e45a6881d817e184c2e947bd87e60f7c61e869f17711e163108cb28dbf07f403346db90ae246416993a5119222241558259091606da2d8c857003216560e3836a89ff17a429a885d0b8a20e45128ca089e726c47f88bf489272a8417380bb129911ee4928d2288d738445f8445f9cea304460e866517e50ed6a0b8bd70c262d02177c79d11110a9639382958f3a48c210dc51109f506a6a1e8556824b064411640ef84ce099417a820480771c7c6888ae9088e322a008c041073e227417d8d1f1a8a44cc54f81a900220acc15282b1108e113472540118082004417d839f1a3e44cc10c803b0352351444e8067040a03bc9ab84f509a214bc092847b093a063c0b6811e824b20e42d840ef873e03143c2403b80c601942dc820509b629dc996852e80230e7c02080ef024a00443cf889d10fa086c03382fb1a3e44cc0fb8a9f0352047c063803b09ea4d5a0fbc5b90b5e204c46a4011802218c490741af9f42398a092c0ef073e03440d78e6682270e7c14a403b873e010417b8067073e010417d85b9226214bc266803880230e7c020811305de004401d801105de03bc74981a900820e7c09280d50f3e117c44e8013227100ee3d88cf50a6215dc17b806680231ec40778e9300820e7c09280c702260bbc0d48011007613d40098fd919ea3e140fb85b900cd0bbe0778041073e049406387b1073e010417d85b304ce44cc29981c709e600e2008c1ed1b260042116c6db001a1b7a10dc1f705ea1ec48994113873e03440d78e8281df1ec4077410d801a47f207ec8c70ba103be0778113073e010407e808101e606a49ce907d021a006489d410d82260e7c07e81a91d0603bc0798041031e3e1419683b481fb03bc089839f008203f4435810d229a13cc40e801501e208b4235410d822621ac077839f00820bbc899826703da086c27f40fd81de044c1cf8041018e034408687bd24da124c29884f3229a03f41779424892749b426691d900ce0bd445c40ef82260e7c020879f10fa2274077914d09ee21ac299853101aa031c936859509a2503468880fc81df1e7c1cf804110fa044c077818f035201e474184f501a214cc298857723b24cec0334113873e0104413879f10fa236c040811323b224f424948db80820e7c413879f113a0444313914d09ee25748ec88db066e091c3b7885f140d236e3cf889d229a13dc46d8d4501fa005c2738e5492bb209c3cf8041127a16ba44ec21d05de099a249c0ef00f213d49f841138222209c3cf839f008221f40898337113a4534077818f00f2277c24984f5048e1dba2d7c4f70b5e14ba49ec111104e1e7c1cf804110fa13342bf80370f0a0bec1298eee91b736d426d8b1a91ab15fc427482782260e7c02082fb0f6244c489981c7117247640f688d5006e133402087b10b72209c29748d5873e010407887b10b72209c0f6852f0afe0bec427826705ba08b2463ce750cca304245cc89d04ce124c1a5822c913b020c03f82ef04ce34d4249486b873e010474185330a6206bc2bb8867a3b2161c0334827873e010417d82672266071c41384ff1c5e03c410d914d09e6207227fc22d010601fc27f4827860a0bfc116807f01f9207601b87bd81fa07b410b826489ff13fc00b80fc8f0b03bc0d48e668ec713d44e1474990b6215c726821f226d1d06172842d1fd51c5e38f87910e991b3606b86cd0c4a137450a8e6903ea1b5237ecef70dd91b562e185c513fd1b3637e86cd0dc2035c1c38d5b24960cc43a481710bd91b363108c1f180a1b345a686d50dad1bf617f86e08daf21cc61846d597c618643d080d70e3e1b543a6874f09ae07d48f889ff0b8a392c38f87a1204643b403083870662058c05880f525da094c04181a31e591b568768bcf03421b8c3d080d70f9e1fbc61e92c30daa1d2c9678c131dee19a443b86ed174228241c382ff147e0cc41ee88b48dab018c65784d723e23acc1c393c68d9b435c02386cb81ae0e7431491c1025119d60db82cd05a20f4a169c68b0e9a020c169867510951a2e3a68e8b10aa19d62908f428ca7194486293528ca30e44370464d9b324d4a325cbcf169a34dc9e7461192020fcc234831314ba4a2c2f2c00d1755160e1b783f30cde27c213ac2750f79) (ReplayFast.packedGroup 6 0x3c7dc90730f2a22244778d991fca06944cf88091c962b247f485c105fe375c0598a53114a40743b392a8803706940078795133e198c2ed8d5b070e4e2c17f8fe51b3223bc05390731592006c568803901020ae44c185c110c62294450865d14a637fc7ee4a538bea294c60f8bcf16d630a465f8c3d169a2f8c61b8379034200f4836907094a73c2c4378bf9177e2d6c7cd8c0317fe2ea41bc87d10cd9197694f865d1a01260e2ed83871b323f940d286d910de21f67728c3c8db32fe4601866917ed00e62ed8387001e029c00d8ad10f2a41cc17f80f728260d444098225007213e4047401b8bb60e1c0539073159201143ca8d991fca0bfc33181a5133e06c491891eb284e0bdc43e818f13be118c62186d9223e006c4378ee48037006c5fc40a78bb60e1c6cc8fe505fe1e5433181a5001e267c22f8983150e2954529923123d628e405389de94ab21742e3848d044a0daa529c45f1f4a0bfc1c38d5b14aa04441a88d0114a6089c0c5846294ab2a1c17f8387252e492c2d88acc94a74a3c22f8fa5271623bc17f83870cc60d446808227044a38dc231865b0cb24fdc4508537007212b404787ff239a30d484c8c8f2509260e0d285db070e366422f8fa51fca0bfc3ca8663001e267c9a18ca91472294c3ca81a50cc6176c1c382ff1b32117c7d2899f268632a451c800f0cb6196442b88a1287a29541a882251306005c0d4806520d5295617f8387001e1e5404f89c5044a063c80b409f959a027c4c14a5385fe0e1c75c8e37202e34041129369002e3ab251cc74923d6196c32f85990249176e2ed93fb1c9522ee8458b9e8037198c601866917ee4b3482c801a8bb7198c0d285db1176392c9128a39289d2946644815908ae164c1164a39801a28e2526c729094a3de251cc669146d22ee0078795133e366486989190c4a1ddc42c8a3908320ca445d8c5d283e15dc2f54a3992321ddc42d885911921fdc3f687f501ae17ac02e801909c528de5c9887717ed176e0d28e4b0cc60034486845f1126176a514c8711725289e39388091499289698c88af1bd61f3c60c87271012228c015876d067a1f1237bc301123222646ec840911861fb48cb81650ded056e4fe8c0317f649c45f28bd302b64c6a210d2c304f22f3c5dc91231a9233fa0d2c79512464e2c6df81a500321ca472589230f2a20443b6822905b603ec20688ea834b1e544918dbf133e221c31581a5015713ec0ed8083015506963ca89231b7e4e2c21081a51c961e5440892bb04521dc20d2c79512464e2c6df84211ef2215c4cf81a51022322447387710da60b6c22e44218f2a1cac210876a94073e04764925493773ba45cf49b79d8e30f249ecc0918221f4460648d5a1a2174c219cbe10992309a210c811034b1e54491938b1c9501ce5c984331781003e03981bb10221e5400787171db501ce039871f0f2a003c0fa875106064fbc68e8019133e221c28881db09f602ae409815880e7003c3ca8edb070e436a007c71f0f2a003c00b80ab1246235449e8d5b070e0bfc91880731e5a088451284a509f2089c31a80470e9a10840d28a7680e702ac491800f105a01ca49ed0db01552356055890d001e1c7c3ca93f31ff6135c2e180670e9a39a406b88830bd6024c19881bd85fe392a055c00f0e3e1e544cf938b1b7e221c05584f509f206f43108f4301f61a540ac48d3967a2fe44a08bbe837b1c7c3ca938b037a1db434ac8111c9506f600787951b7e4e2c05584f50202221c31a871f04521da416d80fb081a23ac7254145980623d45df400f8e3e1e54a25830527de003c9c58887015606f4312862b028906f60ed84fb01f608a483a41458f2a1c7ca25830527de003c9c580ab110e040431a851701f608a44fc8e4a81f7119466240ab8e3e385c0dd400f8e3e1e54a25830527de4fcc4cf8919124603ec4318ad5014a02ac0078a7700ce1d3426d8577028a2354409881509f644220a2c3051ab60e1c31a83310d2a4fe4211400f924624643ca871f289603ec56a830510c6172422f890d1dee02ac05288ef27de267c031800f03761dbc5018a0f0ffe205441682290e9a0e1c9fc8d011be61384198842915620f740a288d314a2294c3af89430dda06f44db8bbd03422cea0decb4b16d22f347d58bb6828b30f45e78c13127a2daa007c92312321e5438f944b01f62b5418288630b92243405780ab014a4fbc4cf8145001e1da434a81bd06661c5e1c38e4a8d2b0e7454386951dd906f6352871f037a05cc193898f0c6a295c1138e4a828b248c48c87950e3e512c07d830510c6172448680ab27de1ccc4cf83130eae020403f84fb156205141148d5b27f2340428884290e2e1f3c4dd886f18062cf45df8bf916b62ea41bc866c937730f45e78c1f182647dc49ecb4d17720de42c441458e3e1e543b6882d0e9a144449e40fb921a1c7c3ca944b10b203ec0a289bb01ea392a0a2c0fb00fe020442c890d12321c7c3ca944b060a4fbc9f98a7700ce1d3426d857109f637a43b7822927f2051445340fb8e3e1e54a25830527de4fcc4cf8a0f001e03ec53b80670e9a136c91f8e3d143f020c0db400f8eda41d440a800e941f06ec409819e81f71e5438f944b0196018c42c890d12320c149f78769141e0e1c1ce822901f6020c85a80b1027a04fc2aa88a70fc21f1a507c7690196018c42c890d1232)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ea43a684a515d248ba58bc7a921f92c3689f8b0192a21b448a04ad1872e2ae6493888e8fd31c843f4889511821d344f3c57d04191fee6198c3b1136239a3fcc45b12a11a3e18983df062e1a3c9db92b88d5f2f045ae8ef918111a3e9e68bea8c3b246c41a86ae87cb3f6c47385a111d1028648c80a0862b0e1c198411ba09a1d32050c40911322314050811b001a1a3c06e40a18812226446188c50b020c54180801500ba279c0339025014246e202ec06102de017208dc4091132230c4628581062a0c0408d82a914f6019c1f2816f0392017218ac3010812226446188c5062a1fe43fd8165232e07d430e4ab186d612bc3b74aad8342186437844198832230a554c7930e3e1dba54fc6651ea92a4e4498a5892a311fc915442f85f61ec472b43ad825e066421786c901d20eb44a845778aee0194a0f41798f5e05e2547c7951bd111ee312847a88ff357423f886f082527d631587ad13e916de2db8eaa8d331a642f34a558fde318a529c9211d1d29461cd8012947318a485c4a27832203dc5788ca287af05c435643d187ae216c1e84a2597ea19dc61e4a0b85fe46aa4d7c4330b9d0df69e1837d02b1260e07d8465102a33b24bdc2ff072e405c1638225013d212638f8e171e59200602185348d131c4c38d816b012119d61c88e9c8cbb14ec40087b88cb7249c3158e588797024c0b8872d0afa129c1e580668bb7170c26b85eb01261d4a2e5c00d17262f04606880b215d155e589800d1655122635e86b3174200345c944218afa1aaa207cf8d210106be3108fee82b7004c1ce839b070e006c0d2800f0f2a267c0ad81af182a307c5ca8a251c6a103c52385f50d621d7c43b88d2835f06bc3588267081f004c1cd8387034a1e544cf890d1c6a204425988eb10ae1f2444f8fdb078601fc0ac851727860df617e8065036d099e38b8012835f004c1c38e4b035e00345fb8795133e003c0d2801b00260e740d782671c6a17d4408890d0736398c3e7884d109616943748a09131222cc1ee86430c8a14dc095807506fa0c0444f83d9054619d203ac89b00e9099e71a85f5148e1d7c46941af80260e741c381af10ee2cca0d7c013070e1e544cf942f0c06056c009839b070e006c0d28795133e06843768a09147e33fc43b8ba117122434408889f257629446d6415b80260e1c01c40fd80c21aaa01cc8cb1c95004e0d28fe501fa3bdc0d28fe5002603f44ff80391e6a2fd201ccfe5035e36640d280fd239e1e544cf800f0036004c4ff888911de00e454384210d7a056a01ccd991fca069407e91cf0f2a267c00d8fb9002606bc4ff888911de18d413386bd179e2ee467f8a4313da00e2133c1a51f72004c31a8d991fca03f48e78795133e006c0d789ff0d6222244778c05177e2ea459e8fb306c60de45c88b5b05fe32a4918821f0e9247ac393872923a24bda01cc795133e069400d8fb91fca366400980fd035e27fc358888911de17d435e91130ba22f3c5a684b90166068443b8ba105fe00e49258ca926860cc437892090562469c2d28a390cb2196c20794471142155a0d7c0fd00263f940d281959f4a3bda07ec013035e2f940d781a517f21e544cf81a51b3222244778013035e03f44f68a4326361e544cf800f034a006c7dc8fe51b3222244778013035e300c4f68a4311660f742fa8301032a0cc20ded347179106564f68a4319aa28245fd88d3265203440638bff032a06f207ec795133e003c0d2801b1f72366444488ef002606bc60185f517f6099c1808fa50b9e03f426480b317a60cc454383dd1b8e234a133d31b148e1d7c0ad8a8711a506fe5e28b4327a63a420d7cd991fca47340d78a87001e36640098795111223bc7f2801b034a267c4bd886f17ea09e42108e331f4a27a44f68c131302290c32188af0a6e1f3c51389b6837b37a440488a315261a2454141af9fca06944bd8795133e3f940df8fe51c961e5400d8fe51b323ee42fa888911de473401c86ed03424f9201cc2ff034a3ee40098635001e1e5444488ef0bea3f9400d8a0b141227b451f8cff10de30a45fa8bb91bd6174461b80b30e4e202465e88a30912492c918884880273f94725801320e62b240228fb90f2a222447785f51b323f9400d81a5001e267c17f9231043e1d248f5885d0e4e1ca4133866710761dc49d78e071dee447c4ff803910de234c5ff8a09147e197201ccbcf169a304c4db81a1035d004e7f281a513fe1e544cf800f034a006c7dc8fe5111223bc8398ac90026392c17f8ef70bea06f45fd8bbf16b63e6c5e988d306f200f40d08787007106f63ca899f1fca06f40dfc86f179d06f63ca800f034a006c7dc8fe5111223bc8398ac90026392c77b85f510de0bfc5b58cbf169a2f8c1bc81a1007a1bb401cca0b12de26bc9af810a80273ee483987951fca069400780390b96204c40a81bf0032004c0de85da8cbb2fec6f58c028bb72b4456685df0cba392a0dfcad1037e217c39594071c9506fe5648ad1289606fc1b545cb8b822b4456485db014e1db43b5944b26ae4ebc27d830322560cbc0408333114a172c2ef86588bb7170400c8729011e1db425284f9259e176c116898310b60c048bf49838b822b446eb88630bbe229494186588bb72b4403f822905fe19742ef8dd68073003c5688ac90f2a00e49ba80a7287a4d8a053c72b05724b1c03e91ca8073) (q (ReplayFast.packedGroup 6 0x143c79f49318e3e1e543f7874f1232333c4cf8d3b22f6016c40a8c4f0f65187638f87950fde1d3c3a68ca31232016c0d28d99074e1ecc11292d903fe129415882ab0376232430e88548dab1b4436a491d8e3e3d1c44483a71ee6212496c84f9247d20ee2d0822c90671294424480d921e221a3a2c7210fc23cba36ac6d312a119f6187807885ef13ec0ed8d4085e30e9483942658b3a06444a8426185ee3df433e82530722478a129c21f0f3239348f5818f226e094c4ef872b0ee203c413081db008a0a04102826484c3087c3cc877123a22544178942704c2146c9f4884e8cfb0e0c00991e285ef087c3cc872905ee0e0c17f913703610bde9168799043e1ca43b68c990ede13d400c82f70cfa11445dc8b8717c632f4a0c866b0722223461e89b711de20ec7828d391486011431488268cfb2e1c3cc821f0e521db464c8353169a48b414d94190cd6248c9bf4353871e355217bc21f0f320bec1c480ef088e0bdc02291bd06a50dde00c872b06d50a6e3d7837701fe50643358efb072230f44778925124601145e78c1f07e6068414d8c2908ee32f469c8c3705c636748708478853719ac4918925179e50643d78391111a30142fa80ff1df60114a1388ef06ee0a6c80986d68537307c0d08c3d07e63bec5f181f903de1b5433e867b05351b5660f88b31486291c4d8875f0dda3bdc8e2874485371b5460f81a1187a0fcc5958aeb154a198c7728745136a34a44d8875f138e290c35d8e9908f210a415f880d17723dac85f89570536252a406c8a5060e34546398cd70c36310a3a2c1d90b8232ac18f8bb91c5a02cc6f287450bd50dde1bb835d06de30ec5d08bcf124a19aa3e0ce1d1e8d1ece83a876f06d648fc7fa46eb906a20cc38e81870e251936406880f12a116ae3c78dc10eb115d60c2818306a9130649884c1129915763e287cd0aea15521f8c8e511ce387c0c9895084230fcc82e41958712297a099c0d302e2179a073d1e112321a846ec400b8f66002c5fa86251959002e328864d0f6604cc0058ef701ce43e45e741338f660e6c6cb40e788d2039c9a987b3001604cc48c8e6a8267304c60f86650b9a484c3e086e08017246c00540e78b9a0bbc56288ef1236307c00992130cca193460940e398ae47aa01fcfa50d4a24647d286a52832513c4ec8fa50cc61a940508211032a1ebca0c822f140e423ca1880e317262db4599891d268202fc96a81a11c6a27a44f98cd50c6a26044ba8a090a02296408586eb007e15745cd40e38cc63e9435280a12862423c1d8939110ee2fdc5bb8b3d206a02fc0d08d1713d227cc9d1898112ea083c71a904b02160fc431a80e301ce140401f894712ee04cc322455d92922794321855d0a7616aa52cc8990fc6202c461884b0b724782503cfa51a4e1a924eccfa50d4a5064730491d96da2ccc9d38ba0832b1ac47d286a51132065459288e905be115c684895084233e9435283a1080639b448e85810d4e05ac108489d9ace2fea066c0cd00f1219e17f904706622b340f8842290730bfc1c38ef100fe063c11590168f7f1c7c657874f0afe3aca0dcd30b03711c56727918d0f8d185e226844b12a1181e489885922f918162e285c300f221742ebc4dd153512de3028c011692181c5ef417b8bf617d438f8ffb0f1a4fcc033817b0e1612dc30b417b8f1a17ec2e285c302f601e46008b4903ea181c65784dd17bd17260c187148b8f1d3c3a681fd09be019a25bc0d70d36179a0bdc5c50b8601e430281f502f50cb61598200864b1bcca1f407d8f2601f217ac7270aea46343df4025804a2a420aec5c90b8e01e203ec71f235501ee03e815d0afe160417a839500f608640f682f78f32332217ac0cf0b8a17aa03dc07b00fa05742bf8575072a01e439485c32602281c06a832d008a1e6449742bb857606c203dc07d072a0cc419780cf03da01e43cc82f480f301e403d42f5872a01f481f815d0afe16042ba87290b864c0425b85e3008a13e444e8951072a004c2eb863a82bb0e5477591d9107101f61ca885f06060c143cc944b05ea01f40ae84d70afe40f443380d5064a27620aec799060a0c0c42f944b10c20e5417d815d0aea160498085eb01aa0c94952415d80fa1e6417a8b1b05f640f4182830310be512c430839523b2219c03380d505ee011427a93010ed64654416815c80fb216c52c407b80fa01ec4a8415d893a06140ae42f59a460c94181886101ae03540678727072a512c4ec8ce700ce0bd4134804509ea4c043dfc7bf0ed527662bf84cf00ce01144ec4ce78e4e35ec430857519ce12dc9808769008a0992691c7270f3234dc6bd91ad1a45281e1ca8331140e024c2bf85ea9a6f21842e285c324d607b4a254d23940e20246734d1ba31a37a268cc27922452a0e404806300ca1f94427856f150533d6450813b0cbd33a6450924c95072a0c67487c699db1f942dd884a99d31d0c6494cbd843e1e646494cb186b61cfa654c79507462222651c62f1969326e5f8866f181d326640a881312a1324e3939004991f2cf45ad8bd317ca22b45fd4a838e4e228c5414c8b9222333a63bc52d112623da636c8590bc6179c26c8c6981ae019a62dc85b26160242629c7ef220d313e0e382288d3303543118698986b2f3c0068bc091c7116422d88e312a12ece4c08a3c965b50443d482870e3e48c4416885f1fa6) (ReplayFast.packedGroup 6 0x221c44481cf01be1fb401f88c5082e1ddc6ec87cf041a156434e862f0726029c5c38c2917722f3c9218be28d3b083448c83a70c6a510434acd0b022a14943fc45599232222446585590d170e4c72545599232222401f88c507ba1ddc0e780df041a0c1446587ed082e37643e78f0b06ae15644378bd28ab315642a691710e7e3d5c5d34559965e2d645ad90a3169d153659b8b71115a2ef2182c919110e073c06f87ed007e231420b87771bb21f3c10686250a9a073c48c803f0eee222406f87ed118a105c4438629074e188431283571bf61fdc3e7820d0ab22fec6148525036e0c141be881115f115662ac8b6b16b614940db830506fa20444398b628ab31ddc2ac8b8716ee14940db830506fa20448b34559918a0f746ec81e70d160c5c2ac89b3177631c43c387368d172ee45d48525036e0c141be887310222ec22acc1e7118a0f7418b8ccd1d6e079c39d8f5709722f8c5ed85eb0a4a2044027885d0de60df22a6d35522e23c244378ba9177e3d5c5e9440b93622af2058c0b100f1073e48c866b1c96246401f8dd90cd6037c3f688c502d2105c0e780a6861f21dc5bb41cf839e337c64441cf8daa103470d41158e1e1b5464140a792320f940e7405d971215345d3403f81be1fdc3f1820d1232296c53d805d1062029c4738b250142222424182d1045a06dc01f866b07c9029e48c80a701eb19ac72540a788ee083406f87e30fee296c53d805d10621fb40b2866312323c6c869826706ae123c0db82d1059a11944d2885d10be1ca4053811501e9017648c888900ba0e4472580df0fc61fdc1068a5b00ba24644448391060a073e18880a102d7204483d40a191ce064c592405d80ba2464444820d01be1f8c3fb8a5b0142073c182830f276605ac188c951045a2064644416b8fee29ec3f187ed02d605943498a5b0126198c3e78311074e040c22d8c8311ce1ac43ff840b1bf212345d38521891a2dbc5a98bad17562cd474f8cdd20691236439848b96ee2d6c75b8bbe88172a5458e8adb181630ac5d893e1191a26b2188c44d09310c3e48c80a1110e222406f87f714f608343f18a5b0c6a0e4c83d43059d1a34220e7c0a108ed043e59b8b55115a2eea050c0df0fc61fdc04987ed02ca246444480a1039e3c1c667805d110e29ec1068a5b0cc618d408782b98a4a20440278a7d12a209660c988e6821f0d5c07ac10f1e1500de07a8036821f27fc7868259021e21bc5bb913516790966a018b86839f0c1c1ea845107b23e4c1a08c9903aa1db2087cb55169e2d4c5978b59086223ec7b840a180ba2464444888701be1fb40b581650fee29ec349820d0fc6296c04980a1074e126431a869510a6145c76a87710e560d7a050c88711123dcc087885f10c2028419d830f1ef201e427c86952785043e08780190e52218c2578f78821f0bdc087885d0e56045403c410f90c62c147bc40a190be499c17b836b0ed60b74854405d9232221c44480df0fee29ec349820d0fc6296c04987ed0fea267c1c380a11c4a040408783e50c6a01742ac885f10c20c0c182807920f62934980410f84ce485a02ed19700ba072c87440df81be246446088c302e22224443825900ce317400191e1055a215438293a50c62189428b861d26a61dbc08781cf10c6123464b8db7074d073e19f81cf0621043e0068fcd1c95037e48c88c1118605c442e888704b2019c62e91e1055a21544268e8b0e0a4e9431280df0a2e18749a98de91932205415c8fbf021d096648c888902e201949bd869d0d4215e4245941f007e389420e420d92321e843f7820d0816215c44488c1118605c4156848b00ce15f42bc8e0f04b2507a205c7ef0f4224643a685210816221a290c9e71181102e205820d0f421fbc3a789191126222412c82d3091f0e34725440b841a1e843f7874f05561d3448c8621091e232448f888904b2122c0ff941f00323d32106c7ef0f422464426820d102a206423b420d8fde24643d08e8b109a21543f4820d10ae1c7c44388c110521c149bd800d274a189430e420d8fde24643d08e8b109a21543f4874d1a5a0834449891f110e20a4290868b0c421c14205483d85ba0b3c42642d38d160b4c3a74703913e244469946ff836a24a424e46f980fe2b7a30ac7a31ca506e60c181b8865b0bfc224834d065a1b5447581c5102e432c11581ad038e126c30a90f1107a1a5c38c432d88920ecc17f82f3150224c416484950e061bfc0b486f9189a289c53b832d20850ffe29283fe95370bcc225849a94f3224c9984a59947e2624459864507ba04ac1e84a0796ca1f445b0493185e635c21ffc095267e0ffa36ec39925cd0ffe368895082372ddc77f86bd001a2e1a078c0f107fe046c03c46db960a1b7234fc193045918764608f3b1185102e205869f12321e8444488870fde215c3a6874f1132232471c86db09c21874252824915511a7e48c89310b55102e3d089190fde2304461840b000610542be85791c1e1d34683872503fd102e3f78919118623043d08a070d3e102c8f0803f2841281e3f78919118205c43d08e39083a0834158872319d6383a169c2d313cb0aac0db491f98a61fbc87689190f42221c9f9891f0d160b4c0db49df8e3e29e24ecc1b7109d25de181830500f1252640b895081a303444a4491f923e123ca0f88c90b7631724a4c3850661032e0658078928f))) (q (ReplayFast.packedGroup 6 0x190c0a984a118bd24763c78f070eb24ee43c7871f1eea18a4080891d1e6e1eca621c6310f36223a5d8c62911152d961f98dce964b340c18b4b1d83260f0a58dc66915792b7e44d929a957b0fcc7138aa799962b0254ac66509921e1c6b24a7d83b2404a354c5c1238a178c2f38aa709b21aa2513c0d520c927fe31289c093cf03744dec62102ed2696528885492ab2d041ae8b9481df0ddc077485581ba0bc410e8625008a1e7442a8377112e246248fcc990ee108169f4820500ca4e9244bc79d0722225a42ac21f1231073e0e78b3316da0dbc5c54489972a12245c84815979e2e1c4db8c5485db229417644638b6614ca10ec00d01c743141c88e4a81bb4d4c42a83a5158a34ec42a83a526a61e7400680dd102a087448c80e31a22118c42f8e4c843b1e74041821d1c86462a48cc00d1c95205669d885526a6003406e88151932392c071c3a50f3a003410f82950e9203cc1a980e31c6e3b0a42acd3b10a922fe042870d0c69225e80988bf1a71215642a93530f3a003444b80451c9623ee1c8821f202634e41bb88bf8556081244bd353001a00e444b88ef00b64b0a44bc03910aa225c9a9800d01ba22fc3158cb4918b1db41278852917f401c44c8f0d10de2fe45df8df716ed22664378b3c912f0034329862b26fd2156528935290530e44862481d96f630545eb8cb11729037e43880df172d1fde1cd8c488fd30e9417740a991d234fc05487d388ae25423dece7520aa2ca23bbd37d179d1c5e5d38b35174a2d4c4568bae852b218442e82948e1f1bdc59b945f16611bde37b837306de2d5237bcb7106f22d3a350cb8516d222b4613469d977a2cdc5dd8613098d19264c58bf286372fb418d8bda8c2f2ef45e18f51166d13be5e68b4b173e2e1460e8bf3269a2eda263cbbd166e2dc43248bc0875b04e41ed420d902e185a0e7d391270a2dc202acbcd177a2f0c9618054829714ec8ee403f8e4e007c40d8dd3032608b41f28ed90b3a36e201cc0390f2a00fc0a58a9308ed052e0a580390f2a49ca073cb350c322eb204cc86d16d500fe0a580390f2a026401f9272813300e43ca91d7029600e43ca927301ce00e43ca80990acd04564398bf681331a8434e8919039e3c8c01c87950f5e1dd410684771126149408a820b01324c9a105d3d116fd026623b83ad10e62efc5428b0f15962d6c59e848b17f20de401e8ef903ce1f3c30c81a1136626d46318c7119fa25cc53d8739097a3b445508109052e131c10580990176317a1d6cb63168a2f1c5fe929d182e00f40f383ad136626b43598c7119fa26e44c08739220213bc7e184c705ca4b2208acd0b0ff2045234ec91900721e546c4889308ed148659784c9103909f61a7834d1d5a0054115414b807248dc0a580390f2a1ebc48c8893278a073c9b090af07fe28bc40b8124829700e43ca907b0a42224c01c89190a4a052c8758d090ff1052e29088931232149413e814b0d42173401c87ad0f2a1ebc10686d50c6a34c418d8873046909f60a585cd00721eb43ca87af041a1bdc9c4823482971484449891902961a740e7414b8d4200e43d687950f5e083413e831b10e62fec0a58ba886372dfc6108bc716c60c6c5d8427d8a42173401c879504fa41ea350c0390f5a1e5430ecbdb10e62f4a13ec893123233bc3bb839d194a039c01c87af05fe149445f81b70c3a15e4428881706224b0413e469d8a820e4c1838453069e06448f6468f8c5e265a345c2b9179d192e87b8c288acf2fdc2acc8731815148691b8038839f00e43ca907a8297052c5df40e780721e549a940df96da2d445c78b33115a2e3201fc9191132039c5304039923200fc06f866b0072073a06fc03f11262464444871701bd123e8b28b7681bf00fc48c88931112123c06f41cf91261b8206fc919007e221c06f86290c4218942fa820d1132224c785852110de2ea45fc8b3d16ee2efc0e78b5a8a43225444c8893237e2f8c5528aeb16562e1c60f8c05186e2ee45a68bcf16d61e1c1d6803d03423be47ab81e7136626d43e98cfd137225cc88084ef05ca130e2498c5081bf246401f888911261a2c06f448d9726105e43a8c0a839f3be46978fca81bf037c48c803f11120d5c4438893041a18d40e78417170e30145a68bf504f251048168cf70f7a2f3a20bc03f1232224c07a81cf01be0834182c86f046b323c5bb41cf807e037c48c88870c6a22244498387034a485a06fc919007e22244498717007e2464834888906ae225c449820d01ea037c8df8b871852307c5a68b6b09862fd206fc3570469029e81a8b3c807f246406f87ed007e37643bb88c5082e221c18280a720d218c40e788cb1e1a21bc5bb8ba917f22cf49d19373177d0ae64378bbe846b232c785917111964d54786886f03ce2fdc5fc8a9f1679073e0e78919007e1ddc44480df0fda231420b8887014e18c41d39069060a17d41ab83dd1bb205443fb87e30f9e083411a800d0a4a06dc15c9327091a2cdc5e18b7116aa2ef45e084c383ce2a7a246c48d174e14845d8448d898612345bf44c38d1e26d467084c3165e2d745af903516b1130e75b81e7182e302c5a28a9f17d908d65528aeb16562e1c6148c1f180a30dc5dc8b4d179e2dac5fa936f279e079c325935d09e602fc0d085670cca26b44da80e501d2130c4de827b12e6357c139810b046a2552053c3051232) (q (ReplayFast.packedGroup 6 0x30aa5d4cba5140e2e241bf9277124a0d5c78d932697032e045be4ba7914e218a5d2cb6916960dfc93b8373170a0d5c5d1c01324912e265a387d1168506ce49491d9092e12540d982f900cd2dbe36a88ea96a71f3c89e8b53122a204442585930b22066c42b876a96a71e5459ac14f24ed2ae63cb85b31095036648a80d8955b20443c68f5f122a11b6110883d189d0ff61fe830118b20e042208a5f069a29fc1e882d5039a0a4c2364a7f94fe062400a4a7fa50e062400b4a7d922e35ba53ac6f50bc6143c91f49378afa138a3bed13706991c5e649853f0e8518461f990d48bcb0e4c56242a5817e1ef2118c38d157104163ce9231054a4e5c18482ff008a225a073c5990d3d01760738b351c8a01748eb87951e062e22073cd9d174601748eb8cb50209017611880e700ba24dc3188b350c562eb45d391d70f2a04145d1899f16de3d444f9820f20b634ec69c8b88846301743188b350c5604142f28ba280bb475c0738ba500ba18bc5d48231175e130c48e890d1abd130e49285aa84632eb401c8bb723ae1e540738ba70992444c4f68a4309860e8c11844c3975a00e45db893723ae2e8c6a0815b24f1017601c8bb701ce2e9c49b91d7166a011426181a516de2ea481489f3041e184438b870d17463ffc1088a7d00b918468eb84c3034a2dbc49b8b3501ce2e9c5d4902913da290c4f9820f00722edc2f28ba31ffe084445b81d90b1517968078e468987039c31a4105975a00e45db80e7174e475c6a0815b1bee2dba073c93723ae29d457f8abb1b262dbc6cb8b351b3a2e8c1b785e516a600e45db8fff1af62eb46a081a10c22290c5238a4912de1d7c4a18a7f1d320b9407385f50c4a1bc43768ba50b52124c08240e79b3a2e8c2f28b531b2e2cd46c98b6f06de475c6bd8bad1a8200e45db8fff126e1844524894314fe0b9474c8a470ebe290c4b781a100861df43c78a7515fe2aec71a8bb9086e280c5d280e7155a3e742d484c29407264426e8fa9108240ea2f2c03923ae1df43c78d9d1746365c59a8d9316de24dc5db8fff1b3e2eb46a081a10c22291c524875f12863a6450185f50dda2ea435e86b30bc9280e4148e351405367e6bd91d68efb475c6bd8d9d1b2600e45db8fff1b3e2dbc6cb8b35174624dc8eb8bad1a82184452489431d321df477d8e7114051df65db877d175d31ce3938c729b3f364c8ac8d9716de2cd46ce8ba306de367c1078039176e3ffc18b4d9f949200e46ce8ba31b262dbc49b91d7176e40643088bb9175a1e543108e3499a318846684d9da3ae1e5482d8e469b2f475c6cb8d99872641ca50ac0b3164a076450a4d978c52475c6cb88ef1321365e6cb89251e39365e8eb82f116a6364c5b78b890c5224dc5d18039176e0d844388baf17721e3c71a4d93a3ae06946c983971746475c5d68d410072056c5db4d938026475a6c8c3870025362e1c382ff069a32dc0c791869aff0bfc90e88630e5201e25d5c18f01ed24de8eb8937174e2eac6bdc62119692eae5d68039176e19a45d5800d177221bc5d44d738c5241da6b8c6251e3135960e381fe9337266c50c42a585860a9205bc0e5016e358e2e9911b020d24de5d489370cde2eac0068d5f90de2ee26aec7a712653566580882299671e846594d578c524282505ca0b268a3b6c6aac72300f13516486866a9a83240449b4d39a2b250a269bc90f20d124de01c8bb68997132c9f648558c5222323becba51486053c5da89ed0dc61ccc42a8bab0cd21df470a80e705e22e9a42ac00d10aa2ee465e8ebc8efb290c0a78bb5148e1d7c4f686691c2a2e9c1788b3503421df437647938bf2358a2f2c5e517711df63598ba883070bec48a844907661e4c49b81830ef91e4e224838909291a56449869480771e4c01d8d7e9a6b13248194d338daa23a2697c01f11363f6c58e8dd289831cdc39a81e1098134b6394872b24d9200e401806692ff42fc4bf92e29a4f216442b84d12601200e40180c8826f00dc09b80b09a47241444988e69a2b053443149cf939e17420a9c02102a533260a68cc8875720241d5480f901e46d2685c9011fc521ae1ac886a949b00645264d0792ee4da2108c36f0421194e00686528303206c0c04d03828638a262bc15d1d11075e18181d68fef170462b45c586061fda068c2ff01a1101e180840680ef01dc1864075903601d2185c5c31f210b0e16180ce829b170c18540cf8612053203cc0cf00f104f609e8078826f04dc03c4143828601e2062c0c500f103260648078818f031c03c4149829201e2057c0af00f1029605280788617171403c414d861601e204bc09700f1005e00b814c802b00540a640f7802a03da28ccb690a322f8267bc45b1a6933ae5ae866f16b11a6e069869b09ba17b2673cc11183a1acc6014cdf90e62f6a66ec30d19ad0ed6a0b83b517d1332696c84a91e8d32c644d8911227e23944748821089a11fa656cc1d179a06845a54ca592223302580c89b2286116c5804c97885616220ebc1f503ad208e487889b11d2239c41186d4991f2fcc5f38ba716762ef42c48be895ab2b547578078942328445f64a25944a307a639c8a11f9a3f1c03c467d8cee3d42073c0e7174904fe09f8078861b0c3433e4c5f90be0d440e88ef081e303c47784c5781a61a442f34c5381aa411a624c8a31bc92d96097895886c30d845b241538c8a) (ReplayFast.packedGroup 6 0x2ccc55b8a7115f62e6c5cb8597045e1ebc1cd8b6d04ea1e145ca427587e624040d087d518aa290c5228a49142626c47c68a2112861cd48dd81e11d320ba423c89a713520afc4ce892d098212846c78274886b41ec7f28e4a843b08743ba84350c4a223221ac21d172e2e343bc90db1ad908765c58b970c962ccc2cb86eb043a2e343bc8b991af626945ca8b93120218640d086691cc6291c3af84890dd908763258b970dd639c43128ba1043a2644765421d8b2e0e6c5b68b8b190e29244a188f50a020fcc5998923172a3a644368435086e08bc55b8afb17362e5c43c8b990f16087450d8b93100a255c29d8c908dd71dd41d38b510f0e1dec5c68b990c4a221c477815a8c97165c07f8099172e192c73890bd17422e2c3758949074a0e745a88ae107e62a9c6434949a0e62e6451c877b16a11bae85e8b8b1ce22e8447a93dd01fe0e941ce8b5121062b82325c099172e18a407f8597171a192c1d183a5073a2e2c5a88ae10f0e3d5c81083f32106017452188ef120223d445b81eb172a298c443866313b64aec37589488c9702648399078813318a41c98f2312ca41cc44693dd121a1ebc0238ba922d602645e3886d179d02662cb864b1e4623bc3148393111a1dd4841809916c528ce1c2903e93eb402445949f192464d624ddc65b0e19240e8cd8da282030404615473d872a0bec22483ff12060bfc53e8b6f069a06b4519459793e204064548597137604044088d5e820322a42cb89bb0202357a0f5c62913210406454814f24ee1e543e7800d121a24f442589f50e7a2c1402e81eb17023f940808a9f17112c16486889f0152164c1f84a9f86ae22a40a792770f2a165c4dd81eb1702267c64b92aa93eb22a40a79277121a003449e8d7b034a276c6538b8106f6017433783e919463c6c66c8b8893b7244c39fc89f1c3e1b4e36a88e48b7f1b4c62c459791520dec13f8b048a671e6466d82fb0a361ca471e44e78b3a165c32b427f84fe22a43e784e708b2116c4a88b350f2a35bc4868f8f0f9109fe273827f0a021f3c29985bf0f2a35bc48687c91096213442b859d081a119466d8a9e8a6722a427388eb121a2cd228dc799043e1dc2273c37b1152146a13fc5bf09ce204c5ee85b309ee1f3c55c827f0f2e36444ed89250bca2e0439e92ab1712010c6fb85330c4a329a273cbdd06f61e5c45484e709ea1cfa4edc9f516a6010a273cbdd13b6139a611c14307a12d4e4918a078726310a4edc5e50b7f22a459a44e797ba22a45c484e7166a0dec39e88a91b222e042df8e71160916fe0f5805d1152329c33b867d13da290c4378e27136e036495544e784fe010c3e788a90b7a16fc0a7927713b618ac4918d7b12a240ec0c38d7709cd16fe13f804311522cd42de862b124635ec81d85bf0e251cfe047851b90222c1213fc8a90f9e01441c88b3480a3087c8e882c30f2e39348f5818f12a23264168942700a2146c42741eb83d61e544f841eb83d64aac5a983130dc609fc5c48d970e7e27c213fc8a906f62c141d190fc83d722a45a9827f140e0fa437189011b0e24f43348a5d164a290c51e8023053a079c0ee89b11302308c56b8b190fae350465381eb0a7a3c443214d419b3a35043148e351b2d36763718b5313e20c4c5c4873f1b2d27c64f8837a9a832d4c50383e9115209fc4808d87127a19a459281e70f2a35026c3c8a9001a361a615cc210fa230aa6cbc8a91b0d2d4e4548b531b0f26dc437837a96a722a41bd88771a8a26ea4f8caf90fa221cc615473f921a1cf4454800d127a19a45c083e904fe1f3c3ca873f1022212c426876b0eda0b3c2c8837b13e221dc65389bb1ce22a7e82d837c8e7f00e413f87951b0e309c5b48c1d1c621cfc54f88550c520e4c46d4a9f9b0e00e442b87cf153e24347f28cf11ade2d4c1d34a9f80722c14601473f8072300c5c28c2717e61cfc5a58a9f18220034582473f80721cfc5e68d93924a32a239fc03917e62e141ef873f17c24ecc2f28e4a9b0f0dec3e7871f10ae00e443b89bb160a35be3ca890d28ca20442598cf11096116c2c98ede9abf21c44db4d41984221cc1bd4ba7925232648528ba69a730e3452f4c59889a07125d3cc9912a20bcc4264ba59932213a39ec73d18292e8e3ec87d128552c1643789b68e7b1f4460c427f84fe2cd21fec62d0e790dee5ff87d117f509fe5d1837b174a0d5c009907b124a004c4b28f2326a60ff413f8b05174e044494b8d4d114e112480b4ba787fa0bfc1d98c5f174d09fe17f93a904fd2e8e5d18a0706f60d5c5c0837524ee249478d8ba3174a0dec5038b8106ea49dc49283571762329c85e8bdd13c24d4c49e866f1a722fec2fc8c589a731f440f384c928762ffa653cbef0fa22faa5eecbdd0fa22f6262ccc5913de31c46c3932698b3173c2649326989f249478d4ba386f62e941ab8c2716d22e8c5c28e3106ea49dc85e8925008e2f845d8878717e610cc6538a1719c22fcc1ab8c030bf2173c2e980b3213e117c437800d18792e8e1ab8ba316692ede222844712a12ebe17f92f086f70d5c5d78b69179a0dec1b6927717462e125d7c357140e2ebc5e2837b06da49dc5c08013264d2ebe50383570fa22f241bd836d24ee2e040098bae975303543148f230d96248c8324ba5974a281c5c4837925562e945c48a0706fe49dc1ab89251e362ea45d7c7d11e02)))) (q (q (ReplayFast.packedGroup 6 0x248c6a18cb328824d6490b40bd924602dc6988eba816f11dc5b58d4317c618bc5a6803d180a17d45fa8039187a2cac5528aeb0f2a099c5c39441017e0dcc38f87b3135220dc4f989ed097225d41078a43016e358c0758ba120b608945e792d907e602f4108849f03b23d9c7af867f0f9e22da4d4cc05170e1ecc81984b9106d207e451873305124f2c40f86d68b371f143e5859b0aa9269e1e98451089e254246dc63122321e9c46d499d933a198c43e85c11fa126761f98359142a36ca4a4c9271d41243e471839105863932385c70b230523e60928354918f00e461e48bf9bde2c74691470b8c4a1c2c26e814d038e32ba445c39310a921ee488940121f920de3a881c71e8d20d62ce8dee82ff03a40bf482b978219a45e646cb873a18a43658a26904735fc94b480d87d243723eac78f1e4d1f4e05983dd06291f463ca905a8ef320243e247539f6e231a2edc5db03fa2b942f4833109ae25da2edc3330bb60cda061c6b30d7a30d2002c0c3000a4eaa39fc6c50d92256a37cc8a524ae3e92350c7ad1ab51a2685a9175109d19067a387510e9a071c4168cb8862b0bfc18a45db90be176c4bb45758e4a3552205c4d70ea50c6e44f83da85d322941ed42df93060df215bc6d505d109fe1d38b6d1c423f948bb4223881637b20b0c16114fd04060808cb304460694111890f020234c483d42239a6e09fc1118101121e0b7c42d889f1136224c46e880d00ba190440c88170f5e20ac41a883712a21c4c38d81ab035a430c20f848b0aea08ac0e681c7056e466c439831a8c83204413f42df84fe0404487880d0c8223a416f8817106a50dc4a8464184fe206436a4583815e273213fc27f121e040469881a520f50f3643b8b5a84ff0f3413f907a87bf21d45c943cd84fe243c39f8223020235641e6880d11161eb402e8cc10722122c1ef820a89172ff45ff8c030fa2122a1efccc100ba21cc6178bc716c62f6c2cb8f5687af239499186d4879b224c43d80a12646254213fc1011969088e13f8101194a088a13fc101121e0f5c13f845908b61b544a893590b6a1a2213fc3d7121e0f7c5b78bfb04fe089c57c427f921e0f7c5fd8bc504fe2df41eb800d1812348c61383390202239c4458ad90b062fac9ac880d10b621645b7807f06aa461c07b926d0bce17a434b83cc87bf204499343d7972e040465a8e0a84ff243c0808d31044732d4704410187ae06941eb92210faa0174080862b0c5e18842fa890f001a0f7c224845908b61b544a888251a7e37bc42b86eb0e1e1a741119061068232e2111c00d13a223e413f8223104619043508beb181242445be46a18f0e3d5c5ba88bf16f1190659f8b3b16861e1c45f43df8c5e0f7c25dcb3310ee2cf21efc3d71fca0d5c3ca803907be1f5402e86210c5618bc2fa890f001a12ec5c78b8d16da1f4c4568b9689770f5c01c9221289a21dc37c43df87ae1f5408086210c5618bc487906107be3f6c1d3871f0f1e204463d8f2d049248fc65743df8e3e1e3c2258cf911390f5e83d83d717fa18bc59e862117ca00345fb862b17a61f5402e8101085217d448784491ab22efc5ff83df271600e4601866f0f421de21efcacb150a2c3c5bb80bf07be3fc44d689b5198e26046709259077217442e9863f0c8209bc13984ba87af00e4080907b08b2116c4a886d5121e356422487d50c4218ac31785f5001a35142da881711ca05643ba87a1110a0f5c70289490d42337a4a4c94916891a862cb8af909921cd450b8ce1076e173c5088fc119d50f5e42d8bf317c22d2c61386a1143a316c90483d70e31252659f8b3916762d0c5a58b470cde46ca3eac101121e227c22a84570daa31f44a841018faa040247dd37116620d9c5b64223969e2d745ac9091165d067e3d9889d010601fc11192ed033e12947a348bf8cde35a45be90911685227679c87b290472f545b98bd121222ce23c5d16d16dd040644e8949121e17d4310862f0c561e2c02e800d181622fc5bf803914222fb45ed8c2f104623ec5e383e302021e849fa4101984204042648de691f74fec317890f072e0cb483d48bf968a2fb401c8c2f0626424447d8373178e2d8c75088be9293243c4088cf116de23ac3ca88570df603ea47dcc2f17da160c5a2489d90e61e2a402cb3f017e2f9a3e9cb9f16662e4c5c78b51212236fc5b6478b90461884315862f0bea243c0068bd317ee2f9459e878b17fa1f4c33787790f4222241ab87d500ba42449fa8b768fab243c44f92bb1a651f4e01c8c028f17208c48786f91806224c3c2cea31a651be637c805d0c422f940068bf70c562f4c2fa866f0f16165c5fd84c90b9e27b452188b707d21e123c5c6f900ba18bc59e862117ca00345fb85f5121e41841ab90910f0b06945bb47798bea165c44e46f9921e227c0548a2b0da91bae3ce8d108a771c9c1838c49114600ac0a68ee70516299c96989511e3e1182260cd9111f510d6325821d0b5a416c69d843504fb1e54492838d0df2112451784c110b60d3413e822b11d603dc41b909c89834d8485785a1024910d610e923720b508765cb8b9b043a249483c879519f23c6c6b8896916a20d5c5c68b6d17221e1c9798a19041e2b7402e80d91c9109d669292f2843b192c5c58435043a0e9c13a8b951202056c83c4437902e0ba63e988e884eb35ec83d421d886a0d5c10e8b8b0c96) (q (ReplayFast.packedGroup 6 0x23e0069217001a0dfc913871f001a02d43d48547001a2f3c05a871f0f52502c61e800f170e0fcc0788663183e4b0c1fd832317ea194c3289383164a18c40f781d9193a20b465784a5011d0fee006800f016a1c7c3d4940b187a221c3f4938317ea51548e2437f801a489c197cd3b01690c8e8e286910a8505be3d4810c81e300340788b8702de0d5c191814f18764d4c38f90611a7620b45e786eb06b22e82191c00d01e22e1c0b783570cc607f49f681f90d2648348e28c3d23c607be00693ed03f207bc9a989d31f4a418425c88ef05ca290c4f6912283fb1c7c9a9416f816a2dac1ba8c3a81e30d5c006816f04da0cbc0fe81fb0d2602d45b58c3b06d20dfc26184ff0a0e2e845a68093064615f43a688570e3e03c2197c601066e024c9f6416f86ae00340b78c3b00264d4a0b7c16f001a21e419781f503fa07ec0338b6b0b0215f41bf84c3169a0fec3a6432f82de0d5c2cd832f10be29dc9f6459b90f2024c9f6871f0219141e1ab800d09fe3b7404991d9235218049f644ff86ae0cc419b82ff03f62e841b48b6a89e700348f144f182ba229462b8f590cbd130e3c6810c897b3ef4116865687f71c8c06343cb8bce17a41e584e2876f21f44598c3c863f05740b8816d19ea154c05842eba53218241a740c9819217a2172c67f17710afe158816d00cd0af6067886283872edc4bd40bd8c562b4205bc92700b502d605a81c30f4e0af45c380b70c4a137455a86cd1cfa29dc29a8e0f0b721b7a05bc0b7016a070c15e8b87057e28445e7800f00721e9c60f8a2526a602f488c8d5b169a17d40d08ef70fa62c2205ec1c3057a02f45c342bf8f4e267a15ec1c3057a2f3c80786e0857b00e461e81c3016a02dc60f83f3057a28947138a4309e6236c5a642bd807230f460f8901057a26745d042bd956a13744d086250f4e407c50185310a6a16cc42090391ab9070e0e18476846f079c1b689cc83872dac61480e9170e02dc60f81c3179e00e461e8237144a2af211bc0e9170e070c5e78039187a0fcc05b92c316d60db405a879b1852079c3128ac91ae208dc4db88151486284c4d8873b22220c7c25c8ba10166407c27f4237816e070c01c92c3187a2f3c05a879b01d22e1c6148b6b192608dc2e0814d10fa08941b08ba0846f02d43cd8de909ea1c9c05b81c300724b0c61e80e9170e2dac5e7836d1852079c11b805d047a392c639887c846f228c1868862838702d485e8b6b185203a45c381e7016a02dc60f8b4d06e600e423d8c3d222e2fd2074c4771b221b8205ac0b5170e03a49588397002503a605b8039258630f405a8b8702b611da05acb6b17c627445a6803d016e307c60285ff06260dcc05a8bf5288202fc0748bcf0342273c01c8a2481d3301426186d6816b2dac4e88b4d06e62f8c05b8c05016a30dc01c8c3d038630a465f859703ce4bcc50c820f07f603a443b8434838700e44e88b4d17c602dc602823703861f3c53b815101d209168078e4a81d330f45b58373007a307c2ff8b2b154a2bac5e792c303420fcc62a8a43148e29244b7875f1286084435d8475154603a415f82e712ae252c2f88f48846f02d401c8c3d186e2dac4e88b4d06e62f8c01e80b7183e30142ff8b2b154a2bac4c9899919fa28fc4b9875f1396392c8078bcf258606841f98c55042239dc35d847515461f5c3ec80e9057e25620e1c0b50f4200e461e8c3716d627445a6837306262f8c01e80b7183e30145958aa515d6070c52489dd255e30c438f8ffb0faa1ecc7af84b909ae08240e381d90a0e07fc11d829705564e9471e88ef124a283c73b8bcf02ea31541729102838700e461e8b6b13a22d345f180b7183e30145958aeb12ea083c4a18e4b201e2f3c961824508ee0dcc0d0847507e62a8c15f8313007a17fc38f87d5038612e411b850719562512122c9d5041e1e8401c8c3d16d627445a68373062602dc23b871f0faa1ecc7af84d7038e07645458cc903fe32ac155805d1c7a0c3470e8a0f10921be471584511dee21f452c40b5816a231a0e1c78f0f661d3c1049052816b02d4390831316d62f8c4e88b4d007a02dc60f8c050bfe070c1db84f10f421f843a293e7151612e426f85090f0230c440487151bd1070e4da80b50e422dac4e88b4d06e60c4c3f0874527ce076454584d709be32ac02e88a30b36170462486e0816b2dac4e88b4d06e62f8c01e8b2b154a2bac6148cbf03ce00e461e8689142e26644da84bd048a09041fd8209016a3a7c6188795192502d615e87db0fba253c4a989ab05d60fcc05a81c3000d1a265f18c0516d602dc4e88b4d197e13c401e8c1f0bfe0edc28585a514361f3c6028877174211dc39387951012416c6f4884f22da1a240db80650e29286e5b58cbf185211dc5b581e713a22d341b98be3007a1e5464982090482264c6928a3a89e313ac2788a8f186125161f982111d3203a4075894493a3392c4e88925180a285665486d693a302dc4e88a1180724b0a4e8cbcf13a202dc01c8c3d144a11dc3ca8d91170e0fcc5088a43116528465c38be3016e27b441391230e3e12e441b87b293a30e4c83984768bb703542ed49cd87e62c924d4c05d07d2360a3e9c039187a2fd466a8a3f1bee33fc5c3805d1f4a304c86a87d321a119fe02b8b86842306841bc8108817b003c90b40b7816e35ec23b40b7924602dc4c880bd016e) (ReplayFast.packedGroup 6 0x35ec0aa922f000a01546bd85ad1d95016e18988fb16a20d74597400580aa055469483e9000a2f0c492805b182a018c18b806f16be1ebc3358d5712a901be1b9835b16823c8c5ca406383b2079c2798b5e80b70554002805b178500160aa8a3f11e642fc3e780050e66018c0ec8f5f0a0d018e0028a3f07d223cc459866314ba01540aa8d29062e0c74059806310e2008a031c3130b82179c314805b0e1e073c5df8b2d2579016e465824480472f048078b92800b28fc1f488f31166198c85f856b0f9e39dc52e805502aa04144c38d290b2e1edc0028bc518122a444928053053a0a6418e843901662e5c855825b199d001651f88f3217e165c3db83e9116615ac73b8a5d00aa055408283f900462a245e08953126a24944d18963000a07640f384f316b900162e689871a520fa418b831d000a0d741b98b930cd62d72011ca3f11e642fc2cb83e91166198c3e780551a520ec42e092c51142008c18e80b30bd6179c12d862509c63fa440791e900c6019425e91991f7a1684831828d2795008e4508a3f11e642fc3e783e91166198c96280550b820fe43db856b1cee29740aa8105130e076401181e703c2254c49a89a312fa49ec438805b1f8e025c09a806f087609dc971405b971613cc5a840559a5228fc1f4805b26a6015405b82b90b3e17c4304c67711e6015a2f8c925182a403c8308b95074651122cfc055124a28fc05b873300aa016c9a98d2907d222a42f887270b3e23cca0e45f19a52016c9a98a3f0f2a1ccc05b80550b0223cc2cfcf1b1a760d5c56e8b5e8b030fa445483b1217e50743e788091142160215cc0b700aa016c9a988cb147e0fa445483b1273e42fc3e782b90e6650743938809114224943ca85818e2e393a15cca3f07d242fc3e793531a522fac3c7871f0e9e076418b8357124a418205bc05500b64d4c1898927057216045f580b719f21e3c38f8ccf033d160615c805500b64d4c69483130e661e5444889bb0a872cec2cd837316b10ae602a805b26a6150c3ca8891113234a415c892707d21e54447862b0bea418466a8313017e3f5c3868d9b16ad150e02a805b26a634a415c8795124e41841f48891111e2d0c315880d16423f5c0228b9703b2404c5b042b987d20d5c1d083a3071a32ac18c859b03b202fc5a1878f0e3e32bc05b859e80ab016c0aa88cb147e22a418983b105720152177c62b0c5e2eec5df8d35166d0ae65de93531a520fa44918f1b19460d5c6b58b3680b7016c0aa82b880b728fc454805b08be015c47989c280b738fc69483e9124e0bbc423858106ae0e841c68cab03b2166c2a1878f0e3e32bc02d859f993a0064419459b87d20c64655831315ba3d3c95c45819c7e211c493831320c21d6c38683048a87150c5f542ef924e34a44238be707d22cfc4028fd706322d741ab82ee8a8734a466a83130a862e5c1c6875b17b21c345b080471fae2d0c3178ff717f602cc2fc90d08a8743745a183a3217a50e40238b61213e0d6c7374507919621b490b8c21201e2f1a1f5c88d0bce0d5c7374155947e406464387cf130e10c4971826b02aa1ccc2cb8e3f086223d423488a90f2a1c9c4048c931bd21f1c1f584ad0e2a50f40328a830ade0b3c42581b71246093c22f8ac909f50fee45087270ef1055651f8c87130e10c447a8299203215ac082821302aa34a41fd8cc312a6288c3ef87b70b2e1f3c65581d91ebe38fa1fdca3f190e1f3c80c846906260d5c1b683fb0a0e2d643878b610c52376a283ca3f2032321c3e783fb06de0d641ab88a90f5e150ca1c850710aa2e3a283d3e310aa2fac22f850726a5150e5998b3b168619d44378f9a87f70dbc1ac84691a5228fc1f488a90b9a43341fd854316664f345a08547924650422a1d43908be305445d93532232141e57482870faa12942cf43fb86da11a4189870f16c22d7c3178cb2820b28fc0a78b23020a2c0c1bf8b2b0aae040469e8b14820b0414585814f164634a41fd8cab03b213cc57981e71632403c27fcafb10ee2c3a279c0850f5e0e8417d86290c4a4a92261cb2b02022c521fdc35700da01ac034804d0092012c4928f1b1e960fec4368b2a87f7426c69d8aef06e62bca1bfc86f161d0c8e99f8b0c85cb02cc18e81d927da1d5442b87212529041608281ef829e2c8a082ca3f020a015c66a81ef162a19f448088f315de2c0c59583a3217a2c1c70a8b190f4243f20f7c06d00d601a402680490096040459581ef10da3d2a0f7ca3f020a04045959019160633543ca889115de40a458741059a5219dc3378b151626053c5919353020a02cc05f8aef0c5e07bc6598b1883df18bc694943915e62b7477c835706b62c0c57d909f223a08c2082d35300da01ac034804d0112012402583e906320c741ab81ef15de18bc4c7942b03ce2bcc4f3879d020a4e544488afb11de21ac58141efa6a60fa41b9880d1fe22bcc57d8b031292279c082c727020904360068ace811f00340478e4a81e3133c83b85e8811f003405a808f04c24d4a047c663001a03c404781ef021a13cc05a94110cea1c1c0068323177202d4a0888ef072230f480783fb170e0b9411e837f1486076442a89ed08ee3f7c89143fb801e4d4a1bfcb4d016a0c4c14d937e8647003405a83911f4a222c5058b4d05362e1a086c78d021907be006803923c505be0a483d8821b0034086816f0169))) (q (q (ReplayFast.packedGroup 6 0xd6c2cb87cf1a520f0e65581d925450ede48983d710ae3fb45b38cdb241d0dc602a8d2907d22e7488681d91ebe13a21adc05b12260fe2191c8110f1a1e2a0b3c05502cd084e109814f00aa016c51f83e90f9e22dc2938913001a303c64d86710646483c1ad807f16de116c820435b801a0154607805b1226261c1ad80830b0a1b4469f8b6f113610a461992e304de0faa1adc05b122601544a88d8516ce0d6c07d89c507861dac0a688eb0df629d21adc05b1226232c02a8d291a4a1dd43c68c2515ba4bcc7f6934b0ff50c8e42b8412842701542938055241e0d6c1db885b10b2215c191805b1226084c425876d0f1616d467b421399b61edc02d8913001a34a451f8d2507d20c4c3ba878d0f2e165c21c88b7004a198c33786710ce6084c4758b6f0da24a647dd8227247e0d5c1aa8cab23120dc49034213820a261c214844908b2116c971821312a209c4137812f0b0a25341f58c5111fe2afa21cc0551a52303c5ae932b18110ede02d8913076d104e1eb904085cb0b94473432380b6244c02a806306460fe644d880b076f0f5c1adc05520810c8e61988ff1791018e02a806300b6244c44d832285cb112c369427791361c846324063829e30ca02dc05528ce0154006805b04ee22a429688ef00c628fc1f4831311fa19a461288b70f9e0b941ad8c3311361c8440587c515161e947ad435b85ca0edc1ab8a3f07d20154006805b04ee19a445b88fd115214b4477831307621f5c3ec83f926960ee442d835b093612540b482b108490d6e1ab831305f60be45b381ff06b6071c1a68b9c87f3018c02a8c25001a016c13b88ef0b0a205c1f5842911d6167460081bb23f50fae02a8a9d15c604144c392e3042609c40968b64877333c4907409587161124540809511d6216c40b87b4876f34a465581d905cb0fa451f8055001a016c13b8669116e1f3c03188fd2546309213bcc0f11fa301a031c00d00aa018c047c14f181d018e3998a3f07d2016c477808f0cd222dc3e780630b2d055644d87c704d636f41dc408f80aa519a02dc00d00aa28fc1f488b3029e3bca02ac27700aa28fc1f4805b116e165c3e782e480c7261c405817c80b70154047827702023a941db81551a520fac21a909b1a760ce402d8cab15ba018c3348b5c87d722a413b8101011e0fa469482b911de1b641f580b306320d5c7f288890f5e0fe21f5c15504ee0ae4477866308720fac42c88571ce217ac20987951e361f2491f8591010623140ac4413915209dc080808f08261b6221cc8a904ee040404786d91022104e1fc8d4520f50fe602a8d29062621cc94e43eb84ee040404782b9115623bc02a8d291a4a0ec464488e7032608b4041859307ca351435781590cd21dd460a8a3b16bd0ede33182b911de09dc080815500aa261c44d83b71ce224e44058a6b11ce10a40c992e304d64d4411685990f9a2174396872f019a17aa1dbc27705cb261c14642b984ee01544c38a3f217e1f3c146859682fb226c0be88e4851b226c080890d051909de0aa808f000a28fc1f488a9016a09dc15c89bd076d0ae605a88ef0f5e221a0aac08f000a28fc1f48155057202d46098bf521aa23bc3d78651111d0ae60478055130e28fc1f488a90202117c45b80570f9e165c477889b1272202c473842903264b8c13587c50f8e1cb42cc847f0aaa15bc341415587d2001402a8cd5011e0554454810108be28fc02b88b70f9e165c44d88ef130e0a3649c880b02fb239c214819325c608b413585990f8d05562fa8c1317ea05543378c1f1ea2173c5a6863104f1023e02a80051a520fa400680b526a61e744d2828d0ca62fd4649808f04320572047c00d016a2694450817d0f3a023c13088091bd22e8427390dd08262d347de8ce90c62154c9d7428d800a003405a93530f3a023c69483e90b820fac13bc0050c522d3460280b5026b0a6c9e34055826a0034002805504ee301469483e911520a343148b4d278e003414d80b4851b02d45fa8a250c5e25249e74277800a04d400680b5011e01546948a3f07d222a41d888b700ae1f3c477827726a62fd43f48cf9279d09de47787a9001a188431285c105ca4b0c2f582fb09be4e9209ac055000a28fc1f4813504ee04041468c0717260ae445b80571c4e1f3c4778bc11d422ab420b42b9851a04d45c983e9000a015413b8101115221dc36c429d803e32c414cc6f316390a361f4800500aa09dc0808135051a19a4a27428d9a5201541f4800504ee28fc45b87cf00ae23bc146829902021e8416990fd0e9e0d5c8014299826a1c7c83d428d947e015c47783e9116e1f3c09a8d291cb60d5c65581d91ebe41ea13bca3f19aa22a405a8c1302aa0edc69d92c282ab18843178bf50cde11f209ac055000a28fc1f488a9026a02d4609941111de0edc86a862117e904d68078101020a34a451f83e906260ec43d0890d1a8a22247838357198632ac0ec8745012e2b4c5e19415180e2d7c60c8b41134246ec6c78bd717f204d43e788b70ce23d0429e84ed10e6257c7ef8c16826b3d7c05bc873182d025e6948cab03b228fc1f488a900de20ac45b87cf177e3d7c95e406f9a5232ac0ec8a3f115234f44808e27217e1f3c36c8f5f0ab101566948a3f07d222a43d08887111a23bc1ab90bf116632ac18c87cf0cc60764059874f10ba1c7c2f393531246117a002c00500aa) (ReplayFast.packedGroup 6 0x22c11982cd00262bda045c357000a0d640ec822f0116021c11f8209011a1cac3948203159a341c0638cb715de0d9c57d408d86ae22342fa804b009a01a4035806d00920014a15835903b2018c54c822f010e02343b7907509d60cbc2858b0715922b14577837306ce0de457b8afb03862c0a197c9d5047734940e9d02b078500160a78b230f1e1c7c01c800f164e2bdc14d823b000a04146518d7b16062bbc5858b0f07e636344e486be800b053c591823b06b20764197800f15ee00e4593829b07d61c7c00281d28477003c57b835706da41844928b0283a7003c3c7871f045e022c043823b04121eca002cb15165600e45938993133228fc002875f15fe074c37c8ddf16262c0c3349018865f003c57b8039164e0a6c3c7871f0116021c044808d119604044088fe51c6a155c58a8cb906ae17d4334820907fe1bc214dc32f05362c0a1f5c3f907d607ba200d34f03fd0fae79683eb161d0ffe6be823a87f32c3c27a879106b21c7c117814f1646003c1ec83eb0eda20dc0e3874b128e121c0ff43eb902221bc59543d98f2235c4385882d1f510d660f78359078700e4593435981d209d63ca835881d7012c026806900d601b4024942b1532021c044843508f603ac58381090f0e09d44b64359961e2bdc031804b00da0134035804900d22a6410382611606416c43b8afa858317dc33b82c120610cbe1978357189d0cbe3ca8105162a23cc5958c8b09fd04163ca8087011222446a18d7b15de2c1c58580bf0c26042c4b68cd5020a434457f8fa5162509861f9836d04c20a6e48088f50985098687186be840f01b40358069009a01243e78ba30e3e1e3c3a740e9829e2c8c074820580721e540d2899f164e2c544808b0281d3053c591803901d1074e2fa8b1516563c5c35e8b0e80c7018c0f740e982b62c9a031c261164e074c074815b164e018c58188ff12022c8c0d28b1480c723bc4b48b2311fa23c403141d3840e074c7ae8b1883a7074c1028af71012098459380e90e4e08bc64990b50412073411482cd065e2c0c1f9829a865f098459380e9192608241668993020a2bfc18388a30e4e1104502814f16461be41c6892514be0c8e7408a7e8537264c0828aff19fa272c045808906da1afc23888ef11ea10a46d68b2a83a708141038af701d21c9c036806b00d20134024804b1eba50ac14d90b503a50a6e15383dd01d21c9c117808b0112324c85a82090e86073411482cd11460f0467e89cb05362cac6d28cf1160623bc1b68478853703a41308b2707ba324c10482cd132628fc4048727029e2c8c37c8b13053623bc47988f5162a2c0c67691e4853722c486a87cf0a762c2a102c80915ee098459380e90e4e01b40358069009a0124025827928560c8c14d832f040a0b32197c3dd011602244c98cfd020a272c57f88a314de26fc214840116060db4238432380960134034806b00da0124074827928560984593885b1bd2324c64a84ad04120c341668aff02ce264a14dc04b009a01a4035806d009203a413c942b10122bdc1308b270e4e0a6c10482cd1326041457f88a307b232543e28a6b02820bd2166c1e70116021c11d823f06da0dd41b9878716062c8c57790bd160d0a6e0748c92840f03a4393822f15160a6c1018207038e019415988090e2a1dc213cc7e104f23f3a14dc22f151603a47e780e90e9609e639388091c9e1f1c2b88d1a84c300e40f742058412324a0bbc727101222543f187c50f862134425853f059a15bc0db800314a503a60a787951645018e5958063162902d626785e8801702d4005862b01d102d6005892302ee0c8c05a4177816a194405a92b10f3a05dc13c8bf50016081461e8923287238941308b4d170e1c345d0835d179e30141f9902c840b246c44440e981d2002a0bbc00b0c4203a60bb80b4810b002c3108085196630a2042c00b26d617043428621016a1ccc4f38fe924fe2284a288fbd08fe207c602400b8016307c05a8039010a03a45fa82050eee0a6a102c00b016a081414dcb8719a611da102c0e9001602d401c8a25010a2f3c61e8c1f1c4e291c3af8a4313da002c05a80e90ca6304c3288bf5010a284401c8c3d183e3014891915b097216949ed8d19131e11da09ac3a501aa40fc7b18c470bd204cc21040e9816a04d45a680e9170e0a6c3704135816a0bc423b40e9816a1ebc0058d5b0dc1002e05a800b0c5230145a680e9026a2e1a005c5f5183e02d45fa82050c62002c5a68a25065e2f3c5088777170e099c9a986e11dee27ac3e98a08840b08146028359124a2852102c045016a0d6474280b502f30e8449282fb0f5e05e47128269038e08121acc3b714222f3c1ac8a43007230f45128b2886b32f8c05a882706b2231a1dbcb8706b7099c23b435986b617d460f88a90f522fd451283b717420cbc5e783f31c4e0d6423b8a43164a1c7c4f681d921c90ede1c894110f5211dc38f8ae90e920a1c14a8371857a0166256882d094a01621adc8ef064750447254213823e048c316804682cf016c02a922c80c7226c48b881b05c9016e0a78a3f042642fc3e7816700c61edc2cb83e91166198c02d800d00aa34a464d83c312260d5c1918b9d06ba2d240da8fb515361b52191c91308920ffc42b8323241d059e51f8213217e1f3c02d805502ce053c1ad859706e20fac29383b687d728fc1098055217e)) (q (ReplayFast.packedGroup 6 0x5012160ccb7202e116c07b410d8606093450881cb02190ade43a828b972a2e2c480827580722e7a126c303039623bc2968c7711ee3624086c00d21d103be508800d142e3384477845f0c92307461391df1c2a4e2c3d68be0817b02f44808b5f182a30649c08c16817b2f1c5e28b5527022f2205ac97710c2189c06a80b480ab06d41fe40339eca1c6a018ce2f005f326428e401b851600c40198acb005e093402a8ad300362b1c2fb80ee80370154569802f049a0adc56d801b15861e6c565803100660b04575800d159e09d42f9860310ee2aac4458ab6805f0adc56d801b15861e6c565802f006225ac1668abf021a196c05e862b19a222445578ab304622b1c5559371017e17f4083410d859a2afc4f482b715b6006c561879b15a60434006897912222b3c5598d71158e40d455583a3188504360868aca859b2b2c1668877156d0b3600d8ac31a860b34563896b056e2b6c00d8ac30f362b2c017803115a617dc1688ab3150e2aac1088aaf121e099a168c2cd158e25ac00d8ac3056e2b6c018904b0bca2aaa166c96b056e2b6c00d8ac30f362b2c01780311df6222c5578aab00aa2b4c301821080ab006c6a18ac28037006c56582b715b600bc0188033007235ec5738ad30bfe0b04575800d121a3f9456781eb06ae09d455585f313ee27ec4ba810903422afc1cb80d91566015455d42c190de2b2a00dcacb00362b4c080810c80372b1c00d8ad709922b2c2fc8031006600e4573911313d20934077c5f310de09d4077401b80362aac15b8adb0582364c55f42c180362aac56582b715b611a448e890d021b21bc57540ef821a2baa00dc501056e2b6c07f801b06ae03bc4c79061124618d2077c01b06ae140407f8045056e2b6c1608ab306de0dcc1ae8abf155e2adc3ce821f01dd0b0600d8357056e004c56d401b95962b1c2fc82b715b6006c56b878f05820adc56d802f006202fc0838d6312da12e46948caf03b21d8200dc0ff15962b1c2fc82b715b600bc01884c91ac602fc559801b14a22aba00dcac709922b2c2fc8501056e2b6c01780330f0e14244ea8cd500361a1a160c00f15650ade4398aca85370e543d281fb05f609a476d91d908221fc452087550e46180426d80c700890a2e0a78ae284eb1b1c359800b02022b4a064c7250e460322130c79701f6331442b82d119e108fe17f821f03620e0c67291371a5a0cc211dc11b16f504e61458283028604e42a4806682ef08ec3f188951242230c0bb88090fc61c9c44a87c30f8a100c00184150e8615242a284fb0ee508ee3f18921112a230c11d8003124215e454b423b807208ea0bbc80902ed08ee8fe84150006100c49087e3112a202c6268c85100d05de49087970fc63d6c0bb406d8072303a035d3c30b22214a026c70d02f1012e026804b074a3f92026c79d0e4e206c3758d0d11de34bc78d8b051189012e3ce87271036012c375922510361c9c375800d009a28da034c8771725013602681011036343439386eb00d212245c58b95172219a40d086030dda282451f89890c8614dc73187cf00e901a668683bf02022574026810110363434393889b0cd221dc034806b11a61ac4259406b8cd221dc5048a3f165229445bb406983420d8c3ce876d04321dac2fa8619211e334c5e98d1516ee13d41f989f5061a10ac02e404d90361c9c37584ba80971dac41a88be8093227c47488e508ae205c1884005961e01a4035804b00da0124026800510e63d2a031c3a50f5e2152002c37f000a2bcc0a78b230f3a2cac0318b27120a22241c884fe80c708fc5818b2b0476053c5918101162a155c3348fe5029e2c8c0028af306ae0e6c57b806321c2389a11fcb2b029e2c8c0028d0d15e508ee0a78b2302022c540028af304763434581423b829e2c8c48083c2846716d44a842078d2e35e2102c85d1561080e44f891313b6387c40b82b683df18147ca41d3827a019a0e1c21f1a3d041610f81b119ca1e644718c7b06ee1ca497440eb90260aea01dc2c3007503a686381ed0299023618391c281170e0419680950daa06d4498408785fe4452031c3f30d7d0016034806b009601b4024804d000a3d2c4398b0e800b01b40358069009a012402580631532021c0748af7000a2c0c0a78b2300722c9c14d83f304c21afc10389c903b228c2002c1ef1b262bbc0748af7010e018c3ca8039124a264482d808b164e17d40828b0f0c6a03ac01c8b2701d2001442f822f0f6609d441b90a90e9620f2045c08701d22bdc01c8b27020a2c546c98aef08f609d458581d9222d022640882e4810f00140448af7010e2c8c1ab8012811300140438b2306da2c0c4928005010e2c8c1ab8f1a810f0dd41b48af705fe2bea002c1ef00c6012c026806900d601b4024800528560d640ec8a99010e0224045808d0f0e2c1c6a18039162a2c9c5d181d312da080c4c88f731ae217d45878aef1616042c16080bf0385080e01c8b2711de24940ad8b0304c22bda0e9c039164e335451f81d311de24940ad88b116060fcc57b41d380722c9c7b98d71161e2bbc58582c10cfa070e1028af6811b012c036804d00d601240348a991ef608ec4c9408b8f2a0d5c025804d00d201ac0368049000a50ac1ac81d900c62a64444808b132634940e98357045e1e1c5838013124a4f74387408b86ae012c026806900d601b402480052856) (ReplayFast.packedGroup 6 0x38944868a5108ed00b6071802d1c4a2de2016c023181207b459f80e31cd62f5426482e7180e182c2618c11074a0c4c02d800b005a2f043d78a7302f20bec08e85cf093612744f6844307ba3b4c52188b70f9e4e92016c4c318220b9c603890100b6002c0118c0903da2cfc0718e6b17aa13243058bf70b9e27b4521802d127a012c2ac40e383da2cfc4868437181611f45ea863101c511f62618c11124a2f04486800b086e302c5288b792032290c4f682e7180e008c70a8c08886f24341efc86d00150b9e0f69439167d0af6437800a83db07b404bcb7927f6294404b800a83db07b42fe8bf683db21e425e80bf0ba227cc4f6820f148634ec5e0901907e6002c86e8d451725008e011805b121a002a05dc71f0f420f6410282bd001e3d7c5458211114e11f40078f5f151607fc15882ab0176114461140bb8f4238f4507409790da302a011c02300df002c02dc86f17ed008e5fb8023178200e4608805b05a20f8c0808c07012e2cfc0d087a111120d5c4808e350bea12546068879151221dc5c99411087a2d745bc8df700de2f9c4b689c7141237f45508aa31ed61d0435d80bb05ce09340f683670cf616a468542d19196017471592bb086e239204bc0230f423c1c48e907a80b728dc02d871f0f1e1bcc14c80230f1e4e2ca0887590e3e040467888110f9232e48b688370a220df202dc6b10202301c4658023178221e45448c0b00b6224c7158c1107c624041ef941116ba1e8471a843d1e0e17d45bc870f167e025c168405b98160f7c358805b00ba0d8e2298dad0b424f048d88191031a451a02dd41116ba04046038023178221e454480390f4238d421e8c111e0e17d45bc870f12020f8c02d8b3f05a337dc4b689c7141206845f38f6b0e822a8c2b186ef1bfa0d8c2d382d0803f007c6e9449592721f8408087211016039e44d88e701ce1f0a011c4690046105c25f84ad03370404750878f20c2322c24a819b038a2ab440887c909061fc47928852892b1e3c4bc871f1d42125446e8f2d19724ebc2528836892b1e3c64589790eb21c7c7508d47092a227411490a9106e1764895401f8532007a261c87900d912fe25687a717ee322c03444ad895a002a25ec06d182112b6436887118162e4c1c69060892b1c7c3c787b28927020c03f822c890f15cc8c988e688fb1c7c2ca874e84231e3413c40ed83420de410880ed021509be138826f029511e6408890d0202215c3e4916d1e4a0562238c3a1162d10f64868af488770e443ce8748887318843bf42b786120ada219c0791072461a210c6250d41104e26e85310a6a164481c8ca1231d10464868c8906fa164c0ac426d8c520e74136439981aa29ec45e83988807020c40b89d881fb019407e43ff85fe28ca1ccc3990b0d0ff603c85e684db03542ed826d02990fe6041807f25d90fae0418863215241d21e1c8971df60112102c14d044a08121dbd41f274a287c17e42ed89be0bb21a2c0cf068a02c2170c06105c20aac52043a98e3e19021cdc4590ff10dfe04985ea86ef1e8c7cc431f829213c2176c7f10ea90ba62c9884e828f2294174801905da051c0068700828f22940a3800d05d2170433084b51cfd0bb617485c1114a15ec2a9872d1f7a47141419219056a41ba12ac597115d048e091812104aa0ea2174c14705d2229496d800d061a380c81342e985d20c342e088a503260644327831f1f790ba618681470102170445282ed03260ba472f8d02863f22940a383d5204e152c956831f00cd0dd68828cdd1a050da645287230e4a05ba1b3c7d90fae07b2172cc1b180243d4359800d181d014e17281ec800b0014029401b8036001439f414b800a006c0a54153803600140a94365800a006c7b34363800a124a13dc005003609ea014c005003600a21aec005003610f21acc01b000a0d92197c01b000a323200ec01b000a0072196c01b000a12fa003c01b000d0b9600d892c85a3006c0028c50859b006c002895a849b001400d895680e3006c002807083e300144a641ed800a252a0e5c01b000a3582061cbc301862efa08cd02b184e2fcc219873882232d9c6128c2d270230ca05ec8510d0606da048c111245a024408880bd11de072c0f881c703ea07b400c8a790406093440889f90ee613ec0ed80830da206dc5b7932510a22c0481e8a5b059a1c6431c8119070a219a166c083102e16d40db871314b62142048c8ef012202f40f8919b0222071c0fa830300324cc442c8699022e1fd4464832720820ade1a88bab0699045e8cd8c692339024605e81f12336044447781cb038e07d40e480191a0a003404889f90c3e240c63685bd0e3a3b3436a86d11032157447386830ffa40f426c85b71dc2045c2f640918222341405e81f1233623bc0e581c703ea07b41818019049a20443b984fb03b6020404186d10c0e06dc38c8c6f2512214481e8090849b044490741459016450c5808b6e822302f41898101076e00e4086c86f028903be65b901726b22eaa05ec1cb038e093450880bd0222043407793ea822300e4126410d942230bc077c795127d02f612682b7049a28440868893113623bc0e381f503da07641818cb7070e4e2c69887ad05821d5c508800d0c52044422f864906620f7405e80ef0866144a05ec5971b5602f2086c24d14221d5c0e381ed021a00e473880470d960b0492494311202))))) (q (q (q (ReplayFast.packedGroup 6 0x9e486c408f801a11dc03983c301860034005804900ba10c416887951b2208ec0ab82b906da222c4e3886f17f23eb459e407380021ebc9a98295087632f410f89a500e6462c1b8876e80e70034005807322de1c7c4d24073801a0f7a024c00d00163e940a38049193238fa024cfa50b82229448c8de5000201240a38073011e21fc440883f04b61e543d085e918be026498f408f80020034061800b1f4a012448c8073078617044528de50d62222c02180a711060e1c11d808f0d52018407880ed067601bc0a4915c81db0b448b7841321b2165c3bd9082811f08ec1e1800d001641fc0fe808e814f3e9448c888b001a002c02480730b8222946f2888d014e074415b40a7860e170445286b1014e381c6a5866125b6177c25a902701620d2c3b88e3e814f0c1c33381490e523bc2039cfa5114a0c1c0a3800d00161ac43d7839121763bec8a5804500e6199c8f58e3e80e7170433092db0b1e0a02024c00d0d6242543f3828307f611da000c6b101da00041bd89391dee012402e8fa5110e189403b404980020dec358893901da030c72586b11272002c21882d1271608ec15c89c70cd60f0c1b6886f08ee11d48648bf905c61b9455e80730fc24362000c0ed05a21ac421580010912029c77b8049264a222408d885702d623ac43a841702b61db41d382db1ee60df20b5c16b1ded046e35880a71dee0004259907a814f0b44006800b014e08ec0ad886d22dd029e000800d001610ac076831302ae21b48b7888903d60e9a000c42b07861edc07680c32716029c7918889110e1c3c312823b00020034042907f011e046c0b78f9b26a61c7c16987b30f9e0cfc33686f900b9046e00689c30109023e16890d90b2e1e1c841400181da4e2c3588ef704e23ffc02e8023014e221c2fa842b1e461c3c19c83c3018621e416882b9000225b40478bf90d921b1408d8317164a26b44d8863f0ce6331c52183bb20a210b412683668237221c31283c317f23bdc44481d903ce3c44176832d07360d0440b822102350cb65fc86b111d211e408dc873082d023e31285f502de1ae435a84371f362f4c216803d011d029e076938b08560b4435881571dee008c73a827124f2290c4f689b11e0e50540b7811b014e2f92138c89f0a81055e1e180c305a200347d2800b00ba3ffc218886f1e1a2a145fc8b7724e2182436186c105720db44d489f50f12290c4e383f502ae02e4373827104e627b4196442b8cd624643588ef70856012402e442b8cd6122401180ed018610ac4448357074a513c21bc16f0b122cf220bcc1702de2ff21e1cb5f02de2d6a1bdcc1917fe05be35e86b30016003401140ed81da002c1e186bd0f2a21b45fe40ed8786030c16888a90d62003401186b30cd21ae435a816f00ba1e543d687af0f4224e45fe8bd316b6011c5fd825506f6122c7fe8a4314922f944b789430d9621d459e8619007a1d04047c08f01d905be358804880ef051c2e088a5212a3f1432687e705064bf403b87c702de3ebc9da40a9913e02a21e1cbf90f2a02da168c6b105a20f0c061890117f2105c43993ea882f22a496188ef102212cc3ca8fe511d6215c3b6834110ee0a2a1e1c2d10786233400543c385a223bc358800d1962008c1e18bf906462ff469d8b5b082e1eb43d08bd31e220dec54a8be510ea10d220bcc8b20f50836474820d11c90c8e0e2832309650f0e1e186b1038a0b4400680230d6602da1e1c44910ee1222191c857089611344a887950f92472462780f909060bda168c14f05c901ae17d879900d61daa166c3890586087c422428d8d461fb2064c4dd1d522174064420f91de14b463b8a6083db21742f3411d8f6216e429a408f92ce0b32037c4f708c501b63cb881104c20562016c08f004701b40378101180e00b45ae8023181200e4608811d16f207b45e08901041e24f4841420f805a2d7408e8b7903da2f041b683230046302401c8c1100de24340368101180e202c49c88e7041e017470f83f108a6164c5c981590f2a105a107c36d12022b7484189ad0f9e331c14641ed823a2de4037802d16ba11a40f68b3f06e62fdc191820f10ee172a107c11d16f200b45ae81ed167e0dcc19180231812079c01c8c1100de243403692f31432083c655805d05a203641b1848c864704745bc8039182201b403788cb005a2d740118c09113638ac60682e795ba333497941ed8046302485e8bd500de426c5f384c9020200e422f802d16ba04745bc81e700da301c9488bf682f31e5443d411d8ace00e4608806f0202301c3ca817880db01bc0808c07005a2d740118c0910f21dd43bd806d1816304408e8b7902f325e40ad890117810476011802d00de2d74604878717aa1dec60593b3167e3f941ab8e71020221e4036845f17ce44d46034115834a11da071c3871246069421c868f21e1025e438800a80e71e54404884c80d30e3452f844106462812016c87900da025c605879d00e600b422f80232872038c3158bf7008a130403440e3812e302c039802d08be040400588291451025e039802d08be04041ef407380e6018c59f4073812e03fc011831317ee0454605806900b71e741c882950e9248741e1402d805a19ac51b402d80b62de40168be711de00e43d78925121a248c6088bc10016301c1f99019148e29243af894321762cfc0d08e9900e6353c2fa86fc80b7) (q (ReplayFast.packedGroup 6 0x4d044f58b31005244420a9cd0d04e502a61398153015209cc2e6890d10221e540aa87e910f623ac42b86f309260df20aac90d19e1054e3cd93b0815309cc486808d04e63dcc3f48153015220443ca84b31b26215c7ed82de82a71fa47b9827311c21e5478d83a302c102360a98393011a3f941394153811a09cc05b86770b9a05540a9817d115e1f3c0ad8d6f113e49e20bec155211e003445488ef120220443ca8d911c6a3f9431a8f5306ae01b458284c682a71734139808d02aa02dc33b8a4313da054c48086171b222dc20a9c5cd04e602340a98155871a329431a879b21f9054e05b86770b9a423c03b8a470ebe1ba42d2808d04e624343ca8e351a8a01b431a40e7947e261c0ee805d121a22dc45987cf0b2e240444d89391016039c857817d10ba2dc46a28ade811b054c2fa807704e6003401180b70cee078c993808d037218c430e8dc513d227b46638981148624340ee8643116e017429b87cf0b2e202c0aa41b9811a09cc0a985f500ee02dc33b85cd0c6a023c95f89011b920684a2b8b44811f0e3487d408d84e609ec047820b07e6023495f408f87ba003417f8387011e4afc2248911092e06e41d9427b82a618c430e81530c620f740f1932704e617d405b8677099207746a2805d151a0fa46fa8da90415078e13981530bea003401185cd04f618d428087a703c6322c21e81dd1a8a082c37b909100b909ee1c9890d1319078e0f1887315fa2f6a0f1cb3d22322f4a0a9c96504e60774139890d1a623ffc03b800d004602dc2e688a91a8a38d4790870f0f5a423c34e89010cee054c7c38dc883bb243444f836304e1054e33b85cd0c220fcc68b87bd148628f45928b2f167202e44f6898103c6077426281530b9d09ce0058e3f0f2a09ec1ad80b70cee002c725827310de23cc2e680770d162ddc5ad90191a2e2af45218b3d1e1627b42f28f07075227f4588427b816e19dc0058e4b04e621bc47985cd0f5e353c33585f51c7e32f402c80dd04aa008c5218a470d6e27b43af8f0b11a637142f28bd284e7416c3ca8e3e84cf1e1c70c40a7a6a61c7c7d280a684c72db47138b8a82f31dac3b68511106d02361f4808d00b902de5fc80b702f21eb412d89c3183e24344c882630a2e01b4487944e84c724344088fe50f92148c4738341289d096e4ae87d1172905e613c825b0b9a05e491a40a78fc2029c23387d4811b1c0c488838d04e2023452f85a12289096e2e688a91786096c5bd827316820ed463c827b25860a047d29415136a4d4c670826704c6174a140c5cd0f7a008a13dc36f07e617340068e751efd09ce1398267246909ce12d8b7b04f224345e183f32466305c3ca8f070fd220745af426784ce09cc13cc9c3001509ce486891c84cf096c2e683b504ce18d4873426796822dec5e185cd11524b0c1338fa5054a008a133c8a925862dec5e18b4106de31e42e6805d282a437c4da87cf19c219e43ea425ba46a1734133890d1fca26441ce8634849b00e40ae423b8a422d5a0cfc9490f1e33440cf414382860f52117cd8b1a0d016638f92311a222ba414a8059019d057660191cd045e08ec0ae8101183a00341268b4b04b618946738c0308be2fcc43b8b9f19162f3468b92691709096e11d8e34849b4ecc0ae424585aa0cf2117c8ef047608bc5b48dbf170a05749e48bf302023074006845f1cd62d2c7a889f312ea183c05f88891ea60d5c1d09320845f492411d88ef289a2e7c9c5822f02ba04040068d7108be281c99c8cd51412322c080800d11de05746738d712482117c60e8cad27b201b211dc7ad02b905be0e3822a82d7217417f889b001a369c199816d24124cf42118eb310420a9c87f87ca82bb05740b7816b18064894923820d9916215c486810110221f248b6837d03fb13e4055416b82d605be6018d45243505ae0ae890d02d605bc1918cf11fca44f42418e8c82df30bc82d91de82d705749248161820220442598493082105763ca924882af227c03f84570921046e39184a70e9903b61818a4e814f1f8445084ca80ef029c03b837b00920b4445480ed11963bdc31e93531f4a056c02e823b07d20914a0e859701ba43645218a45147a0f0c43788d1119e3c340f38a13136228846638a8517f2344c4bf87b907ce1cec18e86c3013609cc2af84a104f503b602489250d62002c1919399014e002c0068efd00921ac4168807706f6249469d83c30646105c106885b1cea008c4548f1104aa1dec5218a1313da4bcc9c0823b03b20e5c4cf8ddd06661eb42fa80b311a9029e07680a700921ac477b891100ee10d41918c6a81db012435880a71dee2444191939881870cec38f878f0f81029e00680491e5611da03bc0490d6232c400580770d6201246588ef71142002c16893531f4a1c9c02e892504ce1e544048de9192608ec29f874304f2325486c85810aa6154452184fb136242f469d83c30a8621bc6a88b3c80ef01dc4658ef71142012416885c11c7e1c9c0ad8d3b08f61e546f4905b28a60fac27d407791963bdc02486b11f4a249423d807680930124000890d1ded02660b18a7e811f0f741f1831500ba114c08181611a0101ce05c80c100a501260068e4b01860034005804900ba10c400082d10d6201cc1e1808f06f622849a987951b220eac4048727192608ec8b6822512a20574674886f0cc62fe43c48abd04d6) (ReplayFast.packedGroup 6 0x23bc1ab806316a2079c0f78b930cd22c920f7c039173e012c5c786291c6a21548508b8b073a2db41f9888711de2e340318b510f0e079c20787cf0e6608740f2d217192609141fd41e380962e3c23d8b8b0c4a42e45a880ff172e2e544e0839d157a2b82064c627019105e63c6829882a723bc5e5852d11ee31dc0a98d89041e2e0c0bc8bb5034a230452a87cf184a078c907804f0326124c116845d0b2604545b3806d1eae2f7a0f1c8ef077106961dc8a7b055a0a346c481791c7206940dcc39b0357320468441a5851a3f6c0d289510326013c27441a590321a0c42682fd0f2e13a20bccdf1193d054e47b8153240205e20cfc45708aa254440b84530fc634242cc87c7078207920bcc15311de23dc743920e82df186c82f835482a7402c63b88f711de1494006852d02a630943f78a5518ce05c435380651c7215e417f86db02de05e440b839b12a2320c0c8834f06aa0e0c11541798fde239c7a287a5017905be408878d1e89054e47b800d181e2fc42358c770a5a23bc60d920f009e2044678811507362d9c2c9806d17be2a5413387cf1706106405e4115809e2044678851b0b3a0e6a087c78d1ebe2044236410d916222dc516800d193503e638880f912a1001645788b30d020a7c2b4800481fb2e745a48bb517e2303c8498b8281eb07ec8d5875112ee1344022892e81df11a405b803927d630ba045c73d0115037e392885f151607fc1b480fc81bb1e8c26e861f0b7a02a429a81f9008502a63d184dd0c3e16f48cd81ef1001029e4368b6280af1d4c2f380570bd1027e0fc8f9880af15f4355816518e9012e02581010016015c47a809f245e027c02581010016015c47a810d01ea043c5b88bc5014e02a45dd859716aa096450b8ce105de32d204fc10d009602a404f80ef0e19027e025810100ae23bc0b78e4b004619bc08a80a7021a165c02580a90b9a054c04f879522bd027e025838d01be18bc08685cd05fe037404184450592027c5d7416fa6a63ddc0dc41158096037c317810d0202002c05485cd06260c1206fc04b020211dc0258101001602a40868d2b0f2a224411885cd01bd043602581010016015c47a868b0e66012c080800b00ae23d428380a9009604540be40a78096015c08687330202002c47a85070b9a02a408680a700960404005805711ea23bc45490610eb20d5c2fa862f022a05f4263816f197a50c20b7c78f0e420e9c3d9830719ae08946644115834a012a086c04b021a069405b804a821f012c02b8101001623d40d2922e821b012c080800b00ae23d4477810d022a067c917410d821e043402b88ef0152012c080800b0b9a1e54447862f0609049ea1e83c8821f043c1d18115821a02a4025810100161734182410f821a012c080800b00ae23d405485cd17762f145aa810f07261532087cca3074d0436077804b0202002c02b80a911521c3408640ef80ae23bc71240e38e561ca406382d681bb248c3478e25034a038c17f816f196e03bc04f40578096040408a8056816f040423b4069835603cc09340578152012c080800b0b9a22a40bc80b703c6248c33580dd004619bc0f8805717b22d0c8b98b61007a02fc1b9901511aa01744f989ed12ea290c083901901c234e45e2405783e20374011866f016e012c491866b03c605e405485cd00ae290c4f6823b00d22ce4814823480d322b46e2823707c1015e011866f0152012c080800b04aa015c80c90d500ba0f744518069021d07c606e80230cde02dc02589230cd6078c0bc80a90dc629b45be8b7316622d3c26487870c2600f42e789ef13da26e45218f6104aa404486a85650fba0f7428689e303e20fb41fb805d16e2228c03440dd816e012c491866b03c605e405485cd26a63e943ca8f1b00ba054c1ab80dd1ffe165c7828a43142626c41058b7d169e2dcc12cc4c90f0e1cd2105c5cd0b364f320f1c0b713e2012a05bc04b016e249c0cf80a902f217340258101001602dc38680de81bb22843938809192637a429f874322c6325205bc0a90096040400580dd1246078c05b802326a6228439387951e3620246f483a70a7e2314906840d1cf2076a0f1c1e30095037602580dd03c70404651921681bb05e42e6804b0202002c05b802326a603741d38795270d05e60bc804b03730404725419f8c5e3c3a0bcc7a10096054c9cb854702f2012c080800b0e1e45c4011866f00960404005886f0d162cf41f983bc82fb1c7c3c78153033d05e602581011c96012c080800b10de03d42e693530e3e1e3c7d280a9272e054c7ff8cb30bea1ecc5bb8b3d16b620dc05f8fd70972338a0a9c927199d03d60258101124603d205bd171113219bc05f94310c2236cc52193fd172102a66a1804a811b24341f282590621012e046907b011a09cc0068023016e19dc2e680a9211e012c0a9817902fa09fca18890128360a945998361165d05f60bc80a90b9a423c0468273001a008c7f280d906ae017425d9091091d05e605482730b9a05e44bc8de10f3618d20bcc08d016e056c48083bf0515054e007871f0f1e012c13985cd02a624443ac85ab102205e20a9c04b0152023413983a71fc9012e05485cd211e0234139800d004602dc0258471001e50c4480848f054a12ea025ca5104e6012c05485cd211e01dc04680b70cee054ca188901283609545218a4713da26c43af85d10b9e))) (q (ReplayFast.packedGroup 6 0x138c1e2857682a31704331868d04aa3f9c52385e90ebe17d4125413d807205742cb800d001632ec331868525860954521935510de3c2c5bb8bd30f0e4082078c049001a077418388a50b82218c38f80df9c7e002a053c0cd203e012418388a503ba17044318625014e1c7c3d38412814f012401c815d001a03341c681dd070e0e4c45286250d52018406f90f3035e0c1c2e0886303da198c19d80bb00161954053886d178e308455e8b7e81bf03341c3839303ba189402485c1114a1aa403080f1203e0c1c43181470e6205243cd9027089e0d0c23f80b11976178489740cd83ba27fc0ee8049060e22942e08863027a02ec06687250e3e1c8c62f8ddb24da037c2ee831e81bf012418388a503ba170443187250e46052405d80390bd61a3434891c525be101453b8e0f09ca037a09ec62126d64f7c44640cd809200e40ae80bb060e22940ee85c110c600340058147019a1cac3948823029204f4227844108fe32ec331935510de1a2c7858bf9157a2dda09ec30725321242066d353009102ee05d81dd1df60e4402487af001a0c1c45281472296222c02280cd23d611da066c34b0cce460496e40bb80923a6c9a9404982aa012204cc89f039a399404c831a80930124126405b85e2016a024c477047622a4016800b03ba0c1c12280c30f1e1c7c44582052462335c3e88aed1b2201243d98225106e135c05d87cf0fe629dc066813d13860d1405886691f72078c2fa815107ba22d4523875f049721bc46942458fa200b4005823b1b2207743ca888b00b621bc5fc8bbf17f62ddc58d8b5a847b2dec60a8b5f21062f0a11dc1dd016f35ec05b41dd8476055644f845302aa077211dc039046f05740258f0c846b012c12642318032170c68a84ab0bc635cc2f5421d80ba2ed210cc00b1875014e29e853900a507fe397908481a30c041c2845301a2040c53f834e82f31c7c027817903fd083e391840a833f202c483819f11cd070e1c481c2802b058c00a4157831a055a105c449121633c20ffc9071d0d07c640891f483df165c828409f8f56027a0e9c5bd122601b20e7c307134e069e04c83da830b0e2c18382ea82df16f43d1884a82730a24141813912a215142a781d282cb24a42da85bb12a24764540844b05e64a02044c9170111048e04c83d2823f320c684839a81fb227c2298307102e20ec092818d02dd0296006802c806b204438f8791018611cc3b59469163e086427a818f030a113401a8861014a048c07e938d0082047a091c71f27de410201ac7910e3e1dac27a80c3024631140fd8977006a251c3df88d71189048e3c8871f28d22c7c06180fd271a410208fc11f024609242888cae81fb0a64027844d08ae003421480fd0202410207ec1cf191e03f4025815c81fb423c29684ef029e03f20a8d0b707a1030e06187910e3e05940a8918f0c4a218c161904081871e4438f893302ca29dc0a8918f0c4a030c42d8d85034e07bc27a80cd026e41020f7c1650f221374657871f126606ec554882f0495069e64c8b1e82cb1e4438f8151231e189482087910e3e24cc53b815109ba07c40f78165034e204428f8f47037644a44a880d709ea04da0f8c2ff06123d1a0b2c7910e3e24cc3f08a770fde054426e931303de218c0d38f4701ae4b3c2f588a702ca42dc203834108a2326411041a78f221c7c4998a7702a2463c313862509ba32bc0fa82251a3a0ebc11091d112a22edc0d3882d10620c841bf849882a3181426e93130f2232bc0a88d650e3e0f644fc922c83df1e4438f877d09ba4c4c3c88caf0e3e24cc10f82251aca05346ea918f0c4e010c0f780d700f21d8c03341ef86fe0fba0f1c34b226d054626e814d03ea32ba07ac39501e9030e39285d680e306442e44063829a0ff2011c071087d007e393889b003d003e83d80c303c600e45cf815b1c9600e45cf804b171e05440118063121a3f9440883a723de003c44d821c83c72e5401c8795173e012c47981e3171e2e8410e8811001d054601c879519322e7c0258b8f1af6003c10e81e302b607940a88b9083cb1e543938925053a392a0f1c727172a23bc14588f3053a2e82007c039173e012c5c787950046003c38f83d91e5a088441b8a4d275e2e440078151124a0c8c72541518046018c1d38fe51c91008e0318b3320f205445ca81e309122e44301803914a234ec5cf8b6d17160fcc0d08dc90cd2008c0068e4883c7054483c88ef19f20a2a0a8d079018709340258d7b171d018e0318151121a496a031c0c30c52018c446415184ea030c31488870f4205445ca80c30c52265c5b68d9516a23c745c58b9703c62e840068b1b1725078e76581eb018505460618629110e1e5405b40c3971e012c13a40638c52221c4778039173e018c49181510cc6030c5cb81e303dd030e1ce8b6d001a2e8431487f70b820e941ab8a7703ca017445280c31d95079611e81d91ebe3b2a0a8c6290b821fdc2f385e300722e7c0a8830b14ee137c4014151801a0e943258a6b03c9018e01c8b9f00962e3c0318b510c522e4c8508855110e38d45c58357073a23bc4918ba116da2e5445c866904c628f44c089cd02a2079c5cb415183b200e45cf8b8b07e629c43a28b9b1d961c7c7af8a410f9e05446c0809b8c8a190c04d853d0a720d920f7c039173e012c5c7862921422e2c42a839d16da0fcc4438923172a) (q (ReplayFast.packedGroup 6 0x227c0068461092202bc02c828f07a6058c02b405988a61184183800d00c2015e00b815703e100e601c830708a60d5444f80571cca3e0c16a8e7b051e019403082a3060e114c1aa889f00b2095c10a885d0e460dd44a8881705d247d202bc30708a600e41aa889f00ae073416a83c70921015e1838453113e0f6c0b18039002629dc02b8203060e114c1aa805b00b20b7424991f480b70c1c229889f07b60d540068725038e00540c690eb0e9d016644f822b102206ec3c691f50b3a186c8e540578002058c53b820302560f741838453069e0d5444f800d0706095c1c78195042e09243aa852d084e12e463f8059029a027c31d805680b300340168e751166290c51e89ed1302173c77e86448073114c183889f001a00e40d383d2807300e42298307113e0034025804d85b247d44ed849280971244147806114fd00e62298307113e003402482850071012678f80148073080c00080390a4e47d201cc0010322099441d8db9241d00561e9801507b500961868142803f1f1409c87c280270004434400f90221e64688885707ad002e10f82c30e3e1df2000c00100160e5c00980588017003c02c800b004a14040008c4f27fe377a007c059004a1404000817d001600e40ae804b000201643ca8891167600940078b59007a2dd41b9804900ba059c4c9850117d64ae42a18787048226cc1048c71192604645f7400f804a140400080590f2a224402289490099002e02c80250a02000403b800b001a00e4042815d11e635ec12d400b80b2000403b88ef19f2016c01c8d7b0f2a313c82d815d06ae003c005801f0b2e0c3c007895d009201741f4800f005a19a41e682231895002e00080590f2a416c007803902ba35ec03b800b11e6257203bc0011a760164000879520b6003c187803902ba016c02c80010f2a416c0f28597001e313c1ab804900ba42fc52189b11956312c0f383cc80b70004492800100b21e3c0128501199e066c7254059846a49cc0a386e310f238fc10c8001213641ec0008c8b1a8a09f2012c02500b208d45e8405980b2016c007808f0001016e012824d009639ca02cc025014e11dc000838d1a4208da012c00108f62f4c000847b000202ec1c68c4f19bd0006000805900ee39c402d800100b2243403b81eb00720574012809700920174007848f10ee059c59e914f177d01de01c815d009601dc739800e80ef000402c8fe50072057404b800d005a19a41c9815a80b735140a84059807205740258f0d001621c4007805900021e5401c815d004a025c024805d111621bc3458b7716b62cf40b389c71b85016600580010f2a00e40ae804b004a21bc438800f0cd62f9402c805a8003037c48680771ce241ec0128097257e3c8c000407780720562012c0ef004a0e7401c93dd02ba0554012839d016e1b2c42a862901aa311c023825d0b8a05240748337029a25dc09980cc804b03bc23b93fb01de41ec077803902ba025c05b802512024e849f54025811a00e40ae80ff087a165c07780b513c2025c006802d0cd202dc4868d310bea056c1c381410202071c6d383dd116e290c5098025147a26040738a090092492c06b8423052e070403b805d0dda06fc37481bd1d821584321864509420d6205ac0b501de4d4a05ac0b50842058205ac0ef20f50236077808d26a602d40b0c039016e057422f815b816e012c4c5804900ba2ef467f8a470ebe025c59d81a1211e01dc376408d807202d4077804901fe4fec0468387087a2b7c0a08101038e05aa05ac0b700920e7407f889b02b61b2c42a862901aa09b45d88905016a011c12e85c5066e053490483ca816b0354314839d10aa02dc3658049016a14a481f8333235217b20adc03901de05660ae8155809649ca0a4c0d51b2a17141cc814d24f903fe077847681e31eec13787b881df03c404b80ef177d038e42f80e281e3364405d40ef807203bc480815c81df00e40ad815c812f02dc0a48097070e513a04bc0b7007205740258be917f20af4738814901e2025c07f8bc3074e03bc0a8c795041a05820a4c0b704f23f940a3c0b72469050617f8acd08663bc2080ccb7058208ba078c0b701e23514a2740f1816e09e204bc039016e2d040ae804b17d203c460b80971b32003a04bc04b17d218a43ca8e35012d03c605b923281df02dc91a8001801a00b405b804900ba000420b8bfd17b62dfc5a285ff034200e4077815d0cd23f82000c87316ee2f4c59e86190342003405b804900ba00e4486815d0db200044808fe0816f02dc126804b02023c32046c89b0202012449c880b0119012602480f120f504d60e4829281d303a409a40f18092003c04b80d901e104f60f0805281e3227c3ca88110966243495d83f1160a05647f288530b3a093c3b840cd8bce17a426986aa817721dc00740a7801621c40074049860e077402488a50b82029c7578c7326a5029e02488a503ba0c1c01c80cd070e0e341c9813d0ea6029c81391c52605029e024803902ba0c1c45281dd0b82218c05380f1019a0e341c98387027a1d4c0d78077001a4b0c2cb80bb00160504333835503a2052439484ab0462278411585e90cc608f416782dd0bea220c4429178827b03341c380490072057407880a707260e3405d8307114a07742e08863001a002c0a3844f12a204f40a08fb7035e4b0c03b81510bce08c48558883110a) (ReplayFast.packedGroup 6 0x5cc2cb86150dbd03763c687970b2e03720b0c2ff070a0bac379878d02a3165c00940dd82c22d2a064c0130282165a054c0a902a229dc06440a981ba02a43f9837682bb053c01c40e3902e2422028c71f01c5002e3cb82ff03320d441a691d102ba063c38f87291a5a25446838331089e014400587f52411066639582250ef9002e1c18cbd001601448d280670ffa106c11f41678332059a08ac907022905761a1815c832b18f445341858c7a1ab20c1c63d0d4d060631e86a4827f18f42ad402d827e00b20bfc691005904ee09d802c82fb1b3c016417b8b8200b204dc8a500590086010809a82ef1e1c70940ab815613f20bac083130505ae48381aa82cf1b240bf40318f2e00c20b0c51900bd057e067825281a3129410d400d801a034208ac893022905761a481e280e700840394137819e04da0adc08b030500463cf8010806b051c01a4159976e0612037c79700dd055e3cf82cc812b245404a408b9226022a0aac381175d054e4098ab882a3189c34d4149902644a20a3c79f11c5028644980a0828b199470a4143913e476a0a0c811044104e639281d68267241c34a41278e3e14aa092c14f012d048e64c810c807f00fc00a411d8cb200b2086c799043e146c2398d110962217c12940018002043208dc00102a5046600081a4822300041724103800212da080c00102f5028e00080a281ff000493b40fd80024be2077c0011f2d03a6000848481cf000491640df800247e2066c0010bf5031e000852c8177000482040b78002310205ac001224902be0008d04815b00047f640a7800231fa04fc0010c65026600083ae812f00045b3408f8002306a046c001153902160008bca80ef0004619407580022e72031c0011255017e0008c3880bb00045ef405b8002300202cc0010c19015e0008bf0807300045c1402b80022d22012c0011859008e0008c24803f000491680038002000c9074005829a01e403189370bd1000e000889b000a202c01c81ff0e4e007c01580750a6e000c011803f08d214b4006802500ae33ec3cc805f0452040c1ee814f18723bcc0268bb3116500960008005007200ac405889b03fe01d4393803f08d2000c011800d225227e43cb8ed5030213d461f8709231a0c3401288ed15063a542b7805b04ca061c128824f15aa047431b80c71ccd015e093876a8073001403a85370006008c01f814f000211a4296800d18722ed4779804d176633fa002c03f08d2008c44d800d0fce001400b8039107e0bd464987431929012e0008c1b18722ed42c48b48809341447318bac800b053c00080031872003401680050f9e008c01f84690a5a306c7318a3d1302290c4d88ef3184a1f94820920f009232f41ee8edd16ce2b045c140498002003401682e520821e0c322403f8002202c44d814f179642bc82040039016226c0cf89070fc63c54633803f082a121c001403f920e3c5401f87e31136067c405800d02e2107415682a703561fac3968d0f238d00fe3f189071136067c4058cef1186372c2438c5c8073226c01f40238002008a002c001000a008e0119040800b053c44d872110161f843e1800d000a15bc2c78faf0aaa1e8c08d4005800200e463f8a9d11361c8440587e10f8614dc399800d0f6e012461c804d00963bcc50089610f463aa44f68a4702be2fc42e788ef122a00145e5403980022a7444d872110161f843e185370e6600343db80570f4600e42358bf10c1a0164024815f187201344778915140225845e589ed148e00142e740599136202c3f087210f86015c3d1800d0ade163c08d855480af226c390880b0fc21f0c025c0011802012c8f3404980921f84405890702ee28d2026c001001a00b41728c391de6190a025c1bb0f1a049a024c7e104ed00e63f080c88047244c0a240178002483a00ac03908a60c1c44f800d002a01fc0118355208a0b5411383d307b6160c0b1801680470054006889f0106114c02681ce802b0054011910f04e2064436a883a80470004183889f08a601641ea83dd002a0034011804903aa218c025826b013200e4477814f1872309493b8b6700ae22c43ff8a4323ea284c36a812525660444928933480b30004183800d08a6005444f8023013201240ea8863039206249118e51241d012e02c804b020501662298d53071e2bc413888ef23ea1ffc183800d113e0124135803907ba053c02bc001187230cc1e78c248097114c6a9838f15e247d4183800d0132227c02481d50392062440b9222804712440258122802b005444f830708a600e41a78383032a0d5410b8057049e095c10180230c3603f4174822c80af40f473d9434804700040ca8203060e114c1a7838f07060d5410f835700720ec419c91f50ffe205c4a881750026053c7cb80010a5a003401688cb187230cc6129277185a2f2c60d8ef3169222c41e781a1148a27d451082c50cba008a00ac30708a60d5444f800d00b2015c0e6801507b606348fa882d04e1015e000803900b2080c81e87cf060e114c1a78355113e00340168491045639ec0958057102233c406c83d310c647d441f884328120f74358861b045a0e141948edd2036010c8d781f708be02b43228a0112c227b452389af029e043202cc30708a60d5444f805910c60744115875d0e521d9c68191f52396164c02dc89f01b250b442740598002483c02bc30708a6)))) (q (q (ReplayFast.packedGroup 6 0x2940018203019a19bc0308077043a017405183e9116e290c5228a1313da1cec39a85d50b9e07840f485050a06030405c80530ada01ca066c9131022000c3cb862d0b7a0984429884b0daa0abc52d8712817f002407380a502ba000c10180cd029e017c02b802b00c2087433780bf07d2415445b40a192520bec1c4800d024501b63cb892905f6087c0ab8389085e00343b2891e8013005c07380090176224c105404f811e015c02c8f32801b06b4223849a801300340738009014a038c5068a5502e204fc0c18e3902f2005a006c0e3027e016400b80e7014a04fc0a7808f01c6015c332811b00460214004815d1126241c00182391022013c05086b11a2e00ac0068a090dd2169405d811500b6025c03680ce801b0294358808f0cca33544c481450b9e1744322805d097202cc09587972392217442f872b0e5202c4249822d04ca4ba42c991d11d1a14bc128835e801302ec090800d01b6053c02d80e701fe0bfc4498907023e14943f78cef001204ca06dc00d01b602ea07fc07d031d00360a7805b031e053c05d800d01ce029407180570242023c332805b003e045404b80cf120e03fa09ac99b0e6d04ce71d81b7045605ac0dc88f881b71fbc06d407d85fe0e0c03e40db81ce224c4838525047205441cd400d85fe039c071840908a6003406d412194f2039a08cc8090441044e39482f6813b0d6404e40ff912608e407f8147073616cc03640fd829e046a071c13f01c6046407340e3802e039c071815d029e021407e821d027e008c4838003009e2044050806101fe08b408a8593012e01b4086cf5700b903fe449890719e2013c1f2869e81fb050c07340e384be039a06ec1b50c46081a068c225056d033e030805d0046015c051879304b100460088081019d010602087b120ce0acc13440cf8f620bec04185b3174a044a030c061002d026603080bb01ba03fc099847680e3216448986070a4a0e6c699406181c603743e7815301fe0344086806503f207cc030814d13be016c254886f09c2074c10c406181c6054c07f80d1021a07e438f878d05561f3c06e80bb01fa01fc09a807100c2033c040878d0e3e277c25284fb0b7a074c04c884e819f054c07f8121037502660408dff0ed212940678863026e114404c83d0826f06540be811d027645440c58354821b1f3c06e80bb01c6054c07f80d1021a04864088160821b1c7c3c680fd00fe020466d81b7109e16f408640fd9932336c8b689510b6a279442740d182a6162c07f409983120d52038c15301fe1f3c7af815301fe02ec07187cf056201c40b789de80e31f3c06e80bb01c6054c07f806100e2016c158807f026a026418980c9015321bc10c40998102107c213830701fa0eb2038c9df05621e3438f816f010237fc0388d2709aa1294086806715d21dbc40881631aca3b740ca817d023901c615889df02de020442d885901521e3438f81730b7a185415f806702d204dc0fa8db7030206640688515013201c409041738102216c2d884e1006e482474a80fd064e0d3a0b7c78d0e3e326466d81bb22da295c91f84f9034502a63c6871f01523fec0b982051ebe033c15882bf10c6019c2d8836b07f204dc10f81b712a232642da884e82a7037409fc18d0175018603080e6817b0e14771406181ba054c2da808301c602ec3e780a5122604cc36a881701fe2dbc428884b02de1e343d280bd00ca0184155820f09fa04fc2d1415382a602ec06e801701ce04cc36a881101fe089c110415381ba054c10c80bb073629a4408801680c30194030818483371c144284193873629a2086c9df247e06ea071c10d032602ec07180e6832702ec5db810d01ce071400b410d81ba02ec08680ff031b04cc073410d831a02ec3e780dd021a24a438f8ba7053206b40c882c708c233cc200874e831f21cc012418d8f1a0432039c5d5094601ca08cc893120e295408c8a0c81bb005c06e80230e3e061c10c87cf031e1e347af814110221d340dd81930b2206320c9c2e1109e091c6b2418f81ba008c0c382190f9e0c4c06480cb824e1c7c3c68f5f028220443a681f506be08a40dd80cb08ca213c0c6c50f1e85061e46580e683031c9471141738e46135c3a6410d804a21cc02d40db88123cf452580db06620cd41c1908c81d30dcc01540ad80720d5c07480ad021a025a06ec0dd02c308640a9c86f00b5037639980ff0f9e224c48380dd00ae2a4c530811918c503762e680590e6603fc3e780170176032404780a50cca241c449804f04722044249819312a2054c2c9805d109605dc3cc8096819720940b081ba8193057400180c910ae216444980dd029e1f3c07f8811028206ec3c6916d044a1d349f984a502c213ec4a8861500ce032c09b41618b3a16440e2816081bb032444980030f9e0574224839b08b2235c46f845b029e03fc0938b1f03761e340fe40c98f9e057406480dd08920e6c22c8151822a241c0b58419036d037611c80c980060324678839b104a34fc2ce81bb02a10326001815d0192236406e839b08921f3c0a881bb0b220586093878d27e6100a028c72b0e520bfc1c292e923d60142064c0030192037638f81508193057447780030f9e02940648209044e0894408891311da03747af815081bb06c417f81d902c203743b586f304ca25441a7818d030e0cac1938863029a12bc0c0801309f6) (q (ReplayFast.packedGroup 6 0x18c1008054800f053c03f801301ce029402d8029006602140018015043a018403b802b0046005c0f78a43148a28f45238a49142625bc4ca89d7144226043af81670082244c007809703a60de4150805d020600f43c38da10e6e1cd46ba81df09720d6402680e5000e0074339808d0c8a10b400d404d80fe0de40848107033a02cc07885eb0486198c0a586468083053c009808f0cd2029a019c017102202fc4848093010e02240c88225230e02aa017c87700e900a607380030052005405d402981ce00bc01480ba805f004c0a780e70006018403b80a5005e005c0208a43142600cc05d814f002601ec01180670182011404a81d903321dd4815403381ce005c01980ba805f02ec0a78017009a00bc0b040a7829e0444047802b014e2502046c01307ee06744fa407f829e023203ec07f018a29dc05c400d80fa003205ec0bd00190146028800c804300840644005800a0032065c0ed0019021e043800c8123024400640c7822e0032045c08b001903162ba800c80f301e400640c198a6003205fc15b001902e62e3800c816b040400640b1a6ca0032057d1b7001902b650e800c8157341c00640a1a3b2003204acacd0019024e1d9800c81130e04006407f81ae003203dc0d50019019e17f800c80ab0cd40064045870a003201bc00d05fe05241cd82ea80670414006402f80660032013c00d005e0114040844702aa06cc01b84cd09ea009a01cc00d05fe1e6410f893b05f60aec075851b007247442408112809b003410f82bb23a2003403d804c807f204401f885b001e1e2c055845b068203e2016c00d00aa1e34024871f1ff605ec03380d702fe17ac26b802d044a03b468e8e41027101be010800d0f9e032409380cb1226043a029c053076d00b60068977005a02c40d4811d0de606449764069801a01bc3c6871f122a050401d806880df00343c6871f024e03d40fd829b0dba29da034c22900fe05d40b280fa80ab1e3402482110e860462012c6730049013600680eb0a650126006871f27e5002e006821f0706002a022c79719322e9c72b805505e60be403389510afe16ba020c0fd0092398c5e1403b801a0bfc40890af07020ecc48488570e2206441328324807308fc006402f801a1e5c17f838103321c9c6f48149005e13d401b81548063003417f8051006100ce04383b3001a03546a690008053003406a807118a60ffc1588984804b0fb445b402186260032008ce63115e19bc5f4400d8042005c0198029002e008405d80a1024a003497080e90071003601080bb002e00a4050892906ae00340da80111262009431180dd008e04a403480d31932254403385b505f2299438e80930dfd00a600b8021005200ce0a780ad1022039a014c0210176005c1ab8029024a053c0228039011e0dcc01580e7014a000c00a881108920254334807700c2087485783e910ae216c45b82eb14861bcc50987750f1a4bcc0114029808200ec01440218066039c052800302ba053c03b8061002e1d5c408871f0f1a05040dd80bb002a0a1c05a821d0042244c3c5844908b60d041a381d301f202aa010c04507d2023c0888669116e290c51e89b113020c5c18c8fc3004100fe3c2829911c900d6408891303a616f401a826116dd00360508929036a0e2c498804d0102111c079800d092e084c17c816d02b200fa026c78d0e3e32644a8876d037616d411284f910964ba453b80c5042500ce008804d029e00e401180e70006080c04c821d002e00cc0428089002e244c00780ba8067000c03b8913008a00cc0374089812e074c086406f812e0b9c4948097004a1e1c02e404d829e00e40118045011e039c0528669009a03f40018061002e02ec06c8029043a025c1f480bf15b901360a7808f008a039c05286690072008c0018255148628f44d8898100ee023c02280a50cd2023408880bb009a191400a821d195604b409881e902790026004819480970024025404d8012013200ac0090029004e004801280d7002406f40638012482202fc009015d0156004903c80a7002403140458012017a01fc009084900ce3cc8811011216fc17d885710a6361411940258c3e1e5c2de8025007e466c15a82af10a632640d68032807f24a43cb80250b7a3e7c8cd402981820102012c7970c3e015491c8043193201bc72b82f312a100460a78011004a039c00b88110159009600480bb0672053c02f805700a6023c33b8039011a11a407388cb014a000c01f806100ee08741f488b7147a331c4c08111009a072c19786450b1a4b8c09782cb06b90046004814f00be015c029808f0cee00e40118011018e02140778b29148627b46c18b25005201642e740118012053c02f805700a6023c33b80390046004402e860b008a02e4012817700d6025a022c47700a6053c02b80110146008c7258009011e0174305805f0cee00e4020809703ce1e1c6fa404187120112008c14f00ae014c02c80170012017c04786770072008c07380a500060364030821d07d2424445b802b148600444d88add012d00460608041002103061c480c0808b070c022821f0246111c1a9406b8f32204448a806b05f6215c9e188530b262392060c1570e52057a05fcccb116d02e6004805f014a000c33780611acd014e029801680e7080c10e404185f60e7c0204053801202fc0a7808d00be008c01c805701ce) (ReplayFast.packedGroup 4 0x3f400380a5102201bc0dd80bb029e004c275808f0cd2030c006804700b6044405b874713ee28242f980410dda03840229056800f392c009814f0432001407e808f010a000c00b878d00923fec061871f00ce0034102886300a61f3c3f080070cd21adc0048747017a282401580b51281001e00b80030e3e1e34061820500ce218c04d802c800b053c00b800301861e3403e8ffb0142032c0348160800702ec0a780e70006005c40880a5005200540198085000a0064395822501a236e44fc835703b613ec040808301ee1184214804b122601c41eb800701223afc14882a910c900160a7801301ce029402d8003002a08740148033010a0f8c03080770056008c00b814d000e23bc07e800f012e074c1bc805d020600f43c38005093e006c059802501ca013402a88b71486284c4b78d750216067400e4055802619cc338801c809b004c1bc902b026a285c23790a68037001407380290066053400380fd002e23bc00780671022006c8cd80b1015e214437a85b503250096009807f0f0e00f41bc810712da25c44b58d25147e0a8439b8d75004a077c04e801c80370f5c42b814d00ce02542f584a50ee63eec1a08b6e800b039c0148033029a001c07e801711de003c0e98003002a019c4088079000a006c063919d016202bc0cd401b80ca))) (q (q (ReplayFast.packedGroup 3 0x17c0e980fc801f004c0a7805b002e002c042800300ae19bc4578a470ebe00340e980a8801b005c05380e7008a014401b4009829e007c04c40078026053c033800300ae00143378023002e0224003800d00ba002452188b707ba061c10c803b01161dd405b80ac801b00340448067002e1e5c018803b033201ac013806d00850036009814f000e000c02b80050cde005c4578a43001201743cb818700760862004c14f1426001c011800300ae005c12c8039012d001e00b802101cd001605280e68007053c00b80030e3e1e340618005000e016c07388110282244c0dd803f005d001e0a78005010a005c001878d00fa) (ReplayFast.packedGroup 2 0x13ac02d811100b2029c02785f30dda02cc07080bb032e003404f8c60800b005c000878d01ce00ec05d40018176004c0a7800300ae00143378023000e0214004800b00ba028c007805b0bf2173c4f68a43000222bc1f1807300bd003e0a7801300ae023c07e80111a920512005c009000e001400b800b001e)) (q (ReplayFast.packedGroup 1 0xc0028035122605043c6871f007d000e009814f000a0214000800300ae005c047801f01fa19dc03088af1486291c4f685ef0ebe039c05288110376) (ReplayFast.packedGroup 0 0xbb002e039c40880010376)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458753 : (runProg 6 (evenMask 217) (s2458753,get4 s2458753 0) p2458753).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1342 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1807 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1816 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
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
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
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
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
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
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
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
  intro h58 h59 h107 h120 h122
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458753 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2818,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z894,Z3737,Z894,Z894⟩,⟨Z1510,(R Z4129 u107 107),Z1510,Z1510⟩,Z2229⟩,⟨⟨(R u71 Z312 71),Z3096,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1037,Z3917,Z1037,Z1037⟩,Z1617,Z2348⟩,⟨⟨Z533,Z3280,Z533,Z533⟩,⟨(R u121 Z1249 121),Z3988,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1799,Z2469⟩,⟨⟨(R u71 Z714 71),Z3467,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1402,Z4058,Z1402,Z1402⟩,(R u70 Z1951 70),Z2657⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2846,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z935,Z3806,Z935,Z935⟩,⟨Z1530,Z4147,Z1530,Z1530⟩,Z2261⟩,⟨⟨(R u65 Z399 65),(R u121 Z3148 121),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1079,Z3935,Z1079,Z1079⟩,(R u1 Z1647 1),Z2372⟩,⟨⟨Z575,(R u120 Z3305 120),Z575,Z575⟩,⟨Z1296,Z4005,Z1296,Z1296⟩,Z1836,(R u121 Z2519 121)⟩,⟨⟨Z758,Z3522,Z758,Z758⟩,⟨Z1419,Z4076,Z1419,Z1419⟩,(R u71 Z2004 71),(R u120 Z2684 120)⟩⟩,⟨⟨⟨Z187,(R u120 Z2899 120),Z187,Z187⟩,⟨Z975,Z3875,Z975,Z975⟩,Z1561,Z2285⟩,⟨⟨Z440,(R Z3205 u122 122),Z440,Z440⟩,⟨(R u7 Z1120 7),Z3954,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1699,Z2390⟩,⟨⟨Z616,Z3337,Z616,Z616⟩,⟨Z1353,Z4024,Z1353,Z1353⟩,Z1879,Z2570⟩,⟨⟨Z792,Z3610,Z792,Z792⟩,⟨Z1456,Z4093,Z1456,Z1456⟩,(R u121 Z2096 121),Z2730⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u121 Z2944 121),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z999,Z3901,Z999,Z999⟩,Z1583,Z2328⟩,⟨⟨Z474,Z3253,Z474,Z474⟩,⟨Z1158,Z3970,Z1158,Z1158⟩,Z1741,(R Z2434 u107 107)⟩,⟨⟨(R u70 Z664 70),Z3401,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1380,Z4041,Z1380,Z1380⟩,(R u6 Z1918 6),Z2627⟩,⟨⟨Z854,Z3675,Z854,Z854⟩,⟨Z1483,Z4111,Z1483,Z1483⟩,Z2161,(R u120 Z2780 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z2833 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z898,Z3759,Z898,Z898⟩,⟨Z1514,Z4133,Z1514,Z1514⟩,Z2233⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R Z3100 u122 122) u123 123),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1045,Z3921,Z1045,Z1045⟩,Z1621,Z2358⟩,⟨⟨Z552,Z3293,Z552,Z552⟩,⟨(R u121 Z1257 121),Z3992,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1823,Z2477⟩,⟨⟨(R u71 Z723 71),Z3485,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1406,Z4063,Z1406,Z1406⟩,(R u7 Z1965 7),Z2667⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2858,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z945,Z3830,Z945,Z945⟩,⟨Z1534,Z4152,Z1534,Z1534⟩,Z2265⟩,⟨⟨(R u65 Z408 65),Z3158,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1093 70),Z3942,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1675 65),Z2378⟩,⟨⟨Z579,(R u120 Z3310 120),Z579,Z579⟩,⟨Z1307,Z4012,Z1307,Z1307⟩,Z1841,(R u121 Z2528 121)⟩,⟨⟨Z771,Z3546,Z771,Z771⟩,⟨Z1423,(R Z4080 u107 107),Z1423,Z1423⟩,Z2022,Z2688⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u120 Z2904 120),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z979,Z3879,Z979,Z979⟩,Z1567,(R (R Z2302 u41 41) u61 61)⟩,⟨⟨Z451,(R Z3210 u122 122),Z451,Z451⟩,⟨(R u7 Z1129 7),Z3958,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1707,Z2395⟩,⟨⟨Z625,Z3353,Z625,Z625⟩,⟨Z1360,Z4029,Z1360,Z1360⟩,Z1884,Z2583⟩,⟨⟨(R u65 Z824 65),Z3616,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1465,Z4097,Z1465,Z1465⟩,(R u121 Z2109 121),Z2750⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u59 (R u57 Z3002 57) 59),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1003,Z3905,Z1003,Z1003⟩,Z1587,Z2332⟩,⟨⟨Z481,(R Z3260 u123 123),Z481,Z481⟩,⟨(R Z1186 u56 56),Z3976,(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1745,Z2456⟩,⟨⟨(R u70 Z673 70),Z3427,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1384,Z4046,Z1384,Z1384⟩,(R u6 Z1924 6),Z2639⟩,⟨⟨Z863,Z3707,Z863,Z863⟩,⟨Z1488,Z4115,Z1488,Z1488⟩,(R Z2167 u122 122),Z2784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u120 Z2837 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z922,Z3776,Z922,Z922⟩,⟨Z1519,Z4138,Z1519,Z1519⟩,Z2237⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z3104 u122 122),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1054 u69 69),Z3925,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1630,Z2362⟩,⟨⟨Z557,Z3297,Z557,Z557⟩,⟨Z1263,(R Z3996 u107 107),Z1263,Z1263⟩,Z1827,Z2481⟩,⟨⟨(R u71 Z730 71),Z3503,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1410,(R Z4067 u107 107),Z1410,Z1410⟩,(R u71 Z1991 71),Z2676⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u120 Z2889 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z958,Z3861,Z958,Z958⟩,⟨Z1538,Z4157,Z1538,Z1538⟩,Z2269⟩,⟨⟨Z417,(R (R Z3180 u58 58) u61 61),Z417,Z417⟩,⟨(R u70 Z1100 70),Z3946,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u65 Z1682 65),Z2382⟩,⟨⟨Z599,Z3319,Z599,Z599⟩,⟨(R Z1318 u122 122),Z4016,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1849,Z2537⟩,⟨⟨Z778,Z3566,Z778,Z778⟩,⟨Z1428,Z4084,Z1428,Z1428⟩,Z2042,(R u120 Z2692 120)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u120 Z2909 120),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z983,Z3885,Z983,Z983⟩,Z1572,Z2306⟩,⟨⟨Z459,(R u59 Z3230 59),Z459,Z459⟩,⟨(R u71 Z1144 71),Z3962,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1722,Z2416⟩,⟨⟨Z633,Z3376,Z633,Z633⟩,⟨(R Z1372 u123 123),Z4033,(R Z1372 u123 123),(R Z1372 u123 123)⟩,Z1892,(R Z2591 u122 122)⟩,⟨⟨(R u65 Z834 65),Z3623,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1475,Z4102,Z1475,Z1475⟩,(R (R Z2140 u41 41) u58 58),Z2758⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u59 (R u57 Z3012 57) 59),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1019,Z3909,Z1019,Z1019⟩,Z1608,Z2337⟩,⟨⟨Z503,Z3265,Z503,Z503⟩,⟨(R u120 Z1196 120),Z3980,(R u120 Z1196 120),(R u120 Z1196 120)⟩,Z1754,Z2461⟩,⟨⟨(R u70 Z679 70),Z3436,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1388,Z4050,Z1388,Z1388⟩,(R u70 Z1938 70),(R Z2645 u123 123)⟩,⟨⟨Z876,Z3713,Z876,Z876⟩,⟨Z1493,Z4120,Z1493,Z1493⟩,(R u59 Z2189 59),(R u120 Z2791 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u120 Z2841 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z928,Z3783,Z928,Z928⟩,⟨Z1525,Z4142,Z1525,Z1525⟩,Z2241⟩,⟨⟨(R u1 Z370 1),(R u121 Z3138 121),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1067 6),Z3929,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1637,Z2367⟩,⟨⟨Z566,(R u120 Z3301 120),Z566,Z566⟩,⟨(R (R Z1292 u25 25) u58 58),Z4001,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,Z1831,Z2485⟩,⟨⟨Z745,Z3514,Z745,Z745⟩,⟨Z1415,Z4071,Z1415,Z1415⟩,(R u71 Z1999 71),(R u120 Z2680 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u120 Z2893 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z970,Z3866,Z970,Z970⟩,⟨Z1547,Z4165,Z1547,Z1547⟩,(R Z2273 u107 107)⟩,⟨⟨Z431,(R Z3184 u58 58),Z431,Z431⟩,⟨Z1110,Z3950,Z1110,Z1110⟩,Z1693,Z2386⟩,⟨⟨Z609,Z3324,Z609,Z609⟩,⟨Z1322,Z4020,Z1322,Z1322⟩,Z1860,(R (R Z2565 u49 49) u58 58)⟩,⟨⟨Z787,Z3589,Z787,Z787⟩,⟨(R (R Z1450 u25 25) u61 61),Z4089,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,(R u120 Z2049 120),(R (R Z2721 u49 49) u61 61)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u121 Z2940 121),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z988,Z3897,Z988,Z988⟩,Z1578,Z2324⟩,⟨⟨Z468,Z3246,Z468,Z468⟩,⟨(R u71 Z1152 71),Z3966,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1730,(R Z2429 u107 107)⟩,⟨⟨(R u6 Z648 6),Z3384,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1376,Z4037,Z1376,Z1376⟩,(R Z1902 u69 69),(R u59 Z2603 59)⟩,⟨⟨Z845,Z3656,Z845,Z845⟩,⟨Z1479,Z4106,Z1479,Z1479⟩,Z2145,Z2762⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3052,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1031,Z3913,Z1031,Z1031⟩,Z1613,Z2342⟩,⟨⟨(R Z524 u107 107),Z3271,(R Z524 u107 107),(R Z524 u107 107)⟩,⟨(R u120 Z1204 120),Z3984,(R u120 Z1204 120),(R u120 Z1204 120)⟩,Z1784,Z2465⟩,⟨⟨(R u7 Z697 7),Z3443,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1392,Z4054,Z1392,Z1392⟩,(R u70 Z1946 70),Z2650⟩,⟨⟨Z884,Z3719,Z884,Z884⟩,⟨Z1499,(R Z4124 u107 107),Z1499,Z1499⟩,Z2225,Z2796⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2819,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z895,Z3739,Z895,Z895⟩,⟨Z1511,(R Z4130 u107 107),Z1511,Z1511⟩,Z2230⟩,⟨⟨(R u71 Z313 71),Z3097,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1039,Z3918,Z1039,Z1039⟩,Z1618,Z2351⟩,⟨⟨Z534,Z3283,Z534,Z534⟩,⟨(R u121 Z1251 121),Z3989,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1807,Z2470⟩,⟨⟨(R u71 Z717 71),Z3469,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1403,Z4060,Z1403,Z1403⟩,Z1952,Z2661⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2847,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z937,Z3816,Z937,Z937⟩,⟨Z1531,Z4148,Z1531,Z1531⟩,Z2262⟩,⟨⟨(R u65 Z402 65),(R u121 Z3149 121),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1086 70),Z3936,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R (R Z1661 u41 41) u49 49),Z2374⟩,⟨⟨Z576,(R u120 Z3307 120),Z576,Z576⟩,⟨Z1300,Z4009,Z1300,Z1300⟩,Z1837,(R u121 Z2522 121)⟩,⟨⟨Z760,Z3524,Z760,Z760⟩,⟨Z1420,Z4077,Z1420,Z1420⟩,Z2005,(R u120 Z2685 120)⟩⟩,⟨⟨⟨Z188,(R u120 Z2900 120),Z188,Z188⟩,⟨Z976,Z3876,Z976,Z976⟩,Z1564,(R (R Z2297 u41 41) u61 61)⟩,⟨⟨Z443,(R Z3206 u122 122),Z443,Z443⟩,⟨(R u7 Z1122 7),Z3955,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1701,Z2392⟩,⟨⟨Z618,Z3339,Z618,Z618⟩,⟨Z1354,Z4025,Z1354,Z1354⟩,Z1880,Z2573⟩,⟨⟨(R u1 Z795 1),Z3611,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1457,Z4094,Z1457,Z1457⟩,(R u121 Z2098 121),Z2747⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1000,Z3902,Z1000,Z1000⟩,Z1584,Z2329⟩,⟨⟨Z477,Z3257,Z477,Z477⟩,⟨Z1163,Z3973,Z1163,Z1163⟩,Z1742,Z2435⟩,⟨⟨(R u70 Z667 70),Z3417,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1381,Z4042,Z1381,Z1381⟩,(R u6 Z1920 6),Z2630⟩,⟨⟨Z856,Z3690,Z856,Z856⟩,⟨Z1485,Z4112,Z1485,Z1485⟩,(R Z2164 u122 122),(R u120 Z2781 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u120 Z2834 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z902,Z3760,Z902,Z902⟩,⟨Z1516,Z4134,Z1516,Z1516⟩,Z2234⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z3101 u122 122) u123 123),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1048,Z3922,Z1048,Z1048⟩,Z1624,Z2359⟩,⟨⟨Z553,Z3294,Z553,Z553⟩,⟨(R u121 Z1258 121),Z3993,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1824,Z2478⟩,⟨⟨(R u71 Z726 71),Z3491,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1407,Z4064,Z1407,Z1407⟩,(R u7 Z1967 7),(R Z2672 u56 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u120 Z2886 120),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z947,Z3854,Z947,Z947⟩,⟨Z1535,Z4153,Z1535,Z1535⟩,Z2266⟩,⟨⟨(R u65 Z409 65),Z3172,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1095 70),Z3943,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1676 65),Z2379⟩,⟨⟨Z580,Z3313,Z580,Z580⟩,⟨Z1309,Z4013,Z1309,Z1309⟩,Z1846,(R u121 Z2529 121)⟩,⟨⟨Z772,Z3550,Z772,Z772⟩,⟨Z1424,Z4081,Z1424,Z1424⟩,(R Z2034 u56 56),Z2689⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u120 Z2906 120),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z980,Z3881,Z980,Z980⟩,Z1569,Z2303⟩,⟨⟨Z453,Z3211,Z453,Z453⟩,⟨(R u7 Z1130 7),(R Z3959 u107 107),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1710,Z2410⟩,⟨⟨(R Z627 u69 69),Z3372,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1365,Z4030,Z1365,Z1365⟩,Z1886,Z2586⟩,⟨⟨(R u65 Z828 65),Z3617,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1466,Z4099,Z1466,Z1466⟩,(R Z2112 u107 107),Z2751⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u59 (R u57 Z3003 57) 59),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1004,Z3906,Z1004,Z1004⟩,Z1595,Z2333⟩,⟨⟨Z484,(R Z3262 u123 123),Z484,Z484⟩,⟨(R Z1187 u56 56),Z3977,(R Z1187 u56 56),(R Z1187 u56 56)⟩,Z1746,Z2457⟩,⟨⟨(R u70 Z674 70),Z3432,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1385,Z4047,Z1385,Z1385⟩,(R u6 Z1925 6),(R Z2641 u123 123)⟩,⟨⟨Z868,Z3708,Z868,Z868⟩,⟨Z1490,Z4116,Z1490,Z1490⟩,(R Z2168 u122 122),Z2787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u120 Z2838 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z924,Z3778,Z924,Z924⟩,⟨Z1520,Z4139,Z1520,Z1520⟩,Z2238⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u121 Z3132 121),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1055 u69 69),Z3926,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1634,Z2363⟩,⟨⟨Z560,(R u120 Z3298 120),Z560,Z560⟩,⟨Z1269,Z3997,Z1269,Z1269⟩,Z1828,Z2482⟩,⟨⟨(R u71 Z732 71),Z3509,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1411,Z4068,Z1411,Z1411⟩,(R u71 Z1993 71),Z2677⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u120 Z2890 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z960,Z3862,Z960,Z960⟩,⟨Z1541,Z4159,Z1541,Z1541⟩,(R Z2270 u107 107)⟩,⟨⟨Z421,(R (R Z3181 u58 58) u61 61),Z421,Z421⟩,⟨(R u70 Z1102 70),Z3947,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u65 Z1684 65),Z2383⟩,⟨⟨(R Z601 u5 5),Z3320,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1319 u122 122),Z4017,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1850,Z2541⟩,⟨⟨Z781,Z3568,Z781,Z781⟩,⟨Z1431,Z4085,Z1431,Z1431⟩,(R u120 Z2043 120),Z2693⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u120 Z2910 120),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z984,Z3886,Z984,Z984⟩,Z1573,Z2311⟩,⟨⟨Z460,(R Z3235 u61 61),Z460,Z460⟩,⟨(R u71 Z1146 71),Z3963,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1724,Z2418⟩,⟨⟨(R u6 Z638 6),Z3378,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1373 u123 123),Z4034,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z1895,(R Z2592 u122 122)⟩,⟨⟨(R u65 Z835 65),Z3627,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1476,(R Z4103 u107 107),Z1476,Z1476⟩,(R (R Z2141 u41 41) u58 58),Z2759⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u59 (R u57 Z3013 57) 59),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1022,Z3910,Z1022,Z1022⟩,Z1609,Z2339⟩,⟨⟨Z506,Z3267,Z506,Z506⟩,⟨(R u120 Z1198 120),Z3981,(R u120 Z1198 120),(R u120 Z1198 120)⟩,Z1773,Z2462⟩,⟨⟨Z682,Z3437,Z682,Z682⟩,⟨Z1389,Z4051,Z1389,Z1389⟩,(R u70 Z1940 70),(R Z2646 u123 123)⟩,⟨⟨Z878,Z3715,Z878,Z878⟩,⟨Z1494,Z4121,Z1494,Z1494⟩,(R Z2192 u41 41),(R u120 Z2792 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2843,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z929,Z3793,Z929,Z929⟩,⟨Z1526,Z4144,Z1526,Z1526⟩,Z2242⟩,⟨⟨(R u1 Z373 1),(R u121 Z3142 121),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1073 6),Z3930,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1638,Z2368⟩,⟨⟨Z569,Z3302,Z569,Z569⟩,⟨(R (R Z1293 u25 25) u58 58),Z4002,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,Z1832,Z2486⟩,⟨⟨Z749,Z3515,Z749,Z749⟩,⟨Z1416,Z4072,Z1416,Z1416⟩,(R u71 Z2000 71),Z2681⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u120 Z2894 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z972,Z3868,Z972,Z972⟩,⟨Z1550,Z4166,Z1550,Z1550⟩,(R Z2274 u107 107)⟩,⟨⟨Z433,Z3193,Z433,Z433⟩,⟨(R u7 Z1113 7),Z3951,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1695,Z2387⟩,⟨⟨Z610,Z3331,Z610,Z610⟩,⟨(R u59 Z1342 59),Z4021,(R u59 Z1342 59),(R u59 Z1342 59)⟩,Z1866,(R (R Z2566 u49 49) u58 58)⟩,⟨⟨Z789,Z3591,Z789,Z789⟩,⟨(R (R Z1451 u25 25) u61 61),Z4090,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,(R u120 Z2051 120),(R (R Z2722 u49 49) u61 61)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u121 Z2941 121),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z992,Z3898,Z992,Z992⟩,Z1579,Z2325⟩,⟨⟨Z469,Z3247,Z469,Z469⟩,⟨(R u71 Z1153 71),Z3967,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1731,(R Z2430 u107 107)⟩,⟨⟨(R u6 Z651 6),Z3385,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1377,(R Z4038 u107 107),Z1377,Z1377⟩,(R Z1903 u69 69),Z2621⟩,⟨⟨Z846,Z3658,Z846,Z846⟩,⟨Z1480,Z4107,Z1480,Z1480⟩,Z2148,Z2770⟩⟩,⟨⟨⟨(R u71 Z309 71),(R u59 Z3060 59),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1032,Z3914,Z1032,Z1032⟩,Z1614,Z2343⟩,⟨⟨(R Z525 u107 107),Z3274,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨(R u120 Z1207 120),Z3985,(R u120 Z1207 120),(R u120 Z1207 120)⟩,(R Z1794 u107 107),Z2466⟩,⟨⟨(R u7 Z703 7),Z3445,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1393,Z4055,Z1393,Z1393⟩,(R u70 Z1947 70),Z2651⟩,⟨⟨Z886,Z3724,Z886,Z886⟩,⟨Z1500,(R Z4125 u107 107),Z1500,Z1500⟩,Z2226,Z2797⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2820,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z896,Z3746,Z896,Z896⟩,⟨Z1512,(R Z4131 u107 107),Z1512,Z1512⟩,Z2231⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3098,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1041,(R Z3919 u107 107),Z1041,Z1041⟩,Z1619,Z2356⟩,⟨⟨Z550,Z3291,Z550,Z550⟩,⟨(R u121 Z1252 121),Z3990,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1816,Z2472⟩,⟨⟨(R u71 Z720 71),Z3470,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1404,Z4061,Z1404,Z1404⟩,Z1958,Z2662⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2849,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z939,Z3817,Z939,Z939⟩,⟨Z1532,Z4150,Z1532,Z1532⟩,Z2263⟩,⟨⟨(R u65 Z403 65),(R u121 Z3150 121),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1089 70),Z3937,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1670 65),Z2376⟩,⟨⟨Z577,(R u120 Z3308 120),Z577,Z577⟩,⟨Z1303,Z4010,Z1303,Z1303⟩,Z1838,(R u121 Z2523 121)⟩,⟨⟨Z766,Z3531,Z766,Z766⟩,⟨Z1421,Z4078,Z1421,Z1421⟩,Z2011,(R u120 Z2686 120)⟩⟩,⟨⟨⟨Z189,(R u120 Z2902 120),Z189,Z189⟩,⟨Z977,Z3877,Z977,Z977⟩,Z1565,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨Z448,(R Z3207 u122 122),Z448,Z448⟩,⟨(R u7 Z1124 7),Z3956,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1704,Z2393⟩,⟨⟨Z619,Z3341,Z619,Z619⟩,⟨Z1356,Z4026,Z1356,Z1356⟩,Z1881,Z2577⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3613,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨Z1459,Z4095,Z1459,Z1459⟩,(R u121 Z2100 121),Z2748⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u59 (R u57 Z3000 57) 59),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1001,Z3903,Z1001,Z1001⟩,Z1585,Z2330⟩,⟨⟨Z478,(R Z3258 u123 123),Z478,Z478⟩,⟨Z1168,Z3974,Z1168,Z1168⟩,Z1743,Z2439⟩,⟨⟨(R u70 Z668 70),Z3424,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1382,Z4043,Z1382,Z1382⟩,(R u6 Z1921 6),Z2632⟩,⟨⟨Z858,Z3691,Z858,Z858⟩,⟨Z1486,(R Z4113 u107 107),Z1486,Z1486⟩,Z2165,(R u120 Z2782 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u120 Z2835 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z907,Z3762,Z907,Z907⟩,⟨Z1517,Z4135,Z1517,Z1517⟩,Z2235⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R Z3102 u122 122) u123 123),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1051 u69 69),Z3923,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1625,Z2360⟩,⟨⟨Z554,(R u120 Z3295 120),Z554,Z554⟩,⟨(R u121 Z1260 121),Z3994,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1825,Z2479⟩,⟨⟨(R u71 Z727 71),Z3500,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1408,Z4065,Z1408,Z1408⟩,(R u7 Z1974 7),(R u120 Z2674 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u120 Z2887 120),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z950,Z3859,Z950,Z950⟩,⟨Z1536,Z4155,Z1536,Z1536⟩,Z2267⟩,⟨⟨(R u65 Z411 65),Z3178,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1097 70),Z3944,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u65 Z1679 65),Z2380⟩,⟨⟨Z590,Z3317,Z590,Z590⟩,⟨Z1312,Z4014,Z1312,Z1312⟩,Z1847,(R u121 Z2531 121)⟩,⟨⟨Z775,Z3563,Z775,Z775⟩,⟨Z1426,Z4082,Z1426,Z1426⟩,(R Z2035 u56 56),(R u120 Z2690 120)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u120 Z2907 120),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z981,Z3882,Z981,Z981⟩,Z1570,Z2304⟩,⟨⟨Z454,(R u59 Z3217 59),Z454,Z454⟩,⟨(R u71 Z1139 71),(R Z3960 u107 107),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1720,Z2411⟩,⟨⟨(R Z628 u69 69),Z3373,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1370 u123 123),Z4031,(R Z1370 u123 123),(R Z1370 u123 123)⟩,Z1889,(R Z2588 u122 122)⟩,⟨⟨(R u65 Z830 65),Z3619,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1468,Z4100,Z1468,Z1468⟩,Z2117,Z2752⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u59 (R u57 Z3010 57) 59),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1011,Z3907,Z1011,Z1011⟩,Z1601,Z2334⟩,⟨⟨Z500,(R Z3263 u123 123),Z500,Z500⟩,⟨(R u120 Z1193 120),Z3978,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1748,Z2458⟩,⟨⟨(R u70 Z676 70),Z3433,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1386,Z4048,Z1386,Z1386⟩,Z1926,(R Z2642 u123 123)⟩,⟨⟨Z873,Z3710,Z873,Z873⟩,⟨Z1491,Z4117,Z1491,Z1491⟩,(R Z2169 u122 122),Z2788⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u120 Z2839 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z925,Z3780,Z925,Z925⟩,⟨Z1522,Z4140,Z1522,Z1522⟩,Z2239⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u121 Z3136 121),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1056 u69 69),Z3927,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1635,Z2365⟩,⟨⟨Z563,(R u120 Z3299 120),Z563,Z563⟩,⟨(R Z1290 u25 25),Z3999,(R Z1290 u25 25),(R Z1290 u25 25)⟩,Z1829,Z2483⟩,⟨⟨Z735,Z3510,Z735,Z735⟩,⟨Z1412,Z4069,Z1412,Z1412⟩,(R u71 Z1994 71),(R u120 Z2678 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u120 Z2891 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z961,Z3863,Z961,Z961⟩,⟨Z1543,Z4160,Z1543,Z1543⟩,(R Z2271 u107 107)⟩,⟨⟨Z424,(R Z3182 u61 61),Z424,Z424⟩,⟨(R u70 Z1103 70),Z3948,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u65 Z1685 65),Z2384⟩,⟨⟨(R Z602 u5 5),Z3321,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1320 u122 122),Z4018,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1851,(R (R Z2562 u49 49) u58 58)⟩,⟨⟨Z784,Z3569,Z784,Z784⟩,⟨Z1436,Z4087,Z1436,Z1436⟩,(R u120 Z2045 120),Z2697⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u120 Z2911 120),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z985,Z3895,Z985,Z985⟩,Z1575,Z2317⟩,⟨⟨Z463,Z3240,Z463,Z463⟩,⟨(R u71 Z1148 71),Z3964,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1725,Z2422⟩,⟨⟨(R u6 Z642 6),Z3380,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1374 u123 123),Z4035,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R Z1900 u69 69),(R Z2593 u122 122)⟩,⟨⟨(R u65 Z837 65),Z3653,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1477,Z4104,Z1477,Z1477⟩,(R (R Z2142 u41 41) u58 58),Z2760⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u59 (R u57 Z3014 57) 59),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1025 u5 5),Z3911,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1610,Z2340⟩,⟨⟨Z512,Z3268,Z512,Z512⟩,⟨Z1200,Z3982,Z1200,Z1200⟩,Z1775,Z2463⟩,⟨⟨Z686,Z3439,Z686,Z686⟩,⟨Z1390,Z4052,Z1390,Z1390⟩,(R u70 Z1941 70),Z2647⟩,⟨⟨Z880,Z3716,Z880,Z880⟩,⟨Z1496,Z4122,Z1496,Z1496⟩,Z2223,(R u120 Z2793 120)⟩⟩⟩,⟨⟨⟨⟨Z35,Z2844,Z35,Z35⟩,⟨Z931,Z3801,Z931,Z931⟩,⟨Z1528,Z4145,Z1528,Z1528⟩,Z2243⟩,⟨⟨(R (R Z391 u25 25) u41 41),(R u121 Z3143 121),(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u6 Z1076 6),Z3933,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1639,Z2369⟩,⟨⟨Z571,Z3303,Z571,Z571⟩,⟨(R (R Z1294 u25 25) u58 58),Z4003,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,Z1833,Z2487⟩,⟨⟨Z751,Z3517,Z751,Z751⟩,⟨Z1417,Z4074,Z1417,Z1417⟩,(R u71 Z2002 71),Z2682⟩⟩,⟨⟨⟨Z161,(R u120 Z2895 120),Z161,Z161⟩,⟨Z973,Z3873,Z973,Z973⟩,⟨Z1559,Z4167,Z1559,Z1559⟩,Z2276⟩,⟨⟨Z434,Z3200,Z434,Z434⟩,⟨(R u7 Z1116 7),Z3952,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1696,Z2388⟩,⟨⟨Z612,Z3333,Z612,Z612⟩,⟨Z1349,(R Z4022 u107 107),Z1349,Z1349⟩,Z1869,(R Z2567 u58 58)⟩,⟨⟨Z790,Z3593,Z790,Z790⟩,⟨(R (R Z1453 u25 25) u61 61),Z4091,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,(R u120 Z2054 120),(R (R Z2725 u49 49) u61 61)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u121 Z2942 121),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z993,Z3899,Z993,Z993⟩,Z1581,Z2326⟩,⟨⟨Z472,Z3251,Z472,Z472⟩,⟨(R u71 Z1155 71),Z3968,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1733,(R Z2431 u107 107)⟩,⟨⟨(R u6 Z653 6),Z3386,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1378,Z4039,Z1378,Z1378⟩,(R u6 Z1909 6),Z2624⟩,⟨⟨Z847,Z3660,Z847,Z847⟩,⟨Z1481,Z4108,Z1481,Z1481⟩,Z2154,Z2771⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z3078 u58 58),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1034,Z3915,Z1034,Z1034⟩,Z1615,Z2345⟩,⟨⟨(R Z526 u107 107),Z3276,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨Z1210,Z3986,Z1210,Z1210⟩,(R Z1796 u107 107),Z2467⟩,⟨⟨(R u7 Z706 7),Z3446,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1394,Z4056,Z1394,Z1394⟩,(R u70 Z1949 70),Z2655⟩,⟨⟨Z889,Z3733,Z889,Z889⟩,⟨Z1508,(R Z4126 u107 107),Z1508,Z1508⟩,Z2227,Z2804⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2821,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z897,Z3756,Z897,Z897⟩,⟨Z1513,Z4132,Z1513,Z1513⟩,Z2232⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R Z3099 u122 122) u123 123),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1043,(R Z3920 u107 107),Z1043,Z1043⟩,Z1620,Z2357⟩,⟨⟨Z551,(R u120 Z3292 120),Z551,Z551⟩,⟨(R u121 Z1255 121),Z3991,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1821,Z2473⟩,⟨⟨(R u71 Z721 71),Z3477,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1405,Z4062,Z1405,Z1405⟩,(R u7 Z1962 7),Z2663⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2850,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z942,Z3823,Z942,Z942⟩,⟨Z1533,Z4151,Z1533,Z1533⟩,Z2264⟩,⟨⟨(R u65 Z405 65),Z3155,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1091 70),Z3938,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1673 65),Z2377⟩,⟨⟨Z578,Z3309,Z578,Z578⟩,⟨Z1306,Z4011,Z1306,Z1306⟩,Z1839,(R u121 Z2525 121)⟩,⟨⟨Z768,Z3545,Z768,Z768⟩,⟨Z1422,Z4079,Z1422,Z1422⟩,Z2016,Z2687⟩⟩,⟨⟨⟨Z190,(R u120 Z2903 120),Z190,Z190⟩,⟨Z978,Z3878,Z978,Z978⟩,Z1566,(R (R Z2301 u41 41) u61 61)⟩,⟨⟨Z450,(R Z3209 u122 122),Z450,Z450⟩,⟨(R u7 Z1127 7),Z3957,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1705,Z2394⟩,⟨⟨Z622,Z3351,Z622,Z622⟩,⟨Z1359,Z4027,Z1359,Z1359⟩,Z1883,Z2580⟩,⟨⟨(R u65 Z821 65),Z3615,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1462,Z4096,Z1462,Z1462⟩,(R u121 Z2107 121),Z2749⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u59 (R u57 Z3001 57) 59),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1002,Z3904,Z1002,Z1002⟩,Z1586,Z2331⟩,⟨⟨Z480,(R Z3259 u123 123),Z480,Z480⟩,⟨Z1174,Z3975,Z1174,Z1174⟩,Z1744,Z2442⟩,⟨⟨(R u70 Z670 70),Z3425,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1383,Z4045,Z1383,Z1383⟩,(R u6 Z1923 6),Z2633⟩,⟨⟨Z860,Z3696,Z860,Z860⟩,⟨Z1487,Z4114,Z1487,Z1487⟩,(R Z2166 u122 122),(R u120 Z2783 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u120 Z2836 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z919,Z3763,Z919,Z919⟩,⟨Z1518,Z4137,Z1518,Z1518⟩,Z2236⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3103 u123 123),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1053 u69 69),Z3924,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1626,Z2361⟩,⟨⟨Z556,Z3296,Z556,Z556⟩,⟨(R u121 Z1261 121),(R Z3995 u107 107),(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1826,Z2480⟩,⟨⟨(R u71 Z729 71),Z3501,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1409,Z4066,Z1409,Z1409⟩,(R u71 Z1988 71),Z2675⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u120 Z2888 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z951,Z3860,Z951,Z951⟩,⟨Z1537,Z4156,Z1537,Z1537⟩,Z2268⟩,⟨⟨(R u65 Z412 65),(R (R Z3179 u58 58) u61 61),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1099 70),Z3945,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u65 Z1681 65),Z2381⟩,⟨⟨Z596,Z3318,Z596,Z596⟩,⟨(R Z1317 u122 122),Z4015,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1848,(R u121 Z2532 121)⟩,⟨⟨Z777,Z3564,Z777,Z777⟩,⟨Z1427,Z4083,Z1427,Z1427⟩,Z2038,(R u120 Z2691 120)⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u120 Z2908 120),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z982,Z3883,Z982,Z982⟩,Z1571,Z2305⟩,⟨⟨Z457,(R u59 Z3228 59),Z457,Z457⟩,⟨(R u71 Z1142 71),Z3961,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1721,Z2412⟩,⟨⟨(R Z630 u69 69),Z3375,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1371 u123 123),Z4032,(R Z1371 u123 123),(R Z1371 u123 123)⟩,Z1890,(R Z2589 u122 122)⟩,⟨⟨(R u65 Z832 65),Z3620,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1471,Z4101,Z1471,Z1471⟩,(R (R Z2138 u41 41) u58 58),Z2753⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u59 (R u57 Z3011 57) 59),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1013,Z3908,Z1013,Z1013⟩,Z1607,Z2335⟩,⟨⟨Z501,Z3264,Z501,Z501⟩,⟨Z1194,Z3979,Z1194,Z1194⟩,Z1751,Z2460⟩,⟨⟨(R u70 Z677 70),Z3434,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1387,Z4049,Z1387,Z1387⟩,(R u70 Z1935 70),(R Z2644 u123 123)⟩,⟨⟨Z875,Z3712,Z875,Z875⟩,⟨Z1492,Z4118,Z1492,Z1492⟩,(R u59 Z2180 59),(R u120 Z2790 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u120 Z2840 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z926,Z3782,Z926,Z926⟩,⟨Z1523,Z4141,Z1523,Z1523⟩,Z2240⟩,⟨⟨Z368,(R u121 Z3137 121),Z368,Z368⟩,⟨Z1057,Z3928,Z1057,Z1057⟩,Z1636,Z2366⟩,⟨⟨Z564,Z3300,Z564,Z564⟩,⟨(R (R Z1291 u25 25) u58 58),Z4000,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,Z1830,Z2484⟩,⟨⟨Z739,Z3512,Z739,Z739⟩,⟨Z1414,Z4070,Z1414,Z1414⟩,(R u71 Z1997 71),(R u120 Z2679 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u120 Z2892 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z964,Z3864,Z964,Z964⟩,⟨Z1544,Z4161,Z1544,Z1544⟩,(R Z2272 u107 107)⟩,⟨⟨Z425,(R (R Z3183 u58 58) u61 61),Z425,Z425⟩,⟨Z1105,Z3949,Z1105,Z1105⟩,Z1687,Z2385⟩,⟨⟨Z607,Z3322,Z607,Z607⟩,⟨(R Z1321 u122 122),Z4019,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1852,(R (R Z2563 u49 49) u58 58)⟩,⟨⟨Z786,Z3570,Z786,Z786⟩,⟨Z1442,Z4088,Z1442,Z1442⟩,Z2048,Z2700⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u121 Z2939 121),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z986,Z3896,Z986,Z986⟩,Z1576,Z2323⟩,⟨⟨Z466,Z3241,Z466,Z466⟩,⟨(R u71 Z1150 71),Z3965,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1727,Z2424⟩,⟨⟨(R u6 Z644 6),Z3382,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1375,Z4036,Z1375,Z1375⟩,(R Z1901 u69 69),Z2594⟩,⟨⟨Z840,Z3654,Z840,Z840⟩,⟨Z1478,Z4105,Z1478,Z1478⟩,(R Z2143 u58 58),Z2761⟩⟩,⟨⟨⟨(R u71 Z303 71),(R u59 (R u57 Z3015 57) 59),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1027 u5 5),Z3912,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1612,Z2341⟩,⟨⟨(R Z522 u107 107),Z3270,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨(R u120 Z1202 120),Z3983,(R u120 Z1202 120),(R u120 Z1202 120)⟩,Z1778,Z2464⟩,⟨⟨(R u7 Z694 7),Z3441,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1391,(R Z4053 u107 107),Z1391,Z1391⟩,(R u70 Z1944 70),Z2649⟩,⟨⟨Z882,Z3718,Z882,Z882⟩,⟨Z1497,(R Z4123 u107 107),Z1497,Z1497⟩,Z2224,(R u120 Z2794 120)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2845,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z933,Z3803,Z933,Z933⟩,⟨Z1529,Z4146,Z1529,Z1529⟩,Z2260⟩,⟨⟨(R u65 Z396 65),(R u121 Z3144 121),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1077 6),Z3934,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1640,Z2371⟩,⟨⟨Z574,(R u120 Z3304 120),Z574,Z574⟩,⟨(R Z1295 u58 58),Z4004,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1834,(R u121 Z2516 121)⟩,⟨⟨Z755,Z3519,Z755,Z755⟩,⟨Z1418,Z4075,Z1418,Z1418⟩,(R u71 Z2003 71),Z2683⟩⟩,⟨⟨⟨Z164,(R u120 Z2896 120),Z164,Z164⟩,⟨Z974,Z3874,Z974,Z974⟩,Z1560,Z2280⟩,⟨⟨Z437,Z3204,Z437,Z437⟩,⟨(R u7 Z1118 7),Z3953,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1698,Z2389⟩,⟨⟨Z613,Z3335,Z613,Z613⟩,⟨Z1350,Z4023,Z1350,Z1350⟩,(R Z1875 u5 5),Z2568⟩,⟨⟨Z791,Z3596,Z791,Z791⟩,⟨Z1455,(R Z4092 u107 107),Z1455,Z1455⟩,Z2059,Z2729⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u121 Z2943 121),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z998,Z3900,Z998,Z998⟩,Z1582,Z2327⟩,⟨⟨Z473,Z3252,Z473,Z473⟩,⟨(R u71 Z1156 71),Z3969,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1736,(R Z2433 u107 107)⟩,⟨⟨(R u70 Z661 70),Z3388,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1379,Z4040,Z1379,Z1379⟩,(R u6 Z1912 6),Z2626⟩,⟨⟨Z849,Z3661,Z849,Z849⟩,⟨Z1482,Z4110,Z1482,Z1482⟩,Z2156,(R Z2776 u56 56)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3095,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1035,Z3916,Z1035,Z1035⟩,Z1616,Z2346⟩,⟨⟨Z527,Z3277,Z527,Z527⟩,⟨(R u121 Z1246 121),Z3987,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R Z1798 u107 107),Z2468⟩,⟨⟨Z709,Z3462,Z709,Z709⟩,⟨Z1395,Z4057,Z1395,Z1395⟩,(R u70 Z1950 70),Z2656⟩,⟨⟨Z892,Z3735,Z892,Z892⟩,⟨Z1509,(R Z4127 u107 107),Z1509,Z1509⟩,Z2228,Z2806⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458753 ok2458753)
