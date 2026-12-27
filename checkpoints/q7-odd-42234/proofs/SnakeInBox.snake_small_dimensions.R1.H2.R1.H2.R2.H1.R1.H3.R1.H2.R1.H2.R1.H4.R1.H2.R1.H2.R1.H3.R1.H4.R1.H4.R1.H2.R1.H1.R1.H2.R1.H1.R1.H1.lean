import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s1095566 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 132507057823949) (lf 155653) (lf 155653)) (node (lf 100616656707747) (lf 3506497) (lf 100616656707747) (lf 100616656707747)) (node (lf 69823350956087) (lf 126457259802696) (lf 69823350956087) (lf 69823350956087)) (lf 66526426865737)) (node (node (lf 1695903) (lf 2056371) (lf 1695903) (lf 1695903)) (node (lf 12685025453) (lf 3539321) (lf 12685025453) (lf 12685025453)) (lf 4765294659) (lf 1826911)) (node (node (lf 13745439023113) (lf 1153061709118554302) (lf 13745439023113) (lf 13745439023113)) (node (lf 103916265447573) (lf 13422878792) (lf 103916265447573) (lf 103916265447573)) (lf 99135754527527676485861384) (lf 9445746397716005191888)) (node (node (lf 10671579287) (lf 3178765) (lf 10671579287) (lf 10671579287)) (node (lf 136901614182553) (lf 109962437656616) (lf 136901614182553) (lf 136901614182553)) (lf 16040714439) (lf 66527500738601))) (node (node (node (lf 172037) (lf 17114734831) (lf 172037) (lf 172037)) (node (lf 57727649128487) (lf 3178833) (lf 57727649128487) (lf 57727649128487)) (node (lf 140200686117039) (lf 125358687682646) (lf 140200686117039) (lf 140200686117039)) (lf 136903761928345)) (node (node (lf 12013707411) (lf 13872528070709319761976) (lf 12013707411) (lf 12013707411)) (node (lf 12819243183) (lf 139269) (lf 12819243183) (lf 12819243183)) (lf 55530236715075) (lf 123710025195727)) (node (node (lf 7969822190145161576596) (lf 70926889590881) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 101717107957911) (lf 17046683655) (lf 101717107957911) (lf 101717107957911)) (lf 7969930299079227113608) (lf 13134568226422339960868)) (node (node (lf 88521357631641) (lf 3408153) (lf 88521357631641) (lf 88521357631641)) (node (lf 103916399648939) (lf 117659824472116) (lf 103916399648939) (lf 103916399648939)) (lf 132505178579145) (lf 136905372803301))) (node (node (node (lf 1122313) (lf 1974385) (lf 1122313) (lf 1122313)) (node (lf 128104447385737) (lf 3318163) (lf 128104447385737) (lf 128104447385737)) (node (lf 35738356260913) (lf 136354475212896) (lf 35738356260913) (lf 35738356260913)) (lf 122610245066955)) (node (node (lf 99516071190675) (lf 17114816731) (lf 99516071190675) (lf 99516071190675)) (node (lf 62126769446953) (lf 13422362629) (lf 62126769446953) (lf 62126769446953)) (lf 47834058006599) (lf 8265145767599913156766)) (node (node (lf 120407194820755) (lf 141304358904001) (lf 120407194820755) (lf 120407194820755)) (node (lf 35737953558553) (lf 15033573472) (lf 35737953558553) (lf 35737953558553)) (lf 981897982156300482) (lf 61029942616103)) (node (node (lf 12013854883) (lf 3408169) (lf 12013854883) (lf 12013854883)) (node (lf 68723839311931) (lf 125356540198966) (lf 68723839311931) (lf 68723839311931)) (lf 12544200349672429617172) (lf 16040960203))) (node (node (node (lf 1286277) (lf 141303419363565) (lf 1286277) (lf 1286277)) (node (lf 11611234467) (lf 3539303) (lf 11611234467) (lf 11611234467)) (node (lf 106115691421881) (lf 139654620758136) (lf 106115691421881) (lf 106115691421881)) (lf 53332555767885)) (node (node (lf 87421443301523) (lf 1153060609606910140) (lf 87421443301523) (lf 87421443301523)) (node (lf 12550840499) (lf 16643981317) (lf 12550840499) (lf 12550840499)) (lf 127008023044291) (lf 106390194929471084095537184)) (node (node (lf 14832378013) (lf 3187075) (lf 14832378013) (lf 14832378013)) (node (lf 101717107974297) (lf 105563317338136) (lf 101717107974297) (lf 101717107974297)) (lf 1695823) (lf 8781695141208057757862)) (node (node (lf 125906229469349) (lf 3424567) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115557138589) (lf 139650460008506) (lf 106115557138589) (lf 106115557138589)) (lf 999917878962077846) (lf 68727060930661)))) (node (node (node (node (lf 1204357) (lf 139104127590605) (lf 1204357) (lf 1204357)) (node (lf 127005875314855) (lf 3342661) (lf 127005875314855) (lf 127005875314855)) (node (lf 69823216705583) (lf 139651399532616) (lf 69823216705583) (lf 69823216705583)) (lf 53332287234073)) (node (node (lf 139273) (lf 137454121795762) (lf 139273) (lf 139273)) (node (lf 15906349229) (lf 3416479) (lf 15906349229) (lf 15906349229)) (lf 13356277955) (lf 53332690001999)) (node (node (lf 84628054252200188107210772) (lf 2105473) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 846777897163571348) (lf 14362402902) (lf 846777897163571348) (lf 846777897163571348)) (lf 128107132035271) (lf 9445746397715736690848)) (node (node (lf 14966579351) (lf 3293453) (lf 14966579351) (lf 14966579351)) (node (lf 9150449853405299277976) (lf 123156577386536) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 53331750412361) (lf 62129453998121))) (node (node (node (lf 1220741) (lf 132507192058063) (lf 1220741) (lf 1220741)) (node (lf 89464347826474012186542088) (lf 3473749) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 140200551866551) (lf 138552827412566) (lf 140200551866551) (lf 140200551866551)) (lf 1794139)) (node (node (lf 14161207443) (lf 136904835801273) (lf 14161207443) (lf 14161207443)) (node (lf 16040452267) (lf 10200743941) (lf 16040452267) (lf 16040452267)) (lf 97926681115943859833552900) (lf 140202833862871)) (node (node (lf 1269787) (lf 70926889394241) (lf 1269787) (lf 1269787)) (node (lf 7010591510958326464662) (lf 12080021521) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 8560262142083443753096) (lf 130307497681061)) (node (node (lf 123708011454617) (lf 3522841) (lf 123708011454617) (lf 123708011454617)) (node (lf 105015911276699) (lf 126455917625396) (lf 105015911276699) (lf 105015911276699)) (lf 8855378520966094717072) (lf 136904835899561))) (node (node (node (lf 79791760605864921497911300) (lf 62129856913489) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8560118009301034123428) (lf 3473761) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 35738222010417) (lf 131956697071716) (lf 35738222010417) (lf 35738222010417)) (lf 9224371956933029675210)) (node (node (lf 810733704834072708) (lf 16846119099) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 106114751783081) (lf 14362001413) (lf 106114751783081) (lf 106114751783081)) (lf 56630687883331) (lf 9371950412022486253726)) (node (node (lf 981871590655615122) (lf 141304224751809) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 66524279136281) (lf 15436226662) (lf 66524279136281) (lf 66524279136281)) (lf 7315628109) (lf 1612345848116068390)) (node (node (lf 8338730055520019054755) (lf 3522857) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 68723839311925) (lf 138550679928886) (lf 68723839311925) (lf 68723839311925)) (lf 1540282755513507910) (lf 15906463915))) (node (node (node (lf 1679517) (lf 141303419347177) (lf 1679517) (lf 1679517)) (node (lf 12550791339) (lf 3375473) (lf 12550791339) (lf 12550791339)) (lf 141300197744825) (lf 123709890977997)) (node (node (lf 118208171548823) (lf 2089087) (lf 118208171548823) (lf 118208171548823)) (node (lf 12282388643) (lf 17046683653) (lf 12282388643) (lf 12282388643)) (lf 8486466154191170060422) (lf 123710025212121)) (node (node (lf 8117414157133615939732) (lf 3252619) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 101717107875993) (lf 119856968712216) (lf 101717107875993) (lf 101717107875993)) (lf 7449731147) (lf 1908841)) (node (node (lf 8412526040113757855876) (lf 3359035) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 139100905971885) (lf 119859653066816) (lf 139100905971885) (lf 139100905971885)) (lf 48934106603593) (lf 68727060930605)))) (node (node (node (node (lf 1335431) (lf 69826572574823) (lf 1335431) (lf 1335431)) (node (lf 127005875364007) (lf 3342663) (lf 127005875364007) (lf 127005875364007)) (node (lf 96114251527134608856825886) (lf 15301640276) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 136904298930391)) (node (node (lf 1187977) (lf 991285) (lf 1187977) (lf 1187977)) (node (lf 4228259887) (lf 3441023) (lf 4228259887) (lf 4228259887)) (lf 13624729795) (lf 69825498701855)) (node (node (lf 88520954929301) (lf 70927023841345) (lf 88520954929301) (lf 88520954929301)) (node (lf 1499191) (lf 15301927012) (lf 1499191) (lf 1499191)) (lf 119311039013061) (lf 15369789635)) (node (node (lf 35736342749209) (lf 3244303) (lf 35736342749209) (lf 35736342749209)) (node (lf 34638576050203) (lf 136350717116456) (lf 34638576050203) (lf 34638576050203)) (lf 62128917192781) (lf 128108608659657))) (node (node (node (lf 73735) (lf 17114718439) (lf 73735) (lf 73735)) (node (lf 92919941079177) (lf 3473751) (lf 92919941079177) (lf 92919941079177)) (node (lf 140200551833759) (lf 126458467762266) (lf 140200551833759) (lf 140200551833759)) (lf 1558297154224209946)) (node (node (lf 1220629) (lf 136904768684216) (lf 1220629) (lf 1220629)) (node (lf 8781505959783715651750) (lf 12080021509) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 918844288368394372) (lf 122610245099727)) (node (node (lf 10404224882845128286226) (lf 70926084087873) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 855785096552431766) (lf 12483436602) (lf 855785096552431766) (lf 855785096552431766)) (lf 120410416455883) (lf 128108474179749)) (node (node (lf 8265006124671624741008) (lf 3277083) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 9224227824150620029082) (lf 139650057355316) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 14698602707) (lf 132506789159081))) (node (node (node (lf 7379454313395251101828) (lf 62129722499121) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8560118009301034107016) (lf 3375461) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 35737953509409) (lf 131956831289446) (lf 35737953509409) (lf 35737953509409)) (lf 9224362949183415074970)) (node (node (lf 47830433718291) (lf 141304224768221) (lf 47830433718291) (lf 47830433718291)) (node (lf 132504104607917) (lf 15033171973) (lf 132504104607917) (lf 132504104607917)) (lf 98531217821735768159698950) (lf 53332689952801)) (node (node (lf 6241394717) (lf 141303956250849) (lf 6241394717) (lf 6241394717)) (node (lf 31339638497305) (lf 16912449553) (lf 31339638497305) (lf 31339638497305)) (lf 15906480331) (lf 131407277777095)) (node (node (lf 95119098552483) (lf 3457327) (lf 95119098552483) (lf 95119098552483)) (node (lf 106115557187741) (lf 12482936890) (lf 106115557187741) (lf 106115557187741)) (lf 119311441748119) (lf 15235375275))) (node (node (node (lf 9961593105864873607174) (lf 9445818464107210014928) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 7315234859) (lf 3506545) (lf 7315234859) (lf 7315234859)) (lf 106115288670369) (lf 139103053766813)) (node (node (lf 118209782145171) (lf 14093889002892771967038) (lf 118209782145171) (lf 118209782145171)) (node (lf 6863008549520194945170) (lf 1187975) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 44535120453701) (lf 123710025179297)) (node (node (lf 4228128799) (lf 3449251) (lf 4228128799) (lf 4228128799)) (node (lf 106115288703129) (lf 131951596797976) (lf 106115288703129) (lf 106115288703129)) (lf 14027448523) (lf 66528037642343)) (node (node (lf 30239724216359) (lf 3522875) (lf 30239724216359) (lf 30239724216359)) (node (lf 9298023808193998979228) (lf 131954281152576) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 66526963769431) (lf 16175177933)))) (node (node (node (node (lf 1597603) (lf 69826572574767) (lf 1597603) (lf 1597603)) (node (lf 8486322024707362447494) (lf 3457353) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 140200686117051) (lf 16912449620) (lf 140200686117051) (lf 140200686117051)) (lf 136903762043033)) (node (node (lf 1204243) (lf 827477) (lf 1204243) (lf 1204243)) (node (lf 7449468967) (lf 57349) (lf 7449468967) (lf 7449468967)) (lf 15235375299) (lf 69825364451407)) (node (node (lf 119307817394325) (lf 70927023743073) (lf 119307817394325) (lf 119307817394325)) (node (lf 1396149973103861798) (lf 16643981319) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 128106595131529) (lf 15504007331)) (node (node (lf 53330676293661) (lf 3211543) (lf 53330676293661) (lf 53330676293661)) (node (lf 1414164371814563866) (lf 102266661453876) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 123709085573321) (lf 132506789404841))) (node (node (node (lf 1122439) (lf 17114718383) (lf 1122439) (lf 1122439)) (node (lf 128104447402121) (lf 3391835) (lf 128104447402121) (lf 128104447402121)) (node (lf 9371810785588751483038) (lf 139652607492186) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 122610379350171)) (node (node (lf 46731190542357) (lf 2072827) (lf 46731190542357) (lf 46731190542357)) (node (lf 62125695688745) (lf 12482723845) (lf 62125695688745) (lf 62125695688745)) (lf 1026932878649892996) (lf 140202699612319)) (node (node (lf 102814874558611) (lf 141304359002305) (lf 102814874558611) (lf 102814874558611)) (node (lf 31339772813353) (lf 1187924) (lf 31339772813353) (lf 31339772813353)) (lf 14698520779) (lf 1044961022799544484)) (node (node (lf 11476967587) (lf 3277089) (lf 11476967587) (lf 11476967587)) (node (lf 1548349) (lf 12214501430) (lf 1548349) (lf 1548349)) (lf 14698569875) (lf 8855486620552901755048))) (node (node (node (lf 9887797121271134814212) (lf 111225898279995991998988336) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1342097980676988962) (lf 3408231) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 96718788228421268288241696) (lf 136355548954736) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 53332555817037)) (node (node (lf 30238650327059) (lf 141304224653501) (lf 30238650327059) (lf 30238650327059)) (node (lf 8855301943827497320592) (lf 15435874309) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 118211393167559) (lf 53332287299617)) (node (node (lf 12684861595) (lf 9482770506746634698944) (lf 12684861595) (lf 12684861595)) (node (lf 66524816023577) (lf 92369177608216) (lf 66524816023577) (lf 66524816023577)) (lf 14832738501) (lf 127008828350631)) (node (node (lf 125905692565667) (lf 3391797) (lf 125905692565667) (lf 125905692565667)) (node (lf 139100906021045) (lf 126456320278586) (lf 139100906021045) (lf 139100906021045)) (lf 122609976533143) (lf 1126030764565676202))) (node (node (node (lf 1302663) (lf 9445818464106941382832) (lf 1302663) (lf 1302663)) (node (lf 11611234469) (lf 3424633) (lf 11611234469) (lf 11611234469)) (lf 9445602264933595480224) (lf 1008927827197264028)) (node (node (lf 7896026205551489900678) (lf 141304358887615) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 103915996995749) (lf 12080701492) (lf 103915996995749) (lf 103915996995749)) (lf 99135754527527676485877828) (lf 141302345474265)) (node (node (lf 86441664369572614550798358) (lf 3383707) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 136901614280857) (lf 98967321215016) (lf 136901614280857) (lf 136901614280857)) (lf 13893198023) (lf 66527500754985)) (node (node (lf 56628540137507) (lf 3375425) (lf 56628540137507) (lf 56628540137507)) (node (lf 35738356244511) (lf 13422461000) (lf 35738356244511) (lf 35738356244511)) (lf 66526426882073) (lf 15906676909))))) (node (node (node (node (node (lf 286725) (lf 132507057823917) (lf 286725) (lf 286725)) (node (lf 127004935774371) (lf 3522881) (lf 127004935774371) (lf 127004935774371)) (node (lf 69823350956079) (lf 131954818023496) (lf 69823350956079) (lf 69823350956079)) (lf 48933972287513)) (node (node (lf 1695919) (lf 1859795) (lf 1695919) (lf 1695919)) (node (lf 15906250925) (lf 3187075) (lf 15906250925) (lf 15906250925)) (lf 5033730115) (lf 53332690034775)) (node (node (lf 31338296188951) (lf 1153061709118423230) (lf 31338296188951) (lf 31338296188951)) (node (lf 101716973625493) (lf 688135) (lf 101716973625493) (lf 101716973625493)) (lf 114912455614661) (lf 8302034753247350751392)) (node (node (lf 12819095707) (lf 3195149) (lf 12819095707) (lf 12819095707)) (node (lf 7084382990303170461848) (lf 11274977320) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 16040845519) (lf 57731139051561))) (node (node (node (lf 303109) (lf 16175194319) (lf 303109) (lf 303109)) (node (lf 89462576903014139050622984) (lf 3375445) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 140200686117023) (lf 126458199326806) (lf 140200686117023) (lf 140200686117023)) (lf 1117015867454570696)) (node (node (lf 14161191059) (lf 141303956185305) (lf 14161191059) (lf 14161191059)) (node (lf 16040468655) (lf 1187845) (lf 16040468655) (lf 16040468655)) (lf 46734412161093) (lf 140202833862875)) (node (node (lf 7969822186296669536392) (lf 70926889590849) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105015777091735) (lf 17046757502) (lf 105015777091735) (lf 105015777091735)) (lf 8560226109437932765320) (lf 130307766132963)) (node (node (lf 106113677893785) (lf 3424537) (lf 106113677893785) (lf 106113677893785)) (node (lf 103916399648923) (lf 119858847760436) (lf 103916399648923) (lf 103916399648923)) (lf 132506252353741) (lf 132506789388489))) (node (node (node (lf 40134926082057) (lf 70926084202605) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716705222793) (lf 3375457) (lf 101716705222793) (lf 101716705222793)) (node (lf 70922862583869) (lf 138553498501216) (lf 70922862583869) (lf 70922862583869)) (lf 122610245066907)) (node (node (lf 99516339626131) (lf 17114816699) (lf 99516339626131) (lf 99516339626131)) (node (lf 91880723694654925561987088) (lf 13422862408) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 56630151028807) (lf 9371954918371161194654)) (node (node (lf 120409073901723) (lf 141304358772929) (lf 120409073901723) (lf 120409073901723)) (node (lf 66524816023607) (lf 15301640209) (lf 66524816023607) (lf 66524816023607)) (lf 1679437) (lf 61029808136231)) (node (node (lf 15235080355) (lf 3424553) (lf 15235080355) (lf 15235080355)) (node (lf 68723570860085) (lf 126456051843126) (lf 68723570860085) (lf 68723570860085)) (lf 1761367) (lf 16040960171))) (node (node (node (lf 1417349) (lf 132507192107217) (lf 1417349) (lf 1417349)) (node (lf 12550774955) (lf 3309933) (lf 12550774955) (lf 12550774955)) (node (lf 106115691421873) (lf 139654889193596) (lf 106115691421873) (lf 106115691421873)) (lf 68725987057749)) (node (node (lf 100615582834835) (lf 1153060609606779068) (lf 100615582834835) (lf 100615582834835)) (node (lf 12148170915) (lf 16644087928) (lf 12148170915) (lf 12148170915)) (lf 127008023109831) (lf 106390194929471084095471648)) (node (node (lf 12684861589) (lf 3195139) (lf 12684861589) (lf 12684861589)) (node (lf 136901614297269) (lf 109961363914776) (lf 136901614297269) (lf 136901614297269)) (lf 5436465227) (lf 1044962122311188646)) (node (node (lf 125906229502117) (lf 3473719) (lf 125906229502117) (lf 125906229502117)) (node (lf 139101174472885) (lf 109964048269376) (lf 139101174472885) (lf 139101174472885)) (lf 999917328870719638) (lf 62129722662989)))) (node (node (node (node (lf 1335429) (lf 139104127590573) (lf 1335429) (lf 1335429)) (node (lf 100617059360931) (lf 3211591) (lf 100617059360931) (lf 100617059360931)) (node (lf 69823216705567) (lf 14362001492) (lf 69823216705567) (lf 69823216705567)) (lf 66526963769369)) (node (node (lf 270353) (lf 1024121) (lf 270353) (lf 270353)) (node (lf 8707709976289488486564) (lf 3359103) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 13624713411) (lf 69825498701911)) (node (node (lf 84628054252196339615170568) (lf 70927023841401) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 828761849185206420) (lf 14630838362) (lf 828761849185206420) (lf 828761849185206420)) (lf 128107668906183) (lf 9445746396616225063072)) (node (node (lf 14966841503) (lf 3326221) (lf 14966841503) (lf 14966841503)) (node (lf 1531963) (lf 125355600674856) (lf 1531963) (lf 1531963)) (lf 62128917192783) (lf 66527500509225))) (node (node (node (lf 1351813) (lf 132507192058031) (lf 1351813) (lf 1351813)) (node (lf 89464347826477860678582280) (lf 3359063) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 140200551866543) (lf 139652339056726) (lf 140200551866543) (lf 140200551866543)) (lf 1558297154291458122)) (node (node (lf 12013756563) (lf 140754200363224) (lf 12013756563) (lf 12013756563)) (node (lf 12819226791) (lf 10201636888) (lf 12819226791) (lf 12819226791)) (lf 125907571876035) (lf 123710025162911)) (node (node (lf 50031738724379) (lf 70926621089889) (lf 50031738724379) (lf 50031738724379)) (node (lf 855785096552530086) (lf 12080783412) (lf 855785096552530086) (lf 855785096552530086)) (lf 1663051) (lf 125909316706469)) (node (node (lf 7084274890716363292816) (lf 3162395) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 105015911211163) (lf 131953475846196) (lf 105015911211163) (lf 105015911211163)) (lf 8855446076609906966672) (lf 128108474212521))) (node (node (node (lf 110512261243017) (lf 62129856913457) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560081976655523119240) (lf 3490145) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 35738222010401) (lf 136354743648356) (lf 35738222010401) (lf 35738222010401)) (lf 8191345281055680184474)) (node (node (lf 810733705035423876) (lf 2072701) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 132503030849705) (lf 14362386518) (lf 132503030849705) (lf 132503030849705)) (lf 56630687948871) (lf 1843297)) (node (node (lf 981886983952621714) (lf 141304224686305) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 35737953542185) (lf 16107315312) (lf 35737953542185) (lf 35737953542185)) (lf 14027432139) (lf 13208364209916567142438)) (node (node (lf 1351717) (lf 3162411) (lf 1351717) (lf 1351717)) (node (lf 95509714830349899919622172) (lf 139650191573046) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 1540282755513507862) (lf 16040878283))) (node (node (node (lf 1679533) (lf 132507057856721) (lf 1679533) (lf 1679533)) (node (lf 12550758563) (lf 3441009) (lf 12550758563) (lf 12550758563)) (lf 106115691323553) (lf 139103322218715)) (node (node (lf 118209782161559) (lf 1720445434923434078) (lf 118209782161559) (lf 118209782161559)) (node (lf 12282388627) (lf 17046741118) (lf 12282388627) (lf 12282388627)) (lf 8486466157489772093574) (lf 141302345490653)) (node (node (lf 1302559) (lf 3285391) (lf 1302559) (lf 1302559)) (node (lf 136901614297257) (lf 123155503644696) (lf 136901614297257) (lf 136901614297257)) (lf 6375989319) (lf 62129454243941)) (node (node (lf 1368103) (lf 3391803) (lf 1368103) (lf 1368103)) (node (lf 139100905971869) (lf 123158187999296) (lf 139100905971869) (lf 139100905971869)) (lf 66526426882133) (lf 13429788191944442740780)))) (node (node (node (node (lf 1597575) (lf 62129856897103) (lf 1597575) (lf 1597575)) (node (lf 6715398561535624495238) (lf 3375433) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 106115691405495) (lf 15435874388) (lf 106115691405495) (lf 106115691405495)) (lf 123709622509721)) (node (node (lf 1319057) (lf 1024101) (lf 1319057) (lf 1319057)) (node (lf 7449485359) (lf 3473791) (lf 7449485359) (lf 7449485359)) (lf 14161600707) (lf 52232909938767)) (node (node (lf 84122774184073) (lf 70927023808625) (lf 84122774184073) (lf 84122774184073)) (node (lf 34638441930775) (lf 15435874311) (lf 34638441930775) (lf 34638441930775)) (lf 128107132035269) (lf 15369789603)) (node (node (lf 53328528793625) (lf 3260687) (lf 53328528793625) (lf 53328528793625)) (node (lf 11584834534455803985946) (lf 138549740404776) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 62128917192777) (lf 128108608659625))) (node (node (node (lf 188423) (lf 16040911055) (lf 188423) (lf 188423)) (node (lf 128104447402149) (lf 3490135) (lf 128104447402149) (lf 128104447402149)) (node (lf 7084410014100092207262) (lf 131956025983066) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 122610379350227)) (node (node (lf 29138736029715) (lf 1153058409375531192) (lf 29138736029715) (lf 29138736029715)) (node (lf 1450033) (lf 12080685108) (lf 1450033) (lf 1450033)) (lf 8412634141899923931268) (lf 140202699612375)) (node (node (lf 10404368998033204142098) (lf 141304359002361) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 855784546461073558) (lf 12886089792) (lf 855784546461073558) (lf 855784546461073558)) (lf 13893214411) (lf 130307497435301)) (node (node (lf 8265006124671490523280) (lf 3522847) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 9224227824150619963546) (lf 102266795671606) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 14430134467) (lf 136904835670185))) (node (node (node (lf 237573) (lf 62129454063665) (lf 237573) (lf 237573)) (node (lf 1400875) (lf 3391845) (lf 1400875) (lf 1400875)) (node (lf 70922862469153) (lf 136354877866086) (lf 70922862469153) (lf 70922862469153)) (lf 9224371956382669815962)) (node (node (lf 30238650343447) (lf 141304224768189) (lf 30238650343447) (lf 30238650343447)) (node (lf 132504104607913) (lf 15033475168) (lf 132504104607913) (lf 132504104607913)) (lf 113812943986883) (lf 70925010329633)) (node (node (lf 4093878293) (lf 141303956250817) (lf 4093878293) (lf 4093878293)) (node (lf 66524279119913) (lf 16912621692) (lf 66524279119913) (lf 66524279119913)) (lf 14027432133) (lf 131407277777063)) (node (node (lf 99517145063587) (lf 3178801) (lf 99517145063587) (lf 99517145063587)) (node (lf 139101174472891) (lf 117660227125306) (lf 139101174472891) (lf 139101174472891)) (lf 122610110881991) (lf 1126030764565872842))) (node (node (node (lf 1302673) (lf 9445818464107210014896) (lf 1302673) (lf 1302673)) (node (lf 7315267629) (lf 3252619) (lf 7315267629) (lf 7315267629)) (lf 7121298999747529801888) (lf 139103322218701)) (node (node (lf 118209782210711) (lf 14093889002892771967038) (lf 118209782210711) (lf 118209782210711)) (node (lf 1482805) (lf 10201653272) (lf 1482805) (lf 1482805)) (lf 48933166964805) (lf 141302345490641)) (node (node (lf 2080595991) (lf 3482023) (lf 2080595991) (lf 2080595991)) (node (lf 136902151184565) (lf 136349643374616) (lf 136902151184565) (lf 136902151184565)) (lf 14027448519) (lf 62129454243913)) (node (node (lf 56628003282983) (lf 3178813) (lf 56628003282983) (lf 56628003282983)) (node (lf 1564735) (lf 136352327729216) (lf 1564735) (lf 1564735)) (lf 53332287348761) (lf 16175177901)))) (node (node (node (node (lf 873787397950718084) (lf 69826438291535) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8486322024707295297670) (lf 3490121) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 106115691372719) (lf 17046683732) (lf 106115691372719) (lf 106115691372719)) (lf 136904298930377)) (node (node (lf 1812127763) (lf 827445) (lf 1812127763) (lf 1812127763)) (node (lf 91277957943850287122169894) (lf 1105925) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 8338874188302428700867) (lf 69825364418639)) (node (node (lf 119309428007061) (lf 70927023743041) (lf 119309428007061) (lf 119309428007061)) (node (lf 1396149973103861782) (lf 16644104312) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 128107668971721) (lf 1859779)) (node (node (lf 53330676293657) (lf 3227927) (lf 53330676293657) (lf 53330676293657)) (node (lf 105016045559987) (lf 105565196386356) (lf 105016045559987) (lf 105016045559987)) (lf 132505178595529) (lf 136904835915977))) (node (node (node (lf 1237127) (lf 140203773452495) (lf 1237127) (lf 1237127)) (node (lf 128104984289445) (lf 3440987) (lf 128104984289445) (lf 128104984289445)) (node (lf 9371810785588483047582) (lf 125359358771296) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 121510733439179)) (node (node (lf 46732801155093) (lf 16980599003) (lf 46732801155093) (lf 46732801155093)) (node (lf 62126769446959) (lf 12483338298) (lf 62126769446959) (lf 62126769446959)) (lf 1630279) (lf 140202699579599)) (node (node (lf 120407060603027) (lf 141304358969585) (lf 120407060603027) (lf 120407060603027)) (node (lf 31339772813337) (lf 14362484822) (lf 31339772813337) (lf 31339772813337)) (lf 120410416439491) (lf 1062975421309026468)) (node (node (lf 12013838499) (lf 3211559) (lf 12013838499) (lf 12013838499)) (node (lf 35738222026805) (lf 117659958689846) (lf 35738222026805) (lf 35738222026805)) (lf 981902380672499858) (lf 9150634525732254580904))) (node (node (node (lf 1286289) (lf 111225898279995991730552880) (lf 1286289) (lf 1286289)) (node (lf 1342104577746755618) (lf 3424615) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 96718788228421268288176160) (lf 138554572243056) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 68725987057755)) (node (node (lf 47832446984211) (lf 141304224522429) (lf 47832446984211) (lf 47832446984211)) (node (lf 8855301943827497287824) (lf 15436128358) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 127007486189767) (lf 70925010214945)) (node (node (lf 14832345243) (lf 9482770504547611443392) (lf 14832345243) (lf 14832345243)) (node (lf 66524279021593) (lf 98966247473176) (lf 66524279021593) (lf 66524279021593)) (lf 15906480325) (lf 131407143297191)) (node (node (lf 125906229436579) (lf 3424565) (lf 125906229436579) (lf 125906229436579)) (node (lf 139100906021037) (lf 131953878499386) (lf 139100906021037) (lf 139100906021037)) (lf 999917878962176198) (lf 1126029664382959786))) (node (node (node (lf 1433735) (lf 9445818463007429755056) (lf 1433735) (lf 1433735)) (node (lf 12684992683) (lf 3449251) (lf 12684992683) (lf 12684992683)) (lf 9445602264933327044768) (lf 1135030266232520860)) (node (node (lf 7896026205551422750854) (lf 141304358756543) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 103915996995733) (lf 12214919222) (lf 103915996995733) (lf 103915996995733)) (lf 99135164195684672269221896) (lf 123709890961569)) (node (node (lf 10805829787) (lf 3178761) (lf 10805829787) (lf 10805829787)) (node (lf 106115288604825) (lf 100066832859176) (lf 106115288604825) (lf 106115288604825)) (lf 14966972619) (lf 57731273269289)) (node (node (lf 56628540203047) (lf 3408193) (lf 56628540203047) (lf 56628540203047)) (node (lf 69823350956091) (lf 117661166649416) (lf 69823350956091) (lf 69823350956091)) (lf 53332287332425) (lf 16980484301))))) (node (node (node (node (node (lf 548869) (lf 139104396091597) (lf 548869) (lf 548869)) (node (lf 100617059377319) (lf 3547567) (lf 100617059377319) (lf 100617059377319)) (node (lf 69823350956063) (lf 136352864600136) (lf 69823350956063) (lf 69823350956063)) (lf 66526426865689)) (node (node (lf 927837191354318982) (lf 1859763) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12684992677) (lf 3219847) (lf 12684992677) (lf 12684992677)) (lf 5033746499) (lf 53332690034767)) (node (node (lf 48930482233367) (lf 1153061708313116862) (lf 48930482233367) (lf 48930482233367)) (node (lf 103915996881045) (lf 1106004) (lf 103915996881045) (lf 103915996881045)) (lf 119310502125765) (lf 9445746397716005191840)) (node (node (lf 14966579355) (lf 3244301) (lf 14966579355) (lf 14966579355)) (node (lf 9150449853405433594024) (lf 117659019165736) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 8781650092566125297862) (lf 66528037642313))) (node (node (node (lf 565253) (lf 16175194287) (lf 565253) (lf 565253)) (node (lf 89464347826477860678582308) (lf 3391829) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 105015911309487) (lf 131955757547606) (lf 105015911309487) (lf 105015911309487)) (lf 1008925627905540248)) (node (node (lf 10403111059) (lf 141303956185273) (lf 10403111059) (lf 10403111059)) (node (lf 11745452199) (lf 1089553) (lf 11745452199) (lf 11745452199)) (lf 55530505183301) (lf 123710025195679)) (node (node (lf 7969822190145161576584) (lf 70926889525345) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 101717107859607) (lf 10201735192) (lf 101717107859607) (lf 101717107859607)) (lf 8560262138234951729288) (lf 128108474425541)) (node (node (lf 123705863938201) (lf 3473689) (lf 123705863938201) (lf 123705863938201)) (node (lf 103916399583387) (lf 123157382692916) (lf 103916399583387) (lf 103916399583387)) (lf 132506252353737) (lf 132506789388457))) (node (node (node (lf 79790579942186610048679940) (lf 62129856946257) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128104984289417) (lf 3408225) (lf 128104984289417) (lf 128104984289417)) (node (lf 35738356162593) (lf 139653010145376) (lf 35738356162593) (lf 35738356162593)) (lf 122610245001371)) (node (node (lf 99516339658901) (lf 2056411) (lf 99516339658901) (lf 99516339658901)) (node (lf 91882494649641645491191824) (lf 688133) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 56630687899719) (lf 9371954918371161129118)) (node (node (lf 120409073868947) (lf 141304224751857) (lf 120409073868947) (lf 120409073868947)) (node (lf 31339772715033) (lf 15302008932) (lf 31339772715033) (lf 31339772715033)) (lf 7315529805) (lf 1612349146718330950)) (node (node (lf 12013887651) (lf 3457321) (lf 12013887651) (lf 12013887651)) (node (lf 35738221977645) (lf 131953610063926) (lf 35738221977645) (lf 35738221977645)) (lf 52232775720983) (lf 15906660523))) (node (node (node (lf 1679493) (lf 141303419363561) (lf 1679493) (lf 1679493)) (node (lf 102816082649251) (lf 3342701) (lf 102816082649251) (lf 102816082649251)) (lf 141300197744829) (lf 53332555767837)) (node (node (lf 118207768879251) (lf 1139548160517701820) (lf 118207768879251) (lf 118207768879251)) (node (lf 12148170899) (lf 16912449541) (lf 12148170899) (lf 12148170899)) (lf 7896134315035445444742) (lf 106390194929471083827036192)) (node (node (lf 14832345237) (lf 3219847) (lf 14832345237) (lf 14832345237)) (node (lf 106115288719513) (lf 10201235480) (lf 106115288719513) (lf 106115288719513)) (lf 5436465223) (lf 1071984270166769830)) (node (node (lf 6641602578041397330052) (lf 3506487) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 139101174472877) (lf 12885590080) (lf 139101174472877) (lf 139101174472877)) (lf 1777753) (lf 62129722662957)))) (node (node (node (node (lf 1597573) (lf 9298240007367613317292) (lf 1597573) (lf 1597573)) (node (lf 127005338427555) (lf 3227975) (lf 127005338427555) (lf 127005338427555)) (node (lf 69823216672815) (lf 14630469716) (lf 69823216672815) (lf 69823216672815)) (lf 66526426767385)) (node (node (lf 401425) (lf 991333) (lf 401425) (lf 401425)) (node (lf 1433647) (lf 3383707) (lf 1433647) (lf 1433647)) (lf 14161584323) (lf 53332690001951)) (node (node (lf 84628054252200188107210760) (lf 70927023841393) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 846776247694688404) (lf 15033491552) (lf 846776247694688404) (lf 846776247694688404)) (lf 119310502125705) (lf 15504023779)) (node (node (lf 8191210140627843104918) (lf 3162383) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 34638710399003) (lf 126455112319016) (lf 34638710399003) (lf 34638710399003)) (lf 53331750395977) (lf 132506789404901))) (node (node (node (lf 1613957) (lf 140203907735759) (lf 1613957) (lf 1613957)) (node (lf 89464347826477860678565896) (lf 3408215) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 140200551866527) (lf 123159932829786) (lf 140200551866527) (lf 140200551866527)) (lf 12765570287955624935450)) (node (node (lf 14161240211) (lf 140754200363192) (lf 14161240211) (lf 14161240211)) (node (lf 16040452263) (lf 11274616837) (lf 16040452263) (lf 16040452263)) (lf 125907840311491) (lf 140202833862863)) (node (node (lf 50031738740763) (lf 70926621089857) (lf 50031738740763) (lf 50031738740763)) (node (lf 855785096552530070) (lf 12215001142) (lf 855785096552530070) (lf 855785096552530070)) (lf 1486230763086635074) (lf 130307766132933)) (node (node (lf 8264866511433774596240) (lf 3195163) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 102816351084699) (lf 136351522422836) (lf 102816351084699) (lf 102816351084699)) (lf 8855446076609906933904) (lf 136905372803273))) (node (node (node (lf 6198790635083801870468) (lf 70926084202577) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8560118005452542083208) (lf 3514795) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 35738221944865) (lf 138553766936676) (lf 35738221944865) (lf 35738221944865)) (lf 9224371956933029675162)) (node (node (lf 1237015) (lf 8389500989) (lf 1237015) (lf 1237015)) (node (lf 132504104607919) (lf 14630469637) (lf 132504104607919) (lf 132504104607919)) (lf 98530627489893313900199942) (lf 70925010329693)) (node (node (lf 1286173) (lf 141304224686273) (lf 1286173) (lf 1286173)) (node (lf 35737953542169) (lf 16643981329) (lf 35737953542169) (lf 35737953542169)) (lf 13758980293) (lf 1612349146650951718)) (node (node (lf 29139809902627) (lf 3195179) (lf 29139809902627) (lf 29139809902627)) (node (lf 106115557187765) (lf 105565599039546) (lf 106115557187765) (lf 106115557187765)) (lf 1540279456911376406) (lf 16040878251))) (node (node (node (lf 918828892453732484) (lf 132507057856689) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 837765199746654370) (lf 3457393) (lf 837765199746654370) (lf 837765199746654370)) (lf 141300197744817) (lf 123709890977949)) (node (node (lf 100615985488019) (lf 1720445434923434046) (lf 100615985488019) (lf 100615985488019)) (node (lf 12550824099) (lf 1187847) (lf 12550824099) (lf 12550824099)) (lf 8486466157489704943750) (lf 123710025212065)) (node (node (lf 2214846491) (lf 3326211) (lf 2214846491) (lf 2214846491)) (node (lf 136901614297241) (lf 125354526933016) (lf 136901614297241) (lf 136901614297241)) (lf 7449731143) (lf 57731273498697)) (node (node (lf 30239321546787) (lf 3440955) (lf 30239321546787) (lf 30239321546787)) (node (lf 7084401006900703232156) (lf 125357211287616) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 48934106603545) (lf 16175177957)))) (node (node (node (node (lf 1335443) (lf 62129856897071) (lf 1335443) (lf 1335443)) (node (lf 8486285992611741450374) (lf 3408201) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115691405487) (lf 16107044948) (lf 106115691405487) (lf 106115691405487)) (lf 136903762043081)) (node (node (lf 1450129) (lf 1024085) (lf 1450129) (lf 1450129)) (node (lf 3154468903) (lf 3506559) (lf 3154468903) (lf 3154468903)) (lf 15235342531) (lf 69825364451415)) (node (node (lf 119307280507029) (lf 70927023808609) (lf 119307280507029) (lf 119307280507029)) (node (lf 31339772698647) (lf 15436144742) (lf 31339772698647) (lf 31339772698647)) (lf 128107668906181) (lf 1892579)) (node (node (lf 53330676293663) (lf 3178773) (lf 53330676293663) (lf 53330676293663)) (node (lf 1414164371881812010) (lf 139649252048936) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 101553901283135817486237712) (lf 136905372803303))) (node (node (node (lf 319495) (lf 16040911023) (lf 319495) (lf 319495)) (node (lf 128104984289447) (lf 3539287) (lf 128104984289447) (lf 128104984289447)) (node (lf 9371810785588751548590) (lf 136354072559706) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 122610379350219)) (node (node (lf 46730922074131) (lf 1153058409375531192) (lf 46730922074131) (lf 46730922074131)) (node (lf 62125695688749) (lf 12214255621) (lf 62125695688749) (lf 62125695688749)) (lf 1026930679425286276) (lf 122610245099679)) (node (node (lf 87421711769747) (lf 141304359002353) (lf 87421711769747) (lf 87421711769747)) (node (lf 1515577) (lf 13422960712) (lf 1515577) (lf 1515577)) (lf 120410282221763) (lf 1062977070778040516)) (node (node (lf 2886000675) (lf 3178785) (lf 2886000675) (lf 2886000675)) (node (lf 9224218816401005428890) (lf 105565330604086) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 14430134419) (lf 9150666052579048063176))) (node (node (node (lf 368645) (lf 111225898279995991999184976) (lf 368645) (lf 368645)) (node (lf 32438613270563) (lf 3424613) (lf 32438613270563) (lf 32438613270563)) (node (lf 96716463925156082222497824) (lf 138553901154406) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 1810525)) (node (node (lf 47830836387863) (lf 139105067180253) (lf 47830836387863) (lf 47830836387863)) (node (lf 7084346957107568115856) (lf 15301640197) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 118210990497987) (lf 70925010313297)) (node (node (lf 10805813403) (lf 141303956119745) (lf 10805813403) (lf 10805813403)) (node (lf 35737953443865) (lf 17046683665) (lf 35737953443865) (lf 35737953443865)) (lf 14832771277) (lf 128108608413863)) (node (node (lf 125905424130211) (lf 3211569) (lf 125905424130211) (lf 125905424130211)) (node (lf 103916399665325) (lf 123157785346106) (lf 103916399665325) (lf 103916399665325)) (lf 122610110881943) (lf 1126030764565872810))) (node (node (node (lf 1433745) (lf 8892402629997261095088) (lf 1433745) (lf 1433745)) (node (lf 7315365933) (lf 3375481) (lf 7315365933) (lf 7315365933)) (lf 9445602264933595545776) (lf 139103322218653)) (node (node (lf 6715326495144419672198) (lf 1720444884026638398) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11363464596172608667668) (lf 11275395112) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 40136939708425) (lf 123710025113761)) (node (node (lf 4228112407) (lf 3514795) (lf 4228112407) (lf 4228112407)) (node (lf 101716973658265) (lf 138548666662936) (lf 101716973658265) (lf 101716973658265)) (lf 14966989007) (lf 62129454243881)) (node (node (lf 56628540153895) (lf 3277119) (lf 56628540153895) (lf 56628540153895)) (node (lf 35738356244535) (lf 138551351017536) (lf 35738356244535) (lf 35738356244535)) (lf 66526426882121) (lf 16980484325)))) (node (node (node (node (lf 1089541) (lf 69826438291503) (lf 1089541) (lf 1089541)) (node (lf 1384489) (lf 3539273) (lf 1384489) (lf 1384489)) (node (lf 106115691372703) (lf 119861129461846) (lf 106115691372703) (lf 106115691372703)) (lf 123709622395033)) (node (node (lf 10134659219) (lf 696373) (lf 10134659219) (lf 10134659219)) (node (lf 11879702699) (lf 1089543) (lf 11879702699) (lf 11879702699)) (lf 1613893) (lf 69825364418591)) (node (node (lf 6789122479188201341064) (lf 70927023611969) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1396146674501730326) (lf 16912449543) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 119311039013001) (lf 1859747)) (node (node (lf 87045020344130017658339344) (lf 3277079) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 105016045559979) (lf 109963242962996) (lf 105016045559979) (lf 105016045559979)) (lf 132506252353743) (lf 136904835915945))) (node (node (node (lf 1368199) (lf 140203773452463) (lf 1368199) (lf 1368199)) (node (lf 101716168319113) (lf 3490139) (lf 101716168319113) (lf 101716168319113)) (node (lf 9371806279240076607646) (lf 126458870415456) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 121510733439131)) (node (node (lf 83417800140907063963435012) (lf 16980598971) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 62125695672361) (lf 12885426181) (lf 62125695672361) (lf 62125695672361)) (lf 47833655337027) (lf 140202699579551)) (node (node (lf 120409073885339) (lf 141304358969569) (lf 120409073885339) (lf 120409073885339)) (node (lf 66524279136309) (lf 14630920282) (lf 66524279136309) (lf 66524279136309)) (lf 14698537163) (lf 1062977070777794724)) (node (node (lf 15235063971) (lf 3227943) (lf 15235063971) (lf 15235063971)) (node (lf 35738222026797) (lf 119858981978166) (lf 35738222026797) (lf 35738222026797)) (lf 51132995510293) (lf 9150666052579047833768))) (node (node (node (lf 1417361) (lf 111225898279994892218925104) (lf 1417361) (lf 1417361)) (node (lf 11745468587) (lf 3457383) (lf 11745468587) (lf 11745468587)) (node (lf 96718788228421268019740704) (lf 139654083887216) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 53332555816989)) (node (node (lf 47832447049751) (lf 139104127525053) (lf 47832447049751) (lf 47832447049751)) (node (lf 8855301943827363070096) (lf 16107044869) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 127008023060679) (lf 106390194929471084095537232)) (node (node (lf 10805813397) (lf 9482761497348356702400) (lf 10805813397) (lf 10805813397)) (node (lf 106115288719541) (lf 100065759117336) (lf 106115288719541) (lf 106115288719541)) (lf 15906611405) (lf 1071984270166999238)) (node (node (lf 99517413531813) (lf 3359031) (lf 99517413531813) (lf 99517413531813)) (node (lf 139100906021021) (lf 136351925076026) (lf 139100906021021) (lf 139100906021021)) (lf 999917878962176150) (lf 1126030763894587562))) (node (node (node (lf 1695879) (lf 2056419) (lf 1695879) (lf 1695879)) (node (lf 15906218155) (lf 3473785) (lf 15906218155) (lf 15906218155)) (lf 9445602263833815416992) (lf 1135028616763637916)) (node (node (lf 1253401) (lf 140203773386943) (lf 1253401) (lf 1253401)) (node (lf 99517816152213) (lf 12483354682) (lf 99517816152213) (lf 99517816152213)) (lf 99135754527523827993837576) (lf 123709622460577)) (node (node (lf 12819112095) (lf 3211529) (lf 12819112095) (lf 12819112095)) (node (lf 136902151184553) (lf 102265856147496) (lf 136902151184553) (lf 136902151184553)) (lf 16040714443) (lf 62129454227529)) (node (node (lf 88858040197222780681601030) (lf 3440961) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 35738356211759) (lf 123158724870216) (lf 35738356211759) (lf 35738356211759)) (lf 66526963769429) (lf 16980484269))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 139104396091565) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127005338443943) (lf 3391811) (lf 127005338443943) (lf 127005338443943)) (node (lf 69823216705591) (lf 138551887888456) (lf 69823216705591) (lf 69823216705591)) (lf 66526963769417)) (node (node (lf 1187857) (lf 1728691) (lf 1187857) (lf 1187857)) (node (lf 15906218149) (lf 3391869) (lf 15906218149) (lf 15906218149)) (lf 1450199766641705027) (lf 69825498701915)) (node (node (lf 48932092846103) (lf 1148555359906676926) (lf 48932092846103) (lf 48932092846103)) (node (lf 846777897163571364) (lf 14362001415) (lf 846777897163571364) (lf 846777897163571364)) (lf 128106595147973) (lf 9445746397716005126304)) (node (node (lf 12819095703) (lf 3260685) (lf 12819095703) (lf 12819095703)) (node (lf 9150449853405433495704) (lf 119858042454056) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 1712209) (lf 66528037642281))) (node (node (node (lf 1122437) (lf 140203907735783) (lf 1122437) (lf 1122437)) (node (lf 89464347790445215167578120) (lf 3424597) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 105015911309471) (lf 136353804124246) (lf 105015911309471) (lf 105015911309471)) (lf 1117015867454570648)) (node (node (lf 12013723795) (lf 141303956054201) (lf 12013723795) (lf 12013723795)) (node (lf 12819226795) (lf 1187973) (lf 12819226795) (lf 12819226795)) (lf 55531042054213) (lf 123710025162959)) (node (node (lf 7969822190145161560200) (lf 70926889525313) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 105015642742935) (lf 11275477032) (lf 105015642742935) (lf 105015642742935)) (lf 8560262142083443769480) (lf 128108474425509)) (node (node (lf 123708011454621) (lf 3490073) (lf 123708011454621) (lf 123708011454621)) (node (lf 105015911276715) (lf 125356405981236) (lf 105015911276715) (lf 105015911276715)) (lf 8265082710607389065360) (lf 136904835899593))) (node (node (node (lf 79791760533807327459983364) (lf 62129856946225) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 6789194545579406164104) (lf 3440993) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 70922862583841) (lf 126459138850916) (lf 70922862583841) (lf 70922862583841)) (lf 120410684874907)) (node (node (lf 702645114753925252) (lf 2056379) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 106114751783085) (lf 1089620) (lf 106114751783085) (lf 106114751783085)) (lf 47834057990211) (lf 9371954918370892693662)) (node (node (lf 837756402579759250) (lf 141304224751841) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 66524279136297) (lf 15435874321) (lf 66524279136297) (lf 66524279136297)) (lf 7315497029) (lf 1612349146718330918)) (node (node (lf 15235113123) (lf 3506473) (lf 15235113123) (lf 15235113123)) (node (lf 35738221977629) (lf 136351656640566) (lf 35738221977629) (lf 35738221977629)) (lf 52232641372183) (lf 16846266571))) (node (node (node (lf 1417373) (lf 141303419363537) (lf 1417373) (lf 1417373)) (node (lf 11745452195) (lf 3285391) (lf 11745452195) (lf 11745452195)) (lf 106115691389089) (lf 105181121517887267174711324)) (node (node (lf 100615985504407) (lf 1153060608667254972) (lf 100615985504407) (lf 100615985504407)) (node (lf 12550856883) (lf 16912523388) (lf 12550856883) (lf 12550856883)) (lf 8486430125394151096454) (lf 106390194929469984315408416)) (node (node (lf 14832607389) (lf 3227907) (lf 14832607389) (lf 14832607389)) (node (lf 136902151184567) (lf 117657945423896) (lf 136902151184567) (lf 136902151184567)) (lf 5302214727) (lf 1071983720075411622)) (node (node (lf 8412490009117514285188) (lf 3522871) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 139101174472861) (lf 117660629778496) (lf 139101174472861) (lf 139101174472861)) (lf 53332287348821) (lf 68727060930637)))) (node (node (node (node (lf 1204359) (lf 1957999) (lf 1204359) (lf 1204359)) (node (lf 127005875298467) (lf 3260743) (lf 127005875298467) (lf 127005875298467)) (node (lf 69823216672799) (lf 15033172052) (lf 69823216672799) (lf 69823216672799)) (lf 123709622509769)) (node (node (lf 663569) (lf 991317) (lf 663569) (lf 663569)) (node (lf 3288719399) (lf 3408255) (lf 3288719399) (lf 3288719399)) (lf 15235326147) (lf 69825498701903)) (node (node (lf 84628054252200188107194376) (lf 70927023841377) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 846777897163456660) (lf 15301640199) (lf 846777897163456660) (lf 846777897163456660)) (lf 128106595147913) (lf 1876195)) (node (node (lf 1318945) (lf 3211535) (lf 1318945) (lf 1318945)) (node (lf 33539064422427) (lf 131952670539816) (lf 33539064422427) (lf 33539064422427)) (lf 62127843418185) (lf 136904835916005))) (node (node (node (lf 1105927) (lf 140203907735727) (lf 1105927) (lf 1105927)) (node (lf 97318121824421) (lf 3424599) (lf 97318121824421) (lf 97318121824421)) (node (lf 140200551833775) (lf 125358956118106) (lf 140200551833775) (lf 140200551833775)) (lf 1558297154291458074)) (node (node (lf 7748434236364146507923) (lf 140754200232120) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040583343) (lf 11275378728) (lf 16040583343) (lf 16040583343)) (lf 125907840344261) (lf 140202833862815)) (node (node (lf 50031738707987) (lf 70926620958785) (lf 50031738707987) (lf 50031738707987)) (node (lf 828762948696850582) (lf 12482723857) (lf 828762948696850582) (lf 828762948696850582)) (lf 113813212455107) (lf 130307766132901)) (node (node (lf 8265006124671624773776) (lf 3244315) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 9224227824150620029098) (lf 138550545711156) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 8855446076609772716176) (lf 136905372803241))) (node (node (node (lf 7379382255801213173892) (lf 62129856716849) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8560118009301034123400) (lf 3539297) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 70922862567457) (lf 139653278580836) (lf 70922862567457) (lf 70922862567457)) (lf 9224371956933029609626)) (node (node (lf 30238247673875) (lf 14020102025498287898684) (lf 30238247673875) (lf 30238247673875)) (node (lf 106114751766697) (lf 14630821978) (lf 106114751766697) (lf 106114751766697)) (lf 98531217785703672605851654) (lf 53332690051105)) (node (node (lf 2214830107) (lf 141304224555201) (lf 2214830107) (lf 2214830107)) (node (lf 66524816023605) (lf 16644186232) (lf 66524816023605) (lf 66524816023605)) (lf 14832738507) (lf 128108608643271)) (node (node (lf 55528894308389) (lf 3260715) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115557187757) (lf 109963645616186) (lf 106115557187757) (lf 106115557187757)) (lf 12617996333166656798742) (lf 16040681643))) (node (node (node (lf 647199) (lf 141303419117745) (lf 647199) (lf 647199)) (node (lf 1417261) (lf 3482023) (lf 1417261) (lf 1417261)) (lf 141300197744801) (lf 139103053766861)) (node (node (lf 118208171532435) (lf 1720445434923302974) (lf 118208171532435) (lf 118208171532435)) (node (lf 12550824083) (lf 1105937) (lf 12550824083) (lf 12550824083)) (lf 1646665) (lf 123710025179345)) (node (node (lf 2214846487) (lf 3416479) (lf 2214846487) (lf 2214846487)) (node (lf 106115288703145) (lf 126454038577176) (lf 106115288703145) (lf 106115288703145)) (lf 7449862223) (lf 57731273498665)) (node (node (lf 56627600613411) (lf 3506491) (lf 56627600613411) (lf 56627600613411)) (node (lf 9298023808194401632412) (lf 126456722931776) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 53332287348809) (lf 16980517101)))) (node (node (node (node (lf 1597587) (lf 69826572574799) (lf 1597587) (lf 1597587)) (node (lf 8486322021408760414342) (lf 3424585) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 106115691405471) (lf 16643981396) (lf 106115691405471) (lf 106115691405471)) (lf 119311441666201)) (node (node (lf 1712273) (lf 1024053) (lf 1712273) (lf 1712273)) (node (lf 4228243495) (lf 3539327) (lf 4228243495) (lf 4228243495)) (lf 14161633475) (lf 52232909938719)) (node (node (lf 101715094462601) (lf 70927023808577) (lf 101715094462601) (lf 101715094462601)) (node (lf 34638307581975) (lf 16107233392) (lf 34638307581975) (lf 34638307581975)) (lf 119310502109321) (lf 15504007363)) (node (node (lf 35736342732825) (lf 3162391) (lf 35736342732825) (lf 35736342732825)) (node (lf 1414164371881811994) (lf 100067638165556) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 101553901350691461298487312) (lf 132506789404873))) (node (node (node (lf 581639) (lf 17114718415) (lf 581639) (lf 581639)) (node (lf 101716168335497) (lf 3359067) (lf 101716168335497) (lf 101716168335497)) (node (lf 9371810785588751548574) (lf 138553095848026) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 138003676373211)) (node (node (lf 29139004497941) (lf 17114833147) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737416622121) (lf 12214902838) (lf 35737416622121) (lf 35737416622121)) (lf 1026932878448541828) (lf 140202699612367)) (node (node (lf 120407194837147) (lf 141304359002337) (lf 120407194837147) (lf 120407194837147)) (node (lf 35737953558581) (lf 688145) (lf 35737953558581) (lf 35737953558581)) (lf 13758980291) (lf 1062977070778040484)) (node (node (lf 11208532131) (lf 3211553) (lf 11208532131) (lf 11208532131)) (node (lf 9224227823600260169882) (lf 109963377180726) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 14698569923) (lf 9150666052579048063144))) (node (node (node (lf 630789) (lf 111225898279995991999184944) (lf 630789) (lf 630789)) (node (lf 10994520702001000833058) (lf 3359079) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 96718788228421268288241712) (lf 139653412798566) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 53332555817045)) (node (node (lf 47832447000599) (lf 141304224653533) (lf 47832447000599) (lf 47832447000599)) (node (lf 8855234388183685070992) (lf 15301910628) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 127007083520195) (lf 53332555735073)) (node (node (lf 10537361557) (lf 9482770506747171700960) (lf 10537361557) (lf 10537361557)) (node (lf 66524816023593) (lf 17046839422) (lf 66524816023593) (lf 66524816023593)) (lf 15906513101) (lf 131407143526599)) (node (node (lf 99517413499043) (lf 3375413) (lf 99517413499043) (lf 99517413499043)) (node (lf 103916399665309) (lf 125356808634426) (lf 103916399665309) (lf 103916399665309)) (lf 119311441649815) (lf 1071986468854513834))) (node (node (node (lf 1695889) (lf 9445818464107209818288) (lf 1695889) (lf 1695889)) (node (lf 11879686315) (lf 3408249) (lf 11879686315) (lf 11879686315)) (lf 9445602264933595545760) (lf 1135030266232520908)) (node (node (lf 7895918115861830975622) (lf 141304358887647) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101716973740197) (lf 12080021511) (lf 101716973740197) (lf 101716973740197)) (lf 57729259986953) (lf 141302345490593)) (node (node (lf 6375596055) (lf 3547567) (lf 6375596055) (lf 6375596055)) (node (lf 136901614280873) (lf 139648178307096) (lf 136901614280873) (lf 136901614280873)) (lf 16040730831) (lf 66527500755017)) (node (node (lf 56628003266595) (lf 3350935) (lf 56628003266595) (lf 56628003266595)) (node (lf 35738356244527) (lf 139650862661696) (lf 35738356244527) (lf 35738356244527)) (lf 48934106505241) (lf 15906676941)))) (node (node (node (node (lf 73733) (lf 16175194343) (lf 73733) (lf 73733)) (node (lf 26940786663433) (lf 3195211) (lf 26940786663433) (lf 26940786663433)) (node (lf 140200686117047) (lf 123159664394326) (lf 140200686117047) (lf 140200686117047)) (lf 136904298930329)) (node (node (lf 10403094675) (lf 2039929) (lf 10403094675) (lf 10403094675)) (node (lf 11879702695) (lf 1106053) (lf 11879702695) (lf 11879702695)) (lf 46734143692867) (lf 123710025195735)) (node (node (lf 7969714099905612644488) (lf 70926889590897) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11437260579666835849238) (lf 16912539772) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 8560262142083443769540) (lf 1876069)) (node (node (lf 87046201075363972919820304) (lf 3375385) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 105016045559963) (lf 12080283700) (lf 105016045559963) (lf 105016045559963)) (lf 123709085556937) (lf 128108608430249))) (node (node (node (lf 1630343) (lf 9372026984762097385646) (lf 1630343) (lf 1630343)) (node (lf 128105521160357) (lf 3277149) (lf 128105521160357) (lf 128105521160357)) (node (lf 1581121) (lf 131956428636256) (lf 1581121) (lf 1581121)) (lf 121510733373595)) (node (node (lf 86321931657363) (lf 2089211) (lf 86321931657363) (lf 86321931657363)) (node (lf 62126769446957) (lf 12885991488) (lf 62126769446957) (lf 62126769446957)) (lf 56629748359235) (lf 9371954918371161194702)) (node (node (lf 102815008776339) (lf 141304358969537) (lf 102815008776339) (lf 102815008776339)) (node (lf 35737953558569) (lf 15033171985) (lf 35737953558569) (lf 35737953558569)) (lf 14698504387) (lf 1892455)) (node (node (lf 11476983971) (lf 3375401) (lf 11476983971) (lf 11476983971)) (node (lf 35738222026781) (lf 123157516910646) (lf 35738222026781) (lf 35738222026781)) (lf 5704818709) (lf 16040960227))) (node (node (node (lf 1679505) (lf 132507192107241) (lf 1679505) (lf 1679505)) (node (lf 102815948431523) (lf 3506535) (lf 102815948431523) (lf 102815948431523)) (node (lf 96718788228420168508112928) (lf 138555109113976) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 68725718605909)) (node (node (lf 84023517546408279781031942) (lf 1153060609606910172) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12282405043) (lf 16107217008) (lf 12282405043) (lf 12282405043)) (lf 127007486173379) (lf 106389051217826615441096736)) (node (node (lf 12684894365) (lf 3162371) (lf 12684894365) (lf 12684894365)) (node (lf 101717107974313) (lf 102264782405656) (lf 101717107974313) (lf 101717107974313)) (lf 8707854109071898132676) (lf 1071984270166999206)) (node (node (lf 125905692598437) (lf 3408183) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115557138605) (lf 138550948364346) (lf 106115557138605) (lf 106115557138605)) (lf 972895731106496662) (lf 1941613))) (node (node (node (lf 1433759) (lf 2056403) (lf 1433759) (lf 1433759)) (node (lf 11879686309) (lf 3506553) (lf 11879686309) (lf 11879686309)) (lf 1597507) (lf 1135030266232406172)) (node (node (lf 18143619768341) (lf 1153061709118554334) (lf 18143619768341) (lf 18143619768341)) (node (lf 103916265447589) (lf 12886007872) (lf 103916265447589) (lf 103916265447589)) (lf 99135754527527676485877768) (lf 141302345441441)) (node (node (lf 14966595743) (lf 3227913) (lf 14966595743) (lf 14966595743)) (node (lf 136902151184537) (lf 105564391079976) (lf 136902151184537) (lf 136902151184537)) (lf 14966972615) (lf 62129454227497)) (node (node (lf 88859811120685952352403462) (lf 3473729) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 35738356211743) (lf 125357748158536) (lf 35738356211743) (lf 35738356211743)) (lf 53332287332377) (lf 139104396091621))))))
set_option maxRecDepth 524288 in
private def p1095566 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x33fc55880531542000454c844d00e2263c4b289ad0262274c68e8d0e9a4f25e44f4444d8ac2114c2268ab888a70b9c6918332889b15846928abd089a11146878a8d08a534965518a9b06ce0cc420e841b0109348e5518a9b084e10940424d1d92f227a41ca4d059272237a12cc1eb019a096455a8cf71a3533c61b388ae941b0fcc222833106ce2af24e9c2b3031e0ee422683c3157a2b941b3894908f9114e159818f13d22a2c1ca83b9089a2af41b3845308f9273632b8ac48d9f13f4162cd1d138d0966564822103d604140818173019a0c5c0fa81f115b2273412c8ae119de2b041598ac915b2063c02a80531542009400f800500022a646788071131a263c4c8896112ca25a44da89d3135a2834098813309a213f45098a15142e25e44b7897113d22a2c5128a47072a0ee42268abd033e0b1436785931a160dcc682890908f933c6159818f004600846788a13142a25e44b789e915162764691839505ea2ae45588cfd157a114c1e6837308f9348e159818f0772113455e845308fa34861b98d0a99e71e3c4554453921224fc4a98ae915ba205c4764259819a05cc081810503d607c40fa89cd15b22b2412c8ac108a62a84012801f000a2a64038898d132225844b48cf3141a22842688a7f1a3f13f468ec9751435114e082810319e228644b98a7d11222284558890908a622344458abd15aa2b941f183918fea095e45c88e0844307ac066829504420e440fa8ab504ae1de468dcae11a3333fc685cab1071f22745624257956a05cc12b838f020603340118021003e08b44e0896f13b20bd45588cff1a0d165e26585c90ade1d121c8c22102e60a5412b838f072201540018a990b2e342a68bcabd03362b42689ca2f14f62a422cbcad903d60414081818f019a2a8c54d8057154200940118021003e2a6406b8ac9139a1da46868ae119de2b043c1878915aa2b74386875f0ec6203c413882b09762ba43698829010a2a2c4bc89d714260bd427d8ab11a2601c44c689611442165c0cd8abd1a2b0dcc4a988ac8da723b447a89090da622ac3088ad09a27161c2c48ad10c22254435587089a1b1da43c0878b15aa2b043868d0189ba1d8a4e6cac915b22a840128023003e001454c822d138e25d450d8259158233c427e807109a226444e5ca73141909666778d06844305cc14a8257071e07ac0828103019a01540298aa10006000454c82211a0204cc4e58ab5139a2b246868d0f12f228ac349807104b2263a688cac1098a13f2349c69309961722687c2b3031e008c01089d714ea0bd45588cff15c22284484845311162af4572835d1a05343614a805500062a64685c1ff04b226ea684c89b15a9273614a80550006000454c85c301be266412cc965139a09624e5c05302e6000414a8d01026608840f581050206033406b81f51396341e5708cf7911e2b124e5cac915b20acc12b838f0722063c02a8053154200940118021003e001454c8cef1582272c038898d132225844b489b513a6283426884fd1426285450b897912de25c454589d9144a291c17a8ab119fa2af40cf82c506e6164c67b86cf804a008436785c11589272e159818f00aa014c55080230042000c6788a13142a285c4bc896f12e22a2c4ec8a4705ea2ac467e8259157a272c1b98961136a274c0cf82c50b121a1467bccf71a0933c6012801f19e134161b986dd11de196c5748ae5127e340e1f1847c9a030a5402a8003136225ac4e7825899ff0b7c1b1832e99fb066c1608ad115ba184467dc79519f325444554cf79212249423e83e315c933d649c83e311c133ce4e989b500aa014c5508453033e24ac1624cf189fa15942804cef89ba1e6c30a87631106177a12bc05500a6000c000813104ae26c453389ce99db2a3452b4ceb8ab201b2674c93d0c3e22ba668c54f19a1339e39c87370ab6200c0364ce58e721cdc2ad84b099bf160466f4ce384d61f72670c2030f3a1d8a66fc2af0109337649d88fe99b715443284cd98e8e335e1128cd594ae334e54689be99a3154446f4ccf910e0e8c3264ccd885a10ac0424ccb905a24d447f4cc981ba036c6454cc786321d1c662c9e3198729bc52e4cc1828a193265fc0d7063532f60fa831899771c544444cb992f2288a65bc73b0e6a1ea40f24cb58b7216dc00d4cb38cde01b2658c3dd193132be17682ef003532b63ea87dd051215440364cab9266240a654c839106e0212653c98f194b01644c1c9651305257e4af800699471c6c29f87da99431c6c38e801a993f001c02c895f1506260264eca8d13b9326e52b874499331ff43fd806c992f14f435b8648992b0b841e683b09927221463f4c91880e23b2647c4dd0bb5134e2698c8d8a76126a645c1f903f63226003807112c62a144c74c87931e01c2642ca8d14e9320e247848b0fa532062d985b5003531fe104876298fb223c6074c7998f231ee4478be498f331e45e283431142223c63a4c7998f20d0c4478bb898f322843b88c6f911e304a636cc6f18d931ce1a78bb498df31bc63981e1176a31de1ab8b7a98eb304c3b88c1498e731bc1a3834303c22dfa638cc71183e181c5fd4c718be217d45fe4c6f866a0c1c636cc6b176a0d3c5cb4c6b867a0d0c5cd4c6998d231ac60585f1181d31ae2fe85eb183d31a660b8c270bce3102633c88d111e3042632c029013e055c0a3807300d9) (q (ReplayFast.packedGroup 6 0x1b4c18c8ab501be26644b289ad0262283c55e8d0b15462a6c00e8cff1a720844107841d1902021427185e30b062b1444c8ad519fb1c343c7875c941f0e2c0c78aa3087e066c5688d631ace342a369ca0f155a008c00f89dd13c225e44b889bf1522088c11482b319fa1da455e8d2b15d21b4c6af880f10962ac456e889b112e254c4398ad50ffe2b92695ca0f155a356c6854d258c2225544554a0f8f3a34ac568819b157a0df445689b5929226765728997912a2b12266c9471a51067e67b8ae1159207f4082810302e603f4066805300022a6439f8845156a037c68789971332266c4ce8ae912c225944b4896b136a26b44c88a0f026204cc0cf8aad099a2b440cd8abd1ae6342a266c6111ade342a0cfc38b15921cfc6878ae915462a6c0298aa106d634cc55e819f0d0e13342b08d25040a021420e8d3d9a72342a266caa1000a2a64038881d11ea2a444b88a5b0e8e1d343b484cd115a1dcc6ae4d3386d610fc0cd8ad10c2235a44588d2d9562345e3d48d08908b008c00f831913ba25e44df8845155a345c11448458632278c4b98a5d13ba25e45288a13004a008c00f8d490e8e34b455e837d1a661ecc3d487af15822b5456e8501108a1c82696c19b1a5a2b443d48d3d15a9324e1b58c929a1f3544687422186ce24fc20f832d0662221c10882209acf184454d801d05be33fc1b1832d0422083c6b34d7386ce2a6c00e82df19fe34e41558d71842a00540db830706160f840634d6f8046007c1b188b1115e1da46b6822919a7334c5454d0f831e2a6c2848ad103362af41b3893f083e0cb4198847b05d20a7c10a45098c2224f435487090bba17842d98573115614242734c9384121e741978d0f09c2324a6b6c90912a223b46b5c81115b935a6308836b1536007416f8cff065a08141008d678872359664086ab0bb935461b5818f15363544568819b157a24fc20f833108f608d44564d638c2224f435487090bc21c142b984dd0aaa22ac3ca85a89ac31e3c4584d5f8046007c4ee89e112f225c44df8a91044608a467e8769157a1b4c1b9884b115a35764a98adc9ab7008c00f8223045233f43b48abd127e35661b988ac9a2f1da43ba877b15ba2b0430a88ab12a2254c68b4d578ed21dd43bd8add158224ec6aac6151155354e45d864c9aa3184449e86a90e1217742f085730b6622ac3d984e69a9f24546a6c68711dd352e34085dc9a730b7c1ae832c93d308a44df869392f2277418c43c38d6a178a110caa315360884164c6bb0d7a0212110caa31536178c271875b010a108c48241fd819a088416480d703fa2ad455681eb07e60cc41b58d3915c107f606681730206041411082c901ae1a4c3b48ab50b862ab40f5818f01fa008c01089e915c20dac67f8331065e2ac4440888505ce22b455c890907860bd40fe89d715b225e43af8a8b101e23e44768ae893d3088416480d7156a2ab40f580cd1a7126f641088fe8d272ad42e18aad03d6063c07e80230042352c570836b19fe0cbc1988ab111020b9c1f98ab907860bd44ec896f142a1a4c0fe8ad8937714fc32946939a1e009400f879d192612ec26b84fd15810f0e551801d07720f0c1dd8ae5157a252445788ad11c2238c23e87b30aba0b3c03686750c4907f60298aa100460084001800115320bd44eb897913d228ac1ca829503fa26ec4de896512d226b44c881330d2601c26a5cab5155a07ac69cc8911a822ac2164cd39159208845568129019a33dc570876903d603f45518a9b003a352456c8cef009e2b041648ad50efa2b742368ad103362af41be82d3049d11b63088cf8859303f454d8aa3003a33bc027818f1a5a2af41be824f059211b26a4c7691a5a2af41be88ad1162254c30a8add0ee62b026a3c6b31205351635e882f0109350e1f2806c9a73088455681eb019a34e455a8d0b1a830b7c1af832e9a732b241108aad03d6041409480cd062e33dc5708d391a6f1ea469b4d3f929222ba69ec6111136224c5588ae506ee34ee4a388ae9a73063c07e8aa3153600746968abd06fa34cc56c8cef009e093c164846d1a6f2b5444c8ac49a6b2a24512446d95462a6c38688b1115a1d8c23684e30ba606340424d33804a007c45888ad0c22185449f895315a22b045748add0b26204428086d31a63346c5094d2f86ee22c2696c19b15a234ae30888b111560ddc4a38ab11a53225c5724d219226204445088ed1a3b29d468dca8d1515346654d801d03c20c1c44282e505c61ce4255801a93a729e453d8a6a8f031acc2f1425994fa2282110c1eb019a088412c80d7156a346c3b481eb0f0e1de43c08add15b2274c56a4d0f95360074506c2eb05d2006a0ffcaa100062a6403881ff132229cc4de4259844207ac0668ac904b22b845068d19156934361b388ac941b07ac12c8ae10ed203340fa8ad919de2b043c1878915aa2b744e9c70d089f207c3af444d9a4222b212cc7791a1a2b62110c221043a07ac0828103031e05cc06680531542008c010801f00022a6412c80d7156a33dc5708cff1562113411689bf138225e44b78a8b13b2274c55c813105ce114c4d6832f066615844b2836707e610a44c78abd15d201c414c82f5089e23b24e9ccff15622a8c011802105ea0ee41dd83c311362af45728ad506ce34944a4832f115a020c23e88810f42238440582d6889b07ac55a8a0d051e) (ReplayFast.packedGroup 6 0x1d9456c4dd1913a2ac26ddc025003e36ec4778ad10d02184469285e10ed212ec27e4dad8c2a36b26e7cdc90bca373645788ab06e60df45588aad03ea2b643c78d089ad717946b549e99b46067c4f48693066a0d141a48aad15c234de69b88ac94a72a2452949e99b46179408389e91b91369e403806c93d3008c00f88af11560df43b489e91559369664e89be9b47067c0b98021003e24246d1831512ea043c4cf8979151636945688da71b77014c5508001153223bc476868f0d0e0a646cd4da5929e25546d24da3833e25d46d14da795d224e449f8da595ca222c57049a7949a269a6d1c693069226d457046938042007c0878693133d25d656286050bfe2b444aa8ae0845f2ad456480cd045e36ec4ba83f3141e0fd45748ab9118636c448186a91b4525d655a8ac91b4e25d26b5cac50bfe180c5688ac10d52370a4bac5e515462a6c6d28d6b15d225d45708ac50bfe180c4558ad115821e6c35485090bba17840be887f19be23fa6e5c8ab0f5a1e6c6e08add15b220444764da58bca35ac5748ac50bfe2b443548da49aff08a416089c51afe11726b5cd6b1b9325d45704d6b8bca0d045628603158235ac48d8add1b8f1eb44554d6b9b8223bc47686810bc213744558ad90f5a35aa6e2c9091ada23bc56c86811b8713742f04dc1952225c44f083189b7f27746deca8d13f136ee564822f156a03346d389751b722b826d6cdad115536e62f288ab1b5a36de5608603158936b60f58cef1b5936d64b88a789b672a0c4d54db192ea2b8449e8da29b5f29e453d89fc9b571e543d78dab15b136b656c87b31b5707d45564da792ea2b844ce89471b472b446cfc5ff1589365e5568d2d8f6634ba4bac60515891a1649b893315a2182c570422f956a0d040cf80fd0042007c087899f12f2277411783f30d0a0c62425c31915691a161f989a312e227f44cf8979151605cc3428ae510962424491892915c22b443088d2c90970fcc5518a9b00a62a840008a9908b211741e0828f157204c44d68965131e01c42b08ccd15d215be477856f11d91a164d3897514fe268c4b889fd134225bc512899f12f22a2c09480250042365c3428ae910962b84696861115a22b1448e85c108b2195432b83b90da72b3445d88e28d0b26844b78a25004a008445b8cf715c234b43088ad1158a170432a8657159a16c4359864c85931954326422f934e25d453f89a312e2291c4fe89a112de27644cf8979151627740b98129019a367c1178ae50d0a368c4d1897113fa26844b789d915462a6c01180211b520bd455886d308b20fd455c88c305c2240448183b705520b22369c9231252369c57046859b46242421f81730252033455180531542008c0108001153236a422c82f507fa0fd45588ab902620b8446189ad076225941eb898f00e2222c570893b127a2b7456881b30b161b4c3728685159936a61dc83c907822ac455c82e11b33230c1d8422f845e36646d1cae91aeb100418c422f921208bc574840111da11741498d749b3f05cc06683171b3e2b946d18909124624444948ae115d2369e56886a90c223696481887f0bb9368e4d1897113fa04a422c83b907920f045588ab905c2368646383b09b3f269c4ba8a7f134625c44fe899f12f22a2c0298aa100022a646cb8d9915d2212c5708d2d0c222b4448e845d11de23b4147856f1b3b1a1c6cdc0710266263c54289ac9a5b26944b989c5115e22ac6cd8aad06ee34b26cdc7690046007c0fa822d15b20b043ca8adc9097245c22e88ed11420acc40787691096223456e8ad50ffe21ca6cccaa3153622dc654c90112061af46544d97921211741478d75045e2ba26bac90900a62a840008a9911de23b42b78071131e25944d681330d0e2b444a3894b15c22b7442588a0845f24cc683419f819a067c06b8d75045d364e17383d3076108be55e8ab5031e08bc20d8cf715c2267411a8d0a9b231ebc56e423586ce25244568aa3003a0f8c16f8cff060e11f40db823304fe0b5c3d081e6845f2af455a822f15c20d9c6af832d06622ac417482351a510ca629f8650846b2a8c54d894908ee11ec45683e5053e08d416b8795042908be55e8ab51b262a8c4488ab107c60b7c1ae8d9108e60c1c194894d053e09fc11782d69b2b22dc41089009b27222c5724d9187c60d7423b4d8f86d6088c5564d8d87b20ec26c4c2e7065935d60cd8ad1033e035c55a80fd019a35d467b8ae11b0a36244ce4d8b86c622ba6c4cd0b1b0f2a6c00e82df19fe0d8c15588ad158a226456a878f0f52085400a81b7060e0c2c1f580c69b0b251c4ce4d8384522ab26c0c9c508ae35fe4b989fe9afb13f455684c504122b626bdc6ad1af320dc47f4d7794fa330c3a34d75833e035c55a80cd19ee2b846b3cd5f1a15358e45e83b09abf0b7c1b1832c9abb225c5584d3d92e62712695c6b1150f14f4329419f831e04a4066819f07e633dc5708a87157a35745748d2b1572101c69e8ab49a5734ac6854d5d927e342c1b9847707c626726adc8bd19293546405806c9a931e741be88ac9a6724244a988eb102e2b72695c8c719292a1e564818f019a2a8c54d819b15a2283c5748d630a11283e0b9805300022a641fd84010262037c4d68a8513311b4e5518a9b0d6623040c68ca9120d07f65448a86833f2b240fe810302e603340298001153233dc570819f15b2))) (q (ReplayFast.packedGroup 6 0x7c1a6835515622ab467f8209115a2b643b487b315820a6e4b284c51a3e297a001c0cd02e6067c00280d7156a171469b833501fa000c14d8abd089225e452b8a8b0b2a2ac41a88aad12d722b46a487690f661ebc56c8ac115ba13142e3c8110e891656066801d05be33fc6af8d8b03d6106c456876912ca2ab42ca8ad90f361e3c3ca820f15822b742e38919121a2b44572823507c61bec18388e70d9f0a1c0f345c782e60094011801f11de32e42e386cf044d25963b481eb04121ecc56c8ac1103b13143a44449866a03f4509881d15620d445568449115920765288a13137e0094011801f05be33fc6af81eb083622b43b48449155a089c2ca8ad90f361e3c3ca8ac115aa2b7428088510e41165654d801d0e7e35c2224c769004a007c6a487b31a222b6214dc335004a007c1a6835515622ab467f8209115a2b643b487b30f5e2b0456e84c51236204427e825b9a6223b2001c90900062af44aa894915a22b9402bc68b11de2a2c4bc8a4304b5000e4848d37069a0d545588aad19fe357c1048ad9000623bc6b6868b15a1000e1048ad903d62ac416f8909066a2a2c548897912e227e45218a5b0006015c22d899715ca251c4a28ad115ba1a2c40886e510a61d1a12dc6e10cc62b1202bc3b907820c1c57281e1128a2b5456e805390221dac3a34003952225c45178a8b12f2290c4fc890900ae014c550800115322ae40988d23135626b44d8856112c225944b58a21131e273c038881d0006116c15d8add12a22b4434586e50b2a015626285c880072a4c4b989d100aa000c224825b053534de00f8021021e26944b989c51432267c4bc8a8b134625c44fe8d371afa342a6cbc4131b1135f60128023003e33fc1b181eb115a1da46d182291afa2b026c3c2e7085236626c1cd871abd35be4ec8ab09a6f242469b8abd12aa24fc5688ae91a8b1a2c4774d37921204a422c845d19722ba44998ae51b520f042148ab89973014c5508001153223bc476869b0d2a0a4c6cd45c581ae2ad406685e50bf217cc2fb85c5020e2b845688ac119ee251c65c8ae51a130fcc6af8d5c99ef362c4558ab10f4e342265cc90912aa251c4a8893d157a2b9456e8ae911de2a2c4bc89f908b211741e482c11b2e2ac24ccc6bb071f20ec47f400599ee0012117c4dd0eb90016029817300022a64117831101be26644b289ad026604c4564819f019a2b8400283f3071a357c558838f13b20cd41a8834d155a2af46498ad91a6e24244aa8949127e254c5688ae515d22b74343865b10221b84507c8eb13d3346c52149d98046008400f810f05ea27a44d0438f819a08bc570800507e6357c558800100a605cc54c831101be26644b289ad02620e344cd896913222b245518a9b1542008c010801f0bca041c17a89d912de27041c788af06d60d9c5568abd07ee283c0388ae90ac235ac56c8d57045208b40f582c106662b74440840d92023514481438f845e00140668ae107e6357c5588975157a283c189cae90d0a34a2002cae100a605cc0008a99045e0c4406f899912ca26b40998131133625a44c88a1f1592067c066802500420c4c1c78335081a32e455e88af0c222b4456286570b82288c512897912de28dc522800515d2107c6b4cd5f1ba1001602b80050d0e18ac36f85630a593496155808499730cd40128021069a0d545588aad1b1622b430886150f5e2b445628ac115ba195c2e08593126227ce51389cd8dce26764b88a46881b0e3c5508a99121210344aa8949127e254c5688ae515d22b74343865b0dc2290c4bc8a8b11e2205c40c8070881b24241c58abd069a0d545588aad081a2ba4366c93313391036012802111d235a45688ac50d0e195c47785c119722a2a1c7c0250042007c08789a1134625bc4b88a2513fa291c1c78ab11abe10346c5861115a22b1432b85c0881b2424206841f12aa25245748ad115ca1a1c32d86e0881b242455e845907822b94499894715d22b4434389cd0dc10c4e570805302e6000454c822f0622037c4cc8965135a04c406685e5020e0c4c1b38975115d0c4e2f28ae115920c4c6c58d0a87971e5445543139b622ba41c7831315620c5e0f58cfe862723a42f2838b153600741c78ab119fe357c1b182ab116210e40c585dd0bc22b1464087550bfe080456c8ad11ade2ab2117cac9033e05cc55a822f157a1b341898317081a341c55e80250046008400f83cb021e26944b989c5143211343b48da304522b04556850106fa1ebc4578add0c22164c56843cb957a008c01085e51ab62ac469289c112de276417a8897071a01540298001026226ac4b089f3079534962f28023003e36b4560860915a23494457876906fa360a6d6c8ab1b47008c00f87690f66360a6adc373115d10361f98129081a2b84445889115ca2ac449c8d5b15d2101c55c49e995122762206c0531542008400f80011532255449f8ad115d210342038131135a25944c780710d1e34cc5458979133e25d408746cd833e05cc0668021003e368c4f483151b9e043c4cf89a1134a25e44b789731516289450c86cd15d2341c012801f1b5a2b0422687691b5613f456884bb0d5218442f04dab804a007c3b48dab0a02164c56e46cd8d9a341a3a0c69f0bb91b360f580250042007c6d68ac11b7637343088ad1158a24642e08add0daa1b346d5850109f623d43a084bb101e) (q (ReplayFast.packedGroup 6 0x67e5728add0cc6164c0bac9f30b81041e48480df15ba25144e740df804a007c2c987731022096c2804003921200940108003157a25544a4893f15a22b945748ac50cc61704512896f148a1b843408687131d000e5518a9b003a0d041a68355156a2ac45568d5f19fe08141008c810bbe17742bf818b010900065648105000603340128021003e041c00086110c2a2b445628ac102ea0fcc1138abd0336067c08780df15d1089e1108a2512de111c6b38ab48443009401085c10caa198c32b8ae5159a22ec47183e31ba1067e1f984011ad22ad20bac61515822b143088ad105ea2ba40ba8abd004a00840cf82270b8228944b78447156a08846874447889a110e50a89c1004a008c00f87691b5608a42808aad0b26364217ac61115a22b1430a8ac102ea2af40128021003e0bd40cf82270db61704512896f142a14043b4844c85eb18445688ac50c2a2b040ba8abd004a008400f819f044e17045118a2512f225bc5458a1511de1a04368868709f62b3425d85b10bc5089e01180210caa198c32b8ae5159a22ec47183b907c60f4c5588ab905ea276c1cb897113d9067e0128021003e043c4d0896f144a170432a86630cae2b9456688bb11c60ee41f18d6e82eb0094010801f0336067c087891d13422694574896f12e6289450c85c10cae1b5456684fb0b621acc5284001820e00041138abc8003041c5648105019a0094010801f158a13341f9800115d21424568819b021e037e4d0896f144a1704331865715ca2b3445b8d46800303340828ac9020e13340ba83f31542000454c840307f6100455c8ab501be0b9c1968d8b06d60ccc4cd8ab1155a07ac4b48685132225e40388a8b0d321b4c56c8cb9088e110c4ec46d385ce0ccc54d801d041e32042ef8755115514265518a9b0d5217742f0887f1156240c47f8cdf0ea205f4284469391322b52266cac5115e22ac44e889915622b541b183770f1e2ad45568ad903ea2114349419f804a008400f819b021e26844d1896f12e228944fe85c108b21954331865707721b4c57241079592041406680250042007c4848107099a184430a88a715a22b145608759157a252449f895315ca2ba40cf8adc8eb30fcc0128021003e066c08789a112de28942e0866315ca24cc57483fb08022ae46c48ab4899b26d408280250042007c2668ae9127a24cc5688ae50336043c4d0896f144a2b1433185c0899b041c0ba83f312122b2408280cd15362a8400e800115320fec200840315722ad406f82e71abe0cb44cd833315620dac4b481eb155a2644342807112f2158434c8a8b19722b64266820f15a232040cd85df13b21d641e48889117a2b9265cc81b11d5041e08389b5936a2af20cfc6630b261704512896f142a291427d86dd09761a04343819f0bc532a64628888820f24245648105019a0094010801f020e184430a8ad1158a2b040cd810f1342268c4d2896f12e225cc5128a4714321704331865715ca2b344a285b115ba164c37284fb0d02294625d85e2820f242408280250042007c0838ae9127a24cc49d8ad115ca2b740cd810f134626944b8897313fa286422e845905820f245568ab11a5e34b43b48a219582275e2c98500820f2b2408280cd158a242408389d195a2251c4e7c89515c917161b188b0820f0094010801f0336043c4cf89a112f225bc5458a250b82195c56685b10bba1a044774105820a171408349c3828a0eda4d6c80100d926ae1f188e292eb25d45404107820e37224bac229062725dc4e441078bca041c55e8975044f356c6854107844e2ad40838312899b2a8c54d801d0422083c4d6445394f6270a189c5e519ee36da083c227156a2b240838105019a000454c84cd07e605d46af80df1562266c4b4899106260fcc6af8ab1121217945508a9908060fec0388ab90ac20b9c229832d03d60dac556868512f22a2c34c89ab11d526b66b280849357205c56e8d9f12a22b4234cc6810d32263e0cf85dc8d0b008c010801f137e275c111844105e913364c78685099925960c582ab08711a1616f8cff06c61794458876903d6242454d8023003e00744b28aad045226fc4e1897912e22a2c4fe88ef08b21a041dc85dd060e06dc640422795922a8c54d8685044e0fcc1fa840115722ba44618ca8844f179406689ab15d236e46b58ad9158a17fc3018ad1158222ac35487ad0f66178456e8aad0976089a4d5c5e5115626ac48d8add0f5a36da4d5c107019a36e42f28dcb1b6d1a165648107020a03343428401131f36c457442278046007c6ab82c1044e33543a44685921217944c78ae91ad624f4342893b15b22b445728add0c122b044d58aad1a5a35724d5c023003e355c0fa8d7e931f263c266cab11b3e1334568498f92121794011801f12ca2ab46cf8ad112a22b74160845d13f227f44bc89711516270c6e2822d0f122b024b2c5e51a5e34b43d48ac115aa1824568894711262b920cfc5b11599000e0018d0682e720146d34005883e34e2001c19f000a171406b8ab5019a000c1f98d5f156205cc55e83671b2e0cc455c86cd071a22b44ec835108922ab44bc8a5712c91b364a48d2882e70fcc094834d13b20ee41c683c915722b941738d628007001406b8ab5033e17140b980cd1a6e0cd40018ae90d9a165455e841f0892357c19889791562295c1a888ad12ca2ab22cac335004a) (ReplayFast.packedGroup 6 0x1df45c549c9905621e24e2c093012e2cec5a086110e112706610876b184526d601d803f0bc62c224b5c96b1891263e4b788091016263a4d2cb4b12322d5a4d0c769005600b4561877b0f062b6c56b899b8e1a1ce24cbc96f100e20144c7c84f00da25ce1f388e292df237c47083e5109d25ae6018783171d25a62d886530c92178c0528671028d213e3388cb290970f8c184484589b61d723acc81f0eb91d560b0855d1b4d1d0625587388db7080419746d5910e0cb2369ca6f14311b46414875c8b2b1a0c37044fb89761d9a266c3f503d60c6218ac4071a89037e142806c804b0de445640238e2a1d72000cae10046037c19a800115520334012801f115a22bc3b485e50c42187c30c8ac515822b44564889d11322ac456a87a10f1e2b7456c8593098a1404509897914ae1d240f583150b2911460f5832e81bf008c570845101be2ac444d889715aa2b943d48949155a0d2c55e40df92120334562889511322b9456a89451266251c4a487a70f1e2b745748ad1157a2b0456c84cd0bf6037a228c909066a000455480cd004a007c45885e50c42187c30c8ac515822b44564889d112a22645588ae515aa2514499894915ba2ba455e8593099a037c3458d4515b22a2c38689791426290c534850109f61b943c484bb08a22ab43ae81e1101e088439b46cf92f2295c3a4444990423372011cae10046342a110c7df10b1067e3458103880223ba011c0011552009400f83790892067c11085090c42187c0818ac515822b4455e889915aa22b43d487a10f1e2ab456e8ad90046164c26289c909f625dc50e46cd8d16351434ccd130b911a4e53d8a2e8a130de4457422186f21794457419f8892000455480cd004a007c4848221033e188430f88a3158a2b04568889511322b9456a89451266252456e8ae9157a164c34584cd11de037c5458a9115b225e44b8870d1426278428084fb0f1212ec556876303d60824425419f833e1124110890900022aa40668685158a225444c8ae515aa251449989490f4e1e3c56e8ae90a122af2342c3791161088656285e713a1040e0008aa906f222b406686210c3e2b145608ad102060882221ca8d1455040e5128a2912de25cc22181031569165667f8ab48047008c00f8775089911260008aa906f203345648619115e22c44848449132e2b944a28933128e252456e8ae915a22af4562889915aa1e9c3c7850995822b6406f84cd87e610046af8ab4889b0b0411644499592000455483790c3222c4457899715ca251c5688ac50bf6226456087a715a9111e4c98a6713e911060f087a50e6d0d463f788de85eb201c1f488e0820f0fac1f48106853713143a2425b8e1e222211ac7ed0e6d041e402806c820b0b841e68306800300046834103938a28646be405791e6117442786e48003000406b8ab5020a033408383350206015c11a8ab106a22ab468b88ac846b033400080d7156a041c19a81050206015c2ca8abd089225e44578a8b14ae03f400e8d5f19fe0b7c456841b083e2ba44b5825b15a2265c57283e3046a0c1c37d81b711ce1cbc367425b9abe107c574841d08360fcc16f8aa30d9635144878ae507c608d4184815d0359015e14d825b1212357c67f83f305ea2af44aa8949127e2b44572805715d10bd60f5833506aa2ab41048ad9033e0fcc4518909132e2b944a2893315ba2ba4408868b1a8a037c5458a91158225e44b889f91486296c56286e50e8e22644298ad508b60ee468c425b84b60a6e558834d0d9a2af212dc33511621da44848a9b004a007c6af8cff05be0fcc155825b155a0d5455e8955127e254c2328ad115d22b741838d45036e2a2c10a89790f36284c510425b8ed2009400f8d2d0f3a2b0414d8ad8844f295c0ffca8d1425041e00080d7156a033408280d5020e03f45628dd11b06273a083c107033f36145684107956a041c453819f033626d20cfc9090042007c087899f12f22a2c0cf8abd129224fc5728ae91a1235120cfc01f0042043c4d1897113fa267c4bc8a8b033e357c1968ab105ce27641dd8ab8833f24241f984591a8a2ba4499842915ca0f0455c4107956a041c0cd8abd129224fc1b38ae515d21a2c44b8ab111621da449f8ae906ce2424011801f1a7233fc16f83f308ca07ac4778307151608cc4bc8aad137e08a2083c01f0042043c4d28973138a268c4b88a47133e25e45458909156a041c55e893f12a60d9c5748add1162365c3458ab911de1b944758d330812164c40881ff1b462b02083c01f0042043c4d28973138a268c4b88a4713fa267c4bc8a8b12122ad40118107156227641e483bb15ca2ae44a2893305ce2b74574868b11de1b9447583f3080611042c58811065a07fc6c741078046007c6af8cff05be0d8c1f981eb116211643b483b904520c1c1198aac800716c43a040019592041406680010206000c5628dd1066a22b43b4819f157a041c30a8ac1158a184456880fd004a008400f82270b8228944b78a150a02164c56e87af0f2a2ab46b983451569089e32a86630cae2b9456688bb1355067e562833506aa2ab445687a90d25041e19a88ae8007000c308861515a22b14560819f157a0d041a68107156a2ac41f98d5e833f242401280211292254c0cf4107800618445688ac50c2a2b041138ae906820d5455a8aad1926041c56c42279212009401089331276)))) (q (q (ReplayFast.packedGroup 6 0x472701c83111fd380602d805f0cf137fe4078d5c990b2a2c64288a09bfb13146fdc5c9146237e65378a5d0e8937de3c588a09beb27a437049cd833627324cec19b125e1b844ce88a09be720845a54df1949a292a6b7c05f00b635bc499893d0cfd37665788aa70f9a1f0c4448ded195d35be6ec88c30d92241c6f883af076237ac6b787cd111137ae31e81451bd622226f8cb4f05c222445954ded910e14fc65183ad0ca5376646d8b531bda24f46ec4def84d60eda6f6c8db00be016c33f4deb95e22a9c6504de9833635b43708de78886290a6f2c8211a1d378e42a8de19516377e5468a689bbb20fc3e94ddb85c20ec26ecc88b169d375e049809101d637561b681249ba724ac2c986070db91266499885d10b61f7c40784989a130fcc4078900933f1fd447046e985be096a364c05f00b61b2437486a90d6619e2374c99f16721ba45a58d09111e2d3c3d08d7e9ba318642844d098fde025c04a887b128a35aa4b8c097012a21e446b88748dd31b244cf86e91682017c02d86790b6218d431b865512e22cb46848b389b9f20444754d09913234245a24dcd8e2a2d22684c07500ba1fd438787db11120b9c174826c92e32d5c59c868112e125e63c7883e92e335ac4b88b49123202540498dc9166a36ac52189791516040c4778b3307e6101c4a48d089b93025c0488db989ba1e6c30a852692e3246440888eb15162a444bc89711486296c6d58b351b92223c5a78db91b9718544584dc9923220444758a8b12f2290c44e8b2b1ad60de41b98b25166637162ff8dbb83361b826dcc7690f662c9c6dbc1f50e8d36ae2fd8d9b8b261b72374cb5716721a0437486eb1b222d3c45788ab1b362d246d58d689b63246c2008dc1020536b654889e194f627826d5c3351b1614246ad8377165a2c945998b27080222645a287a70f422cd45a580431022363c66988f49b532a446d3ca7b14b5366e455878f1afd36464478b389ae3203c3e94d6790222d2467bc7150fa529e602d8aa701d603c4063499f8d92017c02d867f0d3e19f2364cb3900ee01cc6c8805f00b61b2433f86a30cf91b260398077133e1b0431a8b3914f2359c34086c91ad62ce45a0893319ee35c41718d689ae324cc4568b3b0bce35fc3b488851676195404a809300ee2bc402e8aa70f1e1e9c3d08b4909d62cd45a584c50b26172451589791426290c27c86dd093a24c424d8b33003611f417288dd196d33de59c88a919ee00946b44cf7866a2ce459d8b410bce2c9444e8b2b05be0b841b98b2d16622ccc6b68da319ed1b264cf8b3916762d042f38a790d92359c3408af1154e2224447889d11322d3c5958b4512661c44389801b1b360cd41b9837906ee0d8c5998b25164e2cb406b8d6d1ae2368e5198d9f949a27926cdc8ad0f4e1c9c31280c106153666499876b1ac62d2a4cfcb390dd2267a364c07700e6017c02d86370cfa22dc3644a799672267e4cf8d6a933b267453c499f80ee01cc02f805b133e1bac36389330cfd267e4cf88ae9b231b1c364866b1b0b22545a9499f96762ce4340899f0dd635a419a8d8b06f20ddc1b98b2d164a2c9c59980d70bda172c5158979137e22ac6c28b35008635fc6c7c7690f1e1e845a48b4b03ea3626160822a9b0b1e9c6bfc8991689267e19a8b3916761a0432a807700e6017c02d8b410d8e19fc2f389331156360c5958d8b06f20ddc1b98b2d164a2c9c59980d70336172c5158979133e290c08686e1008635fa6c1c89d167135fe59a89310f5a2d2a6b8c31d063607d41f9840107ea2d245ab8b311062343a6b3c07700e6017c02d887f0c6619f43648679126e1ba46b38d7111c135f62218a749ae3221c59c805b154e223c44e8899169e2cac5a288ab0a121cbc18680a3018d359e319805f00b619e433e807300ee1b2449b8d67110e220c43f8b3911ba35c26b9c735168935c603b8aa100ea017444e8b2b07b209b43ed4d6f80e6016c05681489adb035c2e54d6b911e2d3a6b4c89d1655359e00c80150c66017c02d86790d5216ea24cc8bf00ee01d402e890111fe238446f8499073a09b40e281c715421f4a24cc07700be1f643ea8635093215026b2c8af08c201d403983d91b1610ca6b1c097012a20846aec7ef10ed355e16088569a9b203c3a24d478b72051a0cfc91d033d350e1b5832e9a6f0ee44724d3386ee22b2698c20f0ec534ae45d8d298cd6238a691c3fb1a99347e45b893511c1346645b893511bd280e45b88de92ef25dc5014d178d1623aa688c19b00860d540874d0f91862402685c9310b262172684c47907a62cc2683c35b114133de16f8b2d19ab035c659c3f50635329e17182e50035326e3ca8945115927764ee8a8d133d324e5768aa3010e02d405c8c9e990324cc46f41978c2a2cd42538b38816f065c05b810892c72a144b14add994e01c2568c0d70639089e11384f8959b2a3464d4ac9832a0ffc22e4ac186ee094255ec3bb08b12ad60f587469303260402c4961883211e24afc96112bd2ab62918b34955323142d88d2a9543222424b89db0c76237a54cc48b0a9a12da528c1b7064a0c2a512c0a701e928861f38d42943b155c2a9873493e727cc4fac6731012237a4f9cd5111be238433a8d4293b733442a049d991fe240c2118cde8da3138c36849d18ab212c24e7c559096d25ae4b589cf17021dfc5ff49cf8f12) (q (ReplayFast.packedGroup 6 0x2d0468b8196994f1d5c5a48c6516962d5c408899f1caa19ac5a081970d1601dc03a883f134a2ce445d8899113a23ac5a28b2b151e1fd43878d03151223843ea8b3313d60ee41ec825316620fec1ca4ca19266389a632ce55167238046bf4aad927622aa52ac7df14370b0442e4a19901e20445ab88c511fd28363d385290a4e12ac27649cd812e02445488a8b14f62a345178a430b92366c25d8aac8eaf1d5c7204971954e2bc46534757941a273402d805f12e219fc38a899f118a1b2403a805d154e2bc402f87f50e6a1cdc2588757003216dc6518dd904d925c650689cd0e2a267c462805b154e2bc402f8b390cfe22743fa8b2b0e6a1cdc0ed84ab196a390a3abc715118a1d7c3ab8970941b267c3358e5493cf29ec51349cd8f1e39024b4cb4b16ae26943458daa8f7f0b9c4444757836e32d23a7ca7b14a9118625d8698832f267c3648073154e2bc459d85b11b222d3c72a88bb08c218640cb85e303fe22244b48a2483ff2ce43878d7e832f2cec6c88b4f08c218545788077032e125438a84e6832f39544cf88bb167616c43648075154e2bc403b8889032e194c72683a9075a32bc6b784e10fba328c3f7883e832f1b244cf8b3b0b62395445d8d91169e22243df8b2d0976118430a8b350c322c942f2866b16820254049807500e601745538af100ee017c32a849109ce32bc258875716622d2c2c981ff12e2237446b87f51c062d144d2843d032e1df423c84f91666273450b41ff8c2a2cd45a5859315e201dc24884e709761794407875110621f045ab89a50e6a2d1464881970efa2a2c0ff84f888c336445a78e55133e22ec59d85b10d9201d40398aa715e217742ed874f1266240c47f88af08c20c8c21989e711120ea450c8cae93cf01d472a8d91169e1d3c499899f11762cec36489030b621774457832300e62bc447f8461086622146f587cb0ca51d3e4cf8b3b0b621b242ed85dd1caa22ec5538af10e9e03c43df8ca0934729ec4d147bf9c922864506474f96ae1b244cf8b3b1b222d3c72a866b16821efc2d885db0976177459c88bb01260244039805d00b62a9c578805f165a397c59984011436235c4a28b4b13ce22c43b48c6511121d3c7288dcd169235ce6fc8a9298cb029c512812701920b841718c6500362866248865293cf2d2c5ab8b2d019a16c403a805d154e2bc403b8335114a0c6c4f38a05152e394450c883f12e128664f38a05152e394425d8b39154e017c6e484e1166a12c42fd859314321df46b94a1993c6279c5378a0514322a5c27c8e51094e35ca50dcb2d0d92267c59d85b11b222d3c72a8b390bba176c25d8e5f16661004066866b168222bc45583350ed237fc3ab8dc90f1e2d2c59a8b450b2617ec25384f90636367c50d4dff8ed20cd459684bb019a01cc5788b491cc203d41c08b2703ea0c6c4f18a6f14ba1d2c6ff8e289cc32d243b484bb019a2bc403b801709ce1eb45a5831b198a171a72fc9491be7340c6b447bf8b62176c2ee807315e201dc48488af11561efc5ab89a5123a0f2c3d68b3309ce0d9c1bf801701e91efe48488af0b62177445d807315e2240c47f8461166624c46f94461864622ec1bf8461144a23843df88889cbb23044de4e5b927e22ba72cc7d10ca5395e44a8b389cab361459c4e5394f6285a6b2ca0513cd25c644487d30faa14fc0e28d648eaf267c45d85b100ea01745538af109c21d5c4448caf0fde207c3ea81c504d91d5e3a7875712e139466e688ec9c9f1f441db4dcd902237326b7c6c91ade240a726c07300b6392e0558146941b2a9c5788a0c9c9301cc02d82e705d6051a4b4c5b10bc603c445d82e705d225a429f801a9c8f1c34722c2df1111390e5538af1194e22224cfc99f1c832d1471fc8991671328665088889c7b24d44138e269c77330c5184e3989ce005c00c849505e2222271bc3d9086537fe04b80951bfd38d619a845908ae066c1608b2507022c9a719c76b0b8e36a44774d9b8bde366a6b3c80f1acd38c66da88a0933f267c02d805f0cf938be38788c7111138b63c7875e9c5718344504e2990222d2a6becd7d1141267e4cf8e149c3b12ec2e4499f933e3872713c8b711fd3896549885b1c4729bc5364e21898a387e2c984f89c3b01d402e8aa700ee017c45c87f50e1e1f543e985410032122c24b826d196e385e1708888933f267c364807500b601dc02f8e170e1e36445a787f5154220fc3c788ab128e19e26b2ccaf04d92a8645c805d00b601dc49988e1115e240c2308d6507da0e741cd8aa10fb5386e6f385c89c330b944444e17933e1b2404b809300b6017c33c894b0e1138063ff8097012a25144e2c7a110f5267e3648e010d961be44cf89c51c2b36445a74e138e1a07843c987389c230fec476499f9672267c6bf4d99916e23fc4078831169213146cc8744933f36445a7805f00b6380433e861b166a187c5928b390df2179459e86c900ea01cc44e8b2b1a062ccc7088b57116e23fc4818e13133e10ca709c3f3101e22dc03b836305be10a44568b310ed21e3c5a484c50fea1c3c3a288e1154229641dc87db1512094c4f583949c231a547058b2d06c622b43d0878f16962d2448d8e0f90221314706c69911d5382e06b83411ada10046d1831a9a07025404983731a05267e1ec899e9c13005400c85ba9c0f0c6c6648318932326440384e05819a) (ReplayFast.packedGroup 6 0xd3422c4d2982ce19fc03583f094df14f4324498387a634a237dc9831bfe1bec7328d488df7260c37d82d31cca2ce45638a6f183238e645e83d30eaa11f2545c53d0fa52756439857710f51bee73289d50832306c59c8ac7182a2a2c489890d1232305c60c8c0f06fa1bea545cc13182a2a2c60b8e39182630546ff8a8b9cca0df45458e7f17f12a2e732837d1c6a30444ea8b39158e2a2c6078a6f18321bee45e83d31d0a22bc471823f0df60a0c23e4a8b9cc21dac20c8c1b1022164c42a8a69151a2a2c7574e618fbe3984742c8bd1d093abe20c8c1b07e623b2756c53d0e2a20cc3e94eab9ada2d92732c9d508d23992754c53d0b093a9e19d8cbe9d4b27a43724ea38096049a750c1eb09761d8a74fc37d1c693a763e486509d3712bc39e4e998fee1f4c2a687349d2f06141d8475591c21d544714e958fe21fcc0364e9399322382748c263075d1d5e3ab80709d1f156439d4e8d8d52240a520c88b183112a627f8501090212a24eac9d5182e290471cc36f1c713a2e131828a948327546ff498980b229044c44e898d2a172273bc65b181937e6439855710f129be44988971bf129b65368a6f149139a64108c1493ab0df44ea8e3518222b1c59c8d99117a0f4c47088e308ea11dc141855d02c201b24eac949183239dc1be8df31cd1260e1be836f1c72305a4b1c963000d0b0e161805913062752743c269075d3a161e988e09d071ecc740c621116939fe3d988ac9cf320c44804e659cca304473c8dfe9cfb161c25d85269cf707040df83ae9cf337cc5cf89491cd539de44b8b9e9ceb1c3c39b4e73809618840924e7181ae2d92737cd131ad939b64088c129cd7225c60c4e699cca3042733c621116139964468893182e252460c4e639062241a730c7e11831111e0fc87468823204c40a8071088e104272fc26b075d39462ab85209c9313542ed4e438d66241a720c5b1111138f60bd8155035938e64488b9e9bff37fc60b4e378f5e22b271ac7a91159377e42a8a579bbe295a714c7b31b9522ce3d988b29c371ecc4584a5d94de203c52e874a9bff22344488df998222e7c6f9c1e1020937ae25787349bb30edc1d78159195937361e684729b8f01c43ab897a9b7b1fd43ea49ad900626b26cfc8c50fa936664498c189b2b08241954d7f8efe355a6b7cc9111da358e1fd8bb49abb083c19944378c920a240ac8cd100d910d621b807f086928ae1a0819b1ada11646de8a2a9a63378c6484d258e3234c2672c0d70bee173253dcd7311d9296e3a58a5b14f62a444764ccd89ca15cc2c08874847f19cc33a806c847b08fc11e8528998b1a2437285650b9132d6034806b07d91b561b680eb0daa04942878cb5115d1b560ae81af02fe05f436a85dc996b177c2f08887065a0cbc47d8964995f062c21c4aa186160c1c0b180c695071074073832c936b3394016873888c7155c2d3440d88c6103401d803d00f201ec57c8cff136a28343f78d1e941b0f8c71b49b5927636524d2c33f12d30fd418c486b8f5e34ca206caa1141a22dc49d840d12d20a84417893b116e283447f86a91542292c541886b1ab925a65068aa1116e021435e84488ecb07d44d2874488c71d94550893b1496283445b85c305e6118c35985b11206389c4da8ccd105e0214218818712d11d965508a0d116e24ec4138e3d07961e5448086bd0ba61d94653c03d1a49118e5508a0d116e24ec3f788211a3e2404231839d199a1f6400989da98cb20bc2158900954322dc35d8cca949718546e34a2f8f421cf2231ca0d116e24ec47f89010d521aec35e8463145e22b445586190c2a292c1b5843305422a0e4398879100a169a525c2f3070610bc042889d160928be49d8a0d116e240447f86bb0d7a118c35487a10f5a21ac517842f010a2c4444c8b04945f10cc1508d5c944f227450cc89b182121ae43585a70aaa237a231c8b708420f941f38463010a2a7c0b9806d11be155443b4a0d9276358a4e6c4310d7a240a4c6cb1b010925a671c85e28eaf2a0c4c6410795ae041c5d3449988520cca07fcb3901fe35fa0cbce3b0b9103fe07f8c65032e267c72a8b390cd62d042f387571692170c04b809115e201dc32a8a0d166a131424c8b5712d21a2c70d449981fe3954364870f0fea2a8207fce55167203fc49984991be62cca4d2ccc50631126672a80ff1266267c45d86c912060fcc6328b4b0cd62d0459c89a514b629ec24c49a598ca2d2c4cf8e550cd62d0449880ff126622ec364890307e61d5c5a48655032e2ce42f3849914f628bc4e685c9098a2cd43108b2503361b845258a4d140226941dc88e1142f1fd46bf44999afe29ac4fe893112661fd447083b91c6a22b43b487a70f522cd45938593058212624e6c99f1caa19ac5a081970d1210fc3648757169231945a580ff1266286459c88bb139a2cd444c889d168a2cac3fa870f0f4e238439b82ff115927365178a171266240c2f38aed010e017402d8aa30b2613143b98d9909f217343a58b45093e03340f58cc90fea2cb4470842919fe0fb24d2c19b1c6a116445683550f662c9a07fc655032e1d5c72a899f0cd62d0459c8c651696179c45d8075154e01dc02f8b57134a20fc3458ca711ae228c6578a911516273453d8a8d093a320c2588a27145e290c2e086210b961b8407f8b24995f1d5c5a48c65169620444cf8e550cd6))) (q (q (ReplayFast.packedGroup 6 0x2fba79ec5930c121b7279dc48109a1347668e8ece89e72d1c5898adc89e313cc27886dc9e7303ac2ee4f3783e607bc64446598cb216362c686dc9e6b06243624f338e721cd414381e49e6328742d34f2f8582115a796c0eb06593cae1608afe9e5337c436e4f279022283c6d54f2582ce19e2791cf23181e17a45fe4f238bce17bc5fc4f219a2623aa78fc977152d3c7619f83189e37101c65e4f1985820d2c22b4f1786fe22d278ac40706353c4e2c084e4881735b45e244098816102456e4f1186da22ba64fc12f193d3c3e3cd88aa9e1b023c04586e49e17326451088e09e1330ec6108683185d2cf659e8013001e00445194f0785822bea782c36d11593c0e45c88df11c60f9c64c4f01833a25b44dc4a11806e159c2678007800e284277fc8b911bd28165d18683174114b63418c0a86a72814296434f86a60d5c1a78b7886a72dfc1a98b9a867b0cf41a38353172d0cf65bc833d16f53bf677e8eff185a1a5460f4eff8d0e1a2c60e4efd988a30ac3418c389df709743ec4ef98aea15fc2934ef79db612542ef4ef587ea3bce1e084569bb309ac6ec4ef18b22162c56e4eef81ae173a776c18502913bae0bf81ac9dd30aa415681c89dcf08343b34ee59d2a1f4a771c0830af63b863ee8b0104d93b7e3cb875c9dbb15fc2bd849a9db700fc01d85de9db3062407c4ed783361b8a768cd631da13b561fd84071769358e4778ecf1ac53b4e0c281469da32f340818bb29d9f101c4774ecd8b26010c27f4ecb8b0620fc764c07f0d8d3b1e015802906153b1638e86c385c6222235fc6c301021afa761c07d00f21b1a760c86510d21f4a75fc71b11113af60c480f69d77368c18e4eb99d723aec303860d16d53aee5fe860b16c53ae66208b730c12301275bc18901f53ad638b875c9d331dfc3c38c4a9d070c2418782e303cd013e048804e9c7338e45bd834116b138e61aa833f16b93636078832c9a430b5c14182770fa93386519865b15352c8e178803b007a0cc258fc069028d2c6e01f803d0ecd2c5e3e98b0110192bf60dc8afc962b2d6c1b68b9696230c2c184828503cd2c363cd88b096170fd419f8456961314fc24d4b058f4e22c2580c7d304fa1f7257fc19b06aa117a57ec27903c92bee1fa833f03ea0c6457ccdbf08ad2bd619f81f5045600c42f98d6c95e7253471c49f3929e27ca578c7711a41265e45d899695df243c68b45c78ed6171a00dcadf00352b9e5658af8959f2b1c57a4aaf957e2bca555cab715e12a7e5738aee95372b4c54d4a8d95c62a32544caeb15112a165618a8494e72acc5394a679556299a526cadb149928f656b8a3c94732abc51c4a37957628da519cacf1465287e45e8d8c940f104c6704085954e02124fbcaa7143d02265528a068073009c01c402f953a00ba028c01d13ed013e0138050809b009c0264049804e013a018c089006101160448044808f022402440318062011a022c031008901260188048810b2a7c042401380260212008c0110109003e007808480372c5c00d4af99612006a57acb0500352bce57f801a95e32bec00d4aef963e006a54dcb0d00352a3658d801a95132c8c00d4a859602006a539caf90035299e579801a949b2c5400d4a3d9622006a51ccaf5003528de57e801a94672c2c00d4a1f95e2006a503caef003501ee03d801a80f301e400d403f807e006a01ec03d003500e601c801a805f00bc00d49f79536006a03ec07d003500ee01d801a80b327dc02c400793ee001a038ca6700e125b6533896c92cf29cc4b3497f94e625fa502ca85143d121e544848693e32a2451c49eb951227aa4d9ca8d146d05e65028178935328144f84993940a26a24c5ca4d1479261e5268a32890f281c2434179936605e2038c99300e101664c58058930b261402c496d930e0162003c96d000d259e4b3800699c71c744638ce2882320442084dd9918e37626c7c33f1b1d33260198cc8991700d46454c7d98fa31023aac0930ea9333601f8ccc93b300fc4ec4997929a265a739c70f1d3137b64628dec820f1ffc08340b7869a02da528c2e914a1364e1c08e829abb0ba46ae4a83870239ca1b2c365150536361708d8c99c322f46c9419d81160672268c03709a1133e01b84ce999722dc6654c97918a325a05ec71919c1011e00f8046808b007c0224049803e0122010c0210179333e4408cce9d6722fc65d4dcb8f4e372a742c9491d093ac61b981049be70dbc6f94d039292340a231c09708c5375e30c8dd6889322fc22449d1805a27424e7c02d139d289601d8a248b5b025c2d644ed807e13b2272c03f09c913a601f84e889d700fc27544e7807e139a25ac02d0969014601c80508b5f025c2d745a7812e169a2d5c0970b5516a604b85a8818f00a406340c98052032216bc09505ad0b5604a82d485b7025416d42dd812a0b720d5c093035506c604981b0809b00e402641b3812606ca027c039009d06b604981ac99bf00fc66f40f5807603d207bc03b01ed03e601d80f8843300f410c4213807a084a07dc03b01f512c601684b0819700a406542d9812a0b620f4c02b03d106be04981ae842f00f410b421b807a086a10ac03d0429328e4628ca2896f00b425b44b3805a12ca25cc02d0971079e01581e683cb00ac0f24e3d812638f254cc02d15313abe3d488b09ccb0b9c6ca4e618e1e1fdc39b4dff8336) (ReplayFast.packedGroup 6 0x240c4808a370d5a1abc3518084a17309a421583b687ff0cdc1ff80dd06351a6e34d84c10b912af619b83f5157941e63ce88b09ddb41e456940859dda021415483b6a16f22bc45587a9070542d645e88e2a167042c4ee831ca163327452150af92a61eb445a50ad903e084c3af440f84261d9a0bbc40f063605dc47750ab881e034c18d50878d0e23bc31783f302520ec283bd0871519009e01680270ed241dc4d05099913a2b3a827c0090016003484c904f153d427655d84070d164292827d09d209d42a6006800b00122b3a84cc00d0016002484f800d0016002484c888b1519429e6b2831ca0ab415453950a58be640e2851c37f19d1428643f88fea13f225c539509b898a339284cc065005200ac84c4cc783ea426c663509d80ca00a401583e30619426e032833506723b1c559509986e60c2a84bc2a305ad42563418d9aa12724dc71346178c2e177269bc7df1a6d424640788f2a11f0e84136508da0fe2a32706c69b1c19422e3518902a1131a0c8165087912229ca842c88d1519420e5469081911e2b1a83fc88b153d41f64478a8ca0f709a43ea5079801a002c0048663159d41de2d28528a0eb1abc0424065801a002c004806520e72a34838c88f159d41be308906d92aa356a835c75d20d31d8c4158212a0cf33cc8185065849a094414f82d8a0c718641c088aea0c307d41124065801a002c004806520bf415c54f505d8e0e228c381505b85822c2a82cc763106a084a82bc895158d415644b8a9ea0a717b4705505180aa379c6d54f61913629ca032cac7110a40c4006806500561c7c7b08d72a09f29cc826c89d158d412e3cd84e4a0931e3c39c5047883224fc4815045912a2a7a821c7e1003541064198ee0a07f2274539503d830610ca81dc839120140e606b831b206f27944c38d6c9faf3f5c22c503583360d0406b831b13c227f422c893108922b7a819c1b303561bc40be8902a063226456b502f923a1a2c768502d9262366a815c7f90fee01b271dc5cd1c761d22222c1f501ae13143bd804319ca28c451a8d3d13263594115810d088a0c7a814c7ad0a51409e26285f7008633947e584fea04b124c2b984eca04713242658c88a0430fa41f5806c99d7238446f83e907d633aa06fc8e111be1cdc0b380dea03f0fcc1d8501d827a194280dc5a50a4d406624484eca02f0ec413d83b6a02b0f04783501383c21cda808c2c10f0e216a807c17f035540361b18cff0656027421380f6a01707843fc87f7060e0c2c0b1806ca0132d04008800f15351d6638a8758a00f0d8c195500586e20412801c93f1e8940060c080f4852f0c6c14b831c897b12f42e64f8792a63e1a7ffc7ab00961492770c881110a3b827fec011002600ea7fdc8c50c993fe616888769c1b205c2608e0c9fef25546784ff58cea238a7f9c9551ec7186c7b143e59e0619d41f24ff18d561a9c7ab4fef8b0e1c22047c08f011a216a6a8c8091aa10f9e1f38fed8e1e3fb21f2cf031d260f9411f4fed805600b47a14e9391723a4a7f5c8bb131d0f9e45c839107ce27ca7cfc70d1f3d3fa63ca88b09f2f0d547cb4f3b8c123cea7d1c2e91f453f9e1aa819b08b93f962038af09fc71f9442b4fe183de1d1a7dbc71511721fd43c88fb70fa93f7e245854d09653f761fd8f929fb7131427c4fd992fe26127ebc977149d3f567e584f89d1f1c3c7478fd49ed7072c7b54fd58e1e1cec39b88650f46320c2584fd3897a17227e8c6551f3b22e47ce4fcf8c422c12204c7e9081135ce39b873b0f4e12c265cc81b098635cc65c4fcd857a1fa442b4ef1811e3bc27e5c44314253f26091812502ba06ba117c79b045d2c363108b0c9bab03ac30c8dd49f8f22ec3e98fc591ae1922647c615191d3f0e1fd8f1987763c6270ece1d0ec53f061fd88ee8327064c56e4fbf9da619424dcc9b90c913ef63f687349f771cec7dccafd0fb53ede57e87369f6b16e417588889f5b19747d64fb387f63ec61dd8dfe9f5f17bc0a8c5931b3605443724fad825618ba7d5c7891ea513ee0f584fa9f53061405749b9830a1942038c19d00e226e27d3c71d11113e9610887669f47082c19540238046308a7d0c9eb13f53cee02184ff1e7614027cfc791045d3e763fa88e49e833d046434f9b843e1d2a7ccccc30e9516262c484c109fd3e5e1fd8f9587823e4e0cd845896572cac0078013002229ca73bc6631ced3e460b081269f1f004451c4f8d8da613e27c5c01115193e266f886e09f0f1e846864f85936e321c0ce8f838b121b927c0c09b0b953dfe2d886191e713df645787a70c493dee34d869919713de65d5881117513dde45d88e311c2202c4274f758f2e08ba7b9c68b0b953dc63868cfd09c226d27b7c1bf04d9352e0668d4a9edb18847b1429997ee0fd45e5429385260a641124f6b893a1cea4b7c8bb12dd3da65968b251bae2cea7b3c6151e1d3d964088bee9ec71e9c4554973917619c44b94f4586fe3d127b0c7f515ad3d7e3fa88de9ebb18847874f5b8c2a14a27acc71d04c2367a785c8bb1e153d5e009800f00793d3e38687ed1e9d3d5638787f90e753d4e02185009ea31c347a7c78d0e6d3d363fa8c4e9e971f8c2c88854886f22ec47188df086e1932785cf030cde19c47854f4983ea36c27a3c9a9152d3d1630c88ae9e871fd439d4f418cca1984652458d8cc2163279fcbed0f1e)) (q (ReplayFast.packedGroup 6 0x238c5198a9b143e22dc3058a37151222843438d1c9d8f00241f189f71d2537960338e929b4b22f421e4af382c206b212bc25706e641ca3aac15b0291095e00489f7129a0f8c03c803d007601ec3aa82d305a2095c00481730ffe079c741830702ca22044714755801225341f18af308ea11f46d2875502e622040ae83089b4b347c4708881065e10f20bbc71502ed3676407881116362932663c309061a0ddc0f34aeb8d16179c7054ae38fea2b7e51e8adb91322b3a56bc7150ecd0f9600483e495a71a2c36e4acb926e280a563c9091226247c4968a89153e2abc45b89aa852707cc149874687cb253c1f2410981ae0422561c61b11552afe3d788b490c7231c38a883520f51a5e49a890082f3060407b406590c61c1a014c6830b91007627385e280170354005400d825a0fe40bc400b8d2e172a004c009001a002c0148ad71ec20024006800b00ca00a456b801d06c64212079c0f306652aee14f847a956f09b43ea4451819a1142559c6950b952a9e0cd8108954b03341f9832c953b1a5447749a1916e24d4481456f8d06172a032c02915ae002c004800d00ca3d822b5c893153d12f64a488ac80cb019476344558c92160c3e94191906e1adc483417790621d9a087c2a105b102e610a82ad217901864838865120500a67f6802880570aac10a402980160024006806115c6415400e8065005200ac1b1830a810b07f44fd4061801a002c0048fed20fd00b63878f42804f368c2e6401d801a002c0049083004e179456d904d1566413c55f8ab700ca00a4006800b001200ac185830d06ee0de445383b91472299c016801b058200741f983f50802018451b8aeb15a60214461819b12622a7c481845f1dda1a0405acf8914010076006800b001200b400d904d15660194014802b06160de4533837714720c341dc80270bca2b6c8278abf003a2b9c3088615158e2b4c56189a1033624c4021859308b227f450089a31ca637c408790c70a0100768278abf001a002c004904d15660194014802b06160ddc51c802d00360b041bc8a67061a0ee401385e515b62adc5528a9d003a035c18d89e313ca278469e89a7130e27f422a819b03222b4c30d90a920722b0c4d08043097a3394115810b0ad607b40f880b5191100b60068009001641345598065005200ac185837914ce009c453830d0bca2b6c8278abf156e00b4575840120ae2a7c1ec80b91596427481c8ad30d2a28cc083c66b11760d4205cd04d15660194014802b061a0024005800d20ae2a7c1ec8abb156e413c55f840106160de4533837714720ee401385e515b62a9454e86110c2a2b1c5698ac3123a066c0218fdd13fa27ec4fc89a313c227ac68d810d021e0c640bb83970ade23bc06780b903e23672016c02700ca00a4015904d15660c2c453904f157e2adc006800b001200b41f983f51bca28da016c00d0012002c016810715cd00b60068009001600b4526904d15660194014802b06160de453383771472009c2f28adb209e2afc55b8aa715a6186c2228ac2954f0034004800b156e41345598065005200ac1858adb06f2299c8528681089100b68268ab300ca00a4015830b004e22a4016899b15ae22645634107881a417a042c065005200ac031c3d90619009e8268ab3209e2afc55b80650052003400580090056009c1fa8a37061a0f6482f4061801200340058ab7209e2afc1fa8a3708022bac461893d0109009e56d904d1566413c55f8ab700ca018c0308029001a002c004802b020e2424185830d21022b8c1bb8a39154e2a7c1f78929124e24445698adf15d60f2c01388c318ca2934663880f19ba1ab483a4aa7801a00240058065005200ac8268ab315b6041c185908115c60de4533830d0772413c55f8ab7154e2b4c48e893115d62b7c2068acb206a1a048524aa7a09a2acc032802900562b6c083800d0012002c185908115c60de4533904f157e2adc8548aa70036246c5758da519421a043548acb0bda40e26d2cadb020e42045718909209e2afc006800b0012006c48d8aeb11561da48268ab300ca00a4015830b06ee28e4160837914ce2adc8188ac30086419c56b8cf3149a07d418c8da50455419e38f88310f7140c640788ab0ed2003400580091e1e331c5264aa7a1022b8c8548adb020e2424553903099f717b46b64adba09a2acc03283351d8d041e8268ab3209e2afc0328029001a002c004802b15b627844fe908115c60c2c1868377077228e422b82c1020e2b7a553c7a11155041e006800900162acc032802900560c34553802d158e225444c8a9f15ae041c5174adb801a002c004908319f62adc18c81eb063603348268ab3209e2afc0328029001a002c004802b06160ddc1bc8a3914ce07d406b8adb15ce33bc56189a1158e4314822894720cd43160218603140237c44fe8e5313460034005800915a6066c0878895153e431400d85931ea6431e2de86e6a18b25141e54cfb956e0c648268ab3209e2afc0328029001a002c004802b21022b8c67d830b061a2b4c1bc83b91f26299a67dd04d1566413c55f8ab700ca00a4006800b001200ac185830d06ee0ee451c845703ea0b0456d8cfb15bd430e548819e8ec31c543b04a5b898a07d44088a5aa1830b0485fc59310b53f667ec8044a17b0a943ea50bb855e10ea042d04f157e2adc0328061001a002c00483f307ea) (ReplayFast.packedGroup 6 0x7be0f78b4b1c7e2d143d08e1484eb0b7c0758361065d07be3b48e3f168a36445a787a90f1e2ce40f789fd148e29ac54882751ad129e672b90e684eb2ce45a48b271c7e2d144cf8b4100ea09d45968d8f05be0d8c6eb915d03b6085486c832b14f20fcc18483b919262ccc4988f2e84eb267c5a08b390bf6164c6818b2522be0d144cf8b4115da021c55189310582066c50d885b15921b9c13a8813102a3d02681ce3f168a07fc049809106f2186428481271212340c59982c11436216c3ef88110e762d5c0ed82fd117e456a681c6190a1224241bc900316ae20444768c9107e6373459841ef9b222d3c59c8e3f168a1ea4593910503de363c19f8d029b1f2ce459385c31ed20d54681cb331927340c6c241ef8ed236445a78e3f168a1ea43c785c3220a394c4f084531346267c5a08b390bf62d2459385931b1e2cb47b482df06c6375c0218f530946127c8ae81cb03b608b411490d9057a07bc0668c930215457616f8aa12202005486c4d8f9c7e2d143d48b2722ba2c940218d8f22bf2ccc6818e54a2bb38fc5a287a9164e1e3c5a481f5012602441bc8619024a033418e4d05916e34128adc9f71111456657e87d4a2af1e8468a515583961ce28a9c3c120b5454645f8888a29f38fc5a287a9012a0244560514d86ea0c2a560c1e11581452e4618888a14f429c53051498372079a8a3c3d911c945164cf8b410bfa2ce23c0c5b10f01450e100832aa2830d5c450513f8f6614a289ec8b7127226aa879c4bb133e2d0403a807300ee2cec27685c90926124487949f78b6a16cc4fb513b93ca0c7289cd0ff1671280e4cf8b41121224945018b52a26f36a447951278dc2198c32b8b53167a22e4893427584e609d422f45498a9215143734f838d1e3e0a89ac97d006144ce34388eaa2630b7c803512f917a1efa896c5b10f7d3dce2f38f72a25706dc0f35129867e1dbc0fa874714c235946ba5127911244962dc85b713ed448e48e86870205448624884e6a23f16d444440578802247451a869312ee291c5488056a1871a4c8614eef8d1617cc65f8da31ddd267e4cf8b38a23b1a5402a511b907e367a88cc36d116133ae15d8ceaa22f1f7c3e951158f2a1d62889c0cd1abd444621d81bf076d443e67f843aa21b16dc444469d81aa1a742e5510b8b720514464864c889b010c1aa844c933f267c6c24e4d83fe193444482e11c994426063830c933f267c4a38e14a20f14fc3244c7f8f2631fa882cd6916713bfe44e8b2a942f1234444499f9672285c4cf8efea207100465f499f8cd6267a880c30b013a2a8287fc657167943f624a84e6908f1f7c42388e50772115a87dc145076943e643e8c80a1e71a0434190f2a1ef066c6fa50f5891e12da879c649167943c60a2865092c302540498960a1df226c59550ed9cf6084a875c89116551a6e221869aa1d3049c092809d01f5439e3fa8b52a1cb149c80c85289b9b02540498dcca1c71fdc25687d30b02126a870c7af21bf0dac45650dd87b20b841d74e79917e39e286dc91311d54366197802b0659435e0b289d1002e031a7d0c3f516163e841ca50d5918e09ac3ed50cd86160c1c0b190cca1a70b8418390d187aa0f5c03650cf85c61c4c18583070e6e1ce40b1855b219b0a2403650cb85da0bbc55550c9885620e448350c786ee0de402650c593162a5285ec7130e7542a62dc85b7155542962ae816700d942760aa8148a11f421445e8675047e05cc1ed88e0a10b22f447188df07ba05ca841c8b919320fac4715081840e1d7a83fc6bd20fb108c481507b927222dc41e8421120141d65968011001e004c555479985ca1c541718b1b05be0b847708551091612443ae87670426384c3cc880ca0cf1d7c3ae84d7041e00fa82fc0a91d79299e59280110026003c5335057866e0c62827c5910cc22b4a826c1990cca1b8281cc88706560cbc0c380f6a04b14a48128524a06b240c75e8332a0632de45d48b9717562e6c5cc8ba5058224c457d502b8a2a2742810c30b01462a82675c2bf15b900260048ceaa01700248104ff180123fc27fec0091ff935460048d509fdb00248154e9380123a4a7f5c0092015037e00480de886f002421b4f7780123dda785c0091e1525be004896e9eaf00247ab4f0380123c0a6ecc0091bb101ee004807a9d8700247614ee580123b9203cc00900f100ee004803a96470024591407d801201f201ec00900793b6e0048eda807f002401f4b1b80122c6a77bc0091ded26b600489ac847f002411f4f8980123faa74ac0091d292a860048aa082e700240b9498f8012263a4f9c00913e528860048a20932f00244cb484f8012213a673c00919cd32de0048cb680db00240364cad801232b264cc009193132c60048cb08d93220444386510d92194a7b0c16702b60eca7a1c69511d53bb62a685409d8f09ec8474de585020b626d2c94b11bd367613c826c9a3b00246ce425784ae25248394a3382ca031a12bc00904ae0f8c03d89f7146634741b78de505ad3476519825707c634744408ec69a3b002403d830704fe0b5c11d8acf115a41f2519c00907c627dc749800914660f8c03c807b1a3a11f41ae8da51d8f2b8c4704da5916e369268ec3e308ce05840ae88e3158f22041844a3384ae006c1f1847508f20cd41b9836f06e20d745468a3914ce2aac3c38ec702c225cc0d38155158e))))) (q (q (q (ReplayFast.packedGroup 6 0x387a70ac76d0ed6300a700c895173d375e02b800f1ff9197e73b8c0f0cbe30b22b8c5710a9616aa6e6ca990ca619240ad85590cfd37260c78a829b3b08141954aa781760d345534d9b835e06c40ae804b024536461b583b7037e08526c7c42f2075363635d8d789b0b179c3b584c5094e164c7ea80549b07015c0088013001e2a7a6b5c5250a4e154c25b4d69830e337a6b3c04b049d3536156807780ae01da222c5f70889329e21f902e8a5f1c6c2974c818682440a5a2c78f16892676305899c908f0bac6c6467b80ae055c03646778cee01a433d48439086211a515c5f31455111619f844498cb00dc8114b578fda3a3a01ac0351e6d14be29790e296a70b9c8064b4f923a3e5a5a5c91d1fb92d264948f9480e3022c0384b459f3e3dc2279cad909e526761ac899c9683249c8a9400b8bda002a59dc92d20212ce648e8fb28b1b17ec2c645898bde1622508c48514212cd62c18ee29667220c77b4191918a0642598c8c721712cb638c8ee6964f230c6324b25917a4372576c71d21a92a8e4628eac941b0a947b749f78af244824e2c1c51d8d267e0dc8d9c92e30294800484580ae0044007801314990af602b8011001e004c55741ff908a03fa0bcc0a502f103fe02b800f0026004458d409780ae329a03bc0111ead01d660c8c631ee630a2039c36d1f9d015e03b807500e6015c6c18b2a81270f4c85a4091907e1f5202bce1522be453c593805715da271419f8b2c80af385402b915e80b702c418440579c2a015c4408aed141a2a446da899f1b4e1a4c02d8b351c7e2d1407f89c516662a8c5968b49012218543108b3b16622c944e980931ad9024657689c5165a453c59381f500b62cd404b80910a4e12ec3a4405795da28345488db5133e1a4c71f8b4500b62cd40ff8d91169e2ccc59c84ab12e2015c44482bd13ed015e6c88b4f16662bb44e2805b166a03fc5068a911b6a267c349809701222cec8798e570a4e2d4c31080569673016c59a80ff012e024429485230c2a43ca551cb331692453c5518b2696672bb44e28e3f168a016c59a8dc916762cc472b8fcf16a6015e02b8b24954738fc5a28b390eea2d2c7008d84933f016c59a8e3f168a267c5a087690f4e2d3c49788a0941b2ce45068d6a857b076c15e4a0d954638fc5a2805b166a2ce45998b3b16623f3c5068b2496632cec1bc8b25167228366c280579c7e2d1459c80ff165a2bb44cf8b4100ea01cc7008b4b1262015c5ab88b71266238c1dc83d9141a2cc448183f50d0228aa02bc0d703361a2c02b8f72966738fc5a2805b166a1e9c5518b2d133e2d040ff8097012201d403980770c2a22ac29484ab12e239545018933167a448c5ab4aed80b62cd471f8b45133e2d048a28b4f1672179c2ff8b3b164a0de46e54aa380b62cd471f8b45154617948a28b4f06c62c12552c8e7116e256a551c9c51c2929e645c8e44940722ec72049c585be38fc5a2805b166a267c5a080ff0f4e453c1b18b39115a2c9c6e58fcf12122cec592819b13a627145238a4f0d2625dc44a8b531c0224cc5a58b5705823dcc5528fe693a700540ed8aa0938b267c5a081ff00ea01cc03b91270127267c5a0868b01262d5a4b0c6870dc111464d18453021a1144114405b80b63952364c2130ec5016e71f8b4500b6380470a4095891a12c202fc5ef098a13e45668a1280bb0bb4444405b938a2d5c53c899f168202545998b4b1262164c02d84ef00be2ce425885fb00ba267c5a0807500e601dc4b088c5101e274c59e405d80e601d403b899f1682016c5a58593012a2ccc49889c516ae2ce42fd8a7900be13bc258848b1ace274c59e848d003207fc02e87db04da22241d686c893a71a1c32b8a0f0db9271653c8d91169e395445b80ff1901025602d805f09de0254258454793d22b4a04aca791672385404a89491b09025600c85471c7e2d1470a805b03fe01d402e8077012a258441f878f115a1cdc1b98d4903c92586245801903fe01d402e8c830fae231c13640959c7e2d1404b80951389151e70a805b03fe151c00c848d0916454449f888112c229e40ff87da92c301d402e826d1d8e25822a3c05b09de017c25842bd94f21cda116c6870cb61b7210fc85503df274c450415180860d541164087804a189202dc05b1c7e2d140ff8a790e69016e71f8b45133e2d040ff876903de2cec2f78d91169e03fc3d087a90f1e2d2c5938b49098a021c5ab805b14f21cec0ed80930b9203fc71f8b45010e2d5c0498a03133e2d0403a807300ba01dc51886930886330c52381511b3609b41708e2f224a44e2049c99f168201d403980770d021a0c59e88c1224a393202dcd91169e07bc59d8e3f168a07fc6b487691c7e2d143d08b4b0f522c9c3c78b49010e2d5c26281ff0e5e2bf402d8ced117e35343ea405b933e2d042f78e3f168a1e3c5a484c50ed21e845a587a9164e021c5ab872f01fe280c02e81e5002a2bf42c980930122016c50984ff00862c940a88a5f130e173406680c9023a22a408f4151933e2d042f784c50b26284c27f8a69010e2d5c0ff88bf0faa203c7cd885a810f13144cf8b410b2617bc5768087154624643458811159a290c5348a1302a21b9442d885509fe13e415c82c1057a151c021821f194a1d2c7c28cc302e22a4c4794d698e7629e671f8a791689340e2f780548b9f173c649cd131a89) (q (ReplayFast.packedGroup 6 0x7ba7ecc19903363f6291ac905120e22dc4ae41ef925a181c0f78d0aa4671c343c9875e993f04ac64f4f2f925a0d5c79752319532148a8d9c70d23650e26071838894cb016453287eaa45f2e4c5ba8c5b1d9a310a916c89b147948ae01e8332a4530ba403c4697916e20bc34b5227840a0cca912c42f0862004a911c2e9040203ca85ac2eb085e081485a522189c200fa90fc6050c022d8a079c43101e548766a6876298ff1c3463f521b8f261d8a90ccdf10dc9485e0078013151148562c1818b055e0042909c0f10b6a178a908c41d012e0b7c1ae841b1bae0cba907c5b50b662a22906c8351066375a905cbf7125a3172904c87910e20a0c16a5207935a21d2902c53f224d480e16f835f1b29480627084e3001e00fa8ffc013001e004457351df85be0d7c8ef51fd925e0af2721c8c11c8547ee305878723c647128fcc04d0a4d47de127824d04fe0b628fac2df06be36728f9c7190e2e00ea8f8caa1018e019c0f3497586b6010c4ba88a0a3df09fc16b45738ae613928f6c1db061547ae108842f065547a64ae88fea3cf013c3118122a3cb013c09251e39b5e228237fc04f0246047437f8622941f10a446189068dc7283c3714e3d85ca0b8c54448d58aba23544a491e308f211d40b0837f00da09f41d983af1c7a05ec177866b0291478e2ae88d5050601b47b0829d0fde0b5a167c37d08ea11dc167816100d9071e45c87d90fa6071c13651e1818a0c228efc209065d47761f083df00d9476e3268649027a14e403651d990fe220c3ee8b011419475e2db85b91499475601285090c421ee28e9c36d06d60132748c8c707b63a428e8c8b7126e3a328e7c35f05be43321a4c34916c20d0c5ae434986b20d245da500f984e2dcc61a8c5917e62f745e38c4107ea1a0c4988a2a8e171c2c8078700a39b40e4100803ca39722f444451c98f3612f28e2c9312389471e2a687daa38b0b047f351c383a60c1a402c8e311be201480551c196963c7c8914f138ebe3c4c3b151bf809a1482133c267002146f63608906a06b0fcc1fa8bbb06560d7c1b08b8516ce40d4160893715fe307a8ddc83d120146e610782010f7946de1da8183029146d61e883cf00d946ce3c881fea3630f741ed806ca35f238c46f83dd1aa136f643f88831b7946b643f888319c61f5465882890aa22032847c94b211d46ae13581c8a3530cfc0f68d74a34f22345d351a59126225c5d351a38756440a852cc410cae30d202bc0572149431e02b90c6a19b015c86650d380ae434a847c057211d421602b9084a19f015c86743e580ae0f92004c0570011402e02b900a9fe3015c7f84ffd80ae3ff26a8c0571aa13fb602b8fec9d27015c74943e780ae0f9a7f5c0571fd5037e02b80de886f015c21b4f7780ae3dda785c0571e1525be02b896e9e07015c7814dd980ae3762772c0571dc9004602b8010801f015c007401380ae004a36ac0570da926b602b89ac847f015c11f4f8980ae3e2274ac0571d2905ce02b8172931f015c4c749f380ae27ca4ecc05713b1288602b8a20932f015c4cb484f80ae213a673c05719cd013602b804c8093015c0244cdf80ae337a036c05700d932b602b8cac9933015c64c4cb180ae32c28d0c3b5075e467e0c18754a33b30dc54e8c62a337015c03b800f0026004401f8760a33322e43f787d8a32f1a0c02a519586b217e44505193916e22ec61c519180d2031a8c7c7110e262a328c6c28706193e2e02b80131f15462e46287d2931b015c35b86b91319462602b81e120261ce42ad90cca30f31742008bf08bb3176476c518599da43528c1c2c10456114c4fe8b40a303100418d4a7b90221dcc53d517f8e0a1c242aa85a8a2fb16d407a517b92a2292a868c05721a145e60b383eea2ef0a24143830ea2eb22e47395173818a0dc4741517180ae1e6c291851f0c4201328b7c05719321f528b6c057117a0f741ed839f00da213c29c864e80cb21840324f8f80ae004c7c7516b80ae402c3ff8dea9ad3015c19787631ad21d7a8b4c57d22cf16c432987810c9245960ad8e54923f459448f8921187d4596620892518b1248e48f892317e13a5e0c58e96a2c722143b18eb5055a084a8b0cfd50b99457e44c8c18a2b723cc8a9cda90e8d44de408913700a5453e48d9145880223ca89cc057001e004c57151278fb61f4c154826ca24b015c008800f002628da882c7d3220a1f62890c05710423b943ec8901220b1c74881c2a704d943ce02b866f0ce2402c749508380ae420c46f50e782ca0c22871c05712923c2a7cbc37d115e3abc4a48f96a1bb297c4c385ef0d16015286ac1f50ef61d2255fc37d12a62afa85cc57909221502680c79f1a0142d60788332a05f07547745029907a241a72ac1811ca9408e329901187561f6a806c2af054e1f527d9c18b1f6540063c6875e9fbb1e443af4fb38306354a7cdc13d07693e5e5d38893175d3e56218842f1655163e2c784a509f13e160d487089ee3012c3134f6f905a23fa7b4c187015d090e02b824300993a8e1c08ea29eaf1f3c3294f418c22176a79bc53f09c93bde02b87ad0b4a186c857870106fe0df402690290a4e12244e74ee78bce1a0c36e4ee3866e32ca763c33706962dea756c18708653a3e329864902b6051a72bc0670cfd395605281469c9b015c4818d6911fd38fe1a083f51691387e3be84a70bf6) (ReplayFast.packedGroup 6 0xd3c462833d15324a5c878901125b24b9447e8583002612d403e907325cf1eb43cd883ea5cb23148c587d711060eac32852d9855e320c03d5011918a1924772888320214236007908c92f31e844bc434f918a4b64392900d067a0d3c0c58b3500264b5c3d3818b25c94afe2d892bea5cb003c7c5801320e10d3e46292d90e4a403419e83f30ed2441c96b85150a0e1eac25787a70f464b8c9728acf007628e4546801b0bc22b9c82285eb1f3a237c63783b920162424557834f1b5f36bc79752e5918a16e4537800ea5c7060c03c85b90c9941168228acea5af4b3496b84b0a5b30cf496c524d801e4932970d1a718964b7e44d8baca34f22448d352dd9896224c62f52db9a363b3a96cc8c515324a5c96a8b1f254e192459a858321ea01ac8824b1f9532231458f80130ca212dc44192d780d6449a96ac2af1df64412969c00f0af643c646485b921e144b6464912c9c03380460c92d1913a2eba700c8971c014b3e2f185db0c3225c22fac5f50bd62fe2966c54d091612c2965d1dd061949ae1cb8bdc883b49ac20e892717ed29064478a40a593030c05752c785be4404197522fa45e301a962c5b70b7241ca961c08308654b0616f830aa57f1ac4009800f1db54af628392ba8c97192c7e052bb8912139295cc0a501ed49869308bf1125230fa95bc3750611103e3ce840ea56b003c00d52b38bf6307a958c03b21b131ce6398bc7066e2fca639cc6b18e54abe5f2834317714ab616f884aa5571adc954c649254f16dc2dc807c963f004c0078b1f096d4a9644c888f18954a3e04f928ea547316c5fa893118854a762db85b900f549b69368c6318b6246462152998bbe1b1a92dc5130aa612e292bc06900d60fba90ac507091212d25a7cc6318b6246c5fa488b969e222c44b8bac969f317c4488bae92bb0b045f6464b9e3e2d3a19ec64b00320cf4464895d0e261cc477992150022050c0c58ee50a7209ac25887d50f221e8c41f521585da0aac7dfc26503913bce215842d0021257692d833c883b2434935433d8032005419e887d11061c9425b8a9900d23efc324433d8c964a6428985070a2a1da494e87310f221eac25787a70f464854462900d0022495c0c588c5201a00440c1818707e617843268c69110e257441f87d5037e107421a8c6f123e4a0c9508a911b6a4a8c779833d11414a8e8ee8307066a2284779cc17112a317a20ecc69030e0fcc20e832f12b60cd446f891f25064a845488a971b6a25dc4508c5917222f745f98c5f05823bca950c8ef11da49d4408927692bb221c806801124f6108c10c81c90f9e42844ae88e520160ee4818d03111224a7e44e8c16a52b22745e85215a52a4a7c90a918aa51b222c946529f9dca04dc0088097054e072444388810c914a763258a99252e0044157918aa2bf497c8af8c4ca53725dc8e25299803212d425887130e6201a42a69295a52a4a5e0c581831dc94a560088097252a0a9c44081c8a52b00540088097028e0a9c3288887039149ee218842f002146968d2927aa51f055c0a352898af64a3a638cc71180a309c2f78c409217242c630928918c520766158c57103a3022325c53d0c954a4e5c68bd917de3c645d45291824604940ae80c8a50f22745d65285913a2eaa8f4c41f23d1499e2d885da8c974a1c398871324ce020400c80150c9635cc0348147251e3b96462864e8c97499c943808101064a1421c871307e63b94325928f8b06462a637c8bb144223924abd1dd06ba0c1a325caa30106020400c80150c962314327814700d2019c0ac81550962145428987ab0e060b5c4728c6912ae4a0c23e8c6f066a4a3c62f8af118b54a3e634926915e24a3644a8c168c97006400a85b10c96051c03484b12517145428385da9dcb020493392870e26006400a87a3096201a40358147118a193c2c18ee4a51324846225285a4ce020400c80150d6e4a140a380690962141c28988370b094a1e93380811532005400c84b700d2051c03588c50c9e160c882528591821adc327527f91162234626490b921649fc62f490b92162454621434f869e2282941cc612503223c60d527f921e3102637cc6f18a5470e1bb91c2a4fb0ddc183527b989a226c5d7527998c630a43458c42a4c7498c6105277987a1a2c611527598ba30943458c3ea4e71c64444527198a21314601526da4da31744878c3ea4db2434936526f988a306c2f38c2aa4db2494622526b98ba24445f85269982a223c62c52678a7a2bb2932cc270d163102931c68b18754986493892517d5497e44988951821497692e925f16ca17cc607525f8bce17b45b5525d983e302c2ff8b66a4b72a64576491f923e316c62f892b188549661ee806ca4af1a940be8702a4ab1444929c5530961347668e88110e2a2932928cc8b0631493e4458d82a49b360c925c893147949262ae918a9dcb01b429c8ee49f370b8446487d50fe23a543ecd0d11f351f5e3ec887d0fad491e0938eaf009d491617783b6a20f23142db9106998316e46604ff583c20dbc18749f3929e3fd44f952438d561a9c90bc011242d018e1708062a48321dc438829d04ee1e9416a523f80da47748f045f18d0617c42e4523d91120b8c172803e9cc722fc731523b910a0c2a90dc70d0406486a91cc70d0eba1d9c3c98212a46f16d407785e28f0b1c343c981d5136907be3c283570582))) (q (ReplayFast.packedGroup 6 0x4ce446f88e51a0a24241dc81af023e4d7c5ee8c41184e2f1c5f98b7307ea28aa9afd2a5111b2234608535d87ea2f929adc6a50f754d66462814704ce160c32753578fa60aa43ed535597ae32445e05353939e23143518a990c914d469a78811178a3b3c5ed534f97b23b3c5e1534d8022492a769c8c5139e12dc54c806900d619444dc8e551da600542ef8ecb0d8e1f5c041826c9df720e477d534ba68601ea9a4c07f107d097641c825d1b3d4d1e0a08078a4530bac91452b99cc61c545518e790d7223dc0bb8d9f054a03fa7fec715154623144e784b7153201ac3ed89b904ce449a3ddc64f0e0605ec0a343699ffa0814195833306d24ae23d8c83d040e1d9a052d08d139e1eec05287b109691eee462888306a22a6476040a58f76141c28a88c5211a273c68c835110ca252c0525299979a10045d940a5939e231425b8a9900d201ac32486511372071c76980a501064a627a3cf4707294d162ef809d1db54d0e38e82671b3d4d0638e82610fb54cfe0c08141066606fc03c438986660cac1c4803aa67b2fdc5f38d1717d54cee2ef888901e21c7401d41858c92061432847bb9fbe1eec40f871523154ce64628a99163e1f5c32882a51caa0cca99bcc2918aa0154603533587ea2f2282fc88706660cac1b0905ea6670cb4195803b0416375a947c407177106160c2928ea64b13242e44ffd801e3ff403b833298e731045b985ff182d31ae6358c73172d4c8e5ef840717914c7e5eb83fb17d94bc65ef83fb17e94bb6166887688cf003c0a3438587ea2fb219ec46725d20e1419e855925da1c943988d72a5db273c19e44b38f421eb4259438588ce4ba41c252eb8ca6056c33f52e9891e122c2db88c90fb6403464183ab0ca6062c97652c584c61f6a93fc2ef05da3b6a754c6b7106e3aa2933c6b324cd3ab617092e8870b0cf423389cf13a21c943c887a3070a3ab2811c8c9201a098c808cd9f0fb614f441f4ead939e232475685b90c764034576918b00fa20fa756c8c9201a4cc4756853d20453ab6464900d20213a2e0c38dd68737213c1ed8f76870b0cf44e789d10f461eac28c87310e4a40ac23388c90ab210ac20c82db131e0e14336806d04c60e6c3ed863b1c5d0e16215841905b63ab47458429264a0e1493f863b15da4b12745c84f22da3a2a93fc42d083210a421588c907e619fc48f813d02c2194c874853d001e4bc47c5439b874e0e6c145498f8d664c7a233c33d0ab24bac3928731118a40344c78d7308cd263e4628019069e2cd40c5801288cf119c46292eb0e4a4034398833d0ab24c8c31d89d123161f6c3c887a3107e4a9c93f826100da19b44c75323867a119c46292eb0e4a4034991866b266610f49908e00a667391470053318c6a462c2c1883ea65f2bbc5e95323918a1cc4392855913a21e8c4c7843d26424c024c7d3232601242e484890b131e4c62991c2df12ae4c244ad932288cf4bac3928731067a1564756834f1ae6119a996cdbf23894ca69908433213f24fc6ad4f85a13e360a756c63511fa462a233c8c525d61cc4392833d0ab20d3c756866d0cd601b44e8902b0a26119c2dc863b0fb609848394467918a40347008e45264210cc7c291dd08ce471e183830f05ca031a756c33d069e3ab2543ca87001d0d3e2db834e9d5b23149758725201a1cc419e855913a240ac28c87ab0f464c948e385b90c76462c41b93291d5a108c995c011264d4ca6218927b264d471e462900d0ab2471c756842325ee19fc0ad86530a7a003c9278f8a9d5b0fcc1c284331d5a05f409292f525e24bfa8e3c4311112471c17482eb264f41c47c55325918a4c94443863b2612462c3ed867f00da23e413d8390a64b222476282e520e54c8e879867ea643222476282e500f10d3e46280170a7e0d3a98fc9d12056141c933531d9292263a98cd319263630fc48d8beaa637246448e8bf0a633311462e893117ed4c5e79e8b64a62b306c989c89d17614c4648b891317e14c3e336806c969f0b8c1728eda883b10745a7530d97f230546058c1b1826131453d530b861a0c1c1b080c6a61305940b3830ca4ff020493f530786be4b02982d1dd1fe94c0e15788fea6034bf497fd287182d4bf6448888f173d4bee4478bd088cf119c234870892af0b7c4ab52f9839201ea2f5c6050bd62d9a97bc8c11272263a97ad2f3111e310462c893117e54bce60a8c0f12622f92978c88f182a303c5c18b6517ca47ee1ac91fa9f0b250c7c24923a5e2248c62c892717e54bc65fa8c5f125a316a977c36125814bb62c18012a5d7231419e92eb0c6a4b540c58559139e43d400c8b3500254bae46292eb06794936008924ca5d72a644e780170b6e0d3a972d1dd06114b7696e8c43123a2fd296ec911121e2faa96cc9531ff149fe041843ca38f0ba4175807ca11b49fc96e434f869e194a4bcc9491e890d3e0ad8183028d0cf6462834f25b21c944bc833ca02320fc9768d9e92f33e741ed83dd073a471c036433d918a4b64392900d069e0cf4808818b25a625e43d384ab20e525e6808818b069e231496c8725201a4bac19e92cd25ca160c00989792119404646292d90e4a4034398834f067a441c660901125c62b3c03e85391ae6223c7c552eba5b21c941a792eb11fa4b946cf864125db0e9c71752eb869e231419e910719824112974d0d1061915ae2b58a3ca5b3) (q (ReplayFast.packedGroup 6 0x302a63ccc5b0cc630fa4c7c06b00d2255c92b893f06e6356c480830b1542046484b847a92af0c341838379018d1eee44386511372392a123c8c1127a422a052c769014a1c9439882472056341445d866b13a2141c3c887ab0f461eec485898f182e4a1c62c8c6118a620445c88bdd0cd622ec2ac800912b6255c5e381f522a632424c7d3010cd619c442788bb0ab200241f4895b131e16c45a792bd060e0dc4063809d0bc21ac435a863526ae003a4c7c95718d24bec4478c1b182630545c18d5d17711eee05282471a0a27443d187ab0f2213bc3358671109e1cc4392849d0ed24bdc4c78c6925ea31e458c8b4d17ba314c62c8b911882305c5f98c2725f22f1c94383e90f754be616081f5067e0fd44d289e313ca278469e8cc3130e27f41158ac91fce00c42cb874718f725ec40a875698f34bdc338884f0caa31ec97d836925fa0fa43dd8c7901624be21b4d14106d14be653b8a751a6a32742e08c13170626945dc4c7998f20c3296bc9771e314af65a792caa55f221c5a7528190223842935c9a52672278a4d2c1f51349496e9338e430b02139a795c2e5151931e617182e520e11eee46082df1c8a16e49854369911e2e0a123c0a51a0a22ec4728f2b0e4a0cf492d878d0f26091c5c88c5906d20f8c97f4369917623941dc88df12122fcc1608bdd259a31e43ed8bc704a63e82123d25b014a1e4c3c682471a0a22ec46f88e51e561c9419e876906d2256c1f192fc86d322ec47283b911be24244a78aa3259a12c496b8c7906d21f4c0348553002a1a9440787bb0bca4a04935888f255e2282935ca751502346c4bb8d6f16fa2f6c5e68bb308023cba92dc0a5048e341445d88e51e561c9492d87a5142949967e08c7111d522464488bb0a4b722ec46f88e51e561c943de92cd1d8149065cc8fc117354856796915ca13701dc6eb8330a06b16e41c4429985322f821e1c5b1078540c65ef8bd50cc62f427f2cbd907f62fba7c9c1891f253f6e2008bcc9fab49946304f9383023b92710c6a51c423b927b2d2411b3d3b4e99e8e1117be4cbc5ea4e2182f61c1a22ac8c50a7a11526aec3471fc90d26133834898f32a8c46292cd25ae0da43ed82e91aba4cfc0c4864e98e33d945f84c6b85be0d7c1834a15918a4b3425892d70fa61f6c9ab8069002a4d64040883e93af05647254641918a14f435086488693367c6a692f9107d091e12380a51182341447283b911be24245658d1925ee1c9419e849d0ed2325c4eb86810d721acc47b92bd11124d0c8c58d9f257215344e2900b00f60bac1a48c710c8231446018c59184a01546358d7c8c8331c43208c051882314c6138593098a3f54681464198e231ac32049d7848e325c05288c11a0a23941dc88df12122b2c68c92f70e4a0cf424e87691aa6398c324812902b2153472a806d2016097413d846722de203c44492290692139c3c089d718e22f746028c4118a6309c62c8bf3178e164c26283f509f228544f5926a93af31c463588a114fa330c3208c5118060a6c6124641914219044488ba08c8329f43698891173a2e947108ba886931eac81842479182341446f89091a32239412383488727308c6b68b6e8713221c1998077242a00f21a4c3b9014a4bdc46087310e4a0cf40c883690f221eac257900b0692462c3208906869316e44438ed31a9a00448928845057a3e3c00d838924b5091e0528d05159616c463485b9110e230447283b911be242468c92f70e621c9419e849d0ed201fc35c80791bca398c9ae84b10f7a4b3465a87db0c9e094c0df8129267e091c5ee8c051882314c6138c5917e62f1c2c984c507ea13e41c98d271425091e63c8a7714fa29d454089eb0da6110c4bb935f06920dd4123888f00822fe44eb8c1486930d247ed8bd3184a2f9c5b390351f253f6e7ed8c0316e22f149388ce49fb73f6c4478bf91826426c5b2535f97aa2fac5df83f507254d764728f2b895e402c980427390b609cc42a45f996ca2e0c7958be48bd717ac6138c170bda2dca2f5c5eb181617e45b2535b98e230146208c53184e31642c984c5044f089c3a55353801e04ec12e806c9fb72edc5df8bbb0b263f6a99cccc321a926a64d48a60a5c32edc02a8bc29fb72edc7ed8bc2a4b73c1c8545215910e082c19949219242360a774cc131816303c6818bf89da7221c774929c967f3c3459f4d05a51a290462f451997ba2e446298c5917e640545e34369a59a4b5c9ab8010814b029484688bb139e0da42dc88df11ca12dc25a925b153201a428a8ed326b614644ad83e325c127b694a8b988a333b4c03f908d11760da44418a990fb6267c2dc8079037e094c4e784b7096a146447283b9242a16c444380a5067a1ae495c8d050c9e1edc65a8de502524cfc123833506ea319c5ee8c2717e62dcc5e383f5072632fc4f089ec9ffb4d745dc495d92ba2e2a769c369096e01ac0348a990b72220c84689cf11761f4c3ed9359224d28ae07f8b2d16350da684688bb139e0da454c89b886d328ac9a9908d139e22ec052833d096e12d454c8ffd00d2145428c86490ca206143db8e4b1caa1a04350869f11be0f941b486f7023e4d7c6308c27182e2f1c5f9905316e528ae84680a5067a3ff43da85150a32141c5154b1f813a00ea515c9cf117612dc54c80690c9219440c28e4b028e39543408ed3002a1adc3598b1f1072) (ReplayFast.packedGroup 6 0x273e9bf8633044e15649b689cf1d9243d425c879b2661273e9b682270c6a273c247918726214db69bf8633044e18d431b87250f1e4db476587d2a6db18cc3c7872526fe089c31a863726d94dfe31982270ab24c2e3d087ad09712ede5e78b8118022edc4d28be2a54b24ac5f8507385be4c2a319c633091e006411386350c6e1a042ac8655067a320c6519289230e203c988937700261ae40bf9073224e019c13d82770cfe422c63e888da54a223460b4c7d98d21da425583911216256c2398335250623ac5488a951b6a37c44508c7d0dba31642c98c04a1173b04470507384c6213c682425f85da097c1db4633844e0cf4052908b0c660bbc83946338c6e18cc31189cea6fb24fc23c909712014dde35886b500254c4635086a500254be65df866317714ae617083cd06e60ebc14e8474a547231422a522da5ba318c622892917ed482e5ff8c110c062db28c3c8c526ad089e4628226a2370574775507797f2181c6074227844e123c245845495a32ee45688b64870b0e145eb505598b2246c5f94fdfa622482a712ce2518c22fcc48e8c409c4b389448b891517d53896622892f17ed1eee26285e91bf51b3e86883ae8a2b18045fe44b3948e1b8222ac5b7137211549ab8012874b3894475434992762c9a113d077044e0294464833d0d9e145466086490c9a476c9bb8ccf02860e9414283492546241a1a4c54d096614f40528fdf0e3a1eec1a44fdf8a9a12cc29e807b2236367c392856a8a2b1b3c83b8227014a232419e908b0a2a0f741ed88df00da24cc45189470a9a43c4727cedb1d85145619e80a52116461c36785151c9e4df482a4e4f867a0294845922d26fe48b419e80a5211641dc11388c90af6393c7ef879b07422222916c33d014a422c83b82270e4a1e3c22a83a11c5d461e83b87a10f5a12d2367c0a51192145419e8e5f11ca1b3c6609054a23720fc973878f1fbd1b3e88d833d014a232472f9077044e14548c3824725721acc9be8a9b149a2b9c00d8a73245a12743b487250f521e9c71787bf14722a1486585930bde13140fa84f90d9e284a8c3c33d014a232472f918725f24dfe878856aa6f71f6c1d68888a5f3232432283b105de15aa8c3d11b067a02944648e5f20ee089c28a87250f1e11546ee864507620ecc177826900f24be288dc0a51192239483b87a1230d41de88d833d014a4dec84582270a2a41da845c8c915da19146f75077a116393c87890769c9f221446486451c9d397e1768e5ea2370294464851511ca222a1d0c2ef074201ec88d508ba11615349bf508b9192422c328537fa362222a6f7c2ed1bdd4df635c82ef028a2cc4969537b8a2a4ddc44552ed905e2504976537982860eda9bbc227014a23248ed83db11c94ae6551833d257220c42838e4309c94be659588971b054b862bf85830ecd3efe17687bb8e323efc1068010844f029428a85b9044e2a64576922d14e5089e3dd92f90b7216c44438883014a0cf424e87690f421ea43d392cd15da462c9b78acf007a2a1401d91d715ce006c51c880f048e17a419984c5153642a42c981f5044d496e62b8b95181230ac5e58bf7088a2dda8c3c515234944268c38bc4a00b2fbc2008bc298f331e460a498fa5c22eea3ddc5b920e6029419e8aed110e23243238dee8c471c944444515814a0cf428a89cf0f76274228ac0a51192451c92d8515096a188c3c78d048c47029446482e1067a263c92d8515096a1c9472090f1096201a43989005228e442431187a112ae392c9bb5109a4b6145425a8731014a0cf44c790f105c24424454861f1541046e186811b060d496e052833d131e496c464914721e22bb42b5537582861a94772525b814a0cf44c790f105c21c9439891090f421e3c3d38d7300d2255c9ba936f1d6223248a38e4b24b64dde6ae90f111922bb43ed8acf150a293400d8a9f15362b9c1d286631dca1a048285375a1e2091c9b75373977222545e4537198c6225460d5109814a23248a38d049f7f3efc008500585c20f348029108a6df2324576807d26c14db63509361a3164d5c41f53598c9e422e1d287da8f771cc417088c9095e43443dd498f85c223242a68a9921a21cc43ddc3af1bb63ab4131867a814b029450a93611176273c46f88e512921eec65a84b68f774d8445d8a15139e029447283eb201615343dd83e911be22944c784b50f664d644448185211648ea9acc88326b13e4e7c980f69d93020c764536b91021eea9b4c81122514d9e9978c62a6cb08441955363963e43629b0ca1522bd4d663cd87ad118a4d5c6ee87d3224e1f6c2dc92e701024d629afcbe118ae31745ca8bf71e0e2f2a19ccbdf18aa316c5c98baf17924c8c0fa881119220ce46e0535d912e2eac5d48b7916b62e5c0fa8811068a101c6e08c90a67f4bc453d533d96f236dc5cb533996f22e6c4d28b969bbb23149ab84551bb94cbe5f08c5718ba2e545fb90151795285605287a70f1e1e84392898f13a22852959c61f20d9263e959898ea5f31e3c3cd84b4a5672304052893311be23842ac89cf109e0a143928d72a5471f2c444515385be0d8c9608889211706f458847cf91262f5a16dc8c10c6a241c41c87cf05b60a2a4c7c98f22bd3c8e44c8bd0931f0cf405287a10f4e230439289d1259a1cc46b980690f7622243d485b9131e3802725d261254535767918bfb2566)))) (q (q (ReplayFast.packedGroup 6 0x222c39d938918a631645ee881125ae1eac0ea81df180a2a34893884f0b7214e47ce88df18de01b44ad8bf302b238446a98a910d021a7c3498c2721f6015296bcb9125ae4e3c97f52d797ba31643fa8bf3261e38441fd9363152e4b5c5d6539183c24bf29c4c25f1a0a1fd4387873b10ca4bec9c492fd271f0f8c9c6c1e3109e3e729c4c7f5261e4bf49b1c2850fea1c3c0ed900b0a72449a9adc1e32657213c472530f91ca3ddc335895aa6032f6c6488bc4a5f734143fa81d890cb341412f87ff03b22194387873b03c6076c42791271f3a14e480548659a0a097c3ff870f0e76219446f8f77050a213a6d2c7ff0cd63692975c70f0a7e41dc88392838ca6056c7f6526981a23192927c1e10e1e3fac39d523f85be1cec18587110e264d8a91cc72f0fee43328ebc72f0fee3fb48ee9167818a0c3a808c0b92196082c80851618bc6142e28585dca213475c70c8a4ca15342a470c8aaaa1f717a460b50f58b621c3c39d888915fa06ec1758ca31519432e0df80b884bf1cb412f508ba3b63b9444387c90769401647788eb221220448025071980e2fe43318bfc9edf1adc7b7453b875214ec32941d9814a0764387873b0c8a0e6c432888b0742213c7ce83dd00da14e4878936e87431c3c142902307423e72432c70f0f4a219457e8d9e87370e6c46f4e5787b6213a660c427084a0042655c2ef21f519168a381e3109d07660528e570e1e07646608644911716dc83b464599564a249b085390c8a14fc54682ef20e2222c86883b0a0e340340c58f5683b31c3c1768aed04d63f5429c853d1b3e0764036883f027a40346f74cab995616dc2dc8a8c995741dc6558a8c99831c3c052888b05c21cec0ed8e2f0b6e16e48384cab85de05143828cc10ca6408c80685390a7a01b4655800ea0ef14fc24d918b0b024d827eacaed04d6072429e8d9f055a20fa7c5c4d5093514d62db864d0c9204f429a806c8e0b051466090170762194c48581670a9e19fa269c4d300f9146e383851b0e090e6657e839903c93a1e1b8923e9caf1c3c50a8515014a395c7ab888b05c21cec0ed8e869957061c6554f57801e3e2a72bc70f014a222c39d81db05c2395c743ce2f0b6e16e403c4e578e1e285428a924e995705940574c7d85ce432a50ac82504d2367a4d4d00d1d0d242e334930e8c6727dc2f1401d8026375c00e45158a7a208c8c5447f80d6395a1e1d0770bfa14521ccc28507650cf638887130075089e1b98b10814b097c05282270ab2273a052c25f0c660cf473180a484ef16dc00981430ca5029644682271a0a19ac12f8399014a122433888bb0b6e18cc24586531caa005c0a383c318d205ec03f8019109e156432a833d0ed21e3448593011c8e0024805895b2472203c651827708e631f419a8fd511424a0c97d8a751a36223c6488bb88733089c682884f1176156423f82271a0a213c45d825f0e4a1e449c8425f8c660cf44d488bb04be32ac1cc425f84be22321ccc25f1532089c2ac84b70b6e18cc4d488bb0ca619c400b90f50732051c040936104be2a641138559096e26a445d884f21ea328c13d908a8733097c54c82270ab226a445d8399109d26a612f915e88ff2a641ccd0f52589097e319833d0732097c45d8cab08fd097e1cc825f142a122c2db8633044e156419e847f1182091c975447f918a089c2ac863304be28542db848b07324c2c00b87250ca6056c9c4439984be28542558489091616dc23f87250c66089c32a833d093a1da468288bb0cd6194c0948f5722ce4bdc63493871206241c484880f24d2328c12993011c8a0e645708b4d18a6305c6028c27178e31049ad84c50b2641448b0868919910e6697d888f1826302c5fc8ffd053626a41cc4f5784be285400b82271a0a19c424585b70c6622ec329814701021c949b082271a0a097c50a8731109e22ec5ab8ca304f6238216dced50531097e39887250c66089c2ac833d11924e5412f87a71ae6091c48192cd0b6e24cc975425fa72a4e3c46487310e4a089c19e825f109e4bdc1ed8f570f560b6c96250c99192221c31e90169eaf097c1139393109d144e607859317f1097e9ca88c90e4a18cc1138559067a4e34283851309563aa412f867f027a059c7b083b1120e221c7ab425f91924324336806d258a18fc12f901705de4caa9c6c8c90e4a18cc1138559259a4e34258539591921cc43928633044e15649ca87a71ae64b349c6c5b70ca6056c9c65397a1a20b844ab5395919218cc1138559067a4e54036813d02ce3d841d8888705da0bbc329853f0a7a09a4995c07926554e569c78725044e0cf49c984ab07414e4e464872527234b34962538f844e156446487a3259a18cc25885b70ca6056c392938da58a01b29c5cb8303ea2ee29c4c14701024d82367cead05c209e436753879042320a1d0c8c9258a098c31f853d04be405c1d083b2a6ff00fc01d85e0939f1e3c3cd84b88c6f22745d246338c66089c31a86370ab24dfc4e786b30d624e1c3d3879b21ea4d829c3c9cf0d621acc319937f044e18d431b855909721c943c79360a62f303c98b8bf8a50b4a1460a53859886164c6035383a36a0eca8c3cbcf17aa2f448288bd8939f273c35c86b7044e18d42ac938321ea461c25b5383844e156431989cf0d721adc31a87250e6235cc8c3d18700254e065138b9f11322e9a9b6c94912dd) (q (ReplayFast.packedGroup 6 0xc32a06c61b1b15502e2188d4d1bae33fa803c2df118a404467f9007030e403421c5409927e240c47f88372119501e607892518294efe00793bea80b30545c18bb9202a2f92a01c68b0c954ff69fe8060a747339406b8345274628d2788c61f1e2117de2f485f716c950060d4861f024a43a40c38476a7ff06dc01e46cd898a1b329fec7a122bd4f262d893c90bb94fee1b18ec505be454c44490d90e362c7a947d28f17a14fe630885b100064f262ed89f70a351ed65ef8c0717262fd41cd8bc882ab2f945fc8bb907362e0a030c1d9118201844848d05279a459433581551ebe1ed28b2d3cd22ca3164620893127c62fca952c83727ed45969e692a527c64592952c92d125e30fa8b2d2a517d543d6404866f11bd146e32491650ca50186446825f0a362f740308c5918a60764460870f1a0a1fd497b8a8b0e762fcc6378bad07764f243de8b9115fa3c1c6518d9f0fb62f1c41c853921ea3d5c27684312452240c44489370b724eb454691bf036e039c19953c98e1e1fd439d93c903aa213c1308a8d224e16e429c93eaa683213c31d87fd26814fde21084231ead4fd642788d703c61cea9f9cbdb16fa355c5e653f197ca4fbe44e8b9aa60f23946a8872f260d4fb66288bf1178a26945c7530782ae0c32961c1e1260d1ede04092c28a373414030851b0f6e1fd438781d91182097c39d8c6f25f94fae7ce8d5327230a140ac806c8a373414446825f0fea1c3c9c8873a82ab19ac28d90a1106e20e40aa8ee527d31f0456550a18cd624dc85084369f1745847c580ef1bad3e2e7c5803b22c14f9e5dc93e5913a2e5a9f1c9391e154f868a485390fa54f7e441884f0c762c029eec2bd07ea41d283ec84f11b607746354943928641f29edcfed0f8219b49ed53478ca64d049a34a8b918220dc54553db826e3b928b4c8c10b0245a28dfc627237d4d4e883847f234d4a0e13c8ca2a34f14fc883928304c1462e4428727060d3aa638791a71b3d39069a1935300f516be38788c1010614f49e887dd231609b40e287f7003216bc7548e4109d14f660ed8078a7a314f458051e9a3d2241a9e4c1df1ea94c3e2648cc8a5db05f40c38124a5cb19343818e55034a25c2821c00f0022410c51e524986de4b92890c5392491423621084231b053fe6034855d0c9d3d969e48c52873713149354061a11a07640308d0511821ffc1cd4e5d918210b403c85158b724c3a1cdc9350735119e387851480c342343d181d900c21adc35c86a31a0a24d4460870f10421fb48908e5d0faa4d0c7b28ff925da09b20aac17b02aa119a030c1d911820184846825f03b223049e853d782fa10ca9ead38b06322ee29e9cc1327162b429e8c8210fda4f3e387900d0faa469e4cf873aa11b469c0ec908d279e4f3434b898ca79f469c0ec908d126a23049e7898d11fb23f48ccc2a7233218d41a853cf83b24f3649a88211c4d4f2e74a8514a79326945e353bf8022004c51e4e8b8d663a2c9df53c197da30ec6108bc127822db2745c8c10b624eec8b08f6f00c220bc74553c7988e015461053c597b22f4c02a8bce920b304c605829b17f120b60408083105a10cc48253bf918216c435993bb1ede018441793bf00394f0e2178900a77f1acc460818703064efc32953c1833604229dfd1610c654ed62158dd900f5469e9da91a69cbb397435b85a6a24301a4035912088ab1c6c29f84549cb3220c0a28e5919554ef66cf8885076d4ed60ec93b521194eee46086b311fd4ee686693b7861a03141c35121918244840364b098b6e2c229dac93521e54ece2168ef30026003c56751218a7244829d8cd87070d4ebe46088fb2346194a658ca9113c23202305cc990ce222ec65888e28c0b182c3028c0ea75b15c42d585770fa54eae1318caa8807100c77851cd8b62473274ec13d1d3a1f628e3c1dd238d4ade95b88e4a7530b841ec9147256f4adc0628c98a1e722ec8799082a39b16dc2dc91cca503316c5fa928117bd39260ae815f06112d3e7248b4ea74f1fc49cc53a583ce06f40dc939490d3238c43488e49a8f0bb41da485f854e0ec2298c53110be157a327c6491a8e193a42fc85f0b094e8e6b2831ea743004c804539fa36a105423c41d983b2223231cc8bb109e18d431c83db04c64b1444283b4a2870ba48a1539da36a43ea902c20500ed41562d1905484c3231400c871b240907460e8826105154e6e38d853f1601422e09e88c51216422c0af8706a73314e45764f6982ca01b2382c2ef0e0a3da40075395918a1f6429c87daa727231438d853f0a2a285413b538f827a194a3ecc2e10fb201b29c6c8c5110618ec9625363918a4d8a9c4c5b1118a0514177870515520edc35a8269001d376638e82ed1bb14d8e5768e5f0a7246d2987c2ef0e09206e40d84cb0e894bfe21384251ead3e2e38d853f1f154bee17090d121f50236045808d08b94b5e0078f8ea4b315943a2521fa1f63a4492c5149a016239287dc8c507620ebc09e90faa0ab1fc4052905496131c6c58450fb84c601b282ac7f10a7219a42af450b81e2142c9094fdf918a213c8ed4f898a72157a712c279229136960aa81aa83b323140ec489181e2135401f4865a43e2d943068bf883b321946308d0504be1c3c3fa81d90e762244637d36327192196682886512123e247128da51fbe4152432cd0504be219497d870f0fea) (ReplayFast.packedGroup 6 0x2ee45b28b49287f36fc66a543d8b6218442ee8f41118224f47264f1792aa187c78b543b86c622b266ac34119a950e6169824f04a206dc10d82ad055621e437e847aa2f30cdc19d8b60a1cf194c23f854f22f2439c33f540397ca3ff4a018bb88c6723042d88615003a060c0c386330ca550de6cc8c10a72350cc184830b24ae4e42a1ac2df0b7216dc81c93ff154150ce04f8157018d50b61c088b0a84b267c3ed540386822d2210bcc1918362e0c6058b6528062f920d2c899178101860d28061042e50b4a1288bb12663d7aa12c061285a085c0d289331eee097ca12542da85a4e02a18c933194222ec46f87c11dc94d1e9a388830fb550be61e893117dd49ee5cd893117493e564818431055e20dc7ca922524f550b610b81a500c210de49990f2842f01840d288bb042e10dca15c9470cd63d7a21bc1a51176018410b87a704be507c2d893c911463ddc21b9425909e0a147aa541f91764c743d093190f521e9c3b49425250a507c98a8811284e2f4c5be8bcf17aa2f34262859305822b365668a6910b5509e6ae941b284e50a65d0889d1815509e70784c50d1629ec1fd8beaa837506c5fc54258f42508e12f87f51115508645d8f7721ea402aa0fcc13283b22745d4541b913a2e7210bc2172701505e5138ba6a38f306c607891d17c92dfe44d8899173d085e0d280610ed22dfc10b87b3238e5034a084217842e50425bfcb7f2823304c7fcc899188d388645d89470cd634ac46f900b0aa2155c7108ff8a81b503487990e31212251c6ae941117fe313c9318e0f18415046a0b8811120a2f4c5e790dd17a9241640889051add50369ec9404a38f01841bb87b3034a22ec80893c90cde19c442786192016471a9b6c94721e52dfe9b68217281a01840d28b7f0f6643cc48489471aba50445ff8c4f263e30ec3668c20a823069403090f3128e1ecc3b4941728222f4c5e88bcf17aa50663458d84a82f226460d5411a1e6251c4848b7f1022504470889059522369c44c8904a82722ec7c49148a82320445f18be717d6437686e829aa6db01840d293d926da3122a06c0610f66069445d93c9114643ca9b6c061034a4f6444c8c14a65f0a1c8bb932f060d4da64a3940c96ff0b7c1b188bb26da25244d5855d219a0a1c427421780c206949ec821721e6438c48488a5128e50148038b7f17c22f5c5be8bb326d22f325bfd4090ed22dfca088b8311322e2aa08d15b1132306c9b48bb8a81330ec6228b89177e4da45f5515b989e498c5e081f518e30cfc6d84b7f97ee2f9c5da8b7f18e23b5434581f522b5401e87190f327b222ec16f93fb110616e42db900715c61fec64c88d9219a0c240db80c52071501660a93fd913231229ecc8bb128a0bd44278804834b06949aecc5526932254609532f8142031a889c3f322254ca65f28927280949ee93d800f21312be657c9056a4c3375c0079290a47f48fc5d541a5834a380291fcb99176224349ae521392aa187c0d4837f22fe020487450118b62193432489f7259d402688385b10c9222244fb871d0bc6484c01d4f8f98b6204463141479892204462740ab8ca62c04055814701024d22391c55d10191b0e38986c28b5f1c9c391923e834b01849fe915f202216bc5ef8c5b0f522e4c3d38c071182097c3b494090e1e2fd4160940f179207d44d2833f13c6388c69e82250456072c021873b16ea1f7c7f68d0b034916bea089011118201848af87a90f4e097c38785af27f2091c49e88ff107220dc2758b091f1e10cc9ed93210e7616e49ec4f8f848e0fcc460843f2146250c9978011001e47fc7c78a67150a276626281f5274516be8af870f2822404446080610f4e16bc2d893c926a6222430c923d264228943c045afa8224044460806122be1e9c12f93fd282616bc41c883709d62c244ec890924c2249448184232011276680893fd22be5044030825f0f52276444a94148b5f230403088ff114a16ba80acb89177e40545f545af8e1e230403087a704be23fc48385af11464f3c27592391612221c17282e300f64ca2a0ad40517a12766460893f13b2240c47f8b090846108441b8011001e22545675413912a305295ac01125695046808806122be503e3d4836305be230412f870f2472391491f85b90b6e4bae0ed92b0a4e3033486c501180c2457c3d487a704be4ff43b482dd22c240444458c5b1852301c5c98c6317923fb440884c503ea4c8c3a593a321ba2dd40d2c1a51885458638788c50b624f2497593211112186491e8a250bc5404603093fd22be0b743d487a704be222c3fc8fed22c2242c88381a52022496c71e83732471404603087a704be222c7f681a505ba1ea4938890d20214cbe5da90a906e64a2e17189d2a4e32f6c6128b8f180649c45e28b7103ea101c9d141a586f2187c06281a5248d45868af93fd00c2097c445872f1fda1fdc16e87a90f4e1da4936901118ba30ac6048b95188a2f2c997859306e64774813830f018a2dda808c06105ba1e9c7c5c895251e4c32445c70f118a1cec44581e303b6449c29e8f8b253a386403d4f8b907e3aa258fcda70536302a16ec70f118a1ea412f836305be391491c85b90b6e1cec80881db056300ec67f4227963e2c4210bc7b90b62018430a85db09aa13645a79161251623149fd8ec51112146c7c58217163e1f2c3e88227086a0ac416e827f0502))) (q (q (ReplayFast.packedGroup 6 0x30945b8927508154c3e6058be516ca33545dc41d786f2236c427907d05be22c4183830903ae4b9608a90d8a52724240cd91c50dce164c9498b8b17fe1854697529380a6171c0f584bb0bb6229c30a8049176e0774126527ba88e2efa92acb6f16ba2db43b5930f0e8d224630a85dd1122176a8fccf951835469e4f682db1ade2a4454b89e112ee4a4c763889d26713b1e5f28b9f1d8e4f528adc61911613e5644c8c4e9d4f2fb45c5915b189128960158061128a4f649c0870f144928be4a288bb1eee1ffc51288df0e22213c1428281145e495443d45a7917619bc338884f02e62384140887b13aa169a738cba5173624745d847cb805624cc879802b126622ec7ca802b00c224cc65088bb12060abc8718433030650c43378671109e0d3c7498c9904f64d1c3e580df270132a693d8baa969f2ee46078c0b17ca2e7c5b28fb11b7e3a9a512c8bb21ea1ffc06f46339ce2302a015d15f005616c43198611144a231438793f9169e2222512c02b22be01843198611116216c42ee8a25064203c419e8ca8944b00ac2d886330c2217748af80611e82231438793f91112029c17881bb0e721cdc28187f912164b92319ca250c66439e1b98e00971f303c4878c1a8c67289401585b122be380431988a7171e256446093c9169e096a5c7ca250c66229c015915f00c216c4462935321cd18ce700802b00c222ac30a91a70c6628941b1802b0b62457c4628b8e8c67230447f89031b1a20e431951a78056457c03088ab0c2a519c7005161918223fc4818f6f105e18ca873c5b10bba231438787ed11121cdc05381bb26fd2896015915f00c222b48738953144a38046e585b1118a1ba45c7d353202227448b04b8197021dec3b98b8e9703300c3ba8b80a1cf2894700802b22be01844568dcb28ce2562751cbc9134a2e4a512ce010056457c03088b10c3216c4460870f0dd251049a98889144a48f43c0402b80c200ac7008ea3219f25546ac4eab9826302c60d8b6517724a3c5fc8b83271613149d14ea380c2457c700802b06e63e2c5618ea324da3aac62a8c19188630a462d8c6324f23e3c2f388eb1c1e2a44603869300ea03348738bc91a1a0b7c8678d5ea1cf306462185e71ada3f3c5ba4eab80c2457c0158e011d46225469cc373158649b47c58c13181e302c60d8c150d1620444758a910d262c7c5fc8eab26e6343416f807324ba172c0668d39219f43647fdc46503c231aa755cfcf1816497475546e9918a1ba27c5c1db219d2c7e4088773163d3a8e030802b1a2a3802561c93f11590b2678b870f0fda439c23387350c36169480c82c923f114463108ea28593254c55f82d30a2221ea015d15f00c200ac7c58bdf18aa30a45fa8e011586318c1648f8f083a384454889e122f23fec5e4517999aa26945ba8b930c3e34ba164cbf5185231544a882c92876414c603804917922dd416584451725439ea318ac08f6b187c3da4f8b805601847008f8b1ff70d8c16f943b1c0e50d445893910df23fea7c5d15f0056380456190e7083a22549b88f8b1826505488cc61b1a59439e03082c928cd0b2e0f08377219e094412682cb0435414e30f837911692b0e030893d28762b0a703c61f223136963838da51dc92b0e030893d1156186c12388c111fe0abc219870f27b61cd439b92cd28492b06462870f0fda1cd439b89d3a59a3ee23dac381116911268bc834116b50b264a88ac28057457c1648bdf18aa30646218c2917ea179c224922d18c649e49788fc10d9a2a4460389e10d26172426484cb00561ed45e4402b8592310c2248c551852318c5fa922d17be49e47e08a910d2601d40668c190bce4bc43668c071c02457c030836305be01cc6af8cff286a274c9c8802b21ce21f48c447b596a22c7457290531c0e2dd419a8fce889338041648c551852457c03088c108922b048d394610f69469e8af806106ee469aa2ec7df10a951460fa934993c634f41124ac19c96316c6218c191852179c5fa8bdf28a22f249a4804187ea066c06b834119aa27944f089a713fa04348e2845d00822e4c1598ac0a693514c5ba42c9a6920b246ae945d245a51a4a328bd117aa40c45e98be1179e2f6c3459050a8cb0184164945d1c0251a44ac943b112a5192a34ce010592457c0309467918a1c3c3f687350e6e4b340f181db224d51969168d5d181e302c60d8bf91ffa1b32a31c8c50e1e1fb439a8737259a077c0ea9126a8c30d8c38792eb85be230472291890b7216dc97589b4a8bb2254a2e4087955a24ec04351a783c21c3c8d3545d91820b248af80611c0251743878e450b7216dc567945f83b626d2a2ecc0f17ca24a45e888c100c22d241bc84490e1e50540f091a7a312404c4da88870ff2469aa2dd2cd28b34d5ca125445870222b2873d0e70c990b26a22806122be380444a82c928af188434242c9a45a306c6058c0f17a22f941fd8d45152a37c4345925d16922d9410b836305be50d40cd939123121b8443e82c8a8ab303c6058be518362e7c5b283fb16723c7c6a25445a88a22545e8545386f23f3aa22d15f288a3804a28c8c106c63f3ca1a86e89f2b3e5447f544f8f6e241aa22d15f08922254a22544d8e221cd2a25c17d036151260dd8736a88f33545b55445982a4ca45a4944387023f3a5a4cffd17722f945b2834116915106387935326412d266078c0b17ca) (ReplayFast.packedGroup 6 0x203c480842f0fea3aa25a7c3811c69226e0088ace877724cc5f283bb181e0bcc92e8b65169e066c8ed85f9113628046088df10dc219547af51db86d6437c31288aea1bf1ecc86f5199913a476a34bd1990d2d476e44b8c19144e28be4a287a1145e22aa8e9c9450f5e51128e1c7ad0c422ab25a7cffd169d46b61798e00a32f2f944948c0ea30700ac94f4e9d918a3a72382c8c90e0945ce47492a095f34b7457c516b8b6250d22d7c7250b5d022e35a92be803f022c00f5163925647ea306c78b0c19235646a8e84a1431e8c8b5508387c24282827c919209d3f0e48d8fc28a6b232429a4e15919214526c7c53f1c29288645f8d8e93eb22e4841480590624eec38a88bf1cf2266447f86bd22c50bd64a582f5047e20124f9c94f13e627d4510516f906222fc49e88ff0d461c5435689010316458e04b876701fe0a9c3ee900d0aa242e2769c31b01ba036c9284af59a062bd274ece9d00d91c160a2870495f323a476946d58c421b52366c33715f117be2f786cc921f231c9bd464b921e192a845c0672115451e4629360a2730cfc8c150518bf641427bdc4cb1ef5169e33585a68b5f1c342d7510991724ada7ecc8b927c125d6009924c803f007c7ec460d8c1a25d287ac26b235923767e7924691ab237446a4ef792a63bda850c06722e5413e2f3904ea04f1dec81350438026410a84ec6a527b540e69fa9420a06b0abca054c6f918a31ba817c4152571134e95384d29353231c4d44277919209da367c06b0d9d40460c592e2a01316dc81a478580321e12803c8c723b5163e3be858e954f17fc5534fdd8032458a7b7c011227108b6487822c9dcf195c7734ca78716329a77dc8c527a13bb62f480549ceb20e49da49438d5e250a733c8c72755397e45c93409c4322e49ef4e158e364a8a6f7c8c725891f6646487d89b7b23047b74d8d917e4e1a65ac8c1255532ae969910a869f0d3c8834a25917e3bea4f4c2e323850d4645c835093af1c347ee49858e2640ba4b8c5ef232d205645f8d8c8fa322e48b742db87160b6a224c43f08911f2e34f943c8c9f1a8c85045a9917643d2294c8c9195513ce45d931c896b231c72f4467918e37ba1f3c35d25590e8e354924286430b8c8f6428b917a451a121c94f07cd08f61d189d682f705ec84e41f789163bb202bc28900ad02ae6528981190e02ac4af41d78fea39d20e8c68d032a1b82055c81503ee1d1a053c3f31341016e3f684668057018401588bb0f96289487184b52632075c2d880a721e64fe476281d12792179430c88a7047a404432a884f11b6235c055824309e60a2c5e88bcd16be2f3c5eb8a370336129c2c982e500b50a2e01587cb21c6018451284b52632029c9fc81d70b6222ec76290f303a24f24453823d2022213c46d88d70156090c27986551cce18642f282db06420a2a279cc3d28122a6c0ee82e5060d0c8680886552792229c30c85e506422fbc6008c4722122dbc2538593110a066c02dc05b02e90c862d88061102235bc5488a95152e27846d38df112ee22645f6929316d90a2e6098c0f17ca2d94289881103361b9c4f48e10848700ac0308a25014e4fe4a02423da1e616c445d82df27f641f480441d18b6218542ee88b10a36431c2b88a990a5102ae2d888bb0e36441c29f8261140619c405540a7944a00ac03084b503ae22ec0538f0d2701029e2d884b521c622ec30a85dd0bb622c4455851b09aa15c429c832115323d6c8e98117070625c4121823d0c9a213c46d88d703a20a2c9bf87d1014e280a190c70f0fea35cc50180a7064206ec17844b5a1c622ec4a3866b1c4234ac46f8cb5193205640af88ab1dca1c1c30d853d0b51075e01588bb00c226147869411144a00ac87187cb2632399c4c284f300c222ec786938121e640e46de83791c2a075c16f9007220e4adc25a88d920160faca0985390c9e02042d64e15a1c64c642799039120a1dcca06490597fe38544824dbd944a00ac87187cb2632399c4c284f300c222ec7869381113e36f41c9503997a22f545e98bcf28322f5a279cd5d09e63142786c70f0fea1cd4a2d8736930b01844c2945700c200ac4c293f91cce1f2c8718a25113e4974a028dbd07262f645ea8bd3179a2d7c5d988110d1639bc8a74393a4ba4c6416d89ed254249dc5e18a910d260e4a6dec06100564fe487987cb11760d8c16f9435200e41f46a98649286614e4805830893db204492e8d6f1522278498789ed113230824f6c8111ade2a546f88a910d2627844f68b61268e2ed24f6c9e124f61a4c6d389e110221a2c7b98f0d0b920004265925519aa06924c2ce670f9600ac8718a25263201849c0870f0fea1cdc4f68985250a2bf46cf880f00e6469a4f6c70f11761fd439a84af275a438c98c89ed1b7a515444e8f789b7b1fd438788bb0e6a12bc06f87370956438ca2a94251f6a4ffca1888892072474c1b588a715fa149c6de8581203150c6174903ea84b51546b78a9128521a4c44e92749ccf1f2c01580611836399c7ca93f991761c3c3fa8c6f0e6d399e3e59314930b0e0473344f3987e2f6c6128bf118060fec36644c7930a13cc2638966a747220c2db89b4a6a70de458f8fcf17f13b8e4f08be5173e2ee47638b1f1dc62af45fc80cd1b914d1e66a80d71ee62faa74dc8d91d36402a99cd4331aa549d65d28b5b172e035c7b9440ba4ba)) (q (ReplayFast.packedGroup 6 0x7ac0668f7314621a4c6618a9100a61d1c57c8bd70ed24fe20bfc3630056230435b86b90b2e44920aacbd317a22f542f38bcd165e2ae40158681176602fc5ed893102aa2f84408840111e62a443498da71ee635b49e285c916be132c2648ea919922df43ba874682ab02fc5ed8bb3179a2f4c01586811e462f5c0aa9031126650820aacbd512622f442f391871bd2514c5af40bf97a24f648fd408791322f5a020c02b0d02460c05f808700823b2498c8caf02aa05fc5d08c2b17ce30941b191311abe0fec7e0881103d606246eb8a91226e369c61087470ed21dcc3ba943b1f162fec5c28959254e0e4a0bfc02b00823b2465780871d964c64340817f042e20748988d5f042a00540e181bf14a23af406281151b161f444ac481d97622e945cd8b7907f64904a139381152e01cc4bb91c516b5085e043804100563b24657817f26321a041b59143042e44c46af81eb019a06246eb92a7103a31145f583fb1f8244dc5488c3b0d263abc2f285ca903b033498c86810bce172c518869319862a44932889518c60e4c604877310390e4e45d81891d92375c2bd8af71d5241f40bc8650842f3b24657836b22861a045d88ba517360fec92085ef0bce2a4454a8b9d0d2637c475487b31ee617245ad80cd0976066c198832d0dca07ac44282eb0b0e44dc59194170956148c118873882ff4c645d58bf1187e31746af83fb1a8a033454886931ee505568c180bf010e010498c802b0d0205540bf8ba118562f9c6128bbb200a2a444f089a5170a09244e083931d5250320bfd183005602fc043804102fe055410b941f27f1085e10b9183017e021c02088991d4d085e8c1802b017e021c020817f02aa092410b4905913230ea124c37700563b24a0f81e11f16086c1248de505b20c1c14188852025085e8c1802b017e021c020817f02aa4c649fe8217281a1dcc4828c08842f3aa44f68f9482ff0b6c98c868117622e945cd8f7917562e5c2f785e71c162e745ad8ea9234d0556043804100561a044ac8e0102aa05fc1bc8621116a1e9c8af4041810e00ac10b8040995310bc8fa4217926643cc34086b70d7224cc10b8a211655324e0688034842f085c8798ca8842f085c8798ba0842f085c8798ba495ef0ddc73f4217a1e6085a57acb6d11fa2f0210bc5e716522bdc5cd8bab16562e5c146821716f223f45ad8d93169e2e746c28ba691fb35b46d18cd4808300ac35c86b71182021c3408041112a2ebc6c183630b2f10bc7d191f5253a011637493fa8083392c44a8c2918862d4458e8bf5175e360c62d8bc90bce0a3410b8b9300824cdc6038a31146a1a4c26285930ee61b4c6b28a471bf613fc3728cd5102601140ca8dc68083310c61485e718b61ecc696862122be01045ba42178eea0b044d2833f13c627944f08d3d1986261c4fe859715ea2b246e340878056021c10b839ba7b228bc9c042179d9232bc9168e01042e357c06688951852310c63192f1192601d210bd22d0d0205540bf8ea9112a318c5fa8bc91726358c6d689a482ff0b6c91688951852310c63185ef180d055692e88951852318c5fa8bc91c162dd2043c02b11821adc35c893b010e4f6459588fd1dc5021e01586b90d6e23047008155113205fc49d886b010e1e845f68c2117162f041cd8bfe82ff230401586b70d72055449d886b0d02470c92e889518522fd45c98bc916ea40dc4d2415582aa375c03b8cfe82ab10bc77140bf80561a048c18be5173e055476491c718363f0454880bf27b2305458f8bf9195e05fc608941f042e0d8c16f80732262357c7c5821503c2440210bc9e126a64c3a0bfcec9195e30545f28c1b07f6471c340913702fe07ac898417f97ca306c1fd8c150d02471c89b871f1f822a4458f8bf907263aa49c540bf97ca306c0158681238e3f045488c19017e256460a9437163e2fe43d3943b26a62d2205fd1c7181e00ac6cc8c110f421c3ca3387ed00b61cd439b90130d8e12bc25581db03c6085c0c4817f00f201b41bc8621017e04820aac155086e30627c6c2ad1201295e3b58d7f14ae36da0aac02b0d721adc44d88c10d0205544498c110e1e47b460a8c0b265246b43d481e11aba2fe42898ee90e7213143b98a31093a3e328f6c3630dd2503c9758fcf22d546b660a8b49265218846964155981624ec771886b085e2d248e18154a307041c94f4697918220bc49a869691672314a15451186fa22ca1f6d2cd228d041e8f6810725290eee4089250820f460c1dd86a30d0246b48718947117619ac46f88e305120bcc1f6815f02c6041c44e8be51816306c60a83fb102223d45488a9713c2369c4bb8fc3170614445fc92518ee60a6a288c51121be4c3a083c947020d493630d85a5157e013487242c98f420b22923c7f503ae267c6cf52438f523c32231c87908c621ca1ddc3bb23db227460943bba3da0eea8fdc89517bd47b617991dba1c638028ccd03b23fd42be44d903b884240ea7afc37f0c4242ba44dc00f0026226a771c93b105e24021ddd2952332460c44e83ba9d53188402587b31df21b1c0c4817f15052b363fa93ce944f003c009801115090eee34082f317ca305497983bb18360fec932945515222a5c58f897717f23b8c78c862106da386c5c143bb912e306445d8c0b17ca1a0449983bb144e3db42898bf9098a1dcc5a78b8302aa0b04782825f159a) (ReplayFast.packedGroup 6 0x4212201c2e706550f163459144840333ac42d40d18d260a449c0889f0082101442083c507922e945d885e70d163dcc68185c9019a2e7425d87a701a21dd45bc8e7524ea0b9c1b590df1a864734201832d12b208141008711084e32ac53940d18d262e943458d03173a2ac459488411b4e2ad45bc80d116b601cc99e40d19b4e179c349868b0b9213242658f7301a21a7401a8746956b1a4c5d2868b1a062e743d385e70b9212ec7b980cd1b4e39d455a92749ceb0e04025862115063ffc2938d9b095e02042d54e6b981201cc5e54cab9956051433880cb015d2c7e264874490a71314766485183e6321a38fc7a100e91016148938107922eac5178895175d0f2644e8290878b4e0444f8f2b00810d2e35c842d12050a469c0889f0082304c5cf8851052227f45358a91069620444298c1a86972f94607885112620d2c5c187750582355c42d8513078a01cc5dc83c918361a2c8a743c99d523b2a1e2cc0f17ca24c45c182c110b616446ab8b9f0e3e17e41e283c707923e321a5cc0f080a2bbc1a58c1890a73aa47354291913e01049c08c1310a20a4440884059e56306a201c8c91e450a4644f8041270221445f28f2b1c020a446098c1b0eea2e0c58f8bf91d4e227c0208c0f1826306c3ba8b8306962a5c4bb8a951be22c7c5fc868b173e2c0c56284031b0a2d92201c931069a066c372885308be11741e283c7080a100a1a5c68b126239d2148d381113e010460988511e56306c58f8bf9181e1a2c6d3869313c22f945cf8b37158a0a445c18fe1069601cc5b2925d0e8e1d1434e85cb03e649a21a5cb8306962ee49c58d7485234e0444f8041182621447958c1b163e2fe4607868b1b4e1a4c6c28b6524ba1d1c2e58d6d03d603341484ab5956a350a7c6cb37158a29927bbca6d10a93cae7548e009e471efc1b591cc9d971f7c3878b3115162c8c6e3889a9d5324cc7bb85a98b5246c2428cc15145e3802148cd43177105c61488851190e05c43724ea79b0a497273fc2bf0fca342a6a1c2e71a8539d6464914f11e62ee41f982e706d63a4490f8ad9065a450c427853921e200ea72ec9330c17182c72bc8c911be395c4704d39885a371a598cd3905de05145984dc78286119c6ccc07f0d7209dc72e4d91885610b415e4d858c421ecca1642778a7e09da69cc8c9107209a473a871b191714fc3ee4b4791921adc0c8853d106e338c9538cb50ca611fc3918b2f87561f5a591c42b27652c4e23f872295f30b9c1968d9106652b9647788eb07e6203c6ec4ad98e36443255dc8c90a7a4e3c9e54ab9801e004c9a64a51919201fc0a1864d0ca6153c694867f076a05943828a258a7e09ac03c49c18c361e9c45a46f1a1c6457a1ddc37312aa3fdc16f921106561bc455d909a859305544aa802b0d461a045d48ba1173e2ec41dd84f3175e0b245d58f79121a23ac54886931dda2e7430d87a70a223fdc78b923e85930b240aa43bb82aa2e9c44990e3175d05560aa8b9917a20eec4e091fa8f9f0cfc6ba43bba6da1f3c5ef415582aa22cc4e083bb26b927064a394208777270401586a30d02277420e926515221a4c6d38a2506c623dc1dd8a511dda085a528c895180d0eee6058c1507762fe2512c9dd00561a044e086a3083a499454889e1144a294410b4a5d8f52404a528c41d24ca2a4434989e11dda22549b98bf5180e1e9c8bc4a2598324c3ca0a861f13db1ea469749dd80561a843d0946712a2186c2d288b5218e43924e0c02b0d464dc247bc61b160922ce0aa936d22bd20764498bec82ab4e044598e00808301040aa9183175a076444693f91a09165e48192a511fd131e0f087ab0e723e2c8c484ab1e550e4e44692f71a090c563ff88bb0e6e42849ad421b83c23e2c10d42498fea31bc9fc825f0e7505560209183175a055462f824928420c544c688f70e1e1fd40bf8fd8862b01048c18bad02aa317c124806127f10936427864c84370944126829f04350926020888c8387066c1a08cd513ba04220bfc635109e235c512415580824a3203ac70f1f79010603a8040817f444c477407580ea304c87180be80eb476c871824921c605fc0e1926d00561a0418a83931886318c62d8f8f11d62a443498da700ea03346af8cff07e607ac89b8747189a1dd40aa8ffb17250e4e44a90e3286e0b7469c4315a1c605fc0e1926d00561a0418a8c291832310c5728b5118c6316c7c78bc92646179c47585ef1ef62a4460386931b4e01d46b685c901ba036c5ba84c919163aa43a3877517250c5618a889518150c560bf81c321c6457c44a90e324da303c60d8c15177234e418a87a715222c7c5fc4249a3f62f4210bc8951851070e871915722bd05fe871802b0d02230435b86b903860dcc561893f213e05fc8cc87690bca24fc8af8e350f4e22548468bc917264cdc603890103ea28c42628a5c838724fc1b9841f22623e3484d417f927e42ba0aac2dd287501060158681230601045898c3d18262b645a38c2317b22fbc5d485e702aa3144a17817f1d92315c657889507f63f0462a8a91152a2a5c4f086931be225dc7b985c9209e41340668d5f1786037406d8899188e09245c6833f2352416c18c83bd03e2131a0bfcc131752225421b8c5482ab2ea460993d9017f225462a40418056460c0208bd317322f445ea8155017e2f6c0bf8ec917c232bc40891311abe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbac21c82a7055e322c03d4f6986d6016c1a48f2b117600ac2d8808b040a4e0476282df1a822b6407884989e5722ec01586b10b621ba438787f51e1a280c8a3825f05d218d439d8cb71e470a147ce4edd970231445c6878918013a461b58e349d0350cc1d8448f8a4a123c6b5408b8d621ad4008808a9b3b0b9c2128d9c945f0cdc18d40cb828a23242d88a2f01e2109405783b102c6032a553cb97176a2efc5538b5c9b8f1cd447284ad2361336e338884f1aa2077c39b43499192016c2d8834905c23b14717888915b23a442b59389028a3b2c55486b51b82003c85d82690a5243441ea853919b61f5a1a4c34927013706212842712e9363e14381e895cf16c42ed89f70c910fc614483f08db703ac36d4a2f85ce3dfc075836d1e5a1ac466090d88c73236c8d8853921e1169e04b832e893300ec01e832e88f723242d882ed05de3b6c29f847b1932235c80e447b9b1e18e46f643499c020b7438788c90fea46c424c88e4835b0ecc6f740e188f611d40af81ac81a33704476405b80b61bc4068405b81a2227c02088c909e60d2475883730b4e3e1c4a9902f03c6076c02d871f0fda2b9c5178895159e038444d4a2f953e03846c145a781a20d241b9889f00820b841e683091d62078c6f988c9145e24fc84f841926fa04642d34a2f81a20d241b9889f00820b841e683091d62078c0ed84f3079a0b8446482dd21f601b433d8417082a05945178dbd9b06365e44a889a945f14f495386508a5f0dfc312443796560f4644e889a869303442798e0085bb0b741a4434b827a3fb21a4c70f0fee14e429792a7228d0b763fb9398842f1c3c464841305ce0d9c56c8fb51b2e0cac01d8e7b26c60f447f640d1913e010406882dd042e28bc1a48b31086e2d1c6e38d9923fd0d261a4893b1b7a0d2c8ff4a2f85ba227c020821701a219145174a4d83c249f210bc2dd1816034444f8041149a085a573c4ad25d24bea526d3d90c8a3a04526871b15cd3a0632293d90e3a3a02573cae70b723a421a5c8c906953b6649d886a9d9b30f4a048c3e9d4f0b84464871d04d63a9c7cd88230022050c1da93a721a13b2e0a288831192396473a86529bbb109c681c0ed1abd0b760688d0327b20b748af40e1828a16e417088c90102038476583050a523a5c6ee4ecb828a16e40578ed90e09038606080e1015d3a9e41282691f35340e16e80d11a0610dc8af4dc7966200447798dc69d3b0ddc3d991f69a070b7444f804101a2340c441871b0e3a457c748c2e107b23a747338e91007a01ec03c803b221d3a76427828b0ff63a72681c89f0082034416e8d0322be3a06135801505c223241ec8b2513d20ed409e8c9912ae408c9d24d03913e010406882e111920ac45268e811d4e0c1c186837928660ed46ed826304d210ec681808100f2404441f80c3224201b2753c8c921a20f5429c8d030ad616e40a28cdb0ca64a248a34e81913e010417088c91d02079c7128287050a408c1d74e81913e010417088c906ee0774681856b0b72051466d93951bba4a2436391471d2e39d629c90d099b720343918cda9bbb05142dc82e11192401c70a8653073a14e47b483089a0714fc2db8ab1101a1c8c2ad910713723b743634ab18b6e14fc6ee907726ae4cc46e64a4d91920b8415883d9149a018c18383792866472c56c8a1f0b724a7403c843a949b232417082b1149a079c14390231d2129361ec82e111920ddc0ee8309109e4ea414594330ff63a7450f85b7253a404421d42b19f6a2b6401e82b0900320046f542dd85ba227c02080d10c8a0b843878b311652293410c8ab119cf1c3c17081db23552ac61708ab0949b1c3c1b1940f1f16293254dc06703c6339a542c4c521a929361b182e111922ca43df8fb521b216dc01d45a79efa22b216ec5a7113e0104068864505c2232438782dd1a061e8402d871f0fda285439b81db03c6293497d90d100da4ba421d8e9700f216e40618704949b12bc29c84ad0ab243c45578a9b15562a245428a4d080217ba681c0d1113e0104170864514e62ac2655c89517e931f61bc8aee8a5f1c3c46487f70a724d5c8a38ddd266214bc329814526dd2ca63d4837723112bbe17090d121a60c240f180c500d92ad61bc8e80956323247178ad90b724112539c70f05c2076c1358fd50ff21fdc3ec42dd8e1e0d8c3748fb515b245ac16e87a10fda3e2c80992b085bb256416e80248c8b232438787f50c8a1cec0528736945f23243878b31145e10b48ff86b7151614f441b88ff0ff22ad2517cb310322371c8ff40d181a250a236bc89d1741126642782631bde408c1d9c63f07650e863b990be85233574039925c81a30a44068941c8443195422b845d07721b5c11088e481a34e0444f804101a20e8470043c980ee004c6eb907518fa12621d0c80f119228bc38787f507421f4c3ea92cd04c609ac65b40d1a702227c02080d115220f245f58a7317ea2bbc5fb88c90e1e2ac46c886b7106e3bec29e88ff156b338c3ee92a7275d2ac659881911b8e0af2539cbeb1d522fdc2d38d1687431fd43878ea911921e9c0eb8735095612bc1d091b126550f261488637113e01049c08f2b01a22a449c0889f008223242d383c917621a2c57788f3078a2ebc1f98b970e1e1fd41738fb5243e2b649cc8a728b4f48b4517931885770ff415d845c8403164c10044058b4e) (q (ReplayFast.packedGroup 6 0x222a20dc04521c6016c1be8eaf0c32012448240e1808a438c462805b112200ac35a86b10b620d9c7278ab112a6217c7a293fb086e0b3420d80e0956323144ba841b108e3e8c2b58ad90e3614fc5588b1326d601a4033880c9c9f0114871805b0b621ba47004add95aa2c3c5a18adc980300fc01d85e291232244600915e9c6f40fc5674c019122016c2d88e2f05c2380246ac83f0026348472788a308e92246871804490bf0df44a98e368b4f157439a40cb92922354049408b81d60db42d38f2c808b022c022805b01964f641cd915e8bb32f545f58bbf134a2e221f6cbdf1d462fd21cdc8c50b621e8438787ed28ce222439b861505ee2c12065ce0107360112045c04507da1eb402d8615119216c4458808b01960b84863837911121c3c24784d909aa16c446482e111122a9c01f81451d961ad42ec800f015e0c04202405d8e260172202c85f0769032e02288971c01022e02d83ed0c2a01143d688b1080a0d8c173805b0c2a23242d88aa715b2224472780cb011521ee43d887105460b521f6c05b008a225c1f6915e971b43dc4774b7d9cea1f5a5a5c7110e262b3a44bc9450c15101644b805b008a1ebc20286151a5e4e02557c5b1259e194a202c897008a1ebc202915e954f0bb47d34405928a1012487c94521c1225e02d80450b62225c30a871f1c5e12ac93f489780b60fb402245c78b8e2fe42ff8b628b8f17ec3048b6487db23242d8870f0e3e1fb49668a15121e194c328937713a10d266078895188503965e48087912e2e5a022c349008a021c07283ed1d9a171c5f0829918ae2fdc62e8bcb172a2ddc99689a48b8f021c02283ed01ca0d240158681263230045488a9713c225dc7528b7d17190fb6043804506924c641f69367154e4c521f6c087008a016c1a4802b0d024c646008a9113c2171c75283ed0c2a1e9c5a545258a4e14942a985aa87db01141a4931900561a046008a9113c2021c5db8edd01ca2a4c71185c7152e25dc5c6881107da2d2c12f94231d8e1f7c44543ed8692021c072931900561a040228c01152e25dc5c68e7f10222a444f08bb71dba016c5498e230b8e1ac42d885d3114e508476387df1dba2314762870f07da2aba763d3f310aa164c80a8c4296972d2c4554b8d987a2fbc7f28b8d238a2dba73fc0e500b60d240228087263200ac3408c01152227845498e230b8e4a2c76e85b1102239fc12f942312b222bc2e98aaf918a1c3c584888b111242a43ef82e527e628e44d28aae9cff22b45a5d3f912b1171e98c92850b8e507440891a681cb03945a593151836514c7ca4b4b81ca016c30c8087008a0d2401586812632300454889e116964e041bc88b11cfe3a969f68bda9cff300454b8977152227842d88e7f16fb2df49478c11271644da73fcbef1fca2e345e18bd9067e0b0478a845d019a063c2ef850f02492df64088b7d1132358e5f68bc1134a2e2a5becbcd16fa2f5c8948bb296970d2401580e5010e016c3d394531eda2564358870f0fea075c50191470376079431a8f2281cb016c30c8087008a0d2498c80e526ce4c541bc88b10f722a9e387824881cb021c02d80e50f724e0419cc37922b503961a4805b0c320394284837912b2508c45840e5808a0d24043931900561a046008a9113c22edc54a8df1009e016c9428f2b0b8e36ac0728663067103966d586550c3222ec07287f51e1a229446f45c798264a3c76340e58b2636ac2fd86550dca063c093812501ca03240b18f9c810f01141a4802b0d024c6402d85b1010e18543d98d2d14ca4a1498a8c0115222a5c4d189e11b4e25dc7958aa7282e171c19a88b0954f0d24022805b010e18546968a65262a1ecc01586811b9642dc19a8b4b12b1171e6b1941d0b8e12ec2ef80cd154e38ce18d8f151fb52d2e7959319169630026b1d28f17ca2d945cf8fb117a12d2e3878cdb1f3a0ee45a54c01a6a230025a5ca9712ee4fc45a5889d251e37fc5b24b4b97322d2c5ad4c019ac64a644794a658f6617561c0915a810f011404385d50092457c482c2eb1c0117564ac8b4f22bd16365f28b6506822ee2175c7a906ee086a043c8bb0692490c10283491176490c043802b008a1a0498c91f905d62f9460a8b651772144c5fc8bd103363b3c3048ea485d70bac5f7934f18a230045b7819b152a17ec2c9921885d74ff440882e90bfe22645f68bff26aa066c2c98ea485d322645b64087869200ac022868100b618641c0915b1d5e22ec465821d263216c49c08ec523f2021c102c905181d021e043808f97ca22645f640878ed2021c6098c47269e31446008a9115262a542fd84a70b26394c7118df10dca14042c68e7f003d021e3b485b1010e4a3c6088c151772144c5e888111a621f7c71980a50976177c58480e5159d021e9fe87691022021c6b18a93152a388c6f88899011e2b545e08bff0bf6164c2c6904d1a6209cc532404580b6081417485b1118a0114700420585d2256402d834900561ad4358836b1d2225d410288c505d617544574c8b991633fa795c637181d2f3e5e790c116f9322e04b8d5e866301dc8fb42e980b616c419886151c3622ec1a4802b0d62322c45d85b10e1e1fd45018fb5228e0ba429f8eda9c370dac70d433191760d2402d85b11e560cc4645d3fb27010cc645d805b069200ac35a86b106d63da42ea920505d70cbc198888505d2) (ReplayFast.packedGroup 6 0x10ea238c8c9201a408c23a93950876242c2dc8a2526e905e623882b102f21bb41ec915e82f305e415844b98eea355a0bcc2dd25f5038623882b1003a019430d936906c6038458281791b82166400e86a106c60b8446493fb15b214f444185b922d64a9c9b7826b073e0c1c1da8309036e18f467f81110e0505e600e80650c360d8c4588b0526d20b84195832d0dda43441ea86690b3e44ac880830b02224174350817912e911d6464900d204610ec48586a5200d11c6158806522320072158d381003a0ac4700417980fe020c17388c904d22b641db814502f22a9c03d40e18d4a0382235cbe7176a33ec5b0433b85da26146ec42d18e221c4c03e42cd89a612ac03e42c785de270a158c66b0561069e33685a9121502ee0fa809190220342032c01d113e0244032810702aa0b244ee86f080cb0074048895111920b1c03282e11d620f341b983090176104c8ab81a7009250cc1da8e250f5e1fc20d3cf170c6a1ebc02740bb879a325423b81a9286501961638091003a2544166841708261054032844511161674411847509d20b42032c01d12a21e8435880490fe202ec2ce86a105a211c44ea8803135a242c0d38064817702ec44d42d18b3a1a8443c82d108d6242c38340bb94ce47fc5138845165641d496b80d70bda02ec19d804303ea42ca166c0910a62209404882c70a62217c00e808309d612e416689511bf221e49cf86fd115514c6048801d211e0b1c298885f1116106c31f447192a20b44485870708e222b2298c091003a423c163885f11aa2242274c59d12a24b64052890b0a6a1c1c27481a70a6201b246ad055273a2214443888b1576106c2224891803a217c84789511116106c222859d08ea21c2445c6a10d4a111242fc01d1f0e1e8478b804915821fc64a8837d28722afa1cfd0d1073e015c2a88ee48ddb0b844648ddb075e04f40a28e2512ad12e6464826920aa12e498593bd028a1bb225cc8c90fe23a5425c813d248a1bb66ec8b0900f5190614393968c7f208c2224475a1163a52222d0ef277d10f64858534858f0074048908f058e457a1ddc0191e650b1e048801d211e0b1c35286a11b7a1fb43878a14858f007404882c70775109615e91ff144e211483a8a67088a4b5a1ddc9510e3e1fb4966939313a212c42d187010c3e3692163c01d211e1c7c13b841b259a274494b42179192385421280f72011024600e889f0122041c01581550d421a9416483bb0de2007444f810702aa0b241b9895500561a9435086b100924a2c17588c50e1e085c163843d0542403423e81a71fd910f6387847708ea069c151829d1fda1f52163c43d107e348423a42178e1e23148ee83df0a721fdc8934091803a024435086a5042e255432086ed0cd219ac48582c70c7e25d2163c2c7273d190600e821712aa024c320915e8d633c5c1bf81a90c3e43a43d4804e8c83007410b895511920b748da864105c23ac41b98df3205e078c8f7830900da191e0ae847c8c83007410b89550126380231ac95506fe500210bc01d042e19ac8af801d042e242c048866d0c6a23242d4c70f04c63fb43ed4217842e00741a5915e87130b9c1b58d43012e0cb21a5c9470c15085e00e82b101221a9410b82dd1c020b8453992fb1c5e4a7421d4217803a0ac43878216856323244a385a911c5085e00e80910d4a1a8446482e70f7e3ed456c86430561024600e805b22be00741c4863f069614f416e821712aa3a7c02792130122221c9ce83f3082e10548ff9075144e211496b89d914cd0d2e883910b0e1e4dbc1a58ee48c7f0b7438788c90cda242c7f68263204637bc31f938289b3078c9cb43ad9216401a1c4c01d00b60eb48af4179910e4ccc1c4836d02f1109602e82e70f7e1c4419e922a875b007402d88c90e1e0eb4336890b1fda4e346f782632046017429e863f0a7e4ef470a807b107d0eb6387801d2216441c04883ad027a191c7f6936e875b0074048888705ba441c258910b0e1e1ac402d8ee50a7a0ac41d6843b09b24a721d6c70f1192119c97d9017076e1f2465b42b1910e23241d68cc1084a0ac47c243ad88ce00ec1c44091a20e442c38788c90c821934803805d1c5e0eb43fc807b01211ad639c82870e691ac600e805b22be007402d827709b201e42dc855785de38ba26cca731c01106e13b81431c2a119c03c427780fe020413b439b87023aba070c14300fe2324173842715f20edc80b8e1501ce242c5128f9280b723244a3866b1a56395c04983dd2362155c66887070e024dd430f81aa803b016c2d880e10d662304015801d0c2a499c2ee84d91c9a24cc1cd8b311bad007602d80e10d66007449d8e8b22c222aa12fc4191205007602d80e10d6600ac12f8e5d168e016c07086b3005639741cd85b1166200721cdc0811a71097e02d80e10d6600ac46085b11d52017459881911b3200720c8c5b11c5e06441d48aa881c3016c02290e301c2457c8738dca81c30114871915f1122011402d80e110be0e6c3d08ac081c3231402d85b10e1e2224070804521c6224401586b50d62106c70083731d8a0b94482825f11163fb439783e1061e05940c2853f00f610f446a490580b60114448802b21c623142d8870f1112380448282e51d8a0dcc35888b10ba62ac403d853f1612451c256873323ba0c3c86b818495631ad43588dbc920b0dcc8ad825f23ae))) (q (ReplayFast.packedGroup 6 0xec015801d007a0e9a1d4c5b70b72138a01ec14304ee01e42dc803c874f017404b8cdf0ebd00f600e88c91c2e19343298d290a9e14fc33f84e302ca0bbc20287048077007438a802b1192007401d82ed007a49ca10bcc5d17ee2ec45e58599172900f617688c922da397c13588e5076a04f464c403b89b20f3c10b88870b6e4a7401d803d00f2438c305843b114a0cba10bc4d91192472c3df83a91aa619c41d390e3042e1f4403c90ba89b316e417791ca879f138c2db91cb09b219c410b402b8056225c70a801d0f2a1c541e788290eba137c2754515a4f2310c6148bf51792430c2e443cf803a1e541e782ed103e1092288c1b303190f3e44b801d0f2a0f3a271c03d007e1d8a26cc8c90c9219340a1805d092200fa1e7ce151192106c29a881f1d2a03fc58d813d253a26ea015c01d0056032c70a84d9079e16c4288808109c6176c2f18619225a03d2288c01d0056032c26c83cf0a2216c470a88c9003a18d45898649220e1f046ec8c008a2316c40658e1511921454298864c879f007401580cb1c2a13641e785110aae15e22d3c4df1919155e4198dd919fa137c58d4511879e007401580cb1c2a106c2988b130a6a218c3cd85108a63032c464878f0a6a1fdc7f6939d027a3d8444387c90ca5032e06589491a910f3e00e84d90a620f3a26cc71500390f3e1e7802b0126442c00e841b09d20f162db801d253a00fc58d83c509b10f3e464864d028600ac049910b003a441c80383cf096a00f401f8b1b00f61d8c1e2d2e709a5024e4a480928057007401583c50aae169c5898aa3003a0f142d3802b0aae2c4c31ace150b62106c43185a98026004460045a7803a0f142ab87150359155e46485b12216193428a87170e32300228ac8890f7e0bb491092ce878b232400e83c50aae221438b871900fa051428a910b202e213a2ccc2c10d99155e1e2802b003a155c2bccaa3035a2c4a2abc3c5003a14c68858833220e13ae6ec807c878b007438a83c5005600742758b130a621e6c29ace150836218c0098011007e1362298c02b078a13ac5898e15003a106c43185118026134a275c3c51c2a007420d910709a61e6c26c803f09d3376441a801089b3487451544d389ca28ac41a8dbc892b22546c1447188020342212c8c90ebe08340df937923350f1600e871507130e240d6c66f2362213c33888c91932098c0d642cda62a0b3436b43b39816303c60d8bb9059b1a2c166424f91621434127438991920e24443921f0ff614e49ac88e4871323244448fdf199e1ff4472433b86d63992166c6990789085e64c8dec80bb1d8c6a6875c8057232400e870d005616c4896805d11120bbc60092210a7e2aba015c01d0f1e1c340158959042e020404183c908ea0b3441981fe859b00743c788ad19e62324312842506f22d3c7828d2921d9085e00e878f005625644568e150e1a23241668f6d0676085c1c192fb071212bc2d34389a5f612bc3fb8a1d1f11085e20d8216867700ac4ac801d119238541668af7067634a470a841b096a36f403d84d709562c2219dce150836441c6de833b00f50b3600e878f115a33cc386862506f22d3c78282b1003216dc7998889095a0e22158c70d09ca0ac44da402b803a1e3c38688c90056020404183c908ea0ecc26d91b30aee12542389171221612bc16691b11cf512563868cdb04064aa21d9c0830e1a0ecc238842488eb15f42bc875c88e32324337884f236243243df90ec884b232488586490b6e4ffc9d143c98ebe16043b143b38e1a23243c28cdb254e29ba015c01d0f1e1c3401584250c8a232430587f503ae0f2446d8afd07661f6a212c70d19b60f263fa8f9d0e6a12bc8d8402b803a1e3c38688c900561914123438989624aec7ee42b1a7fe1d8a123c7f503ae274c39a402b803a1e3c38688c90f0a336c885802b0a6a202c6e3402b89ca00f43b1401d80ca0074351802b048e230449e88ff101e411c02d82b10c3622ac3d387b30f5a20dc216842b1de636441e48013277e003c4228d8325ae006c3f0892714ad0ac600e80650d4600ac15888c1127a23fc1238837085a10ac5918899277d0ac61588065003a1a8c0158247085a10a421588c1208e24f447f87cb05ba012417584250afa15dc6d282c90cd219b448585b909b10b761bc8ce88563007403286a30056091c460893d11fe20dc15842c98ca605141d482d111110ac6216842b1656227459141a78f660e046b3415582aa375c1c4415586d63672083c04b01c30e049484065803a019434f802b119216c47a0805b01c20b8444484951c5e232417088891d8a3b2c2b540e1803a019434f802b00b6469446485b10d3e3d0402e80e109aa155c01f40e18b62232434f8f410c222b9c4fb81a680cb007444f806501c2041c0aa82c912aa0dcc4e086f081c3007403280e105623d7c3d6924d0d423fcc77b42b1803a03844aa80650c36144446482b105c23ac41e68373205e47bc4e0847d061238940d482c7a8660ed2158c01d01c2255470088c9130505e646482c681c30074032861b01c21eb467c40e1856203840bc801d06960b74238847521a220340338e670c8111d646486690a724dd487890bb0876338c153856b0e361f72238c2dd05c22324238871d0e3615ac0a28ecb0d421a944ba90bb054e2df420242dd8e1e0b7423887f912161f6413487c926ea) (q (ReplayFast.packedGroup 6 0x1e1c20a8b8288ab1fd44eb845509c91a965e884fb96923062278cb5911fa2dea1d6c36305be47aa106c83d0d721adc35986811182223c4468c0b17ca2f44386820d075a4a747238bb91ffa0d0c4508a75193a110c18c84fb0b91083638689d70f22083402e929d09ae48f2158cc0309e20ac2350c513182919be61e8c0f17fa3bb460f466d80fe020c7318715074d19a66248c3b16da2e2c4ae8aff17d9190e02b918c8c8323047da463f810214f4747463d80d2019c58b880d0a7e4d2a31dc42f244d04260cd8341021118d6386914a8bf34524805918c8b3321d414ec29d133d160e69c8f568aff267c3ea45798e1e1ad22abcf3110e914ee1b0832c8a6b013c08e4531832a33aa297c98d12424e8228ac3752311143639680a489d71adc35c80fe85931c5c16444e998862f246148b9317be2dd41608cd509b336fc7f344d39076513a222cc5b088a2fc2247c82719b911ee80c852488d710bc48342f18d6e1ae40094141a7ba449209bc70f026e05047f6944905e111165b88bc5187e30945ed943f1c7d0b36009800f00ee0044166443d91821adc1c7442b9206446c23b44259bbe0a6a20dc5f30eea214a20bc4c503ea0d1406b90a721a90a963ca82a4882b20d4840440f89ca01720f2c9b51e66079403584b0879f08241b58d691b290f164a388aa876f11d4248805c8553007415480a4876747c458843ab97a62f445d98cfb16bd0d2e2358be4817b007401580bd0d7210b473142a5904e466a05ec02b003a02f435986b7054a1e6c1d6834b07550eb600c801109ca20f459643ab805602f400e86b71662004c03b82cd807e05da152c02b017a1adc00e82cd054a0d2e598800e85db0de4586424f86ee093a166c71905da0044779883d08490a9601580bd0d6e0074598801304d31c5427140bd8056232400e82cd069602f41528268873f39240d74269803a1e3c38a826906960074464802b059a0e7c41880fe873f00ac464801d10764a9c03e85a7194237321a5c01d119200ac16685b9028a2a1a166c42b205102f61668011017a0072194cc0f0bf23052166c02b1192007438a84e305920e9c8148012859320ec26f875c84d300ac132d16f003900ae00e87150055045e386888309ba185424785df1162045c02640cb93c228ba01ec52f115900ae015803d1192016c00e818b0196050c64a8e00807b016c015801d007a16dc2dc85b104ca3b0c05e86c684cb190c2d885b7110e232400e86a112aa09a41328d490f1e4a742228eb1079a38941da42a5817a004201ec05b21c600f2134c6a1074e017427486a104d108f601d851483d315fc2c1875c80b700ac464801d00b607a411e801905da49cc5018643054908f60f484d9005608f42db85b106963b0a11ec1e909b2016c015823d0286062c03c88c9035a0ca2158c5c9184908f600e91cb09b200ac464823d0696182c36388a308f50aa62ad89ce847b138c151805d128e19ac2488d2b047a19420f4c05b0056232400e803d110e16dc2d8864303d20a961528265802209941db83a7055e1e6c2728b2c83d300f42dc85b7003a0ea454f878f03d10a960c5846685471b1c910805c84d30a8c464883504d21f740bc853f007d0a8e3529311001e138a14fc2a3053e1d7a125c6ef0de622aa043c2a505521d7a02dc02b003a4b8402d80830102232444392a70c86083c888405b803a02f400e88c9005615fc2c1875d01061efc207402b803a1c5400e802b010e016a10bcad11815021e46480bd0a7a20cc77d92a71216192202dc02b003a016c4a887951192207c3ac8217075a10f42d88086842f098c3f987d4810f22ac30d84e480b7007401580870f1e016c8af4087803a00ac02d8087042e0b248af801d00b6092c1d3817d0b62006400a82b1213a186c57687370e6a18ec0db87030a061d8a164c26b05da232402d824b074e050c1da817d0b620064671875d0ebe43d431d84e5036e266c30d85030e05092e20d84e8842f021c17688c924e60072043c02b00b60074043878f22bd07a62db85b92495021e00e802b00b60ea401ec8c91c2e3802015c01d0e2a00aa01dc03d183100ae015803b112e3a9c700403d9886179c614402b807600ac44b801d0f2a00f49538aba807b00741d38417007900ee00e87150076007405e808681cb0dfc58640bd8a7a20cc6714087805600ec95380871192007429e82c9154614f45898648810f4a9c46484d9239614ec03e403b803a1c5401583ab0076105c20a801080770074043879b0f1e1e741d582ed0032005401d802b119209ac05e85b109a6050c1da90f50ea6072414281e9073e4e5205ec2ed1192007470b83c500223efc6c78862810f00ac1d582ed007600741d38417078a00741d38143082e01fc66082ed07e6232413583b51bca021c94b80570fb5021e1dc8959003a22b419a88ab0bca16c4936853921a2092c87a880f017a12ec9f883b325a218dc1668086817b49b43b180bd03d6085c93688ed1522278418c80e4849722b44558019002a0ac47b68383017a080c0ea850d04950f164648e1714a10eae015801d078a105c1d583a6878b0f3c1d5c03b075616dc2dc85b100f20f121d5c01d0f361e3c01d802b0a62050c0a283ab09d6441c5898ca28a6300743cd878f007600ac46486530c9a153c29f8b130cfe40340b2870500f213ae60084d2879f) (ReplayFast.packedGroup 6 0x2d0404288ce85930074386878f05920f2412f89b50c824ffa12fc0bd003a230421e893f09a506b6009840e83231e74699417997be4cd4274416ba612255a09ec041003a00ec4188ca0804f302c5e88bb90c66009c9874137930e1732020cd05027a01040bf803b02f2018460b888d27f24a1a020c0410b6200ec4608137032206b48b48e4304be05ac8f4425f807604dc02081ad22d206442d888c1070a2aa464b870f0c7e04ec12f4385807623040208137035a45a447f83851282390c0c885b10a7a325c23f872322090b46386878d0eb9064609b80410b6200ec460888d03220b448b488ff0a7a1c3c7e342d18b62230450782e70afa0b420c8c88d25ee04dc020803b03220e168b487b71c8506ee24e85c0828718145b285fd16d504de682803b02fe01042d8820d02860e140308137069e061c7d987810bba213c27385050af2223209bc03b02fe01040a1838500c216c410688c11c86240c9f18467111a1c3c0eb82491e1a1cd45018487095612bc0dd922927d6300409b867101de1442243c0e90c2d119e3e08fc4875b176461e43898e8a304a1c2c03b02fe01040a185b1041a23047318715069e4c8497e427785c6280a106c00f0b51050e2d88fdf0ffa098c1ed85291946050c25a8c00828710b477980131801010609e803b028601040bf8d0502f31c547318831182e230444c81791895050e0a18d0482d714f441b88c10c7e325c329847f02763a5488241438286223438787f5151505166078be5173e3ec45b241438286223c6054143807604f40bf8143028a03fe73188310e2a10c407f4143827a050c4188145911a1c3c12492fc8287223c460803b028a4f8c0bf813d086640f41c2852b02d60d3c1f993cd18d22b1459b8c0f17ca2f445dc834304ee01842768c1318ea228453b8a75193a25a418d93d503f607e406d820d18ca1a246648487093a2b340a14385a52e3884329427791821c5444681798fea4f3c2869246828b00ec9f193cd2469050e60883ad09422fe209ec17f007623040d681430b0620dc29e8ce3254e32d4329847f027a051403683891519050e0bc8f5704ee10b40a1838487131c6c890425fa24219fa0d6cd05111e06b20bcc8c1106e097c47f41438286119c1c480790f9a05e212fc53d19c64a9c65a8fdf11ae098c3eb41ad82fe00ec460825f106e2c8c44d82770286119c3058079221618e472c81ac84bf00ec12f93cd02fe23041c2923511fe226c29e8ce3254e32d432988d7165d15c62189225001e126229dc0c11695097e49c88c104bd147e60a89a1199610c444d446b83c23a6c63542d19112194c0a282d0870b23042168906806f0b7c073853a806700dc01985cd160d0a9e1c28bc0849b33ac22e417f80762304126801d017a40a441e82a719ba328447f817f0b621c54336900d0fba1e3c4518b130aa220342ee864d00ce39520bfc8c1007601fc126801d107a02f481482ab02fe020c336904b02ed09361268d0488ab1c34800424d966200ec22a8061049a22321d6ca990ae20eb47b8851e88ab230401d883920521c541538d9f085f1fd4446425d868631da126c07f0106230441c870f0fea45d49a1825d04c2390494e824c875b15c491842f1907211aa046c08d19d632941de845682ff005c38b87670b6e1244747403b8d6e1ae401d82f100ee003c008803f02fe05dc00e42a98f1e1c3402e417f8076263435b86b9111e226a01dc6b302fe00741c98e7912660eb421782a9112a00ea217c01d072639e449988c11dc61c5441c8b310d721adc35982111f4a1d7c3c7879b114a139432091eb0a7e4e6c31e93570e464daa154c3ad112a05fc00e83a7072639e4499893f11823b8c38a883916621acc3408c5b18522fd45ef8bc917260fd419f82c109d20aa425d85c9146a35944bb831906363c6422e81eb019a2ebc0c7875f05da0de445191e4855323041c9801d1cf224cc38a88390d721adc67e8b2d00ba469494e82a91c322c2451543ad82fe007438a8839085e08441d6875f173e1e3c50c442f82fe00741c98e79127e2f944608ee3182a0e9c5c182c116622f444998c1907821c5441c86b70d662ee43528fa104a61f7492f8e010a7e33f4a2984e4874f1c543ce84148727007438a88390d721adc35988c105560a9c1d381770fba1e6c79b417f872605fc682420d981631d422a8bd082ff1a5c59886b3041a0104447817e851b1fd40eb850d0e7505fe59886b3041a01046348c1318ea05fc105c70f18cd05fe340828d0d66302c5988bd108aa4bf4510817f085e20e435988c11fb20b7c3588fb515b2082c571445597ca2cdc5628bb91ffa0d0c4508a75193a110c18c831b03f2036c06e8c650b91083610686971a09083668287151072083462c84550ed210540438b911b3e1fd474c4455841a1acc62c8bf318821c5463488390d6e230435a8a21042210bc56b817f08aa312c35892de8d6b305c3598b3117ba1c5441c8681178e1ad45218a6913f2284c82686cd17221ec425d86ec8d9b2cc45ee83f510720a3478c86cd175a05fc87946ed8e2a105410392330f3e312c70f8c048d9b0fd458c8ae105823c6482d833f15922eb41de8fd91de2295235ac443193a309c38a8bc70b920fd425d81770f6207ac78e8b90841b223c10646b1a0be3912106c6b318d22cc460a86b1041a4bf2358c7150ed2)))) (q (q (ReplayFast.packedGroup 6 0x25143ca870d09c602bc17288890b7214bc02d893b1dfa02a405189091652020403f84e528a6497409d82130b8a0d8c6af850506120fcc26383b90fbe4dc44778a91151e1a4c0fe85c9119e30a209dc70d0f2a113a057c70d0f2a138c1728b2910fe02bc03f813b026a03b4856413b815e020402d870d0f2a2a6c4d6806d0e6a12bc2728758815f016c386879509c60b945948a9b1a2a03bc07c80af135a01b439a84af2576333404182d481f31d7c1e4882b001d03be1688829055102be3ca870d09c6030c034887f00b60b94594875b01de0d8c1bc821301f2020c04380af027615043f687d681df1d6c061887f0e1a0b945948795153634541848159015e03bca2981ff01f20aac9b240ef89ca020c16a87ed1999016e3ca870d09c61b4402d80ef00ba003c6a684dd053e1fb443a887312a23cc2077c5b50f2a1c3436882e516522a6c68a807f01de0b542ec818b026a3e7c798920680b71e5438684e30b6a34543af8763101e209c415920101de33fc0c58135135a1cd409f849d00b504d617281352591062e35586110bb904fe38687950e6a1374368833905ca2ca454d8d151e6221ec4a2813f06063fa209fc0ef05ca229c2e984b100d206cc0c6813f2721016e077870d0b6a386419c82e507e610d40c58183117a016c2ee80af0bca1844916852f069202c49b888ed15222a544f38df10b822f946068b65033625822ecc0ef0eb6084c91b818b1abd068607381a1018a04722abc86b10c2404a181d2af0e1a3d4436881db0606138c2ec805d001e1374415829f0aad17662da80ef1f5217722d4c75f10ea0a7c10940cb820610040658a908b4f03d40c485da8b2f35bc94c88ec8b07035c2f9856e86a325141a8446f9baa11bc79644c39426110c4b842b583c601b20cec4bf098632220b7c5931f5e1b940b78071033a26dc65287e5056a21722c0d0a5182d15e661f8c3d1b9e31122a4cc11185e195c61d453d910e16cc9ff83068a5f197c61b8c430cae3062294c89d174d143e287804e87b722f41ed4523917a251c1edc8e111be0f6c11f45198f3a22b2288c7150f3a0f3a286c76912d618842e245019aae37846b744f78ab219e227ac4d70956148a275c06d1aa237aa274c885110e126a273cc19185230dc32b859489b7302c2f88c0c87ef1b0400186c683b3000c0ec42b7856e0fdc7f344c78e1a1e4439a44a1928a00221c9c33f03ea335c6db41c383b6072c21f86cb008a315c3b487a70f421cbc6048c5d2632164c1608c1b03861284269920f07261b74373868103362ddc26386191e7226fc5e5833f20c10e4e3d08c5d058210fc36593190f4e30243b48a471492114c711815121822ddc407861911720e4c3e985db0bbe15ec79a44d38d9630ac77e9050898f10fc365931918ba483c30c8c1b094236ac34085db1e7212ec8c28bca896b0b043c489310d961c343c7899b0e6a072c3ef8d0b14d629c42298df102a236ac5bb83391df90a8e45d80450e1a1e3c4cd903903b60ea44448e191c8e38f47ee84910b4e19244dc82a28943306c36586550cae30e48c9942111ca256c022870d0f1e1cdc0ed82f90752222200fca291a6a1b4c5228501003e1b9a247c3e312922382243c94711c2237c23fc6732015070e6048c1b0bca180430185fb18c22ddc62283791a75054e5e58bf716ee0d040cd80d70d962d545908ae927b2317498c847f00562f8466a81c311fa277c4f289e101621a243468a53134e261c6f889fd021a173415d91c508b226446438b950772054c4bf8377011a011c187854909ee13d40e581e10e42313a23fc02b0531119e36585c318723bf432d8de8881f1c3c45c87f51e1a0e4c2c08751107e27dc9ab43938e1e1f4c3ea849113ee4b343c9873b03722bf491085b52479071645f80030fba07147709103010601fc8de42658e1e3fb439d81e303b6449c2a7806c84c34a0c130417f8e1a222201dc375098d000e01d8265000501865f289271829000e01d8003106e193c682400382fe0e4c460803b0d46380c0018c170b2e23fc481883910423d5c2168431081e01848c18c5f12462eb428c8467213a1c3c80944679132312a0bfc03b0d4623041c98d7902fd111644c8a3c82ff0e4c0bf8d04887b078c39b400380761a8c46085b11d1a05e410681870306000c3c086530c1e27da219c3e5057905fe01d86a3118243cc0bf890321d6103e01d866b0c9e4fa494b4393807624dc682438580264ad21a7c79320250b2658f803484bf226c4a18be482ff00ec35188c10c9e0abc4814179a6063a32020c70d247900ee460803b1212010400e8e7910621c5447f839309d501060bf803b12122304020891f02f226f2020c03b1212459435b86b91e1601020bfcd05007645949f1869725e905e601d86b70d7214ba09ec82f278503fe2f28f0f1ab901067ab91fd274100ee460803b02fe010400e80bd027a398c4188715069e0e1467e825f01fe05e42d8923d1c01097e00e84db059105e6020801d1062230401d88ff127e04f40bc8cab17c905e60208385003a20c467e80bd0076398c1a7825f09ca103c46088ff127e123c09e843328a61114352889502f110ce09e8e00881f010400e8831070a02f401d8e63069e05fc46088ff127e10cc38a878f0ebe04f41018079075238647004385827a457a042cc1917a22ee460a8b830782) (q (ReplayFast.packedGroup 6 0xcbc51387ad0f4e006c4ba891b08650cbe00780110bca004c9bf83a309fe022c48488af1156180c533837f057a246c19783848117004c007801109fe022c1c2810708da0cbe3d08444820f004c2f2800f002213fc76d85b126fe4e8436285fb1276292c513408b865e004c2f2800f002213fc76d85b1110e21fc9bf8107007e00e46eb8077108216dc2de93a10d8a17ec2ff8a2714ce14946778d850f4e0dfc0458379114a211496b8a3d057a41d459581f50582073c1128393137e203c64e890107e6415a2dec5e509fe16f415e906d1dfd16f627f85b70b7a289c30185fd94ce0de477f45bd80261794007801109fe3b6c2d8937f07463474354884110fe1a046eb8b33007e00e403b8cef108a20fc4758a931c4616f445587a70f6625d496b89db222e12e22dec8a50de6149a2dbc5e509fe22bc2db8947092916de00985e5001e004427f8edb0b624dfc01c8dd727421b142ff8e5b1f92299a197c0130bca003c00884ff1db616c4443937f1bae01dc19a88af065e41d42db93a10d8a17ec72d8a27057a38a419f92d68b6f0cd427f85e50026004400780391bae255437b82bd024a0d0453344ff802600440079326820f17940088013001e00fc01c87690b6e21140838f570eee1dc427f41078b6e21143b485e50022004c007803f0072375c2de801b0ed61dcc3ba93bf144e28e429285271c360bac567810714ce17b48ff824b26fd16f62de8a270bca0044009800f007e1da401c85270b4a4e842db8dd7155a007456786c50bce17848ff45bd8b6e21143b485e50026004400780390ef61db451c93bf0c0a0b2c2f28605157e0e6c85b8a6712a218249d045b78ed21416009800f002209a227fc385144e149c2d28acf0bfa4e82131c06704c61f42272c2bd27420f9454f44d197ea2f245ef8ed11a9632ca240d22d188614bc1a4437ba45a1202181c60f1b8509161bd847708fa107c211824501f604720d0c5250aee149a003c73f2062139472989a30b861414916878f1c02068419c89591ece064483885c7000e31e42c98c190b6e2dd45c985bd1f55001e2e38663158a2c0c5f28c15060616345b28a0103361a845c18df11f061e24003449f85be46221a9c6571ba23d9c2e38191108225ac39f85c311322ffc6278b6d1716164c48c868700863cf45238a451ca627c47a984ff0c56128c24f856709a20d4c505464986f20b7c6ea8f2d02fa0e7a320c893186d18fe386905919f918f6442887d21a23ab433d87c5076918e61f187ff129a238230bc559261219e2278c63909e2185c2f68b8318263d2460a461796de185c5ac4639970a308c7a48c2489e3382c2788b6f0c2f3d245b8460b979630ac60d8b7717ee2f842f688fc835743940408ef90e021c240b081aa8c0f372c8638f5a8c0b0dac757427b80ae059c38d873b0e6e156424580a500da19f413d88b90fb5097612e86071141130e7948a948837130c20d460185821dcc2c9804303361b9c5238a4908a6394c7118d8909fe1d0c1d045d9917e33da09fc05b027d174e6318687186d12062408b748b732fac5df8b6b19aa2f52240cbf509022f222dbcb751726310c5fa8d11180d15ce44185b70752083c7894557962202741d9453585be0d8c7648caf2262357c1078227002e3af2282d2f917911206631927909011396631866318351206658810288cf1d74433852688ab1c5c22a40078086066c4d189e11ca604348d484ff1ea63cec0678481000d1156244906a889f394c7a9435197ca2ee45b28c1b17a2470460641a18caa0d440d043af913230ba1a4cb7517ea2f2460c8c63186e066c2ff86871bea448a181c66328062d92180cc211132302a16dc6571bd10aae47e8bb9033623f45e58bbd123a329c14cc6571be9068602d915e827f326c8af4027804e021e45c82f4804f1e542368951287634cc09f80190e2e41ac24884bb1156186c2f2905300b6345440f875f0426021c3ee88c70342225401341a1980e2dd45c98bc9183230a462681a1008633943c18fcb09f904fe3ca89511a66345423688ab0c3604fc88a423d876a0ebc0c190ba827f13942b98083027d04ee5dc8c0b183618cc6068ab31a2604ea0d6c29905b64a6209dc8ed11ea1a5409d41a1980e129c626418b8602031c0b288e6827f20a4904405b80b6076c7a7405b8e1a1e5402d80170316254409f85c506c60b7c1e7881f19fa115483384e10912137c1088625009e1cd40d681a1135904fe02d813f0e1a1e54168855701f106c65b38c1f1b762f9a0c5c05b0f2a34cca1d80f9027f122438f413b985224445f340af85b60c6202dc70d0f2a138c1728b2900b602bca1d88ab01f204ec30d813e827715cc272813b04260f2209fc7950e1a138c1728b29015e50ec07c88ab004a016c31285050e3d04ee14f89c881f31c3483482d0815f016c386879509c60b945948a9b1a2a25144a880af1112028c05480f9135a01b439a84af0aa604ec2d4882910561394364413b85ca17141b18625061206cc6ee83ee81f344544a889450f2a1c3427180af05ca22242dc867700b624ec05680a9014624245948d15097604ec07c875b036606c492e816907ae062c1858363027d06ce1bc82ed073e14d20c5c6770e1a06c492e816905fe358431281ff042204fe352813f18c62fdc6228bcb1856119c5bb413f912a08f209dc4bb12a2) (ReplayFast.packedGroup 6 0xcfc89d40ef95661a5479040c98022004c007802f27422b3c1f2849480df1a54707402f80de00bc51386cb014e0044009800f007e00e4077852501922b3c15e893f1ab23bfa077c02f144e004c008800f0f4e2b7a064c06f00062cf40088013001e00bc5138acf0cae188453380b523fe1a0c0458dd700ee37a4083406f805e289c008800f0026029c00d92170192211440880b50d96485c00780110026029c0178a27019221148ff868b011600fc01c806f11d61da454885250d2618841c28a671ada41d2064c79b04d101be05a91ff242e1a2c4758a911b4e02d48ff8b1f0d16004400780130116022402888eb1ef62a4434985cb0e8e33241c28aaa805f02d48ff8011001e004c053801b005e21143b9806f242e204486e406f8022003c00980a7003600bc42287730b2602d436583f723fe022c0018b3d0d0625c451886931c46291c36e865519c222fc54f89331942237c407945c805f00440078013005e28e43ce8268805f00440078013007e01dc0178177242d00be03780430022003c00980a7003600fc1548a3d0efa164c05a91ff01160224028802f0d16347406480ef1ea6129468b8a93152a388c6f8827310b63ebc37282b9032503be345877d0b26284c3698e531a36292453588f31f5e09cc7a5885b10aa32940b840c98d36284c2c4406f8022004c00780a7003600fc1548a3d0efa164c05a91ff0116022402882cd242e1a2c68e80c900de1a6c2608a4314d2284c2c78faf1f0643041398f00819302d48ff868b0022004c00780c9007e0aa4053801b1a3a23ac008800f0026029c00d8a3d0efa164c05a91ff01160224028802f15222a4c54a86931c4637c486082731e9621547d786dd02de410c4b68ab3147e199a064c011001e004c01f82a9088902d6008800f0026029c00d808b007e01dc56780b50c2a18643088a2714ce4e842c9838520ea047c0a0815f0ed20324154879d147a38dc96b84a707663d4c44382e1142605dc1068a371a36485c3408ece8193057c008800f00262b3c07780c9147103be05a861127420044009800f159e007459e8657070a41d4422811f0c32299c30a8a27014e006c04583450c020af46cb80ee82bf050408f838520ea02d430893a10c32299c30a8a270022004c0078acf014e006c0458505108a007459e865702c64b5c1a2860102be0af20b1c0110026003c5678141014e00e4198815f897a12520a0c0b50022003c0098acf1152229c2828141147234cc77f414182820af419a811f016a18449d0861914ce185451380110026003c56780a70036022c422801d21fe18020a0c00f0022004c1b98e3681df03bc54f411f8022004c00780a7003602d430893a1124a2a7c5678931057a03be12b8efe81931ea422240b58022004c0078acf1bae01dc06480b5020d03260088013001e03bc56780c9115d02d60088013001e03bc56780b5019324cc24a40b58022004c0078acf016a0ddc77f40b5866a0c440088013001e00fc6eb85e101de1aa49d080a7003606a415e89311db616c459e8acf0cae1a04443887f011600e496b82c11b2e2a7c0a08b2b0706032408f818f016a057a064c87f019205940b188e282bf063c0d7817b157a11740af901f146d05060d482bd0022003c00980a700360b0401f8dd70bc203bc35493a112623b6c2d88b3d159e195c340887f01163744533819b0dc2293c4bb91c508be0fcc0a083b9143e1d5447141a98026003c0088acf01de24fc6ad8efe81df004c00780111db616c401f8dd70bc22b3c36280ef057a41bc77f40ef8026003c0088dd7159e01dc077810783522aaa077c0ef0026003c0088edb0b6200fc6eb85e10d8a2b3c1e2849481df485c00780110026029c00d8d1d007e375c2f08681229e2a446d3876901de4efc3c787a9108a36dc96b40ef8026003c0088ada814f17f41c2907523fe0044009800f007e00e41658a27020e0fdc1d182bd0b7a4b5c19f93a101162b3c077862114ce035c575921700060a9459e88450cae1a0c2c181f51bd228d44948d65153e029c18f40ef8022004c0078acf007e00e41658a27020e4e843d683a3057a0e1483a808b1ad6149c0778587003a2ab459e92170cae24742a391228b7b0b2c51387ad0022004c007803f007201dc2fe91ff0b7a299c3108d93034e21bc29345fd8596289c3d680110026003c01f8039020e375c03b8cef0c2a00742f08aad0d8916f60088013001e2b3c01f80390596289c08393a107460af41c2907515d6485c76c8efe8b6f1a0c6f442cb802600440078acf088a13bc0088013001e2b3c01f80ef07460f4459587a100720e1416584950f4225143ff84330962154c035887a88671cd439e887d115a0bfc47043a38026004400783d11656095c6c183a30f42492a1d1c3d11a2a2caa11ac7a104690e166eb807719fe10da083c61b020d06a667f8efe824b27844fe845c811713fc2f280110026003c01f80391bae01dc567808b23fe179c2f485ed2742289c533810700360e140929261031e06a46458e9d05da0af483a801d05ba4b5c1608b3d242e0cfc34a891b0802040c78f845c870b0044007801309fe2b3c04591ff0bda17f2197c6951b61041e3d6901a811713fc2f280130022003c0458909115e0cbc9d081070bfe006c533893106fe0af2197c4ff00261794007801101162424455937f0746))) (q (q (ReplayFast.packedGroup 6 0x268c34993c111323ba20a0c2e107b222f41438e2503ce2c941da823d028200640de818300d210ec3ee80830a8105be0b587f5051505ae0af893301ce0b841ec88bd11ae00ac8d0816b037209e4007816f02ca058c1848711114a064e50b873482df003c063806d0612331c2ac88a52899057e0b780bd02bd05be1ec88bd11c6038417080151d26058e0338165198d057e1ec88bd11c2238c2ae80e105c2468413e806d02d605940dc8cc681cf0b841ec88bd06f20c1c18480bd018a03040a0827900da039c470855d11c5039e17083d906f20c240608307017a03140a081b9001e09e403688bd1212251c499816302de3bf464c85370e361f4c40788eb05c20f641bc8309018a02f40608141060e06e413c88bd129224cc073819300fe3264007871b00da0a2c2ac8081128a14dc3e9883f032e228c39a8947040a0b841ec83790612031405e80c102820c1c0dc8279117a252449980e7032601fc64c800f0e3601b414585590102251429b87d3107e065c45187350caa251c0b78efd02e2057ca024197a0f23584712419385c20524202843b1bb5003e03e807b00f2003a0b7c2e106f20c2406080bd0c3205bc03e80790d8a4dfa0b7c2e10b663afa0a0c2e107b222f40a0416392660f6460d82e102c625244998bf7128e311417083d906f20c2406080c5017a0c1c45e8b9519320a2c8d086790ab206e47128a890e221cd43c781c281cf25144998949128e0b841ec83790612030406280bd060e0c440c981b904f2126403680e71836311461c8bf718ba195c0b18e25172a354438884ad1cd61cd425a81c282c729347ca40e785c20f641bc8309018a0c1c05e80c1032609e403681b90932251c499894902c63bf448488bd02de039c712871b1932442429b87d3101e065c6ed83f311e5065e8cf80370291064e17083d9117a2c941da84270291039e17083d906f20c2406080c5017a0c1c45e8aef149a076c6a8849905161c44256854f0e6a1e3c86c80e70292376c1f990910fa505be1bc83d9017a251c4a482e1060e0c24060816312663bf44a28909018a02c45488a9513ce1a4c6f8816f15de514c52681db1aa20a4424c828b0e2212b432a87350f1e19bc77490d90b82033415885cb1b562fea0b7c94702de08120bdc899181d05be4a2940506f20f6405e894712920b8418383090182058c4998efd02de057c0b8c3af181905be17083d906f20c24062865519320a2a0b1c3390c320de4324827501d60904287853d0bbd057e54a8df1151e27c417083d906f20c240628307128a24cc4a48947121222f43178129076a10146ed8e2504f2442403685590aaa058c36e859302de18840af416f8d4222645ff416386f217940af8d5d067208cc120827525da10ea0afc04b227d023e4a4808e828346dc592411f948a290c4f88d1b210d041e77c852481c30f641c840bb926622dc1b9848f07c6427c89e80e1017627cc30d87b881c30f8c45b848f06e624cc8ea80dd9aa203263979166817702ec23b890302c23baa05dc42308422bcc23e828305ad02d649f903b102a41fc02840a79172123a045c1511ed63d4a044c19b0c121b9a01fc3390c32192413a80eb0472143c2f04039868e3c6a017c7f50e1e3eea00dc1e103ad004e00784fe802308fc473400f8026004400780a7003600bc01f8039242d00fe21b8089007e211401789090022003c00980a7003634cc028877525ad02263b4843700a300bc008800f0026029c00d8051057a24c449393a1153e22dc7b7848680a3375c6459075016a47fc01f8845005e2424008800f0026029c00d808b213e095c6c189252742428c30d8a67159e289c06b8089098a4b5c2e681f5204e28c44268f98807f00fc1669216807f0044009800f005e029c00d80399232246c48684e4805f00440078013005e4e841e88b2b00722a7c45c8ae3090d00e6028921701920af46eb83d11656322c83a84010022003c00980a7003600fc465803925ae0cfc55c80dd0c7e02ea06ecab91bae0f445958c8b20ea032415e88cb00724b5c0289217080202d48ff8011001e004c053801b0ed21e3c3d3884514b6289a01cc3d11656032405380130022003c01c837706621ea42b540bb81762112028c0130022003c567889d00a101de3d487f50a463c32028c02f2742014430d8a270c3e299c0088013001e2b3c05a91ff127a00fc6eb80771656322c83a808925ae105c0bb88448113375c6458011001e004c01c819105d61112028c02f274224f406480130022003c0288a3901122cac1bb88ae8113004c008800f0072375c179808901c2299a044c2bd117e02d48ff808b115e22ac1b587690f661e7483a8a27108a035c26285cd146228d46618d650536342451740518022003c0098dd700ee01445558cff21322caa028c011001e004c053801b059a21143ba80b523fe032415e82c1005e4e8449e808b0112014419f81f5020e035c06d80dd14ce1424595811f134a415c51b83f307fa230c6878903101e1a040a08c65039a0e4a0a0c1970e95047e05a91ff03ea00440078013014e006c3ba893d13c634f46618225039e4efc7b18a85144d041e166884503ea032415e833f0022003c00980a700361dd405a91ff058200bc9d0893d0116041c4c385cb0d020c744f189e11c4627f445f890311fe0fcc407845d10b6063c7f7410783ea) (ReplayFast.packedGroup 6 0x176c0c4823904f201340f4879104fa0a1c2ad8e50850f027417292ca84fb0a1c0f341e980ba1c346b5405d83d2017213cc015040f17ac2f2823d0bbe176c0c48715241a1d743b3879f040e3fc475c4269910e40820dcc715106206e40bb423d8bd6137411cc86516e6305c3018c04820b09e438a826906de1e7413e89e904ae08f411c88c71c2e0b846f9810506120a1c0519191101908f638a8551217208f211cc26904721fdc8af423984f209f44f482570f3a35644848955127e0e9c134836f04720ac41838feb050e2032158c0b10a5e1e7445885e5074e1f7c16f82e51dc20bf403c80c7101e019c4068e1309561274024825105660ac42e08a231452346c7119371260222549c288588563179460a8c0d1832306c3508c0f045a29b442c42578f3a356449f83a70e2a09a401588c507523864444807904ae14fc4dc855d146608e213ec26907c209f2154cc4f18761a1c61742a58d421b7213cc26904f209f67f6915e84f301a403383e1018a3fd4406426980fa10ba12bc71500260edc820407d8f3a01ee4a48d5880f301e403e807b002508f63e0875c84730dbc8bb93052492203440f8798815f3bd46df80ae846720ac4148012841b008c5b685ed184108165ec8bef178633545b741cf86c60dcc01141cd86c23cb20e1c87d1eea13743cb880f0ec607ac06841bd8ffe11020dbc1b7042506e650687dc83530dd402587ab03c214547c5821b13360b9425584e2834b1af40cbc6bb0025060e1b883e308ed05e63d48ac282e3250c49e903b1af6004a05dc0bb1ab105be34a87ba82d7057c45b91d10d5205e44f987b727ae45fa0afc8bd07b6354433a83dd11c505563c48d3d0da6362475084fc82830dcc4aa88b481cf24f445540df8e1e1fd445c88df0e6a156406f409f8c220f1204cc8b911c619d4749408f8f424e02011cc2117da2bd45eb400f82d6027c1f9815f011e008c39f8155001e25144998949128e242407382e107b222f404c94330146030c04e83b5080a05040368c99051619542a7855523961f340b781710876020474b92370bba185487e4171917a0f64073815f1212251c4998945001e0554011816b011e027c1f980990162028c04e943301863264145865505c20ed40a0806d0a9e155439f91cb0f9a05bc1b18cff27f60c1c0f582331a5e38a42f2820523f2060c3438170830723bc5488a9513ce37c40c18c3f226e30ea0c1c6dd0dc21a840cd85c116da129c5b1416f85c21cfc77e86bf24ba0c040d28ddd19fe322c0f585850976065c2e48a2d14621a4c4f88cc315221d343a48579109205c48438c5c82d7008c39f800f02be25144998949128e039c17083d9117a2934026816b02de10146ed8f9d0fea1c3c7178015149a085400b80a301520c2467f88a5114e10ec39a808108f627420b7c2e1001e02b4717416b85c2003c2da8e2e8047003c17080230b6a38bc01182e1001e16d48e5871528210506035827d0cf20a2a04cc155001e00540af894705c20f6445e8cc700d6019c33c85f88047008c611830101ce2d9c0af894917ce055460e8945184a251c60f89331dfa003c48482e107b222f4526870d170a49746058e190cae02b40d88ddb149e0fcc94d402382be251c49981551dfa003c4a4890901ce0b841ec88bd028205ac0118be917de1c3470c80ad0146376c18483f306c62a74689834a80470f64170800f0282008c18480a31c5d008e45e83d905c2039c0af8947129224cc00781551dfa05040b58a4d0132005c00a894512120e2c1b188a50352008c31f83f3008202b450f416b9212311461c8bf716ee315c2f9870d1c32306c0518657061237a41b18bca8283057c4a3893302aa003c4a280e707b222f4047809f07e605048fc415582be24cc015409f801e005417083d9117a287c04f86cf198d050677e809912120b841c5802306c60c245a981eb0281008e92e8023185a2dac5df8e6f1539008e0118b69181a2bac5de414185c249740a08c2d16d630fc61d8c3d153a2a4422986930b9635b40668bbf06c6477c1838b8903960b043bf835504490506170838b00462da46068c3115d62ef41b1832723be0c1c1848e25058d008e54e8a91151e2a5454b869313e237c44bb85c90b9603340118b65182a18cc60991c51772477c5c14023a09a195c77381d10c5e18ac3708565026212140cd89af16e2272c84484ce801f057c4a289331292251c48480e705c20f6445e816b051602f40b7808f02820c1c1849433076a10146ed87c50f8609ac3e48e2507e6003c0c1842702aa1efc2d9849316a61afc2c281eb046608242c3819718ae30c46098023037230f20cbcefd032e47e40de8c33187e30540dcc1b9153906f6408913711e6304461d8c2f03732a546f88ee6832f309461591371841060e05e890908763a5c0c38183114622242d984931d6a06e20c1c197030606e618081a583523bf492e81b9034a2f2c60d8c3905b62dda0d2c1a5035d06e65b58bbf1cde15e20d7cc0d182a2ee4319881101dd06960d28aeb05d106a65b781a918ad060e2d985dc8283057c0b780bd02d60a2c4a289331292251c48480e705c20f6445e833506ee0d8c86388a5114e05041868957016250cc0348067076a101431e87c304d6084c444875f001e16cc24690250306496a0d4cc2318262f0c5758c3c83073bf4802925d1522)) (q (ReplayFast.packedGroup 6 0x2de05b83771c01032e177911e816f1ea42ea80931c5238d402480b712b238041708b29149a078438683d51542094417590b505b102de6f981791761024e02380b70126032c6f98e008197011c049915e816f23a405e80cb016e1a1c5d1800f06ee256471a86410551032e4748b9b001e0ddc5fa89591c6a207205bc8e9016e003c1bb89591c6a457a05bcbab0196290c68d8103172e23ac4778f7907e60cea023c0bd0caa19dc45e800f04f2011c48489451266236c05b8b9f17562e945d18b9b17621a1c0658a45148627c468d8103021a2e5a065cdab173a36146e28b5a816f227405b80bd0cee011c4998945121209e432a8b03166e2b145f28c0f181a305460d868701960e04532861922b62fe43508eaf20f21da46088c13102232e437188eb032a06645498e2302633d2c10040cb981e02f46068677008e24cc60d8945182a09e45f280b711b6242445e865502622d941a68c0f03361a1c5628b3716064c5c76b86150b22162c70d8bb90802448c0658a9701a625dc6ff82c708b904c605e8c0d17ca291452189f11a36448c5dc810d85ce421a05bc0bd0cee011c46d8933121209e400788bd0caa3bf405b925d262a047c44e8be5181e30346058b651bd2066c0868bb8823f49745cf8b5b174a2e8c5cd8ba115d6066c5cb810d8dc20b9c08f40b7817a19dc02389331dfa25144848279001e19541c080b7173e2eac5d28ba317362e845d885e70212448c7a18a9d172e3de41f98e6482132a4454a86931be2172c81686e1019a37245ce40b7817a19dc02389331dfa251413c8655016e0b9c6c2889d17ca305402a8511182502de05e8677008e24cc77e894504f2195444e8be5181e303460a8bb91816306c8918a951be240b46c28bf8808f02f433b800f008e18dc02380bd0caa19dc0078279050e0b3c13f87af121e02dc9f280bd0cee003c9f786d7017a19dc007889d16b62bac5d88aad0c4a22f43f7882111c221c42d091b0816f02f433b91d3059d011e05e86550cee003c13c8287059e09fc3d7890f043a0e2c5cf8be5181a2ee48e9804681672a44891404798160cdc6078b37160649745b286331ada066c5168a350d2622ac4f889931aca291c3128109021a02dc1ff82970dbe13bc059804712f636cc3ab81310ac618b213fc7af121e418c20688ab0bca09fc5f28c0f181a2ee45b291c7183643dc891427f8f5e22ac2f2840d20c6243c31b93ef27ca09fc44e8e7084ff4c540818a951be21b840cd827e85e730845f68c49188e24c482842cf859e02f433b800f113214a4174c7a901bd0b6e4ef8a2d264a3b4a169ce0924e50b3e1438279017a19dc45e865517ca303c6068c1525e60b34167879d0a3222ac1b583811772189498b8a431a36448c60d89991646240c8dd86bd00250b3e05e828704f22f9497982cd0d422fe460a8c0f0cee195460982cf17720b4c02acbf9181a303c6058d5d2112379c02a42d3817a0a1c13c8be5059a30346078677117a195483193171486346c8918c1b102a2c8c4818d0f10720692167c0bd181a0dac45785e50dba291c52186931a3625c460582cf07e610a44778c1a859f0b9c8a1832d108e174403c871b225d0b3660786551b26437c15c8b6524ba2ee46f48c0a859749746f442c7878e33aa143c0bd0cee22f43408287181e303434386831836302c481881516450a1e34080bd0cee22f41438e2712060abc216883700250af649882bc850f02f433b800f050e4c4a15ec59301110a1e05e8677001e0a1c343863685731ecc6aa4279817a19dc00786fb04f20a1e44e8ba284f302f433b800f0df618dc05e8677001e1bec4a48e850aba0f4c167841904f21a1c98942798df609e405e86550cee003c4a48d491d0a15741e982cf07e61064209837d0cf2058423e82d3283a0a1c548931316fe09f2143c5ff0d2622749f38d6d17622eac7bc8f97174224644788615152a2e746f88f3c84f31bec05e8677001e09e413fc89d16b509e637d80bd0cee003c4a48d491d0a15741e982cf07e610641be867902c211f4169941d1b263d1477e8279152222647a6827d91ea0e440a34279801e1a4c44e823d973a3bb45d0423982b601b2116cc1b181e3034350822c842b1cd41b18f8b03c201fc16f90d90b8a03dc03c85d10bae39143e3849a80ff0b7c1b190d900fe061c10a913084633e2c16f92c1044e436408a9100844f1c344cd87370ab64332103c8bf016907a6463826b1a8d03d62d385de80bb01742f5823d0472050c2da85b300f2221c43f888d0f224a2c90d8d25070e03d46824189847e27d207ac3e3129e26ac4708a330c8608fa02ec1430bd608f42f285df0bb6062434f86a700ba004c8f980f5106a3e920a1c14318e5017611c805d0f3e17ac2f2823d0bbe03c400b809d03d20b9400a82790bbe03c402685db0312005c04e823105ca00541038227061a0e1c71281e700d609fc25b85210aea16ac37986f50026150423c82af0fad09e602685db0bbe06241038cbb10fa089c1c382ff257a0f341ef920d0ece084c50680830fae152c0fb852080bb179411e85eb0bb6177c0c4871500b908c61038797046601746b58761009a08dc118923a83d317ac2f2823d0bbe08e42ed818903d2081e386879100b907a60f485eb0bca08f42ef8015040e03c41728015070e155a0f4c017002a17ac2f2823d0bbe) (ReplayFast.packedGroup 6 0xa7c152906f17ca0fec53d84bb09360542152c6770abe16b40418577133e1f5a14fc18d182600746068bf922be380438787f714ba2e0c3bd8123117e306c05687a1182a3064486825f1816231c440887f03b6072c295853713ee0544607852f052f1a1c31590c511d5054660c890d17a201ac034906f0c220fbc5f2934506120f041fd82c102a1097e14d8da91e85048e8af80ad0f42305470081db031a304c38787f714ba2e0c5fc877b009e306400e8c0d0172097c29b807905ca222410080a90146302c67f829b1772297c20b898716ca25c41bc81230c3e303a12fc1db0396304c3878a5d17061dec00e8c0d28b24d5c3e98e170402302c14d8a5f14c2330c4c38313152625c4607825f183624347a1425f906e097c16e844d16c902b68af8e0103b6072c0c68c130e1e1fdc52e8b8317f21dec60c801d181a1cd450e854d095a01e417282871ce651640658889017202b440783cd181602a467f8be504062ee41c98c1b058239a2143cc130e1e29745c18bf90ef6007460688bf118e306c5e882870406302c19c8b65052e17943088c0f171e1a1c32588eb17ca2a548ab829d9be208b214bc8b11156171419a837312123b545dc938b01a1080e2628695040637ea143c8bf1836231c40788110fae166460a42038bca1a142fb40ad9c02457c0ed87f70e1e1cd4256807905ca15340c68c1314ba2e0c3bd8e7328b2032c44480b9101e302c05680a9014633fc26283b106122ee40fec3f3066a1d920c6c715031a38048af87f70f1e297439a873717061274257854d095a072c0ed807903fa080c739945926ae032c41980131e2637740db420380b630545fc87890f1e306445f88c5118e306c6068bd1121a080c5f283c105820fec0a88d61115a0a1c4ac4151866a0de422b8b6513fa114c0a842878c22187c6058b65153a334c0a8420385ca016c60a8bf90f121e3c1b98d591ac20c244aa85e50182144c1168b65089e291a0fec18d22be380438a87f714ba2e0c02d8c150f1e1cd42578bf90f12127439b8c190a862b1459b8b0307720bfc6b088ad0bca242410188bf118a231c60d8c0d17a2495c4aa8c0f0a5e144c1168687148e29145218e5303fa27c468d84f9119e3eb447588ef0ada1022101c7f70e2a1e3c39a84ad0e6e076c03c854d095e297473994590fb6032c70c8833073a4aec0548d5f0c7d063638a806b00d21fec45c818d0f1e45d439a84eb0e6e037c40788351062153425685591e1a24244a48c1b15da1f6c14b88e517ca01e44e28afd173e032c2888f13177207ac19b8470831b22e43fd871500d601a49c0800f014e121c5e88be5181e0a5c295854f0a6e14cc29c8cd111ca30344848933128a0ee40b18c1b182a3f041fd8a91151e2a5454b828713c227ac6f8897702520e5412987d1106a004c99088870406080403c86bf0152028c0c6830b066a0d8c1bc8350831b303c5e881e705fe477c83c8435261e17940c68b0d031e144c3724203910e30545f28e09040607240e98b8306520b0458582751771080e3a9820306720ca214bc7fb014e2f940078bd11172121c38a806b00d2449ca2c87db0fa60054171895704a6203c41883b91836471c1fd8f4711d90a1e1cb8631131627ba13fc87110e616740fb829d0fad09e61e487631e264aec1dd403f85be0db4796827512ca00fa127c9471e21090612083e3262509064a48390807b1e3c01e8cf284331dac409925910a9082643f88830faa15f43ed42018b6a16cc03c41dd8e26072410c878f1ac21cdc1bc8d5107e10116365815303ba1e7469780450c4907761b1916b1c8e003c8a985352671045e5ca8bb1001e2f845bb85ff022e054c1b182df034222ec8b58cba83432fdc160819b0bfe2104365931918723bf43708a45149e27c44bb862f15fe0e348e241539856003c3658152822f2ec442086cb03ba3024022879b05da185426e804d022e06843ae41dd9762077419c878f1f2907762fd859309de2104365931917ee01245bb82bd148e29242298e531c463e545d88bf710821e3c386808b172a0d3c1bb81e11016094414f82d881170b043c48a1b0fbe022a0a9c60b02a63bf20ccc78917ee0b0461588410d964c642c986830cae3b9c5228a4913e2388c42d8a1b26e21f7c407862b0a5622e467b418789a6195c61c4045a62a1ecc1bb88ad1836251c622894906ee38a4615800f0bce061c77e8045161a043c0a9418786ee38a44a4800f0f663614305846b1f2905ee310804b0f664a4454180171b3602042768524821f04fc17687b305be477c90182092202061c0ee8439021e0abc127876082f33fe46278c491e4e2ffa098c01d121219545818b37158a303460a8bf91822304ca1b800f128e2524499816317a2303c3508be51836204465c926515261b8c7118195033204c20b1c9471266303c3438c1a821b0a9460740fb8b861e7445c87af0f52003c1bb85e5114643cc4fa810313d23a4c0b2816302c20c3c17286250476090408e847d019a03ec75b8187120606b498c8efd23f2172c6899172820719543ce87af0f52170c1f181031e1230ec60882f317fd040e3ce817b0206226460941038f5e170c44c8c0d182a2f9402ac68300a902de45189f508fe0262028c769016e1ab43578ca900a102de45b9093120620dc81a4093a702024c02380b7117a003c5d88933235d))))) (q (q (q (ReplayFast.packedGroup 6 0x43670c807881e343046f08e1080e3017c4a388b900ee040c078807082071c5445c878f1e1a075c3fa800f23621cd447292cd008e3ee2038c163128a251c3508bf9181e25245f28c151266306c4848c1127021df4007900b17a23f045498a951c4637c4086865511ca1f7c6858855102e01c2078c16300be22e403b8715128a251c3508c0f12922f9460a8933183624245628b371606171c6ae80cb1706013c16080d90f1e30449c0800f0c922f449478ed117722a3c5498a97067e36c44f88e2312ee07c47d68ac912d6216c42e88170fc6023464340d991720ce4123938081971e742ea4077928a251c3508bf9181e25245f28c151266306c484801d18263034408877302c601dc4758cb917062a4c54a8e231be20e8442a87df00e217942e3839b270204c48a440718d422fe46078c15158a2cdc581810d0dca196432e853080bf053c038818d003a303460980d92702017c5c1802f126601dc60d402f91721fec46f8cd10ab200ba03bcbf90ef624244a28949128e058c60a86a117ca0b0440883a480bf1c3c5fc88b90ff601dc3d48c0f0e6a1cdc06f8e731e1a127425681d5128a203c03c8c150d42032c3b9805f181503660a78bf900e222e43fd818d003a30346098543158a2cdc581800f014e121c5e88be5181e03c45dc8ffd038e2e0c0818c1b238e1a1c7688a91151e2a4c54a8a971b4e27c47118df11f5a099c4a28c150d421dcc4088a7b10b609cc65c8447097e33ac4c08195001a03644af426786ee121c46f886b115e19542f2810c82070ddc0078bd11ffa121c6078be517f224cc76c88df1a66238471a88af182a4bcc32a83b902060c0430c8b650b1a066c0e9cfd70579071e0788bb900e21fec45c8487181e029c5f2800f17a2053c5fc818d003a303460989a50ef649ac4f189e1098a330c5488c0b1b6e448c4078c1b194224cc0d28cd125aa2402078c0710ff622e424380a7001e053c0c6801d181a304c035806905be0a7c44480f11706074c49980091442237c668943b038e099441087b883a72fe43bd82df06c6303c5f28bd11836471c1fd8d230bde2a44605803f16ca171c134804303360d540e5845081e301ac03887fb11720a7c00782df111205b41b18487181e029c5f28bd1029e063400e8b29121e3044979826701e201e42dd81d30db609a2133c8b90ff601ac4998a2119a2071c3ed9127106e38249118266853f01c43fd88b9090e303c0538be5001e2f440a7818d00d6220c387871b0e3a4fec6088079121e4bcc07890f91266153c51081c7106e40d4681801281e3305400e8c0d1826306c34383fb261a44dc0788316829f01c445c87fb031a00746068c13029e220c3878c112702003c053848717a22f9414f93fb06c6243c70d8af71c52305497985e51266058c1808c1b07f6204489b80ef03d603346a0429f80e21fec45c814f0e1e4e042438c0f014e2f940078bd11822063400e8c0d18262ee47fe81af13be278c4f089eb19862a448918c1b21f224cc2a78af711c22e0c1dc876f1b6e0e54147c80f04a61f5a0d7cbb917ca26945c183771c523614987414f831a01c4034806b015a4e040a787fb014e2f940078bd1182222e400e8c0d182606bca2c854f0a6e33444728909126625140b182ff05f2306c60a9265116222241fd8a910c2a18842dd913713c202a40f58cff261d06be03887fb117201a403580ad2702121c0c68c13003a0a3c57b83771c5236144848933128a0c0492e8269183639140d7428f831a01c4034806b015a4e040a787fb1172121c60780a717ca003c5e88c11003a30346098b830ede0a3c5dc938b134a278c4f08cc315221d1c891880f18361f4c4998cd0851f0d8c2e2862122b9053e3fd88b9090e303c0078bd1014e01a403580ad09de304c2a187690f661eb460a92f302a24fec0b6814f0f66003c034806b015a22e43fd94591c4a44ac2998cd10fa244c4499900d25cd05b600c8497224d05465f28b8305822b1459b8bb927163ff44d2833f1e0e278c4f083bd077e34f44fe8ca50456471489a414f8f6600749fd83632582457405186d50b7502b63d384ea80e3457c3fb870f00e212bc3d3873480e3457c700870f0fee29745c18c19031a00746068c1300d601a45818bf90ef602b4730873b0f4215342568c1502a2303c29786a1280e0a7c60d88110d0e23ac65c86e315222a3c5498a951b4e27c47118df10e8e18bc86083a11e7a0a3c0a7816d00e10a7e609870f14ba2e0c5fc877b003a22fc3ed93570fa6432c41b80132642221c14f8379060e0c2c05180790b76339c05a83ee853f2fe45b285c704d20cd41b9860117c905468af818d1c021c3c3fb8a5d015a39843d08c150e76154c2ac84ad0a9a2fe40348151183622fc16e893d02e24d5c3e9870b206620dc82e86af002505466098b830ef63064700801d181a2044486825f181641bc3088be5255e048c4768a911b4e1d1c0f5938b06c609d48ae41239c020fcc200937306c64852056d15f1c02076c5fc870f0fee29745c1818d003a303460980ad0f423054091880f1022306c45f80b90fa614dc03c82e5111208040548c0b19fe13145dc841721aa2d9452f82dd130e25c46074123a2be02b43d08c150e6238040ed81cb031a304c38787f714ba2e0c5fc877b18320074606812310fe220445f88c718362f44486825f1816) (q (ReplayFast.packedGroup 6 0x304c60680a1060e188c19a836306e60de445f835081430034700915f0e1e29745c1888105be320c5dc938b101e3c1c3a38be514be330c4c38a9312e2324460580b5183501c6387823480a700348af870f1832380402f8c15280e031c5e8800700e20c3c18380a111020b7c17180791772014c00e8c130a5e03c4a2980c517f21a840368fed0ee63d5452e873719060214451880f17ca427c6988c1a81e3304c5dc8c15001a457c3878e0116ca03545c1808527160d145f2893f1836204494780d081ab1ea410d8eaf0e72145c0244053801a38048af8c15018e2f44003830705c60c3c050807905be22044438c19280e1c3c02f878f0e6e266c3fc8fed0912122c02980c50c7e06e40c282b0818f303c006915f1c02017c05e8eb1118e31f486982e11d5a14bc5f28b6528660cd41b18377076210140f48bb917060fcc10991c513fa28044f08df1063632f415e80cd0c66304c6778bf880e3003460c9407182a457c700805f000e0c3c18388ad0142220417180710ed21e9c3c7807900da3fb40638bf90d42304c7aa8dd11906302c4078424800f0d8c1b9800680e3019c8af8e0100e20dcc74f830f02ba11dc055c47d05420b5a038ce0105be0e2c60c9407181e457c5f280071c6a22b4042878f003a39da003cc1917ca0f045dc838b280e3054607837706f22e0c042832916923c1c73b89fd1826000c00340539c0219540b29309061e0b7c1b98377010a2f92006c05f117200340238c112702003c80589f517a2238474980990fbe1fbc0389309110a014a038c00d00be011c9c089f520163a4c0b08165117223843fe81cb00e20dcc741847d047634ca038c00d1172017c0239381201623843f78c15182243cc4fa800f17a23a4c04c87fd00e22fe43be86a102ca1f7c5f292f301562e0c7418a1b06f229ac5b28453089902ae00688b900be011c9c0900b11c21fbc04c92f317ca305460890f313ea003c5e88e930ffa01c45fc877d181e05940a687df0caa2b1459b8b0306ee14641848c131a6622bc16f80fb17723ff46058dd116ca163415e8a4714921d3c4f08da71c461c8418d8d0b043212940698cea80e330540b2938100ee4bcc038407782ca0dcc57b8e8280e34e0460680711826303c5f280770572374430a8b831d062d946c582c1066a066c7fe8125035d01de6078655181a4e046058683059a3a0c1b1837917720b2c5b24071981e1e6c7b380ff1eba50ec6ac8c0b16ca2ee45f2868311f9014e60a8c0f02ca4c2418782df06e60ddc1bc8bb91ffa2f949798b8316ca1dfc16091c513fa27fc4f08e23261e26946bf8d0b1826203c1178bf8808f22e438787f50722237c0b3806d050a09ec6b9400d9172017c4848933128a25244a38c1b182a2f94038800d101e204460987150f3608bc3af875d0976135c02993811f6e075c3fa81df008e28343ea4053981e302c345800f05da2f4492e86991f8100360388947181e25245f28945182a24cc60d8909158a2cdc58180770fbe32643fa814d18224e040078bd11c222a445498a9713c2369c7118977021e35fc00e8c1317063034029876b04320ddc0b181eb10ae3d2c71482b319d6302c0d38195001a03545b2407780e225245f28945182a24cc60d8947121201dc078802b17a238440558131270103c603b876900e224cc60d8947121222e402f8c0d02c623ac05593810e1e075c39a810d095607dc02380830afa15fa055ca9712ee2a3c4f88a9113c201c44a38c0f128a30544a48933001e053c0878c110ed6304a03bc071128e303c4a48be5128a30544998c1b121222e402f8ac5166e2c0c03b858b0b2203c4007914917a219547088a91151e2a4c54b89e11b4e27c47118977029e3044087801d18260e2460681631f5a18bc0a2812f025a12146758fe30155043e60d8be517a20fec1768b65238a2e0c1bb810f1c524c3a0a7c8b900be452432a800f00e21c3c3d381d727f25164606852b028b058c31540f1928e251460a8071129224cc60d890900be4e0438787a703ae1cd4255804702622f42023c10d0e1e22e405e91b10a823e742be804722b101de038894917ca251460a89331836251c48488b900be01dc9c08b9f0e1e1e9c0eb8735095603c4086813108ea15040158bd082632e7c5f283fb1c222a5c4bb8fc3028a510c5c1410d8e1e22e43ed945915fa46c40238f9c81e301c44a38c0f12922f944a28c151266306c484805f003a304c606816311d62a445498a95152e369c7118df112ee1d1c42d81eb05660b045c181a716ca2ce476b8bd10caa46c47ce4077981e003c8a48bd10caa38445498a951c4637c442d82c117060ddc7148c0b15a617946964071928e303c4a48be5128a30544998c1b121222e402f8bf90d4201dc0818c1127021df40078bd100e230340869149029e04c42e38d5d101e032c0788b82821b01c46068933183625245f2805f128e22e403b81032702003c5e883fb2016251460a8bf918221df438a86a1181e24243ef88d7031a203c0e38b83143629a468d8fc11a8a1a04605910704ee16c408641c78ffa003c38a88b90f3a10544f4875d04da0ea43ee8e1909222b8a0c6cde31c21053e0078bd1128e303c4a48be5128a30544998c1b121222e48a486550262203c70880f1152a2e0c6f8879d01122b4c6978b650c32302a098c84f0e2a22e4710939b1eb2) (ReplayFast.packedGroup 6 0x1e9c0a08be518320f042e2838b177216343878c1b122222ac4a88c151e0e0b045a080af982602bc4fc81eb1a3638b4407859680b3014c006915f1832380402f82dd06f231f45e88059014a0ad418340598c3e0de46b08c1305be22bc9598eaf17724e2c484895117ca2e0c60a82c1067e02ba013cbf900a600348af870f1c022d940248027182a016417082df17a2031c3c780f106ee29740f08105082a09443fc82d881e345bc60d800d22be1e3c70082e305ca01e41708bd105be1c3c5c18fdd01f612248aa40c7977230545fc915f1832380460982eb17024e2c5c18043082e44e4605906f17c901660068e0122be29345c18053004e30545b28bf90e1e306402c80bd118e385c60680f11836243406381cb03b6080460585f700de304c3c7810f0d2a17dc3c48e01089a382c4df93731a360d8c54e830907e63a02063c053004e30540068c1917f201640788c1b121a231c700915f0e1e385c183830d1d620d8ca1980a317ca2ee40f48079080208040639049261903c6463800d1c02457c3878e17149a2e0c5b2805322de05c46098be501e20c1c186836328662ee40f484170402302a078cb6517060d54609878922be38040e581db089a08044df8c0b193a110c26285f727a617341b1927080b30034700915f149a2e0c0298027182a1c3c60c8bd100b2306c00188bf22de24f40b8888918262f9403083c11e0e4dcc1b1943b1b164574184872f0c22078c051816d0b7501660298027182a2fe40068e0122be29345c1878916ca017c07d81cb01e2016425840fb983224348af8e0101f61e3c07f810fa19e2f9207fc90d0f120d5416083c107f6360422640fb8f1200746098c0d1022097c605906f17ca11346698e1081e3003460c890d1c02457c5268b830e1e0c1c39d873906c60dcc3ef878f17ca39b428040598032014c0138c1517f20034700915f149a2e0c3c48b6500861c3c60c8489091a222402c830706c60dcc5dc8be522724e2c609878f0c7d01664628c0d259a12740138c15001a30644868bf917061e245b2804322be1c3c70087330e62016431f8cfd0b8a50ec40785e50c2225546058be51e860d540aa8a9280b323146068bf9001a457c60c8e0118260a1c408824b04063d046054027801a457c3878e0100be1fb4220871f004e1e844a88071096222b4a1d8d8d091a11b417b8e2f1d55014e006915f0e1e3064700805f181e014c0f181e103b601b45c180590fda1c7c02d80a1003a02946068b6501e212c40638d8d22ae2f4460d808517c903c60068e0100be457c02981e300da1c3c0ed80590fda1c7c05080a516ca016c00e8c0d182607845c18c0f183212ac03c80c306120cd41b1837327162f940878a4b040224ec7178c1b17a20216343864a80b3014c006915f1c0203ec17b82e500b21e9ca2980fe80b300348af8e0100a6076c07d82e500f20bf417b82df05c23064a03805f03c601b40f08c0f0e1e013c02c878f1ac218fc45685e5097648842488c0b0c4a02144ac88310389021656181a318360474947868b019a173a02cc00d22be380402981e1009e03ec17e82e505ee0b7c170888100b23064a038b8300be078c03681cb003a304c33b852f271602145f280f1181a30545fc87891772303c0068c191c022d942e383450086043c11480b5053a271a07dc05900be0034700915f00a6078c03681db03c2303c0528b6501f61e9c3c785c7024903ee0068e0100be457c02981e300da02945b2805903b6078460780fb17a2001c1848e49018603fc2e381251ac222b4312820124423acc31f8cfd12b220cc84b921108e504965c18c1517f21e24350800d1832501c607915f0e1e00746098c0d0836302c1008889117e306c11688111eed03fe006915f1c02076c03c81e1009a2d945c18c0f0e1e017c255810d1b9600746098215181a4e2c5dc8345021d03ee006915f1c02014c0f0805f03c601b4052804d16ca30545c181db181e1c3c05e88c7181a19dc07d8079018e03fc0868c13042a4e2c5dc8345021e080470b410f97722d9460582171b46160a086c4f509ae16ac2bb8cfc81ff231c5b28c0f001a457c3878e0101fe22242d984930c4a171431f40ff97f202f460688c7170600348af870f1c02304c20d8e170b66302a063c00d01fe457a02cc05f001a38048af805303c601b40ed870f18321f7c46680590e6a028406380bd118e19dc07d807901ff123471740fb814a030c09c83091bb605a41b9944a818f078c036870f03b61cd405080a5280e30540f08b8317a2031c258807901860c241b1837317722f945a48f071826137431f40c796ca127460a8c0f0e1e0984255848b17f21a842e394590f123d4c45f86d3149208b2050c88105c20b94893848b00f1016659b800d183230543f38ac500be38048af805303c601b40a687e900b22824466940703c22e0c0ed81cb181e1c3c44987690f4e1e3c350804f003a304c33b80c705c20b7c17b82e505fa2f445dc938b1e0e02845f280f1834605a408e81810295031e60686a117f22cdc60a87e7158a05343f480591412303c0528b650b8e106c0218c0b095208043698889149222fc11640a586f24782050cbf9158a2d942e38345008608a416284a880a7303c006915f0e1e3064700805f00e23054a038053018e1f7c4668bd10e6e1cec6b987690f4e1e3c052848d17f2))) (q (q (ReplayFast.packedGroup 6 0x18d403181cb03b608941008d3d18d20962031c2e107b21c3439b8063044e35440628157276103e621f8037182a001c0488c0f1256227c446870d14824bf4474895b01c250845e88c0d07f6348c5488a93152e36d4711897701fe03e4495878706ae0b0459d88a10db21172087c0e111721fd44fa83910012059c13240ffa842203c45c87f50fa627d41c8854f1e49024601b8c15000e227c446870d14824bf40488793170603fc1dc83d907c60fa41f58bd117ca08fc6a8892d1596306c1fd8f2f13f627e44f58d1b072a3844129880f0fa103fe0038a411172001c44f888d01221e4c5c187910ed200dc60a870d14824bf44f98be506ae24b407d89371836026c472866b047e19d437586f9181a078c39d89d1002e123424490730bb62ee460584010bea321454e40fb91c2238c405823e8123024407ccb8301e3001c97e8a41113e223438687f5069d031e06180788123001c52092fd113e223438680af047e02441218be4815f202c21e40918122026e0038a41113e10ba048c037000e227c446870d14824bf439a8acb0516306c5e88f9d011f0fec60a8007125a290497e83b920163cbc2a689fb13f227ac68d8395051e384201bc007113e22343868a4125fa1e343ff81bd153600dc4a5823f11ce0f8c8058a1d10f500de0038c0f011e2f9449792fd1482227c446870d037a2e0c1ab878d0ffe1cdc0ed81cb0e6a024404d8bf9078637dc53a8d1b015e0b443b1880f104e08cc0f58c1b0c1a23b45b283f3006d02be00392fd1482227c44681bd1706303c4978bf906ae0f0c6fb8a751a3629f4369878b05be12743ff84bb091213f403c89d1008634641458b6518362f441b080c101c6348c8f38a031819026e00392fd01220b7c607808f17ca24bc44f888d0e1a1e3452087ff0e6e076c39a8a9b037a0c5425584eb2142303403c80c31a3e0c2460d83610d0e01745b2804d0336026c04a8693148e2a443708d230caa0a2c5e8409b85be030c18483611dbe1d8c1198325026a080443f862708ce238204ac4bb09ba026a048c007181e023c5f2892f113e223497e870d0f1a29043ff873703b606f45c1873515362ee407c84550976024443d85a9126a203c60d840111da2a443498db5012a2fe418a84dd09b5026e2f88c0a812b24bc3c5825c8123140c929408f981e001c44f888d25fa1c343c68a410ffe1cdc0ed81bd17061cd454d894d132e18e41f180e1110222dc4738c1b0ab219e448a8e8702ca2d941f3835b177203e422a928f097612c40e18eef181502163868f33115a0e0c7ae863f03ca137c95d407186c64b1a030c7892181017e1bc861f1ac100f649f878f007a356470088b713e5001e0038c1680b3026c6324055916e24f474686110d5210c445790930646337c2f0405397062ee49c587ce804f362c04788aa801b38048af87a12875001e02f800d1c02457c387802721a247745f2800700a60ddc52e8b2903c21ea48e78eaf1a66015c14487ed1fda221c4408739136a30540ac92cd0912194460680591826035430f8619181e14bc02a8c0a80b317945e88ffd037233f44ac880f0c22187c09d4053800e2fe402f800d1c02009c8688bd123ba457c3878b8300a61e3c02d805900c24dcc1b1943b044e072c0388003117e3914418875d0ebe42e48ec4071982a2f9460c8c1b12b203fc7038b6480c30034700805f004e477460c915f00a6016c0308c1517062f948688bd10e1e0cfc5a089fd13f2278468d896903d638b440788311c22306a02cc78f05be0be4171899b136a122431f405397060034700805f004e47745f290d117a20ee48af8c191826014c16f82f9177201c460a80611e0d014e00e8c0d18262e0c0038bf9001a380402f802723ba2f948688bd10772457c3878c19158a2cdc581805300b2222445f8c1b012230543d0846d0672303c0428b6481230fec488877b14f6204425f8e1115222a3c5498da713d6388c7f0839709723f343f38c9e80b3001c0068e0100be009c8ee8be521a22f441dc915f18320254100871f03b642f460a8061219a3c1c1b1937280a7001c5fc8b8318261dec00e8c0d001a380402f802723ba2f948688bd122be1c3c60584c524d64dcc1b18053117e391470490d900fe02a403c80f7091a0b7438f8c0f0a5e015460a4053981600746068c13000e2fe40068e0100be009c8ee8be521a22f448af8c19183624441fd825f0bde4c344078c0f0fda1c7c3d0895104fe01c2003c05f001a38048af870f004e47748688bd100a62e0c3d38be507723064a298b6500b2303c0038dcb115a302c92e809100b624ec00e8c1b1dfa192a048cb6517ca303c0cd8c19232e0ca44ac8a01000637c4606852f0b29001e02f800d1c02009c8688bd122be1c3c17f80710e6e1f7c0034059801a380402f802723ba2f948af870f21a22f440298b8328a62d941aa87a71832186c07385c51156306c0d68bb91212254460a82c116820244057405386ee29740f091cf035238a447b84fa804f00348af8e0100a60164013861b13da2e0c029800d22be016401387a70c36039c0638bd1017a30344638e0102822f942e28bb91836100460c89110b1a2d9438788ab1c2e254460a8091182603c40f58ce71c5a08044078c0b196223b2078c40101a20cbc407822f181502465dc938b0121031e0298059004e186c0068e0122be) (ReplayFast.packedGroup 6 0x2ee2047cbe5116e1e9468c89351706155443b82b305aa2bec09e8bb880c7001c0088c0f14824bf41f18be5125e22dc0298769006e304c44f888d00c62fe41e1808f10821e9449a8b8306ae37dc53e8cc30e8e0a6c0f5938b181604f407981970a3d023e003801100c60f0c5fc8c0f14824bf41f18be5125e402c2a183d917a20ee401b889f00a60764606876918262b1459b8b03182a1ef4350808f17723ff41a188a114ee29f44f58e2319860e5c1398745088e12fc64f408f800e4bf444f888d03c2018c5fc8011181e29041f18be5125e0fac6a888b7006e014c0ec876918260d7c0478b65258e0d640f58d771c55023e1af92c303c203045a58e450e7612342dd86db00f1018e0038011181e290497e83e317ca24bc8058543113e22341f58d5107b22f441dc80530ed200dc60984ef0f561e8c2578b83182a0d5c160815100c60d842d7873b0396023c0f58cd8811f0d841ab889f04ea0cac63483f31b5e2282031cbe517060d5c607892f113e050c8f183288023001c44f888d14824bf4008801780c60fa41f58d5101fd004601b8007113e014c0ec8c0d0ed2304c4468a4125fa2b1459b8b031836025400883b907b20f8c5e88be507f6245c4768a91151e2a5c6d389eb12ee1d1c3a28397072a04bc0968295036a06745fc87ab0f462e0c7978c148023026c047800725fa014c520889f111a00445f280b9060e0d845b2830d1836245c01b8c13012a1da405180e111c2239c0c58bd110fa21fc00b809d1c221cec81589d11522141c6da85df232a302a051c00725fa290444f888d011e02e4186830706c203ec4688a330146096a07dc007113e22347ce8a408173001c97e8a41113e22340f1823f1f3900464a7835d060e1cbc0f18010811f001c97e8a41006e304c04a8c1b113e2234121808e812b306c40888b905ea3052047cbb917ca10040038917113e223463680530ed200dc60992fd01a223b49c58a9103c21eac6da830711420dd44324053800e227c4468a410fea014a031c8b7126e03ea02ec0c50129014e02e8be5006e304c003889f111a290497e8063015e404c39a8b830ef2023c0988c1b0172303c09a8bd107b20a2c32a884f0ab23034036868702ca056c4ce8309143e2d941f983611a9e36b40294135800e290497e889f111a02bc45c873703b61cd41c593f91e1a516440084ab0a8215f40418ab68173252c11f887b11ce168c805408f800e4bf444f888d00c6404c5c18735148202bc02e80b91172306c5f2800714824bf444f800912b608fc14588e5011e2f4205cc05d17ca001c97e889f111a018c8098b83182a0b041ab803718261de439b81db03961cd452080af116e03fc60780b922c62d9409a8bb927164d2465e4135800639141b08201091a436407185ba8173001c52092fd113e223403180af116e000c01b901317061cdc0ed81cb0e6a01741f981351c8a080424685bb015202e4199413587e62f9460a82c1000e00dc6098779113e223452092fd17723ff41c98bd1101e0f641458ddb1ce608e2098cd1f1a3224d480585590aaa1cf40f0887a81ff08fc56540f9818202561b083088123185c47240638416001a02ec007113e22343878007113e223497e8a41006e304c04d88b90c7230541f188e11272306c408890918ea239402e8c0f015e404c39a884f170615646068e870d0e2d940a190db06b6321202ec3e313e6253c43e88e7015e08fa01bc007113e223452087f5000e290402e8007113e223404a84c717f2290497e806317ca0f8c01b8c150122303c3868a7f1be222e447088e51272195481c8c1b1ba61a1c606405d9172001c97e8037182a0244607892b113e2234386834f17061e1c02e8a4100c62f9404a84c7078622841a38bb907ce030406282df06ca0f8c47290390292281c1324095806e3054003889f111a4bf4520806317ca024445c809481e312b403c405d913e01746838b64812b1c341a78b830f0e0f8c607892b113e238447289390ab2306c04a8791095602bc39b806d109e076c0b2815b181a01e41f3868705ca2ee4743884b068e017423488a1143e29d496d8bd0812b156432a849d0f0e303c4958bf90a260f0c96689d1091a12247238bb9068e228453e8a7f0da637c47a98dd315a62d94340868718160dc460685e315de146a031c037182a001c0488c0f1256227c446870d14824bf407c8c1b000622dc60680f117061e1c1ab82c100c61e445fc8513078607bc45087df14fa29d47118d3d0da6110c59d880f012a1d9c0f5822503961cec96685d8812b1c3425d84f90be21274605873b09c2076c100923c80c7001c0788b8306ae00dc60a878701f2306c0018c0d148222dc0488c0f1256227c446870d25fa018c3b1875f0976203c07f81db012a1f7c39a8489247a08046058c691afa17c204ac787125607bc6ab8bf914d61a4c04a40ff916e000c3868737133620246a88489201626d491e812509ba16ea031c037182a03c45c182c1000e0d5c3c380f9183610fc0488c0f1256227c446870d14824bf40f5806317a203fc39b899b0fbe20246a881ef20162fe4255812500f20b8c7c5820f276d049617280c3061903fe01b8c1501e22e0c160800706ae1e1c52080f9183622dc0488c0f1256227c446870d25fa072c0ed8225137e34f464e8a7d12d222845dc8c6904023912031c89f05c2)) (q (ReplayFast.packedGroup 6 0x743d08c07001224244a889531276310c29793710bf6174c00682df00221c3c594401186c63e2c16f85c517ea31545c9877b0462072c86c80cd002230a430c8b750336010c1aa84510965004626285ef1c760fcc97881eb080500369b88005112a2fd4700888f18be4dcc1a48401067217bc6144009800a22546038e01111e317c02d8c55003a1e840069373004a2dd402482eb1726010c3bd8417068a30a42369157090200244f183ed197a2c9c46183f3034a240a004c1f51a7a330c1158db70566203c23186bb19ba230c4164007800e001444e888f175a25143d080de800f22e43ff8007128a1e842508432800f0014447800703b607845c880110c7200144478bf305ea3104387810f00ea242449a878d03b21e8c7608c6118a630d42c08c050a56002434385fb0c5628ec4f88693151e44747e08c2717ba08043df4011800e078c0f08005111e1cc4395803718a6207c0084037800a223c3ff8639000e078c39881310e5607845c882f518820024395873103c607843ff8011104600dc9fc81f728b100de16f83d905164bfc6d085590471004631c87ff22ea320c3e9914913a2213c0fb80830b360b5443a40098e7e31845f98bc703ea0cfc6ba89e11522448c61a86450491001e3ff802d0012001c5ab88e4800f00b4805854d03ae1ffc01680090e4a3b02002c007113e4bf4520888d000a22144408011183600dc60a87ff126a347c00482f90e7500de00392fd1482227c44680111836005c6078003000a0b8c172807905be2ee44408885006e304c4208771125600e45f2834300a6078403180890fbe023c3d58740811f303c495884107861a8410f408983c2303c809873b0f5612b45fc83c30d42402c8a48679114219540b28a7f061e37c41ba808916c9018e40787f5190600b2029c00725fa001416f8bb900722f941a182e117a23ff4520889f111a004460d8017181e24ac01b8c130ee22cdc5818b8327164f54160916313c627846b28d3d198627f45408d891b6e2b2412e8031102631ea01cc00725fa290444f888d0022016460d4011800e4bf400282df17720b845e880371826227c4468a41251e004460a8913102223b454889e100722e0c0f081d7006e304c00392fd000a0b7c5dc801118ea305440882e1251e244c4768a911b4e1d1c0fd874509762f444f0803917062a546f88a931c462a3c4f888e91102221c44f888d14822b1459b81d90f5630345fc930d00a62f944f98c0f07861a8434383a10cb209cc7d682c280a7204448988ed1522278421f83431c662bc406685e50bbd004600392fd000a0b7c5dc82e117a2220444280371826227c4468a410ffe0bd40de8639026a303c5c18be503b200e460689e10165001601b8007113e223452092fd00a61da40ec8c0d0022303c0028c1b0d0e245403183d907c62f445f28fc1152236d40478c150f4a1e8c5c183c32281023e01b8007113e014c0ec8c0d25fa290403183d917a2001460d83e317ca0fec1dc8011181e1a1c48a8fc1151e27ac1cb812f025a0e5454b89771522369c3b48c13111a2b1459b8b0310223cbc3a2874717060a540da87ab033a2fe2031c011181e001c0028c1b122a00dc44f805303b2303434387691826223452092fd00c6305440888eb15222a3c6d389f10e8e0254047895b01362f446f9938b140e04a498386550c5d026e003889f00c600140088a41111a014c01b8c130ed2306c60a8811181e24540ec8c0d0d0e23ac5488da70e8e1d1454a8df1151e27c45628b371f3a1954317862b1ba604b40978567090a2fe401a87ab1705025600388b91481018e0038a411172001c0088053113e22343d183c317f21e945c18c0f000a306c48a803703b2303452092fd0c7221a45f2865506ae37dc53b8a7513e2346c691908717a100160298007113e223452092fd116e018c047893500c600446078007113e014c3b4888d14824bf460a892b00b22f9400281e118d61eac1838c6d17f20f0c1ba88a116ca29fc6f88fd10579001600392fd1482227c446803700a60044031805917ca305445b81d918262e0c3de800517724e2c160809511ca026c33c84af0a9e028c183830d0e7614ec1c340a3982a0b043b481cb0e4e35c41c9409b800e0d1c0298769006e304c52092fd2612056c0e58225137e32744d28cbd17a20fcc50f40959012354439793b8811f23844718d510e5e4c2202cc939021d00160298037000e227c3de8c1500c6290445b801103b2223497e808f00b22f941ae83e7083e24e4002842b022211da02ccb830022303c003892b00c6014c3b4889f111a290497e8357058201643ef8d5110ae017453581431c6101660318007148222dc0088c0f006e227c02981d9181a223497e88e50caa025433c84af005a2e0c00383570022303c4958a41116e00dc44f805303b230343b48c13111a4bf45628b3703961c9c0ed8e450402302c63483690d0629dc53e8a7514fe37ec4f88d3d1986110c6f8862f1fc20a4c2b781d100b1025632a87692612017439381db16ca3914100852d1339023e45b880f0fea1c3c7ce87d50fa639142a784970a8215ec33c8083141e267c9844063800e290445b8011181e014c01b8c13113e223497e83b907b20f8c1f483eb20162f445f28d51125e018c407808f182a1c3c3e887d3141a153401693cf03c20bfc5c18f070656) (ReplayFast.packedGroup 6 0x2bc39a84ad00d900ce1b18f8b287601cc16f92c30612013c46c88d3006643646af811d02fa06ca019c0e3067a064c03c401b8002009c00682df06c61e3c3d4801b064201fc1cf88dd1146043a00dc00f00020d8c3c787a9003a006c1f58d51201616bc18280c10e7612b403c88b900b5006e2d782df060e03e406e81e303b601e445c816d1111003616f836307c6252468683e719e23a7c183878f0f4e076c97286248003001c420800106f200341f1894900f61ea469f80dd11c22204563811b0232078c0558182801b00340009453003623a4013800710824c645f38beb17c600142f3868b11d2003c0d68d4515221a4c2e484bb152a37c41bc8007113236ac707865717de3cfc5f48f8b284201ac31f400d803623a400781ad004e001c4209319000a003400e91731dfa2a4454a89e10d2637c401987a70f5235744c7866f278a2edc6d58657170e26946184033801e0004a298010801b0004007878f05da0042000c01b11d2009c007800710820014447925d008a003498c81ad00c61a2c6a28a91152a2a5c3498df112ee00cc7b9834b0b92413c8268b3f000212ec01b870d0f1e33f43b180af03d60ab416c80871b622d7434e819b198a0932043c78f066a38e46b081e11c26094428b8624806f006c0228007001e009c92e800d00c61a2c4748841263206b46a28a910d2617241d5834b13c2007410282ab098a2d745b180370f4e0ddc0f08af71d3603544428a4c80c723a40d6884126322fac2dc8bd500c6278425d8a9122e6002403ac80f19f901165dd800d001e2f4c00d8407000e009c60f891924ba23a44208005008a00748b98efd183a2a5432b8df103610116007870d0f1e22e43fa81d727f21cd4a2c847503ed006e0138007000a227400d870d0f1e01d41b182df079e0a44a1d84bd1266311404381170caa195c61c91930089021e16f878f0e1a0f3ca1d8933172a0d8c25e831100e639ac0cc8c39232615cc722407580361e3c3868027000e0014087894912663114937815306f2514c7c58c0900d62e5431f81991872464c15183a909120102035c70d03c20d3c6a888d922cd018e5b585b9177e279406b813680b73824361401b804e001c002801b021e00744848949126631149378c57030e054ca298c088037016c3d4801a80b7001c420800500b6252405d824080b70c4400e8027001e001c002810f121224cc5f08c45172a30e462b81870cae39ac0d08b7680a716fc085403999a6113201bce3909e1002648d8e10800f001444c8895111e22740038c591756312462d8009187e009e4a3810e8013001444a800718b62264624889d1756223c62c8009006e009c6194037801e000c032878f27f1009e34380368013001c002889518b622745d5888f18b222646248009001b252408740098012001444c8007189222745d5888f18b2225462d8b710bfe009c3c7801d1866195c0078bdb001a00de62e8933021d00d6452810e804f0014003889518b622745d5888f18b2003c44c8c4900220014003800916e217fc365889518b622745d5888f18b2003c5ed8899189200d462e8027006e4c6c5f8800d1f82066c32b8a91152a30cc3498df111761b942c38039218e0d8c6dc840a80731c349458dcb07523914205403786e64722013c007000a223c62c889d1756225462d800916e217fc01a8c5d001e2f6c44c8c4918a200746198657004e003434983e312922a44a1d827d080e2f1201ac00f17b624cc455943b1ab218545e28bf111fa3092013cb710d96003c5ed8c5d001a0dcc4a48dcb2876102a006d31b17e243dc7e040098d96001c002889518b622745d5888f18b2003c5ed889918920024484894912662fc462e8fc115222784349800d28a60056007801191723c32006c78f0f4e1ea46288c031d4a3bb401f8c248013001444e80071756225462d8899021e3122003c0051132223c0038c4b22be4e049ec8945001200343d68a4b1e12004455a8b6c802322644478c4b128a50ec00780fd004e0832006c00511324e048af888f18964f6400485491876003c4a28bff0bf600344358011081a186462782a916da008468a837307c600d447088e711022b1c1838165146619e400a806b03cd00d61f18173100e21b43238e82804f1fbc053402197da4c7c48e8b8c8023001444c888f1896457c4a2938110d62e2c006800918762ffc2fd93d90a92003c5eb8c2f16862c3c56a889d0602189478480fd06f2009409f8769188e4f1c6fe84c5145a28c469a89f1198618bc3158fad0e9204b4097856903e61d5c01a8995090600842e0400d800a22640048c3b17fe457c9c0888f1896251401389450796311c5e0800f17ae4f64617886b1ab614245c58bed1ac62db44f0841715223084891840d189d00268af80872701001e0028895111e001c62f8e0100b61e84004800d12a245ec4e085a50c36414c1b990c70355003600288951c02223c62f87a11a2a00349b98005112a310c0048e01111e317c02d801d186e31545fa80111276470c76c8a4b16ea38e45c98c2903ea035c75d85828023001444a800d001238044478c5f00b60074a298480801b001444a8c43001238044478c5f00b6007461b87a11f0e1714a1d807317ea179430a890912762dd4614927926e2066c2738a4714861a4c68d80bf1565002600288951c02223c62f805b18aa)))) (q (q (ReplayFast.packedGroup 6 0xd2012c001000a225460380251212005461485e90072000c9b8802b17be0034014870d00320ea402f92790dd24dcc31f84611d9d00e60128909005200140008895180e005461485e9001a00640038c370072017c621852f0d0642545238a430d26346c2e4856f0976033431f8cfd1abe0fcc47c919c8073001444a8001186e00944848c07000e2e4c3c48029002a30a42f4800d00322dd401a83630b8a08c431281cb127a25549b88bf5089a26fc68d8443233a444c5594035800a22545c98043000e1e242f493730c7e035c1a284bb0b9a28c451a86d31326014c27e4025800a22540008b9300521c346038015185217a40068019000e50ec45680251ab24dcc31f833516ea2fd425d80d719ca010c5188a3502aa264c0294029800a22540008015185200346038c55005250ec9b9802516ea012420b82eb172500a60028895003a30dc62a85e9000e24240379371127a310c297868320a100560068001000a2254603800710820ce4024801517ea00d40148b9306ee078410d8251008a0a046354029800e001444a8c550ee6007419c8b75043a00e401489c700c637c4621852f057900d600a800500022254006833900920064003884100d22e4c02b800300820d8c01a40698e1a0ddc0f0834f04a20a0c02240578e1a001444a8001002a2fd4603800d06722dd430180071082015c0318c431c9614bc2c982bd148e29242298e531c46022a031c61101cd015e0028895000200545fa800d06722dd41aa8c07000e1e2410e870d003208044209371083a01041b1863f0902138430892af136a072c22689bf1a36327471784d0808322c4456861112b100560028001112a301c006833916ea180c003884106e641bc5618c4324da4dc400a8c55008214bc2e98f3d148e290c7298d1b11d6203c67e8b45097607849178789172501060008005112a301c837800d06e62b0c00a8c5500ae01045c940578e1a0ce400c8257069d01060068373158600040028895180e41bc00a8c55003208043748035843a080431f84e1118a010200ac73f003a00d2006c001000a225460387690f1e1ea400680150052081c002889500021ea45c9878f18aa1da45fa8039137e33b40008769000a22543c78c550f522e4c5fa8039137e32745ba83550052015c1b182df0b5e4a2c100915080af001444a800117264dcc1f681f51b6e0c64170880f07e638bc6ec82008073001444a8b7506aa010c003844d1b12072c0f581f500e24dca014c005112a2dd45c9801d18aa001c42093711f1e00d48378bf5083a00a43a38db703d64dcc898836322ba0fcc0e5803911d900a60038841000a225462a801d006a41bc20e937119862a4c01482e1250100d69b880071082001444a8c430a5e49b402b402999862a4c5308313000a225462a800710823e3c9b88b9317ea107422688ed0396048a00ac00500022254603800d16ea180c3d48b930f1e31543b48007108230a420b84c526e60d8c16f85af2516436403f80cd01ee17340548a311112330c14d88bf1f1d0036002889500021e3c00e8c370f522e4c62a8769180e001c420800d185217a4262801514621a4c6618a4705361d2486a8f8f03d64dcc16e9131188614bc20f908917e900560028895003a30dc744802926e20b74621400d8f52013c3c7801d0002001444a8c55180e001c6e88909001a00549b9803520de400c621852f26e2015e2e98f26806b1c3c1dc8dd1121218641bc87a917261e3c62a8bf51e0e2f7c17083d7118e38bc91c820103b609ac67381dd055a1f5200ac6191ba20de43d4878f05be3754075827508de073491c90d9037e192497680970dee08242ee400d86f20034170830703b60804717400d86f2462c6e889090c321e3c00e8001000a225462a8c07000e210400680350e7600540f181db10fe220445f8ac7014a4dc4060806d00f214dc152849b12aa12ec99f403581923fb200acdd1121218641bc87a9009e1e3c00e8c55180e1cec0f181db28b208044fb88891c8a176c95782fd0d0214dc093806d0dee068c621852f07da42c46d5400da3161cb439892cd060e221c44082e3255e4d5c24485df0bb603a459a80128003001c0078001006a00543b4878f0f52003400e804f06f2374430c89091292251c49986491172015c7ce806309ee0992031c0c51f21015e38787f5117206b442083b920164d7c02b854d0a6e00b495781db040200da02bc7d30fb6203c129859715222a3c54989e113d6388c1d68395179e2f32022c1e120c9005600a80358002001c42087a728a6372c30a809f218e0d8c01984d5255e00d401bc8b904b500d610081db03ad00ce08385250bb61784040917c803718543d38db909ba3e7c2bb852480330064389945e801b003401a928a801b00d4387800104021e9c00780071082003445c888905ca01e400d89331146103c07a401b85ca009c00d82fb1466238a00dc30f00360fac6a888de804f1cbc17c88e080370c3c8058057095a1cea006c001040229e2000c02700020d8c16f800d2516006c3c787a70f5216bc03f90d90c4a03dc6c580a9013a22244698308803700041b1800d2516009c16f8007108250ec2e2862508d608c402681e30e1e02b403483eb0612006c061873300f2043410a401b8e6a02b425580c6801b009c000800d06c6006c7c58033018a03046a880790e22) (q (ReplayFast.packedGroup 6 0x3de47cf870f0f1e0362012c005113a00045d8800d1c022a5c0128ba5005e1e3c015880f1f3e45d4081402b800e001444e8001176200945d28919152e38044758687174600ac2798035973200245cd402f800e24644208005113a00747bc91331745009654b8a61001a000470080071082001444e894702be027c3088b990ed21e3c3d488af17523de499e800906ce2e6a00cc005113a00045d8800d1c02001c6b280191212246c48c8b9b174a3a7c0af809f0c222de45cc878f115e33c45d483351e362e5a00cc01b000a22740008bb1001a380400c8681004a2e943438ba30056019445d85b10f1e323c7864025801a00040128e00803700340008e01000a22742ff8603174a506c3d3809e803325dc002889d00022ec40068e01000e210400c8ba300560194279870d0f1e2e6c920809f152a2e946f8802f03362de437285932836372c00d82371a010066002889d0002003470080190cae00945d240198002380400c894900533a7c00a4019800200347008019004b251c04f87a9002900660008005113a2e6c5d8800d1c02001c4208ba503361b845228a4313e2346c31788eb11de4904094880f1ef20fcc45e809315ca0e645a2400d800238040038005113a2e840068b5b0bda00645bc8025174a00a445c8015121225244998b9b17620b040cd803512ee00bc8e28aff17460fec1dc8657023e2e6201aca4f152e1b849208657017a2e8a017cbb1123200ac2798b9917360b041fd8fe680532e84502868b00062ec2012c001003238044a380148033000470087a901be001444e8001174200345ad85ed1c02001c42089091292251c4998b9b174a2ec40cd8aeb0d162e5c00c801d1ef22e8c14c88ea801b00047008005113a00345bc87a9005e2e94174893317620094014402f928e1ed2014c005113a2e8400e8ba30d2a001c4208f7917520e0470086cb0bce24640778e0f019a506c0bd89491b250096002889d00022ec40068b7907021ea45d08e01000e2c3428c9079097a24244a385e517362e943458019172e067c0848657174600ac00840198e1a1ea41e78c7f05ce12ec34c9240801b03f4002889d00022e847008007043a00345cb8b15049e01cc5d28d5d2836164c3c48019176224643458e0f17521c343c78279097a083c5cd81e51e660b042448eb5101e0e9200cc0011c0208744998015805e011a006c21d000a22740008ba11c02001c188800d28361e2400a8bb1000622dc499801917521c343c78279007a02140e082d2803322740018ba3126622dc5d084c521aa297c4c3823d12e21a045d28ca1120633a440781fc802b001c0008005113a2e84006941b0f12210400a8ba9003a3de40b78ba2802b001444e80011742003410e8e01000e1c343c7827903d6005430f8ba50d1631c45cd837f097900563c780011c02001c002889d1ac20f1419a837f174a2e6c3458db0801b00047008007000a22743d38621002a2ec4006870d01ca2c341e28b9b066a2e942f3819f0d162a446d8869303d63872006c21d000e001444e8ba90eea003200ac9331ed90036002889d003a2e8c5d48311000e21047bc8695267a330c54988eb229e24645cd8f17174900060069453000a22540008015172600343d380070032372c30a833506e60d8c4558bf526e62424012806326e2100401480cd2302278454888ed101e20447cf8c54805310040038005112a00a44f08a9111de23b4340881106063152014c4011aea32f40f58cef18a9009600687a70032185445589090002372c1b19373000a22541b98bf5066a00540268b751726001c4208c43003600cc2ff819b18aa007425d877503ea14bc3a48a5914be298469a8df1062635943738d89063a161c08081bb0c0d00660008005112a2dd400a8b93001a1e9c0038841185217b400c8bf5004a310c725819b005250ec4ac8003186e139c3418a47149e1a4c4bb85cb22264712014c0071082392c002889518862fd45ba8c290bda4dcc1bd8003186e14bc2db4025800a22540008bf50bda00343d380071082186c2e280e726e64dc420e80d70802320470589e513c21a544c38a91186e17344768065097601d200cc001000a22545ba800d06e64a2c00c895513810066000800d0f4e0dcc5618005112a30a40038841188649b493c8001001a1e9c1b98ac326e210fc00285ed112a00545c9801926e60b7c0128a910d2617242e584bb019a43646af8cfd10664842012c00d0f4e00040038005112a351447583f3101e20448988d5f0e1e3154108906701da07fa00cc0050bda225458e8b51000e035c6b68345146a1a4c6b28a911e2a42ac65f831d11d610440f5880f13ae315200ac00d0f4e0004002889506ee078457b8d851d5e23dc6e5928b12122dd42f28c43185200545618df326e249e400c85cb0d262a446a293230e1e127a00cc0cd01ae4dcc63584651abd005600288951852310c2f28d8516ea2bdc4848377000e21045fa89590336000c2738c370a5e291c52286830d2627c46f485c90ade18ac9b984bb019a14ac16f8c6b1abe18ec6f288f911f615c4128851d0b09003600080071082003400a80290e1a00640c8837703c241e470989b509123ad4012805f006a20c44ac40358e1a04141a7402583220124312895500d10066014870d000a225400080151852003400c8c0700720ea40128b750dd2) (ReplayFast.packedGroup 6 0xb04783881100f22f1c00480e3152e04844bb818f08b50006000915f270222e40068947003500360008005113200545f6800d17fe4e048af800f17ae001c61d89310046311c00e8c2f0a92006462782a91a462a4454a89e10d2637c40108b6d0c4200946b187b314ca012c18085e71d1239f47734025800a2264000938122be003c00a8c3b004600742a48007001a2ffc00c8c4f055200845b68c2f17ae2fb44988d23151e27c4317812f025a2a446d38c471082051c5a18ad5007e3614286830117161d1c40d82c8804322642ff80208033311c5f68c3b126222e40078bd7108224cc4fa8af7171625748ea801916da0ee44708e930ffa05947418363054e13646b14023802a001444c8001001a2ffc9c0915f001e009462780031266008a012c0050002226461d800d17fe4e041768b6d0bfe1c543cd915f117200545f6800f000e2104012836305be1714444861522d6498c2a48020804b2db43cd8c3b17822bac610861509ba34b4026803280471e6c1768f0f1ece50ec2f28f09004500665f68c3b12622e2c4208c4723aa3c1c5b68669178217fc0cd8a011b1637c430a8f090dc100560028899000200345ff938122be25241f18f03014e3a4c3fe8076801b0004002889922be001c00a801917da0034627891907ca30ea006c00122be4e04002889900322fb41f18373002a242400684ef213e2b0c1f28e930c4a029406281a321060b941224019802a2424000938122be001c0028899123624c46278c3b116e006a00ac0050002003418085e909de4e048af80071082226400a8c4f000624cc617801918763c242a4859320a21b747fc8a47148a29240c8869313e2388c5c5896b0b9218ac25d852b004a2fb450d80610fbe203c2ec40258002457c45b9381001e123c3fe81b880330004002889922be00641f28bec803300040028899002a313c8af80190d02328440788b72702121c3ef82dd16da24cc006830109de003c5eb8007004a311c26287730e8a297c6d3898714d6339425c8bc117160144a1d4025901e240c4208191071e2e2c4b590351aae2f0453589e119a90066000938105ba457c4998005001a0c042f4800f1132073c45780b71159005600080051132006461788b30002457c0028899003230bc45d9381001e005498f8bed000e003418085e91c1a2f5c5a18b0f15aa30ec93185931a8a00945488a8f15262a5454b86610cca1a4c4f58e231be225dc7e986e5032a33ac01483bd08962b7440c822080530e5c1ca8f81026626bc4d8896704aa25b200cc005113200049c0915f001e005498f8007001a0c042f4862900de2a746238a95152e37c400c8c3b0a92425200cc977000a2264000938122be003c98f8bed17ae001c4a381911716257400c83b920b6115c5e08355049e2db200cc00122be251c04c4015800a000400683010bd222649c0915f000e25248718c2f00de311c03e8d5b07ca457c9c083e309de18948418e92801b13bc000938122be001c420800511320034627801906e641bc1f189491e8a30ec48c801506a630bc45d896f12e6238c997884e8033000400288992702457c00c8c3b128e22e400d4019800e00040028899001a313c5f6891b2702457c007931f09de2f5c42086cb0b2617ec00a8019185e22ec2d8802b0caa198433280291f822a4c54a8a971c4637c44bb86e503362db419c803f01961da45e08b8b12ba342c19f884300c100a6000915f1176001c002889917da246c9c0800f263e2f5c5a18b0f15aa1a0434786910052354c67588ed02522a3c54989eb1c460e5c69b88588057001444c80012702457c0078bd7001a313c5f680071236164c2fd8019185e16c442084ef002a4c7c0128681005223b45498a951c4637c403082bd1716032c5b640299176203c38a90f31d8a38647e3853f00f100962618fc08033348c343865709850056365801d055215240bc400d8002001444c800d17da13bc9c0915f126637449058b6d116e003c40289f5188e195400a8bc1054e006461d801b890e0624144809880330d0400387730002001444c938122be003c5eb8b43161e2b542c9893103360af45238a4f13c2394c6d3897719660c6422e84590576034c06781f9077e06743a284f91026128c6754015902a28844e68012801b00048af88b7270201ec3b480b48003001c4208005113a0004700800d003224cc00d8ba50052005200dc933013e184402a87a702d5005600080191c0224cc00688050002001444e8b9b000e24c400c80031746195c00a8b5b00363804499800d175200947488b7906aa1804a0d87a71aa90096002889d00022ea45cd8007126200640018ba30cae00545ad801b1c0224cc0068b97216e112430a941b0c020ba45bc40158002380400c8933169e005200cc00d00023804002889d004a359400c8b5b0c320e6c5bc8979173600ac5d2894702be093c6798b99172e26945d4402b800e001444e8001176224640178a931c4600ac006802500322d6c30c839b16f23594030941b00e63f3c5cb8335080246040688cbd019a07ac6778ba8805f00ac0068005113a0004012801916b618645d88007006a2e9448c802f11da35841bf8b1508022e6a01ac02b000a2274000802500322d6c5d8800d1c02001c4a3815f1e8a00d2015c00d000a2274000802500322d6c30c839b176238040038841101e))) (q (q (ReplayFast.packedGroup 6 0x256ca10400b80020014447800918822c645708b4d113a2eb4682888d000e21040e581e103c62e440068bdd001e000c61a85810022004c6138c690d06002c39f870d002e2f1c00d92f517e637a41fa833f003230143c884eb029a007464e8443136625a418d85c90c5607b406d8a10803b0cfc1fa82c1148626fc4fc8ee703a2162c2c8808d12fa321c01881f10445006e38688b703c20f8c49c907b227a23848f781b71aa21cbc1e4816127ee11e200bc0011a0a003c45b8005111e22745d6801719ea0014447889d00022eb416f888d00161c340048c41001e000c61a8013184e1a0c63480110b0200345ee81e11722078c682800710824bd45f982c1003230143c884eb07d601745b9819b0dc2291452789f112ee18bc57f838d1fcd00668448a6d00c1005e000842f1a09002e0008005111e0024620800f000630d40098c270d0631a40088d05116e22745d6888d03c22e440038c53002e1dd46fe82df180a00640058d510e521cbc399805d1c8a013431390248033001444780010026309c62980091882003c0018c350d06004444e8bad111a07845c880070eea31a46fd84c90996005c16f8581001a2f740ed8b1915c22d34682884107c60bfc97a8bf321b203342b78a2d14621a4c4f88cc3148e18bc7f0874703a204bc4b1885080170004002888f0012004c6348011184e22745d6888d03c22e440038c530eea31040078003186a1a0c6fe8c051bf6132426584bb002e0b7c2c08d05116e076c0e58ae1169a2384472890912722fcc16080190cf201745b9819b06aa1b8452384530d2608942e5800b1925006616f85590aaa46fc1b0830921b2044c08a852080270004682888d000a223c44e8bad03b60804009801705be00da00bc005111e000444e8bad111a07845c8800718a61dd4008800f1a0a00345ee8bc71b6e29846b28f6500b22fca009c001111a0014447889d175a076c10080111a0a003c45b8003001a2f740f08b9103960024620800702fe391c17282f705f20bf45e3807924423f743b487310e5e1e4401384e911ca301402789091272153c5f9867907ea0cfc030816114d6114c4f0844d063638145b94011901e0004682800f116e000c002888f001a2f7444e8bad111a07845c881db03c6072c00387f50e1e043ca2c87d5121224e41298a0d220609b45f98083058207dc39a876900222f1c19f8fa107723e742a790b902ee314ca288f6480233914178820120bd003e0068001111a0014447889d175a076c0f18009188234140038c611232003c407881118a61c3445c87f518de51643ea8c350b0214ac13686870c56020c4f881f7148a131c6d58c04801f001c0008005111e00246208c611232003444e8bad1a0a223445c87f50e1e31bca2c8c350b0214ac14b400d8002223468287f5000a223c44e8001175a0b8468283d9117a223407081e11722076c0f181cb0012001c420828b0e1e00345f9895b0582003c0ad806d0ab2153c39a8769172226a43ed87d32346203c418883718a6432c009839303020ccc5e3400f8002001c4208d05000a223c44e8bad111a0384004800d12b62fcc38781e30516213c61a865505c20f6445e81e11722076c6208ae1169a287c6c3840507e623e42168bc7036e004c44487d3067e1584100852b0a9e42e46138c6902ee1a0c629862b13e20b6a006c005111e001c000888d1a0a22745d6800901c21c3c0f1828b109e30d432a890905c20f6445e81e11722310449c8c610d0e003450f83f308d223bc1848a91152a05946d38df100da36ac2ac854f180a1cd43e987910ed2203c6298db7140e2f1a006c001000a223c0048c411a0a22745d6828b109e30d43438655111a038448488bd0252056c317806d13e2153c5478d7111d50026002888f000222745d68d05111a005c630800711721fd4387810f07ca24245f9800d1f3a19ac37c86eb047e19cc61a826f03c602bc7aa8769001e00445ee800917220d3c3d58c53180a12c40b7848d0912176c61340119bde098c2be81f68013001c1608005111e00045708b4d113222541fd8009151e2a4c4f58e231aae216c2a287eb14c626241df812b072d003e387880f10222c046298791259900360008005111e34141f28bf3113a2eb4446810f12121c3c45c801718c2001c1dc83d907d62f741fd800d16e6003c5c882c106aa115c4fd89f913d6346c1ca8e1104a6203c656400f800a223c000889d175a34141ec8bdd07f60ee4446870f0fea22e400381e1069e404c0168c530f560062006c001000a223c68283e517e622745d6888d002e31841ec8bdd07f6043c46d83eb0772242438787f51172001c006800f178e00445c881e106ea01ac0168c5300334b3440887db0012094c7a3401187720b0482d8fa113f2094c68d8cad101e3842007c001111a3414002888f113a2eb41ec8007002e3184087890907ca2fcc46d800d00220fa438787f5117221041b0800f18a60d3c723816d002a080403c80c101c61bfa00ac70f1172076c8dc828d04ea016a007c005111e22740008bad06c20b7c4468d0507b2001c00b8c61021e24241f28bf311b600340088c0517ba0fec80588b910821cfc53d87bd097613149278c27095a1b6c3098201267500361ec8bdd07f6402c1f583e907721c3c3fa861d09d612bc2cf803b0f2200b42af8b9118a6076c17f83050a6e) (ReplayFast.packedGroup 4 0xfe41de83bf1de200440ba4017800a223c000800710822234682889d175a0024007800b05be0c341838361028602c4001858113fa279c2e08011893a0042009c0e11b0e256a008c001111a3414005802c801f001c4208001111a3414002888f113a2eb400480030016003c6a88011002600b404886171549004e6a8888511021cec27b88e480230004682888d001e35440058005111e22745d6900b0026004444282e305ca03c439d4013800222e46824011800222343878005111e00040088c27178e2fcc44e8bad1a0a0f645ee83f52016150c1dc8007111a00240058841000616040078d5125ea310439d8737111212742578769040230140098b73002e2e44160833f1f42416c12989fd039227842664017800a00044478009188217ec003859310822234682889d175a000c2c08bf325ea002c10e914d016217045118a29003e349c71182bf072a09c442e401383360d040e94011800200144478bc717e622745d68d0507b22f7480583e9077222340078d51000e2104004800325ea002c2e1900f00221c348c78c5301823c1c8a68b90802300044468005111e22745d680071082341400480030016170c02d873b0a9a449a007c001000a223c4468d05113a2eb400583eb024a463c006c3eb00ce1fd47ce802d26120b8c05040038006)) (q (ReplayFast.packedGroup 3 0xf8c0058009111a001c4428f9d051a003433c400780023414002888f113a2eb400183e30016002444688b90fea1c3c016828d0121000e0008005111e2234682889d175a003c16f80070012002c42080030b0200441f58d512016005462092f517e630d41dc8b7300262e441af8269006d005697780c1231e1cec39b84af095a005403c4013858217fc0cd8aff140237c415e86e1180a1a0434184af184e1cec39e88830a16463a008c005111e22740008bad001e0b7c00480071082223468280030b022fcc97a800b18822c645708c6b061a0c1c5c880b1066a0d841608b73028650cc0cd801317ba005c8e2845f056e) (ReplayFast.packedGroup 1 0x8d05001622340168001111a34140038005111e22745d6800307c612bc25689d11f39001e0008d05000a223c44e8bad0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1095566 : (runProg 6 (evenMask 217) (s1095566,get4 s1095566 0) p1095566).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  intro h58 h106 h117 h123
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1095566 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2791,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z926,Z3618,Z926,Z926⟩,⟨Z1541,Z4107,Z1541,Z1541⟩,Z2237⟩,⟨⟨(R u71 Z312 71),(R u121 Z2941 121),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1097 70),Z3864,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u1 Z1644 1),Z2382⟩,⟨⟨Z529,(R Z3259 u123 123),Z529,Z529⟩,⟨Z1307,Z3956,Z1307,Z1307⟩,Z1825,Z2482⟩,⟨⟨(R u71 Z723 71),Z3372,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1421,Z4036,Z1421,Z1421⟩,(R u71 Z2003 71),Z2662⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u117 Z2834 117),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z958,Z3689,Z958,Z958⟩,⟨Z1569,Z4125,Z1569,Z1569⟩,Z2269⟩,⟨⟨(R u65 Z402 65),(R Z3077 u59 59),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u71 Z1144 71),Z3899,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1696,Z2410⟩,⟨⟨Z576,Z3276,Z576,Z576⟩,⟨Z1351,Z3977,Z1351,Z1351⟩,Z1847,(R Z2564 u49 49)⟩,⟨⟨Z766,Z3433,Z766,Z766⟩,⟨Z1459,Z4053,Z1459,Z1459⟩,Z2049,Z2684⟩⟩,⟨⟨⟨Z141,Z2859,Z141,Z141⟩,⟨Z993,Z3756,Z993,Z993⟩,⟨Z1589,Z4144,Z1589,Z1589⟩,Z2313⟩,⟨⟨Z450,(R u121 Z3143 121),Z450,Z450⟩,⟨Z1181,Z3915,Z1181,Z1181⟩,Z1751,Z2430⟩,⟨⟨Z619,Z3299,Z619,Z619⟩,⟨Z1381,Z4000,Z1381,Z1381⟩,(R Z1900 u69 69),Z2601⟩,⟨⟨(R u65 Z832 65),Z3509,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1485,Z4070,Z1485,Z1485⟩,(R Z2139 u41 41),(R u117 Z2729 117)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2887,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u117 Z1037 117),Z3792,(R u117 Z1037 117),(R u117 Z1037 117)⟩,⟨Z1614,Z4166,Z1614,Z1614⟩,Z2340⟩,⟨⟨Z501,(R Z3206 u122 122),Z501,Z501⟩,⟨(R u121 Z1249 121),Z3933,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1786,Z2458⟩,⟨⟨(R u70 Z674 70),Z3318,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1404,Z4019,Z1404,Z1404⟩,Z1958,Z2643⟩,⟨⟨Z886,Z3575,Z886,Z886⟩,⟨Z1519,Z4089,Z1519,Z1519⟩,(R Z2221 u123 123),Z2764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2796,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z933,Z3641,Z933,Z933⟩,⟨Z1549,Z4112,Z1549,Z1549⟩,Z2241⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1103 70),Z3875,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u65 Z1670 65),Z2387⟩,⟨⟨Z550,Z3264,Z550,Z550⟩,⟨(R Z1318 u122 122),Z3960,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1831,Z2486⟩,⟨⟨(R u71 Z730 71),Z3378,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1427,Z4040,Z1427,Z1427⟩,Z2016,Z2666⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2838,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z975,Z3712,Z975,Z975⟩,⟨Z1573,Z4130,Z1573,Z1573⟩,Z2276⟩,⟨⟨(R u65 Z409 65),Z3098,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u71 Z1152 71),Z3903,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1718,Z2414⟩,⟨⟨Z580,Z3280,Z580,Z580⟩,⟨Z1369,Z3983,Z1369,Z1369⟩,Z1851,Z2574⟩,⟨⟨Z784,Z3439,Z784,Z784⟩,⟨Z1466,Z4057,Z1466,Z1466⟩,Z2060,Z2688⟩⟩,⟨⟨⟨Z164,Z2865,Z164,Z164⟩,⟨Z999,Z3761,Z999,Z999⟩,⟨Z1598,Z4149,Z1598,Z1598⟩,Z2323⟩,⟨⟨(R Z472 u106 106),(R u121 Z3150 121),(R Z472 u106 106),(R Z472 u106 106)⟩,⟨Z1194,Z3919,Z1194,Z1194⟩,Z1760,Z2434⟩,⟨⟨(R Z628 u69 69),Z3303,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1385,Z4004,Z1385,Z1385⟩,(R u6 Z1925 6),(R (R Z2618 u49 49) u59 59)⟩,⟨⟨Z840,Z3515,Z840,Z840⟩,⟨Z1494,Z4075,Z1494,Z1494⟩,(R (R Z2191 u41 41) u59 59),(R u117 Z2736 117)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2896,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u117 Z1045 117),Z3826,(R u117 Z1045 117),(R u117 Z1045 117)⟩,Z1620,Z2357⟩,⟨⟨Z507,Z3211,Z507,Z507⟩,⟨(R u121 Z1257 121),Z3937,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1796,Z2462⟩,⟨⟨Z682,Z3322,Z682,Z682⟩,⟨Z1409,Z4023,Z1409,Z1409⟩,(R u7 Z1974 7),Z2647⟩,⟨⟨Z897,Z3589,Z897,Z897⟩,⟨Z1525,Z4093,Z1525,Z1525⟩,Z2225,Z2768⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2811,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z942,Z3651,Z942,Z942⟩,⟨Z1558,(R Z4116 u106 106),Z1558,Z1558⟩,Z2255⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u58 (R u57 Z2950 57) 58),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1118 7),Z3883,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u65 Z1679 65),Z2392⟩,⟨⟨Z554,Z3268,Z554,Z554⟩,⟨Z1322,Z3966,Z1322,Z1322⟩,Z1836,(R u121 Z2522 121)⟩,⟨⟨Z745,Z3385,Z745,Z745⟩,⟨Z1442,Z4045,Z1442,Z1442⟩,Z2025,Z2676⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u117 Z2843 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z980,Z3721,Z980,Z980⟩,⟨Z1579,Z4134,Z1579,Z1579⟩,(R (R Z2302 u41 41) u61 61)⟩,⟨⟨Z421,(R (R Z3102 u122 122) u123 123),Z421,Z421⟩,⟨Z1158,Z3907,Z1158,Z1158⟩,(R Z1741 u106 106),Z2419⟩,⟨⟨(R Z601 u5 5),Z3284,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1373 u123 123),Z3988,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z1880,Z2583⟩,⟨⟨Z790,Z3446,Z790,Z790⟩,⟨Z1477,Z4062,Z1477,Z1477⟩,(R u121 Z2102 121),Z2692⟩⟩,⟨⟨⟨Z190,Z2875,Z190,Z190⟩,⟨Z1003,Z3775,Z1003,Z1003⟩,⟨Z1604,Z4154,Z1604,Z1604⟩,Z2327⟩,⟨⟨Z478,Z3187,Z478,Z478⟩,⟨Z1204,Z3923,Z1204,Z1204⟩,Z1772,Z2444⟩,⟨⟨(R u6 Z648 6),Z3307,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1389,Z4011,Z1389,Z1389⟩,(R u70 Z1941 70),Z2626⟩,⟨⟨Z872,Z3540,Z872,Z872⟩,⟨Z1510,(R Z4079 u106 106),Z1510,Z1510⟩,Z2200,(R u117 Z2745 117)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2906,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1067 6),Z3831,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1630,Z2365⟩,⟨⟨Z516,(R Z3235 u61 61),Z516,Z516⟩,⟨Z1263,Z3942,Z1263,Z1263⟩,Z1800,Z2468⟩,⟨⟨(R u7 Z694 7),Z3333,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1413,Z4028,Z1413,Z1413⟩,(R u71 Z1988 71),Z2652⟩,⟨⟨Z903,Z3596,Z903,Z903⟩,⟨Z1533,Z4098,Z1533,Z1533⟩,Z2229,(R u117 Z2782 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2815,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z949,Z3656,Z949,Z949⟩,⟨Z1564,(R Z4121 u106 106),Z1564,Z1564⟩,Z2259⟩,⟨⟨Z368,(R u58 (R u57 Z2954 57) 58),Z368,Z368⟩,⟨(R u7 Z1129 7),Z3895,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u65 Z1685 65),Z2396⟩,⟨⟨Z566,Z3272,Z566,Z566⟩,⟨(R (R Z1344 u25 25) u59 59),Z3973,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,Z1841,(R u121 Z2529 121)⟩,⟨⟨Z755,Z3424,Z755,Z755⟩,⟨(R (R Z1454 u25 25) u61 61),Z4049,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,Z2042,Z2680⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u117 Z2847 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z987,Z3735,Z987,Z987⟩,⟨Z1584,Z4139,Z1584,Z1584⟩,Z2306⟩,⟨⟨Z434,(R u121 (R u117 Z3136 117) 121),Z434,Z434⟩,⟨Z1170,Z3911,Z1170,Z1170⟩,(R Z1745 u106 106),Z2424⟩,⟨⟨Z612,Z3294,Z612,Z612⟩,⟨Z1377,(R Z3994 u106 106),Z1377,Z1377⟩,(R u117 Z1886 117),(R Z2591 u122 122)⟩,⟨⟨(R u65 Z824 65),Z3472,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1481,(R Z4066 u106 106),Z1481,Z1481⟩,(R u121 Z2109 121),Z2696⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2883,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3786,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,⟨Z1610,Z4162,Z1610,Z1610⟩,Z2331⟩,⟨⟨Z486,Z3199,Z486,Z486⟩,⟨Z1213,Z3927,Z1213,Z1213⟩,Z1777,Z2453⟩,⟨⟨(R u70 Z667 70),Z3314,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1394,Z4015,Z1394,Z1394⟩,(R u70 Z1949 70),Z2636⟩,⟨⟨Z878,Z3564,Z878,Z878⟩,⟨Z1514,Z4084,Z1514,Z1514⟩,Z2214,(R u117 Z2750 117)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z2910,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1089 70),Z3860,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1637,(R Z2377 u106 106)⟩,⟨⟨Z525,Z3246,Z525,Z525⟩,⟨Z1300,Z3948,Z1300,Z1300⟩,Z1820,Z2473⟩,⟨⟨Z709,Z3341,Z709,Z709⟩,⟨Z1417,Z4032,Z1417,Z1417⟩,(R u71 Z1997 71),Z2656⟩,⟨⟨Z913,Z3614,Z913,Z913⟩,⟨Z1537,(R Z4102 u106 106),Z1537,Z1537⟩,Z2233,(R u117 Z2786 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2792,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z928,Z3619,Z928,Z928⟩,⟨Z1543,Z4109,Z1543,Z1543⟩,Z2238⟩,⟨⟨(R u71 Z313 71),(R u121 Z2942 121),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1099 70),Z3866,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u1 Z1647 1),Z2383⟩,⟨⟨Z533,(R Z3260 u123 123),Z533,Z533⟩,⟨Z1309,(R Z3957 u106 106),Z1309,Z1309⟩,Z1826,Z2483⟩,⟨⟨(R u71 Z726 71),Z3373,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1422,(R Z4037 u106 106),Z1422,Z1422⟩,(R u71 Z2004 71),Z2663⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u117 Z2835 117),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z972,Z3707,Z972,Z972⟩,⟨Z1570,Z4126,Z1570,Z1570⟩,(R Z2270 u106 106)⟩,⟨⟨(R u65 Z403 65),Z3095,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u71 Z1146 71),Z3900,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1704,Z2411⟩,⟨⟨Z577,Z3277,Z577,Z577⟩,⟨Z1354,Z3978,Z1354,Z1354⟩,Z1848,Z2568⟩,⟨⟨Z777,Z3434,Z777,Z777⟩,⟨Z1460,Z4054,Z1460,Z1460⟩,Z2051,Z2685⟩⟩,⟨⟨⟨Z161,Z2861,Z161,Z161⟩,⟨Z994,Z3758,Z994,Z994⟩,⟨Z1591,Z4145,Z1591,Z1591⟩,Z2315⟩,⟨⟨Z453,(R u121 Z3144 121),Z453,Z453⟩,⟨Z1184,Z3916,Z1184,Z1184⟩,Z1752,Z2431⟩,⟨⟨Z622,Z3300,Z622,Z622⟩,⟨Z1382,Z4001,Z1382,Z1382⟩,Z1905,Z2613⟩,⟨⟨(R u65 Z834 65),Z3510,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1488,Z4071,Z1488,Z1488⟩,Z2170,(R u117 Z2730 117)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2888,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u117 Z1039 117),Z3816,(R u117 Z1039 117),(R u117 Z1039 117)⟩,⟨Z1615,Z4167,Z1615,Z1615⟩,Z2341⟩,⟨⟨Z503,(R Z3207 u122 122),Z503,Z503⟩,⟨(R u121 Z1251 121),Z3934,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1789,Z2459⟩,⟨⟨(R u70 Z676 70),Z3319,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1405,Z4020,Z1405,Z1405⟩,(R u7 Z1962 7),(R Z2644 u123 123)⟩,⟨⟨Z889,Z3577,Z889,Z889⟩,⟨Z1520,Z4090,Z1520,Z1520⟩,(R Z2222 u123 123),Z2765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2797,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z935,Z3644,Z935,Z935⟩,⟨Z1550,(R Z4113 u106 106),Z1550,Z1550⟩,Z2242⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u58 (R u57 Z2947 57) 58),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1105,Z3880,Z1105,Z1105⟩,(R u65 Z1673 65),Z2388⟩,⟨⟨Z551,Z3265,Z551,Z551⟩,⟨(R Z1319 u122 122),Z3962,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1833,Z2487⟩,⟨⟨(R u71 Z732 71),Z3380,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1428,Z4041,Z1428,Z1428⟩,Z2019,Z2667⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2839,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z976,Z3716,Z976,Z976⟩,⟨Z1575,Z4131,Z1575,Z1575⟩,(R (R Z2297 u41 41) u61 61)⟩,⟨⟨(R u65 Z411 65),(R (R Z3099 u122 122) u123 123),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1153 71),Z3904,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1722,Z2415⟩,⟨⟨Z590,Z3281,Z590,Z590⟩,⟨(R Z1370 u123 123),Z3984,(R Z1370 u123 123),(R Z1370 u123 123)⟩,Z1852,Z2577⟩,⟨⟨Z786,Z3441,Z786,Z786⟩,⟨Z1468,Z4059,Z1468,Z1468⟩,Z2061,Z2689⟩⟩,⟨⟨⟨Z187,Z2866,Z187,Z187⟩,⟨Z1000,Z3762,Z1000,Z1000⟩,⟨Z1599,Z4150,Z1599,Z1599⟩,Z2324⟩,⟨⟨(R Z473 u106 106),Z3158,(R Z473 u106 106),(R Z473 u106 106)⟩,⟨Z1196,Z3920,Z1196,Z1196⟩,Z1763,Z2435⟩,⟨⟨(R Z632 u69 69),Z3304,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1386,Z4008,Z1386,Z1386⟩,(R u70 Z1935 70),(R Z2619 u59 59)⟩,⟨⟨Z845,Z3517,Z845,Z845⟩,⟨Z1505,Z4076,Z1505,Z1505⟩,(R (R Z2193 u41 41) u59 59),(R u117 Z2738 117)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2897,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u117 Z1048 117),Z3828,(R u117 Z1048 117),(R u117 Z1048 117)⟩,Z1621,Z2358⟩,⟨⟨Z510,(R (R Z3232 u59 59) u61 61),Z510,Z510⟩,⟨(R u121 Z1258 121),Z3938,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1797,Z2464⟩,⟨⟨Z686,Z3324,Z686,Z686⟩,⟨Z1410,Z4024,Z1410,Z1410⟩,(R u7 Z1976 7),Z2648⟩,⟨⟨Z898,Z3591,Z898,Z898⟩,⟨Z1526,Z4094,Z1526,Z1526⟩,Z2226,(R Z2778 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2812,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z945,Z3652,Z945,Z945⟩,⟨Z1561,(R Z4117 u106 106),Z1561,Z1561⟩,Z2256⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u58 (R u57 Z2951 57) 58),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1120 7),Z3884,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u65 Z1681 65),Z2393⟩,⟨⟨Z555,Z3269,Z555,Z555⟩,⟨Z1328,Z3967,Z1328,Z1328⟩,Z1837,(R u121 Z2523 121)⟩,⟨⟨Z746,Z3386,Z746,Z746⟩,⟨(R Z1449 u25 25),Z4046,(R Z1449 u25 25),(R Z1449 u25 25)⟩,Z2028,Z2677⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u117 Z2844 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z981,Z3722,Z981,Z981⟩,⟨Z1581,Z4136,Z1581,Z1581⟩,Z2303⟩,⟨⟨Z424,(R Z3103 u123 123),Z424,Z424⟩,⟨Z1163,Z3908,Z1163,Z1163⟩,Z1742,Z2420⟩,⟨⟨(R Z602 u5 5),Z3291,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1374 u123 123),Z3990,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u117 Z1881 117),Z2586⟩,⟨⟨Z791,Z3467,Z791,Z791⟩,⟨Z1478,Z4063,Z1478,Z1478⟩,(R u121 Z2104 121),Z2693⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2878,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1004,Z3776,Z1004,Z1004⟩,⟨Z1607,Z4155,Z1607,Z1607⟩,Z2328⟩,⟨⟨Z480,Z3188,Z480,Z480⟩,⟨Z1207,Z3924,Z1207,Z1207⟩,Z1773,Z2445⟩,⟨⟨(R u6 Z650 6),Z3308,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1390,Z4012,Z1390,Z1390⟩,(R u70 Z1944 70),Z2627⟩,⟨⟨Z873,Z3545,Z873,Z873⟩,⟨Z1511,Z4080,Z1511,Z1511⟩,Z2201,(R u117 Z2747 117)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z2907,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1073 6),Z3854,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1634,Z2369⟩,⟨⟨Z519,(R Z3236 u59 59),Z519,Z519⟩,⟨Z1269,Z3944,Z1269,Z1269⟩,Z1801,Z2469⟩,⟨⟨(R u7 Z697 7),Z3335,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1414,Z4029,Z1414,Z1414⟩,(R u71 Z1991 71),Z2653⟩,⟨⟨Z905,Z3598,Z905,Z905⟩,⟨Z1534,Z4099,Z1534,Z1534⟩,Z2230,(R u117 Z2783 117)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2823,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z950,Z3658,Z950,Z950⟩,⟨Z1565,(R Z4122 u106 106),Z1565,Z1565⟩,Z2266⟩,⟨⟨(R u1 Z379 1),(R u58 (R u57 Z2955 57) 58),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1132,Z3896,Z1132,Z1132⟩,Z1687,Z2399⟩,⟨⟨Z569,Z3273,Z569,Z569⟩,⟨(R (R Z1345 u25 25) u59 59),Z3974,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,Z1842,(R u121 (R u117 Z2531 117) 121)⟩,⟨⟨Z758,Z3425,Z758,Z758⟩,⟨Z1455,Z4050,Z1455,Z1455⟩,Z2043,Z2681⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2849,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z990,Z3737,Z990,Z990⟩,⟨Z1585,Z4140,Z1585,Z1585⟩,Z2307⟩,⟨⟨Z437,(R u121 Z3137 121),Z437,Z437⟩,⟨Z1172,Z3912,Z1172,Z1172⟩,Z1746,Z2425⟩,⟨⟨Z613,Z3295,Z613,Z613⟩,⟨Z1378,Z3996,Z1378,Z1378⟩,Z1889,(R Z2592 u122 122)⟩,⟨⟨(R u65 Z826 65),Z3500,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1482,Z4067,Z1482,Z1482⟩,(R Z2112 u106 106),Z2697⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2884,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R (R Z1029 u5 5) u53 53),Z3787,(R (R Z1029 u5 5) u53 53),(R (R Z1029 u5 5) u53 53)⟩,⟨Z1611,Z4163,Z1611,Z1611⟩,Z2332⟩,⟨⟨Z490,Z3200,Z490,Z490⟩,⟨Z1214,Z3928,Z1214,Z1214⟩,Z1778,Z2455⟩,⟨⟨(R u70 Z668 70),Z3315,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1395,Z4016,Z1395,Z1395⟩,(R u70 Z1950 70),Z2639⟩,⟨⟨Z880,Z3566,Z880,Z880⟩,⟨Z1516,Z4086,Z1516,Z1516⟩,(R Z2217 u123 123),(R u117 Z2751 117)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z2911,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1091 70),Z3861,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1638,(R Z2378 u106 106)⟩,⟨⟨Z526,Z3247,Z526,Z526⟩,⟨Z1301,Z3950,Z1301,Z1301⟩,Z1821,Z2474⟩,⟨⟨(R u71 Z714 71),Z3351,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1418,Z4033,Z1418,Z1418⟩,(R u71 Z1999 71),Z2657⟩,⟨⟨Z916,Z3615,Z916,Z916⟩,⟨Z1538,Z4103,Z1538,Z1538⟩,Z2234,(R u117 Z2787 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2793,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z929,Z3620,Z929,Z929⟩,⟨Z1544,Z4110,Z1544,Z1544⟩,Z2239⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u121 Z2943 121),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1100 70),Z3868,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u1 Z1653 1),Z2384⟩,⟨⟨Z534,(R Z3262 u123 123),Z534,Z534⟩,⟨Z1312,(R Z3958 u106 106),Z1312,Z1312⟩,Z1827,Z2484⟩,⟨⟨(R u71 Z727 71),Z3375,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1423,Z4038,Z1423,Z1423⟩,Z2005,Z2664⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u117 Z2836 117),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z973,Z3708,Z973,Z973⟩,⟨Z1571,Z4128,Z1571,Z1571⟩,(R Z2271 u106 106)⟩,⟨⟨(R u65 Z405 65),Z3096,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1148 71),Z3901,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1705,Z2412⟩,⟨⟨Z578,Z3278,Z578,Z578⟩,⟨Z1356,Z3980,Z1356,Z1356⟩,Z1849,Z2570⟩,⟨⟨Z778,Z3436,Z778,Z778⟩,⟨Z1462,Z4055,Z1462,Z1462⟩,Z2054,Z2686⟩⟩,⟨⟨⟨Z162,Z2862,Z162,Z162⟩,⟨Z996,Z3759,Z996,Z996⟩,⟨Z1595,Z4146,Z1595,Z1595⟩,Z2317⟩,⟨⟨Z459,(R u121 (R u117 Z3148 117) 121),Z459,Z459⟩,⟨Z1187,(R Z3917 u106 106),Z1187,Z1187⟩,Z1754,Z2432⟩,⟨⟨Z625,Z3301,Z625,Z625⟩,⟨Z1383,Z4002,Z1383,Z1383⟩,(R u6 Z1921 6),(R (R Z2615 u49 49) u59 59)⟩,⟨⟨(R u65 Z835 65),Z3512,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1492,Z4073,Z1492,Z1492⟩,Z2177,(R u117 Z2733 117)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2890,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1041,Z3817,Z1041,Z1041⟩,Z1617,Z2342⟩,⟨⟨Z504,(R Z3209 u122 122),Z504,Z504⟩,⟨(R u121 Z1252 121),Z3935,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1794,Z2460⟩,⟨⟨(R u70 Z677 70),Z3320,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1407,(R Z4021 u106 106),Z1407,Z1407⟩,(R u7 Z1965 7),(R Z2645 u123 123)⟩,⟨⟨Z892,Z3578,Z892,Z892⟩,⟨Z1522,(R Z4091 u106 106),Z1522,Z1522⟩,Z2223,Z2766⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2805,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z937,Z3645,Z937,Z937⟩,⟨Z1552,(R Z4114 u106 106),Z1552,Z1552⟩,Z2243⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u58 (R u57 Z2948 57) 58),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1110,Z3881,Z1110,Z1110⟩,(R u65 Z1675 65),Z2389⟩,⟨⟨Z552,Z3266,Z552,Z552⟩,⟨(R Z1320 u122 122),Z3964,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1834,(R u121 Z2516 121)⟩,⟨⟨Z735,Z3382,Z735,Z735⟩,⟨Z1431,Z4042,Z1431,Z1431⟩,Z2022,Z2674⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2840,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z977,Z3718,Z977,Z977⟩,⟨Z1576,Z4132,Z1576,Z1576⟩,(R Z2298 u41 41)⟩,⟨⟨(R u65 Z412 65),(R (R Z3100 u122 122) u123 123),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u71 Z1155 71),Z3905,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1725,Z2416⟩,⟨⟨Z596,Z3282,Z596,Z596⟩,⟨(R Z1371 u123 123),Z3986,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R (R Z1875 u5 5) u53 53),Z2579⟩,⟨⟨Z787,Z3443,Z787,Z787⟩,⟨Z1471,Z4060,Z1471,Z1471⟩,Z2062,Z2690⟩⟩,⟨⟨⟨Z188,Z2867,Z188,Z188⟩,⟨Z1001,Z3763,Z1001,Z1001⟩,⟨Z1601,Z4151,Z1601,Z1601⟩,Z2325⟩,⟨⟨Z474,(R u58 Z3176 58),Z474,Z474⟩,⟨Z1198,Z3921,Z1198,Z1198⟩,Z1768,Z2438⟩,⟨⟨Z633,Z3305,Z633,Z633⟩,⟨Z1387,Z4009,Z1387,Z1387⟩,(R u70 Z1938 70),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z847,Z3519,Z847,Z847⟩,⟨Z1508,Z4077,Z1508,Z1508⟩,(R (R Z2194 u41 41) u59 59),(R u117 Z2739 117)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2898,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1051 u69 69),Z3829,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1622,Z2359⟩,⟨⟨Z512,(R (R Z3233 u59 59) u61 61),Z512,Z512⟩,⟨(R u121 Z1260 121),Z3940,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1798,Z2465⟩,⟨⟨(R u7 Z688 7),Z3327,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1411,Z4025,Z1411,Z1411⟩,(R u7 Z1977 7),Z2650⟩,⟨⟨Z900,Z3593,Z900,Z900⟩,⟨Z1528,Z4095,Z1528,Z1528⟩,Z2227,(R u117 Z2780 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2813,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z947,Z3653,Z947,Z947⟩,⟨Z1562,(R Z4119 u106 106),Z1562,Z1562⟩,Z2257⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u58 (R u57 Z2952 57) 58),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1122 7),Z3885,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u65 Z1682 65),Z2394⟩,⟨⟨Z557,Z3270,Z557,Z557⟩,⟨Z1330,Z3968,Z1330,Z1330⟩,Z1839,(R u121 (R u117 Z2525 117) 121)⟩,⟨⟨Z749,Z3412,Z749,Z749⟩,⟨(R (R Z1450 u25 25) u61 61),Z4047,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2034,Z2678⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u117 Z2845 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z984,Z3724,Z984,Z984⟩,⟨Z1582,Z4137,Z1582,Z1582⟩,Z2304⟩,⟨⟨Z425,(R Z3104 u122 122),Z425,Z425⟩,⟨Z1167,Z3909,Z1167,Z1167⟩,(R Z1743 u106 106),Z2421⟩,⟨⟨Z607,Z3292,Z607,Z607⟩,⟨Z1375,Z3992,Z1375,Z1375⟩,Z1883,(R Z2588 u122 122)⟩,⟨⟨(R u1 Z804 1),Z3469,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1479,Z4064,Z1479,Z1479⟩,(R u121 Z2106 121),Z2694⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2880,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1009,Z3778,Z1009,Z1009⟩,⟨Z1608,Z4156,Z1608,Z1608⟩,Z2329⟩,⟨⟨Z481,Z3192,Z481,Z481⟩,⟨Z1210,Z3925,Z1210,Z1210⟩,Z1774,Z2449⟩,⟨⟨(R u70 Z661 70),Z3309,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1392,Z4013,Z1392,Z1392⟩,(R u70 Z1946 70),Z2630⟩,⟨⟨Z875,Z3546,Z875,Z875⟩,⟨Z1512,Z4082,Z1512,Z1512⟩,Z2203,(R u117 Z2748 117)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z2908,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1077 6),Z3858,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1635,Z2371⟩,⟨⟨Z521,(R (R Z3237 u59 59) u61 61),Z521,Z521⟩,⟨(R Z1290 u25 25),Z3946,(R Z1290 u25 25),(R Z1290 u25 25)⟩,Z1803,Z2470⟩,⟨⟨(R u7 Z703 7),Z3337,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1415,Z4030,Z1415,Z1415⟩,(R u71 Z1993 71),Z2654⟩,⟨⟨Z907,Z3610,Z907,Z907⟩,⟨Z1535,Z4100,Z1535,Z1535⟩,Z2231,(R u117 Z2784 117)⟩⟩⟩,⟨⟨⟨⟨Z35,Z2824,Z35,Z35⟩,⟨Z951,Z3660,Z951,Z951⟩,⟨Z1566,Z4123,Z1566,Z1566⟩,Z2267⟩,⟨⟨(R u65 Z396 65),(R u58 (R u57 Z2956 57) 58),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1139 71),Z3897,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1693,Z2401⟩,⟨⟨Z574,Z3274,Z574,Z574⟩,⟨(R (R Z1346 u25 25) u59 59),Z3975,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,Z1843,(R u121 (R u117 Z2532 117) 121)⟩,⟨⟨Z760,Z3427,Z760,Z760⟩,⟨Z1456,Z4051,Z1456,Z1456⟩,Z2045,Z2682⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2850,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z991,Z3739,Z991,Z991⟩,⟨Z1586,Z4141,Z1586,Z1586⟩,Z2309⟩,⟨⟨Z442,(R u121 Z3138 121),Z442,Z442⟩,⟨Z1176,Z3913,Z1176,Z1176⟩,Z1748,Z2427⟩,⟨⟨Z616,Z3296,Z616,Z616⟩,⟨Z1379,Z3998,Z1379,Z1379⟩,(R u117 Z1892 117),(R Z2593 u122 122)⟩,⟨⟨(R u65 Z828 65),Z3501,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1483,Z4068,Z1483,Z1483⟩,Z2135,Z2698⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2885,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u117 Z1034 117),Z3789,(R u117 Z1034 117),(R u117 Z1034 117)⟩,⟨Z1612,Z4164,Z1612,Z1612⟩,Z2333⟩,⟨⟨Z493,Z3204,Z493,Z493⟩,⟨Z1215,Z3931,Z1215,Z1215⟩,Z1780,Z2456⟩,⟨⟨(R u70 Z670 70),Z3316,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1402,Z4017,Z1402,Z1402⟩,(R u70 Z1951 70),(R Z2641 u123 123)⟩,⟨⟨Z882,Z3572,Z882,Z882⟩,⟨Z1517,Z4087,Z1517,Z1517⟩,(R Z2219 u123 123),(R u117 Z2752 117)⟩⟩,⟨⟨⟨(R u71 Z310 71),(R u121 Z2939 121),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1093 70),Z3862,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1639,(R Z2380 u106 106)⟩,⟨⟨Z527,Z3257,Z527,Z527⟩,⟨Z1303,Z3952,Z1303,Z1303⟩,Z1823,Z2479⟩,⟨⟨(R u71 Z720 71),Z3352,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1419,Z4034,Z1419,Z1419⟩,(R u71 Z2000 71),Z2659⟩,⟨⟨Z919,Z3616,Z919,Z919⟩,⟨Z1539,Z4105,Z1539,Z1539⟩,Z2235,(R u117 Z2788 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2794,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z931,Z3623,Z931,Z931⟩,⟨Z1547,Z4111,Z1547,Z1547⟩,Z2240⟩,⟨⟨Z315,(R u121 Z2944 121),Z315,Z315⟩,⟨(R u70 Z1102 70),Z3874,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R (R Z1661 u41 41) u49 49),Z2385⟩,⟨⟨Z537,(R Z3263 u123 123),Z537,Z537⟩,⟨(R Z1317 u122 122),Z3959,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1828,Z2485⟩,⟨⟨(R u71 Z729 71),Z3376,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1426,Z4039,Z1426,Z1426⟩,Z2011,Z2665⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2837,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z974,Z3710,Z974,Z974⟩,⟨Z1572,Z4129,Z1572,Z1572⟩,(R Z2272 u106 106)⟩,⟨⟨(R u65 Z408 65),Z3097,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1150 71),Z3902,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1707,Z2413⟩,⟨⟨Z579,Z3279,Z579,Z579⟩,⟨Z1365,Z3982,Z1365,Z1365⟩,Z1850,Z2571⟩,⟨⟨Z781,Z3437,Z781,Z781⟩,⟨Z1465,Z4056,Z1465,Z1465⟩,Z2059,Z2687⟩⟩,⟨⟨⟨Z163,Z2863,Z163,Z163⟩,⟨Z998,Z3760,Z998,Z998⟩,⟨Z1597,Z4147,Z1597,Z1597⟩,Z2320⟩,⟨⟨(R Z469 u106 106),(R u121 (R u117 Z3149 117) 121),(R Z469 u106 106),(R Z469 u106 106)⟩,⟨Z1191,(R Z3918 u106 106),Z1191,Z1191⟩,Z1757,Z2433⟩,⟨⟨(R Z627 u69 69),Z3302,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1384,Z4003,Z1384,Z1384⟩,(R u6 Z1924 6),(R (R Z2616 u49 49) u59 59)⟩,⟨⟨(R u65 Z837 65),Z3514,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1493,Z4074,Z1493,Z1493⟩,Z2188,(R u117 Z2734 117)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2893,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u117 Z1043 117),Z3823,(R u117 Z1043 117),(R u117 Z1043 117)⟩,Z1619,Z2354⟩,⟨⟨Z506,(R Z3210 u122 122),Z506,Z506⟩,⟨(R u121 Z1255 121),Z3936,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1795,Z2461⟩,⟨⟨(R u70 Z679 70),Z3321,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1408,Z4022,Z1408,Z1408⟩,(R u7 Z1971 7),(R Z2646 u123 123)⟩,⟨⟨Z894,Z3579,Z894,Z894⟩,⟨Z1523,Z4092,Z1523,Z1523⟩,Z2224,Z2767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2806,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z939,Z3647,Z939,Z939⟩,⟨Z1553,(R Z4115 u106 106),Z1553,Z1553⟩,Z2254⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u58 (R u57 Z2949 57) 58),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1116 7),Z3882,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u65 Z1676 65),Z2390⟩,⟨⟨Z553,Z3267,Z553,Z553⟩,⟨(R Z1321 u122 122),Z3965,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1835,(R u121 (R u117 Z2519 117) 121)⟩,⟨⟨Z739,Z3384,Z739,Z739⟩,⟨Z1436,Z4044,Z1436,Z1436⟩,Z2023,Z2675⟩⟩,⟨⟨⟨Z88,Z2841,Z88,Z88⟩,⟨Z978,Z3719,Z978,Z978⟩,⟨Z1578,Z4133,Z1578,Z1578⟩,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨Z417,(R (R Z3101 u122 122) u123 123),Z417,Z417⟩,⟨(R u71 Z1156 71),Z3906,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1731,Z2418⟩,⟨⟨Z599,Z3283,Z599,Z599⟩,⟨(R Z1372 u123 123),Z3987,(R Z1372 u123 123),(R Z1372 u123 123)⟩,Z1879,Z2580⟩,⟨⟨Z789,Z3445,Z789,Z789⟩,⟨Z1476,Z4061,Z1476,Z1476⟩,Z2063,Z2691⟩⟩,⟨⟨⟨Z189,Z2869,Z189,Z189⟩,⟨Z1002,Z3764,Z1002,Z1002⟩,⟨Z1603,Z4152,Z1603,Z1603⟩,Z2326⟩,⟨⟨Z477,(R Z3182 u61 61),Z477,Z477⟩,⟨Z1200,Z3922,Z1200,Z1200⟩,Z1769,Z2439⟩,⟨⟨(R u6 Z635 6),Z3306,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1388,Z4010,Z1388,Z1388⟩,(R u70 Z1940 70),Z2623⟩,⟨⟨Z860,Z3522,Z860,Z860⟩,⟨Z1509,Z4078,Z1509,Z1509⟩,(R Z2195 u59 59),(R u117 Z2742 117)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2905,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1057,Z3830,Z1057,Z1057⟩,Z1623,Z2363⟩,⟨⟨Z513,(R (R Z3234 u59 59) u61 61),Z513,Z513⟩,⟨(R u121 Z1261 121),Z3941,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1799,Z2466⟩,⟨⟨(R u7 Z691 7),Z3331,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1412,Z4026,Z1412,Z1412⟩,(R u7 Z1978 7),Z2651⟩,⟨⟨Z902,Z3595,Z902,Z902⟩,⟨Z1531,Z4096,Z1531,Z1531⟩,Z2228,(R u117 Z2781 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2814,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z948,Z3654,Z948,Z948⟩,⟨Z1563,(R Z4120 u106 106),Z1563,Z1563⟩,Z2258⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u58 (R u57 Z2953 57) 58),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1127 7),Z3886,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u65 Z1684 65),Z2395⟩,⟨⟨Z561,Z3271,Z561,Z561⟩,⟨Z1339,Z3972,Z1339,Z1339⟩,Z1840,(R u121 Z2528 121)⟩,⟨⟨Z751,Z3422,Z751,Z751⟩,⟨(R (R Z1451 u25 25) u61 61),Z4048,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2035,Z2679⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u117 Z2846 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z985,Z3733,Z985,Z985⟩,⟨Z1583,Z4138,Z1583,Z1583⟩,Z2305⟩,⟨⟨Z433,(R u121 Z3132 121),Z433,Z433⟩,⟨Z1168,Z3910,Z1168,Z1168⟩,(R Z1744 u106 106),Z2422⟩,⟨⟨Z610,Z3293,Z610,Z610⟩,⟨Z1376,(R Z3993 u106 106),Z1376,Z1376⟩,(R u117 Z1884 117),(R Z2589 u122 122)⟩,⟨⟨(R u65 Z821 65),Z3470,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1480,Z4065,Z1480,Z1480⟩,(R u121 Z2107 121),Z2695⟩⟩,⟨⟨⟨(R u6 Z260 6),Z2881,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R Z1025 u5 5),Z3784,(R Z1025 u5 5),(R Z1025 u5 5)⟩,⟨Z1609,Z4157,Z1609,Z1609⟩,Z2330⟩,⟨⟨Z484,Z3198,Z484,Z484⟩,⟨Z1212,Z3926,Z1212,Z1212⟩,Z1775,Z2450⟩,⟨⟨(R u70 Z664 70),Z3311,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1393,Z4014,Z1393,Z1393⟩,(R u70 Z1947 70),Z2632⟩,⟨⟨Z876,Z3563,Z876,Z876⟩,⟨Z1513,Z4083,Z1513,Z1513⟩,Z2205,(R u117 Z2749 117)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z2909,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1086 70),Z3859,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1636,(R Z2376 u106 106)⟩,⟨⟨Z522,Z3245,Z522,Z522⟩,⟨Z1297,Z3947,Z1297,Z1297⟩,Z1809,Z2471⟩,⟨⟨(R u7 Z704 7),Z3339,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1416,Z4031,Z1416,Z1416⟩,(R u71 Z1994 71),Z2655⟩,⟨⟨Z911,Z3613,Z911,Z911⟩,⟨Z1536,Z4101,Z1536,Z1536⟩,Z2232,(R u117 Z2785 117)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u117 Z2833 117),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z957,Z3663,Z957,Z957⟩,⟨Z1567,Z4124,Z1567,Z1567⟩,Z2268⟩,⟨⟨(R u65 Z399 65),Z3052,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1142 71),Z3898,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1695,Z2409⟩,⟨⟨Z575,Z3275,Z575,Z575⟩,⟨(R Z1347 u59 59),Z3976,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z1846,Z2541⟩,⟨⟨Z763,Z3432,Z763,Z763⟩,⟨Z1457,(R Z4052 u106 106),Z1457,Z1457⟩,Z2048,Z2683⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2857,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z992,Z3746,Z992,Z992⟩,⟨Z1587,Z4143,Z1587,Z1587⟩,Z2311⟩,⟨⟨Z448,(R u121 (R u117 Z3142 117) 121),Z448,Z448⟩,⟨Z1178,Z3914,Z1178,Z1178⟩,Z1749,Z2429⟩,⟨⟨Z618,Z3297,Z618,Z618⟩,⟨Z1380,Z3999,Z1380,Z1380⟩,(R u117 Z1895 117),Z2594⟩,⟨⟨(R u65 Z830 65),Z3508,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1484,Z4069,Z1484,Z1484⟩,(R u58 Z2137 58),(R u117 Z2727 117)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2886,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1035,Z3791,Z1035,Z1035⟩,⟨Z1613,Z4165,Z1613,Z1613⟩,Z2335⟩,⟨⟨Z500,(R Z3205 u122 122),Z500,Z500⟩,⟨(R u121 Z1246 121),Z3932,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1784,Z2457⟩,⟨⟨(R u70 Z673 70),Z3317,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1403,Z4018,Z1403,Z1403⟩,Z1952,(R Z2642 u123 123)⟩,⟨⟨Z884,Z3574,Z884,Z884⟩,⟨Z1518,Z4088,Z1518,Z1518⟩,(R Z2220 u123 123),Z2753⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u121 Z2940 121),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1095 70),Z3863,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1640,(R Z2381 u106 106)⟩,⟨⟨Z528,(R Z3258 u123 123),Z528,Z528⟩,⟨Z1306,Z3954,Z1306,Z1306⟩,Z1824,Z2480⟩,⟨⟨(R u71 Z721 71),Z3353,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1420,Z4035,Z1420,Z1420⟩,(R u71 Z2002 71),Z2660⟩,⟨⟨Z924,Z3617,Z924,Z924⟩,⟨Z1540,Z4106,Z1540,Z1540⟩,Z2236,Z2790⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1095566 ok1095566)
