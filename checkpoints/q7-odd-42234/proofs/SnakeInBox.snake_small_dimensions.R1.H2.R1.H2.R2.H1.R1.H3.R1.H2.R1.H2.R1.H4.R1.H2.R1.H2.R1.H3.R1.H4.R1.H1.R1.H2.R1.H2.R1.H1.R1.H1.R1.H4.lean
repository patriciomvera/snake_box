import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s1835596 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 111225898279995991999184976) (lf 286739) (lf 286739)) (node (lf 1417261) (lf 3375457) (lf 1417261) (lf 1417261)) (lf 46734143692867) (lf 68725987057749)) (node (node (lf 118209782210711) (lf 2072701) (lf 118209782210711) (lf 118209782210711)) (node (lf 1080961229026328744) (lf 1474612) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 128107668906183) (lf 106390194929471083827036192)) (node (node (lf 14966579351) (lf 3383707) (lf 14966579351) (lf 14966579351)) (node (lf 12953526441) (lf 109964048269376) (lf 12953526441) (lf 12953526441)) (lf 100949364644900102929465414) (lf 128108608413863)) (node (node (lf 100616656707747) (lf 3408183) (lf 100616656707747) (lf 100616656707747)) (lf 4362592311) (lf 48934106488855) (lf 68726792478797))) (node (node (node (lf 1679533) (lf 141303419314353) (lf 1679533) (lf 1679533)) (node (lf 12685025453) (lf 3359079) (lf 12685025453) (lf 12685025453)) (lf 125907840344261) (lf 123709890928797)) (node (node (lf 120407194837147) (lf 141304224522429) (lf 120407194837147) (lf 120407194837147)) (node (lf 29140480991253) (lf 102265856147496) (lf 29140480991253) (lf 29140480991253)) (lf 58829040083011) (lf 9445746397716005191888)) (node (node (lf 2617548835) (lf 3424531) (lf 2617548835) (lf 2617548835)) (node (lf 12819325099) (lf 128656283091016) (lf 12819325099) (lf 12819325099)) (lf 53331750395977) (lf 57731139051561)) (node (node (lf 31339370061863) (lf 3473729) (lf 31339370061863) (lf 31339370061863)) (lf 864796144299327646) (lf 1777753) (lf 139104396091621))) (node (node (node (lf 5570224147) (lf 811059) (lf 5570224147) (lf 5570224147)) (node (lf 7449600047) (lf 3375473) (lf 7449600047) (lf 7449600047)) (lf 12027664488512367419458) (lf 53332690001999)) (node (node (lf 6241361941) (lf 8657969249) (lf 6241361941) (lf 6241361941)) (node (lf 1499191) (lf 116560312827956) (lf 1499191) (lf 1499191)) (lf 5436448843) (lf 1876069)) (node (node (lf 29140078370853) (lf 3178785) (lf 29140078370853) (lf 29140078370853)) (node (lf 68723839311917) (lf 131955757547606) (lf 68723839311917) (lf 68723839311917)) (lf 1080987069898670280) (lf 15638241481)) (node (node (lf 128105521160359) (lf 3162443) (lf 128105521160359) (lf 128105521160359)) (lf 106115691389089) (lf 15101272265) (lf 7584211047))) (node (node (node (lf 99516339626131) (lf 17248887001) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737416605737) (lf 3375485) (lf 35737416605737) (lf 35737416605737)) (lf 44535120453701) (lf 122610245099727)) (node (node (lf 4228128799) (lf 17248821441) (lf 4228128799) (lf 4228128799)) (node (lf 855785096552431766) (lf 125356540198966) (lf 855785096552431766) (lf 855785096552431766)) (lf 15906513101) (lf 127558718357668)) (node (node (lf 810742502202319010) (lf 3162411) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 139101174472877) (lf 138553766936676) (lf 139101174472877) (lf 139101174472877)) (lf 102762974726248130400632900) (lf 13355938164705535475754)) (node (node (lf 32438747488291) (lf 3408215) (lf 32438747488291) (lf 32438747488291)) (lf 9445602264933327044768) (lf 14967087323) (lf 132507192058031)))) (node (node (node (node (lf 1597587) (lf 111225898279994892218925104) (lf 1597587) (lf 1597587)) (node (lf 3288703013) (lf 3490145) (lf 3288703013) (lf 3288703013)) (lf 46734412161093) (lf 68725718556749)) (node (node (lf 117659959279767) (lf 14020102025498824900668) (lf 117659959279767) (lf 117659959279767)) (node (lf 3691421747) (lf 1638472) (lf 3691421747) (lf 3691421747)) (lf 128107668906181) (lf 123710025179345)) (node (node (lf 53330676293663) (lf 3178765) (lf 53330676293663) (lf 53330676293663)) (node (lf 34638710399019) (lf 123158187999296) (lf 34638710399019) (lf 34638710399019)) (lf 16040730831) (lf 127558852591782)) (node (node (lf 127005875314855) (lf 3359035) (lf 127005875314855) (lf 127005875314855)) (lf 4228341807) (lf 103367511405016791359471638) (lf 62129722662957))) (node (node (node (lf 647215) (lf 8892402629997261095088) (lf 647215) (lf 647215)) (node (lf 15906349229) (lf 3506535) (lf 15906349229) (lf 15906349229)) (lf 1026932878649893058) (lf 139103053717661)) (node (node (lf 120407194820755) (lf 7986733119) (lf 120407194820755) (lf 120407194820755)) (node (lf 93091568007182266614972436) (lf 117659019165736) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 12175256455500821782594) (lf 9445746397715736690848)) (node (node (lf 3422871587) (lf 3195157) (lf 3422871587) (lf 3422871587)) (node (lf 35738222026805) (lf 119860995244116) (lf 35738222026805) (lf 35738222026805)) (lf 12396644407632502292552) (lf 15638257893)) (node (node (lf 57728185999397) (lf 3195205) (lf 57728185999397) (lf 57728185999397)) (lf 1581121) (lf 53332287332425) (lf 139104396091565))) (node (node (node (lf 10134659219) (lf 8389566549) (lf 10134659219) (lf 10134659219)) (node (lf 16040468655) (lf 3482023) (lf 16040468655) (lf 16040468655)) (lf 118211393167559) (lf 6510338079)) (node (node (lf 12684861595) (lf 70926889525313) (lf 12684861595) (lf 12684861595)) (node (lf 93696104730989123407855654) (lf 125356405981236) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 5436448837) (lf 107598678076773038304280644)) (node (node (lf 10773132750418941878306) (lf 3178789) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 95507501207548606221221916) (lf 126458467762266) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 5704933443) (lf 16175145129)) (node (node (lf 101716705222793) (lf 3342667) (lf 101716705222793) (lf 101716705222793)) (lf 106115557171377) (lf 52233044189211) (lf 7449960551))) (node (node (node (lf 98966516703378) (lf 17181769944) (lf 98966516703378) (lf 98966516703378)) (node (lf 11215908654132681343016) (lf 3473789) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 48933703852101) (lf 1008928926708908190)) (node (node (lf 6375596059) (lf 3187075) (lf 6375596059) (lf 6375596059)) (node (lf 31339772813353) (lf 138550679928886) (lf 31339772813353) (lf 31339772813353)) (lf 8707854109071898132676) (lf 61029942616163)) (node (node (lf 1026919682631073957) (lf 3309867) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 7084401006900703232156) (lf 131957099724906) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 102762974726246480931749908) (lf 16040960235)) (node (node (lf 10994736874783114616866) (lf 3539287) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 5033730115) (lf 999920078253801626) (lf 1080995317913796782)))) (node (node (node (node (lf 1376393) (lf 132507192074449) (lf 1376393) (lf 1376393)) (node (lf 7315234853) (lf 3195235) (lf 7315234853) (lf 7315234853)) (lf 11953868503918762827842) (lf 123709890978005)) (node (node (lf 50029725442067) (lf 114852675792886373586534460) (lf 50029725442067) (lf 50029725442067)) (node (lf 3959873587) (lf 1835104) (lf 3959873587) (lf 3959873587)) (lf 8560262142083443769540) (lf 123710025113761)) (node (node (lf 123705863954589) (lf 3293453) (lf 123705863954589) (lf 123705863954589)) (node (lf 34638576115739) (lf 131954281152576) (lf 34638576115739) (lf 34638576115739)) (lf 14966972615) (lf 62129454243941)) (node (node (lf 127005875364007) (lf 3522875) (lf 127005875364007) (lf 127005875364007)) (lf 96111964126363120197550110) (lf 122610110881943) (lf 68726792429613))) (node (node (node (lf 1695919) (lf 974965) (lf 1695919) (lf 1695919)) (node (lf 3288719399) (lf 3391851) (lf 3288719399) (lf 3288719399)) (lf 1630279) (lf 9298167940976811278492)) (node (node (lf 2214830107) (lf 1720445434319323198) (lf 2214830107) (lf 2214830107)) (node (lf 103916265447573) (lf 126455112319016) (lf 103916265447573) (lf 103916265447573)) (lf 120410282221763) (lf 6778806339)) (node (node (lf 11208532131) (lf 3162391) (lf 11208532131) (lf 11208532131)) (node (lf 33539064504365) (lf 128657088397396) (lf 33539064504365) (lf 33539064504365)) (lf 132505178595529) (lf 132506789404873)) (node (node (lf 89464347790445215167578120) (lf 3211591) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 96718788228421268288241696) (lf 119311441764553) (lf 9298240007368016167084))) (node (node (node (lf 1220629) (lf 7852433461) (lf 1220629) (lf 1220629)) (node (lf 12819226791) (lf 3473779) (lf 12819226791) (lf 12819226791)) (lf 127007486173379) (lf 6376054863)) (node (node (lf 14832378013) (lf 17249050865) (lf 14832378013) (lf 14832378013)) (node (lf 93696104730988573316399126) (lf 138550545711156) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 7315497029) (lf 107598678076771388835266596)) (node (node (lf 125905424130211) (lf 3211559) (lf 125905424130211) (lf 125905424130211)) (node (lf 106115557187741) (lf 125359358771296) (lf 106115557187741) (lf 106115557187741)) (lf 5839151123) (lf 61030211084363)) (node (node (lf 8560118005452542083208) (lf 3342673) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197728417) (lf 52232909905995) (lf 7449960495))) (node (node (node (lf 47830836371475) (lf 140753059381432) (lf 47830836371475) (lf 47830836371475)) (node (lf 106114751783085) (lf 3383707) (lf 106114751783085) (lf 106114751783085)) (lf 99135754527527676485877828) (lf 53332690051161)) (node (node (lf 10805829787) (lf 3260675) (lf 10805829787) (lf 10805829787)) (node (lf 101717107974313) (lf 117660227125306) (lf 101717107974313) (lf 101717107974313)) (lf 6376005711) (lf 56631493189671)) (node (node (lf 30239724216359) (lf 3309873) (lf 30239724216359) (lf 30239724216359)) (lf 9298010295745849426076) (lf 119311307415701) (lf 1941613)) (node (node (lf 129204227498147) (lf 3391835) (lf 129204227498147) (lf 129204227498147)) (lf 5570617411) (lf 68725987057755) (lf 1974385)))) (node (node (node (node (lf 630829) (lf 141303419347177) (lf 630829) (lf 630829)) (node (lf 11611234469) (lf 3424613) (lf 11611234469) (lf 11611234469)) (lf 117111747289283) (lf 139103053766869)) (node (node (lf 10404224882845128286226) (lf 16980484285) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3959840787) (lf 1966192) (lf 3959840787) (lf 3959840787)) (lf 8560262142083443769480) (lf 123709890961569)) (node (node (lf 123156108132508) (lf 3244303) (lf 123156108132508) (lf 123156108132508)) (node (lf 11584825526706189451290) (lf 119860189937736) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 1712209) (lf 62129454243881)) (node (node (lf 1035927981531652258) (lf 3350935) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 106115691372703) (lf 122060287959190) (lf 132507057873069))) (node (node (node (lf 1812111379) (lf 974947) (lf 1812111379) (lf 1812111379)) (node (lf 4228243499) (lf 3342701) (lf 4228243499) (lf 4228243499)) (lf 56630687899719) (lf 53332690034775)) (node (node (lf 2214830101) (lf 2105473) (lf 2214830101) (lf 2214830101)) (node (lf 103366442524820) (lf 100067638165556) (lf 103366442524820) (lf 103366442524820)) (lf 981897982156300482) (lf 6913024035)) (node (node (lf 1351717) (lf 3162395) (lf 1351717) (lf 1351717)) (node (lf 68723570860061) (lf 123159664394326) (lf 68723570860061) (lf 68723570860061)) (lf 132506252353737) (lf 128108608430249)) (node (node (lf 92919941079177) (lf 3408201) (lf 92919941079177) (lf 92919941079177)) (lf 106115691421873) (lf 14564384969) (lf 9298240007367613317292))) (node (node (node (lf 46732801187861) (lf 974903) (lf 46732801187861) (lf 46732801187861)) (node (lf 1450033) (lf 3252619) (lf 1450033) (lf 1450033)) (lf 1035941177416278210) (lf 123710025195727)) (node (node (lf 8117414157133615939732) (lf 141304224686273) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 105015642742935) (lf 116560447045686) (lf 105015642742935) (lf 105015642742935)) (lf 14832738507) (lf 128108474179749)) (node (node (lf 99517413531813) (lf 3408169) (lf 99517413531813) (lf 99517413531813)) (node (lf 139100906021021) (lf 138553498501216) (lf 139100906021021) (lf 139100906021021)) (lf 51133264076883) (lf 59930564976683)) (node (node (lf 32438747504683) (lf 3473749) (lf 32438747504683) (lf 32438747504683)) (lf 7121298999747529801888) (lf 12765570287955625000986) (lf 132507192090855))) (node (node (node (lf 1252047977422446610) (lf 1925339) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 132503030833321) (lf 3506559) (lf 132503030833321) (lf 132503030833321)) (lf 128106595147973) (lf 53332555800657)) (node (node (lf 10671579287) (lf 3449251) (lf 10671579287) (lf 10671579287)) (node (lf 12416639145) (lf 126456320278586) (lf 12416639145) (lf 12416639145)) (lf 7449731147) (lf 108203214782563847118569510)) (node (node (lf 56628540203047) (lf 3473717) (lf 56628540203047) (lf 56628540203047)) (lf 35738356244511) (lf 118761551593620) (lf 62129722712109)) (node (node (lf 1053937981860438178) (lf 3342685) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 13624713411) (lf 51133398294557) (lf 62129856946225))))) (node (node (node (node (node (lf 548883) (lf 111225898279995991999184944) (lf 548883) (lf 548883)) (node (lf 3288703019) (lf 3408225) (lf 3288703019) (lf 3288703019)) (lf 55530236715075) (lf 53332555767837)) (node (node (lf 100066162565266) (lf 70926889492573) (lf 100066162565266) (lf 100066162565266)) (node (lf 1080969475564880044) (lf 1490998) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 119310502125705) (lf 106390194929469984315408416)) (node (node (lf 14966841503) (lf 3178761) (lf 14966841503) (lf 14966841503)) (node (lf 864792845495992488) (lf 116561118134336) (lf 864792845495992488) (lf 864792845495992488)) (lf 14027448523) (lf 131407143297191)) (node (node (lf 127004935774371) (lf 3424567) (lf 127004935774371) (lf 127004935774371)) (lf 4362592303) (lf 52232641470487) (lf 68726792478765))) (node (node (node (lf 13691617436) (lf 132506789224625) (lf 13691617436) (lf 13691617436)) (node (lf 15906250925) (lf 3408231) (lf 15906250925) (lf 15906250925)) (lf 125908377215173) (lf 139103322218701)) (node (node (lf 102814874558611) (lf 1153060608667254972) (lf 102814874558611) (lf 102814874558611)) (node (lf 93089501971846011145191444) (lf 105564391079976) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 58829979623499) (lf 8302034753247350751392)) (node (node (lf 2885984291) (lf 3490067) (lf 2885984291) (lf 2885984291)) (node (lf 12550758555) (lf 131954818023496) (lf 12550758555) (lf 12550758555)) (lf 62127843418185) (lf 62129453998121)) (node (node (lf 57727649128487) (lf 3522881) (lf 57727649128487) (lf 57727649128487)) (lf 864796144299262110) (lf 53332287348821) (lf 132507057823949))) (node (node (node (lf 3422773267) (lf 679987) (lf 3422773267) (lf 3422773267)) (node (lf 11879702699) (lf 3408241) (lf 11879702699) (lf 11879702699)) (lf 12027736546106405347394) (lf 6510338135)) (node (node (lf 6241624093) (lf 8657969217) (lf 6241624093) (lf 6241624093)) (node (lf 34638441930775) (lf 117659824472116) (lf 34638441930775) (lf 34638441930775)) (lf 5167996997) (lf 59930162520133)) (node (node (lf 55528357437477) (lf 3211553) (lf 55528357437477) (lf 55528357437477)) (node (lf 68723839311901) (lf 138552827412566) (lf 68723839311901) (lf 68723839311901)) (lf 1080987069898653896) (lf 15638241449)) (node (node (lf 101716705222821) (lf 3195211) (lf 101716705222821) (lf 101716705222821)) (lf 141300197744825) (lf 1008925627905638600) (lf 62129856897071))) (node (node (node (lf 117108525670547) (lf 17248886969) (lf 117108525670547) (lf 117108525670547)) (node (lf 62125695672361) (lf 3391869) (lf 62125695672361) (lf 62125695672361)) (lf 48933166964805) (lf 122610245099679)) (node (node (lf 6375612447) (lf 141303419248833) (lf 6375612447) (lf 6375612447)) (node (lf 104465886920854) (lf 126456051843126) (lf 104465886920854) (lf 104465886920854)) (lf 14832738501) (lf 129757741613220)) (node (node (lf 1026915284316102818) (lf 3195179) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 139101174472861) (lf 128658296356966) (lf 139101174472861) (lf 139101174472861)) (lf 102762089264516544363790356) (lf 13355938164705535279146)) (node (node (lf 58827831894059) (lf 3424599) (lf 58827831894059) (lf 58827831894059)) (lf 9445602263833815416992) (lf 14832853195) (lf 131407411994831)))) (node (node (node (node (lf 1597603) (lf 141303419363565) (lf 1597603) (lf 1597603)) (node (lf 4094042157) (lf 3514795) (lf 4094042157) (lf 4094042157)) (lf 55530505183301) (lf 68725718556701)) (node (node (lf 1269787) (lf 14020102025498824769596) (lf 1269787) (lf 1269787)) (node (lf 3959857203) (lf 1736788) (lf 3959857203) (lf 3959857203)) (lf 119310502109321) (lf 141302345490649)) (node (node (lf 53330676293661) (lf 3195149) (lf 53330676293661) (lf 53330676293661)) (node (lf 34638710399003) (lf 125357211287616) (lf 34638710399003) (lf 34638710399003)) (lf 13893198023) (lf 1071984270166769830)) (node (node (lf 100617059360931) (lf 3391803) (lf 100617059360931) (lf 100617059360931)) (lf 4228341791) (lf 103367511432038939215052822) (lf 68727060930637))) (node (node (node (lf 148439304618014) (lf 9445818464107209818288) (lf 148439304618014) (lf 148439304618014)) (node (lf 8707709976289488486564) (lf 3539303) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1026937276696404162) (lf 9298167940976811344076)) (node (node (lf 837756402579759250) (lf 7449862207) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 93091568025196665124454420) (lf 119858042454056) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 12175328513094859710530) (lf 9445746396616225063072)) (node (node (lf 6644097059) (lf 3227925) (lf 6644097059) (lf 6644097059)) (node (lf 35738222026797) (lf 123159530176596) (lf 35738222026797) (lf 35738222026797)) (lf 12396716465226540220488) (lf 128108608659657)) (node (node (lf 57728186064937) (lf 3227973) (lf 57728186064937) (lf 57728186064937)) (lf 35738356260913) (lf 1549287205854937160) (lf 139104127590605))) (node (node (node (lf 10403094675) (lf 8389566517) (lf 10403094675) (lf 10403094675)) (node (lf 11745452199) (lf 3359091) (lf 11745452199) (lf 11745452199)) (lf 127007486189767) (lf 6376087639)) (node (node (lf 14832345243) (lf 70926889394241) (lf 14832345243) (lf 14832345243)) (node (lf 93696104730989123407855638) (lf 126455917625396) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 6241787981) (lf 107598678076773038304280612)) (node (node (lf 10773348923201055662114) (lf 3227941) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 95509714830349899516968988) (lf 128657491050586) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 5704933395) (lf 15638012073)) (node (node (lf 6789194545579406164104) (lf 3457359) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115557171361) (lf 51133398278219) (lf 61030076833871))) (node (node (node (lf 116558702747794) (lf 17181769912) (lf 116558702747794) (lf 116558702747794)) (node (lf 11216124826914795126824) (lf 3506557) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 57729796874309) (lf 1008928926440472734)) (node (node (lf 4228112407) (lf 3195139) (lf 4228112407) (lf 4228112407)) (node (lf 35737953558569) (lf 105565599039546) (lf 35737953558569) (lf 35737953558569)) (lf 1695823) (lf 61029942616135)) (node (node (lf 1368103) (lf 3457325) (lf 1368103) (lf 1368103)) (node (lf 9298023808194401697964) (lf 138554169589866) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 102762974726248130400518164) (lf 131407546245291)) (node (node (lf 102816082665643) (lf 3178841) (lf 102816082665643) (lf 102816082665643)) (lf 5570601027) (lf 1810525) (lf 1080995317913600174)))) (node (node (node (node (lf 1638537) (lf 141303419363537) (lf 1638537) (lf 1638537)) (node (lf 7315365933) (lf 3228003) (lf 7315365933) (lf 7315365933)) (lf 11953940561512800755778) (lf 123709890977997)) (node (node (lf 50031738724379) (lf 17249050861) (lf 50031738724379) (lf 50031738724379)) (node (lf 3691405347) (lf 1867876) (lf 3691405347) (lf 3691405347)) (lf 7969930299079227113608) (lf 141302345490593)) (node (node (lf 123708011454623) (lf 3326221) (lf 123708011454623) (lf 123708011454623)) (node (lf 11584834534455804051498) (lf 138551351017536) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 16040714439) (lf 57731273498697)) (node (node (lf 819750800968704162) (lf 3277117) (lf 819750800968704162) (lf 819750800968704162)) (lf 106115691405495) (lf 119311441649815) (lf 110016382146554406048989228))) (node (node (node (lf 13825851550) (lf 958563) (lf 13825851550) (lf 13825851550)) (node (lf 4228259887) (lf 3441003) (lf 4228259887) (lf 4228259887)) (lf 47833655337027) (lf 9298154428528259072156)) (node (node (lf 1946378261) (lf 1720445433782452286) (lf 1946378261) (lf 1946378261)) (node (lf 101716973625493) (lf 128654135607336) (lf 101716973625493) (lf 101716973625493)) (lf 129207314784459) (lf 6778806307)) (node (node (lf 11476967587) (lf 3211543) (lf 11476967587) (lf 11476967587)) (node (lf 33539064504349) (lf 131955623329876) (lf 33539064504349) (lf 33539064504349)) (lf 132506252353743) (lf 132506789404841)) (node (node (lf 89464347826477860678582280) (lf 3227975) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 96718788228421268019740704) (lf 14564384981) (lf 8855504637150434525356))) (node (node (node (lf 29139004465171) (lf 13724936101521842143284) (lf 29139004465171) (lf 29139004465171)) (node (lf 16040452263) (lf 3506547) (lf 16040452263) (lf 16040452263)) (lf 127008023044291) (lf 6376054815)) (node (node (lf 12684861589) (lf 17249050849) (lf 12684861589) (lf 12684861589)) (node (lf 105015777091751) (lf 102266795671606) (lf 105015777091751) (lf 105015777091751)) (lf 7315628109) (lf 107598678076773038304034852)) (node (node (lf 99517413499043) (lf 3227943) (lf 99517413499043) (lf 99517413499043)) (node (lf 103916399665325) (lf 126458870415456) (lf 103916399665325) (lf 103916399665325)) (lf 6107586627) (lf 61030211084331)) (node (node (lf 8560118009301034123400) (lf 3375445) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115288670369) (lf 52232909840411) (lf 7449927759))) (node (node (node (lf 47832446984211) (lf 2072811) (lf 47832446984211) (lf 47832446984211)) (node (lf 106114751783081) (lf 3408255) (lf 106114751783081) (lf 106114751783081)) (lf 99135754527527676485877768) (lf 53332690051153)) (node (node (lf 10805829783) (lf 3326211) (lf 10805829783) (lf 10805829783)) (node (lf 12416639157) (lf 119859250413626) (lf 12416639157) (lf 12416639157)) (lf 7449747535) (lf 108203214782563847118798918)) (node (node (lf 56628003282983) (lf 3375413) (lf 56628003282983) (lf 56628003282983)) (lf 9298023808193998979228) (lf 121510330671253) (lf 62129722712165)) (node (node (lf 102816082649251) (lf 3440987) (lf 102816082649251) (lf 102816082649251)) (lf 6644359235) (lf 53332555816989) (lf 62129856946281)))) (node (node (node (node (lf 147339658756124) (lf 132507057856721) (lf 147339658756124) (lf 147339658756124)) (node (lf 12684992683) (lf 3457381) (lf 12684992683) (lf 12684992683)) (lf 125907840311491) (lf 121510733455517)) (node (node (lf 10404368998033204142098) (lf 16980353213) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1482805) (lf 2064508) (lf 1482805) (lf 1482805)) (lf 8560262142083443753096) (lf 141302345474257)) (node (node (lf 123158188531870) (lf 3260687) (lf 123158188531870) (lf 123158188531870)) (node (lf 11584834533905444192282) (lf 123158724870216) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 53331750412361) (lf 57731273269289)) (node (node (lf 1384489) (lf 3375425) (lf 1384489) (lf 1384489)) (lf 105015911309487) (lf 118761685827734) (lf 139104127639781))) (node (node (node (lf 3422724115) (lf 974931) (lf 3422724115) (lf 3422724115)) (node (lf 7449468971) (lf 3285391) (lf 7449468971) (lf 7449468971)) (lf 47834057990211) (lf 53332690034767)) (node (node (lf 4093911069) (lf 8658067569) (lf 4093911069) (lf 4093911069)) (node (lf 101167217803412) (lf 102266661453876) (lf 101167217803412) (lf 101167217803412)) (lf 1053955576194228418) (lf 7181459523)) (node (node (lf 29139809902627) (lf 3195163) (lf 29139809902627) (lf 29139809902627)) (node (lf 35738221977645) (lf 125358687682646) (lf 35738221977645) (lf 35738221977645)) (lf 1008921229322191048) (lf 16175145189)) (node (node (lf 128104447402149) (lf 3424585) (lf 128104447402149) (lf 128104447402149)) (lf 106115691421857) (lf 123709622493385) (lf 1957999))) (node (node (node (lf 1243022086335799314) (lf 7986798679) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 35737416622121) (lf 3449251) (lf 35737416622121) (lf 35737416622121)) (lf 1035945575462789314) (lf 123710025195679)) (node (node (lf 1302559) (lf 141304224555201) (lf 1302559) (lf 1302559)) (node (lf 104465954168998) (lf 117659958689846) (lf 104465954168998) (lf 104465954168998)) (lf 15906480331) (lf 130307497435301)) (node (node (lf 125905692598437) (lf 3424553) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115557138605) (lf 126459138850916) (lf 106115557138605) (lf 106115557138605)) (lf 48933972369429) (lf 61030076801099)) (node (node (lf 58827026571307) (lf 3490133) (lf 58827026571307) (lf 58827026571307)) (lf 9445602264933595545776) (lf 12765570287955624935450) (lf 132507192090831))) (node (node (node (lf 100615985488019) (lf 1925307) (lf 100615985488019) (lf 100615985488019)) (node (lf 132504104607917) (lf 3539327) (lf 132504104607917) (lf 132504104607917)) (lf 110514274869385) (lf 106390194929471084095537232)) (node (node (lf 12819095707) (lf 3482023) (lf 12819095707) (lf 12819095707)) (node (lf 106115288703145) (lf 128655343566906) (lf 106115288703145) (lf 106115288703145)) (lf 6375989319) (lf 108203214782563297027211302)) (node (node (lf 10847144907794660253730) (lf 3506485) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 4362592315) (lf 120960574849172) (lf 68726792478821)) (node (node (lf 1053944579064430763) (lf 3277151) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 13624729795) (lf 68725718605901) (lf 62129856913489))))) (node (node (node (node (node (lf 141841429446674) (lf 111225898279995991998988336) (lf 141841429446674) (lf 141841429446674)) (node (lf 3020251173) (lf 3440993) (lf 3020251173) (lf 3020251173)) (lf 46734412128323) (lf 68725987057741)) (node (node (lf 117658348609682) (lf 68726792364093) (lf 117658348609682) (lf 117658348609682)) (node (lf 1080969475564880040) (lf 1523770) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 119311039013061) (lf 141302345490653)) (node (node (lf 8191210140627843104918) (lf 3211529) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1531963) (lf 117660629778496) (lf 1531963) (lf 1531963)) (lf 14027448519) (lf 130857454854342)) (node (node (lf 100617059377319) (lf 3473719) (lf 100617059377319) (lf 100617059377319)) (lf 4362592287) (lf 103367511432038939215151174) (lf 68727060930661))) (node (node (node (lf 385055) (lf 9445818464107210014928) (lf 385055) (lf 385055)) (node (lf 12684992677) (lf 3424615) (lf 12684992677) (lf 12684992677)) (lf 125908377247941) (lf 139103322218653)) (node (node (lf 120407060603027) (lf 8657952863) (lf 120407060603027) (lf 120407060603027)) (node (lf 93091568025198314593337380) (lf 109962437656616) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 58829979639883) (lf 9445746397716005191840)) (node (node (lf 6644080675) (lf 3522835) (lf 6644080675) (lf 6644080675)) (node (lf 855787295844155546) (lf 138551887888456) (lf 855787295844155546) (lf 855787295844155546)) (lf 62128917192781) (lf 13282160193960349040712)) (node (node (lf 31339370061861) (lf 3547567) (lf 31339370061861) (lf 31339370061861)) (lf 864796144030826654) (lf 48934106603593) (lf 132507057823917))) (node (node (node (lf 5570256915) (lf 13651122103079349665842) (lf 5570256915) (lf 5570256915)) (node (lf 11879702695) (lf 3441009) (lf 11879702695) (lf 11879702695)) (lf 118210990497987) (lf 53332690001951)) (node (node (lf 10805813403) (lf 8657838145) (lf 10805813403) (lf 10805813403)) (node (lf 34638307680279) (lf 119858847760436) (lf 34638307680279) (lf 34638307680279)) (lf 6241755211) (lf 59930162520101)) (node (node (lf 55528894308389) (lf 3277089) (lf 55528894308389) (lf 55528894308389)) (node (lf 68723570810925) (lf 123159932829786) (lf 68723570810925) (lf 68723570810925)) (lf 5839167571) (lf 128108474212521)) (node (node (lf 128104984289445) (lf 3244363) (lf 128104984289445) (lf 128104984289445)) (lf 106115691323553) (lf 1794139) (lf 7584211023))) (node (node (node (lf 117110136283283) (lf 17248755897) (lf 117110136283283) (lf 117110136283283)) (node (lf 62126769446957) (lf 3416479) (lf 62126769446957) (lf 62126769446957)) (lf 57729259987013) (lf 1008928926708973774)) (node (node (lf 2080595991) (lf 1157563658807279808) (lf 2080595991) (lf 2080595991)) (node (lf 1515577) (lf 128655075131446) (lf 1515577) (lf 1515577)) (lf 15906480325) (lf 1062977070777794724)) (node (node (lf 1026919682362613922) (lf 3244331) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 139100905971885) (lf 131956831289446) (lf 139100905971885) (lf 139100905971885)) (lf 102762974726248130400632852) (lf 13355929156955920744490)) (node (node (lf 58827831861283) (lf 3473751) (lf 58827831861283) (lf 58827831861283)) (lf 1597507) (lf 14967070923) (lf 131407411994799)))) (node (node (node (node (lf 13020446866) (lf 132507192107217) (lf 13020446866) (lf 13020446866)) (node (lf 7315267629) (lf 3539297) (lf 7315267629) (lf 7315267629)) (lf 55531042054213) (lf 105180088500219139439820828)) (node (node (lf 50029859676187) (lf 14020102025498287898684) (lf 50029859676187) (lf 50029859676187)) (node (lf 3557187619) (lf 1753174) (lf 3557187619) (lf 3557187619)) (lf 128107668971721) (lf 123710025179297)) (node (node (lf 1297071879269629980) (lf 3244301) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 33539064487979) (lf 126456722931776) (lf 33539064487979) (lf 33539064487979)) (lf 14966972619) (lf 130857387475110)) (node (node (lf 127005338427555) (lf 3440955) (lf 127005338427555) (lf 127005338427555)) (lf 4228309039) (lf 103367511432038389123694614) (lf 68727060930605))) (node (node (node (lf 1433759) (lf 9445818464106941382832) (lf 1433759) (lf 1433759)) (node (lf 1433647) (lf 3309929) (lf 1433647) (lf 1433647)) (lf 1026937276964839618) (lf 8265136760400524181660)) (node (node (lf 981871590655615122) (lf 1720445434319454302) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 93091568025198314593222676) (lf 123156577386536) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 113813212455107) (lf 6913040483)) (node (node (lf 6644129827) (lf 3277077) (lf 6644129827) (lf 6644129827)) (node (lf 35738222026781) (lf 125358553464916) (lf 35738222026781) (lf 35738222026781)) (lf 123709085573325) (lf 128108608659625)) (node (node (lf 89462576903014139050622984) (lf 3342661) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 35738356260897) (lf 1549291054346977352) (lf 139104127590573))) (node (node (node (lf 10403111059) (lf 7852564565) (lf 10403111059) (lf 10403111059)) (node (lf 12819226795) (lf 3391859) (lf 12819226795) (lf 12819226795)) (lf 127008023060679) (lf 6376087631)) (node (node (lf 10805813397) (lf 70926084087873) (lf 10805813397) (lf 10805813397)) (node (lf 93696104703966975552176150) (lf 128654940913716) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 7315529805) (lf 107598382910851810972958756)) (node (node (lf 95119098552483) (lf 3309861) (lf 95119098552483) (lf 95119098552483)) (node (lf 106115557187765) (lf 131956025983066) (lf 106115557187765) (lf 106115557187765)) (lf 6107619411) (lf 8855486620552901755048)) (node (node (lf 8560118009301034123428) (lf 3178833) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115557105825) (lf 51133398278171) (lf 61030076833839))) (node (node (node (lf 116560313417877) (lf 17181638840) (lf 116560313417877) (lf 116560313417877)) (node (lf 11216124835161333678124) (lf 3539325) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 44535120437257) (lf 1004422578034032798)) (node (node (lf 6375596055) (lf 3219847) (lf 6375596055) (lf 6375596055)) (node (lf 35737953542185) (lf 109963645616186) (lf 35737953542185) (lf 35737953542185)) (lf 5436465227) (lf 57731273252903)) (node (node (lf 30239321546787) (lf 3178801) (lf 30239321546787) (lf 30239321546787)) (node (lf 9298023808194401697948) (lf 138554572243056) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 121510599237829) (lf 15906726091)) (node (node (lf 129204361732267) (lf 3277145) (lf 129204361732267) (lf 129204361732267)) (lf 6644342851) (lf 53332555817045) (lf 1080995317645164718)))) (node (node (node (node (lf 368669) (lf 141303419363505) (lf 368669) (lf 368669)) (node (lf 90673421238059478307651620) (lf 3375461) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 117111478853827) (lf 123709890977949)) (node (node (lf 50031738740763) (lf 17249050845) (lf 50031738740763) (lf 50031738740763)) (node (lf 3691405331) (lf 1884262) (lf 3691405331) (lf 3691405331)) (lf 8560226109437932765320) (lf 123709890961617)) (node (node (lf 123708011454621) (lf 3162383) (lf 123708011454621) (lf 123708011454621)) (node (lf 11584834534455804051482) (lf 116561655005256) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 16040845519) (lf 57731273498665)) (node (node (lf 1035923583082487970) (lf 3309885) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 106115691405487) (lf 122609976533143) (lf 132507057873125))) (node (node (node (lf 1204243) (lf 958547) (lf 1204243) (lf 1204243)) (node (lf 7449485359) (lf 3457387) (lf 7449485359) (lf 7449485359)) (lf 47834058006599) (lf 9298167940976408625308)) (node (node (lf 4093878299) (lf 14093888997944969642046) (lf 4093878299) (lf 4093878299)) (node (lf 103915996881045) (lf 131952670539816) (lf 103915996881045) (lf 103915996881045)) (lf 120410416439491) (lf 7181492323)) (node (node (lf 11476983971) (lf 3227927) (lf 11476983971) (lf 11476983971)) (node (lf 68723570860085) (lf 138552693194836) (lf 68723570860085) (lf 68723570860085)) (lf 123709085556937) (lf 15638257865)) (node (node (lf 97318121824421) (lf 3342663) (lf 97318121824421) (lf 97318121824421)) (lf 96718788228420168508112928) (lf 123709622509769) (lf 9298240007368015970476))) (node (node (node (lf 46731190509587) (lf 974951) (lf 46731190509587) (lf 46731190509587)) (node (lf 16040583343) (lf 3539315) (lf 16040583343) (lf 16040583343)) (lf 127008023109831) (lf 105784551419033653416149022)) (node (node (lf 14832345237) (lf 17249050817) (lf 14832345237) (lf 14832345237)) (node (lf 105015777091735) (lf 105565330604086) (lf 105015777091735) (lf 105015777091735)) (lf 14027432139) (lf 130307766132933)) (node (node (lf 125905692565667) (lf 3309863) (lf 125905692565667) (lf 125905692565667)) (node (lf 103916399665309) (lf 128657893703776) (lf 103916399665309) (lf 103916399665309)) (lf 6107586579) (lf 59930565173323)) (node (node (lf 8560118009301034107016) (lf 3391829) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197695649) (lf 50033349713947) (lf 7449927727))) (node (node (node (lf 47832447049751) (lf 2072795) (lf 47832447049751) (lf 47832447049751)) (node (lf 132504104607919) (lf 3441023) (lf 132504104607919) (lf 132504104607919)) (lf 114912455614661) (lf 70925010329693)) (node (node (lf 12819112095) (lf 3350935) (lf 12819112095) (lf 12819112095)) (node (lf 106115288719529) (lf 123157785346106) (lf 106115288719529) (lf 106115288719529)) (lf 5302214727) (lf 108203214782563847118798886)) (node (node (lf 56628540153895) (lf 3391797) (lf 56628540153895) (lf 56628540153895)) (lf 1564735) (lf 120960776315076) (lf 68727060930667)) (node (node (lf 129204361715875) (lf 3490139) (lf 129204361715875) (lf 129204361715875)) (lf 6644392003) (lf 51133398294605) (lf 70926084202605)))) (node (node (node (node (lf 1417373) (lf 132507057856689) (lf 1417373) (lf 1417373)) (node (lf 15906218155) (lf 3506533) (lf 15906218155) (lf 15906218155)) (lf 125908377182403) (lf 123709890928845)) (node (node (lf 87421711769747) (lf 141304224653533) (lf 87421711769747) (lf 87421711769747)) (node (lf 33538661834789) (lf 98967321215016) (lf 33538661834789) (lf 33538661834789)) (lf 1663051) (lf 141302345441489)) (node (node (lf 123158188531868) (lf 3293455) (lf 123158188531868) (lf 123158188531868)) (node (lf 12819341499) (lf 125357748158536) (lf 12819341499) (lf 12819341499)) (lf 62127843434569) (lf 62129454227529)) (node (node (lf 26940786663461) (lf 3408193) (lf 26940786663461) (lf 26940786663461)) (lf 105015911309471) (lf 999917878962077846) (lf 130307900350669))) (node (node (node (lf 5570207763) (lf 974899) (lf 5570207763) (lf 5570207763)) (node (lf 4228243495) (lf 3309935) (lf 4228243495) (lf 4228243495)) (lf 56630687883331) (lf 6510338139)) (node (node (lf 6241394717) (lf 8658067553) (lf 6241394717) (lf 6241394717)) (node (lf 103366241058964) (lf 105565196386356) (lf 103366241058964) (lf 103366241058964)) (lf 1053962173398221003) (lf 7181459491)) (node (node (lf 55528088969251) (lf 3244315) (lf 55528088969251) (lf 55528088969251)) (node (lf 35738221977629) (lf 126458199326806) (lf 35738221977629) (lf 35738221977629)) (lf 1080978823360118984) (lf 132506789388489)) (node (node (lf 101716705222823) (lf 3457353) (lf 101716705222823) (lf 101716705222823)) (lf 141300197744829) (lf 15101272277) (lf 62129856929895))) (node (node (node (lf 1243039678521843730) (lf 7986798647) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 62125695688745) (lf 3187075) (lf 62125695688745) (lf 62125695688745)) (lf 1035945575865442498) (lf 123710025162959)) (node (node (lf 2214846491) (lf 17248952545) (lf 2214846491) (lf 2214846491)) (node (lf 104465954168982) (lf 119858981978166) (lf 104465954168982) (lf 104465954168982)) (lf 14027432133) (lf 129757943210180)) (node (node (lf 125906229469349) (lf 3457321) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115557138589) (lf 128658162139236) (lf 106115557138589) (lf 106115557138589)) (lf 51132995624981) (lf 61030076801067)) (node (node (lf 32438613270563) (lf 3539285) (lf 32438613270563) (lf 32438613270563)) (lf 9445602264933595545760) (lf 12765561280206010400794) (lf 132507192090799))) (node (node (node (lf 118208171532435) (lf 1794235) (lf 118208171532435) (lf 118208171532435)) (node (lf 132504104607913) (lf 3211649) (lf 132504104607913) (lf 132504104607913)) (lf 119311039013063) (lf 106390194929471084095537184)) (node (node (lf 14966579355) (lf 3514795) (lf 14966579355) (lf 14966579355)) (node (lf 12953526453) (lf 131953878499386) (lf 12953526453) (lf 12953526453)) (lf 7449731143) (lf 131407277777095)) (node (node (lf 10847144912193109418018) (lf 3522869) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 35738356211759) (lf 990910679573102740) (lf 59930565189709)) (node (node (lf 1053944578930204834) (lf 3318163) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 111063963566275) (lf 68725718605853) (lf 70926084202545))))) (node (node (node (node (node (lf 1335443) (lf 111225898279995991730552880) (lf 1335443) (lf 1335443)) (node (lf 7315234859) (lf 3473761) (lf 7315234859) (lf 7315234859)) (lf 55531042021443) (lf 68725987057693)) (node (node (lf 117659959222418) (lf 14020102025498824900700) (lf 117659959222418) (lf 117659959222418)) (node (lf 1080969475564863656) (lf 1572928) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 128107132035269) (lf 123710025212065)) (node (node (lf 1318945) (lf 3227913) (lf 1318945) (lf 1318945)) (node (lf 34638710399027) (lf 119859653066816) (lf 34638710399027) (lf 34638710399027)) (lf 14966989007) (lf 130857454854310)) (node (node (lf 127005338443943) (lf 3522871) (lf 127005338443943) (lf 127005338443943)) (lf 4228341815) (lf 103367511432038939215151126) (lf 62129722662989))) (node (node (node (lf 647199) (lf 9445818464107210014896) (lf 647199) (lf 647199)) (node (lf 15906218149) (lf 3457383) (lf 15906218149) (lf 15906218149)) (lf 954875284611965122) (lf 139103053717709)) (node (node (lf 102815008776339) (lf 8657952831) (lf 102815008776339) (lf 102815008776339)) (node (lf 93091568025198314593337364) (lf 116559507521576) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 58829979607107) (lf 9445746397716005126304)) (node (node (lf 2886000675) (lf 3178773) (lf 2886000675) (lf 2886000675)) (node (lf 1548349) (lf 117661971955796) (lf 1548349) (lf 1548349)) (lf 62128917192777) (lf 132506789404901)) (node (node (lf 31338833158153) (lf 3178821) (lf 31338833158153) (lf 31338833158153)) (lf 860289795624386718) (lf 53332287348809) (lf 139104396091597))) (node (node (node (lf 82814444134824463330082835) (lf 8389566565) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12819243183) (lf 3457393) (lf 12819243183) (lf 12819243183)) (lf 127007083520195) (lf 6510338127)) (node (node (lf 10537361557) (lf 70926889525345) (lf 10537361557) (lf 10537361557)) (node (lf 93694038668630720082395158) (lf 123157382692916) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 7315497035) (lf 55531981545509)) (node (node (lf 55528894341157) (lf 3457315) (lf 55528894341157) (lf 55528894341157)) (node (lf 68723570810909) (lf 125358956118106) (lf 68723570810909) (lf 68723570810909)) (lf 6107603027) (lf 16175145161)) (node (node (lf 128105521160357) (lf 3260747) (lf 128105521160357) (lf 128105521160357)) (lf 141300197744817) (lf 52233044189259) (lf 7584210991))) (node (node (node (lf 117110136348821) (lf 15638143161) (lf 117110136348821) (lf 117110136348821)) (node (lf 62126769446953) (lf 3441021) (lf 62126769446953) (lf 62126769446953)) (lf 48933703852103) (lf 1008928926708973726)) (node (node (lf 4228112411) (lf 3162371) (lf 4228112411) (lf 4228112411)) (node (lf 35737953558581) (lf 131953610063926) (lf 35737953558581) (lf 35737953558581)) (lf 15906611405) (lf 1892455)) (node (node (lf 1026919682631049378) (lf 3260715) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 139100905971869) (lf 138553901154406) (lf 139100905971869) (lf 139100905971869)) (lf 102762974708232082422267924) (lf 13355938164155175485482)) (node (node (lf 10994520702001000833058) (lf 3490135) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 4765294659) (lf 14967070875) (lf 1080995317913796814)))) (node (node (node (node (lf 17717329929) (lf 141303419363561) (lf 17717329929) (lf 17717329929)) (node (lf 4094009381) (lf 3162467) (lf 4094009381) (lf 4094009381)) (lf 55531042086981) (lf 105181121531399715726917660)) (node (node (lf 32437539397651) (lf 14020088509751603462204) (lf 32437539397651) (lf 32437539397651)) (node (lf 3557187603) (lf 1785946) (lf 3557187603) (lf 3557187603)) (lf 119311039013001) (lf 141302345490641)) (node (node (lf 1297089471455674396) (lf 3260685) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 33539064487963) (lf 128655746220096) (lf 33539064487963) (lf 33539064487963)) (lf 16040714443) (lf 1908841)) (node (node (lf 127005875298467) (lf 3506491) (lf 127005875298467) (lf 127005875298467)) (lf 4228309023) (lf 122610110881991) (lf 68726792429645))) (node (node (node (lf 1695903) (lf 9445818463007429755056) (lf 1695903) (lf 1695903)) (node (lf 3288719403) (lf 3359083) (lf 3288719403) (lf 3288719403)) (lf 1026937276964864197) (lf 9298167940976811344028)) (node (node (lf 1286173) (lf 1720445434319454270) (lf 1286173) (lf 1286173)) (node (lf 103916265447589) (lf 125355600674856) (lf 103916265447589) (lf 103916265447589)) (lf 120410416455883) (lf 7181475939)) (node (node (lf 87650737709102135901454371) (lf 3326229) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 68723839311931) (lf 126458065109076) (lf 68723839311931) (lf 68723839311931)) (lf 123709085573321) (lf 16175145191)) (node (node (lf 89464347826477860678582308) (lf 3162439) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 96718788228421268288241712) (lf 123709622509781) (lf 9298240007368016167116))) (node (node (node (lf 84672462880915) (lf 7852564533) (lf 84672462880915) (lf 84672462880915)) (node (lf 16040452267) (lf 3424627) (lf 16040452267) (lf 16040452267)) (lf 118211393151171) (lf 6376087583)) (node (node (lf 12684894365) (lf 14167680481138104336448) (lf 12684894365) (lf 12684894365)) (node (lf 93696104730989123407757334) (lf 131953475846196) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 6241755205) (lf 107598678058756990325784612)) (node (node (lf 99517145063587) (lf 3162407) (lf 99517145063587) (lf 99517145063587)) (node (lf 106115557187757) (lf 138553095848026) (lf 106115557187757) (lf 106115557187757)) (lf 5839151171) (lf 1925227)) (node (node (lf 8560081976655523119240) (lf 3211601) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197728433) (lf 51133398212635) (lf 7449960527))) (node (node (node (lf 1237015) (lf 15571026104) (lf 1237015) (lf 1237015)) (node (lf 97318524526761) (lf 3359103) (lf 97318524526761) (lf 97318524526761)) (lf 57730333810761) (lf 1843297)) (node (node (lf 6375858207) (lf 3227907) (lf 6375858207) (lf 6375858207)) (node (lf 106115288719541) (lf 116560715481146) (lf 106115288719541) (lf 106115288719541)) (lf 5436465223) (lf 61029808365607)) (node (node (lf 56627600613411) (lf 3211569) (lf 56627600613411) (lf 56627600613411)) (lf 9298023808194401632412) (lf 121510599237781) (lf 1071986469458493610)) (node (node (lf 102815948431523) (lf 3359067) (lf 102815948431523) (lf 102815948431523)) (lf 5033746499) (lf 53332555817037) (lf 1076488969238724782)))) (node (node (node (node (lf 630813) (lf 132507191877809) (lf 630813) (lf 630813)) (node (lf 11879686315) (lf 3391845) (lf 11879686315) (lf 11879686315)) (lf 125907571876035) (lf 121510733455565)) (node (node (lf 50031738707987) (lf 17249050813) (lf 50031738707987) (lf 50031738707987)) (node (lf 3959840803) (lf 1917034) (lf 3959840803) (lf 3959840803)) (lf 8560262138234951729288) (lf 141302345474265)) (node (node (lf 105563922088092) (lf 3211535) (lf 105563922088092) (lf 105563922088092)) (node (lf 11584834534455803985946) (lf 117661166649416) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 8781650092566125297862) (lf 62129454243913)) (node (node (lf 1035927981128999074) (lf 3277119) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 106115691372719) (lf 122060287959238) (lf 132507057873101))) (node (node (node (lf 1543675923) (lf 958515) (lf 1543675923) (lf 1543675923)) (node (lf 3154468903) (lf 3309933) (lf 3154468903) (lf 3154468903)) (lf 56630151028807) (lf 1826911)) (node (node (lf 6241361947) (lf 1720439936224313406) (lf 6241361947) (lf 6241361947)) (node (lf 103366442524836) (lf 138549740404776) (lf 103366442524836) (lf 103366442524836)) (lf 129206509461699) (lf 6913024067)) (node (node (lf 93469629776035) (lf 3277079) (lf 93469629776035) (lf 93469629776035)) (node (lf 68723570860077) (lf 119861129461846) (lf 68723570860077) (lf 68723570860077)) (lf 132506252353741) (lf 15638257833)) (node (node (lf 101716168335525) (lf 3375433) (lf 101716168335525) (lf 101716168335525)) (lf 106115691421881) (lf 15101272279) (lf 9298226494919463764140))) (node (node (node (lf 46732801122323) (lf 974935) (lf 46732801122323) (lf 46732801122323)) (node (lf 8781505959783715651750) (lf 3342709) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 963883583378350274) (lf 123710025195735)) (node (node (lf 14832607389) (lf 141304224686305) (lf 14832607389) (lf 14832607389)) (node (lf 101717107859607) (lf 109963377180726) (lf 101717107859607) (lf 101717107859607)) (lf 13758980293) (lf 130307766132901)) (node (node (lf 125906229436579) (lf 3375401) (lf 125906229436579) (lf 125906229436579)) (node (lf 139100906021037) (lf 131956428636256) (lf 139100906021037) (lf 139100906021037)) (lf 1744981) (lf 59930565173291)) (node (node (lf 1400875) (lf 3424597) (lf 1400875) (lf 1400875)) (lf 141300197630113) (lf 12765570287955625001034) (lf 110620845065368920025317422))) (node (node (node (lf 1252030385236402194) (lf 2072763) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 106114751766697) (lf 3473791) (lf 106114751766697) (lf 106114751766697)) (lf 119310502125765) (lf 53332690018385)) (node (node (lf 14966595743) (lf 3416479) (lf 14966595743) (lf 14966595743)) (node (lf 12953526455) (lf 125356808634426) (lf 12953526455) (lf 12953526455)) (lf 6375989323) (lf 108203214755541699262988326)) (node (node (lf 56628540137507) (lf 3424565) (lf 56628540137507) (lf 56628540137507)) (lf 35738356244535) (lf 120960776315028) (lf 62129722712141)) (node (node (lf 837765199746654370) (lf 3277149) (lf 837765199746654370) (lf 837765199746654370)) (lf 13356277955) (lf 68725718605909) (lf 62129856946257)))) (node (node (node (node (lf 1679517) (lf 141303419314385) (lf 1679517) (lf 1679517)) (node (lf 11879686309) (lf 3539301) (lf 11879686309) (lf 11879686309)) (lf 117111747322053) (lf 139103322218709)) (node (node (lf 102815008792731) (lf 141304224653501) (lf 102815008792731) (lf 102815008792731)) (node (lf 33538661834773) (lf 100066832859176) (lf 33538661834773) (lf 33538661834773)) (lf 50032947060803) (lf 123709622460577)) (node (node (lf 1335331) (lf 3326223) (lf 1335331) (lf 1335331)) (node (lf 12685107371) (lf 126457259802696) (lf 12685107371) (lf 12685107371)) (lf 62128917192783) (lf 62129454227497)) (node (node (lf 31338833174565) (lf 3440961) (lf 31338833174565) (lf 31338833174565)) (lf 864796144299327662) (lf 122060220711062) (lf 130307900350637))) (node (node (node (lf 1812127763) (lf 811091) (lf 1812127763) (lf 1812127763)) (node (lf 7449468967) (lf 3342703) (lf 7449468967) (lf 7449468967)) (lf 56630687948871) (lf 53332690034719)) (node (node (lf 4093878293) (lf 8658067521) (lf 4093878293) (lf 4093878293)) (node (lf 846777897163456660) (lf 109963242962996) (lf 846777897163456660) (lf 846777897163456660)) (lf 1679437) (lf 106993846205060452603936802)) (node (node (lf 55528894275619) (lf 3277083) (lf 55528894275619) (lf 55528894275619)) (node (lf 68723839311925) (lf 128657222615126) (lf 68723839311925) (lf 68723839311925)) (lf 1080987069898670284) (lf 132506789388457)) (node (node (lf 101716168335497) (lf 3490121) (lf 101716168335497) (lf 101716168335497)) (lf 106115691389105) (lf 14564368585) (lf 7584211051))) (node (node (node (lf 1243039680132513813) (lf 7986667575) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 62126769446959) (lf 3219847) (lf 62126769446959) (lf 62126769446959)) (lf 1646665) (lf 123710025162911)) (node (node (lf 2214846487) (lf 17248952513) (lf 2214846487) (lf 2214846487)) (node (lf 101167352037526) (lf 123157516910646) (lf 101167352037526) (lf 101167352037526)) (lf 14832771277) (lf 129757943210148)) (node (node (lf 125906229502117) (lf 3522857) (lf 125906229502117) (lf 125906229502117)) (node (lf 139101174472885) (lf 131956697071716) (lf 139101174472885) (lf 139101174472885)) (lf 46734814781461) (lf 13355938164705535475786)) (node (node (lf 58827831877675) (lf 3359063) (lf 58827831877675) (lf 58827831877675)) (lf 9445602264933595480224) (lf 12765570287405265141786) (lf 132507192058063))) (node (node (node (lf 118209782145171) (lf 138554170359994) (lf 118209782145171) (lf 118209782145171)) (node (lf 864788446912544936) (lf 1376296) (lf 864788446912544936) (lf 864788446912544936)) (lf 128107132035271) (lf 106390194929471084095471648)) (node (node (lf 12819095703) (lf 3547567) (lf 12819095703) (lf 12819095703)) (node (lf 12416622761) (lf 138550948364346) (lf 12416622761) (lf 12416622761)) (lf 7449862223) (lf 131407277777063)) (node (node (lf 96218610196643) (lf 3359031) (lf 96218610196643) (lf 96218610196643)) (lf 35738356211743) (lf 1761367) (lf 59930565189677)) (node (node (lf 1053944579064422562) (lf 3342687) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1613893) (lf 53332555767885) (lf 70926084186161))))))
set_option maxRecDepth 524288 in
private def p1835596 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x25fe64e897e9aa71eec4564d51833a200a6a7c7710d91353622687350b7212626a5c5b910dd35260ba86f49a8f16a46a2c5270cf5350e14488f782ea211437a88f7149935064618381193634fe1648d3d94ea260e52d89829a7729d469cca5b144934de4268145054a2ffc5e74d3594f223f42b04d33870e22da698c9e114ca29325cdc85b0a8a10e4206858517361582649cc931a3d34be13388029a5b10342b04d2b8a8a1582694c2f919c9349e3df88ac9a4b10c424a4c9f918a327a644c6af0ee61efc4608c890d95348e63f86ca9a430bfc4354d1f8a8a159268ec18f0e19346e0c7870893470dec60c48ff91fe268a68cc4391a2f1f243794d158c8622b2689c5450c02159463a888e9a230a4416548f991f22862687c2f3056d343629388009a171f2437a4d0988161b22683c54f11cd34161bb82ca9a071dec4444d018e5e234443548eb94be23aa5cacb95005533fe14482ca99fb1d9c3b084c7095133ee0b586f49213242400d4cf9881a1b22474cc090d91239e47488e699ef10e42c24cf5881a33ce3648a1b0ac128f601587d7123a27f451e4cf183be07942ec85d70126025c677c4a709462e2a676cbff0d9533ae461837b1165270652e89c086db0fe426b842c86d70db400e836a99d304c416b82ba9203222c530890114de2e12673c2a905560b9419383e299cb06240e94c0f86c6303a671c4e109ba1b72670c7e1031a1c1a66fc2f505b532d622a8cb499bb02842f44cdb89c6109a66cc45319aa1c142cf87e10fbe335e040803299ab002c2298cd38e0a334638487e10325333e5a885b7167533366658b1b0b6e2c5a665c5b90b822ce2664c4e30859330e6618cc9154a1c7c58e4cc98e461c745574cc78fc220b2662cb3b0e222cf2661cb5f16461c8455a4cc1997e2c7c3908ab0997f1c4c38a8aa4945f24045178a4b0ebe17444224cbd86be0ae265dc44b0e092ee63f08bb8997320bc1248824996f089c01149bd949226f265ac7df0e0932ce3b886dc996310c43864caf870e31aa656c381115d32ae50a87c11953240453788b6994f05ac16f4ca5910e328e5fe8a6099431f046284c9f8c86326a64eca711429326e42c8381116132663218c6b192f2f942c24c9594b6278a649cb9b0b09277e53889de932f2f4c50a439180560e4448d8a3b132d324621c86f2991f24c452e894098af13c462b4c8d869a0ada48fc9ff11eb00ac47a891e99170cd418a4c8998fe22b24eac9d514ca280a643c3f708b1321642a87d31159320e179886e99031e8c011495f91fe257a4adca5b12b531fe5fe8a1498fb31dc4454c7b98122f3a63cc4230db9313e3d38c4e98ef23e44bb4c7591f2275a639c7c118e31ab437946d38d5a1bda366c6cd10661b4a637c39305b931b60c4870698d7190c42b88b098d3144c4164c67889a1c12632c8ad18c72ff45004c6184a200ca5cccb9914dd317e397886898bb0bcc4364c5b92ea267262cc68118af13cc4564c5585fa21b24baca6512e9314e32b859898a32ff44574a1794ca285a627c7a9004531363a3886898971f2437d4c4992fe29c44cd493994ba24e2623c74b1801311608183a48ad722c427f88ae8ac7158c41a856a988700ac04d89171277297c49d4c418b7e21ba61fc58509fa22b261ec35f05de0f7261dc425004530e617982dc92bb0cbc44548fb91f6257261bc84512e629c45254c358f5a008a619c73718630c044354c2f826607e2616c93b14be24ca615ca6514c530a62db8c2791c221a2612cbfd12e5308e2d9886e984316cc4364c1f85fa21aa60ec5b910d1306e5c3897291ef23dc5114c198c7a22c260bc6370b31305617782dc9827198c2cf4c118f761c1a4bec8ff12f9303e1b0802293b70bc416f48fd91fa276a606c8d510d9302e469886c9813159c50dca1b14922762603c9db141625ea602c9b9180729944ea4c0185fe21ba5ffcba112f12ff65388a6e97f717c44454bf9886e1bca5fbc5bd10d1254e52c895297eb2354156c2f710d50a8e151883705592fce1898989920226225f8c2f710d92fbe2268bdc97db1ca443449bf91fa26fa5f5c5bf10d12fa62c28be7916e2f964f18a5b14e92f8e17e8be191be21aa5efc44d0e1126ce52c89b297bb16c42cd4bdb85e60b7a5ecc8dd10d12f5e49f89679476259a5eac28b066a0a925e9ca7114412f462718022979f213420686ce979b1ab43654bcb86b6008a5e4c54710892f1e2d98598978b08bc0f34bc387d2130c2548413138229744d34bc18dc21b7c27287a500452efe37086df09ca109a5d8c51317612ef635787730ec12eee0c187370e112ee63ef8032976f1abc3bd875e976b29845d9ca71145d2ec612a8032975f212c19f88bf11112eb63de8b52975701d40398ba697532614513ca49144d2e9e0bb817916ef2ddc0024ba580a215925d1c05105512e8647d8a1a973f05145564b9d82ea0b225cdc9df173324044e943598dc61b743a1816086af0d641ab8022972f136c0114b95922e2e4e00d88ed91da242a5c8c7bd0de9239e4738004971f015c5c6c0591717001400d88e714ba24225c4ca5d11cd2e1e538897e970b21641c388ae97071e145c0c33f11112dfe226859696fb103458d4b7b90b61bca5bcc4b507f92dde01588eb14be245a5bac917005523e647c8a6696e706243844b71829e0aea5b7c0c70045) (ReplayFast.packedGroup 6 0x253a498ca5d1261251e52d8946808f296c02349f194ca29324f7ca6513e1262e532898a924b29c449249a594e227ba48dc9a5123526464d289909227282c48949e7941627d24e5ca0b13cd14065248500842b292410a412f949204ba429ca5710a5211652a884492d7294c4224947949e2112492ca4b1089248e52888448d7f284435f4921941e1afa48eca130d7d14064e58500842b25ac10a412f928e04ba023c921008d246e49280469227248c023402b923a00aa487c91b0055006e489801a921b243400d48f3921e006a002c8f3000923c6478800491df23bc0024bab90ba2eaa710c85d1c4137564268dd49b7f1c446df4a4790ae291a726c85b1c9934de3908d369b931e146e44d4190b235026f4c84f1bd137664268dd89bc71ab46f14cf58e2633d2689c8491a25389641e8e24973721345cd4b83908e2e0a749c8591d2538a642c8e289d33212c74c4e0f918e383a75fc8571a2931ce42a8c729a07211c6814c4b8d6a312a720c7111c813af63a18c309aef212c6bb4c9d8e2a32725eac84b17a93aee3a08d4a9cbb0bf46464bc585f63972101c2031789379e26b8de69d731d0c4374eb7842e0a0a75ac02106e53ace22a870c9d6329bc4574eaf822a0f8a756c5150a0e20b2755c8270a1220ba754c46110013a9e45e8b2a9d4b0fdc3844a35949228d2751c2a512ef296c4bb4e978c962ca2518ca651461245e06283dc92173a643e7802b122e297c4858e970f061e0400d4ea188421b9274fc4530b853a763cb87990045245648a802a9d3708740fc4d5d8872357274cc607068e222a74bc889110e0d1c1a2860500353a56120823f05913a4e1c78e918c9222c2747c0c1054d244600d89fd12213a36325854d0b093a2e053800c9d131dd44444e878be22ca2742c69f105d35ae41384e11059291e45d85271ad63452503ca471492281a741c0f707c13a0661589e09c8f391c4004e7f9a4e39f66518d809cf71ab459648eb91d60012476c269003623b44b74e798036104448689ab94b226aa4d4ca5f1351278e52d89e30b0d39de3838b2e9ceb1dcc5984e738f7610c43824e7194de200a737c5f1110d39b6003804d064a21ec0fc4e6b90ba05dc35c86f49cd3136c3da4e678e9639962dc88709cc71f244564e61888a166a72fc775166139760ae8c8c9cb703c406281189c9b39343794e598b82395e00981d49cab1d0c4354d6989c610ba510cd691441394e1f083db019e0462728c4b707f9393e2a68b289c9b20fc2c44e4b91c614e44164e499006391e4448e459856290a640c4210db91ec63d28c808f5f1ebc01087b0935f29744d74e438d961b3435884109c831ab442a8e3f8f821bd271ec2bb0092382a71dc18905b5348e6918d269c731c7c6974e3785220e1c18a4e35970a22bc719c37b15a938c642c885715b538be42b8b3c9c5b063c17147b3803e00743d943a181fe040c5e3439f874200b41cf4e2b94ce2814303888b017619f2714c38f0ca622c2713cd6b170938964208e239b6a22ba710c6f9144b289452d8e1f94ea22ba70ecaad16ae2bd4133837b075d386e22b85050a2620a270cc32510f6093c0fc4e178c52189c0114e158c4618940114e138c821a04277858486d3007c01083689c23040c1d14e0f8a4e1ef438b8775100138362d18d2a9c170aec15b80d300d5382657d832f161d381e270853a9c0b232c6cf4cf58d5a33d2701c2eb052238061bb82c89bff1d246904cf38a8e16a46794a4d949a21126fec85d02ea375c3794dfb881a2a226fccaef15da2bd45798df78b52151c6964df58b7231326f9c0c9004537c6145828915a537be428884f16592f262068bc90d922e845284ded8b662a326f4c1451bd232726f5c6ad0d5e2d8a48aca5d122937a65ff82a49bcf0fe425d4de58b7e2c626f1c6f3132e1b22698c8451a6216126f0c84f1525377e2d985769bbb00ac03b891b147624da6edc28b054937662b08a1b0d9d36b642d8dac9baf2ea41644dd58e2210342388c050ac1374e533888e9ba31dec4434dcf84ce20226e6c8490f0a10346e5c88718ea15824ebca5b13ad372642388c70e3a221c6e3c8f90d95286652d8a189b6b36d453b4dc1870237026e2c8df18bd370e46f8c549b830a246cf82e71b7536fe3c28c731ade221a4ddca5b137536f62d88b7e9b77299c6dcc983059536de03282b8930f26944c34db5944e1bca6d9c00908a6020c2cf4a6394ca298a6d8c2891b5f05141544dad8b0a1bcc6d5ca2713c936a6388885518e634ec4584d458b4e35126d3cd3b115936963dd88ae9b470dd416d4da18e521c1a531ca63110d367e19f884b111536762a68cf69b3729dc6ccc8071b2f29245234d958872364e29384709b23057439686e09b1f0dec4574d8d8ee6361a6c5c7c10872362664b88ac9b0f1abc3654bab85962eac1644919923200aa6c2c7270db9360e69e82ca9413282c5044d818eea221a5dacbb50ec135fe20e86dd0dfa0ff26bec7710dbd35ee17b83e09af30c9c4454d77866a222a6bac06f009d35ce4ef8a00971300145c489409ae31f044564d6f97a629826b6ca6d12fa0a926b5c80114df29bc6b4ca711481359e651888a9acb328c4564d638cfa222c6b0cc2b1405357e3de8d5d8d6a1bca6adc2890549356604585d89aab01446aa4d5780ca0af26aac3ff0af1327642781451799)) (q (ReplayFast.packedGroup 6 0x3d1e50485851e773cec33d4f339e662a2a79fc26714a13cf6209800513593cee1f984ef0aca158402b846109923cea795c987059137e67958df89e630a2c4f84df99e022bd45778af715762bcc57885ed0b4622c47a3854714ea300c4f78c951bf2383468f85d90bae117c203805900ae3d2a795ca8b1e022a3454785451e562d4456485ed0b460a2c4588a7514e629e44eb8c95128e27bc50485611a3e16141f985d70cf6130c23080571e793cae79885451e562a7456388b10bda29d45398a7913ae32544f78a090ac2347c2c285870bae19f4206840f080e02e401b8f3e9e5722c4145854514ea29cc4eb8c95128e27bc2c28f2b0bda175c27a8f1e9e573cac5ac46c79e021b1c57a8aef15ee2aec5798af10bda151c42b85a31e8e300c4f78df90ac2347c2ec85d708be101c02c80571e96272c4ef8a79140222c4456867d01c213e41208f079e0e02627a5c5850b0e3cdc07289f101320a347a4c8ef12793d1e5778af50b46215c57985470bda27845018a730b0a161c33d867d116222b427780df048223d448789b513a224fc7a485d913e6275c6fc85611e8e117c20787c10a553d2606f803f016202627a3caef15e6151c57a85ed1bf2158422f840708851b1e79a86c69e8b215c5934f4390ae2cda7a0c85716753cd642b8a8c8d8f3c043638ac1153a2b1c5648ac5158617b42a385a31e6a300c4f785610bb2175c206840f080e025404980971e7e16144e58a79116222b41c4831109f22dd44f886b311d53cfe50b84f51e6e27c414b88ef1e422714486871509561dfc5264f378d5a1acc7904f3595822b1c79b8ac28d8f2a2c1458f010d8e2d4459d8b470bda15342d18f37180627bc4f885611a3e17642eb83ed00ae02542618f350b0a3ce479ec4f51e77104c4d389af11ce1ae42214f359396277c53c8a011e6a22c279cc5850b0e13d4230867b14022ff44588ec71e1f0e246ee4935926a2462363c28b1e022a3c2a38f0f155a2aa42f685a31e72300c4f885610d5a10343638ab1154a3c6439a82e510d53ce65568aa91e6f168c2f6854713c2280c53985870cfa22c406f8f3587120dec7854f0f9e1e3cce5468f318b462a42797c6ad1e5b3b1c78dc9f114e53c3e2a38f011e363c3c5ac8f0916123cac4f08a730b0e3b1c0378adf05ee0b72795c28b13e21abc792c87316a93c3e2a3828b0bda3c944f08a030b0a161c33d867d09de037c78782e905da323c2ec89f313ae3c7c4a34c8f81be024c04b810d191e01da787c4ef028a151c79586b10d663c7c4e989dd134a25f42ec85d71bb6024c04b84c11e1d3c7e35986b10d5a158468f840d00ae3c7a795c1450a8e0a2c4a3884513e625f42ec85d714ba376c04984c106623ca60868f2791e62512792c5ed0a8e0a2c601897513de27c42b08d1f14ba17642eb86ad0d621acc357840d081e016402b80951e4216144ef8a010cf619f42768f23821a12ac4e389449e4313d478fc4431e3b00144da4f1b828a151c59c8f090bda3c6c5018a7311620e2c1c48f0a9e370a2c60189f11e32158435682e5081a2cf458b873510d53c661458c0312ea27c41548ddb0d621acc02c80570662239c4848f178bfe103c2b04f158d5a27c2789cb2b165218e45934f058d623c12788ca911e162a3a787c33117153c364a0810c9e17151c2f6867b0cfa315c4878945021a02c405c85d90aca275c4f94f0986f6297461288b09e0f24ec5ba4f058d662dda781c9c3095529761948a5c9e033bfc5a2864b16713bfe31e8643166d3bf614882c89d9738cc7654efb8af20fdc2cd4ef98a0e144424c4ef786ee0cbc1d74ef595461c7c5884ef38a4a147c5ca4ef180ce0d7415c4eef95ca1dec5704eed81ee0462775c24f04a604da774c18d0e193b9e288850d07f93b9654c8a951c1e2a22771ca851dc33b1c5414edf9532373c53f4d0b8d6a21546854edd96aa17c45a54edb9d9638cc763885515c53b661bd838715a938ce4588ec71c653b5e7638ed595ce349c5724ed38f7a1d7a768cdeb1d9f1dec3644ecd865e340a765caeb19362b4a764c6af0d913afe75f8b690ef62d7a763c859070e22c2762c6650a2a19a401681010fda1bf42cd4667805a19aa332c667005e1992761c10101092eb65d68b5498831c3c6208cc29d8329fc1758a829d7f1dd43c28b5c9d6f2d442f88b4699eb2b845cd8ab8949f293c67a88869bd336fc31885749b7f15e406a85749a2701fc16e4cf591120cd456385f1158929c60038a7098e735dc44387851591312e19a8785173631dc4444c49803e02aa529c13314a52e6e0a28bd497071c445584a7180ca299615d82b9044a058a527ca4f110d297e2df873510dd29761458a5b85da05141524a5986ee0bac1d74a578b7e29563a0886e94a321745284a5384320582528c29106ee0bac0ba82c918920eba527caf50be22bca526c1431799292e45d8dbe94931c546f44a3b909a33d2509c5a31a2528462d28b9a941f23245c14a0b917a3afa4fec71118e527d642a8c4a9333090c75b401b9332006a002c999000924be4cc892e805727f4015490f9476243a479ca3b11e523c651d88f0938f28ec4e3491d94b22472477ca5911dd252e52c894a926b296449a492b94b224aa483ca59120d1afe52f86be9387297c4e1496394be258a494ca5f1251248652e892092c329744b0494f94ba) (ReplayFast.packedGroup 6 0x24be4c689f319e20c4a10acf01125e2c9c5548b3715862ce42a3828b0bda3dc44398b3f10d216847ba8a7514e629dc53c89d7128e27bc50485650ac21aec35e8cf10bae176433e805900ae0ffc47888e709461d5404a86e1128a242409c810d0662098410a4f7591623dd41bd8b049ee31cec394874116822cf458b89b18f8231946a3492f8d823c047ca887313622b345608ac7158a15142d185ed1ee229d45398a7913ae32544f78a090aca15842c285870bae176433d803707ce128c04984610826016c49789ac9ee322c4763837b15720ab455e49b190e63c0414589b10b423ea47a88f710a8a168c5aa8f7d16a53dc65948b2f166215347be49b1951e26c45484f6987fe04e43704f3b91623dc41bd8b0693630a2c4398f010a9a26c47be8a9693633c041828faf08be26c44e58a7911620dec54382ad1dc526c63608f3b10d60b942a6828b0b0a161c2188f7f0e121eec12988ad14ea29ec4bb894711fe0fcc4d8819305820ab4543837b06520ec46ed82a70212049401b8f689f1723c449b49b184a6002c08f81311f161b7c475879b0f4226c43f584eb08853cee2a68fa51e76325a7d7c5c310d13eb60c9800b02622efa79dc28b165e17b479d8fa591623b1c1bd8ae3055a2c327cac73b0e823ea47d28ac1158e2b147ca8acf157e15142f685851f5735cc6a24fa99f522cac2d28b1a9f53168c2d38b149f4b1d04394873b1f4a2ca458c8b4d169215146c54fa797ca22b27d2c7410e521cec2a68f3916ae2d4c6c58b1a9e73153414587410e761b0479c8fa51f4e16127d2c9cb14f222c41bd8fa49f4f153421c8b15164617b43e088ad1e7729d453c89d7128e282479d4fa59396277c53c8a01116222b41c583890f823c2c5994f398a9a1ca439d8b2f1f2e2d942f68d47140a280c4eb8c9513de15942b085d90bae015c04a8f38800b1b1c0028a9a9f473e7c5744fa191fe29ea7cfcec7070e0ba47ccc1751f3100160028a809f3334f477e4f958e521d045658439157d3cbe21c8dac800b2a4478080050b423e645548f2f14ea29ec69c88ff1f3e2c141bd832905da0ebc1338f949f3f16841d48873167e21a42d0870f0e522cf468581751ede2b6a7ccc5a10b4e3e6458c8f9d8e8221a27ccc28b0a9a3e627cdc26705da0eba7cccf571efa21a47cbc7290e822c7a002cf01000a2a327cacb410e7621a2002c005151d3e4e1538315076202c401c80dd1f13026c02e892b12793e061c382ca800b001453f4f7d8d6a1f244f88f6394e622b2002c54d0516155c002837b05da0ca46358a7514e625dc64a89471316376c15385850b0e0c5409d803707e6024c7ad40059ec63e0435a86bb0d7a3e24394886910d616fc00287a11efa1b7420e84250ada228c6078225060605840988d1b0e0e3e462898456800b1d3c2a680050b0a272c53c8d271f1f3b5c7c6c2f716210016394854d0aae10c47bf87090f76094c45687eb14ea29e4275850f12ee32545048f790b0e3e2c0028a989f1700d4039800d031e2a0a7c4cf630d6a2c347c48b650f421cec36e842510d2303c2b688a29f131ad42a685571a4e1efc53a8a7314ee29e44bb8c9513de365c50485850b0e10c47c68f89163e16fc2118f8a9f131ad435e86bb0a9a1c8c7c44f8d8d6a1af435d854d0e1e1d0458f8f898a4e10d440080050eaa025c2ef4f818a9a3e047c287a10e761b742128f8918be15b44518873181e2c3a7c4c73b0f421b74211841d07fe3e0c22d8f8908721c6c2c289e5139626f453c8471115a14643dd88249f0315347c08a7514ee29e464a8d97141216142c384311f121c8c2938435087235143408f830be617bc06f8f7f0f76201c12e826317293e267c485bf08461d047c5c011092d3e264398b209f0322c44568f550f823e0c3948f5f10d53d8e2a6828b0aae34c44f8892512d610c44f08a0314e625cc4f38587116222b47b187bb02723dfc7c08f7d1f0f3e0c3e08f8590e62da27c1c87316c53e0669387c91efa2d927bfc7290e093df63d08f618e761b7a002c00511ce26d449384431a8a17cc2f78f6102822422797c8ad0f7621cc59f8d270f922d047978b3c9ef71e8436e4f79883a0ff2797c7a10e4e1b74412870508461094282853a8d8f2a4c1828f2f0d8d3dde1c5838917293cbe7808f2f15193dd676388ad1a4e2b6c3e48b4105ee3d3459e4f2f9e5e2a3a7b8cec7115a349c56e87c9169a0bdc5a48f4d8e5e21aa797c54d1e9a16847b88b5915a22adc2d3828b1e122c947b78f5115d23cbc5b34f719ee22a027b9c2911e353dc62d0854d14fe0a2c7848f6f1dc229d47ac89469edf21b47afc2f7150d3d362a68f4d1ebe2a027b6c06f05b93d9e04b8b8a9ebf29fc7b3828b0a9a3d7c4f88a7311613dae4398b0e9ed323ac49980769ecf0514145854d0aae3d7c492896b13e234c450089731396279c5398a5d1ec6161a7b2c92b12193d8e0758389115a13f44878915125a25147b085d90cfa024c0864f61851617cc2f7890906620aac01b805c9ebf3d6454d4f5d84b2041c1f04f5b80ba239c4934f598d5e3d5e4398a969eab0e1c4398ae49ea716fc7a8c73510d13d3e08686809e9b2d645568ac71e120a2c584887316aa1abc4f88d3114e6349c5ab8f4d1d8e2b7a7a6c2f710da21ac2df8b1b087237e63978b528d8f1b1c1ba8df89e972d4459d8639168d))) (q (q (ReplayFast.packedGroup 6 0xcd46ed8ff520020a9c09d80572086411e2d08faea08b19f4456867b020e13cc1ee83e1122a08844a08371015e0432821c405203f191c80f4405922a10145ba50418d5e2b3281fcacf0f822b2a81ecacd0f7e2b3a81dc73118cd1016484840511d540e635986b111d540de3218ff8a06b2d4c3e48b54a06702c448a8941021d40c65ab87bf16a940be2a4854b11d540b67bf8453177d40ae09a81f69e1f0e2c7874c17930229cc16588b100de305a814c925142a1b2a813d0230b3e40963308032a04711540195021881a1c842b0883f179d08fe11a823f035d10162a484050ac124d649a803f062924d61658e95126a01e280fcc570cf5407654b87bf1531406e5018d46a033103436650178b723d4280ac7c11619404e04d8bd703d1404680188b0a01f2d7c3df8b5ca01b2c3c3df8b10a0171abc59f500985ee2a0a803c16b1a154016457900386f62a1a800c3310282376a7ffcf290cf924f649e893f12ce07a47fd88ee9ffb1cec4354ffb8a921aec4a34ff98a8a161a7fbc32902120ec27fac28b06663fce02c82a69fe30a9c05983149fdf1d8426387669fdb24ec4b181e9063200e404d4feb8f3e1b8a7f4c7270dbd3f9e3c3852510013d560a286ad193a1f547aa4fe5821a19fa7f1c1450d9900160028fe190ea2a6a7c9ca7b11fe29cc4c58a7512ee0a2c1bd83291f253f7e0598c438476310a7eec0391f113f6e5c48314800b00145404fd982ea35027ebc7d90e0900160028a909fab1efc5c24b89932229ea10ac7290e762d4c3e08b56800b08540028b8914fd3f4e30185ff17253c46154855f907e157c3674b8995362e247628f109fa30fb42094fcd97fe0aa2788ca8f115a22c41bd838907160a2c1828a8b0a8e17b47e68f190b423c444398a0514062a5c4a389ef0eb6175a7e6cfcd0b4216e47888a89140a3f3e20689d70ac13f367b78ee297133b145c48a8e9bf315242a588e6971337e45c48f569f4b1cec54c4f1990d23dbc5498a830e523e7c54a4b899e322e227c1cd4715312e2653a8f830b4229cc1458fc914f228244f78a8b0a8e17b44a385d90cfa1af40498097012a2e240864f83851621a44368f830a8e3df47d28a929f472c2c3948b0c9f072cb4581872905ee2cbc7cf8ad89e3329cc4f7898b05160dec19483131516151c2f68cf09bf329d44eb8df91e320b9443685a10b722a2c54485470bda34b278cc14505163e0c539883f1f46168478c8a8a9f471ab441f8a7315162a5478c8f511f1f16a45444f8394e627c42a38873166137e6539828b0d5e27c42edc5471515085600282150bb62d645a88ac70b6621b479d8f250e1e0b942d9828b155a05143578d55130226745398df916120bdc56f8ec7070e0b2c70ec63700de2f1a6fcc30506f60ca44578e1d0f9237e22edc5db150132262aa88ee8bb7085400285db191229fa7aac6cf16ea13445c94c8995263b147c78c889d8b18f45474c899eaa2a6c7848f83028a0a2c2d98f3b1ea2317c4368c8905ca16cc4ba82a900a2377c2bc86270852002c1fb8efb0b2e040476286690e1a00c416b81929eab3c247cf8f5516262ba42d98bf09eab1ab47848145051616cc43682e51aaa322653988b11ede3d522edca7f042a00142ed8b4f16c218f47c78f09162605146448b6d0b66317c4368b6705ee3e8a2edc28b0bb618dc31e8b470d5e05142d98f3b0b2e21b4387843105ca35545118a431a2e2d246de8c5f16322d343b98fcb8a4e1efc40045db8bb63e3e3878f3b8b6621a22edca93028a32247e58a73115a1f242ed85b11ea237d45b245db9e1222b43e487cf11620e241c581450d5e1d3c7c7897912e62e844d286cb0d9e1df43bf875107fe16cc2ba85eb1e76176c0498b949f1f3f3445687bb05160aa402885b31bbe15e443686290c4e385c21483f71df6165c08086690a0e3e3c62f8c4f105609ec5864fcb95263f2c7e6c2e518413f2e0a286af051616cc6aa446388c6118433d4d55942e25d43678d5505513f2635d8fc78aa627c27e2c10d0d0504be513828b0d6a27c42aa85531f8a1bd43e6891911de079409d812e9f8b05cc0b78b769f870ca41534fc18bde3efe290867a9f7b1b8436e822702c13eee671853a9f73099c1d74fb1884a303a4d7c9af134d08560028a9b0b6621a4394873b0e1e21b410a86370b2e10c47d8863d16ae2d4c43987c116aa1ad43798a2714ee22bc5c2837b15be0bdc5844fb1969a2d243e0887316961ad43798a2714ee22bc5c2837b15ba0bdc58342158b6621a43a087290e761c3c4368fb1153a2b1c5678acb157e08543e0852714ea29dc69c8d97100e099c55e887305ee2b3455c8fb782ea342a7d8c28b0b6621b417288690e521cec387821514ea29cc53d89771a72262c47f88731f4a2a5c3e48f7d0d6a342c37984310b2e166c080866909d63ec41bd8329054e376c1898315075e048411783b1007a0fc406e8b769f6b15542a98fb3812a2dda7d8ca7f1f3e3ebe7b78a829f4b1ca454a4f8d9f2a149c7c68ae69f2b2c0417b8ad69f0f2da42938b209eeb27044844f398e521cec7cb852716c91b1e6ef857500a21b541538327114508564568f871a4e1f245b240059e021b1c3608005042a2cd45a78b5915a22d0c2f685a305163d1c4588ec706f62ba45898f3905593d1e2d1854514ea29e44eb8c951e8e251a7b8ca090cf5) (ReplayFast.packedGroup 6 0xdd4440830518b2411476c4f239d0e35dc5338a6114d626945fe8a09151e18f44568a8b0c7a275c1c5828b0a8e251c2eb85d909f21d6c1fa8093208e158433e867b09923c8a743c6011d0d41e62a38057128e175c0929078a0ff41fc54850878b423dba01ec98b007941fe0d9800520fe421683e8a8ea0ff41fc4be8a6d210735dc840c5f1151d41fe1bd8389070e0e2c1458335054e2a3c2f8863d1aee29ac5048a6117fa411c786d01f0cfa245405c8f0ca0fb17c431e8d7720f7328c458507989f20fd45bb507781ca00fc04d4f898d5a1c543674bf381ce416201ec039007a0c644f882391e9d06ce0d98a9093ef0a2c19a8d771112134c5f98967016e030418a82a712ee26324b3c60d11e627da0d9c967000a06cc53f828b066a2a2c7c482e505d20bb483a88b114ea29cc4bb8c9513160c541898c2b0b8a0a2c19a8d771d32222430282071f5e0fc62d08ded121a23cc495893f07e141d63218ded10d93e262e2828b066a3efc7f88a6714c225dc4c48bfd054e0c5445880390c923e227f8cfbf05160cd46bb88890c0a2fcc7b288b114ea29cc4bb898b054e0c5401c8e129ecb3d947dfc28b066a3efa1f8d05d00ba026c15580e50276162c2c383f111dd3efe74c8a6714c225dc4c48ff09ecb191c324828b066a35dc444860517e62e4c4888b75146e3d944578a7514e625dc4c5905906293d9614583350fa208ec3e383130f2626344bb8b9a97e70a2c5f94e139eca01720d9c1b314fd28b63028fbe80ef24cc4a18b75021a384a020c58b0b0a010403b41b386f6259c00281b3151641d42d08a2ca0eb0e1c1728c591505418e1c38a8298b30dec1c4838b06ea0a2c19a8881060a3dbc43585bf1bda2a1c544864318b2299c5308a6b12ee32545fe8a09208a1814303906f20c605044948e65855641c402e4c598c860dec1c4838b05160cd46bb8e991112181483a8b931cca25dc64a8c5918ca418a62cc911146e2e4c5ba864312161f1462c8792a0eb1e443c68fa5152541ce47c8888a0e300dc2a88586a0df2e4c2908b749c271a0470984ef0aa201dc2c5506d8e760ab2835c7851c851c964878725125a000402e506982820aaa831c94316ea043428d868098b305143c882ab172623cc5ba892d09fa017401b858a836706cc2d0837b145b0e1c7d746e9866a25dc6ed813b17360a2c153900107120e2c6bb8e991112181482c88f3121a24244968961122a0174001803d128e3d3c18c899114f622b4642890b123906ce0d986e889430e241c5828b066a191c455891916ea23bc5c98fed09421e0435d875e931f2b645818b2d164e2c5417b8eba836725dc19a828b054e0dec1c385c5131e29ac50481b30c0e02e433e8643151637b47d741b3931e29ac5048a6117fa26244bb900106f60e241c3838b03661486323901f18ae1814794868083670cd44bb8ddb02762e6c14582a72002256c487802b12322dd4496894512aa25c4516890717263fb402e810d0c0a00f434189471de6148435a826d001e06ca4c7c33512ee376c09d828b054e40041bd8389071635dc74c88890c0a41644848b9311e625844a1892d021a017401e8915128e191c7a78319131e26445048a7b18b13d3e3ab81e88dd31714831897911f625cc5338d770c0a0cd44448e9914ea26341bd838907163d3c8348e65115a35dc302833511123a641c4838b05162e4c4858141040e1e441068319013601140008003124a1afc37486ef035d41a61c4838b0c8e2dd45c9878320cf21e454b506394ce418a832c4230dc91c964878b75125a3fb402e803d0072251c3ae831883671c940be81b2a0c729d44c68d770c0a3a641c4838b05160cd46ed900120b204ec5c9891106322dd44b4864703d2242c4565061884615d282fc13b171541762a8803f0b0d416e20e8574a0b30a2c80082a711e600e482bc93f0135399653a8a05128639945ba4f4f94ea281449f8939121e25043238e6598ae3d3a4b3c0051cca259c54850558516299c5308977128e262418a8313025a1d740f480150282026c829c057055541461458335209e15ac53a8a7312ee30ac4c58ff5200235dc18a8609209624e4484504f85160cd44878915127e413c6bb88890c12182c4848bf3a002081c5f98972a09f0a2c5338a6112ee2624825831492cf171414583350c0235dc5338a6112ee26245fe8315062622bc4588c6b047618dc3248647209e16842d4896715522a94487893f0b2e412c22682e5156221c43e087471569259e2d08a670b8a0cd44b382e905da3eba4b3c23b12ee0a2c6ed9001054e412c09d855b127e251c4b3875d03d1413e3008d7714c22ff445886470c9222bc19a828b13120c4c11d831514ce25dc4eb85c52086243c5ba893f013601641558565024640ba826c0590555412e1458ff5054e015c04d50498556159409d902ea087152c02b85649ccb00147328a909ebb289c4914c3f8ca230fa64bc651192e3212732ca7f06f62a1c1bd8387208e410c17286011aee29ac5048a6117fa29a46cb8a6712ee275c50c837b07120e1c1c5837505160cd480f8a83122a2dd44a08f5d1526051481082ab1512016402b810d207219f44a386430abe2a343878e649ebb0ab438787410e761ca45448a99152a149c3e088071eba1a0a821c6011aee29ac5048a6117fa299c4bb89d706f60e241c3838b0516)) (q (ReplayFast.packedGroup 6 0x2fcc8564041927a0cd4145855700823d9431e864920063e4c7df8ff114ce29844bb8989054e3f7418a4f9385da2a1a7b2c557200641f47c988b09b6b1cec5854c2d8fa610dc6da8c8493db108c2bc46718a9e1612020c93d000a010431e8a8f0c86192431e88df066a0a2c4f68a990ce20ba47b28fbf14ce29844bb898313120a9c1658315007201e461690768ce3191c324863d07520cd414590090ce235dc5338a6112ee26245fe8315062622bc3e387bf0056243c4b4893f1c86026c00a80b303d204ec1554e43800200e419881e88ce3190c6f68a4f0c8e192419a828b0bd6181430386710ce615dc0288e43115e29d453b89771b2e0a9c15581a5100d390e19a87c716ea390c4448a6714c229ac4bb8bfd14120cc48374e438f1a2e4a4f6c6431bda0e1c4559009153227b46bb8a691b2e390c3ba90669ccb21e459f4e438c8637b452786371002149c6f68a8d1512165c52f8ebb08622a545258a929ac3098c3c68802949f1c3c43749ed8ce6181c30288ab0c8e3e047bb8e6504c61e344bc8d97100926ce5e38ddf0092428a020c93d008226cc5398c2b210526ce4d988ad0f8a22c41c4838b1a4e24f402083a90aae0cd41458a4f14ce29845358977131226945049081151e16ae4878f8113da258c4e185ab216a425a2d5c67f0cfa149c29285ab0a9a251c2eb83f50955293e1828d771d32293c3028c418f1a3dda4d9c00511be2a621f8cd771ac219ea03bc5f11aed010600288df075224f42e2804114ea29cc53b8a79143225dc64a8d391856262c6cb8a091532427419a88890f0a1e343ba8d770c0a17ac74c85c50aae0a2c03b8ff1062a0c4c1f8857700a20aac0d4819f034a04ec62087c10df21bd440386b70a3e149c33c890d136623bc82e8440988317ac2bb8051055604ec4378c411c86201a620c7c703d224de488896880ef0cd4444878d0eea35dc2f586051d320a2c1c5838900ee37b42bb8ef300a20a9c15581a9034a201c3e2893680ef0e241c3838b066a0a2c03b857700a20a9c15581a51de606a440387c50f82310203bc5a1172601da84ec55705ca40241c38ff0a0d7277c4db404191620e241c588ad11be0ea454c8d270f8a01046f6893714ce29845358977131228241c4838b0aae0cd47c0891512c627ac84e860720d642d600a828b017202c415590ad863204ec0f4509d922a27ac2ab90971cca41ae33f867d0a4e16aa732c5eb0c0a15dc02883311725390e79c8a92926f0cd472140419d8e402446f8a991162349c45687c50f8242b464a897714321eec1c4838b188216844308a95121e24dc3828431008131062e28c410aae21bc3878f811cca26a400b86071d3229ac5048d451f2e2c740a2906a9ccb21bc38785c518820e241c58557066a0a2c7c088f5125226d473285a71f2e2c740a2878505561b2c41f909c9ccb155c85a81451cc942d685a887916b942d64378729216721e45b150ad915a1f14458838907160cd45338e439aee3a6444486050f1a2e52620c3890716155c19a828b08be16fc52f8f81122a29544d48c4116b605143c290ad14ce298450c89771312390c36582ab0032005c3598feca15b0cd46bb8e99111218143c88908a15316cc853c72910dd24f653f8005214e24f454d504b8a8a16127f2c73518cd24f614588d511a224f47f28a8706f60ca41768267075e267c4ce899b12ee262c5fe82a71bb6400418a88b1115e15ac059813b01d218f43e390118f7e3fb45ba4fe585162ccc5a68b11215218f42a385ed06f60ca4539898b13de0c4c6788f84927b17148088a7514e629ec4c588ff127a42c45434fd396ea243c7e989451fc924f64bb828b16662c441bd832905da3fdc1d782a71bb60c54189900104b600e409d893d209540462e2828b153240443248a8706f60ca41768267115e0ebc3e387bf133e26744bb898b20020a9c6ed8315062600e4059813b202542ae2dc8b7ea14f3f8454d8557000a235446890ab14ea29cc53d897711fe42b485390b186f63e6e1948f9aa15f1ab44a350ad93160a2c5a68b1106f60ca417683b1075e0a9c6ed831506264004085825b007204ec02e892712c2239c7e481e8a15742ac1bd8ec5116142ae8538004a1532d344d18b10a0d30dec4584f939f262a1a198c28b066241a2853c8d5150d42962df9060a14716cc6ef8575212201a41fb85e9003e21e428584baa13f1e5436e45f38be6427a793c67d0cf6037c08685251e4d36be0288dae9f270bb47c950a18b4e149c6a280bd0d011dde29187771001427e04985d8a13b017400180370886163284dc4ab0bbd32c60b58cb0a13303f40274fe59de63f9284bc10d121e251284ac1910e19424e0c582daa123031c0258068a11f22c41bd838907160a2c1998e8f1e1a0a9a846c98b13393a3e1458e8ea1171cac6334c4385160a9c18a831300ae03a46214e8f86663a3a844c10d1de61a02842cfd316e941fe2698b92a0eb2dd4823c96303d13f167798fc4a08b0cdc444820706253e061c5838916e900160028a8088e7315c27e84729e471e445264f0585223e02188ca6714c226942ec85d7012e0c4427c8f05128d316626a853a893f127c2eb41b38d7a239a002ca7f0366001462c908515213166548907f05da0ba417281b3000a3c8c83a8a8f0be231642d0886c98b335dc5358a0914c22ff42ab83890716) (q (ReplayFast.packedGroup 6 0x4bc1c382cb1dfa01bc0ba8599167904be43990d711c22fc45728ad715b6428c3918c290c9a193c394812f15c531064c186530ca2192c86290a3070e0b2c77e858300e605c40b689191882251a85ec87311c22fc485e864b21b61efc5c2900910d9436e5728b3f170a30a43e0872916c542f686287bf170a428e43a8adc8a03140454c8d9d150d3e7e35286ab0a0e14f26cec2ed21451b1e30f86c68a033efc54c8a9b21b6140466188731b3a29d450c8873152e2a4c6c6c1451b1936766938a96980f301c2b3450191c221cc86f887514ea29dc53988730d82238414590e10a0236742de85b7164e42f459f8b3d0a8e3df26cec3a91e31140653a8a7314ee438469c8c95130621cc86d88e1051614041568bf10e1e16842de8d9d152a3df435a8d170a8a10e458a4d9d964243146ce8b628a030a2c86e87bf21c60e1c1748f9f05963bf458f8b4900e601d428050e395ae2b8c3918d5ca1c31ca46148a8d05162384394886b05ca0ab44c1887321b62a5c3df8a8915060e1c1658efd00e601d4547850182e205b47e4850116ed437e76b90d90e520ab286dc8e10b823d4486b8bf121b6051438f887321b237ac53a8a190d961dcc86ecb631f3e2b9286dcb5b1f3e2b8286cc8ad1a4e1f045b150d791c217047ce50d58b7a21b2869c65f0cba00ca868cc7f1a4d1486290909ca19f0c2445750b7828a0a2c8008ff505522e4c02b90b7207243365d08922a197365c40050c98712431e3e388ae986b1eac61a50c590e621d45a5451d819a1aaa280c51d086a129428050c3881211c2860c61f0aed42fe5218800a17b21d459b50bb8d6a27c285cc52913a3006c4e8504d8bbe175c04b80930bea2e2a199c28b0666413285bc40f0f0e3f8a85ac6af215b1dcc36449fb921e2dd44fd86550a8e2e4c20485f50ac1428e1bd909d1f4222c2290c99f133a266c4bb898b17fa40046ed83150a420c4a84ec3291f71423e5868dbd160942265818a5d1659420e5838a5d168d41e62dd861120c12dfe2da8b7ea0d7169c21c86f3107e161282ac72f10dd366e3e3825d1b35414e7e89047121218143c58886a08f181c19c888a9fe300cc849800c9fa30cdc7e2c78d1111354672087851aa22f327dfc0051501366e6cd88ae9f2705d477e416f8d7205bc37a4f658aea3d3e1fc84d708513c3621c84709e1741ac2384f038a8e1582620c6bb11dd10ce219867097e700dc03c498f8c3215da4a1c12d1e9d24f64bb82a6920f0e2c1c48915139a18243058f771ac21e3413187230a5220123fdc14520a640e2374c91112d20cd41458bf28cef0cd44b9897d17fa29b44568d7711121f14304860b188100160028a908a4315ac457813b01d208ec0d0cb750f7e411a020cc2b1301001653f893d066a0a2c0028041034241f454586011aee29844c48bfd062a22c42b588af01d214822d5ca6117fa22bc290c28b14c22624189823b062a299c4bb802b121e2dd44b4893f20aa152c817809b02764132250c6df0dc61d0421341dd98ee35da0d0c37b150e0e1c46f81a1201211cc545863d15320a2c19a8d7714ce25dc530898914d228d46cb89d71156191c1c4838b1f02246449d85210b56015c02c809b063212843c6826303ba201481788ef0cee251c1f6856089430a2c6bb8a6113120cd41c580590c8e3e0449d863d00ae026c18c8389121e25145338a6b141229a451a837b09423f14096855b128d16ae15581a9034a04ec0a2902f0aca168433b85a9100e3efa290c28b066a18f45ea82a720023fd409d80570941069e63b82a683430e1c19a90090342263c0d385f114c22ff4456828b14ce29ac50489a513120dec1c4838b0a423c2c2a385a10b5217cc18889470bae3e4c7f883f50eb600647818f808a4322b44bb837b07120e2c1458b331a4e1f142d541a7834229ac5048a6117fa22b44c48a6712ee256c1bd8389070e0e2c19a828b034e005400c8141066211cc7868a8b00ae16a42908f8111ea246484b893b13a2241c4a9867f0136003c29583190f82098c3fd81dd02fa06c2290c7c5153111ce3008a8a834f06845358a0914c22ff4456828b066a299c4bb89bb13ae1ba45458521002e016415581a9034e04ec0a2847312863e0480f85a11fe1250e4eb89a9205e251c7e8856888e716a42398565205e3e02290c8ad05160cd44bb837b07120e2c7b285210b423e4c0a282ab00ae156c4a3903912863e0408684f30cfd14862908fd3a12e19f27c9cff11fa63efa7b2c5a9145a41ba374c6070dd1263e0d08a6b141229845fe88ad05160cd45338977134a26241bd838907162e6c5ea82a7200204ec4c785f120f23c345998b2d0b421f044378729165d263e19a828b12ee0a9c456837b07120e2c4c785a1211e1ba4786498f866a0a2c4bb82a706f60e1c7c98f650c0e016405c8b33131e149c33f4f65915a0a2c19a837b07120e2c3748f0d1eca015c2d48ff11f023fb47fd88ea9fe31f147dfcb5f14aa2c8a7b2c38907163d927c9c335051625dc1538f9300b2423c5968a551f513e4e456837b07120e2c3748f0d0b463d9659987c50e491ba630286011eee1f1459941a186f60e241c583351aee3a6444486050c0217c4599878d0f0a3bcc7bb88f3165a1f144a288ad14ea29dc53c8d390dd2365c50490890b42293c4378a55100e1ca458a81a1165e10dc37c4bf397aa) (ReplayFast.packedGroup 6 0x17040d58a8b1512069435f8f810e46299c5348a6113ae25dc6cb898917fa241c6b0801920921e2c84141ab8b422a2c0d281ab12fa29b435f41ab87120e2c19a828b1fea2f5415390010276015c7b586bf18ea10120d2c6511519006619a897713ae22ac1c4838b0356315c7c08907122a27344f580190c96151c19885290e4639246b081a506662e4a198c4c90a4616b42b0401987160e2447a89ff12320a2c19a89771156241c7c089d70caa15144a38331099200642b48ffb0d7a015c477433187120e2c48a89cd066a241c29487231ac23e6200cc0191e1d0c4647086a083530e1c1bd819f950e23847d7417d9bbe2f1c096c04900d1014e4c68a750ea500f619a828b007a16842de85b70b822a6402988b114ea29cc64a8c2b131635dc4448fd1062a1e2c05b88f3127e2a2c54685f713c5014e5458a8d06622a2201ec335051619bc54c803d116229d453989d712ee34e4615898b1aee22247e88313062a1e2c3c28775016e23cc4888b931212014c49f8969139e05f42fb819f025a07a46fc80250f8e08dc4a3809b0006015c49087190df2366c294846108ce159a096c977027604b4155855d128d067e01380291c86026a0becd9d016e242469c828b0cde127c4b387190f8205bc0d4405392ee0a2c19a82a717aa04ec05b88f3122224b44b481e9004a41642fb875c807b2a640cf805314c22ff445687c505160cd4533897714320e241c58b75007a051438f87850ff61b2a01ec19f14c22ff445687c1007a367424f405394c22ff445687c50f82349c01e8389070e0e2c6ce8335093e1e145338a190e3e051436586b1107e3f8c4bb828b055629844d2898914d2365c5ba80531252270c188875d099e426a029ca190e3e051436586b10d663f8c4bb828b0556256c5ba8919135240e44a9805302fa1c9400c82630822202423681b0833f00f417283891b3a0cd41458d7711123f443c587850eea067c2fe8db9122224243e28969115a293c24f8a7514e634e44c5816f03d20c640d4c0970b9a239c35b8946833f0cd444487850eea1e2c7e88d77007a0e241c581a90c163dac33b88f3122224fc4b487c5115a29dc6cb8a73131629d469c82e51b3a0a2c527849f02de07a418c809b00ae0aac0cf81a50df213bc40341a99b3a0b94145866f12ce030405b8a4f093e1f044568a7514e625dc69c898b055605bc18c81a920e9127e172849f1e3106a60d2819f03520b946ce87c5115a29d453b8d391b2e201c27786f91882127e43788e11f4500f61c4838b066a0a2c01e8a6714c225dc4c489a517fa2f541539001115a349c09d87c516ea258c0f48319016600e45c98fed11d617ec7da849e807b0cd444487750f1635dc7e8838905161fcc7bb88f312221f144968969115a29d4539897713162f5415386e9027600f42fb805c8ff323845f847f387120e2c1458e8f016e25e44b988fb13122ff418c88ad0f8a1fe43f990750276049c0d745ab84420a020f0c5ab0a8a0cd41458d7711123f4430586090f0a1dd4479890d172624fc5ba90c914ea29cc64a894713160c4c18a81e1013641dc001858908722472841c0591eed413e327864d066a0a2c6bb8fd10b9217ec2fe8315172626445ba8a7b21913f6e19a828b20a241647ed90c8a0230cd4145898917fa0c54864856b01d2413a7ccc389071624544e68f8105163ddc29480590b4a4122787c93b0516005c264856900ae3fb404d812d063106ae40081ab10091d4e1898753115d278e83b8ff8866315141988a7514e632546158585086a1afa198c6770a8a0e1c4568d270f821f1419886bf00ae299c78789e28d7f35dc7e88f6a86633e0419a828b06620aac09d81451ed635dc53389d7128e15a41f686be9ed7182c3048f769b7317ec2fe8f769b3329844d285d699432644536475d812e024c02e46c7805e0212097c12f14fd148647e896a8a031514553412f85163efc280812f0d8e2db4589837b06520bb429046c795321b1c2db887520222a32363ca9911a621d462086c712f225d45d0899d18a21d74585871f1b1a3daa628c37b21391d764698bed10ea3104363897317fa2c343e08f6f1c691b1e80888d31942193432786c70eba42242a38c5114ba2a4a628c28b1616051438f90b7055224cc5ba8f8100ae01e48648f6f14ea36e456a475d85161d7419482a700a243023aecb0b1b5e4302363c64f0c9a4004469863705162fb43638c510a8e36641bd8329213a376c4cf899d133604ec4a3898b17fa0c4c86488af0eba41d26cccbed161a1f047b78ed915aa3e6471a4c5196062cbc1bd909d0f8231444cd46c791a62fb4145861f0d4214643638b05167a0dec133909d0e321f046cc89a08d8f234c3638f3a99432c1c841837b213a2fb44cd8ca11691404614586530ca2192c583837b06520bb484e899f133a266c4bb898b17fa376c1539001062a4324457813b01664042097c12f1535436e6ef85790c3a435e23c90c587ee10a26cdcb751f02366a85ec6110aed04be0978a989eaf28541848bb3177904be09785b7151a192c517c875151d04be0978a2f14ea28647ab8a9321471c7c6c64a2f851623845f8812f145e2e143df8f56923f247c32a4a2f95c2428c439871f15ca1efc35787731b1a28bc50a412f91c204bc620c2e510d904be4708bed0c6e2fc414590bd14ea29cc53b89831882))))) (q (q (q (ReplayFast.packedGroup 6 0x17047a851638e9221c224fc8e1093d07760ee8bd4a2c303e4042515f8c96349a603c84f0e4210346048c06a2bb234c8adc5c110d145661308143035d455e1458a48a2ab020417151538ca232128a8c24507c1453e2a6914e980f05146038841179d100e20186b10d9d329e0378ca6a29f192c2c3514d80de0dd416e514b870a2e528a4c64b1161451e2a686390b0d45163008d2aa2872354435503790ae40da3f9c7370fe5038e2a289f081c3038407188b0a283091c141513f90aa3efa89ec251032944ee1298194a273212c133833f1c9144de1d78889226b30ac4ce513382261a8a118c23d046144c60948121054908c611883aea25f0a542a589f0a25b00dc5c5512b909217dc445512991a2317a893c5470bee1592892c8dd18bd448e133833b8a4e201a104c33b054a08241d75121919618046bb511f933a30ac6cf4f2b908a05d4795511d8bd61a9288dc33f07020a241738a7514f625dc4c188ff054a0b2488cc19d20bd445e45f85f70c9641ec6cf505f867e22fc1d7437f90be0a24173837f00ea0b2a0a0c14120bd3fce428833d1fe510d632884350b0944563df88aea2271cdc4375111880e23ba887c6b512d544363a48302a21721b44348743060538fe0ba8e3ea213237c3a38870980f05143908c06a20f212c0d38888a20b1efc5de510383261c32880c7cf122943fe42c838f059603b44584fc5868a3f1287ec609110d43ee15d83b7057943e61f484a8a1ef261c16650f580ea161a4c9c8f313260d22208c71f08213fde3de86b511ed0de61bc8ff69d230e2c74850f38c723512878c3b301760eba877c4c9099634aa05cd0ef076202f405c8d1ea1df030c05f8d1e8053194401442e1830a0e5c17050ed87020b22875cc2b110e300c4f886c30ac143a62db90e791c23152872c5b71815438e6fc89490291438635886b311cd437e0e881d5048a0a0a603c40d10a22f3c154883f180d43763e08e48a19b1e4435886b3171542de35388610d4542761338a5896f710e435a8b7a9ae7151467b8d731a8d426e20681451bb142264638d4514c7298c50150838e9621ba83ac059081e101c5c5506d924a298282cc6b51b59414646286431d95413e4668d4499ef216c67b4b7b8f7a2dea448c79106822242824c5af0aed361e0a38d86a0231e7c3ce80229fdb007c00e87b69703212c5c04fdb90b616247dacdab0ded3ebe3a3849a9f3310f421f8b769ed70d941b380229e33261c4224f0f89ca008a754c53909313a3e1fb845c9c871eec4134e3f94461bd26ddc7110d5a32740ba8a1517a638fa6dcc32f1e7d079e11b812703cd368e0ae86de9b3b211c19f82ed028a3612404c381051236ec5d740278e3e1e141338a7314ee30ac6cb80271011366e38f86af0f7e1b246c6ce391357285c5214411909e1abc8668d8c804f23243c2884711120d041a1832f110e3624265802709da13bc27984f112ce24344848e390a9a26ac49c8a451486286464a89ef0bbe0264001803f0822163441c86c89b13222444383430682132c85c4d85943225dc3658d7d90820a926a8c0f7022d2f262618410972321345e44a4ba19a1b224ffc15d13ef1e7c3ce82b7057627ae069802293c71acc4d4c28d128d254e457816b1b45248642383450f222222483c6b3051a27c2205c8bb0f0a211c356871110aa1f044a988af115a03bc490840b0de6378c5258a231a72133c50b8c2b148a2f3444488010186083c4848c571229102e45d87c110aa254c4578921115a1c443568785108e102c5228a43143230ac5e686c9110e222426780c3041e241a339c2f305b5102e45d87c110aa254c45684fb081622bc49080ef0e221ab43c288471002245447a89cd136a26a43648ba114d2221c26586730a5126a627d83e709921104321852892a71f0438886ad11761e144238a7514e629dc50c8d391856365c5e686c91c82354444388891006083c09084cf0462030c5c9891112de25341348baf0291102e3e088550e221ab445d8785108e102c4568a7514ee28646cb8ea90d91102e4a987c110aa1c4435688bb0f0a211c5228a43148228646158bfd179a1b244438889115e083c20580c31242241e5c9890692a71f0442a87110d5a22ec3c288471002200c29184610d9228545d08bfd14d222bc44388891242241c061820b172524863e0871111761e1411e82331c822884401491d81f2020a483c4fb11f703bc5ba47fb859608f416647f383120be40e8475d91be41b23a9c5770af2035c61d47259de22f2a374c6b517211afe36b86d909d119de3268c848cab1f6438345ad8b361444643449f8b7a2fc2236c81b0d55119e2128d848663192c59d41e184f60f7a0d4c5470bb1069613d882a833f006453f412f8c962aa201ec123040a07a2014c7c5086a362200cc12f1f7e00f454c8019005216f42db85c1066a16845458a8d15120694329864b03c100a601482ed05d2067a0d0c0b712cd00a60d48335051600a40d081a908ce266c4b98c510661119e6bb85f720210cc60d48d770c16182419a85f705163f6c07480ed062a26344c182cb033d00a601380290c9a41420d5c1391af906a619a828b0cde06a40d581a194ce29844bb898917fa2f548008313062a4324457813b01d206820d5d04f13ed06a6326856b194627da00cca99007a0cd4145866f115606a42d085bd0b6e) (ReplayFast.packedGroup 6 0x66c00c4f09909e3c228fec71323f9460e46392569b371dcc6cd50518752414283ec8bd20f9001614d80049efb21547be511b90b2446a404c859101140b6394902c9da31d3c76850a3918249da6c3c7112305345e3bf8d868fd3213c85147e790aa345a317c7e700621fa2315c62b003e18ba826c5472099009e46480269e3f20cc78f4d55909e35528d1c841234543ae42690eaa3f71ab48fd51ff8e3a47fa7fbc85d1fed414e4639052a4bf213c92f51bd8f0a46f28fcc84723f1495e38e9256a273232489c506b90b641aa86ec8bb21b9366e4618d9aa0a3215c828419f8536067a810c84d204130fe42b8c3ea22f215c88b4d85909e3612404c2e7101140b6845902c9da3211c7684c4b909e312a93bc85724ed49ae464926aa3bb1abc8ee50ed90b243b221ac85708693f164258fc4a307211c8c149e3909e278a448c8471121119e3d184669b0f213c6c34907909e241a2afc84d0abd3c861f78f209e6f0fd479b4d178d6a345a516c715145937464238dd0a5231c5c5bd52078d5e481a8e9c7c923a546a63f091a8a293215c8a451279092449a8a7c857229d45a64279168a51f22fc6cf504390a2410a7fac8511fe929764278a5c85c30bd417052318b5e43025e4c3e91791250e1038942a057092c81551818a1648c2099c13323012476026891ca51b373456b4cbb997600ca8b0c04d22c14a2e59a903716854a260b086e2a50f0e1c77e5285864e014415c5283800e055c705528190960cfc6adc2e71ab549fe0288562a4fb1cfc6d1511b9096446a93dc63d0be219ea93cc1310e1149de3218d26a10b001c03447c38f86421293ace0b1c7a001c8ea5273801202aa938c73b17c53f2e3918fcaa4df22f4443526d866a441a935c32f213949a63238c84a4cf212c19a8888a4cb377c0248bc6a4c70e048cd4c1182d63042930c6f921ef0a2487b8a2aa3fb1ab48fe525f85d205147f18bff1bb549760998162a4b7060416d4d1186ee3442135c3b1076a08cc1355259800e04c47055257908e103430091f8a4ab002c22b525398aa01a2928c00900d1493e5f88082a49b34ec45a524b9ace22ba924c601110d491e04291d49d03215c32185450c02161474088869d1f3ebc7478498a48b1ab437a52438c7a22b281bc5a3206d4906423877b0d5e340c365923f864e04e415b523d8262058a91dc84f1f7d48e642c83810d5a1c540ba8a250de948de3df8eb11c7148d646285f1194a48ce462863d193548c61fd8458a45f29d464f522d90960cfc14482a6a45715343258cf69c9b10e472640eb916203ac2c3522990920d0c913c60b11151026424860908121582338c25f0ce14896394886aa44701bc61c522185ea38ea61fc9df17fa30fa90fc157057948764248a7514e6275c61585612437221c659c3ff196548661978888a42f01ac15e521586820eba278c4f109fe20025b9c72d16e5484e13383b483830b8c0e082dca4231dec36549d193a214aa8fcc78523f1372e3ba88491b95483e5138a77141548362a28f2ea41744d41d852098c023602903c84d0e3a46e2902c7171a19480e4248e0f0c0248065218c2b1b0147fe293840d100226ac36451fd8c0247ee206884723f31b248fbcba114d2221a6ddc85d1b7547d61748a48a3e710342fb8dd8a3e30a447ae51ef8a9a3c6c8a451ed85661b7a8f5c33f220d47a61ba88b0a3cf1264747849a985f0e4c177801d23ca031c066832507b221ec1218c2f056d479617782b8a3c70cbc5694ced8e4205146768a5ca3c31d248efc2f910d547763b9875ea3b72b4c7db8afaa3b329ec8ebc8ff075d475616f913d05b9474e42a88aea11b035466d800900d529661bb829114b2423418951cb85760adc06991caa3a30adc8e7c35306aa008a8e6c2bb056e1b7c37080d309ca472e1148022a18f08cc86351c98e6e30028e3c88711161e2c19c8908a38b0bfc00851c3802212528e0c9e714f146fe12a83a7005e1faa8dec8472377232472451b98ee633e28dbc5b30ae946d627380d7004532262a98c88a367211c4638c4aa36317a443e80f1018a02aa8d7c9ef109a175c0d488b109f2039c01c80b30482243c48c8b75127e23bc81c8099052e27c2783c5df0bae039c05b8f06a35b228c2bd86db057946ae50c89771afa1b3a8d4c7331e47061c3834d09908e1e3c6844a2d908e3c8a28dc8df04f60f6a05dca2d0cf619f428d80bb1729469e6de8bef0202020a070c8af0ad6038411a8b749c032c4c57f8e0115d146963838705088e063c00651a3a25e0a4c47751a1803628e43c9519f8d8a35f28cec06500ce02b24e3c4ab138e24fa8cdc28905ce0b222ffc5250bfe45c28ccc10b0c0619f28cbc0ff0109465606980689afb20cc6be51938f7a2b328c8cf9310be0b248c7c1751529294613388cd14a13e4e59e8af110ba3e4a73cc48919b519c61328b9487cf0f9c33843eb985627c44438e9907d618143008e78a31b1394214518b8c9622b28c4c4d70971461e1108282a30b032405551838f0a2f328c0c21903ed45fe06683d8a2fb0d7c1e080cd057145ee06683dea2f3034408c517781aa01aa47dc4f111f545d615c82bd05fe058a8b9c5271c4d45c6321867aa2db162427d8586949b2f34526916c847f05cc11f86f4a2df050c8b6c13d171545ae17a83931c7545a609f828d0551459e3a3915aa2cb)) (q (ReplayFast.packedGroup 6 0x20c40a286caa7831dd489c53bf8e5632da6c6c7e90ee636329ded1351f354eee019819126114ee619a9267276f328418a53b590161b7a97cc5b125f14ece2bc8dbf00d14ec634586850ae94ebe98f8577270601a28f5c83d0eea47aa9d6c45300194eae19f83b0a7530e6c1ce8032a74f02041cc82e2a74b0e641cb9022a74701fc2cc53a180fe167a9cfc399072e00ca9cec7e100654e6e4168825044609fa4a5c94b12194e663d88828a3af475c536539785e238ea9cac267237541fe178907ea5cf1dd497353938322408c2cf5391895a145c26e83fca71f3914401538d83a6074410f8282a7170bc494b5389a712035498f806aa7134e0c0359387804610942ba5383803e03349c1538586de007c06780d7270714f435153819c1601ac00e8162a6ff087c14047398e721c2a9bec50508ad4dee0ab82ba841b057c8e586e2840b048411b820504193196632867ea25b151442b8d30a203091414050ef8fa24402861d0ef218541fe0c482de9e1f17dc2ee4bcb86ba2f2a4a7cddf236e034c787419d867e08c41d7884b054a08240ce820d82f6253c0a540e1917e0e0442c86ef0d6e44b205ec33f117e267c5338a7520be0ec45d78d9f041a038405e907ea23b0cfc4cf8a670762367c083911c98b70ebc62d82a4a6f3237c6fa537785f200429bac5b30b2d4dce3a585bf26e30be44374d518d563544350536f8302003203bc8cb00ed44b619f884b05ce0a244578a7514e629ec4bb8983185623fc16482cb1b3e2e0410482a722620304269912ca6db1fa45ff8b9aa6d7064416d4b8b86360c5c14b829906720cdc5c54cc5967a215417e8b3b198a1f042058b4311aa21cc59f886d0b7e2c5c9b585bd16714dae3b9866f1182149c4008a4117fa22b443a8f00a6d31cd48a153678f92369c6855365829e0ada61bca5d109e1ab461b4f918e0e3e4438453638b7a2384436430d94ea29cc5188947061a1d820fac1f500654d864c68312a6bf207c352535d8f922cf21a8c351069e008a9adc72b19754d661c982daa6af10e43258b18a6ab0bac149816d21d94d4e423884b15911f6e3ed87dd00654d4610989928e631cc43ef844b0e154d3e30d861700454d362a6863919ed48463579210a69708940b34a5b907a20c452d53498a22145468e53478ef647ea9a2c15d1b461b8427291caa6870e04588534195be05d45a9533f906e20c41c082caa67b20cc41887c10e2e388a99dc84b033d4ce635286a909be14f299bc85d1abe2ea4165533591ba37d2999c2252663035c1b7532fa26a4862996c6011ba1470e39a91c2a657212445e9248a5270b7c38492930e0d4ca60ae82baa64f391440053258b324c8e0248082a643094c0c9531f8c3a1884011531d800e2f6c179804914c94c6e2d38cf6a633215445a8d3b2489493642a87c1249a390298bc8c3070222d2499c929126507de12681f6a62b0bcc15c531394ea28143218a0b117a18044248e9322a61f5433d8e2b1116221c5ba90ef04262e4a65bc42320c21b743708dbf09ce32da988ca2714ee1f0442b88c11a294c3e3218d8aa61b05d438d86f6a2c70c0446f91629b5736ac2c5530b8a160fec25c491b8e6e1c1a047cb9311d60154047891a97bf1ce45ef530980fe0b8a983c1511dd54c160048084a53f03e494f5303819a045a980c77515994bfe3938706a5fb17dc44352fb8e561c1a97cc4490b2d4bde3e48acca5eb040c95f494f929e2522979c34104ca0eba978c27b07c54bbe413882504f614dc70a8c0f11454bb603e800c9d1f1dc428c882493a318043218a110b46151442a8a7514e629e44eb8c95185628246958d1f0b0a221c4459171081e02fc21f879113a1298e41688270a321dc4531867a83933a3c0e4801098b3140c62c52eb870e0a4416852e98a8a16946e652e79b2e200a972c88710b23592971cfbf15754b864438ca319354b7e3f287dd15964b762058acea5b71a4408a8e9d10554b660c28cde9de7042477952d7907222ec38e91f8a5ab363c6519218a5a7060c0e852d180fa02a402752cf8b6e165a958c40d25614b360c88706a59727c453988b6a59335946e852c78a223182962c8e1158d4b0e21c92c18f92378a95fc65900654af690c92bb994641a295cc7c9247128f65fe89a5116222b42eb824109f228f295bc19105ee0b6a95ac53922120c040088e8e9c97170445f88bb157a2b3c3a391091c960c0413a80111df200ca441c40d0b4a15143568cf711062782767c6af1d9d229620685a510ae151435684390e26220c4f08a2319ee22943794883942e300c36488830ac14ace3a385390b824424350830100223ebc24c83f719914ac63898de2a55f15142d28a3aa55b2aec1488ab8a557168c31c867a9a0b0b9c68252a98a8a4a9e83688869b772bf457b8aa115f236ec56952a595ee05145504cf599ea2a7a951c01d0c694a8657e878515ed4a7e02680aa9b271c7420685a91b254a76356929ca3272b3c8c98acaa53b1bcc38a871115693a1e7438b2b0bee2d125c6c549027e2e3294dc50309aa14fa94ccf5d1abd4a5e0c282daa52b15142d18d31108a10fc21e898717553c2e2d185450e2210e420685271e1633da949c0ff176149de1298032a4af02042cc506f917a41ba78fc5451e3d468e41e91a29b771e146dd51fb8e2647ea8ffc84d23fd3fde38c8ff68033) (ReplayFast.packedGroup 6 0x91c12a83750e1e3b3471788b114ea34e4a168d189d9b18dc0038ddf1d9a053c034548b909e1b3a766c13910ea1c3c3a6882b11be2a6c5498deb108e1b3c5d0946714d2215457c8b631d9a2c32a44c255291211e4774548985ea379c1288255005a5184005800706ea0ffc3878429003e00844d980ab027217a443a86371dd2115c32b85950b1e15dc397873702d22f6c159886d11725214a43cebf28f62d82a42d4830d9a2bdc5af8ae116ba2d4458e91738f7e45caa41ca15142e2ff452188b110b22b5c5728adf15ce3f2c54f5211908e4842a30c87d28c152060f98136a8ff18dc9f5946f28fa4fe45b08b6b156e2db46cd8b12a7f322ec9fc547d9bd651dc4588a7514321b2475f947b96d61dcc5b654798d424fec9fe5477955e2d6c5ae8ae123a651d669d8fb6a8e72d945b18d9b161951965988ad916062cb45998b2f154e1efc91c546185ea51843a09464a8e322c4457940b0f825032a32c2f528c211e4244800b07fe10b41b69433003e26cc0108007015617a443c9464a8d737ac1ba839718ba22e4a3554658066001ca32839f0e9605a417e8c55077a01ac15c546f90aa2164571546d91c620aaa32c2551dd20dd41cb94651bd621d49f5863702721c3c3a38c5d1172239432b8e2f28d7519c3678af716ba2d845858b5f28d31dd495e5467a7de2852a32c74b02d14fae9f58b61109a2cd2a31c29115055186005842b084e1b6426b89b3936650ce08180fb0bd126ce0198c61049a04da17ac87d286626cc24484790846107c0178031074e0bd41d14d1da8a615da17ac02f000e21d42bb94531a3a4d24a3186610cb238bc17a874728c1518e2bb934910ea165c71782f50e8e127ca30cbf1117248eea2d8aff16c248ec568545ba6a63efc57b8af908162bf217ac00703020bd404282dea693510403381530045347668e93490a1e17a2a29c0c7015526ce017887d00620e9c1d1943328a61b64212944110ea516c4d986610cb221e4a2fce2f0e1e1cec3a1945e936721e40178031074e516c1d1870f136638bc39d8743093e517ea0393fb28ba212c7df8aed15e22be457d8af515fa10e498887e6a8bb2b2c5618ac7159e4c44a1a49b393664dd2a2dc031005e001c43c818f026e4d240fd801d015617a4285850f1a39514e017887d00620e9c1d194330016001c1ff870f0852007c01084d709ba02ac2f4887910ea18dc33086590a2a4d240fd9453280e1d34a0c8181029e04daa29c37507fe1c3c1df874911be20ac43683b9010a15c416f82b902d6514ca2cca9b173f38bca2a9457142a2f4c45e942b173e5092a2bd427117a2d42a2ac8bd158d514e717944f28a32dac9b38b66a89f38bc9a98fbf15764a94a154c8b8516322aa26cebf24ce2a847f18af6a8972da457e8b5f16da2ad4573877b24bf0cd492f543595962b0c5669291157d50ce00594330db250d425784a0a8932ac457c8b0d1f362b2aa23c6b50de9510e5998545168150ee59886b5165d50de9a08aaca86b50cc36c887d006200bc00583a7074650dc39d84a105ee0084a1d86370cc2196443c81fb026e05ac43a87410e861cec387940727f650d415b8e2f28862124a22cfbf1509510e5989367165d51065e5943f85de0adaa1ecaf10a8a2bbaa1dc02f0016001c43c85e90c5e02ac00f842708f2121c28b5439891211e42cb54378db200c400588790e56063c2138137004207eaa1ad28327ad50ce43e8031005e002c003837507fe1c3c216836d0856007c24480ab074e0e8c3a38735286321e443a8bf10bd237ac45c88e10c6e19849fe8e2f1d7e4fac4588a7514e62864615942f8d92221c9f8d3f1165950aea15942d9bd6286469c9425108e1b3aa15ca75116222dc45e9034a853286469c9427284934665928b4316d634645b354279bd64d4ca10542596ba2cec5ad8b1d284710e43f354218d9e3b44a0fcacd028a2aca1dfc3c3077e20aaa0ecb5d0f922d6aa0dc17526cd4d9617f9364a80f2c94a038b6ca83337ac75f9415117638bc86c8a75143234e49a986c916ba2cec5ad92911639505e17f82b6a82b3afc5b28b6916be2d049ff8e2f0f92504e4238de2a8232d0c3218b58a81f503420593f3a7e62ceaa06cb530c862cf2a05cb410c862d5aa04c439167d501e5a18b6b16b22d9c9889290a80b2d0482ccb6516d24ffc3e49058a8072d949b38b689dcb3b9454b540188722a229ffcb6508722c8a717c8551c5d4ff65b68b4316d62d8459a8b590ee621343648c7f214537ae6f58b5d0d6a2d6a9fdc8bb117a2d5a9fcc8bf16214fde63f86c8a7eb1efc52353f38c862d429f8c60116a14fbe5fe88b0a7db23244638b08a7d7211c4248b2ca7d32ce45938b41167e18046e553e7a7ce217c42e8b3ca7cf2b6c42d8ae2a7cb2b5c5738ae515c6383c56f53e39702221c581860116114f8624293df89ba109a105c20b12cd4f7698186a2a5d7216497553db8c36377a9eccb670bee2d224dfc4390a8a11c44df896aa7af007c01083708f9b05cc3e686f4a7ab137427186aaa5331ad494c53d3872e0f825c6cbcf2086158c5c6856091d3213447453d19a5615842a38b36a5a7053c96953cf853224929e6c07d0b3d4f2e39693c982a22efa659cd97137a200465984709de73bcc1d94f678e5a1c1a049c0931ecd1ce62268738a78f0db424a53c5907620c469653c39072))) (q (q (ReplayFast.packedGroup 6 0xc412a8251048e530c41594cf0c6e195c24386911c6253ac3a4857700a2439c43682e5153650a49a98a75116e5074a138a1f12fa4bdc6f88ce7054e0cd495252f7a5ee2b2a961c77b258553aea6c870ca9d3514c2bb54e7877e3c2424f8310a9c310e46f154b785de29921dfcf0913660efc1d3803104aa091ca5f88df1055516623c841517ba513e024800c877f3c2418889b3038e0dd41ff870f29c218dca7184890ae216cc33585150a0e0efc3a4872f11be20ac1dc82b928b2513ca5b94e596c2213c56854e391be2fc2a70c9b30e8e1d2439788df1e9e44f45f885e90ae2531aa6ac5990b2e00cca48c07f089e0032784c3111366071c1ba83ff0e1e0e8c1cf803104aa0944a6186371e12535432b94d90b7a1c346f58e2f29be519ea4a949116c22b4442794672159537e2bb8bdb00ca0212a6ec0650019536623c94c8a9ab00c4472866b29aa53643a685b329b70be443654d988f210545ee94d780fe0032a6ad4a711ca18dc1ff870f1bbe16cc4368c5d0e6e014417294d516c22dac5898ad1156e2db44278d9aa9ab4d4ca6a8a9329223efc3578afaa9ab4d4c75f8839107a5344a6a86c915ee49b456454d5942a2e845fe8a69116652a43df8e08a9a32bf49368ace9e1326cc1d194c30c6e091c12a8031073e0dd41ff870f299a195ca6787470e921cbc46e8e2f18ba3c2454d94d129a722fc58554d1a84e28545fe88bf116e2c3c3e48b0c9e1338bca688aff16c22c4c5688f09156d5346458942914e9533e344868b1055533631b83ff0e1e52fc41588b90e5e2a6ca65d49f1526519c7688a96936700bc4d954c386220dd4018802d04aa09441238de70bd2514c2bb94c329960e5c2de8de70bd2514c2bb848907fe1c3ca538ddf10c2219c7188e5b07c6032405580090852115c9eb870d0576501c09c9471285a29d2a65d453298e0e7aa64c3f708ad531e6ef88671a33346416f54c3862200b4a298577048e095401885bd298553165b587c916cd530ea5f8861105552fe24384dd0a7552f60b2822aa97315146d651038e6e440aa26c5a9167150c645e94b916554b8e0ba86e8862321f443a8311293a525c1b692e301f6179c62480330a2e1d1c39a862ea5c70c441b6837507fe1c3c2f48103074e0e8c97184890e8e1cd4a188032a5c70c441b685e902060e8c1d381c705ee18dc9f5949d06ea0ffc387842f0066008433086590a2a52f4a5394c1297e16849f4946b11621cdc53a8a7302c62864615944d29520c9c15b92e2a97f1c3c2f486610cb25304a5382f727d60dd4a188bf10e6e0ef40b182b71e664fa4a5f8fbf15dd53065b08b6b0d5e4ff2a5fd4a727d64fa47df8afb15ee2bb457a94bf15f94fa641d885727d152fe3579182a97b0bdc9f583750e1e237c3a4872f10562fc40b18deb0772168415b94b7297a3a9c59a54bda9722bfc5928b4316ce2b4414594bb887244b2a5cc8bd16362d4c5a88883167152de7178fbf289e2bfaa5ac5450821392e45d944b1c9552be1e194aea8a7012ca2954b396da2c4c4668b589323264442254a3852251e62a28ff69a3301340424311848e094412a802d293a525c1ba83ff10ea1c346f594a31a320e5c18888b928f2529c32b94ad091252c643694af87821aaaa56c70f153622eca0a54a7a7f62db44608b58a8f322e4a4e949706da0ffc38785e9189212242cb9478862351bc9f583ff0e1e0c4431b947d0e960c04a3588e10cae21b434683e300262a6c19381cb295204e4a168a66a8d737ac9f588b114ea29cc50c8c2b215a3afca174311a8de4faca4e949706da0ffc38785e9189212243a5859728fa51dc18891b99bd64ff4a05840b2819346643a9495073e525c12882550e1a37ac43a93eb293a0db41ba83ff0e1e46e4244874b294e18dc68c86571c5e519c4588a73185642b4a4894a928d60c9ca55c1391a1d42b65b08b6b215a2db2a54cebf1111346601680311a32166c33554a78e1e17a42cb8e2f294e1a8435188632362013416f54a79bd623949fe8c5d28b546e638783ff10ea4fac1cf949704a209543868deb005a0db41ba874d18920be42f482df0c6e529432b8e2f28ce22c453a8d39284a1b2475f8b6b166a2db48dc8b24a94b00b40188d190b2219aaa51c87527d6525c12882550e1a091ca4e81c70e8e1d24415842f1172237c46e8863004252640b182b729435114a4fc85515293126215842f00123122a4ec48709ba10baa4dd1b10d45526600f802106dd525e23c83f70855071e43e81c6a92b4fe45b688c31625524e50c86c8a9233afc9a988b114ea29cc50c8c2b0d922224a47cb0b067e2b22a44c15304550bd663f9210838f0bd44d98033049a31840e386d9026d4fb69f68a98a8c32b545698ae5153e0cbc13387bd0eea392268ec58f08ad26ce08180fb0bd221e46f341c790f20934128802d28c20bd400383ff0e1e379ca4481c7091211e44d9813702721d2c3a3857710ea347445c886d056605a400e80689a3b18dc6f583751a3a38bc4588a7514ee28646cb947b16c250745af8aaf28ee3afc4018397291b099c585547b8d9e1b34423947a9a3b00b432b8bdd010634661cb82d511ca21b24d9cd1d0bd1071ea4482f51bce091c12a802d28c2002c00383ff0852007c26e80ab0bd226cc68c88b910561d340e3886d0b663b362de866a9a3304e431b88751bd6) (ReplayFast.packedGroup 6 0x5304a439130995718dc9f585eb06ea1c3c3a3874b0e6a37aca5894f116da42b46558b66a9e337aca4393eb06ea44c49fc93fb11760e5c32b8afd16be510c57394d58522292aa58d46f10aa0e5ca39cab128e62d6a9fec3ff038e138c1b69497293a10bc24493eb0bd61c3c2cb94d50e8e1d2c39a8deb1c5e18bca58851716c22dac9fe8b6d156e00cc6cd80f51626238435454d5838e138c2178489292e165c1ff949d27d617ac387825504a21c346f58e2f0e8e1d2ca588b6116d62db48568ab7142a366c5e98b13072e542aa58d48706ea44c445c93f927f61aa41e0886ca26337ac4438a6714c228645fe86c9283a22ba6abca171856221c85641c790f2071a68cd1cf0579071e43e81c686233b9476642d59a76474a0ced1310339071e43a82d529e20c4436c81c71a32107421184250e761ca4a6a83a7006200346f3853d08b2355ca8a95170cd616f447094b0aa2f377c2d980490b3554563948ce726ea544e2de945ea9ab1ca41cb9511093e517c2d9902529a9355e5e58d56aa230bbc39282b6aa0b474c57c828b066a014c9334d1985aa0c4436c870f1a321cec39487430e8251bc1ba95052a2253a4a2c86572a0e528aa2cd4e9294e3efca2c8afeaa2318dca37837507fe0bf415b8327077a31542d090fb00a2543432b8a8b1536543c45d94432809543e42488b114ea29cc4eb8c2b0ace2224a61d4430a8a530aa86d46f294e22c453a8a7314ee34e46158d971d9a542c9f2950910922cc45978fb7154d542e5b58ae916ce3edc55b5509911618045988e8916655416a7883a70062321c6f383750bd2514c87d92f529d25414a83d50911762bfc5b58ae9166a2d0c5b38ab72a0e2b42a84cb6915fa2d045738b65156a2b3c9ff828b0d6a1f241748dfcaa0f0a2ca3c5505a9d2540ea3794a2a9d353a459a885115a153a642588491581528ea7494a3158553a66f8819f15f650f45698af915423fdc57e54a3959e2aec55c8acd15822a74a518acaa7730a2c9dc52f5923a167a8edcaf923b62a8268cc2d5072e53c418886d9038e1ca43a18741294a3464a7494ff25ea517aa7fc2f724e934663948743032a1cec31782f70e8217a468c85e9006652442db91d5253e164c00f85438a86145aa7ecaff033e2b42a52c4d707f2109aa48c5992922165aa34caf90f822bf2a24d29f0bd13e4e56d8f9315513b365ab8b5316aa2b7c9718aac8bcf2f2c15e42d590ea0b54a7883a30062071c123824d06221b64a24841d084a0034a3485770bce013c2c88ecca8d30194031836b0456008aa24c2d50c6e53c41d18251073e0c4436c83750e1e1cec39487430e82529471794fd0b022bfc59a8b1316da2b4442888c3033d16069fc8e2f28d253fca2488b12a0229d42d285811a722c7c3f38b20a893212471788b12a0229d453d854520b2325469c88ff0b0a50d4a248439033e2bb2a7fce2f2a0622c453a8a7b192a23fca8085450b4a53fc5808aed157e3e6c55255039c5e22c453a8c951ff25406578933b158553f617994c68ab338bca34884929fa22c453a8a73192a30ac44588890ab253fc3ba8b210b4a2cfaa7fcb4127fe1632a34ce2f16622bbc5818b1516662c9c5978439267a51a2a7ece2f109222c453a8a7313ae325461585671ff22224a2194c38eea2cfaa52c251073e195ca5394a517b6530aa7dc061009d531e71e82de85ab53c41d180311bce09441cf85e910ea514c16a94c70aed53e669d87e6a9ef2bec3ba8afca9eb2c145808b0d25222c42a78c02f1bce50ca16ac39f06221b640e383a3006209541288de70bd20b54004804d05be53c4a6c870d0e8212845ed945f10ce218c26e86a0a9e70a2c1948314a9e3219c2cc42d5874600c46f385e928a6091c12882550db200348d880ab07ee105c20d80c90e1a0af416a873b28be14f485b42d58e1a0e7c2cb859f05aa004c0e5873b0b6e539ea5394c3a93e516457f8b3515a221447df54599e124cec5778afb15da2be457e920315e93c265678acb157e2b1c5669203158126ce42a8b668d232c3c8e98b0c862321f418843bf8f9222da188c875062226cc0e38f09077e1a441d391bf00620944a6194590cae53642de88e10e1a21b418094af090e1d32a2cc9b30d220e9c018866b1bbe51641d380310cd616cc6ef837507fe539c64393230b35539e2d994a70c6e521c387873728565214a4192a529de537e418883910b21b24570542b8aee4c8c03293ad0b351a4624f86910c6e26cc1ba83ff0e1e53a4a6f84890ae20bdca7387371c5e501ca0c82bb027250aaa73d4a7290e3cd44588a7514ee28646cb94ed02720aeca7854df8d2226cca74863707fe0bdc2bb8bf1077a53cca6f841529cd537e387874d280e5064a6f81bb056d53cea53948706ea1c3c39a87371e6a22c453a8a771432365ca768139056e53c695294ef9f7e53969a994e4a54b4a9455d54ed8d9a53ae58e8b5d155e2d447e58b5ea9d30e5c8124691893e1a42a67c5af29a91a461cb89b306ea0ffc38794a7299e37ac3488e2f05ee53a424485710e9a501c7a78ebf0bd251c4a638a750376286469c82bb284a4d4c36454e999ce15dc1fc8f4f29cf00343a5804923a9533e1cb89b30e6a3d3c2f48ce728a6531c01987010dfe145c26e854299cf53a42f446918b6653521dfcf09062226cc1ba83ff0e1e0efc47194e7074e)) (q (ReplayFast.packedGroup 6 0x57367fb8a7e83d30c6418a823903d130162938439228a301423855cb95e256fc6bb55c9867e2baa786cad715be2b6c2938f0c922f032448b55c795e22b6c58283771f25571656b8cf715c53c3656b8f0d15c5570e5978b2716564c6c58a494b92962bbaae0cb550dd22d4a8bdc0d322f556fe59c8601164d252e19a8ac08293252c0a455bd8d9a200ca46d48d155d05e60bc95bb80e63e62adcc60116a556de17d82baab6b2bdc5c28ae0ab6756c43e08ae71d8e2bf2ad8caf91d8e2b8a96fcad125be2b220bfc17f026d56be0a68136ab5b00b43f655ab95fa35dc56755a981520032ad3c78524cd569647c9266ab47056415b55a18cae165aacfcae108162b9a9b7c1c119be01249b7559d961a55a4589959b88162c42acccc7f2ae954ae2a28a4a8377070417882db0376060400680492a55565e2878de69dd30034774949b257f196c95f559595d60e04569548980ce01945e5802329120032ac9d44f0b35564669d8d8e9a2b2c1468a8b08ab1f008cac6c0630019562ea2982bca55b37c495655898c864d9aac3cb3f16aa55846355585870e2b62ac1cb2516ce2d0cabd8c912b0334ec45b557f8cc2198cabecd131fe155ee57f838715d155d6ab983872ae955e624484870d4155de57f8b6716d62ba43e48b84aaeb55d457b5573aae62b82abacecf15f555ce5728eef1d9155c6216836d004217a48d8851701e2001c019819703fa095aab7caf715f64a9435786ceaadb17a435180f119cd55ae2d78c52aad32bdc1bd8b0aaacf37ac3648eef2aae3b444428e3715f5559657f837b1625558e3e48d8eaac32bec1bd8b0eaabf0514568555d8c223322aadc00702c555661bb8b0aaaaf52fc4458dd11c11069643e81a4aaab549454c5553aaa222bc69d9552aaa355443e087bf16c5554e4578a771b2e201c5b28b23168235745b4555196ca1f245b4554f85fa0ae2aa6c6590a2d40968129374aa971cec3a38428aa930934123822aaa8f1b245d08a1714d2290c4018b6d1ba22da2aa2cb3f0c862d52805d00b1675550e07f8032aa832b943ba8ae6aa7b1ef489c41a590f20692a9bcacf15962afca9b8ac29cf315b473c41c794162bc20d2c1c70bc20692a92c8bb1535541ea828b5711862c22a82c8c1118a2c42a7bc8511501318e6318d46a27b185401150fbaa6a53dc44341a5834a1b640e385eb06ea0ffc387913d00120fe41fb8417083a21d4a9287290e8618bc87d94e92a7a517ca8288b9292a541c1cb839917e200cc34a8516aa0b38bca7494fd1c5e54fca8295010b4a2bb40cf8abeaa7f2bbc0cf8ac0aa0b38bca808d2b13a6275c5fe8bd314ce50d4a9a950515f554f62cb85a10b6e5164a538855107626cc5978b651b962d8a87dd52321f60e7ca9dc2f324e94d769ae953910922c945a18b672a6e2db2a9ccb1516662c9c597953788724cf29aece2f26ba222c5b58b35164a2d0c5b38b6d0f9210e42a28e2525314d767178a6714c2275c5fe952f0ad21514457935d167d54bea978b30aa6b35dca99cacf1b022b32a98c7bb0e1943ee03590faaa5f474c597552381aa035c15e513d834a1b640e384e30bd6548c30884230ae615b430c95250e5244f41cf83a721f611642cb945ea27b1ca4a5384230db20dd489e945f0b2e10c4a96952f164a2d9c99e8b6caa5f212c5678acb267a2afaa96c7430e52529ca968fbf15f62bfc57a8af915fa2bb4a948d80aa5b1ca4a4f513daa2244f21d3c02f074d54ae17882baaa5339147075435a86a2b3aa93cb6b164a2d0c5b3929116d9549639d81a4aa47069436c81c709c61282a90c3c107861aa2a8fcb3316562334581551d85223fda0d2c8790349546e7df945b15fd546632192e4aa2b0cd41978abca9b7013c00654bf95ee257458541a5838e17840d24cab97960ae20d2c1c719564d3c30c856d0ae6184427190d70bd60dd41ff870f0b2e069420a87470e961cd4a538e2f076e44f417e8bcb14e252f615f8153001944f61cf913191ca31721dbd4e5226106960d281c709c6435c655856d0b2e18649a785730c2217ac1ba83ff0e1e10a400583b7294e44f4a5e8deb1c5e501ca38941523f229d469c9424a97b07fc39b94bd237e440aa5ecbf1296e0f1c1de94bca27b0e8c1cf88e5005e21b43f582d305f21c343a643b783fe1c3c3a4872f227a38bca5f827b11be21b462a83b7297952fe1ba83a3073e03fc5ed94e5226251ee9238b59118a2c4a923c8bf117a2c22898cfbf15f62bdc57f877b226106960e384e321ae32ac2b685970c324d3c2b986110bd60dd41ff870f006200b412a8251048e52fca3d8009001610543868e2f248e0694a4394a70e9a501c898935302b243ea0d2c8df0349491e1cf92470e9a2394a6d52478e9220ac4319246a8f7071c655861109c6435c2b68597269e18641ff870f08521d1c3a5873528f60e7ca8a8c55247554561cf8247049a0ef41e1822b2476054c538800ca47738bca53923aa8f738bc6f594a7048e09341ba839711ca3174a38836b28b629d41158b61143204e4a3d43a780620e9aa78c8471525294657f8b5915d22c4c5b38b6d14a22adaa58d48727da221c6ab8a67133a28643648af715c22c2c5af926b155d355ea438d56995721d465553fd91aa2fc2655c1c709c610bc2f5837507fe1c3c9f593fd020632ac01986590cc21d1c39a94a71c5e) (q (ReplayFast.packedGroup 6 0x48f4a4c82b6894321d42504a51aaa238d453a8a7b11fe14345b28ab1161a4274571450d937634e476694090fce342c28693ff1681143669c89bb1e1a58940ba8439155112863a087430e521cec36c84a1084a143473c857314a247aaafccd6f1b0155ae9568aff16ce2db455b8ad115d255ec0ba87c1170a0ba469f552d950a544e99d8a80a3d71cec30885eb0e821ca438788790bc2517c9ba84312a5a554454d88331062212c55f8acf15962b1c5668e0f14421bca528c70f0bce1844a5388e518ba51bc43682e510f20c4415e85e1064e4dd42cc8a51086201bcaa88c5115422be45758ad302ea0e047104c51aaa238d453a8a771306365c78293e4862351bca5383108a1b12843a08729034a1434628887923d615dcab595132bf258b6848962d0bd158fe32b956caa2747ac2bb80510e821d0c394873b0e1e517c47090912c7618dc54c9525150a5544b039513066a2a02b1dc5e90d42140c6f3556b8e821ca424f82f728be0b7468995f9010242442f486611fe1544e956946f115a29d44bb8a8110964cec1538aa105d22b4a628c50d09421d0c394873b0e1e525443c91eb18a2526eb03946f2c7a4ceca8a8acf15962a7455e8f3f157147ae3a087290b66544a628c73b0e521d0c250850d292a1d0443c81a50e1e15dc0289091293655ac472886d05ca57e42f4863723d62bfc4d98b6d156e2c4c56890d91f4231428f5d63d2c7621545b28b63161a47ac565563d95422be457e8abb15d62bec3e093c0ac773efcb1cc84b150157e68c085e526e955aeab580812bf1526e39d87290c5e1d04a2f845b0aee10943a0873b2122418ca7385e92a9a196c98186ab10c60b740248ff0a0c7379c2f2802f0a064f72286c4a1084a1b64286858185fa2f2c15b450d89421d04394873b0db206942c0850d10f2418c3a087290aee019ca4d9637ac6a58b63318661264611642cd549b8e761d0421294e70e5251bca4a87430e1e526c18854e78a7a00bc2838ce6a93710942bb806700460194394946f0e7652543a186d90e1e526c6a8863710c62a6c54282b71c660c9c10d9551001a29dc09b8d9702d6500c36393670eea2ac46978b0c8d8f2c3c5728b631e7e2aca286c1a50db21cec3948741094216043a1870f230221e46f3802f0a1a140c9ba86c720c715c443382ba8d8f51bca4a857700ce045c3518311a80e554418881c68b0330e417982bb0ae2019443c8c5d11ca1604aee95f90109160643c85e52302379c2cb86c689431d043a187290e761b640d284a119b6529400f802109ba21e483193d70b0258b4a37945929ce58ce39487430e7651e695694e92a0658cc5b38b6d156e2dac5a18b3528f22ba2b19c73b2c6322ec54c562f91c21a8431b962eac5b1d0c39d82f705b60b74880929f07b20f6c2f488e11dd91606a7487410e861ca439d94950b0251bca81945929cf16dc32b96348b031ceca4a94e90e821d0c394870f29ce219c16d82dd02d64a7c2f486370b2238bc2c054e78e761d043a187292c5a58d432b94e6ac5b1ceca4a94e90e521d043a1870f28be38bca7f82db05ba05ac94f85e90c6e1606a7e8e2f0b0257a4a87d3672bc553fe4318d50a0c7137400f8741294a336c3a187290e761b641ff870f2c620bf415b82bb064e53fca37963310c201ac02585e90c6e418c87494a72a1a3454b1b9606a0c716842e1946f00a25764a2985e90c6e2a6c542962d1516418ca87563794ea29dc69c8d9723b60e1c9f25635a8921662b19d0e7294e581ca37832700d6012c2f486371a2a54345428a77070e365c9f25631803e1c3ca4a9499242e0af415b804b10c60bcc4338d510bd251bc31b96071db60c4653a8a771a72365c188562f953658b6b1688bb288558b654d8a8b11762c8c5a085a5280936ee6dd8abaac572d6c5588b0d14ba2b2ab14c8f90d91589e1728c4aac4b2c849718aa4a89b37aca4393ed2b72587ca268601156e2c4c5b590ad04ce1ef450b94b39486200aa26cb5916a22ab45848bad065e099c8de4c059f522bb457f8af515f22bbc57e8c0515e14fb69f694b29f533ea458b944d164d588eadc8b2eac4356fc5a1561f96da18045ab55b9ab722d9ab0ec6011535586e17e8e0aa5774aec4ae561992ba328c6c756178f82363ab0ac88b2a2a2aec9478aea9c0705d470156139116545457a8abb1c0a2baa6cacb6716862db45ac8d9516495846a8a95c91575583e44588871c121dd457e895d162158367d08d8eac1741a480a88acac13363c55e5607aa1634ecabb56059a762e12ab1cb5315ea558c584560395da0dec580560196d62cfc5aa9145166157fe45895fdaac21f24af155fb8a221162afcc6570b5e339c6f3850b0b2d57de3ba8e26abeb1dd440155f397960bec15b4d159dae345457d55f180a20af2af7c657287157b698186a4abd72bec6858af889972bf40cf8ace84171dd47448d810f7e200c40080c30996082aaf4cafb033e2b32af3c6370bd10136026800ca6034c0456755e595fe2bd43008aeeabc72be41bd8b0cabbb0404aee55e187022baaaefca0b15e9577607c85e8abb3196caec85e8abb756cc4564d159a4e2bf20e3cd151b1e2bfc0e38af4abab4cecaea55d981e21a9aaebc3352bab2e1455c55d384e208aa80ad0151621574617882b6a267196c899540996c62c847c3940908e1573e5a98c911635) (ReplayFast.packedGroup 6 0x3b8c54d941994ea29cc53b8a191856365ca768139056e0c9c444884729d54dbe7e58b5ca47f21e4a4394a726de48fca0c536fa9be2164a418ed915a548fe549884726dd45ce2bb8879290e0194a538f35198a0bf4a448c39247e2bfc5928b6d15d22dac8b98b58a47f48fc4238b5116be2c7459d93f516b948fea498d1514ea29cc53b8a191856365ca54923f29d9524e31b940b0bd2339c8d8808b005a0a041ec83271112299c5308a1917fa2624ab99575115e38dc3df8afaa91357740424cc5a90e529c4728c5d198a50665b08b6d156e2c4cabd923716d53316a78936f281633145a88aad1612366c5aa536fa90e529c68a8a9314ea28647648a96998b502c3218b3b15522c146cd8b3e8377018c1b684a1034a0ffc38781bb0e8e1d24aa58f4f003e138c9b793d7283221842d9886728ce33141ee546790f238bca72947b1e1a3efc16d8af515f22bec578816b2b115066a72857710f2506446f8bf124a651bc025962d0bd22a1431b8fbf173f2a6c54288bd173e0e1c56f54198aee5064b1a866108b2545c034544b94ea34e48ed541990f251eca0c922f9c5e5394b038fbf28522bd45758ad3245e2bc2a0cc0692122001c02485e905c60654333c0310ccd4dbe3a3954b00421d241ff870f26de237c17e886d0ae216cc15c82bb064e04e491e867310f22a6ca0c942d917a2a42a0cd42d14ea299ca0c8d03152d5066a0e95b4a6df138c010801f1e9e0ffca4c936f0ae2219c15c536f8aee01949b796350cc6198422c859b01060bccabf536f90f21c3c9b78c5d1e1b51ec7178f0ca6df38bc43c870f1172218c15b923d0ce63c3621581c72b0e3b6c3e4940c8377018c1b684a1034a0ffc3878f0d1e9e10a427181bb28964dbc2d98879281d4dbe3a6870f0aee21e49b7962d281f501ca0a940f2831512e38788e528ce16cc43c8479280e5034a05944b08162ceaa33c74d0e1e15dc43682f92c5a4244af3847883773d3c214801f09c61d341ff82ff25be06ec2b888612b6e07141f08cc59dda396c2f441bb8e9a1c3c2bb8879037658dca378deb290e529ca039415198a512c68a8a9314ea211ca49544ba81a190c2058b50a5bf526447282b923d715c44364f0d80c612840d2874b1e1a47aca72944d1c5e51bca1c82f72afd47ae786836d083e1d2c25082fd179629c48f58573297a4d3a8f5cf0d06da107c5e582fd091215dc0338023056e086410f94889e1b1d2c2448063294e12844728f0d29ca51344d9885510da2be45b28b5b1562589c565513396ce2d845b68ab716262ba43e09238a0c7102c57b4f0d80c6529c3a5848911ca3174a3784a107fe1c3c43c95510856071c76d8637287110aeb038a75143234e48ed8a971da252c2031c36d094206941ff870f2aba16f403187350e5e1cdc7a78429003e137443c956d2c7e521c31b86590cb65364019842b29ca3b5c24f8e311c965494774d44b159d392e7258d149daf53943978879290e1cdc38794951b7638c47658e4babd229d450c956f1d92067c5644dbba9fe4daa215c5bd217a21e4ab686590cb600cc31b94872c7e3c3403290e71c623ba400694950f763bac09c8ecb14ea29dc50c8d970d9a56f45af406386da16f4250955d07fe1c3c03187470e92552c46e8f4f003e137435086ab2c7e18dc43c8e2f10da37ac1728d5105fa127c1e994e528da1eecac1942914ea22dcaba8a15143e2f4c4be91db070e33d2031c36d0b7a42f4250955d07fe1c3c0318f4f08521d3426e956d2c7e18dc215847911c20c04436447990f238bc6f594672ad25594af1840b282910ae2de806521ce0034a4c936480c70db42de90bd094255740d283ff0e1e121c3a5841f0856018caf788e1093e44cc71795790d5618dc32c81150066008c0348271000e065c6dd84790c5e392a23ccdbb255a07b412b87bb25be58c45b38b61156e2ba4abd86ad028a0ba445b8d5514e5018e215874b090e0db42de90bd094255740d2949508f2018c06686ab0d46218c32c865b0cae00cc717800d212636ea23cc4a10e9610aca72848706da16f485e955d034a0ffc43c906323d510ae1b685bd21ce0db42de90bd00ca019c250955d0e96121c23c81a507fe1c3ca4a8d5110c656847178879290e18bc6f5955120c65534ab686370cb622b47f88a752c0e286469c91db2962211c364436d89420ffc38793eb08561d1c3a587351dae0db4a53944d107226cc42a8b6516b62cbcadc91f8a89b529ca8d436d9dae128421587350e961d1c244836d2bde38bc3fc95551b7755aca898dba9c97392c54d436d9dae128421587350e961d1c244842d003e0db4a4e8cc927d606941ff887923d71c3ca4a949b292a1c3ca7f887905b60b746f5816b253e17a431b957f1c5e57a4a8794669daf128421587350e961d1c244842d034a1c3c8f583ff294e12fc01093eb289a5194a378879290e37acb039551292e52a444395e527e2030c19b86c9142a2ff45e98ed7115e3b343238f76a9632b841c39476a92f299c5308a191a722ff4ab98b8523b5519617e8673247a49d2a26d4a727d6239462e88791bd6581ca3294b1289a57928f5c4a108561cd43a587470912525ca4e81a50e1e5024a4a91eaa813122487351eb87fe10b4786946f00424fac14388790c5e581c8f5863728fe566468a51eb999255c43514f0d80420bcc33990e71cf3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4fac6f5942e8a1b1c3c69c8ecd07fe105c7d4850d16ca3e5c59795b91a8d533645d94b596d62cd455b8b4316c252d456854cb943234e43649424a8ff50a46dd8e312c8950a6717957ea827521c53a8a73143230ac8128b6128262d7a812d0251d922b32a09cb5d159252f4585524fa7d651cca3f94772266102c9a150259d923f8c5594eed86a2574c011442b90ea21f4a09872f0e921d1c39d95ef10f20fdc0058009034a0ffc2159025085e00840b1947b2c36007ca3d88b90e1e4f5c7768bf1249d3bb645c88671dd9493ea3d88b90c6e2e7c331924ea04b51ec1fb800b001210643a4873b283622e48128bf105ee16cc76182dca8372f2c17e851b22f7058c15b50258e5e1d243a3873b0c6e0ffc38790250b662e7a812c8b90e5e1d243a3873b0c6e0ffc387857722f609d45cf88218cc64092215d5ef10f221f4a0987470e921cbc39d8637001600240d283ff0e1e506c21593eb085e007c010949902c6485ca4f880fabfe3efc53a8a192add10ae0d295ef0012002c43c941310fa506c39787490e8e1cec31b83ff0e1e10ac2d98ec31e1a30e4a14442b834a57bc004800b10f2504c43e941b0e5e1d2439d863707fe1c3c215963f18ba19cc4078821032a00c4a6695692aca211ca65563fa9ca532cab3caff13663efaa65d49f299657fcab08c7f2cad50a67179581285229d4aff442b88563b6aa0dc72f0e921d1c39d870f11be506c21794b910ce00840b18e0b2acd560e57d949315ed559e00f93d71ddb3bb41ee54b9a7d62fc462a946f2c0e3efc57d8aed15f22bd457b963f15dd506e31b870f283616cc43385711c5e2994a10d4e52889506e4368bf105fa51bc43c94e51f7e2bec57c8aa128362b4a927d24f0b35504e43a95ef0cb619640198879034a1cbc32b87490e8e1cec31b800b00121c3c43e956728265274217802102c65084433868d1c164f5cb2894b8a84310bc00f88dd07fe4f5408b8deb1c5e237413a90e717e251b495687bb2842560aa09c72f0e7638bc46e874700120ffc38785bd0aee596c355882322f6560445f8b0b161e2c145868b010ef61f2421c9412ab032dac5928b67168655943e495811ab9455e45f8b0b161e2bac5868aa3157a1deca8a9156aacf1cbc32b88dd0cb61d243a3873b001600241ff870f2ace1a34b2d842f003e045c71790e717e2599ab2dc0090aee0334b2d55678e5e195c71788dd0e921d1c39d863707fe1c3cab3949d085e1aac010886702c63b0c70582dd2ccf581c9569420aacf1cbc71788dd0cde0ffc2e285570b7a15dc355882322f61cbc3a487470e761c3caff8a7514e634e4615898b284a559c42394e518ba581aab3c70f0e8e1cbc39d8d39284a28646f587490d921b3c108966718ba542cab395570f1e0682b33cd39284a50a4a8b517ba2f6494aa5cd3eb1bd659945b58b25166a2d9ca5c8b42accb22fc5858b03160a2c344418b00acc72a34b30c5a5151150869f58deb1526508450a89252586597e2a28a8ca5874b0c59854bb963a2cb459d94bb16b559762a2856713a62ff44ef892511623fe416295c4acb7494c08b56599796562c15e80a100d5562e8c2958aac531abcb148d02acaf55a47679564a6bf4d7c35154b98f9252e2b2ac1392881594e5fe95feaab3556457b565191c619641ef8275006557feaff88aca97310e42d294b8ac9f1dccb26c6af0f7e47fab25cac1028a2a9ab24ca171da1591e122822aac8b22c4b168d272685574e0f595d2ac872c2c64d8ae0a5872cd45938b1525862cbab20c54519ed58fe3bd91fcac6f141c28a882aac5b2c3c64d8ae4ac4f34e464855ef90fa018aa2bd5e7132e515aaf3c8bd16aa50dc6858b52ab7b2cec5af942526222d42adbcb6316422cfc5aa8b692aa24c4464850ad9bd6554485688ad136621545b1949316b542b653a8a73143230aca5490acab4b1dec54b558995621f24559557faaa222b2abccae507022c3a738cd270f7e39c2ab8c5110a2a1c32aafc1ef026d55761448ae70fd22a7aa92d5511ac93fde1448ff6aa3722ec5b2530f96422da49878b54976b1dd45da8e88aa2f557c55b5343a6862b9aa87cb0d07022b8aa76d61f166552f619f8e88a4272da45879213156551de5708b0b070251daa4dc8671c15525e54886011661524e76888f91a05521659e8aa9160a2cfc95c8adaa9072cbc5538b0316624ae456c548196ca2cbc5b195b91b954db6aa88e2f2a7222bc4248a751a72549a8b9cad910922ba21b6d4810065018e43a8062837755a4a3b4063894206941ff870f06da018c0dd87350e5e1cdc7a78429003e0084271917327ae4db443085b310ce520c1ed83dd050200b408c5483a9ca529c43c8f35247d4db6a53857710f24b7c9b694829c97392c42c94df15d22ae4ad28ad2a907521ca7290910bd218dc72593bb90b22a0a9b6c2f705ba0b6c0c7944ea5bf15dc43c94e5294e239443682e5247e216496f8ee9153e2ba45708ab915a64db457252df80d2424479a85e90cc619849dd523f9f7e57a42658af715422aec57587bf1b1945ce39a8f4f0852007c27180210e5e529c39b83ff0e1e45cc2b888610b66219c15d8a7125be04e491e867310f238c4a43923f0c6e521468a94192af548fe2f491b101560f840168280a2e7529c2bb806510f2521c8b996350cc61984006863700660634339923f05fa) (ReplayFast.packedGroup 6 0xffc38786d9082e1ca43a1841b0ab218bcac59659005a0284aee9217182630e419394070a1a3ea47178a512816503457d8aed0b032bd49018aee890f21f42f491b1216e4b3c24384dd0a7a527401780310db21ca43a180ab2b1606542c094e9292a540ca4482e28b03238448b88670d4911e618383f9001621f42f4800923620fdc1ff870f083a10549ba841908f2160439b940f05fe2084050802302b257cc15d88e523d520860559453230a00748ba4581a6ea17a4387874d0b0200bc01680a12bba1fac88182dd1872219c17b92de8b0317a40559453230a339c4308867122e594223cc5bd29ce1a8a183c3f9001621f42f4800923620fdc1ff870f0e761d1c3a4872f1bd60c1c9f58c49085e527401680a12bba00840ca8c1302c60b8c2158cfb104211e4a4c9217245d11e6387873b0e8e1d2439793eb1c5e37ac67d882111be11e417e82bb242e0144193858099f73ea457f8b2516ce2d0c5ac8ae9166a10e4321829122592086a1895e7117a4fcc511964916a916067d493eb1bd6581cac194b12586524c59f8b550c86597223cc70f27ae0f7443394b928ae2a6a215c8dd2bb10c1e39787490e760fe4005887d0bd200248d883f707fe1c3c9ba8419060e10ac23c802d2bba06541718f0c88f31cbc3a4873b0bd21c3c0559453230a339c00e917510ce519a215c7490e76237ca0d90910aee219c48b83dd07c2088401143078b7a4d7a105c87d085618dcaf7887907ee002c00481a507fe1c3c183820b08f2529c2c093eb104212243a58735215a33ec7cb8c5d11ca0bdca32801d00d629927cbd4a7289a559c42a8af9066a2b2a67dd46f28fa33ecb03482187fe1c3c21788210e6e586c774d4a71b764faca37946b19f75664abf4821a94e36ec010801f27d6521c387874d02c633eca4c92171042504c91f819110721c343dd88b32ac2595c50a8ba1176629a43b0961529520c24af24cfba94e36ec9f59487256e208490b82fd064e33ea6ddd487285e2db267dd419295234545338a1929bd16061ff870f0db2105c3948743083615642c0953b294e51bcb038d1514ea29dc69c8d971d9a476c76c950d1c120cbc5888b0d1c1e2c022acc7290e86529ca2c94e92ace20ec42a8f9716a62cbc2d4948088f3082c183863707f2002c00483ff0e1e195c23c8dbb09121d2c39a855911725254a048bf11dad156632b8e2f1bd64fac31b870f0ab2493ca399551285229d4a098d3919f619ca2acc55921ce20826ddd3eb293a521c1ff870f085e36ec39b8e4b14ea52b4a144e4b9bd6532a6ddc0210e1e1d340b18e4b292a4adc6dd8ed79c623ba495694cc9c97007c3878e4b2932485c76b882110ce4daa725c70f256e20846ddd49b21cd11e632b820b060e00c41fc800b00120ffc38786d9082e1ca43a1841b0a7a11e4a4a85592c66526cb17455985ee52248ea4479806214f43a186570c6e1c3c394942914ea29ec69c88ff2a4e11e4a7a8dbb1c960bcc3398c3905760adc0b5806f00a20c9caf5837b0ab1392ea4d870f23b63b641978e4b10c6382a725c6ab020e3b041d84dbbaa4e38bca749435033e58f223cc6570c6e23842c08478980b0bf415b44798e5250a453a8d392a4e38bc3a194e92c665404a1a84cb2a7e2fc499d85450b422bb46c58af884170c1c01680310c6e0fdc005800907fe171420e841508f219ac2d9859b041636ec60288e49b7721b417c8082980b00b496c80828417377c02885b3294e521c2ab802d0e1e1d34602819126d61c3433982e505ee1eeca729413115a22cc41e95652ac2580ca6896571742285c5348a431002149c1054c05a8562086a7294871c9511e61838031082a106429e841d0aae00b431b800907fe1c3c2e2866f0cae16f42bb88211172218c4708c050e6e38bca14958108f229d45398a77143230ac6cb8a93108e4fa2602c5bd0cae19bca4385570c6e17143a686e7180a019ca3f8dbb14ea29cc53b8a7b1c6228646158d9711fe52ec5b58ab72aca2c4c5b0923716d952ee38793e9108e2bdc5578b5f1f4649ac57053e9a9523824920820b16bd301638786570c6e5394a098ec305ba38c468a48218b7a596c35543078c6e0ffc38792bf294e599c410964d2ba653049f5850d0e961cdc7d48deb2aa238bca149415215a3014adb946b14e60c1c1848a31177a52ea286c70f07fe574ca6094a70016002428693e90e6a0654717867328b54fa69f583ff2982521ca53842f1f524fd400f802127d20bcc0b1921728320c9c4448a671432275cb008d271d922d7ab26c6610cc600caae9c00b0e861ca40ca8417294e1434339945e90434afca53863707ee0fe4005800907fe1c3c20e841508322084ae9964d0e6e38bc6f59407285256dc53a8a191a723b44a12564dacce529c3a691031d863cd461c964caba7208438796690046574c39b940f02b257caae9c8212cce1d34ae99102acd7215c7df53f5a9ca521ca53966b1f7e5404af484cb15da4fd457a566b90723d043648ba114d2215c5789267158559a6b33870f2ba6440ca07874d05f63bc2b33c5150fd5574e17b95d2aca3529c15c8f352c9b539491f563f96a2231c5af54f5a9ea2c3ab0dc2f9252d574ea4482dcaadf2b7c3008ad8a85f2dac5928b3516c259345ac450d87ee002c8818e3107fe1c3ca148a7514e629e450c8d3918562824a85850d290e)) (q (ReplayFast.packedGroup 6 0x27c2aa3c00700d555164b081e6a9832c7c7318b20a4932bc41458ac2a1c72bd41458ac6a0af2c5c3218b1a841f083c59f4b8d9642083e3e488ad041e53e25c5c337298112ce29b84b29157345c47c892081d3103435685a9249218048fe8791115618645338a611432275c69c898901d122ae20686ad14ea29cc50c89d71a72262c074cbcf0ac2438c2a481210246491445584ff171603a482b423d881a1ab432386490b52492430091fd047a1e445338a1913ae2e3211ec6ad1242353c48489150faa55145118a73248a08f44575545881a285c6018b8c8c33191c32490472982242430c88aeaa4f2b3419a8afa866f1e4419b8888a0af210c2a590e30242048c92288ab0faa0c6c189890f016a415aa86c0e9123d540e57c895d1619537e576895d1601534617494cd82ea43da526c77b0d5a3edc5118a17185644bc7688f751ba2101c3058a4ca1f30e0c87c52498f1e3dd447c9248a99732147bb88b0a983411c7bb452b939a14aaa5dc3391eed12ce3cb80a1096552e63c88341111149761778449088a4e7cabe417382e61f54922522789a61b22246c023022a1232259c7970966485630984e884c3098490a4d4f868e489a528c5bb14a1018e38783ff1a9e018a8a5c21924b943e6914914a9eeb103c3c786c8841f22b45398a31185629d450c92c924223b446818bb7099e083c06184f51eea43e2920ca1718564902062c0f1018a045a7aac7d31ea952b60a29210a93b2abc6a48ae0a9031f24352ca6714c234e45fe8953288d0c36539830d0d4951fe03f844500194b9e6c7826725ce29daa3ecb651a162da2a3cd39f05b90836010820ca8e72be43e48afaa8d701942bd546796d22d547c38800a8cb582455d545795fa2e145735453946a29daa1cc60b0c1224227f7cc2b14623fbc7445395865e4e524fbc6d713ed50c63e08ae2a85f1adc37944f189e213ec5228d390fcd12062cf84810b31355e0338d56a8572ba4abd8b9ca83f0cd414583129fdf0cdc19c83091fde3ddaa0dc6d500c5506619a8900a197149c865540f916222b49a187c12a1d383e6cb8e0e974f1ad43de8d8125ca4a9c5338a6914c215242a58d391b2e2ff468584f1115e0e3c5d353f598562e029f7d24f16494d7621c8cf70dee151478652a387fa0032927cb150c022c6a91fcb2508722d0a89ecbfd27de50348e995449daf17ac6d6cca5115d355e9a7857a891b331424646a598563a22246c6a7091a1a92662c613227929463088574922f16947974345868a222a30cc7d5122915660af8d1884db24544b6826c89431f246d6448980424a8a217caad16aa3edc56f43ab8d2222bc97b82bf23a602f45b342bf817a2daa0d2c22506e5028638783ff0142138c91f80630e521cd439787372586435c214856d0ae618643089375001621e443e94a7034a245c105c2fd14c90696a53887d10f20694a7293f528262d645a1956518d5069679a8cc480c721d491f80630142138c105842f085a50e43a5924f27d6002c24485eb034a0ffc387887d1c5e21e415f83ab11722fc462a8ed6875717ac9f58e2f057e37ac6ab8a732afe29449ae90e729450afea438deb292a55446ab8a73115e5594ab4959d2ac2551c1d59492841721d43a180a109c6018c927887d0942105c1fb800b00121b6491f81a507fe0afc43c85590c6a082c9ae940f1796485aa07c74328f14d7647082f717e20b6c34c91510329156630a95230ab1082e38785eb281e525471780230c6a082c90b83270ce60bcc0b582bb00a24d74a0c956510922c0c1bd8aeea8335254aa895652bc65584b078d6f288d503ea4a940e841752541b594e92a06082c17182db10c6219c042802f01e64ce2105c20b0329503eb03940f2c1e4db44248ed915dd503eaa88e2f14ce298469c8bfd29ea363c8ed42bfa59e165c31a886701aa035c15f88790ab1078630a86990d2e0784011540995522cf459f8adb02ea511aa01cb2b0a4e2c529f4cc2b25bf360454b4f0d954e05d456c4b9f959a4a3c587480fa88e1be421c8b20876f14ccaa640638142184430c934f0ae648fc27183ff0e1e0edc40790d726ea21e443e8063082a1d34a0782ff02b20aea407c41d2bdd0ede05086110c3215cc2b6923f09c617ac1ff870f0e761d1c3a4954b21ae002c9ba887910fa2e7c1db8a6505e63c321dbd47b1c5e539496f880f11560eda5cfce2f11be2fc46e194e5150a3efca2b9411173d4dbe558950f23214d7e3568c90a5bf51ec71794e52ace584c65181c6a5b31dec58552c38e521cd42174dab90b636aa95bc8cd150d493e39d8747085d48fe2f080a0a45f53dc54551eb96662b3c42884caa37351bc55a8b6515ce05d4a01510396da211c5af50ad955e2c749b78b509827304c5ae4f97954e2cc45968b031b1a2b026d5cd5d087236aa774caed15ea2bbc6b98af899f737bc560884d1591304ea0f8dd8922f53949fa850d956e2bfc5688f350031121e1ef886307b111e65768aa5163e2b5c7018b00860f093c125870c8417092cb2341c19b3a299a050c1a507fe1c3caf7800900160fe41fb887910ea082c2f4887d060e11e424380a127d607043a58735287218bc717944d14a22084016850c8383529c1ff870f189200bc01695dd1b761fac60989170e6e07047748a51a3724fca48bc70f0e9a4fd461c91028143529c1fb83f90012) (ReplayFast.packedGroup 6 0x300c3078d2aa98f38bc9f594d316422c0457694c71639534e717949b27d637aca698b3b16165074a1295690a8a10e445f8a231c4a27c2a69ce2f29364fac54b8e2f0ef6534c5828af12caa4b02a69c40d1da228545e99422a9374fac59a8b0315de2cc459696952935497e3bd92d4932f1cec9f58deb0e921d1c387946f08b64b3c2188997143a2bfc5928ab7162659c45744a1da8de497c50e8b2116022bb4a63d69729371dec960c8bf25a9287692f946f1bd628748fa525fa9a606ea50ec40d143947d657d8ab315ca59c45874a1da8de1dec960499796062bbc58a8ad92ce22a9a22dd57529350ede3a4873b0e8e1c3c22d83b7132e2be45588b5b16c62cbc59e8b1f16ce1dec2db90e9081a2fc4565925f15c5265e1db845b0cde1cec3878a1d23ea0bdc5f882db0b6e3334667816b1c5e2d0c59f8b272caa10344cb9244a3eb0edc39d845b27d61d243a3870f28de526c2db90e9259e314c43692ad086201bc172958323ea2dac59a8ab715d23c4456851f5a55a560ca3791f5298e509c5528b2115ae3c4455f55839bd62b8457b8aaf283a0e1c6fe5427881a509aa63d46f142a287c5e98b8712fa476c7828cf4a3eb2bbc5988ad9165a2a9c560877b23e9526ea378b1716862cfc5938b3b2caa1034a048997932e3b4250ec3b7143a2fc47b6c5b71519287622d87490e761d1c38783a72d3a16dc9678c5308b203fc28dc00901050ede39d845b27d637ac3a487470e1e15fc717851b076e5a7457c8b5b16c62cbc58f8b672a5614cc206877b0a8a169417b8ed1149623a450e828b00a223f456582b91a560eec2f590b688b718442de857721ce15d4848963a876f15fc3a4873b0e8e1c3c9f5851b2aea5a7454d83750e8e0edc5448bf10b420bdc2bf8e2f0e7637ac3a4870f08723db42a28c91144628a44e5858900de475416f80070262526c22d8c1395ee3cc4564445b914a560a1dbc5330afe1d1c3dd8c130c2612bc85b91b1076e002422d4f6d8afe38bc59896952d42265c6ae451ba7d638bc6f5851b15f22d6c5b18b2f163e2d9ca95840d0ef615142d282f7149623a4145805105ba0b6c5658ce90415146e7178deb27d655d417b851b15fe2dac59a8b25298a35742a285a50872288cb4c8f3100de30e4568451b85ee37ac7b68aa516422c545768b1d0a8a531c14582dd05b62afc71e923d06b6146aa63c77b05ee249485d8a151446484464e8d0b02722afc0b594c69edb0bdc6f584392d3e32445118a29142e272cb5085450b4a3db42c456a185ee2cc45969211027249d4b25569f887237acb4a85450b4a3db4b4ccfdb02d60b6aabad3eb1c5e37ac071969923e255ec6488a23144e285caba95850a8a1034b4f8922ab0b5614577460f8c1e159ab4ed3eb1c5e37acb4e8b3d162e2d0c59f8b27167659543bd840d0d9228545e9939f28115a761ba857f273e54ac071c57f1c5e37ac9f5969923e23244b4e8a2315fe2cd40718ae8a3e32a945908b1515da2b5c2a291f11f6d5a766488a231456289c4c38a77115e22dcb4e8545114a27c4b4fcae105222bdab4ecaef15b23c3414882d12d37160c49156998afe38bcb4a969728e61f242a2843915665a3c57256558f922cfaac1c57f1c5e37ac5128c90982715fc71783a7093e14cc39d8deb0e921d1c38796950a8a5074b4b85a5081a229460985eb0d4e04541dd83c5004651b4ac18771284e292c4748ba114d24bdc14f8888982710349a38dd92caa304ab4bc7c916415a563e48b30ad272bfc5928ab7162659cc574552ba7ce4fac6f58af916c654ac5b3569196062c5456c9673154d1c9639295a28c1f0304307552b96b62cbc59e8b1f15c61dec20682912a555a3e1488f5d26195a3669c86f8ad172ecc52052a98c024aa29dbc291065e48641bb93b6ad132be457e8afb0f7a5a1e57e8aa11a5e2baab42c50f09755a0e5b2968196222b9c7018ab4acff2d8c5878ae51c062aca809cb3d0f7a2d026f9c2251be508be1d783b1045e03748094bd797ae026a913c4cf244d1b1e70486c6a547144c28792a2acfb08740fd567bab962b0ab3ccd8116c54fbea7693ef2c42588c948965c9da71ad47695677a97e4a86443888b25421e141978b1099570bec65540e38522038ab36d4432cda2b9ab3ac27707b159ce21c96719c062ea4986566f95de3c3477e8ad8a3eb0a4419a91f4a79f1ab4300888b14ce28647ba8a611312275c2d4840d179e47f42b085630f22210c2a48315062602cc09193ceacdb0a444f8565bacb62c72b34c57b14ca0aec0a9934eacbb525c5b5565b96b62cb4b208b3aacb30a4418a5657aaae57949f894970ef64864581932d16115946a8a8888ac932d845e78b34ac8f2f545404d57803a355aa6fcb2527de537ab19cb0912ba2bd2b17cf271ff13c7678e8440ac371514b0456178c862a42b04cf311ec558061128221039557ce51891dc87d730ac444829d07d557be2058b568c1f006c4fc860eabd72db4589961715fd579e06680cf057157665428a8712ba2a6aae9c6130a6a1a82acecb3308162cd2acccb4108162d0a9e7c9091bf24f3c4734f1185121ab40a282e91f6e3c44511558b8516249296dc2750fba4b6aac1c2ef00420ae4a20806b0092054c8ea557d9456261c1674f2b85223caaaa6c54515b10f7e3d4836111450e561a8839507bd3c4650b89751e22))) (q (q (ReplayFast.packedGroup 6 0x2bfc337870f0b8a1f043078b250e96170455b8879290e2dac4db8c5d21ce22e45899565246d183e2a2885b081a16949af94e114461e243c3860e9b2b55d49f583ab0e1e21e46f594871c5e418c6ca8b5f165a2d7459d941d1176151496a8b0b11c25a3c3a58b1d284a169421c8a2300524a647f78e24ad1f1c3c3a694b1282b170462e4d9590f20eac3878d950e96102cace8b23081a50526cac3ab20c638bc43c8deb2aea4fac3a6966d13723652b36c3ab0e9a17043878c5d117253e2b0fc8c92431535661c806f2d314c9e20694d49e174c9c4434dd5954e4e545814d958816587a4dcc5c121cd26dea8e8ae88f872d645a185a30a8a216c3568b6d164a103421c85271e1636546ea86410c8a26e44db8a1717a62f3c364935f04221f0aabad57515352eb65568b09175a4e52b1dcb31154e2c0c3de939494272d045998a1316ad38fe55a8ae72cda38fab13cb2b118e2ccab0fcab515ce59b458889811c0557f65998aa715b236e458155df8272014415d557587561c3c83188792ae9418e8318afc9ae7529c7d495df163a2d7c5968b5127e24fcc6b98b3aabbf5664ace840b2c3e2c8ca058a10aaeb529c9f58e7d0c3253e617994f89cfb2d7c5ae8b5127e22cec73e90a2a9f3102c7688b688c33529cacc959d08162d5ca05861915cd534e5a988bd1f7d0eae43c83aaa98f34f416754939512509e54688a515154d765548b0515860bb41458d36a6830bf45e58c7aa65b0514492906f942a2f3a6fcc5a5151531ee20682b9056e014409c8c7a9a5b04c40064c9996164fcc95d477f90aa10e464c40df8e764fac3a387f101be2c6c58a8b1720ae2b5c30cc9d11d8d037e356873b27d621543a480df0a032ab459c8b2b15be10e42a2968e81bf1d1c7d486ad0e764fac42a87490e1e037c5338a6114d6286464a8d3917fa28246848e910a022aa45938adb02e628b41c3906f06724f3a280c8550c31037e3a38fa90d5a1cec9f588550e921c3c06f89e1144629cc28096210c33190c9ae4501a08e0cdc443878f1bf1037e3a38fa90d5a1cec9f588550e921c3c50b8d2d1a12140406f96212ade10e46578d3b2619037e82383370c32037a280c5011551037e6fc8a79141229d464a89830d5a21543bf86490cfa4d7406f8adb1fe305d49754df990aa3a443bf8a9f195e2aa23bfc8550d5a05cc3bf84371729186682388551452289c5048a771d2223cc4a2810d0c3219f2696cc0313e20a4456c956f1a59378e3a385c317e120669cf8ff08eff215437987d317290eae54a83ab11be218445c873b1bd61d1c387877f15fe2dac4d98b25298a2c4c6c78a751a721f9c64884310b2e2d0a3bfc3ab1032028446e88df10c222e439d87470e1e1dfc2ba85eb10aa37e46f1884724bf555c5308bfd22af561c3e481c69bc72c746f18439167537e69ba84311bc6211caab8a671a721f9c54b4de396ba53e43be43ab952a0eac54d46a59922490451143ab952e1714387874707561cec3a486a51bf237ac6f1925310aa211c3bd87c9223a455ca3d81c725aa29d4b138b04a4a7215458d9057117a2e328abc7c90e1e1d1c39d874907561a946fc877b1bd6378c42a8847223a455c45e8aad1672573ca708a231456289c1ff8a171462261c53b9211193a2edc09c9455093a0bf45388d5723ea4d0456f838705224bacb4d88b6a3eb544430b85e9291202ac07d8c38a2af1f2442a94ef05fa49047688a2326be502288ec85515e232445138a772bbd3b469208a2314e6342c8e98e0982d60dd43394de390aa16cc5e393750862378c57d8b55117a53bc62e8dc323ea2c826f1c5b310aa211c3bd87c90fce378c51183ff185646dc6df85790bd60124937888724a622fc5844df996ba2bdc5a88855117a52c4a778c5d0b664fcca128d3b1cc51a961d5873b0e8e1c3c9f586a516b62d4c5b18b2f163e2d9c45e877b081a4cb447c8ec88d4b1cec9f583ab1bd61d243a3870f0d4a51ec42a949b0efe2dac5928b612aca581cab391d305e629d450c8bcf103704e493a477f8e761d1ca3d885529364fac387965714c22ff43be877f1642580c8e9477f90aa1dfc57d8e0916aa55849e7477d96ba55a48e946a595361cec9f583ab0e921d1c387877d10362c745ae8af7155e2d449f8941d10aa16a445e94b11f7e0bdc3528997a656222c4a9c327057201443c0932b0f0622f482388551212254c53a89d71a7215940b78df892a722f442a86191cc51a9642a86a490371c3c39d874907564fac3a3877d0752206c5528b2116362bb43bd8855117a4cac5268fbf14ce2b5c7ca8a1924ea04e4908481b8e1e1cec3a483ab27d61df454b877f881a1dec7688ba114d24cac548477d96562bbc5988b2d154e5a5445e88551f7e0bf49208a2314e63edc685895315b10ede3218a1087570eac30885bd0d4215d440d80a087570edc39d87470e1e0eac57c8b5b16c62cbc58f8b67161a103445f832f29250eae39d93eb076e37ac3a487470e1e17144cb877d0b6e4b3c62e843110da2154172949b07562bfc5928b61156e2c4c568828b065234da1d5c8551bd6455c1d5877f284e2c845808aed2d2e497a3bfcb5d16162b24ab487e71a7244721d5c855142a28645fe8bd3075657f4379477da7d619bc6f58e2f2936531c5a18b6b164a2d842a285a5087253142068de30de61df43bf8a230c1f) (ReplayFast.packedGroup 6 0x4cec56446a5a94e521c6dd888723fa29a45af8b1d16a2383c5ae46178f822db22f1c7c116bd160601795ac890323841ed443796da2d8459a8b2516861f0430743119ae62d843e18b34837702aca7283ab10aa5132055c4810376506c3638d570e861d041d5831128d615d44338861041a008c2c085e9086e02ac1b7802f056e150435f458189b61b8c0ab84b1001910de8d885e9015600b407d828107c10c46387858103761d0c1d5848128361b1ca5388792c0e51bc3a0934f02be083437182e505fa1dc41889551178e4dd4514806f086210dc6288d5f14425a220ddc1bb05fe1d2c2c0848107561c3ca3788790f5e028436385e30b6646dc4368617269e1c9447245e3a94e37ac2e295bd2b6e501caa892530d4a56620ddc48107561d342df85810e1e21e43d780a10d8e15d42bc94a700ca06ec17e94a72c0e185c0dd8bcb269e37aca3785e3056e04e40a9800d07fa10c42228bad2aa21bcc5118a27142e29dc6c395b4837706ecaa89133081628a25d6d40b2371160624082f30b02506c3a18d57041a4d3c01191b728d62eb41b782b702ae475400684b129112eb6179820d269e51ac8db8d5700462eb40ab86e309b647d25d6c2f323aa2e9c042458189020eac17988790f5e028436385810b7e4dcc2ba857918ba29c430b88e5269247545d3808524ba4dd25d3c02d07321a0e0ca86728b0321e43d780a10d8e1c3c3a685810d06501a363c6110b7a15d22c0d4a70b021a0e2d991b718ba185c9a788e502b254422c0d4f92b7913c65568adf1b722c2225ad5fd15dd120654d84f110f212043a1874107561c3c25a82d1a8de554416890e9259e52542188a29086e1dd46af8a271a7229dc5228e352d1110de3638afa85a35544a3794a714520b4458a8aed1642493c56b88490eea0a445d342d1aaa228a416885810eea554421b920315be5814766443795b2500c71342d194522bec5598b312cba2d5457288492c3224042d48f87070e0a445c28175067229d453b8a79130634e46cb8a0905a21be44038d470d0603b421b825d212d28a65b48ab515ce51d4a2b44b589e212043a1874107560bcca9d928302be475403f84b505e643a42db9491270a4e2415c44b5875621e4aa8885509021d0c17987410e1e529c2c484b5162a2c84927884912a752046c044b5896a212454544b58e1e0eac24087410e8621e417984f12aa21624a5388552506475403f800d2a76057ca0d8a970eea52044448887064e17acaf282b900d6031c2f49181096a2eb4901963a896b0bcc2cb83fd10c212d4258939f00462f2caf383dc8b13529c42a8afd16d22ccc55a8b2329da2d5ca408849111616a44a9932a89e32a6c43c84810e861d04a0d83ab0e1e17142c485011c5e554448f88bb149a13c458b8b210d6a47c2278ce2f150a554448f88bb0cde26dc5148b3f281234ec2784a29a1862a5a4dbc775152d247e57e8b6916661ad44248e3e8a0338bca538fa91fe2554452690570d6a1dd44db911d0a02430c9018b268b1338bcaa88a291176162458a8aed162e2c8442485450d6a1dd418688af22a60dd47f786731446401a2c4ce2f1b5628a445d955105e64fbc2c48833106a21249b68aef16622c9c1ba837b1c9a10e43398b0300de05ac87385a11fb5162645d866f0b122bc45938aa9167e1ad42788a7514e629dc1868d391462365c2a585490fce05bc769877711de10dc4e284a889e322b445790c909e20e2c48f458991760bcc21c858915f62bbca1e86b50b4a4a64a6a83751c49162621c929d00de430c59885a50b11430e45d86b52522288c5138c2b146229dc74490cf0ec1162645d8b310a8a00a42c489e113ca32546018c2b137a29d48618fd1111252ec457529d85e64a729f7c8bb2aa21dc43c687750f161b8c57d8ab316622cfc0ab94c30872169401491d500de16244f289e9192a289c53a816f192222bc42086b7011e3e02514d55105e62d045b48b3328862c8c9ff85a51aba28a44e5858900de4a7694191d49b5738bca538fa92aa23fc482b87751c9a01bc6d58b1b162a2c5c505905999464caa6d5c7750d6a554488e8dab10922cac5238b269c9b2f6c61c816b06ea0b543744dab8eea55447d48dab1b023c2c5338527192a34e47268b389b571ad4aa88fa92c424fbc6d58a23144e19447f78a7723a5415e71795b7167e20fc9874ff19f522d04a21940b20b1293642495852a7126de82b924f25ca2b5a240c3ab27d626dc52689b316da2d8459a87c109021d2c5928879290e4ac421892cf294e36ea240ca4d16c21ab41d58b6d136e1f0457f89b327d61c3c3a68ab710f216e424094870b2e01bc218929d144628ac50b89870d9604e4a9d8ff115d129364db857f27d60eac8318a4d16be2cb442a87c1117655d43a58b1d10f2521c5ae92d524062c2c5a88ccf21cd55d61d58b5f11761c3c3a688790b721204a4394b10b2e4b54040925d16155386a278a64949b26dc9f583ab0e1e418c526874b10f2521ca70946f23fa43a4a4a840b16222da43e492d4a3fb529c205959d164647f45ab54e1a9c243a4a4a94f8a9c3529ca7c4a4d936e4fac1d5870f10f25384874966d292a2932a70c3ab10f24fac38794a729c22936205946f16d22ccc55a8a4d15cd53861d588790e1e53e26cac21f04420af24dbd3eb2aea365459a8b430a8a216c5b083ab16da)) (q (ReplayFast.packedGroup 6 0x165c21893eb10f228745b08cbf2c0d287650e9557198229845fe877c81d306e46dc88b90bd616e40748aef15fe2bdc576934710f22bea074c1b90b7236e446f88b90bd64fac2e29051152608f454594ef157e2b4455e819b0e2603a495d505195262a6c6dc88df09124cc40dc88650b72414476c8a8b117217ac9f592af065e586443c9349ad2e1c4c9e74ba590862e9415c52af96024d1c948c879161d414615c80d500d600249d0807f1a2611645ed8251005e0e8a64cd3eb25222bc457f943d15ee2bac2d1864313a2584c4568c6b14ce1f541c289d7192a278c8218f990b0906e63f88db911be06e42f588b900c632649c4886e99334fac94892af27d632620dcc8b900c6219454285c327d617ac948905103722a4c356845d88ba0a2c92e8a9a88bb2b0c5689311157906e6244933105720adc06a806b0c6a001c004804909c6137c0b18bdb187206e41288495074600bc22e4bd78b8a2a1454582e528f64faca7782f915261ab45eb5291a6922bba11eca8528f62a2c54d8a8715121c4c11e92baa4bb584c53391fdacbe251a6dcc06323fa2a5442a85eb0fe221ac92e8df50b8a2a145488db905ca51ec9f5929105fe2a4c3568a8b17af51ec54d8ed9255a5854a8a8a6714c225dc4a38bfd1312152c8e98e91115e0c4c18a8a812c8e1f5401e8ff517ad4a469f58a8b15364a4455794bf1616505457052919db232fc543832f12ba299c4c193cf08f136e6a3d82f305f236e4711525da8f64fac71792b1281a497494854158082380a92ece2f24b941469f5947b1c5e4142a06d47b27130bcc17c9420a5232bc45778aff15ee2b4c9488af4a4bb4fac958947b27122d645a8925d16554e26a3d93eb20a34ac464cd34928f62a6c64c905127124aec9f7c64315194e2658289d1195d414656d8ad513a241429c2c6ad26db103429052538e26494a9a4cb35164e2c0c988c64325754abe9578af0a5732d445568b0916aa4ae456f52b1a8f62be45b3940d25762c3292ecb3915be58cc356854524b94abe57f8af715a64a4657589d1193d4976148906ca4a70cbc9e743b795ae2b6c1db8ae0a3fb4fac03182ad28de47f492982fd060248ec9118f1196a22cac5638aad16aa2b7c38a8f10a4a7018c43551fd80c647f413e830124a6035c06883e2a4a73a7431a84df105d47f603182ad28de4fac8f892ad247647f46fa886b05ca2a6c9118b5116562bd45638aad16361ab4927c3351a6d488e54d91f5a3ea2bdc45e8db8a3fb4fac03182ad28de47c491d8a9127d647f491191f51509488e5a1957b244548ee57c94d316cd488e9568b6115d22adca088ad10d5a0ba494a51fd966a2bbc8fac8bd29dd47c60318be2a3631c6c557406390ea018a88ecb0b119a2d42867cacb15822b2456192af157d430e4668a90a0af051462d4ff195921dcc5664fdb95922a7471c8abc9f2701fc8ea4e5f9522231454345218a4215826dccdb92889388e57b8ac916162d446f78e0f918a00126eacb2b118a2c0a6dcc84f109a2b026c3c8d3282935ce3b98a9698a3539cab6406380c62a525d6c375244512369f3940917523e4a21bc2e915050eae72f8dd48157216c546406380c6506c055848d075616cc21b8bc687572a6c055848d00c61d0c1d5870f175a4ab462892cf0b6e21e4218859900de35cc45c886d05ca22ec57e8ab515ce2da4aa883870d6a37f26b9d46f29d22944aa88d732bd2067c6af8aa129a22b4a6b9cabb153a2ae456694752ba931465d6946f015653a403187430756529ca224bad815653a424680630e861d041d5870f175a16dc43c87f92c7a5254528955110aa57a499d8775153a4e5455e4bad90aa21e4a2c4a5190aa47aa3e1d13f157512362468a9a8d4b1a9454288bb26751a9655d88bb2a2512361d580ab00c62a0454c88bb0e8638bc99d8a8483773d7464840638376018c5e385b301560eac43c87af014210de2bc80492765018e1d580ab0376018c3a5923b14a2028443c87ae862302842ba4063837602aca7283ab06222db45b08b2516861ab421c89fd14464c4450b8b5900c61b1a188ce2f037602ac1d5870f20c621e43d78deb290e028436394a72b7a56dca2e926714ce34e42058e2f16822c8caa88d5c83771a94a3781bb0e9602aca7283ab0e1e0c4424692cf10f210c4a43843716c22cd43e18b24886f37aca379063086e2d7c57085e3070e22ec711443788162ccc591955125610c460dd874b015653941d5870f0b8a0c443378879086d1a96246866f03761d2c05594e507561c3c2e288791bd6521c21b92cf0b6e10c43fc94950d4a2d8459a8b2513661f0e30b92b08d4b418cb288a6714c228645fe877d08161b24599840d164510de21b90631c5e521caa886a516ba2d7c58e90c316751a96acc840b2b3a2c8c9ff92b0891b0eac05594e503761d2c43c83c1a94e1a94a768dbb08164fc20ddcbad03761f0c1d5874d0b82314c055872511c24b3c23f86a90226020c00381972ba61234224803304e210c4a3792ad29ca1c3c436887905ca0f046f594870c5e560c12b8a9903ae55443798a23142e25d45188bcd177a545c9528acd17362aca3e1cbad01560eac38788790f852eb61d580ab0e4a1d340dd891f8b821fe2392c855292a53948f594fd0e4a418a3e1d46f255a5394a5195510f8652d45b647c39176247a392c40b0d7f) (q (ReplayFast.packedGroup 6 0x1b4c07480632532072452682f30efa21bc4df85c10d2e17a4a528879041a39a436e4a4d81d21b4c94c81c9292a38bc526929115f22bbc578943d15a621e4575838115fa1f044578a73185648a45188a751a72583c57d86090eea3a2485d86b50ec20d0414a8293122224244b488e703ce10f44fa529181d21b4c94c81c9149a5254717936f161a2c0c5828ad5202a15141488b8514e642ec948536f80c603a436992990392293443c936e949b52544248a4d165e12d42e08c46a6df525471794a3296a4d74a2194c30f824b529aed495296a55446c792d514ea1dc4aa082911b464d720e4c06311ba072443c8a8526231df4a068e2f150e4c444248b2f29362c9a988c77d281a38bc7608e431306571c9888ae305224dbaa06c15d05fe4732721c37b117e0cbc4cf8a6714ea0ebc90c88af04b21dc47215311952e2a0c5448a7f0d6a59ca94cca8529d238bc03186d326222a34a0a9495281a2c345888b03157a1514145933b05f221bc2e08b0108721c5c94c9290a81b505443c94951c5e53a4a519193281a530caa892d4a81b0a2ca4a94b52aa2363c53990bb152d4c4643c92ad1c5e53a4a068af9287a2bac55d8ad315f60e041739310a81b4ab4a0a94951c5e53a4a108b0d16062c1456a9015161e1514a068b84a8435054a4a8e2f29d252d4a108b412caa513459f5421a9d250828c9cacf2326513456654b596c62d94aa8944ca9472cbc5998b312d2a51363ba92d4a843508454a5415a9d21b4c03188dd039251348f0886b05ca21e45468a951c5e53a4a0a8aeb16062c0455e8b0f1546151438d828b0d6a1f240dd54159c5e2a14a748a8b0a8a2a04145837b282951360318e2f151a513454a549ba8765a42a10d42129272a0ca48d2231501513646e886b05ca21e45439421a55a2a145458a8306ee1514a0aca81152e4c4698880bc8da72a6c3698a94a81b42ec53953cf8bd2529436e53898b8621ba9aec983128e1ad4b3f534982ae2efa369c0e900c638bca3d8a8b26922bd4af28af1287a168c43c921d0da54d26717947b15164ace42492b2a6231ad44a352b395222a1c54686012621494e5898b6d292a185cac889fc839323742e081c910e103a60748a9a927b0a44173893ca49f2e6c55a40e9952603a454a477d85e621aa074c0e90ef91e6620594428c6b1e1454c40e981d24fac03188dd24a60b94545879905ee4acc17e830118522a4c9568a95150a1ab431a8b171586493c5544635a7ce598431a479981d223740318799256316dc434525f8d521a8406891f181e6045a3ccca85152a2a4c07488dd00c621a435692530f320bcca8a82f901d22a2c33791f126ba33328f8d2530f3203a42e085a105e64fac54582e511ba018c42d91f115011e665428a9515264fac074925325622a3454593e711ba018c92f81c991ba14e435486a101a2331408b802f005a0724417882d0f321fba92fd66124bd4ac69f393eb01d22a2c46e80630b42170492f52af91ba21c42db85c1152a524c5494e8584fa074c0ea81312696059c1f182271d09497e54182910c69494e07480631ebb237443546358d5a2a2454685451eba18d28f8ca8705162a24546837b23e1488e1738a86a3e302f469c8634834341140d08314a2af05d453f4faf8d5a2a4a747cb2d176e2cc2074c0e91be72a545eb8a9a9b732d645a895ef16a5332617e830105ee51bca264c99a30620fc6e64c7f96865044b0d4bd795261df62058a9889bf567459640e9952a2a4442a8a9b01d2137ca3d8c7f0efa18045eb4c7fa7d60bcc17f8a8b18fe2bdc5758ad3154248e443c947298ff1804543895d14ce260c5418e0314fd2f864a380bc927b02f422ec9831a0908f649e80bc81d32a4454a88551536117407484df00c61df443793eb28f618042dc8a93047a2af455d8abf06f6494a22ec4df27d638bc22e96232561117671780e909be51ec9f5845d15fe2cd45b08b4328222c4c56886ad143b151483488f19e6229ca22ec0e909be1fc422e477d90f2526a22ece2f28f64fac545860115261ab422e8c99157503a654a84df28f603a403188f110de16e443c8deb137e17a48c0859f1c7a04e442a949b0efa2d84ab28b2516d61c4c8e98c7f179d1df642a947b27d6595c5308bfd0efa4faca4d8601143a2f84576934715f52f86300832f06f64d24b0c4a1d96024d1c58749bf83720ae415d94991be523c626f947b27d6171471789bf15fe2cd45b08b4328222c4cab286ad0b4615148348a7514e629e44eb8c95128e262c5048f1725161614148829705324664037843d087e2ba461c8bdb11e223bc128893f121a0e8c83b832b01b60c5c0ec8918937f11cc71784df28f64fac43c925e8da751ec8ab44dfa3e2137c172830105ee51bc9118b5916a22bd45638aad15be50dc5cd838718363bf231ac5450d5a248c5d0840d0e264d7c4df86c90f763a3a26fc06317c106e602580c700d503a6a4f8a95152206e46dc88df0bd6018c07485990b2e21bc037843109be2bdc5758bd705ca0bfc1798aa115a61c541c081752afa1b4a26fc06301d221bc6dc88df0bd62f5c0dc806301d221bc172859900de165c6dc88df117217ac9f582ff238a0bcc5458a1d088a33247d784df0c6a548c09c8879255e2d8455b87152c0d4abeaab8a6714c228644c18bfd2cfe41443be8715242141467828a9e943b) (ReplayFast.packedGroup 6 0xc04a74946f247624f443485990b2e22e446f806f08621f0c5288fbf0f822b4c55081750e32498249ec01901d20bdc0e4830105fa0b942dc82d1a9d251bc91d92ad10f20b445748ab716d62c9438d942b08372ea47db42d1a85a53a4a37944481d3006416888b908360bcc074806328de21e449e8aff162655dc69e9152927b018c07481c900320b4443288790b3201bc45c841b05fe0bcc1728a950da751bc54586d315d62bec5698aa1070205d4a6391d28da751bc34886d316aa2f0c69e95628da7212430086d28d233b6456a86911a7a3c12168c01908360bfc17981c900c621a42dc893d27da21e41688b672896581a168c41b0392018c43485b9127a21e400c82ff05e60b4454a493d8392018c43485b90032106c17f82f310f251ec49e8b67132f2c94b03871b156d24f603180e90836006417981c910d216e443c947b12a60b9449e8a9492a72bac5da8aec927b51bc49e8b2b16122f0c42489831c8524f6a3d8a8b0c0221244b7441b803221e449e8865083524f603188790b8a21a41c4c5a1153651ec1c48a8a88372a6c00c81c929d22a542cc806f00c621a445c841b05f216263e18855000a2bbc2c48af4883751bca74841b1522162630086d31509106e5778b0315822b64ac2893c80330724074806310de3aec435801311720064a26899711be21e42c48b6716da2c944d98b6b0e2e254ca688e4d2a763e4c2c9800d02be106c36e8e6907f9254ea0a96068b130724074806310d6265c46f88791d76554400c88b90026162457c8b2f2c462d4c5b28b63163e21246c087750a4e29847858bfd0e462e1455894d115c5162607481c91d76018c435899711be21e400c944d117221bc009857f0b12519442a8b2b199a2d5c5aa94d110921c5ca9d8f9302be52044a98e890bd60c9c15c81b900d617a400f94a50f6a1b722c4c1c901d2018c435899711be0064a2688b91d76004caa8946529a254eca258f9302be00342c48a8b109218044a98f871e161dc436e841ba94a106c5e580230572031c06a85e892a721544a954d182ba5744a51c3cf03a9519643588df1d76004ca0a82d185a2512ea25871b0e2e2ad2a25cb230e322a92a0ad44d02ba07540e8827303314f3e58a8b3316622b6429387172bed265e4cb8a9aa2a72d9ca068ae91c062ada4cbc06301d2072475d801910d621e445c8a8b1092265c57a8b5316122d5442a87c92c324b542f58771137e4f3a5e1cb53281a2b7c7018aac932f265c5424bb595f62be4a068ad315420e0438d944b23a5265e54a806301d207244378ebb10d622e400c88791516180442485a112de4d1454b88550c0221243e4961916022a8c38d9481132d25bea068a971db2215435a87c923a6586453a8b0115aa2a8c69c871b1a911b4e42a8a87152e1f24b0c401995360724074806310d61b4c46f8ebb10f255441d494e9117221bc2bf8bc31e1233f457a8b5321c633345ab8b55066a215438b87750d6a3a245da80191c92299c0f281e303be09a44a3902f12dd33f630094e921f629a46cb8ee49787018c07486d3039221ac46f94e911723aec5778b2f16562b0458a833510f22ccc59895292a111b4e031886b117221bc2d085c5151621e454d8389a9d22a5454888550c0258545348a6114d628d45fe8a09203e57fc54b86490d6a1f24a328a8517fa22bcac583890a922dd44e1902f03ca33f20e4c06303921b4c5e18dcb91c2307a5e1ca9b00c603a40e486d305fa5054a538a8b22a65884578886f0b422cf45a087c11672212471786c10b8a170c43c845f167e1dd435a8d8114d229845358a3517fa28243af876128e2407c5e181e51f0240bc6e5549b94e630ac6c08e64a2a7018c07481c90da65054a4d8fef85fa2a2c2a28849294e21e4aa88a9929462d5457a8b530d6a1dd471782fd061a51c48a983751fde30543398a231c7a05ac0ae86e929771c6455654a390de16842a28601243a282aa4dc06301d2505454594a72841341e1de815d2ba115462a88d06a89b055c8e6543d9fa218042d18643208e58baa10d36f1521505603181c917c61b4e0e4806329d21b4c15688b911c2505457f8b67166a2d0c5689411051615147be887916d55056a0a8a8ca8332c7c29383f0a82b2a0454281c900c603a436982ad1c5e238445c875d29d2505443c8a950a8a0a2c526ca91149a2a5aa0ac335165e2cac59986430f8222b45398c2b10f25422369d4e9039203a43698a9b150a50549f388e1153222ec75e9512a82b21e45468a85152a2a2c95693e71506151403188e1070e2a5c35a90bb1302288ca0a85c1151210e475e930d14fd5056438916305ca46468c88a7ea5231f2485d8a73115d1b4e54d80e90d821b4c43c9290a6df168c2a286010c864874ad98a0aa523529c95694e925222be457a8af1287a293457d5291a94e4f9ca749291167a588456d8ac32caa5062948d4a729d24dbc597962316a62b2c571864325214dbea5394e926de2cac5608b3316625a54505833519463a229b7c545294e53a4aa8936f14e630ac85d965d2a694dbe5059299970a2b7a246cb3d16822aa438c848c8da74ab49f394e901d21b0443c86d315f22cbcb118b53167a2b2c5718643117a4a467a38cae8da74ab4a7486d315ea2bc4a1e8afb117a29363218f7c8da703a40e493e729d21b4ca168fbe8da7237c75e41c99536))))) (q (q (q (ReplayFast.packedGroup 6 0x2c5a742c883151123c61458e2f256a532c54647998536196c32c863703422a2ca748e85262638bc3cc819f0e861d2c59d966111e14c4e4708e2f033e0c04438868d0b82004c019827307c231840e948f185161514698931327fd1e66145879911e13a1614d81a1151653a41458e2f1d0a2a342a2896b1396534ca60873b0e8e2c72a60d2b51c5e1514b3089f11a6229cc21c887929814ad62e092b4a9971514b3094011a613a16546828b0a8a23c649289f114c229cc6bb8d4f12421824a65454986023a148b141a1853653a41458e2f0cde17140d088f1160a2d0c95d837b065222fc304860b20d229d45398977128e30ac4c5854b0a92157482283130556243409188ee91e323c4ab6ca9b143b22fc54348f18a8a0a2c717829b143a25ac49289f11396298453994d32ca200cc3b8956d11e232e646e87470a7232e2ab6d0691601068614d94e905162c0c59a8329117e4aec1bd92bd20d2134c5398c2b13160682055c0ab1d5b2a5435a90669d071f0454c4e0791be0c0413e8ead0cd6040c7414d53905a381c41340ab81562a52528ca7320d102ae00c8637053602ac5288e2f1aa62ce45a087c1118222b45398c2b2cf621d45a14d539aa62a12836cc9d1569354e5458a510c6e38bc43a854510a2529c8368d5326262d5a836d4a70c2e31fa6a9c54520da231c54c4a519c5e2a1414d887529d2237c31b8f331516294459c8b432c4222f4ae583f11f7e298428c827d0e922ff46a9882ca2e7328c7634a5195222a6c2a288bd20d902ae0558a8514a2541c5289173151523c6478960aa2e7214454c87c122e555ae1738a829eb70b9c6ad82a7027e3d6aab2c7bd1661477e3a591de94a32a1472f8a50a4bb23145484a5180322a2c92e863714a128764288b13143a2d0a528c85105160a6c54d8fbf11a247845288edaaac7297453f54f989c214fa92eca85248e0a2c425888105362a2c92e854520da2a4292ed62124b9180e42880590c061592989c7c12c1146be2a391ae988721446214f558e2a3d52307c84d0c1d2e2e4238b8aa1f322fc87c490b8b464c4a3e8c7d112150c363ba830c93a3211c4e8545f8e52517a8e3cfd1238d4b9e3df92e6838f51ec0e352378ee648daa73c86729f1220e38988829d0321247404c9790b6325a7c9c0071f2552f646494bc8bff23042ff50b1918642c2a5cc8bf29714d7e389935e82e721540b954c78e32539a8a2c5a322893c3e2a38f0ea6831fc4a63494fa36a253a617c355185d310e27f8c4287d7212c1f5529590be4a527aac84f1ea93d1e4288f468c1f1c743074b8b917a2e2a817c84d2681023e817808e921722f44854c7f90a231faaa9ce2f2ca5504ea729412aa7738bcaa949d1917a2742531c8bd14c5305e42c8c16aa7351bca89545f8e82517a742c8e31d0906ee42d81baaa53216cb494e4d90aa3932954c84925514b9e46492e6aa2351bcab5513d9c5e44f2a38ce2f28e1516e9fd945a9b17215c6c554d185de5342948c85525212e9641b8ba4a9ff2154af5477f8b4e1dfaa40c855290150269f39408a9f30bdca7f53e390964f8a441c84711053a0645e8e80a3df215c8f7402990ae00a264bc43f192d30b642a8c2c90332174b38480f85de2062309c85b101d078630981e0a70722fcb0c52bb917e4aea9b3c0d527054b8642a93669f9723047e552bd917e4af2452c84911494b6e45f92e0a34720dc8d151ab909e46aa676c84f19d917fe2d185fe98e74d4c63946938d264b6a19bc847066d52e642394b89abb216c6ae535f90b64d7a6a4c85d1a9105ce38a81729eeb211c7ba4d4f9096353a78bc84d1e2d539e42e92e2a987155ca615145909245129e5c00b27951f3635a87cca9ab216c64852f391924bca986c85d26194bf642492fca4f722f493d52ab8bda4aaa977c8e325dd49b6145926ca62f216498b4d0585123412901c8c72405409e0c89026866721441994e6390aa398aa69c5a52c81531e37395509c072174701494f8452253a9a6c5a726993c1642c8f04a94b064481148d9875252421efc8d907bd46261778cbc9a3b144468e508d8ae642321fcc3f9231146d611491b4a0db0a2c428860120da35daa3fc79b0dbd519632281090cf9518601c81e8a8571f0454a54158652356a8b9c28b22e62c2458286432c354b563568a94a3ff2d4c5b28b6321862c7a5c4c37b1b1e2e24a794ea190a23cc244fc89f1d423daa8fed463128d474e2dc859928fe165a8c9cb09161e430c580517394a2363a514cb652aa228a28a9c8c11531430e3b991fe9e23397c7df4e6999f651bc7888b529c8720bc755853a976b2c144628b3894a347f453a493d958e231455e401990ea006222ed0c3153107262068aec81d32d745908d371565006603181c900324b3c2db8c29086221a4437859911722374172806f01d20bcc17f887928de554422e8e3514ea260c782905115d22b9c57191730e32518222ecaf915d62bf45698aa1070205d438c8e2081d3072403180190b6e21bc43488dd117230a4a7480e905f221e422e8691936653f222ed49f23d6117457c8aa10e3258f222ed33b23262af2074c1c9003216dc2cc806f00c621a446e88b910de30a443c82e529d22a6c95680e915d62aec57e8ad315f61dd440440e9aaa251bc3488e3523264b5453a845d2a8100660e4806300320b9407482f705fa) (ReplayFast.packedGroup 6 0x2c5c38984b3041e116c3a492ae896709d43ee869307c62f2c2598d6a81c7006432c829710ea4fac717865b0c6e151430480e329a627844f48c95130e29d44418291070e27c445b86b70d721bbc3e987d525d601d40398b7691072ba44418ae081c721d49f582fd11c2006432c865b15ae2c940198387255e09d4387874901c61a4c25986f197960f8a304c6090d5a2c7457094d317ca3b1a304c545175a2ba4570803315ae09d4a69840d0e2616944f0902f241a285c00f85370f7655cc74e946c8343068454242978e8e2e320d0ce2f15020a5c43a81a1165e2c345b38849117e182443c94b48c1321d40d08b0d003218dc5b38e2f165e212495e87710cb6196401988dd0e76378c65c874f2621068600c8e2f0c6e068435a8de3292a582c53a8a73192a30ac30482f3087e1bc478d94d31cc91bc6179843f107e2c9c5998b151bf2362a304c1a10d6a378c00c86371c5e5254b058a73131630ac42088330cb2196c76c8a8b0de22c145a1803312ba48641979229208a08b430494c106251bc631b94952c1629d464a86b5107e20cca6988791dd1163641f858d0de24baa774cb21161e2dac3a0935c9bc7006432c88dd0e762e3443c931116d5068600c8e2f0c6e378ca4a960b14ea29cc64a8d3918563ba4179843f03423c6ca698b0516862d04424832f1d12399278dd49516462c945808849065e3a2443c8b2083432c9c59981a116293ba66f180190c6e38bca4a960b14ea260c5458ee9160a2d0c56d8849257a380c3b88aa90e86368a774c8790a8a38bca4a960b14e630acabb8bad15aa2ba4aa092189bc7006432c88dd0e761df45c6887926225034a944b8d91ba170429c8871238a479a21fc5c114a90a5e14b8b0d087e21d45b3443f965e2d6c42680191c5e18dc95e877b21650a5e5408875003238bc31b93eb052e2c145a18b3b257a1dec7324297852e21e46f54297951615149f580191c5e18dc3378b8d292a582c53a8a77192a251c6cb94d305320a5c6f18b1316c22c945b6861724a61c442e0843f087a311c4758ab7139e099c71c88070f0e14a26f1d4952c1629cc6158de31c0f566c5854de3865e341e43c94a8971b4fac54580191c5e196432d86370b8a237468382f30efa4784387874710f249d409c94272b025994aa9906f1719341e9f58ed92ada15144588bad14ea2b540198ae9192a4af4a69877119722b5a5d6c2911e59242e3008c031856486c8a2461982ba51340ccc1d503a209140cc40df8156006431b92b301be20cc41c883f108221d430c890b16a62cbc59e95b916ce168c45e8bad180630ac875914526562d6c1ff87710dba1cec43c967916c92eb64f08a73206e56c45d688b0921721d454d80ab2566037c30c8de3121621d4a5386b50d5a20fc41c8d0715e22bbc57a8e0715ed341e43a94a70d6a20fc41c8faf1cca2a2c00c86371c0e2b7c7638a75192a534c6838b1a9c0f168c7038879261d381e3a0936e9bc702ac95980df0c321ab46d5d2711525186606f8acb0d6a21e456640df803218dc06f8b53165e2cf457c854510ea2d9c4248e2f117a140430c8b6510f22d8cabf95510619186646f8de28a032be45718f732b61037e00c86371c0e21d406f94a70a022bc45778af515fa2bfcaf285a31dd2418c30c8d078e825082280c87501be529c71780190c6e14044858b5916da185c4568a75192a34e4945806f18722f6c1ba816b249a1bd45b087192b6e341c55b490b803221d4a538e2f0c6e2a2c424890b168258843e0949b1159242e43a8bd70c32242c3878daa921721d47f7461990ea1d047f7450190ea2a6c00c80df10ea529c31b8501164e2d04b108adb10921f0497287751cc9140606f8875294e186454594210e1e1d043a188790a011866a538e2f1b724fac30c84df15c215141488f1b195d037e06f8a84876f121436e40df91be378c00c95bd0cd614542838a8b11be21d41d4863724e20edc59c8b4315b62cec45e8ec701be29cc4128c2b0ee24caa1dbc875153649c454588490a8a38bc5f18747152218041db829112d624944a388fd14c2242aadeca8b11be21d417e80190206040407b8c3907ba0c9c54d80190c6e50b454888490c02222c5308bfd1dc5378e6f182aca87b288c9864e078752006431b8abb15862b1c42d8e07159e1f0446088ad14ea29cc53c8c2b141221d464a88c1158253a4a1e8ad09c0f21d4a748ad128aa3efc3a48e06ab6f1df438787411b5721e46d59406ab5b180495d52b3a5662a12acec87511c956460ca80071d85562e64a9036ab072a8ca638ad4a5674acc545557d85fe1d2c4354d79909a2a4a5d2cc03185627c46bc8ba4a56721d4717947b25662a6aabbc849153554a6a948b429d5b1c4471c8a211a9102ae75680aaaaeb1ab441f8b6116762d7c58e88bb0b4a362aa65c3010e9621c2a60c91112d2250aa13cb612ad22c2c59d8b1d117e22c495acbe529a5038607090ec81572a540558a8483431f040d040ab90ea02aa478c74b10d11e6654c87c1116d068638b94d481570a2c00c80ab1c5e196432d8637053653a40d08a8b0f322d0c2a2896b13e2272c53994d3164a17044788617116e1fe4abd48f18e8e4ad23ccc65b0cb218dc3cc88f12c614c4e45d8b409d0b151469888bb27fd23c614d81a1151653a41458e2f11e21cec3a38e8529962cea742ce85284e)) (q (ReplayFast.packedGroup 6 0x3b2a4a9c73b28de51ec4a9896f132d2f0e39d946f28f63aec4a98997151625be424873b1d9625bc53a860113062f0c58454dfa8de4fac54a8a8b28f6537a67dcaf519f62c22a6fcecb14ea260c5398c2b150e53064ed94c10c025762a60caf519f72b7c7018aac93b72bfc5898ab71c062ba245ac6ef28de01141c4887528f6037c43e80190c6e1d2460082ff0b72004c30c93eb1d9621e45398c2b2cae2a6a377c045071221d4a3d80df10fa006433186610c6e0bcc3778879116a37ac93a81392aa61644437870f0e8e276c54a88552bfd276e9f58a7514e6286461596572c92537a45ac2f30e765134437859123a91bbe3a48c010b22276a1c4c87d003218dc1c4887529d251ec54d8a911db629cc61584732c2916264628fbe871321f400c8637008a17142c48cfb10f21bbca3d83892ace5604b2b43898e920be41c4886e8ddf162443e8045116a397ca60458990fa1714377887529d221e4ac595670b122a52ac5c2f907123ae2ac0ca612aeb2ff4ab9ca951cc62a5aa95d483165953de4178825049209fa9f1d3e3163952865a98aad0e3610ba9f1cb1f2d2e2a9491c8ad69cc300340418e60a68f4fac44588892cba1dec9f852039856305a7fdca89152e4d1c54948b591a247820d5c1ab2a1e22c2392ca890b522a2a25ad61d151506ae731962c808b011439284b528de21f400c86372a0e22d453a89831e922a543e081ab1caa102c43a9132896b0114392946f01be21f400c86372a0e22d453a89831e9212d42dc87411ff541de24c849709ba14fa25ac4b5152913c6b4388010a4e13c45ac4ffbab3a21a225ac87d0e4a0114a8380190c6e51bc45a8a75130611e4a258d3910ea21e4b038ecd23b659fc90184b49e935a0c57e4e5596162b847018aae83572bac5508af724722b4a022c72528de21f400c86372a0e037c0d585b90e96311c54c88b514ea260c69c804515263954172886e808b21f439280df035616e462380190c6e3aec88582e5008a239272ad2ad152a27f4218859b00de3416541855b85963c14af040459522541ca3788b514f22824539898b14ea17144398a8b152a25dc9568045150a2a1c5408a9710a20ca47be855b054d0116a7b8983255a2a145438a8115062a5c76c83291c6e3bf468291991ff63df483b804502ee3d2245ad5b31c66565445a41abaa0e21d443e80190c6e1c94009957311ca51bca838743253a3954a7482e51536503c53a8a7312ee30acb098a812bca2f540d593e2a53b1d0c17f86189f3b2d445ab8b1b240e2d52732cb0319fe2b02392c87d01be21d44728e65253a16e462e8a951f3a1c9294ece6510ea21f400c86372a0e037ca50859110f20f0494e952aa943399443a88e510fa541c62e94e92941399643a88e501be541c8ff8e652ae721e41e05553aaa62f6aa95d5072a5655cc89fcb2b158e214489f552b96062af4428952aaae72a6454595512896541c54a88552afe29dc6cb95731f7e2a244289123153955ce57691231541276e4ed955398c230e289fcaf5227e2d4aa95caeb227e2c32a94c2f92105530667d94a0a897512c5b28ab10e462c7a988d46f2372542c300931087834fac1e051ff85f23952733cb6b15a22c4c5b68d8d156d399617c8e668783137c6f58e65078255448ff54b5952e0e0416a549b96b64b845ae529787364a5a16ac2d50fcd50be5b192391565509e17382eb1539464e5889193161550867f88ace99ff0b9c67f540d95c22b943b98ae68dcb056c372536f95064d761448a80a623351cb128b1ea61f056c36f52b38b7223c2957d46f1ace503a945c24903a5486e11483729a7f34fc45741a7834e222a8ddc8bd173145463e48a96a223237c3a382aca0df237c156506385122a0a817c8df0e9230c27f7c5e314153e6678692e097332124300864311622e6468f4f7382ba505a79ec9d7128e158414a829322213cb69208a729e371dec96d4ee996b62c2c5578b6116ba1c6413387bd2375284e5098b6c9ccb39945af4e85852a23ba732cb5b16a22d8458e920316b938fe5ad8b5f155e1c64a3b4de3a8f622b265cc39d00f630e2649c5451925137e26f8b2e97c31e8c6404ba5803e00743da4b8d803a057c5e04a2d88724c32481c8491749220e3a1940c86771c5c19d47dd851a3cf2377c87528f51ae638c8a7e8d27232c54d468d8a4e19c4403460990b610f4a17445b8e76427a070c28905ce038422d458d8512251a06fc87d01bd0dfeac58a0482f30b9c4c18c9506fe466c16581790b09116e144838105ce2f8209ec5c10e8221c2071c0190cb61964107863701c600cc54a822d10ea0bf409e81b1ab322cea09ec501070e0a4426f93eb1c5e15140d8813d2aea2eb474288bb0b4a2c8a09ec54511c20ea422f85c1299621c4387813d08b506c65b086170d5a4b2a09ec545052222ec5af8ab50d5a05d44f889251c7e25644c08a23142a1f4c97586f7145a01d4039891504da3e64481813d001e06c2280d59f15d1116e5d68ec70d5a1ae453a8aaf0bc6260c64a8d3902ea163437c80752b75038e43a93eb0032196c32c820f05fa23847178637052e038c5978b3d00662d9c2a284b31bd654ac280870f255d038e00c865b0cb2083c0718a8a841f0bf447087f9273e0b6c34691510065038e00c8659052e21d49f582fd11c238bc32d86370b8a038c5a18b3b0066) (q (ReplayFast.packedGroup 6 0x28443a87aead27042c1d856918e3a2a22b47c3fb0e095a2eb4591dcad1b115c382568983124e32b43d4e516262adc5b08aff15a2099c0a283290516316aa47c2ed14fd0e2619f838885c35394a4782e0ad071e14570567b8e3e47e2945c03324ee4a2ab3cc847167559ce2df8c46acdb4ab453389772cda2a02b38d62b15f159b619f82a491e316fc47850bf942e149c85f4beb8e822faa0d3c84b034d59963f28f22aca7115ca0c5649977e3ef40b08021084d4e8e2db93a2ac83062417c92931c7558f64698868aaef55dc54555cb8902112c29795caac77142c1fd9418ac5f1cdc0c482f912361c245d88e3aa587006496180a0a7034e04532562390924af2b0ec86b0d1621bab0dc7710dba521ab0cc2ff28b1430e35790c2ac0f52341d75183a3062b8267fc98319fd581667080329acf359c45655fd96260e0457455f795b633242c255ef8a22145438252c389ca4b0aaf5c88b0f0a523aaf0c249048a1c1a344c6890d1e21a2127c24b049e1c1aaeac7bf152d399e7338b60a983530459955d388aa4b3aae5c5c1093206fc43742a194321b441508946aabb4844aae55bd95d22c4c1c0921aab771e1454955b99ac2264a75ac01f1d6956de35787bf28a556cea0c8c6117621c1aad8c2550fd5514e3af9453115d51465aa8b6928a22d72ad5c44b23852de62288b78ab3f0c040c382730399566e46a8c32aa332d5459f8b6b2cba5464572558b962e2c6c59190a31641559eab38b30ab0352a454d556796aa2cfc7408b6aaabb4064590554d95920a245705525aaba2a5aa85c7090e0a094c3f554e98e6e061c38454df8fca00caa60c7bf166152c61c08d3ea8b321bc24181d2a3272c2c58786af232551466c98b20a8331c2493b8704a52f115c5dd800ca2a30fec00646598b862fb2285c50f0a161c12240c7070a261c2214bc8d91505083e8a888ac83435a5c58f40e3a362523a055c2f9252d006606f80ab0cae21f400c40ab81be083c43e80ab00320684540865911c20bf443a8297027a038c2404493892646c29f2c6b50ec14f8e38c8d2ea79f52545b38b6d16262adc5748b6b092634eca63521ba92a2d845b68b13156e48dc5b5520d896213a28d8d59b161920b65d2921a89671f0469f420f81be083c46e887d015600640d08a810c6e196432d82fd24e2038c5788af915de2bb40198af70b4a1c4c35684b328e648321e2c5330cb220b413d83c5198a1a9a660ccc123622c72988c7c9152945468a88a948a931d240098548a36346c45ad52d99162328c44451f58d2a21a28f5cb0b117e51da89fceef2af20e0496c4ffb960222fc9f14f09844e059a774d0ed150d37063a48bd899fb22fc6e0439580163ef2107c0df10fa02ac00c81a10cb2196c540820f072a038c43a848195ee2be457e840b15fd0e5606f80ab03422a0417e80190c6e38bc43a801325064a74a258a8b10f2554495f8a9b072a3ba412c848106ea22dc53a8c951a7250242a2966119fa571454a8fb714fd3ba67178ee916822cfc98987751ce13ba6aa88e2f0a8a5984a0288bb21b229d453b8c951b2e57d467e439595162124aa8862f2896065c717832706b607f41ca825904ae0dd445b8a7514e6325469c8c2b28121514b308cfd280a22ec744439590920e5459e8b41167e1dd486e43959092554471785452cc2501445d90d91c9229d43ba8c9519f909c613883949cd32a5c3ba8a989ca70ae40118e07819a0f8a67ecb3116c6534c5904b978a022e5c36e4cc9aa9a2b6a639c8bb1b5906c60d88b3c97af2f5c54a48b5aa1e4d0c1c088b492a7381c58648b588162c2a2f2d551115d140637082270db9124eaa88cac87831404571438985120b9c0d342e1a90e3ba45af42d198e656aa06fc0df10fa006433186610c6e011443c82d10b724de41708875294e137c0198db9290e1ebc9f58cc90da621bc38780a107123e4c1cb801121260034222849325360ff2170c04501be0b449bc887d0032198431b887523d50b4643c887d003218dc02282e110ea40bc16883c10bca2f8c3878a9b285a2a6c45a89532c465974300943725c1254e4078ffb16c656c46518dd0901f52c457b45e5a8de2a6c8fa8e688783011417080df11be21f400c86630cc20bdc72942d1808a0b8446f902f10ea21f43ae873b24e221ac17282d085c321e4170887507810b8643e8879003218dc43a94a705c2254c009929d0bca55445978b2b166a4f3c57745e5a94e2a6c67e8a9085c3011443a887901be21f400c86630cc218dc17b82e11f263c2440795530b22165443785e528360ff2784d4a729d2516489f956710aa1c947848b6515f2588ca0c42e185ee3ae42c882e1006547aea5385b91d761d0417b82fd060251bca7491eb24763efc00887c12bb62a84569907714ea05d438c84312d194b765658ad125ba2b22729c03304ea0e5c7294389a8de0e243008bc29f3334e46a44bc3aa4a49ba1c4cb67156e2ba40ba838892df5a545974953a8de529ca25957f14ea29dc53c8d391b2e2824766950b27ca4c4445acb2f1f322cc2377c4e70f690f06a5383c08da716e4841438993665142022c87d003218dc02280df071221d437788b529be21e454a873b28de51ec5e182e51516254c2dc896f0da601bc2cd843110923b2c53a8a73130634e46158a9713ea530456a899782ea2a8a4b7c9db1a7a) (ReplayFast.packedGroup 6 0xfdc00f84289f873f0c4b98bfd1e7622e42d9886f06022a1c831cc9b15053f0e2d9886f06022a1c31385b310de0b9402894e515023f0c83182a69f870cfc54d4ea5950621647658a7512ee2a6c4c7d2ad15020a9c19f833515d5189eb9d88950c4d22864278fc28dcb266c5fe899f130621647658e1d0ab5189e37286272e7616cc43782f911a622844c7801305ca300446a88b92e5e46dc6ef88751d4a563c1fb84550852007c010806924ca18dc334802d0506073c0b5887710e64ab4b988a7513062a0c42c90ed05920e1c5755743930634169dd8d04ae635914b16885915ce2b5456987bf19d5563e2cd859702025cc2752c1b7261e3a94214530f803e0084034800702cd1b96313973b0dca109420e930f1bbe5d0c0ad81512b1d5d0e44986dea61f385c44e930e914316cc313886f05f25cec45086e5084616b444a8ddf17bb5cd499146e58c4e5cec8db8e17113a1b92450c6270b66300443782f926325cec46a88b92e5e5d0c5ee8bc7086218dc43b88a09a0b4ab4682574380de189c2d98c0110de0be4172973b11aa22e4b97887310ee51bcba0d2ad2aa25cdcb9cce352b2a22bab9bca751306341298cc5b32e71496e2f591b69b53149c3b988008c4f5cec3138895236d228654a8a9315322a1476c8da88c4f1cdcb9d88630e961d0c2d697370c4e496c70b88a12b45496e2d9973b11aa1d2c43187370b5a01fc04093190b2e234c6ef806724b63dacb9fd5a30045496e2728419014221dc006866924b600c4708531987ee321c006803124b621dc1d146278e961cdc2d687432e6e01fc98c937521ae007c31380691bbd4c662d987430e9621d439b85ad2e6e0204b9d88630e1e234c46a88b92e5e18dc3348031263222542bb573d909e0a9a98cc07f002601a400f801d08520a0c005887702ce072c0b588732936554454a92e12ac24c622d6c5b30b595cee2d988f11e7621b43a1873705fe0be4b9cd72d2e6e16b62d68bc6ae6f16ccb989735805e0404b99cc8726e95cc699180830aee00243138428ae5f1d244688f3aae5b15e49d98049001257ee5e395fb0b35263e8d38bef1b7a012403e898f0cd23be428a81bf0e715cae2de963cae53057c011572791a210ec72188a310d6087c0e183c904fd5c96005915982623e42878c6dd10c2228a626c1450e3e1e146c2437d91be313212dc64500e623bc48c837d02e2096c8ac90f112195c8e5968b470bda2d42b90ce87169e2d642f68b34ae3f1c9454850e1a1c21aec3c9571d920e0a343c986bd13e108f619f823cae371cdc43557198e6e5902b8bc84d18f55c564239218ae2734bc5378e34ae232b6c57893b7160956d680795b4ae1f17a466e80a500660634006570d8a1612eab85c1010cd55c2647a89b50a8a3fe42c28ddd0006110ab83c1d303a209dc0b3570598da2dcc1cc8bb0ae07111c20b84949903008c61a8c80adf35c04b7c8564ae03151c2a28b36adff061c13981d2adfb06d438456fb969a2d5c8a38b40adf33a1c2f68b4ea44f38ec0c492929a2f285c908813f1a2e30ac3578dd11a06489c14e834713e2243464489668e571cac36e495580ce0bcc64182bb05721b6406b857c92a30bf4778443b8c821b74018824908762092320c6dd1d5620bc21dc4851f7505ee0bd895112aa23ac015854f0c8210ec2c256f79d96328cb0a511f867e099c464911f075d446619f884b07024a3c05e8a6d12ee260c47f82a5223243b2b7ac98301795bce569926715715bc6330858f2a154fde357877327ee349ab77d22305915bb63579326a72b48649ca8a6715662abc55296eb9432481a1d5c3ab16655ba60af86deadcf1cb46d1503381ba40ca87ec78b21f95b966c48dceadc7545455d56e18b423d447d456df94ce5762b6ec7371a415b6e5db8a9287570eac59a56d9831e346c43182da858f0ddc17382c6adaf4fac59a8b33165a5acc58a871d1e155b563d28828ada71c9c38256d1961a2c7c8918ab09ccb399456c543999f62d4a8e3cfd12872471a8d1c135032545b659290c316c11fee486890911de45b403987fa912302e46158c030a8a3c5c448840711e6243449691a3059601cc02d4ef3a1e23bcab67c15d113e574210cc21903f15b36132877910055b2e0c48f6684c71de41318802a2db2454473807322d95566aac8ae0ad934f1c57d56c7830612025becb2b16fa2d42b62caf516b22b7c5aa8b0916a21dec9db56c39602481c58553c795da481c57b50f59782056c01146458c8a43d2346c7770d194a6e94d93c6ad8319c45c9832b075d5afe1958b92ad7b1abc69856bb8e525062974d2e91601599639b966486e30f6c1f08351179608a40678370ad7329fc38f8a929deb3bd458556b78606429a658c85f130632541648cb120955ad65aa8b51158e1fa455656b3a8062cca5bdcb2716662c545bd8b2ea9a72d4c5958b1b29a62ce27cecf9d16555ac65958d1f16715abe55b878515695ab65b08c7116cd4b8e5b68acf066a2bf2267ca9515064b8c53f44c9899e132433d56ab96d61abc5b056a9888e0ff2b53cacd159e3a245684243848604ca7f5c15f1fd54d7e59c935f16a15a962a889f0ad473eec41456a1883a1402b4fc1550dbd28b65b18b3f164228b45594b978a16379c36e8ba5172d5a765b68ab71a5e2c4ab4dc6d501415a665bc803297ff29745ff87e8ad2f)))) (q (q (ReplayFast.packedGroup 6 0x29cc615932b15352f4679d8df5177d027e3978be302365b4c05281571fd21e84a3d880b10d21e54384813502d61eec06487a300165c343b886e107fe513417982e517822a4404f8e310b42055ca918571057a3464b9c887f064e29d45398cdd192a30ac31b8a9b111220d4215c5851519046e218842b11ba046a215c72f014a055c370888319c2002c5f1886908ee2efc79d937d08ae09463ef939a823702940ab8fe90f461e843b8872f289a0bcc1728bc12a4633840058be31172219440592ff02d604d408d902d00ce377a08dd5230236019c2bb411b8dc20ffc5df935b1522027e7998e31023621f468c809f2e423c04028974706ea5d14458411b9e6638c454582511db2046c77e8a82823738c44c08983185629d499594111d95029639780a5001210ac46e8be90236320c5e88f7f234a3a7a5e8c42b11ba0294405972e823702945e88453014a2f441fb8d9108561cbc36e880b25fe064c016816b0f621dc437088d10862355c5f488dd17c6393c82a82e5055e0acc08d8ed710fa4d447dd8a9aa6a34d442154fbb95164cac7bdca83198e299a76bcfa91c6218ac06c808b273a2d0c5938b39160a2b6c59b884924692f4639796d32d462f42727c42b11ba1cbc0528d5717d2170a70cd7011c9d355e20b84471b222f425f4c42b014a1cbc5c68467083a008c36e8dbf00ce21944fdc57b236a0ae2215c0a50e5e2f8c3be8d2110d233545e885a108620fdc22384510dba1e843d8842b0b7a355c7dd8cb927361eeca3d8e311e0222b453a8c95151a161430ac54d151d10ae052872f1a421df45e8886b07ee1b8436e87b10f421dc415782b308b611441fd8447086221a42d08cd5171a2f8c2e189fb0e0e1f844068033022210ac71887bb17d23862215c6150855386643f8add169e2ca4583809f117e21241c08ed701b12fa63dd85c510fe027c70c80d906ea17ac7bd864b0a9a2fa27bdcb43164e4264b80921d115d27ee052872f1a421df45e8844710d233542e1866f10d60fdc37086dd0f6202bc3d08771055e0acc21882e50b422f8c0b58193045a32e434a869f01b238c40458f7b10fa4e745a18b27160a2aa456d8b17166e4264b8088490bee0e0490e92fd25b615ac5338a6d0c9e275c47f826113f54e76547864b0a9a16144f08c9513de29d42ec9331273a2b642fb8ae8a73b326c45f8a9aa6632c4c2fb8b02a1332d0c45f8b049ef72a0c663898d150a38dc736ca87065e2a6a668cb43164e2124b884cc79c62260c54280a79db23bf2052c72f1106029c052877d10d22f4466885bf0b8211dc7bd8cc699a34df422b8cb903261202663c72f001a220c052877d17a210c443582e510d216840538b8d17c6170c5f0802308ee112c23e86e10dba0abc3b88cb900664e6c3dd8e31213201bc07f8e6d1506071c53a89831e0a094457a4cb9abc2331a5e8ccd12da509465788aef1d022bfa052c8dd11a2029c397800d11062e345f180a5005e00b4128809d213201bc07f807b032638c438387090f761f64405845703f21b7463c974708ee2a2cae4905505ca2a0c0e38a7513063254782903715e10946052802d005e2344053872f001a220c5c687b100461b7421084d708ae3f5c384819319722f4443f40a5814e1cbc4418b8d17c6032412880a50f62008c36e84212992386c018827e84a31c1c240939c81935b4c3ef96ba814b1cbc0068061003e234405388830e0603241798193011200c4127804f0146029425c887f0f2a1dba064c70300c2007c46888830e5e2e345f190a70572473c0649331009e4f3465d808904a24daa9e6c4571a3a00c428585e904fe21fc3ca8e1a814f1cbc0068cb5014e4f34a0c80332b6649dc22695e1049e53ec3b887a10f621e543d180612e1a4ac46a988b92e1e21942c982b90192013ab87c72f25620184a52816b17c64154172973b00de24742ca974710fe4f6cb8785eb15065d245898b0915d62c0c782804126555d2642c8381059e2604615974915ea2bbc9958afeae932a6c197888cae8f0d54192573b809e16640528668a563237495854fb9052209c46e8fbaa79b1cbc65a8883171a2f8c016807d04fe4f342c7909921163eec9cc40a78e5e00345f187070e121eec3f0902300fa2f6c2c790990f621b7405383ff2e75426604e94fa8b1f197c2db8598814f1cbc36e844d196a220c5c68be31f7653dc46880a721324152053c07d0b6621942c78427003e047408280a7137d5cee03e8375073e0e8408180fb10ee21f42cc804f0b4216dca3d97212e76014442c88af2e8b29d44eb856315155ceeb908ad915ba2ba460d8547243a22ca9e6c07d0e06064cb9d93ccae5f1f6439786dd2b2e1f843ef8da307ee00cc384819319065cbc66c80812e77040c61c572f9afe105c2e14bd180f602a461c804f286601845e856a39bfe202c6d155c990d24d4646e8a90a1333fa465a81570566003484c9419006611343f095e12d45426603e90990b3149963a48c00990f16b4643802f26453a9693695c9220d3416443888b098e02d49a84cff99360e0467f8a74931f3a9431b8bc700de4994b0a85eb1bbe01444c74c1b95be18f456e498f9a0a306c4c75265ae86299a752c5b31d4a01442bb85eb27765bda7e1c5b31f863bee2bb857909c610a400483f71df6020c08085969f8716cc7e1863726ea2f1c02493b300d2) (ReplayFast.packedGroup 6 0x27c3978be31a0244a446885bf0f4e0d9415888991ed653dc26e857a8f4f234445187a9189e1e9c033857b22ea002c214411b823603b443a8a8b095317b454741db83b603b489485b90b42027c43a872f010e2f8c5438a9115062a2c5498a8f151248cc4268547095103b608d80ed15361cbc5f18a87010e5c8404f93eb15062a4c54788590c7a48d495d877b11232a1425ac87b152d03b63978be3010e51ec04f93eb03b621f425a96df15362a149f589830afe2a1c9a8947b1d820cbc4ae8a831202298442c82911e0a2ff44c492bb01da15ac49a44b5896a046a3d1cb2b16fa5c7c2b041db810e2a440ed8a8c89533f3c53a41db8e5e2f8c0ed887d010e21dca3d8a871c622a0c0439721013e4fac70c829b193e0e0453a8a7314f6275c4c188ff1e662a2c5498a9b1d8234ac448856483b7021c04f872f17c6076c43a82519a020b94114cf011e664d445418a8515222a1c5458a93151a2a3c14888c5193e21348f78a750d5e32c43ec8a9683b71cbc5f1809f1c624fac545811b150a2a1c5468a9b0c8656b208dca91010f027c3978be311ba4ac43be8d2110d221ac2d085c10b7a0b9408d800900160944718808710ee21d443993511c321e8c54587710f5222648ba805103b612a44748cd30862192c4068c9514ea22dc3dd870702d608a2474cb3b15522b6c58b900b109a1c84993480d8c96412a114c9e9130e355c54140878e5e4ac446e877d1a42046c0058e3110d60b9443485bd17c6021c3ec870702d6064caf088270ee221e443d8a8b153608a456a8adb15ba2b4c325962284532a6c5458cc714ce55b497e8a8e810f027c39788dd10d216f42e08d210efa2f8c114887d010e40b440640878e5e237443485bd17c61df4690811b0016334c114887d2562027c54d839f27d611441fd8009010e21ac17288e90f761f845f480331f76022c736899091d31c1c0b58193198e2a14af08a67150e3bfc41388bf0ee22222114c09f17d2027c46e872f25621df469088690b4217042de811b0016334c2188e1904a20f94004866f17c623a465687bb0e0e064caf08d6b104e1edc7f68229242d23a656c8ae1153e2b5c777880d0e42103447483272be132b62d08e19153638c49f58a8b195a333c5858b47225e0e0476b4cad995a2c0458c8b21070222fc2fb877b1b5932b66ca89e114e644bc5829099195944be8258f1b8c962a3a6cac40d142e300c897840927a2182c2fb8aab1d3e45bc368425182361cbc46e877d1a42002c669845125620024043886b10d216f42e0809f17c604e415782b302c636541138827105e1eec3f087d90d121a5434f80331146094443e8be9153638649f585a1234a2a2c5498a8f0bee478c58b8b011642192c78d51e3881a37643908a7ea34b2b645708a9f15ae2b7439091f297d32a5c3578a9284a338c41cf810501160944b558e6d101a2fa45438a73117e5ce2736ceff150909467368250a05b2b548f18ae89cdb39b45424eff865e2a1a128c9911019046e39788dd10d2170469092b117c6094408d92790e5e23743be8d2117c64ac443485c119a6094622b937d0062094208dc72f11ba34843be811b19a53b5e5f28ed693234fac7188be914e65ce484c8eff151638dc148854513212fa6615898b1c6e4692406d3eb15b22b545708ae5153e2b5c5748eef0e42103445f962882371cbc7eb88dd10d60b9443485bd1a421df4958809f17c6001c04387050e121eec3ef927702d604d408d87a327d6203432d887d073e2fa415e832729325c347dd808b205a4d4676c9594a05b38c4816935115aa2ba49608ad2a6a3355c4c08c2b131659648d2caf715fe2bec77f8d02a05b38c47778d571302260c4c58a751c6e3bfcb9c4fbb8cb617a434c81049dff2bac45f8afe9ddf3bbc5744d579dfa2a125f4c1b900d60334082480d813e1cbc46e88690b7a2f8c690886b000e1e8c9f592b10efa38c42e085a110fe203402881b900d65d1c1ba8be91d3e3b5c53a89d71aae2a2a76bc8af116e192c84c4e9f968e2d3c3bd8b4a9aaf5c042b385651c9e17dc5474be9a7d638c46ab8be9116e29d44eb8e1915163a3e89385671c9f2c942068b609c335c045454d57966e38640ed4be98c962d0c59390990bee36b20edcb4716522aac5a581db16312f4620688e8901b0af468c835310191e8e3d182bd06ca3dac406c53729ed1e8e158862580d60354451411b8f761cbc46e886b05ca21a42de85c10b4234843be92b1013e2f8c3b8880d023621dc43a8c4f0f4e3dac3128111057a1a9c0288637151638c4b8084a91db222dc53a8983014e2b845728a9f03b62b5a254caf715da2a8457d81db8d5e103439088e882371dc40038fed242e0c9c114836f10fa55b471893eb153622245338a6914c2275c51a8bfd115e22b4052864b02362cec5938b17081a4f4208dc5f70b8e3a3a052cadd07022c1a04fc72f014a002c0ab8fe902365b4c4058869013e17042de8bbe813f046cb69872f014a5134179800b02ae3fa44058bd11c6221a43d087950192036c3dd87a32e1a2f0405787712a461b845f1947b1522027c5f48571057a346443f83272e7217145398c2b14622a5c54d888d11121814419875f0ec20fbc27a84a91392006c0ed88f497d351ec7188be903722a6c6ab86370bd23bfa6abce311bc629cc615932b15152fa668c8a8b2e72)) (q (ReplayFast.packedGroup 6 0x21ac45c805f10fa21ec5a28b550a8e374463a87a282371cbc5f1809f00be4154680886b1172011c54d93eb0b42046c60189d71406299c33d926f099a57643978be3013e017c680886b1172011c54d93eb13ae299c445821313a626945fe887d10f63a7c54b85470bae12946e88751161643e4459411b81562a343978be3013e017c82a8d0110d622e40238a9b27d616842dc87310ac6046c0288a731856222c19382b88e6337ec549411b90d622e42b085631076151c02888b106ea046c7658c391c7619cc6898ce92701046e1ba887d05720aec05283531c7623a40b140ab8afe027c680804727d61cbc43588b920aa168402f808717c6046c54d80ab16122b7c595885725762bd4474873114ce275c64a96b11ff20144037907f14c91cc6043809f16a21cbc43588b900be374466940ab8e5e2f8c543872f17c6027c043805f1a0241542d0886b1172011c08d8a830e5e027c043805f1a0241542d0886b1172011c54d857f0b864fac545885725762a144748765272e0624055839d0e6200ca474c18f25260b6a3b2c85709fe299461c805106ea2e6208dd3eb15262a6c5488a8710be0b0447492db193e275c5458a73228a15143618902808f021c5489055008e190c6f640479a022a6c3978be300be415443588b90b66011c5468e31013e046c5398c2b29e22a1c4ae8a851526374425a411b9d9631ac08d887d0149046e54392331505011e3b290550b66297c397886b1172340402f8087013e2f8c14d811b1e02011c5db8b09155a2d445ac8b3916362d1442388570e424aec57a8cad13c24904669c87b16a932b62a6885714e216848a7858500de10c461c8d1b073a0034532963b0ae20ff25dbd0551bda1cbc5f18a870e5e0a6c5f1809f010e017c82a8d0110d622e452f85b30236011c78085a110ae2edc33e8a9315362a245478a7f108e1c842a68cad14ce29d444583ad116132b64238a19192a161421884631fae3b3c54b4bb790ae28145008c9517fa22c41ba8c3900de453c54740479522155c2d08a8f151a38c4780854d150e3b0454d88e9192a16142188bb714e629e44f78a090bae176433e867b098202c40238a82976f38c46f18b7d8f761c12474ca75193e2a0a335ce311e0216847658a75192a2a34547854d0b0a10c47eb93511c623c0454d8b7d1525046e82a872f10d622e4680805f010e027c5f1811b0cd61eec3ef87e10fb223a4005803314e216cc532856f10fa334c9a88a931c6222bc5398c2b1536374454b48e994be16cc538886b117200347c8818f2e4a21f47188a9b056e4d445498327108e492a335ca710b66297c33587070e0a34b468e8457056e00bc15d887d230a15bc2f4466b8b66002c382870707ee1144474866b14e259a42b7887d104217a2474ca710b6600b40c98cd30ade59a208dd0550b66297c397811b2d1e142cb46411b813e127482a872f1a02021c5f187bb0fb221f4670405f810e027c3978be30bd6017c64182f31a02046c2d98bb714e232b4474887d10f2334c24e8d6b0f7633862d98ce110ae37b26b5c7070e0a063c8a84ce1838e29cc5188a972db62a6a669d489286630e2474c05f05e6340404388e8998f17c454d4cb196722d0c2f88b36995b017c179809f02362edc538872f190616cc042955305be1f7c0c7800d08a21c125dbc05f0ecb1cbcb20411b810e017c1798d012e4221f43978c83013e2f8c913876502361644331902705bd1d9639780870bd6017c1798d012e4221f45f189bf244e027c2f488790a161d9416f818f27020024b8680211cf11d96179809f0e5e13fcb02818f01fe19ca27fca6500924e0208dc2f30cce38443398c39031e53840048ec280bf021c04f872f17c6017c17f8dff1802340445c811b0b664facb90893510fa579465684ff22e621e4b2b44ffa7e25c8443e95e50b8a4fac2bf85eb0c6e26fc2f48879093a5974b2b86af0ef629a451a8bb70eca11cc27f81e32a1a5b12656c05f05fe340454d4935aade2ba208dc08700be0bfc6808a9102362a6c2f887a990fa2a3a08dc08700be2a44718872f05fe340404f8be3150e2a345498a9b150a190c42385f1257a2a3c3bd906680bf17ac08d87a900be2a6a302cbfd2465017e02f86050be22a3c2f5811b00be18142f88cad126a38c43978be3010e1ea404f8575082a107c43c970d10fa4d445498cb1011617a431b8b7da8f62df45434cb195264d44718947b150e32c43218b7c9963211c59f877b2e212df65be832f150924d63978a8f0aee15d46588065126a0032658d05505ca1ea4043809f0e5e2f8c0058ce11f2205ac5498e3128f615d48c684290042137413f88290f761f6443e93512e7229d453989831856355c54b902d1a0532b62f5811b00be18142f8872f17c6021c3d4947b013e33546ef91b700ca019c1ff800d234e33848c68f4f085232d401084dd2c0a09fc41487bb0fb232b456e8b4715562c6474f8edd108e1c847648a19014a216470f4cad90fa198cb1a46058e5e572202fc72f17c6021c2f5811b0f5251ec54d8a910b6638c402f8a8684c329d44c18f0480bf3b0454186050c0e16fc2d08557053637b4023c381193e190c53a8a7b1306325447f8a7f15124d541308433121a242449588ef0aa2017c14a807320ba011a5bec8472b4a4b624c8c38125b124d61fb8cd291d32a448408a9a8f53) (q (ReplayFast.packedGroup 6 0x275c61588891c022cd27f9d7211e022a6c718888914ce298464a8bfd150a3fcc21887050f76359a7f9ce311d8e57da6f8c1c52df91dae9d687052546542a399c7330ed60f6c13981b5131b1c1c24087ea8ed703d41d395b28e670f8c1ee81b5237e1c1a032cdef00c9073646a8c1e80cb37c427284e728d6364417d80650306053c09b81cd0f5e1dac48d41cd8e6609f40e6406580ca37c427284db001a5aa44c682b500263c9e17d87372946307a032c2fb05720adc032814f001a1cdc17d82b7029e0ae40328df109ca364427384db0ee20ff42ba8431275a168479387af183e16f4b2088b910f621e47808e311fe62cec5a18af116722b6c5a08b3722e643827f9ca91151e15342c28c9514ce29d4458957b29e217c49374f5997fa45245474f2785f6011a6f8c2fb1de22f2cb9f4def8e6e0bec8a1498d85f60ae465591b509ca15ea3cbc7d900421e5c41484d51319010605380412431263643d876f205619524a0c1890e6619522fac84d2709160e3258b4e84a32ae455d92ad0b0624920a3ca831bde3d649118e1926a237c44a38845131a29d44be8987116e3fcc2ad8a8506520c546ed80e5028e2a3c4398a97125e43bc2fa8908845337bc9a88df105363c041148a9312822ed46ea82511e4e2b7c4628ad49e4f488c92e8b0d16121ab494a42299c323c045498def1be20a6c7658a75128e2a1c3568a83152a23641144941953651ecb9096f68ecf5ae454c476396a21c7c55645ef968e1c7c55541b396c21c7c55b410d90ae457c53c8a090c96153453989ef0be628c44c587bf05220e1c03a8073063604342f785cf0ece1d8c35d86bd0ef2024a086c5d70cfa3c9c253810d0ef225040d98760a6432bc41488adaa60f15d42bb841f00ce008a93ec16b1a7d49e631e8e930177090405d458397fa2e1c76385831e093c1e149829511de129c783527780124eca28ec51d1aa1045eaf38116a2d31e8493e4e138262064a05fc13f109e00048b482a5017e384a66bd6cb19ae06245b98bb101fe0b7a3aac5f1107e20cc61589ef24de1d542eb524585f21d0c9134241915a090445852178e5e1cdc0cf520f8a4e231c2f88f0aa3eb0ac43d349178a8e192c48b44a18c9612828eccad5205a4d448ec9738a3e70bf48f3c8e110e11a6e3a08a5708462fac8e2849b0d3642928f1c5b72c7946beab18a9294bb2c1c5558a5d168d469e1458a84a34b234c40891f4a32b5594599518585fa30328b7c4e50ae945461ba88b293ab27546a351458b66113439a8dbd1df33be483b49d593aa37da897c2fd150d44a6572920715c1438646388470f0a39ba73ace751659321664287d309f61be2840c7bd27c5419e3968708842f085c0e75027a03e3f4a80dce1511451ff64ac8a23035e1ff49224ff982ea22bc69f8f9994ea21047cc4c37851630da7f2c8792d2d3e9e42b914f0c963e9a7efc54d0c96362a6aac1451aa91a3e21f87410d1e21a269ac5471a6a48ca7ecc5bf06f93aa62e08ea89f9f212c1c082e7051208f27ddc64b1a813aa63a38ea88d1f218c34784989e073c0c4364f7185fe011a781c86f0e92239276bc57909c6377a767c0d70c65393e22687050e122dfc12990d29c03393c7818b4e9aa7380457f829115d114ee6a9853b27353b162ca810128313b0e54985ed109a151c80b87251d8610342b08c03118218f480d4ec3a02e2a2274fc2fd0ce630540c784fe83b746bc456405f808e017c17981da9cf311346a68fe50a12542a71dd32f1ded387e7bf8d95a6421c2266bcb7308a6062439684812d964c240068e2d260e335a6b5c29114fe2a547ec8a989a37479c0178ef901a31a8435480d1022d28e630f9231232a228a3e5c2f91d711d7e25287cb0ebd134647085c12995000e6158c030a8e44ac4438561042602fc268890911e6006c49689ad147235ac001805b053e346c87089f08007000c01d90eb082535ae60185470ac213444f7840d08021e4c68d805b007600e44f887551e1d346e601856109a2410cb8e88e699c3377c2bc84250c61334e7b88a78999b1f0446387170b4e32b4321883f1b15332eb4d86c6995b483ca6a48f9910e23e47f148e98b7a42f229dc53b004209fa076c01d0c6102ae0438a910e5e2f8c04f804705e602ac43e887b15262a1c5478a83152e1dec91a40ab808e0bfc179888101da0b94043872f17c602ac5488cad11d22a12656c05f013e1cbc5f188792aad23a69a88a6118562ff46359463151a37b4398cc17150502ae02382f30e5e2f8c9a8888105ca017c04380ab0e6223a4b198af515be2ede6158b998522305a474ca87151e2a14541863d10b24aea398c8811e0238c4765866b94e630acaec40ab808e0bfc17980ed010e027c3978be30b6619aa023c08701562a447628d01008e2a6a266c32d2d7d011e3978be3150e13345428d010e5e027c043805f20aa011c0558a910c8e192443588b927d61cc42dc8a8b0b8a16844ae837b065e299c53089d717fa26245498a89081a4f142b085631b1e210c2a58765862a3f7c1894731951a021cb0b80aa899b02ac0238d0120aa021c43e8f010b723b145ac84cd1655046e31e8b4e8157011c54580ab013e340402393eb0e5e21ac45c90550b42017c0438be31536046c5848b51199a332c266963315ea299c95d89d7278913363978087013e2d44680804727d6) (ReplayFast.packedGroup 6 0x3dfcaa8810d15ca077c1a5410d918220d454b8cf10219179e546888311a621cc43b8c5f0fe220d44198e070e1e1ca43a08a2f0c96179c7c0886d0b424a0c89791d500de2f9caf196032ac210e4250512f9c0e179c517864b0e52220c43b8c5f0fe22a0c5428a871ad73b046b54f819c0e179c517864b0e52220c43b8c5f0fe20b941798a83150a35ac54345e78e82234c17e835f056e1b5c2f388a29c27230c6c74e0791a621d443b877d2c7a307c43585c126a2168478d888318be20c489788c3151222c453a8c9518be20d44188d8b152a16142188f7f0e12387c1298e1300162efa6f8c7431a41317e62f8a989af30bf49b44c5f98be3352680c35f189e207470382b899ab35e45454c5faaee235c9174b8d8e763fa43958c5f22ca121423b8641104a1c246f8821f1a5a058232cc01d0c590da632c88d10e7621ac43487a10dba1b7c43b88a306d25c9c2138d0107ee06dc833465991a21cec43588690f421b7415691a5186219643208cd50792336c451443b8876087c13f462397522e722f3c6231c2a057c2f3908d0dc5235e8b487a124e2234439d8869171a235c320843b04fd0d2e5c98f811222265441b834b062a0254b0c41df90661de40ef8760ac3320dc48489111eee24544ca81e306960c4a80dc15f2035235e46b8e1529ee228c29b8f6aa7bf018400647ad8f5a5ba2977c47527bd469639787a10dbe23441568be3205e4bbc95891650fc2384c1ca4d018e5e1e8436f86dd11a2459495880871a020c0c1ca818f2c9205841fb8225043e5b4c45191a5105d448e3919122ac0b0dd474f9584abef428c5378fcaabe320741f155c994de349aae1c8d51d7956be1fb8e1e8a7f5c0c223853f0a123dfaad6c7951ec156963a186191d721b84245801285030f741f18247050156568918a6f1b1d55be3a08c80826704cc3b754d5906620c4a6a8d3b23155596418883328a531a622b937d18d1379e2ba8de70bd1558e0058f90aaaf16fc65b550d90de21b43a388e484872094413853307f2090c3b7439589021c247c894c9072934b600580071a5a1bfc36f54fb81ea03cc1714d999b32221aa69c5c111c9528e5628abd15722b0c560864b0bee4b6a4bfc2e9051232744bf8b9c9e330a4478c8efca91322bc6519650995332a45305341917a2d12759c7e31d654a16b8f8df51e653eae2c28639151d3e2e22a95ef26e939060178031074527567d5934c938b011c3a5907f272e062471e80ff02b20e8c8a082552c321c2a094c6ad080e103c69c854710aa39043e089fd128e22b40948a7313de28c40d485d7008613d44778965138a12ac3b98e71177a33c4101491796b621344ea460f8e6e1d243a18873152616f400c866f0e1e2a245458881122e2d345a493410c1d245e6f59551122e2a525f3c57f1c5e161caa88be699ff281450189d718563a3c942912a87eb2c8c5928b1d08162c7a072c6d3002500fe2a388510afe16e4369952905ca2a0c831828910b233fc53a8a731a82251c4f7812b0bae17641fa80e5007e3e2c03c49d596ca2c7c4ea8b5aa8d72c8c6fb8b5ea8c71f048c549c7a8ca19ec04c84ed138d50ce9198a8ea7e32c8c4668b00a21f2a445408a99150e2a3c5448851119a151c6a38a0910e6443a9f5c381150d281e503867aa21f2a0c54a8a9705122174887460390a22a441448603150e2a3c5448a99152a2a5c31f88cd10ba1c5c85d8a430d194f36547863d15214e7645e863d25c94e6e30d8018a70f032c01151cf8b7a45cc2bb905b2b19038e19f80e2974f32544eb8e191f52534cb7c95c290c32cac59496b324f51db636e877105e651340ae868323aa320c2d0877d1172021400685b70b7216cc2c9801907fa224c24e876d09b612f4018887f032a0b6c8e7837505720144430939b174e2a9c55b938715554e6e58c8b25270e2c525d3c01905e62e9c547871b16ce2cbc63ad2fd18ea449a5d3cba716922d9c59793878c7a151c424928a974f21549c38ba728765a54a298b30a70f2154a628b6b0d6a514a5d3d32b29022a5a430caad16a62c6c5958b4516b22d5438d948125f91a0e17991d5005a03fc34144ad90ce16cc9418729003221847c99275174e4754006815f0db2164c1fe8e53095a19cc88083e09ca7579c08c44ad87264e7c1cb84b7095a4dfc43f8f6b1ca54a2e2f88d991cdd3f1e43c930b0edd1ade35b8fc6842f4e34016928a829b053410b95ae8923111c20a8490a70b00cc0c681f50fca095a9c0c18d1dd61c1a9b2c453265f165c32e8ec4a52b00840f791cf06493b162cd8ec50b2d45ce98f93869fe700cc32f859901e61a8a61dc6df0dba057c61d4e0180ce18842bb4defa5b22a6a113c22702c527feaf794188f732a3c17dcfa71519019643d8e0110f20bec39b886f0b42307c45c88e11bde01943dc879d27d60084b9093650e6e1dc48ba964100a227fc5948b3515de2cac56c88870c7a45ca4ffd3eb2e422a3c2a3856513a6275c5fe8a67110e2bfc5ac8ae90c7a3b1a3dcce011bde0bec15b89ff044e1ee2700cdef00ca1dc41ae901110f24fac39b8c1f077a4e5c1a6832705f621bc2d088b911c25c847f985b900263c9c09c8e01264e2a3c997929526b718f4595532f8c7a2c6a993cb510c7a2d1a94aca8f081a151c2b089d913ae2e84533901911121c745b64e01ae423b8c9f58a7514e6))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d4476d88b71baa4db4a0e43bf870e0efa21dcb3d0c962d22198c331168d0da639d88d110d212142d083690e761e8436f821f0dba0ffc468887510e621dc46b886b0386058421d800b05ee0f2495688a30bd615b466d85b9171a38c470c80f715162a5c54a86b50a4112161b4873b0f421b7c10f86dd11a216f470a88a311ae21ac0e183c902c253dc00593e086d31e8439d88d110e620bc41387bb06d200b43f0825504a621d436e86df19c60ffc09c887711ae21ac43482e50b42190495885bd0d2a38bc07b8e1927c2228c0048327181e02141719351255a2a04152897312f62ff44c4892511fa50ec2b088b7150e2a3c54285c929e50da63d088d10e763aac413882f10e61b7446b88690fde121432085bd0d2a0da22e9c253048a209a21dc64108761b7a27bc5b90e6a113485585151d8913363b9871f118634bc91b8831148628c48ee8d9b098620f45208bfd116613dc5de898b1856193c2e3863d0ba6374456981e3062a13345ba4ad3918648dc42c885721ca2a6c43b8af115a62bd42db88d318b943966c68a80a1bf2afc9038ac0a1734f5486b4be1865e475a39ec73d17c130f616e8c3d01e6394a83bcc2b13de222c2ec8327206f022c1924e079c2a0d8497843b991460ee4b1b4d9584ea4f4a6b5cdfb15153356339919717b524163df8e26835b3654382400f85d60ddc1338a0112ae266c95594650a3e1494b60890516ea003c0b881ac91b70d7c46d88a299a713b485c4c6399a641a262fc9a30c7a17b466940f799aa03dc917434b88620d2a2f3c91d172e33142f444cf85fe0574b7381d50446318a086c86f10d616dc47240f7aaee133c07b8c5f0fe2004c0e685e705e604340ae95d106ca318a086ce070032179c3be88b905e604340e680f71516478cb8f887710e647347c9876d07fe225c15c80511ad629d44eb856309522a426b5cc5f0fe220c46b5903120ed35ae62f88311ad620c431e90d89c0f179c3be88b919060bcc08681cd01ee2a2c8f1971f10ee21cc62f88312c8221d444b889305721b7402883ff1c0e40dc1ba8c390b261c143dd9077248635aa83bcb091c262bd281bcc5f0fe220c481b9031115d40de62f8831183235aa703ca7513ae158c54885ed1ad5179e08681cd01ee004c43b8c5f0fe2381c43588b90f5a318c43a85e698c7057486f45e790e6478c63140f7821a21dc62f87f10e823aec2dc91e305ca0bf48e282f30bce22e443a8fab1df21124439903700de166433480fd01ee1d043d6956f112e225444991ed01b140de9a88c5f0fe220dc41897370bc93be677c85969f5716e43a08d4d089a422c28490769c0f21d408684cf23c621dc43985e711720bfc631ca9118be2a2c4188d6b0bda18f46318a888bcf043426788690b72188c439887505fe478c43b8c5f0fe2381c15995070bce387c2c993ad009e022c5488c5f0fe22a2c41a88311ad617b431e9645238217626b5caf3160e2c645a58aab0f7e2f9e39195948bcf317c3f89507151620c4a2585e72aa235ac2f68be69c0f043426788690b72188c439887505fe0b948f18877177e1b841fb8e1f1062317c3f8944b0bce2a2c41b950726a217946b58a9514ea17b44c18add10a32e74555462380164d22267c10d10ee317c3f8883710621ca43a08743099e002c94182e505fa0bcc433887310a24d4454186231186179453a8983059601bc2cc859b0cba11622f3d43917523b32267c7290e86179c179887305fa0b94387887718be1fc44188a8326a2188c46184ce8c47317c545884d106e20c45878fa31546188cac145e7821a43942f34d6b98be1fc4a8393511ad5179e2f38e069ad7317c3f88a8b106620c4aa885e514ea29dc53c89831a72365c504943908f25b446a38d6b1a92306a703c7430e821ca4387810d10ee21cc428835f11aa32f415b86d7114618942f5804918be381c7c0c8c11521381e548801918be1fc454588311506381c68a8c6314ea2c7c69c96249c0f18dc31e859f15e62d245a58431070e0b52631c7f118c634526b5cc5f151620c45588aab154a18f44d8485190e61ca43a1870f10ee317c3f888312a0e4d44267c5e514ea260c69c91db099e59fa2f3c10d0e5200643a187410e1e21dc62f87f11f26475493a800d0db221cc2f38c5d095a164ca8383fd093a2a4462f87f12aa22a2c418885117cf2bcc5838b192b2a2aaa428c835106217b431e95ff2382175a312c2b50c49179e439872900321d0c3a0870f10ee22e446a93cd18be1fc4aa88a8b106257fc53b8d9715222a3cb6885ed13622a22086c5e7021a0bcc94188510e521d043a1868323aa170c0428c5d0092225c15c4851821a0bcc94185e718be1fc43be8c830b865b3c8e6801102be55bc00f83670572214403086db001a14fc3b648518dba55bc20b93de821b179c43b8c5f0fe220dc41a88311e662a34086950726a22a443218c6b14ea32545438585086221443948f7f0e121eb40b5825305062f9c6a08a8297cf1ca41728ec1214e05746c881d50916170a428ca8d18be21dc2f3810d1522190c3f88a85150e2a0c6b582ff02ba56921a5c7bb1efd043654685e710ee0bf41af88d510ea21cc5488f0107523ccc62f87f11516212442888351062230468a8a7514e629e464a898b13de28c450490371f562a142ff8a8f086217b42f992ab0cfa147c08383dd237e) (ReplayFast.packedGroup 6 0x20766f5855701ee068497b9473283a10341458520879b2264af843b983760bdc0a388d10772313c44c881d1d5d0ee646881bb17e20bdc6fe85b710ea051c39787491146303c29b83cd1b2a42dc7038399077219b2703c2dd2b220b6a1e6c3cd0776044ca3682dd05b602141298007032937f634c8e069827304c9938dfd1c1737ec2904dfda1c618f463dd1a71589304e2ab80f7116e29d453989d70ac237ec60941c995920a2c57b41bb828e1d1c5448a2f0aae2b4c2c4840d00fe051c39787490e1e0da446881bb03920bcc62e92750b4216dc09c88731bd637642f68a90839306ec2ab858910ee03dc03f81470e5e1d24468946f26a24b540e485b7150621b41728a9514fe3cac54241c9950e2b4c43b88750aae234494281470e8e1d241b48ec110e607220ddc55715a6162407b81470e5e0da463d81bb10e637aa0ddc14710ee1cbc03f87470e1e2a0c43981ba98f7155c07b807f028e1cbc3a4870f06d223441798c5d24ea16844398deb18f60d9491e931d19a92b4e1b48a93028e1cbc54a81470e9229fc03f8855150e2a0461b8a4d90ee2a1203fc87500fe39da51cd35b165118b65a48547165d18965a38547165918565558547154d0f7e010801d0c5a0f7a236d1891a021894705407f90ea01fc30a88d117e216cc526407f91a218540a387470e5e2b4c2d98c5d2e5a16b403f80811bfa187c9188a39260611b26fecad3028e234430a85b318ba21dc3a48e5f107620d4a224985967a4b8459f461591a2051c3a3872f06d21c3c3a4883f10ee383c43a86151c064c6443993510b6621b41728eab086240046fe8adf15aa2b8c4c28ae49bfb2a549a88843107e3c6455281a11bf940060a3874706d2187c8fa92309e334d44421883b107e10bc5ce94391e2f2a8c5598985918a0b52217c9851306289c53a930d085e2aac9198aa29d57165c2cd958f02024c8c2bc4e03960a2b6c5548b3d15e2380c4c28a271a9221ccb2a4e0f90ea051c3a3836911a2383c30a8e2315861e9e17e8c5506be0ae42b787a69c47051c3a3872f06d216cc6e193189c1f051c3a3872f06d20a6c98c8ad390ea293630a8a8c92b71624427814710ee1c3c439872f06d237ac3a381ba91af37ac4f84641954a2aa467b8ab08b130da4549448590ee4ab212dcb3b15e22b0c5828aa9186e2cf2114cb1d157e2bb45528b01186e2c7a0a3c36911a221d443b887310d2051c2d985bd045230c48f08dff150e2a349a88a93255a2a4454b8a8f118a1abc42891ee845321d44688869028e16cc2de8f010b7e168443582e510ee0da411482f305fa38c45498a8f151a2a4453f935115062a142a6829115122a1c390925d246629d453c8a7b12b6260c64a8a0911fe0b2c9aa843508663f0412d422986d22a0454988730f42213c4688869028e16cc43a85bd10d608a417b88770b7e0b944399009150a2a341c392ad0b4238c47808a8f14fe2a5c544854d2d7a1c8446b8431035a06ea114c8d110d2051c2de85bf0b6616841b48f3510a221cc43b88751e0212141148b5115ee16245854485890a3efc578854d15e512165da854d15a62d12114ce0f150a3efc49e8bb505163cc44928d3113c225cc2188a8919ee59c438287bb20064b2a0a3c8d110d2168443582e510e621dc43a83690452051c2db8a4d05e637fc17e805f0c82072602f8a8f03922bdc2428ae08393017c5478a83090a072407b848515d62bd469ac5ed1a6912162a3946f1bd64d4407b8f19052250dc2f68484949b234443481470b6e08a42d0886b10e621dc43a8369149a388c73bc5db151d388e07b82e51c460bdc956900910b22a3c755958516562cb45988aef0c7a1abc9658f190f765a540b58e769d572a3c5408a9314fe2a5c5488a891ad6051435785ed0e423762711c0f71526383c5458a8f152229fc54485ed0e4210346ec81451501293607b88690b4247849568a93150621645458a8f152e2a446b585470d5e17b429047e1958a151c56041478fc223441b48a4d186247845408a871c6221dc43a8a8b15262a34547864b028d29363f088751c3208a407b887310ee0da454b8a8d10ae2a045458a9314fe2a248d386af0e424cb23f0c8751c3208a446888690b8603dc435887310ee0da417980871bfe2a0c6f58cc103772a145468a9715122a5414887c9037508a607b88d110d221ac439887710ea0da42dc91671c3208a41798dff05fa017c5498a87152a2a444629485150a2a0c1488a4c845323448b388690b721684435887310ee21d41b487e122ce21a42dc8c3123c208a23f0cf011c320b943f082f71c622fa45428a93151a03dc956896b124a25cc4f88a73139623f454b8a8115162a0c53f8a9120023fd432283871e2e242487788b68fc303dc3f08e231c1f20e47074e23950e03dc5428e23158624f4b354e239c3203dc14591af12e63cd44924e0f8fde1abc5878afb1c1e2d5270acb0706f62bca6eacb51167638545854d8592ee213c0a28ddb1baa361270ac8c518d53756550872115d92e365598aa528462aa2569c8c5160d235e71889471e3229d40b58a972ac60efc54a4851952620be4278a808fdf410456442299c6208a4540407b80f600323f0cf411c451e863578a968c833754a954485a8de37ac9a880f712d6211447e89870f4611e4242863d183621445a44485a8de37ac07b894714ea)) (q (ReplayFast.packedGroup 6 0xd0486e43df950e523c54043cd95022a54542885526750ee607b8b2f10aa54fa1b4cf9b14fd097e5478a8917222a4a12dc869221a21b210bcd9f150d058e07b8a8b2326058c5b68b6b22da2d620b1d66d2c1d051e56790df1591039654b95cd152900fe072814710e600fa0a3c00b00121b4c2dc844505f2165c2cd81011cc100fe3138a8b0c4e051c00c8e770e86189c8f1971f2b8601fc0a3801911062a5c54a8163042e2a0454c8a8f0f7a17b401f91ff221e2a0c31d860282c71d0c8f18a910c4e051c00c8a8f1806280c03f95c30bda2a1c54c8a89119a18f46a340e582c6039443b83b882c7085cae18743028e039431391e310ee058c12d40e5828e527c0a38a9505f203940c0800d1a260dd443991ff117201fc0a39551115e29d469c8a9901ca21cc17c86d302d62a5c374871715110396ae1874323c6097c0728a9084bf01fc17c86d30026074c9c6824721264c2400640e590ee0394006825f150503960a380e50c4e570c3a1815128fe0da45df425f8e86570c0a380e5292221dc12d862700fe00648f18035077221cc54b825f06f304e45df425f950e2a64466825f10ba2a5212fd71f255a03dc1bc8973150a0ddc54a825f0d6a1f84492437981ee0de20b1c07f00325c7ca828a8702c62a621dcc14701ca570c439836980fe189c95988b928de006436982e50b724ab407b9741152e01bc2cc8637152a39dc7be40e5a53a0bfc072425b8c4e2a2a10bc74323c62a4201fc8b900fe17b454a8a871532215431e89b1007e2a220a3c877028d06eeb3387eb005e36ca0a3d5c30e86478c313807f028e3dfca748b7309ee21cc54396670b2e168443a950703762a620a3c74323c62a4403f86270e8611342298bbf027205740a384551b42004c10b82f901ee0da412d8a8706f32a0c540941515090da603f950484b72a143dd825a84bf25d44ce832906f225ec47e8973131225dc07b8a9918b60ec41898a8f1cee2a5c12f8265021607942f6892f0c76101212dc97304532ff45c28a82828f1134313874308a62efc0ae93cb001a478c03f816b0312061c0db90232e36450c75c807d1172168443a8877112e22544499351255a2a6454390f1028e109c4c5801f152201b4542804f02c6022ca798ac083772a445458163950a2a242938a8f2776317a0a3c98115062364876412190ae2c12047c87316d223045aa407f828e1cbc54a8875024223440478bf102c616cc2de8f01028e21dc43983690376168403f874715121cbc6f58a81150a2a4c3978e2f0452272c0e4ccf7151906ee090808f05ee23445f88875028e1d241b481bb06be34044518d0f1bfa0f7c91e931d08d9023e090808f11a207245698c5d0b662a2a0e4c877150a023c5458875151e051c3978e2f028e1cbc0e48a948453213c145896a83930da40a387490e5e01fc0e4822904b6234409083b90b7a2a4c53f8f6f186e2a021dcc3b90777169c54843b9a456278464a8a7507721ab44178f31127a3efa1dcd5691ba908a6468812100fe21d40a3872f0e921c3c1b482f318ba29c42d085bd10e633547178f011bd605ac54a81fb176a26120fdc4391f6a33da0e4c121011e01fc43a81470e8e1cbc3a4870f06d2234458f8b15162e2c0442d822905e6317453885bd10e6335458d8f01164205ac46292e082d3192c5554121828e1cbc54a8a830242058c0dd81470e5e51bc43988770e8e1d24387816908f22a9420d8b2082d304840b188770376051c397836910e637ac3a4870f02d22a1c701843914fe206454241bb91a2051c3a383690f4d05a60a3872f06d22344090816310e637aca37887710ea1d1c3a4870f0b66388c4368eab26a20b948008431085e33ec78b8175261a3bf45138aeb15e629dc9194163811e2a2a090c08f15162a0c54081470e5e1d1c1b4931900fe256a047c07f028e1d1c39787490e1e0da42ab80f70376023ca37812102c621dc43992ad11ae260451191db152a05a42db8c0d05ca2a0c1c38b9d14fd05a654a8b8d152e3edc54141638242023c24281470e921cbc3a3807f152a16243568557011e21d4547946f01ee27c40b18a230bda21cca508b1a82c7051c3a3807f0aae023c46892850e5e51bc07b8e0b0b1104860a381bb0aae21d43a4836911a20bf41af8d0111460ae415b8c551bfa0f7c0b1800722ed023e0dd855710ea051c3a4836905ee0ee41ef808f02420d7c8c482b72bce556c0354121811e0ee40a3872f06d221cc6f58877037623445f885a105ee155c07b807f10ea1d1c38781c9293e05ac16d94fb06ea0eec8bc889911465c8c40e87711bf6292a047c8750aae06ec1dc83df028e1d241b483cd06be05a460784bf10ee21cc46882f71b2a07ec3978deb17e216841d480f700fe1d1c38787f11102170c7c9949f039205ac16d82df026e4e9c1ba806f0b22164c006803311320f949c897230f764a8c40e92cb07fe27c44928845149629cc50a88af0d9e19d446792a5024208440478a7c83932a542ab949f1bd603dc0e4881d13e2288c6858a96903b438c2f68c7a839337ac2ab80f7103a1bd45118c0311ae15846fd81c8879b23440a381bb05ee0f341dc8bf10aae1d1c39787491146304c06a85c31f2601aa609c1bb05ee23441ee8375028e0f3445185eb077221cc43b8bf10b4201fc43a87470e5e0da48c488999bd6155c07b949f1826) (ReplayFast.packedGroup 6 0x7fc1e8836f04e601b40ea959f002600cc33190aa80db0c04003804900321cdc0b3801d00da1b4c00996ff25a200ca1e8c8e118650dbe18081bb0092006439b887d10ea489c1b742738376058c02480190e6e198422a90ab2ba64e841e841ff860209cc0ff88e107ae0f1c0dd81630092006439b887d10ea5c641b791130da65bc41e8950b0066164c054810487a321d453e88591b76521c00c887d01ee1154285870525ea1eec2f485eb21f636b4b6b8a67070e2864b648afc86df0f4454d836f2a4d07fe61980188377006443a88b9186652520b1c0190e6e21d40b181bb091607fc3b5949483ff21d454d887d02c600640dd848b091e1cdc43a9487009207fc3b58e3101ee4d44186d489150907fe0248875290e1ebc00c873702c60c340dd848b0016123c258891b10fa1c142238187257e07fc28b801301ee40f439981d504b21dac9a8900d17020a5c89a905e8ed723846184733a07a4ab439b813926961a2c80688e10e651a2e5c0833f052e35b228bce3110fa03dc43a8301036e06f41b59351045633142f4808b150a52249dc903c896300640b181bb0916123c718887d009221d4a43873701ee1eec25894e9030e5784223801303a60c04a4a973914e630ac5438a9b29522e04b7144b180321cdc186887d257e1fac0178b792b9635a462485e8891f006439b962f18da00bc01687ea8377002c39b93ad11f253a438481890375122e43a94a702c60064a4380490e6e21f4799848b0862111c2e18dbb2ace25ec1b7d4a7255a38c41b783d08917529ca4380f70e121c140c487bb255a38c41e8951906de5aac59a8aff18fe2b421b7d48701ee39f4357894b150a0cd456392a91585058e00c8875290e012439b887d001a5b1c0c18bbb0e0e1fac12495b1005a0dbca538163089a021471683d109160c04a2c448bac222a6a0b1c875294e006439b96c703061c1c3f582490f76012443e80131b76074c0e7964105ca0c0409c8a8b02c62a645498bb5292d0dbe00c800d03061cdc1b785b717be314c009808305f2074a1b7c0190e6e00340c187070f765b1c43e80f7252e02142688e2d292a4d4471888af14e630ac54d806baca22a12024c0190e6e3dc48e482ff00920dbc03595ef2de2542c2e18483088e4b4c006406b809201ac43a80191ee21cdc690836f11ca22e417f887d091617a48bb848f0016489c15c8cab064e138c3b583d080d700647b8873711b20c3400f806b091d122e02481b90916123e497800c891706e4024836f00321cdc69088b905fe3dc443e88750016489c15c8821064e00bc1e893ad2a150dbe17f801923921cdc6908f7110fa21d434585c10d2e238400992d3001a0c344df85e8861b12c446c404985fe00648e487371a423dc443e88750012012434585c10d2e23842db89bf0bd2142c110c4572a15012600c8221000e122c8ba804920fe0dbc09c87371a4222e417f8f7110fa21d42478859061a2bec57a8afd15ee2bfcaf286af0f7e4b246e4864315da1b4c578448f80321cdc69088b905fe3dc443a8ae9126a2b9c5728adf15c229f43df86d31c622b6c32192c8861b00641108007091645d4024907f00a247242d087371a4222e443a8f71290e0bfc43e848f0da6145c4eb8a9912022a6c5398c2b10b2521c07b8e7d110e5884a4b86af0f7e25ac1864901870e216407b8b85222a5304b2e8d1f167d145e42c8a6714ea34545c2941129824cac818448f8b4221d4a4380f70b8636ec2478a6714ea221c5c294ed0f7e525a247c8751b76521c43e80f714323e742478a731856221c995895b29d9123e50c8f9d13ae0e1c42c95b51a2a2e1431b94c10b3e18042b18431081a26ec591448b90ea00647b887371a4223941b788b9290e0bfc43e80f7064e0ad41e783bd272e0f4436980131b76074c444816b14ce298450c8983131229f42458afb15de4f1c57e448b9c6e4bac0458d7487a338c4a438c13281603dca08888914c22ff41e8864320624a6457a43d181ee2b6c59f8af12c421efc480436f844200648e485a10e6e348445c88751ee21ebca4382ff10fa03dca0b8e3d05760c9c83f80510372034c1b7802311c23c9cacf83bd07a2004c241848f0da6122c7188a13182618dca088105111200cc53384af13ae13a428b85eb0f765ac4639864315b60e1c5784c1381ee34545398c2b2b01088617f801923921cdc6908f7110ea00840ac94171796088472c88e4976b1efc54490c315212dce7df8b719f022a62575c3e307b603d48bc4ad3962e2cec59c8b3f2c9e2d0253eca7d15c9256e58a8e75165a1c744ad4a7d95c22b645738adf2c9e2b5a538d1152b0d26ee50c89bb1f3a51446c9911510b22b5a4e5cae722522b5a4bdc2f9222525ae2a28a8a92b72cccb598ad92982389a4a9cb3311822caa497c2ff16e123f66b98a9291b32364b47970c91f3114c38248d98a1e1facb42802d2c75235e03f8a9891a320e442c8ad715ce460c57448cf90ba1f04a58489990ba1b9c55e8a9d207e0e047fc47e18e4610343f0482f85120bb442c9118903b0bb4507833f189a299a3f0c78511f11ef64d586ca8f4f1d0c9e4478d828a29fa374c38720f919d639280f70c0715846b58a92822700bc089865f26711646a8d8b668b13254c589446da9fe2d9a222d68716d910be5668abd159e2b142668ac8880b267485843e58f1a))) (q (q (ReplayFast.packedGroup 6 0x474193834d056a15ec1ff814d16d62d845b68b59164a2ba457f87bf0a4e1c74713414d9c6205340b18847111229845fe958b1a2a1c74a054163a7e62b8457b94f1070e4b620a6c1bb029a2d7c5a8900f02c50536366884720e504766db8159001a0ae49a780670ae2008c5bc8541241904161e7898d036a0ada054cce5078e4e5a034c049009e16fc00985b30e6e01a418080a903121cdc024804f0b6616fc0098069060202a40c18c33117240bc1d4819b020a075409c8167040216cc7188875290e53942de85bf023a053454c9691152505362de85bf0b6606ec0a68a9883772c7459082f52b1505362d98e310b7a2a5c3df814d16a2058e5238b3a829b1efc9088a151742285c5fe8bb314d2290c45791052952221cafa87770472030c476411da90e2dac5b096ab16da5044592871d1a450416024804f0b6638c42df806910ea40bca438c33117216f412c811d16d62d845b69411020a2c9208ec875290e53942de85bf0b660474567903d15922afc5618163158d04762d98e3110ea521c2de85bf0aae04748188b5716aa2c6c5a8871d1a2e52ca08ec5b31c6221d4a4385bf152e37b45498a891532190c082c71d1ce102a6ab1970680d3012402785bf002616f42d9873710ea0414ab1811d01522194034814d00d2004c0e78279269e2a6ca3d94e503861dc40df81ba83a72ee438541bba27e4d3c71880230e0e3e4438487bb17720fec4578cdd14e621f431b8c2b03762a4c54b88851a05070ea7287070f7621f49a88e31061906fe3838f91102e1064906414d83863c240b380211c8501a6ab18013029a073c09c8167003a01a20b1c71d148d01a654d94e50e0e3e4438487bb00120fdc034857b0bd6521ca3d888714c22ff45338a191c6236b4ac58de3268655e49f9871d242105360a695e105050536137898c81531cdcb8d80a911c9047639b82f902c50416027804902d6062454088750b662a6ca498a831c622a1c2de85b310ea04144c08983185629d4a3d94e5067e222464d8381057e1dec9f94105851243b2054c1d303a2558c13c816680fb0e0455e406b95be190c56d404f80d61eec024873710d222e488982f906020b948e4887500fa2a6c47287df009e07fc054870904a23e42054ce3129ca05ac0548637020a21f49a892ad1a7e3bbcb7941059c6229845fe8de2815305ac05485eb10fa3decb0a40a98aee42446f3404f80d61cdc434887522260c0403e88e51026013c0df87030931013e39b804900d621a443a9113060201f44728813092213dc40a8bb905f22a6c3dd88b905ca4724a72870904e621f40a6800d020a02a408e85eb0ae658540278a6700de5d0a0a6c0072766565c20f847b029a4d3c66e802284e71cdc024806b10d221d4889830111ca205417c87bb05ca47242f0811c837738c49a88ca92c29047671894e50aea15dc23d805110fa073c09c81c7255a29d44bb82a9150101f603580490e6e21a445c911305f20c0417288752392539447486c70c22237402890912b2e17a4a43887d0c6e57bcb33865b0cae27fc95681870492532423d81cf02725cc453a8977055206ec54d406b8092444c17c830105ca21d48e4873710d201f41398297006601b4383870502d6060c0de8447001a02a403586110cb6379a035c869117221d4a728a9b11ca041423a88290ee221f47bd806a820b003405485750af236fca27811d10fa17841cf8104852f112c38581bf093214bc29888e484e7061c48d407d8e6e01240ff8f2300f907fe88982f923921cdc7e1407d80921cdc43488b922260be41808875239201f454d88e505ca1c1c38281bd03fe00bc22b8251a99249da0ffce3129ca00ccaf7850b08a2386c43e8771231a4ab467385790bd60144b0a8ea514c21fbc1288ac280fb23a4363861121223d3c95f85e880db13dc633404980da40bc036801900fa09cc02490ab0e72198c5dc404990fa0064024807d2e324d44036873701ee21d4009829704b207fc17292b128f62a6cb2b8a6d11fe2a0482f8a86852f004c139887d0092006403e971900da1cdc07b887503a6073c1728139256251ec54d96572cda2a1a139c87d0032012403e971926a24ab4036873701ee21d413941ff90fa0064024807d2e324d44956806d0e6e03dc43a81ff03a209ce0b592b128f62a6cb2b8a6713062a0c54088592ddd07fe036887d003201f4b8c93510e6e03dc43a81b512361eec40a88710b6e51ec54d965714c22ff45418859115d058e3f981ff19c901f602480190e6e21f443a807d0026058c17c81890fe63394ab181ff843e059a0b1ca8126a238c407b8a9b15164ab45438297152e2a245498a8d017a08f4357877b081a1514150407d90ea55b443a804900da006443e807d0b82449203ec0f715262a6cb2b8a6117fa561c357877b15162a145488a81151a0a2c42b92a880db01f40368875290e21f407b8a9b153257545428a8d02c62a1a0ddcabd207a2aec561816390ae4b0203ec06d0376058c004800710ea521c02480190e6e21f40ff85b70cae2dfc62995d32746004c03e839f0066061c12795e104ae073c3dd81670042007425d96350bd62a6c9a880f71b5a5854545885914ce2b9c5728ae12dd62b5a0ffc875290e006443e80f711ca2a645498a9b202e595c5338a691432365c7ce8a890a4e1c74aea880080db058c00c87370602) (ReplayFast.packedGroup 6 0x412464393230cbe4dd2265c0cd03ea018443c90110f3a1e6c3ca87710c7223a42de87cb292a132a352ccc721e51a465a68b491632333459b463995221e543cd887900c22a6406681f50ee22a6c5468a8115122a3c42585f10c724222298c71720d5132e54d93e704ba2b0c56d8b41160a0e0446c425d9e364f9ca078a7318562a045c08a8683eb1d0caab40cd84ba205426587950f361e74808825d0d721dc4a25887b019a2d9c30b94ff14de5a72066c7950f3a404443c825d0a6221ec265879b0d7201843cf87710d221fac0fa80cc8d2338bca8086910c962b1499d8af2819b001c2de8621209224d49ba93af019a141427841f58d4a1e543ce901104ba14c443d862109961e6c35c80610ee218dc3488935236e197c32e86db0b5a07d416b81368d235844a258e2f2a02190453a8a731a7230ac444883310962b2c81f8c91157d1906456960b28d114c626587950f361e74808825d0d7201844728beb10f614c2265c7950f361e7480886a504ba1ae403088790ee20bdc24f8815289621ec49a84cb16ce2d3c30b8691164a53545a144cba896190426549358b6636fc36a886e8c8320c44258acf158a40fc55f8ac70c7a343453788ac8a63190454d9639099738bc7df923b0a62132a35cc8b9294e52545f588e884bb1e6c3ca955501ee1e6c030879504ba0dc643d869084bb03dc352879b10f201843ce87950ee209745678ac5159640fc54e8ac10bee4bf442a8dad0e3229a453083751b2e2ff49f18803115a2af412c863d05ee4b141b8425d8d4a1e5412e8935152a2a6443c879b0f2a1dc442a933b12aa1ae43e0894b227229fa4aac54710f62bca4a5c7c110aa3d7c3a08ebb087e3ccc7809721243a22b249ac0610f2a21ec1dc425d81ee1a9443c80610f3e40443ce87950ee2512c12e8b33165e0ee45948aa7162a1f0489c920f16062cac17b88e1022a0d44140425d8f2a512c07b86a510f21dc454785f725fa29a45308d9717fa2a5442a933b1532097443d8aa084bb1f0416091391006097454a80ef90aa19dc99d8dad115a03bc1c8492f95122a449e68f82920323848ad48ed9172456ca5346a58f2a1e6c030887b28de2a643528a9a91d3238431085bd022a3e7a46cc84b175e202419f8a6100de4b645fe8637115e2f1c39948b580fa2ae2414cae315622c3484e8af890432c1c2a38b02902f34346978b00902b1d04aab47f3952a33dc54447eb8c42473a3b6cec1150d1ce60ab81368d4f2a649358a7e8cc7192c56d8381160913c635188650d4d12ce55b8aa725fa2aaa23cc0f716ce2b8c5868b2f27b210ec96d406190f64044030895100c240443cd879508f20bcc4aa89f70b7a23944354479a92a1dc4a379351096623946f88beb28962a543209471153229d453b87c11306365c27884788c8316cc79d86d51b7d12ce2de8e00825f2ab431e8aaa80c31e6c43c90110f3a1e543b88883096627dc43791cb10d6168436d88b9025e2f2c47082b900a201843b68a9b2e4203dc4438a6117fa299c69c89d728de198caed8ebb1472306ca258565224e20fc30a862d169a1f046a4412f910612cc43588b910de168408688e5087e04bc5b68b4316ce2d3c7ef8b24825f220c259886b11ca10fca25886f021a386445c85a1289a03dc39c876d23aa018403782b9064e22245338c95151e1fac09786408fd7453c59e8b4121ba453c1338b048e73512c71780f726a22a2c39c85f70fd64f62259c0f705ca0bf4179949526a251bc23687390ed612cc2fb8b4d15561c643f544b3a8de3c3425947eb969a2aac5798b070f825c4a3b5d3d9165d1ce64438dad14ce29b480a898311fe3d243e08af915c649ac55847338f8210ea331d7211e02386433195db243a561227bc3e309ee0f72331c0f728e25c84652465ba4322a1a236cb6713b634f4236463f8e322aaa2c9d4fd10b22ba2298caed15ea3334578452fa89a4f7c15c44b395de2cccac28ad9165e0a44259417f82a205fa28bc0330fc632ea27bc24726fd12c632592b52291124642e86b5217650f2247c5f12739122e14486ad05d21c546aa426d8e2a05d44ac8981144629cc0d790ff02e6321413641978262065a23dd6f52335107e1758289083d11d683a82a2883f05141e343eb8c8622f44e98c0313ae2ff461f8a031c5638a41208fd287af0a240a2902887a32d7c57e8bb725410f3e63e82a4878f02f419f8ea286df002c2298e1e86b71cd4226901718ce1c2445c87bb24f90c36ad984812bde0b649c942f586ba0f6215fc1032b650a862f88297867e381463b8a5a850717b4206872119e509e631380a884e7269c4d68961122a239c00d82030c7e15542f94251803221bcb4d88751996295c128887d2e5a517a137c87d00c5094600c886f2d3615d49a7887510da07fc39d88e506b6057c15b4239820a1d320ffc019199606fc46e874c838716fca8641bf809216f46e0810483771dec6f58a0b195a29d45398abf1432392c615892107d648420dacb5516c62c846568b3e82cf5314423941c82c759e45a1414d8b664992034ce6300d21f9a08ed4871bd655441fa8cad148e2d92082c875009e37ca071c8b501c64b62054c5b31e7621bc18088e480d318dc2189374809f012443a8737009e16cc2df85bd002601a47b88d2105fe4b4ca4387af294e2394b7f80a9020a075409c8159269e)) (q (ReplayFast.packedGroup 6 0x1fe235fd4e515322a1428686bf15021e140cf926710ae299c5548a190e3e4f0a35fcf410d7d3b0655e8121033d31ee63d8d769d7f34bc757ca6f01593ab656492b11802320c71f47d1917a299c53a8e930fa13aae2f8854d25161d6c95341bb9506127c83794e31fb240bc387872f0b6637ac64681bb155a2ac45598aa51d462aa2646cdeb16b6507458e8c8d16a106ee54b8a8320de1cbca7185b3093e40bc7ec870f152a38bc4238deb05ee06ec7558b39117a3b445618fbf295a2a1450a839317a6401c16d4eab8f9232b454841bb8f92211c58d8b17117a282c79681ba9d4b285ca5646c9908e285c61586c9110e0ffc92d4ea38f9232b2746cb1d154a2c040e08abe800717dc0014e818cba4be273ec65f24ad39de905888a9ce3007c29b84e31aa139862d982f32e59396605086c69c9f1d240a68fc29c9716cc6e148a78e2a0a240a282a512f225cc5138b871a92229c4dd46058c0a2982714c8571d19388e16c870c9c1f237475f4e0b9d160c92701c5b326e21c426fec2f3008d37ee69e8cae8ca718746ef40eb8ca603aa646ccad167530be54b877b1525238e4718bcb07ba0f6c08a827b004508661a68c2f05de0e4c63782db01f20c9412581350432323207ccdfb01f2001a6fdc04d01f200225fccad925fa2b722d7c5af08aa165a3e9c7d317f137de32783851161379e19f912a9bc7234c8b24cd785f2335a6eac2f723cd37262dc9017089a238477c80110602444a6ddcebb1f560c040084c998b5232626dbc5bd2249309e2de8c269b6716f4159815f0db64c7c2be4d938dbe30ec0af81570fd5361617982db17b603fc9824d7385e6063c6b94d758d8e4c7c43f815303e204da6b9c2db17b635b607f80849ad352ac3664d3fa94a0b8a63fcc7f10fd348e2de91251951345e2de90e7236e38046a884dd0d0d344e3ba95f69a031cd40364cfb889a5682679c71919cf26ec4208d48850b07c41158137048a0a125ecc73b17b1331ea6b85ac98f353e463c4ca78f82230c663458b90b6398c53a8c951a72162c65389f499cb16b42bc4cdd8cce3844703498f85f23c0a388c5b300fe49948179493131d04a631e85ed0a8e1c4446089ff14ea275c094856099ab228c06994e70a0f14f401785072bd9331e1768289070232ae0ba8af4838307045c041438e3a1e240a19018995316e462380110e6a11347278ef8994b063c03d4ca18f8e0e0c4574c918c6e1654a9888ac8e5b1cb4b8292208007300c0019126990b404461d4c7f8b5e314c32b86112bba339a63ec6df1876057c03385770c524d3c43f4c1194ce29844c18bfd170a30449754c7b9942507a636c5b1196d318e27287b498bf0274a6d4c5b8eea1efc31e920f1a1a20c4ae446878a7a141432e859684e3187498f86850d0e09c2627c6ad03f5003e466800e8ff7217c3fd4c49909e345a346c8cd0d1905e642e81789887213c7ad4c379fea310a618c8c9272921364268f3c878f212c1e346e585821b9211ec84b0479304e174911897bf23347794bc3917a2f0a070c85d01c111ee173847a86b721641ad468b85361a2a5ddc5571d852ede4619712976b03dca8c490b9092242a3e8c84b0fa10f5e42783d6974f03dc5d349b1918226c24e2d37313892eb607b94a2895b43a42564b9d8aae5be23fec7110ff92de6b1f8e7c95ff2204b2b49d1881627421e7c84b079d233e46188ce86d323341b441fb90b607ea462c8c518c52bf60cd8d8495f721647e744a18d6a12823d1c0f70f452be642491c695ef51bcaed41aba8de06aa170c88105c12bd642c8d3e95e71ab47564af181ee5422577c0f72a7d0a0e4268282899b1efc266455b90b2156a576c2ed223d029e16080a6954303dcb58438990960e2253ec7192a79296e42c8bac9427230c91b49ff90aa518a374c8590dd11e9e00587a692ff21744bf40659ee201923afc6b50ebd26ee42e8b9c9347215c8af480d90ae20324b5c84d1bed256e46289a2858f0a2c1634959909243f2322c85f0c89255642492089297233489149358b463a02056c8572315017e7b8805e8147212ca5e400d8146003204ec09d0019012e025800c806b00d40064009801202b2003c0070159020e0038082810b001c04243ab81ee2cbc5779195075523a65458a8f22562a6a430caab0bee2a9a31cc0f72c1e132c1978af30bee2bba265d331160d097654c8a8714fe3e6c542406190f240443ce879b0f2a1dc403080cd03ea132c31c86b904ba2a6a23cc64b25c9097671780f704ba170426887cb1532528c23c87c1150e2e045308bfd115e0e04541425d84ba1f2c2d08a8d15322a2454a8fdf151d0976545886111c209745464861acc6218454683751c3203dc12e8301022a0f7419383511112299c64a8a850fe60e1c46cc64b15b921865468a89152a12c454746b98f2a1e6caaa46398c725c8407b8a9b153238bc4438a61152a2a3c5468bfd28c5132e3cd84cb153518e645c8ebd27d9132e3cd887903ea132c06687950ee25c8407b94a7110e29ac50486b906023aec31c4731969a2d245a28b190f82481235cc0f72e42529c4438a6b141223949598639ae3e24bc43044cb8f362a6c03080cd0b6e1f2c3a1887b255a07d43cd8795185204341728771292a03dc9a89611111230ac39841f5819a1d0c03090110f2a07d426585b32e5a1f2c2d682790c42) (q (ReplayFast.packedGroup 6 0x4a22138cba9137509265658abd153a2b3c46187191131091e54b8a7d14fd08ae147828d16ed061613395f5152d05960ad81ce829f16dc0a78165030a1a1430e8621178e4dd409690c50af106160a7816511a6539447088b9002616dc8db904900a242440c283f70852007c010930f1d6a4214a278bc70b5a163c31b902304561cdc4bd9665030e524ca4381cf228226641928a85255a5cc453a8a7312ee30acb288b6115a22284589422ba36e06141fb9049029e10a400f9085289e16b42c7902302ca00d425f918d1e9e330c54088e107be2f1c31b858f0b6e314c824805111a6539445c822b048e09242c94247a09201448db83ff060a21ec1234249950a09c4936422b91c2234c45c94a505c60dd41cd8bb1049a1114542876f1c1e49b20c2c14f2092059446988e10b6e4b3c2cd836d0cba197c0698033264606147628df28397102c40e8ab0830b22e40c287371be50616848805107be1d3484a83070f761f94ad883251cce521c0c28a8482cb16dc0e592cf0b36197c0b281812646194a0b2c1cb259e197c32e80330b6e166c79d870f10da053c76182f905ae1d3415885eb0c3a4c7c310861f29ca52541b6857907fe10a40059095060e05943dd87e50492399ca4387af28263a341158c91064e2a6496b948d1c910db692890852b250ac62db91b720924c0c35593d50d0d072e2db886d05ca3cec0a781ed00a2072c76182f91cfa1d3498184550e024ce4019859505c60dd41cd8a85056242e48db42b18c3e52542228a9315321e140c241ed8b6e436a0e5c5b710da0b9479d870f029e01440f683ff07ee423486b8c87231a007c01084bf27aa137439b84550dfa1c0472c90851e46354401a86370cbe52bc1e983cb0066095c45181d729ca072c182887b290e091c53f82b116c222ec5af42b1a04a285450f8bb312fa0ac445d8ae71b622b3a158cb6d220a2daa123d48729ca0db41238b6116da2ba41588b6a86db2abc55a8a9f15660ac642c93f6848f091c564954d168e2b845ae900f220e21641a388ad14ea29cc4bb8fc902820aa2123d025142a287c5d08bfd12fa29a444394a90186091c3f78ace848f0514154883d05123b520e5d4e5150a091c2c981cb04e32a647ad9682848f4ab454294e514fe091c45d8b6115a22ba4abd951710b20aa44bc897317422ff47f187f5116d091e9568b5f15ce2b3c9718387028a46ac9b041ed80a216dc43682e51e76053cb9686c70aea36fc39b84550dfa114c2f5861d263e187c84283030972513c0898bc7006609c4542887f03da1dbc3b881cb14fe2a6ca7288bb16be2b3c9718afd1ba5072ea728593030b49b4540414f8b6e053c79d886d1a2e317417f861d263e187c3a6818121ae114c380857929ba0accaaf8d74830316dc967859b0cbe0566991851b085215e20a7c5b71c02004c0c092cf0b36197432f8685276200cc824932305e6320c0a7874d03224dac78b870c829f06149c58247039605640a780230832535a0c0c8d3117216dc87384310302320c4378c0105ca330c158836d0bd60f4443d85b71906234c1e0946f180222e4873829b290e3ab46f58f930927124c3648a7287a30f04542935108da0a442c483f507a20cbc60b86e5185620a499e895c86db46dc6439048856316dc0c0886f26ca115415891b7209210a415994dd09ba4e047f942b18b6e4d94600886f1906234c45c8e0121ce17ac30886850c3a4c7c5e3842900de03e42bc82b10566537499283a1252a2a1443f82850ee20db45498a8315363044b8a43d1a2062db41e88ae686db2c2c56a8b13108e3044b3b418191a616dc700801310c60db49d885790d8e15d45e3931f01f23e7c73e81810e9a16bc229870100661394a6e839b1ae90606ad19601030a0604a674f9f8d8e16dc7008bc701f2234c99283a11be6139698f88d308a61c04a6e92951ae90db638788d3117216dc87383ff21ae0fdc010861d09ba13948248e5929ba3e7c31b865d0cbe165422c80332aa61cdc37e8701050e3eb443d81f306da521c12b813906ea2a4c3668a1517fa2a6445987bf2c593eb61cf938510fd3e7e2db8e0121ce2f1c8f890b69e1b03dc925912b10c2132c9358adc944351bc07b95511f3a2184265876b04ce28842fb943b15b23c34598838125c21dd42e3945294432b745a595f514423eda7cecf9d15aa2a7c5718ae52a8248048404f9d9f3a543c1c095792bf2560a7ced5510bca31cc53a8775130634e45878b6315660bac6794f9395d22164ade4f83a26a49aa7bdd55111653d6ea728f5b15013d7e144838124062e027adc859033d3cf610e832491332af45658ab9284e2262796c175119d3caea4a946f281e29d44c182cd05960e044cb950e891b2cfc809848c9e4f473c842857c94fb1dd453e4f2380464c7c35084dd0ae93c6650c9525128d3c5e12a95428d531aa407985989c77146c22c48c995522d0413388c91c753c265518b0715aa2c14587854d2a393bf642387852c3d338e46493bd014514f6671853c9de71dd48404eef8bee23244ae4b7b965e2cc458a871716f510de21b8a809b370e546cd8031005a0634b2996bb07ee3ef2768ca1b1525366e7d683949ac348945494abbadba188c0d64a1b881a1dec9e88a1b1d911fbe55d91b707fe21ec38f87850fe2211c360903d159a1fbc6cd86c91326290c6b04ec38b6e) (ReplayFast.packedGroup 6 0xc948d1898c82232d2c2fb8b30819f03dc053d2df1531022680e94950e8203dc4729721153612a47188e191e02591453a8a7313ae30ac1cf8a991b022d52020c741001e07dc0089495026601047d588790112027643d8a8481133ccc54d8a8b1c625c847808e19243a38ca020c741001e07dc099876d292a21ec02081570dbe4e0480885172a460444224874102ae1b7c43c87710dc2002c542843f089a4bbc71884f10ed218dc6d08e3302d629d453989831856354c0538bf880831d0400781f710f64d4454280110b8211b4099843f0eda525443c8e1f088e11342258e311532033c28982bd0112057c0458023013a00cc3f2824f1b423f1c0b5877119a201045a78ae916260a447dd40418eda525407b85350996010446c92bc8a6b4d44a4a80f7110e3d64530451385664f7c80886de81130044236876d01ee0af40af802329b601bc04480f3005a03640c985eb25f61eecb9c8a7514e6260c6158a9b1e0a257456a40cf9c6203dc19382af1d9e1b8436f92ef0ee2404406784f10c6e37ba236c5350842126a1fcce97164d07de3be94d3190504ce43d946f0eda003c06687410dbe1b740af81570266108400c8011292a03dc54281f708da4d441e883f90ede3f1c28184990b8216e47438f0125750fe607b87bb0a2614249c184990b823a1a099c019292a03dc1fc887b150a04cc0fb876f0f76094c12a86730eda51bc23693512e720f4453a8a7314f60cbc9c18983185623fc3b58f491e1a59ba0fbca85003252540eb902b03ee19cc3b6946f08da4d441e8832f0a7e3d245998b4d175226021e8caa315aa2c3480a83d08a7f51bc07b832f0a7e2ac443087c1270514fea37826714b250c48ec44958b721a3c2cb41338fda04ca224ce1f0e123dfc3b48d2c87cf29e45048a75192a275c70685a30bfe0f9c82187dd1e8d0e7e79980f7115a29d453c8c9514122a3433d85850a3210c424a83ff0ac22a2a007c877050e003c3a080f7150a0e7c46a82ad08922dca254c74118391126a378dbb1c610e7e07b800f150a00441438e5f1f7e215442b8a8d1f562a52143c74122b9095e5428f351f7d003e43a800e83fb01bc3dc400f8e8221dc43980f70f5a55bc1b3800f1a1e1b8436f83ff057a0adc02882fd26a2224c8ad88691cbe16842dc8e191c622a645388a75032f275c2b38a8a801f1d043d6956f003e003c20b86dd0ee21d0443b8873203a2a1400880f7112607348ad877d10d214fc2dc946f152a2a647848a7f0e322eda007c8770e821eb4439815703fa55bc1b393df2a9e4c54143915d073e4d4409c80af150a117c72f819715323ccc7188a7115222ff45458a870952003a0cbc0110e8216e477c8fab0892065c3178257006611d69768c5e801f2a3453f8a83001e2a3a0e0c14505da0cfc6cf81c1079e299c3c8828f051a25dc23a91aa9f270214a704f5b94ce28649e1479d8f3a40445e58f4fa7be553a791d12b0cc2449a78bc2fd11c93b56853809f1b8a0c0a757c10126463b5a756c5b31b8a392cb9641598b664dd42cd810102b1122e2458a229d53054c09b4e69917223847df4e6785364ceca884e498e6a37ca707c8c306f6363c0cf8a7b153a23fc7dc4dd39dd61fb26e6c33f0bee192c6b34db19d5e201a68dc031005a19b2216c53911ba1d1c2e080111d52126c1fb8e711b6210b46db8f3b1a3536c62e08bd89aeb34f44dd463fa92a0064510863f169135be42c88bb0702028c65188ae9abf238475e4d5185fe3ae268bcbeb14ae239418083db8022125a07ac8d505fa0d7c1ed83e301ea45f408c4cd78606308a652c2f7238656ac223939f26d60b6c16e8ca5006532ae82589e1180634aa648c5bf277d321e58b8b43164e373459d4c799676213c5614c3d8eea39ba608c6e102623ef20a3c147152d2fbe4728bec97a322e460f93f8976301445e84ba9985644aa57ecb4d0f7e2d2a4ccc5ed28d522865a28aad16aa2d4456f8ac70a9a1dcc357885f07ad226661e84f70732394a409c5bd21cd1fd610c887e8c2f185c5b3441f908e2c34a378ae32a1e107a256cae715ca51bc6af8ae286df16dc967859b0cbe146a1aec72906dd0bd623980191a0221d4a538cd706ba0bd45348d971cd212b23f7c7290db912b654c8a9715123f2c53f42f58b6621f454285b7110203dc2dc888b110e0c9c3b888792c1e54d4a4382f5262a12b484686dc8b3f1dd47e543cd951e0d7423985b301ee16dc2dc85a11512167c1ff93cd1ad62a645458a7f1a8e2a4c3918a051406316c4eb8c2b152e449c445888700a20c9c3b886dd262a1ca443d83cc8cc301443f7459f81ee2a2c2a385611806280c497450f8a4e49ea1aec5b715210bd617b82f5005e0204a3c42f585ee037c72982f5273e4dac01942f585ee21f4018866108aa167c71e937f05ea388c28785e903724a7c1ae931485eb0bdc43e8e9f05ea1ca45cb944888e716cc2db847315211fbe19393148f571efc8ee44f786be13dc15b470b950a04e40ee8a808d571c5c6c08d6f1abd194e15d815f0ea60ae22cac05d0002518224bc4230e8216fc24d84970a0a31e22c9cbef089a126416b88130e1513961798c830e9a12e643c8250888b3ef437086dd0262202c6d043d1852232aa1b2ce1706ca385c0af82bd1c2e057c3148c350ae61b8a1a2c5f106890f2e54f8ad712962b52183c0210f56))))) (q (q (q (ReplayFast.packedGroup 6 0x3dc9c18a8505e6474c92c867306ea36b443d948686e317040078089292a26cc5b3913305e6474c1b88a8524b219cc1ba887b24350dc65b092530862165a184c1b1066210ec325840b169d02264dc8088848f22ec205878527b2221a0dcc785110e29845fe8a6713ae22b445882410f8a039c5ba89c301de130c09ec407095503beb3d8569007240e2044c0ef0111046e6dc9327082e18f408d840b169103be17e88d5019f03d4053c35f09ee0adc729802d26fd02260078e49001e07346f982fd1a96022400781cd294e03dc0538a7514e6275c64a8c2b019e1eec3f18111153203bc9f994110f0a221cb0b962081df0bf443785a110f203ba088d39f1d3d03beb9094a701ee38c454c80ef00a2553c1938d67153503beb908e1914e630ac53a89d701ee15945508b351652438459640cf85fa21bc2d08d4b039a03dc3828707086211dc23e9259194a082c43c8e3100a2386478097210b0a159459340a785fa21bc2d081cd1a9603dc05387bb0e0a1c1c218847708fa4964652820b10f238c40288f012e4221ec4588a852c0a0e1c6498ada814f033c43c8f008113407400781cd294e0bf40448c1f00223ccc053887d150a044431b941101de29cc5c2806b1ae63a7ca5b84ff273e0ef40dc8bdb08960adc91e929b091217a2088cf3301124074a5380cf14e62a6c077ca311856521c80e82fd01ee2de49a38887064e5974b1094ed2a9e2ef4920885700a20c243b1871f23762a9a067c8ad116638c4066c3751d3d029e00780891e66521c80e94a701ee38647809721153611b44438a6714c2275c5fe8565115a01447188d730415022600c8f011c5e03dca4384df1b7206c4b9085a317862d845b68b4f02522d9a007c741001e010404480a705fa3aec06780cd01de04447809721153603dc1b841118b8247ca077c8b9027a529a066c041014e0bf475d80cf1c321d04a26800f0112407407b843f214e0334a5397211e663c047188e1f115a10c423b8a7514e6586c64a8c2b0b0a221c5a140cf8e82029c02082fd289a3aec0078089203a006443e843f214e2a140668e1f086211dcb0d8a9b1c62033c54889351515033e07b8b4115b656fc1c38c72819b1d0417e91cd02be04443958ca509c21ed2053c00f0112004402080f7014e006443e80cf087e2a14a5380ee814f003c04480110082033412380cf153610fc780972108da0ee40538f4288db03dc5998b311e8a39fa053c00f0112004412380cf019a2a6c80e85f7014e11260568a8c887f23848b243b9a03a3c0405388ac848f003c54d800f0082091c4709721019a02241dc8ebb05ee51bc80e80a7279a22b220bcb4d0c7a2d5a053c0f7014d0ee607b8f0106e350a4053ca731856029a123c0cd001e022480e80410e8203dc15684a91536091c5608ac526022b0c55c85f708f1091e54c8a831c3203dc099c28901c903360448041001e1d0407b88b9294e0ab425491651c321644b188ab716da2b445b58ff715d10226007874111da022402080cd001e1d0407b837100da21ec28640ef9e6a03ba044c041019a58c404440cd8e820bf4a268133019a1b7c36e815f0842105c5e58f4f004504ce3a082fd289a429c0998e1f088e11dc3ce872a82671d0417e91cd02be372c85381110e56329423e94f90fc63dfa088c74105fa513421084171796008c9ef9314811301043a080f701120444156806d11c221ec12b411180821d0407b8dc91c620274077cfbf1cd24592044c87b150a54e43a082ad05ee39a475d8e2e8083003c3a080f7292a004402083df011216e425488e508da03bc03680cd00320dc436f887b0272294c24a8a8515320ee4b088fc70f76044455e8acb10aa383a088c1dd033e21549ec40ef801e02240208ebb06060044a4a901d019e00640888a9b05822a64099843f01de2c0c1238b2e887f2c1c1238b4882672c3c1238b6281df17dc07b87751b02299c5308d3917fa04cc5518b0d10aa1c643e680ee8267091c54a411195a22af454e8acf15822b149808acd15964bf47229080811301041ef800f292a03dc088901d026621f479a8a9b01122b3c5608ac3158a4c0456689a3073f328c97e408981ee2a340448b33169a37345884089950e0cfc1cf8b31165202244d1439f873e29845fe80ad151d0e7e19f80a322562d2a099d01d292a2a142868a991d820deca8a8e0f10ae2b0c5548ce3167d044643c8041001e525407b887b150a143454c8ec106f604445779501033e2b142fb864b2575044642b8f4515862cdc55485f715d902265398c2b11d10106008800f292a1d0407b81f70eda010480e8089003221f40678a8526a238c471a8a7314f630ac47f8a99150e2a6c1978e89075e099c559408980821d0400781f7002203dc04480cf02660444a3793cf0c7e2d32099d46f279e52545998aa7165e1c645104111a8de4f3ca4a85f71f3a2a62067c7411cf102260078a9b001e52543a081f7153238c40088041011219bc80e845f01ee033c1fc80a5115e29cc53b8c2b1b2e04445558b37169619443ba8b0704ce362440241118c9617dc6c08b3e814b198c05240cf8082003ca4a874103ee38c4b228a7318562a1c067811110c217ac53d88ff14ee365c00880890b8240743b680f704ce1dd474493e317f2201419386390ed60e0428c843f07661264083844b09e219b415f80fd005a) (ReplayFast.packedGroup 6 0x2a2c03b88e100a600644ba8c2b1806285c425828b053602dc91281bd045e0ccc43885a10b8216dc6b58a9915122a342a4854510ae34ac53f84090ace27c430587211fc6015c86643338e5e2a620dec07700a600644ba80b711c2358205bc2e506020bdc5ea844b02722a4c39486e1087e1262029c05300ef0094543405380a630ac601833510962204199972100ee223c6bb88bd1d4e4fec2a3872f037a1b0405b8c2f10ae3f5c59c844d0f450cce029897511c20ccc172830105ee2f5409c844b15261ca4370916509332efc00595ae88972e6c53f43339856014c4709225152608bc13fcf4d153108be45d95a680a7014c547407791025c8403b405380a62a2c6158335225622ec54c81bd866a30ac89588b90a8e17dc5498c2b066a212c447877112ea300c39d86dd0dbe0ffc09c85611bb616841728870817f215454c946f16b61d74586405380a62a5205bc77b0f1e1e444c58975066a0a2c75089070d621b1404981e9066624da029c02518560cd4425828b0816215435689f11c3220842ed8b29169a014c30a916308e616dc03bd3411aed014e4ba8a17028a1c542af82aa804b262c615884b051622fc5d7837b251e1dc4a0f8c8b03ae009402986c1185e112c0de8077165e006442a86ad09322ca203bcc2b175e014c3608c2f10f2212c615928f175e1dc44c5837b283e075c01280530d8230bc0de8c8b075201dc360897510960a2c14d830514ba59c42e688551e2901de01288bf10960c143a480b700ee23745fb40b78e92380a03bc0250e92212c615928f175e1dc44c5837b283e075c02986c1185e06f445f83a9110238bc7808cb120d229d464a807726e6263c54a8a890b4248ac5474077917e014c615928f13160dec64580b7175e134ca0f884b051641144ba833500ee0b945ea919f1212048cb524077917e41a453d88ff14ea32546158baf13160deca0f80530d8230bc22583351a064a3c64580b709a6212c145904512ea21bc2d0956b1522417405f8077045d06f645f83a911020c1439787d90caa3f5c3b7887907f63f1c28580210f2e1354122882504fe23744a081bd2e421c4452f84568897155c43c8c2b066a22044744053804a1fc4615928f13160dec64580b7175e134c3b8884b051622fc8228975066a22040298bd5054e244409c8a370f261d3c6178fe90896155c2ae801925221daa225cc2b175e00943f8884b0516262c1bd88bf208a4a3c2698c8b016e25d40298911146e1e4c3a78c2f0ee22f5409c8fe9283e1d5c4a681230296066c00d89f9066a0a9c02885eb089621547178ddf165d112e615928f13160dec64580b7175e134c45f884b051600144f8866f0b9a1832029c3a905360f7c615928f175e009422582e70fe2262c1bd8c8b016e134ca0f884b051622fc8228335150624445458a930f9628dc4848ded0f26215c0f280530eae15444a3444b85ce30ac890948f15062a4c54888dd23fd0096615928f13160dec64580b7175e134ca0f884b051622fc82283a912ea0cd414d844b007224444868909129a25a449589391532283c2608ddb05ca0174777855d013600944a189f110ae0f7c54684731d722a4a260c12302964a3c05b837b117e2a640518f9b007a266c01287c717fa026c2e48cea8897212c15382ab05da048c54c8911141e112a259d1630e920c0413e85bf1cad12662e689f08887008400e863287db0fb42eb904b09863cdc27a8413135e110a24ac771110d12262b9856d0ca511f628f863b0cf511e636e85010f6911b645191ad00ce30d2220c44109ea13ec2eb444b929a052a20bd45d1096501a207d5392a2103be11289ea804f0224007802711ca03bc80b8df281df022400780ef1c9207da077ce3101de009c78097210112525400780f7153604f443d83b9a03a521c5bc92c9176904f6b3b8ca31d9503be044802711ca003c00c8735202e07dc54c80ef011b21e480e4027953204f480e8879027a1f1480e808d001e32a4044873503ee38c4337949508be2a1c54d802701ee2a341dc8a7314ee30ac6cb8a930f0a4bf425985ef2dc90ee6547864b10f63b2a013cb03166a2a9c5938b29165a2b640138381229104f6046800f1952022439a81f71c62525454d80ef036604f454341b3915a0294457413d94e629dc6158d9715261e1471c84b281df525454d876d1c6221f454293512e7229cc53d8c2b11fe2a1c77e832f2c0d02363378089292a003c22f80f70032162426f80ef153204f41dc88ad14ea29cc53b8d39185627bc6cb840f156e2d845a78b6703665ab41338d2f02e6201c3c3878909de14a44e689cf122a2e4c2fc808d0351103e07b922912b2091c5a38b5b155e523431285f70e320f944038cd30bad0ee642a89b315622d6c133871f0f0a4e3c123413d89be03dc3df86170f8a1f0431693d915622d245ad871f0f0a091c6cc8a6914c2365c4d28dcf0bb213040dc8529107227348fc89c1027903be0778a9882e705cc3ea838314490dc63c791f71ee903be31b800f09be02242c480190cde525422f80f706120dc41dc93d915622d245ad871f0c9e19343c2824714ce29a453089d71b2e26946978dcf0f8e24545ba89cd0a52103c2608f0f0c5a03ba1dcc00f09be02242c48019292a21543e0840b168e2abc2fb871907720f041c082eb02ea22bc4678a75108234e4a4e43b98b12)) (q (ReplayFast.packedGroup 6 0xcf4b4949079586153456248eda8562a6246cc8d9153123a603f888116ca1ab43f548d98f8223045a948cf9cf62cba0f6c1ed1679218654d96310df3066ca2586f8905f003c6f9482197a62e1c67347ed93e6299c53a85d90bae3b1c68247eb96be01fc5b047dd85d6339a258c7c1118612c4554817505d6233c7cc88ae8963230c25887cd91861f040ba82eb1c424d5c98b8a75130634e467944b195562a942588aa68f8f2d6c5858aaf194e2b2220fc41f16b51e8ea878b0d15622d2488d91488f3b2ac42058aae8df33a0c30bc175115a29d469c86f928022a32184c1b10c960c245a6457396ce15cc30b923f1b4e5ab23cbcab511762ada3cac40f15091e4e584864316091dee7df876bac722a6a375cd45153104a62d18128887b1cec203c7b118750dc664b864b0bee02b44588e63048237dc47a89c906e2324c8258cab13c2076e20381da86e31ab432585f70dd610f41b884ab1b32175c3c889e714d643e23b4cac315522c145a1882f15b51d8e5648ae12a9a2c2c5578c1316c1107e5658ab1083e2d9a3abc2df1ada0b6a2ddd31f0b764c1a395d31f20911a3e347956c8d8b2f6c6b686728d1f01fc54c88c3150d19b603f95068cc74fc458d428395ba2b8456f8a9f05062b5a328ceb329bd18fe68a863d15f918ee07e83248c730c9407c859a858b210c3218c6b058a161a319c2411c56409a0dcc5f70a8e1e146cc888714c22ff44d28d2703721762140c3e304460a02317c15f09121b8a312c7351b9118361798c2124e9182e832815b1c2d090e46e806108b656b443d82428c0f22f42f88e6f1116175c2ec8213098e02d48d0429385263a12185c5d9061622c22f7c189272e0bc494945db81ee2d9c3b595028b9b0e04afe92e9161517264568a732e4238647998a8315362a2c14490eb152516d68708a928b2b009453945839e362a322b9c583168501ae5c2806b115915b664c8ad68a6b14d4574422984522982265ce1915062a1c1449493117e0cfc9318981185625d44f88889233e2a4a199c55f0996283c199455fabd6221a2aec1b310fa5ce229fc6e107ee2efa29cd0e1163914d69468ae08a534b74b3983f4857b0d942bd84251ed60af228bc15d056d144e1af943e8a1b151c67f40099a1e4c543398c3902620654341944f04960c9443e80c7001113ee17991cc89df237c7a64415882a15d21b7c45306dd13861af8c0489af1e5484f87d910f21dbc26b930b1fad09a6863826886870d0c2fe85fb12210d0e445888706861e3c48844d591a621aa269c6dd0dbe10940a8815b0fd6008a260ca1514c21b2c4448139064e505a259c15102b6473a24cc74326890e2e2da8cfa86672cb42fb8b4683db1ab459d4141904a209c38387050a6614e4af09255032502deaf782be80ef216c586405386023ae2012c053016e01dc24f88e10b7a05045f6802511020a6c1828ebd2c62103a0a0c141016e01dc4708053093e00942de8975053621b41808cf510b24cec45d924f16bd050605b807711c2014c2de8c40804b014c05b8025028207b41558b0a83db02dc0298db7004a0504586885511ba16f44ba833510960a2c35689f103da2a8c5cd82e91ede2b520f6c8dd0b7a0a6c3a491e11e76524c58282a70a9a014485e8b06828302dc0298db70b7a262c4ba833510960a2c14d849f22c651bc1088bd5054e04e402890bd14fe2e6c1558b4703da33d471b83870282507a155c5bd17b107b635b8fc916b656b45b1414192ea212c24f85bd22c608441538039016604ec02881391b6e51bc615814111de12fc2fd8965111e1dc43c0803d046e08ec164898314ea22dc7b085bd217a127c1988c2926f207b40ac42118536081e21b8a7e816f2a4405b8c2b117a499c3b882110e76081c09c86de840f02dc1088c2b10960cd445e888b0bd6499c3b88053004a25d41458ddb05560144103873b05ca308c52b829b0af615dc21285a106660f7ca498b05160249143218b0d0872162a199c73b11be1d747218e3104fa0012103c0b70422014c19a884b12ea0a2c15586c1185622f4445926709a63a645fd87f10aae262c8d09045040e0e2c7ee8318842330ac4258335117a222c2f5926709a61dc474c8bfb016e1fc40298025131625d41458c2f0e9e0ccc5858b4711be4684108904505560e1c0288ae10af602841564333985622f49338c2f0e9e212c19a888b09a63a645fd80b700a600944908333160e24444798969125a126409c814509662aaa24cc557131625d419a884b051616541554333985622f493380c190f230ba05bcc2b016e08bc54c40b79856212c19a8881294e222c2f5926709a61dc4029855712ea0a2c05b833316a62d445ab88551a2e3f140028b1b0e8602a436f8b3902720aac02880c10aee259c2d08fde866702dc1998a99066a212c44094a718562fec0298e89093242cc5a444999102345ca53884b10aa00143a180a90d2221e45908ccd167d0cce615884b066a2204a538bfb1a0e2d1a05bca9115262a640298335109625d46158881294e499c3b887290dbe04e414582ab1116181c269855713163a247e2905311e62584496859480a730ac05b8053152206f630088bd1aed014e05b807700a630ac19a88811d4e2cac0de86c110f24d1a0decc2b10960cd49338771003225d459687290dbe04e46ed82e5244a237c43c8af0816f) (ReplayFast.packedGroup 6 0x1cfc07b4afd96b2212c5634add953620c4a964ad1806200b4b294ac5956e212c54e4aa19062529c4564a71959e213c3f54a07955e213c54e424d9e76189c1268c2292832b144278b46913b149c5038d0c90cb29dc6cb8d0d15311e6e5a8884f158d1d9e570884f157114be4608e2688ff355c5438a8f14fe05ac0b8909d04ce1c1c19587bb17be36c2126c8d50605068e07b8bcb084a1b8415a857a82b71d9c0d1870f093a03dc0ad82bd086621dc212841d10e63dac61d8c7d08fe2194297415b8ece068c38780f7049a056c2df8beb20c22274305415b8346093407b86270e1e5cac544815b07762a320adc0f703461c3cb958ad1150a1d9c12695c31cbe20c44a0807f02b61e6c80e8d8f151229e45048a73131629d464a862710ea3c04009883514e22b7417c8a951a525784b44415b95a22a8407b81a30e1e5cac3b3824d2b86397c4a0862700fe20d4418887310ea225436f86dd203a3c040ad8151084a1074456802314ea29cc53c958d192a262c5048577151216844328a7115ba489c54a4add8e2e33dc5a04ad190ee068a550c0f703461c3cb958767049a570c72f89410c4e01fc418887510e647fc780964514e629e44c58a0910ee29c672f8a8526a22a345408a9115322a24a798a8f0b9e43ca4a0d5c3150d093607b81a30e1e5cac03f8767106209341d48bf511aa21cc8a18beb1e764074172944b13660e540b58877150a2a64460806b14ea260c9438f950e462a7a126c0f703461c3cb95807f0ece20c40088497289623bc439901d10ea25041269225184622e478088ad14f623fc43b8a5d950a0dec12e424d80fe21cc80e80f72e56004424b83df10620c0c12685b3072a30440c782d7083a15c443b94db150a397c0458b88849b03dcb95883110d2397c43b8893112a2a1436f8577027201446c78329049925064a08aa28ecf21443b381a2946f28dc38f8b82946f2ad438a8b648ecf03dc03f8a930ece16fc512ca890e3a2a623b3c70f00fe30043b34a0f95521c7c5a041a39536068ca7849f988a63de20d1c1a311061daa40fc30114ae004c75e86db29a24a720d1ca9b10961c3c24e80f7034616842df85bd0b66207c46589b3289623bc4e789eb135e2aa24f5c2fd289a307c07b88351062190c5058a75192a16142c3843100de3de470f94dd182a0ef48f249cf81ee0bf480e8ef1190926be58b87231681232e5f18a80903f03dc0d185bd0b7e2a6c425881f27f2273c4658ac7155a027c4d749cf96022af44f58aa2903f03dc0d185bf1536212c40f8a7f139e2c0455e89eb8e36027c58649cf81ee212c2d085bf0b7a16cc53f8a810e1e20d404f89c3135e190c4b387f3192a29d44e6cedb139321ec0d54967813e03dc179944d0d06475498294dd12ce0ae24d7c9af1635270e58b871b1679259e179809f23aa01bc07b88351062190c2c38c9514ea41a4542835586aa10f240fc81f14fd250658087231621207e07b85bf0c672a243918a9883471c3c319881f17b203dc54d884b128223bc212841d151229fc07b870f10de364c6d98c8317b2309c172886911721c8c9a18b1115ce141454281a3203a380464241a395ce20dca2b8af514f6068c47f8ef68a0b03dc41b8d1900ce53746428023203a1414aaf481f903e259c54c8a8913731c8c53f49b396362ab43918b5692cf2a6c40f884b1502027c4b38b1b155a26be38d8b5292cf03dc54d884b103e250420e8a810e1e21a445c88df190621bc04f80f705ca20c421e80670aee548c9cd80cb02ae536c037894d14ea259ca878c191691259e387886f05ca320c4a68a7510d222e441b8a8312ce04bc64d8aa292cf1c6c0ba8b1912862c024a6c983129a2a0c41b8831059a4cfc4cb494d906e20c4a8782cb15c5250e9198d3d21d92506387886f10d225042038a9d157e111438d8aca880f03dc6df840692831c3c07b86e111de0acc2bc48ef953a2afc3918ace903f1c3c319422385e24a720b2c22302c91e0e16b94da8f030074b6a821f17811cfe2df86328db705748e482ff1b2215c415d42f18e7e0bc49a2469dae52510231fc093063518ce65b80f6886710cc15ec0f706ca0af22a0c0f7084a008400f8f268a0b05ac57a447f81ee0d9423f45038b8a20c431e863f115913a665a8bb9259a00ca23fc2bd114501c6251883503be33c42e78070857b30d407b8067057901c641b89091eee0c6c0f181e5122a01c4473443381ee0d942ba857b00ce30ec371815f02ae0ad401194dd114613a47bc881f08fe1a742828540857b0af436d857a87ab184421984bb0a0600bc35086a307aa4c0a219c61118a10af603382bc868b30bc44343218f061e0448442c38d1a3ca2126cc25054503ee22a845301f6537403382a902ae093437086e3005a1c048088739064259f207dc45508a60b0c07d87292b6503ee97680fb29b50b0e22a83a104990aa6a6e8571049a03fc0818598849b00cc630824d0e7104962ab85bf15122a4445e85f11096169c09289e1192a30ac5028a7511160d1493c41258512212c2f885a7126e22f42a68433086a451c322812514e629e46158a091d320d147e08ffe824b01cc45e884b051231ac1208633058624644bb892b11de04946be82a9068e0172319c8bd140a18ca49bc8bd0a9a47bc4f88947071e280c5398632925b345c007492194ea275c78f8f46867b))) (q (q (ReplayFast.packedGroup 6 0x2d3c3b38a71168e250421b8527070e230425184a70a5e2bd460b87790eb205b44c5863e867721dc542815905620a140ab80f70b6620dcb9685ad17524c8c6ef9231112a3084172833b011e2a644608adf155a0af45a9433b81ee055c0ac824d05620a143a685b32e5a16b45d493231bbe2254885889b246245e443b887507b60e9c2438259075230840378a8510e6056c5148505152a0b9407b8837067629145fb89831e0a2b9219dd01d0676201a282c0f702ae05642d9972d0b5a2ea4991923115210cee172901d06763e347c38aa5057b0e1c138415982ae03dc2d9849d02b21414439887706ca0af42198ddf18fa1ca42034505850a03dc2d9850511723154a4a450582ae1414541494d8b662532282c2b114fe0564158828502ae03dc2d988371532276c873876d150e0e042828f2d1529141607b85b31c0245cc0af8021093a27e43948c850a0a31fa4edc0f70b661bdc54a894da1523c5c5f646f79532056c41987c11a92289c53b8b8515422a1443e93cc8cf301bc795863724bd101e5ee85ac87970e1c542415981ee16cc0ac9185160d0db6592884716390b5e7638e1d1e090aa65ac884716a1056607b8159184222e4142814f056220c4472887310ea21dc80e8b1882b32c1c17e80f7050a053c158815710e621d443b935102b22d445848b57155a2d142668b5482b3055c14282b101ee053c17282fd2a0e21cc80e8877150a4d44418973914ee365c1b6816b14e628c453a898310ea22040ac82a908aa114c2d983cb1e0a01bc2cc8669005a263416b82b329ba04dc0eb8a99152e2ef44298aae86db20dc57a83cb15210aa60ab8159086203dc142814f0562056c3a68c231e760b9417e88b9055221cc43a88770cf228a2158c0f70b660ac48e488830c4e0a146f942d781ee16cc6ef8b9b0af1061e7c58183030e434c01992ed178d0ac607b86270ed50a1603f80f7050a05343b5428580fe0a1458342a9956e2ba40ad8837106620c45b081750dee28ac4c382c9055221ecafe884723d50aa64ed88472ab1056607b85b30b3605647578596850b055c03f8b670eda03dc2d982ab0e763b5472f876b087a101c03393db0b5a01bc1428a9f154604bc4a68a7519350a163b6883703df2a1c5488a83152a2db4547415781ee16cc60a8c1902ae1cec641876a82af07bc60c8c15050a1dac07b82f7184616cc24e8c130ca6019c04081190d3a10942ba84e70dc6055c15a94d71ef2113c9cf80330ce60914243428598321dac60c81ef01ee16cc89841ef983203dc2d98c150f960aac3fc8e7d292a07bc6ef91b720b64c0c21286870d461974019828515ba0bcca6e82a921250a1601985b3073607cc179909329b907ce019839b21220a14ac680d303e60c92142c36d025a34fc22c41ef982a306415880f7055616cc3fc94950bd64c7c31086850c2218745e380f9050a21fc1b5812d0af21074a6b81552abe07bc0c782d705b20c94193879f1536056c4259301111a5204565479f96d6212c566436b85e6057c8e8428581ee16cc3e5879f050a0bcc31742858f3e21ec07b812d06d615e420e94d702aa0a12158c0f70b6639f43fc82ab17da317479d8c2105625cb4665931f083a1b642d68cc705ae557c09b81f110fd306607b85b300fe4ff460c861f11a639f41584c1990ee2a1403f8873203a03dc2d993fd110230543e586c12a0e235c53f8853950e056c07b85571062384c1338a7714f6365c47f8d2f100e42c44298c191f0e2d5260cc4c71062384c5398a3113160dec41b81df0eb20c4c196801a982b03dc2d98831160e01fc439887510ee189c9fe814f203a541c58cca99150a30545908aa5163a2c645809603099930565488a7f17ce2a1a609c59917b630e42cd8103258d30162de88dd18b92fe6321877f1c1207ea574cae1108e2ba25fbca45148234e45fe806897bf168407b8b1703423e9c6f24bd5a9ae47525e0d4dd0d064c125dac84b159a2b2c41b807d266d2ea6b9a85ac9737138c86b81588e7f2c1c39d873f0026088c53f4ab7956e211c5574b6791be03dc7ec8e4b1d5a3ceca728425083a552a5b0cb5b108e2d9a52cc32f14b12d2e55e8ebf15851f1e3b38249109e1f1a489cb4b161517ce542956906f62d2a11bc5f317b5025e0ad8837106620c453a8a731a72262c37a86f306260c5427a83ef046e049c04b8fb28fa716041d146718ce209c613894c68e632d6c59d8f4b16c22c7233cd507150a40744188679144e29dc45688af1c26385431e8b088cf3541c4188a95150a03dc2d9901d10661bcc37a843102d6165c2cd8637020201bcb05866914ea39044c186732cfe4d443b694772b06284c828467196b6213c56545f38ce6361407f8f9280e3056c780942914ea34e4a128b8314ee365c7f38a73146227bc4c58c9514f220dc41a883310621cc4a3388031a1a200425384a50be65b343b089090ce233c458b81e511ce025433c807120e2244a346c8331062149c8278c65167a2cfc3e9868c970720cc41895cf16710f6e3349732850f189c03f828707b50f2e1e58ae68d1b042c084868c8c171d143148c350c152de63e08ebe96db05d44a140ed804203b25b0c83510663cba5a7cb1d109e2afa5a6cfa31697213c55e4b498ee62a4a5a3cacd109e2d725a1c8c111592cdea6e8576966b149c5444b138e522c1ea788a9a8e7f) (ReplayFast.packedGroup 6 0x10e4250407182b201fc54c807102b221dc542837b02b501c60ac807101ee20544398877150a058c543415b82b603dc038881502b221cc4188a9714262a4a0adc07101ee20540ac887310ea21dc428967305362a140b1807f203a117c0ad8557106e20c45578aab15662a8c3b984a70946384c1bd8a7514e628644c58a3103be2ef40f28093062a0cb40a4801b0d9a26b45e4416380fe220407b85bf106e4ff446a9185181a3d44478876714e22d1c1728a07070e19c20acc0f700e2205458341578e76232a04bc8c7113901c60ab849d01ee20c40ac816d05e601c46fe9719012e1ca40b1887310ea21dc80e8d7314ca53746c2870107fa15c443693fd1172234c58c416380e22c4c04b410381e60b7204bc15900e25c640b68dfd05e6055c07b8c830efa35cc2de809711ca3bc40818163041630ec8da81a282c703dc2b781a3160d040e6b997191bfa0bcc24e80f72a9e50fc2b894dd07fa3614228819128f24e7c019937f01e60f6204bc15902da1df445c80f7190616f42d0815700e235cc6fe82f3093a20d4418887310ea225c80e8f01057222b42b894dd14ea0ff464a8431085501c60ac816d05e6055c0ad849d01ee20d4418809719061df42d085bd1172040c03f887310ea21dc0e68897203a3c04542960b0572501453a85711a7210cca1294f5152e1dcc038410382b205b404b877d117203dc64185bd0b420bcc0ab815b020651340b188830d0647544729305289e3bc434e82b91876139c0d1416382b205b4179809702b6055c64185a101ee16f43be88b90206513424e906f05e210f403391d5057201bc8b080d7036a2a540b18b171636259c58041b58c6e17a47804163951a1df445c8c830b4220d441988310b0e07ec64a816b14ea47a43394103906a20cc0b182a916c22fe41b6409782b205b4179815702b620d441981c50392025c39d874902c60aa45b0864306da169c0fd816b046d025e0e481c502b205b4179815702b603dc41a8833294e025c43c887d00c6407411c9407036a18dc33385e11542220cb4d82511c0e15ec53a8a770b42040c708939f1a72365ca028ee717061dd4a6e8d0d010a393458f4097839207140ab815b03fe2a6c04b821504362c8c3e08b1e84372a3454c8ccd1529025e0ab81c9038a529c0ad81ff15363c045508a7514f234e45048b830d2217c404b8b3d163e3ce42d39170812f29d469c815902da0bcc0ab815b106620c437a816b0ce62f6c6c2875706ea513c98a8327063a025c54241ffa94e20cc41881630552440c5b083f50ae61f0465641c9838a05640b682f302ae03dc2de87f9180a21b4a4a81ff043605b444181c88437056c4188bd70ae507fe43c81fe839303dc2de816d1c02056460287f9038a0bcc0ab849d0e9a1394329917300420dac0af820d10fe343c8e5841d0912086ca6e876f1dd616046e985090fa6381c9ee41c582b205b417980f7038a16f460541c582ae21d47808877150a01fc439901d02b205b4179815b106a20cc41881711cbe582c53a8c951a722a5437a816b17b636143ab806f289e4c5444b8c5d0b4207245ef417180fe0bcc28988d501ea071444c416d82b21dac0b6817105860a1454442c380fe03dc2de87f911a6187c860886d0aea0be43a685410daa3352142c17102da1dac03f8873203a21dc43a815902ae056c41a8f0128ba213c14293fd0b421cc4a028a9127fa168446a82f700fe21cc80e815b01ee20c45a188c10a4e29dc53c8d971412343440386810ee2096408383e3181e0d8421283590dc604c43ab4285909e2a144188e5f2c1629d453d8d3911fe53d4a12874314b905c60b6876b10ee2a1403f8873203a21d40ac815702b603dc418972b17ea3c04a2e8e5f2c1629d453b8a791a72365c5048b8329ea2a2454c868d1712173c547416d82b25c645448a7f02b21dac439887510ee05b4542807f203a22040ab81710d821ca45fa88d71cbe214a0b8c79b14e231e45a38b492bed05b63738a8500fe407444080f7106216f43fc88d32e5625ec5f68b4d14e2281c2f9842f1c263e84858415982ae2a34541815902b603dc4188a9102da16f43b58a9b160e38048738883055645cc5438a7f0eda2a640b8887910fa2a5c9738a8482e30e040ab815b01ee20dc54787cd1f762a540b587292d423e420b6c0f7106e20c403f887310ea21dc80e8a85070e2a4454b8a8f0b7a234cb9584a5094e192c43688b705ca29d44c18f051aae2eac03a8073152a1cdc53f816d02e22dda0acca8315120a1433782c302b22a6a161c5a70c86056c41a883100fe21cc43a8877203a2a141c388b714ea29cc53b8a79192a28c46cb8a09086a191454b8a99151e128c29388c103be42841618680850b055c5464159850a1dac0ac8a91151220dc41a8643160e220c1d3876d013e0cec543873f231e27a44c390ec874f056c41888830eda29fc5438a991a261bdc1c08c9f152e2a5453a8a7b10f621e4394898311fe11fc5424285908e1dac0ac8dab160e2a440ab8a8d11060bf424e88350c860a1453a8c9506761ca485389cf0b4227aa19dc7f30563169c5444285941632bc04e901c82b32a6c42388bd117e0564a538e5f24e22d420acc8b901ee16f487388691b6a52520abc1590ed60564158828502ae03dc2d9815b106e2204439887510ee093480e8a8506761ca4503814f0f36)) (q (ReplayFast.packedGroup 6 0x154c14884e1197a2b6456b940d027201442174227902621d48748e191b961c3c87385a106be0bf4360887311a601fc289857b0c1e1d3427b8d730d32089c46d457b8d8215ea2a9c70f0b421b042a9857b962e402cb8b8b268aa738c438780f700fe4074542864b152e1abc6b5857a88231b0443a8a8f10e62a14469807f08225cac0a7861f0b7a127c387857510da4ab4718857707fe0b941808051150201fc80e884f0aa6153432587a10af71b0452592cb070e50322a9c84f167e2d0455481451f9a1fa2208c6c110ea2a3c03f8873203a2a1446980f70aa62ccc5608b31162a39d438e828b0d5e15542088e190b6e3b0c43695850602592c3658a1517fa110445b44118aaa21cc59886af00fe2ccc07b88d3082227c45538a23060230cc43685b716f5155642c8f451d862b622a9c0f710ea2a3c439807f0a8e2a0454b8a991ad6289414586af0ee6292c42b8859151a12367618a8286371df455d43198ee22a1404983190eb2078c82685dd0c9e19342fc8b9486332a14469831906360c9c9a8901b1a1d1216469972b0c3e16f445186d50ae9106e54d85c12c7a1d2c53f8a9b00fe2a6403f88730b8206bc9fe8d872c7a1d2c3a08de308362d8c5878b4710aa230c43b95e8883717049fe8d872c7a1d04242841b05162932242c7bf15922af446190e488371efc2e093fd2c7a1d046f1841b161a2d6c4618d8c88371efc2e093fd1b0e58f43a587410e1e21d4547845f00fe215411f8b0b118621dc5428851033d08fe3b987e9082228542a685530aaa2f4c5d98c7102de1d7c78e41af91a6170443682e52c7a1d2c3a08de310ea01fca37841b230a21cc80e848d035e21dc54292ad070e2b9c572940d15722b8454f8c9d1eae29220d7c07f1bc6170443a963d0e821d2c469886d05ca51bc20d918510e6123438781af16d22ad45738acf1f6e05d41448dd6835f01fc6f185c110ea58f43a0874b11a621b4172946f08364614439848d203a1c3c11f8ab315ca2d74566882102ea05144bf828912ae2bd43ff81ae847f1704b1e874b083608fc53f4441976624942e887aa847f01fc6f185c110ea58f43a0874b11a621b4172946f230a21cc246823f2a9a09c4570423f80fe378c2e088752c7a1d043a588d310da0b94a37918510e6123480e8deb0e1e2a3c22f8773090a2ae43f48145142a287c5fe8bd3176626944af88b718e208fc3d5875f0c96193c47a85d10b8e129c4da8440890b01fc6f185c110ea58f43a0874b11a621b4172946f230a21cc246848504e112365718b5b15622d945658b630512051442787e90822287c316897d1746430220dcde328de234c2e0886d05ca58f43a587410e1e21d4547807f10ee21cc5429351203a15ec24685810c6e161c20d8b5b15622d945098b6288374d442c3946f0b3a2da4b408ab508362b9a2ced35128de384c4618a75101e260c69c89fd2cfe10c4509859d00de41422c3cb0f16222b545868aa3052209c22c0c8b714ea260c69c8f492cfe1604ac18b0c8b03230c4078a1314fd15ee6f5854d0c9622dc53a8a73130634e45188a951e9259fca4e87ab0ee6560c03888c3176e296c54f45738c4a239480b45718d5a22e40ba8c41051227c43fe456f90fa121c01386be83b7215c4f08c95180629d469581db0ac9150e53989ef14ea275c2fc856501661762295cdf704822dd2243d719003110fe2d988df1d5a2e6c434441998ae24542954397a28a36f46a687350d11087e17b8011087e053c2d98c130102394c2a18597043e0e5c711939f0fc6599a10fc5b30102150c2cb895105ee308c5f8936b2db200cca6b8ee7083251045e58023043e121a2a1d3a5294a19ca251c5970b360404251443f887e45122a0cdfb1e0912de25b93910a8514c62df908289171ab42458d48869728145008c9517fa38a41a580ac8a0b332c613421d8b663804179917317aa1074106418d82aa5a7c10e813682ff3cec61186850cba197c10d8033049e063439c817f06050e2e1c58018808b1d04036804489cb0bdc3ae872d14be003a1bec74112020df4029892c89af092c8d144cf82620652251c0830a36538223fcb9b043511ee2d583dc889f1dc43f7443391be1d7475e8e311f7d09be394826e885f1034604901888571dd45198a671da6171c443440790be2a32055c09f29e202aa1feca5d15010efe0389564874f4fbc5484359902e3434552433b96364d7c5a9432d889e3942174c2f3010e301493a426d90aa1ab40a2884705120ba41528a49114e25d43c8826c863b211c3c28267226d0c1e4608a43148230ac5fe90531d222452142c5a9213509de330888a84a30f3489842459b9e26ac7f142379172237c63780890d7d086e8db84071bbd08562d991b71b7e18c20eacbfd193d019617e8ebb11be23543a1815d002653440ea861904ee36446d1806518c5082e3d380130331074642c847a8347237440a804081931cec648809f1fd2294c0d1887f019207140c78f8b09d24ea48aa40c9813e3fa45298161044a087c064839d1c15032639d80c909d2386a0ccc15d0e860bfc0e881d5048a133c8c38d0f033107fe01f807f050e01020f2cd39192a14c20efc7230ee642fc3f441c9a88e184c59f41c5a2b21b7a0dac7c10e2e53520d1c72709ad05b6815876f0dfe44ea00fc0f7003e109418390850af5056ea3a83be82b3) (q (ReplayFast.packedGroup 6 0x202c69640579a021cd4373804508be2a4445e88810aae180442483a71c62016409e802710fa1da43b18a99151e38642d190e10f0a299c9458bad126a015c63a40599c621b9c45e88810aae1804424805f0ed21d8cb7b85a30a8a21f454781db101a10c47eb8c2f068a4a2c5d68c7514ce015e02b89e31e41011602c825d03aa09747188a91058621f4547863d008a09f443d8319952222f430088490aae22041dc427d84ba38c45488557058621f4547863d00b201143a588bd11021804424916304fa237c2d08a630f76172212eca91058621f4547854700b2011430088490b720974a37831914ea29cc6158e0517ae458c5868ad516161ab42c6431984ba51bc54882c310fa2a3c31e8059117a22b447685b922c6097a131d57f22c606aa12ec2c310fa2a3c02c8a91110215cc12e82628587016454888bd0aae2a140128a7305863b8c31e8a8f1a020062161ca9100b2009453988bd074e3b8202cc0450aae2a4402c801910fa2a1468083a71e6638c4161805f15010b0e45e8601058615145418ee315260a448758a72858722f45a08adb16763b1c3c2905880b301143a58a91117a2a3c31e8059205e0c046a58e31058622b480e887b0c7a22f477142c394e630ac2da8a9880b31d2c4408a811a4223945488a8f008a1d2c2ab805f18020bfc2d085b9150e51bc2a388bd0c022a5402c923314e63ebc48140598a8e22f44248ae115b627441b840459522155c02c902f008a098c18c8a8f05862a0a18cc019013e2a02161c8bd246629cc615912b064e3dcc5404263a05e2a1a022ca910aae07540228a8f04bf2a1c12ec601251e181454141d5952218040ea405991022a44300805911ca12a4abe8a8103ab2a1c7028a8314c2075454640598e96117c54888bd1102155c30083a906fa0c042d085b9074e38c412e80191c32016490e8a81178a2bda02cce3100b22a6212ec3a908be097454c80591501097628b8d9108422f2a02cca830d8222f4300884904ba016454683e71216282c749824114061f147e9425d8c022124546854507d6347a0fec8df1ff904ae394812b05ee429c1e6887905e904ae45c82ad27f103a64d88a8881cb29fc54488cd07521fc4576825d153626844398d97203a252a069ca930d5a097a014ca9b00fe234c20d80e507521044014842f01a6187c2de85750aee147426e850681a72a2454088c3150a234c03f8873203a21d40698c5d05e616842db80e91be24a0c91281fd23a903a6469887310ea31742db8e190efa2a3c03f901d01ee230c1bd83a9025629d40748b2d16623d145938a130c1e2a9a095c8c306f6384c0568f411c5e2cfc26696dd155103a64698c5d0b6e21cc43a8a8f143204ac8a48a6f01d104ae59d9207167d03a664a89d711a61df43878c5d0b6e1684179887310ea2a3c03f901d1c52183c3a68d7314ca01442b3840d08c2523440340d391a621cc43a8a8f00fe407446183a901a621ac436870f0b4216dc70c8e310aba29d450c8c95151604ac0748a8506f637c491284b1152904ae56d91290c964894ae240d3950621cc03f901d11862a145c28a751432034c074ca971516481c54940d390b20b94542807f10e640744618b8514ea29dc6cb8a7313de262c1bd829115ea0bfc43a8a8f01ee0ea4069894702562a5c5458a7f1f921c8c5db82630eee0c62069c875151e01fc70c85130e52478a014c41101ca2a6c20d807f01d22a6443a8a8506520a2c1bd83a90cde01fc46180d301ee0b0c70c848510e658f426a901d0b420b9479a8e13171229cc53d898b11fe0c4c1d88a89152e2a340f18029206512163a187291c5e067a161c0f711862a1403f91e3007e1ca4a4f819e81a70a6c469807f2e56187c2de84850e861ca42ba905b221615dc16180d3033e42146638e2e81d303942088a8506520a2c1bd8a9b0836234c03f842f118603a4b958875029e187c2de870f151e21cc2ba886d0aee0ffc17280511526213cb9e897912e62e845fe9149216a2cfa074ca93150a01fc439901d10ea2a3c0748deb293e03dc461828b1c262e2453a8a73128e28c42a385d50f562cc2074c875151e03dc461828b06f603a43d091ee81d301fc80e88c305360ea40748f97164e1cdc8f140e9918603a424891e31519124607b93bb242d03a607b88c306520a2c14d83a9151a478cb8c921707be20e40748bff14fd10be46b8a9a882321dc54d40e5953621dc54d841b150e089c2178a9311a616dc436830105ca2a1411384111d864ab48f18875151e21cc03f872928de13dc28980f7150640741c38553086203945b48b65156a124459145538b6e4b3c2cd863700de360c45b45138a8e2cc456c95850c2a18b41388b3289ef187c10d442f9536106c5428a87044e104443a8a8f10e601fc21788430a9a386459d972b093e357c39482bc885f2a6c20d8a85150e089c208842f255a2a4c7188875151e01fc439901d1abe138415e864b15060e1c45b8a7510ea2a3c3258c950fe61684b308a8b0c3e12147d88574857b2b0c59f8b4115b62aa459e8211057913866af8729184e366a217ca9b08362a1c113887510e6234c9fe82ad0b422a4c54687290e1e2a3c5448a9702b22a52208ca9305fa439c469807f1abe13dc34c8115186a236a113c875151e21cc542807f0d82104440990e71b9643a417e835f01ee16843878e19044e) (ReplayFast.packedGroup 6 0x29ac27c89a514121764073891516ea269c49d827d1d8e0a0c2b4856507d2130c2d48412850700e4059809884fb1eec373863d0a8e155c56b8adb0b52351c47c856115ce28f401a840100be1d6c47589a91571097e31e85470d8222f42ab86011092274c60189d7134a280c53385d70bb249bc445808b0ee20c9c058885928de2b5c3948d470dbe2b9c303805f0ea209f4aeb88b3205e2a141ba8a53064902c610985d9016a175c26388b1115a090407384f91729015e0218a91117a1804424805701622a3c2a3863d04be51bc1418ad715c22b8c20d85a90d5a47ec38989d313ae38ac616878f0f222ff44d28b93116209042ec80e716e90a0e548863d0a8e0ea445e860110920a0c53a8a7314f2275c61589ef141249bc1a2888b0bae1764263874f016a084c02c896b163e24443568995128e296c144834885072a4431e88bd0c0221247638a850506275c53383b685072a4445e863d1d8e2a14456860110f606844b5941c84bf2a440588a8f0c7a151c02b8043117a180442486e704be0f2c3f883eb14ce29844eb8bfd134a175c24e8283185e106c42c8e931d8e123c4588241147a13e43ad89191e0e251a20dcad712d62b82141c8df0e5e40bc3ec865508361dc443d8a851d8e3efc41c82828837209c3b7827b10f640aa1f5c8df0e5e22f493783450ee240bc3ec8655104a174c62c8193026a1dba1e5c25f0dce18f42a388bd1102180442488d101b202ec45682410e9e0f2c1f5899915ce274c7498a3c87d722f43008849111649bc10987c521c225645708ac91d263a645ca43cb8aae18042a383b994ce0c664eb867484bf18f41d488bd1102155c300884905360bf402f88d101760364458831904be29ac5048d4715ae21ec1e5425fa1c2097a18cc63d0a8e22f4300884913322b9c4eb87ec84bf22f430088491102222c9378213163a2b842d4850d24f10366300884914ea29cc53c89d7185628244cc8d470a7102ee80e8d65068902c60218a91117a155c300801910fa2a1454980b10176017c43c901d28ae2e142b640bb80ae155c5498043152222f442480bb152222f43008a9919322a2205dc87d150a006481784ef1f7e216480440b19526155c43e8a8500ae2a4445e8601109229cc615802524de1e140588ab905a221648178fbe8163006402f8a9880af010c5448a931522180445e804301762a3c0588a6b141229844c48a6713ae21f49a88a8500ae212464c85a9278a103480f97391d2215842b188430a960364197876481b32a4445e8557008602ec547887d26a2015c45897390c0202c4530898914ce25dc542801915aa2c4402f9611157a488c61b40bb80ae22f430088490a8e18f4b21825f0b5225ac4e98c0313ae26945018a670bb219f4937888b01b20374109946f0175097e56b92331601036637388bd0aae18048708dd104be0364573425f8c7a151c42c8e93246628f458089d312d5015e45e860114e630ac0588057151d036602f827c816321242ab888b003221f4b08805f2ced015e30088bd109229cc61583450e9e222c937821314f228244f785470c7a175c2ec84c7016a015c02ccb1d1a8e468202bc60114ea275c4b58a88808b29cc615888b14ea0c141879503215e52fa021ca91117a1804424855700ae0064a378a8f0c7a097c06c8319008638cc95d8b05161a2744585404386320364548804500ae01643f8855700322a3c31e854728de117c45e860110922a141dc8a6714c229ac5fe89a5141222b445882412c86175c2ec950f09f2039c3568b75128e24ec0218099002e02c420c867e87732a4445e80d90c0221241db431981b2155c02b801904be2a4402280590e8e1fc4547946f117a18044248be31f7e3ccc5428319077218f412085571e66151c5338a6b14122a545418a93203e1ab4749884d12310ee645e83b790f60d1218cc8bd07610366548804500ae01643a387f10aae006454788810c5651bc45e884907720df446f81fd0b420c642d0863d0a8e22f43008849115a1eec531827b07a60f2439e8023076e1dc47378c7514c201444d28d5901b10ede1db88248773097c548804500ae01643f8855700322a3c31e946f117a3ccc4e683b190920c660018a7284fb2ae47028ad484bf2a0c44085b904be0df475d80451522015c02c87f105ca155c00c8a8f0c7a51bc300884904fa2a14162d2bb150d09f6360863d0a8e22f43008849139229cc61589ef24de44ac2eb85d90426131c05a8a7f234224340f784a70525097e5498057152a2a4402280570b7201642ab8019151e18f42a388bd10921ab412f8dc31506296c5428a871092097491a425f9522011402b80590aae0064547937904be2a0202cc557001e2f5a02bc88100ae01649bc857280b301640228a91117a22042ab83a71c6209f418c8027058721ec35f427d9c620e9c02c8735008a2a4445e85570c02212402f8fbf1e662a1443e8a8f04fa3f5c6178345151a299c5308c9517fa2a0c54b88ad058a3aaa13ec43103aa097643d8c2e83ab24d4546405980ae1cd40228a91117a22042ab86011092003c1be805f26f23ccc1d38e3108662a1443e8e19243a22b43dd87050e0e11dc60840578e6a011454888bd1102155c300884900ae003c02f8059074e38c43b496f70b461514485887d243a278454788ad1ce6203202cc735095211348458e1f0e12)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x180442492dd0362019405d85a308be036412080dd14ce298464a8c3f153203ac4ff970881bb06f404e40d98aae006445e88810c0221245398c2b1532091c1f340b594e630ac2ab805700f6006470c8e2f01362a4445e860110922a14b098fbf00a61d0c2d0921c80f7026c02b80030aae02d403d80d9001e1ca41ca82d32711036603d83751522180445e800300ae026c05a888110921afc1c98a990abe29845fe80cd98d62a3203dc557152222f40018057013602d4440807b0e521cd435f8fa910fa2a3c06682f718de01bc06c901d1f4e2b4a06cc07b0006220402b8a91117a026c05a87290585033654888bd0e6a1ca402b83a70aae000c4408601013602d435f887d151e036470c8fa90dce0b044248a99019a157c643824114ce29845358c3f192a28240758d472e1101ee2ab8a910c0222f40018057074e026c05a8881109201ec47288692dc2170c007856f0d7e2a3c70c8a99060a157c5338a6114d6275c5fe89a514122e749e885d70bb219f423e8a8d09920fa4059803901ba215c85189c70482425a03dc0031102155c54888bd00ae02d417b82db031e064443785a1055a0394007856f046e2a3c037816d00f6111c095870482db32ec095c7bb05f50396001855700ae0bdc9c440b591020be40c4971b11ca337c39b818909024e7a04dc003013602d439b85ee816b015c0018a91117a22042ab86011092009c7d480b514ea29cc4eb8c2b24de222c193931500a215945ce8879298502d602b85571102009c04d8003074e2a4445e8601016a2a62066c8bd1102155c30088491076215c6438b171a8e281450189d71856158493783ff089d02d67d482f31ae6170c85384ff18720dd463588b11076321a04dc00300ae0e9c54888bd1102155c300809b004e033405a8a98819b155c00c83a700062a4445e88810c02212453a8a73174e30ac13b40b59c5e51c445683750f8230e458f8b3d00de0dfc6a3409b80060bcc24c8bd680cb22f4300888107ea036448b8a111fdd015e0018a91117a22042ab860100ae0bcc04d8019151e18f405a86d300ca0fd448b885513622a62032d1ff00ca082a05ac01905e6220401383cd190631743a688e5250649d40af86d70db21fd41798bd50d06320c43d832d273e19a43398597230205b204dc00300ae0bcc54888bd1102155c30088492e3215ccb8f809b016a2a3c1e6822918ba036428688e50cf63a7c1ba83bd11664c5454c87f700a231d205ac0030aae22042b9971f2e322a443008879203a02d46618c2f1532025c544409b8006155c44085732e3e015cb8c8a91117a1804424863d151e21f443c8a85016a0d1453380cd13ae20ec04d40cd985e40740018a91117a180442485572706464c0668dac816b0bd4114409b8aae21e480e887d150a1924323863d05e622f430088490ac215941ff8051262a0c9c5788a6117fa262404d88af06ea30e4339936b010233a4b4c94d6813720f44548313062a02cc01c809b127e24e448781e303b22c84204890880af2a4445e86011092220405a805714ce29ac4eb8a0904be15cc497887d150a2a647df883b1512351c4548a810006155c44085731522180433a80e502562a1a12fc05714c22ff454888bd0aae00645478a990c7a2a5442a8d7082631e149e14057816a015c05a8003152222f42ab8601109204c41e68229068a21ec1688a84845322040958bee8263212443e887921f5015e4408557105e015a05ac00305f21b4cb8c805795122a442ab8019151e18f43008a990037006c54a404396b6006e42a89b080074eec2ab8a9100062a3c43e8a85003222f430088490036017c7df902f2dee584cb088ed914ce298492589771312524c61b8a808037155c02180571522000c547887910fa2a1400c8729117a18044248881172e407400d8637016a1b843f785012c3611e437784951b5a17a45348375070e4d446cb8ad715ce2b9472d85271f96201454f825902ba0c049eb83d8816b2a440018a8f10f24074424887d150a22f430080b5045254d205aca910036191c1d386370aae010c02b8003151e21e480e80190e5222045cb884910fa2a1445e88830c460d7470f842719b6115425f85e92b5200cc11680b528ae2e1456b8ae52a822a7c1838fca816b192432388bd0c0221245398c2b24de222c82382131729006e2ab804300ae2a440018a8f10f2407442480190e5221f45428725117a22043008d151ace29d45398327066a275c615953324de583cb0d82fd05720ffc93f400380ae010c54888bd0aae18042a3813100061ca4392921c80072a443008849026229cc615926f0c7a151c4f785d7098e22f444582130bb202d453c8a0914ea34e402b86c128de000c12f83e9003626b420985a91a8e118c93d8b650c0e11ac3f3425f826229d44eb8a910a8e010c2ab860110920d22001c13114ea275c539854700ae010c54886011092155c1a487f10c022124615926f0c7a151c4f785d7098e22f444582130bb202d436083e9003626b420985a9000504c6548863d0a8e015c02188bd0c02212412f81311f1e15841ff827d08b655ca13ed46f2afe21ec57b41319522010c02b825f0c7a151c36088bd0aae18044248729277622b43dd8f7f0e0e10c429f813104fa1dc43f783ff06931c942b0427d8c7a22f412088ad1162151c30088491cde4a2c49a8a6714c2) (ReplayFast.packedGroup 6 0xc02b8557003203140b6887d150a1ca413b92b12a2509de3948d9a82ab1ca4614813109c103160b6855700321ca40018881018a38c461492b106060432062c00310ae155c00c8729026203149588a8c8263238415640c58aae0064394888100ae21e45cb887d000605b454c8a852c2204c44ce82770b6e314c32b859726ca0434ae9853f29ae14f40aa8cc50bd20314278427790ae048456190b1155105b62ab801902da097eb8c93ba848f237495891e11c6105b60018d5f0aae21f4542801900ae05b446e91e11e9a06dc3dd82371c6906de3948f671efe06dc29f416d8aae21f40018d5f2c222a1443c8019203a04c453992452e7104c6424888118560094b5340579102155c00185c100ae2f64007837d2a5205b49fc8131151e21f41c58a851c6202342ae823794e608ae0128a808263220400185c100ae0df45ec855702da2a649fc88490bee04c4b0a8d8110f62e7a098c0031102155c02b85c117b2003c1be952902da4fe40728a99277604c49f580030b82015c5ec8557001e54a4541413194c22ff445888af0c6e1f045bf8a9481cb2a045468a8715060e0488b4057800604ac02b8a8500061704440855702da03941c58a8f045623842689017045258c419a88492256067c54c8a6710aa1e7450c8b5b0e3e04c2115c0030aae03941c58a8f110217040b68057150a21249fc96112256299c4bb822b046e067c42a8d012c5508de02b80030aae03941c58a8f110217040b6961127f244ac5308bfd1be617045bf897b0c6e3b8a115c0030aae22042e0816d150103964408557000617040b68057150a212407293f92c2208ac96e8ac9159e2af456187350f0a3bf41bd885710de4b04b118a6705ca1eec3258983063a2a3c54e8707090e05ac9438ab8845722042ab80030b8205b402b80e527f22a1435f8a99004a29cc4ce800327f219bc4248bd7151a2a4c543897b10ae1e141bd9493150643249db856b20664eaa072c8810aae000c2e0816d00ae1344b1886be80af000c43e80e50256015c268891f2c62078a114d16525b9078e7188a8f15322a4c0f1864b1519078e42481b914fd015e440855700061704072812b02da21f454785f710924fe402b8a990abe29845fe93f9151e2a1c546864b19362f5cb8c8a8280af000c440855701ca04ac2e0816d10fa2a3c2fb81e307be2b3c02b8b1083c74fe443e8a8f0bee21240ea864b10ae076643d80ba83ab2b0c0decb3b15522074582416d988e009a02bd28f067e299c02b8a98825723748b340e580064cd407240eb9506039e144838105ce305a072cd0117ad037600891c52651026e2ab8f330cf62a3428c8d25209501de533806593ae180a02fc7370e5240741a28e45118e1c3c3948c2f06b1016e7d78a9480b301dc58240579526313453f403994fa2a5a001c03910aa2a5402f805b1522180400180570072016445e85570e5e01941ef806d01ba026c31b863d19b22a3c5df887d0e150376001805b1522180402b803900b220ec45e855710920ee41db96128137000c03280570e5e017c02d8a910c0200e402c883b117a155c42484e9196a01b401680810e4a487404d83ff0ac2274c4eb89a514ce49bc44596130ee20c9c43e839d1fd22a3c52990370bb1026e39784451f7a14ec71687bb22a1019679a803880bf000c01c9719293d016e01c88550006015c6fe8a9480b3215441d88390aae538c83782f70eba40bc2d0870f0e8e1cbc5ad8ab1163e10340328dd910362b2a01cc05700060b0454888bd0aae18044248039075241bc3ae902f0e5e006454785470c7a01647df8a8500f629841db40599522155c02b8003007241bc3978019151e18f42a3874729c6168481788df0eba0bdc45e88810c022124286867d020e365402d84cf0ce60dd44588a7514e6150c4eb8c2b13de240c2b0926f1116175c3aa84c30d86084c02c405b9522155c02b800320de1cbc00c8a8f0c7a1d1c81788df05ee22f44408d0f05761834193805122562e9c533403980ae1fc40018881152218044248a8700be2a3c31e92bb150a026c179805b007216842d4950d151100e614d863d117a180442483b1116209046fb80dd140619f480f83ad123244ac495803881bb22f4300884918560eda02dcdfd0a8e22f4300873b1906168490e829b0c02212431e92bb150a22f445882411bee0dd402d8327225629ac01c8a09124e407c48a405b9ee6002201cc54714ce298453589d7134a28242b285d9233200e402d40d9915a21ec97b409b9502026c548860110922a1c02f8a8f0c7a4aec54288bd251e298443d957481372a443008849150e017c547863d25762a142a380570fe222f4373809b01b203741208df715024a3c530887b134a28f461785d70eb6129c252822b254d03763008a731856381454040d98c7a22f4300884901b1026e02b872f00062a44300884900be2a3c31e88bd2c82026c3dd80d99ace02d619f8a808137015c39780031522155cb6992ff0862063c60883f725de59243c0903b02c23fa43b881d480bf015c0018a91117a21242ab801910fa017c54284871f7d01ee5fe89a5116222b412085d70bb2039c27c839080cb1c84142405780062a4445e8057074e026c03d806501b229cc05a8c2b1532255425a40d99522015c1d3807b1c5e22f447688ac80cb155c00c8e19151e38bc16088bd1102)) (q (ReplayFast.packedGroup 6 0x37fc2ab818503820bccaa9808509fd070602b8003006a2374b318557010e006468d822d005a2a3c03b81b70382146406841b7800600d40438e2f00ae23746ff8cc10aae006454785f7109201945338a752256157410981e10f1e06dc20693d113b226f45438471245237dc27e8b948383000c01a80871c5e015c46e8dff1982155c00c8a8f0b42219c0328a6714ea44ac19381c103c30cc4b2141c18a8e06dcb8b86ad03da543c8a441b78a8e212458f8b0106e22c5a032ca8f0bee151c02b8557109201920c2c557006a000c0438019151e17dc2a388dd1bfe015c424886910d61df42d082e5028201dc3b8882704b221ec5429351150e2f844ae40778bee151c424855700ee4bf20a0ccc1109230bc7fd91eb1476286c5b141338cba574a089c5491531018650c89d7009329fc0a288490aae2a246b587211fc615a45e784030f221e3c3598b8e806b01845498a8102262a3c2fb8049006a000c46e91e100c2015c0998a671432275c53f8a89028a1c8481081c1210d04ce54785f710920d146bb809c8227012401a800311ba478403080571092155c00c887d0e5e3d34542813105ca21e46178a972ca2299c50c897700b62b2454e8abf081a1c84764405b88962a4a024c03500c2015c001884911020124661805b10fa2a1435f8a991d8621e4617901d18622a1a02dc05715122a3c2fb804900c221245498a8114fe1f8454c4049806a0184b8c8bd6806b000c02488e100c2016c01a8c3317ad00d602d800300922384030805710924eec6618a8126762a1443e8a8f03c6151c2fb85b71852044c54c874d06de21ec6178a830176407478582890c6e31cc9538599071a020c47d803520722a4a02dc04900c2015c0018549040e04cc54785f700c2000c9dd805b14ce29844c18141152621045fe854727761fc43578a830d5a43fc54a8a3d224a192c7b641419092151c9b7894680b701840248057000615240998a8f0bee151c4708849068a4bf489587710426016c0a08a8110924eec6a78a9315060a244a389251246211453a8a15144e261c87f8a7f19822a547aa8d4880b7000c0998a8f25fa1dc403085f710920d1402480570a92238402d8141a24a1cbc3ec85b7028104ce02b80610aae000c024854911c2220400c887d1e9a2a141728879030a04cc3dd80e4830b30bc9338a808267299c530897717fa2e1467a40e591c21cbc89285b710f23d34382870702823fb4072800b07f6064c0168cb924e61a2434a85e881cb16dc4708d1d08ae4df463483c507920f4c0f084f08093000c024813311ba096c2db80e502db21e45474133950201842ab8a99292605b400c887d150a4ab49a88025130229cc541885905922e14099933a82db22042ab800310922a3c19980e5185616dc0758a8682671eec0b5891a809301842ab8003026638c40728a8f003221f40248a8515020c0c99d84911eb904ce03080030aae16dc06281330bee2a3c43e8049028f2a149dd95128267155c54c80571092157c5338a19028e000c54c88490abe299c50c8c2b203a015c2db8c2f277636b4abc80eb2d85031646e825a80c3015c0018849018a2a3c2fb816d030a16dc5ec81331abe2a640db946f00c209f45308bfd04c6179431b950f2af24b3c21886ab151101860db816d030a000c2db81331abe524c3a180c5151e17dc424806110f61b7c5429615255a4d4409c81dd1856305c55c41b7800606142db8bd902da155c0998d5f15323ae402b87a70e8603145479365265e06dc3dd8703050a1944976858e850b17dc424827d150629845fe885927d622ba13ecd81173d04ce02b8185000616dc0b6813304ef0554b5b413380ae061400185b717b205b40628a8f0bee2204424946f0f2a21ec13b864f0c9a04cc5338a752256221ca9985e504260d1caa0838d122a09f41908b6884fb25645ca41338006015c0c285b71102155c0628a8f02da2f643ca887b203a09dc31b8599259e10c4a2585f7109234e42568a991442238409981131e16146c04185190d42110c66d86ef251104ce54c88490a8e04cc9804277a89651bc2fb88492afe46e49f48a72816317dc2a3884913e6299c53a80b0830b05b40628a8f0bee151c02b855700062124718827d04ee06145ec85a1151a192c3f989e1192a30ac4f78a75225602c60588886830b05b40628a8f030a09f60018d5f01c906160b680c500ae155c13b827c82db05b439481850e76031413eca8f00ae155c54c8a8d15122a546fc8fde830b05b40628a8f00063b0c5408a870e762a646f38a6d11fe29a46cb87430e761c3c13e887b203a061453f427d950a42c453f416d818a2a3c2fb805700062124440813102da16dc958810d0f960b9413e8a9d157a2b3c4778267050a21ec54296152c220dec8eb4285959e212480e8acd2a663914afa427d80064ac409885b70f96015c13e933b150a21ec80e8a7f150e2a2454c8a970e464f0213ec003256204c4440810d05ca16dc2fb80570aae20f442a8a87152a0cfc9b28379079d05b60018131058203145408f35151e015c5438de714ce29844eb8c9517fa37dc2fb85470aae2a345448df9222e10d48a7904307063772062c0570aae000c00c887d0e522a140b680c502aa09f41428395031e3044b2483f71efe1eec540802514e64012142c0030aae006439480c502da21f4958952c84fb) (ReplayFast.packedGroup 6 0x1abcb8b406585fa3a7c1ba88af1076215c2bd4055808a00d402b88810aae000c424806500ee16dc02a8a8f003221f4629865723922a142cb95d3198621e4229901d01a204545338a7529522e14193902d29ae4c549b39546822b30bc0378045006a015c2ab8a191306557409c8e3d05ca0bcc78289ca81a330bc6618849161630c45af4055800601dc2db806515262a1c02b8a89008a2a6420685f70a8e011401a888110921e1438e92d725fa47e46f98a6714d229848e48a1913ae365c5fe8a7f0ad23b7c6508df7028638e429184f3122a2dd44848055207101de0328045006a015c424855700ee0bcc0688b41160a2cec58b81410f0a1c742068a8f1c324bf42fb8a671432275c80c95df0ad103460228a990a8a00d403b82f300ca011402b855701a20dd433982dd00de0454547801910fa121c0a0818f2ad221e4b018cc3161e29943c285a50d5e2ec208ac857008a015c42488810c9604542d085a5163a0fd40dc897b154904568a7811513c1034603b806500ae034458e8b0b0b4a05045479149022a29ca0a0c07700ca011402b88490aae21f42438a8510f2330c617901d1861034642b80770aae1e140a08a8f10fa121c0328057008a330c03b8a8510f203420a0c39f2291034601a82f3008a212480e88af258229cc9208b0e806f00dc165407780ee38c403280571102155c424966301a22a3c70c85f7190e14d432585cd116229d4086c9d7152635ac9e840d19c620194022884910fa2a1443c8c2f203a4b045434077808a2a62032c045153200d402b806501a21ca42ab8881008a082c3118e1f0a7e057c001876d109201dc2db810d06ba04cc15982af02822a3c2a385f7038221ec542935115060a4460b8c2b1dde2a1a0e0c88110fe06dc2cc94db0c6e0afc04583230bb241dc4f38a7314d63604b1641b7923a4bb48118185ab66093c19241418b6e1ca443c8c530cae179a03bca8d00ca38c402b80350aae0114105876d1092151403b8a8f10fa21e4542901d1c6a2a0c53a8a730522260c61589470ab62a5c57c86bd0d7601cc473407780ca015c01a80d12cc61ca42ab80450416188c70f876d00ed019601a82f300ca22042ab80450006050439490a72c3a043434b81b7151e38645468857030906de39482f310fa21e44df8b970bd1061601a82f3214e168439485f7022a192c90e89e1116245348a74141808a2a64543855700322a3c2fb8849028230ac6c08eef1121050601a855700ae0114105944b144629cc54a88550f8222bc6c78375150a19cc0b58d0b0969045601a8c0318563c8a032c03500ae155c022820b000601943948019151e03441798c5d250616842db868323aa4c14037944f262a0c9c89580db94ce325406ad14f151903465438045153251bc2ab8019151e17dc01a8057008a082c4248f9d10f62a14777832f270629b43e088ff10510196001803500ae155c022884910d221ac3be85a10b6e0b947188065063601dc547887d10f22a1480e855d14e630ac54c8a970eea196a03bce310aae00d402b8623008a082c42485470bee48742ae87bb203a36840c9803110f6532454293510fde45243b88b0511922b6a032ce31008a155c00c8a8f153238642fb921d281e1ccc2ae4045806a155c00188dd010e006454785470bee01145ec92710e7616842db877d1c5e48742ae87bb048606ac3259655087501162ab80350006021c00c8a8f0bee151c46e8dff00ae011460f82fd1b8643a42d08e2f00ee1dc4617806513e6299c53a912b064e035415c80d122f50356010827b11c606141ba8da528d9034619388dd10f6551c542811501aa0c2c1f18637104642da022c045000600d446e8dff010e155c06885b701b60ba417984cf17b61b1427f40db800600d404385b71c5e16842ab8019151e17dc2a388dd1bfe015c424876d028221ec5428a8712ba4aec533864b1306571a068c04500ae00d400188dd1bfe021c660884918ba0344299803301b6070450c81e1036e21ec6f591eb19f23fea0dbc0030aae00d40438019151e237462e80d1008a14cc01980db0a3206dc0f092fd185621b41728a8526a22e6454141e1806a000c043855700322a3c2fb8881109230bc43d866b00064d4401a808728de15acb9c8a85006a000c46e8dff010e07843ea823504762ac45868a5915c50786617874f0382000c01a88dd1bfe021c3f888f5147e1f5c4c1946f0aae0064547854710922a1472a86ad23f9070601a8003010e51bc2ab8019151e17dc440884914ce29d497e912b068a084c43d8a8526a2176ca5f9739067215ac3c787d5172906de01a8003010e51bc2ab8019151e015cb31807700ca06dc53a82410aba1f5421d40d1808a00d4001808711ba31742ab8019151e17dc2a38dff00ae0344b31814100ca299c43d8e6d22550346068865f0d510346019865d01a1011602b8035000623746ff80871982155c00c8a8f0bee212401680450f761f6c1298255068a19cc5338a6128de34e45fe88ad015a18dca0485b7256243a440880d0808b155c01a8003010e006454788dd00ae011417e8dc304ea16840c2882b0ee201da0c2c69f0a6e1bc2022c02d006200d4001808711ba015c0c285b718ba011431b92cf1c761662022d46f139a155c00c8a8f0bee151c4248a73185627bc1a285d910f601145424185805a00c4001803511ba))) (q (q (ReplayFast.packedGroup 6 0x1de42a8df70cee02b465088ad172a2cfc31b80af02f9019645f80a314fa299c5308d3917fa02b4554806920c2512a02bc03505562a6201cc2ab203a22fc4258855033e2a1443e8a8f067e16f414d85eb0c424c7c947924b1ace08045338a6914c20e141c186370c96193469c8a3517fa2dd44b1803916822da45e38069025a27b4a25403980722aa455985970eea1ad49f2843103ce1bea02ac055006a0aac45f85bd16ca2ac41338061150a015c2f5887b251e40745b18a690eea365c89c88050e1e512c527851908464ddc24d4057806a0aac5b28ab100c22a1443d805680c30094202405795622d9480e8b630eea44e4852944a80ab00d415588bf109651bc0cf8a8510fa01545b28ab12a1e2b8c57d8aed0f4601442f590491679015601a82ab117e212ca37819f150a0cfc2de829b11022a3c02a85eb251e4abc615864b0ed2039c573887b1f39015645f884b033e2a140248ae7153e29f443d8ae480932bec0288576806b2a2c001c035117e2a1c0588003006a22ec02b804900aa044a024c0490162000c01a88bb00ae19bc2ab80bf00c201942a29443162e333c561808701a101960308003017e16840248065016230bc01a88bb1172015c42480d3151e17dc07282fd1b961c3c03b8ed1151101de0588065006a22ec5b4804700ed03964248abf15922b3454e87211435034e2ab801901a60bdc13f40d38aae21f454280191c622a040438b2316be330c5b496ed15cd01860248065016230bc02b88492cbe2a3442b80610bee2a3c43e80e5150901862ab8049000602fc05880572cbe2a3401a88bb153216840328c2f11722204424806114ce223c19a8a8510fa2a3c32580d305120a7414f8a831d1e0bdc09889d313b23d3438789df17422a545e6965a81a7000c4248065016230bc02b8049017e597c0308a67111e0cd4542887d151e2a3442b803511762a642d088b902220bdc0988f4d0e1e034c54a4111951a30bc549864b10ae21243d081110a4244b42328a8881cb2a4c14585570f42249450a8a7f028a35ac36840bf809201940588c2f000600d445c80570aae439c0728a8f0bee02fc6f58e2f1982433c5f88114817f00d445d80be80c3018454940e5806a22ec54c85571b8a0062024c003006a22ec2ab85b70092006405fcdc51531012600190e915022a3c2fb85470006015c2db8065016230bc01a88bb1172212405f80e515321cbc6ea93bb02822a4c5418289124a28544e98048828302c40328be8822b2a4c088c54715060a241eb8b9115490396180873710e102fe874811319822a5442a80d305121232058c003006a22ec05885b717b22a62058c035117e2a1c3608065000600d445f88bb1172015c2ab88491d7a02c400c80bf151e5c040728bd924e21d742d0811115862cf45548b3f15b6595435a89c31a850446b8088490c961fcc4f089e5144e2a2454b8a9508721f9c85d871b26ba2a7a072c55700325c0401a80572626598c07240b180ae000c39480b102a9039601a88bb00ca2da402b85570032546ca2593ff09422a3a032c0351176019408880e524e22a62072c057006a0454b3180650d8222ec45f80e5017e21e454785f7109222049fc8b0121322c3422d864b08720ffc65541158222019401a80030b6e43a45ec93f88223019401a88bb1f4a019401a86b910f22a3c2fb80031172212443588690dba1b7c17285a10b6e0ffc09c93d113ba25f443d96471509039602b8065000600d445f87290162055454340b1806a000c0438bd080cb000c01a88bb00ca02c403b8087153101de549800300ee372c02b874d151203462ab8019151e17dc00190e92e0238bc87385a1006a015c424840d27a2274c4ec89df1742039445280d11551039659e843b0fe5034620680031b961c3c87385a121d20bf401a8849114a1ab42fa8f892e2e04e41a682e9264102c6540805700ca212401a88bb153202c454a885515262a24356855700322a3c2a3840d14fe05147c48a15124a0a2c04e40b1816200d445c8f4c816300d445d8a9900ee019402b800311021f643978705086202c4547887b18522a1454696631c5208ac4f040b18fb20bdc43e80e480ef287401a4065800600d445f88b90aae212402a80652e321cdc619886927f22af42db8655048e05ac43c84ca80cb00d445f806506022a1a032c055000600d445f88b900ae220403285490e922c045858b0d10e222942db909880cb58c401a4055800600d445d88b900ae220417f8dff2dba21b45918b5f2a3616dc4529598808b09941f24035806a015c001855700aa0bf447090e92cc601149128019151e38640328a67192a2a3432587f280cb155c01a805505fa000c4708045244a006454790e922562a342ab80350006015487482fd11c2011491280191c322a3c71780572cc6192c0588c950fe501165498003006a015402b90e92cc62384022884900ca2a3c2fb807714ce275c5eb93d1186610345918b17154a215c32581b880ef18d497e406580aa011443c901d0aae21f454280350006238400c8c331b964b0c38782fd008a015c4248881185e1ebc0328a192aba04e415b8327179622245308bfd00ee0444257852d242901de5c2945715ca481c56b40658aae21f454280350006238400c8c331b961c3c02b90e92cc60bf4022884914ce29d4a548b85064e01945728ad71992) (ReplayFast.packedGroup 6 0xc920d2ca53034a0c92099c1dd02662c3c5828121157a192c4258e7e82672204099877526022cfc3cf833f0c96215c6b341dd91022acc5548ac5031b192c42b8e7e826744e45a5406d838216f43948c83192239f40999365265e0c340f994a50e560b8c0c694d6808b070424f85bd11022a3c03280450f962f6403b9495289601b455e8acb207e2b3c54e887b04ce4c04566880317ee2d2a036c1c10b7a0bcc036931f239e4dec033917280db00841b54045952600260e0849f0b7a220454786c1108e21ec617806d00ca37ac004937305f237040a7886f292a46c496e8e2f0e1e0774022400990f60704547806d093e01940048c051501075636480688013070424f887b00da019436085bd1102525451b92dd03c2320c0d8874d1cfa16ec740835300660e6c004406d8d8230bc24f85bd11025c646db9495203a01b40e981e103aa2c120f0d01d0d8230bc423864b10ae02b405d8a7514e617ac50c8c2b0aea22241ff83271ad240920ead01d110252543608c2f16822aa459f8e3903aa290c179924083a736dc680814e80db2204a4a86c10e1e330c77a81f700da283c05681d314e64fd456741dd97fa13020e9c8bf015a29cc53b8c2b1b2e2ebc7ed413ba1a252b2048c25115350006947833f05da29846b38bfd134a1f3c00085d90bae02642958091094e04ec475409b81362a320e8c5ed1515072e42b8a05140232545fe8e291ce622b2043c087229103a642a863d01d1070643b810a83730be43a58d4b151a04a4549409b8bda155c79980f710ae02b453a8a7913ae32545048d2b07fe026a0d3cb5716122d445638b551b1a2ab20d1c43127fe4dd45a0419f8e1e21ac43482f90b7e330a0cec3bf10b21abcadb8bbd0d96172c25381232596080c149896480770b7c92c91d4806f00ec01b417d8b6227b20a1c37518d505062a88948826311540e9412d882a2cda08ac33f03a20a240ce411390f60862088c2ef273e0f6472980f328f1043e3a28cb682172a2c0018a9a81cb039419240e78a1612f2072c24f03f1038ea2694dd13f5034e16c929281a32aa454e88572675031621f821a817f308c2d9972d0af20acc37040b3910200a403f8496813b36dc03f8dc50b6638c4a77809c8133367c63b833f079e07741518843107a0a342ec85d71ace02cc27c8098817b22ec2fe85fb13fe1f0453a8a7314ee34e4615898b13de365c304816f1fa2242404989611382239c2ef82991efa07a4255888509da200201cc039005102be2d08752802f22fc1074015950e0194440947b115a0a6c42580b11f7e2a141ef8a8f10f640d445690d9251e29ac5048c2b11620e14120833f1096000c05e80150002005c0858d630cfe10642378a9500d22a5a00ad28f14da23fc5358a0914ce286445687bb11620e14120833f1096000ca1490d9017a24544b68001002a005c057810b04d6358c33f83b50a3210642348259017e1cec9cc40bf909650746178deb028a1b42000c52b12524a3c5338977067e212c04c8001051a017415340bda4d21f3c5b14099a51e29844d288b1070a090419f852b123224ec64485d90506069c147809881630194440947b150e212c14d80031e06263c172946f151602f405f8637074e165c2cc972d04360fdc03784e30bd633f42148c1b0e8602c405440bf8006212c0328a87067e2a2c05f8a7514e625dc64a8c2b251e17ac10d85771522014491682a715c62b5c56d8843263502fe0328a87110251ec83140bd910201944c7946f28f62a1c19f884b017e0e9c05e8a85102a21ec6178991150502fe44080650e9621a4472898f1e060b94a3d8a8710961c4443d8c6d185e3d7c54140bd910251ec425829b060a3efc012898f14e63b2a034ca2314e601a2058c87d0e2101de2de87cb03462faa032c039150d015e42a8a271a7229dc215957e807300d42de884b0536220445f803900ca2d6c02b841f28de2b8c6e08afb16ca01443c290bd1012038c0378637178e10ea02bc03900ca2d6c01a85bd00ae54a40e5842d16c9015e032803916b6015c45f80350b7a0a6c43c8a8f00ee2a14af1802514e6452459e814f256223748f0870f10da59c455882e51cc225e44bb814507fe2e8405e8839291501de43d805680cb015c01c80350b7a2154032807711ba21b417288790162027454788bf06f600941458a7320d245241988aa9028a0f1a058c07711ba00d42de886900ca10b442a8057007222fc14d972d1ce2435c43d8597150a18dc051c02514a1021e5f28e2880ef00e45eb4065807200d42de8dc117ad015e01c88bf006a16f44408c2f175e29845fe805710aa01946e08045837e1794abf8381008a0c22032c057007230bc5d78a6117fa299c69c8a19117e00d414d8065085a0b84205906c80cb33040328c9d156601a45c6406596ba01a4a124057807230bc5d78a6716b6015c0e58ab116ca36742168cc080af00e401a85bd0536015c46e91e10189015e0df8a8f16c630bc5d78a6117fa22fc440901d16ca02b46b781b1008b0f049b9814e807300d401c804500ab1d0c0fa84d2808b00d41558a99006a0aac01c85bd0f962a5c80e8d6f150500e601a82ab067e22fc2de866f10960a6c02a8855033e2a1443e8a8f10f6407401c805700ca2acc17682670e32011486e878b00ee29cc53d8c2b11fe09f4909905f0bfa0e144798945021d)) (q (ReplayFast.packedGroup 6 0x119c07381e302d638c4548949315122a041448943161e2c142d38943160a17c477489810eaa24da0f1cc9125fe3e444058d7e83c321dc47241dd95262a340ecc54d0f42251a0ded01d2a0e2a4c54c8a9715121abc3b9871d2196248a0d3c8a1167106960018410834304ec3578195888228520c7d0170e6a237c6e44079806a00a202ecb0315820b9c732833d006e01744998078831b2c0c2f68b0882cf145428486a2826b139c8b741258b7a0494540413389ce13643b74131891e36e2090cdad106a01c442585d70c962b0a089cfd91be5036e2d98ed6819716f4351400190fa0002057c0d706e501165548b1712962d02000c0010821005e5aa8b5316721ad4ae74009953601fc51b87eb16b61c645574001951e0704004804500020bdc1c9935918de044c0b5806f002e07f452b887b203a0484a2580af026a036c2d980812e5a10941a88325000e031e06380cb1bbd036e9fd88811c5e0e9c20b9429130a2a6453a8a730a9a34e483b85f12b8102be00082f70382005c52b804503fa0024637806f26b221ec80e812128964fec0b581130726036c0ca8031005a2a3c05785b307b65cb2057c06f074e45844c29305064a3e9ca27834f015d04869fd8eb90b4216cc3dc40db84960c7c0fc8195003a59d406cc0f30231005e00081c10582005c43d81ba802f0004089935305ee4d640b580450012220454781c10aae4fec08d8db925ba17c400b8c230e1e21ec6178deb203a2f0c1a28a99293601ec785883b10aa299c5348a61241e47e45218a730a3e14949458b63143228d44d283e91792200c7bd910511564844119812304e5005e71781d88003005c440800928f6011454781c1060a21ec00085b3131e036431e812110aa2d6c06d8b6282432a3c440947b185e01ec53988ad283a036c54b407b985627bc03d40db951e17c4440947b1ba229845fe8e63152903666f58c2f16a22d545a98aad01ab1c540ea4001985e2204a3d8a8f074e000453a8a731a7230ac4f7807b055240d419d819f05e6070a03dc5f11cde005641a80710bad00061d38e2f185e2204a3d8a8f0aae22b4458903502ce0dd42f8926f0002299c0378c95002a0bcc0e181a101aa01b62d38a8c802b2a3c2f88e2f115a01b497b91470b420052000c3a71c5e30bc440947b058230e416e935305f2067c5308bfd115a000481a401790f62204004947b008a2a3c0e080171a2e23948ff944b00f6034c5b28b6318b62c7a069ca97110251ec547944b00f618f442a957f0be2034c04880d881a72204a3d8a8f289601ec31e88552afe29d469c87e714ee365c53f866529ea3bcc0d1407b910251ec5ab8b0916aa2d4c55687751de62de45fb8b38802f00245488a8f0c7a17c439d8881001251ec02281c100f60bc417c8c231c5e2a045438d9f14c22ff400b407b951e17c40e0873b11020024a3d804500f616cc64180d9293e034a06cca731856085c54040d38e76320c547863d0be20704440800928f6011400a80d880f7070439d804500f60bcca2691d517820d5415c407b808a38bc547863d0be22a04543801719463812036ce2f160a2cf4b2a8ac31aca2eba022c00911022a3c0e0804519221ca4b20887b00da51ec03d8dfd02420e540c78c11083a03243b887a50f6256340068a910f06536c2f8905500de034c2d080e5064e036c446412183821ca443d846701ce590409884e913f24554064818f0f4a253c74580e480f72204a3d8a8f11ca40743be8f3b153204cc2f88edd196226cc5568b090eea3afa036c1c119221ca443d964105ee13bc637901d2152429c9fd806f0b423e9c59c8b4115522cfc58b89af18b501160048a8f03820974022935300da45ac17b839326b213bc6378a5f27f601bc661887b203a01ec380809916ae2d445aa96b5142a2e8450b8bfd176629a452180ad220a221ca5488031672075c2f58473064e096431c917f0aed026666193fb26a639bc5338a69153228646cb920f28ce42b455f87e9154901ee9fd8c2310de16843dc406d90f62a3c004825d008a4d4c440947b033e29840e0806d2e32155c1608305031a0e9c5488001934a2ff41ef85f100022c14090854d00f500069a98a810be202640d2878d155e2cec5ae854d0001069642b8f41052e2aa20cfce6f11122b1c19f8b08831b070439785b3026206345dc87df22aa1c0c76241318e5e0704611839d07360b4c0988032831b1cbc47c81c12e3200442d98f3b1846164c2748707031e3a2c0cf8429004206320cfc1c1236e0854076818d9d6a0392036c881001251ec022935304ba2a3c0e088e51ea6067cb8c8e8d10f640740d3920f1531011612e8009110207041798dfd14be4fec08988e510da30840cf96dd0b420e9c43d901d0f7201bc61c8375116629cc53b8d9728ce4904a75400991022a3c0e085bd093e0024022897b1b6e52540368b0b04ba2abc5af818d05e6297c527814f16763afc43d901c831b2d7c4bd8aaf1616099c12e8881292a2a3c0e08ac9170229a45308d9717fa21ec5ae901d031a57d49bb8a4e831b2d7c5578b0b04ce2204a4a8b5d203a57d44d18cc3072e06f2036c1c1093e22046db94950b7a25ec6488729214e320c43d901d00da0e540c8818f05a6304420e81a50aee17ac54c813383ba04cc4778723135e212c0c68b20834b42440f0958d034a1b7a0f0ce9b105a) (q (ReplayFast.packedGroup 6 0x28245308bfd14ce286439787f1009e1b9c0008a830c7a123c74982410f7604b446f8dc50b422a4c53f927b203e298c28c88f504f6209451f87b70fae12fc20c8721295a2a02096c0011506029404c807f29ca2a6c247863d01761cbc02781c110f60c0c5408b0f18460a2475587688177171405b809900fe2a6c75b80a50be22b1c0278aad028a0004541828929ca1cbc0e0868b1612237c6e28f3b1e0221640a8409990ee21f404c80b715360e9c05294e5025a21ec80e804f00022a0c5478e31017622b42478cb11dba3adc53a8ac70a9a1abc78c40998f5204b443d901d016e029402780011506216443b8a9b29ca15cc04c8cc316aa2d5c5638aad16a25ad414481a0825b02dc07dc877294d032e6db814f14be063c18140b7800207042de80a5009e02dc6488276816f21f4547887b038236dc80e8877005216f433780a5009e000454181d3016e1c3c07280cb01f610dc54e40fb8422032a072c85911764c4c3cb8b69159e2d7c2a686af07ad032e5409353151e216414480cb115a02b4198900b167e2aa45a081950fd1032e144935310b2155c53a8a73143225dc61588870bd62a4c8128c4907fe2acc6d7857c816f00040e085bd014a013c4378c27060502960e0887b10ee2a6c07280b7014a1ea205bc771185e1ca46c940a58b8a000454180e510b2013c0e088130eda21dc6db949510f640742de8a9b05360c14052964514ea29cc53b8a7b130630ac4f78d9711fe02dc0db85eb0bf617f409680fb02fe1ca4853905b1b263e446d9816b0dc23ba421288370f6a2224100899307022a6453f8267019505fe0e080e51b6e2a640008a8301ca0c1443d804f053621dc54d81c11b6e204c80e949510b20294b228a73185629dc6cb89ef036e17ec2fe817f070229d450c80b7198617142f5812d14f623fc518876d019634bca46819d156505fe5878b0b0366340a096c87b10ee070407288131b6e52540008a8310b2591453d88ff14e630ac0bf812d150d05fe0e080e5102636dc2de800110f6416c3948b372bde05fc110412d80022a0c0728381009e0704409876d10ee36dca4a8a9b025a0c9c44483af2206099c55b41b7802a4b92096c00101ca07044098db7029e346c622887b2cce16f409680fd233a15da096c1c101ca16f40278001064a135c2ba87070e1a55c4a6c40b790f621dc0e080e5102636dca4a800115062164052964514ee365c5398c2b0b8a013c80e85bd15360a6c182869b1a461cd458380bb111217ec2fe8327036604b468d80b72bde263401984d70c7506ce5518b111dea56e2096c1c101ca36dc54c8877153621ec0e080e5102636dca4a800115062164052964514e630ac027876d0b7a1a6c583888906820e0405d85eb025a047c53d88ff14ee365c518901d060a032c133948d156644141a189690405032e40283b30a32041c06540a58b8a03940e088131b6e16f4000804f0dce21ec31b864b036629dc6cb81b70d36348c8478331014a2cfc55484cd168106de43b81c101ca204c6db949510f6407402780fb160a2aa45a089af1a5d03ee0e080e51b6e16f40008bc726ea053c700891d0e5245cc07d8d9306a63cf20d9c0011506039442c88770382204c6db949510f640742de804f002206cc457839706de2f1c2d7937506ea38040a7891d22e61ca41a99295036d039643b8a9b0002070443d8a8301ca254417e84ef10b240749fd887d151e07740f3ca9103c718f403d8f6283bb1dc461787291875039643b8a9b0002013c0e0887b150651ec055901d11ca3d4c0ee80e50f51077642c8b5516ae2c2455689b30eea0e047588d2e81cb070443b8a9b000251ec05588e51ea62a0c42c804f10f618f40729645129a29cc617807a81cb21ec80e83a7153226dc54c807b148629fc3198358809f070443d873701ca21dc8e486db1a4259cc7b88a9b0b4216cc2de8c2f009e22e41d38a91151e01ec2f88a991406039a072c7370382000407283a9184e566c6198301205e22e461191131c62049643e887b15360e9c80e88ad14e630ac5478125167e2b0c5a08cb110963602092c001024a2a0a0a8c1251961039643b80e51a0207042d9873710f6000400981511b6e053c1b7818709a604d40c1c1650f6905460e087371e7616cc00088e51c9e119c65a887d235237a4019841d21ea06140c18151276a3d9a0c2d58d08e9059e2d98efa81cf2cd433d40e590f6039c02781c10e6e039443485bd10ee2a6c92381dc81cf0704000887715361cdc07288690b7a1684a49947b151a2a040008e31074e21ec541828901ce29d4b1688ad19361f4458440e793063254774816b20ce10c471487a881cb21dc0e0800129261cdc43d8a831172039c2de8db71c62407443e81b314ea260c0728c9109a6004c5d29173030a0592072c8b90002039c43d81c11b6e4074718887d036629cc6158877153630bc9a98889064e0d142f58a75130616f4a498737150615dc2ba909103c64c0c07283f70e0a059ca0c41e3805a26340c2c16b26ba3ba2072c73701ca00c40c240e5838236dc39b887b0002263401983a50306572c07280210851039e43e88b901ce077643b887b00022a0c54d9639151e30bc0cf8a671502101c14481dd151d078653389830002524c5418e3120f63ba414488b481cf2a3c0e08001150621dc54d9639074e1cdc43d8c9103c2) (ReplayFast.packedGroup 6 0x51dc1c0870f29e236b4958887d1d6d01360068a95003a21ec015800d01065624018804d0096001c03f8a9b185e0004a378deb15061f240ba8715161e55e436482eb130229cc1678e1d2c59020e018804d009621ec003802b00fe2a6c617801d001a37ac0278083161e03545514083809e00ac03f8a9b108e01342d9804b10f6001c617800d000251bc00e8deb15060e0491c942f1b5a22bca2985eb14ea29cc26291b7009228646158a3107fe2224a5c87610da2030c0918148809f003454a4031809a00ac46f8030809b012c43d8007005601fc54d8c2f00060034000946f003a37ac54180f710fa25bc5948b31165e2a9c596848f0e2a3524a418b2b144643a46248ac0809700ac03f8a9b00060074003800d00962cbc5538b2d0e2a00ac03f8a9b117e000c00e800d10f60004541804b16622cbc5538b031d4e3edc8748a231d4a2b02025c02b00fe2a6c45f88b9150e00c60158df5000e003400080c4805700ac0188877292900c6208887b000e30bc018802b003a00346f58001150651bc71f8a37092500c6015801d000e003443d8001006200a49fc8e3f0006520a018c02b10f6407400e8007001a000454181a516662cbc5538b2d1606547c73a8af2805721ec80e801d000e003401585b30b6e16e407b887d198221dc54d94872e42000c59996272d663c2a015c877000e003454d800309be001c43d87af1536407400e800d1bd60004541802b029e309c40988e11cb251bc114870f29ca2a3c144803100961e740268b6316b61fa40ca813a809b37ac2058d4900ae2d72025c00710f6521c54d800d1bd62da45b281d516bd00c62c887971176122c5af402ba94e001c01787a8803b001c006887b0382189c015801d020a2a3ca53802f90f6407454d8c2f001a0004a3781e31b710076017800d000e0704015887b0c4e2a6c61785b3000240bc9329493127a00743d4402f8382189c54d85b3001a00bc81780b0805f07043138a9b10960034003802b10f630bc0008a83203a04140988a8e8057189c54d85b31b82053c22f84d100ca14a2005cb33165603dcb138c3c800f07042d9800720b617ac20e85791b7e003443d80011506494443b843d153621f480e8a8f0016467499286371dce19a40198813263e07aca4a81ab06a6057c53983252a9227bc3b881b68017001c20e800d0b6636fc2bc9251102a02fc43e887720b6002c43d802d074200ac5e3858f01fa00c2015c02d005e21f440a8dbf087a21dc2bc887b000224740798101005600c631880ed026a07e437182b5064900ae98f933910c60832003c00d0002001c40a802b010600bc080845926e900ae2d995fa803b0034000946f0b6621ec541801d1ebe2a1a00ed2f703c62b1a003c0070b66003443d8001009601bca2792ed02fa15e42bb802b003a186c31480d70c422a3c54d83db006207e41928375074a2544029804d1e760f0c611404d801a0004a37887b15061c3c39d901d27f622bc53a89831a723b340f1930105120844165402b8096513c06d80230ab2012ca2780db10fa2a3c2d985770bd615e40be92ed00de001c0068001009a013c387873b0db21b5443b8a9b19c21a1c015807d80ca2a02015c00d000251bc54d887b203a008c10085b3150623841a88eed1842434c01982e526ea54842758431064a075c015930100fa1dd45b18ab302ea498203ecb6916ca2ad4a6687e680573084172800d000251bc54d887b150601f401585910f2e22ec0ba90f728f900ae425800115060a241d4887b203a00349728dad110e193c1c68a6714d2298401589831a72365c5fe8971059a022c5b487e716c9022e401918f04d101f643d901d001a2b345678acb0d6a1d8445d8a3100d1013e2d98c23049a0c0c6138ce0809b16cc2bb85eb001a21ec0008a830c4e1d0c0298a9b19c23cec03292b111722b3497b8acf00fa51bc98083bf18e5012e2d9800d178e166c288881508b1001e2d9800d000e012c026817d19c9001e063887d01f2001c07e8bc6801b00040e0804f014a022c3b88099015e324439487ef0dbe109420e8a53016e16cc0778325001a5a7c5b793870aed003604c804f014a022c3b880af03821ca436f8a53000232443f7841d016e03bc19288771e7621f400680ba81df3e2c1d095b2817716cc07c804b178e33843428576816f07141ca8ad1032502be045887b015d0266045887b013202be61784108133022c3b880a5009e070464887290fde1b7c212841d01de08940b0835106ae07140578dde811721ec0008a83016e21f4547808b203a21dc54d93fb10b2079a045c04f03820264000808b0b663b52045c1c101321ca402780a501162a3c03f8a9b192202dc1ca816b074e491cb1c81e1033d022e547807f153602640e084670e52324405b80a5009e000446f8dc509de0d4479d8f010b420b941ca84d7182210745688193023e2a040008a83285a2164144884b152217c4737807b091e298483d8981140629cc74a89a506ea0e3c80f83251232022c64485d8813302dc04c807f153650b40008a8310b21ea443d80a5013201fca728a9b0176221c5338a190e5e02dc02781c102fe0ea4096815082ff0294a72804f038221ec0008a8306062a043b18c23051207643b4415180fe2a6c5aa8ac7155a2d4458494ad1fb21c8458d412d90f6029404c807f29ca2a6c05d888714d6))))) (q (q (q (ReplayFast.packedGroup 6 0x12c6428feb15061ca42d68291043619e44318488809716dc700917302be39f41798c83214e27dc08b821d0c5e07c409b86a30316434a018c0012a5a00a2017c0290b6e36dc46e8065002e2a0c62e8a80802f002c15593351b6e00045428029110216dc1608291070e305c10d8c2b0bd618740c08431002e2d84a8140179102000454280171066211c55b836d10322c2a00bc00111025762006c2c10eda397c03f8a9b00022a1414885b3070e305c0128c2b05822a0410d85eb14fe57640f78b07273610f2005c5bd1b81001e2d98c211e760bfc10d874317365cb2000c007151a005c53f800d152a21dc54d80031516002c018800110ee2a6c43d8fd9152e2a2435a871b1d45002e0258a908003001c025887715360e9c00b800d00024f9c43d93fb285229d469c8a9900162d4ca5d8ecc8017012c43b8a9b27f621ec003800d074e50a45398c2b001629dc6cb802f1a2e3b92017c877001a37ca00bc1c1009600bc14d8017001a000400393e700ae21dc543902f294e049202bc01700ae2a6c543807b8602303202bc04b002e001c006887b11022a1c1808053205e21bc2988db903621c3c08e404b805e00340148065000623840258a8b06024352025c87d001a00a4017806500f2309c3878001000e4f9c43d8a83151e015c59e8ab10a9a012c6f58c2f07ae2d6a025c00d000e015c21d8029005e019403c8c2711c2220443d800115061cec5f5901d0b22012a02bca8f001a00a4017806500f2309c38785bd1096001c43d8001150601ec2a68b3f155259542458fb716761cec5a0931300ad01ee0068029005e019403c8c270e1e212c0008a8305120a6c00393e710f601ec6f58947124629d451380831fb228b47db8b8c810730bc547888106120394a14407b951e0034014802f00ca01e4613870f11c2212c440800115060a2400393e710f61cec5f5901d14fe218447b864b0d6a2cfa017c02f00622a04014800310262a2a017c07b005e01fca168a9a80f700bc0188a8111be40bc03f8a9b000e003443d8e5d069a0bf49388be3027237ac617914b0e1e1d1c64688470d96285489e837507ba0c940788e528063005c543402f802e2a1c43b80fb10f600c472e807b02ba00bc0828a8e80f72a6c43d8007001a0e9ca148a73185601ec005c00310f621f4598800b165101ee0068007074e0bf403d8a571be501ee43d901d000e0034000804b1505013e2df800e80974f9c53f8a952896185a018ca9b0006001c006887b25ba2b0468b945c802f005c1d48031009601fca3d404b802e1174018c8bf0051005e0d2887710f6005c54d8031001a2cc443e800700024f9c4b783f9259201e4b904031806221ec00b804f00022a0c0258713087252d2025c0830096001c03f8a9b00f60e9c43d80170d8230bc423800d00024f9c541838115124b64b3980b48107012c03f8a9b00f621ec00b86c1185e211c02783a900022a0c95c92350f5101ee025807f1536013c00b86c10752001c006887b00022a0c2de8dc1085a32fc7fd8381290a10e416a8a9680972a64027801710ee102c54d404993c24d32018c007151900ae03f810a802f10440008a8307020ea4006800727ce00c453a8a7314f625dc4c18c2b11fe00d400b8a810512212c6cf82e72236466c9408209022a17ac0bb80e1029601240a08dec802f00ac01a887b185e20541d4800115060e040188a75005600d443d8c2f1a72003400393e700264a743b6807b203a512c04c801728120e9c54485a7009501ee000887b005630bc0068013253a2a2443e83a900022a0c1c0803114ea0034015803510f630bc5478a951a720034155800110f6528464a800700f64d34b2a808a80f71c6c53f402b875200045418381006229cc6158a751a72000c006800727ce21ec015807b010603dc43e8b2916622cbc593943b110e22248f78e6b28a617f41a0829519dd020e43d83a900022a0c1c0803114e630ac5c0802b14ea34e4003800d010651dc56496732849020e1d4800115060e040188a7310f630ac5c0807b005627bc53a8d39001a001c9f3808310fa0aac5478099286a04842f590a4813316f469c898300022a0c1c08007001a21ec6a8869b152a1f745c64083875200045418381006229cc43d8c2b170201ec0158a771b2e29d469c8881001a001c9f38a810116345c4729467002e2a246f880830089022e0068001000e21ec00e80dd253a2054a048a89152e020e6ae8a9480f7000c003800d10f640744b7941d05560e9c81a807b0f5100c6001800d0002001c9f3887b0bca22bca9781ab283a0aac1d3402b805600045418381001a21ec54b9311077d00ae5398c2b000600045418381001a001c9f3887b110e22240618341005621f44b78b2916622c9ca1d94530bf6129c8f78293121900ae5398c2b11120d0444380c3064e17ac5c08a3114ea34e4387888100022a0c1c083a9000e00c401585a10b7a16fc1d3808310d60ae4472801d1525020e003800d00022a0c17282ff009601364e18aa8809732544c183810fe6210c53f89bb152900ae387802b10dd00c62f5800d0002001c9f3887b060a4bdc5658acd15922b0c35a93e5214a514c55f84c508722424aa289f48057003417f8a93214a416ca258b37243e0076033843c800f003443d80011506001c00e802b00fe2a6ca378c2f009600c40268b0b283a) (ReplayFast.packedGroup 6 0x145c027407d80fe2a640258a8b0096020c39a808b08be15fc0058f3300022a1403e8a8f1c3203dc01886430dce17b45498099238a00442418b7d138a215c0ed914f16862a0c543807314e6296c69a89ef07d9026603e8a8f0afe012c0058f331c3203dc01885ed0e6a190c2bf800b10ae076c04d8e730b09022e03f806910dd020e2bf804b00163ccc03e8a8f01ee00c43218a8b0bda039c0868a0480fb012c03bca8b00063f82034c8570016397c07b80310c8615fc0008a8505ca0bfc1798f3315064d4471982910a8229d453c8a7b151601d44eb8983192a282447f854520962a1c54c8a7f0172296c2ff9355213a0fcc19587fa8097002c72f806100d2012c42b857f10f2002c72f803100022a140828875290e407454d88e5038e3d4c5398a77198630ac6cb83591622440c90c4069809600c436d809f10f2324443a8a9b15322a2454b8d1314fd012e0008031150a2a3c02580691506020c03b86db192221cc54d949515322a243528a0d11fe01f453f40838016397c030407da4d62a1a03bc0691506217c0258001151e00c4321800b10e6397c54d85f1160e04f2034c04b151e0004018864300162a141798dfd10e62a6c47288570be2489454988470589012e42b803100160004542804b2e320bcc6fe8a5f00f9012e0418a8f0a9a2a4c034808300622a4c0258077150d012e5418a8f00622a5c53f8a8700962a62041c0310016000454286db013e324403ed01d14fe2a1ca838a9917ce2a2203bc07f0d260182025c001150a0a443f888cd0ee6407471c8a451486012c0ec4069952e00045428a8305222a3c018800b2dba3dc4b3988b9203a2a645448a25037a1dcc432850280c301fc0558a9a80af1ca47c88d85072901565328bc123a9012e03895f2807b002c31385b31e0500c60058a90805f00340059507001a2a645438a7f152a00045428a8910aa1f045f3401780022a14148899b0dca2ff400c9432801b2a5403f8a9b006a003439d8001150a215479d88b91846002c017877a801b01fc54d800315162a5403f800b002e1a3c660800d006229cc0348a9710f22a3c548885500022a1401cc95b150d00c66608001150a2a6c0058a17185600c4ab4837b2c061ab45848d091716191c6164031985616cc6608001153600c43a7887918262a3c0408a93108e00e42f895d88073000454286ad0d921e3c6158337108e285c547898b10aa002c5568b092c6605cc19783430bd617f44b491b712120ffc1ed86cf09d600f448a8095062d00c66178deb0d922a4a006c00b001900be179800d801a2a0a00bc68f00fe002c0008a85293e53ba005c68f00f2000454285bd005e36dc46e800b10d221b41728031180a2a0c9a8946f002e00cc4c18a751c6618dc0318582806700045428a8305224642018c029005e36dc03e402f8b7a00045428029005e00c401980390f961d0c5419351255a524c54686e5182e009455e8ef704b2043c009804b06de134c0c38165039e4c7c259404b805e00c4019802900022a142de80390f964ab49a88a8310b2524c5468c17004a5844615810f157e2b3c3a18881207e2b2c05f80550aa61c5c2d696a7086201bc5da4039805e00c401985bd0002015cb8c91130e6e2a0c9a892ad05ca2164546814f089a319c3dd8552806716f40148881239259cc6a8814f036100c601488810b7a00bc0188d51239237ca018c02f00520004542803100ae5c649a8803310f206fa018c02f0b7a00a40008a850f964d449569493006200ce5478237229100c62de87cb15061d0c01488810d8e41e4212801310f2407457a816b0306134a017c5bd00520004542803100ee2a1c017857f10ae4cec0198a9901a223bc9738acd10f2099c42b857f00022a14014832f06f62a3c483864b229229ec47f83af05ca429c81f8acb2a6e00e2019c02f150e01dc0188a7f1532215c0008a85005216f40198c830e1e1ca46658a8f0c9615345448a950f8206d401cc0bd270500ce0008a8500520cbc1bd8a83213a266c5fe8fd5229205b454b402f80ee00c42de8033005e2a3c665808319062aa40458b4080672a1c03b80310b7a000454280291532012c5548a9d0066009407540338b7a00a4440800115522a7404180391cfa1ca49978f8b294a00cc38387e510fd012e0008a8500522a1c0308a80805f171403b8031005e012c546402f8b8a0004018802911022a0c3b6885901322d04017887e813329fc045c5bd00022a1454188591c020a4403b876d00522a1c197909d1e7e266c3728b3d17fa1ca47098c852039020e2de8ccb10de1b1c212861120b642f4000865710f20f52025c5bd005222040008e0122e60084343804b10fd01de54c8a870062053c014888100022a141bd832f00ee2aa455b8aaf10ae5abc96c92c1011a05a203bc001150a00a4197837b1986053c440826715262c1c5468785237a215c96c901d0c9605b2018c029110200c403b82e514be37ca03bc029110200c403b8a5f0b1200045428a99065e0dec3ce831d04ce2d6c1d788550bc6583203bc001150a00a454c8eff000201dc1799351006200a45438a7f063a2a4a03bc03100522204000805714be1afc0659377072d019654e8abd15920dec18e40578052220403292dc806316f4014869b1922019403b8248805f00bc01488810b6e0004542814f006238048b980210d0e)) (q (ReplayFast.packedGroup 6 0x2c0158e5f005e00cc01c803b0b6602c4540403b801a002c0008a85074e2a042ca8e32807300cc0058e5f001a2a6c4c785b3074e2a040008a8501462a1a019d46f1c5e0be401e402fa93e002c72f807f153600340008a851f7e212c009ca81001b012c01d800d05fe004c0178033007a0232017c013001a012c0058001150a01fc932814d153611cc07b801900062cbc5818a3910aa4aea009c00d0076004c01c804b00022a147178083005e01fc54d8223185e2c1c95e8a86805f1a3c01c804b1c5e000400680832bfe29d464a803b006200bc5478a8900da2a349158a948067003417f803b00261d0ca268198805f0bfc24c8104803b5a2c686400d805e2a6c005804b0076010400683a70072000472f8e2f006657fc02f8a9514ea29cc69c8a97008a320c2d0801d009a50042c5401d809600e401d802f15360104006800b1cbe017c0198e2f00020e9caff8a7314ea34e454b8045152a1f2403e80df039249040b58c8d17b619cc6c2801d09f6458472093152e164ccca4c84bb0bd10116387873b24825092020c02f1536000c01d80390096002c0008a85203a512ca4a83ab11ca01ac02085b3184231741728a8326a20a448ab8af4808301ac005802f11ca012c0008a9b000600e401d944b075600cc17980d30efa3374031402f80022a140178a8305221db401c804b00fe40740058e5f26a22bd48ab8a94805f012c54a8031007221d454780410c7a22e401d804b00fe40740008a8510aa2a1cb058a7514ee32546cb802f00d20112020c04105e600e443a803b009601fca258031001600045428c21150e397c7178f010cca2a5c1bd8a9505aa022c0d14041807201fc80e88750076012c0058a951cbe2154030403b808200ec3a082ff2ce655f428b815d113e042a020c03b008201fc40a810a8083004401d808501660102042c00b1a2e0102035c04b152900ee0258a95009600e46f58031001600045428091151e02142ab80030bda151c07b8a9b00fe407403582f3013200ec00484ff023e397c92c867306ea03fc1d1822d0c7a215432092cb14e60a6471289ef0352175c04a83ef09ea2dda04cc003153601fc2ab80f7151e00c40dc8a9880d700e40488a8f010a000c54d807f203a155c07b8547009637ac0058001150a2a0c148885d128e29d404c82ff2afa1b4c45c806a8133024454780850a8e155c07b8039150621740258deb00022a141488923144e000c54d809914fd024601c804b0016000454280df10ea397cb3985bf1536070c61782e505e62a0c9a880330522305c54b8c2b0f920efc57a9219132d0216048809b151616fc62e8c8311721c3c3a38039203a0bcc2e2804b1bd600c400580010c7a21543208a751a721bd4379816b08622f6c3398e4101fe19a49ba808500a9026e04882f30b8a00e4025800b00022a14b398c4723be1b4c5988b03165a042c2d088b9164e3c4c03f896f1f4e162c599837b249a01bc3768e4c81230244b398a8a812317140258090813337ac440807f203a00246a4408d80322a3c01881d100620064547863d0016397c3928001150a03dc046891710aa190453a8a7913ae28240738998811b2cbc5818b33280621544624039807221cc085403380160e9c72f8032807300e4b39804b011a21e4048c00126a2002c72f8a8515060a443b68031151e18f454a8edb1aea29fa046c03900160bcc43981c2807321cc01c408b95121f043208a7503ca2a32041d3ef006100e601c808b00022a14025800b0b66308462e82e505fe003472f935107a221e40418a8e8117012c00588b911ca017c01c803d001900e60258e2f00022a140188879151e00e403ec031151e012c54a8a75192a2a34034d34d151100ce00093510eda00ca02fc0010096002c17282ff05e600349a883a7006700cc69e8eda809f00045428a830522075c8a58313064e0ada025c04b009e01fc439901c809f013c025807f0062002c0008a8500be00fc3948ca910ea2a3c03487251cbe18f4030883b15322164541877d112e224c98a87ef00a20ffc03e8a0514ea039c675818c80fb1c9407b819680c300c4547863d0016000454288ad14f2282403085ed125d01860308b3280d31ca400088730b663cec4498c7c80bf012c03f805f153101865818b1517ce2a9a02fc05f009e012c03f80311952018495b8a8b15122a4c8618a9680c321cc025405f809621cc0008a850096018445c804f0c4e01fc654803110ea2a3c31e805f14822ff46758a8680bf330c02f4061809e012c313807f000232a466185b30062002c542887318ba2a0c72f8b8514ee365c02fc8fd06b1012e0258a8d00c201a403e87370e52002c0458b0705e6525454d8003006202444728c5d184211cc599887900bd022e03e872900d252540008a9b0016022c0468b072cee17ac04c887915fd02663948fe5236d0236541885900022a145308bfd011a38d2045ca8310b200040188a8f152617c431e8847027901f6034807c81071db40858a9b006217c45418001150a020c418883500e21a9c0008a85133e26744c189ef1a2238742eb4083953600c42f88a83292a00045428a9914fe3e0c4ae407d9536000c00588e51e762a2a034ca9b0016397c0554061809e405c65488b900c1013e546804b8096042c03f800b2a0e15fc025800b00fe01f439487ad0116170c640836700d2) (q (ReplayFast.packedGroup 6 0xc0417283a9150a00b401481af2a7208a4a8d879711760cd41368b5e805b0004542838716ae2d4c5568db904e23c9200bc00700022a1445c88d511c253ba009c00714aa21b460688e11b7100360068a89000e16fc9fe82f714aa297c0894011800e0bdc77884ef0e52015c34e84fb18760644212937f13f6136c07182b51ef21144088400d800e00340088a891fb216fc009888110ea21cc46a80b3230a40747a98009151e2a0c42f8001150a0a4454c8a81152e29fc549823f1529004e0038fd91506217c3378013102a37ca009c00700022a146488f5314be22e417e94ee801b001c18085311511001e0038a86801700944f0400780722a0c0008a8506ee001c01680312a0a002c53a80cc8017001c5468013002e00e454182e7109e0004542832912ee376c09f83771306216400692ad2e7a00dc8768031005a5414019819b000e002c3218caf14e629ec47f833d0076155c621854f0d623cc200bca93002e001c546401780722a0c42c8031005a541400982e700022a1419483770066066c003800d255a002c3218caf0a822a6453a8a7314f601d40398d411316009447f823106262a6c093803b10ea2a3c2a680170b420ac43059060802f325400b403b995e29ec47f82e7065208c453a8c950a8201cc03a885906ee2a2c7998545002d00ce0038032802f05e40bd400780722a0c006800b00022a1400380f70076217400b8f1080772a54006801700722a0400380f700760004541802d00622a14543837706522a641b4899f12ee46bc6ad872906ba0de200bca87006200e4541803b000e005c54d802d151600fc549872501ee35ac69a8a8f10f2041200bc039150621640008a8526a2002c72f80070afe0034956803100062b0458182e7004a08f44c0899d14e643fc02e4007950e00ec01c802d001600f437380170c4e23940034017800200e4541803d0dce002c72f800d005a00c4a138249002e297201eca95002600f436085b30afe00e40068bed0e5222e40208a8f008a093454d404580022a1401c8a8305ce0ca41bb800d255a00b4018884b004a17c473b8981133a0e241e78c7b1532042484e92f3024608140a582c7129224c45f94041805a002cace403d802600ec006800100724ab45418a8506520b9c01e804100962abc02680452e79013601888cd00722a0c0008a8512e62ff45c382d6809700c402088cd00722a0c1738001150a0ddc2d9800d255a189c54d8025182d01160288166807b00b454c803915060b9c0008a8506ee00c44668f9b133e266c4c18bfd05ad00ee01c8a83005a00340058001150a397c42c803d1f7e00ec39a874128b61f1c538403b801a00e401e8cd7007500f601d802d00161d2c13c403b807a00ec08581ff152500f601c800d00022a0ca499351255a0d6a01dc02d0002003454c80f700722a0c42c9351255a00c400c8a8f0c7a2a5454587c10d5a151c9654039805a00340058001150a00e401e8557000603dc54d803b0d1e01142dc95291f7e07fc54c883d10aa2b2c5868b5b1562578c19482ed04ce415a022c03d0062155c01d8019151e17b454a80e9008100ee01e80031536002c336800d15020004542800d005a00f401c97190aae340401d8a9919860f7c018872505162a1c5498a7f151235ac19485271a6e091441f86b10d661e1c3c48b8f180d00ee01c9719007a34040018a9b005a21d45478a99005a000c54d8873203a1ca40068a81006217b42a3800d07be00045428a870aae1c9401d8a451512252c53f403d9516010401e8a950016397c01c85b3005a00340188001150a5c641ef804515362394b088bed00ca00944ce8a9314ba46cc5514045805a5c64006887510e640745408031151e18f4543800b1cbe00b40008a8514ba3e84675403d808a0be401c803d151501160068031001600045428e5f10aa01043e08a8706f62a046c78fa106d101060168a98807300b400595070072002c0008a85008200645478e1900260a2c07b802d006238bc7808a8b2c162a542f68a75128e1ab47a38a8c8083010401c802d0062002c2e1897b2a0a03dc006800b0002095a020c039008201dc5474041807200c40e88039151600e40058f330b8a0004542873500260a2c07b802d0062010445c8f0115322a1c546837b10ae072c458808723de11f449040418072002c39a8013005a477ca83800b1e66171470c8a8700022a1400683df005a00ec4cf8a5c80770ca414580f713ae25dc2b091af1ed20a9201cc013007600ccb8c9373005a0034018800b00022a141458039117252549fc866310ea47fc547802f008a233488e8b0500b21e4c48986ad08720102022c02d001a002c5a0940b27fe23a4538885b008315346984039805a2a6401d80332e324dcc01c8a2f000238bc01680310c7a022a01dc0332e322a52019ca8d0016397c54388570062190c016800d00022a148348a7b11fe0ff2017c2b1151900b6006807f0016397c0008a8500661dec03f8a9b00062a2c0068a81001a00bc019885915060004542803100fe2a6c3978f35005a16cc79d80111846164c5448a87007629fa016c72f1e7601fc000844509d203bc20e802d01022f1c716964d030a032474e887e807720e454982a119da03045474033805e097c03f8a9b00062a2c01797190016397c000807f1536003401d96390e2100be03f8a9b001a) (ReplayFast.packedGroup 6 0x6c717801f05562a440028156803f005c00388df003e009c434401f800e002c43a8017003638bc00c902f153600045428027003e18440104027800e002c00c8017205e21d400d8e2f1536000454285bd004350b4a77401f8016006443a800908be15dc2ba80a1231a21e47f692508037006400388df0012117c2d98ead1e76538ca0d847e802f002c43c800b002e2a4400c800908be001c2828239184d005e00588751536002422f8001150a19bc45e801b002e50a42ca945c802f002c00c800908be16cc00b82392d365cb200bc00b000e21d454d88bd0cde006400080168037002c0038875153622f43378019000218dc1d38063002f308c13c82f70f29002e00b8a8b0042006c547800900022a140058a83070e007c54d86e9117a2b0c56589070efd007e0008a8500162a0c0108e2f151e006c31e800908be001c03f887315324074017852711822a5437c8fdf0e2e29fc59f852f2b862d22005c01b001601fc8a9800700162fd4387800908be006c337807f004221cca2e901d1c5e2a3c31e8001150a55fc53a8a771a72365c00f95c3284a37ac42796090a9a2d046d48b3e803f001c005887300fe00847178a8f003618f4abf8a771b2e29cc4f78bf50e1e407446a866f0012117c0008a851f7e1d3441a80711532175c68685eb0ee2228c00f8c0e8017002c2d0800705ee0084717801b0cde00045428a9b117a009c46f91e103fa53ba013c01b117a2a3c2f8863d001200045428027005a149c66683f1158500b60048001150a2b3c5a080250091002e547801b0c7a0084004800700022a149fe8bf129c62a6c45c85f1004e00b44ea934d00162b3a016ca9b1c5e001c00081b100a65402013ca8f003617c40048001150a2b2c59e8b65004a280c8794021952a006c00385b300424ff45f888b929c619bc0008a8510aa37cc029877a80432a54000801b0cde51bc5418a8f0c7a16cc004845f000e2a14b96821b0b5a2ea4271806f0a3610a4029802115361ba445e87c316ce54e2010c001150a0e1c003807f10e6303480e82e504c222da00dc01b1522005c0038027165e127ca378020804f215401080171515008601488810b6e001c470800908be00045428c211e76127c10d82e506025cb454192ad0c3a2e6c20e85ad070e552c037840f059622ec4c08025159d006e547801b000e000454288b911aa238446f8a9b158e2d4c59c8b57004a29cc4ff401b95222a0454a8a8f151a00045428029004a2784004922b1bf200240008a85005200944f08a8f151a48ac2d089810516001c24f886d15060b9418083872321005e001802915222a3c2f680090c7a006c001842e801f23046a3400d8006002402187ea80132a2400480f7000e0004542800d0e82240400b8a8310b20084007807f24e200e2010c0072b86042a00bc0070e8224040008a8505ee13943ae8bf51d76006400794a715362a3c0018b27165e2ccc4ff8a73268a0094560400d801200c401e803f005a009c717800700022a140068bf500762a6c01b94ee801b00b40138e2f007e005c00c8e1901ee001c0008a850e8e003444080291e023efc020802106c20d8c880804506ea012c4398deb203a4b2a025c001150a0a2c87188c1159d011600382f705ba03646bd4021910200a400382f7004221cc45182810f6604641cc810280432bac88080210cb101067998019151e001c17b82db05be0dd40378041229e5bec4608b388083325453a8799152900fe003803d2222022201ec027000e1d2c8178bf50019009e00382f70e6a4da401e80470bde009a01ec00705ee4da454d80030e6a00ec5958ea7005a3d145938001150a2b04a778025031229cc0a18cde8077001c2e08dd480630024016803100762a6c0048034807738c400480f7000e0004542807f1bc6566c6bc8b7280632a0c01680f700322a3c018800d035e2a2c01d81ed11d22a445498129152900ee00c8f011c3200045428a83070e0a4471880f714b623649654031805a006470c80f700022a1403f812b15363c040018ea7119e296a016c0f7000e000454285b9005a063ca37803100fe458c6e1812b00732a6c7df803780063a9a018c007005a063c00c8a8f28de2a0c2dc80f700022a14006807b230a06bc7df89530a8e2a644608ac7155a2d440a2857116a500b62dc800705ee4ff46809109001b2a6c00184de801300345448031000e00247ec80370b7e46144098d171be5002601e80071fb200dc2df800915360df401c88b9117a00b201cc00706fa4b7401c803a807b001c18085308073539496e8a9b000e00045428e69153200e441c88550f3a0bdc5ad8a4f028a1e146e3822e8077001c0008a8517e2532c01cd46f1ccd00260038fd9006e16fc0008a85110221d44398627050e23549fe816300520024547802d150651bc31e8a951f7e023c460815b156900de31280068063001c7ec8001006216fc0038fd90072461401b4039800e0df40d84037800249240038a8510e64ff403d82bc802b00542f889ef185600045428fd1208e24345fd8c890bb20c3c35b8092806716cc00382fd0971004e31b863d04de2a3a002c8bd10960012006c00d151215fc00380011fb2004c018cc911ea6297c45c88d506020bf435f40138b7e001c7ec857f00260bdc18082fd27ce205400b802d800e3f642df801305ee000417e92ad1506)))) (q (q (ReplayFast.packedGroup 6 0x2e140508a73236e262c9a7804f1d5100760018005000e204c5484019800e00140018813074d00560018005000e23541af836508d9003e0058007000a000c40982fd00122a6454880151536003c6668ded10dd0056373800710ea235400c801d151d003e005800908be003c0cd86e70e9a2a6400380050006204c54888c10f82215438d8a9b199a2a340108013151e2d0c0f185f114ea29cc3c58d3913de05bc00a400f8dce001c0028003001e37b48c2800b000600140038a7f003637ca010c00b000600140198df2801f002c54c8007000a000c4098009001e2a3c43a8a9b199a2a42007c6e7001e002c54c8007000a000c40980090a9a007445c83bb1b1500760058a99000e001400188130012315454885a111823f7a00dc743103d00660058007000a000c40982fd0012117c0008a8510e623540e680f5001a3084387825915062d0459c83870a4e2304a9d400f800e0014001881305fa003c43a88d518423c02007c6370016001c002800310260bf400083a70b66308c031811b1aa204ba006c007000a000c40981710399002e007800d000600240008a8500160e1c03f8a9b000e0014725881315222a3445e877e801f001c00282fd008e2a52006c007000a237c6ff8a7f107e000c0048001150a002c1c3807f1536001c0028e4b10262a4454688bd087231ac69d930c8017002c03f8a9b000e0014938800310f206ea005c007000a370c0018a8f001615346f6400b800e001417e8047152a001c00180051b8637b45478007000a370c2d08be30e1e000c409807f1536392c1d382fd008e002446f8dff24e21fc4915815913c2325461589ef14ea002c54180550eae05ac62781fb16a220cc303400b801210e40038003000a392c17e80471c5e370c2d0881300fe2a6c1d3927100022a141488ec7160e34c445e86ad16a1000e03c8007000a0bf45458003153601fc46a80f50016570c053400b80f2002422f8007000a2a2c0018a9b230a170c43a8a8f11aa01fc005972316be2d449938bbb0019002e0028079000e2a2c0018a9b039a21d454785470012117c8c285c30e1e0d7c46a807f2e3e0bf4b8b86ad0d5e002c31e800f0bda23045dd8916801f01fc7c2400b80f23c92002c01b0002003c014800b0006006459988bb000e23840028c3315dd006e005800f0052000c2aa8006801f006400580f7000a00240038001150a006c43a88d52b362a3c00e8fbf153220ec42c8a8305ee48945488a8b0c7a117c2f6800f0632281200ec01916e1006e54d800b00690066015800b8032001403f8a9b1b6e50b4005401980160064b18802880332a647c0800a802f21cca53400b80320014003800b0e6e5c64acd8c271506005c54d400b9502006c03f8a9b00160014003872f20de027461784ef05ca0004542926714ce25dc02d401b9532001c00d82e526c62a4400d82e50016002422f8cc3003200140038527003a21d443988d5181a2a3c0178a7f086e3c040128681020e00841ba936b004d008600c800908be001c017852710e60b946068875151e0094340800b203a00842f58437058223541d48001150a22cc5398a771316365c68687712842228c1458327062a323c3dc402788f60f82012d01d14022ff40568dec8043117c01785270cf628045fe8448803b006400580010d7d006e00c800b00021afc00d85bd0016002422f8cc310e6407401080710f362d1c6f0800915923fc400e402190e6407400d8a7f0b7a00940108a80804b00640128b388043002c549887300420022012c0012cd62a1200fc7bd1a19006e53f800b0012117c6618019000e000400d801f10ea21cc11393fd203a069c540802183be2a5a00fc01b00022a1454d8c4b1501006e0058a928033002c002800908be001c0008a850b6637140a78019153621cc31393fd181a407454192ad05ca0e1c42c801b182e3efc518807114e22d1c8ee8a928037001c2d9801915364ff4541800510b2000454283870012117c005816700a2303417292ad1b8a189c6618873203a21d4547814f14fe006c04788c10c7a22dc5af8a730d5e3554567401b958e2d5c5a8879b028a3f34b5a4019800a002c9a98001150a002422f80070b6637140a793fb110200647df8a8119862a6453f8a93045e1e147ad4019800e16cc6e287370151002e002800908be001c000872902aa002c45c88d511be2a6c00c90a904f20bdc0a34019800e002c46a8a9b11720014004845f02aa000454280171506006457e8b392e32215c7344019800a001c394800908be055400588b911aa2a6c00b8a8305ee429c2d083a711be0004542801915862d04012852714860fc465888792c822cfc2cf80d080330014003800908be055400588b911aa2a6c00b8a8305ee429c2d088df00022a14b8c885701a24cec54c8d130a4e2b3443c8a8f069649ea00bc3a700022a1411b8ec68017001c002872917da0ab4541800b10be37b2005c00908be001400381550e523cec1568a8300162a0400c8f01002d0066004845f000a001c3948f3b244a0b941568a8300023af41ca816b250e2a1200bc001150a26044c1802514ea2a6c03f8873203a34ca005c007000a1ca41568ebd0012117c79d839502d62a0c91282e502aa000454288751c622a6c1c39287074e26044c1802514ea51544584005800e0004542800b10ea006454d8017205e) (ReplayFast.packedGroup 4 0xbf4067401f802a0074005901d00362a3c00c80071172235454d94871c62078a00ac01b0002005443f400d80360004006887e80370014001800710262a440058a99000e21d454d80030012117c002800f0032002c409801f003621e44a8901d03ba5c640088b3b1986291a00dc01f0012149c00280030002003c00c845f005e002c00388751026529c00982fd150a2a0c7638a771b2e21e480e802100361ca4a2681ad086226e46594021800e21d454d800b000a000c40994a70012117c0828c2f2159007e43c801f10ea2a6c3c280090e3a0064005901d148e2cfa00fc00710ea2a6c423878500121c74293800b000a000c40994a700022a143df86af120a391c00f8a83064e04e4a1f400f801e2a5200cc00f152a001c00280030b660bf461088b9230a308c009800b0012117c0008a852152472410f8a8302ce128c1c38ec700ce1bf4229870114e653744c5804f026e054c0118135003221fc0998f650edd006600180050b66002422f800705fa42a4000800b2392087c0b380670946114ca6e8c230e022a1454183870026308445c8ec714e6262c027813702a6008c09a934f0621004e0058003000e001417e8001150a18dc00e80190b6630846119375178e461445c863d00262a3c03191c908a61c0410f887929c22a0c80e87af070e)) (q (ReplayFast.packedGroup 3 0x742f880050002002c409801700262a142a68857001e278464a8c2b13de29d418585d700e22fea007c0050006003c00c800908be007401780150f7635cc00382fd001a5c64409801114ca537400d8665151e002c714914f086201bc25b9478802b000c002800710262a44006800f0006001400c97190012117c0038813002221cc54d80152b76002c54c401580362a3c0038003001a21cc54d85f1000a003c00c800908be00bcb8c800b10260044661801300450036006800f000a007cb6e801f002a0064004845f003a00bc005901d00362a3c0098cc300422a6ca4385f10047025c54c4021800a000c00580071026) (q (ReplayFast.packedGroup 2 0x440078a8310b2002c0038003001a21cc0028813294e004c0008a85070e22c453c8a091536006c54780090be21baa008c00f1506216400580070006003443980051026529c0098001150a0e1c4588a7914122a6c00d8a8f0032002422f8b39168200bc287400f80322a3400d8a8f000e000c00688731536) (ReplayFast.packedGroup 0 0xe000c00288131522))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1835596 : (runProg 6 (evenMask 217) (s1835596,get4 s1835596 0) p1835596).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1463 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1469 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1474 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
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
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1816 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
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
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h12 h60 h63 h76 h122 h123 h125
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3903 u12 12) u76 76)
  have u66 := (R (R Z3904 u12 12) u76 76)
  have u3 := (R (R Z3943 u12 12) u76 76)
  have u67 := (R (R Z3944 u12 12) u76 76)
  have u8 := (R (R Z3979 u12 12) u76 76)
  have u72 := (R (R Z3980 u12 12) u76 76)
  have u124 := (R (R (R Z4029 u12 12) u60 60) u76 76)
  have good : Claims4 f s1835596 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2880,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1057,Z3758,Z1057,Z1057⟩,Z1695,Z2341⟩,⟨⟨Z519,Z3158,Z519,Z519⟩,⟨(R Z1212 u72 72),(R (R Z4016 u12 12) u76 76),(R Z1212 u72 72),(R Z1212 u72 72)⟩,Z1833,Z2460⟩,⟨⟨(R u71 Z730 71),Z3341,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R u124 Z1419 124),Z4090,(R u124 Z1419 124),(R u124 Z1419 124)⟩,Z1979,Z2630⟩,⟨⟨Z926,Z3574,Z926,Z926⟩,(R u63 Z1541 63),Z2179,Z2761⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2903,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1097 70),Z3784,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1731,Z2368⟩,⟨⟨Z610,Z3200,Z610,Z610⟩,⟨Z1277,Z4034,Z1277,Z1277⟩,Z1858,Z2482⟩,⟨⟨(R u1 Z795 1),Z3405,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R u125 Z1469 125),Z4108,(R u125 Z1469 125),(R u125 Z1469 125)⟩,Z2022,Z2663⟩,⟨⟨Z956,Z3617,Z956,Z956⟩,(R Z1583 u127 127),Z2223,Z2790⟩⟩,⟨⟨⟨(R u1 Z383 1),(R u57 Z2927 57),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1130 7),Z3826,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1768 u3 3),Z2387⟩,⟨⟨(R u6 Z651 6),(R u63 Z3272 63),(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1322,Z4052,Z1322,Z1322⟩,(R u6 Z1909 6),Z2541⟩,⟨⟨Z856,Z3469,Z856,Z856⟩,⟨Z1496,Z4128,Z1496,Z1496⟩,(R Z2062 u72 72),(R u124 Z2687 124)⟩,⟨⟨Z986,Z3661,Z986,Z986⟩,Z1619,(R u124 Z2266 124),(R u63 Z2811 63)⟩⟩,⟨⟨⟨Z453,(R u124 Z3095 124),Z453,Z453⟩,⟨Z1174,Z3873,Z1174,Z1174⟩,Z1800,Z2419⟩,⟨⟨(R u7 Z694 7),(R u124 Z3309 124),(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R Z1373 u123 123),Z4070,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u70 Z1947 70),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R Z892 u66 66),Z3517,(R Z892 u66 66),(R Z892 u66 66)⟩,⟨Z1522,Z4151,Z1522,Z1522⟩,Z2138,(R Z2722 u61 61)⟩,⟨⟨Z1015,Z3718,Z1015,Z1015⟩,Z1638,(R u125 Z2305 125),Z2839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2885,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u6 Z1069 6),Z3762,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1704,Z2346⟩,⟨⟨(R (R Z525 u67 67) u76 76),(R Z3180 u61 61),(R (R Z525 u67 67) u76 76),(R (R Z525 u67 67) u76 76)⟩,⟨(R u57 Z1220 57),(R (R Z4020 u12 12) u76 76),(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1839,Z2466⟩,⟨⟨Z749,Z3372,Z749,Z749⟩,⟨Z1430,Z4094,Z1430,Z1430⟩,(R u71 Z1994 71),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z933,Z3589,Z933,Z933⟩,(R u63 Z1549 63),Z2194,Z2766⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2908,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1103 70),Z3791,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1742 u66 66),Z2374⟩,⟨⟨Z619,(R u63 Z3230 63),Z619,Z619⟩,⟨Z1293,Z4038,Z1293,Z1293⟩,(R Z1874 u5 5),Z2486⟩,⟨⟨(R u1 Z806 1),Z3413,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1482,Z4114,Z1482,Z1482⟩,(R Z2033 u8 8),(R u124 Z2675 124)⟩,⟨⟨Z966,Z3633,Z966,Z966⟩,Z1587,Z2234,Z2794⟩⟩,⟨⟨⟨(R u65 Z396 65),(R u57 Z2952 57),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1146 71),Z3830,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1777,(R u63 Z2392 63)⟩,⟨⟨(R u70 Z667 70),Z3279,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1344,Z4056,Z1344,Z1344⟩,(R u6 Z1918 6),Z2562⟩,⟨⟨(R Z866 u2 2),Z3488,(R Z866 u2 2),(R Z866 u2 2)⟩,⟨Z1502,Z4134,Z1502,Z1502⟩,(R u57 Z2072 57),(R u124 Z2691 124)⟩,⟨⟨Z994,Z3670,Z994,Z994⟩,Z1624,Z2280,(R u63 Z2817 63)⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u76 76),(R u124 (R (R Z3099 u122 122) u123 123) 124),(R (R Z468 u66 66) u76 76),(R (R Z468 u66 66) u76 76)⟩,⟨(R Z1184 u8 8),Z3877,(R Z1184 u8 8),(R Z1184 u8 8)⟩,Z1810,(R Z2432 u127 127)⟩,⟨⟨(R u7 Z701 7),Z3318,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1377,Z4075,Z1377,Z1377⟩,Z1952,Z2595⟩,⟨⟨(R Z897 u66 66),Z3524,(R Z897 u66 66),(R Z897 u66 66)⟩,⟨Z1528,Z4158,Z1528,Z1528⟩,Z2142,(R u125 Z2728 125)⟩,⟨⟨(R Z1027 u5 5),Z3724,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u1 Z1647 1),(R Z2324 u105 105),(R Z2854 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),Z2891,(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76)⟩,⟨(R u6 Z1076 6),Z3767,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1715 u2 2),Z2356⟩,⟨⟨Z587,Z3184,Z587,Z587⟩,⟨(R u57 Z1229 57),(R (R Z4024 u12 12) u76 76),(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1846,Z2470⟩,⟨⟨Z769,Z3378,Z769,Z769⟩,⟨Z1440,Z4098,Z1440,Z1440⟩,(R u71 Z2002 71),Z2648⟩,⟨⟨Z942,Z3596,Z942,Z942⟩,Z1555,Z2203,Z2771⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u57 Z2914 57),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1116 7),Z3803,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1746,Z2379⟩,⟨⟨(R u6 Z635 6),(R u63 (R Z3234 u61 61) 63),(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1307,Z4042,Z1307,Z1307⟩,Z1883,(R u57 Z2496 57)⟩,⟨⟨(R u65 Z821 65),Z3422,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1486,Z4118,Z1486,Z1486⟩,Z2043,Z2679⟩,⟨⟨Z974,Z3644,Z974,Z974⟩,Z1610,Z2251,Z2801⟩⟩,⟨⟨⟨Z421,(R u57 Z2956 57),Z421,Z421⟩,⟨(R u71 Z1153 71),Z3839,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1784,(R u63 Z2399 63)⟩,⟨⟨(R u70 Z674 70),(R u124 Z3301 124),(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1348,Z4061,Z1348,Z1348⟩,(R u6 Z1924 6),Z2566⟩,⟨⟨Z875,Z3500,Z875,Z875⟩,⟨Z1510,Z4140,Z1510,Z1510⟩,(R u57 Z2080 57),Z2703⟩,⟨⟨Z1001,Z3696,Z1001,Z1001⟩,Z1629,Z2287,(R u63 Z2821 63)⟩⟩,⟨⟨⟨Z487,(R u124 (R Z3103 u123 123) 124),Z487,Z487⟩,⟨Z1191,Z3881,Z1191,Z1191⟩,Z1820,Z2436⟩,⟨⟨(R u71 Z714 71),Z3323,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1403,Z4080,Z1403,Z1403⟩,(R u7 Z1967 7),Z2610⟩,⟨⟨Z903,Z3550,Z903,Z903⟩,Z1532,Z2158,Z2753⟩,⟨⟨Z1037,Z3735,Z1037,Z1037⟩,(R u1 Z1655 1),Z2332,Z2859⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z2896,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u70 Z1089 70),Z3778,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1724,Z2361⟩,⟨⟨(R Z601 u5 5),(R u125 Z3193 125),(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u57 Z1235 57),(R (R Z4028 u12 12) u76 76),(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1850,Z2474⟩,⟨⟨(R (R Z787 u72 72) u76 76),Z3385,(R (R Z787 u72 72) u76 76),(R (R Z787 u72 72) u76 76)⟩,⟨(R Z1453 u61 61),Z4104,(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2011,Z2654⟩,⟨⟨(R Z950 u67 67),Z3613,(R Z950 u67 67),(R Z950 u67 67)⟩,Z1566,(R (R Z2219 u105 105) u123 123),Z2783⟩⟩,⟨⟨⟨(R u1 Z373 1),(R u57 Z2920 57),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1124 7),Z3817,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1754,Z2383⟩,⟨⟨(R u6 Z644 6),Z3264,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4048,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R Z1900 u69 69),(R u57 Z2503 57)⟩,⟨⟨Z845,Z3441,Z845,Z845⟩,⟨Z1491,Z4124,Z1491,Z1491⟩,Z2054,Z2683⟩,⟨⟨Z980,Z3653,Z980,Z980⟩,Z1615,(R u124 Z2257 124),Z2805⟩⟩,⟨⟨⟨Z440,(R u63 (R u57 Z3012 57) 63),Z440,Z440⟩,⟨Z1163,Z3854,Z1163,Z1163⟩,(R Z1795 u67 67),Z2410⟩,⟨⟨Z682,Z3305,Z682,Z682⟩,⟨Z1365,Z4066,Z1365,Z1365⟩,(R u70 Z1940 70),Z2583⟩,⟨⟨Z882,Z3509,Z882,Z882⟩,⟨Z1517,Z4145,Z1517,Z1517⟩,Z2118,Z2710⟩,⟨⟨Z1006,Z3712,Z1006,Z1006⟩,Z1634,(R Z2299 u61 61),Z2833⟩⟩,⟨⟨⟨(R (R Z496 u3 3) u12 12),(R u125 (R u121 Z3148 121) 125),(R (R Z496 u3 3) u12 12),(R (R Z496 u3 3) u12 12)⟩,⟨Z1202,Z3885,Z1202,Z1202⟩,Z1828,Z2446⟩,⟨⟨(R u71 Z723 71),Z3333,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R u124 Z1410 124),Z4084,(R u124 Z1410 124),(R u124 Z1410 124)⟩,(R u7 Z1974 7),Z2619⟩,⟨⟨Z916,Z3568,Z916,Z916⟩,Z1537,(R (R Z2167 u105 105) u122 122),Z2757⟩,⟨⟨(R Z1053 u69 69),Z3749,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1673 65),Z2336,Z2863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2881,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u6 Z1060 6),Z3759,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1696,Z2342⟩,⟨⟨(R (R Z521 u67 67) u76 76),Z3172,(R (R Z521 u67 67) u76 76),(R (R Z521 u67 67) u76 76)⟩,⟨(R Z1213 u72 72),(R (R Z4017 u12 12) u76 76),(R Z1213 u72 72),(R Z1213 u72 72)⟩,Z1834,Z2461⟩,⟨⟨(R u71 Z732 71),Z3351,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R Z1422 u76 76),Z4091,(R Z1422 u76 76),(R Z1422 u76 76)⟩,(R u71 Z1988 71),Z2639⟩,⟨⟨Z928,Z3575,Z928,Z928⟩,(R u63 Z1543 63),Z2183,Z2762⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z2904,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u70 Z1099 70),Z3786,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1733,Z2369⟩,⟨⟨Z612,(R Z3210 u122 122),Z612,Z612⟩,⟨Z1290,Z4035,Z1290,Z1290⟩,Z1860,Z2483⟩,⟨⟨(R u1 Z798 1),Z3408,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R u125 Z1474 125),Z4109,(R u125 Z1474 125),(R u125 Z1474 125)⟩,Z2023,Z2666⟩,⟨⟨Z958,Z3619,Z958,Z958⟩,(R Z1584 u127 127),Z2224,Z2791⟩⟩,⟨⟨⟨(R u1 Z385 1),(R u57 Z2928 57),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u71 Z1139 71),Z3827,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1769 u3 3),(R u63 Z2388 63)⟩,⟨⟨(R u6 Z653 6),(R u63 Z3273 63),(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1328,Z4053,Z1328,Z1328⟩,(R u6 Z1912 6),Z2547⟩,⟨⟨Z858,Z3470,Z858,Z858⟩,⟨Z1497,Z4130,Z1497,Z1497⟩,(R Z2063 u72 72),(R u124 Z2688 124)⟩,⟨⟨Z988,Z3663,Z988,Z988⟩,Z1620,(R Z2271 u76 76),Z2813⟩⟩,⟨⟨⟨Z454,(R u124 Z3096 124),Z454,Z454⟩,⟨Z1176,Z3874,Z1176,Z1176⟩,Z1801,Z2421⟩,⟨⟨(R u7 Z695 7),Z3310,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4071,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u70 Z1949 70),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R Z894 u66 66),Z3519,(R Z894 u66 66),(R Z894 u66 66)⟩,⟨Z1523,Z4153,Z1523,Z1523⟩,Z2139,(R Z2724 u61 61)⟩,⟨⟨Z1019,Z3719,Z1019,Z1019⟩,Z1639,(R u125 Z2310 125),Z2844⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2887,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u6 Z1071 6),Z3763,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1705,Z2348⟩,⟨⟨Z580,(R Z3181 u61 61),Z580,Z580⟩,⟨(R u57 Z1223 57),(R (R Z4021 u12 12) u76 76),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1840,Z2467⟩,⟨⟨Z755,Z3373,Z755,Z755⟩,⟨Z1431,Z4095,Z1431,Z1431⟩,(R u71 Z1997 71),(R Z2645 u123 123)⟩,⟨⟨Z935,Z3591,Z935,Z935⟩,(R u63 Z1550 63),Z2195,Z2767⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z2909,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1105,Z3792,Z1105,Z1105⟩,(R Z1743 u66 66),Z2376⟩,⟨⟨(R Z627 u69 69),(R u63 Z3231 63),(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1294,Z4039,Z1294,Z1294⟩,(R Z1875 u5 5),Z2487⟩,⟨⟨(R u1 Z808 1),Z3415,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1483,Z4115,Z1483,Z1483⟩,(R Z2034 u8 8),Z2676⟩,⟨⟨Z969,Z3635,Z969,Z969⟩,Z1589,(R (R Z2247 u12 12) u60 60),Z2796⟩⟩,⟨⟨⟨(R u65 Z399 65),(R u57 Z2953 57),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1148 71),Z3833,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1778,(R u63 Z2394 63)⟩,⟨⟨(R u70 Z668 70),Z3280,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1345,Z4057,Z1345,Z1345⟩,(R u6 Z1920 6),Z2563⟩,⟨⟨(R Z868 u2 2),Z3491,(R Z868 u2 2),(R Z868 u2 2)⟩,⟨Z1507,Z4135,Z1507,Z1507⟩,(R u57 Z2074 57),(R u124 Z2693 124)⟩,⟨⟨Z998,Z3684,Z998,Z998⟩,Z1625,Z2281,Z2818⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u76 76),(R u124 (R (R Z3100 u122 122) u123 123) 124),(R (R Z469 u66 66) u76 76),(R (R Z469 u66 66) u76 76)⟩,⟨(R Z1186 u8 8),Z3878,(R Z1186 u8 8),(R Z1186 u8 8)⟩,Z1811,(R Z2433 u127 127)⟩,⟨⟨(R u7 Z703 7),Z3319,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1380,Z4077,Z1380,Z1380⟩,Z1958,Z2600⟩,⟨⟨Z898,Z3531,Z898,Z898⟩,⟨Z1529,Z4160,Z1529,Z1529⟩,Z2143,Z2730⟩,⟨⟨Z1032,Z3725,Z1032,Z1032⟩,(R u1 Z1649 1),Z2329,(R Z2856 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),Z2893,(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76)⟩,⟨(R u6 Z1077 6),Z3769,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1716 u2 2),Z2357⟩,⟨⟨Z590,(R u125 Z3186 125),Z590,Z590⟩,⟨(R u57 Z1231 57),(R (R Z4025 u12 12) u76 76),(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1847,Z2471⟩,⟨⟨Z775,Z3380,Z775,Z775⟩,⟨(R Z1450 u61 61),Z4100,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u71 Z2003 71),Z2650⟩,⟨⟨(R Z945 u67 67),Z3602,(R Z945 u67 67),(R Z945 u67 67)⟩,Z1561,Z2205,Z2776⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u57 Z2916 57),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u7 Z1118 7),Z3805,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1748,Z2380⟩,⟨⟨(R u6 Z638 6),(R u63 (R Z3235 u61 61) 63),(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1309,Z4043,Z1309,Z1309⟩,Z1886,(R u57 Z2497 57)⟩,⟨⟨(R u65 Z824 65),Z3424,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1487,Z4119,Z1487,Z1487⟩,Z2045,Z2680⟩,⟨⟨Z976,Z3645,Z976,Z976⟩,Z1612,(R u124 Z2252 124),Z2802⟩⟩,⟨⟨⟨Z427,(R Z2972 u60 60),Z427,Z427⟩,⟨(R u71 Z1155 71),Z3840,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1786,(R u63 Z2401 63)⟩,⟨⟨(R u70 Z676 70),(R u124 Z3302 124),(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1353,Z4063,Z1353,Z1353⟩,(R u6 Z1925 6),Z2567⟩,⟨⟨Z876,Z3501,Z876,Z876⟩,⟨Z1512,Z4141,Z1512,Z1512⟩,(R u57 Z2081 57),Z2704⟩,⟨⟨Z1002,Z3707,Z1002,Z1002⟩,Z1630,Z2291,(R u63 Z2823 63)⟩⟩,⟨⟨⟨Z490,(R u125 (R u121 Z3136 121) 125),Z490,Z490⟩,⟨Z1194,Z3882,Z1194,Z1194⟩,Z1824,Z2437⟩,⟨⟨(R u71 Z717 71),Z3327,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R u124 Z1405 124),Z4081,(R u124 Z1405 124),(R u124 Z1405 124)⟩,(R u7 Z1968 7),Z2615⟩,⟨⟨Z905,Z3563,Z905,Z905⟩,Z1533,Z2161,Z2754⟩,⟨⟨Z1041,Z3737,Z1041,Z1041⟩,(R u1 Z1656 1),Z2333,Z2860⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z2897,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u70 Z1091 70),Z3780,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1725,Z2362⟩,⟨⟨(R Z602 u5 5),(R u125 Z3194 125),(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1269,(R (R Z4030 u12 12) u76 76),Z1269,Z1269⟩,Z1851,Z2475⟩,⟨⟨(R (R Z790 u72 72) u76 76),Z3386,(R (R Z790 u72 72) u76 76),(R (R Z790 u72 72) u76 76)⟩,⟨(R Z1454 u61 61),Z4105,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2016,Z2657⟩,⟨⟨Z951,Z3614,Z951,Z951⟩,Z1571,(R (R Z2220 u105 105) u123 123),Z2784⟩⟩,⟨⟨⟨(R u1 Z376 1),(R u57 Z2921 57),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1126 7),Z3823,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1757,Z2384⟩,⟨⟨(R u6 Z647 6),(R u63 Z3266 63),(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4049,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R Z1901 u69 69),(R u57 Z2505 57)⟩,⟨⟨Z847,Z3443,Z847,Z847⟩,⟨Z1492,Z4125,Z1492,Z1492⟩,(R Z2059 u72 72),(R u124 Z2684 124)⟩,⟨⟨Z981,Z3654,Z981,Z981⟩,Z1616,Z2260,Z2806⟩⟩,⟨⟨⟨(R (R Z442 u2 2) u12 12),(R u57 Z3013 57),(R (R Z442 u2 2) u12 12),(R (R Z442 u2 2) u12 12)⟩,⟨Z1168,Z3861,Z1168,Z1168⟩,(R Z1796 u67 67),Z2412⟩,⟨⟨Z686,Z3306,Z686,Z686⟩,⟨(R (R Z1370 u89 89) u123 123),Z4067,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u70 Z1941 70),Z2586⟩,⟨⟨Z884,Z3510,Z884,Z884⟩,⟨Z1518,Z4147,Z1518,Z1518⟩,Z2121,Z2712⟩,⟨⟨Z1008,Z3713,Z1008,Z1008⟩,Z1635,(R Z2300 u61 61),Z2835⟩⟩,⟨⟨⟨Z512,(R u125 (R u121 Z3149 121) 125),Z512,Z512⟩,⟨Z1204,Z3886,Z1204,Z1204⟩,Z1829,Z2456⟩,⟨⟨(R u71 Z726 71),Z3335,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1412,Z4085,Z1412,Z1412⟩,(R u7 Z1976 7),Z2620⟩,⟨⟨(R Z921 u3 3),Z3569,(R Z921 u3 3),(R Z921 u3 3)⟩,(R u63 Z1538 63),(R (R Z2168 u105 105) u122 122),Z2758⟩,⟨⟨(R Z1054 u69 69),Z3754,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u65 Z1679 65),Z2337,Z2865⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2883,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R u6 Z1063 6),Z3760,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1698,Z2343⟩,⟨⟨(R (R Z522 u67 67) u76 76),Z3178,(R (R Z522 u67 67) u76 76),(R (R Z522 u67 67) u76 76)⟩,⟨(R Z1214 u72 72),(R (R Z4018 u12 12) u76 76),(R Z1214 u72 72),(R Z1214 u72 72)⟩,Z1836,Z2464⟩,⟨⟨Z735,Z3352,Z735,Z735⟩,⟨Z1428,Z4092,Z1428,Z1428⟩,(R u71 Z1991 71),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z929,Z3577,Z929,Z929⟩,(R u63 Z1544 63),Z2191,Z2764⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2906,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1100 70),Z3787,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1736,Z2371⟩,⟨⟨Z613,(R u63 Z3219 63),Z613,Z613⟩,⟨Z1291,Z4036,Z1291,Z1291⟩,Z1866,Z2484⟩,⟨⟨(R u1 Z802 1),Z3410,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨(R Z1475 u89 89),Z4111,(R Z1475 u89 89),(R Z1475 u89 89)⟩,Z2025,(R Z2668 u60 60)⟩,⟨⟨Z962,Z3620,Z962,Z962⟩,(R Z1585 u127 127),Z2225,Z2792⟩⟩,⟨⟨⟨(R u1 Z386 1),(R (R u57 Z2929 57) u61 61),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1142 71),Z3828,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1774,Z2389⟩,⟨⟨(R u70 Z661 70),(R u63 Z3274 63),(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1334,Z4054,Z1334,Z1334⟩,(R u6 Z1914 6),Z2548⟩,⟨⟨Z860,Z3472,Z860,Z860⟩,⟨Z1499,Z4132,Z1499,Z1499⟩,(R u57 Z2067 57),Z2689⟩,⟨⟨Z990,Z3665,Z990,Z990⟩,Z1621,Z2276,(R u63 Z2814 63)⟩⟩,⟨⟨⟨Z457,(R u124 Z3097 124),Z457,Z457⟩,⟨Z1178,Z3875,Z1178,Z1178⟩,Z1802,(R Z2429 u127 127)⟩,⟨⟨(R u7 Z697 7),(R Z3314 u127 127),(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1375,Z4072,Z1375,Z1375⟩,(R u70 Z1950 70),(R Z2593 u122 122)⟩,⟨⟨(R Z895 u66 66),Z3521,(R Z895 u66 66),(R Z895 u66 66)⟩,⟨Z1525,Z4154,Z1525,Z1525⟩,Z2140,(R Z2725 u61 61)⟩,⟨⟨Z1022,Z3721,Z1022,Z1022⟩,Z1640,(R u125 Z2316 125),Z2845⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z2888,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u6 Z1073 6),Z3764,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1707,Z2351⟩,⟨⟨Z584,(R Z3182 u61 61),Z584,Z584⟩,⟨(R u57 Z1225 57),(R (R Z4022 u12 12) u76 76),(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1842,Z2468⟩,⟨⟨(R (R Z760 u8 8) u12 12),Z3375,(R (R Z760 u8 8) u12 12),(R (R Z760 u8 8) u12 12)⟩,⟨Z1433,Z4096,Z1433,Z1433⟩,(R u71 Z1999 71),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z937,Z3593,Z937,Z937⟩,(R u63 Z1552 63),Z2196,Z2768⟩⟩,⟨⟨⟨(R u71 Z311 71),Z2910,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1110,Z3799,Z1110,Z1110⟩,(R Z1744 u66 66),Z2377⟩,⟨⟨(R Z628 u69 69),(R u63 (R Z3232 u61 61) 63),(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1295,Z4040,Z1295,Z1295⟩,Z1879,(R u57 Z2490 57)⟩,⟨⟨(R u1 Z811 1),Z3417,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1484,Z4116,Z1484,Z1484⟩,Z2039,Z2677⟩,⟨⟨Z972,Z3641,Z972,Z972⟩,Z1590,(R (R Z2248 u12 12) u60 60),Z2797⟩⟩,⟨⟨⟨(R u65 Z405 65),(R u57 Z2954 57),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1150 71),Z3835,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1780,(R u63 Z2396 63)⟩,⟨⟨(R u70 Z670 70),Z3284,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1346,Z4058,Z1346,Z1346⟩,(R u6 Z1921 6),Z2564⟩,⟨⟨Z872,Z3495,Z872,Z872⟩,⟨Z1508,Z4136,Z1508,Z1508⟩,(R u57 Z2076 57),Z2696⟩,⟨⟨Z999,Z3689,Z999,Z999⟩,Z1627,Z2283,Z2819⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u76 76),(R u124 (R (R Z3101 u122 122) u123 123) 124),(R (R Z473 u66 66) u76 76),(R (R Z473 u66 66) u76 76)⟩,⟨(R Z1187 u8 8),Z3879,(R Z1187 u8 8),(R Z1187 u8 8)⟩,Z1812,(R Z2434 u127 127)⟩,⟨⟨(R u7 Z704 7),Z3320,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1386,Z4078,Z1386,Z1386⟩,(R u7 Z1962 7),Z2604⟩,⟨⟨Z900,Z3545,Z900,Z900⟩,⟨Z1530,Z4163,Z1530,Z1530⟩,Z2154,(R u125 Z2734 125)⟩,⟨⟨Z1034,Z3729,Z1034,Z1034⟩,(R u1 Z1650 1),Z2330,(R Z2857 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z2894,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1079,Z3775,Z1079,Z1079⟩,Z1721,Z2359⟩,⟨⟨Z596,(R u125 Z3187 125),Z596,Z596⟩,⟨(R u57 Z1232 57),(R (R Z4026 u12 12) u76 76),(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1848,Z2472⟩,⟨⟨Z781,Z3382,Z781,Z781⟩,⟨(R Z1451 u61 61),Z4102,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u71 Z2004 71),Z2651⟩,⟨⟨(R Z947 u67 67),Z3603,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1562,Z2214,Z2780⟩⟩,⟨⟨⟨Z368,(R u57 Z2917 57),Z368,Z368⟩,⟨(R u7 Z1120 7),Z3806,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1751,Z2381⟩,⟨⟨(R u6 Z641 6),(R u63 Z3236 63),(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1312,Z4044,Z1312,Z1312⟩,Z1889,(R u57 Z2499 57)⟩,⟨⟨(R u65 Z830 65),Z3425,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1488,Z4121,Z1488,Z1488⟩,Z2048,(R u124 Z2681 124)⟩,⟨⟨Z978,Z3651,Z978,Z978⟩,Z1613,Z2254,Z2803⟩⟩,⟨⟨⟨Z428,(R u63 (R u57 Z3010 57) 63),Z428,Z428⟩,⟨(R u71 Z1156 71),Z3841,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1789,Z2404⟩,⟨⟨(R u70 Z677 70),(R u124 Z3303 124),(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1354,Z4064,Z1354,Z1354⟩,(R u70 Z1935 70),Z2579⟩,⟨⟨Z878,Z3505,Z878,Z878⟩,⟨Z1513,Z4142,Z1513,Z1513⟩,(R u57 Z2083 57),Z2706⟩,⟨⟨Z1003,Z3708,Z1003,Z1003⟩,Z1632,Z2294,(R u63 Z2824 63)⟩⟩,⟨⟨⟨Z493,(R u125 (R u121 Z3137 121) 125),Z493,Z493⟩,⟨Z1198,Z3883,Z1198,Z1198⟩,Z1826,Z2438⟩,⟨⟨(R u71 Z720 71),Z3328,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1406,Z4082,Z1406,Z1406⟩,(R u7 Z1971 7),Z2616⟩,⟨⟨Z907,Z3564,Z907,Z907⟩,Z1534,(R (R Z2164 u105 105) u122 122),Z2755⟩,⟨⟨Z1043,Z3739,Z1043,Z1043⟩,(R u1 Z1659 1),Z2334,Z2861⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z2898,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1093 70),Z3782,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1727,Z2366⟩,⟨⟨Z607,Z3198,Z607,Z607⟩,⟨Z1274,Z4032,Z1274,Z1274⟩,Z1852,Z2478⟩,⟨⟨(R (R Z791 u72 72) u76 76),Z3388,(R (R Z791 u72 72) u76 76),(R (R Z791 u72 72) u76 76)⟩,⟨(R u125 Z1458 125),Z4106,(R u125 Z1458 125),(R u125 Z1458 125)⟩,Z2017,Z2659⟩,⟨⟨Z952,Z3615,Z952,Z952⟩,Z1572,(R Z2221 u123 123),Z2785⟩⟩,⟨⟨⟨(R u1 Z377 1),(R u57 Z2922 57),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1127 7),Z3824,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1760,(R u63 Z2385 63)⟩,⟨⟨(R u6 Z648 6),(R u63 Z3267 63),(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4050,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R Z1902 u69 69),(R u57 Z2506 57)⟩,⟨⟨Z849,Z3445,Z849,Z849⟩,⟨Z1493,Z4126,Z1493,Z1493⟩,(R Z2060 u72 72),Z2685⟩,⟨⟨Z982,Z3656,Z982,Z982⟩,Z1617,(R u124 Z2261 124),Z2807⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u12 12),(R u57 Z3014 57),(R (R Z443 u2 2) u12 12),(R (R Z443 u2 2) u12 12)⟩,⟨Z1170,Z3866,Z1170,Z1170⟩,(R Z1798 u67 67),Z2413⟩,⟨⟨(R u7 Z688 7),(R u124 Z3307 124),(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4068,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u70 Z1944 70),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z886,Z3512,Z886,Z886⟩,⟨Z1519,Z4148,Z1519,Z1519⟩,Z2124,Z2713⟩,⟨⟨Z1009,Z3715,Z1009,Z1009⟩,Z1636,(R Z2301 u61 61),Z2836⟩⟩,⟨⟨⟨Z513,(R u125 (R u121 Z3150 121) 125),Z513,Z513⟩,⟨Z1207,Z3888,Z1207,Z1207⟩,Z1830,Z2458⟩,⟨⟨(R u71 Z727 71),Z3337,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R u124 Z1414 124),Z4086,(R u124 Z1414 124),(R u124 Z1414 124)⟩,(R u7 Z1977 7),Z2626⟩,⟨⟨(R Z924 u3 3),Z3570,(R Z924 u3 3),(R Z924 u3 3)⟩,Z1539,(R Z2169 u122 122),Z2759⟩,⟨⟨(R Z1055 u69 69),Z3756,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R (R Z1687 u105 105) u113 113),Z2339,Z2868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z2884,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u6 Z1067 6),Z3761,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1701,Z2345⟩,⟨⟨(R (R Z524 u67 67) u76 76),(R Z3179 u61 61),(R (R Z524 u67 67) u76 76),(R (R Z524 u67 67) u76 76)⟩,⟨(R Z1215 u72 72),(R (R Z4019 u12 12) u76 76),(R Z1215 u72 72),(R Z1215 u72 72)⟩,Z1837,Z2465⟩,⟨⟨Z739,Z3353,Z739,Z739⟩,⟨Z1429,Z4093,Z1429,Z1429⟩,(R u71 Z1993 71),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z931,Z3579,Z931,Z931⟩,(R u63 Z1547 63),Z2193,Z2765⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2907,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1102 70),Z3789,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1741 u66 66),Z2372⟩,⟨⟨Z618,(R u63 Z3220 63),Z618,Z618⟩,⟨Z1292,Z4037,Z1292,Z1292⟩,Z1869,Z2485⟩,⟨⟨(R u1 Z804 1),Z3412,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1481,Z4113,Z1481,Z1481⟩,Z2028,Z2674⟩,⟨⟨Z965,Z3632,Z965,Z965⟩,(R Z1586 u127 127),Z2228,Z2793⟩⟩,⟨⟨⟨Z391,(R u57 Z2951 57),Z391,Z391⟩,⟨(R u71 Z1144 71),Z3829,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1775,(R u63 Z2390 63)⟩,⟨⟨(R u70 Z664 70),Z3278,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1343,Z4055,Z1343,Z1343⟩,(R u6 Z1915 6),Z2551⟩,⟨⟨Z863,Z3483,Z863,Z863⟩,⟨Z1500,Z4133,Z1500,Z1500⟩,(R u57 Z2070 57),(R u124 Z2690 124)⟩,⟨⟨Z992,Z3666,Z992,Z992⟩,Z1622,Z2278,(R u63 Z2815 63)⟩⟩,⟨⟨⟨Z466,(R u124 Z3098 124),Z466,Z466⟩,⟨Z1181,Z3876,Z1181,Z1181⟩,Z1804,(R Z2431 u127 127)⟩,⟨⟨(R u7 Z700 7),Z3317,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1376,Z4073,Z1376,Z1376⟩,(R u70 Z1951 70),Z2594⟩,⟨⟨(R Z896 u66 66),Z3522,(R Z896 u66 66),(R Z896 u66 66)⟩,⟨Z1526,Z4156,Z1526,Z1526⟩,Z2141,(R Z2726 u61 61)⟩,⟨⟨(R Z1025 u5 5),Z3722,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1644 1),(R u125 Z2318 125),(R Z2853 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12),Z2890,(R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12),(R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12)⟩,⟨(R u6 Z1074 6),Z3765,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1710,Z2353⟩,⟨⟨Z586,(R Z3183 u61 61),Z586,Z586⟩,⟨(R u57 Z1226 57),(R (R Z4023 u12 12) u76 76),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1843,Z2469⟩,⟨⟨(R (R Z761 u8 8) u12 12),Z3376,(R (R Z761 u8 8) u12 12),(R (R Z761 u8 8) u12 12)⟩,⟨Z1434,Z4097,Z1434,Z1434⟩,(R u71 Z2000 71),Z2647⟩,⟨⟨Z939,Z3595,Z939,Z939⟩,(R u63 Z1553 63),Z2201,Z2770⟩⟩,⟨⟨⟨(R u71 Z312 71),Z2911,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1113 7),Z3801,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1745 u66 66),Z2378⟩,⟨⟨Z633,(R u63 (R Z3233 u61 61) 63),Z633,Z633⟩,⟨Z1306,Z4041,Z1306,Z1306⟩,Z1880,(R u57 Z2493 57)⟩,⟨⟨Z814,Z3420,Z814,Z814⟩,⟨Z1485,Z4117,Z1485,Z1485⟩,Z2042,(R u124 Z2678 124)⟩,⟨⟨Z973,Z3642,Z973,Z973⟩,Z1609,Z2250,Z2800⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),(R u57 Z2955 57),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z1152 71),Z3837,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1783,(R u63 Z2398 63)⟩,⟨⟨(R u70 Z673 70),(R Z3290 u60 60),(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1347,Z4059,Z1347,Z1347⟩,(R u6 Z1923 6),Z2565⟩,⟨⟨Z873,Z3498,Z873,Z873⟩,⟨Z1509,Z4138,Z1509,Z1509⟩,(R u57 Z2078 57),Z2700⟩,⟨⟨Z1000,Z3690,Z1000,Z1000⟩,Z1628,Z2285,(R u63 Z2820 63)⟩⟩,⟨⟨⟨Z474,(R u124 (R (R Z3102 u122 122) u123 123) 124),Z474,Z474⟩,⟨Z1190,Z3880,Z1190,Z1190⟩,Z1816,Z2435⟩,⟨⟨(R u7 Z706 7),Z3321,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1402,Z4079,Z1402,Z1402⟩,(R u7 Z1965 7),Z2607⟩,⟨⟨Z902,Z3546,Z902,Z902⟩,Z1531,Z2156,(R Z2749 u113 113)⟩,⟨⟨Z1035,Z3733,Z1035,Z1035⟩,(R u1 Z1653 1),Z2331,(R Z2858 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z2895,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u70 Z1086 70),Z3776,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1722,Z2360⟩,⟨⟨Z599,(R u125 Z3188 125),Z599,Z599⟩,⟨(R u57 Z1234 57),(R (R Z4027 u12 12) u76 76),(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1849,Z2473⟩,⟨⟨(R (R Z786 u72 72) u76 76),Z3384,(R (R Z786 u72 72) u76 76),(R (R Z786 u72 72) u76 76)⟩,⟨(R Z1452 u61 61),Z4103,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2005,Z2653⟩,⟨⟨(R Z948 u67 67),Z3610,(R Z948 u67 67),(R Z948 u67 67)⟩,Z1565,(R (R Z2217 u105 105) u123 123),Z2782⟩⟩,⟨⟨⟨(R u1 Z370 1),(R u57 Z2918 57),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1122 7),Z3816,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1752,Z2382⟩,⟨⟨(R u6 Z642 6),(R u63 (R Z3237 u61 61) 63),(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4046,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z1890,(R u57 Z2502 57)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3427,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1490,Z4123,Z1490,Z1490⟩,Z2051,(R u124 Z2682 124)⟩,⟨⟨Z979,Z3652,Z979,Z979⟩,Z1614,(R u124 Z2255 124),Z2804⟩⟩,⟨⟨⟨Z431,(R u63 (R u57 Z3011 57) 63),Z431,Z431⟩,⟨Z1158,Z3849,Z1158,Z1158⟩,(R Z1794 u67 67),Z2409⟩,⟨⟨(R u70 Z679 70),Z3304,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1356,Z4065,Z1356,Z1356⟩,(R u70 Z1938 70),Z2580⟩,⟨⟨Z880,Z3508,Z880,Z880⟩,⟨Z1516,Z4143,Z1516,Z1516⟩,Z2117,Z2707⟩,⟨⟨Z1004,Z3710,Z1004,Z1004⟩,Z1633,(R Z2297 u61 61),Z2829⟩⟩,⟨⟨⟨(R (R Z495 u3 3) u12 12),(R u125 (R u121 Z3138 121) 125),(R (R Z495 u3 3) u12 12),(R (R Z495 u3 3) u12 12)⟩,⟨Z1200,Z3884,Z1200,Z1200⟩,Z1827,Z2440⟩,⟨⟨(R u71 Z721 71),Z3331,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R u124 Z1408 124),Z4083,(R u124 Z1408 124),(R u124 Z1408 124)⟩,(R u7 Z1973 7),Z2618⟩,⟨⟨Z913,Z3566,Z913,Z913⟩,Z1535,(R (R Z2166 u105 105) u122 122),Z2756⟩,⟨⟨(R Z1051 u69 69),Z3746,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1670 65),Z2335,Z2862⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z2902,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1095 70),Z3783,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1730,Z2367⟩,⟨⟨Z609,Z3199,Z609,Z609⟩,⟨Z1275,Z4033,Z1275,Z1275⟩,Z1857,Z2479⟩,⟨⟨Z792,Z3390,Z792,Z792⟩,⟨(R u125 Z1463 125),Z4107,(R u125 Z1463 125),(R u125 Z1463 125)⟩,Z2019,Z2660⟩,⟨⟨Z953,Z3616,Z953,Z953⟩,(R Z1582 u127 127),(R (R Z2222 u105 105) u123 123),Z2786⟩⟩,⟨⟨⟨(R u1 Z379 1),(R u57 Z2926 57),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1129 7),Z3825,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1763,Z2386⟩,⟨⟨(R u6 Z650 6),(R u63 Z3268 63),(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1321 u122 122),Z4051,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1905,Z2511⟩,⟨⟨Z854,Z3446,Z854,Z854⟩,⟨Z1494,Z4127,Z1494,Z1494⟩,(R Z2061 u72 72),Z2686⟩,⟨⟨Z985,Z3658,Z985,Z985⟩,Z1618,(R u124 Z2263 124),(R u63 Z2808 63)⟩⟩,⟨⟨⟨(R (R Z447 u2 2) u12 12),(R u57 Z3015 57),(R (R Z447 u2 2) u12 12),(R (R Z447 u2 2) u12 12)⟩,⟨Z1172,Z3868,Z1172,Z1172⟩,Z1799,Z2415⟩,⟨⟨(R u7 Z691 7),(R u124 Z3308 124),(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4069,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u70 Z1946 70),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z889,Z3515,Z889,Z889⟩,⟨Z1520,Z4149,Z1520,Z1520⟩,Z2126,(R Z2721 u61 61)⟩,⟨⟨Z1013,Z3716,Z1013,Z1013⟩,Z1637,(R Z2302 u61 61),Z2838⟩⟩,⟨⟨⟨Z516,(R (R u125 Z3155 125) u127 127),Z516,Z516⟩,⟨(R Z1210 u72 72),(R (R Z4015 u12 12) u76 76),(R Z1210 u72 72),(R Z1210 u72 72)⟩,Z1831,Z2459⟩,⟨⟨(R u71 Z729 71),Z3339,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R u124 Z1416 124),Z4088,(R u124 Z1416 124),(R u124 Z1416 124)⟩,(R u7 Z1978 7),Z2627⟩,⟨⟨Z925,Z3572,Z925,Z925⟩,Z1540,Z2170,Z2760⟩,⟨⟨(R Z1056 u69 69),Z3757,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1693,Z2340,Z2874⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1835596 ok1835596)
